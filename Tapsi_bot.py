
# -*- coding: utf-8 -*-
import asyncio
import base64
import csv
import gzip
import html
import http.cookiejar
import io
import json
import secrets
import zipfile
import logging
import os
import re
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import functools
from contextlib import asynccontextmanager, contextmanager
from datetime import datetime

try:
    import redis
except ImportError:
    redis = None

try:
    import psycopg2
    from psycopg2 import extras as pg_extras
    from psycopg2 import pool as pg_pool
except ImportError:
    psycopg2 = None
    pg_extras = None
    pg_pool = None

import uvicorn
from fastapi import FastAPI, HTTPException, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import HTMLResponse, JSONResponse
from pydantic import BaseModel

from telegram import Bot, InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.error import BadRequest
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

# --- لاگ‌ها ---
logging.basicConfig(
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s", level=logging.INFO
)
logger = logging.getLogger(__name__)
logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("httpcore").setLevel(logging.WARNING)

# --- متغیرهای محیطی (پشتیبانی از PostgreSQL روی Railway/Render + مهاجرت خودکار از Redis) ---
TELEGRAM_BOT_TOKEN = (
    os.getenv("TELEGRAM_BOT_TOKEN")
    or os.getenv("BOT_TOKEN")
    or "توکن_ربات_تپسی_را_اینجا_بگذارید"
).strip()

allowed_users_env = os.getenv("ALLOWED_USER_IDS") or os.getenv("ADMIN_IDS") or ""
ALLOWED_USER_IDS = [
    int(x.strip()) for x in re.split(r"[,\s]+", allowed_users_env) if x.strip().isdigit()
]

RAW_DATABASE_URL = (
    os.getenv("DATABASE_URL")
    or os.getenv("POSTGRES_URL")
    or os.getenv("PG_URL")
    or ""
).strip()
if RAW_DATABASE_URL.startswith("postgres://"):
    DATABASE_URL = "postgresql://" + RAW_DATABASE_URL[len("postgres://"):]
else:
    DATABASE_URL = RAW_DATABASE_URL

REDIS_URL = (os.getenv("REDIS_URL") or "").strip()
PORT = int(os.getenv("PORT", 8000))
DEFAULT_ENV_PROXY = (os.getenv("TAPSI_PROXY") or os.getenv("PROXY_URL") or "").strip()

REDIS_PREFIX = "tapsi:license:"
PARTNER_PREFIX = "tapsi:partner:"
PROXY_CONFIG_KEY = "tapsi:settings:proxy"
BACKUP_CONFIG_KEY = "tapsi:settings:backup"
LAST_BATCH_PREFIX = "tapsi:last_batch:"
MIGRATION_FLAG_KEY = "migration:redis_v1_done"

BACKUP_CHANNEL_ID = (os.getenv("BACKUP_CHANNEL_ID") or "").strip()
PUBLIC_BASE_URL = (
    os.getenv("RENDER_EXTERNAL_URL")
    or os.getenv("RAILWAY_STATIC_URL")
    or os.getenv("PUBLIC_BASE_URL")
    or ""
).strip().rstrip("/")
if PUBLIC_BASE_URL and not PUBLIC_BASE_URL.startswith(("http://", "https://")):
    PUBLIC_BASE_URL = "https://" + PUBLIC_BASE_URL
RESTORE_TOKENS = {}  # token -> expire_ts
try:
    BACKUP_INTERVAL_HOURS = max(1.0, float(os.getenv("BACKUP_INTERVAL_HOURS") or 6))
except ValueError:
    BACKUP_INTERVAL_HOURS = 6.0

# --- اندپوینت رسمی مرکز تخفیف وب‌اپلیکیشن تپسی ---
TAPSI_DISCOUNTS_URL = "https://api.tapsi.cab/api/v3/superApp/discountCenter/getDiscounts"
TAPSI_OPENID_TEST_URL = "https://api.tapsi.cab/api/v2/user/sso/.well-known/openid-configuration"
TAPSI_TOKEN_URL = "https://arapi.tapsi.cab/api/v2.1/user/sso/token"
TAPSI_OIDC_ISSUER = "https://accounts-api.tapsi.ir/api/v1/sso-user/oidc"

TAPSI_CATEGORY_LABELS = {
    "TAPSI_CAB": "خودرو",
    "FOOD": "غذا",
    "SHOP": "فروشگاه",
    "TAPSI_DELIVERY": "ارسال بسته",
    "MARKET": "سوپرمارکت",
    "GARAGE": "خدمات خودرو",
    "DOCTOR": "پزشک و دارو",
}

HTTP_EXECUTOR = ThreadPoolExecutor(max_workers=80)
DB_EXECUTOR = ThreadPoolExecutor(max_workers=16)
ACTIVE_SCANS = {}  # user_id -> {'cancel': asyncio.Event, 'task': asyncio.Task, 'started_at': float}
_STARTING_SCANS = set()
REQUEST_LOG_BUFFER = deque(maxlen=60)
_proxy_cycle_lock = threading.Lock()
_proxy_rr_index = 0


async def run_db(fn, *args, **kwargs):
    """اجرای عملیات دیتابیس روی ThreadPool اختصاصی تا استخر پیش‌فرض هیچ‌گاه قفل نشود."""
    loop = asyncio.get_running_loop()
    return await loop.run_in_executor(DB_EXECUTOR, functools.partial(fn, *args, **kwargs))


# --- استخر اتصال PostgreSQL (دیتابیس اصلی) ---
_pg_pool_instance = None
_pg_lock = threading.Lock()
_pg_schema_ready = False
_last_migration_report = None


def reset_pg_pool():
    global _pg_pool_instance, _pg_schema_ready
    with _pg_lock:
        old = _pg_pool_instance
        _pg_pool_instance = None
        _pg_schema_ready = False
    if old is not None:
        try:
            old.closeall()
        except Exception:
            pass


def get_pg_pool():
    global _pg_pool_instance
    if not DATABASE_URL:
        return None
    if psycopg2 is None or pg_pool is None:
        logger.error("❌ کتابخانه psycopg2-binary نصب نیست! requirements.txt را نصب کنید.")
        return None
    with _pg_lock:
        if _pg_pool_instance is not None and not _pg_pool_instance.closed:
            return _pg_pool_instance
    try:
        new_pool = pg_pool.ThreadedConnectionPool(
            minconn=1,
            maxconn=12,
            dsn=DATABASE_URL,
            connect_timeout=6,
        )
        with _pg_lock:
            _pg_pool_instance = new_pool
        logger.info("✅ اتصال به PostgreSQL (دیتابیس اصلی تپسی) برقرار شد.")
        return new_pool
    except Exception as e:
        logger.error(f"❌ خطا در اتصال به PostgreSQL: {e}")
        return None


@contextmanager
def pg_conn():
    pool_obj = get_pg_pool()
    if pool_obj is None:
        raise RuntimeError("دیتابیس PostgreSQL متصل نیست (DATABASE_URL را بررسی کنید).")
    conn = pool_obj.getconn()
    broken = False
    try:
        with conn.cursor() as cur:
            cur.execute("SET statement_timeout = 15000")
        yield conn
        conn.commit()
    except Exception:
        broken = bool(getattr(conn, "closed", 0))
        try:
            if not broken:
                conn.rollback()
        except Exception:
            broken = True
        raise
    finally:
        try:
            pool_obj.putconn(conn, close=broken)
        except Exception:
            pass


def db_available() -> bool:
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute("SELECT 1")
        return True
    except Exception:
        return False


def init_pg_schema() -> bool:
    global _pg_schema_ready
    if not DATABASE_URL or psycopg2 is None:
        return False
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute("""
                    CREATE TABLE IF NOT EXISTS tapsi_licenses (
                        license_key TEXT PRIMARY KEY,
                        phone_number TEXT NOT NULL DEFAULT 'نامشخص',
                        partner_code TEXT NOT NULL DEFAULT '',
                        partner_name TEXT NOT NULL DEFAULT '',
                        cookies TEXT NOT NULL DEFAULT 'empty',
                        local_storage TEXT NOT NULL DEFAULT '{}',
                        storage_keys_count INTEGER NOT NULL DEFAULT 1,
                        discounts_info JSONB,
                        total_discounts INTEGER NOT NULL DEFAULT 0,
                        discount_status TEXT NOT NULL DEFAULT '',
                        food_count INTEGER NOT NULL DEFAULT 0,
                        cab_count INTEGER NOT NULL DEFAULT 0,
                        market_count INTEGER NOT NULL DEFAULT 0,
                        created_at TEXT NOT NULL DEFAULT '',
                        extra_data JSONB NOT NULL DEFAULT '{}'::jsonb
                    );
                """)
                cur.execute("""
                    CREATE TABLE IF NOT EXISTS tapsi_partners (
                        code TEXT PRIMARY KEY,
                        name TEXT NOT NULL,
                        quota_limit INTEGER NOT NULL DEFAULT 0,
                        used INTEGER NOT NULL DEFAULT 0,
                        active BOOLEAN NOT NULL DEFAULT TRUE,
                        created_at TEXT NOT NULL DEFAULT ''
                    );
                """)
                cur.execute("""
                    CREATE TABLE IF NOT EXISTS tapsi_settings (
                        key TEXT PRIMARY KEY,
                        value JSONB NOT NULL,
                        updated_at TEXT NOT NULL DEFAULT ''
                    );
                """)
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_lic_created ON tapsi_licenses (created_at DESC);")
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_lic_phone ON tapsi_licenses (phone_number);")
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_lic_partner ON tapsi_licenses (partner_code);")
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_lic_disc_total ON tapsi_licenses (total_discounts DESC);")
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_lic_disc_status ON tapsi_licenses (discount_status);")
                cur.execute("CREATE INDEX IF NOT EXISTS idx_tapsi_partners_created ON tapsi_partners (created_at DESC);")
        _pg_schema_ready = True
        logger.info("✅ جدول‌ها و ایندکس‌های PostgreSQL آماده شدند.")
        return True
    except Exception as e:
        logger.error(f"❌ خطا در ایجاد ساختار PostgreSQL: {e}")
        return False


def db_get_setting(key: str, default=None):
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute("SELECT value FROM tapsi_settings WHERE key = %s", (key,))
                row = cur.fetchone()
                return row[0] if row else default
    except Exception as e:
        logger.error(f"Error reading setting {key}: {e}")
        return default


def db_set_setting(key: str, value_obj):
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    INSERT INTO tapsi_settings (key, value, updated_at)
                    VALUES (%s, %s, %s)
                    ON CONFLICT (key) DO UPDATE
                    SET value = EXCLUDED.value, updated_at = EXCLUDED.updated_at
                    """,
                    (key, pg_extras.Json(value_obj), now_str),
                )
        return True
    except Exception as e:
        logger.error(f"Error saving setting {key}: {e}")
        return False


# --- اتصال اختیاری به ردیس (فقط برای مهاجرت خودکار/دستی دیتابیس قدیمی به PostgreSQL) ---
redis_client = None
_redis_lock = threading.Lock()
_redis_last_ping_ts = 0.0
_REDIS_PING_INTERVAL = 10.0


def reset_redis():
    global redis_client, _redis_last_ping_ts
    with _redis_lock:
        old = redis_client
        redis_client = None
        _redis_last_ping_ts = 0.0
    if old is not None:
        try:
            old.close()
        except Exception:
            pass


def get_redis(force_ping: bool = False):
    global redis_client, _redis_last_ping_ts
    if not REDIS_URL or redis is None:
        return None
    now = time.monotonic()
    with _redis_lock:
        client = redis_client
        last_ping = _redis_last_ping_ts

    if client is not None:
        if not force_ping and (now - last_ping) < _REDIS_PING_INTERVAL:
            return client
        try:
            client.ping()
            with _redis_lock:
                _redis_last_ping_ts = time.monotonic()
            return client
        except Exception:
            reset_redis()

    try:
        new_client = redis.from_url(
            REDIS_URL,
            decode_responses=True,
            socket_timeout=8.0,
            socket_connect_timeout=6.0,
            retry_on_timeout=False,
            health_check_interval=30,
        )
        new_client.ping()
        with _redis_lock:
            redis_client = new_client
            _redis_last_ping_ts = time.monotonic()
        logger.info("✅ اتصال موقت به Redis (برای انتقال دیتابیس) برقرار شد.")
        return new_client
    except Exception as e:
        logger.error(f"❌ خطا در اتصال به Redis: {e}")
    return None


# ======================== توابع کمکی نمایش HTML و ایمن‌سازی ========================
def esc(val) -> str:
    return html.escape(str(val if val is not None else ""))


def truncate_tg(text: str, limit: int = 3950) -> str:
    if len(text) <= limit:
        return text
    return text[:limit] + "\n\n<i>... (ادامه در فایل خروجی کامل قابل مشاهده است)</i>"


async def safe_reply_html(message, text: str, reply_markup=None):
    try:
        return await message.reply_text(
            truncate_tg(text), reply_markup=reply_markup, parse_mode="HTML"
        )
    except BadRequest:
        plain = re.sub(r"<[^>]+>", "", text)
        return await message.reply_text(truncate_tg(plain), reply_markup=reply_markup)


async def safe_edit_html(query, text: str, reply_markup=None):
    try:
        await query.edit_message_text(
            truncate_tg(text), reply_markup=reply_markup, parse_mode="HTML"
        )
    except BadRequest as e:
        if "message is not modified" in str(e).lower():
            return
        plain = re.sub(r"<[^>]+>", "", text)
        try:
            await query.edit_message_text(truncate_tg(plain), reply_markup=reply_markup)
        except Exception:
            pass


def safe_int(val, default: int = 0) -> int:
    try:
        return int(val)
    except Exception:
        return default


# ======================== مدیریت و نرمال‌سازی پروکسی ========================
def normalize_proxy_url(raw: str) -> str:
    """پشتیبانی از فرمت‌های مختلف پروکسی HTTP/HTTPS/SOCKS5."""
    s = (raw or "").strip()
    if not s or s.startswith("#"):
        return ""
    s = s.replace("\u200c", "").strip()

    if "://" in s:
        scheme, rest = s.split("://", 1)
        scheme = scheme.lower().strip()
        if scheme not in ("http", "https", "socks5", "socks5h", "socks4"):
            scheme = "http"
        if "@" not in rest and rest.count(":") == 3:
            host, port, user, pwd = rest.split(":", 3)
            return f"{scheme}://{urllib.parse.quote(user, safe='')}:{urllib.parse.quote(pwd, safe='')}@{host}:{port}"
        return f"{scheme}://{rest}"

    if "@" in s:
        return f"http://{s}"

    parts = s.split(":")
    if len(parts) == 2 and parts[1].isdigit():
        return f"http://{parts[0]}:{parts[1]}"
    if len(parts) == 4:
        if parts[1].isdigit():
            host, port, user, pwd = parts
            return f"http://{urllib.parse.quote(user, safe='')}:{urllib.parse.quote(pwd, safe='')}@{host}:{port}"
        if parts[3].isdigit():
            user, pwd, host, port = parts
            return f"http://{urllib.parse.quote(user, safe='')}:{urllib.parse.quote(pwd, safe='')}@{host}:{port}"
    return ""


def mask_proxy_url(proxy_url: str) -> str:
    if not proxy_url:
        return "اتصال مستقیم"
    try:
        parsed = urllib.parse.urlparse(proxy_url)
        host = parsed.hostname or ""
        port = f":{parsed.port}" if parsed.port else ""
        scheme = parsed.scheme or "http"
        if parsed.username:
            return f"{scheme}://{parsed.username}:***@{host}{port}"
        return f"{scheme}://{host}{port}"
    except Exception:
        return proxy_url[:40]


def extract_proxies_from_text(text: str) -> list:
    proxies = []
    seen = set()
    for token in re.split(r"[\r\n,\s]+", text or ""):
        norm = normalize_proxy_url(token)
        if norm and norm not in seen:
            seen.add(norm)
            proxies.append(norm)
    return proxies


def default_proxy_config() -> dict:
    env_list = extract_proxies_from_text(DEFAULT_ENV_PROXY) if DEFAULT_ENV_PROXY else []
    return {
        "enabled": bool(env_list),
        "mode": "rotate" if len(env_list) > 1 else ("single" if env_list else "off"),
        "proxies": env_list,
        "timeout": 8,
        "concurrency": 15,
        "fallback_direct": False,
        "updated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }


def get_proxy_config() -> dict:
    base = default_proxy_config()
    saved = db_get_setting(PROXY_CONFIG_KEY)
    if isinstance(saved, dict):
        base.update(saved)
    proxies = [p for p in (base.get("proxies") or []) if isinstance(p, str) and p.strip()]
    base["proxies"] = proxies
    if not proxies:
        base["enabled"] = False
        base["mode"] = "off"
    base["timeout"] = max(3, min(30, safe_int(base.get("timeout"), 8)))
    base["concurrency"] = max(1, min(50, safe_int(base.get("concurrency"), 15)))
    return base


def save_proxy_config(cfg: dict) -> dict:
    cfg = dict(cfg)
    cfg["updated_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    if not cfg.get("proxies"):
        cfg["enabled"] = False
        cfg["mode"] = "off"
    db_set_setting(PROXY_CONFIG_KEY, cfg)
    return cfg


def pick_proxy_for_request(cfg: dict = None) -> str:
    global _proxy_rr_index
    if cfg is None:
        cfg = get_proxy_config()
    if not cfg.get("enabled"):
        return ""
    proxies = cfg.get("proxies") or []
    if not proxies:
        return ""
    mode = cfg.get("mode", "rotate")
    if mode == "single" or len(proxies) == 1:
        return proxies[0]
    with _proxy_cycle_lock:
        chosen = proxies[_proxy_rr_index % len(proxies)]
        _proxy_rr_index = (_proxy_rr_index + 1) % len(proxies)
    return chosen


# ======================== تولید کلید لایسنس تپسی و کد اشتراک همکار ========================
def generate_tapsi_license() -> str:
    return f"TAPSI-{str(uuid.uuid4())[:8].upper()}-{str(uuid.uuid4())[:8].upper()}"


def generate_partner_code() -> str:
    return f"SUB-{str(uuid.uuid4())[:6].upper()}"


def normalize_license_key(raw_key: str) -> str:
    cleaned = (raw_key or "").strip()
    if cleaned.lower().startswith("tapsi-"):
        return f"TAPSI-{cleaned[6:].upper()}"
    return cleaned


def _chunked_mget(db, keys: list, chunk_size: int = 100) -> list:
    """خواندن دسته‌ای از Redis قدیمی (فقط در مهاجرت)."""
    values = []
    for i in range(0, len(keys), chunk_size):
        chunk = keys[i : i + chunk_size]
        try:
            vals = db.mget(chunk)
            values.extend(vals)
        except Exception as e:
            logger.warning(f"mget chunk failed ({len(chunk)} keys), falling back to get(): {e}")
            for k in chunk:
                try:
                    values.append(db.get(k))
                except Exception:
                    values.append(None)
    return values


def _safe_parse_json_dict(raw):
    if not raw:
        return None
    if isinstance(raw, dict):
        return raw
    try:
        obj = raw
        for _ in range(3):
            if isinstance(obj, str):
                obj = json.loads(obj)
            else:
                break
        return obj if isinstance(obj, dict) else None
    except Exception:
        return None


_STANDARD_LICENSE_KEYS = {
    "license_key",
    "phone_number",
    "partner_code",
    "partner_name",
    "cookies",
    "local_storage",
    "storage_keys_count",
    "discounts_info",
    "total_discounts",
    "discount_status",
    "food_count",
    "cab_count",
    "market_count",
    "created_at",
}


def _discount_counts_from_info(di) -> tuple:
    if not isinstance(di, dict):
        return 0, "", 0, 0, 0
    total_d = safe_int(di.get("total_discounts"), 0)
    status_d = str(di.get("status") or "")
    food_c = safe_int(di.get("food_count"), 0)
    cab_c = safe_int(di.get("cab_count"), 0)
    market_c = safe_int(di.get("market_count"), 0)
    if total_d == 0 and isinstance(di.get("discounts"), list) and di.get("discounts"):
        total_d = len(di["discounts"])
    return total_d, status_d, food_c, cab_c, market_c


def _row_to_license_dict(row, include_session: bool = True) -> dict:
    if include_session:
        (
            license_key,
            phone_number,
            partner_code,
            partner_name,
            cookies,
            local_storage,
            storage_keys_count,
            discounts_info,
            total_discounts,
            discount_status,
            food_count,
            cab_count,
            market_count,
            created_at,
            extra_data,
        ) = row
    else:
        (
            license_key,
            phone_number,
            partner_code,
            partner_name,
            storage_keys_count,
            discounts_info,
            total_discounts,
            discount_status,
            food_count,
            cab_count,
            market_count,
            created_at,
            extra_data,
        ) = row
        cookies = None
        local_storage = None

    rec = dict(extra_data) if isinstance(extra_data, dict) else {}
    rec["license_key"] = license_key
    rec["phone_number"] = phone_number or "نامشخص"
    rec["partner_code"] = partner_code or ""
    rec["partner_name"] = partner_name or ""
    rec["storage_keys_count"] = safe_int(storage_keys_count, 1)
    rec["total_discounts"] = safe_int(total_discounts, 0)
    rec["discount_status"] = discount_status or ""
    rec["food_count"] = safe_int(food_count, 0)
    rec["cab_count"] = safe_int(cab_count, 0)
    rec["market_count"] = safe_int(market_count, 0)
    rec["created_at"] = created_at or ""
    if discounts_info is not None:
        rec["discounts_info"] = discounts_info
    if include_session:
        rec["cookies"] = cookies if cookies is not None else "empty"
        rec["local_storage"] = local_storage if local_storage is not None else "{}"
    else:
        rec.pop("cookies", None)
        rec.pop("local_storage", None)
    return rec


def _upsert_license_cur(cur, item_dict: dict, overwrite: bool = True):
    lic_key = str(item_dict.get("license_key") or "").strip()
    if not lic_key:
        return False
    lic_key = normalize_license_key(lic_key)
    raw_cookies = item_dict.get("cookies")
    if raw_cookies is None:
        cookies_str = "empty"
    elif isinstance(raw_cookies, str):
        cookies_str = raw_cookies
    else:
        cookies_str = json.dumps(raw_cookies, ensure_ascii=False)

    raw_ls = item_dict.get("local_storage")
    if raw_ls is None:
        ls_str = "{}"
    elif isinstance(raw_ls, str):
        ls_str = raw_ls
    else:
        ls_str = json.dumps(raw_ls, ensure_ascii=False)

    phone_raw = str(item_dict.get("phone_number") or "نامشخص").strip() or "نامشخص"
    partner_code = str(item_dict.get("partner_code") or "").strip().upper()
    partner_name = str(item_dict.get("partner_name") or "").strip()
    created_at = str(item_dict.get("created_at") or "").strip()
    storage_keys_count = safe_int(item_dict.get("storage_keys_count"), 0)
    if storage_keys_count <= 0:
        try:
            ls_obj = json.loads(ls_str)
            storage_keys_count = len(ls_obj) if isinstance(ls_obj, dict) else 1
        except Exception:
            storage_keys_count = 1

    di = item_dict.get("discounts_info") if isinstance(item_dict.get("discounts_info"), dict) else None
    total_d, status_d, food_c, cab_c, market_c = _discount_counts_from_info(di)
    if di is None:
        total_d = safe_int(item_dict.get("total_discounts"), 0)
        status_d = str(item_dict.get("discount_status") or "")
        food_c = safe_int(item_dict.get("food_count"), 0)
        cab_c = safe_int(item_dict.get("cab_count"), 0)
        market_c = safe_int(item_dict.get("market_count"), 0)

    extra = {k: v for k, v in item_dict.items() if k not in _STANDARD_LICENSE_KEYS}
    di_json = pg_extras.Json(di) if di is not None else None
    extra_json = pg_extras.Json(extra)

    if overwrite:
        cur.execute(
            """
            INSERT INTO tapsi_licenses (
                license_key, phone_number, partner_code, partner_name,
                cookies, local_storage, storage_keys_count, discounts_info,
                total_discounts, discount_status, food_count, cab_count,
                market_count, created_at, extra_data
            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            ON CONFLICT (license_key) DO UPDATE SET
                phone_number = EXCLUDED.phone_number,
                partner_code = EXCLUDED.partner_code,
                partner_name = EXCLUDED.partner_name,
                cookies = EXCLUDED.cookies,
                local_storage = EXCLUDED.local_storage,
                storage_keys_count = EXCLUDED.storage_keys_count,
                discounts_info = COALESCE(EXCLUDED.discounts_info, tapsi_licenses.discounts_info),
                total_discounts = CASE WHEN EXCLUDED.discounts_info IS NOT NULL THEN EXCLUDED.total_discounts ELSE tapsi_licenses.total_discounts END,
                discount_status = CASE WHEN EXCLUDED.discounts_info IS NOT NULL THEN EXCLUDED.discount_status ELSE tapsi_licenses.discount_status END,
                food_count = CASE WHEN EXCLUDED.discounts_info IS NOT NULL THEN EXCLUDED.food_count ELSE tapsi_licenses.food_count END,
                cab_count = CASE WHEN EXCLUDED.discounts_info IS NOT NULL THEN EXCLUDED.cab_count ELSE tapsi_licenses.cab_count END,
                market_count = CASE WHEN EXCLUDED.discounts_info IS NOT NULL THEN EXCLUDED.market_count ELSE tapsi_licenses.market_count END,
                created_at = CASE WHEN EXCLUDED.created_at <> '' THEN EXCLUDED.created_at ELSE tapsi_licenses.created_at END,
                extra_data = EXCLUDED.extra_data
            """,
            (
                lic_key, phone_raw, partner_code, partner_name,
                cookies_str, ls_str, storage_keys_count, di_json,
                total_d, status_d, food_c, cab_c, market_c, created_at, extra_json,
            ),
        )
    else:
        cur.execute(
            """
            INSERT INTO tapsi_licenses (
                license_key, phone_number, partner_code, partner_name,
                cookies, local_storage, storage_keys_count, discounts_info,
                total_discounts, discount_status, food_count, cab_count,
                market_count, created_at, extra_data
            ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
            ON CONFLICT (license_key) DO NOTHING
            """,
            (
                lic_key, phone_raw, partner_code, partner_name,
                cookies_str, ls_str, storage_keys_count, di_json,
                total_d, status_d, food_c, cab_c, market_c, created_at, extra_json,
            ),
        )
    return True


def _upsert_partner_cur(cur, item_dict: dict, overwrite: bool = True):
    code = str(item_dict.get("code") or "").strip().upper()
    if not code:
        return False
    name = str(item_dict.get("name") or "همکار").strip() or "همکار"
    quota_limit = max(0, safe_int(item_dict.get("limit", item_dict.get("quota_limit", 0)), 0))
    used = max(0, safe_int(item_dict.get("used", 0), 0))
    active = bool(item_dict.get("active", True))
    created_at = str(item_dict.get("created_at") or datetime.now().strftime("%Y-%m-%d %H:%M:%S"))
    if overwrite:
        cur.execute(
            """
            INSERT INTO tapsi_partners (code, name, quota_limit, used, active, created_at)
            VALUES (%s, %s, %s, %s, %s, %s)
            ON CONFLICT (code) DO UPDATE SET
                name = EXCLUDED.name,
                quota_limit = EXCLUDED.quota_limit,
                used = EXCLUDED.used,
                active = EXCLUDED.active,
                created_at = CASE WHEN EXCLUDED.created_at <> '' THEN EXCLUDED.created_at ELSE tapsi_partners.created_at END
            """,
            (code, name, quota_limit, used, active, created_at),
        )
    else:
        cur.execute(
            """
            INSERT INTO tapsi_partners (code, name, quota_limit, used, active, created_at)
            VALUES (%s, %s, %s, %s, %s, %s)
            ON CONFLICT (code) DO NOTHING
            """,
            (code, name, quota_limit, used, active, created_at),
        )
    return True


def _row_to_partner_dict(row) -> dict:
    code, name, quota_limit, used, active, created_at = row
    return {
        "code": code,
        "name": name,
        "limit": safe_int(quota_limit, 0),
        "used": safe_int(used, 0),
        "active": bool(active),
        "created_at": created_at or "",
    }


def fetch_license_record(raw_key: str, include_session: bool = True):
    if not raw_key or not get_pg_pool():
        return None
    norm_key = normalize_license_key(raw_key)
    candidates = []
    for k in (norm_key, raw_key.strip(), raw_key.strip().upper()):
        if k and k not in candidates:
            candidates.append(k)
    cols = (
        "license_key, phone_number, partner_code, partner_name, cookies, local_storage, "
        "storage_keys_count, discounts_info, total_discounts, discount_status, "
        "food_count, cab_count, market_count, created_at, extra_data"
        if include_session
        else "license_key, phone_number, partner_code, partner_name, "
        "storage_keys_count, discounts_info, total_discounts, discount_status, "
        "food_count, cab_count, market_count, created_at, extra_data"
    )
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    f"SELECT {cols} FROM tapsi_licenses WHERE license_key = ANY(%s) LIMIT 1",
                    (candidates,),
                )
                row = cur.fetchone()
                return _row_to_license_dict(row, include_session=include_session) if row else None
    except Exception as e:
        logger.error(f"Error fetching license {raw_key}: {e}")
        return None


def delete_license_record(raw_key: str) -> bool:
    if not raw_key or not get_pg_pool():
        return False
    norm_key = normalize_license_key(raw_key)
    candidates = list({norm_key, raw_key.strip(), raw_key.strip().upper()})
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "DELETE FROM tapsi_licenses WHERE license_key = ANY(%s)",
                    (candidates,),
                )
                return (cur.rowcount or 0) > 0
    except Exception as e:
        logger.error(f"Error deleting license {raw_key}: {e}")
        return False


def clear_all_licenses() -> int:
    if not get_pg_pool():
        return 0
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute("DELETE FROM tapsi_licenses")
                return int(cur.rowcount or 0)
    except Exception as e:
        logger.error(f"Error clearing licenses: {e}")
        return 0


def save_license_discounts(license_key: str, discounts_info: dict) -> bool:
    if not license_key:
        return False
    batch_save_license_discounts([(license_key, discounts_info)])
    return True


def batch_save_license_discounts(items: list):
    """به‌روزرسانی ستون‌های تخفیف در PostgreSQL و در صورت تمدید توکن، ذخیره کوکی جدید."""
    if not items or not get_pg_pool():
        return
    rows = []
    cookie_rows = []
    for lic_key, di in items:
        if not lic_key:
            continue
        norm_key = normalize_license_key(lic_key)
        clean_di = dict(di) if isinstance(di, dict) else None
        new_cookies = None
        if isinstance(clean_di, dict):
            new_cookies = clean_di.pop("_updated_cookies", None)
        total_d, status_d, food_c, cab_c, market_c = _discount_counts_from_info(clean_di)
        rows.append((
            pg_extras.Json(clean_di) if isinstance(clean_di, dict) else None,
            total_d,
            status_d,
            food_c,
            cab_c,
            market_c,
            norm_key,
        ))
        if isinstance(new_cookies, str) and new_cookies.strip():
            cookie_rows.append((new_cookies.strip(), norm_key))
    if not rows:
        return
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                pg_extras.execute_batch(
                    cur,
                    """
                    UPDATE tapsi_licenses
                    SET discounts_info = %s,
                        total_discounts = %s,
                        discount_status = %s,
                        food_count = %s,
                        cab_count = %s,
                        market_count = %s
                    WHERE license_key = %s
                    """,
                    rows,
                    page_size=50,
                )
                if cookie_rows:
                    pg_extras.execute_batch(
                        cur,
                        "UPDATE tapsi_licenses SET cookies = %s WHERE license_key = %s",
                        cookie_rows,
                        page_size=50,
                    )
    except Exception as e:
        logger.error(f"PostgreSQL batch discount update error: {e}")


def fetch_license_batch_for_scan(after_key: str = "", batch_size: int = 40) -> list:
    if not get_pg_pool():
        return []
    limit = max(1, min(200, safe_int(batch_size, 40)))
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT license_key, phone_number, partner_code, partner_name,
                           cookies, local_storage, storage_keys_count, discounts_info,
                           total_discounts, discount_status, food_count, cab_count,
                           market_count, created_at, extra_data
                    FROM tapsi_licenses
                    WHERE license_key > %s
                    ORDER BY license_key ASC
                    LIMIT %s
                    """,
                    (after_key or "", limit),
                )
                return [_row_to_license_dict(r, include_session=True) for r in cur.fetchall()]
    except Exception as e:
        logger.error(f"Error fetching scan batch after {after_key}: {e}")
        return []


def count_expired_tapsi_licenses() -> int:
    if not get_pg_pool():
        return 0
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "SELECT COUNT(*) FROM tapsi_licenses WHERE discount_status IN ('expired', '', 'error', 'blocked_403')"
                )
                row = cur.fetchone()
                return int(row[0] or 0) if row else 0
    except Exception as e:
        logger.error(f"Error counting expired licenses: {e}")
        return 0


def fetch_expired_license_batch_for_scan(after_key: str = "", batch_size: int = 40) -> list:
    if not get_pg_pool():
        return []
    limit = max(1, min(200, safe_int(batch_size, 40)))
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT license_key, phone_number, partner_code, partner_name,
                           cookies, local_storage, storage_keys_count, discounts_info,
                           total_discounts, discount_status, food_count, cab_count,
                           market_count, created_at, extra_data
                    FROM tapsi_licenses
                    WHERE license_key > %s
                      AND discount_status IN ('expired', '', 'error', 'blocked_403')
                    ORDER BY license_key ASC
                    LIMIT %s
                    """,
                    (after_key or "", limit),
                )
                return [_row_to_license_dict(r, include_session=True) for r in cur.fetchall()]
    except Exception as e:
        logger.error(f"Error fetching expired scan batch after {after_key}: {e}")
        return []


def fetch_tapsi_stats() -> dict:
    empty = {
        "total": 0,
        "unique_phones": 0,
        "today_count": 0,
        "with_discounts": 0,
        "total_discounts": 0,
        "total_partners": 0,
        "active_partners": 0,
        "latest_time": "-",
        "top_partners": [],
    }
    if not get_pg_pool():
        return empty
    today_prefix = datetime.now().strftime("%Y-%m-%d") + "%"
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT
                        COUNT(*),
                        COUNT(DISTINCT CASE WHEN phone_number NOT IN ('', 'unknown', 'نامشخص') THEN phone_number END),
                        COUNT(*) FILTER (WHERE created_at LIKE %s),
                        COUNT(*) FILTER (WHERE total_discounts > 0),
                        COALESCE(SUM(total_discounts), 0),
                        COALESCE(MAX(created_at), '-')
                    FROM tapsi_licenses
                    """,
                    (today_prefix,),
                )
                row = cur.fetchone() or (0, 0, 0, 0, 0, "-")
                cur.execute(
                    """
                    SELECT COUNT(*), COUNT(*) FILTER (WHERE active)
                    FROM tapsi_partners
                    """
                )
                prow = cur.fetchone() or (0, 0)
                cur.execute(
                    """
                    SELECT
                        CASE
                            WHEN partner_name <> '' THEN partner_name
                            WHEN partner_code <> '' THEN partner_code
                            ELSE 'مستقیم / قدیمی'
                        END AS label,
                        COUNT(*) AS cnt
                    FROM tapsi_licenses
                    GROUP BY label
                    ORDER BY cnt DESC
                    LIMIT 10
                    """
                )
                top_partners = [(r[0], int(r[1])) for r in cur.fetchall()]
        return {
            "total": int(row[0] or 0),
            "unique_phones": int(row[1] or 0),
            "today_count": int(row[2] or 0),
            "with_discounts": int(row[3] or 0),
            "total_discounts": int(row[4] or 0),
            "latest_time": row[5] or "-",
            "total_partners": int(prow[0] or 0),
            "active_partners": int(prow[1] or 0),
            "top_partners": top_partners,
        }
    except Exception as e:
        logger.error(f"Error computing PostgreSQL stats: {e}")
        return empty


def get_partner_record(partner_code: str):
    if not partner_code or not get_pg_pool():
        return None, None
    clean_code = partner_code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "SELECT code, name, quota_limit, used, active, created_at FROM tapsi_partners WHERE code = %s",
                    (clean_code,),
                )
                row = cur.fetchone()
                if not row:
                    return None, None
                return clean_code, _row_to_partner_dict(row)
    except Exception as e:
        logger.error(f"Error fetching partner {clean_code}: {e}")
        return None, None


def fetch_all_partners() -> list:
    if not get_pg_pool():
        return []
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "SELECT code, name, quota_limit, used, active, created_at FROM tapsi_partners ORDER BY created_at DESC"
                )
                return [_row_to_partner_dict(r) for r in cur.fetchall()]
    except Exception as e:
        logger.error(f"Error fetching partners: {e}")
        return []


def create_partner_record(name: str, limit: int):
    if not get_pg_pool():
        return None
    clean_name = (name or "همکار").strip() or "همکار"
    clean_limit = max(0, int(limit))
    created_at = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                for _ in range(10):
                    code = generate_partner_code()
                    cur.execute(
                        """
                        INSERT INTO tapsi_partners (code, name, quota_limit, used, active, created_at)
                        VALUES (%s, %s, %s, 0, TRUE, %s)
                        ON CONFLICT (code) DO NOTHING
                        RETURNING code, name, quota_limit, used, active, created_at
                        """,
                        (code, clean_name, clean_limit, created_at),
                    )
                    row = cur.fetchone()
                    if row:
                        return _row_to_partner_dict(row)
        return False
    except Exception as e:
        logger.error(f"Error creating partner: {e}")
        return False


def update_partner_limit(code: str, new_limit: int):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    UPDATE tapsi_partners
                    SET quota_limit = %s
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (max(0, int(new_limit)), clean_code),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error updating partner limit {clean_code}: {e}")
        return None


def add_partner_limit(code: str, delta: int):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    UPDATE tapsi_partners
                    SET quota_limit = GREATEST(0, quota_limit + %s)
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (int(delta), clean_code),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error incrementing partner limit {clean_code}: {e}")
        return None


def reset_partner_used(code: str):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    UPDATE tapsi_partners
                    SET used = 0
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (clean_code,),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error resetting partner used {clean_code}: {e}")
        return None


def set_partner_active(code: str, active: bool):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    UPDATE tapsi_partners
                    SET active = %s
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (bool(active), clean_code),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error setting partner active {clean_code}: {e}")
        return None


def toggle_partner_active(code: str):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    UPDATE tapsi_partners
                    SET active = NOT active
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (clean_code,),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error toggling partner active {clean_code}: {e}")
        return None


def delete_partner_record(code: str):
    if not code or not get_pg_pool():
        return None
    clean_code = code.strip().upper()
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    DELETE FROM tapsi_partners
                    WHERE code = %s
                    RETURNING code, name, quota_limit, used, active, created_at
                    """,
                    (clean_code,),
                )
                row = cur.fetchone()
                return _row_to_partner_dict(row) if row else None
    except Exception as e:
        logger.error(f"Error deleting partner {clean_code}: {e}")
        return None


def normalize_iran_phone(raw_phone: str) -> str:
    if not raw_phone:
        return ""
    digits = re.sub(r"\D", "", str(raw_phone))
    if digits.startswith("989") and len(digits) == 12:
        return "0" + digits[2:]
    if digits.startswith("00989") and len(digits) == 14:
        return "0" + digits[4:]
    if digits.startswith("9") and len(digits) == 10:
        return "0" + digits
    if digits.startswith("09") and len(digits) == 11:
        return digits
    return ""


def _decode_jwt_payload(token: str) -> dict:
    """دیکد ایمن payload از JWT استاندارد ۳ بخشی (Header.Payload.Signature)."""
    if not token or not isinstance(token, str):
        return {}
    s = token.strip()
    if s.lower().startswith("bearer "):
        s = s[7:].strip()
    parts = s.split(".")
    if len(parts) != 3:
        return {}
    try:
        payload_b64 = parts[1]
        pad = "=" * ((4 - len(payload_b64) % 4) % 4)
        raw = base64.urlsafe_b64decode(payload_b64 + pad)
        obj = json.loads(raw.decode("utf-8", errors="ignore"))
        return obj if isinstance(obj, dict) else {}
    except Exception:
        return {}


def _is_valid_tapsi_oidc_jwt(token: str) -> bool:
    """بررسی اینکه توکن دقیقاً JWT سه‌بخشی معتبر صادرشده از SSO تپسی است (نه cerberus یا JWE)."""
    payload = _decode_jwt_payload(token)
    if not payload:
        return False
    iss = str(payload.get("iss") or "").lower()
    if "cerberus.membership" in iss:
        return False
    if iss and ("tapsi" in iss or "sso-user" in iss):
        return True
    return "global_user_id" in payload or "sub" in payload


def extract_tapsi_identity_from_session(
    local_storage_str: str, cookies_str: str = "", provided_phone: str = "unknown"
) -> dict:
    """استخراج دقیق شماره واقعی، global_user_id و وضعیت انقضای accessToken/refreshToken از نشست."""
    jar = _parse_cookie_pairs(cookies_str)
    real_phone = ""
    global_user_id = ""
    full_name = ""

    # ۱) بررسی کوکی user (دقیق‌ترین منبع شماره و شناسه کاربر)
    raw_user_cookie = jar.get("user") or jar.get("USER") or ""
    if raw_user_cookie:
        for cand_str in (raw_user_cookie, urllib.parse.unquote(raw_user_cookie)):
            try:
                uobj = json.loads(cand_str)
                if isinstance(uobj, dict):
                    for pk in ("mobilePhone", "phoneNumber", "cellphone", "phone", "mobile", "msisdn"):
                        if uobj.get(pk):
                            p = normalize_iran_phone(str(uobj[pk]))
                            if p:
                                real_phone = p
                                break
                    for ik in ("global_user_id", "globalUserId", "id", "userId", "user_id"):
                        val = uobj.get(ik)
                        if val is not None and str(val).strip().isdigit():
                            global_user_id = str(val).strip()
                            break
                    fn = str(uobj.get("name") or uobj.get("fullName") or "").strip()
                    if fn:
                        full_name = fn
                    break
            except Exception:
                pass

    # ۲) بررسی JWTهای موجود در کوکی (accessToken، refreshToken، token، tokenMS)
    access_token = ""
    refresh_token = ""
    access_exp = 0
    refresh_exp = 0

    for k, v in jar.items():
        kl = k.lower()
        if kl in ("accesstoken", "access_token", "tapsi_access_token") and _is_valid_tapsi_oidc_jwt(v):
            access_token = v
            pl = _decode_jwt_payload(v)
            access_exp = safe_int(pl.get("exp"), 0)
            if not global_user_id:
                gid = pl.get("global_user_id") or pl.get("sub")
                if gid is not None and str(gid).strip():
                    global_user_id = str(gid).strip()
            if not real_phone:
                for pk in ("phone_number", "mobilePhone", "cellphone", "phone", "mobile"):
                    if pl.get(pk):
                        p = normalize_iran_phone(str(pl[pk]))
                        if p:
                            real_phone = p
                            break
        elif kl in ("refreshtoken", "refresh_token", "tapsi_refresh_token"):
            pl = _decode_jwt_payload(v)
            if pl and "cerberus.membership" not in str(pl.get("iss") or "").lower():
                refresh_token = v
                refresh_exp = safe_int(pl.get("exp"), 0)
                if not global_user_id:
                    gid = pl.get("global_user_id") or pl.get("sub")
                    if gid is not None and str(gid).strip():
                        global_user_id = str(gid).strip()
        elif kl in ("token", "tokenms"):
            pl = _decode_jwt_payload(v)
            if pl and not real_phone:
                for pk in ("mobilePhone", "phoneNumber", "cellphone", "phone", "mobile", "username", "sub"):
                    if pl.get(pk):
                        p = normalize_iran_phone(str(pl[pk]))
                        if p:
                            real_phone = p
                            break

    # ۳) بررسی LocalStorage
    priority_keys = (
        "mobilephone",
        "cellphone",
        "phone",
        "mobile",
        "phone_number",
        "phonenumber",
        "username",
        "msisdn",
        "user_phone",
    )
    if local_storage_str and (not real_phone or not global_user_id):
        try:
            parsed = json.loads(local_storage_str)
            if isinstance(parsed, dict):
                for k, v in parsed.items():
                    if not real_phone and any(pk in str(k).lower() for pk in priority_keys):
                        candidate = normalize_iran_phone(str(v))
                        if candidate:
                            real_phone = candidate
                    if isinstance(v, str) and (v.startswith("{") or v.startswith("[")):
                        try:
                            inner = json.loads(v)
                            if isinstance(inner, dict):
                                if not real_phone:
                                    for ik, iv in inner.items():
                                        if any(pk in str(ik).lower() for pk in priority_keys):
                                            candidate = normalize_iran_phone(str(iv))
                                            if candidate:
                                                real_phone = candidate
                                                break
                                if not global_user_id:
                                    for ik in ("global_user_id", "globalUserId", "userId", "id"):
                                        iv = inner.get(ik)
                                        if iv is not None and str(iv).strip().isdigit():
                                            global_user_id = str(iv).strip()
                                            break
                        except Exception:
                            pass
        except Exception:
            pass

    # ۴) جستجوی regex در کوکی user و localStorage (فقط در صورت نبودن شماره)
    if not real_phone:
        search_blob = f"{urllib.parse.unquote(raw_user_cookie)} {local_storage_str or ''}"
        matches = re.findall(r"(?:\+98|0098|98|0)?(9\d{9})\b", search_blob)
        if matches:
            real_phone = "0" + matches[0]

    # ۵) آخرین اولویت: شماره ارسالی از کلاینت (تا شماره ثابت/کش‌شده شماره واقعی را خراب نکند)
    if not real_phone:
        norm_provided = normalize_iran_phone(provided_phone)
        if norm_provided:
            real_phone = norm_provided

    now_ts = int(time.time())
    return {
        "phone_number": real_phone or (provided_phone if provided_phone and provided_phone != "unknown" else "نامشخص"),
        "global_user_id": global_user_id,
        "full_name": full_name,
        "has_access_token": bool(access_token),
        "has_refresh_token": bool(refresh_token),
        "access_exp": access_exp,
        "refresh_exp": refresh_exp,
        "access_expired": bool(access_exp and access_exp <= now_ts + 30),
        "refresh_valid": bool(refresh_token and (refresh_exp == 0 or refresh_exp > now_ts + 60)),
    }


def extract_phone_from_session(
    local_storage_str: str, cookies_str: str = "", provided_phone: str = "unknown"
) -> str:
    ident = extract_tapsi_identity_from_session(local_storage_str, cookies_str, provided_phone)
    return ident.get("phone_number") or "نامشخص"


def extract_queries_from_input(raw_text: str) -> list:
    """استخراج خودکار کلیدهای لایسنس تپسی، شماره‌های موبایل و کدهای همکار از متن یا فایل."""
    if not raw_text:
        return []
    found = []
    seen = set()

    for m in re.findall(r"TAPSI-[A-Za-z0-9]{4,16}-[A-Za-z0-9]{4,16}", raw_text, flags=re.IGNORECASE):
        norm = normalize_license_key(m)
        if norm not in seen:
            seen.add(norm)
            found.append(norm)

    for m in re.findall(r"SUB-[A-Za-z0-9]{4,12}", raw_text, flags=re.IGNORECASE):
        up = m.upper()
        if up not in seen:
            seen.add(up)
            found.append(up)

    for m in re.findall(r"(?:\+98|0098|98|0)?9\d{9}", raw_text):
        p = normalize_iran_phone(m)
        if p and p not in seen:
            seen.add(p)
            found.append(p)

    if not found:
        for line in raw_text.splitlines():
            token = line.strip()
            if token and token not in seen:
                seen.add(token)
                found.append(token)
    return found


def count_tapsi_licenses() -> int:
    """شمارش فوق‌سریع تعداد لایسنس‌ها با SELECT COUNT(*) در PostgreSQL."""
    if not get_pg_pool():
        return 0
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute("SELECT COUNT(*) FROM tapsi_licenses")
                row = cur.fetchone()
                return int(row[0] or 0) if row else 0
    except Exception as e:
        logger.error(f"Error counting tapsi licenses: {e}")
        return 0


def fetch_all_tapsi_records(include_session: bool = True, limit: int = None, offset: int = 0) -> list:
    """خواندن رکوردها از PostgreSQL؛ وقتی include_session=False باشد ستون‌های حجیم اصلاً از دیتابیس خوانده نمی‌شوند."""
    if not get_pg_pool():
        return []
    cols = (
        "license_key, phone_number, partner_code, partner_name, cookies, local_storage, "
        "storage_keys_count, discounts_info, total_discounts, discount_status, "
        "food_count, cab_count, market_count, created_at, extra_data"
        if include_session
        else "license_key, phone_number, partner_code, partner_name, "
        "storage_keys_count, discounts_info, total_discounts, discount_status, "
        "food_count, cab_count, market_count, created_at, extra_data"
    )
    sql = f"SELECT {cols} FROM tapsi_licenses ORDER BY created_at DESC, license_key ASC"
    params = []
    if limit is not None and int(limit) > 0:
        sql += " LIMIT %s OFFSET %s"
        params.extend([int(limit), max(0, int(offset or 0))])
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(sql, tuple(params))
                return [_row_to_license_dict(r, include_session=include_session) for r in cur.fetchall()]
    except Exception as e:
        logger.error(f"Error fetching tapsi records: {e}")
        return []


def resolve_records_by_queries(queries: list, all_records: list = None, include_session: bool = True):
    """جستجوی ایندکس‌شده و فوق‌سریع کلیدهای لایسنس، شماره‌های موبایل و کدهای همکار در PostgreSQL."""
    matched = []
    matched_keys = set()
    not_found = []

    clean_queries = [(q or "").strip() for q in queries if (q or "").strip()]
    if not clean_queries:
        return [], []

    if all_records is None and get_pg_pool():
        lic_cands = []
        phone_cands = []
        partner_cands = []
        for q in clean_queries:
            q_up = normalize_license_key(q)
            if q.upper().startswith("TAPSI-"):
                lic_cands.extend([q_up, q, q.upper()])
            else:
                ph = normalize_iran_phone(q)
                if ph:
                    phone_cands.append(ph)
                else:
                    partner_cands.append(q.upper())

        cols = (
            "license_key, phone_number, partner_code, partner_name, cookies, local_storage, "
            "storage_keys_count, discounts_info, total_discounts, discount_status, "
            "food_count, cab_count, market_count, created_at, extra_data"
            if include_session
            else "license_key, phone_number, partner_code, partner_name, "
            "storage_keys_count, discounts_info, total_discounts, discount_status, "
            "food_count, cab_count, market_count, created_at, extra_data"
        )

        by_lic = {}
        by_phone = {}
        by_partner = {}
        try:
            with pg_conn() as conn:
                with conn.cursor() as cur:
                    if lic_cands:
                        cur.execute(
                            f"SELECT {cols} FROM tapsi_licenses WHERE license_key = ANY(%s)",
                            (list(set(lic_cands)),),
                        )
                        for r in cur.fetchall():
                            rec = _row_to_license_dict(r, include_session=include_session)
                            by_lic[(rec.get("license_key") or "").upper()] = rec
                    if phone_cands:
                        cur.execute(
                            f"SELECT {cols} FROM tapsi_licenses WHERE phone_number = ANY(%s)",
                            (list(set(phone_cands)),),
                        )
                        for r in cur.fetchall():
                            rec = _row_to_license_dict(r, include_session=include_session)
                            ph = normalize_iran_phone(rec.get("phone_number") or "")
                            if ph:
                                by_phone.setdefault(ph, []).append(rec)
                    if partner_cands:
                        cur.execute(
                            f"SELECT {cols} FROM tapsi_licenses WHERE partner_code = ANY(%s)",
                            (list(set(partner_cands)),),
                        )
                        for r in cur.fetchall():
                            rec = _row_to_license_dict(r, include_session=include_session)
                            pc = (rec.get("partner_code") or "").upper()
                            if pc:
                                by_partner.setdefault(pc, []).append(rec)
        except Exception as e:
            logger.error(f"Error resolving queries in PostgreSQL: {e}")
            return [], clean_queries

        for q_clean in clean_queries:
            q_up = normalize_license_key(q_clean).upper()
            q_phone = normalize_iran_phone(q_clean)
            hits = []
            if q_up in by_lic:
                hits = [by_lic[q_up]]
            elif q_clean.upper() in by_lic:
                hits = [by_lic[q_clean.upper()]]
            elif q_phone and q_phone in by_phone:
                hits = by_phone[q_phone]
            elif q_clean.upper() in by_partner:
                hits = by_partner[q_clean.upper()]

            if not hits:
                not_found.append(q_clean)
            else:
                for r in hits:
                    rk = (r.get("license_key") or "").upper()
                    if rk and rk not in matched_keys:
                        matched_keys.add(rk)
                        matched.append(r)
        return matched, not_found

    if all_records is None:
        return [], clean_queries

    by_lic = {}
    by_phone = {}
    by_partner = {}
    for r in all_records:
        lk = (r.get("license_key") or "").upper()
        if lk:
            by_lic[lk] = r
        ph = normalize_iran_phone(r.get("phone_number") or "")
        if ph:
            by_phone.setdefault(ph, []).append(r)
        pc = (r.get("partner_code") or "").upper()
        if pc:
            by_partner.setdefault(pc, []).append(r)

    for q_clean in clean_queries:
        q_up = normalize_license_key(q_clean).upper()
        q_phone = normalize_iran_phone(q_clean)
        hits = []
        if q_up in by_lic:
            hits = [by_lic[q_up]]
        elif q_phone and q_phone in by_phone:
            hits = by_phone[q_phone]
        elif q_clean.upper() in by_partner:
            hits = by_partner[q_clean.upper()]

        if not hits:
            not_found.append(q_clean)
        else:
            for r in hits:
                rk = (r.get("license_key") or "").upper()
                if rk and rk not in matched_keys:
                    matched_keys.add(rk)
                    matched.append(r)

    return matched, not_found


# ======================== استخراج هوشمند احراز هویت و چکر تخفیف تپسی ========================
def _parse_cookie_pairs(cookies_str: str) -> dict:
    """استخراج دیکشنری کوکی‌ها از رشته خام Cookie یا JSON."""
    jar = {}
    raw = (cookies_str or "").strip()
    if not raw or raw.lower() == "empty":
        return jar

    if raw.startswith("{") or raw.startswith("["):
        try:
            obj = json.loads(raw)
            if isinstance(obj, list):
                for item in obj:
                    if isinstance(item, dict) and item.get("name"):
                        jar[str(item["name"]).strip()] = str(item.get("value", "")).strip()
                if jar:
                    return jar
            elif isinstance(obj, dict):
                for k, v in obj.items():
                    if isinstance(v, (str, int, float)):
                        jar[str(k).strip()] = str(v).strip()
                if jar:
                    return jar
        except Exception:
            pass

    for chunk in re.split(r"[;\r\n]+", raw):
        part = chunk.strip()
        if not part or "=" not in part:
            continue
        k, v = part.split("=", 1)
        k = k.strip()
        v = v.strip()
        if k and k.lower() not in ("path", "domain", "expires", "max-age", "samesite", "secure", "httponly"):
            jar[k] = v
    return jar


def _extract_token_from_local_storage(local_storage_str: str) -> str:
    """جستجوی بازگشتی برای accessToken در LocalStorage."""
    raw = (local_storage_str or "").strip()
    if not raw or raw == "{}":
        return ""

    candidates = []

    def walk(obj, depth=0):
        if depth > 5 or obj is None:
            return
        if isinstance(obj, dict):
            for k, v in obj.items():
                kl = str(k).lower()
                if isinstance(v, str):
                    vs = v.strip()
                    if any(tk in kl for tk in ("accesstoken", "access_token", "id_token", "tapsi_token", "token")):
                        if 20 <= len(vs) <= 4096 and not vs.startswith("{") and not vs.startswith("["):
                            priority = 0 if "access" in kl else 1
                            candidates.append((priority, vs))
                    if (vs.startswith("{") and vs.endswith("}")) or (vs.startswith("[") and vs.endswith("]")):
                        try:
                            walk(json.loads(vs), depth + 1)
                        except Exception:
                            pass
                elif isinstance(v, (dict, list)):
                    walk(v, depth + 1)
        elif isinstance(obj, list):
            for item in obj[:30]:
                walk(item, depth + 1)

    try:
        parsed = json.loads(raw)
        walk(parsed)
    except Exception:
        pass

    if candidates:
        candidates.sort(key=lambda x: x[0])
        return candidates[0][1]
    return ""


def _extract_refresh_token_from_local_storage(local_storage_str: str) -> str:
    raw = (local_storage_str or "").strip()
    if not raw or raw == "{}":
        return ""
    found = []

    def walk(obj, depth=0):
        if depth > 5 or obj is None or found:
            return
        if isinstance(obj, dict):
            for k, v in obj.items():
                kl = str(k).lower()
                if isinstance(v, str):
                    vs = v.strip()
                    if any(rk in kl for rk in ("refreshtoken", "refresh_token", "tapsi_refresh_token")):
                        if 20 <= len(vs) <= 4096 and not vs.startswith(("{", "[")):
                            found.append(vs)
                            return
                    if (vs.startswith("{") and vs.endswith("}")) or (vs.startswith("[") and vs.endswith("]")):
                        try:
                            walk(json.loads(vs), depth + 1)
                        except Exception:
                            pass
                elif isinstance(v, (dict, list)):
                    walk(v, depth + 1)
        elif isinstance(obj, list):
            for item in obj[:30]:
                walk(item, depth + 1)

    try:
        walk(json.loads(raw))
    except Exception:
        pass
    return found[0] if found else ""


def _build_updated_cookies_string(cookies_str: str, new_access: str = "", new_refresh: str = "") -> str:
    """به‌روزرسانی accessToken و refreshToken داخل رشته کوکی با حفظ فرمت و سایر کوکی‌ها."""
    jar = _parse_cookie_pairs(cookies_str)
    if new_access:
        jar["accessToken"] = new_access
    if new_refresh:
        jar["refreshToken"] = new_refresh
    return "; ".join(f"{k}={v}" for k, v in jar.items() if k and v is not None)


def extract_tapsi_auth_from_session(cookies_str: str, local_storage_str: str = "") -> dict:
    """ساخت هدر Cookie و استخراج توکن معتبر OIDC (و refreshToken) برای API مرکز تخفیف تپسی."""
    jar = _parse_cookie_pairs(cookies_str)
    access_token = ""
    refresh_token = ""

    for k, v in jar.items():
        kl = k.lower()
        if kl in ("accesstoken", "access_token", "tapsi_access_token") and _is_valid_tapsi_oidc_jwt(v):
            access_token = v
        elif kl in ("refreshtoken", "refresh_token", "tapsi_refresh_token"):
            pl = _decode_jwt_payload(v)
            if not pl or "cerberus.membership" not in str(pl.get("iss") or "").lower():
                refresh_token = v

    if not access_token:
        ls_tok = _extract_token_from_local_storage(local_storage_str)
        if ls_tok and _is_valid_tapsi_oidc_jwt(ls_tok):
            access_token = ls_tok
            jar["accessToken"] = access_token

    if not refresh_token:
        ls_rt = _extract_refresh_token_from_local_storage(local_storage_str)
        if ls_rt:
            refresh_token = ls_rt
            jar["refreshToken"] = refresh_token

    # حذف کوکی‌های اشتباه cerberus (token / tokenMS) از هدر ارسالی به superApp در صورت وجود accessToken
    send_jar = dict(jar)
    if access_token:
        for bad_k in ("token", "tokenMS"):
            if bad_k in send_jar:
                pl = _decode_jwt_payload(send_jar[bad_k])
                if "cerberus.membership" in str(pl.get("iss") or "").lower():
                    send_jar.pop(bad_k, None)

    now_ts = int(time.time())
    access_pl = _decode_jwt_payload(access_token) if access_token else {}
    refresh_pl = _decode_jwt_payload(refresh_token) if refresh_token else {}
    access_exp = safe_int(access_pl.get("exp"), 0)
    refresh_exp = safe_int(refresh_pl.get("exp"), 0)

    cookie_header = "; ".join(f"{k}={v}" for k, v in send_jar.items() if k and v is not None)
    return {
        "cookie_header": cookie_header,
        "access_token": access_token,
        "refresh_token": refresh_token,
        "access_expired": bool(access_exp and access_exp <= now_ts + 30),
        "refresh_valid": bool(refresh_token and (refresh_exp == 0 or refresh_exp > now_ts + 60)),
        "cookies_count": len(send_jar),
    }


def _record_request_log(method: str, url: str, status: int, latency_ms: int, proxy_url: str, note: str = ""):
    short_path = urllib.parse.urlparse(url).path or url
    ts = datetime.now().strftime("%H:%M:%S")
    p_masked = mask_proxy_url(proxy_url)
    entry = f"[{ts}] {method} {short_path} -> HTTP {status} ({latency_ms}ms) | {p_masked}" + (
        f" | {note}" if note else ""
    )
    REQUEST_LOG_BUFFER.appendleft(entry)
    logger.info(f"🌐 {entry}")


_MAX_POOLED_HTTP_CLIENTS = 24


async def _get_pooled_async_client(clients_pool: dict, proxy_url: str, timeout: int):
    import httpx

    key = (proxy_url or "", int(timeout))
    client = clients_pool.get(key)
    if client is not None:
        return client
    if len(clients_pool) >= _MAX_POOLED_HTTP_CLIENTS:
        return None
    t_obj = httpx.Timeout(float(timeout), connect=min(float(timeout), 4.0))
    limits = httpx.Limits(max_connections=40, max_keepalive_connections=20, keepalive_expiry=25.0)
    stateless_jar = http.cookiejar.CookieJar(
        policy=http.cookiejar.DefaultCookiePolicy(allowed_domains=[])
    )
    kwargs = {
        "timeout": t_obj,
        "verify": False,
        "follow_redirects": True,
        "limits": limits,
        "cookies": stateless_jar,
    }
    if proxy_url:
        try:
            client = httpx.AsyncClient(proxy=proxy_url, **kwargs)
        except TypeError:
            client = httpx.AsyncClient(proxies=proxy_url, **kwargs)
    else:
        client = httpx.AsyncClient(**kwargs)
    clients_pool[key] = client
    return client


def _sync_http_json_request(
    url: str,
    method: str = "GET",
    headers: dict = None,
    body_dict: dict = None,
    timeout: int = 8,
    proxy_url: str = "",
):
    req_headers = {
        "User-Agent": (
            "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Content-Type": "application/json",
        "Origin": "https://app.tapsi.cab",
        "Referer": "https://app.tapsi.cab/discount-center/",
        "x-agent": "v2.2|passenger|WEB|9.6.1||10|||||||||||||||",
    }
    if headers:
        req_headers.update(headers)

    data_bytes = json.dumps(body_dict).encode("utf-8") if body_dict is not None else None
    req = urllib.request.Request(url, data=data_bytes, headers=req_headers, method=method.upper())
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE

    handlers = [urllib.request.HTTPSHandler(context=ctx)]
    if proxy_url and not proxy_url.lower().startswith("socks"):
        handlers.append(urllib.request.ProxyHandler({"http": proxy_url, "https": proxy_url}))
    opener = urllib.request.build_opener(*handlers)

    start_ts = time.monotonic()
    try:
        with opener.open(req, timeout=timeout) as resp:
            status = resp.getcode()
            raw = resp.read().decode("utf-8", errors="ignore")
            ms = int((time.monotonic() - start_ts) * 1000)
            try:
                js = json.loads(raw)
                if not isinstance(js, dict):
                    js = {"data": js}
            except Exception:
                js = {}
            _record_request_log(method, url, status, ms, proxy_url, note="OK")
            return status, js, ""
    except urllib.error.HTTPError as e:
        ms = int((time.monotonic() - start_ts) * 1000)
        raw = ""
        try:
            raw = e.read().decode("utf-8", errors="ignore")
        except Exception:
            pass
        try:
            js = json.loads(raw) if raw else {}
        except Exception:
            js = {}
        err_msg = f"HTTP {e.code}: {raw.strip().replace(chr(10), ' ')[:60]}"
        _record_request_log(method, url, e.code, ms, proxy_url, note=err_msg[:70])
        return e.code, js, err_msg
    except Exception as e:
        ms = int((time.monotonic() - start_ts) * 1000)
        err_s = str(e)
        _record_request_log(method, url, 0, ms, proxy_url, note=err_s[:80])
        return 0, {}, err_s


async def _async_http_json_request(
    url: str,
    method: str = "GET",
    headers: dict = None,
    body_dict: dict = None,
    timeout: int = 8,
    proxy_url: str = "",
    clients_pool: dict = None,
):
    """درخواست غیرمسدودکننده و پرسرعت HTTP با اتصال پایدار (Keep-Alive Pool)."""
    req_headers = {
        "User-Agent": (
            "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Content-Type": "application/json",
        "Origin": "https://app.tapsi.cab",
        "Referer": "https://app.tapsi.cab/discount-center/",
        "x-agent": "v2.2|passenger|WEB|9.6.1||10|||||||||||||||",
    }
    if headers:
        req_headers.update(headers)

    start_ts = time.monotonic()
    try:
        import httpx

        owned_client = None
        client = None
        if clients_pool is not None:
            client = await _get_pooled_async_client(clients_pool, proxy_url, timeout)
        if client is None:
            t_obj = httpx.Timeout(float(timeout), connect=min(float(timeout), 4.0))
            stateless_jar = http.cookiejar.CookieJar(
                policy=http.cookiejar.DefaultCookiePolicy(allowed_domains=[])
            )
            kwargs = {
                "timeout": t_obj,
                "verify": False,
                "follow_redirects": True,
                "cookies": stateless_jar,
            }
            if proxy_url:
                try:
                    owned_client = httpx.AsyncClient(proxy=proxy_url, **kwargs)
                except TypeError:
                    owned_client = httpx.AsyncClient(proxies=proxy_url, **kwargs)
            else:
                owned_client = httpx.AsyncClient(**kwargs)
            client = owned_client

        try:
            if method.upper() == "POST":
                resp = await client.post(url, headers=req_headers, json=body_dict)
            else:
                resp = await client.get(url, headers=req_headers)
            ms = int((time.monotonic() - start_ts) * 1000)
            raw_snip = (resp.text or "").strip().replace("\n", " ")[:120]
            try:
                js = resp.json()
                if not isinstance(js, dict):
                    js = {"data": js}
            except Exception:
                js = {}
            err_msg = "" if resp.status_code == 200 else f"HTTP {resp.status_code}: {raw_snip[:60]}"
            _record_request_log(
                method, url, resp.status_code, ms, proxy_url, note=(err_msg[:70] if err_msg else "OK")
            )
            return resp.status_code, js, err_msg
        finally:
            if owned_client is not None:
                await owned_client.aclose()
    except ImportError:
        loop = asyncio.get_running_loop()
        return await loop.run_in_executor(
            HTTP_EXECUTOR, _sync_http_json_request, url, method, headers, body_dict, timeout, proxy_url
        )
    except Exception as e:
        ms = int((time.monotonic() - start_ts) * 1000)
        err_s = str(e)
        _record_request_log(method, url, 0, ms, proxy_url, note=err_s[:80])
        return 0, {}, err_s


async def _async_test_proxy(proxy_url: str, timeout: int = 8) -> dict:
    start = time.monotonic()
    status, _, err = await _async_http_json_request(
        TAPSI_OPENID_TEST_URL, method="GET", timeout=timeout, proxy_url=proxy_url
    )
    ms = int((time.monotonic() - start) * 1000)
    ok = status == 200
    return {
        "ok": ok,
        "status": status,
        "latency_ms": ms,
        "proxy": mask_proxy_url(proxy_url),
        "error": err if not ok else "",
    }


def parse_tapsi_discounts_payload(payload: dict) -> dict:
    """پارس کردن پاسخ رسمی https://api.tapsi.cab/api/v3/superApp/discountCenter/getDiscounts."""
    cat_map = dict(TAPSI_CATEGORY_LABELS)
    raw_cats = payload.get("categories") if isinstance(payload, dict) else []
    if isinstance(raw_cats, list):
        for c in raw_cats:
            if isinstance(c, dict) and c.get("key") and c.get("text"):
                cat_map[str(c["key"]).strip().upper()] = str(c["text"]).strip()

    raw_discounts = payload.get("discounts") if isinstance(payload, dict) else []
    if not isinstance(raw_discounts, list):
        raw_discounts = []

    parsed_items = []
    category_counts = {}
    food_count = 0
    cab_count = 0
    market_count = 0
    delivery_count = 0
    shop_count = 0
    other_count = 0
    expiring_count = 0

    for d in raw_discounts:
        if not isinstance(d, dict):
            continue
        cat_keys = [str(ck).strip().upper() for ck in (d.get("categoryKeys") or []) if ck]
        cat_names = [cat_map.get(ck, ck) for ck in cat_keys]
        title = str(d.get("title") or "").strip()
        description = str(d.get("description") or "").strip()
        coupon_code = str(d.get("couponCode") or d.get("code") or "").strip()
        d_type = str(d.get("type") or "COUPON").strip()
        status = str(d.get("status") or "").strip()
        expiring = bool(d.get("expiring", False))
        seen = bool(d.get("seen", False))
        d_id = str(d.get("id") or "").strip()

        if expiring:
            expiring_count += 1

        matched_primary = False
        if "FOOD" in cat_keys:
            food_count += 1
            matched_primary = True
        if "TAPSI_CAB" in cat_keys:
            cab_count += 1
            matched_primary = True
        if "MARKET" in cat_keys:
            market_count += 1
            matched_primary = True
        if "TAPSI_DELIVERY" in cat_keys:
            delivery_count += 1
            matched_primary = True
        if "SHOP" in cat_keys:
            shop_count += 1
            matched_primary = True
        if not matched_primary:
            other_count += 1

        for ck in cat_keys or ["OTHER"]:
            cname = cat_map.get(ck, ck)
            category_counts[cname] = category_counts.get(cname, 0) + 1

        parsed_items.append({
            "id": d_id,
            "title": title,
            "description": description,
            "coupon_code": coupon_code,
            "type": d_type,
            "status": status,
            "category_keys": cat_keys,
            "category_names": cat_names,
            "expiring": expiring,
            "seen": seen,
        })

    return {
        "total_discounts": len(parsed_items),
        "food_count": food_count,
        "cab_count": cab_count,
        "market_count": market_count,
        "delivery_count": delivery_count,
        "shop_count": shop_count,
        "other_count": other_count,
        "expiring_count": expiring_count,
        "category_counts": category_counts,
        "discounts": parsed_items,
    }


async def refresh_tapsi_access_token(
    cookies_str: str,
    refresh_token: str,
    timeout: int = 8,
    proxy_url: str = "",
    clients_pool: dict = None,
) -> dict:
    """تلاش برای تمدید خودکار accessToken با استفاده از refreshToken معتبر از طریق اندپوینت SSO تپسی."""
    if not refresh_token:
        return {"ok": False, "error": "no_refresh_token"}

    jar = _parse_cookie_pairs(cookies_str)
    jar["refreshToken"] = refresh_token
    cookie_header = "; ".join(f"{k}={v}" for k, v in jar.items() if k and v is not None)

    base_headers = {
        "User-Agent": (
            "Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/137.0.0.0 Mobile Safari/537.36"
        ),
        "Accept": "application/json, text/plain, */*",
        "Origin": "https://app.tapsi.cab",
        "Referer": "https://app.tapsi.cab/",
        "x-agent": "v2.2|passenger|WEB|9.6.1||10|||||||||||||||",
        "Cookie": cookie_header,
    }

    def _extract_tokens_from_response(resp_obj, resp_json: dict) -> tuple:
        new_acc = ""
        new_ref = ""
        # ۱) از بدنه JSON (شامل data یا سطح اول)
        sources = []
        if isinstance(resp_json, dict):
            sources.append(resp_json)
            if isinstance(resp_json.get("data"), dict):
                sources.append(resp_json["data"])
            if isinstance(resp_json.get("result"), dict):
                sources.append(resp_json["result"])
        for src in sources:
            for k in ("access_token", "accessToken", "token"):
                val = src.get(k)
                if isinstance(val, str) and _is_valid_tapsi_oidc_jwt(val):
                    new_acc = val.strip()
                    break
            for k in ("refresh_token", "refreshToken"):
                val = src.get(k)
                if isinstance(val, str) and len(val.strip()) > 20:
                    new_ref = val.strip()
                    break

        # ۲) از هدر Set-Cookie (در صورتی که تپسی توکن جدید را داخل کوکی برگرداند)
        if resp_obj is not None:
            try:
                set_cookies = resp_obj.headers.get_list("set-cookie")
            except Exception:
                sc = resp_obj.headers.get("set-cookie", "")
                set_cookies = [sc] if sc else []
            for sc in set_cookies:
                m_acc = re.search(r"(?:^|[,;\s])accessToken=([^;,\s]+)", sc)
                if m_acc and _is_valid_tapsi_oidc_jwt(m_acc.group(1)):
                    new_acc = m_acc.group(1).strip()
                m_ref = re.search(r"(?:^|[,;\s])refreshToken=([^;,\s]+)", sc)
                if m_ref and len(m_ref.group(1).strip()) > 20:
                    new_ref = m_ref.group(1).strip()
        return new_acc, new_ref

    attempts = [
        ("json", {"grant_type": "refresh_token", "refresh_token": refresh_token}),
        ("form", {"grant_type": "refresh_token", "refresh_token": refresh_token}),
        ("json", {"refreshToken": refresh_token}),
    ]

    last_err = ""
    try:
        import httpx

        owned_client = None
        client = None
        if clients_pool is not None:
            client = await _get_pooled_async_client(clients_pool, proxy_url, timeout)
        if client is None:
            t_obj = httpx.Timeout(float(timeout), connect=min(float(timeout), 4.0))
            stateless_jar = http.cookiejar.CookieJar(
                policy=http.cookiejar.DefaultCookiePolicy(allowed_domains=[])
            )
            kwargs = {
                "timeout": t_obj,
                "verify": False,
                "follow_redirects": True,
                "cookies": stateless_jar,
            }
            if proxy_url:
                try:
                    owned_client = httpx.AsyncClient(proxy=proxy_url, **kwargs)
                except TypeError:
                    owned_client = httpx.AsyncClient(proxies=proxy_url, **kwargs)
            else:
                owned_client = httpx.AsyncClient(**kwargs)
            client = owned_client

        try:
            for mode, body in attempts:
                hdrs = dict(base_headers)
                start_ts = time.monotonic()
                if mode == "form":
                    hdrs["Content-Type"] = "application/x-www-form-urlencoded"
                    resp = await client.post(TAPSI_TOKEN_URL, headers=hdrs, data=body)
                else:
                    hdrs["Content-Type"] = "application/json"
                    resp = await client.post(TAPSI_TOKEN_URL, headers=hdrs, json=body)
                ms = int((time.monotonic() - start_ts) * 1000)
                try:
                    js = resp.json()
                    if not isinstance(js, dict):
                        js = {}
                except Exception:
                    js = {}
                new_acc, new_ref = _extract_tokens_from_response(resp, js)
                _record_request_log(
                    "POST",
                    TAPSI_TOKEN_URL,
                    resp.status_code,
                    ms,
                    proxy_url,
                    note="REFRESH_OK" if new_acc else f"REFRESH_{resp.status_code} ({mode})",
                )
                if resp.status_code == 200 and new_acc:
                    return {
                        "ok": True,
                        "access_token": new_acc,
                        "refresh_token": new_ref or refresh_token,
                        "updated_cookies": _build_updated_cookies_string(
                            cookies_str, new_acc, new_ref or refresh_token
                        ),
                    }
                last_err = f"HTTP {resp.status_code}: {(resp.text or '').strip()[:80]}"
                # اگر 401/403 باشد ادامه دادن فرمت‌های دیگر فایده ندارد
                if resp.status_code in (401, 403):
                    break
        finally:
            if owned_client is not None:
                await owned_client.aclose()
    except Exception as e:
        last_err = str(e)

    return {"ok": False, "error": last_err or "refresh_failed"}


async def inspect_tapsi_account_discounts(
    cookies_str: str,
    local_storage_str: str = "",
    proxy_cfg: dict = None,
    clients_pool: dict = None,
    auto_refresh: bool = True,
) -> dict:
    """بررسی آنلاین مرکز تخفیف یک نشست تپسی با پشتیبانی از پروکسی چرخشی، Pool و تمدید خودکار refreshToken."""
    checked_at = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    auth = extract_tapsi_auth_from_session(cookies_str, local_storage_str)
    cookie_header = auth["cookie_header"]
    access_token = auth["access_token"]
    refresh_token = auth["refresh_token"]

    result = {
        "status": "unknown",
        "http_status": 0,
        "error": "",
        "checked_at": checked_at,
        "proxy_used": "اتصال مستقیم",
        "refreshed": False,
        "total_discounts": 0,
        "food_count": 0,
        "cab_count": 0,
        "market_count": 0,
        "delivery_count": 0,
        "shop_count": 0,
        "other_count": 0,
        "expiring_count": 0,
        "category_counts": {},
        "discounts": [],
    }

    if not cookie_header and not access_token and not refresh_token:
        result["status"] = "no_auth"
        result["error"] = "کوکی یا توکن نشست در رکورد یافت نشد"
        return result

    cfg = proxy_cfg if proxy_cfg is not None else await run_db(get_proxy_config)
    timeout = safe_int(cfg.get("timeout"), 8)
    fallback_direct = bool(cfg.get("fallback_direct", False))
    proxy_url = pick_proxy_for_request(cfg)
    result["proxy_used"] = mask_proxy_url(proxy_url)

    updated_cookies_str = ""

    # اگر accessToken از قبل منقضی است ولی refreshToken معتبر داریم، ابتدا تمدید کن
    if auto_refresh and (auth["access_expired"] or not access_token) and auth["refresh_valid"]:
        ref_res = await refresh_tapsi_access_token(
            cookies_str, refresh_token, timeout=timeout, proxy_url=proxy_url, clients_pool=clients_pool
        )
        if ref_res.get("ok"):
            access_token = ref_res["access_token"]
            updated_cookies_str = ref_res["updated_cookies"]
            new_auth = extract_tapsi_auth_from_session(updated_cookies_str, local_storage_str)
            cookie_header = new_auth["cookie_header"]
            result["refreshed"] = True
            result["_updated_cookies"] = updated_cookies_str

    headers = {}
    if cookie_header:
        headers["Cookie"] = cookie_header
    if access_token:
        headers["Authorization"] = f"Bearer {access_token}"

    async def do_call(hdrs: dict, p_url: str):
        return await _async_http_json_request(
            TAPSI_DISCOUNTS_URL,
            method="GET",
            headers=hdrs,
            timeout=timeout,
            proxy_url=p_url,
            clients_pool=clients_pool,
        )

    status, js, err = await do_call(headers, proxy_url)

    # اگر با پروکسی خطای شبکه/تایم‌اوت یا 403 خورد و پروکسی دیگری موجود است یک بار چرخش کن
    if status in (0, 403, 429, 502, 503) and proxy_url:
        if len(cfg.get("proxies") or []) > 1 and cfg.get("mode") == "rotate":
            alt_proxy = pick_proxy_for_request(cfg)
            if alt_proxy and alt_proxy != proxy_url:
                proxy_url = alt_proxy
                result["proxy_used"] = mask_proxy_url(proxy_url)
                status, js, err = await do_call(headers, proxy_url)

        if status in (0, 403, 502, 503) and fallback_direct:
            proxy_url = ""
            result["proxy_used"] = "اتصال مستقیم (Fallback)"
            status, js, err = await do_call(headers, "")

    # اگر 401 بود و هنوز تمدید نکرده‌ایم و refreshToken معتبر داریم، الان تمدید و دوباره تلاش کن
    if status == 401 and auto_refresh and not result["refreshed"] and auth["refresh_valid"]:
        ref_res = await refresh_tapsi_access_token(
            cookies_str, refresh_token, timeout=timeout, proxy_url=proxy_url, clients_pool=clients_pool
        )
        if ref_res.get("ok"):
            access_token = ref_res["access_token"]
            updated_cookies_str = ref_res["updated_cookies"]
            new_auth = extract_tapsi_auth_from_session(updated_cookies_str, local_storage_str)
            retry_headers = {"Authorization": f"Bearer {access_token}"}
            if new_auth["cookie_header"]:
                retry_headers["Cookie"] = new_auth["cookie_header"]
            status, js, err = await do_call(retry_headers, proxy_url)
            if status == 200:
                result["refreshed"] = True
                result["_updated_cookies"] = updated_cookies_str

    result["http_status"] = status
    if status == 200 and isinstance(js, dict) and ("discounts" in js or "categories" in js):
        parsed = parse_tapsi_discounts_payload(js)
        result.update(parsed)
        result["status"] = "ok"
        result["error"] = ""
    elif status in (401, 403):
        result["status"] = "expired" if status == 401 else "blocked_403"
        result["error"] = (
            "نشست منقضی یا غیرمجاز است (401)"
            if status == 401
            else "مسدودیت IP / آروان (403) - از پروکسی ایران استفاده کنید"
        )
    else:
        result["status"] = "error"
        result["error"] = err or f"HTTP {status}"

    return result


# ======================== مرتب‌سازی، فیلتر و گزارش‌سازی تخفیف‌ها ========================
def sort_records_by_discounts(records: list) -> list:
    return sorted(
        records,
        key=lambda r: (
            safe_int((r.get("discounts_info") or {}).get("total_discounts"), 0),
            safe_int((r.get("discounts_info") or {}).get("food_count"), 0),
            safe_int((r.get("discounts_info") or {}).get("cab_count"), 0),
            r.get("created_at", ""),
        ),
        reverse=True,
    )


def filter_records_by_mode(records: list, mode: str) -> list:
    if mode == "with_discounts":
        return [r for r in records if safe_int((r.get("discounts_info") or {}).get("total_discounts"), 0) > 0]
    if mode == "food":
        return [r for r in records if safe_int((r.get("discounts_info") or {}).get("food_count"), 0) > 0]
    if mode == "cab":
        return [r for r in records if safe_int((r.get("discounts_info") or {}).get("cab_count"), 0) > 0]
    if mode == "market":
        return [r for r in records if safe_int((r.get("discounts_info") or {}).get("market_count"), 0) > 0]
    if mode == "expired":
        return [r for r in records if (r.get("discounts_info") or {}).get("status") == "expired"]
    return list(records)


def filter_discounts_by_mode(discounts: list, mode: str) -> list:
    if mode == "food":
        return [d for d in discounts if "FOOD" in (d.get("category_keys") or [])]
    if mode == "cab":
        return [d for d in discounts if "TAPSI_CAB" in (d.get("category_keys") or [])]
    if mode == "market":
        return [d for d in discounts if "MARKET" in (d.get("category_keys") or [])]
    return list(discounts)


def compute_discounts_summary(records: list) -> dict:
    total = len(records)
    checked = 0
    ok_cnt = 0
    with_discounts = 0
    total_discounts = 0
    food_accounts = 0
    cab_accounts = 0
    market_accounts = 0
    expired_cnt = 0
    blocked_cnt = 0
    error_cnt = 0

    for r in records:
        di = r.get("discounts_info")
        if not isinstance(di, dict):
            continue
        checked += 1
        st = di.get("status", "")
        if st == "ok":
            ok_cnt += 1
            td = safe_int(di.get("total_discounts"), 0)
            total_discounts += td
            if td > 0:
                with_discounts += 1
            if safe_int(di.get("food_count"), 0) > 0:
                food_accounts += 1
            if safe_int(di.get("cab_count"), 0) > 0:
                cab_accounts += 1
            if safe_int(di.get("market_count"), 0) > 0:
                market_accounts += 1
        elif st == "expired":
            expired_cnt += 1
        elif st == "blocked_403":
            blocked_cnt += 1
        else:
            error_cnt += 1

    return {
        "total": total,
        "checked": checked,
        "ok": ok_cnt,
        "with_discounts": with_discounts,
        "total_discounts": total_discounts,
        "food_accounts": food_accounts,
        "cab_accounts": cab_accounts,
        "market_accounts": market_accounts,
        "expired": expired_cnt,
        "blocked": blocked_cnt,
        "errors": error_cnt,
    }


def format_single_account_discounts_html(record: dict) -> str:
    lic = record.get("license_key", "-")
    phone = record.get("phone_number", "نامشخص")
    di = record.get("discounts_info") or {}
    st = di.get("status", "unknown")
    checked_at = di.get("checked_at", "-")
    proxy_used = di.get("proxy_used", "-")

    status_map = {
        "ok": "🟢 سالم",
        "expired": "🔴 منقضی (401)",
        "blocked_403": "🟠 مسدودیت IP (403)",
        "no_auth": "⚪️ بدون کوکی/توکن",
        "error": "⚠️ خطا در اتصال",
    }
    st_label = status_map.get(st, st)

    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        "🎟 <b>نتیجه بررسی تخفیف‌های تپسی</b>",
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"📱 شماره: <code>{esc(phone)}</code>",
        f"🔑 لایسنس: <code>{esc(lic)}</code>",
        f"📡 وضعیت نشست: <b>{esc(st_label)}</b>",
        f"🛡 مسیر اتصال: <code>{esc(proxy_used)}</code>",
        f"🕒 زمان بررسی: <code>{esc(checked_at)}</code>",
    ]
    if di.get("error"):
        lines.append(f"⚠️ خطا: <code>{esc(di['error'])}</code>")

    discounts = di.get("discounts") or []
    lines.append(f"\n🎁 تعداد تخفیف فعال: <b>{len(discounts)}</b>")
    if discounts:
        lines.append("──────────────────────")
        for idx, d in enumerate(discounts[:15], start=1):
            cats = "، ".join(d.get("category_names") or ["عمومی"])
            code = d.get("coupon_code") or "-"
            desc = d.get("description") or ""
            exp_tag = " ⏳" if d.get("expiring") else ""
            lines.append(
                f"{idx}. <b>[{esc(cats)}]</b>{exp_tag} {esc(d.get('title', ''))}\n"
                f"   🏷 کد: <code>{esc(code)}</code>"
                + (f" | {esc(desc)}" if desc else "")
            )
    return "\n".join(lines)


def build_summary_html(records: list, heading: str, not_found: list = None) -> str:
    s = compute_discounts_summary(records)
    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"🎟 <b>{esc(heading)}</b>",
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"🗂 کل رکوردها: <code>{s['total']}</code> (بررسی‌شده: <code>{s['checked']}</code>)",
        f"🟢 نشست سالم: <code>{s['ok']}</code> | 🔴 منقضی: <code>{s['expired']}</code>",
    ]
    if s["blocked"] or s["errors"]:
        lines.append(f"🟠 بلاک ۴۰۳: <code>{s['blocked']}</code> | ⚠️ خطای شبکه: <code>{s['errors']}</code>")
    lines.extend([
        "──────────────────────",
        f"🎁 اکانت‌های تخفیف‌دار: <b>{s['with_discounts']}</b> (مجموع <b>{s['total_discounts']}</b> کد)",
        f"🍔 تخفیف غذا: <code>{s['food_accounts']}</code> | 🚕 خودرو: <code>{s['cab_accounts']}</code> | 🛒 مارکت: <code>{s['market_accounts']}</code>",
    ])
    if not_found:
        lines.append(f"❓ یافت‌نشده در دیتابیس: <code>{len(not_found)}</code>")
    return "\n".join(lines)


def build_inline_discounts_list_html(records: list, mode: str = "with_discounts", limit: int = 15) -> str:
    filtered = sort_records_by_discounts(filter_records_by_mode(records, mode))
    mode_titles = {
        "with_discounts": "اکانت‌های دارای تخفیف فعال",
        "food": "اکانت‌های دارای تخفیف تپسی فود",
        "cab": "اکانت‌های دارای تخفیف سفر (خودرو)",
        "market": "اکانت‌های دارای تخفیف سوپرمارکت",
    }
    title = mode_titles.get(mode, "لیست تخفیف‌ها")

    if not filtered:
        return f"📭 هیچ رکوردی برای <b>{esc(title)}</b> یافت نشد."

    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"🎁 <b>{esc(title)}</b> ({min(len(filtered), limit)} از {len(filtered)})",
        "━━━━━━━━━━━━━━━━━━━━━━\n",
    ]
    for idx, r in enumerate(filtered[:limit], start=1):
        lic = r.get("license_key", "-")
        phone = r.get("phone_number", "نامشخص")
        di = r.get("discounts_info") or {}
        d_list = filter_discounts_by_mode(di.get("discounts") or [], mode)
        lines.append(f"<b>{idx}.</b> 📱 <code>{esc(phone)}</code> | 🔑 <code>{esc(lic)}</code> (<b>{len(d_list)}</b> کد)")
        for d in d_list[:3]:
            cats = "، ".join(d.get("category_names") or [])
            code = d.get("coupon_code") or "-"
            short_title = (d.get("title") or "")[:90]
            lines.append(f"   • [{esc(cats)}] <code>{esc(code)}</code> — {esc(short_title)}")
        if len(d_list) > 3:
            lines.append(f"   <i>... و {len(d_list) - 3} تخفیف دیگر</i>")
    if len(filtered) > limit:
        lines.append(f"\n💡 <i>برای مشاهده کامل همه {len(filtered)} اکانت، فایل TXT یا CSV را دریافت کنید.</i>")
    return "\n".join(lines)


def build_discounts_txt_report(records: list, mode: str = "with_discounts", title_prefix: str = "", not_found: list = None) -> str:
    filtered = sort_records_by_discounts(filter_records_by_mode(records, mode))
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    lines = [
        "=" * 55,
        f"  گزارش تخفیف‌های تپسی ({title_prefix or mode})",
        f"  تاریخ: {now_str} | تعداد رکورد: {len(filtered)}",
        "=" * 55,
        "",
    ]
    for idx, r in enumerate(filtered, start=1):
        lic = r.get("license_key", "-")
        phone = r.get("phone_number", "نامشخص")
        pname = r.get("partner_name", "-")
        di = r.get("discounts_info") or {}
        d_list = filter_discounts_by_mode(di.get("discounts") or [], mode)
        lines.append(f"[{idx}] شماره: {phone} | لایسنس: {lic} | همکار: {pname} | وضعیت: {di.get('status', '-')} | تعداد تخفیف: {len(d_list)}")
        for j, d in enumerate(d_list, start=1):
            cats = ", ".join(d.get("category_names") or ["عمومی"])
            code = d.get("coupon_code") or "-"
            desc = d.get("description") or ""
            exp = " [در حال انقضا]" if d.get("expiring") else ""
            lines.append(f"    ({j}) [{cats}] کد: {code}{exp}")
            lines.append(f"        عنوان: {d.get('title', '')}")
            if desc:
                lines.append(f"        توضیح: {desc}")
        lines.append("-" * 55)

    if not_found:
        lines.append("\nموارد یافت‌نشده در دیتابیس:")
        for nf in not_found:
            lines.append(f" - {nf}")
    return "\n".join(lines)


def build_discounts_csv_bytes(records: list, mode: str = "all") -> bytes:
    filtered = sort_records_by_discounts(filter_records_by_mode(records, mode))
    output = io.StringIO()
    writer = csv.writer(output)
    writer.writerow([
        "ردیف",
        "شماره موبایل",
        "کلید لایسنس",
        "همکار",
        "وضعیت نشست",
        "تعداد کل تخفیف",
        "تخفیف غذا",
        "تخفیف خودرو",
        "تخفیف مارکت",
        "کدهای تخفیف",
        "خلاصه عناوین",
        "زمان بررسی",
    ])
    for idx, r in enumerate(filtered, start=1):
        di = r.get("discounts_info") or {}
        d_list = di.get("discounts") or []
        codes = " | ".join(d.get("coupon_code", "") for d in d_list if d.get("coupon_code"))
        titles = " | ".join(
            f"[{','.join(d.get('category_names') or [])}] {d.get('title', '')}" for d in d_list
        )
        writer.writerow([
            idx,
            r.get("phone_number", "نامشخص"),
            r.get("license_key", ""),
            r.get("partner_name", "-"),
            di.get("status", "بررسی‌نشده"),
            safe_int(di.get("total_discounts"), 0),
            safe_int(di.get("food_count"), 0),
            safe_int(di.get("cab_count"), 0),
            safe_int(di.get("market_count"), 0),
            codes,
            titles,
            di.get("checked_at", "-"),
        ])
    return output.getvalue().encode("utf-8-sig")


def build_discounts_json_bytes(records: list, mode: str = "all", not_found: list = None) -> bytes:
    filtered = sort_records_by_discounts(filter_records_by_mode(records, mode))
    payload = {
        "generated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "count": len(filtered),
        "not_found": not_found or [],
        "records": [
            {
                "license_key": r.get("license_key"),
                "phone_number": r.get("phone_number"),
                "partner_name": r.get("partner_name"),
                "partner_code": r.get("partner_code"),
                "discounts_info": r.get("discounts_info") or {},
            }
            for r in filtered
        ],
    }
    return json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")


def build_license_keys_txt(records: list, mode: str = "with_discounts") -> str:
    filtered = sort_records_by_discounts(filter_records_by_mode(records, mode))
    keys = [r.get("license_key", "") for r in filtered if r.get("license_key")]
    return "\n".join(keys) if keys else "موردی یافت نشد."


def build_scan_logs_txt(records: list, title: str, not_found: list = None) -> str:
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    s = compute_discounts_summary(records)
    lines = [
        "=" * 60,
        f"  فایل لاگ کامل اسکن تخفیف‌های تپسی - {title}",
        f"  تاریخ: {now_str}",
        f"  کل: {s['total']} | سالم: {s['ok']} | تخفیف‌دار: {s['with_discounts']} ({s['total_discounts']} کد) | منقضی: {s['expired']} | بلاک 403: {s['blocked']} | خطا: {s['errors']}",
        "=" * 60,
        "",
        "--- جزئیات هر اکانت ---",
    ]
    for idx, r in enumerate(records, start=1):
        di = r.get("discounts_info") or {}
        lic = r.get("license_key", "-")
        phone = r.get("phone_number", "نامشخص")
        st = di.get("status", "-")
        http_code = di.get("http_status", 0)
        td = safe_int(di.get("total_discounts"), 0)
        proxy_used = di.get("proxy_used", "-")
        err = di.get("error", "")
        codes = ", ".join(d.get("coupon_code", "") for d in (di.get("discounts") or []) if d.get("coupon_code"))
        lines.append(
            f"[{idx}] {phone} | {lic} | status={st} (HTTP {http_code}) | discounts={td} | proxy={proxy_used}"
            + (f" | codes=[{codes}]" if codes else "")
            + (f" | err={err}" if err else "")
        )

    if not_found:
        lines.append("\n--- موارد یافت‌نشده ---")
        for nf in not_found:
            lines.append(f" - {nf}")

    if REQUEST_LOG_BUFFER:
        lines.append("\n--- آخرین لاگ درخواست‌های شبکه ---")
        for entry in list(REQUEST_LOG_BUFFER):
            lines.append(entry)
    return "\n".join(lines)


def get_request_logs_html() -> str:
    if not REQUEST_LOG_BUFFER:
        return "📜 هنوز هیچ درخواست شبکه‌ای ثبت نشده است."
    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"📜 <b>آخرین لاگ درخواست‌های تپسی ({len(REQUEST_LOG_BUFFER)} مورد)</b>",
        "━━━━━━━━━━━━━━━━━━━━━━",
    ]
    for entry in list(REQUEST_LOG_BUFFER)[:25]:
        lines.append(f"<code>{esc(entry)}</code>")
    return "\n".join(lines)


# ======================== موتور اسکن موازی پرسرعت ========================
async def scan_records_discounts(
    records: list,
    progress_callback=None,
    cancel_event: asyncio.Event = None,
    proxy_cfg: dict = None,
) -> list:
    if not records:
        return []

    if proxy_cfg is None:
        proxy_cfg = await run_db(get_proxy_config)
    concurrency = safe_int(proxy_cfg.get("concurrency"), 15)
    sem = asyncio.Semaphore(concurrency)
    clients_pool = {}

    total = len(records)
    done_count = 0
    with_discounts = 0
    expired_count = 0
    blocked_count = 0
    error_count = 0
    pending_writes = []
    last_progress_ts = 0.0
    updated_records = [None] * total

    async def worker(idx: int, rec: dict):
        nonlocal done_count, with_discounts, expired_count, blocked_count, error_count, last_progress_ts
        if cancel_event and cancel_event.is_set():
            updated_records[idx] = rec
            return

        async with sem:
            if cancel_event and cancel_event.is_set():
                updated_records[idx] = rec
                return

            di = await inspect_tapsi_account_discounts(
                rec.get("cookies", ""),
                rec.get("local_storage", "{}"),
                proxy_cfg=proxy_cfg,
                clients_pool=clients_pool,
            )
            new_rec = dict(rec)
            new_rec["discounts_info"] = di
            new_rec["total_discounts"] = safe_int(di.get("total_discounts"), 0)
            new_rec["discount_status"] = str(di.get("status") or "")
            updated_records[idx] = new_rec

            st = di.get("status")
            if st == "ok" and safe_int(di.get("total_discounts"), 0) > 0:
                with_discounts += 1
            elif st == "expired":
                expired_count += 1
            elif st == "blocked_403":
                blocked_count += 1
            elif st != "ok":
                error_count += 1

            lic = new_rec.get("license_key")
            if lic:
                pending_writes.append((lic, di))
                if len(pending_writes) >= 25:
                    batch = pending_writes[:]
                    pending_writes.clear()
                    await run_db(batch_save_license_discounts, batch)

            done_count += 1
            now_m = time.monotonic()
            if progress_callback and (done_count == total or (now_m - last_progress_ts) >= 2.2):
                last_progress_ts = now_m
                try:
                    await progress_callback(
                        done_count, total, with_discounts, expired_count, blocked_count, error_count
                    )
                except Exception:
                    pass

    try:
        tasks = [asyncio.create_task(worker(i, r)) for i, r in enumerate(records)]
        await asyncio.gather(*tasks, return_exceptions=True)
    finally:
        if pending_writes:
            batch = pending_writes[:]
            pending_writes.clear()
            try:
                await run_db(batch_save_license_discounts, batch)
            except Exception as e:
                logger.error(f"Final PostgreSQL discount batch flush error: {e}")
        for client in list(clients_pool.values()):
            try:
                await client.aclose()
            except Exception:
                pass
        clients_pool.clear()

    return [r for r in updated_records if r is not None]


# ======================== ذخیره و بازیابی آخرین لیست بررسی‌شده ========================
def save_last_batch(user_id: int, license_keys: list, not_found: list):
    db_set_setting(
        f"{LAST_BATCH_PREFIX}{user_id}",
        {"keys": list(license_keys or []), "not_found": list(not_found or []), "saved_at": time.time()},
    )


def load_last_batch_records(user_id: int):
    data = db_get_setting(f"{LAST_BATCH_PREFIX}{user_id}")
    if not isinstance(data, dict):
        return [], []
    try:
        keys = data.get("keys") or []
        not_found = data.get("not_found") or []
        records, _ = resolve_records_by_queries(keys)
        return records, not_found
    except Exception:
        return [], []


# ======================== موتور بازسازی دیتابیس (اصلاح شماره‌ها و حذف تکراری‌ها) ========================
def rebuild_and_deduplicate_database(dry_run: bool = True) -> dict:
    """
    بازسازی کامل دیتابیس PostgreSQL:
    1) استخراج شماره موبایل واقعی و global_user_id از داخل کوکی user و JWT هر رکورد
    2) اصلاح ستون phone_number (رفع شماره تکراری/ثابت یا نامشخص)
    3) شناسایی اکانت‌های تکراری بر اساس global_user_id (و در نبود آن، شماره موبایل واقعی)
       و نگه‌داشتن بهترین/جدیدترین نشست برای هر اکانت
    """
    if not get_pg_pool():
        return {"ok": False, "error": "دیتابیس PostgreSQL متصل نیست."}

    total_scanned = 0
    phones_fixed = 0
    refreshable_expired = 0
    unrecoverable_expired = 0
    healthy_count = 0
    no_identity_count = 0

    # group_key -> list of candidate metadata dicts
    groups = {}
    updates_map = {}  # license_key -> (new_phone, global_user_id)

    after_key = ""
    while True:
        batch = fetch_license_batch_for_scan(after_key, batch_size=250)
        if not batch:
            break
        after_key = batch[-1].get("license_key") or ""
        for rec in batch:
            total_scanned += 1
            lic = rec.get("license_key") or ""
            old_phone = str(rec.get("phone_number") or "نامشخص").strip()
            cookies_str = rec.get("cookies") or ""
            ls_str = rec.get("local_storage") or "{}"
            di = rec.get("discounts_info") or {}
            d_status = str(rec.get("discount_status") or di.get("status") or "")

            ident = extract_tapsi_identity_from_session(ls_str, cookies_str, old_phone)
            real_phone = ident["phone_number"]
            gid = ident["global_user_id"]

            if d_status == "ok":
                healthy_count += 1
            elif ident["refresh_valid"]:
                refreshable_expired += 1
            else:
                unrecoverable_expired += 1

            # آیا شماره تغییر کرده و بهبود یافته؟
            norm_real = normalize_iran_phone(real_phone)
            if norm_real and norm_real != old_phone:
                updates_map[lic] = (norm_real, gid)
            elif gid:
                extra = rec.get("extra_data") if isinstance(rec.get("extra_data"), dict) else {}
                if extra.get("global_user_id") != gid:
                    updates_map[lic] = (norm_real or old_phone, gid)

            if gid:
                gkey = f"uid:{gid}"
            elif norm_real:
                gkey = f"phone:{norm_real}"
            else:
                no_identity_count += 1
                continue

            # امتیازدهی برای انتخاب بهترین رکورد در هر گروه تکراری
            score = (
                1 if d_status == "ok" else 0,
                1 if ident["refresh_valid"] else 0,
                1 if (ident["has_access_token"] and not ident["access_expired"]) else 0,
                safe_int(ident["refresh_exp"], 0),
                safe_int(ident["access_exp"], 0),
                str(rec.get("created_at") or ""),
                safe_int(rec.get("storage_keys_count"), 0),
                lic,
            )
            groups.setdefault(gkey, []).append({
                "license_key": lic,
                "score": score,
                "real_phone": norm_real or old_phone,
                "old_phone": old_phone,
                "gid": gid,
            })

        if not after_key:
            break

    duplicate_groups = 0
    keys_to_delete = []
    kept_keys_set = set()

    for gkey, items in groups.items():
        if len(items) == 1:
            kept_keys_set.add(items[0]["license_key"])
            continue
        duplicate_groups += 1
        items.sort(key=lambda x: x["score"], reverse=True)
        kept = items[0]
        kept_keys_set.add(kept["license_key"])
        for dup in items[1:]:
            keys_to_delete.append(dup["license_key"])
            updates_map.pop(dup["license_key"], None)

    # شمارش دقیق رکوردهای نگه‌داشته‌شده که شماره‌شان اصلاح می‌شود
    phone_updates_list = []
    for lic, (new_ph, gid) in updates_map.items():
        if lic in kept_keys_set or lic not in set(keys_to_delete):
            phone_updates_list.append((new_ph, gid, lic))

    # محاسبه دقیق تعداد شماره‌های تغییریافته
    # (برای گزارش شفاف)
    phones_fixed = len(phone_updates_list)
    duplicates_removed = len(keys_to_delete)
    unique_remaining = total_scanned - duplicates_removed

    if not dry_run:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                # ۱) حذف تکراری‌ها در دسته‌های ۵۰۰ تایی
                for i in range(0, len(keys_to_delete), 500):
                    chunk = keys_to_delete[i : i + 500]
                    cur.execute(
                        "DELETE FROM tapsi_licenses WHERE license_key = ANY(%s)",
                        (chunk,),
                    )
                # ۲) اصلاح شماره واقعی و ذخیره global_user_id در extra_data
                if phone_updates_list:
                    pg_extras.execute_batch(
                        cur,
                        """
                        UPDATE tapsi_licenses
                        SET phone_number = %s,
                            extra_data = CASE
                                WHEN %s <> '' THEN jsonb_set(COALESCE(extra_data, '{}'::jsonb), '{global_user_id}', to_jsonb(%s::text), true)
                                ELSE COALESCE(extra_data, '{}'::jsonb)
                            END
                        WHERE license_key = %s
                        """,
                        [(ph, gid, gid, lic) for ph, gid, lic in phone_updates_list],
                        page_size=100,
                    )

    return {
        "ok": True,
        "dry_run": dry_run,
        "total_scanned": total_scanned,
        "duplicate_groups": duplicate_groups,
        "duplicates_removed": duplicates_removed,
        "phones_fixed": phones_fixed,
        "unique_remaining": unique_remaining,
        "healthy_count": healthy_count,
        "refreshable_expired": refreshable_expired,
        "unrecoverable_expired": unrecoverable_expired,
        "no_identity_count": no_identity_count,
    }


# ======================== بکاپ خودکار کانال، بازیابی (JSON) و مهاجرت از Redis ========================
def normalize_chat_id(raw_val):
    val = str(raw_val or "").strip()
    if not val:
        return ""
    if re.fullmatch(r"-?\d+", val):
        return int(val)
    if val.startswith("@"):
        return val
    return val


def get_backup_config() -> dict:
    default_cfg = {
        "channel_id": BACKUP_CHANNEL_ID,
        "interval_hours": BACKUP_INTERVAL_HOURS,
        "enabled": bool(BACKUP_CHANNEL_ID),
        "last_backup_ts": 0.0,
        "last_backup_at": "-",
    }
    saved = db_get_setting(BACKUP_CONFIG_KEY)
    if not isinstance(saved, dict):
        return default_cfg
    try:
        merged = dict(default_cfg)
        merged.update(saved)
        if not merged.get("channel_id") and BACKUP_CHANNEL_ID:
            merged["channel_id"] = BACKUP_CHANNEL_ID
        try:
            merged["interval_hours"] = max(1.0, float(merged.get("interval_hours") or 6))
        except Exception:
            merged["interval_hours"] = 6.0
        return merged
    except Exception as e:
        logger.error(f"Error loading backup config: {e}")
    return default_cfg


def save_backup_config(cfg: dict):
    db_set_setting(BACKUP_CONFIG_KEY, dict(cfg or {}))


def export_redis_backup_dict() -> dict:
    """استخراج کل دیتابیس PostgreSQL با فرمت سازگار {key: {'ttl': 0, 'data': json_str}}."""
    backup_data = {}
    if not get_pg_pool():
        return backup_data

    # ۱) استخراج دسته‌ای لایسنس‌ها بدون فشار روی رم
    after_key = ""
    while True:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    """
                    SELECT license_key, phone_number, partner_code, partner_name,
                           cookies, local_storage, storage_keys_count, discounts_info,
                           total_discounts, discount_status, food_count, cab_count,
                           market_count, created_at, extra_data
                    FROM tapsi_licenses
                    WHERE license_key > %s
                    ORDER BY license_key ASC
                    LIMIT 250
                    """,
                    (after_key,),
                )
                rows = cur.fetchall()
        if not rows:
            break
        for row in rows:
            rec = _row_to_license_dict(row, include_session=True)
            lk = rec.get("license_key") or ""
            if lk:
                backup_data[f"{REDIS_PREFIX}{lk}"] = {
                    "ttl": 0,
                    "data": json.dumps(rec, ensure_ascii=False),
                }
        after_key = rows[-1][0]

    # ۲) استخراج همکاران
    for p in fetch_all_partners():
        code_p = str(p.get("code") or "").strip().upper()
        if code_p:
            backup_data[f"{PARTNER_PREFIX}{code_p}"] = {
                "ttl": 0,
                "data": json.dumps(p, ensure_ascii=False),
            }

    # ۳) استخراج تنظیمات و آخرین بچ‌ها
    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "SELECT key, value FROM tapsi_settings WHERE key <> %s",
                    (MIGRATION_FLAG_KEY,),
                )
                for skey, sval in cur.fetchall():
                    if skey:
                        backup_data[skey] = {
                            "ttl": 0,
                            "data": json.dumps(sval, ensure_ascii=False),
                        }
    except Exception as e:
        logger.warning(f"Error exporting settings: {e}")

    return backup_data


def extract_json_text_from_bytes(raw_bytes: bytes, filename: str = "") -> str:
    """استخراج متن JSON از فایل‌های .json، .zip یا .gz (با پشتیبانی از UTF-8 BOM)."""
    fname = (filename or "").lower()
    if fname.endswith(".zip") or raw_bytes[:2] == b"PK":
        with zipfile.ZipFile(io.BytesIO(raw_bytes), "r") as zf:
            candidates = [
                info
                for info in zf.infolist()
                if not info.is_dir()
                and info.filename.lower().endswith((".json", ".jsonl"))
                and not info.filename.startswith("__MACOSX")
            ]
            if not candidates:
                raise ValueError("هیچ فایل .json داخل آرشیو ZIP یافت نشد.")
            candidates.sort(key=lambda i: i.file_size, reverse=True)
            return zf.read(candidates[0].filename).decode("utf-8-sig", errors="replace")
    if fname.endswith(".gz") or raw_bytes[:2] == b"\x1f\x8b":
        return gzip.decompress(raw_bytes).decode("utf-8-sig", errors="replace")
    return raw_bytes.decode("utf-8-sig", errors="replace")


def create_restore_token(ttl_seconds: int = 1800) -> str:
    now = time.time()
    for tk in list(RESTORE_TOKENS.keys()):
        if RESTORE_TOKENS[tk] < now:
            RESTORE_TOKENS.pop(tk, None)
    token = secrets.token_urlsafe(24)
    RESTORE_TOKENS[token] = now + ttl_seconds
    return token


def _unwrap_backup_entry(raw_item):
    """استخراج (ttl_seconds, inner_value) از رکوردهای دامپ ردیس (پشتیبانی از data/value/ttl/pttl)."""
    ttl = 0
    val = raw_item
    if isinstance(raw_item, dict):
        keys_l = {str(k).lower() for k in raw_item.keys()}
        looks_like_redis_wrapper = (
            ("data" in keys_l and keys_l <= {"data", "ttl", "pttl", "type", "key", "encoding", "expire"})
            or ("value" in keys_l and keys_l <= {"value", "ttl", "pttl", "type", "key", "encoding", "expire"})
        )
        if looks_like_redis_wrapper:
            val = raw_item.get("data") if "data" in raw_item else raw_item.get("value")
            raw_ttl = raw_item.get("ttl")
            raw_pttl = raw_item.get("pttl")
            try:
                if raw_ttl is not None:
                    t_int = int(raw_ttl)
                    ttl = t_int if t_int > 0 else 0
                elif raw_pttl is not None:
                    pt_int = int(raw_pttl)
                    ttl = max(1, pt_int // 1000) if pt_int > 0 else 0
            except Exception:
                ttl = 0
    return ttl, val


def _extract_tapsi_license_key_from_key(raw_key: str) -> str:
    if not raw_key:
        return ""
    m = re.search(r"TAPSI-[A-Za-z0-9]{4,16}(?:-[A-Za-z0-9]{4,16})?", raw_key, flags=re.IGNORECASE)
    return normalize_license_key(m.group(0)) if m else ""


def _extract_partner_code_from_key(raw_key: str) -> str:
    if not raw_key:
        return ""
    m = re.search(r"SUB-[A-Za-z0-9]{4,12}", raw_key, flags=re.IGNORECASE)
    return m.group(0).upper() if m else ""


def _looks_like_license_dict(obj: dict) -> bool:
    if not isinstance(obj, dict):
        return False
    return any(k in obj for k in ("license_key", "cookies", "local_storage", "discounts_info"))


def _looks_like_partner_dict(obj: dict) -> bool:
    if not isinstance(obj, dict):
        return False
    code = str(obj.get("code") or "")
    return (code.upper().startswith("SUB-") or ("limit" in obj and "used" in obj and "cookies" not in obj))


def _parse_backup_text(raw_text: str):
    cleaned = (raw_text or "").lstrip("\ufeff").strip()
    if not cleaned:
        raise ValueError("محتوای فایل بکاپ خالی است.")
    try:
        return json.loads(cleaned), False
    except json.JSONDecodeError:
        items = []
        for line in cleaned.splitlines():
            ln = line.strip()
            if not ln:
                continue
            items.append(json.loads(ln))
        if items:
            return items, True
        raise


def restore_redis_backup_from_json(raw_text: str) -> dict:
    """بازیابی هوشمند تمام فرمت‌های بکاپ JSON/JSONL (ردیس قدیمی و PostgreSQL جدید) به PostgreSQL."""
    if not get_pg_pool():
        raise RuntimeError("دیتابیس PostgreSQL متصل نیست.")

    parsed, is_jsonl = _parse_backup_text(raw_text)
    restored = 0
    restored_licenses = 0
    restored_partners = 0
    skipped = 0
    mode = "jsonl" if is_jsonl else "unknown"

    pending_licenses = []
    pending_partners = []
    pending_settings = []

    def _flush(force: bool = False):
        total_pending = len(pending_licenses) + len(pending_partners) + len(pending_settings)
        if total_pending < 200 and not (force and total_pending > 0):
            return
        with pg_conn() as conn:
            with conn.cursor() as cur:
                for obj in pending_licenses:
                    _upsert_license_cur(cur, obj, overwrite=True)
                for obj in pending_partners:
                    _upsert_partner_cur(cur, obj, overwrite=True)
                now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                for skey, sval in pending_settings:
                    cur.execute(
                        """
                        INSERT INTO tapsi_settings (key, value, updated_at)
                        VALUES (%s, %s, %s)
                        ON CONFLICT (key) DO UPDATE
                        SET value = EXCLUDED.value, updated_at = EXCLUDED.updated_at
                        """,
                        (skey, pg_extras.Json(sval), now_str),
                    )
        pending_licenses.clear()
        pending_partners.clear()
        pending_settings.clear()

    def _write_license_obj(item_dict: dict, fallback_key: str = "") -> bool:
        nonlocal restored, restored_licenses, skipped
        lic_raw = str(item_dict.get("license_key") or item_dict.get("key") or "").strip()
        norm_lic = normalize_license_key(lic_raw) if lic_raw.upper().startswith("TAPSI-") else ""
        if not norm_lic and fallback_key:
            norm_lic = _extract_tapsi_license_key_from_key(fallback_key)
        if not norm_lic:
            skipped += 1
            return False
        obj = dict(item_dict)
        obj["license_key"] = norm_lic
        pending_licenses.append(obj)
        restored += 1
        restored_licenses += 1
        _flush()
        return True

    def _write_partner_obj(item_dict: dict, fallback_key: str = "") -> bool:
        nonlocal restored, restored_partners, skipped
        code_raw = str(item_dict.get("code") or "").strip().upper()
        if not code_raw and fallback_key:
            code_raw = _extract_partner_code_from_key(fallback_key)
        if not code_raw:
            skipped += 1
            return False
        obj = dict(item_dict)
        obj["code"] = code_raw
        pending_partners.append(obj)
        restored += 1
        restored_partners += 1
        _flush()
        return True

    def _write_setting_obj(key_clean: str, val):
        nonlocal restored
        parsed_val = _safe_parse_json_dict(val)
        if parsed_val is None:
            if isinstance(val, str):
                try:
                    parsed_val = json.loads(val)
                except Exception:
                    parsed_val = val
            else:
                parsed_val = val
        pending_settings.append((key_clean, parsed_val))
        restored += 1
        _flush()

    def _write_kv_entry(raw_key: str, raw_item):
        nonlocal restored, restored_licenses, skipped
        if not raw_key or not isinstance(raw_key, str):
            skipped += 1
            return
        _, val = _unwrap_backup_entry(raw_item)
        if val is None:
            skipped += 1
            return

        val_dict = _safe_parse_json_dict(val)
        key_clean = raw_key.strip()

        if key_clean.startswith(REDIS_PREFIX):
            suffix = key_clean[len(REDIS_PREFIX):].strip()
            norm_suffix = normalize_license_key(suffix)
            if val_dict is not None:
                lic_in_val = normalize_license_key(str(val_dict.get("license_key") or norm_suffix))
                if lic_in_val.upper().startswith("TAPSI-"):
                    _write_license_obj(val_dict, fallback_key=lic_in_val)
                else:
                    obj = dict(val_dict)
                    obj["license_key"] = norm_suffix
                    pending_licenses.append(obj)
                    restored += 1
                    restored_licenses += 1
                    _flush()
            else:
                skipped += 1
            return

        if key_clean.startswith(PARTNER_PREFIX):
            suffix = key_clean[len(PARTNER_PREFIX):].strip().upper()
            if val_dict is not None:
                _write_partner_obj(val_dict, fallback_key=suffix)
            else:
                skipped += 1
            return

        lic_from_key = _extract_tapsi_license_key_from_key(key_clean)
        if lic_from_key and val_dict is not None and (_looks_like_license_dict(val_dict) or "phone_number" in val_dict):
            _write_license_obj(val_dict, fallback_key=lic_from_key)
            return

        partner_from_key = _extract_partner_code_from_key(key_clean)
        if partner_from_key and val_dict is not None and _looks_like_partner_dict(val_dict):
            _write_partner_obj(val_dict, fallback_key=partner_from_key)
            return

        if key_clean.startswith(("tapsi:settings:", LAST_BATCH_PREFIX)):
            _write_setting_obj(key_clean, val)
        elif key_clean.startswith("tapsi:"):
            _write_setting_obj(key_clean, val)
        else:
            skipped += 1

    if isinstance(parsed, dict):
        has_tapsi_keys = any(isinstance(k, str) and k.startswith("tapsi:") for k in parsed.keys())
        wrapper_key = None
        if not has_tapsi_keys:
            for wk in ("records", "licenses", "sessions", "items", "data", "backup"):
                if wk in parsed and isinstance(parsed[wk], list):
                    wrapper_key = wk
                    break

        if wrapper_key is not None:
            mode = "wrapped_list"
            for item in parsed[wrapper_key]:
                if isinstance(item, dict):
                    if _looks_like_license_dict(item):
                        _write_license_obj(item)
                    elif _looks_like_partner_dict(item):
                        _write_partner_obj(item)
                    elif "key" in item and ("value" in item or "data" in item):
                        _write_kv_entry(str(item.get("key") or ""), item)
                    else:
                        skipped += 1
                else:
                    skipped += 1
        elif not has_tapsi_keys and _looks_like_license_dict(parsed) and (
            "license_key" in parsed or "cookies" in parsed
        ):
            mode = "single_license"
            _write_license_obj(parsed)
        else:
            mode = "redis_dump"
            for key, item in parsed.items():
                _write_kv_entry(key, item)

    elif isinstance(parsed, list):
        if not is_jsonl:
            mode = "license_list"
        for item in parsed:
            if not isinstance(item, dict):
                skipped += 1
                continue
            if "key" in item and ("value" in item or "data" in item) and not item.get("cookies"):
                if mode == "license_list":
                    mode = "redis_entries"
                _write_kv_entry(str(item.get("key") or ""), item)
            elif _looks_like_license_dict(item):
                _write_license_obj(item)
            elif _looks_like_partner_dict(item):
                if mode == "license_list":
                    mode = "partner_list"
                _write_partner_obj(item)
            else:
                skipped += 1
    else:
        raise ValueError("ساختار فایل JSON نامعتبر است (باید Object یا List باشد).")

    _flush(force=True)
    return {
        "mode": mode,
        "restored": restored,
        "restored_licenses": restored_licenses,
        "restored_partners": restored_partners,
        "skipped": skipped,
    }


def migrate_from_redis_to_postgres(force: bool = False) -> dict:
    """مهاجرت امن و فقط-خواندنی (Read-Only روی Redis) از دیتابیس قدیمی Redis به PostgreSQL."""
    if not db_available():
        return {"ok": False, "error": "دیتابیس PostgreSQL متصل نیست (DATABASE_URL را بررسی کنید)."}

    if not force:
        prev = db_get_setting(MIGRATION_FLAG_KEY)
        pg_count = count_tapsi_licenses()
        if isinstance(prev, dict) and prev.get("done") and pg_count > 0:
            return {
                "ok": True,
                "already_done": True,
                "migrated_licenses": prev.get("migrated_licenses", 0),
                "migrated_partners": prev.get("migrated_partners", 0),
                "migrated_settings": prev.get("migrated_settings", 0),
                "skipped": prev.get("skipped", 0),
                "total_pg_licenses": pg_count,
                "migrated_at": prev.get("migrated_at", "-"),
            }

    rdb = get_redis(force_ping=True)
    if not rdb:
        return {"ok": False, "error": "اتصال به Redis برقرار نشد (متغیر REDIS_URL را بررسی کنید)."}

    try:
        all_keys = list(rdb.scan_iter(match="*", count=500))
    except Exception as e:
        return {"ok": False, "error": f"خطا در اسکن کلیدهای Redis: {e}"}

    string_keys = []
    skipped = 0
    for i in range(0, len(all_keys), 200):
        chunk = all_keys[i : i + 200]
        try:
            pipe = rdb.pipeline(transaction=False)
            for k in chunk:
                pipe.type(k)
            types = pipe.execute()
            for k, t in zip(chunk, types):
                if t == "string":
                    string_keys.append(k)
                else:
                    skipped += 1
        except Exception:
            for k in chunk:
                try:
                    if rdb.type(k) == "string":
                        string_keys.append(k)
                    else:
                        skipped += 1
                except Exception:
                    skipped += 1

    raw_values = _chunked_mget(rdb, string_keys, chunk_size=100) if string_keys else []

    migrated_licenses = 0
    migrated_partners = 0
    migrated_settings = 0
    pending_licenses = []
    pending_partners = []
    pending_settings = []

    def _flush_mig(force_flush: bool = False):
        total_p = len(pending_licenses) + len(pending_partners) + len(pending_settings)
        if total_p < 200 and not (force_flush and total_p > 0):
            return
        with pg_conn() as conn:
            with conn.cursor() as cur:
                for obj in pending_licenses:
                    _upsert_license_cur(cur, obj, overwrite=force)
                for obj in pending_partners:
                    _upsert_partner_cur(cur, obj, overwrite=force)
                now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                for skey, sval in pending_settings:
                    if force:
                        cur.execute(
                            """
                            INSERT INTO tapsi_settings (key, value, updated_at)
                            VALUES (%s, %s, %s)
                            ON CONFLICT (key) DO UPDATE
                            SET value = EXCLUDED.value, updated_at = EXCLUDED.updated_at
                            """,
                            (skey, pg_extras.Json(sval), now_str),
                        )
                    else:
                        cur.execute(
                            """
                            INSERT INTO tapsi_settings (key, value, updated_at)
                            VALUES (%s, %s, %s)
                            ON CONFLICT (key) DO NOTHING
                            """,
                            (skey, pg_extras.Json(sval), now_str),
                        )
        pending_licenses.clear()
        pending_partners.clear()
        pending_settings.clear()

    for rk, raw_val in zip(string_keys, raw_values):
        if raw_val is None:
            skipped += 1
            continue
        key_clean = str(rk).strip()
        val_dict = _safe_parse_json_dict(raw_val)

        if key_clean.startswith(REDIS_PREFIX):
            suffix = key_clean[len(REDIS_PREFIX):].strip()
            norm_lic = normalize_license_key(
                str((val_dict or {}).get("license_key") or suffix)
            )
            if val_dict is not None and norm_lic:
                obj = dict(val_dict)
                obj["license_key"] = norm_lic
                pending_licenses.append(obj)
                migrated_licenses += 1
            else:
                skipped += 1
            _flush_mig()
            continue

        if key_clean.startswith(PARTNER_PREFIX):
            suffix = key_clean[len(PARTNER_PREFIX):].strip().upper()
            if val_dict is not None and suffix:
                obj = dict(val_dict)
                obj["code"] = str(obj.get("code") or suffix).strip().upper()
                pending_partners.append(obj)
                migrated_partners += 1
            else:
                skipped += 1
            _flush_mig()
            continue

        if key_clean.startswith(("tapsi:settings:", LAST_BATCH_PREFIX)):
            parsed_val = val_dict
            if parsed_val is None:
                try:
                    parsed_val = json.loads(raw_val)
                except Exception:
                    parsed_val = raw_val
            pending_settings.append((key_clean, parsed_val))
            migrated_settings += 1
            _flush_mig()
            continue

        # کلیدهای قدیمی بدون پیشوند یا با پیشوند متفاوت
        lic_from_key = _extract_tapsi_license_key_from_key(key_clean)
        if lic_from_key and val_dict is not None and (_looks_like_license_dict(val_dict) or "phone_number" in val_dict):
            obj = dict(val_dict)
            obj["license_key"] = lic_from_key
            pending_licenses.append(obj)
            migrated_licenses += 1
            _flush_mig()
            continue

        partner_from_key = _extract_partner_code_from_key(key_clean)
        if partner_from_key and val_dict is not None and _looks_like_partner_dict(val_dict):
            obj = dict(val_dict)
            obj["code"] = partner_from_key
            pending_partners.append(obj)
            migrated_partners += 1
            _flush_mig()
            continue

        skipped += 1

    _flush_mig(force_flush=True)
    total_pg = count_tapsi_licenses()
    report = {
        "ok": True,
        "already_done": False,
        "done": True,
        "redis_keys_scanned": len(all_keys),
        "migrated_licenses": migrated_licenses,
        "migrated_partners": migrated_partners,
        "migrated_settings": migrated_settings,
        "skipped": skipped,
        "total_pg_licenses": total_pg,
        "migrated_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
    }
    db_set_setting(MIGRATION_FLAG_KEY, report)
    return report


def _serialize_backup_doc(backup_dict: dict, file_tag: str) -> tuple:
    payload = json.dumps(backup_dict, ensure_ascii=False).encode("utf-8")
    if len(payload) > 15 * 1024 * 1024:
        zbuf = io.BytesIO()
        with zipfile.ZipFile(zbuf, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
            zf.writestr(f"tapsi_pg_backup_{file_tag}.json", payload)
        return zbuf.getvalue(), f"tapsi_pg_backup_{file_tag}.zip"
    return payload, f"tapsi_pg_backup_{file_tag}.json"


async def send_redis_backup_to_chat(bot: Bot, target_chat_id, reason: str = "بکاپ خودکار") -> tuple:
    """ساخت و ارسال فایل بکاپ کامل PostgreSQL (با فرمت سازگار JSON/ZIP) به کانال یا چت."""
    if not await run_db(db_available):
        return False, "دیتابیس PostgreSQL متصل نیست."

    chat_id = normalize_chat_id(target_chat_id)
    if not chat_id:
        return False, "آیدی کانال بکاپ تنظیم نشده است."

    backup_dict = await run_db(export_redis_backup_dict)
    now_dt = datetime.now()
    now_str = now_dt.strftime("%Y-%m-%d %H:%M:%S")
    file_tag = now_dt.strftime("%Y%m%d_%H%M%S")

    lic_count = sum(1 for k in backup_dict if k.startswith(REDIS_PREFIX))
    partner_count = sum(1 for k in backup_dict if k.startswith(PARTNER_PREFIX))

    doc_bytes, doc_name = await asyncio.to_thread(_serialize_backup_doc, backup_dict, file_tag)
    doc = io.BytesIO(doc_bytes)
    doc.name = doc_name

    caption = (
        "📦 <b>بکاپ کامل دیتابیس تپسی (PostgreSQL)</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        f"📌 نوع: <b>{esc(reason)}</b>\n"
        f"🔑 کل کلیدها: <code>{len(backup_dict)}</code>\n"
        f"🚕 لایسنس‌ها: <code>{lic_count}</code> | 👥 همکاران: <code>{partner_count}</code>\n"
        f"🕒 زمان: <code>{esc(now_str)}</code>\n\n"
        "💡 <i>برای بازیابی، کافیست همین فایل JSON/ZIP را مستقیماً برای ربات ارسال کنید.</i>"
    )

    try:
        await bot.send_document(chat_id=chat_id, document=doc, caption=caption, parse_mode="HTML")
        return True, f"بکاپ ({len(backup_dict)} کلید) با موفقیت ارسال شد."
    except Exception as e:
        logger.error(f"❌ خطا در ارسال بکاپ به {chat_id}: {e}")
        return False, str(e)


async def auto_backup_loop():
    """حلقه پس‌زمینه ارسال خودکار بکاپ دیتابیس به کانال هر N ساعت (پیش‌فرض ۶ ساعت)."""
    await asyncio.sleep(20)
    while True:
        try:
            cfg = await run_db(get_backup_config)
            if cfg.get("enabled") and cfg.get("channel_id") and tg_application:
                interval_sec = max(3600.0, float(cfg.get("interval_hours") or 6) * 3600.0)
                last_ts = float(cfg.get("last_backup_ts") or 0.0)
                now_ts = time.time()
                if now_ts - last_ts >= interval_sec:
                    ok, msg = await send_redis_backup_to_chat(
                        tg_application.bot,
                        cfg["channel_id"],
                        reason=f"بکاپ خودکار هر {int(cfg.get('interval_hours', 6))} ساعت",
                    )
                    if ok:
                        cfg["last_backup_ts"] = time.time()
                        cfg["last_backup_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                        await run_db(save_backup_config, cfg)
                        logger.info(f"✅ بکاپ خودکار به کانال {cfg['channel_id']} ارسال شد.")
                    else:
                        logger.error(f"❌ خطا در بکاپ خودکار کانال: {msg}")
        except asyncio.CancelledError:
            break
        except Exception as e:
            logger.error(f"❌ خطا در حلقه بکاپ خودکار: {e}")
        await asyncio.sleep(60)


def get_backup_menu_text(cfg: dict) -> str:
    status = "🟢 فعال" if cfg.get("enabled") else "⚪️ خاموش"
    ch = cfg.get("channel_id") or "تنظیم نشده"
    hrs = int(cfg.get("interval_hours") or 6)
    last_at = cfg.get("last_backup_at") or "-"
    return (
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        "📡 <b>تنظیمات بکاپ خودکار کانال و بازیابی</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"🔄 وضعیت بکاپ خودکار: <b>{status}</b>\n"
        f"📢 کانال مقصد: <code>{esc(ch)}</code>\n"
        f"⏱ بازه زمانی: هر <code>{hrs}</code> ساعت\n"
        f"🕒 آخرین بکاپ موفق: <code>{esc(last_at)}</code>\n\n"
        "📌 <b>نکات مهم:</b>\n"
        "• ربات را در کانال مورد نظر <b>ادمین</b> کنید (با دسترسی ارسال پیام).\n"
        "• می‌توانید آیدی کانال را در متغیر <code>BACKUP_CHANNEL_ID</code> یا از دکمه زیر ثبت کنید.\n"
        "• برای بازیابی (Restore)، هر فایل بکاپ <code>.json</code> را مستقیماً در چت ربات بفرستید."
    )


def kb_backup_menu(cfg: dict) -> InlineKeyboardMarkup:
    toggle_txt = "🔴 خاموش کردن بکاپ خودکار" if cfg.get("enabled") else "🟢 روشن کردن بکاپ خودکار"
    return InlineKeyboardMarkup([
        [InlineKeyboardButton(toggle_txt, callback_data="tapsi_backup_toggle")],
        [
            InlineKeyboardButton("📤 ارسال بکاپ به کانال الان", callback_data="tapsi_backup_send_now"),
            InlineKeyboardButton("📦 دانلود بکاپ کامل", callback_data="tapsi_backup_download_redis"),
        ],
        [
            InlineKeyboardButton("📢 تنظیم آیدی کانال", callback_data="tapsi_backup_set_channel_prompt"),
            InlineKeyboardButton("📥 بازیابی بکاپ (JSON/ZIP)", callback_data="tapsi_restore_prompt"),
        ],
        [
            InlineKeyboardButton("🌐 لینک آپلود فایل حجیم (+20MB)", callback_data="tapsi_restore_web_link"),
        ],
        [
            InlineKeyboardButton("⏱ -1 ساعت", callback_data="tapsi_backup_interval_down"),
            InlineKeyboardButton("⏱ +1 ساعت", callback_data="tapsi_backup_interval_up"),
        ],
        [InlineKeyboardButton("🔙 بازگشت به دیتابیس", callback_data="tapsi_menu_database")],
    ])


# ======================== کیبوردهای مرتب و دسته‌بندی‌شده ربات ========================
def kb_tapsi_admin() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton("🎟 چکر تخفیف‌ها", callback_data="tapsi_menu_discounts"),
            InlineKeyboardButton("📂 دیتابیس و خروجی‌ها", callback_data="tapsi_menu_database"),
        ],
        [
            InlineKeyboardButton("🛡 تنظیمات پروکسی", callback_data="tapsi_proxy_menu"),
            InlineKeyboardButton("👥 مدیریت سهمیه و مجوزها", callback_data="tapsi_partners"),
        ],
        [
            InlineKeyboardButton("📊 آمار کلی", callback_data="tapsi_stats"),
            InlineKeyboardButton("📜 لاگ درخواست‌ها", callback_data="tapsi_view_logs"),
        ],
        [
            InlineKeyboardButton("❓ راهنمای دستورات", callback_data="tapsi_help"),
        ],
    ])


def kb_discounts_menu(scope: str = "db") -> InlineKeyboardMarkup:
    prefix = "tapsi_out_batch_" if scope == "batch" else "tapsi_out_db_"
    rows = []
    if scope == "db":
        rows.append([
            InlineKeyboardButton("⚡ اسکن کل دیتابیس", callback_data="tapsi_scan_all_discounts"),
            InlineKeyboardButton("📋 چک لیست / فایل", callback_data="tapsi_batch_discounts_prompt"),
        ])
        rows.append([
            InlineKeyboardButton("♻️ احیا و اسکن منقضی‌ها (Refresh)", callback_data="tapsi_revive_expired"),
        ])
    else:
        rows.append([
            InlineKeyboardButton("🔄 اسکن مجدد لیست", callback_data="tapsi_batch_rescan_discounts"),
            InlineKeyboardButton("📋 ارسال لیست جدید", callback_data="tapsi_batch_discounts_prompt"),
        ])

    rows.extend([
        [
            InlineKeyboardButton("👁 نمایش تخفیف‌دارها", callback_data=f"{prefix}inline_with_discounts"),
            InlineKeyboardButton("🍔 تخفیف غذا", callback_data=f"{prefix}inline_food"),
        ],
        [
            InlineKeyboardButton("🚕 تخفیف سفر", callback_data=f"{prefix}inline_cab"),
            InlineKeyboardButton("🛒 تخفیف مارکت", callback_data=f"{prefix}inline_market"),
        ],
        [
            InlineKeyboardButton("📄 فایل تخفیف‌دارها (TXT)", callback_data=f"{prefix}txt_with_discounts"),
            InlineKeyboardButton("🔑 کلیدهای تخفیف‌دار", callback_data=f"{prefix}keys_with_discounts"),
        ],
        [
            InlineKeyboardButton("📊 اکسل (CSV)", callback_data=f"{prefix}csv_all"),
            InlineKeyboardButton("📦 فایل JSON", callback_data=f"{prefix}json_all"),
        ],
        [
            InlineKeyboardButton("🔙 پنل اصلی", callback_data="tapsi_home"),
        ],
    ])
    return InlineKeyboardMarkup(rows)


def kb_database_menu() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton("🔍 جستجو / حذف لایسنس", callback_data="tapsi_license_search_prompt"),
            InlineKeyboardButton("📋 لیست لایسنس و شماره", callback_data="tapsi_list_inline"),
        ],
        [
            InlineKeyboardButton("📄 گزارش متنی (TXT)", callback_data="tapsi_export_pairs"),
            InlineKeyboardButton("🔑 فقط کلیدها", callback_data="tapsi_export_keys"),
        ],
        [
            InlineKeyboardButton("📥 فایل کوکی‌ها (TXT)", callback_data="tapsi_extract"),
            InlineKeyboardButton("📱 فقط شماره‌ها", callback_data="tapsi_export_phones"),
        ],
        [
            InlineKeyboardButton("📊 اکسل (CSV)", callback_data="tapsi_export_csv"),
            InlineKeyboardButton("🛠 بازسازی و حذف تکراری‌ها", callback_data="tapsi_rebuild_preview"),
        ],
        [
            InlineKeyboardButton("📦 بکاپ کامل (JSON)", callback_data="tapsi_backup_download_redis"),
            InlineKeyboardButton("📥 بازیابی بکاپ (JSON)", callback_data="tapsi_restore_prompt"),
        ],
        [
            InlineKeyboardButton("📡 بکاپ خودکار کانال", callback_data="tapsi_backup_menu"),
            InlineKeyboardButton("🗑 پاک‌سازی دیتابیس", callback_data="tapsi_clear_confirm"),
        ],
        [
            InlineKeyboardButton("🔙 پنل اصلی", callback_data="tapsi_home"),
        ],
    ])


def kb_proxy_menu(cfg: dict) -> InlineKeyboardMarkup:
    toggle_txt = "🔴 خاموش کردن" if cfg.get("enabled") else "🟢 روشن کردن"
    fb_txt = "Fallback: روشن" if cfg.get("fallback_direct") else "Fallback: خاموش"
    mode = cfg.get("mode", "off")
    mode_single_txt = "✅ تک‌پروکسی" if mode == "single" else "تک‌پروکسی"
    mode_rotate_txt = "✅ چرخشی" if mode == "rotate" else "چرخشی"

    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton(toggle_txt, callback_data="tapsi_proxy_toggle"),
            InlineKeyboardButton("🧪 تست اتصال به تپسی", callback_data="tapsi_proxy_test"),
        ],
        [
            InlineKeyboardButton(mode_single_txt, callback_data="tapsi_proxy_mode_single"),
            InlineKeyboardButton(mode_rotate_txt, callback_data="tapsi_proxy_mode_rotate"),
        ],
        [
            InlineKeyboardButton("➕ جایگزینی لیست", callback_data="tapsi_proxy_set_prompt"),
            InlineKeyboardButton("📥 افزودن پروکسی", callback_data="tapsi_proxy_add_prompt"),
        ],
        [
            InlineKeyboardButton("⏱ -1s", callback_data="tapsi_proxy_timeout_down"),
            InlineKeyboardButton("⏱ +1s", callback_data="tapsi_proxy_timeout_up"),
            InlineKeyboardButton("⚡ -5", callback_data="tapsi_proxy_conc_down"),
            InlineKeyboardButton("⚡ +5", callback_data="tapsi_proxy_conc_up"),
        ],
        [
            InlineKeyboardButton(fb_txt, callback_data="tapsi_proxy_toggle_fallback"),
            InlineKeyboardButton("🗑 پاک‌سازی", callback_data="tapsi_proxy_clear"),
            InlineKeyboardButton("🔙 پنل اصلی", callback_data="tapsi_home"),
        ],
    ])


def kb_scan_progress() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("⛔ توقف اسکن", callback_data="tapsi_stop_scan")]
    ])


def kb_cancel_input() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("❌ انصراف و بازگشت", callback_data="tapsi_cancel_input")]
    ])


def build_partners_panel(partners: list, page: int = 0, page_size: int = 20) -> tuple:
    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        "👥 <b>مدیریت مجوز و سهمیه همکاران تپسی</b>",
        "━━━━━━━━━━━━━━━━━━━━━━\n",
    ]
    rows = [[InlineKeyboardButton("➕ ساخت کد اشتراک جدید", callback_data="tapsi_partner_add_prompt")]]

    total = len(partners)
    if not partners:
        lines.append("هنوز هیچ کد اشتراکی نساخته‌اید. برای شروع روی دکمه بالا بزنید.")
    else:
        total_pages = max(1, (total + page_size - 1) // page_size)
        page = max(0, min(page, total_pages - 1))
        start_i = page * page_size
        end_i = start_i + page_size
        lines.append(f"تعداد کل همکاران: <code>{total}</code> (صفحه <code>{page + 1}/{total_pages}</code>)")
        lines.append("برای مدیریت (تغییر سقف، ریست مصرف، مسدودسازی یا حذف) روی نام هر همکار بزنید:")
        for p in partners[start_i:end_i]:
            st = "🟢" if p.get("active", True) else "🔴"
            used = int(p.get("used", 0))
            limit = int(p.get("limit", 0))
            code_p = str(p.get("code", "")).upper()
            name_p = str(p.get("name", "همکار"))
            rows.append([
                InlineKeyboardButton(
                    f"{st} {name_p} ({code_p}) | {used}/{limit}",
                    callback_data=f"tapsi_partner_view_{code_p}",
                )
            ])
        if total_pages > 1:
            nav_row = []
            if page > 0:
                nav_row.append(InlineKeyboardButton("⬅️ صفحه قبل", callback_data=f"tapsi_partners_page_{page - 1}"))
            if page + 1 < total_pages:
                nav_row.append(InlineKeyboardButton("صفحه بعد ➡️", callback_data=f"tapsi_partners_page_{page + 1}"))
            if nav_row:
                rows.append(nav_row)

    rows.append([InlineKeyboardButton("🔙 پنل اصلی", callback_data="tapsi_home")])
    return "\n".join(lines), InlineKeyboardMarkup(rows)


def build_partner_detail_panel(p: dict) -> tuple:
    code_p = str(p.get("code", "")).upper()
    name_p = str(p.get("name", "همکار"))
    active = bool(p.get("active", True))
    used = int(p.get("used", 0))
    limit = int(p.get("limit", 0))
    rem = max(0, limit - used)
    created = p.get("created_at", "-")
    st_text = "🟢 فعال" if active else "🔴 مسدود"
    toggle_btn = "🚫 مسدود کردن" if active else "🟢 فعال‌سازی مجدد"

    text = (
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        f"👤 <b>مدیریت همکار: {esc(name_p)}</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"🔑 کد اشتراک: <code>{esc(code_p)}</code>\n"
        f"📡 وضعیت: <b>{st_text}</b>\n"
        f"📊 مصرف‌شده: <code>{used} / {limit}</code> (باقی‌مانده: <code>{rem}</code>)\n"
        f"⏰ تاریخ ساخت: <code>{esc(created)}</code>\n\n"
        "عملیات مورد نظر را از دکمه‌های زیر انتخاب کنید:"
    )
    kb = InlineKeyboardMarkup([
        [
            InlineKeyboardButton("➕ شارژ +10", callback_data=f"tapsi_partner_add10_{code_p}"),
            InlineKeyboardButton("➕ شارژ +50", callback_data=f"tapsi_partner_add50_{code_p}"),
        ],
        [
            InlineKeyboardButton("✏️ تغییر سقف دلخواه", callback_data=f"tapsi_partner_setlim_{code_p}"),
            InlineKeyboardButton("♻️ صفر کردن مصرف", callback_data=f"tapsi_partner_reset_{code_p}"),
        ],
        [
            InlineKeyboardButton(toggle_btn, callback_data=f"tapsi_partner_toggle_{code_p}"),
            InlineKeyboardButton("🗑 حذف همکار", callback_data=f"tapsi_partner_delask_{code_p}"),
        ],
        [
            InlineKeyboardButton("🔙 لیست همکاران", callback_data="tapsi_partners"),
            InlineKeyboardButton("🏠 پنل اصلی", callback_data="tapsi_home"),
        ],
    ])
    return text, kb


def kb_back_to_main() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🔙 بازگشت به پنل مدیریت", callback_data="tapsi_home")]
    ])


def is_admin(user_id: int) -> bool:
    if not ALLOWED_USER_IDS:
        return True
    return user_id in ALLOWED_USER_IDS


def get_welcome_text() -> str:
    ok = db_available()
    st = fetch_tapsi_stats() if ok else {
        "total": 0,
        "total_partners": 0,
        "active_partners": 0,
    }
    proxy_cfg = get_proxy_config() if ok else default_proxy_config()
    db_badge = "🟢 متصل (PostgreSQL)" if ok else "🔴 قطع (متغیر DATABASE_URL را بررسی کنید)"
    p_badge = (
        f"🟢 فعال ({len(proxy_cfg.get('proxies', []))} پروکسی | {'چرخشی' if proxy_cfg.get('mode') == 'rotate' else 'تک'})"
        if proxy_cfg.get("enabled")
        else "⚪️ خاموش"
    )
    mig_line = ""
    if REDIS_URL and _last_migration_report and _last_migration_report.get("ok"):
        mig_line = f"\n📦 انتقال از Redis قدیمی: <code>{_last_migration_report.get('migrated_licenses', 0)}</code> لایسنس منتقل‌شده"
    return (
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        "🚕 <b>پنل مدیریت حرفه‌ای لایسنس، تخفیف و سهمیه تپسی</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"📡 دیتابیس: <b>{esc(db_badge)}</b>\n"
        f"🛡 پروکسی چکر تخفیف: <b>{esc(p_badge)}</b>\n"
        f"🗄 مجموع لایسنس‌های ثبت‌شده: <code>{st['total']}</code>\n"
        f"👥 کدهای اشتراک همکاران: <code>{st['total_partners']}</code> (فعال: <code>{st['active_partners']}</code>){mig_line}\n\n"
        "از منوی زیر بخش مورد نظر خود را انتخاب کنید:"
    )


def get_proxy_menu_text(cfg: dict) -> str:
    proxies = cfg.get("proxies") or []
    status_str = "🟢 فعال" if cfg.get("enabled") else "⚪️ خاموش (اتصال مستقیم)"
    mode_map = {"off": "خاموش", "single": "تک‌پروکسی", "rotate": "چرخشی (Round-Robin)"}
    fb_str = "فعال" if cfg.get("fallback_direct") else "غیرفعال"

    lines = [
        "━━━━━━━━━━━━━━━━━━━━━━",
        "🛡 <b>تنظیمات پروکسی چکر تخفیف تپسی</b>",
        "━━━━━━━━━━━━━━━━━━━━━━",
        f"📡 وضعیت: <b>{status_str}</b>",
        f"🔀 حالت انتخاب: <b>{mode_map.get(cfg.get('mode', 'off'), 'خاموش')}</b>",
        f"🔢 تعداد پروکسی‌های ذخیره‌شده: <code>{len(proxies)}</code>",
        f"⏱ تایم‌اوت هر درخواست: <code>{cfg.get('timeout', 8)}</code> ثانیه",
        f"⚡ تعداد بررسی همزمان: <code>{cfg.get('concurrency', 15)}</code>",
        f"↩️ اتصال مستقیم در صورت خطا: <b>{fb_str}</b>",
        f"🕒 آخرین تغییر: <code>{esc(cfg.get('updated_at', '-'))}</code>",
        "──────────────────────",
    ]
    if proxies:
        lines.append("📋 <b>نمونه پروکسی‌های فعال:</b>")
        for i, p in enumerate(proxies[:8], start=1):
            lines.append(f"  {i}. <code>{esc(mask_proxy_url(p))}</code>")
        if len(proxies) > 8:
            lines.append(f"  <i>... و {len(proxies) - 8} پروکسی دیگر</i>")
    else:
        lines.append("📭 هنوز پروکسی ثبت نشده است.")

    lines.append(
        "\n💡 <i>سرور تپسی (آروان) معمولاً روی IP خارج خطای 403 می‌دهد؛ استفاده از پروکسی ایران توصیه می‌شود.</i>\n"
        "<b>فرمت‌های پشتیبانی‌شده:</b>\n"
        "<code>http://user:pass@ip:port</code> | <code>ip:port:user:pass</code>\n"
        "<code>socks5://user:pass@ip:port</code> | <code>ip:port</code>"
    )
    return "\n".join(lines)


# ======================== ارسال خروجی‌ها و اجرای اسکن پس‌زمینه ========================
async def send_output_file(message, records: list, action_key: str, scope: str = "db", not_found: list = None):
    now_tag = datetime.now().strftime("%Y%m%d_%H%M%S")
    prefix = "Batch" if scope == "batch" else "DB"

    if action_key.startswith("inline_"):
        mode = action_key.replace("inline_", "", 1)
        html_txt = await asyncio.to_thread(build_inline_discounts_list_html, records, mode, 18)
        await safe_reply_html(message, html_txt, reply_markup=kb_discounts_menu(scope=scope))
        return

    if action_key.startswith("txt_"):
        mode = action_key.replace("txt_", "", 1)
        content = await asyncio.to_thread(
            build_discounts_txt_report, records, mode, f"{prefix}-{mode}", not_found
        )
        doc = io.BytesIO(content.encode("utf-8"))
        doc.name = f"Tapsi_{prefix}_Discounts_{mode}_{now_tag}.txt"
        await message.reply_document(
            doc,
            caption=f"📄 <b>گزارش متنی تخفیف‌های تپسی ({esc(mode)})</b>",
            parse_mode="HTML",
        )
        return

    if action_key.startswith("keys_"):
        mode = action_key.replace("keys_", "", 1)
        content = await asyncio.to_thread(build_license_keys_txt, records, mode)
        doc = io.BytesIO(content.encode("utf-8"))
        doc.name = f"Tapsi_{prefix}_Keys_{mode}_{now_tag}.txt"
        await message.reply_document(
            doc,
            caption=f"🔑 <b>کلیدهای لایسنس فیلترشده ({esc(mode)})</b>",
            parse_mode="HTML",
        )
        return

    if action_key.startswith("csv_"):
        mode = action_key.replace("csv_", "", 1)
        csv_bytes = await asyncio.to_thread(build_discounts_csv_bytes, records, mode)
        doc = io.BytesIO(csv_bytes)
        doc.name = f"Tapsi_{prefix}_Discounts_{mode}_{now_tag}.csv"
        await message.reply_document(
            doc,
            caption="📊 <b>خروجی اکسل (CSV) گزارش تخفیف‌های تپسی</b>",
            parse_mode="HTML",
        )
        return

    if action_key.startswith("json_"):
        mode = action_key.replace("json_", "", 1)
        js_bytes = await asyncio.to_thread(build_discounts_json_bytes, records, mode, not_found)
        doc = io.BytesIO(js_bytes)
        doc.name = f"Tapsi_{prefix}_Discounts_{mode}_{now_tag}.json"
        await message.reply_document(
            doc,
            caption="📦 <b>خروجی JSON گزارش تخفیف‌های تپسی</b>",
            parse_mode="HTML",
        )


async def execute_batch_check(message, user_id: int, raw_text: str):
    if user_id in _STARTING_SCANS or (user_id in ACTIVE_SCANS and not ACTIVE_SCANS[user_id]["task"].done()):
        await safe_reply_html(
            message,
            "⏳ یک اسکن فعال در حال اجراست. برای توقف از <code>/stop_scan</code> استفاده کنید.",
            reply_markup=kb_scan_progress(),
        )
        return

    _STARTING_SCANS.add(user_id)
    task_started = False
    try:
        queries = extract_queries_from_input(raw_text)
        if not queries:
            await safe_reply_html(
                message,
                "⚠️ هیچ کلید لایسنس، شماره موبایل یا کد همکاری در ورودی یافت نشد.",
                reply_markup=kb_discounts_menu("db"),
            )
            return

        matched, not_found = await run_db(resolve_records_by_queries, queries)
        if not matched:
            await safe_reply_html(
                message,
                f"❌ هیچ‌کدام از <code>{len(queries)}</code> مورد ارسالی در دیتابیس یافت نشد.",
                reply_markup=kb_discounts_menu("db"),
            )
            return

        proxy_cfg = await run_db(get_proxy_config)
        p_info = (
            f"پروکسی ({len(proxy_cfg.get('proxies', []))} مورد)"
            if proxy_cfg.get("enabled")
            else "اتصال مستقیم"
        )
        status_msg = await safe_reply_html(
            message,
            f"⏳ <b>اسکن تخفیف‌های لیست آغاز شد...</b>\n\n"
            f"📊 پیشرفت: <code>0/{len(matched)}</code> (0%)\n"
            f"🛡 مسیر اتصال: <b>{esc(p_info)}</b>\n"
            f"⚡ همزمانی: <code>{proxy_cfg.get('concurrency', 15)}</code>",
            reply_markup=kb_scan_progress(),
        )

        cancel_event = asyncio.Event()

        async def on_progress(done, total, with_d, exp_c, blk_c, err_c):
            pct = int((done / total) * 100) if total else 100
            text = (
                f"⏳ <b>اسکن تخفیف‌های لیست در حال انجام است...</b>\n\n"
                f"📊 پیشرفت: <code>{done}/{total}</code> ({pct}%)\n"
                f"🎁 تخفیف‌دار: <code>{with_d}</code> | 🔴 منقضی: <code>{exp_c}</code> | 🟠 ۴۰۳: <code>{blk_c}</code> | ⚠️ خطا: <code>{err_c}</code>\n"
                f"🛡 مسیر: <b>{esc(p_info)}</b>"
            )
            try:
                await status_msg.edit_text(text, reply_markup=kb_scan_progress(), parse_mode="HTML")
            except Exception:
                pass

        async def runner():
            t0 = time.monotonic()
            try:
                updated = await scan_records_discounts(
                    matched, progress_callback=on_progress, cancel_event=cancel_event
                )
                await run_db(
                    save_last_batch,
                    user_id,
                    [r.get("license_key") for r in updated if r.get("license_key")],
                    not_found,
                )
                elapsed = round(time.monotonic() - t0, 1)
                heading = (
                    f"نتیجه اسکن لیست ({elapsed} ثانیه)"
                    if not cancel_event.is_set()
                    else f"اسکن لیست متوقف شد ({elapsed} ثانیه)"
                )
                summary_html = build_summary_html(updated, heading, not_found=not_found)
                try:
                    await status_msg.edit_text(summary_html, reply_markup=kb_discounts_menu("batch"), parse_mode="HTML")
                except Exception:
                    await safe_reply_html(message, summary_html, reply_markup=kb_discounts_menu("batch"))

                # ارسال خودکار فایل لاگ کامل پایان عملیات
                now_tag = datetime.now().strftime("%Y%m%d_%H%M%S")
                log_txt = await asyncio.to_thread(build_scan_logs_txt, updated, "اسکن لیست", not_found)
                doc = io.BytesIO(log_txt.encode("utf-8"))
                doc.name = f"Tapsi_Batch_Logs_{now_tag}.txt"
                await message.reply_document(
                    doc,
                    caption=f"📜 <b>فایل لاگ کامل اسکن لیست ({len(updated)} اکانت در {elapsed} ثانیه)</b>",
                    parse_mode="HTML",
                )
            finally:
                ACTIVE_SCANS.pop(user_id, None)

        task = asyncio.create_task(runner())
        ACTIVE_SCANS[user_id] = {"cancel": cancel_event, "task": task, "started_at": time.monotonic()}
        task_started = True
    finally:
        if not task_started or user_id in _STARTING_SCANS:
            _STARTING_SCANS.discard(user_id)


async def start_background_db_scan(message, user_id: int, total_count: int, only_expired: bool = False):
    """اسکن جریانی (Keyset Pagination) کل دیتابیس یا سشن‌های منقضی PostgreSQL با تمدید خودکار توکن."""
    if user_id in _STARTING_SCANS or (user_id in ACTIVE_SCANS and not ACTIVE_SCANS[user_id]["task"].done()):
        await safe_reply_html(
            message,
            "⏳ یک اسکن فعال در حال اجراست. برای توقف از دکمه زیر یا <code>/stop_scan</code> استفاده کنید.",
            reply_markup=kb_scan_progress(),
        )
        return

    _STARTING_SCANS.add(user_id)
    try:
        proxy_cfg = await run_db(get_proxy_config)
        p_info = (
            f"پروکسی ({len(proxy_cfg.get('proxies', []))} مورد)"
            if proxy_cfg.get("enabled")
            else "اتصال مستقیم"
        )
        scan_title = "احیا و اسکن سشن‌های منقضی" if only_expired else "اسکن جریانی کل دیتابیس PostgreSQL"
        status_msg = await safe_reply_html(
            message,
            f"⏳ <b>{scan_title} آغاز شد...</b>\n\n"
            f"📊 پیشرفت: <code>0/{total_count}</code> (0%)\n"
            f"🛡 مسیر اتصال: <b>{esc(p_info)}</b>\n"
            f"⚡ همزمانی: <code>{proxy_cfg.get('concurrency', 15)}</code>\n"
            f"♻️ تمدید خودکار توکن (Refresh): <b>فعال</b>",
            reply_markup=kb_scan_progress(),
        )

        cancel_event = asyncio.Event()

        async def runner():
            t0 = time.monotonic()
            done_total = 0
            with_d = 0
            exp_c = 0
            blk_c = 0
            err_c = 0
            refreshed_total = 0
            last_progress_ts = 0.0
            light_results = []
            after_key = ""
            batch_size = 40
            try:
                while not cancel_event.is_set():
                    fetcher = fetch_expired_license_batch_for_scan if only_expired else fetch_license_batch_for_scan
                    batch = await run_db(fetcher, after_key, batch_size)
                    if not batch:
                        break
                    after_key = batch[-1].get("license_key") or ""

                    async def on_batch_progress(b_done, b_total, b_wd, b_ex, b_bk, b_er):
                        nonlocal last_progress_ts
                        now_m = time.monotonic()
                        if (now_m - last_progress_ts) < 2.2:
                            return
                        last_progress_ts = now_m
                        cur_done = done_total + b_done
                        denom = max(total_count, cur_done)
                        pct = int((cur_done / denom) * 100) if denom else 100
                        text = (
                            f"⏳ <b>اسکن آنلاین دیتابیس در حال انجام است...</b>\n\n"
                            f"📊 پیشرفت: <code>{cur_done}/{denom}</code> ({pct}%)\n"
                            f"🎁 تخفیف‌دار: <code>{with_d + b_wd}</code> | 🔴 منقضی: <code>{exp_c + b_ex}</code> | 🟠 ۴۰۳: <code>{blk_c + b_bk}</code> | ⚠️ خطا: <code>{err_c + b_er}</code>\n"
                            f"🛡 مسیر: <b>{esc(p_info)}</b>"
                        )
                        try:
                            await status_msg.edit_text(text, reply_markup=kb_scan_progress(), parse_mode="HTML")
                        except Exception:
                            pass

                    updated_batch = await scan_records_discounts(
                        batch,
                        progress_callback=on_batch_progress,
                        cancel_event=cancel_event,
                        proxy_cfg=proxy_cfg,
                    )
                    for r in updated_batch:
                        done_total += 1
                        di = r.get("discounts_info") or {}
                        if di.get("refreshed"):
                            refreshed_total += 1
                        st = di.get("status")
                        if st == "ok" and safe_int(di.get("total_discounts"), 0) > 0:
                            with_d += 1
                        elif st == "expired":
                            exp_c += 1
                        elif st == "blocked_403":
                            blk_c += 1
                        elif st != "ok":
                            err_c += 1
                        light_r = dict(r)
                        light_r.pop("cookies", None)
                        light_r.pop("local_storage", None)
                        light_results.append(light_r)

                    if not after_key:
                        break

                elapsed = round(time.monotonic() - t0, 1)
                heading = (
                    f"{'گزارش احیا و اسکن منقضی‌ها' if only_expired else 'گزارش کامل اسکن دیتابیس'} ({elapsed} ثانیه)"
                    if not cancel_event.is_set()
                    else f"اسکن متوقف شد ({elapsed} ثانیه)"
                )
                summary_html = build_summary_html(light_results, heading)
                if refreshed_total > 0:
                    summary_html += f"\n♻️ نشست‌های احیاشده با RefreshToken: <b>{refreshed_total}</b>"
                try:
                    await status_msg.edit_text(summary_html, reply_markup=kb_discounts_menu("db"), parse_mode="HTML")
                except Exception:
                    await safe_reply_html(message, summary_html, reply_markup=kb_discounts_menu("db"))

                now_tag = datetime.now().strftime("%Y%m%d_%H%M%S")
                log_txt = await asyncio.to_thread(build_scan_logs_txt, light_results, "اسکن کل دیتابیس")
                doc = io.BytesIO(log_txt.encode("utf-8"))
                doc.name = f"Tapsi_DB_Logs_{now_tag}.txt"
                await message.reply_document(
                    doc,
                    caption=f"📜 <b>فایل لاگ کامل اسکن دیتابیس ({len(light_results)} اکانت در {elapsed} ثانیه)</b>",
                    parse_mode="HTML",
                )
            finally:
                ACTIVE_SCANS.pop(user_id, None)

        task = asyncio.create_task(runner())
        ACTIVE_SCANS[user_id] = {"cancel": cancel_event, "task": task, "started_at": time.monotonic()}
    finally:
        _STARTING_SCANS.discard(user_id)


# ======================== هندلرهای دستورات تلگرام ========================
async def start_tapsi_bot(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user:
        return
    uid = update.effective_user.id
    if not is_admin(uid):
        await safe_reply_html(
            update.effective_message,
            f"⛔️ شما دسترسی ادمین ندارید.\nآیدی عددی شما جهت ثبت در <code>ALLOWED_USER_IDS</code>:\n<code>{uid}</code>",
        )
        return
    context.user_data.pop("awaiting_input", None)
    welcome = await run_db(get_welcome_text)
    await safe_reply_html(update.effective_message, welcome, reply_markup=kb_tapsi_admin())


async def proxy_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    cfg = await run_db(get_proxy_config)
    await safe_reply_html(update.effective_message, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))


async def set_proxy_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    raw_input = " ".join(context.args) if context.args else ""
    proxies = extract_proxies_from_text(raw_input)
    if not proxies:
        await safe_reply_html(
            update.effective_message,
            "⚠️ فرمت پروکسی معتبر نیست.\nمثال:\n<code>/set_proxy http://user:pass@ip:port</code>",
        )
        return
    cfg = await run_db(get_proxy_config)
    cfg["proxies"] = proxies
    cfg["enabled"] = True
    cfg["mode"] = "rotate" if len(proxies) > 1 else "single"
    await run_db(save_proxy_config, cfg)
    await safe_reply_html(
        update.effective_message,
        f"✅ <b>{len(proxies)}</b> پروکسی ذخیره و فعال شد.\n\n" + get_proxy_menu_text(cfg),
        reply_markup=kb_proxy_menu(cfg),
    )


async def proxy_off_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    cfg = await run_db(get_proxy_config)
    cfg["enabled"] = False
    await run_db(save_proxy_config, cfg)
    await safe_reply_html(
        update.effective_message,
        "⚪️ پروکسی خاموش شد (اتصال مستقیم فعال است).",
        reply_markup=kb_proxy_menu(cfg),
    )


async def run_proxy_test(message):
    cfg = await run_db(get_proxy_config)
    timeout = safe_int(cfg.get("timeout"), 8)
    proxies = cfg.get("proxies") or []
    wait_msg = await safe_reply_html(message, "🧪 در حال تست اتصال به سرور تپسی...")

    if cfg.get("enabled") and proxies:
        targets = proxies[:5]
        results = await asyncio.gather(*[_async_test_proxy(p, timeout=timeout) for p in targets])
        lines = [
            "━━━━━━━━━━━━━━━━━━━━━━",
            f"🧪 <b>نتیجه تست اتصال به تپسی ({len(targets)} پروکسی اول)</b>",
            "━━━━━━━━━━━━━━━━━━━━━━",
        ]
        for i, res in enumerate(results, start=1):
            badge = "🟢 سالم" if res["ok"] else "🔴 ناموفق"
            lines.append(
                f"{i}. {badge} | <code>{esc(res['proxy'])}</code> | HTTP <code>{res['status']}</code> ({res['latency_ms']}ms)"
                + (f"\n   └ <i>{esc(res['error'][:65])}</i>" if res["error"] else "")
            )
    else:
        res = await _async_test_proxy("", timeout=timeout)
        badge = "🟢 سالم" if res["ok"] else "🔴 ناموفق"
        lines = [
            "━━━━━━━━━━━━━━━━━━━━━━",
            "🧪 <b>نتیجه تست اتصال مستقیم به تپسی</b>",
            "━━━━━━━━━━━━━━━━━━━━━━",
            f"وضعیت: <b>{badge}</b> | HTTP <code>{res['status']}</code> ({res['latency_ms']}ms)",
        ]
        if res["error"]:
            lines.append(f"خطا: <code>{esc(res['error'])}</code>")

    try:
        await wait_msg.edit_text("\n".join(lines), reply_markup=kb_proxy_menu(cfg), parse_mode="HTML")
    except Exception:
        await safe_reply_html(message, "\n".join(lines), reply_markup=kb_proxy_menu(cfg))


async def test_proxy_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    await run_proxy_test(update.effective_message)


async def logs_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    await safe_reply_html(update.effective_message, get_request_logs_html(), reply_markup=kb_back_to_main())


async def stop_scan_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    uid = update.effective_user.id
    info = ACTIVE_SCANS.get(uid)
    if info and not info["task"].done():
        info["cancel"].set()
        await safe_reply_html(update.effective_message, "⛔ درخواست توقف اسکن ارسال شد. تا لحظاتی دیگر گزارش و لاگ ارسال می‌شود.")
    else:
        await safe_reply_html(update.effective_message, "ℹ️ در حال حاضر هیچ اسکن فعالی در حال اجرا نیست.")


async def migrate_redis_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """انتقال دستی و ایمن اطلاعات از Redis قدیمی به PostgreSQL: /migrate_redis"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    if not REDIS_URL:
        await safe_reply_html(
            update.effective_message,
            "⚠️ متغیر محیطی <code>REDIS_URL</code> تنظیم نشده است.\n"
            "برای انتقال دیتای قدیمی از Redis، ابتدا <code>REDIS_URL</code> را در Railway/Render نگه دارید و دوباره <code>/migrate_redis</code> را بزنید.",
        )
        return
    wait_msg = await safe_reply_html(
        update.effective_message,
        "⏳ <b>در حال انتقال دیتابیس قدیمی Redis به PostgreSQL...</b>\n"
        "<i>(دیتای داخل Redis دست‌نخورده باقی می‌ماند.)</i>",
    )
    try:
        res = await run_db(migrate_from_redis_to_postgres, True)
        if not res.get("ok"):
            await wait_msg.edit_text(
                f"❌ <b>مهاجرت ناموفق بود:</b>\n<code>{esc(res.get('error', 'خطای نامشخص'))}</code>",
                parse_mode="HTML",
            )
            return
        msg = (
            "✅ <b>مهاجرت دستی Redis → PostgreSQL با موفقیت انجام شد!</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━━\n"
            f"🚕 لایسنس‌های منتقل/به‌روز‌شده: <code>{res.get('migrated_licenses', 0)}</code>\n"
            f"👥 همکاران منتقل/به‌روز‌شده: <code>{res.get('migrated_partners', 0)}</code>\n"
            f"⚙️ تنظیمات منتقل‌شده: <code>{res.get('migrated_settings', 0)}</code>\n"
            f"⏭ موارد ردشده: <code>{res.get('skipped', 0)}</code>\n"
            f"🗄 مجموع لایسنس‌های فعلی PostgreSQL: <code>{res.get('total_pg_licenses', 0)}</code>\n\n"
            "💡 <i>دیتای داخل Redis دست‌نخورده است.</i>"
        )
        await wait_msg.edit_text(msg, parse_mode="HTML", reply_markup=kb_database_menu())
    except Exception as e:
        await wait_msg.edit_text(f"❌ خطا در مهاجرت:\n<code>{esc(e)}</code>", parse_mode="HTML")


async def check_discounts_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """بررسی آنلاین تخفیف یک یا چند لایسنس/شماره: /check TAPSI-XXXX-XXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای بررسی تخفیف:</b>\n"
            "<code>/check TAPSI-XXXX-XXXX</code>\n"
            "<code>/check 09123456789</code>\n"
            "<i>برای بررسی دسته‌جمعی می‌توانید چند لایسنس یا فایل TXT بفرستید.</i>",
        )
        return

    raw_text = " ".join(context.args)
    queries = extract_queries_from_input(raw_text)
    if len(queries) > 1:
        await execute_batch_check(update.effective_message, update.effective_user.id, raw_text)
        return

    matched, _ = await run_db(resolve_records_by_queries, queries)
    if not matched:
        await safe_reply_html(update.effective_message, f"❌ هیچ رکوردی برای <code>{esc(queries[0])}</code> یافت نشد.")
        return

    if len(matched) > 1:
        await execute_batch_check(update.effective_message, update.effective_user.id, raw_text)
        return

    rec = matched[0]
    wait_msg = await safe_reply_html(
        update.effective_message,
        f"⏳ در حال بررسی آنلاین تخفیف‌های <code>{esc(rec.get('phone_number', '-'))}</code> ...",
    )
    proxy_cfg = await run_db(get_proxy_config)
    di = await inspect_tapsi_account_discounts(
        rec.get("cookies", ""), rec.get("local_storage", "{}"), proxy_cfg=proxy_cfg
    )
    rec["discounts_info"] = di
    if rec.get("license_key"):
        await run_db(save_license_discounts, rec["license_key"], di)
    text = format_single_account_discounts_html(rec)
    try:
        await wait_msg.edit_text(text, reply_markup=kb_discounts_menu("db"), parse_mode="HTML")
    except Exception:
        await safe_reply_html(update.effective_message, text, reply_markup=kb_discounts_menu("db"))


async def check_all_discounts_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    total_lics = await run_db(count_tapsi_licenses)
    if total_lics <= 0:
        await safe_reply_html(update.effective_message, "⚠️ دیتابیس خالی است!")
        return
    await start_background_db_scan(update.effective_message, update.effective_user.id, total_lics)


def _format_rebuild_report_html(res: dict) -> str:
    if not res.get("ok"):
        return f"❌ خطا در بازسازی دیتابیس: <code>{esc(res.get('error', 'نامشخص'))}</code>"
    is_dry = bool(res.get("dry_run", True))
    title = "پیش‌نمایش بازسازی و پاکسازی دیتابیس" if is_dry else "بازسازی و پاکسازی دیتابیس انجام شد"
    action_note = (
        "\n\n💡 <i>این فقط پیش‌نمایش است و هنوز هیچ رکوردی تغییر نکرده است. برای اجرا دکمه زیر را بزنید.</i>"
        if is_dry
        else "\n\n✅ <i>تمامی شماره‌های واقعی جایگزین و رکوردهای تکراری حذف شدند. اکنون می‌توانید «احیا و اسکن منقضی‌ها» را اجرا کنید.</i>"
    )
    return (
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        f"🛠 <b>{title}</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n\n"
        f"🗂 کل رکوردهای بررسی‌شده: <code>{res['total_scanned']}</code>\n"
        f"📱 شماره‌های قابل اصلاح / اصلاح‌شده: <code>{res['phones_fixed']}</code>\n"
        f"👯 گروه‌های اکانت تکراری: <code>{res['duplicate_groups']}</code>\n"
        f"🗑 رکوردهای تکراری {'قابل حذف' if is_dry else 'حذف‌شده'}: <code>{res['duplicates_removed']}</code>\n"
        f"✨ اکانت‌های یکتای باقی‌مانده: <b>{res['unique_remaining']}</b>\n"
        "──────────────────────\n"
        f"🟢 نشست‌های سالم فعلی: <code>{res['healthy_count']}</code>\n"
        f"♻️ منقضی دارای RefreshToken معتبر (قابل تلاش برای احیا): <code>{res['refreshable_expired']}</code>\n"
        f"🔴 منقضی بدون RefreshToken معتبر: <code>{res['unrecoverable_expired']}</code>"
        f"{action_note}"
    )


async def rebuild_db_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """پیش‌نمایش و اجرای بازسازی شماره‌ها و حذف تکراری‌های دیتابیس: /rebuild_db"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    wait_msg = await safe_reply_html(update.effective_message, "⏳ در حال آنالیز کل دیتابیس برای شناسایی شماره‌های اشتباه و اکانت‌های تکراری...")
    res = await run_db(rebuild_and_deduplicate_database, True)
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ اجرای بازسازی و حذف تکراری‌ها", callback_data="tapsi_rebuild_execute")],
        [InlineKeyboardButton("🔙 منوی دیتابیس", callback_data="tapsi_menu_database")],
    ]) if res.get("ok") else kb_database_menu()
    try:
        await wait_msg.edit_text(_format_rebuild_report_html(res), reply_markup=kb, parse_mode="HTML")
    except Exception:
        await safe_reply_html(update.effective_message, _format_rebuild_report_html(res), reply_markup=kb)


async def revive_expired_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """احیا و اسکن سشن‌های منقضی با RefreshToken: /revive_expired"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    exp_cnt = await run_db(count_expired_tapsi_licenses)
    if exp_cnt <= 0:
        await safe_reply_html(update.effective_message, "✅ هیچ نشست منقضی یا بررسی‌نشده‌ای در دیتابیس وجود ندارد.")
        return
    await start_background_db_scan(update.effective_message, update.effective_user.id, exp_cnt, only_expired=True)


async def add_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """ساخت کد اشتراک با محدودیت تعداد لایسنس برای همکار: /add_user Ali 50"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if len(context.args) < 2:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای اعطای مجوز و ساخت کد اشتراک:</b>\n\n"
            "<code>/add_user نام_کاربر تعداد_مجاز</code>\n\n"
            "📌 <b>مثال (سهمیه ۵۰ لایسنس برای علی):</b>\n"
            "<code>/add_user Ali 50</code>",
        )
        return

    name = context.args[0].strip()
    try:
        limit = int(context.args[1].strip())
        if limit <= 0:
            raise ValueError()
    except ValueError:
        await safe_reply_html(update.effective_message, "⚠️ تعداد مجاز باید یک عدد صحیح مثبت باشد.")
        return

    pdata = await run_db(create_partner_record, name, limit)
    if pdata is None:
        await safe_reply_html(update.effective_message, "❌ دیتابیس PostgreSQL متصل نیست!")
        return
    if pdata is False:
        await safe_reply_html(update.effective_message, "❌ خطا در ساخت کد یکتا، دوباره تلاش کنید.")
        return

    code = pdata["code"]
    msg = (
        "✅ <b>کد اشتراک و مجوز تپسی با موفقیت صادر شد!</b>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        f"👤 نام کاربر: <code>{esc(name)}</code>\n"
        f"🔑 کد اشتراک: <code>{esc(code)}</code>\n"
        f"🎯 سقف مجاز ساخت لایسنس: <code>{limit}</code> عدد\n"
        f"📊 مصرف شده: <code>0 / {limit}</code>\n"
        "━━━━━━━━━━━━━━━━━━━━━━\n"
        "💡 بدون وارد کردن این کد در اپلیکیشن HyperLink، امکان صدور هیچ لایسنسی وجود ندارد."
    )
    await safe_reply_html(update.effective_message, msg)


async def set_limit_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """تغییر یا شارژ سقف مجاز یک کد اشتراک: /set_limit SUB-XXXXXX 100"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if len(context.args) < 2:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای تغییر سقف سهمیه:</b>\n<code>/set_limit SUB-XXXXXX 100</code>",
        )
        return

    code = context.args[0].strip().upper()
    try:
        new_limit = int(context.args[1].strip())
        if new_limit < 0:
            raise ValueError()
    except ValueError:
        await safe_reply_html(update.effective_message, "⚠️ سقف جدید باید یک عدد صحیح باشد.")
        return

    pdata = await run_db(update_partner_limit, code, new_limit)
    if not pdata:
        await safe_reply_html(update.effective_message, f"❌ کد اشتراک <code>{esc(code)}</code> یافت نشد.")
        return

    rem = max(0, new_limit - int(pdata.get("used", 0)))
    await safe_reply_html(
        update.effective_message,
        f"✅ سقف مجاز کاربر <code>{esc(pdata.get('name'))}</code> (<code>{esc(code)}</code>) به <code>{new_limit}</code> لایسنس تغییر یافت.\n"
        f"📊 وضعیت فعلی: <code>{pdata.get('used', 0)} / {new_limit}</code> (باقی‌مانده: <code>{rem}</code>)",
    )


async def reset_used_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """صفر کردن شمارنده مصرف یک کد اشتراک: /reset_used SUB-XXXXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای ریست مصرف همکار:</b>\n<code>/reset_used SUB-XXXXXX</code>",
        )
        return

    code = context.args[0].strip().upper()
    pdata = await run_db(reset_partner_used, code)
    if not pdata:
        await safe_reply_html(update.effective_message, f"❌ کد اشتراک <code>{esc(code)}</code> یافت نشد.")
        return

    await safe_reply_html(
        update.effective_message,
        f"🔄 شمارنده مصرف <code>{esc(pdata.get('name'))}</code> (<code>{esc(code)}</code>) صفر شد.\n"
        f"📊 سهمیه فعلی: <code>0 / {pdata.get('limit', 0)}</code>",
    )


async def block_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """مسدود کردن کد اشتراک همکار: /block_user SUB-XXXXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای مسدودسازی کد اشتراک:</b>\n<code>/block_user SUB-XXXXXX</code>",
        )
        return

    code = context.args[0].strip().upper()
    pdata = await run_db(set_partner_active, code, False)
    if not pdata:
        await safe_reply_html(update.effective_message, f"❌ کد اشتراک <code>{esc(code)}</code> یافت نشد.")
        return

    await safe_reply_html(
        update.effective_message,
        f"🚫 دسترسی کد اشتراک <code>{esc(code)}</code> متعلق به <code>{esc(pdata.get('name'))}</code> مسدود شد.\n"
        f"برای فعال‌سازی مجدد: <code>/unblock_user {esc(code)}</code>",
    )


async def unblock_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """رفع مسدودیت کد اشتراک همکار: /unblock_user SUB-XXXXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای فعال‌سازی مجدد کد اشتراک:</b>\n<code>/unblock_user SUB-XXXXXX</code>",
        )
        return

    code = context.args[0].strip().upper()
    pdata = await run_db(set_partner_active, code, True)
    if not pdata:
        await safe_reply_html(update.effective_message, f"❌ کد اشتراک <code>{esc(code)}</code> یافت نشد.")
        return

    await safe_reply_html(
        update.effective_message,
        f"🟢 دسترسی کد اشتراک <code>{esc(code)}</code> متعلق به <code>{esc(pdata.get('name'))}</code> مجدداً فعال شد.\n"
        f"📊 وضعیت سهمیه: <code>{pdata.get('used', 0)} / {pdata.get('limit', 0)}</code>",
    )


async def del_user_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """حذف کامل یک کد اشتراک همکار: /del_user SUB-XXXXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return

    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای حذف کد اشتراک:</b>\n<code>/del_user SUB-XXXXXX</code>",
        )
        return

    code = context.args[0].strip().upper()
    pdata = await run_db(delete_partner_record, code)
    if pdata:
        await safe_reply_html(
            update.effective_message,
            f"🗑 کد اشتراک <code>{esc(code)}</code> ({esc(pdata.get('name', '-'))}) به‌صورت کامل حذف شد.",
        )
    else:
        await safe_reply_html(update.effective_message, f"❌ کد اشتراک <code>{esc(code)}</code> یافت نشد.")


async def get_license_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """جستجوی لایسنس، شماره موبایل یا کد همکار: /get TAPSI-XXXX-XXXX"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای جستجو:</b>\n"
            "<code>/get TAPSI-XXXX-XXXX</code>\n"
            "<code>/get 09123456789</code>\n"
            "<code>/get SUB-XXXXXX</code>",
        )
        return

    query_str = context.args[0].strip()
    matched, _ = await run_db(resolve_records_by_queries, [query_str])
    if not matched:
        await safe_reply_html(update.effective_message, f"❌ هیچ رکوردی برای <code>{esc(query_str)}</code> یافت نشد.")
        return

    for item in matched[:5]:
        lic = item.get("license_key", "-")
        phone = item.get("phone_number", "نامشخص")
        created = item.get("created_at", "-")
        partner_name = item.get("partner_name", "نامشخص")
        partner_code = item.get("partner_code", "-")
        di = item.get("discounts_info") or {}
        td = safe_int(di.get("total_discounts"), safe_int(item.get("total_discounts"), 0))

        payload_bytes = json.dumps(item, ensure_ascii=False, indent=2).encode("utf-8")
        doc = io.BytesIO(payload_bytes)
        doc.name = f"{lic}_{phone}.json"
        caption = (
            "🔍 <b>اطلاعات لایسنس تپسی یافت‌شده:</b>\n\n"
            f"🔑 لایسنس: <code>{esc(lic)}</code>\n"
            f"📱 شماره: <code>{esc(phone)}</code>\n"
            f"👤 سازنده: <code>{esc(partner_name)}</code> (<code>{esc(partner_code)}</code>)\n"
            f"🎁 تخفیف‌های ذخیره‌شده: <code>{td}</code>\n"
            f"⏰ زمان ثبت: <code>{esc(created)}</code>\n"
            f"🎟 بررسی آنلاین: <code>/check {esc(lic)}</code>\n"
            f"🗑 حذف سریع: <code>/delete {esc(lic)}</code>"
        )
        await update.effective_message.reply_document(doc, caption=caption, parse_mode="HTML")


async def delete_tapsi_license(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای حذف لایسنس:</b>\n<code>/delete TAPSI-XXXX-XXXX</code>",
        )
        return

    target = context.args[0].strip()
    if await run_db(delete_license_record, target):
        await safe_reply_html(update.effective_message, f"✅ لایسنس <code>{esc(target)}</code> با موفقیت از دیتابیس حذف شد.")
    else:
        await safe_reply_html(update.effective_message, f"⚠️ لایسنس <code>{esc(target)}</code> در دیتابیس یافت نشد.")


async def backup_now_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """ارسال دستی بکاپ کامل دیتابیس به کانال تنظیم‌شده یا چت فعلی: /backup"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    cfg = await run_db(get_backup_config)
    target_ch = cfg.get("channel_id")
    if target_ch:
        await safe_reply_html(update.effective_message, "⏳ در حال ارسال بکاپ کامل دیتابیس به کانال...")
        ok, msg = await send_redis_backup_to_chat(context.bot, target_ch, reason="بکاپ دستی (/backup)")
        if ok:
            cfg["last_backup_ts"] = time.time()
            cfg["last_backup_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            await run_db(save_backup_config, cfg)
            await safe_reply_html(update.effective_message, f"✅ {esc(msg)}\n📢 کانال: <code>{esc(target_ch)}</code>")
        else:
            await safe_reply_html(update.effective_message, f"❌ خطا در ارسال بکاپ به کانال:\n<code>{esc(msg)}</code>")
    else:
        await safe_reply_html(update.effective_message, "⏳ کانال بکاپ تنظیم نشده است؛ فایل بکاپ کامل در همین چت ارسال می‌شود...")
        ok, msg = await send_redis_backup_to_chat(context.bot, update.effective_chat.id, reason="بکاپ دستی (/backup)")
        if not ok:
            await safe_reply_html(update.effective_message, f"❌ خطا در ساخت بکاپ:\n<code>{esc(msg)}</code>")


async def set_backup_channel_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """تنظیم آیدی کانال بکاپ خودکار: /set_backup_channel -1001234567890"""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    if not context.args:
        await safe_reply_html(
            update.effective_message,
            "⚠️ <b>راهنمای تنظیم کانال بکاپ:</b>\n"
            "<code>/set_backup_channel -1001234567890</code>\n"
            "یا <code>/set_backup_channel @channel_username</code>",
        )
        return
    ch_id = context.args[0].strip()
    cfg = await run_db(get_backup_config)
    cfg["channel_id"] = ch_id
    cfg["enabled"] = True
    await run_db(save_backup_config, cfg)
    await safe_reply_html(
        update.effective_message,
        f"✅ کانال بکاپ خودکار روی <code>{esc(ch_id)}</code> تنظیم و فعال شد (هر <code>{int(cfg.get('interval_hours', 6))}</code> ساعت).",
        reply_markup=kb_backup_menu(cfg),
    )


async def restore_link_cmd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """ساخت لینک امن وب برای آپلود و بازیابی فایل‌های بکاپ حجیم بالای ۲۰ مگابایت."""
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    token = create_restore_token(1800)
    if PUBLIC_BASE_URL:
        url = f"{PUBLIC_BASE_URL}/restore?token={token}"
        msg = (
            "🌐 <b>لینک امن بازیابی فایل حجیم (بدون محدودیت ۲۰ مگابایت تلگرام)</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━━\n\n"
            f"🔗 <a href=\"{esc(url)}\">باز کردن صفحه آپلود بکاپ</a>\n"
            f"<code>{esc(url)}</code>\n\n"
            "⏱ اعتبار لینک: <b>۳۰ دقیقه</b>\n"
            "📦 فرمت‌های مجاز: <code>.json</code>، <code>.zip</code>، <code>.gz</code>"
        )
    else:
        msg = (
            "🌐 <b>توکن امن بازیابی فایل حجیم ساخته شد:</b>\n\n"
            f"🔑 مسیر صفحه: <code>/restore?token={esc(token)}</code>\n\n"
            "💡 آدرس سرویس خود در Render/Railway را ابتدای این مسیر قرار دهید و در مرورگر باز کنید."
        )
    await safe_reply_html(update.effective_message, msg)


# ======================== هندلرهای دریافت متن و فایل (لیست لایسنس یا لیست پروکسی) ========================
async def handle_text_input(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    text = update.effective_message.text or ""
    state = context.user_data.get("awaiting_input")
    if not state:
        # تنها اگر کل خطوط/توکن‌های پیام فقط کلید TAPSI-... باشند خودکار اسکن کن
        tokens = [t.strip() for t in re.split(r"[\s,;]+", text.strip()) if t.strip()]
        if tokens and all(re.fullmatch(r"TAPSI-[A-Z0-9]{4,16}(?:-[A-Z0-9]{4,16})?", t, re.IGNORECASE) for t in tokens):
            state = "batch_discounts"
        else:
            return

    context.user_data.pop("awaiting_input", None)

    if state in ("proxy_set", "proxy_add"):
        proxies = await asyncio.to_thread(extract_proxies_from_text, text)
        if not proxies:
            pcfg = await run_db(get_proxy_config)
            await safe_reply_html(
                update.effective_message,
                "⚠️ هیچ پروکسی معتبری در متن یافت نشد.",
                reply_markup=kb_proxy_menu(pcfg),
            )
            return
        cfg = await run_db(get_proxy_config)
        if state == "proxy_set":
            cfg["proxies"] = proxies
        else:
            existing = cfg.get("proxies") or []
            seen = set(existing)
            for p in proxies:
                if p not in seen:
                    existing.append(p)
                    seen.add(p)
            cfg["proxies"] = existing
        cfg["enabled"] = True
        cfg["mode"] = "rotate" if len(cfg["proxies"]) > 1 else "single"
        await run_db(save_proxy_config, cfg)
        await safe_reply_html(
            update.effective_message,
            f"✅ <b>{len(proxies)}</b> پروکسی ثبت شد. مجموع پروکسی‌های فعال: <code>{len(cfg['proxies'])}</code>",
            reply_markup=kb_proxy_menu(cfg),
        )
        return

    if state == "batch_discounts":
        await execute_batch_check(update.effective_message, update.effective_user.id, text)
        return

    if state == "backup_set_channel":
        ch_raw = text.strip().split()[0] if text.strip() else ""
        if not ch_raw:
            bcfg = await run_db(get_backup_config)
            await safe_reply_html(
                update.effective_message,
                "⚠️ آیدی کانال نامعتبر است.",
                reply_markup=kb_backup_menu(bcfg),
            )
            return
        cfg = await run_db(get_backup_config)
        cfg["channel_id"] = ch_raw
        cfg["enabled"] = True
        await run_db(save_backup_config, cfg)
        await safe_reply_html(
            update.effective_message,
            f"✅ کانال بکاپ خودکار روی <code>{esc(ch_raw)}</code> ذخیره و فعال شد.",
            reply_markup=kb_backup_menu(cfg),
        )
        return

    if state == "partner_add":
        parts = text.strip().split()
        if len(parts) < 2 or not parts[-1].isdigit() or int(parts[-1]) <= 0:
            context.user_data["awaiting_input"] = "partner_add"
            await safe_reply_html(
                update.effective_message,
                "⚠️ فرمت نامعتبر است. لطفاً <b>نام همکار</b> و <b>تعداد سهمیه</b> را با یک فاصله بفرستید (مثلاً: <code>Ali 50</code>):",
                reply_markup=kb_cancel_input(),
            )
            return
        limit = int(parts[-1])
        name = " ".join(parts[:-1]).strip()

        pdata = await run_db(create_partner_record, name, limit)
        if pdata is None:
            await safe_reply_html(update.effective_message, "❌ دیتابیس PostgreSQL متصل نیست!")
            return
        if pdata is False:
            await safe_reply_html(update.effective_message, "❌ خطا در تولید کد اشتراک یکتا، دوباره تلاش کنید.")
            return
        txt, kb = build_partner_detail_panel(pdata)
        await safe_reply_html(update.effective_message, "✅ <b>کد اشتراک جدید ساخته شد!</b>\n\n" + txt, reply_markup=kb)
        return

    if isinstance(state, str) and state.startswith("partner_setlim:"):
        code_p = state.split(":", 1)[1].strip().upper()
        val_s = text.strip()
        if not val_s.isdigit():
            context.user_data["awaiting_input"] = state
            await safe_reply_html(
                update.effective_message,
                "⚠️ لطفاً فقط یک عدد صحیح (مثلاً <code>100</code>) ارسال کنید:",
                reply_markup=kb_cancel_input(),
            )
            return

        pdata = await run_db(update_partner_limit, code_p, int(val_s))
        if not pdata:
            await safe_reply_html(update.effective_message, "❌ کد همکار یافت نشد.", reply_markup=kb_back_to_main())
            return
        txt, kb = build_partner_detail_panel(pdata)
        await safe_reply_html(update.effective_message, "✅ <b>سقف سهمیه با موفقیت تغییر یافت!</b>\n\n" + txt, reply_markup=kb)
        return

    if state == "license_search":
        q_str = text.strip().split()[0] if text.strip() else ""
        if not q_str:
            await safe_reply_html(update.effective_message, "⚠️ ورودی خالی است.", reply_markup=kb_database_menu())
            return
        matched, _ = await run_db(resolve_records_by_queries, [q_str])
        if not matched:
            await safe_reply_html(
                update.effective_message,
                f"❌ هیچ لایسنسی برای <code>{esc(q_str)}</code> یافت نشد.",
                reply_markup=kb_database_menu(),
            )
            return
        for item in matched[:5]:
            lic = item.get("license_key", "-")
            phone = item.get("phone_number", "نامشخص")
            created = item.get("created_at", "-")
            partner_name = item.get("partner_name", "نامشخص")
            partner_code = item.get("partner_code", "-")
            di = item.get("discounts_info") or {}
            td = safe_int(di.get("total_discounts"), safe_int(item.get("total_discounts"), 0))
            payload_bytes = json.dumps(item, ensure_ascii=False, indent=2).encode("utf-8")
            doc = io.BytesIO(payload_bytes)
            doc.name = f"{lic}_{phone}.json"
            caption = (
                "🔍 <b>اطلاعات لایسنس یافت‌شده:</b>\n\n"
                f"🔑 لایسنس: <code>{esc(lic)}</code>\n"
                f"📱 شماره: <code>{esc(phone)}</code>\n"
                f"👤 سازنده: <code>{esc(partner_name)}</code> (<code>{esc(partner_code)}</code>)\n"
                f"🎁 تخفیف‌های ذخیره‌شده: <code>{td}</code>\n"
                f"⏰ زمان ثبت: <code>{esc(created)}</code>"
            )
            item_kb = InlineKeyboardMarkup([
                [
                    InlineKeyboardButton("🎟 چک تخفیف آنلاین", callback_data=f"tapsi_lic_check_{lic}"),
                    InlineKeyboardButton("🗑 حذف لایسنس", callback_data=f"tapsi_lic_del_{lic}"),
                ],
                [InlineKeyboardButton("🔙 منوی دیتابیس", callback_data="tapsi_menu_database")],
            ])
            await update.effective_message.reply_document(doc, caption=caption, parse_mode="HTML", reply_markup=item_kb)
        return


async def handle_document_input(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not update.effective_message or not update.effective_user or not is_admin(update.effective_user.id):
        return
    doc = update.effective_message.document
    if not doc:
        return

    state = context.user_data.get("awaiting_input")
    if not state:
        fname = (doc.file_name or "").lower()
        if fname.endswith((".json", ".zip", ".gz")):
            state = "restore_backup"
        elif "proxy" in fname or "proxies" in fname:
            state = "proxy_set"
        elif fname.endswith(".txt") or fname.endswith(".csv"):
            state = "batch_discounts"
        else:
            return

    context.user_data.pop("awaiting_input", None)
    if state == "restore_backup":
        try:
            tg_file = await doc.get_file()
            bio = io.BytesIO()
            await tg_file.download_to_memory(bio)
            raw_bytes = bio.getvalue()
            raw_text = await asyncio.to_thread(extract_json_text_from_bytes, raw_bytes, doc.file_name or "")
        except Exception as e:
            err_str = str(e)
            if "too big" in err_str.lower():
                token = create_restore_token(1800)
                link_line = (
                    f"\n🔗 لینک مستقیم آپلود (اعتبار ۳۰ دقیقه):\n<code>{esc(PUBLIC_BASE_URL)}/restore?token={esc(token)}</code>"
                    if PUBLIC_BASE_URL
                    else f"\n🔑 مسیر صفحه آپلود روی دامنه سرور شما:\n<code>/restore?token={esc(token)}</code>"
                )
                bcfg = await run_db(get_backup_config)
                await safe_reply_html(
                    update.effective_message,
                    "⚠️ <b>حجم فایل از محدودیت ۲۰ مگابایت تلگرام بیشتر است!</b>\n\n"
                    "دو راه ساده برای بازیابی این فایل دارید:\n"
                    "1️⃣ فایل <code>.json</code> را به <code>.zip</code> فشرده کنید (حجمش حدود ۱۰ برابر کمتر می‌شود) و همینجا بفرستید.\n"
                    "2️⃣ یا از طریق صفحه وب زیر فایل را مستقیم و بدون محدودیت حجم آپلود کنید:"
                    f"{link_line}",
                    reply_markup=kb_backup_menu(bcfg),
                )
            else:
                await safe_reply_html(update.effective_message, f"❌ خطا در خواندن فایل: <code>{esc(err_str)}</code>")
            return

        status_msg = await safe_reply_html(
            update.effective_message,
            "⏳ <b>در حال بررسی و بازیابی فایل بکاپ به دیتابیس PostgreSQL...</b>",
        )
        try:
            res = await run_db(restore_redis_backup_from_json, raw_text)
            total_lics = await run_db(count_tapsi_licenses)
            total_partners = len(await run_db(fetch_all_partners))
            mode_map = {
                "redis_dump": "بکاپ کامل ردیس (Key/TTL/Data)",
                "license_list": "لیست لایسنس‌ها",
                "wrapped_list": "لیست لایسنس‌ها (داخل آبجکت JSON)",
                "redis_entries": "آرایه رکوردهای ردیس",
                "single_license": "تک لایسنس",
                "jsonl": "JSONL (خط‌به‌خط)",
                "partner_list": "لیست همکاران",
            }
            mode_fa = mode_map.get(res["mode"], res["mode"])
            lic_restored = res.get("restored_licenses", 0)
            partner_restored = res.get("restored_partners", 0)
            header = (
                "✅ <b>بازیابی دیتابیس با موفقیت انجام شد!</b>"
                if lic_restored > 0 or partner_restored > 0
                else "⚠️ <b>فایل خوانده شد، اما هیچ لایسنسی با ساختار تپسی شناسایی نشد!</b>"
            )
            warn_line = (
                "\n\n💡 <i>بررسی کنید فایل واقعاً شامل کلیدهای <code>tapsi:license:*</code> یا فیلد <code>license_key</code>/<code>cookies</code> باشد.</i>"
                if lic_restored == 0 and total_lics == 0
                else ""
            )
            report = (
                f"{header}\n"
                "━━━━━━━━━━━━━━━━━━━━━━\n"
                f"📄 فایل: <code>{esc(doc.file_name or 'backup.json')}</code>\n"
                f"🧩 فرمت شناسایی‌شده: <b>{esc(mode_fa)}</b>\n"
                f"📥 کل کلیدهای واردشده: <code>{res['restored']}</code>\n"
                f"🚕 لایسنس‌های واردشده: <code>{lic_restored}</code>\n"
                f"👥 همکاران واردشده: <code>{partner_restored}</code>\n"
                f"⏭ موارد ردشده: <code>{res['skipped']}</code>\n"
                f"🗄 مجموع لایسنس‌های فعلی دیتابیس: <code>{total_lics}</code>\n"
                f"👥 مجموع همکاران فعلی: <code>{total_partners}</code>"
                f"{warn_line}"
            )
            await status_msg.edit_text(report, parse_mode="HTML", reply_markup=kb_database_menu())
        except json.JSONDecodeError as je:
            await status_msg.edit_text(
                f"❌ فایل ارسالی ساختار <code>JSON</code> معتبری ندارد:\n<code>{esc(str(je)[:120])}</code>",
                parse_mode="HTML",
                reply_markup=kb_database_menu(),
            )
        except Exception as e:
            await status_msg.edit_text(
                f"❌ خطا در بازیابی بکاپ:\n<code>{esc(e)}</code>",
                parse_mode="HTML",
                reply_markup=kb_database_menu(),
            )
        return

    try:
        tg_file = await doc.get_file()
        bio = io.BytesIO()
        await tg_file.download_to_memory(bio)
        raw_bytes = bio.getvalue()
        raw_text = raw_bytes.decode("utf-8-sig", errors="replace")
    except Exception as e:
        await safe_reply_html(update.effective_message, f"❌ خطا در خواندن فایل: <code>{esc(e)}</code>")
        return

    if state in ("proxy_set", "proxy_add"):
        proxies = await asyncio.to_thread(extract_proxies_from_text, raw_text)
        if not proxies:
            pcfg = await run_db(get_proxy_config)
            await safe_reply_html(
                update.effective_message,
                "⚠️ هیچ پروکسی معتبری در فایل یافت نشد.",
                reply_markup=kb_proxy_menu(pcfg),
            )
            return
        cfg = await run_db(get_proxy_config)
        if state == "proxy_set":
            cfg["proxies"] = proxies
        else:
            existing = cfg.get("proxies") or []
            seen = set(existing)
            for p in proxies:
                if p not in seen:
                    existing.append(p)
                    seen.add(p)
            cfg["proxies"] = existing
        cfg["enabled"] = True
        cfg["mode"] = "rotate" if len(cfg["proxies"]) > 1 else "single"
        await run_db(save_proxy_config, cfg)
        await safe_reply_html(
            update.effective_message,
            f"✅ <b>{len(proxies)}</b> پروکسی از فایل ذخیره شد.\n📦 مجموع پروکسی‌های فعال: <code>{len(cfg['proxies'])}</code>",
            reply_markup=kb_proxy_menu(cfg),
        )
        return

    if state == "batch_discounts":
        await execute_batch_check(update.effective_message, update.effective_user.id, raw_text)
        return


# ======================== کال‌بک‌های منوی شیشه‌ای ========================
async def tapsi_callbacks(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    if not query or not is_admin(query.from_user.id):
        if query:
            await query.answer(f"⛔️ دسترسی غیرمجاز. آیدی شما: {query.from_user.id}", show_alert=True)
        return

    uid = query.from_user.id
    data_cb = query.data or ""
    now_tag = datetime.now().strftime("%Y%m%d_%H%M%S")

    # دکمه‌هایی که نباید معطل اتصال یا پاسخ دیتابیس شوند
    if data_cb == "tapsi_stop_scan":
        info = ACTIVE_SCANS.get(uid)
        if info and not info["task"].done():
            info["cancel"].set()
            await query.answer("⛔ درخواست توقف اسکن ثبت شد", show_alert=True)
        else:
            await query.answer("اسکن فعالی در حال اجرا نیست.", show_alert=True)
        return

    if data_cb == "tapsi_view_logs":
        await query.answer()
        await safe_edit_html(query, get_request_logs_html(), reply_markup=kb_back_to_main())
        return

    if data_cb == "tapsi_help":
        await query.answer()
        help_text = (
            "━━━━━━━━━━━━━━━━━━━━━━\n"
            "🔍 <b>راهنمای دستورات مدیریتی و چکر تخفیف تپسی</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━━\n\n"
            "🎟 <b>چکر تخفیف و پروکسی:</b>\n"
            "• بررسی تکی/لیستی: <code>/check TAPSI-XXXX-XXXX</code>\n"
            "• اسکن کل دیتابیس: <code>/check_all</code>\n"
            "• احیای منقضی‌ها (Refresh): <code>/revive_expired</code>\n"
            "• بازسازی شماره‌ها و حذف تکراری: <code>/rebuild_db</code>\n"
            "• توقف اسکن فعال: <code>/stop_scan</code>\n"
            "• تنظیمات پروکسی: <code>/proxy</code> | <code>/test_proxy</code>\n"
            "• ثبت سریع پروکسی: <code>/set_proxy ip:port</code> | <code>/proxy_off</code>\n"
            "• مشاهده لاگ درخواست‌ها: <code>/logs</code>\n\n"
            "👥 <b>مدیریت مجوز همکاران:</b>\n"
            "• ساخت مجوز: <code>/add_user Ali 50</code>\n"
            "• تغییر سقف: <code>/set_limit SUB-XXXXXX 120</code>\n"
            "• ریست مصرف: <code>/reset_used SUB-XXXXXX</code>\n"
            "• مسدود / رفع مسدودیت: <code>/block_user</code> | <code>/unblock_user</code>\n"
            "• حذف کد همکار: <code>/del_user SUB-XXXXXX</code>\n\n"
            "🔍 <b>مدیریت لایسنس‌ها:</b>\n"
            "• جستجو: <code>/get TAPSI-XXXX-XXXX</code> یا <code>/get 0912...</code>\n"
            "• حذف لایسنس: <code>/delete TAPSI-XXXX-XXXX</code>\n\n"
            "📦 <b>بکاپ، بازیابی و مهاجرت دیتابیس:</b>\n"
            "• ارسال بکاپ دستی: <code>/backup</code>\n"
            "• تنظیم کانال بکاپ: <code>/set_backup_channel -100...</code>\n"
            "• لینک آپلود فایل حجیم: <code>/restore_link</code>\n"
            "• انتقال دستی از ردیس قدیمی: <code>/migrate_redis</code>\n"
            "• بازیابی دیتابیس: ارسال مستقیم فایل <code>.json / .zip / .gz</code> به ربات"
        )
        await safe_edit_html(query, help_text, reply_markup=kb_back_to_main())
        return

    pg_ok = await run_db(db_available)
    if data_cb in ("tapsi_home", "tapsi_cancel_input"):
        context.user_data.pop("awaiting_input", None)
        await query.answer("لغو شد" if data_cb == "tapsi_cancel_input" else None)
        welcome = await run_db(get_welcome_text)
        await safe_edit_html(query, welcome, reply_markup=kb_tapsi_admin())
        return

    if not pg_ok:
        await query.answer("❌ دیتابیس PostgreSQL متصل نیست! متغیر DATABASE_URL را بررسی کنید.", show_alert=True)
        return

    if data_cb == "tapsi_menu_discounts":
        await query.answer("⏳ در حال محاسبه آمار تخفیف‌ها...")
        records = await run_db(fetch_all_tapsi_records, False)
        summary = await asyncio.to_thread(build_summary_html, records, "چکر و گزارش تخفیف‌های تپسی")
        await safe_edit_html(query, summary, reply_markup=kb_discounts_menu("db"))
        return

    if data_cb == "tapsi_menu_database":
        await query.answer()
        total_lics = await run_db(count_tapsi_licenses)
        text = (
            "━━━━━━━━━━━━━━━━━━━━━━\n"
            "📂 <b>دیتابیس و خروجی‌های نشست تپسی (PostgreSQL)</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━━\n\n"
            f"🗄 کل لایسنس‌های موجود: <code>{total_lics}</code>\n"
            "نوع گزارش یا عملیات مورد نظر را انتخاب کنید:"
        )
        await safe_edit_html(query, text, reply_markup=kb_database_menu())
        return

    # --- بکاپ خودکار کانال و بازیابی دیتابیس ---
    if data_cb == "tapsi_backup_menu":
        await query.answer()
        cfg = await run_db(get_backup_config)
        await safe_edit_html(query, get_backup_menu_text(cfg), reply_markup=kb_backup_menu(cfg))
        return

    if data_cb == "tapsi_backup_toggle":
        cfg = await run_db(get_backup_config)
        if not cfg.get("channel_id") and not cfg.get("enabled"):
            await query.answer("⚠️ ابتدا آیدی کانال بکاپ را تنظیم کنید.", show_alert=True)
            return
        cfg["enabled"] = not cfg.get("enabled", False)
        await run_db(save_backup_config, cfg)
        await query.answer("✅ وضعیت بکاپ خودکار تغییر کرد")
        await safe_edit_html(query, get_backup_menu_text(cfg), reply_markup=kb_backup_menu(cfg))
        return

    if data_cb in ("tapsi_backup_interval_up", "tapsi_backup_interval_down"):
        cfg = await run_db(get_backup_config)
        delta = 1 if data_cb.endswith("up") else -1
        cfg["interval_hours"] = max(1, min(48, int(cfg.get("interval_hours") or 6) + delta))
        await run_db(save_backup_config, cfg)
        await query.answer(f"⏱ بازه بکاپ: هر {cfg['interval_hours']} ساعت")
        await safe_edit_html(query, get_backup_menu_text(cfg), reply_markup=kb_backup_menu(cfg))
        return

    if data_cb == "tapsi_backup_set_channel_prompt":
        await query.answer()
        context.user_data["awaiting_input"] = "backup_set_channel"
        await safe_edit_html(
            query,
            "📢 <b>تنظیم کانال بکاپ خودکار</b>\n\n"
            "آیدی عددی کانال (مثلاً <code>-1001234567890</code>) یا یوزرنیم کانال (مثلاً <code>@my_backup_ch</code>) را ارسال کنید:\n\n"
            "💡 <i>فراموش نکنید ابتدا ربات را در کانال ادمین کنید.</i>",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb == "tapsi_restore_web_link":
        await query.answer()
        token = create_restore_token(1800)
        if PUBLIC_BASE_URL:
            url = f"{PUBLIC_BASE_URL}/restore?token={token}"
            txt = (
                "🌐 <b>لینک امن آپلود فایل بکاپ حجیم (+20MB)</b>\n"
                "━━━━━━━━━━━━━━━━━━━━━━\n\n"
                f"🔗 <a href=\"{esc(url)}\">باز کردن صفحه آپلود بکاپ</a>\n"
                f"<code>{esc(url)}</code>\n\n"
                "⏱ اعتبار: <b>۳۰ دقیقه</b> | فرمت: <code>.json / .zip / .gz</code>"
            )
        else:
            txt = (
                "🌐 <b>توکن امن آپلود فایل حجیم ساخته شد:</b>\n\n"
                f"<code>/restore?token={esc(token)}</code>\n\n"
                "💡 آدرس سرویس Render/Railway خود را ابتدای مسیر بالا بگذارید و در مرورگر باز کنید."
            )
        cfg = await run_db(get_backup_config)
        await safe_edit_html(query, txt, reply_markup=kb_backup_menu(cfg))
        return

    if data_cb == "tapsi_restore_prompt":
        await query.answer()
        context.user_data["awaiting_input"] = "restore_backup"
        await safe_edit_html(
            query,
            "📥 <b>بازیابی بکاپ دیتابیس (JSON / ZIP / GZ)</b>\n\n"
            "فایل بکاپ <code>.json</code>، <code>.zip</code> یا <code>.gz</code> خود را همینجا ارسال کنید تا تمام لایسنس‌ها و همکاران به‌صورت خودکار وارد دیتابیس PostgreSQL شوند.\n"
            "<i>(پشتیبانی کامل از بکاپ ردیس قدیمی، لیست لایسنس‌ها، خروجی چکر تخفیف و فایل‌های JSONL)</i>",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb == "tapsi_backup_send_now":
        cfg = await run_db(get_backup_config)
        if not cfg.get("channel_id"):
            await query.answer("⚠️ ابتدا آیدی کانال بکاپ را تنظیم کنید.", show_alert=True)
            return
        await query.answer("⏳ در حال ارسال بکاپ به کانال...")
        ok, msg = await send_redis_backup_to_chat(context.bot, cfg["channel_id"], reason="بکاپ دستی از پنل")
        if ok:
            cfg["last_backup_ts"] = time.time()
            cfg["last_backup_at"] = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            await run_db(save_backup_config, cfg)
            await safe_reply_html(query.message, f"✅ {esc(msg)}\n📢 کانال: <code>{esc(cfg['channel_id'])}</code>")
        else:
            await safe_reply_html(query.message, f"❌ خطا در ارسال بکاپ به کانال:\n<code>{esc(msg)}</code>")
        return

    if data_cb == "tapsi_backup_download_redis":
        await query.answer("⏳ در حال ساخت بکاپ کامل PostgreSQL...")
        ok, msg = await send_redis_backup_to_chat(context.bot, query.message.chat_id, reason="دانلود مستقیم بکاپ")
        if not ok:
            await safe_reply_html(query.message, f"❌ خطا در ساخت بکاپ:\n<code>{esc(msg)}</code>")
        return

    # --- منو و تنظیمات پروکسی ---
    if data_cb == "tapsi_proxy_menu":
        await query.answer()
        cfg = await run_db(get_proxy_config)
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb == "tapsi_proxy_toggle":
        cfg = await run_db(get_proxy_config)
        if not cfg.get("proxies") and not cfg.get("enabled"):
            await query.answer("⚠️ ابتدا حداقل یک پروکسی اضافه کنید.", show_alert=True)
            return
        cfg["enabled"] = not cfg.get("enabled", False)
        if cfg["enabled"] and cfg.get("mode") == "off":
            cfg["mode"] = "rotate" if len(cfg.get("proxies", [])) > 1 else "single"
        await run_db(save_proxy_config, cfg)
        await query.answer("✅ وضعیت پروکسی تغییر کرد")
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb in ("tapsi_proxy_mode_single", "tapsi_proxy_mode_rotate"):
        cfg = await run_db(get_proxy_config)
        cfg["mode"] = "single" if data_cb.endswith("single") else "rotate"
        if cfg.get("proxies"):
            cfg["enabled"] = True
        await run_db(save_proxy_config, cfg)
        await query.answer("✅ حالت پروکسی ذخیره شد")
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb == "tapsi_proxy_toggle_fallback":
        cfg = await run_db(get_proxy_config)
        cfg["fallback_direct"] = not cfg.get("fallback_direct", False)
        await run_db(save_proxy_config, cfg)
        await query.answer("✅ تنظیم Fallback ذخیره شد")
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb in ("tapsi_proxy_timeout_up", "tapsi_proxy_timeout_down"):
        cfg = await run_db(get_proxy_config)
        delta = 1 if data_cb.endswith("up") else -1
        cfg["timeout"] = max(3, min(30, safe_int(cfg.get("timeout"), 8) + delta))
        await run_db(save_proxy_config, cfg)
        await query.answer(f"⏱ تایم‌اوت: {cfg['timeout']} ثانیه")
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb in ("tapsi_proxy_conc_up", "tapsi_proxy_conc_down"):
        cfg = await run_db(get_proxy_config)
        delta = 5 if data_cb.endswith("up") else -5
        cfg["concurrency"] = max(1, min(50, safe_int(cfg.get("concurrency"), 15) + delta))
        await run_db(save_proxy_config, cfg)
        await query.answer(f"⚡ همزمانی: {cfg['concurrency']}")
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb == "tapsi_proxy_clear":
        cfg = await run_db(get_proxy_config)
        cfg["proxies"] = []
        cfg["enabled"] = False
        cfg["mode"] = "off"
        await run_db(save_proxy_config, cfg)
        await query.answer("🗑 لیست پروکسی‌ها پاک شد", show_alert=True)
        await safe_edit_html(query, get_proxy_menu_text(cfg), reply_markup=kb_proxy_menu(cfg))
        return

    if data_cb == "tapsi_proxy_test":
        await query.answer("🧪 شروع تست اتصال...")
        await run_proxy_test(query.message)
        return

    if data_cb in ("tapsi_proxy_set_prompt", "tapsi_proxy_add_prompt"):
        await query.answer()
        context.user_data["awaiting_input"] = "proxy_set" if "set" in data_cb else "proxy_add"
        action_lbl = "جایگزینی کامل لیست پروکسی" if "set" in data_cb else "افزودن به لیست پروکسی"
        await safe_edit_html(
            query,
            f"🛡 <b>{action_lbl}</b>\n\n"
            "لیست پروکسی‌ها را به‌صورت متن (هر خط یک پروکسی) یا فایل <code>TXT</code> ارسال کنید:\n"
            "<code>http://user:pass@ip:port</code>\n"
            "<code>ip:port:user:pass</code>\n"
            "<code>socks5://user:pass@ip:port</code>",
            reply_markup=kb_cancel_input(),
        )
        return

    # --- عملیات اسکن تخفیف‌ها ---
    if data_cb == "tapsi_scan_all_discounts":
        total_lics = await run_db(count_tapsi_licenses)
        if total_lics <= 0:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return
        await query.answer("⚡ اسکن جریانی کل دیتابیس شروع شد...")
        await start_background_db_scan(query.message, uid, total_lics)
        return

    if data_cb == "tapsi_revive_expired":
        exp_cnt = await run_db(count_expired_tapsi_licenses)
        if exp_cnt <= 0:
            await query.answer("✅ هیچ نشست منقضی یا بررسی‌نشده‌ای وجود ندارد!", show_alert=True)
            return
        await query.answer("♻️ احیا و اسکن سشن‌های منقضی شروع شد...")
        await start_background_db_scan(query.message, uid, exp_cnt, only_expired=True)
        return

    if data_cb == "tapsi_rebuild_preview":
        await query.answer("⏳ در حال آنالیز دیتابیس...")
        await safe_edit_html(
            query,
            "⏳ <b>در حال آنالیز کل دیتابیس برای استخراج شماره‌های واقعی و شناسایی تکراری‌ها...</b>",
        )
        res = await run_db(rebuild_and_deduplicate_database, True)
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ اجرای بازسازی و حذف تکراری‌ها", callback_data="tapsi_rebuild_execute")],
            [InlineKeyboardButton("🔙 منوی دیتابیس", callback_data="tapsi_menu_database")],
        ]) if res.get("ok") else kb_database_menu()
        await safe_edit_html(query, _format_rebuild_report_html(res), reply_markup=kb)
        return

    if data_cb == "tapsi_rebuild_execute":
        await query.answer("🛠 در حال اجرای بازسازی و پاکسازی...")
        await safe_edit_html(
            query,
            "⏳ <b>در حال اصلاح شماره‌ها و حذف اکانت‌های تکراری در PostgreSQL...</b>",
        )
        res = await run_db(rebuild_and_deduplicate_database, False)
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("♻️ احیا و اسکن منقضی‌ها", callback_data="tapsi_revive_expired")],
            [InlineKeyboardButton("🔙 منوی دیتابیس", callback_data="tapsi_menu_database")],
        ])
        await safe_edit_html(query, _format_rebuild_report_html(res), reply_markup=kb)
        return

    if data_cb == "tapsi_batch_discounts_prompt":
        await query.answer()
        context.user_data["awaiting_input"] = "batch_discounts"
        await safe_edit_html(
            query,
            "📋 <b>چک تخفیف روی لیست یا فایل دلخواه</b>\n\n"
            "لیست کلیدهای لایسنس (<code>TAPSI-...</code>)، شماره‌های موبایل یا کدهای همکار را به‌صورت متن یا فایل <code>TXT/CSV</code> ارسال کنید:",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb == "tapsi_batch_rescan_discounts":
        recs, _ = await run_db(load_last_batch_records, uid)
        if not recs:
            await query.answer("⚠️ آخرین لیست یافت نشد. لیست جدید ارسال کنید.", show_alert=True)
            return
        await query.answer("🔄 اسکن مجدد لیست آغاز شد...")
        raw_keys = "\n".join(r.get("license_key", "") for r in recs if r.get("license_key"))
        await execute_batch_check(query.message, uid, raw_keys)
        return

    if data_cb.startswith("tapsi_out_db_") or data_cb.startswith("tapsi_out_batch_"):
        if data_cb.startswith("tapsi_out_batch_"):
            scope = "batch"
            action_key = data_cb.replace("tapsi_out_batch_", "", 1)
            target_records, not_found = await run_db(load_last_batch_records, uid)
        else:
            scope = "db"
            action_key = data_cb.replace("tapsi_out_db_", "", 1)
            target_records = await run_db(fetch_all_tapsi_records, False)
            not_found = None

        if not target_records:
            await query.answer("⚠️ رکوردی برای نمایش یا خروجی وجود ندارد!", show_alert=True)
            return
        await query.answer("⏳ در حال آماده‌سازی خروجی...")
        await send_output_file(query.message, target_records, action_key, scope=scope, not_found=not_found)
        return

    # --- عملیات‌های پاک‌سازی دیتابیس ---
    if data_cb == "tapsi_clear_confirm":
        await query.answer()
        total_lics = await run_db(count_tapsi_licenses)
        confirm_kb = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("✅ بله، کل لایسنس‌ها پاک شوند", callback_data="tapsi_clear_execute"),
                InlineKeyboardButton("❌ انصراف", callback_data="tapsi_menu_database"),
            ]
        ])
        await safe_edit_html(
            query,
            "⚠️ <b>هشدار جدی:</b>\n\n"
            f"آیا از حذف تمامی <code>{total_lics}</code> لایسنس ذخیره‌شده در دیتابیس تپسی اطمینان دارید؟\n"
            "<i>(کدهای اشتراک همکاران حذف نخواهند شد.)</i>",
            reply_markup=confirm_kb,
        )
        return

    if data_cb == "tapsi_clear_execute":
        deleted_count = await run_db(clear_all_licenses)
        await query.answer(f"✅ {deleted_count} لایسنس حذف شد.", show_alert=True)
        welcome = await run_db(get_welcome_text)
        await safe_edit_html(query, welcome, reply_markup=kb_tapsi_admin())
        return

    # --- مدیریت همکاران ---
    if data_cb == "tapsi_partners" or data_cb.startswith("tapsi_partners_page_"):
        page = 0
        if data_cb.startswith("tapsi_partners_page_"):
            page = max(0, safe_int(data_cb.replace("tapsi_partners_page_", "", 1), 0))
        await query.answer()
        partners = await run_db(fetch_all_partners)
        txt, kb = build_partners_panel(partners, page=page)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb == "tapsi_partner_add_prompt":
        await query.answer()
        context.user_data["awaiting_input"] = "partner_add"
        await safe_edit_html(
            query,
            "➕ <b>ساخت کد اشتراک همکار جدید</b>\n\n"
            "نام همکار و تعداد سهمیه مجاز را با یک فاصله ارسال کنید:\n"
            "📌 مثال: <code>Ali 50</code>",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb.startswith("tapsi_partner_view_"):
        code_p = data_cb.replace("tapsi_partner_view_", "", 1).strip().upper()
        _, pdata = await run_db(get_partner_record, code_p)
        if not pdata:
            await query.answer("❌ این همکار یافت نشد.", show_alert=True)
            return
        await query.answer()
        txt, kb = build_partner_detail_panel(pdata)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb.startswith("tapsi_partner_add10_") or data_cb.startswith("tapsi_partner_add50_"):
        add_val = 10 if data_cb.startswith("tapsi_partner_add10_") else 50
        prefix = "tapsi_partner_add10_" if add_val == 10 else "tapsi_partner_add50_"
        code_p = data_cb.replace(prefix, "", 1).strip().upper()
        pdata = await run_db(add_partner_limit, code_p, add_val)
        if not pdata:
            await query.answer("❌ همکار یافت نشد.", show_alert=True)
            return
        await query.answer(f"✅ {add_val} عدد به سهمیه اضافه شد")
        txt, kb = build_partner_detail_panel(pdata)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb.startswith("tapsi_partner_setlim_"):
        code_p = data_cb.replace("tapsi_partner_setlim_", "", 1).strip().upper()
        context.user_data["awaiting_input"] = f"partner_setlim:{code_p}"
        await query.answer()
        await safe_edit_html(
            query,
            f"✏️ <b>تغییر سقف سهمیه کد <code>{esc(code_p)}</code></b>\n\n"
            "عدد سقف جدید را ارسال کنید (مثلاً: <code>120</code>):",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb.startswith("tapsi_partner_reset_"):
        code_p = data_cb.replace("tapsi_partner_reset_", "", 1).strip().upper()
        pdata = await run_db(reset_partner_used, code_p)
        if not pdata:
            await query.answer("❌ همکار یافت نشد.", show_alert=True)
            return
        await query.answer("♻️ مصرف همکار صفر شد")
        txt, kb = build_partner_detail_panel(pdata)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb.startswith("tapsi_partner_toggle_"):
        code_p = data_cb.replace("tapsi_partner_toggle_", "", 1).strip().upper()
        pdata = await run_db(toggle_partner_active, code_p)
        if not pdata:
            await query.answer("❌ همکار یافت نشد.", show_alert=True)
            return
        await query.answer("🟢 فعال شد" if pdata["active"] else "🚫 مسدود شد")
        txt, kb = build_partner_detail_panel(pdata)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb.startswith("tapsi_partner_delask_"):
        code_p = data_cb.replace("tapsi_partner_delask_", "", 1).strip().upper()
        _, pdata = await run_db(get_partner_record, code_p)
        if not pdata:
            await query.answer("❌ همکار یافت نشد.", show_alert=True)
            return
        await query.answer()
        ckb = InlineKeyboardMarkup([
            [
                InlineKeyboardButton("✅ بله، حذف شود", callback_data=f"tapsi_partner_delexec_{code_p}"),
                InlineKeyboardButton("❌ انصراف", callback_data=f"tapsi_partner_view_{code_p}"),
            ]
        ])
        await safe_edit_html(
            query,
            f"⚠️ آیا از حذف کامل همکار <b>{esc(pdata.get('name'))}</b> (<code>{esc(code_p)}</code>) مطمئن هستید؟",
            reply_markup=ckb,
        )
        return

    if data_cb.startswith("tapsi_partner_delexec_"):
        code_p = data_cb.replace("tapsi_partner_delexec_", "", 1).strip().upper()
        await run_db(delete_partner_record, code_p)
        await query.answer("🗑 همکار حذف شد", show_alert=True)
        partners = await run_db(fetch_all_partners)
        txt, kb = build_partners_panel(partners)
        await safe_edit_html(query, txt, reply_markup=kb)
        return

    if data_cb == "tapsi_license_search_prompt":
        await query.answer()
        context.user_data["awaiting_input"] = "license_search"
        await safe_edit_html(
            query,
            "🔍 <b>جستجو و مدیریت لایسنس</b>\n\n"
            "کلید لایسنس (<code>TAPSI-...</code>)، شماره موبایل (<code>0912...</code>) یا کد همکار (<code>SUB-...</code>) را ارسال کنید:",
            reply_markup=kb_cancel_input(),
        )
        return

    if data_cb.startswith("tapsi_lic_del_"):
        lic = data_cb.replace("tapsi_lic_del_", "", 1).strip()
        if await run_db(delete_license_record, lic):
            await query.answer("✅ لایسنس حذف شد", show_alert=True)
            await safe_reply_html(query.message, f"🗑 لایسنس <code>{esc(lic)}</code> با موفقیت حذف شد.", reply_markup=kb_database_menu())
        else:
            await query.answer("⚠️ لایسنس یافت نشد", show_alert=True)
        return

    if data_cb.startswith("tapsi_lic_check_"):
        lic = data_cb.replace("tapsi_lic_check_", "", 1).strip()
        await query.answer("🎟 بررسی آنلاین آغاز شد...")
        await execute_batch_check(query.message, uid, lic)
        return

    if data_cb == "tapsi_stats":
        await query.answer()
        st = await run_db(fetch_tapsi_stats)
        top_partners_lines = [
            f"   • {esc(k)}: <code>{v}</code> لایسنس"
            for k, v in st["top_partners"]
        ]
        breakdown = "\n".join(top_partners_lines) if top_partners_lines else "   • بدون داده"

        text = (
            "━━━━━━━━━━━━━━━━━━━━━━\n"
            "📊 <b>گزارش آماری دیتابیس تپسی (PostgreSQL)</b>\n"
            "━━━━━━━━━━━━━━━━━━━━━━\n\n"
            f"🗂 کل لایسنس‌های موجود: <code>{st['total']}</code>\n"
            f"📱 شماره‌های یکتای شناسایی‌شده: <code>{st['unique_phones']}</code>\n"
            f"📅 لایسنس‌های ثبت‌شده امروز: <code>{st['today_count']}</code>\n"
            f"🎁 اکانت‌های تخفیف‌دار: <code>{st['with_discounts']}</code> (<code>{st['total_discounts']}</code> کد)\n"
            f"👥 همکاران تعریف‌شده: <code>{st['total_partners']}</code> (فعال: <code>{st['active_partners']}</code>)\n"
            f"🕓 آخرین ثبت: <code>{esc(st['latest_time'])}</code>\n\n"
            "🏆 <b>عملکرد همکاران:</b>\n"
            f"{breakdown}"
        )
        await safe_edit_html(query, text, reply_markup=kb_back_to_main())
        return

    # فقط برای دکمه‌های گزارش‌گیری شناخته‌شده رکوردها را بخوان
    record_actions = {
        "tapsi_list_inline",
        "tapsi_export_pairs",
        "tapsi_extract",
        "tapsi_export_keys",
        "tapsi_export_phones",
        "tapsi_export_csv",
        "tapsi_export_json",
    }
    if data_cb not in record_actions:
        await query.answer("⚠️ این دکمه قدیمی یا نامعتبر است.", show_alert=False)
        return

    if data_cb == "tapsi_list_inline":
        total_cnt = await run_db(count_tapsi_licenses)
        if total_cnt <= 0:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return
        preview_limit = 30
        records = await run_db(fetch_all_tapsi_records, False, preview_limit, 0)
        await query.answer()
        lines = [
            "━━━━━━━━━━━━━━━━━━━━━━",
            f"📋 <b>لیست لایسنس‌ها و شماره‌های تپسی ({len(records)} مورد اخیر از {total_cnt})</b>",
            "━━━━━━━━━━━━━━━━━━━━━━\n",
        ]
        for idx, r in enumerate(records, start=1):
            lic = r.get("license_key", "-")
            phone = r.get("phone_number", "نامشخص")
            pname = r.get("partner_name", "")
            ptag = f" ({esc(pname)})" if pname else ""
            td = safe_int((r.get("discounts_info") or {}).get("total_discounts"), safe_int(r.get("total_discounts"), 0))
            dtag = f" 🎁{td}" if td > 0 else ""
            lines.append(f"{idx}. 📱 <code>{esc(phone)}</code> ➔ <code>{esc(lic)}</code>{ptag}{dtag}")
        if total_cnt > preview_limit:
            lines.append(f"\n💡 <i>برای مشاهده تمام {total_cnt} مورد، خروجی TXT یا اکسل (CSV) را بگیرید.</i>")
        await safe_edit_html(query, "\n".join(lines), reply_markup=kb_database_menu())
        return

    need_session = data_cb in ("tapsi_extract", "tapsi_export_json")
    records = await run_db(fetch_all_tapsi_records, need_session)

    if data_cb == "tapsi_export_pairs":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال ساخت گزارش لایسنس و شماره‌ها...")

        def _build_pairs():
            lines = [
                "==========================================",
                "   گزارش لایسنس‌های تپسی به همراه شماره   ",
                f"   تاریخ خروجی: {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
                f"   تعداد کل: {len(records)}",
                "==========================================\n",
            ]
            for idx, r in enumerate(records, start=1):
                lic = r.get("license_key", "-")
                phone = r.get("phone_number", "نامشخص")
                pname = r.get("partner_name", "-")
                pcode = r.get("partner_code", "-")
                created = r.get("created_at", "-")
                lines.append(f"[{idx}] شماره: {phone} | لایسنس: {lic} | سازنده: {pname} ({pcode}) | زمان: {created}")
            return "\n".join(lines).encode("utf-8")

        doc = io.BytesIO(await asyncio.to_thread(_build_pairs))
        doc.name = f"Tapsi_License_Phone_Report_{now_tag}.txt"
        await query.message.reply_document(
            doc,
            caption=f"📄 <b>گزارش کامل لایسنس‌های تپسی به همراه شماره و نام سازنده</b>\n🔢 تعداد کل: <code>{len(records)}</code>",
            parse_mode="HTML",
        )

    elif data_cb == "tapsi_extract":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال آماده‌سازی فایل کوکی‌ها...")

        def _build_cookies():
            lines = ["گزارش کامل نشست‌ها و کوکی‌های تپسی", "=" * 45, ""]
            for idx, data in enumerate(records, start=1):
                lines.append(f"[{idx}] لایسنس: {data.get('license_key')}")
                lines.append(f"شماره: {data.get('phone_number', 'نامشخص')}")
                lines.append(f"سازنده: {data.get('partner_name', '-')} ({data.get('partner_code', '-')})")
                lines.append(f"زمان ثبت: {data.get('created_at')}")
                lines.append(f"Cookies:\n{data.get('cookies')}")
                lines.append("-" * 45)
            return "\n".join(lines).encode("utf-8")

        doc = io.BytesIO(await asyncio.to_thread(_build_cookies))
        doc.name = f"Tapsi_Sessions_Cookies_{now_tag}.txt"
        await query.message.reply_document(
            doc,
            caption=f"📥 <b>بکاپ کامل کوکی‌ها و نشست‌های تپسی</b>\n🔢 تعداد: <code>{len(records)}</code>",
            parse_mode="HTML",
        )

    elif data_cb == "tapsi_export_keys":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال استخراج لیست لایسنس‌ها...")
        keys_only = [r.get("license_key", "") for r in records if r.get("license_key")]
        doc = io.BytesIO("\n".join(keys_only).encode("utf-8"))
        doc.name = f"Tapsi_Only_Licenses_{now_tag}.txt"
        await query.message.reply_document(
            doc,
            caption=f"🔑 <b>لیست خام کلیدهای لایسنس تپسی</b>\n🔢 تعداد: <code>{len(keys_only)}</code>",
            parse_mode="HTML",
        )

    elif data_cb == "tapsi_export_phones":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال استخراج لیست شماره‌ها...")

        def _build_phones():
            phones_list = []
            seen = set()
            for r in records:
                p = r.get("phone_number", "")
                if p and p not in ("unknown", "نامشخص") and p not in seen:
                    seen.add(p)
                    phones_list.append(p)
            content = "\n".join(phones_list) if phones_list else "هیچ شماره مشخصی ثبت نشده است."
            return content.encode("utf-8"), len(phones_list)

        phone_bytes, phone_cnt = await asyncio.to_thread(_build_phones)
        doc = io.BytesIO(phone_bytes)
        doc.name = f"Tapsi_Phones_{now_tag}.txt"
        await query.message.reply_document(
            doc,
            caption=f"📱 <b>لیست شماره‌های یکتای استخراج‌شده</b>\n🔢 تعداد: <code>{phone_cnt}</code>",
            parse_mode="HTML",
        )

    elif data_cb == "tapsi_export_csv":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال تولید فایل اکسل (CSV)...")

        def _build_csv():
            output = io.StringIO()
            writer = csv.writer(output)
            writer.writerow([
                "ردیف",
                "کلید لایسنس",
                "شماره موبایل",
                "سازنده (همکار)",
                "کد اشتراک",
                "تعداد تخفیف فعال",
                "تعداد کلیدهای LocalStorage",
                "زمان ثبت",
            ])
            for idx, r in enumerate(records, start=1):
                td = safe_int((r.get("discounts_info") or {}).get("total_discounts"), safe_int(r.get("total_discounts"), 0))
                writer.writerow([
                    idx,
                    r.get("license_key", ""),
                    r.get("phone_number", "نامشخص"),
                    r.get("partner_name", "-"),
                    r.get("partner_code", "-"),
                    td,
                    r.get("storage_keys_count", "-"),
                    r.get("created_at", ""),
                ])
            return output.getvalue().encode("utf-8-sig")

        doc = io.BytesIO(await asyncio.to_thread(_build_csv))
        doc.name = f"Tapsi_Report_{now_tag}.csv"
        await query.message.reply_document(
            doc,
            caption=f"📊 <b>فایل اکسل (CSV) گزارش لایسنس‌ها، شماره‌ها و تخفیف‌های تپسی</b>\n🔢 تعداد: <code>{len(records)}</code>",
            parse_mode="HTML",
        )

    elif data_cb == "tapsi_export_json":
        if not records:
            await query.answer("⚠️ دیتابیس خالی است!", show_alert=True)
            return

        await query.answer("⏳ در حال آماده‌سازی بکاپ کامل JSON...")
        json_bytes = await asyncio.to_thread(
            lambda: json.dumps(records, ensure_ascii=False, indent=2).encode("utf-8")
        )
        doc = io.BytesIO(json_bytes)
        doc.name = f"Tapsi_Full_Backup_{now_tag}.json"
        await query.message.reply_document(
            doc,
            caption=f"📦 <b>بکاپ کامل دیتابیس تپسی (شامل Cookies و LocalStorage)</b>\n🔢 تعداد نشست‌ها: <code>{len(records)}</code>",
            parse_mode="HTML",
        )


# ======================== راه‌اندازی ربات داخل چرخه حیات FastAPI (مناسب Railway) ========================
tg_application = None


@asynccontextmanager
async def lifespan(app_instance: FastAPI):
    global tg_application, _last_migration_report
    pg_ok = await run_db(init_pg_schema)
    mig_res = None
    if pg_ok and REDIS_URL:
        try:
            mig_res = await run_db(migrate_from_redis_to_postgres, False)
            _last_migration_report = mig_res
            if mig_res and not mig_res.get("already_done"):
                logger.info(
                    f"📦 مهاجرت Redis → PostgreSQL انجام شد: "
                    f"licenses={mig_res.get('migrated_licenses', 0)}, "
                    f"partners={mig_res.get('migrated_partners', 0)}, "
                    f"settings={mig_res.get('migrated_settings', 0)}"
                )
        except Exception as e:
            logger.error(f"❌ خطا در مهاجرت خودکار از Redis به PostgreSQL: {e}")
    elif not DATABASE_URL:
        logger.critical("❌ متغیر DATABASE_URL در Railway/Render تنظیم نشده است!")

    if TELEGRAM_BOT_TOKEN and TELEGRAM_BOT_TOKEN != "توکن_ربات_تپسی_را_اینجا_بگذارید":
        try:
            tg_application = (
                Application.builder()
                .token(TELEGRAM_BOT_TOKEN)
                .concurrent_updates(16)
                .connect_timeout(15.0)
                .read_timeout(30.0)
                .write_timeout(30.0)
                .pool_timeout(15.0)
                .build()
            )
            tg_application.add_handler(CommandHandler("start", start_tapsi_bot))
            tg_application.add_handler(CommandHandler("admin", start_tapsi_bot))
            tg_application.add_handler(CommandHandler("add_user", add_user_cmd))
            tg_application.add_handler(CommandHandler("set_limit", set_limit_cmd))
            tg_application.add_handler(CommandHandler("reset_used", reset_used_cmd))
            tg_application.add_handler(CommandHandler("block_user", block_user_cmd))
            tg_application.add_handler(CommandHandler("unblock_user", unblock_user_cmd))
            tg_application.add_handler(CommandHandler("del_user", del_user_cmd))
            tg_application.add_handler(CommandHandler("get", get_license_cmd))
            tg_application.add_handler(CommandHandler("delete", delete_tapsi_license))
            tg_application.add_handler(CommandHandler("check", check_discounts_cmd))
            tg_application.add_handler(CommandHandler("check_all", check_all_discounts_cmd))
            tg_application.add_handler(CommandHandler("rebuild_db", rebuild_db_cmd))
            tg_application.add_handler(CommandHandler("revive_expired", revive_expired_cmd))
            tg_application.add_handler(CommandHandler("stop_scan", stop_scan_cmd))
            tg_application.add_handler(CommandHandler("proxy", proxy_cmd))
            tg_application.add_handler(CommandHandler("set_proxy", set_proxy_cmd))
            tg_application.add_handler(CommandHandler("proxy_off", proxy_off_cmd))
            tg_application.add_handler(CommandHandler("test_proxy", test_proxy_cmd))
            tg_application.add_handler(CommandHandler("logs", logs_cmd))
            tg_application.add_handler(CommandHandler("backup", backup_now_cmd))
            tg_application.add_handler(CommandHandler("set_backup_channel", set_backup_channel_cmd))
            tg_application.add_handler(CommandHandler("restore_link", restore_link_cmd))
            tg_application.add_handler(CommandHandler("migrate_redis", migrate_redis_cmd))
            tg_application.add_handler(CallbackQueryHandler(tapsi_callbacks, pattern="^tapsi_"))
            tg_application.add_handler(MessageHandler(filters.Document.ALL, handle_document_input))
            tg_application.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_text_input))

            await tg_application.initialize()
            await tg_application.bot.delete_webhook(drop_pending_updates=True)
            await tg_application.start()
            await tg_application.updater.start_polling(drop_pending_updates=True)
            tg_application.bot_data["backup_task"] = asyncio.create_task(auto_backup_loop())
            logger.info("🤖 ربات مدیریت تپسی با دیتابیس PostgreSQL با موفقیت استارت شد!")

            if mig_res and mig_res.get("ok") and not mig_res.get("already_done") and (
                mig_res.get("migrated_licenses", 0) > 0 or mig_res.get("migrated_partners", 0) > 0
            ):
                m_msg = (
                    "✅ <b>انتقال خودکار دیتابیس از Redis به PostgreSQL انجام شد!</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━━━\n"
                    f"🚕 لایسنس‌های منتقل‌شده: <code>{mig_res.get('migrated_licenses', 0)}</code>\n"
                    f"👥 همکاران منتقل‌شده: <code>{mig_res.get('migrated_partners', 0)}</code>\n"
                    f"⚙️ تنظیمات منتقل‌شده: <code>{mig_res.get('migrated_settings', 0)}</code>\n"
                    f"🗄 کل لایسنس‌های فعلی PostgreSQL: <code>{mig_res.get('total_pg_licenses', 0)}</code>\n\n"
                    "💡 <i>دیتای داخل Redis دست‌نخورده باقی مانده است. پس از اطمینان می‌توانید REDIS_URL را حذف کنید.</i>"
                )
                for admin_id in ALLOWED_USER_IDS:
                    try:
                        await tg_application.bot.send_message(chat_id=admin_id, text=m_msg, parse_mode="HTML")
                    except Exception:
                        pass
        except Exception as e:
            logger.error(f"❌ خطا در استارت ربات تلگرام تپسی: {e}")
    else:
        logger.critical("❌ متغیر TELEGRAM_BOT_TOKEN یا BOT_TOKEN در Railway تنظیم نشده است!")

    yield

    for info in list(ACTIVE_SCANS.values()):
        try:
            info["cancel"].set()
            if not info["task"].done():
                info["task"].cancel()
        except Exception:
            pass

    if tg_application:
        bt = tg_application.bot_data.get("backup_task")
        if bt and not bt.done():
            bt.cancel()
        try:
            await tg_application.updater.stop()
            await tg_application.stop()
            await tg_application.shutdown()
        except Exception:
            pass
    reset_pg_pool()


# ======================== وب‌سرور FastAPI ========================
class TapsiData(BaseModel):
    cookies: str
    local_storage: str
    phone_number: str = "unknown"
    partner_code: str = ""


app = FastAPI(title="Tapsi License, Quota & Discount API (PostgreSQL)", docs_url=None, redoc_url=None, lifespan=lifespan)

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)


def _atomic_reserve_partner_and_save_license(
    partner_code: str,
    raw_cookies: str,
    raw_storage: str,
    phone_number: str,
) -> tuple:
    """رزرو اتمیک سهمیه همکار و ذخیره لایسنس در یک تراکنش واحد PostgreSQL."""
    if not get_pg_pool():
        return 503, {"detail": "Database unavailable"}

    clean_code = partner_code.strip().upper()
    license_key = generate_tapsi_license()
    now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    ident = extract_tapsi_identity_from_session(raw_storage, raw_cookies, phone_number)
    detected_phone = ident["phone_number"]
    global_user_id = ident["global_user_id"]
    extra_meta = {"global_user_id": global_user_id} if global_user_id else {}
    try:
        storage_obj = json.loads(raw_storage)
        storage_keys_count = len(storage_obj) if isinstance(storage_obj, dict) else 1
    except Exception:
        storage_keys_count = 1

    try:
        with pg_conn() as conn:
            with conn.cursor() as cur:
                cur.execute(
                    "SELECT name, used, quota_limit, active FROM tapsi_partners WHERE code = %s FOR UPDATE",
                    (clean_code,),
                )
                row = cur.fetchone()
                if not row:
                    return 403, {"detail": "کد اشتراک وارد شده معتبر نیست. لطفاً کد صحیح را از مدیر دریافت کنید."}
                partner_name, used, limit, active = row
                if not active:
                    return 403, {"detail": "این کد اشتراک توسط مدیریت غیرفعال یا مسدود شده است."}
                if used >= limit:
                    return 403, {"detail": f"سهمیه ساخت لایسنس شما به پایان رسیده است ({used}/{limit}). جهت شارژ مجدد با مدیر هماهنگ کنید."}

                # حذف نشست قبلی همین اکانت (در صورت وجود) برای جلوگیری از تکراری شدن دیتابیس
                if global_user_id:
                    cur.execute(
                        "DELETE FROM tapsi_licenses WHERE extra_data->>'global_user_id' = %s",
                        (global_user_id,),
                    )
                elif normalize_iran_phone(detected_phone):
                    cur.execute(
                        "DELETE FROM tapsi_licenses WHERE phone_number = %s",
                        (detected_phone,),
                    )

                new_used = used + 1
                cur.execute(
                    "UPDATE tapsi_partners SET used = %s WHERE code = %s",
                    (new_used, clean_code),
                )
                cur.execute(
                    """
                    INSERT INTO tapsi_licenses (
                        license_key, phone_number, partner_code, partner_name,
                        cookies, local_storage, storage_keys_count, created_at, extra_data
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                    """,
                    (
                        license_key,
                        detected_phone,
                        clean_code,
                        partner_name or "همکار",
                        raw_cookies or "empty",
                        raw_storage or "{}",
                        storage_keys_count,
                        now_str,
                        pg_extras.Json(extra_meta),
                    ),
                )

        return 200, {
            "license_key": license_key,
            "phone_number": detected_phone,
            "partner_code": clean_code,
            "partner_name": partner_name or "همکار",
            "quota_used": new_used,
            "quota_limit": limit,
            "quota_remaining": max(0, limit - new_used),
            "created_at": now_str,
        }
    except Exception as e:
        logger.error(f"Atomic PostgreSQL license save error: {e}")
        return 500, {"detail": "Database save error"}


@app.get("/api/tapsi/partner-status/{partner_code}")
async def check_partner_status(partner_code: str):
    """بررسی وضعیت و سهمیه باقی‌مانده کد اشتراک همکار از داخل برنامه اندروید."""
    rk, pdata = await run_db(get_partner_record, partner_code)
    if not rk or not pdata:
        raise HTTPException(status_code=404, detail="کد اشتراک یافت نشد")
    used = int(pdata.get("used", 0))
    limit = int(pdata.get("limit", 0))
    return {
        "success": True,
        "name": pdata.get("name", "همکار"),
        "code": pdata.get("code"),
        "active": bool(pdata.get("active", True)),
        "used": used,
        "limit": limit,
        "remaining": max(0, limit - used),
    }


@app.post("/api/tapsi/create-license")
async def create_tapsi_license(data: TapsiData):
    """دریافت اطلاعات نشست تپسی پس از اعتبارسنجی قطعی کد اشتراک و سهمیه همکار."""
    partner_code = (data.partner_code or "").strip().upper()
    if not partner_code:
        raise HTTPException(
            status_code=403,
            detail="بدون وارد کردن کد اشتراک امکان صدور لایسنس وجود ندارد. ابتدا کد اشتراک خود را در بالای برنامه ثبت کنید.",
        )

    raw_cookies = (data.cookies or "").strip()
    raw_storage = (data.local_storage or "").strip()
    if (not raw_cookies or raw_cookies == "empty") and (not raw_storage or raw_storage == "{}"):
        raise HTTPException(
            status_code=400,
            detail="اطلاعات نشست خالی است؛ ابتدا وارد حساب تپسی و سوپرمارکت شوید.",
        )

    status_code, info = await run_db(
        _atomic_reserve_partner_and_save_license,
        partner_code,
        raw_cookies,
        raw_storage,
        data.phone_number,
    )
    if status_code != 200:
        raise HTTPException(status_code=status_code, detail=info["detail"])

    license_key = info["license_key"]
    detected_phone = info["phone_number"]
    partner_name = info["partner_name"]
    quota_used = info["quota_used"]
    quota_limit = info["quota_limit"]
    quota_remaining = info["quota_remaining"]
    now_str = info["created_at"]

    if tg_application and TELEGRAM_BOT_TOKEN and TELEGRAM_BOT_TOKEN != "توکن_ربات_تپسی_را_اینجا_بگذارید":
        bot = tg_application.bot
        for admin_id in ALLOWED_USER_IDS:
            try:
                msg = (
                    "━━━━━━━━━━━━━━━━━━━━━━\n"
                    "🔥 <b>لایسنس جدید تپسی صادر شد!</b>\n"
                    "━━━━━━━━━━━━━━━━━━━━━━\n\n"
                    f"🔑 لایسنس: <code>{esc(license_key)}</code>\n"
                    f"📱 شماره موبایل: <code>{esc(detected_phone)}</code>\n"
                    f"👤 سازنده: <code>{esc(partner_name)}</code> (<code>{esc(partner_code)}</code>)\n"
                    f"📊 سهمیه مصرف‌شده: <code>{quota_used}/{quota_limit}</code> (باقی‌مانده: <code>{quota_remaining}</code>)\n"
                    f"⏰ زمان ثبت: <code>{esc(now_str)}</code>\n\n"
                    "✅ اطلاعات نشست و کوکی‌ها با موفقیت در PostgreSQL ذخیره شد."
                )
                await bot.send_message(chat_id=admin_id, text=msg, parse_mode="HTML")
            except Exception as e:
                logger.error(f"Failed to notify admin {admin_id}: {e}")

    return JSONResponse(
        content={
            "success": True,
            "license_key": license_key,
            "phone_number": detected_phone,
            "partner_name": partner_name,
            "quota_used": quota_used,
            "quota_limit": quota_limit,
            "quota_remaining": quota_remaining,
            "message": "License created successfully",
        }
    )


@app.get("/api/tapsi/check-discounts/{license_key}")
async def api_check_license_discounts(license_key: str):
    """بررسی آنلاین تخفیف‌های یک لایسنس مشخص از طریق API."""
    if not await run_db(db_available):
        raise HTTPException(status_code=503, detail="Database unavailable")
    rec = await run_db(fetch_license_record, license_key, True)
    if not rec:
        raise HTTPException(status_code=404, detail="License not found")
    proxy_cfg = await run_db(get_proxy_config)
    di = await inspect_tapsi_account_discounts(
        rec.get("cookies", ""), rec.get("local_storage", "{}"), proxy_cfg=proxy_cfg
    )
    await run_db(save_license_discounts, rec.get("license_key"), di)
    return JSONResponse(content={"success": True, "license_key": rec.get("license_key"), "discounts_info": di})


@app.get("/api/tapsi/get-license/{license_key}")
async def get_tapsi_license(license_key: str):
    """اندپوینت دریافت اطلاعات نشست برای اپلیکیشن کلاینت تپسی."""
    clean_key = (license_key or "").strip()
    if not clean_key.lower().startswith("tapsi-"):
        raise HTTPException(status_code=400, detail="Invalid license format")
    if not await run_db(db_available):
        raise HTTPException(status_code=503, detail="Database unavailable")

    rec = await run_db(fetch_license_record, clean_key, True)
    if not rec:
        raise HTTPException(status_code=404, detail="License not found")

    return JSONResponse(content={"success": True, "data": rec})


@app.get("/restore", response_class=HTMLResponse)
async def restore_backup_page(token: str = ""):
    exp = RESTORE_TOKENS.get(token)
    if not exp or exp < time.time():
        return HTMLResponse(
            "<html dir='rtl'><body style='font-family:tahoma,sans-serif;background:#111;color:#f55;padding:40px;text-align:center'>"
            "<h2>⛔ لینک نامعتبر یا منقضی شده است</h2>"
            "<p style='color:#ccc'>در ربات تلگرام دستور <code>/restore_link</code> را بزنید تا لینک جدید ساخته شود.</p>"
            "</body></html>",
            status_code=403,
        )
    html_page = f"""<!DOCTYPE html>
<html lang="fa" dir="rtl">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>بازیابی بکاپ دیتابیس تپسی (PostgreSQL)</title>
<style>
  body{{font-family:tahoma,sans-serif;background:#0f172a;color:#e2e8f0;display:flex;align-items:center;justify-content:center;min-height:100vh;margin:0;padding:16px;box-sizing:border-box}}
  .card{{background:#1e293b;border:1px solid #334155;border-radius:16px;padding:28px;max-width:480px;width:100%;box-shadow:0 10px 30px rgba(0,0,0,.4)}}
  h2{{margin:0 0 12px;color:#38bdf8;font-size:20px}}
  p{{color:#94a3b8;font-size:14px;line-height:1.7}}
  input[type=file]{{width:100%;padding:12px;background:#0f172a;border:1px dashed #475569;border-radius:10px;color:#e2e8f0;margin:14px 0;box-sizing:border-box}}
  button{{width:100%;padding:13px;background:#0284c7;color:#fff;border:none;border-radius:10px;font-size:15px;font-weight:bold;cursor:pointer}}
  button:disabled{{background:#475569;cursor:not-allowed}}
  #status{{margin-top:16px;padding:12px;border-radius:10px;background:#0f172a;font-size:13px;line-height:1.8;white-space:pre-wrap;display:none}}
</style>
</head>
<body>
<div class="card">
  <h2>📦 بازیابی بکاپ دیتابیس تپسی (PostgreSQL)</h2>
  <p>فایل بکاپ <b>.json</b>، <b>.zip</b> یا <b>.gz</b> (حتی بکاپ‌های قدیمی Redis) را انتخاب کنید:</p>
  <input id="fileInput" type="file" accept=".json,.zip,.gz">
  <button id="uploadBtn" onclick="uploadBackup()">🚀 شروع آپلود و بازیابی</button>
  <div id="status"></div>
</div>
<script>
async function uploadBackup() {{
  const inp = document.getElementById('fileInput');
  const btn = document.getElementById('uploadBtn');
  const st = document.getElementById('status');
  if (!inp.files || !inp.files.length) {{ alert('لطفاً یک فایل انتخاب کنید.'); return; }}
  const file = inp.files[0];
  btn.disabled = true;
  st.style.display = 'block';
  st.style.color = '#fbbf24';
  st.textContent = '⏳ در حال آپلود فایل (' + (file.size/1024/1024).toFixed(2) + ' MB) و وارد کردن به PostgreSQL... لطفاً صفحه را نبندید.';
  try {{
    const res = await fetch('/api/tapsi/restore-upload?token={esc(token)}&filename=' + encodeURIComponent(file.name), {{
      method: 'POST',
      body: file
    }});
    const data = await res.json();
    if (res.ok && data.success) {{
      st.style.color = data.restored_licenses > 0 ? '#4ade80' : '#fbbf24';
      st.textContent = '✅ بازیابی با موفقیت انجام شد!\n'
        + '🧩 فرمت: ' + data.mode + '\n'
        + '📥 کلیدهای واردشده: ' + data.restored + '\n'
        + '🚕 لایسنس‌های واردشده: ' + data.restored_licenses + '\n'
        + '👥 همکاران واردشده: ' + data.restored_partners + '\n'
        + '⏭ موارد ردشده: ' + data.skipped + '\n'
        + '🗄 مجموع لایسنس‌های فعلی دیتابیس: ' + data.total_licenses;
    }} else {{
      st.style.color = '#f87171';
      st.textContent = '❌ خطا: ' + (data.detail || JSON.stringify(data));
    }}
  }} catch (e) {{
    st.style.color = '#f87171';
    st.textContent = '❌ خطای ارتباط با سرور: ' + e.message;
  }} finally {{
    btn.disabled = false;
  }}
}}
</script>
</body></html>"""
    return HTMLResponse(html_page)


@app.post("/api/tapsi/restore-upload")
async def api_restore_upload(request: Request, token: str = "", filename: str = "backup.json"):
    exp = RESTORE_TOKENS.get(token)
    if not exp or exp < time.time():
        raise HTTPException(status_code=403, detail="لینک نامعتبر یا منقضی شده است.")
    raw_bytes = await request.body()
    if not raw_bytes:
        raise HTTPException(status_code=400, detail="فایل خالی است.")
    try:
        raw_text = await asyncio.to_thread(extract_json_text_from_bytes, raw_bytes, filename)
        res = await run_db(restore_redis_backup_from_json, raw_text)
        total_lics = await run_db(count_tapsi_licenses)
        return JSONResponse(content={
            "success": True,
            "mode": res["mode"],
            "restored": res["restored"],
            "restored_licenses": res.get("restored_licenses", 0),
            "restored_partners": res.get("restored_partners", 0),
            "skipped": res["skipped"],
            "total_licenses": total_lics,
        })
    except Exception as e:
        raise HTTPException(status_code=400, detail=str(e))


@app.get("/health")
async def health_check():
    ok = await run_db(db_available)
    total_lics = await run_db(count_tapsi_licenses) if ok else 0
    return {
        "status": "ok",
        "service": "tapsi-license-discount-manager",
        "database_engine": "postgresql",
        "database": "connected" if ok else "disconnected",
        "licenses": total_lics,
        "redis_migration_configured": bool(REDIS_URL),
        "last_migration": _last_migration_report,
        "bot": "running" if tg_application else "stopped",
    }


if __name__ == "__main__":
    uvicorn.run(app, host="0.0.0.0", port=PORT, log_level="info")
