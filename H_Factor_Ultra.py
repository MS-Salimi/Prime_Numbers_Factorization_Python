#!/usr/bin/env python3
"""
H_Factor_Ultra(N) - پیاده‌سازی کامل، تمام‌صحیح و مستقل در پایتون (بدون کتابخانه خارجی)
شامل لایه‌های:
  0  : توان کامل + آزمون اول‌سنجی Baillie-PSW (میلر-رابین + لوکاس قوی)
  1A : پیش‌غربال بخش‌بندی‌شده چرخ 210
  1B : لمان-فرما با ماسک‌های بیتی مانده‌های درجه دوم (T(518))
  1C : رو پولارد (نسخه برنت با دسته‌بندی ب.م.م)
  2A : دوگانه p-1 و p+1 (اویلر-کاسینی) دومرحله‌ای روی چرخ 210 (T(519))
  2B : منحنی بیضوی لنسترا روی خم ادواردز پیچ‌خورده (Twisted Edwards ECM)
  3A : غربال درجه دوم خودآغازگر تمام‌صحیح W210-SIQS + تغییر بزرگ‌اول + جبر خطی F_2 (T(520))
"""

from array import array
from collections import defaultdict
from math import gcd, isqrt
import time

# =============================================================================
# 1. جداول پایه چرخ 210 و ماسک‌های بیتی مانده‌های درجه دوم
# =============================================================================

_WHEEL_210_RES = tuple(
    r for r in range(210) if (r % 2) and (r % 3) and (r % 5) and (r % 7)
)  # 48 باقیمانده متباین با 210

_WHEEL_210_GAP = tuple(
    (_WHEEL_210_RES[i + 1] - _WHEEL_210_RES[i]) if i < 47
    else (210 + _WHEEL_210_RES[0] - _WHEEL_210_RES[47])
    for i in range(48)
)

_PHI4_TAB = []
_cnt = 0
for _r in range(210):
    if _r > 0 and (_r % 2) and (_r % 3) and (_r % 5) and (_r % 7):
        _cnt += 1
    _PHI4_TAB.append(_cnt)
_PHI4_TAB = tuple(_PHI4_TAB)


def phi4(x: int) -> int:
    """تعداد اعداد [1, x] متباین با 210 در زمان O(1)."""
    if x <= 0:
        return 0
    return 48 * (x // 210) + _PHI4_TAB[x % 210]


def _make_qr_mask(mod: int) -> int:
    mask = 0
    for r in range(mod):
        mask |= 1 << ((r * r) % mod)
    return mask


# ماسک‌های بیتی مانده‌های درجه دوم برای فیلتر سریع بیش از 99.2% نامربع‌ها در T(518)
_QR_64 = _make_qr_mask(64)
_QR_9  = _make_qr_mask(9)
_QR_5  = _make_qr_mask(5)
_QR_7  = _make_qr_mask(7)
_QR_11 = _make_qr_mask(11)
_QR_13 = _make_qr_mask(13)
_QR_17 = _make_qr_mask(17)
_QR_19 = _make_qr_mask(19)


# =============================================================================
# 2. زیرساخت تمام‌صحیح (ریشه‌گیری، لگاریتم نقطه ثابت، ژاکوبی و غربال چرخ 210)
# =============================================================================

def iroot(n: int, k: int) -> int:
    """ریشه k-ام صحیح دقیق: floor(n^(1/k)) بدون ممیز شناور."""
    if n < 2 or k == 1:
        return n
    if k == 2:
        return isqrt(n)
    x = 1 << ((n.bit_length() + k - 1) // k)
    k1 = k - 1
    while True:
        y = (k1 * x + n // (x ** k1)) // k
        if y >= x:
            return x
        x = y


def icbrt(n: int) -> int:
    """ریشه سوم صحیح دقیق: floor(cbrt(n))."""
    return iroot(n, 3)


_FP_SCALE = 1_000_000_000  # مقیاس نقطه ثابت 10^9


def ln_fixed(x: int) -> int:
    """لگاریتم طبیعی تمام‌صحیح 10^9 * ln(x) با دقت بالا بدون float."""
    if x <= 1:
        return 0
    k = x.bit_length() - 1
    r_s = (x * _FP_SCALE) >> k
    if r_s > 1_414_213_562:
        r_s >>= 1
        k += 1
    t = ((r_s - _FP_SCALE) * _FP_SCALE) // (r_s + _FP_SCALE)
    t2 = (t * t) // _FP_SCALE
    term = t
    total = term
    for denom in (3, 5, 7, 9, 11):
        term = (term * t2) // _FP_SCALE
        total += term // denom
    return 693_147_181 * k + 2 * total


def jacobi(a: int, n: int) -> int:
    """نماد ژاکوبی (a / n) برای n فرد و مثبت."""
    a %= n
    result = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                result = -result
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            result = -result
        a %= n
    return result if n == 1 else 0


def wheel210_sieve_segment(low: int, high: int, base_primes: list[int]) -> list[int]:
    """غربال بخش‌بندی‌شده چرخ 210 در بازه [low, high] با برش آرایه‌ای در سطح C."""
    if high < 2 or low > high:
        return []
    primes: list[int] = []
    for sp in (2, 3, 5, 7):
        if low <= sp <= high:
            primes.append(sp)

    start_val = 11 if low < 11 else low
    if start_val > high:
        return primes

    k_start = phi4(start_val - 1)
    k_end = phi4(high) - 1
    size = k_end - k_start + 1
    if size <= 0:
        return primes

    is_prime = bytearray(b"\x01") * size
    limit_p = isqrt(high)
    res_tab = _WHEEL_210_RES
    phi4_tab = _PHI4_TAB

    for p in base_primes:
        if p < 11:
            continue
        if p > limit_p:
            break
        q_min = (start_val + p - 1) // p
        if q_min < p:
            q_min = p
        q_max = high // p
        if q_min > q_max:
            continue
        j_lo = phi4(q_min - 1)
        j_hi = phi4(q_max) - 1
        if j_lo > j_hi:
            continue
        if j_hi - j_lo < 48:
            for j in range(j_lo, j_hi + 1):
                m = p * (210 * (j // 48) + res_tab[j % 48])
                idx = 48 * (m // 210) + phi4_tab[m % 210] - 1 - k_start
                is_prime[idx] = 0
        else:
            step = 48 * p
            for j in range(j_lo, j_lo + 48):
                m = p * (210 * (j // 48) + res_tab[j % 48])
                offset = 48 * (m // 210) + phi4_tab[m % 210] - 1 - k_start
                count = (size - 1 - offset) // step + 1
                is_prime[offset::step] = b"\x00" * count

    q_block, r_idx = divmod(k_start, 48)
    base_val = q_block * 210
    for flag in is_prime:
        if flag:
            primes.append(base_val + res_tab[r_idx])
        r_idx += 1
        if r_idx == 48:
            r_idx = 0
            base_val += 210
    return primes


def wheel210_sieve_up_to(limit: int) -> list[int]:
    """تولید تمام اعداد اول <= limit با چرخ 210."""
    if limit < 2:
        return []
    if limit <= 10:
        return [p for p in (2, 3, 5, 7) if p <= limit]
    small = wheel210_sieve_up_to(isqrt(limit))
    return wheel210_sieve_segment(2, limit, small)


# کش کوچک اعداد اول پایه برای پرهیز از تولید تکراری
_SMALL_PRIMES_CACHE: list[int] = wheel210_sieve_up_to(5000)


def get_primes_up_to(limit: int) -> list[int]:
    global _SMALL_PRIMES_CACHE
    if _SMALL_PRIMES_CACHE[-1] < limit:
        _SMALL_PRIMES_CACHE = wheel210_sieve_up_to(max(limit, _SMALL_PRIMES_CACHE[-1] * 2))
    # برش دقیق تا limit با جست‌وجوی دودویی
    lo, hi = 0, len(_SMALL_PRIMES_CACHE)
    while lo < hi:
        mid = (lo + hi) >> 1
        if _SMALL_PRIMES_CACHE[mid] <= limit:
            lo = mid + 1
        else:
            hi = mid
    return _SMALL_PRIMES_CACHE[:lo]


# =============================================================================
# 3. لایه ۰: دروازه تشخیص توان کامل و آزمون اول‌سنجی Baillie-PSW
# =============================================================================

def exact_perfect_power(n: int) -> tuple[int, int] | None:
    """اگر n = r^k (k >= 2) باشد، (r, k) وگرنه None برمی‌گرداند."""
    if n < 4:
        return None
    max_exp = n.bit_length()
    for p in get_primes_up_to(max_exp):
        r = iroot(n, p)
        if r ** p == n:
            return r, p
    return None


def _miller_rabin_base(n: int, a: int, d: int, s: int) -> bool:
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = (x * x) % n
        if x == n - 1:
            return True
    return False


def _strong_lucas_prp(n: int) -> bool:
    """آزمون قوی لوکاس با انتخاب Selfridge (بخشی از Baillie-PSW)."""
    sr = isqrt(n)
    if sr * sr == n:
        return False

    # یافتن نخستین D در 5, -7, 9, -11, ... با jacobi(D, n) == -1
    d_abs = 5
    sign = 1
    while True:
        D = sign * d_abs
        j = jacobi(D, n)
        if j == -1:
            break
        if j == 0 and d_abs < n:
            return False
        d_abs += 2
        sign = -sign

    P = 1
    Q = (1 - D) // 4
    if 1 < gcd(abs(Q), n) < n:
        return False

    # n + 1 = d * 2^s
    d = n + 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    u = 1
    v = P % n
    qk = Q % n
    for bit in bin(d)[3:]:
        u = (u * v) % n
        v = (v * v - 2 * qk) % n
        qk = (qk * qk) % n
        if bit == "1":
            tu = P * u + v
            if tu & 1:
                tu += n
            tv = D * u + P * v
            if tv & 1:
                tv += n
            u = (tu >> 1) % n
            v = (tv >> 1) % n
            qk = (qk * Q) % n

    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        qk = (qk * qk) % n
        if v == 0:
            return True
    return False


_TINY_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
_MR_DET_64   = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime_bpsw(n: int) -> bool:
    """آزمون اول‌سنجی Baillie-PSW (قطعی برای n < 2^64 و فوق‌مطمئن برای اعداد بزرگ)."""
    if n < 2:
        return False
    for p in _TINY_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    if n < (1 << 64):
        for a in _MR_DET_64:
            if a % n != 0 and not _miller_rabin_base(n, a % n, d, s):
                return False
        return True

    # برای n >= 2^64: میلر-رابین پایه 2 + آزمون قوی لوکاس (Baillie-PSW)
    if not _miller_rabin_base(n, 2, d, s):
        return False
    return _strong_lucas_prp(n)


# =============================================================================
# 4. لایه ۱: پیش‌غربال چرخ 210 + لمان-فرما T(518) + رو پولارد برنت
# =============================================================================

def layer1a_wheel210_trial_division(n: int, b_trial: int) -> tuple[int, dict[int, int]]:
    """لایه 1-الف: حذف تمام عوامل اول کوچک تا min(isqrt(n), b_trial) با چرخ 210."""
    factors: dict[int, int] = {}
    if n < 2:
        return n, factors

    limit = min(isqrt(n), b_trial)
    if limit < 2:
        return n, factors

    # 1) عوامل بسیار کوچک
    for p in (2, 3, 5, 7):
        if p > limit:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors[p] = e
            limit = min(isqrt(n), b_trial)

    if n == 1 or limit < 11:
        return n, factors

    # 2) پیمایش بلوکی روی چرخ 210
    base_primes = get_primes_up_to(isqrt(limit))
    block_size = 65_536
    low = 11
    while low <= limit and n > 1:
        high = min(limit, low + block_size - 1)
        for p in wheel210_sieve_segment(low, high, base_primes):
            if p * p > n:
                return n, factors
            if n % p == 0:
                e = 0
                while n % p == 0:
                    n //= p
                    e += 1
                factors[p] = e
                limit = min(isqrt(n), b_trial)
                if p > limit:
                    break
        low = high + 1
    return n, factors


def _is_square_qr_filtered(d: int) -> int:
    """بررسی سریع مربع کامل با ماسک‌های بیتی مانده‌های درجه دوم (T(518))."""
    if not ((_QR_64 >> (d & 63)) & 1):
        return -1
    if not ((_QR_9 >> (d % 9)) & 1):
        return -1
    if not ((_QR_5 >> (d % 5)) & 1):
        return -1
    if not ((_QR_7 >> (d % 7)) & 1):
        return -1
    if not ((_QR_11 >> (d % 11)) & 1):
        return -1
    if not ((_QR_13 >> (d % 13)) & 1):
        return -1
    if not ((_QR_17 >> (d % 17)) & 1):
        return -1
    if not ((_QR_19 >> (d % 19)) & 1):
        return -1
    b = isqrt(d)
    return b if b * b == d else -1


def layer1b_lehman_fermat(n: int, k_max: int = 2000, fermat_steps: int = 2000, full: bool = False) -> int:
    """
    لایه 1-ب: موتور لمان-فرما با فیلتر هم‌نهشتی پیمانه 4 و ماسک‌های بیتی QR (T(518)).
    اگر full=True باشد، نسخه قطعی O(n^(1/3)) را تا سقف icbrt(n) اجرا می‌کند.
    """
    if (n & 1) == 0:
        return 2
    s = isqrt(n)
    if s * s == n:
        return s

    l3 = icbrt(n)
    if full:
        # فاز 1 تضمین قطعی: حذف عوامل <= icbrt(n)
        rem, facs = layer1a_wheel210_trial_division(n, l3)
        if facs:
            return next(iter(facs))
        k_limit = l3
    else:
        k_limit = min(k_max, max(1, l3))

    n_mod4 = n & 3
    root6 = isqrt(l3 + 1) + 1  # ~ n^(1/6)

    for k in range(1, k_limit + 1):
        four_kn = 4 * k * n
        a_min = isqrt(four_kn - 1) + 1
        if full:
            delta = root6 // (4 * isqrt(k)) + 2
        elif k == 1:
            delta = fermat_steps
        else:
            delta = min(16, root6 // (4 * isqrt(k)) + 2)
        a_max = a_min + delta

        if (k & 1) == 0:
            # k زوج -> a حتماً فرد است (گام 2)
            if (a_min & 1) == 0:
                a_min += 1
            step = 2
        else:
            # k فرد -> a ≡ k + n (mod 4) (گام 4)
            target = (k + n_mod4) & 3
            a_min += (target - (a_min & 3)) & 3
            step = 4

        a = a_min
        while a <= a_max:
            d = a * a - four_kn
            b = _is_square_qr_filtered(d)
            if b >= 0:
                g = gcd(a + b, n)
                if 1 < g < n:
                    return g
            a += step
    return 1


def layer1c_brent_rho(n: int, max_steps: int = 200_000, max_seeds: int = 8) -> int:
    """لایه 1-ج: الگوریتم رو پولارد نسخه برنت با تجمیع دسته‌ای 128-تایی ب.م.م."""
    if (n & 1) == 0:
        return 2
    batch = 128
    for seed_idx in range(1, max_seeds + 1):
        c = seed_idx
        y = (seed_idx * 17 + 3) % n
        if y == 0:
            y = 2
        g = 1
        r = 1
        q = 1
        steps = 0
        x = y
        ys = y
        while g == 1 and steps < max_steps:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1 and steps < max_steps:
                ys = y
                lim = min(batch, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    diff = x - y if x >= y else y - x
                    q = (q * diff) % n
                g = gcd(q, n)
                k += lim
                steps += lim
            r <<= 1

        if g == n:
            while True:
                ys = (ys * ys + c) % n
                diff = x - ys if x >= ys else ys - x
                g = gcd(diff, n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    return 1


# =============================================================================
# 5. لایه ۲-الف: دوگانه اویلر-کاسینی p ± 1 دومرحله‌ای روی چرخ 210 (T(519))
# =============================================================================

def _lucas_v_chain(m: int, v: int, n: int) -> int:
    """محاسبه دقیق V_m(v, 1) mod n با نردبان مونتگومری (O(log m) ضرب)."""
    if m == 0:
        return 2 % n
    if m == 1:
        return v % n
    r0 = v % n
    r1 = (r0 * r0 - 2) % n
    for bit in bin(m)[3:]:
        if bit == "0":
            r1 = (r0 * r1 - v) % n
            r0 = (r0 * r0 - 2) % n
        else:
            r0 = (r0 * r1 - v) % n
            r1 = (r1 * r1 - 2) % n
    return r0


def layer2a_dual_pm1_wheel210(n: int, b1: int, b2: int) -> int:
    """لایه 2-الف: الگوریتم هم‌زمان p-1 و p+1 دومرحله‌ای روی چرخ 210 (T(519))."""
    primes_b1 = get_primes_up_to(b1)

    # انتخاب پارامتر P برای p+1 به‌طوری که jacobi(P^2 - 4, n) == -1
    P = 3
    while True:
        j = jacobi(P * P - 4, n)
        if j == -1:
            break
        if j == 0:
            g = gcd(P * P - 4, n)
            if 1 < g < n:
                return g
        P += 1

    x = 2 % n      # حالت p - 1
    v = P % n      # حالت p + 1

    # --- مرحله 1: پیمایش اعداد اول تا B1 ---
    x_saved, v_saved = x, v
    batch_start = 0
    for idx, q in enumerate(primes_b1):
        # بیشترین توان q^e <= B1
        qe = q
        while qe * q <= b1:
            qe *= q
        x = pow(x, qe, n)
        v = _lucas_v_chain(qe, v, n)

        if (idx & 255) == 255 or idx == len(primes_b1) - 1:
            g1 = gcd(x - 1, n)
            if 1 < g1 < n:
                return g1
            if g1 == n:
                # نجات با بازگشت به بلوک قبلی + شکافت نیم‌توان اویلر (H3_Opt)
                xt = x_saved
                for q2 in primes_b1[batch_start : idx + 1]:
                    qe2 = q2
                    while qe2 <= b1:
                        xt_next = pow(xt, q2, n)
                        gt = gcd(xt_next - 1, n)
                        if 1 < gt < n:
                            return gt
                        if gt == n:
                            if q2 == 2:
                                gt2 = gcd(xt + 1, n)
                                if 1 < gt2 < n:
                                    return gt2
                            break
                        xt = xt_next
                        qe2 *= q2
            g2 = gcd(v - 2, n)
            if 1 < g2 < n:
                return g2
            x_saved, v_saved = x, v
            batch_start = idx + 1

    if b2 <= b1:
        return 1

    # --- مرحله 2: Baby-Step Giant-Step روی چرخ 210 (1 ضرب به ازای هر 210 عدد) ---
    # پیش‌محاسبه x^r و V_r برای 48 باقیمانده چرخ 210
    x_res: dict[int, int] = {}
    v_res: dict[int, int] = {}
    x_gaps = {d: pow(x, d, n) for d in (2, 4, 6, 8, 10)}
    x_cur = x
    for i, r in enumerate(_WHEEL_210_RES):
        x_res[r] = x_cur
        v_res[r] = _lucas_v_chain(r, v, n)
        if i < 47:
            x_cur = (x_cur * x_gaps[_WHEEL_210_GAP[i]]) % n

    x_210 = (x_cur * x_gaps[_WHEEL_210_GAP[47]]) % n  # دقیقاً x^210 mod n
    v_210 = _lucas_v_chain(210, v, n)

    q_cur = max(1, (b1 + 1) // 210)
    x_giant_next = pow(x_210, q_cur + 1, n)
    v_giant_prev = _lucas_v_chain(q_cur - 1, v_210, n)
    v_giant_curr = _lucas_v_chain(q_cur, v_210, n)

    base_primes = get_primes_up_to(isqrt(b2))
    seg_size = 131_072
    low = max(b1 + 1, 210 * q_cur)

    while low <= b2:
        high = min(b2, low + seg_size - 1)
        acc_m = 1
        acc_p = 1
        for p in wheel210_sieve_segment(low, high, base_primes):
            q_val, r_val = divmod(p, 210)
            while q_cur < q_val:
                x_giant_next = (x_giant_next * x_210) % n
                v_giant_prev, v_giant_curr = v_giant_curr, (v_giant_curr * v_210 - v_giant_prev) % n
                q_cur += 1
            acc_m = (acc_m * (x_giant_next - x_res[210 - r_val])) % n
            acc_p = (acc_p * (v_giant_curr - v_res[r_val])) % n

        g1 = gcd(acc_m, n)
        if 1 < g1 < n:
            return g1
        g2 = gcd(acc_p, n)
        if 1 < g2 < n:
            return g2
        low = high + 1

    return 1


# =============================================================================
# 6. لایه ۲-ب: منحنی بیضوی لنسترا روی خم ادواردز پیچ‌خورده (Twisted Edwards ECM)
#    معادله: -x^2 + y^2 = 1 + d*x^2*y^2 (مختصات تصویری گسترده بدون تقسیم)
# =============================================================================

def _edwards_dbl(P: tuple[int, int, int, int], n: int) -> tuple[int, int, int, int]:
    """دوبرابر کردن نقطه روی خم ادواردز پیچ‌خورده با a = -1 (بدون معکوس پیمانه‌ای)."""
    X1, Y1, Z1, _ = P
    A = (X1 * X1) % n
    B = (Y1 * Y1) % n
    C = (2 * Z1 * Z1) % n
    D = (-A) % n
    E = ((X1 + Y1) * (X1 + Y1) - A - B) % n
    G = (D + B) % n
    F = (G - C) % n
    H = (D - B) % n
    return ((E * F) % n, (G * H) % n, (F * G) % n, (E * H) % n)


def _edwards_add(
    P1: tuple[int, int, int, int],
    P2: tuple[int, int, int, int],
    k2d: int,
    n: int,
) -> tuple[int, int, int, int]:
    """جمع یک‌پارچه دو نقطه روی خم ادواردز پیچ‌خورده با a = -1 (k2d = 2d mod n)."""
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 - X2)) % n
    B = ((Y1 + X1) * (Y2 + X2)) % n
    C = (T1 * k2d % n * T2) % n
    D = (2 * Z1 * Z2) % n
    E = (B - A) % n
    F = (D - C) % n
    G = (D + C) % n
    H = (B + A) % n
    return ((E * F) % n, (G * H) % n, (F * G) % n, (E * H) % n)


def _edwards_mul(k: int, P: tuple[int, int, int, int], k2d: int, n: int) -> tuple[int, int, int, int]:
    """ضرب اسکالر [k]P روی خم ادواردز پیچ‌خورده."""
    if k == 0:
        return (0, 1, 1, 0)
    if k == 1:
        return P
    R = P
    for bit in bin(k)[3:]:
        R = _edwards_dbl(R, n)
        if bit == "1":
            R = _edwards_add(R, P, k2d, n)
    return R


def layer2b_twisted_edwards_ecm(n: int, b1: int, b2: int, num_curves: int, seed_offset: int = 0) -> int:
    """لایه 2-ب: روش منحنی بیضوی ECM روی خم ادواردز پیچ‌خورده (مرحله 1 و 2 با چرخ 210)."""
    primes_b1 = get_primes_up_to(b1)
    # پیش‌محاسبه توان‌های q^e <= B1 یک‌بار برای همه منحنی‌ها
    stage1_powers: list[int] = []
    for q in primes_b1:
        qe = q
        while qe * q <= b1:
            qe *= q
        stage1_powers.append(qe)

    base_primes_b2 = get_primes_up_to(isqrt(b2)) if b2 > b1 else []

    for curve_idx in range(num_curves):
        # تولید قطعی و بدون نیاز به random نقطه (x1, y1) و پارامتر d منحنی -x^2 + y^2 = 1 + d*x^2*y^2
        s = seed_offset + curve_idx + 2
        x1 = (s * 2654435761 + 7) % n
        y1 = (s * 40503 + 13) % n
        if x1 < 2:
            x1 = 2
        if y1 < 2:
            y1 = 3
        denom = (x1 * x1 % n) * (y1 * y1 % n) % n
        g = gcd(denom, n)
        if 1 < g < n:
            return g
        if g == n:
            continue
        inv_den = pow(denom, -1, n)
        d = ((y1 * y1 - x1 * x1 - 1) * inv_den) % n
        if d == 0 or d == n - 1:
            continue
        k2d = (2 * d) % n
        P = (x1, y1, 1, (x1 * y1) % n)

        # --- مرحله 1 ECM ---
        for idx, qe in enumerate(stage1_powers):
            P = _edwards_mul(qe, P, k2d, n)
            if (idx & 63) == 63:
                g = gcd(P[0], n)
                if 1 < g < n:
                    return g
                if g == n:
                    break

        g = gcd(P[0], n)
        if 1 < g < n:
            return g
        if g == n:
            continue
        g = gcd(P[2], n)
        if 1 < g < n:
            return g

        if b2 <= b1:
            continue

        # --- مرحله 2 ECM: Baby-Step Giant-Step روی چرخ 210 ---
        gap_pts = {
            2: _edwards_dbl(P, n),
        }
        gap_pts[4] = _edwards_dbl(gap_pts[2], n)
        gap_pts[6] = _edwards_add(gap_pts[4], gap_pts[2], k2d, n)
        gap_pts[8] = _edwards_dbl(gap_pts[4], n)
        gap_pts[10] = _edwards_add(gap_pts[8], gap_pts[2], k2d, n)

        r_pts: dict[int, tuple[int, int]] = {}
        cur_R = P
        for i, r in enumerate(_WHEEL_210_RES):
            r_pts[r] = (cur_R[1], cur_R[2])  # فقط (Y_r, Z_r) لازم است
            if i < 47:
                cur_R = _edwards_add(cur_R, gap_pts[_WHEEL_210_GAP[i]], k2d, n)

        P_210 = _edwards_add(cur_R, gap_pts[_WHEEL_210_GAP[47]], k2d, n)
        q_cur = max(1, (b1 + 1) // 210)
        Q_giant = _edwards_mul(q_cur, P_210, k2d, n)

        seg_size = 65_536
        low = max(b1 + 1, 210 * q_cur)
        while low <= b2:
            high = min(b2, low + seg_size - 1)
            acc = 1
            for p in wheel210_sieve_segment(low, high, base_primes_b2):
                q_val, r_val = divmod(p, 210)
                while q_cur < q_val:
                    Q_giant = _edwards_add(Q_giant, P_210, k2d, n)
                    q_cur += 1
                Yr, Zr = r_pts[r_val]
                acc = (acc * (Q_giant[1] * Zr - Yr * Q_giant[2])) % n
            g = gcd(acc, n)
            if 1 < g < n:
                return g
            if g == n:
                break
            low = high + 1

    return 1


# =============================================================================
# 7. لایه ۳-الف: غربال درجه دوم خودآغازگر تمام‌صحیح W210-SIQS (T(520))
# =============================================================================

def _tonelli_shanks(a: int, p: int) -> int:
    """حل t^2 ≡ a (mod p) برای p اول فرد و a مانده درجه دوم."""
    a %= p
    if a == 0:
        return 0
    if p == 2:
        return a
    if (p & 3) == 3:
        return pow(a, (p + 1) >> 2, p)

    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1

    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1

    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) >> 1, p)

    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def _choose_knuth_schroeppel_multiplier(n: int) -> int:
    """انتخاب تمام‌صحیح ضریب تقویتی k با امتیاز کنوث-شروپل (بدون float)."""
    candidates = (1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37)
    small_odd_primes = [p for p in get_primes_up_to(100) if p > 2]
    ln2 = ln_fixed(2)
    best_k = 1
    best_score = -(1 << 62)

    for k in candidates:
        kn = k * n
        score = -(ln_fixed(k) >> 1)
        kn8 = kn & 7
        if kn8 == 1:
            score += 2 * ln2
        elif kn8 == 5:
            score += ln2
        elif (kn & 3) == 3:
            score += ln2 >> 1

        for p in small_odd_primes:
            lnp = ln_fixed(p)
            r = kn % p
            if r == 0:
                score += lnp // p
            elif jacobi(r, p) == 1:
                score += (2 * lnp) // (p - 1)

        if score > best_score:
            best_score = score
            best_k = k
    return best_k


def layer3a_w210_siqs(n: int, mult_override: int | None = None, scale_boost: int = 1) -> int:
    """
    لایه 3-الف: غربال درجه دوم خودآغازگر تمام‌صحیح روی چرخ 210 (W210-SIQS - T(520))
    با کد گِرِی، تغییر بزرگ‌اول (SLP) و جبر خطی بیتی XOR روی F_2.
    """
    if (n & 1) == 0:
        return 2
    sr = isqrt(n)
    if sr * sr == n:
        return sr

    k = mult_override if mult_override is not None else _choose_knuth_schroeppel_multiplier(n)
    kn = k * n
    digits = len(str(kn))

    # تنظیم تمام‌صحیح مرز همواری B و نیم‌پهنای غربال M بر حسب تعداد ارقام
    if digits <= 24:
        B, M = 1800, 20_000
    elif digits <= 30:
        B, M = 3500, 32_768
    elif digits <= 36:
        B, M = 7000, 50_000
    elif digits <= 42:
        B, M = 14_000, 65_536
    elif digits <= 48:
        B, M = 26_000, 90_000
    else:
        B, M = 45_000, 120_000

    B *= scale_boost
    lp_bound = min(B * B, B * 100)

    # 1) ساخت پایه عوامل B با چرخ 210 و معیار نیم‌توان اویلر (H3_Opt)
    # اندیس 0 به علامت منفی (-1) اختصاص دارد
    fb_primes: list[int] = [-1]
    fb_roots: list[int]  = [0]
    fb_logs: list[int]   = [0]

    for p in get_primes_up_to(B):
        if p == 2:
            fb_primes.append(2)
            fb_roots.append(kn & 1)
            fb_logs.append(1)
            continue
        r = kn % p
        if r == 0:
            g = gcd(p, n)
            if 1 < g < n:
                return g
            # p مقسوم‌علیه k است نه n -> ریشه 0
            fb_primes.append(p)
            fb_roots.append(0)
            fb_logs.append((ln_fixed(p) + 346_573_590) // 693_147_181)
            continue
        if pow(r, (p - 1) >> 1, p) == 1:
            t_p = _tonelli_shanks(r, p)
            fb_primes.append(p)
            fb_roots.append(t_p)
            fb_logs.append((ln_fixed(p) + 346_573_590) // 693_147_181)

    fb_len = len(fb_primes)
    # فهرست شاخص‌های مناسب برای ساخت A (اعداد اول فرد میانی نامقسوم‌علیه k)
    root_2kn = isqrt(2 * kn)
    a_target = max(1000, root_2kn // M)

    # تعیین تعداد عوامل s برای A
    s_factors = 3
    while s_factors < 9 and iroot(a_target, s_factors) > 4000:
        s_factors += 1
    q_ideal = max(40, iroot(a_target, s_factors))

    cand_q_indices = [
        idx for idx in range(2, fb_len)
        if fb_primes[idx] >= 29 and (kn % fb_primes[idx] != 0)
    ]
    if len(cand_q_indices) < s_factors + 2:
        return 1

    # پیدا کردن جایگاه نزدیک به q_ideal در cand_q_indices
    mid_pos = 0
    while mid_pos < len(cand_q_indices) - 1 and fb_primes[cand_q_indices[mid_pos]] < q_ideal:
        mid_pos += 1

    # داده‌های حذف گاوسی بیتی افزایشی روی F_2 (با int های دلخواه پایتون)
    relations: list[tuple[int, dict[int, int]]] = []  # (x_val mod n, {fb_idx: exp})
    pivots: dict[int, tuple[int, int]] = {}           # msb -> (vec_mask, comb_mask)
    partials: dict[int, tuple[int, dict[int, int]]] = {}

    def add_full_relation(x_val: int, exps: dict[int, int]) -> int:
        """افزودن رابطه کامل و بررسی فوری فضای پوچ با حذف گاوسی کلمه‌ای XOR."""
        rel_idx = len(relations)
        relations.append((x_val, exps))

        vec = 0
        for fi, e in exps.items():
            if e & 1:
                vec |= 1 << fi
        comb = 1 << rel_idx

        while vec:
            msb = vec.bit_length() - 1
            piv = pivots.get(msb)
            if piv is None:
                pivots[msb] = (vec, comb)
                return 1
            vec ^= piv[0]
            comb ^= piv[1]

        # vec == 0 -> وابستگی خطی یافت شد: آزمایش X^2 ≡ Y^2 (mod n)
        X = 1
        total_exps: dict[int, int] = defaultdict(int)
        c_bits = comb
        while c_bits:
            lsb = c_bits & -c_bits
            ri = lsb.bit_length() - 1
            rx, re = relations[ri]
            X = (X * rx) % n
            for fi, e in re.items():
                total_exps[fi] += e
            c_bits ^= lsb

        Y = 1
        for fi, e in total_exps.items():
            if fi == 0:
                continue  # علامت منفی با توان زوج برابر +1 است
            Y = (Y * pow(fb_primes[fi], e >> 1, n)) % n

        for diff in (X - Y, X + Y):
            g = gcd(diff % n, n)
            if 1 < g < n:
                return g
        return 1

    # حلقه اصلی تولید A و پیمایش چندجمله‌ای‌های SIQS با کد گِرِی
    sieve_size = 2 * M
    lp_bits = lp_bound.bit_length()
    sieve_min_p = 19
    small_fudge = 15
    used_a: set[int] = set()
    poly_seed = 0
    max_a_tries = max(400, fb_len * 2)

    for _ in range(max_a_tries):
        # انتخاب s_factors عدد اول متمایز نزدیک q_ideal
        span = max(s_factors * 3, min(len(cand_q_indices), 40))
        lo_i = max(0, mid_pos - span // 2)
        hi_i = min(len(cand_q_indices), lo_i + span)
        lo_i = max(0, hi_i - span)
        pool = cand_q_indices[lo_i:hi_i]
        if len(pool) < s_factors:
            pool = cand_q_indices

        chosen: list[int] = []
        chosen_set: set[int] = set()
        step_pick = (poly_seed * 7 + 3) % len(pool)
        pos_pick = (poly_seed * 13 + 1) % len(pool)
        poly_seed += 1

        while len(chosen) < s_factors - 1:
            cand_fi = pool[pos_pick]
            if cand_fi not in chosen_set:
                chosen.append(cand_fi)
                chosen_set.add(cand_fi)
            pos_pick = (pos_pick + step_pick + 1) % len(pool)

        a_part = 1
        for fi in chosen:
            a_part *= fb_primes[fi]

        # انتخاب آخرین عامل نزدیک به a_target // a_part
        need = max(29, a_target // a_part)
        best_last = -1
        best_dist = 1 << 60
        for fi in cand_q_indices:
            if fi in chosen_set:
                continue
            dist = abs(fb_primes[fi] - need)
            if dist < best_dist:
                best_dist = dist
                best_last = fi
        if best_last < 0:
            continue
        chosen.append(best_last)
        chosen_set.add(best_last)

        A = a_part * fb_primes[best_last]
        if A in used_a:
            continue
        used_a.add(A)

        # محاسبه B_0 .. B_{s-1} با قضیه باقیمانده چینی
        B_terms: list[int] = []
        for fi in chosen:
            q = fb_primes[fi]
            aq = A // q
            gamma = (fb_roots[fi] * pow(aq, -1, q)) % q
            if gamma > (q >> 1):
                gamma = q - gamma
            B_terms.append(aq * gamma)

        B_val = sum(B_terms)

        # پیش‌محاسبه ریشه‌ها و تفاضل کد گِرِی برای تمام p در پایه عوامل (p != 2 و p ∤ A)
        active_primes: list[tuple[int, int, int]] = []  # (fb_idx, p, log_p)
        soln1: list[int] = []
        soln2: list[int] = []
        b_ainv: list[list[int]] = [[] for _ in range(s_factors)]
        direct_div_indices: list[int] = [1] + chosen  # اندیس 2 و عوامل A

        for fi in range(2, fb_len):
            if fi in chosen_set:
                continue
            p = fb_primes[fi]
            if kn % p == 0:
                direct_div_indices.append(fi)
                continue
            a_inv = pow(A, -1, p)
            tp = fb_roots[fi]
            r1 = ((tp - B_val) * a_inv) % p
            r2 = ((-tp - B_val) * a_inv) % p
            active_primes.append((fi, p, fb_logs[fi]))
            soln1.append(r1)
            soln2.append(r2)
            for j in range(1, s_factors):
                b_ainv[j].append((2 * B_terms[j] * a_inv) % p)

        signs = [1] * s_factors
        num_polys = 1 << (s_factors - 1)
        num_active = len(active_primes)

        for poly_i in range(1, num_polys + 1):
            C_val = (B_val * B_val - kn) // A

            # غربال وزن بیتی با آرایه 16 بیتی (مصون از سرریز)
            sieve = array("H", [0]) * sieve_size
            starts1 = [0] * num_active
            starts2 = [0] * num_active

            for idx_a in range(num_active):
                _, p, lp = active_primes[idx_a]
                s1 = (soln1[idx_a] + M) % p
                s2 = (soln2[idx_a] + M) % p
                starts1[idx_a] = s1
                starts2[idx_a] = s2
                if p >= sieve_min_p:
                    for pos in range(s1, sieve_size, p):
                        sieve[pos] += lp
                    if s2 != s1:
                        for pos in range(s2, sieve_size, p):
                            sieve[pos] += lp

            q_bits = max(abs(C_val).bit_length(), (A * M * M).bit_length())
            thresh = max(1, q_bits - lp_bits - small_fudge)

            # بررسی نامزدهای عبورکرده از آستانه
            for pos in range(sieve_size):
                if sieve[pos] < thresh:
                    continue
                x = pos - M
                qx = (A * x + 2 * B_val) * x + C_val
                if qx == 0:
                    g = gcd(abs(A * x + B_val), n)
                    if 1 < g < n:
                        return g
                    continue

                exps: dict[int, int] = {}
                rem = qx
                if rem < 0:
                    exps[0] = 1
                    rem = -rem

                # 1) تقسیم بر 2، عوامل A و عوامل k
                for fi in direct_div_indices:
                    p = fb_primes[fi]
                    if rem % p == 0:
                        e = 0
                        while rem % p == 0:
                            rem //= p
                            e += 1
                        exps[fi] = e

                # 2) تقسیم فقط بر اعدادی که pos % p منطبق بر ریشه است (فوق‌سریع)
                for idx_a in range(num_active):
                    if rem == 1:
                        break
                    fi, p, _ = active_primes[idx_a]
                    pm = pos % p
                    if pm == starts1[idx_a] or pm == starts2[idx_a]:
                        e = 0
                        while rem % p == 0:
                            rem //= p
                            e += 1
                        if e:
                            exps[fi] = e

                if rem > lp_bound:
                    continue

                # افزودن توان 1 برای عوامل A (زیرا A * Q(x) = (Ax + B)^2 - kN)
                for fi in chosen:
                    exps[fi] = exps.get(fi, 0) + 1

                x_val = (A * x + B_val) % n
                if x_val == 0:
                    continue

                if rem == 1:
                    factor = add_full_relation(x_val, exps)
                    if factor > 1:
                        return factor
                else:
                    # تغییر بزرگ‌اول (SLP): rem حتماً عدد اول است (rem < B^2)
                    g = gcd(rem, n)
                    if 1 < g < n:
                        return g
                    prev = partials.get(rem)
                    if prev is None:
                        partials[rem] = (x_val, exps)
                    else:
                        px_val, pexps = prev
                        inv_r = pow(rem, -1, n)
                        comb_x = (x_val * px_val % n) * inv_r % n
                        comb_exps = dict(pexps)
                        for fi, e in exps.items():
                            comb_exps[fi] = comb_exps.get(fi, 0) + e
                        factor = add_full_relation(comb_x, comb_exps)
                        if factor > 1:
                            return factor

            # گذار کد گِرِی به چندجمله‌ای بعدی (O(|B|) بدون معکوس پیمانه‌ای)
            if poly_i < num_polys:
                v_idx = (poly_i & -poly_i).bit_length()  # در بازه 1 .. s_factors - 1
                delta_arr = b_ainv[v_idx]
                if signs[v_idx] == 1:
                    signs[v_idx] = -1
                    B_val -= 2 * B_terms[v_idx]
                    for idx_a in range(num_active):
                        p = active_primes[idx_a][1]
                        d_p = delta_arr[idx_a]
                        soln1[idx_a] = (soln1[idx_a] + d_p) % p
                        soln2[idx_a] = (soln2[idx_a] + d_p) % p
                else:
                    signs[v_idx] = 1
                    B_val += 2 * B_terms[v_idx]
                    for idx_a in range(num_active):
                        p = active_primes[idx_a][1]
                        d_p = delta_arr[idx_a]
                        soln1[idx_a] = (soln1[idx_a] - d_p) % p
                        soln2[idx_a] = (soln2[idx_a] - d_p) % p

    return 1


# =============================================================================
# 8. ارکستراتور جامع H_Factor_Ultra(N) (T(527) و T(529))
# =============================================================================

def _schedule_params(bits: int) -> tuple[int, int, int, list[tuple[int, int, int]]]:
    """جدول زمان‌بندی بودجه پویا بر حسب طول بیتی عدد باقیمانده (T(529))."""
    if bits <= 120:
        return (120_000, 15_000, 300_000, [(2_000, 50_000, 12)])
    if bits <= 180:
        return (250_000, 40_000, 1_000_000, [(5_000, 150_000, 16), (20_000, 500_000, 12)])
    if bits <= 250:
        return (400_000, 80_000, 2_500_000, [(10_000, 300_000, 20), (50_000, 1_500_000, 20)])
    return (
        500_000,
        150_000,
        5_000_000,
        [(20_000, 600_000, 24), (100_000, 3_000_000, 24)],
    )


def H_Factor_Ultra(n: int, verbose: bool = True) -> dict[int, int]:
    """
    الگوریتم جامع تجزیه عدد صحیح N به عوامل اولش (H_Factor_Ultra - T(527)).
    خروجی: دیکشنری مرتب {عامل_اول: توان}.
    """
    if n < 2:
        return {}

    prime_factors: dict[int, int] = defaultdict(int)

    # --- لایه ۱-الف: پیش‌غربال سراسری چرخ 210 ---
    n_rem, small_facs = layer1a_wheel210_trial_division(n, b_trial=200_000)
    for p, e in small_facs.items():
        prime_factors[p] += e
    if verbose and small_facs:
        print(f"  [لایه 1A - چرخ 210] عوامل کوچک یافت شدند: {dict(small_facs)}")

    if n_rem == 1:
        return dict(sorted(prime_factors.items()))

    worklist: list[tuple[int, int]] = [(n_rem, 1)]

    while worklist:
        m, mult = worklist.pop()

        # --- لایه ۰: توان کامل و آزمون اول‌سنجی Baillie-PSW ---
        pp = exact_perfect_power(m)
        if pp is not None:
            r, k = pp
            if verbose:
                print(f"  [لایه 0 - توان کامل] {m} = {r}^{k}")
            worklist.append((r, mult * k))
            continue

        if is_prime_bpsw(m):
            prime_factors[m] += mult
            continue

        bits = m.bit_length()
        digits = len(str(m))

        # --- مسیر سریع برای اعداد کوچک و متوسط (<= 70 بیت) ---
        if bits <= 70:
            d = layer1b_lehman_fermat(m, k_max=500, fermat_steps=1000, full=False)
            src = "لایه 1B - لمان-فرما"
            if d == 1:
                d = layer1c_brent_rho(m, max_steps=150_000)
                src = "لایه 1C - رو پولارد برنت"
            if d == 1:
                d = layer1b_lehman_fermat(m, full=True)
                src = "لایه 1B - لمان قطعی O(N^1/3)"
            if 1 < d < m:
                if verbose:
                    print(f"  [{src}] شکاف: {d} × {m // d}")
                worklist.append((d, mult))
                worklist.append((m // d, mult))
                continue

        # --- لایه ۱-ب: شکار آنی عوامل نزدیک به هم (T(518)) ---
        d = layer1b_lehman_fermat(m, k_max=2000, fermat_steps=2000, full=False)
        if 1 < d < m:
            if verbose:
                print(f"  [لایه 1B - لمان-فرما T(518)] شکاف یافت شد ({d.bit_length()} بیت)")
            worklist.append((d, mult))
            worklist.append((m // d, mult))
            continue

        rho_budget, b1_pm1, b2_pm1, ecm_levels = _schedule_params(bits)

        # --- لایه ۱-ج: رو پولارد برنت ---
        d = layer1c_brent_rho(m, max_steps=rho_budget)
        if 1 < d < m:
            if verbose:
                print(f"  [لایه 1C - رو پولارد برنت] شکاف یافت شد ({d.bit_length()} بیت)")
            worklist.append((d, mult))
            worklist.append((m // d, mult))
            continue

        # --- لایه ۲-الف: دوگانه اویلر-کاسینی p ± 1 روی چرخ 210 (T(519)) ---
        d = layer2a_dual_pm1_wheel210(m, b1_pm1, b2_pm1)
        if 1 < d < m:
            if verbose:
                print(f"  [لایه 2A - دوگانه p±1 T(519)] شکاف یافت شد ({d.bit_length()} بیت)")
            worklist.append((d, mult))
            worklist.append((m // d, mult))
            continue

        # --- لایه ۲-ب: منحنی بیضوی ادواردز پیچ‌خورده (Twisted Edwards ECM) ---
        seed_off = 0
        for b1_e, b2_e, curves in ecm_levels:
            d = layer2b_twisted_edwards_ecm(m, b1_e, b2_e, curves, seed_offset=seed_off)
            seed_off += curves
            if 1 < d < m:
                break
        if 1 < d < m:
            if verbose:
                print(f"  [لایه 2B - ادواردز ECM] شکاف یافت شد ({d.bit_length()} بیت)")
            worklist.append((d, mult))
            worklist.append((m // d, mult))
            continue

        # --- لایه ۳: سوئیچ به غربال زیرنمایی W210-SIQS (T(520)) ---
        if digits > 105 and verbose:
            print(
                f"  [هشدار لایه 3B] عدد باقیمانده {digits} رقمی است (فراتر از آستانه 105 رقمی SIQS؛ "
                "در مقیاس صنعتی نیازمند GNFS نیتیو است). تلاش با تشدید SIQS/ECM..."
            )

        if verbose:
            print(f"  [لایه 3A - W210-SIQS] شروع غربال درجه دوم روی عدد {digits} رقمی...")

        d = layer3a_w210_siqs(m)
        if d == 1:
            # خروج از بن‌بست: تغییر ضریب و افزایش پایه عوامل یا افزایش بودجه ECM
            for boost, m_ovr in ((2, 1), (2, 3), (3, 7)):
                d = layer3a_w210_siqs(m, mult_override=m_ovr, scale_boost=boost)
                if 1 < d < m:
                    break
        if d == 1:
            d = layer2b_twisted_edwards_ecm(m, 100_000, 4_000_000, 40, seed_offset=seed_off + 100)

        if 1 < d < m:
            if verbose:
                print(f"  [لایه 3A - W210-SIQS] شکاف یافت شد ({d.bit_length()} بیت)")
            worklist.append((d, mult))
            worklist.append((m // d, mult))
            continue

        raise RuntimeError(f"موتور در بودجه فعلی نتوانست عدد مرکب {digits}-رقمی را بشکافد.")

    result = dict(sorted(prime_factors.items()))

    # --- راستی‌آزمایی قطعی نهایی (T(530)) ---
    prod = 1
    for p, e in result.items():
        prod *= p ** e
    assert prod == n, "خطای راستی‌آزمایی داخلی: حاصل‌ضرب عوامل برابر N نیست!"
    return result


# =============================================================================
# 9. پارس ایمن ورودی (پشتیبانی از 10^25+1، ضرب a*b و جداکننده ارقام) و رابط تعاملی
# =============================================================================

def parse_safe_int_expr(raw: str) -> int:
    """
    پارس ایمن عدد صحیح یا عبارت ساده (بدون eval):
    پشتیبانی از ارقام با _ یا ,، توان (^) و عملگرهای +، -، *.
    """
    s = raw.replace(" ", "").replace("_", "").replace(",", "")
    if not s:
        raise ValueError("ورودی خالی است.")

    tokens: list[str] = []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch.isdigit():
            j = i
            while j < len(s) and s[j].isdigit():
                j += 1
            tokens.append(s[i:j])
            i = j
        elif ch in "+-*^()":
            tokens.append(ch)
            i += 1
        else:
            raise ValueError(f"کاراکتر نامعتبر در ورودی: '{ch}'")

    pos = 0

    def parse_expr() -> int:
        nonlocal pos
        val = parse_term()
        while pos < len(tokens) and tokens[pos] in ("+", "-"):
            op = tokens[pos]
            pos += 1
            rhs = parse_term()
            val = val + rhs if op == "+" else val - rhs
        return val

    def parse_term() -> int:
        nonlocal pos
        val = parse_power()
        while pos < len(tokens) and tokens[pos] == "*":
            pos += 1
            val *= parse_power()
        return val

    def parse_power() -> int:
        nonlocal pos
        val = parse_atom()
        if pos < len(tokens) and tokens[pos] == "^":
            pos += 1
            exp = parse_power()
            if exp < 0:
                raise ValueError("توان منفی برای عدد صحیح مجاز نیست.")
            val = val ** exp
        return val

    def parse_atom() -> int:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("عبارت ناقص است.")
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            val = parse_expr()
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError("پرانتز بسته نشده است.")
            pos += 1
            return val
        if tok.isdigit():
            pos += 1
            return int(tok)
        raise ValueError(f"توکن غیرمنتظره: '{tok}'")

    res = parse_expr()
    if pos != len(tokens):
        raise ValueError("ساختار عبارت نامعتبر است.")
    return res


def format_factorization(factors: dict[int, int]) -> str:
    parts = [f"{p}^{e}" if e > 1 else str(p) for p, e in factors.items()]
    return " × ".join(parts)


def main() -> None:
    print("=" * 68)
    print("  موتور جامع تجزیه اعداد صحیح H_Factor_Ultra(N)  (پایتون خالص)")
    print("  قالب‌های مجاز ورودی: عدد مستقیم، 10^25+1، یا ضرب مانند 1000000007*1000000009")
    print("  برای خروج، کلید Enter (ورودی خالی) یا کلمه exit را وارد کنید.")
    print("=" * 68)

    while True:
        try:
            raw = input("\nعدد موردنظر (N) را برای تجزیه وارد کنید: ").strip()
        except (EOFError, KeyboardInterrupt):
            print("\nخروج از برنامه.")
            break

        if not raw or raw.lower() in ("exit", "quit", "q"):
            print("خروج از برنامه.")
            break

        try:
            n = parse_safe_int_expr(raw)
        except ValueError as err:
            print(f"خطای ورودی: {err}")
            continue

        if n < 2:
            print(f"عدد {n} تجزیه اول استاندارد ندارد (عدد باید بزرگ‌تر یا مساوی 2 باشد).")
            continue

        print(f"\nدر حال تجزیه N = {n}  ({len(str(n))} رقم | {n.bit_length()} بیت)...")
        t0 = time.perf_counter()
        factors = H_Factor_Ultra(n, verbose=True)
        dt_ms = (time.perf_counter() - t0) * 1000.0

        print("-" * 68)
        if len(factors) == 1 and next(iter(factors.values())) == 1:
            print(f"نتیجه: {n} خود یک عدد اول است.")
        else:
            print(f"تجزیه کامل: {n} = {format_factorization(factors)}")
            flat_list = [p for p, e in factors.items() for _ in range(e)]
            print(f"فهرست عوامل اول: {flat_list}")
        print(f"زمان اجرا: {dt_ms:.3f} ms  |  راستی‌آزمایی حاصل‌ضرب: OK")
        print("-" * 68)


if __name__ == "__main__":
    main()