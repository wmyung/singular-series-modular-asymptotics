#!/usr/bin/env python3
"""
Standalone mixed-precision double-double (106-bit, d <= 200) + two-limb split-FFT
computation for Section 11 (Table 4, tab:wallC_dd_audit) and Theorem 7.11 of:

  "Dirichlet L-Function Asymptotics and Modular Biases for Conditional Singular Series"

Precision scope (explicitly mixed-precision, not pure 106-bit throughout):
  - Exterior Euler bases (k=2, 3): 50-digit Decimal for primes p <= 5,000 combined
    with float64 5-term asymptotic tail for 5,000 < p <= cutoff and PNT remainder.
  - Dominant conductors (d <= 200, k >= 400): double-double (106-bit) arrays and
    two-limb rounded-integer split-FFT plus float64 residual convolution.
  - Higher conductors (d > 200), small-batch tail, and final exponential sums: float64.
  - Cross-checked independently against a direct O(m^2) 50-digit Decimal evaluator across
    all three convolution branches: direct (span=100, k < 400), two-limb split-FFT
    (span=500, d=1, k >= 400), and float64-FFT (span=500, dd_d_limit=0, k >= 400).

Requires only standard library + numpy + scipy (no external local paths).

Usage:
  python3 verify_wallC_106bit_audit.py         # Fast mode (~4-6s): independent Decimal checks
                                               #   (all 3 branches), alias-line split, float64 vs
                                               #   mixed-precision kernel comparison, and Table 4
                                               #   rows H = 2^12..2^14 (using fast-mode span/cutoff).
  python3 verify_wallC_106bit_audit.py --full  # Full Table 4 reproduction up to H = 2^20
                                               #   (span = 33,554,432 = 32 * 2^20, cutoff = 34,000,000),
                                               #   plus 21-point fine-grid model comparison & gamma_1 R^2.
"""

import argparse
import math
import time
from decimal import Decimal, getcontext

import numpy as np
from scipy.fft import irfft, next_fast_len, rfft

getcontext().prec = 50
Z2_DEC = Decimal("1.6449340668482264364724151666460251892189499012068")
Z3_DEC = Decimal("1.2020569031595942853997381615114499907649862923405")

# Published Table 4 (tab:wallC_dd_audit) reference rows:
# H: (L, B(H), S_B(H), L_mid*Phi(H), L_mid^2*Phi(H), S_m6(H))
TABLE4_REF = {
    1 << 12: (8.3178, -1.359990, -0.225296, +0.01522, +0.1161, -0.642612),
    1 << 13: (9.0109, -1.514311, -0.222639, +0.03188, +0.2652, -0.647820),
    1 << 14: (9.7041, -1.666975, -0.220246, +0.03111, +0.2803, -0.644963),
    1 << 15: (10.3972, -1.817898, -0.217737, +0.03513, +0.3409, -0.638126),
    1 << 16: (11.0904, -1.967251, -0.215471, +0.03399, +0.3534, -0.635907),
    1 << 17: (11.7835, -2.115026, -0.213194, +0.03642, +0.4039, -0.628467),
    1 << 18: (12.4766, -2.261507, -0.211327, +0.03175, +0.3741, -0.628658),
    1 << 19: (13.1698, -2.407030, -0.209947, +0.02484, +0.3100, -0.628190),
    1 << 20: (13.8629, -2.551622, -0.208602, +0.02555, +0.3365, -0.625152),
}


def sieve_primes(limit: int) -> np.ndarray:
    if limit < 2:
        return np.empty(0, dtype=np.int64)
    is_p = np.ones(limit + 1, dtype=bool)
    is_p[:2] = False
    is_p[4::2] = False
    r = int(math.isqrt(limit))
    for p in range(3, r + 1, 2):
        if is_p[p]:
            is_p[p * p :: 2 * p] = False
    return np.flatnonzero(is_p).astype(np.int64)


# ---------------------------------------------------------------------------
# 106-bit Dekker / Knuth double-double primitives (vectorized in float64)
# ---------------------------------------------------------------------------
def two_sum(a, b):
    s = a + b
    v = s - a
    e = (a - (s - v)) + (b - v)
    return s, e


def quick_two_sum(a, b):
    s = a + b
    e = b - (s - a)
    return s, e


def split_f64(a):
    c = 134217729.0 * a  # (2^27 + 1) * a
    a_hi = c - (c - a)
    a_lo = a - a_hi
    return a_hi, a_lo


def two_prod(a, b):
    p = a * b
    a_hi, a_lo = split_f64(a)
    b_hi, b_lo = split_f64(b)
    e = ((a_hi * b_hi - p) + a_hi * b_lo + a_lo * b_hi) + a_lo * b_lo
    return p, e


def dd_add(a_hi, a_lo, b_hi, b_lo):
    s, e = two_sum(a_hi, b_hi)
    e = e + (a_lo + b_lo)
    return quick_two_sum(s, e)


def dd_mul(a_hi, a_lo, b_hi, b_lo):
    p, e = two_prod(a_hi, b_hi)
    e = e + (a_hi * b_lo + a_lo * b_hi)
    return quick_two_sum(p, e)


def dd_div_scalar(num: float, den: float):
    q1 = num / den
    p_hi, p_lo = two_prod(q1, den)
    r_hi, r_lo = two_sum(num, -p_hi)
    r_lo -= p_lo
    q2 = (r_hi + r_lo) / den
    return quick_two_sum(q1, q2)


def dec_to_dd(d: Decimal):
    hi = float(d)
    lo = float(d - Decimal.from_float(hi))
    return hi, lo


def euler_bases_dd(cutoff: int):
    """Mixed-precision Euler bases (k=2,3, p >= 5): 50-digit Decimal (p<=5000) + float64 tail."""
    primes = sieve_primes(cutoff)
    ext = primes[primes >= 5]
    small = ext[ext <= 5000]
    large = ext[ext > 5000]
    res = {}
    for k in (2, 3):
        c2 = k * (k - 1) // 2
        c3 = (k**3 - k) // 3
        lb = -Decimal(c2) * Z2_DEC.ln() - Decimal(c3) * Z3_DEC.ln()
        for p in (2, 3):
            x = Decimal(1) / Decimal(p)
            lb -= Decimal(c2) * (Decimal(1) - x * x).ln() + Decimal(c3) * (Decimal(1) - x**3).ln()
        for p in small:
            x = Decimal(1) / Decimal(int(p))
            lb += (
                (Decimal(1) - k * x).ln()
                - k * (Decimal(1) - x).ln()
                - c2 * (Decimal(1) - x * x).ln()
                - c3 * (Decimal(1) - x**3).ln()
            )
        if large.size > 0:
            x = 1.0 / large.astype(np.float64)
            c4 = -k * k * (k * k - 1) / 4.0
            c5 = -(k**5 - k) / 5.0
            c6 = -(k**6 - k) / 6.0 + c2 / 3.0 + c3 / 2.0
            c7 = -(k**7 - k) / 7.0
            c8 = -(k**8 - k) / 8.0 + c2 / 4.0
            tail = math.fsum(x**4 * (c4 + x * (c5 + x * (c6 + x * (c7 + x * c8)))))
            lb += Decimal.from_float(tail)
        c4_val = -k * k * (k * k - 1) / 4.0
        ct = Decimal(cutoff)
        lb += Decimal.from_float(c4_val) / (Decimal(3) * ct**3 * ct.ln())
        res[k] = dec_to_dd(lb.exp())
    return res[2], res[3], ext


def prime_factors_dd(maximum: int, cutoff: int, bases_override=None):
    if bases_override is None:
        (b2_hi, b2_lo), (b3_hi, b3_lo), ext = euler_bases_dd(cutoff)
    else:
        (b2_hi, b2_lo), (b3_hi, b3_lo), ext = bases_override
    F_hi = np.ones(maximum + 1)
    F_lo = np.zeros(maximum + 1)
    S_hi = np.full(maximum + 1, b2_hi)
    S_lo = np.full(maximum + 1, b2_lo)
    g_hi = np.ones(maximum + 1)
    g_lo = np.zeros(maximum + 1)
    g_hi[::2] = 0.0
    g_hi[::3] = 0.0

    for p_np in ext[ext <= maximum]:
        p = int(p_np)
        A_hi, A_lo = dd_div_scalar(float(p - 2), float(p - 3))
        F_hi[p::p], F_lo[p::p] = dd_mul(F_hi[p::p], F_lo[p::p], A_hi, A_lo)
        Sp_hi, Sp_lo = dd_div_scalar(float(p - 1), float(p - 2))
        S_hi[p::p], S_lo[p::p] = dd_mul(S_hi[p::p], S_lo[p::p], Sp_hi, Sp_lo)
        if p < 20000:
            gp_hi, gp_lo = dec_to_dd(Decimal(-p * p + 3 * p - 1) / Decimal((p - 2) ** 3))
        else:
            gp_hi = float(-p * p + 3 * p - 1) / float((p - 2) ** 3)
            gp_lo = 0.0
        g_hi[p::p], g_lo[p::p] = dd_mul(g_hi[p::p], g_lo[p::p], gp_hi, gp_lo)
        if p * p <= maximum:
            g_hi[p * p :: p * p] = 0.0
            g_lo[p * p :: p * p] = 0.0

    return (F_hi, F_lo), (S_hi, S_lo), (g_hi, g_lo), (b3_hi, b3_lo)


def split_dd_conv_batch(f_hi, f_lo, active_numer: int, k: int, d: int, max_int_err_box):
    """Two-limb rounded-integer split-FFT + float64 residual convolution accumulated in double-double."""
    b = round(float(np.mean(f_hi[1:])) * 4096.0) / 4096.0
    c_hi, c_lo = dd_add(f_hi, f_lo, -b, 0.0)
    c_hi[0] = 0.0
    c_lo[0] = 0.0

    S1 = 4096.0
    S2 = 16777216.0
    A = np.rint(c_hi * S1)
    A[0] = 0.0
    r1_hi, r1_lo = dd_add(c_hi, c_lo, -A / S1, 0.0)
    B = np.rint(r1_hi * S2)
    B[0] = 0.0
    r_hi, r_lo = dd_add(r1_hi, r1_lo, -B / S2, 0.0)
    r = r_hi + r_lo

    def make3(arr):
        h = np.zeros((3, k + 1))
        h[0] = arr
        h[1, ::3] = arr[::3]
        h[2, active_numer::3] = arr[active_numer::3]
        return h

    nfft = next_fast_len(2 * k + 1, real=True)
    workers = -1 if k >= 50000 else 1

    def irfft_rounded_int(spec):
        val = irfft(spec, nfft, axis=1, workers=workers)[:, : k + 1]
        rnd = np.rint(val)
        err = float(np.max(np.abs(val - rnd)))
        if err > max_int_err_box[0]:
            max_int_err_box[0] = err
        if err >= 0.25:
            raise RuntimeError(f"Rounded-integer FFT guard exceeded at d={d}, k={k}: {err}")
        return rnd

    TA = rfft(make3(A), nfft, axis=1, workers=workers)
    AA = irfft_rounded_int(TA * TA[0])
    TB = rfft(make3(B), nfft, axis=1, workers=workers)
    AB = irfft_rounded_int(TA * TB[0] + TB * TA[0])
    BB = irfft_rounded_int(TB * TB[0])
    TC_approx = TA / S1 + TB / S2
    del TA, TB
    TR = rfft(make3(r), nfft, axis=1, workers=workers)
    RR = irfft(TC_approx * TR[0] + TR * TC_approx[0] + TR * TR[0], nfft, axis=1, workers=workers)[:, : k + 1]
    del TC_approx, TR

    out_hi, out_lo = dd_add(AA * (1.0 / (S1 * S1)), np.zeros_like(AA), AB * (1.0 / (S1 * S2)), np.zeros_like(AB))
    del AA, AB
    out_hi, out_lo = dd_add(out_hi, out_lo, BB * (1.0 / (S2 * S2)), np.zeros_like(BB))
    del BB
    out_hi, out_lo = dd_add(out_hi, out_lo, RR, np.zeros_like(RR))
    del RR

    m = np.arange(k + 1, dtype=np.float64)
    b2 = b * b

    def dd_cumsum_from_split(A_arr, B_arr, r_arr):
        csA = np.cumsum(A_arr.astype(np.int64))
        csB = np.cumsum(B_arr.astype(np.int64))
        csR = np.cumsum(r_arr)
        s_hi, s_lo = dd_add(
            csA.astype(np.float64) / S1, np.zeros_like(r_arr),
            csB.astype(np.float64) / S2, np.zeros_like(r_arr),
        )
        return dd_add(s_hi, s_lo, csR, np.zeros_like(r_arr))

    pref_hi, pref_lo = dd_cumsum_from_split(A, B, r)
    cnt0 = np.maximum(m - 1.0, 0.0)
    t_hi, t_lo = two_prod(b2, cnt0)
    out_hi[0], out_lo[0] = dd_add(out_hi[0], out_lo[0], t_hi, t_lo)
    p2_hi, p2_lo = dd_mul(pref_hi[:-1], pref_lo[:-1], 2.0 * b, 0.0)
    out_hi[0, 1:], out_lo[0, 1:] = dd_add(out_hi[0, 1:], out_lo[0, 1:], p2_hi, p2_lo)

    by_res_hi = np.zeros((3, k + 1))
    by_res_lo = np.zeros((3, k + 1))
    top = np.arange(k, dtype=np.int64)
    for r_idx in range(3):
        idx = (top - r_idx) // 3
        mask = idx >= 0
        sub_hi, sub_lo = dd_cumsum_from_split(A[r_idx::3], B[r_idx::3], r[r_idx::3])
        by_res_hi[r_idx, 1:][mask] = sub_hi[idx[mask]]
        by_res_lo[r_idx, 1:][mask] = sub_lo[idx[mask]]

    m_int = np.arange(k + 1, dtype=np.int64)
    for out_idx, r_idx in ((1, 0), (2, active_numer)):
        first = 3 if r_idx == 0 else r_idx
        count = np.maximum((m_int - 1 - first) // 3 + 1, 0).astype(np.float64)
        counterpart = (m_int - r_idx) % 3
        t_hi, t_lo = two_prod(b2, count)
        out_hi[out_idx], out_lo[out_idx] = dd_add(out_hi[out_idx], out_lo[out_idx], t_hi, t_lo)
        sum_hi, sum_lo = dd_add(
            by_res_hi[r_idx], by_res_lo[r_idx],
            by_res_hi[counterpart, m_int], by_res_lo[counterpart, m_int],
        )
        sb_hi, sb_lo = dd_mul(sum_hi, sum_lo, b, 0.0)
        out_hi[out_idx], out_lo[out_idx] = dd_add(out_hi[out_idx], out_lo[out_idx], sb_hi, sb_lo)

    return out_hi, out_lo


def kernel_dd(maximum: int, cutoff: int, dd_d_limit: int = 200, small_batch: int = 30, verbose: bool = True, bases_override=None):
    t0 = time.time()
    (F_hi, F_lo), (S_hi, S_lo), (g_hi, g_lo), (b3_hi, b3_lo) = prime_factors_dd(maximum, cutoff, bases_override=bases_override)
    t1 = time.time()
    raw_hi = np.zeros((3, maximum + 1))
    raw_lo = np.zeros((3, maximum + 1))
    large_limit = maximum // small_batch
    ds_main = np.flatnonzero(g_hi[: large_limit + 1])
    max_int_err = [0.0]

    for d_np in ds_main:
        d = int(d_np)
        k = maximum // d
        f_hi = F_hi[: k * d + 1 : d].copy()
        f_lo = F_lo[: k * d + 1 : d].copy()
        f_hi[0] = 0.0
        f_lo[0] = 0.0
        active_numer = 1 if d % 3 == 1 else 2

        if k >= 400 and d <= dd_d_limit:
            o_hi, o_lo = split_dd_conv_batch(f_hi, f_lo, active_numer, k, d, max_int_err)
        elif k < 400:
            h = np.zeros((3, len(f_hi)))
            h[0] = f_hi
            h[1, ::3] = f_hi[::3]
            h[2, active_numer::3] = f_hi[active_numer::3]
            o_hi = np.array([np.convolve(f_hi, v)[: k + 1] for v in h])
            o_lo = np.zeros_like(o_hi)
        else:
            b = round(float(np.mean(f_hi[1:])) * 4096.0) / 4096.0
            fc = f_hi - b
            fc[0] = 0.0
            h = np.zeros((3, len(fc)))
            h[0] = fc
            h[1, ::3] = fc[::3]
            h[2, active_numer::3] = fc[active_numer::3]
            nfft = next_fast_len(2 * k + 1, real=True)
            T = rfft(h, nfft, axis=1)
            o_hi = irfft(T * T[0], nfft, axis=1)[:, : k + 1]
            o_lo = np.zeros_like(o_hi)
            m = np.arange(k + 1, dtype=np.float64)
            b2 = b * b
            o_hi[0] += b2 * np.maximum(m - 1.0, 0.0)
            pref = np.cumsum(fc)
            o_hi[0, 1:] += 2.0 * b * pref[:-1]
            by_res = np.zeros((3, k + 1))
            m_int = np.arange(k + 1, dtype=np.int64)
            top = m_int[1:] - 1
            for r_idx in range(3):
                idx = (top - r_idx) // 3
                mask = idx >= 0
                sub = np.cumsum(fc[r_idx::3])
                by_res[r_idx, 1:][mask] = sub[idx[mask]]
            for out_idx, r_idx in ((1, 0), (2, active_numer)):
                first = 3 if r_idx == 0 else r_idx
                count = np.maximum((m_int - 1 - first) // 3 + 1, 0).astype(np.float64)
                counterpart = (m_int - r_idx) % 3
                o_hi[out_idx] += b2 * count + b * (by_res[r_idx] + by_res[counterpart, m_int])

        gd_hi, gd_lo = g_hi[d], g_lo[d]
        for idx in range(3):
            p_hi, p_lo = dd_mul(o_hi[idx], o_lo[idx], gd_hi, gd_lo)
            raw_hi[idx, : d * k + 1 : d], raw_lo[idx, : d * k + 1 : d] = dd_add(
                raw_hi[idx, : d * k + 1 : d], raw_lo[idx, : d * k + 1 : d], p_hi, p_lo
            )

    indices = np.flatnonzero(g_hi[large_limit + 1 : maximum // 2 + 1]) + large_limit + 1
    for m_small in range(2, small_batch + 1):
        ds = indices[: np.searchsorted(indices, maximum // m_small, side="right")]
        if ds.size == 0:
            break
        for a in range(1, m_small):
            w = g_hi[ds] * F_hi[ds * a] * F_hi[ds * (m_small - a)]
            pos = ds * m_small
            raw_hi[0, pos], raw_lo[0, pos] = dd_add(raw_hi[0, pos], raw_lo[0, pos], w, np.zeros_like(w))
            if a % 3 == 0:
                raw_hi[1, pos], raw_lo[1, pos] = dd_add(raw_hi[1, pos], raw_lo[1, pos], w, np.zeros_like(w))
            else:
                keep = (ds * a) % 3 == 1
                posk = ds[keep] * m_small
                wk = w[keep]
                raw_hi[2, posk], raw_lo[2, posk] = dd_add(raw_hi[2, posk], raw_lo[2, posk], wk, np.zeros_like(wk))

    m = np.arange(maximum + 1, dtype=np.float64)
    m_int = np.arange(maximum + 1, dtype=np.int64)
    K_hi, K_lo = dd_mul(F_hi, F_lo, 1.125 * b3_hi, 1.125 * b3_lo)

    m0 = (m_int % 3 == 0).astype(np.float64)
    m_not2 = (m_int % 3 != 2).astype(np.float64)
    c_raw1 = 2.0 - m0

    t0_hi, t0_lo = dd_mul(raw_hi[0], raw_lo[0], m0, 0.0)
    t1_hi, t1_lo = dd_mul(raw_hi[1], raw_lo[1], c_raw1, 0.0)
    s_hi, s_lo = dd_add(t0_hi, t0_lo, t1_hi, t1_lo)
    u_hi, u_lo = dd_mul(K_hi, K_lo, s_hi, s_lo)

    s1_hi, s1_lo = dd_add(raw_hi[1], raw_lo[1], raw_hi[2], raw_lo[2])
    s1_hi, s1_lo = dd_mul(s1_hi, s1_lo, 2.0 * m_not2, 0.0)
    u1_hi, u1_lo = dd_mul(K_hi, K_lo, s1_hi, s1_lo)

    f_sp = 0.75 * (1.0 + m0)
    f_sp1 = 1.5 * m_not2
    sp_hi, sp_lo = dd_mul(S_hi, S_lo, f_sp, 0.0)
    sp1_hi, sp1_lo = dd_mul(S_hi, S_lo, f_sp1, 0.0)

    mm1 = m - 1.0
    msp_hi, msp_lo = dd_mul(sp_hi, sp_lo, mm1, 0.0)
    msp1_hi, msp1_lo = dd_mul(sp1_hi, sp1_lo, mm1, 0.0)

    d_hi, d_lo = dd_add(u_hi, u_lo, -msp_hi, -msp_lo)
    d1_hi, d1_lo = dd_add(u1_hi, u1_lo, -msp1_hi, -msp1_lo)

    base_hi, base_lo = dd_add(sp_hi, sp_lo, -1.0, 0.0)
    tw_hi, tw_lo = dd_add(sp1_hi, sp1_lo, -1.0, 0.0)
    base_hi[0] = base_lo[0] = tw_hi[0] = tw_lo[0] = 0.0

    def fast_dd_cumsum(x_hi, x_lo):
        sc = 32768.0
        xi = np.rint(x_hi * sc)
        xr_hi, xr_lo = dd_add(x_hi, x_lo, -xi / sc, 0.0)
        cs_i = np.cumsum(xi.astype(np.int64)).astype(np.float64) / sc
        cs_r = np.cumsum(xr_hi + xr_lo)
        return dd_add(cs_i, np.zeros_like(cs_i), cs_r, np.zeros_like(cs_r))

    bp_hi, bp_lo = fast_dd_cumsum(base_hi[:-1], base_lo[:-1])
    bp1_hi, bp1_lo = fast_dd_cumsum(tw_hi[:-1], tw_lo[:-1])
    bp_hi = np.concatenate(([0.0], bp_hi))
    bp_lo = np.concatenate(([0.0], bp_lo))
    bp1_hi = np.concatenate(([0.0], bp1_hi))
    bp1_lo = np.concatenate(([0.0], bp1_lo))

    ker_hi, ker_lo = dd_add(d_hi, d_lo, -2.0 * bp_hi, -2.0 * bp_lo)
    bsum_hi, bsum_lo = dd_add(bp1_hi, bp1_lo, bp_hi, bp_lo)
    ker1_hi, ker1_lo = dd_add(d1_hi, d1_lo, -bsum_hi, -bsum_lo)
    ker_hi[0] = ker_lo[0] = ker1_hi[0] = ker1_lo[0] = 0.0
    if verbose:
        print(
            f"  [mixed-precision dd(d<={dd_d_limit})+f64] span={maximum:,}, cutoff={cutoff:,}: "
            f"sieve={t1-t0:.2f}s, total={time.time()-t0:.2f}s, max_rounded_fft_err={max_int_err[0]:.3e}",
            flush=True,
        )
    return ker_hi + ker_lo, ker1_hi + ker1_lo


def independent_decimal_bases(p_limit: int):
    """Independent 50-digit Decimal Euler bases via direct prime product up to p_limit (no zeta/series shortcuts)."""
    primes = sieve_primes(p_limit)
    ext = primes[primes >= 5]
    b2 = Decimal(1)
    b3 = Decimal(1)
    for p_np in ext:
        p = Decimal(int(p_np))
        pm1 = p - Decimal(1)
        b2 *= (p * (p - Decimal(2))) / (pm1 * pm1)
        b3 *= (p * p * (p - Decimal(3))) / (pm1 * pm1 * pm1)
    ct = Decimal(p_limit)
    ln_ct = ct.ln()
    b2 *= (-Decimal(1) / (ct * ln_ct)).exp()
    b3 *= (-Decimal(3) / (ct * ln_ct)).exp()
    return b2, b3, ext


def check_brute_force_decimal():
    """Verify Euler bases and all three convolution branches of kernel_dd independently
    against 50-digit Decimal evaluation:
      (a) independent direct prime product (p <= 50,000) & c4..c8 series verification;
      (b) direct-convolution branch (span=100, all d have k < 400; m = 2..39);
      (c) two-limb split-FFT dd branch (span=500, dd_d_limit=200, d=1 has k=500 >= 400);
      (d) float64-FFT branch (span=500, dd_d_limit=0, d=1 has k=500 >= 400)."""
    cutoff = 50000
    (b2_hi, b2_lo), (b3_hi, b3_lo), ext = euler_bases_dd(cutoff)
    b2_dd_dec = Decimal.from_float(b2_hi) + Decimal.from_float(b2_lo)
    b3_dd_dec = Decimal.from_float(b3_hi) + Decimal.from_float(b3_lo)

    # 1a. Independent direct prime-product check over p <= 50,000 (no zeta/log series shortcuts;
    #     discrepancy ~1.5e-7 / 4.5e-7 reflects the finite product cutoff) + exact c4..c8 check at p = 5003.
    #     Note: Step 1b-d below shares euler_bases_dd inside the O(m^2) Decimal evaluator so that it
    #     isolates convolution-branch accuracy (direct vs two-limb split-FFT vs float64-FFT).
    b2_ind, b3_ind, _ = independent_decimal_bases(cutoff)
    rel_b2 = abs(float((b2_ind - b2_dd_dec) / b2_dd_dec))
    rel_b3 = abs(float((b3_ind - b3_dd_dec) / b3_dd_dec))
    assert rel_b2 < 5e-7 and rel_b3 < 2e-6, f"Independent direct-product Euler base mismatch: {rel_b2}, {rel_b3}"
    p_test = Decimal(5003)
    xt = Decimal(1) / p_test
    for k in (2, 3):
        c2 = k * (k - 1) // 2
        c3 = (k**3 - k) // 3
        exact_term = (
            (Decimal(1) - k * xt).ln()
            - k * (Decimal(1) - xt).ln()
            - c2 * (Decimal(1) - xt * xt).ln()
            - c3 * (Decimal(1) - xt**3).ln()
        )
        c4 = Decimal(-k * k * (k * k - 1)) / Decimal(4)
        c5 = Decimal(-(k**5 - k)) / Decimal(5)
        c6 = Decimal(-(k**6 - k)) / Decimal(6) + Decimal(c2) / Decimal(3) + Decimal(c3) / Decimal(2)
        c7 = Decimal(-(k**7 - k)) / Decimal(7)
        c8 = Decimal(-(k**8 - k)) / Decimal(8) + Decimal(c2) / Decimal(4)
        approx_term = xt**4 * (c4 + xt * (c5 + xt * (c6 + xt * (c7 + xt * c8))))
        assert abs(exact_term - approx_term) < Decimal("1e-28"), f"c4..c8 series mismatch at k={k}"

    # 1b-d. Direct O(m^2) 50-digit Decimal check across all three convolution branches of kernel_dd
    ker_direct, _ = kernel_dd(100, cutoff, dd_d_limit=200, verbose=False)
    ker_split_fft, _ = kernel_dd(500, cutoff, dd_d_limit=200, verbose=False)
    ker_f64_fft, _ = kernel_dd(500, cutoff, dd_d_limit=0, verbose=False)
    ext_500 = [int(p) for p in ext if p <= 500]

    def S_ext(n):
        v = b2_dd_dec
        for p in ext_500:
            if p > n:
                break
            if n % p == 0:
                v *= Decimal(p - 1) / Decimal(p - 2)
        return v

    def T_ext(a, b):
        m_val = a + b
        v = b3_dd_dec
        for p in ext_500:
            if p > m_val:
                break
            da = (a % p == 0)
            db = (b % p == 0)
            dm = (m_val % p == 0)
            if da and db:
                v *= Decimal(p - 1) / Decimal(p - 3)
            elif da or db or dm:
                v *= Decimal(p - 2) / Decimal(p - 3)
        return v

    def direct_decimal_ker(m_val):
        P_m = (Decimal(3) / Decimal(2) if m_val % 3 == 0 else Decimal(3) / Decimal(4)) * S_ext(m_val)
        s_T = Decimal(0)
        s_P = Decimal(0)
        for a in range(1, m_val):
            b = m_val - a
            if a % 3 == 0 and b % 3 == 0:
                t3 = Decimal(9) / Decimal(4)
            elif a % 3 == 0 or b % 3 == 0 or m_val % 3 == 0:
                t3 = Decimal(9) / Decimal(8)
            else:
                t3 = Decimal(0)
            s_T += t3 * T_ext(a, b)
            P_a = (Decimal(3) / Decimal(2) if a % 3 == 0 else Decimal(3) / Decimal(4)) * S_ext(a)
            s_P += 2 * (P_a - 1)
        return float(s_T - (m_val - 1) * P_m - s_P)

    max_err_direct = max(abs(direct_decimal_ker(m_val) - ker_direct[m_val]) for m_val in range(2, 40))
    fft_indices = (400, 425, 450, 499)
    ref_fft = {m_val: direct_decimal_ker(m_val) for m_val in fft_indices}
    max_err_split_fft = max(abs(ref_fft[m_val] - ker_split_fft[m_val]) for m_val in fft_indices)
    max_err_f64_fft = max(abs(ref_fft[m_val] - ker_f64_fft[m_val]) for m_val in fft_indices)
    assert max_err_direct < 1e-13, f"Decimal direct-branch mismatch: {max_err_direct}"
    assert max_err_split_fft < 1e-12, f"Decimal two-limb split-FFT branch mismatch: {max_err_split_fft}"
    assert max_err_f64_fft < 1e-11, f"Decimal float64-FFT branch mismatch: {max_err_f64_fft}"
    print(
        f"[1] 50-digit Decimal check across all 3 kernel branches: "
        f"direct(span=100, m=2..39)={max_err_direct:.2e}, "
        f"split-FFT(span=500, d=1)={max_err_split_fft:.2e}, "
        f"float64-FFT(span=500, dd_d_limit=0)={max_err_f64_fft:.2e}, "
        f"indep_base_rel=({rel_b2:.2e}, {rel_b3:.2e}): PASS"
    )


def check_alias_line_exact_split():
    """Verify exact A=B diagonal lattice smooth vs integer-part + opposite-ray decomposition."""
    def W_fn(z, x):
        v = z * np.exp(2j * np.pi * x)
        return v / (1.0 - v)

    def complete_lattice_AA(H, N, k, h, is_untwisted=False):
        g = math.gcd(k, h)
        kp, hp = k // g, h // g
        Lam = kp * hp * g
        j_max = max(1, int(math.ceil(45.0 * H / (g * N))))
        j_arr = np.arange(1, j_max + 1, dtype=np.int64)
        tp = j_arr * N
        t = tp * g
        if not is_untwisted:
            mod3 = t % 3
            phase = np.where(mod3 == 0, 0.0, np.where(mod3 == 1, math.sqrt(3.0) / 2.0, -math.sqrt(3.0) / 2.0))
            pref = 0.5 * N * phase
        else:
            pref = np.full(len(j_arr), float(N))
        exp_t = np.exp(-t / float(H))
        smooth_val = float(np.sum(pref * exp_t * (t / float(Lam))))
        inv_kp = pow(kp, -1, hp) if hp > 1 else 0
        m0 = (tp * inv_kp) % hp
        m0 = np.where(m0 == 0, hp, m0)
        num = tp - kp * m0 - hp
        M_same = np.where(tp - kp * m0 >= hp, num // (kp * hp) + 1, 0).astype(np.float64)
        int_err = float(np.sum(pref * exp_t * (M_same - t / float(Lam))))
        if is_untwisted:
            return smooth_val, int_err, 0.0
        inv_hp = pow(hp, -1, kp) if kp > 1 else 0
        n0 = ((-tp) * inv_hp) % kp
        n0 = np.where(n0 == 0, kp, n0)
        m1 = ((-tp) * inv_kp) % hp
        m1 = np.where(m1 == 0, hp, m1)
        denom = -math.expm1(-2.0 * Lam / float(H))
        ray_diff = exp_t * (np.exp(-2.0 * h * n0 / float(H)) - np.exp(-2.0 * k * m1 / float(H))) / denom
        return smooth_val, int_err, float(np.sum(pref * ray_diff))

    max_m6 = 0.0
    max_u = 0.0
    H = 64
    for N in (5, 7, 11, 13, 35):
        for k in (1, 2, 3, 4):
            for h in (1, 2, 3, 6):
                if math.gcd(N, k * h) != 1:
                    continue
                v = np.arange(N) / float(N)
                zk = math.exp(-k / float(H))
                zh = math.exp(-h / float(H))
                dir_m6 = float(np.sum(W_fn(zk, k * (1.0 / 3.0 + v)).imag * W_fn(zh, h * (1.0 / 3.0 + v)).real))
                sm, ie, oe = complete_lattice_AA(H, N, k, h, is_untwisted=False)
                max_m6 = max(max_m6, abs(dir_m6 - (sm + ie + oe)))
                dir_u = float(np.sum((W_fn(zk, k * v) * W_fn(zh, h * v)).real))
                sm_u, ie_u, _ = complete_lattice_AA(H, N, k, h, is_untwisted=True)
                max_u = max(max_u, abs(dir_u - (sm_u + ie_u)))
    assert max_m6 < 1e-11 and max_u < 1e-10
    print(f"[2] Exact A=B diagonal alias-line split (N in 5..35): max_err_m6={max_m6:.2e}, max_err_u={max_u:.2e}: PASS")


def check_float64_vs_mixed_precision():
    """Live comparison of float64 Euler bases + float64 FFT (dd_d_limit=0, retaining double-double
    factor accumulation) vs mixed-precision double-double (d <= 200) on H = 2^10..2^12."""
    cutoff = 1_000_000
    (b2_hi, b2_lo), (b3_hi, b3_lo), ext = euler_bases_dd(cutoff)
    b2_ref = Decimal.from_float(b2_hi) + Decimal.from_float(b2_lo)
    b3_ref = Decimal.from_float(b3_hi) + Decimal.from_float(b3_lo)

    # Evaluate the IDENTICAL c4..c8 + PNT formula purely in IEEE-754 float64
    b_f64 = {}
    z2, z3 = math.pi**2 / 6.0, 1.2020569031595942854
    for k in (2, 3):
        c2 = k * (k - 1) // 2
        c3 = (k**3 - k) // 3
        lb = -c2 * math.log(z2) - c3 * math.log(z3)
        for p in (2, 3):
            x = 1.0 / p
            lb -= c2 * math.log1p(-x * x) + c3 * math.log1p(-x**3)
        x = 1.0 / ext.astype(np.float64)
        s_mask = ext <= 5000
        xs = x[s_mask]
        lb += float(np.sum(np.log1p(-k * xs) - k * np.log1p(-xs) - c2 * np.log1p(-xs * xs) - c3 * np.log1p(-xs**3)))
        xl = x[~s_mask]
        c4 = -k * k * (k * k - 1) / 4.0
        c5 = -(k**5 - k) / 5.0
        c6 = -(k**6 - k) / 6.0 + c2 / 3.0 + c3 / 2.0
        c7 = -(k**7 - k) / 7.0
        c8 = -(k**8 - k) / 8.0 + c2 / 4.0
        lb += math.fsum(xl**4 * (c4 + xl * (c5 + xl * (c6 + xl * (c7 + xl * c8)))))
        lb += c4 / (3.0 * (float(cutoff) ** 3) * math.log(float(cutoff)))
        b_f64[k] = math.exp(lb)

    e2 = float((Decimal.from_float(b_f64[2]) - b2_ref) / b2_ref)
    e3 = float((Decimal.from_float(b_f64[3]) - b3_ref) / b3_ref)
    delta_f64 = e3 - e2

    # Run kernel_dd with float64 Euler bases + float64 FFT (dd_d_limit=0, retaining double-double
    # factor accumulation) vs mixed-precision (dd_d_limit=200) at span = 16*2^12
    span_cmp = 16 * (1 << 12)
    ker_mp, _ = kernel_dd(span_cmp, cutoff, dd_d_limit=200, verbose=False)
    ker_f64, _ = kernel_dd(
        span_cmp,
        cutoff,
        dd_d_limit=0,
        verbose=False,
        bases_override=((b_f64[2], 0.0), (b_f64[3], 0.0), ext),
    )
    m = np.arange(span_cmp + 1, dtype=np.float64)
    diffs = []
    for k_pow in (10, 11, 12):
        H = 1 << k_pow
        w = np.exp(-m / H)
        diff_B = 8.0 * float(np.sum(w * (ker_f64 - ker_mp)))
        diffs.append((H, diff_B))
    # Verify B_f64base - B_mp matches the positive H^2-amplified mismatch at H = 2^10..2^12
    assert 1e-9 < diffs[0][1] < diffs[1][1] < diffs[2][1] < 1e-6, f"Unexpected float64-base drift: {diffs}"
    for H_val, dB in diffs:
        pred = 8.0 * (H_val ** 2) * delta_f64
        assert 0.5 * pred <= dB <= 1.5 * pred, f"H^2 scaling mismatch at H={H_val}: dB={dB:.3e} vs 8*H^2*delta={pred:.3e}"
    print(
        f"[3] Live float64-bases+FFT (dd_d_limit=0) vs mixed-precision (d<=200) check (same c4..c8 formula): "
        f"rounding rel_err(b3-b2)={delta_f64:+.3e}; "
        f"B_f64base - B_mp at H=2^10..2^12 = {[round(d, 9) for _, d in diffs]}: PASS"
    )


def evaluate_and_check_table4(max_pow: int, span: int, cutoff: int, run_fine_grid: bool):
    ker, ker1 = kernel_dd(span, cutoff, dd_d_limit=200, verbose=True)
    ker_m6 = ker1 - ker
    m = np.arange(span + 1, dtype=np.float64)

    print(f"\n=== Mixed-Precision Double-Double (d <= 200) + Split-FFT Table 4 Check (H = 2^12 .. 2^{max_pow}, span = {span:,}) ===")
    print(f"{'H':>8} {'L':>8} {'B(H)':>11} {'S_B(H)':>11} {'Lmid*Phi':>10} {'Lmid^2*Phi':>11} {'S_m6(H)':>11} | Status")
    prev_B = prev_S = prev_D = prev_L = None
    for k_pow in range(10, max_pow + 1):
        H = 1 << k_pow
        L = math.log(H)
        w = np.exp(-m / H)
        C_over_H = 8.0 * float(np.sum(w * ker))
        D_m6 = 8.0 * float(np.sum(w * ker_m6))
        B = C_over_H - 0.75 * L * L
        S_B = (B - prev_B) / math.log(2.0) if prev_B is not None else float("nan")
        Phi = (S_B - prev_S) / math.log(2.0) if prev_S is not None and not math.isnan(prev_S) else float("nan")
        LPhi = prev_L * Phi if prev_L is not None and not math.isnan(Phi) else float("nan")
        L2Phi = (prev_L**2) * Phi if prev_L is not None and not math.isnan(Phi) else float("nan")
        S_m6 = (D_m6 - prev_D) / math.log(2.0) if prev_D is not None else float("nan")

        if k_pow >= 12:
            ref = TABLE4_REF[H]
            assert abs(L - ref[0]) < 1e-4, f"L mismatch at H={H}: {L:.4f} vs {ref[0]:.4f}"
            assert abs(B - ref[1]) < 2e-6, f"B mismatch at H={H}: {B:.6f} vs {ref[1]:.6f}"
            assert abs(S_B - ref[2]) < 2e-6, f"S_B mismatch at H={H}: {S_B:.6f} vs {ref[2]:.6f}"
            assert abs(LPhi - ref[3]) < 1.5e-5, f"LPhi mismatch at H={H}: {LPhi:+.5f} vs {ref[3]:+.5f}"
            assert abs(L2Phi - ref[4]) < 1.5e-4, f"L2Phi mismatch at H={H}: {L2Phi:+.4f} vs {ref[4]:+.4f}"
            assert abs(S_m6 - ref[5]) < 2e-6, f"S_m6 mismatch at H={H}: {S_m6:.6f} vs {ref[5]:.6f}"
            print(f"{H:8d} {L:8.4f} {B:11.6f} {S_B:11.6f} {LPhi:+10.5f} {L2Phi:+11.4f} {S_m6:11.6f} | MATCHES TABLE 4")

        prev_S, prev_B, prev_D, prev_L = S_B, B, D_m6, L

    if run_fine_grid:
        # 21-point fine doubling-slope grid on H = 2^14 .. 2^20 (step 2^(1/4))
        Ls = []
        Bs = []
        for j in range(0, 25):
            H_f = (1 << 14) * (2.0 ** (j / 4.0))
            L_f = math.log(H_f)
            w = np.exp(-m / H_f)
            c_val = 8.0 * float(np.sum(w * ker))
            Ls.append(L_f)
            Bs.append(c_val - 0.75 * L_f * L_f)
        Ls = np.array(Ls)
        Bs = np.array(Bs)
        S_doub = (Bs[4:] - Bs[:-4]) / math.log(2.0)
        Lmid = 0.5 * (Ls[4:] + Ls[:-4])
        assert len(S_doub) == 21
        print("\n=== 21-Point Fine Grid Model Comparison (H = 2^14 .. 2^20, step 2^(1/4)) ===")
        rmses = {}
        for label, X in [
            ("c0 + c1/L + c2/L^2", np.column_stack([np.ones_like(Lmid), 1.0 / Lmid, 1.0 / (Lmid**2)])),
            ("c0 + c1/L", np.column_stack([np.ones_like(Lmid), 1.0 / Lmid])),
            ("c0 + c2*log(L)", np.column_stack([np.ones_like(Lmid), np.log(Lmid)])),
        ]:
            coef, *_ = np.linalg.lstsq(X, S_doub, rcond=None)
            rmse = math.sqrt(float(np.mean((S_doub - X @ coef) ** 2)))
            rmses[label] = (rmse, coef)
            print(f"  {label:20s}: RMSE = {rmse:.3e}, c0 = {coef[0]:+.5f}")
        assert abs(rmses["c0 + c1/L + c2/L^2"][0] - 8.19e-5) < 5e-7
        assert abs(rmses["c0 + c1/L + c2/L^2"][1][0] - (-0.194)) < 2e-3
        assert abs(rmses["c0 + c1/L"][0] - 1.214e-4) < 1e-6
        assert abs(rmses["c0 + c1/L"][1][0] - (-0.182)) < 2e-3
        assert abs(rmses["c0 + c2*log(L)"][0] - 2.187e-4) < 1e-6

        # Residual of 21-point quadratic fit tested against first zeta zero gamma_1 = 14.134725
        res_21 = S_doub - (np.column_stack([np.ones_like(Lmid), 1.0 / Lmid, 1.0 / (Lmid**2)]) @ rmses["c0 + c1/L + c2/L^2"][1])
        g1 = 14.134725141734693
        Xz = np.column_stack([np.cos(g1 * Lmid), np.sin(g1 * Lmid)])
        cz, *_ = np.linalg.lstsq(Xz, res_21, rcond=None)
        r2_g1 = 1.0 - float(np.sum((res_21 - Xz @ cz) ** 2) / np.sum(res_21**2))
        print(f"  Zeta-zero gamma_1 = 14.135 residual R^2 = {r2_g1:.4f}")
        assert r2_g1 < 0.01
        print("FULL TABLE 4 (H = 2^12 .. 2^20) + MODEL COMPARISON: PASS")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="Run full span=32*2^20 Table 4 reproduction (takes ~2-3 min)")
    args = ap.parse_args()
    check_brute_force_decimal()
    check_alias_line_exact_split()
    check_float64_vs_mixed_precision()
    if args.full:
        evaluate_and_check_table4(max_pow=20, span=32 * (1 << 20), cutoff=34_000_000, run_fine_grid=True)
    else:
        evaluate_and_check_table4(max_pow=14, span=32 * (1 << 14), cutoff=1_000_000, run_fine_grid=False)
        print("FAST TABLE 4 CHECK (H = 2^12 .. 2^14) COMPLETE: PASS (pass --full for H up to 2^20)")


if __name__ == "__main__":
    main()
