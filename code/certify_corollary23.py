#!/usr/bin/env python3
"""
End-to-end verified interval-arithmetic certification for Corollary 2.5
(formerly Corollary 2.3) of the Sigma_3(h) Dirichlet L-function asymptotic.

Every elementary arithmetic operation (+, -, *, /, sqrt) uses Python's decimal
module with explicit directed rounding (ROUND_FLOOR for lower endpoints,
ROUND_CEILING for upper endpoints) at 60-digit working precision.
Transcendental values (pi via Machin's formula, sin/cos/cot via Taylor series,
exp(delta) - 1 via Taylor series) include mathematically proved remainder
enclosures, so ZERO unproved heuristic guard terms are used.

For real odd characters (chi_3 mod 3 and chi_{-15} mod 15), every Euler tail
factor for q > P >= 6 lies in (0, 1], giving the proved one-sided enclosure
T_P(chi) in [exp(-delta_log(P)), 1]. For complex odd characters (d = 5 and
the non-quadratic odd pair at d = 7), |T_P(chi) - 1| <= exp(delta_log(P)) - 1
gives the proved complex box enclosure T_P(chi) in 1 + [-eps, eps] + i[-eps, eps].
For the quadratic odd character (./7), the q = 3 Euler factor vanishes
identically (exact algebraic zero).
"""

import math
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING

PREC = 60


def _fl(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return fn()


def _ce(fn):
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return fn()


def _neg_exact(d: Decimal) -> Decimal:
    """Exact sign-bit negation with zero rounding (unlike unary `-d`, which rounds to default ctx.prec)."""
    return Decimal(0) if d == 0 else d.copy_negate()


class IV:
    """Closed real interval [lo, hi] with directed-rounding Decimal endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if isinstance(lo, int):
            lo = Decimal(lo)
        if isinstance(hi, int):
            hi = Decimal(hi)
        assert isinstance(lo, Decimal) and isinstance(hi, Decimal)
        assert lo <= hi, f"Invalid interval: [{lo}, {hi}]"
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        if isinstance(o, int):
            o = IV(o)
        return IV(_fl(lambda: self.lo + o.lo), _ce(lambda: self.hi + o.hi))

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, int):
            o = IV(o)
        return IV(_fl(lambda: self.lo - o.hi), _ce(lambda: self.hi - o.lo))

    def __rsub__(self, o):
        return IV(o).__sub__(self)

    def __neg__(self):
        return IV(_neg_exact(self.hi), _neg_exact(self.lo))

    def __mul__(self, o):
        if isinstance(o, int):
            o = IV(o)
        pairs = (
            (self.lo, o.lo),
            (self.lo, o.hi),
            (self.hi, o.lo),
            (self.hi, o.hi),
        )
        lo = min(_fl(lambda a=a, b=b: a * b) for a, b in pairs)
        hi = max(_ce(lambda a=a, b=b: a * b) for a, b in pairs)
        return IV(lo, hi)

    def __rmul__(self, o):
        return self.__mul__(o)

    def inv(self):
        assert self.lo > 0 or self.hi < 0, f"Division by interval containing 0: {self}"
        return IV(_fl(lambda: Decimal(1) / self.hi), _ce(lambda: Decimal(1) / self.lo))

    def __truediv__(self, o):
        if isinstance(o, int):
            o = IV(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return IV(o) * self.inv()

    def contains_zero(self):
        return self.lo <= 0 <= self.hi

    def mid(self):
        return _fl(lambda: (self.lo + self.hi) / Decimal(2))

    def rad_hi(self):
        return _ce(lambda: (self.hi - self.lo) / Decimal(2))

    def __repr__(self):
        return f"IV({self.lo}, {self.hi})"


class CIV:
    """Closed rectangular complex interval re + i*im."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        if not isinstance(re, IV):
            re = IV(re)
        if im is None:
            im = IV(0)
        elif not isinstance(im, IV):
            im = IV(im)
        self.re = re
        self.im = im

    def __add__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return CIV(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, CIV):
            o = CIV(o)
        return CIV(
            self.re * o.re - self.im * o.im,
            self.re * o.im + self.im * o.re,
        )

    def conj(self):
        return CIV(self.re, -self.im)


def iv_sqrt(x: IV) -> IV:
    """
    Self-certified interval square root for x >= 0.
    Note: Python's Decimal.sqrt() always uses ROUND_HALF_EVEN regardless of
    context rounding, so we step outward by 1 ulp as needed and certify both
    endpoints via exact squaring in extended precision.
    """
    assert x.lo >= 0
    with localcontext() as ctx:
        ctx.prec = PREC
        s_lo = x.lo.sqrt()
        s_hi = x.hi.sqrt()
    with localcontext() as ctx:
        ctx.prec = 2 * PREC + 10
        if s_lo > 0:
            ulp_lo = Decimal(1).scaleb(s_lo.adjusted() - PREC + 1)
            while s_lo * s_lo > x.lo:
                s_lo -= ulp_lo
        ulp_hi = Decimal(1).scaleb(s_hi.adjusted() - PREC + 1) if s_hi > 0 else Decimal(1).scaleb(-PREC)
        while s_hi * s_hi < x.hi:
            s_hi += ulp_hi
        assert s_lo >= 0 and s_lo * s_lo <= x.lo, "sqrt lower bound failed exact square check"
        assert s_hi * s_hi >= x.hi, "sqrt upper bound failed exact square check"
    return IV(s_lo, s_hi)


def iv_atan_recip(k: int, terms: int = 46) -> IV:
    """
    Verified enclosure of arctan(1/k) for integer k >= 5.
    Alternating decreasing series: with even N = 2m,
    sum_{n=0}^{2m-1} (-1)^n / ((2n+1) k^{2n+1}) < arctan(1/k)
      < sum_{n=0}^{2m-1} (...) + 1 / ((4m+1) k^{4m+1}).
    """
    assert k >= 5 and terms % 2 == 0
    acc = IV(0)
    k_pow = k
    k2 = k * k
    for n in range(terms):
        term = IV(1) / IV((2 * n + 1) * k_pow)
        acc = (acc + term) if (n % 2 == 0) else (acc - term)
        k_pow *= k2
    rem_hi = (IV(1) / IV((2 * terms + 1) * k_pow)).hi
    return acc + IV(Decimal(0), rem_hi)


def iv_pi() -> IV:
    """Verified Machin enclosure: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    return IV(16) * iv_atan_recip(5, 50) - IV(4) * iv_atan_recip(239, 20)


def iv_sin_cos(x: IV, N: int = 40):
    """
    Verified enclosures of sin(x) and cos(x) for x in [0, 4] via Taylor series
    with proved Lagrange remainder |R| <= |x|^M / M!.
    """
    assert x.lo >= 0 and x.hi <= Decimal(4)
    # sin(x) = sum_{n=0}^{N-1} (-1)^n x^{2n+1}/(2n+1)! + R_sin, |R_sin| <= x.hi^{2N+1}/(2N+1)!
    # cos(x) = sum_{n=0}^{N-1} (-1)^n x^{2n}/(2n)! + R_cos, |R_cos| <= x.hi^{2N}/(2N)!
    x2 = x * x
    s_acc = IV(0)
    c_acc = IV(0)
    xp_even = IV(1)
    xp_odd = x
    fact_even = 1
    fact_odd = 1
    for n in range(N):
        t_c = xp_even / IV(fact_even)
        t_s = xp_odd / IV(fact_odd)
        if n % 2 == 0:
            c_acc = c_acc + t_c
            s_acc = s_acc + t_s
        else:
            c_acc = c_acc - t_c
            s_acc = s_acc - t_s
        xp_even = xp_even * x2
        xp_odd = xp_odd * x2
        fact_even *= (2 * n + 1) * (2 * n + 2)
        fact_odd *= (2 * n + 2) * (2 * n + 3)
    # Lagrange remainder upper bounds using x_hi^M / M!
    # xp_even currently holds x^{2N} >= 0, xp_odd holds x^{2N+1} >= 0.
    rem_c = (xp_even / IV(fact_even)).hi
    rem_s = (xp_odd / IV(fact_odd)).hi
    return (
        s_acc + IV(_neg_exact(rem_s), rem_s),
        c_acc + IV(_neg_exact(rem_c), rem_c),
    )


def iv_cot(x: IV) -> IV:
    s, c = iv_sin_cos(x)
    assert s.lo > 0, f"sin(x) not strictly positive on {x}: {s}"
    return c / s


def iv_expm1_upper(x_hi: Decimal, N: int = 30) -> Decimal:
    """
    Verified upper bound for exp(x) - 1 when 0 <= x <= x_hi <= 1/2.
    Uses sum_{n=1}^{N} x^n / n! + 2 * x^{N+1} / (N+1)! (since 1/(1 - x/(N+2)) < 2).
    """
    assert Decimal(0) <= x_hi <= Decimal("0.5")
    x = IV(x_hi)
    acc = IV(0)
    xp = x
    fact = 1
    for n in range(1, N + 1):
        fact *= n
        acc = acc + xp / IV(fact)
        xp = xp * x
    rem = (IV(2) * xp) / IV(fact * (N + 1))
    return (acc + rem).hi


def iv_exp_neg_lower(x_hi: Decimal) -> Decimal:
    """
    Verified lower bound for exp(-x) when 0 <= x <= x_hi <= 1:
    since exp(-x) >= 1 - x for all x >= 0, and even tighter
    exp(-x) >= 1 - x + x^2/2 - x^3/6 for all x >= 0.
    """
    assert Decimal(0) <= x_hi <= Decimal(1)
    x = IV(x_hi)
    # Lower bound via 1 - x (simple and unconditionally valid, error ~ x^2/2 ~ 8e-10)
    # Tighter alternating bound: 1 - x + x^2/2 - x^3/6 <= exp(-x) for all x >= 0
    val = IV(1) - x + (x * x) / IV(2) - (x * x * x) / IV(6)
    return val.lo


def sieve_primes(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for p in range(2, int(math.isqrt(limit)) + 1):
        if is_p[p]:
            is_p[p * p :: p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i in range(2, limit + 1) if is_p[i]]


def fmt_outward_interval(iv: IV, dp: int) -> str:
    q = Decimal(10) ** (-dp)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        lo = iv.lo.quantize(q)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        hi = iv.hi.quantize(q)
    assert lo <= iv.lo and hi >= iv.hi
    return f"[{lo}, {hi}]"


def fmt_directed_sci(d: Decimal, rounding, sig_figs: int = 13) -> Decimal:
    """Return a Decimal rounded in the specified direction to `sig_figs` significant digits."""
    with localcontext() as ctx:
        ctx.prec = sig_figs
        ctx.rounding = rounding
        res = +d
    if rounding == ROUND_CEILING:
        assert res >= d
    elif rounding == ROUND_FLOOR:
        assert res <= d
    return res


def self_test_interval_negation():
    """Verify exact sign-bit negation does NOT round to default 28-digit context."""
    x = Decimal("1.2345678901234567890123456789012345678901234567890123456789")
    neg_iv = -IV(x, x)
    with localcontext() as ctx:
        ctx.prec = 2 * PREC
        exact_neg = -x
        assert neg_iv.lo == exact_neg and neg_iv.hi == exact_neg
    pi_iv = iv_pi()
    neg_pi = -pi_iv
    assert neg_pi.lo == pi_iv.hi.copy_negate() and neg_pi.hi == pi_iv.lo.copy_negate()


def main():
    self_test_interval_negation()
    P = 50000
    primes = sieve_primes(P)
    PI = iv_pi()
    SQRT3 = iv_sqrt(IV(3))
    SQRT15 = iv_sqrt(IV(15))

    # Elementary tail bound delta_log(P) = (4 / (1 - 4/P^2)) * (1/P^2 + 1/(2P))
    P_iv = IV(P)
    P2_iv = P_iv * P_iv
    delta_log = (IV(4) / (IV(1) - IV(4) / P2_iv)) * (IV(1) / P2_iv + IV(1) / (IV(2) * P_iv))
    eps_tail_hi = iv_expm1_upper(delta_log.hi)
    real_tail_lo = iv_exp_neg_lower(delta_log.hi)
    # Proved enclosures for T_P(chi):
    # - Real characters (chi(q) in {-1,0,+1}): every factor for q > P >= 6 lies in (0, 1],
    #   hence T_P(chi) in [exp(-delta_log(P)), 1].
    T_real = IV(real_tail_lo, Decimal(1))
    # - General complex characters: |T_P(chi) - 1| <= exp(delta_log(P)) - 1 <= eps_tail_hi,
    #   hence T_P(chi) in 1 + [-eps, eps] + i[-eps, eps].
    eps_sym = IV(_neg_exact(eps_tail_hi), eps_tail_hi)
    T_complex = CIV(IV(1) + eps_sym, eps_sym)

    delta_disp_hi = fmt_directed_sci(delta_log.hi, ROUND_CEILING, 13)
    eps_disp_hi = fmt_directed_sci(eps_tail_hi, ROUND_CEILING, 13)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        real_tail_disp_lo = real_tail_lo.quantize(Decimal("1e-12"))
    assert real_tail_disp_lo <= real_tail_lo

    print(f"Verified 60-digit interval-arithmetic certification at P = {P} ({len(primes)} primes)")
    print(f"  delta_log(P) <= {delta_disp_hi:.12e} (ceiling-rounded)")
    print(f"  exp(delta_log(P)) - 1 <= {eps_disp_hi:.12e} (ceiling-rounded)")
    print(f"  real tail T_P(chi) in [{real_tail_disp_lo:.12f}, 1] (floor-rounded)")

    # Precompute verified cot(pi*a/d) for d in {5, 7}
    cot5 = {a: iv_cot((PI * IV(a)) / IV(5)) for a in range(1, 5)}
    cot7 = {a: iv_cot((PI * IV(a)) / IV(7)) for a in range(1, 7)}

    # --- Character 1: d = 3, chi_3 = (./3) (real, odd) ---
    # Exact formula: Delta_6^*(2) = (pi / (2*sqrt(3))) * prod_{q>=5, q=2(3)} (1 - 4/(q-1)^2)
    prod3 = IV(1)
    for q in primes:
        if q >= 5 and q % 3 == 2:
            qm1 = q - 1
            prod3 = prod3 * (IV(qm1 * qm1 - 4) / IV(qm1 * qm1))
    delta6_2 = (PI / (IV(2) * SQRT3)) * prod3 * T_real
    delta6 = {0: IV(0), 2: delta6_2, 4: -delta6_2}

    # --- Character 2: d = 15, chi_{-15} = (-15/.) = (./3)(./5) (real, odd) ---
    # Exact formula: c_15 = (5*pi / (8*sqrt(15))) * prod_{q>=7, (-15/q)=-1} (1 - 4/(q-1)^2)
    def chi_neg15(n: int) -> int:
        r3 = n % 3
        r5 = n % 5
        if r3 == 0 or r5 == 0:
            return 0
        c3 = 1 if r3 == 1 else -1
        c5 = 1 if r5 in (1, 4) else -1
        return c3 * c5

    prod15 = IV(1)
    for q in primes:
        if q >= 7 and chi_neg15(q) == -1:
            qm1 = q - 1
            prod15 = prod15 * (IV(qm1 * qm1 - 4) / IV(qm1 * qm1))
    c15_onesided = (IV(5) * PI / (IV(8) * SQRT15)) * prod15 * T_real
    c15_symmetric = (IV(5) * PI / (IV(8) * SQRT15)) * prod15 * (IV(1) + eps_sym)

    # Self-check closed forms for d=3 and d=15 against general cotangent/L0/L1 formula:
    cot3 = {a: iv_cot((PI * IV(a)) / IV(3)) for a in range(1, 3)}
    L0_3 = (IV(2) - IV(1)) / IV(3)
    L1_3 = (PI * (cot3[1] - cot3[2])) / IV(6)
    # 2 * omega(3) * chi_3(2) * (2*chi_3(2) - chi_3(2)^2) = 2 * (3/4) * (-1) * (-3) = 9/2
    delta6_2_check = (IV(9) / IV(2)) * L0_3 * L1_3 * prod3 * T_real
    assert delta6_2_check.lo <= delta6_2.hi and delta6_2.lo <= delta6_2_check.hi

    cot15 = {a: iv_cot((PI * IV(a)) / IV(15)) for a in range(1, 15)}
    L0_15 = IV(0)
    L1_15 = IV(0)
    for a in range(1, 15):
        c = chi_neg15(a)
        if c != 0:
            L0_15 = L0_15 - IV(c * a) / IV(15)
            L1_15 = L1_15 + (IV(c) * PI * cot15[a]) / IV(30)
    c15_check = (IV(5) / IV(32)) * L0_15 * L1_15 * prod15 * T_real
    assert c15_check.lo <= c15_onesided.hi and c15_onesided.lo <= c15_check.hi

    # --- Character 3: d = 5, conjugate odd pair chi_5 (chi_5(2) = i) and bar(chi_5) ---
    # omega(5) = 5 / (16 * 3) = 5 / 48, 2*omega(5) = 5 / 24
    # chi_5 values on mod 5: 0->0, 1->1, 2->i, 3->-i, 4->-1
    chi5_tbl = [CIV(0, 0), CIV(1, 0), CIV(0, 1), CIV(0, -1), CIV(-1, 0)]
    L0_chi5 = CIV(0, 0)
    L1_chi5 = CIV(0, 0)
    for a in range(1, 5):
        L0_chi5 = L0_chi5 - chi5_tbl[a] * CIV(IV(a) / IV(5))
        L1_chi5 = L1_chi5 + chi5_tbl[a] * CIV((PI * cot5[a]) / IV(10))
    # Exact check: L(0, chi_5) = (3 + i)/5? Let's compute directly from definition above.
    A5_P = CIV(1, 0)
    for q in primes:
        if q == 5:
            continue
        c = chi5_tbl[q % 5]
        diff = CIV(1, 0) - c
        fac = CIV(1, 0) - (diff * diff) * CIV(IV(1) / IV((q - 1) * (q - 1)))
        A5_P = A5_P * fac
    A5_full = A5_P * T_complex
    coef5 = CIV(IV(5) / IV(24)) * L0_chi5 * L1_chi5 * A5_full
    # Sum over chi_5 and conj(chi_5): 2 * Re(conj(chi_5(r)) * coef5)
    delta10 = {}
    for r in range(0, 10, 2):
        term = chi5_tbl[r % 5].conj() * coef5
        tot = term + term.conj()
        assert tot.im.contains_zero()
        delta10[r] = tot.re

    # --- Character 4: d = 7, three odd characters (k=1, 3, 5 where g=3) ---
    # k=3 is quadratic (./7): at q=3, (3/7) = -1 -> factor 1 - (1-(-1))^2/(3-1)^2 = 1 - 4/4 = 0 EXACTLY!
    assert (3 ** 3) % 7 == 6  # Legendre symbol (3/7) = -1
    # Remaining conjugate pair: k=1 (chi_7(3) = exp(i*pi/3) = (1 + i*sqrt(3))/2) and k=5 (conjugate).
    half = IV(1) / IV(2)
    half_s3 = SQRT3 / IV(2)
    # Powers of g=3 mod 7: 3^0=1, 3^1=3, 3^2=2, 3^3=6, 3^4=4, 3^5=5
    zeta6 = [
        CIV(1, 0),
        CIV(half, half_s3),
        CIV(-half, half_s3),
        CIV(-1, 0),
        CIV(-half, -half_s3),
        CIV(half, -half_s3),
    ]
    chi7_tbl = [CIV(0, 0)] * 7
    cur = 1
    for e in range(6):
        chi7_tbl[cur] = zeta6[e]
        cur = (cur * 3) % 7

    L0_chi7 = CIV(0, 0)
    L1_chi7 = CIV(0, 0)
    for a in range(1, 7):
        L0_chi7 = L0_chi7 - chi7_tbl[a] * CIV(IV(a) / IV(7))
        L1_chi7 = L1_chi7 + chi7_tbl[a] * CIV((PI * cot7[a]) / IV(14))
    A7_P = CIV(1, 0)
    for q in primes:
        if q == 7:
            continue
        c = chi7_tbl[q % 7]
        diff = CIV(1, 0) - c
        fac = CIV(1, 0) - (diff * diff) * CIV(IV(1) / IV((q - 1) * (q - 1)))
        A7_P = A7_P * fac
    A7_full = A7_P * T_complex
    # omega(7) = 7 / (36 * 5) = 7 / 180, 2*omega(7) = 7 / 90
    coef7 = CIV(IV(7) / IV(90)) * L0_chi7 * L1_chi7 * A7_full
    delta14 = {}
    for r in range(0, 14, 2):
        term = chi7_tbl[r % 7].conj() * coef7
        tot = term + term.conj()
        assert tot.im.contains_zero()
        delta14[r] = tot.re

    # --- Combine for M = 30 ---
    delta30 = {}
    for r in range(0, 30, 2):
        c15_term = IV(chi_neg15(r)) * c15_onesided
        delta30[r] = delta6[r % 6] + delta10[r % 10] + c15_term

    def report_mod(M, dmap, order):
        print(f"\n=== Verified Interval Enclosures for M = {M} ===")
        for r in range(0, M, 2):
            iv = dmap[r]
            print(f"  r={r:2d}: mid={iv.mid():+.10f} +/- {iv.rad_hi():.3e} | outward 6dp: {fmt_outward_interval(iv, 6)}")
        min_ratio = Decimal("1e99")
        for a, b in zip(order, order[1:]):
            ia, ib = dmap[a], dmap[b]
            assert ia.lo > ib.hi, f"RANK CERTIFICATION FAILED for M={M}: {a} vs {b}: {ia} vs {ib}"
            gap = ia.mid() - ib.mid()
            err_sum = ia.rad_hi() + ib.rad_hi()
            if err_sum > 0:
                ratio = gap / err_sum
                if ratio < min_ratio:
                    min_ratio = ratio
        ord_str = " > ".join(str(x) for x in order)
        print(f"  [M={M}] Strict certified order {ord_str}: PROVED (min gap/err_sum = {min_ratio:.1f}x)")

    report_mod(6, delta6, [2, 0, 4])
    report_mod(10, delta10, [2, 6, 0, 4, 8])
    report_mod(14, delta14, [6, 2, 4, 0, 10, 12, 8])
    report_mod(30, delta30, [2, 20, 12, 8, 26, 6, 14, 0, 16, 24, 4, 22, 18, 10, 28])

    print("\n=== Verified c_15 Enclosures ===")
    print(f"  One-sided (0 < T_P <= 1): mid={c15_onesided.mid():+.10f} +/- {c15_onesided.rad_hi():.3e} | outward 5dp: {fmt_outward_interval(c15_onesided, 5)} | 6dp: {fmt_outward_interval(c15_onesided, 6)}")
    print(f"  Symmetric (|T_P-1|<=eps): mid={c15_symmetric.mid():+.10f} +/- {c15_symmetric.rad_hi():.3e} | outward 5dp: {fmt_outward_interval(c15_symmetric, 5)} | 6dp: {fmt_outward_interval(c15_symmetric, 6)}")
    print("  Algebraic cross-check (d=3, d=15 general L(0,chi)L(1,chi) vs closed forms): PASS")


if __name__ == "__main__":
    main()
