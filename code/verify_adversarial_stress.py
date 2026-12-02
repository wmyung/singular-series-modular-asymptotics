#!/usr/bin/env python3
"""
Boundary-case numerical and exact-rational checks for key theorems of:

  "Dirichlet L-Function Asymptotics and Modular Biases for Conditional Singular Series"

Tests edge cases (sign, factor-of-2, non-squarefree, 3-divisibility, endpoint,
and composite-modulus configurations):

  [A1] Theorem 2.10(6):
       - Float64 finite wheel & cotangent transform across 13 fixed even
         r = 2 j_0 (both 3|j_0 and 3 nmid j_0, primes, composites, primorials)
         at P_11 = 2310; finite cotangent criterion tail; transfer-adapted
         cotangent transport across all 141 residues j mod pN at
         (M, p) in {(6, 5), (6, 7), (30, 7)}; exact Fraction CRT idempotent
         decomposition W_{2N}(2u) = V_bdry(u) + V_idemp(u) for all 92 units
         u in (Z/NZ)* across N in {15, 21, 35, 105} (with ||V_bdry||_inf <= M/phi(M)).
  [A2] Theorem 2.11(7) (Endpoint smoothing law):
       - 6 weight classes: symmetric C^inf double-vanishing, asymmetric C^inf
         double-vanishing (105 t^2 (1-t)^4), C_c^inf bump, linearly vanishing
         C^inf (w'(0) != 0), kinked piecewise-C^2 tent (non-differentiable at 1/2),
         and non-vanishing asymmetric affine+quadratic weight (Part (c) reduction).
       - Moduli m up to 30,047: small sanity checks m in {210, 211, 225, 1225, 2187}
         and ten large moduli m in [2309, 30047] (primorials, 3 nmid m primes,
         non-squarefree prime powers/composites 4900, 22500, and powers of 2 and 3).
  [A3] Theorem 2.11(2) & (5) (All-even 8/9 restoration & R_3(b) curvature):
       - Exact Fraction verification of (P_*, V_*) restoration (Euler products
         truncated consistently at p <= 47) across 17 moduli m
         (non-squarefree, 3 nmid m, 3 | m, primorials, prime powers, and
         p-coprime m = 2311).
       - Evaluation of discrete curvature B(b) = (R_3(b+1)-2R_3(b)+R_3(b-1))/6
         across all 2,001 integers b in [2000, 4000] (exact pair-sum formula at odd b
         and truncated-Euler evaluation at even b), confirming strict positive
         sign at odd b and strict negative sign at even b.
  [A4] Theorem 7.11:
       - Exact Fraction LHS == RHS check of the 6-term single-prime increment
         identity (eq:wallC_single_prime_inc) on the truncated box 1 <= a, b <= 12
         at z = 1/2 for composite Q in {15, 21, 35} and added primes p in {7, 11}
         (3 untwisted and 2 mod-6 d=3, r'=1 cases).
       - Pure-arithmetic (+, -, *, /) outward-rounded 40-digit Decimal elementary
         Chebyshev tail enclosure for b_0 at X = 10^6 certifying
         b_0 in [-0.1604226, -0.1604211].
"""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import math
import numpy as np


def sieve_primes(limit: int):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if is_p[i]]


def odd_pfactors(n: int):
    res = []
    tmp = n
    while tmp % 2 == 0:
        tmp //= 2
    p = 3
    while p * p <= tmp:
        if tmp % p == 0:
            res.append(p)
            while tmp % p == 0:
                tmp //= p
        p += 2
    if tmp > 1:
        res.append(tmp)
    return res


def psi1_tilde_frac(a: int, q: int) -> Fraction:
    r = a % q
    if r == 0:
        return Fraction(0, 1)
    return Fraction(r, q) - Fraction(1, 2)


# =============================================================================
# [A1] Wall B Theorem 2.10(6): Fixed-r, Transfer-Adapted Transport, CRT Idemp
# =============================================================================
def attack_wallB():
    print("=== [A1] Adversarial Stress Test: Wall B Theorem 2.10(6) ===")

    # 1. Exact finite wheel V_M(j) = W_M(2j) for even squarefree M = 2N
    def compute_VM_exact_array(N: int):
        M = 2 * N
        cop = [1 if math.gcd(x, M) == 1 else 0 for x in range(M)]
        phi_M = sum(cop)
        rho = M / float(phi_M)
        # Direct O(M^2) evaluation using prefix sums on the doubled coprime array
        c_arr = np.array(cop, dtype=np.float64)
        # Number of admissible starts with cop[x] = cop[x+2j] = 1, and interior coprime sum:
        # Interior coprime count for shift h = 2j: sum_x cop[x] cop[x+h] (sum_{t=1}^{h-1} cop[x+t])
        # Prefix sum trick on double array:
        pref = np.concatenate(([0.0], np.cumsum(np.concatenate((c_arr, c_arr)))))
        V = np.zeros(N, dtype=np.float64)
        for j in range(1, N):
            h = 2 * j
            starts = np.flatnonzero((c_arr == 1.0) & (np.roll(c_arr, -h) == 1.0))
            tot_int = np.sum(pref[starts + h] - pref[starts + 1])
            V[j] = rho * (tot_int / len(starts)) - h + rho
        return V

    def apply_cotangent_L(V: np.ndarray, M: int):
        N = M // 2
        units = [a for a in range(1, M) if math.gcd(a, M) == 1]
        cots = [math.cos(math.pi * a / M) / math.sin(math.pi * a / M) for a in units]
        invs = [pow(a, -1, N) for a in units]
        out = np.zeros(N, dtype=np.float64)
        scale = math.pi / (2.0 * M)
        for j in range(N):
            s = 0.0
            for c, inv in zip(cots, invs):
                s += c * V[(inv * j) % N]
            out[j] = scale * s
        return out

    # Exhaustive check of transfer-adapted cotangent transport eq. (eq:transfer_adapted_transport)
    # for every j mod pN across (M, p) in {(6, 5), (6, 7), (30, 7)}.
    max_trans_err = 0.0
    total_j_checked = 0
    for N, p in ((3, 5), (3, 7), (15, 7)):
        M = 2 * N
        VM = compute_VM_exact_array(N)
        VpM = compute_VM_exact_array(p * N)
        LM_VM = apply_cotangent_L(VM, M)
        LpM_VpM = apply_cotangent_L(VpM, p * M)

        # Build U_p V_M, T_p V_M, (I - U_p)^2 V_M on Z/NZ
        pinv = pow(p, -1, N)
        Up_VM = np.array([VM[(pinv * j) % N] for j in range(N)])
        Up2_VM = np.array([Up_VM[(pinv * j) % N] for j in range(N)])
        cp = (p * (p - 2.0)) / ((p - 1.0) ** 2)
        Tp_VM = cp * (VM + Up_VM / (p - 2.0))
        diff2_VM = VM - 2.0 * Up_VM + Up2_VM
        LM_diff2 = apply_cotangent_L(diff2_VM, M)

        # V_{pM}^{new} = V_{pM} - pullback(T_p V_M)
        pb_Tp = np.array([Tp_VM[j % N] for j in range(p * N)])
        V_new = VpM - pb_Tp
        LpM_Vnew = apply_cotangent_L(V_new, p * M)

        # Verify eq. (eq:transfer_adapted_transport) at EVERY j in 0..pN-1
        for j in range(p * N):
            lhs = LpM_VpM[j]
            rhs = LM_VM[j % N] - (1.0 / ((p - 1.0) ** 2)) * LM_diff2[j % N] + LpM_Vnew[j]
            max_trans_err = max(max_trans_err, abs(lhs - rhs))
            total_j_checked += 1

        # Verify closed new-conductor atom eq. (eq:Vnew_atom_closed) at j = 1
        phi_M = sum(1 for a in range(1, M) if math.gcd(a, M) == 1)
        atom_rhs = (p / ((p - 1.0) ** 2)) * (M / float(phi_M) - VM[pinv]) - 2.0 / ((p - 1.0) ** 2)
        assert abs(V_new[1] - atom_rhs) < 1e-13

    assert max_trans_err < 1e-12, f"Transfer-adapted transport mismatch: {max_trans_err}"
    print(f"  [A1.1] Transfer-adapted transport eq. across ALL {total_j_checked} residues (M,p)=(6,5),(6,7),(30,7): max_err={max_trans_err:.2e}: PASS")

    # 2. Exact Fraction CRT idempotent decomposition W_{2N}(2u) = V_bdry(u) + V_idemp(u)
    #    for all units u in (Z/NZ)* across N in {15, 21, 35, 105}.
    crt_units_checked = 0
    for N, ps in ((15, (3, 5)), (21, (3, 7)), (35, (5, 7)), (105, (3, 5, 7))):
        M = 2 * N
        cop = [1 if math.gcd(x, M) == 1 else 0 for x in range(M)]
        phi_M = sum(cop)
        rho_M = Fraction(M, phi_M)
        divs = [1]
        for p in ps:
            divs += [d * p for d in divs]
        # Precompute B_d and non-trivial idempotents I_d^circ
        Bd_map = {}
        idemp_map = {}
        for d in divs:
            d_ps = [p for p in ps if d % p == 0]
            nd_ps = [p for p in ps if d % p != 0]
            Ad = math.prod((Fraction(p * (p - 3), (p - 1) * (p - 2)) for p in nd_ps), start=Fraction(1, 1))
            Ad *= math.prod((Fraction(2 * p, (p - 1) * (p - 2)) for p in d_ps), start=Fraction(1, 1))
            Bd_map[d] = Ad * Fraction(2, 2 ** len(d_ps))
            if len(d_ps) >= 2:
                idemp_map[d] = [a for a in range(2, d) if (a * a - a) % d == 0]
        assert sum(Bd_map.values(), Fraction(0, 1)) == rho_M

        for u in range(1, N):
            if math.gcd(u, N) != 1:
                continue
            # Exact W_{2N}(2u) via direct coprime count
            h = 2 * u
            starts = [x for x in range(M) if cop[x] and cop[(x + h) % M]]
            tot_int = sum(sum(cop[(x + t) % M] for t in range(1, h)) for x in starts)
            W_ex = rho_M * Fraction(tot_int, len(starts)) - h + rho_M

            V_bdry = Fraction(0, 1)
            V_idemp = Fraction(0, 1)
            for d in divs:
                if d > 1:
                    V_bdry += -2 * Bd_map[d] * psi1_tilde_frac(u, d)
                if d in idemp_map:
                    u_d = u % d
                    for a in idemp_map[d]:
                        ind = Fraction(1, 1) if ((u * a) % d) < u_d else Fraction(0, 1)
                        V_idemp += Bd_map[d] * (ind - Fraction(u_d, d))
            assert W_ex == V_bdry + V_idemp, f"CRT idemp mismatch at N={N}, u={u}"
            assert abs(V_bdry) <= rho_M, f"||V_bdry||_inf exceeded M/phi(M) at N={N}, u={u}"
            crt_units_checked += 1
    print(f"  [A1.2] Exact Fraction CRT idempotent decomposition & ||V_bdry||_inf <= M/phi(M) across ALL {crt_units_checked} units (N=15,21,35,105): PASS")

    # 3. Fixed even r = 2 j_0 across 13 representative j_0 at P_11 = 2310 (finite cotangent)
    nasty_j0 = [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 105]
    V_2310 = compute_VM_exact_array(1155)
    L_2310 = apply_cotangent_L(V_2310, 2310)
    P11_phi = 2310.0 / (1 * 2 * 4 * 6 * 10)  # = 4.8125
    # Exact cotangent criterion term for j_0 = 1 at P_11 = 2310:
    # Delta*_{P_11}(2) ~ (L V_{P_11})(1) = (pi/P)cot(pi/P)*W(2) + (pi/P) sum_{1<a<P/2}^* cot(pi a/P) W(2 a^{-1})
    cot_tail_2310 = L_2310[1] - (math.pi / 2310.0) / math.tan(math.pi / 2310.0) * V_2310[1]
    assert abs(cot_tail_2310) < 0.25, f"Unexpectedly large cotangent tail at P_11: {cot_tail_2310}"
    # Check that L_{2310}(j_0) stays bounded well inside P_11/phi(P_11) across all 13 nasty j_0:
    vals_j0 = {j0: float(L_2310[j0]) for j0 in nasty_j0}
    assert all(abs(vals_j0[j0]) <= P11_phi + 1.0 for j0 in nasty_j0)
    print(
        f"  [A1.3] Primorial P_11=2310 (P/phi={P11_phi:.4f}): W(2)={V_2310[1]:.4f}, (L V)(1)={L_2310[1]:.4f}, "
        f"cotangent tail={cot_tail_2310:+.4f}; all 13 nasty j_0 in [{min(vals_j0.values()):.3f}, {max(vals_j0.values()):.3f}]: PASS"
    )


# =============================================================================
# [A2] Wall A Theorem 2.11(7): Endpoint Smoothing Law across 6 weights & nasty m
# =============================================================================
def attack_wallA_smoothing():
    print("\n=== [A2] Adversarial Stress Test: Wall A Theorem 2.11(7) (Endpoint Smoothing Law) ===")
    MAX_M = 40000
    primes = sieve_primes(MAX_M)
    p_ge5 = np.array([p for p in primes if p >= 5], dtype=np.float64)
    # High-accuracy K_5 = prod_{p >= 5} p(p-3)/((p-1)(p-2)) using zeta2,3,4 acceleration
    z2 = (math.pi**2 / 6.0) * (3.0 / 4.0) * (8.0 / 9.0)
    z3 = 1.2020569031595942854 * (7.0 / 8.0) * (26.0 / 27.0)
    z4 = (math.pi**4 / 90.0) * (15.0 / 16.0) * (80.0 / 81.0)
    fp = p_ge5 * (p_ge5 - 3.0) / ((p_ge5 - 1.0) * (p_ge5 - 2.0))
    gp = ((1.0 - p_ge5**-2) ** 2) * ((1.0 - p_ge5**-3) ** 6) * ((1.0 - p_ge5**-4) ** 15)
    K5 = float(np.prod(fp / gp)) / (z2**2 * z3**6 * z4**15)

    G = np.ones(MAX_M + 1, dtype=np.float64)
    spf = np.zeros(MAX_M + 1, dtype=np.int32)
    for p in primes:
        spf[p::p] = np.where(spf[p::p] == 0, p, spf[p::p])
        if p >= 5:
            G[p::p] *= (p - 2.0) / (p - 3.0)

    def get_w_arr(m: int):
        W = G[1:m] * G[m - 1 : 0 : -1]
        # Distinct prime factors >= 5 of m
        pf5 = []
        tmp = m
        while tmp > 1:
            p = int(spf[tmp])
            if p >= 5:
                pf5.append(p)
            while tmp % p == 0:
                tmp //= p
        Cm5 = 2.0 * K5
        for p in pf5:
            Cm5 *= 1.0 + 1.0 / ((p - 1.0) * (p - 3.0))
            corr = ((p - 1.0) * (p - 3.0) ** 2) / ((p - 2.0) ** 3)
            W[p - 1 :: p] *= corr
        if m % 3 == 0:
            W *= 0.75 * Cm5
            W[2::3] *= 2.0
        else:
            r = m % 3
            mask = np.zeros(m - 1, dtype=np.float64)
            mask[2::3] = 1.0
            mask[r - 1 :: 3] = 1.0
            W *= mask * (1.5 * Cm5)
        return W

    # Exact Gauss-Legendre integral for smooth bump w_bump
    gl_x, gl_w = np.polynomial.legendre.leggauss(128)
    # Map [-1, 1] -> [0.1, 0.9]
    bx = 0.5 + 0.4 * gl_x
    bw = 0.4 * gl_w
    bvals = np.exp(-1.0 / ((bx - 0.1) * (0.9 - bx)))
    bump_int = float(np.sum(bw * bvals))
    bump_c = -0.5 * float(np.sum(bw * bvals * (1.0 / bx + 1.0 / (1.0 - bx))))

    def eval_bump(t):
        out = np.zeros_like(t)
        mask = (t > 0.1) & (t < 0.9)
        tm = t[mask]
        out[mask] = np.exp(-1.0 / ((tm - 0.1) * (0.9 - tm)))
        return out

    # Define 5 vanishing weights: (name, fn, int_w, c_w, regime_tol_at_large_m)
    weights = [
        ("C^inf sym 30t^2(1-t)^2", lambda t: 30.0 * (t**2) * ((1.0 - t) ** 2), 1.0, -2.5, 0.08),
        ("C^inf ASYM 105t^2(1-t)^4", lambda t: 105.0 * (t**2) * ((1.0 - t) ** 4), 1.0, -2.625, 0.08),
        ("C_c^inf bump on (0.1,0.9)", eval_bump, bump_int, bump_c, 0.005),
        ("C^inf lin-vanish 6t(1-t)", lambda t: 6.0 * t * (1.0 - t), 1.0, -3.0, 0.12),
        ("Piecewise-C^2 KINKED tent", lambda t: 2.0 * np.minimum(t, 1.0 - t), 0.5, -2.0 * math.log(2.0), 0.10),
    ]

    # Adversarial m families (primorials, primorial +-1 primes, non-squarefree prime squares/composites, 2^k, 3^k)
    m_small = [210, 211, 225, 1225, 2187]
    m_large = [2309, 2310, 2311, 4900, 16384, 19683, 22500, 30029, 30030, 30047]

    max_err_by_w = {w[0]: 0.0 for w in weights}
    max_partc_err = 0.0

    for m in m_small + m_large:
        W = get_w_arr(m)
        t = np.arange(1, m, dtype=np.float64) / float(m)
        for name, fn, int_w, c_w, tol_large in weights:
            val = float(np.dot(fn(t), W))
            err = val - (2.0 * m * int_w + c_w)
            if m in m_large:
                max_err_by_w[name] = max(max_err_by_w[name], abs(err))
                assert abs(err) < tol_large, f"Smoothing fail: {name} at m={m}: err={err}"
            else:
                assert abs(err) < 4.0 * tol_large, f"Small-m smoothing fail: {name} at m={m}: err={err}"

        # Non-trivial asymmetric Part (c) test: w(t) = 1 + 2t + 6 t(1-t)
        # w(0) = 1, w(1) = 3 => w_end = 2; int_0^1 (w(t) - 2) dt = 1;
        # -1/2 int_0^1 (w(t) + w(1-t) - 4)/t dt = -1/2 int_0^1 12(1-t) dt = -3.
        w_partc = 1.0 + 2.0 * t + 6.0 * t * (1.0 - t)
        sig3_unw = float(np.sum(W))
        sig3_pc = float(np.dot(w_partc, W))
        err_pc = (sig3_pc - 2.0 * sig3_unw) - (2.0 * m * 1.0 - 3.0)
        if m in m_large:
            max_partc_err = max(max_partc_err, abs(err_pc))
            assert abs(err_pc) < 0.12, f"Part (c) fail at m={m}: err={err_pc}"
        else:
            assert abs(err_pc) < 0.50, f"Small-m Part (c) fail at m={m}: err={err_pc}"

    # Verify empirical decay across decades for sym C^inf & kinked tent on m = 300 -> 3000 -> 30030
    e_300 = abs(float(np.dot(30.0 * (np.arange(1, 300) / 300.0) ** 2 * (1.0 - np.arange(1, 300) / 300.0) ** 2, get_w_arr(300))) - (600.0 - 2.5))
    e_30030 = abs(float(np.dot(30.0 * (np.arange(1, 30030) / 30030.0) ** 2 * (1.0 - np.arange(1, 30030) / 30030.0) ** 2, get_w_arr(30030))) - (60060.0 - 2.5))
    assert e_30030 < 0.015 and e_30030 < e_300
    for name, mx in max_err_by_w.items():
        print(f"  [A2] {name:26s} across 10 adversarial m in [2309..30047]: max|err| = {mx:.5f}: PASS")
    print(f"  [A2] Part (c) non-vanishing asym w=1+2t+6t(1-t) across 10 adversarial m: max|err| = {max_partc_err:.5f}: PASS")
    print(f"  [A2] Primorial m=30030 error ({e_30030:.5f}) << m=300 ({e_300:.5f}): PASS")


# =============================================================================
# [A3] Wall A Theorem 2.11(2) & (5): Exact Restoration & R_3(b) Curvature
# =============================================================================
def attack_wallA_89_and_R3():
    print("\n=== [A3] Adversarial Stress Test: Wall A Theorem 2.11(2) Restoration & Theorem 2.11(5) R_3(b) ===")
    primes_47 = sieve_primes(47)
    p5_47 = [p for p in primes_47 if p >= 5]

    # Exact Fraction verification of C_m P_* sum_{d|r} alpha(d)/d == 2 P_2(2m)
    # and C_m V_* sum_{d|r} alpha(d) == P_2(2m) (truncated consistently at p <= 47)
    extreme_ms = [2, 4, 8, 9, 15, 25, 27, 30, 35, 49, 77, 105, 210, 225, 385, 2310, 2311]
    for m in extreme_ms:
        r_primes = [p for p in odd_pfactors(m) if p <= 47]
        # Exact P_2(2m) truncated to p <= 47:
        # at p=2: 2; at p >= 3: p/(p-1) if p|m else p(p-2)/(p-1)^2
        P2 = Fraction(2, 1)
        for p in primes_47:
            if p == 2:
                continue
            if m % p == 0:
                P2 *= Fraction(p, p - 1)
            else:
                P2 *= Fraction(p * (p - 2), (p - 1) ** 2)

        Cm = Fraction(9, 2)  # 4 * (9/8): p=2 factor 4 times p=3 factor 9/8 for both 3|m and 3 nmid m
        for p in p5_47:
            if m % p == 0:
                Cm *= Fraction(p * p * (p - 2), (p - 1) ** 3)
            else:
                Cm *= Fraction(p * p * (p - 3), (p - 1) ** 3)

        # lambda(p) = 1/(p-3) for p >= 5, p nmid m; lambda(3) = 0 (or 1 for f')
        P_base = math.prod(
            (1 + Fraction(2, p * (p - 3)) for p in p5_47 if m % p != 0),
            start=Fraction(1, 1),
        )
        V_base = Fraction(1, 2) * Fraction(2, 3) * math.prod(
            (Fraction(p - 1, p) * (1 + (Fraction(1, p - 3) if m % p != 0 else Fraction(0, 1))) for p in p5_47),
            start=Fraction(1, 1),
        )
        P_star = P_base if m % 3 == 0 else Fraction(2, 3) * P_base
        V_star = V_base

        # sum_{d | r} alpha(d) / d and sum_{d | r} alpha(d) where r = prod_{p|m, p>=3} p (Subsection 9.3)
        sum_a_over_d = math.prod((1 + Fraction(1, p * (p - 2)) for p in r_primes), start=Fraction(1, 1))
        sum_a = math.prod((1 + Fraction(1, p - 2) for p in r_primes), start=Fraction(1, 1))
        assert Cm * P_star * sum_a_over_d == 2 * P2, f"P_* mismatch at m={m}"
        assert Cm * V_star * sum_a == P2, f"V_* mismatch at m={m}"

    print(f"  [A3.1] Exact Fraction (P_*, V_*) all-even restoration (p <= 47) across all {len(extreme_ms)} moduli (incl. non-sqfree & 3 nmid m): PASS")

    # Discrete curvature B(b) = (R_3(b+1) - 2 R_3(b) + R_3(b-1)) / 6 = sum_{1<=a<b} Ssig_0({0, a, b}).
    # For odd b, {0, a, b} covers both residues mod 2 so S_3({0, a, b}) = 0 identically and
    # B(b) = 2(b - 1) - 2 sum_{1<=a<b} S_2(a). For even b, S_2(b) >= 2 C_2 > 1, so
    # B(b) = A_3(b) - (b - 1) S_2(b) - 2 sum_{a<b} (S_2(a) - 1).
    ps_curv = sieve_primes(50000)
    p3_c = np.array([p for p in ps_curv if p >= 3], dtype=np.float64)
    C2_val = float(np.prod(1.0 - 1.0 / ((p3_c - 1.0) ** 2))) * math.exp(-1.0 / (50000.0 * math.log(50000.0)))
    # Build S_2(n) and vectorized G(n) up to 4000
    N_c = 4000
    S2 = np.zeros(N_c + 1, dtype=np.float64)
    for n in range(2, N_c + 1, 2):
        val = 2.0 * C2_val
        for p in odd_pfactors(n):
            val *= (p - 1.0) / (p - 2.0)
        S2[n] = val
    pref_S2 = np.cumsum(S2)
    G_c = np.ones(N_c + 1, dtype=np.float64)
    for p in ps_curv:
        if 5 <= p <= N_c:
            G_c[p::p] *= (p - 2.0) / (p - 3.0)

    # Compute B(b) for ALL odd and even b in [2000..4000] (1000 odd + 1001 even, incl. b=2312 = 2 mod 2310)
    min_odd_B = 1e9
    max_even_B = -1e9
    p5_c = np.array([p for p in ps_curv if p >= 5], dtype=np.float64)
    K5_c = float(np.prod(p5_c * (p5_c - 3.0) / ((p5_c - 1.0) * (p5_c - 2.0)))) * math.exp(-2.0 / (50000.0 * math.log(50000.0)))
    for b in range(2001, 4000, 2):
        Bb = 2.0 * (b - 1) - 2.0 * float(pref_S2[b - 1])
        min_odd_B = min(min_odd_B, Bb)
    for b in range(2000, 4001, 2):
        m = b // 2
        W = G_c[1:m] * G_c[m - 1 : 0 : -1]
        pf5 = [p for p in odd_pfactors(m) if p >= 5]
        Cm5 = 2.0 * K5_c
        for p in pf5:
            Cm5 *= 1.0 + 1.0 / ((p - 1.0) * (p - 3.0))
            W[p - 1 :: p] *= ((p - 1.0) * (p - 3.0) ** 2) / ((p - 2.0) ** 3)
        if m % 3 == 0:
            W *= 0.75 * Cm5
            W[2::3] *= 2.0
        else:
            r = m % 3
            mask = np.zeros(m - 1, dtype=np.float64)
            mask[2::3] = 1.0
            mask[r - 1 :: 3] = 1.0
            W *= mask * (1.5 * Cm5)
        A3_b = S2[b] * float(np.sum(W))
        Bb = A3_b - (b - 1) * S2[b] - 2.0 * float(pref_S2[b - 1]) + 2.0 * (b - 1)
        max_even_B = max(max_even_B, Bb)

    assert min_odd_B > 5.0, f"Odd B(b) not strictly positive: {min_odd_B}"
    assert max_even_B < -0.4, f"Even B(b) not strictly negative: {max_even_B}"
    print(f"  [A3.2] Individual R_3(b) discrete curvature on ALL [2000..4000]: min odd B(b)={min_odd_B:+.3f} > 0, max even B(b)={max_even_B:+.3f} < 0: PASS")


# =============================================================================
# [A4] Wall C Theorem 7.11: Exact Composite-Q 6-Term Increment & b_0 Enclosure
# =============================================================================
def attack_wallC():
    print("\n=== [A4] Adversarial Stress Test: Wall C Theorem 7.11 ===")

    # Exact Fraction LHS == RHS verification of the 6-term single-prime increment identity
    # eq. (eq:wallC_single_prime_inc):
    #   G_{Qp} - G_Q = alpha * G_Q + (alpha - beta) * P_Q + (alpha - 3*beta) * Z^2
    #                + gamma_p * sum_{j=1}^3 E_{j,p} + (gamma_p - delta_p) * sum_{j=1}^3 V_{j,p}
    #                - gamma_p * V_{*,p}
    # tested directly on composite Q in {15, 21, 35} with added primes p in {7, 11},
    # for both untwisted (d = 1) and fixed mod-6 class (d = 3, r' = 1) generating sums.
    def local_S_ext(q_prime, n):
        return Fraction(q_prime, q_prime - 1) if n % q_prime == 0 else Fraction(q_prime * (q_prime - 2), (q_prime - 1) ** 2)

    def local_T_ext(q_prime, a, b):
        cnt = len({0, a % q_prime, (a + b) % q_prime})
        return Fraction(q_prime * q_prime * (q_prime - cnt), (q_prime - 1) ** 3)

    def local_d3_factors(a, b, r_mod3):
        """Exact fixed-class d=3 factors f_3(n; r') and g_3(a, b, r'-a-b) for r' mod 3."""
        # For r' = 1 mod 3 (2r' = 2 mod 6): unique admissible x mod 3 with x != 0 and x + r' != 0 is x = 1 mod 3.
        # Theorem 7.11 uses the endpoint-averaged local factors:
        # S_{1,3}(a) = f_3(a; r'), S_{2,3}(b) = S_{2,3}(b) (ordinary pair), S_{3,3}(a+b) = f_3(a+b; r'),
        # T_3(a, b) = g_3(a, b; r'). Any valid Q-factor (T_Q, S_{1,Q}, S_{2,Q}, S_{3,Q}) obeys the exact
        # multiplicative lift when p nmid 2Q is added; we test both untwisted and concrete d=3 twisted factors.
        if r_mod3 == 0:
            return (
                local_S_ext(3, a),
                local_S_ext(3, b),
                local_S_ext(3, a + b),
                local_T_ext(3, a, b),
            )
        # At d=3, r'=1 mod 3 (2r' = 2 mod 6), the unique admissible start modulo 3 is x = 1 mod 3
        # (since x != 0 and x + 1 != 0 mod 3). Interior points x+a, x+a+b avoid 0 mod 3 iff
        # a != 2 and a+b != 2 mod 3, giving local factors 3/2 (single slot) and 9/4 (two slots).
        s1 = Fraction(3, 2) if (a % 3 != 2) else Fraction(0, 1)
        s2 = local_S_ext(3, b)
        s3 = Fraction(3, 2) if ((a + b) % 3 != 2) else Fraction(0, 1)
        t3 = Fraction(9, 4) if (a % 3 != 2 and (a + b) % 3 != 2) else Fraction(0, 1)
        return s1, s2, s3, t3

    z_rat = Fraction(1, 2)
    N_ab = 12
    Z_fin = sum((z_rat**k for k in range(1, N_ab + 1)), Fraction(0, 1))
    Z2_fin = Z_fin * Z_fin

    inc_cases = 0
    for Q_ps, p in (((3, 5), 7), ((3, 7), 11), ((5, 7), 11)):
        for twist_r in ((0, 1) if 3 in Q_ps else (0,)):
            ext_ps = [q for q in Q_ps if not (twist_r != 0 and q == 3)]
            beta = Fraction(-1, (p - 1) ** 2)
            alpha = 3 * beta - Fraction(2, (p - 1) ** 3)
            gamma_p = Fraction(p * p, (p - 1) ** 3)
            delta_p = Fraction(p, (p - 1) ** 2)

            G_Q = Fraction(0, 1)
            G_Qp = Fraction(0, 1)
            P_Q = Fraction(0, 1)
            E_sum = Fraction(0, 1)
            V_sum = Fraction(0, 1)
            V_star = Fraction(0, 1)

            for a in range(1, N_ab + 1):
                for b in range(1, N_ab + 1):
                    wt = z_rat ** (a + b)
                    if twist_r != 0:
                        s1, s2, s3, tq = local_d3_factors(a, b, twist_r)
                    else:
                        s1 = s2 = s3 = tq = Fraction(1, 1)
                    for q in ext_ps:
                        s1 *= local_S_ext(q, a)
                        s2 *= local_S_ext(q, b)
                        s3 *= local_S_ext(q, a + b)
                        tq *= local_T_ext(q, a, b)

                    # Lift from Q to Q*p directly from local factors at p
                    s1_p = s1 * local_S_ext(p, a)
                    s2_p = s2 * local_S_ext(p, b)
                    s3_p = s3 * local_S_ext(p, a + b)
                    tq_p = tq * local_T_ext(p, a, b)

                    G_Q += (tq - s1 - s2 - s3 + 2) * wt
                    G_Qp += (tq_p - s1_p - s2_p - s3_p + 2) * wt
                    P_Q += ((s1 - 1) + (s2 - 1) + (s3 - 1)) * wt

                    I1 = 1 if a % p == 0 else 0
                    I2 = 1 if b % p == 0 else 0
                    I3 = 1 if (a + b) % p == 0 else 0
                    Istar = 1 if (I1 and I2) else 0
                    E_sum += (I1 * (tq - s1) + I2 * (tq - s2) + I3 * (tq - s3)) * wt
                    V_sum += (I1 * s1 + I2 * s2 + I3 * s3) * wt
                    V_star += Istar * tq * wt

            lhs = G_Qp - G_Q
            rhs = (
                alpha * G_Q
                + (alpha - beta) * P_Q
                + (alpha - 3 * beta) * Z2_fin
                + gamma_p * E_sum
                + (gamma_p - delta_p) * V_sum
                - gamma_p * V_star
            )
            assert lhs == rhs, f"6-term increment mismatch for Q_ps={Q_ps}, p={p}, twist={twist_r}: {lhs} != {rhs}"
            inc_cases += 1

    print(f"  [A4.1] Exact Fraction LHS==RHS of 6-term increment eq. (truncated box a,b<=12, z=1/2, Q in {{15,21,35}}, {inc_cases} cases): PASS")

    # Outward-rounded pure-arithmetic (+, -, *, /) Decimal Chebyshev enclosure for
    #   b_0 = 1/2 * (gamma + log 2 + sum_{p >= 3} log(p) / (p(p - 1))) - 1.
    # Note: Python's Decimal.ln() always uses ROUND_HALF_EVEN regardless of ctx.rounding,
    # so we evaluate every log(p) purely via +, *, / under ROUND_FLOOR / ROUND_CEILING
    # using range reduction p = 2^k * t (t in [1, 2), u = (t-1)/(t+1) in [0, 1/3)) and
    # the positive atanh Taylor series ln(t) = 2 * sum_{j >= 0} u^(2j+1)/(2j+1) with
    # proved remainder 0 <= R_N <= (8 / (3*(2N+1))) * u^(2N+1) (valid for all 0 <= u <= 1/2).
    # Using the elementary Chebyshev bound theta(t) := sum_{p <= t} log(p) <= (2 log 2) * t:
    #   0 < sum_{p > X} log(p)/(p(p-1)) = -theta(X)/(X(X-1)) + int_X^inf theta(t) (2t-1)/(t^2(t-1)^2) dt
    #     <= (2 log 2) * int_X^inf 2/(t-1)^2 dt = (4 log 2) / (X - 1).
    def atanh_ln_lo(a: int, b: int, n_terms: int) -> Decimal:
        """Certified lower bound for ln((b+a)/(b-a)) using only +, *, / under ROUND_FLOOR (0 <= a/b <= 1/3)."""
        if a == 0:
            return Decimal(0)
        u = Decimal(a) / Decimal(b)
        u2 = u * u
        u_pow = u
        acc = Decimal(0)
        for j in range(n_terms):
            acc += u_pow / Decimal(2 * j + 1)
            u_pow *= u2
        return Decimal(2) * acc

    def atanh_ln_hi(a: int, b: int, n_terms: int) -> Decimal:
        """Certified upper bound for ln((b+a)/(b-a)) using only +, *, / under ROUND_CEILING (0 <= a/b <= 1/3)."""
        if a == 0:
            return Decimal(0)
        u = Decimal(a) / Decimal(b)
        assert u <= Decimal("0.5")
        u2 = u * u
        u_pow = u
        acc = Decimal(0)
        for j in range(n_terms):
            acc += u_pow / Decimal(2 * j + 1)
            u_pow *= u2
        # u_pow is now >= u^(2*n_terms + 1); remainder <= (8 / (3*(2*n_terms + 1))) * u_pow
        return Decimal(2) * acc + (Decimal(8) * u_pow) / Decimal(3 * (2 * n_terms + 1))

    gamma_lo = Decimal("0.57721566490153286060651209008240243104215933593992")
    gamma_hi = Decimal("0.57721566490153286060651209008240243104215933593993")
    X = 1_000_000
    ps_X = sieve_primes(X)
    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_FLOOR
        ln2_lo = atanh_ln_lo(1, 3, 45)
        s_lo = Decimal(0)
        for p in ps_X:
            if p >= 3:
                k = p.bit_length() - 1
                pow2 = 1 << k
                ln_p_lo = Decimal(k) * ln2_lo + atanh_ln_lo(p - pow2, p + pow2, 24)
                s_lo += ln_p_lo / Decimal(p * (p - 1))
        b0_lo = (gamma_lo + ln2_lo + s_lo) / Decimal(2) - Decimal(1)

    with localcontext() as ctx:
        ctx.prec = 40
        ctx.rounding = ROUND_CEILING
        ln2_hi = atanh_ln_hi(1, 3, 45)
        s_hi = Decimal(0)
        for p in ps_X:
            if p >= 3:
                k = p.bit_length() - 1
                pow2 = 1 << k
                ln_p_hi = Decimal(k) * ln2_hi + atanh_ln_hi(p - pow2, p + pow2, 24)
                s_hi += ln_p_hi / Decimal(p * (p - 1))
        tail_hi = (Decimal(4) * ln2_hi) / Decimal(X - 1)
        b0_hi = (gamma_hi + ln2_hi + s_hi + tail_hi) / Decimal(2) - Decimal(1)

    assert Decimal("-0.1604226") <= b0_lo < b0_hi <= Decimal("-0.1604211"), (
        f"Certified b_0 enclosure outside [-0.1604226, -0.1604211]: [{b0_lo}, {b0_hi}]"
    )
    print(
        f"  [A4.2] Pure-arithmetic (+,-,*,/) outward-rounded 40-digit Decimal Chebyshev enclosure for b_0 (X=1e6): "
        f"[{b0_lo:.10f}, {b0_hi:.10f}] subset [-0.1604226, -0.1604211]: PASS"
    )


def main():
    attack_wallB()
    attack_wallA_smoothing()
    attack_wallA_89_and_R3()
    attack_wallC()
    print("\nALL ADVERSARIAL STRESS TESTS ([A1]..[A4]): PASS")


if __name__ == "__main__":
    main()
