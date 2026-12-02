# Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions

**Author:** Woojae Myung, MD, PhD
**Affiliation:** Department of Neuropsychiatry, Seoul National University Bundang Hospital, 82 Gumi-ro, 173beon-gil, Bundang-gu, Seongnam 13620, Republic of Korea
**Contact:** `wmyung@snu.ac.kr` · Tel: +82-31-787-7430

---

## Overview

This repository archives the preprint manuscript (`v2.1.0`, 153 pages), reproducible C/Python verification and interval-certification programs, and a partial **Lean 4 (`v4.20.0`, Mathlib)** machine-checked formalization for:

> **Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions**

### Transparency & Provenance Note
- **Status:** Research preprint prepared with interactive AI assistance (Google Antigravity / Gemini, with independent read-only mathematical/code audits by OpenAI Codex CLI and Anthropic Claude Opus; see Appendix A of the manuscript). This work has **not yet undergone formal human peer review**; independent line-by-line scrutiny is warmly welcomed.
- **Credit:** The unconditional all-even $8/9$ pointwise extraction of $-\log h$ in Theorem 2.11(2) builds directly on and uniformly extends the dyadic-convolution and two-prime reciprocal-energy framework of B. Uğurdoğan (`arXiv:2611.37224v1`, 27 Nov 2026, which treated $h = 3 \cdot 2^k$), together with Y. Suzuki's (`arXiv:1811.02556v2`) Walfisz-type reciprocal exponential-sum bounds. Theorem 7.9(2) uses D. Platt's (2017) simplicity verification for $\rho_1 = \frac{1}{2} + i\gamma_1$ and the pair-Euler-product pole mechanism of Goldston–Suriajaya (2021).

### Main Results (`v2.1.0`)

1. **Unconditional Residue-Class Asymptotic for $\Sigma_3(h)$ (Theorem 2.2):**
   For every even modulus $M \ge 2$, every even residue $r \pmod M$, every $\varepsilon > 0$, and all $X \ge r_0$,
   $$\frac{1}{N(X;M,r)} \sum_{\substack{2 \le h \le X \\ h \equiv r \pmod M}} \bigl(\Sigma_3(h) - h + \log h + \gamma + \log(2\pi)\bigr) = \Delta_M^*(r) + O_{M,\varepsilon}\!\left(X^{-1/2+\varepsilon}\right),$$
   with explicit odd primitive Dirichlet-character expansion $\Delta_M^*(r)$ linking directly to the Lemke Oliver–Soundararajan prime-modulus bias function via $\Delta_{2p}^*(r) = \frac{2p}{(p-1)(p-2)} C(r; p)$ and generalizing unconditionally to arbitrary composite even moduli $M$.
2. **All Higher Orders $k = m + 2 \ge 3$, Pointwise Logarithmic Extraction, and Pointwise Cumulant Cancellation (Theorem 2.3):**
   Via an elementary divisor-sum bound $|\Sigma_3(h) - h| \ll (\log h)^2$, a closed-form $m$-dimensional discrete Fourier transform of $f_{m+2,p}(j_1,\dots,j_m; h)$ (Proposition 2.9), and the Montgomery–Vaughan orthogonality inequality (Lemma 6.1), we prove unconditionally for every fixed $m \ge 2$:
   $$m!\,\Sigma_{m+2}(h) = m\,h^{m-1}\Sigma_3(h) - (m-1)h^m + \binom{m}{2}h^{m-2}R_2(h) + O_{m,\varepsilon}\!\left(h^{m-3/2+\varepsilon}\right),$$
   yielding—combined with Theorem 2.11(2)—the **unconditional all-order pointwise logarithmic asymptotic** for every fixed $m \ge 1$ and **every even $h \ge 4$**:
   $$m!\,\Sigma_{m+2}(h) = h^m - \binom{m + 1}{2} h^{m - 1}\log h + O_m\!\left(h^{m - 1}\,(\log(3h))^{8/9}\,(1 + \log\log(3h))^B\right),$$
   exact cancellation of the $O(h^{m-1})$ modular bias in the conditional cumulant $m!\,\Sigma_{m+2}(h) - \Sigma_3(h)^m$, and the unconditional residue-class asymptotic $\binom{m}{2} - \binom{m+1}{2}(\gamma + \log(2\pi)) + m\,\Delta_M^*(r) + O_{m,M,\varepsilon}(X^{-1/2+\varepsilon})$ for all $m \ge 1$.
3. **Certified Cross-Prime Rank Inversions (Corollary 2.6):**
   Using 60-digit directed-rounding interval arithmetic (`code/certify_corollary23.py`), we certify the strict rank inversions modulo $10$ ($2 > 6 > 0 > 4 > 8$), modulo $14$ ($6 > 2 > 4 > 0 > 10 > 12 > 8$, driven by exact $q=3$ vanishing for $(\cdot/7)$), and all $15$ even classes modulo $30$ (governed by the $\mathbb{Q}(\sqrt{-15})$ Kronecker symbol, $h(-15) = 2$, $c_{15} \in [0.411748, 0.411765]$).
4. **Unconditional Effective Fixed-$r$ & $r = 2$ Primorial Resolution, Two-Sided Extremal Bounds, Transfer-Adapted Transport, & CRT Idempotent Geometry (Theorem 2.10(5)–(6), Proposition 2.8(3), Subsections 8.5–8.6):**
   - **Theorem 2.10(6) (Subsection 8.6, new in `v2.1.0`):** For every fixed even integer $r = 2 j_0 \ge 2$ (including $r = 2$), via exact 2D shifted-divisor reciprocity, small-height divisor vanishing, the multiplicative large sieve, and the $x$-smooth Euler factor $\Pi_x(\chi)$, we prove unconditionally and **100% effectively**:
     $$\Delta_{P_x}^*(2 j_0) = \frac{P_x}{\varphi(P_x)} + O_{j_0}\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right) = e^\gamma \log x + O_{j_0}\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right),$$
     settling the finite cotangent criterion $\frac{\pi}{P_x}\sum_{1 < a < P_x/2,\, (a, P_x)=1}\cot(\pi a / P_x) W_{P_x}(2\overline{a}) = O((\log x)^{1/2}(\log\log(3x))^{11/2})$, removing the $\frac{\log\log\log x}{\log\log x}$ loss from the extremal lower bound to establish
     $$e^\gamma\log x + O\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right) \le \max_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) = -\min_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) \ll (\log(2x))^{3/2}(\log\log(3x))^{1/2},$$
     and establishing exact transfer-adapted cotangent transport $(I - \frac{1}{p} U_p) T_p = I - (I - U_p)^2/(p-1)^2$, the closed new-conductor atom $V_{pM}^{\mathrm{new}}(1)$, and the exact rational CRT idempotent decomposition $W_{2N}(2u) = V_{\mathrm{bdry}}(u) + V_{\mathrm{idemp}}(u)$. (Uniformly closing the upper exponent $3/2 \to 1$ across arbitrary $r \sim P_x$ remains open.)
   - **Theorem 2.10(5) (Subsection 8.5):** Completely self-contained effective upper bound $(\log(2x))^{3/2}(\log\log(3x))^{1/2}$ via $d = ef$ Euler convergence, two-prime reciprocal energy, finite sawtooth DFT / Weil, squarefull–squarefree decomposition, and $\Phi_{1/2}$ Jensen concavity, plus two-sided pointwise unboundedness $\limsup_{2 \mid h} R(h) = +\infty$, $\liminf_{2 \mid h} R(h) = -\infty$, commuting GCD divisor-sum resonator (Proposition 2.8(3)), and exact finite rational Rota–Baxter and dual-axis signed-reciprocity identities (Remark 8.1).
5. **Unconditional All-Even `8/9` Pointwise $-\log h$ Isolation, $K_q$ Structural Suite, Endpoint Smoothing Law, Individual $R_3(b)$ Curvature, & Stretched-Exponential Tail (Theorem 2.11(1)–(7), Section 9, Subsection 10.2):**
   - **Theorem 2.11(2) & (5) (Subsection 9.3, self-contained):** Uniformly extending Uğurdoğan (2026) across arbitrary moving sets of deleted endpoint primes (including $3 \nmid h$) gives for **every even integer $h \ge 4$**:
     $$\Sigma_3(h) = h - \log h + O\!\left((\log(3h))^{8/9}\,(1 + \log\log(3h))^B\right),$$
     and for every integer $b \ge 3$ the unconditional individual discrete curvature $\frac{1}{6}(R_3(b+1) - 2 R_3(b) + R_3(b-1)) = (1 - \mathfrak{S}_2(\{0,b\}))\log b + O((\log(3b))^{8/9}(1+\log\log(3b))^{B_1})$ ($O((\log(2b))^{2/3})$ for odd $b$), proving eventual strict sign separation (positive at odd $b$, negative at even $b$).
   - **Theorem 2.11(6) (Subsection 9.4, new in `v2.1.0`):** Single-modulus $K_q$ structural suite: unconditional $(\log h)(\log\log h)$ corner upgrade (without isolating $-\log h$), exact alignment/exchange identities for $K_q(b; Y)$, generic mean-square bound $\frac{1}{\varphi(q)}\sum_{(b,q)=1} K_q(b; Y)^2 \ll q/\varphi(q)^2$, conditional $2/3$ corner refinement under uniform $K_q$ cancellation, and unconditional lower bound $\max_{(b,q)=1} |K_q(b; q)| \ge H(q) \gg (\log\log q)^2$.
   - **Theorem 2.11(7) (Subsection 9.5, new in `v2.1.0`):** Unconditional pointwise **Endpoint Smoothing Law** showing that the entire $(\log h)$ obstruction in $\Sigma_3(h)$ is localized strictly at the endpoints $y/m \to 0, 1$: for every $w \in C_c^2(0, 1)$ (or $C^3[0, 1]$ with $w(0) = w'(0) = w(1) = w'(1) = 0$) and every even $h = 2m \ge 4$,
     $$\Sigma_{3, w}(2m) := \sum_{y = 1}^{m - 1} w\!\left(\frac{y}{m}\right)\frac{\mathfrak{S}_3(\{0, 2y, 2m\})}{\mathfrak{S}_2(\{0, 2m\})} = 2m\int_0^1 w(t)\,dt + O_{w,\varepsilon}\!\left(m^{-1/8+\varepsilon}\right)$$
     (and $O_{w,\varepsilon}(m^{-1/12+\varepsilon})$ for $C^2[0,1]$ vanishing linearly at $0, 1$, with explicit $-\frac{1}{2} w'(0)$ and $+\frac{1}{2} w'(1)$ endpoint corrections for $w \in C^3[0,1]$ vanishing at $0, 1$).
   - **Theorem 2.11(1), (3), (4):** Exact 2D shifted-divisor reciprocity (Lean 4), independent single-modulus short-Kloosterman corner bound $O((\log h)^{10/9}(\log\log h)^{35/9})$ (Proposition 9.4), lossless stretched-exponential tail $X^{-1}\#\{2 \le m \le X : |R(2m)| > V\} \le C e^{-c\sqrt{V}}$, uniform all-order moments $\|R\|_{2k, X} \le C k^2$, and pointwise structure theorem.
6. **Unconditional Sub-Polynomial Short-Interval Asymptotic & Sieve/Prime Transfer Bridges (Theorems 2.12–2.13, Remark 2.14, Section 10):**
   Breaks the $Y \gg X^{1/2+\varepsilon}$ averaging barrier down to $Y \ge \exp(C_*(\log X)^{2/3}(\log\log X)^{1/3}) = X^{o(1)}$ for all $k = m + 2 \ge 3$ (Theorem 2.12), transfers unconditionally via a self-contained Brun pure sieve to actual $z$-rough integers up to $z = \exp(\frac{1}{2}\sqrt{\log X})$ (Theorem 2.13(1)), and transfers conditionally under Uniform Hardy–Littlewood to actual primes (Theorem 2.13(2)).
7. **Four-Point 3D Harmonic Structure, $\mathcal{R}_0(s)$ Resolution, Zeta-Zero $\Omega_\pm$ Oscillations, Rational Abel Twists, & Wall C Cutoff/Tail/106-Bit Audit (Section 7, Theorems 7.1–7.11, Section 11):**
   - Exact 6-case 3D DFT, 15-term $\Pi_4$ Möbius expansion, Universal Factorization Identity, finite 3D inclusion–exclusion kernel identity, Channel-2 modular sign-reversal law, finite-wheel odd reflection $Z_Q^-(m) = -B W_M(2m)$, complete power-saving resolution $\mathcal{R}_0(1/H) = \frac{\pi^2}{12} H + O(H^{1-c})$ (and fixed twists), exact endpoint covariance reduction, unconditional leading Laplace law $\sum_{m \ge 1} z^m(D_2(2m) - R_2(2m)) = H L^2 + O(H L(\log L)^{12})$, ordinary endpoint equivalence $I(t) = V(t) + \frac{1}{4} L^2 + (\frac{1}{2}\log(2\pi) - 1) L + \kappa + O(t^{1/4})$ ($\beta_0 = 2\eta + \log(2\pi) + \frac{3}{2}\log 2 - 4$), unconditional zeta-zero oscillations $J(1/H) = \Omega_\pm(H^{1/4})$ and $E(X), E_A(X) = \Omega_\pm(X^{-3/4})$, and exact two-term asymptotics for all nontrivial rational Abel twists $I_\xi(1/H)$.
   - **Theorem 7.11 (Subsection 7.8, new in `v2.1.0`):** Exact gcd-stratum averaging & 6-term prime-increment formula, untwisted Poisson cutoff reduction from $H^4$ to $H\log\log H$ with $o(\log H)$ normalized error, fixed-class tail bound $O_{M,\theta}(H^{-\theta/2})$ for $q > H^{2+\theta}$ (narrowing the unresolved intermediate window to $(\log H)^{1/10} < q \le H^{2+\theta}$), explicit low-denominator $q \le (\log H)^{1/10}$ contributions ($\frac{1}{2} H\log H\log X + b_0 H\log H$ with $b_0 = -0.160422\dots$ untwisted, and $-\Delta_M^*(r) H\log H$ in fixed classes), and exact diagonal smooth cancellation $\lambda_q\sum_{F \mid q,\, F < q} \mu(F)/F = \varphi(q)^{-2} - \mu(q)\varphi(q)^{-3}$.
   - **106-bit Wall C Curvature Audit up to $H = 2^{20}$ (Section 11, Table 3, new in `v2.1.0`):** Exact double-double + integer limb-FFT evaluation up to $H = 2^{20}$ (span $32 \cdot 2^{20}$) shows that an apparent float64 curvature spike at $H = 2^{19} \to 2^{20}$ was a pure $O(\epsilon_{\mathrm{mach}} H^2)$ catastrophic-cancellation artifact; in exact 106-bit arithmetic, $L_{\mathrm{mid}}\Phi(H)$ declines overall ($+0.03642 \to +0.02484 \to +0.02555$), $L_{\mathrm{mid}}^2\Phi(H)$ stays in $[0.280, 0.404]$ (mean $0.343$), finite-limit models outperform $\log L$ divergence on the 21-point fine grid $2^{14}\dots 2^{20}$, and the mod-$6$ odd slope reaches $-0.625152$ (tracking $-\Delta_6^*(2) \approx -0.626085$).
8. **Partial Lean 4 Formalization (`lean/SingularSeries/`):**
   **177 exported `theorem` declarations across 17 modules**, verified via `lake build` and `#print axioms` with zero `sorry`, zero `admit`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`lean/README.md`](lean/README.md) for the exact scope boundary.

---

## Repository Structure

```text
.
├── paper/
│   ├── sigma3_dirichlet_asymptotics.tex   # Full LaTeX source (153 pages)
│   └── sigma3_dirichlet_asymptotics.pdf   # Compiled PDF preprint (0 warnings, 0 overfulls)
├── lean/
│   ├── README.md                          # Exact module/theorem map & scope boundary
│   ├── lean-toolchain                     # leanprover/lean4:v4.20.0
│   ├── lakefile.toml / lake-manifest.json # Pinned Mathlib v4.20.0
│   ├── SingularSeries.lean                # Root library module
│   ├── AxiomCheck.lean                    # #print axioms audit for all 177 theorems
│   └── SingularSeries/
│       ├── HigherDFT.lean                 # Proposition 2.9(1)–(3) (incl. p = 2)
│       ├── LocalFactors.lean              # Theorem 2.1(1)–(2) (incl. p = 2 & 2D DFT) + Thm 2.1(3) E_joint/W_joint mirror
│       ├── AnalyticLemmas.lean            # Lemma 4.2(2), eq. (6.4), full Lemma 6.1 (Montgomery–Vaughan), Euler/Bernoulli
│       ├── SymmetryAndCert.lean           # Abstract Cor 2.5 / Prop 2.7 templates, analytic tail bounds, conditional Cor 2.6 rankings
│       ├── Theorem23Assembly.lean         # Conditional algebraic/finite-average assembly & binomial remainder (m >= 2)
│       ├── FourPointDFT.lean              # Theorem 7.1(1)–(5), conditional IE identity of Thm 7.2(1), Thm 7.4(1), & Thm 7.7(1) plane identity
│       ├── Unboundedness.lean             # Theorem 2.10 & Section 8.1 finite/elementary ingredients + abstract martingale_max_mono
│       ├── FrontierBounds.lean            # Thm 2.10(2b-c),(4), Prop 2.8(3), Thm 2.11 (reciprocity + lattice + 10/9), Thm 2.12–2.13, Thm 7.7(1),(3)
│       ├── WallAFinite.lean               # 5 weighted Holder / energy-moment inequalities (Section 9)
│       ├── WallABoundaries.lean           # 13 dyadic-boundary & cofactor-splitting theorems (Section 9)
│       ├── A3Moment.lean                  # 3 annealed-moment & cutoff inequalities (Theorem 2.11(3))
│       ├── PrimorialNoise.lean            # 4 CRT Bernoulli survival & shell-exponent theorems (Theorem 2.10(5))
│       ├── WallC.lean                     # 9 endpoint-centering, discrete 2nd-diff, shell-E2, & variance identities (Theorem 7.8(2))
│       ├── ChannelGap.lean                # 10 quotient-geometry, local drift vanishing, geometric-spread, & CRT theorems (Theorem 7.8(1),(2),(4))
│       ├── V190Bounds.lean                # 7 transfer-inverse, eigenvalue-match, concavity, outer-density, & 35/9-exponent theorems
│       ├── V200Bounds.lean                # 10 Wall B 3/2, Wall A all-even 8/9 restoration & C(m+1,2), & Wall C Mellin/(p-2)^4!=p^3 theorems
│       └── V210Bounds.lean                # 18 Wall B fixed-r/K4/transport, Wall A K_q & Endpoint Smoothing, & Wall C Thm 7.11/diagonal theorems
├── code/
│   ├── Makefile                           # Builds all C verifiers
│   ├── certify_corollary23.py             # 60-digit directed-rounding interval certifier (Corollary 2.6)
│   ├── verify_sigma3_theorem.c            # Theorem 2.2 verification up to h <= 200,000
│   ├── explore_sigma4_and_extremal.c      # Theorem 2.3 (m = 2, k = 4) & primorial extremal checks
│   ├── verify_sigma5_theorem.c            # Theorem 2.3 (m = 3, k = 5) verification
│   ├── verify_scale_extension.c           # Segmented-sieve prime-gap experiments up to 1.003e12 (Section 12)
│   ├── probe_d2_exact.c                   # Truncated-Euler probe of D_2(h) - R_2(h) up to h = 14,578 (Section 7.4)
│   └── verify_effective_length_primes.py  # 3D DFT / Mobius / IE, Thm 2.10–2.13, Thm 7.7–7.11, v2.1.0 [1k] identities, & real-prime checks
├── CITATION.cff
├── .zenodo.json
└── LICENSE
```

---

## Quick Verification

### 1. 60-Digit Directed-Rounding Interval Certifier (Corollary 2.6)
```bash
cd code
python3 certify_corollary23.py
```

### 2. C & Python Numerical Verifiers
```bash
cd code
make all
./verify_sigma5_theorem
./probe_d2_exact
python3 verify_effective_length_primes.py --skip-primes
```

### 3. Lean 4 Formalization (177 Theorems, Zero `sorry`)
Requires [`elan`](https://github.com/leanprover/elan) (which automatically fetches Lean `v4.20.0` from `lean-toolchain`):
```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

### 4. Recompile Manuscript PDF
```bash
cd paper
pdflatex sigma3_dirichlet_asymptotics.tex
pdflatex sigma3_dirichlet_asymptotics.tex
pdflatex sigma3_dirichlet_asymptotics.tex
```

---

## License

- **Code & Lean 4 formalization (`code/`, `lean/`):** MIT License (see `LICENSE`).
- **Preprint manuscript (`paper/`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
