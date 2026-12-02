# Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions

**Author:** Woojae Myung, MD, PhD
**Affiliation:** Department of Neuropsychiatry, Seoul National University Bundang Hospital, 82 Gumi-ro, 173beon-gil, Bundang-gu, Seongnam 13620, Republic of Korea
**Contact:** `wmyung@snu.ac.kr` · Tel: +82-31-787-7430

---

## Overview

This repository archives the preprint manuscript (`v2.0.0`, 126 pages), reproducible C/Python verification and interval-certification programs, and a partial **Lean 4 (`v4.20.0`, Mathlib)** machine-checked formalization for:

> **Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions**

### Transparency & Provenance Note
- **Status:** Research preprint prepared with interactive AI assistance (Google Antigravity / Gemini, with independent read-only mathematical/code audits by OpenAI Codex CLI and Anthropic Claude Opus; see Appendix A of the manuscript). This work has **not yet undergone formal human peer review**; independent line-by-line scrutiny is warmly welcomed.
- **Credit:** The unconditional all-even $8/9$ pointwise extraction of $-\log h$ in Theorem 2.11(2) builds directly on and uniformly extends the dyadic-convolution and two-prime reciprocal-energy framework of B. Uğurdoğan (`arXiv:2611.37224v1`, 27 Nov 2026, which treated $h = 3 \cdot 2^k$), together with Y. Suzuki's (`arXiv:1811.02556v2`) Walfisz-type reciprocal exponential-sum bounds. Theorem 7.9(2) uses D. Platt's (2017) simplicity verification for $\rho_1 = \frac{1}{2} + i\gamma_1$ and the pair-Euler-product pole mechanism of Goldston–Suriajaya (2021).

### Main Results (`v2.0.0`)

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
4. **Unconditional Effective Two-Sided Extremal Primorial Bounds (`3/2` Upper Bound!), Resonance Structure, & Pointwise Unboundedness (Theorem 2.10, Proposition 2.8(3), Section 8):**
   **Theorem 2.10(5)** (Subsection 8.5) establishes unconditionally and **100% effectively** (without complex logarithms or Siegel–Walfisz below via transfer-operator Neumann inversion and the $z$-smooth multiplicative large sieve, and completely self-contained above via $d = ef$ Euler convergence $C_f < \infty$, Lemma 9.5 two-prime reciprocal energy, finite sawtooth DFT / Weil, squarefull–squarefree decomposition, and $\Phi_{1/2}$ Jensen concavity):
   $$(e^\gamma - o(1))\frac{(\log x)\log\log\log x}{\log\log x} \le \max_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) = -\min_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) \ll (\log(2x))^{3/2}(\log\log(3x))^{1/2},$$
   yielding two-sided pointwise unboundedness $\limsup_{2 \mid h} R(h) = +\infty$, $\liminf_{2 \mid h} R(h) = -\infty$, a commuting GCD divisor-sum resonator for every external-prime transfer operator $T_q$ (Proposition 2.8(3)), an exact finite cotangent criterion for $\Delta_{P_x}^*(2) \sim e^\gamma\log x$, and (Remark 8.1) exact finite rational Rota–Baxter and dual-axis signed-reciprocity identities for $\mathcal{H}_N$ and $K_q(b, Y)$.
5. **Unconditional All-Even `8/9` Pointwise $-\log h$ Isolation, Individual $R_3(b)$ Discrete Curvature, Single-Modulus `10/9` Bound, Stretched-Exponential Tail / Moments, & Pointwise Structure (Theorem 2.11, Section 9, Subsection 10.2):**
   - **Theorem 2.11(2) (Subsection 9.3, self-contained):** Uniformly extending Uğurdoğan (2026) across arbitrary moving sets of deleted endpoint primes (including $3 \nmid h$) with moving $\theta = \min(1/4, 1/(1 + \log L_0))$, general two-prime energy (Lemma 9.5), fixed-product second moment, and exact $p = 3$ restoration ($3 \mid m$ and $3 \nmid m$), we prove unconditionally for **every even integer $h \ge 4$**:
     $$\Sigma_3(h) = h - \log h + O\!\left((\log(3h))^{8/9}\,(1 + \log\log(3h))^B\right).$$
   - **Theorem 2.11(5):** Unconditional individual discrete curvature of $R_3(n)$ for every integer $b \ge 3$:
     $$\frac{R_3(b + 1) - 2 R_3(b) + R_3(b - 1)}{6} = B(b) = \bigl(1 - \mathfrak{S}_2(\{0, b\})\bigr)\log b + O\!\left((\log(3b))^{8/9}\,(1 + \log\log(3b))^{B_1}\right)$$
     ($O((\log(2b))^{2/3})$ for odd $b$), proving that $R_3(b + 1) - 2 R_3(b) + R_3(b - 1)$ is eventually strictly positive at every odd $b$ and strictly negative at every even $b$ (via $2 C_2 > 4/\pi > 1$).
   - **Theorem 2.11(1), (3), (4):** Exact 2D shifted-divisor reciprocity (Lean 4), our independent single-modulus short-Kloosterman corner bound $|\mathcal{C}(m)| \ll (\log h)^{10/9}(\log\log h)^{35/9}$ (Proposition 9.4), the lossless stretched-exponential tail $X^{-1}\#\{2 \le m \le X : |R(2m)| > V\} \le C e^{-c\sqrt{V}}$ and uniform all-order moments $\|R\|_{2k, X} \le C k^2$ (giving density-1 $\Sigma_3(h) = h - \log h + O(\psi(h))$ for every $\psi(h) \to \infty$), and the pointwise structure theorem $\Sigma_3(h) = h - \log h - \mathcal{C}(m) + O((\log h)^{2/3}(\log\log h)^{4/3})$.
6. **Unconditional Sub-Polynomial Short-Interval Asymptotic & Sieve/Prime Transfer Bridges (Theorems 2.12–2.13, Remark 2.14, Section 10):**
   Breaks the $Y \gg X^{1/2+\varepsilon}$ averaging barrier down to $Y \ge \exp(C_*(\log X)^{2/3}(\log\log X)^{1/3}) = X^{o(1)}$ for all $k = m + 2 \ge 3$ (Theorem 2.12), transfers unconditionally via a self-contained Brun pure sieve to actual $z$-rough integers up to $z = \exp(\frac{1}{2}\sqrt{\log X})$ (Theorem 2.13(1)), and transfers conditionally under Uniform Hardy–Littlewood to actual primes (Theorem 2.13(2)).
7. **Four-Point 3D Harmonic Structure, Complete Resolution of $\mathcal{R}_0(s)$, Ordinary Endpoint Equivalence, Unconditional Zeta-Zero $\Omega_\pm$ Oscillations, & Rational Abel Twists (Section 7, Theorems 7.1–7.9):**
   - Exact 6-case 3D DFT, 15-term $\Pi_4$ Möbius expansion, Universal Factorization Identity, finite 3D inclusion–exclusion kernel identity, Channel-2 modular sign-reversal law $\mathcal{C}_2(s; M, r) = \frac{1}{2}(\log(1/s))^2/s + (c_2 - \Delta_M^*(r))\log(1/s)/s + O_M(1/s)$, finite-wheel odd reflection $Z_Q^-(m) = -B W_M(2m)$, complete power-saving resolution $\mathcal{R}_0(1/H) = \frac{\pi^2}{12} H + O(H^{1-c})$ (and fixed twists $R_0(1/H; \theta) = \mathbf{1}_{\theta=0}\frac{\pi^2}{12} H + O_d(H^{1-c})$), exact endpoint covariance reduction, and the unconditional leading Laplace law $\sum_{m \ge 1} z^m(D_2(2m) - R_2(2m)) = H L^2 + O(H L(\log L)^{12})$.
   - **Theorem 7.9 (Subsection 7.7, self-contained):**
     - *Ordinary endpoint equivalence:* $I(t) = V(t) + \frac{1}{4} L^2 + (\frac{1}{2}\log(2\pi) - 1) L + \kappa + O(t^{1/4})$, showing an $H\log H$ coefficient in $\mathcal{C}_1(1/H) = \mathcal{C}_3(1/H)$ exists iff $\eta := \lim_{t \downarrow 0}(V(t) - L^2/8)/L$ exists, equaling $2\eta + \log(2\pi) + \frac{3}{2}\log 2 - 4$.
     - *Unconditional zeta-zero oscillations:* $J(1/H) = \Omega_\pm(H^{1/4})$, $J(1/H) \ll H^{1/2}\exp(-c_1\log H/\log\log H)$ ($O_\varepsilon(H^{1/4+\varepsilon})$ under RH), persistence against primorial biases $y \le (\frac{1}{4} - \delta)\log H$, and sharp/Abel ordinary harmonic sums $E(X), E_A(X) = O_\varepsilon(X^{-1/2+\varepsilon})$ AND $\Omega_\pm(X^{-3/4})$.
     - *All nontrivial rational Abel twists:* Exact both-coefficient asymptotic $I_\xi(1/H) = -\mu_\xi H\log H + [\nu_\xi + (1 - \log(2\pi) - \frac{2\xi}{1 - \xi})\mu_\xi] H + O_{q, \varepsilon}(H^{1/2+\varepsilon})$ (in particular $I_{-1}(1/H) = -H\log H + (2 - \log(2\pi)) H + O_\varepsilon(H^{1/2+\varepsilon})$) and exact finite reconstruction of $\kappa_{D, 1}\Delta_{2D}^*(2)$.
     - *Exact $q$-renormalization & empirical caution on $\eta$ (Remark 7.10 & Section 11):* Exact $q$-renormalization identity for Poisson kernels $(e_2(P_z), e_3(P_z))$ and a 7-octave dyadic curvature audit ($H = 2^{12}$ to $2^{19}$) showing persistent curvature $+0.0345 \pm 0.002$ cautioning against premature extrapolation of $\eta$.
8. **Partial Lean 4 Formalization (`lean/SingularSeries/`):**
   **159 exported `theorem` declarations across 16 modules**, verified via `lake build` and `#print axioms` with zero `sorry`, zero `admit`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`lean/README.md`](lean/README.md) for the exact scope boundary.

---

## Repository Structure

```text
.
├── paper/
│   ├── sigma3_dirichlet_asymptotics.tex   # Full LaTeX source (126 pages)
│   └── sigma3_dirichlet_asymptotics.pdf   # Compiled PDF preprint (0 warnings, 0 overfulls)
├── lean/
│   ├── README.md                          # Exact module/theorem map & scope boundary
│   ├── lean-toolchain                     # leanprover/lean4:v4.20.0
│   ├── lakefile.toml / lake-manifest.json # Pinned Mathlib v4.20.0
│   ├── SingularSeries.lean                # Root library module
│   ├── AxiomCheck.lean                    # #print axioms audit for all 159 theorems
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
│       └── V200Bounds.lean                # 10 Wall B 3/2, Wall A all-even 8/9 restoration & C(m+1,2), & Wall C Mellin/(p-2)^4!=p^3 theorems
├── code/
│   ├── Makefile                           # Builds all C verifiers
│   ├── certify_corollary23.py             # 60-digit directed-rounding interval certifier (Corollary 2.6)
│   ├── verify_sigma3_theorem.c            # Theorem 2.2 verification up to h <= 200,000
│   ├── explore_sigma4_and_extremal.c      # Theorem 2.3 (m = 2, k = 4) & primorial extremal checks
│   ├── verify_sigma5_theorem.c            # Theorem 2.3 (m = 3, k = 5) verification
│   ├── verify_scale_extension.c           # Segmented-sieve prime-gap experiments up to 1.003e12 (Section 12)
│   ├── probe_d2_exact.c                   # Truncated-Euler probe of D_2(h) - R_2(h) up to h = 14,578 (Section 7.4)
│   └── verify_effective_length_primes.py  # 3D DFT / Mobius / IE, Thm 2.10–2.13, Thm 7.7–7.9, v2.0.0 [1j] identities, & real-prime checks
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

### 3. Lean 4 Formalization (159 Theorems, Zero `sorry`)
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
