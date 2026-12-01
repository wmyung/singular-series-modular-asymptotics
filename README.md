# Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions

**Author:** Woojae Myung, MD, PhD
**Affiliation:** Department of Neuropsychiatry, Seoul National University Bundang Hospital, 82 Gumi-ro, 173beon-gil, Bundang-gu, Seongnam 13620, Republic of Korea
**Contact:** `wmyung@snu.ac.kr` · Tel: +82-31-787-7430

---

## Overview

This archive contains the preprint manuscript, reproducible C/Python verification and interval-certification programs, and a partial **Lean 4 (`v4.20.0`, Mathlib)** machine-checked formalization for:

> **Dirichlet $L$-Function Asymptotics for Conditional Higher-Order Singular Series, Pointwise Cumulant Cancellation, and Certified Cross-Prime Modular Inversions**

### Main Results

1. **Unconditional Residue-Class Asymptotic for $\Sigma_3(h)$ (Theorem 2.2):**
   For every even modulus $M \ge 2$, every even residue $r \pmod M$, every $\varepsilon > 0$, and all $X \ge r_0$,
   $$\frac{1}{N(X;M,r)} \sum_{\substack{2 \le h \le X \\ h \equiv r \pmod M}} \bigl(\Sigma_3(h) - h + \log h + \gamma + \log(2\pi)\bigr) = \Delta_M^*(r) + O_{M,\varepsilon}\!\left(X^{-1/2+\varepsilon}\right),$$
   with explicit odd primitive Dirichlet-character expansion $\Delta_M^*(r)$ linking directly to the Lemke Oliver–Soundararajan prime-modulus bias function via $\Delta_{2p}^*(r) = \frac{2p}{(p-1)(p-2)} C(r; p)$ and generalizing unconditionally to arbitrary composite even moduli $M$.
2. **All Higher Orders $k = m + 2 \ge 3$ and Pointwise Cumulant Cancellation (Theorem 2.3):**
   Via an elementary divisor-sum bound $|\Sigma_3(h) - h| \ll (\log h)^2$, a closed-form $m$-dimensional discrete Fourier transform of $f_{m+2,p}(j_1,\dots,j_m; h)$ (Proposition 2.9), and the Montgomery–Vaughan orthogonality inequality (Lemma 6.1), we prove unconditionally for every fixed $m \ge 2$:
   $$m!\,\Sigma_{m+2}(h) = m\,h^{m-1}\Sigma_3(h) - (m-1)h^m + \binom{m}{2}h^{m-2}R_2(h) + O_{m,\varepsilon}\!\left(h^{m-3/2+\varepsilon}\right),$$
   exact cancellation of the $O(h^{m-1})$ modular bias in the conditional cumulant $m!\,\Sigma_{m+2}(h) - \Sigma_3(h)^m$, and the unconditional residue-class asymptotic $\binom{m}{2} - \binom{m+1}{2}(\gamma + \log(2\pi)) + m\,\Delta_M^*(r) + O_{m,M,\varepsilon}(X^{-1/2+\varepsilon})$ for all $m \ge 1$.
3. **Certified Cross-Prime Rank Inversions (Corollary 2.6):**
   Using 60-digit directed-rounding interval arithmetic (`code/certify_corollary23.py`), we certify the strict rank inversions modulo $10$ ($2 > 6 > 0 > 4 > 8$), modulo $14$ ($6 > 2 > 4 > 0 > 10 > 12 > 8$, driven by exact $q=3$ vanishing for $(\cdot/7)$), and all $15$ even classes modulo $30$ (governed by the $\mathbb{Q}(\sqrt{-15})$ Kronecker symbol, $h(-15) = 2$, $c_{15} \in [0.411748, 0.411765]$).
4. **Unconditional Effective Two-Sided Extremal Primorial Bounds, Resonance Structure, & Pointwise Unboundedness (Theorem 2.10, Proposition 2.8(3), Section 8):**
   Progressing from a single-prime sine-wave product measure (Subsection 8.1, $\Omega(\log\log p_k)$), a single-scale band-limited dilated Fejér product measure (Subsection 8.2, $\Omega((\log\log p_k)(\log\log\log p_k))$), multi-block CRT frequency counting (Subsection 8.3, $\liminf \max_r \Delta_{P_k}^*(r)/(\log\log p_k)^2 \ge e^\gamma/2$), and a physical-law CRT Bernoulli thinning bound ($\gg \frac{\log x(\log\log\log x)^2}{(\log\log x)^3}$), **Theorem 2.10(5)** (Subsection 8.5) establishes unconditionally and **100% effectively** (without complex logarithms or Siegel–Walfisz, via transfer-operator Neumann inversion, large-conductor Rankin tail, zero-log $|L_z(1,\chi)/L(1+1/\log z,\chi)|$ control, and the $z$-smooth multiplicative large sieve) along primorials $P_x = \prod_{p \le x} p$, together with a **completely self-contained sub-quadratic uniform upper bound** (via Proposition 9.4, Vaaler approximation, exact finite sawtooth DFT / Weil complete Kloosterman sums, Raabe's identity, and Jensen concavity):
   $$(e^\gamma - o(1))\frac{(\log x)\log\log\log x}{\log\log x} \le \max_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) = -\min_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) \ll (\log(2x))^{5/3}(\log\log(3x))^{10/3},$$
   yielding two-sided pointwise unboundedness $\limsup_{2 \mid h} R(h) = +\infty$, $\liminf_{2 \mid h} R(h) = -\infty$ and $(e^\gamma - o(1))\frac{(\log p_k)\log\log\log p_k}{\log\log p_k}$ divergence of the Channel-2 secondary oscillation, together with an explicit GCD divisor-sum resonator commuting identically with every external-prime transfer operator $T_q$ (Proposition 2.8(3)) and an exact finite cotangent criterion for $\Delta_{P_x}^*(2) \sim e^\gamma\log x$. Moreover, **Theorem 2.10(4)** (Subsection 8.4) establishes the exact single-prime additive diagonal ceiling $\sup_t |S_Q(t)| = \frac{\pi Q}{2\varphi(Q)}$, the uniform composite-conductor first sine asymptotic $h_d(t) = \frac{2}{\pi t}\frac{d}{\varphi(d)^2} + O_\varepsilon((1+t)d^{-13/12+\varepsilon})$ summing over $1 < d \mid P_k/2$ to $\sim \frac{e^\gamma}{\pi}\prod_{p \ge 3}(1 + \frac{1}{p(p-1)})\log p_k$, and fixed congruence-class divergence yielding an explicit profinite sequence $r_k \to 2$ with $\Delta_{P_k}^*(r_k) \to +\infty$.
5. **Exact 2D Shifted-Divisor Reciprocity, Self-Contained Short Kloosterman Bound Beyond $4/3$, Stretched-Exponential Tail / All-Order Moments, & Pointwise Structure (Theorem 2.11, Section 9, Subsection 10.2):**
   Combining an exact 2D shifted-divisor reciprocity identity (machine-checked in Lean 4) with Vaaler polynomials, a unified Möbius–Dirichlet $\sigma = 1/\log\log m$ Rankin sieve, incomplete Weil bounds, van der Corput/Vinogradov estimates, outer coprime-density cancellation in $T_2(m)$ (matching $T_1^{\mathrm{ext}}(m)$), and a **completely self-contained arbitrary-modulus short Kloosterman sum bound** (Proposition 9.4, proved via an elementary 2D congruence-lattice packing lemma after Bourgain–Garaev 2014 and the arithmetic large sieve), we break past the $4/3$ barrier unconditionally for every even $h \ge 4$:
   $$\Sigma_3(h) = h + O\!\left((\log h)^{10/9}(\log\log h)^{35/9}\right).$$
   In addition, **Theorem 2.11(3)** (Subsection 10.2) establishes the **lossless stretched-exponential tail** and **uniform all-order moments**
   $$\frac{1}{X}\,\#\bigl\{2 \le m \le X : |R(2m)| > V\bigr\} \le C\,e^{-c\sqrt{V}}, \qquad \left(\frac{1}{X}\sum_{2 \le m \le X} |R(2m)|^{2k}\right)^{1/(2k)} \le C k^2,$$
   yielding $\Sigma_3(h) = h - \log h + O(\psi(h))$ on a relative-density-$1$ subset of every fixed even residue class for **every** $\psi(h) \to \infty$ (without requiring monotonicity), while **Theorem 2.11(4)** establishes the pointwise structure decomposition $\Sigma_3(h) = h - \log h - \mathcal{C}(m) + O((\log h)^{2/3}(\log\log h)^{4/3})$ and a conditional pointwise isolation corollary ($\kappa \in [\frac{1}{5}, 1) \implies$ exponent $\frac{2}{3}(1+\kappa)$, hence $o(\log h)$ whenever $\kappa < \frac{1}{2}$).
6. **Unconditional Sub-Polynomial Short-Interval Asymptotic & Sieve/Prime Transfer Bridges (Theorems 2.12–2.13, Remark 2.14, Section 10):**
   - **Theorem 2.12 (Sub-polynomial short-interval asymptotic):** Breaks the $Y \gg X^{1/2+\varepsilon}$ averaging barrier of Theorem 2.2 down to sub-polynomial windows $\exp(C_*(\log X)^{2/3}(\log\log X)^{1/3}) \le Y \le X$ ($C_* := 2(3000/c)^{1/3}$), unconditionally extracting $-\log h - \gamma - \log(2\pi) + \Delta_M^*(r) + O_M((\log X)^{-1})$ for $\Sigma_3(h)$ and all higher $\Sigma_{m+2}(h)$ ($m \ge 2$) via an exact 6-term decomposition, term-by-term congruence averaging, Raabe's distribution identity, and block-constancy bootstrap.
   - **Theorem 2.13 (Actual $z$-rough integers & conditional actual-prime transfer):** Part (1) transfers the singular-series theorems **unconditionally** via a self-contained Brun pure sieve (Bonferroni inequalities machine-checked in Lean 4) to empirical conditional factorial moments $\mathcal{M}_m^{(z)}(X; h)$ of **actual $z$-rough integers** $\{n \le X : (n, P(z)) = 1\}$ up to $z = \exp(\frac{1}{2}\sqrt{\log X})$ (with error $O_m(\exp(-\frac{1}{5}\sqrt{\log X}))$ for $2 \le h \le \exp(\frac{1}{10 m}\sqrt{\log X})$) and across the general range $H^m(\log X)^2 \le z \le X^{1/(30(m+2)(\log H + \log\log X))}$ (error $O_m((\log X)^{-1})$). Part (2) transfers all theorems **conditionally** under the Uniform Hardy–Littlewood $k$-tuple conjecture ($k \in \{2, m + 2\}$) to both von Mangoldt prime-power weighted moments $\mathcal{M}_m^{\Lambda}(X; h)$ and strictly-prime moments $\mathcal{M}_m^{\mathrm{prime}}(X; h)$ across $2 \le h \le X^{\delta/(m+2)}$ (Remark 2.14 records the circle-method scale obstruction against unconditional actual-prime extraction).
7. **Four-Point 3D Harmonic Structure, Complete Resolution of $\mathcal{R}_0(s)$, Endpoint Covariance Reduction, & Unconditional Leading Nonlinear $D_2 - R_2$ Law (Section 7):**
   Unconditionally establishes the all-order Dirichlet-character expansion of $f_{m+2,p}$, the exact 6-case 3D joint additive DFT & 15-term $\Pi_4$ Möbius expansion of $g_p$, the Universal Factorization Identity, twisted Channel-2 factorization, exact closed-form marginals, a finite 3D inclusion–exclusion kernel identity for $E_2(2m)$, the unconditional 3-channel global Laplace singularity $\bigl(\frac{3}{4}+\frac{3}{4}+\frac{1}{2}\bigr)(\log(1/s))^2/s = 2(\log(1/s))^2/s$, an unconditional $L^2$ bound for the 1D pair-sum remainder (Theorems 7.1 and 7.2), and—independently of de la Bretèche (2026)—the unconditional Channel-2 modular sign-reversal law (Theorem 7.4):
   $$\mathcal{C}_2(s; M, r) = \frac{1}{2}\,\frac{(\log(1/s))^2}{s} + \bigl(c_2 - \Delta_M^*(r)\bigr)\frac{\log(1/s)}{s} + O_M\!\left(\frac{1}{s}\right).$$
   Moreover, **Theorem 7.7** (Subsection 7.5) proves the complete additive resonance-plane bound $|P(s)| \ll s^{-1}$, exact infinite-product endpoint-channel residue reduction, and the exact finite-wheel odd variance-defect reflection law $Z_Q^-(m) = -B W_M(2m)$ with unified joint limit $-e^\gamma \Delta_{2d_0}^*(2r)$. Finally, **Theorem 7.8** (Subsection 7.6) completely resolves the 3D zero-pole remainder unconditionally to power-saving accuracy both globally and under fixed rational twists:
   $$\bigl|\mathcal{R}_{0,\perp}(1/H)\bigr| \ll_\varepsilon H^{6/7+\varepsilon}, \qquad \mathcal{R}_0(1/H) = \frac{\pi^2}{12}\,H + O\bigl(H^{1-c}\bigr), \qquad R_0(1/H; \theta) = \mathbf{1}_{\theta = 0}\,\frac{\pi^2}{12}\,H + O_d\bigl(H^{1-c}\bigr),$$
   establishes the exact endpoint covariance reduction $\mathcal{R}_0(1/H) = -\sum_{m \ge 1} z^m(S(m) - 1)E_2(2m) + O(H)$ (via Leung 2026 Lemma 3.2 and discrete second-difference cancellation), deduces—combining with de la Bretèche (2026) and $\|R\|_{2,X} \ll 1$—the unconditional leading Laplace law for the **true nonlinear conditional variance defect**
   $$\sum_{m \ge 1} z^m\bigl(D_2(2m) - R_2(2m)\bigr) = H L^2 + O\!\left(H L(\log L)^{12}\right)$$
   (and zero-class cancellation $O_d(H)$), and establishes a two-scale four-point kernel projection with extremal reflection gap $2 E_x \ge (2 e^\gamma - o(1))\frac{(\log x)\log\log\log x}{\log\log x}$, corroborating Conjecture 7.5 up to $h = 14{,}578$ and in real prime-gap data at $10^{10}$ and $10^{11}$.
8. **Partial Lean 4 Formalization (`lean/SingularSeries/`):**
   149 exported `theorem` declarations across 15 modules, verified via `lake build` and `#print axioms` with zero `sorry`, zero `admit`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`lean/README.md`](lean/README.md) for the exact scope boundary distinguishing unconditionally formalized theorems, conditional/abstract templates, and analytic proofs remaining in the LaTeX manuscript.

---

## Repository Structure

```text
.
├── paper/
│   ├── sigma3_dirichlet_asymptotics.tex   # Full LaTeX source (111 pages)
│   └── sigma3_dirichlet_asymptotics.pdf   # Compiled PDF preprint
├── lean/
│   ├── README.md                          # Exact module/theorem map & scope boundary
│   ├── lean-toolchain                     # leanprover/lean4:v4.20.0
│   ├── lakefile.toml / lake-manifest.json # Pinned Mathlib v4.20.0
│   ├── SingularSeries.lean                # Root library module
│   ├── AxiomCheck.lean                    # #print axioms audit for all 149 theorems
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
│       └── V190Bounds.lean                # 7 transfer-inverse, eigenvalue-match, concavity, outer-density, & 35/9-exponent theorems (Thm 2.10(5)(a), Thm 2.11(2))
├── code/
│   ├── Makefile                           # Builds all C verifiers
│   ├── certify_corollary23.py             # 60-digit directed-rounding interval certifier (Corollary 2.6)
│   ├── verify_sigma3_theorem.c            # Theorem 2.2 verification up to h <= 200,000
│   ├── explore_sigma4_and_extremal.c      # Theorem 2.3 (m = 2, k = 4) & primorial extremal checks
│   ├── verify_sigma5_theorem.c            # Theorem 2.3 (m = 3, k = 5) verification
│   ├── verify_scale_extension.c           # Segmented-sieve prime-gap experiments up to 1.003e12 (Section 12)
│   ├── probe_d2_exact.c                   # Truncated-Euler probe of D_2(h) - R_2(h) up to h = 14,578 (Section 7.4)
│   └── verify_effective_length_primes.py  # 3D DFT / Mobius / IE, Thm 2.10–2.13, Thm 7.7–7.8, Prop 2.8(3), m = 3 cumulants, & real-prime checks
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

### 3. Lean 4 Formalization (149 Theorems, Zero `sorry`)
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
