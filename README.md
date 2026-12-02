# Dirichlet $L$-Function Asymptotics and Modular Biases for Conditional Singular Series

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24746542.svg)](https://doi.org/10.5281/zenodo.24746542)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24746541.svg)](https://doi.org/10.5281/zenodo.24746541)

**Author:** Woojae Myung  
**Affiliation:** Department of Neuropsychiatry, Seoul National University Bundang Hospital, 82 Gumi-ro, 173beon-gil, Bundang-gu, Seongnam 13620, Republic of Korea  
**Contact:** `wmyung@snu.ac.kr`  
**Version:** `v2.3.1` · **Zenodo DOI:** [`10.5281/zenodo.24746542`](https://doi.org/10.5281/zenodo.24746542) (all versions: [`10.5281/zenodo.24746541`](https://doi.org/10.5281/zenodo.24746541))  
**Preprint PDF:** [`paper/sigma3_dirichlet_asymptotics.pdf`](paper/sigma3_dirichlet_asymptotics.pdf) (151 pages) · **Plain-Language Guide (EN / 한국어):** [`EXPLAINER.md`](EXPLAINER.md)

---

> [!NOTE]
> ### Author's Note: Non-Specialist Background, AI Collaboration, and Invitation to Mathematicians
>
> **Who wrote this.** I am a psychiatry researcher, not a specialist in analytic number theory. This repository is an open-research inquiry: working carefully with AI tools, formal verification, and interval arithmetic, I set out to explore the fine structure of Hardy–Littlewood singular-series averages and share every proof, script, and limitation transparently.
>
> **How it was made.** The manuscript, C/Python code, and Lean 4 formalization were developed in an interactive multi-agent AI workflow under my direction—orchestrated with Google Gemini / Antigravity, with independent read-only adversarial review passes by OpenAI Codex and Anthropic Claude models (see Appendix A of the manuscript). I take sole responsibility for every mathematical statement, citation, and line of code.
>
> **What has been checked, and what has not.**
> - *Formally checked in Lean 4:* **194 exported `theorem` declarations across 18 modules** (`v4.20.0`, Mathlib `v4.20.0`), with zero `sorry`, zero `admit`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). These cover finite algebraic, $m$-D/2D/3D DFT, Montgomery–Vaughan, Abel summation, Weyl–van der Corput $A$-process, Kuzmin–Landau, $q = 2$ van der Corput, 2D reciprocity, combinatorial, and conditional assembly-template steps. **The infinite analytic arguments** (Euler products, contour shifts, higher van der Corput/sieve estimates) are **not** formalized in Lean; see [`lean/README.md`](lean/README.md) for the exact scope boundary.
> - *Checked by computer outside Lean:* 60-digit directed-rounding interval arithmetic certifies the strict modular rank inversions in Corollary 2.6 (`code/certify_corollary23.py`), and 40-digit pure-arithmetic outward rounding certifies the $b_0$ enclosure in Theorem 7.11 (`code/verify_adversarial_stress.py`). The remaining C/Python programs (including the 106-bit split-FFT audit up to $H = 2^{20}$ in Table 4) are numerical consistency checks and diagnostic explorations, not proofs.
> - *Not yet checked by human peer reviewers:* **No human analytic number theorist has independently peer-reviewed the 151-page analytic proof body.** Automated adversarial reviewers caught concrete defects during preparation (and key citations were verified directly against primary-source scans of Iwaniec–Kowalski 2004), but automated systems can share blind spots—especially in uniform implied constants, interchanges of summation/integration, and boundary truncations.
> - *Explicitly conditional (5 isolated clauses in Remark 1.1):* (1) transfer from singular series to actual primes assumes the **Uniform Hardy–Littlewood conjecture** (Theorem 2.13(2)); (2) short Kloosterman hypothesis (Theorem 2.11(4)(c)); (3) uniform $H(q)$ hypothesis (Theorem 2.11(6)(c)); (4) **Riemann Hypothesis** for one $O_\varepsilon(H^{1/4+\varepsilon})$ upper bound (Theorem 7.9(2)); and (5) the leading $(\log H)^2$ endpoint-channel asymptotics (Theorems 7.2(2), 7.8(2)–(3), and 7.9(1)) assume **R. de la Bretèche's unrefereed preprint** (`arXiv:2410.02480v2`, Théorème 1.1). All remaining theorems are proved unconditionally on the singular-series model using published references only.
>
> **Open invitation.** Mathematicians, formalization researchers, and skeptical readers are warmly invited to audit, critique, or build on any part of this work. Please report suspected errors, gaps, or unclear steps through [GitHub Issues](https://github.com/wmyung/singular-series-modular-asymptotics/issues)—a concrete pointer (theorem, equation, or line number) is the single most valuable contribution you can offer.
>
> **Scope of this archived release (`v2.3.1`).** This monograph is archived as a self-contained baseline. Subsequent follow-up proofs and extensions will be released separately as independent linked papers; nothing in `v2.3.1` depends on them.

---

## In Plain Language: What Is This Paper About?

*For a fuller intuitive walkthrough with worked small examples, FAQ, and a Korean summary (`한국어 요약`), see [`EXPLAINER.md`](EXPLAINER.md).*

Suppose two prime numbers $p$ and $p + h$ are separated by an even distance $h$ (not assumed to be consecutive). How many other primes should we expect strictly between them? The Hardy–Littlewood conjectures give an explicit prediction through **singular series**—infinite products over all primes measuring how compatible a number pattern is with divisibility by every prime $p$. Averaging these over all interior positions defines the paper's central object, $\Sigma_3(h)$, and its higher-order generalizations $\Sigma_k(h)$. These are explicit arithmetic functions: theorems about them are unconditional, whereas transferring them to actual prime pairs requires Uniform Hardy–Littlewood.

1. **A $-\log h$ dip in $\Sigma_3(h)$:** In the normalized singular-series average $\Sigma_3(h)$, fixing the two endpoints $0$ and $h$ subtracts $\log h$: $\Sigma_3(h) = h - \log h + O((\log(3h))^{8/9}(1 + \log\log(3h))^B)$ for every even $h \ge 4$, proved unconditionally from published references (Theorem 2.11(2)). Heuristically—and conditionally on Uniform Hardy–Littlewood—dividing by $\log x$ corresponds to a reduction of roughly $(\log h)/\log x$ in expected interior primes.
2. **Modular biases and certified rank inversions (Figure 1):** Averaged over even distances $h \equiv r \pmod M$, the remainder settles to an explicit odd-character bias $\Delta_M^*(r)$ built from Dirichlet $L$-functions $L(0,\chi)\,L(1,\chi)$ and cross-prime Euler products. Interference between different primes inverts naive single-prime rankings—certified by 60-digit interval arithmetic modulo $10$ ($2 > 6 > 0 > 4 > 8$), modulo $14$ ($6 > 2 > 4 > 0 > 10 > 12 > 8$, triggered by exact $q = 3$ vanishing for $(\cdot/7)$), and modulo $30$.
3. **The Endpoint Smoothing Law (Figure 2):** Both the $-\log h$ dip and the $O(1)$ asymptotic residue-class bias come *solely* from the sharp cutoff at the two ends of $[0, h]$. Weighting interior points by a smooth profile $w(j/h)$ that vanishes together with its derivative at $0$ and $1$ removes both terms from the asymptotic expansion, leaving an explicit main term plus a decaying remainder $O_{w,\varepsilon}(h^{-1/8+\varepsilon})$ (Theorem 2.11(7)).
4. **Higher orders, sign reversal, and growth:** For $k \ge 4$, the $O(h^{m-1})$ modular bias cancels identically in the natural cumulants (Theorem 2.3); in a variance-level four-point quantity (Channel-2), the bias returns with its **sign reversed** ($-\Delta_M^*(r)$, Theorem 7.4); and along primorial moduli $P_x = \prod_{p \le x} p$, the maximal bias grows unboundedly at least like $e^\gamma \log x$ (Theorem 2.10).

![Figure 1: Certified Modular Rank Inversions](figures/fig1_modular_rank_inversions.svg)
*Figure 1. Certified residue-class biases $\Delta_M^*(r)$ for $M = 10$ and $M = 14$ (Corollary 2.6, 60-digit outward-rounded interval arithmetic). Modulo $10$ yields $2 > 6 > 0 > 4 > 8$ (gap/error $\ge 4{,}030\times$); modulo $14$ yields the inverted ranking $6 > 2 > 4 > 0 > 10 > 12 > 8$ (gap/error $\ge 845\times$), driven by exact $q = 3$ Euler-factor vanishing for $(\cdot/7)$.*

![Figure 2: Pointwise -log h Defect and Endpoint Smoothing Law](figures/fig2_sigma3_defect_and_smoothing.svg)
*Figure 2. Left: float64 numerical evaluation of the sharp-window defect $\Sigma_3(h) - h$ for even $h \in [20, 20{,}000]$, tracking $-\log h - (\gamma + \log(2\pi))$ and splitting into three $h \bmod 6$ bands ($\pm \Delta_6^*(2) = \pm 0.6261$). Right: smooth-window residual $\Sigma_3^w(h) - (h - 2.5)$ for $w(t) = 30 t^2(1-t)^2$ (teal dots) decaying toward $0$ as predicted by the Endpoint Smoothing Law (Theorem 2.11(7)), contrasted against raw $R(h)$ (faint dots).*

![Figure 3: Architecture and Honest Verification Map](figures/fig3_verification_and_scope_map.svg)
*Figure 3. Architecture and verification scope map of `v2.3.1`, separating unconditional results on the singular-series model, machine-checked Lean 4 / interval / numerical components, human peer-review status, and the five explicitly isolated conditional clauses of Remark 1.1.*

---

## Technical Summary of Main Results (`v2.3.1`)

1. **Residue-Class Asymptotic for $\Sigma_3(h)$ and Certified Rank Inversions (Theorem 2.2, Corollary 2.6):**
   For every even modulus $M \ge 2$, every even residue $r \pmod M$, every $\varepsilon > 0$, and all $X \ge r_0$,
   $$\frac{1}{N(X;M,r)} \sum_{\substack{2 \le h \le X \\ h \equiv r \pmod M}} \bigl(\Sigma_3(h) - h + \log h + \gamma + \log(2\pi)\bigr) = \Delta_M^*(r) + O_{M,\varepsilon}\!\left(X^{-1/2+\varepsilon}\right),$$
   with an explicit odd primitive Dirichlet-character expansion $\Delta_M^*(r)$ satisfying $\Delta_{2p}^*(r) = \frac{2p}{(p-1)(p-2)} C(r; p)$ for odd primes $p$ ($p \nmid r$, Lemke Oliver–Soundararajan) and extending to composite even moduli $M$. Using 60-digit directed-rounding interval arithmetic (`code/certify_corollary23.py`), we certify strict rank inversions modulo $10$ ($2 > 6 > 0 > 4 > 8$), modulo $14$ ($6 > 2 > 4 > 0 > 10 > 12 > 8$, driven by exact $q=3$ vanishing for $(\cdot/7)$), and all $15$ even classes modulo $30$ (governed by the $\mathbb{Q}(\sqrt{-15})$ Kronecker symbol, $h(-15) = 2$, $c_{15} \in [0.411748, 0.411765]$).
2. **Higher Orders $k = m + 2 \ge 3$ and Pointwise Cumulant Cancellation (Theorem 2.3):**
   Using $|\Sigma_3(h) - h| \ll (\log h)^2$, a closed-form $m$-dimensional DFT of $f_{m+2,p}(j_1,\dots,j_m; h)$ (Proposition 2.9), and the Montgomery–Vaughan orthogonality inequality (Lemma 6.1), we prove for every fixed $m \ge 2$:
   $$m!\,\Sigma_{m+2}(h) = m\,h^{m-1}\Sigma_3(h) - (m-1)h^m + \binom{m}{2}h^{m-2}R_2(h) + O_{m,\varepsilon}\!\left(h^{m-3/2+\varepsilon}\right).$$
   Combined with Theorem 2.11(2), this yields the pointwise asymptotic for every fixed $m \ge 1$ and every even $h \ge 4$:
   $$m!\,\Sigma_{m+2}(h) = h^m - \binom{m + 1}{2} h^{m - 1}\log h + O_m\!\left(h^{m - 1}\,(\log(3h))^{8/9}\,(1 + \log\log(3h))^B\right),$$
   cancellation of the $O(h^{m-1})$ modular bias in the conditional cumulant $m!\,\Sigma_{m+2}(h) - \Sigma_3(h)^m$, and the residue-class asymptotic $\binom{m}{2} - \binom{m+1}{2}(\gamma + \log(2\pi)) + m\,\Delta_M^*(r) + O_{m,M,\varepsilon}(X^{-1/2+\varepsilon})$.
3. **Effective Primorial Extremal Growth, Fixed-$r$ Asymptotic, Transfer Transport, and CRT Idempotents (Theorem 2.10, Subsections 8.1–8.6):**
   - For every fixed even integer $r = 2 j_0 \ge 2$ (including $r = 2$), with completely effective implied constants (Theorem 2.10(6)):
     $$\Delta_{P_x}^*(2 j_0) = \frac{P_x}{\varphi(P_x)} + O_{j_0}\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right) = e^\gamma \log x + O_{j_0}\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right),$$
     resolving the finite cotangent cancellation criterion at $r = 2$ and establishing the two-sided effective primorial bounds
     $$e^\gamma\log x + O\!\left((\log x)^{1/2}(\log\log(3x))^{11/2}\right) \le \max_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) = -\min_{\substack{0 \le r < P_x \\ 2 \mid r}} \Delta_{P_x}^*(r) \ll (\log(2x))^{3/2}(\log\log(3x))^{1/2},$$
     together with exact transfer-adapted cotangent transport $(I - \frac{1}{p} U_p) T_p = I - (I - U_p)^2/(p-1)^2$, the closed new-conductor atom $V_{pM}^{\mathrm{new}}(1)$, and the exact rational CRT idempotent decomposition $W_{2N}(2u) = V_{\mathrm{bdry}}(u) + V_{\mathrm{idemp}}(u)$. (Closing the uniform upper exponent $3/2 \to 1$ across arbitrary $r \sim P_x$ remains open.)
   - Two-sided pointwise unboundedness $\limsup_{2 \mid h} R(h) = +\infty$, $\liminf_{2 \mid h} R(h) = -\infty$, commuting GCD divisor-sum resonator, and exact finite rational Rota–Baxter and dual-axis signed-reciprocity identities.
4. **Pointwise $8/9$ Asymptotic, $K_q$ Structural Estimates, Endpoint Smoothing Law, Stretched-Exponential Tail, Short-Interval Averages, and Sieve Transfer (Theorems 2.11–2.13, Sections 9–10):**
   - **Theorem 2.11(2) & (5):** For every even integer $h \ge 4$, $\Sigma_3(h) = h - \log h + O((\log(3h))^{8/9}(1 + \log\log(3h))^B)$ (adapting and uniformly extending Uğurdoğan `arXiv:2611.37224v1` via a self-contained proof in Subsection 9.3 using only published references: Iwaniec–Kowalski 2004, Duke–Friedlander–Iwaniec 1997, Karatsuba 1971, Kuipers–Niederreiter 1974), and for every integer $b \ge 3$ the discrete second difference $\frac{1}{6}(R_3(b+1) - 2 R_3(b) + R_3(b-1)) = B(b) = (1 - \mathfrak{S}_2(\{0,b\}))\log b + O((\log(3b))^{8/9}(1+\log\log(3b))^{B_1})$ ($O((\log(2b))^{2/3})$ for odd $b$), proving eventual strict sign separation (positive at odd $b$, negative at even $b$).
   - **Theorem 2.11(6) ($K_q$ structural suite):** Independent single-modulus corner bound $|\mathcal{C}_1(m)| + |\mathcal{C}_2(m)| \ll (\log h)(\log\log h)$, exact alignment/exchange identity, $J$-generic mean-square bound $\frac{1}{\varphi(q)}\sum_{(b,q)=1} |G_J(b; Y)|^2 \le \frac{q}{\varphi(q)}(\frac{72}{J} + \frac{Y^2}{q}) + \frac{1}{2 J^2}$, conditional $2/3$ refinement under uniform $H(q)$ bounds, and unconditional lower bound $H(q) \ge (\frac{e^\gamma}{2} - O(\frac{1}{\log\log q}))\frac{\varphi(q)}{q}\log\log q$.
   - **Theorem 2.11(7) (Endpoint Smoothing Law):** For $w \in C^3([0, 1])$ with $w(0) = w(1) = w'(0) = w'(1) = 0$ and every even $h \ge 4$,
     $$\Sigma_3^w(h) = h\int_0^1 w(t)\,dt - \frac{1}{2}\int_0^1 w(t)\!\left(\frac{1}{t} + \frac{1}{1 - t}\right) dt + O_{w,\varepsilon}\!\left(h^{-1/8 + \varepsilon}\right)$$
     (and $O_{w,\varepsilon}(h^{-1/12 + \varepsilon})$ for continuous piecewise-$C^2$ weights vanishing at $0, 1$), with exact reduction $\Sigma_3^w(h) - w_{\mathrm{end}}\Sigma_3(h) = h\int_0^1(w(t) - w_{\mathrm{end}})\,dt - \frac{1}{2}\int_0^1(w(t) + w(1-t) - w(0) - w(1))\frac{dt}{t} + O_{w,\varepsilon}(h^{-1/12+\varepsilon})$ for arbitrary endpoint values ($w_{\mathrm{end}} := \frac{w(0)+w(1)}{2}$), localizing the entire $-\log h + C_{\mathrm{MS}} + R(h)$ defect to the endpoints.
   - **Theorems 2.11(1),(3),(4) & 2.12–2.13:** Exact 2D shifted-divisor reciprocity, stretched-exponential tail $X^{-1}\#\{2 \le m \le X : |R(2m)| > V\} \le C e^{-c\sqrt{V}}$ and uniform moments $\|R\|_{2k, X} \le C k^2$, sub-polynomial short-interval asymptotic down to $Y \ge \exp(C_*(\log X)^{2/3}(\log\log X)^{1/3})$, unconditional Brun-sieve transfer to $z$-rough integers up to $z = \exp(\frac{1}{2}\sqrt{\log X})$, and conditional transfer under Uniform Hardy–Littlewood to primes.
5. **Four-Point 3D Harmonic Structure, $\mathcal{R}_0(s)$, Zeta-Zero Oscillations, Rational Abel Twists, and Cutoff Reductions (Section 7, Theorems 7.1–7.11, Section 11):**
   - Exact 6-case 3D DFT, 15-term $\Pi_4$ Möbius expansion, Universal Factorization Identity, finite 3D inclusion–exclusion kernel identity, Channel-2 modular sign-reversal law, finite-wheel odd reflection $Z_Q^-(m) = -B W_M(2m)$, power-saving resolution $\mathcal{R}_0(1/H) = \frac{\pi^2}{12} H + O(H^{1-c})$ (and fixed twists), exact endpoint covariance reduction, ordinary endpoint equivalence, unconditional zeta-zero oscillations $J(1/H) = \Omega_\pm(H^{1/4})$ and $E(X), E_A(X) = \Omega_\pm(X^{-3/4})$ (using published Bloom–Kuperberg 2025, Leung 2026, Platt 2017, Goldston–Suriajaya 2021), exact two-term asymptotics for all nontrivial rational Abel twists $I_\xi(1/H)$, and leading $(\log H)^2$ Laplace asymptotics conditionally on de la Bretèche `arXiv:2410.02480v2`.
   - **Theorem 7.11:** Exact gcd-stratum averaging and 6-term prime-increment identity, untwisted Poisson cutoff reduction from $H^4$ to $H\log\log H$ with $o(\log H)$ normalized error, fixed-class tail bound $O_{M,\theta}(H^{-\theta/2})$ for $q > H^{2+\theta}$ (narrowing the unresolved intermediate window to $(\log H)^{1/10} < q \le H^{2+\theta}$), explicit low-denominator sectors $q \le (\log H)^{1/10}$ ($\frac{1}{2} H\log H\log X + b_0 H\log H$ with pure-arithmetic outward-rounded Chebyshev enclosure $b_0 \in [-0.1604226, -0.1604211]$ untwisted, and $-\Delta_M^*(r) H\log H$ in fixed classes), and exact diagonal smooth cancellation.
   - **Mixed-Precision Endpoint-Channel Curvature Audit up to $H = 2^{20}$ (Section 11, Table 4, `code/verify_wallC_106bit_audit.py`, diagnostic only):** Mixed-precision double-double ($106$-bit, $d \le 200$) + two-limb rounded-integer split-FFT evaluation (span $32 \cdot 2^{20}$, cutoff $3.4 \times 10^7$), verified against a direct $O(m^2)$ 50-digit `Decimal` evaluator across all three convolution branches. At $H = 2^{20}$, $L_{\mathrm{mid}}\Phi(H)$ decreases from its peak $+0.03642$ ($2^{17}$) to $+0.02484$ ($2^{19}$) and $+0.02555$ ($2^{20}$), $L_{\mathrm{mid}}^2\Phi(H)$ stays in $[0.280, 0.404]$, finite-limit fits achieve lower RMSE than $\log\widetilde{L}$ divergence on the 21-slope grid $2^{14}\dots 2^{20}$, and the mod-$6$ odd doubling slope reaches $-0.625152$ (close to $-\Delta_6^*(2) \approx -0.626085$).
6. **Partial Lean 4 Formalization (`lean/SingularSeries/`):**
   Machine-checked formalization of Proposition 2.9 ($m$-D DFT), Theorem 2.1 (2D DFT & mirror identities), Lemma 6.1 (complete self-contained Montgomery–Vaughan orthogonality inequality), self-contained foundations (`AnalyticFoundations.lean`: complex Abel summation, Weyl–van der Corput $A$-process, sharp Kuzmin–Landau first-derivative exponential sum bound $\cot(\pi\theta/2) \le \frac{2}{\pi\theta}$, van der Corput $q = 2$ second-derivative bound, and $R_3(n)$ discrete curvature identities), Theorem 7.1 (6-case 3D DFT & 15-term $\Pi_4$ Möbius expansion), and Theorem 2.11(1) (exact 2D shifted-divisor reciprocity), plus algebraic/finite-inequality building blocks and conditional assembly templates (**194 exported `theorem` declarations across 18 modules**, zero `sorry`, zero `admit`, standard axioms only). See [`lean/README.md`](lean/README.md) for the exact scope boundary.

---

## Repository Structure

```text
.
├── README.md                                  # Overview, Author's Note, plain-language summary, & figures
├── EXPLAINER.md                               # Standalone plain-language guide (English + 한국어 요약)
├── figures/                                   # Reproducible vector SVG explanatory figures
│   ├── fig1_modular_rank_inversions.svg       # Certified Delta_M*(r) rank inversions (M = 10, 14)
│   ├── fig2_sigma3_defect_and_smoothing.svg   # Float64 numerical Sigma_3(h) - h vs Endpoint Smoothing Law
│   └── fig3_verification_and_scope_map.svg    # Architecture & honest verification scope map
├── paper/
│   ├── sigma3_dirichlet_asymptotics.tex       # Full LaTeX source (151 pages, classical academic prose)
│   └── sigma3_dirichlet_asymptotics.pdf       # Compiled PDF preprint (0 warnings, 0 overfulls)
├── lean/
│   ├── README.md                              # Exact module/theorem map & scope boundary
│   ├── lean-toolchain                         # leanprover/lean4:v4.20.0
│   ├── lakefile.toml / lake-manifest.json     # Pinned Mathlib v4.20.0
│   ├── SingularSeries.lean                    # Root library module
│   ├── AxiomCheck.lean                        # #print axioms audit for all 194 theorems
│   └── SingularSeries/                        # 18 zero-sorry modules (194 exported theorems)
│       ├── HigherDFT.lean                     # Proposition 2.9(1)–(3) (incl. p = 2)
│       ├── LocalFactors.lean                  # Theorem 2.1(1)–(3) (2D DFT & E_joint/W_joint mirror)
│       ├── AnalyticLemmas.lean                # Lemma 4.2(2), eq. (6.3), full Lemma 6.1 (Montgomery–Vaughan)
│       ├── AnalyticFoundations.lean           # Abel summation, Weyl–vdC A-process, Kuzmin–Landau, vdC q=2, R_3
│       ├── SymmetryAndCert.lean               # Cor 2.5 / Prop 2.7 templates, tail bounds, conditional Cor 2.6
│       ├── Theorem23Assembly.lean             # Conditional algebraic/finite-average assembly (m >= 2)
│       ├── FourPointDFT.lean                  # Theorem 7.1(1)–(5), Thm 7.2(1) IE, Thm 7.4(1), Thm 7.7(1)
│       ├── Unboundedness.lean                 # Theorem 2.10 & Section 8.1 finite/elementary ingredients
│       ├── FrontierBounds.lean                # Thm 2.10–2.13, Prop 2.8(3), 2D reciprocity, Thm 7.7(1),(3)
│       ├── WallAFinite.lean                   # 5 weighted Holder / energy-moment inequalities (Section 9)
│       ├── WallABoundaries.lean               # 13 dyadic-boundary & cofactor-splitting theorems (Section 9)
│       ├── A3Moment.lean                      # 3 annealed-moment & cutoff inequalities (Theorem 2.11(3))
│       ├── PrimorialNoise.lean                # 4 CRT Bernoulli survival & shell-exponent theorems (Thm 2.10(5))
│       ├── WallC.lean                         # 9 endpoint-centering, 2nd-diff, shell-E2, & variance identities
│       ├── ChannelGap.lean                    # 10 quotient-geometry, local drift vanishing, & CRT theorems
│       ├── V190Bounds.lean                    # 7 transfer-inverse, concavity, & 35/9-exponent theorems
│       ├── V200Bounds.lean                    # 10 Wall B 3/2, Wall A 8/9 restoration, & Wall C Mellin theorems
│       └── V210Bounds.lean                    # 18 Wall B fixed-r/transport, Wall A K_q/smoothing, & Wall C 7.11
├── code/
│   ├── Makefile                               # Builds all 5 C verifiers
│   ├── certify_corollary23.py                 # 60-digit directed-rounding interval certifier (Corollary 2.6)
│   ├── generate_readme_figures.py             # Reproduces all 3 SVG figures in figures/ (stdlib + NumPy)
│   ├── verify_sigma3_theorem.c                # Theorem 2.2 verification up to h <= 200,000
│   ├── explore_sigma4_and_extremal.c          # Theorem 2.3 (m = 2, k = 4) & primorial extremal checks
│   ├── verify_sigma5_theorem.c                # Theorem 2.3 (m = 3, k = 5) verification
│   ├── verify_scale_extension.c               # Segmented-sieve prime-gap experiments up to 1.003e12 (Section 12)
│   ├── probe_d2_exact.c                       # Truncated-Euler probe of D_2(h) - R_2(h) up to h = 14,578
│   ├── verify_effective_length_primes.py      # 3D DFT / Mobius / IE, Thm 2.10–2.13, Thm 7.7–7.11 checks
│   ├── verify_adversarial_stress.py           # Boundary-case checks (Thm 2.10(6), 2.11, 7.11) & b_0 enclosure
│   └── verify_wallC_106bit_audit.py           # Mixed-precision double-double + split-FFT Table 4 audit
├── CITATION.cff
├── .zenodo.json
└── LICENSE
```

---

## Quick Verification

Tested with Python `3.9.6`, NumPy `2.0.2`, SciPy `1.13.1`, Clang/GCC with `-pthread -lm`, and Lean `v4.20.0`.

### 1. 60-Digit Directed-Rounding Interval Certifier (Corollary 2.6)
```bash
cd code
python3 certify_corollary23.py
```

### 2. C & Python Numerical Verifiers and Explanatory Figures
```bash
cd code
make all
./verify_sigma5_theorem
./probe_d2_exact
python3 verify_effective_length_primes.py --skip-primes
python3 verify_adversarial_stress.py
python3 verify_wallC_106bit_audit.py          # fast check (H = 2^12..2^14, ~5s); add --full for H = 2^20
python3 generate_readme_figures.py            # reproduces figures/fig1..fig3.svg
```

### 3. Lean 4 Formalization (194 Theorems across 18 Modules, Zero `sorry`)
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

- **Code, figures, & Lean 4 formalization (`code/`, `figures/`, `lean/`):** MIT License (see `LICENSE`).
- **Preprint manuscript & explainer (`paper/`, `EXPLAINER.md`):** Creative Commons Attribution 4.0 International (CC BY 4.0).
