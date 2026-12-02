# Explainer: Modular Biases in Conditional Singular Series (`v2.3.1`)

*A plain-language guided tour for curious readers, non-specialists, and mathematicians scanning the repository. Prepared with Claude Code (`opus`) assistance and verified against the manuscript. The formal manuscript ([`paper/sigma3_dirichlet_asymptotics.tex`](paper/sigma3_dirichlet_asymptotics.tex), 151 pages) is the authoritative source; if anything here seems to disagree with it, the manuscript governs.*

---

## 1. The question

Pick two prime numbers $p$ and $p + h$, where $h$ is even (we do **not** assume that $p$ and $p + h$ are consecutive primes). How many other primes should we expect to find strictly between them?

Hardy and Littlewood conjectured that an admissible pattern $n + d_1, \dots, n + d_k$ is simultaneously prime about $\mathfrak{S}_k(\mathcal{D})\, x / (\log x)^k$ times up to $x$. The **singular series** $\mathfrak{S}_k(\mathcal{D})$ is an infinite product over all primes $p$ that rewards patterns which avoid covering every residue class modulo $p$, and penalizes (or zeroes out) those that do.

Averaging the three-point singular series $\mathfrak{S}_3(\{0, j, h\})$ over all interior positions $1 \le j < h$, and dividing by the two-point singular series $\mathfrak{S}_2(\{0, h\})$, gives the paper's central arithmetic function:

$$\Sigma_3(h) = \sum_{1 \le j < h} \frac{\mathfrak{S}_3(\{0, j, h\})}{\mathfrak{S}_2(\{0, h\})}.$$

Heuristically, $\Sigma_3(h)/\log x$ is the Hardy–Littlewood prediction for the expected number of interior primes strictly between two primes $p$ and $p + h$ at distance $h$ near $x$ (conditioned on both endpoints being prime, without assuming they are consecutive).

> **Key boundary:** The paper proves unconditional theorems about $\Sigma_3(h)$ and its higher-order versions $\Sigma_k(h)$ ($k = m + 2 \ge 3$), which are explicit arithmetic functions, and transfers them unconditionally via Brun's sieve to $z$-rough integers. **It does not prove anything unconditional about actual primes**—passing from singular series to prime numbers requires the Uniform Hardy–Littlewood conjecture (Theorem 2.13(2)).

---

## 2. Prime interference from 3, 5, and 7: a hand-computable example

Every prime $p$ contributes a local divisibility weight $f_p(j; h)$ to each interior offset $j \in \{1, \dots, h-1\}$. For $p = 3$:

- If $3 \mid h$: positions $j \equiv 0 \pmod 3$ receive weight $3/2$, while the remaining two residue classes receive $3/4$.
- If $3 \nmid h$: positions with $j \equiv 0$ or $j \equiv h \pmod 3$ receive $3/2$, while the third class receives **$0$** (because $\{0, j, h\}$ would then cover all three residue classes modulo $3$, making it impossible for all three numbers to be primes $> 3$).

Both patterns average to $1$ over a complete period of length $3$. However, summing over $1 \le j < h$ runs through an **incomplete** number of periods, and which residue classes appear in the leftover piece depends on $h \bmod 3$. Keeping only $p = 2, 3$ yields the finite model of Theorem 2.1(3), $W_6(h) = \Sigma_{3,6}(h) - h + 3$, which can be checked by hand:

| $h$ | $2$ | $4$ | $6$ | $8$ | $10$ | $12$ |
|---|---:|---:|---:|---:|---:|---:|
| $W_6(h)$ | $+1$ | $-1$ | $0$ | $+1$ | $-1$ | $0$ |

Thus $h \equiv 2 \pmod 6$ is favored and $h \equiv 4 \pmod 6$ is disfavored. The full infinite-product asymptotic bias $\Delta_6^*(r)$ preserves this mirror-antisymmetric pattern: $\Delta_6^*(2) = -\Delta_6^*(4) \approx +0.6261$ and $\Delta_6^*(0) = 0$.

When more primes enter, their local effects **interfere**. Theorem 2.2 proves that the residue-class average of $\Sigma_3(h) - h + \log h + \gamma + \log(2\pi)$ over $h \equiv r \pmod M$ converges to an explicit limit $\Delta_M^*(r)$ with error $O_{M,\varepsilon}(X^{-1/2+\varepsilon})$. The formula for $\Delta_M^*(r)$ sums over *odd* primitive Dirichlet characters $\chi$ of conductor dividing $M$, weighted by $L(0,\chi)\,L(1,\chi)$ and an Euler product $A_{d,\chi}$ over all *other* primes. Those cross-prime Euler factors reshape—and invert—naive single-prime rankings:

- **Modulo 10:** A naive single-prime model suggests $2 > 4 > 0 > 6 > 8$. The certified asymptotic order is **$2 > 6 > 0 > 4 > 8$** ($\Delta_{10}^*(2) \approx +0.5433$, $\Delta_{10}^*(6) \approx +0.1848$).
- **Modulo 14:** For the quadratic Legendre character $(\cdot/7)$, the prime $q = 3$ is a quadratic non-residue, so its Euler factor vanishes identically: $1 - (1 - (-1))^2 / (3 - 1)^2 = 0$. That entire character drops out, leaving the conjugate pair to produce the inverted ranking **$6 > 2 > 4 > 0 > 10 > 12 > 8$** ($\Delta_{14}^*(6) \approx +0.3134$ beating $\Delta_{14}^*(2) \approx +0.1806$).
- **Modulo 30:** The bias is not simply "mod-3 part + mod-5 part." A genuinely joint cross-prime term $c_{15}\,\chi_{-15}(r)$ emerges, governed by the quadratic field $\mathbb{Q}(\sqrt{-15})$ ($h(-15) = 2$), with certified coefficient $c_{15} \in [0.411748, 0.411765]$.

All orderings for $M \in \{6, 10, 14, 30\}$ are certified by 60-digit outward-rounded interval arithmetic (`code/certify_corollary23.py`), with minimum adjacent-gap-to-uncertainty ratios at least $49{,}990\times$ ($M=6$), $4{,}030\times$ ($M=10$), $845\times$ ($M=14$), and $444\times$ ($M=30$).

![Figure 1: Certified Modular Rank Inversions](figures/fig1_modular_rank_inversions.svg)

---

## 3. The $-\log h$ dip and the Endpoint Smoothing Law

Theorem 2.11(2) proves that for **every** even integer $h \ge 4$,

$$\Sigma_3(h) = h - \log h + O\!\left((\log(3h))^{8/9}(1 + \log\log(3h))^B\right),$$

using a self-contained proof in Subsection 9.3 that adapts Uğurdoğan's dyadic-convolution / two-prime reciprocal-energy approach and relies solely on published references.

Why does fixing two endpoints $0$ and $h$ subtract $\log h$ from $\Sigma_3(h)$ (corresponding heuristically, under Uniform Hardy–Littlewood, to roughly $-(\log h)/\log x$ fewer expected interior primes)—and create the wavy modular residual $R(h)$? **Theorem 2.11(7) (the Endpoint Smoothing Law)** pinpoints the exact cause: **both asymptotic anomalies live entirely at the two sharp boundaries $j = 0$ and $j = h$.**

Weight the interior offsets by a smooth profile $w(j/h)$ with $w \in C^3([0, 1])$ that fades to zero together with its slope at both ends ($w(0) = w(1) = w'(0) = w'(1) = 0$):

$$\Sigma_3^w(h) = h\int_0^1 w(t)\,dt - \frac{1}{2}\int_0^1 w(t)\!\left(\frac{1}{t} + \frac{1}{1 - t}\right) dt + O_{w,\varepsilon}\!\left(h^{-1/8+\varepsilon}\right).$$

Both the $-\log h$ term and every $O(1)$ asymptotic residue-class bias drop out of the expansion, leaving an explicit main term plus a decaying remainder $O_{w,\varepsilon}(h^{-1/8+\varepsilon})$. Even for continuous piecewise-$C^2$ weights vanishing at the endpoints (such as a tent function), the remainder still decays polynomially as $O_{w,\varepsilon}(h^{-1/12+\varepsilon})$.

![Figure 2: Pointwise -log h Defect and Endpoint Smoothing Law](figures/fig2_sigma3_defect_and_smoothing.svg)

---

## 4. Higher orders, sign reversal, and primorial growth

- **All-order cumulant cancellation (Theorem 2.3):** For every fixed $m \ge 2$, $m!\,\Sigma_{m+2}(h)$ reduces to $m h^{m-1}\Sigma_3(h) - (m-1)h^m + \binom{m}{2} h^{m-2} R_2(h) + O_{m,\varepsilon}(h^{m-3/2+\varepsilon})$. Consequently, the $O(h^{m-1})$ modular bias cancels identically in the natural cumulant $m!\,\Sigma_{m+2}(h) - \Sigma_3(h)^m$.
- **Channel-2 sign reversal (Theorem 7.4):** In the variance-level four-point harmonic kernel, the central Channel-2 quantity $\mathcal{C}_2(s; M, r)$ brings the odd bias back with its **sign reversed** ($-\Delta_M^*(r)$). This result is unconditional and completely independent of de la Bretèche's preprint.
- **Primorial extremal growth (Theorem 2.10):** Along primorial moduli $P_x = \prod_{p \le x} p$, the fixed-residue asymptotic satisfies $\Delta_{P_x}^*(2j_0) = e^\gamma \log x + O_{j_0}((\log x)^{1/2}(\log\log(3x))^{11/2})$ with effective constants, while the global maximum obeys $e^\gamma \log x + O(\dots) \le \max_r \Delta_{P_x}^*(r) \ll (\log(2x))^{3/2}(\log\log(3x))^{1/2}$. Closing the exponent gap between $1$ and $3/2$ uniformly over all $r \sim P_x$ remains open.

---

## 5. Verification architecture and honest scope boundaries

![Figure 3: Architecture and Honest Verification Map](figures/fig3_verification_and_scope_map.svg)

Under the author's direction, Google Gemini / Antigravity orchestrated drafting, coding, and numerical experiments, while OpenAI Codex and Anthropic Claude models ran separate **read-only** adversarial review passes to hunt for logical gaps, citation errors (checked against primary-source scans of Iwaniec–Kowalski 2004), and numerical edge cases. Three independent computer layers back the preprint:

1. **Lean 4 (`v4.20.0`, Mathlib `v4.20.0`):** 194 exported `theorem` declarations across 18 modules, zero `sorry`, zero `admit`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), audited by `lake env lean AxiomCheck.lean`. These formalize finite algebraic, $m$-D/2D/3D DFT, Montgomery–Vaughan, Abel summation, Weyl–van der Corput $A$-process, Kuzmin–Landau, $q = 2$ van der Corput, 2D reciprocity, combinatorial, and conditional assembly-template steps. **The infinite analytic arguments remain in LaTeX and are not formalized in Lean.**
2. **Directed-rounding interval arithmetic:** `code/certify_corollary23.py` (60-digit outward rounding for Corollary 2.6) and pure-arithmetic outward-rounded 40-digit Chebyshev $b_0$ enclosure inside `code/verify_adversarial_stress.py`.
3. **C and Python consistency audits:** 5 C programs (including verification of Theorem 2.2 up to $h \le 200{,}000$ and prime-gap comparisons up to $10^{12}$) and 4 Python verification/diagnostic suites (including a mixed-precision 106-bit split-FFT diagnostic up to $H = 2^{20}$ in Table 4, explicitly treated as numerical exploration rather than proof).

---

## 6. Frequently Asked Questions

**Does this prove anything unconditionally about actual prime numbers?**
No. The unconditional theorems apply to Hardy–Littlewood singular-series functions and, via Brun's sieve, to $z$-rough integers. Transferring them to actual primes (Theorem 2.13(2)) requires the Uniform Hardy–Littlewood conjecture. The comparisons with actual prime-gap counts up to $10^{12}$ in Section 12 agree closely, but serve as heuristic evidence.

**Has a human analytic number theorist checked all 151 pages?**
Not yet. The manuscript is an unrefereed working preprint. Automated adversarial audits caught concrete defects during preparation, but automated models can share blind spots in long analytic arguments (especially uniformity of implied constants, interchanges of summation/integration, and boundary truncations). Five explicitly conditional clauses are isolated in Remark 1.1—including the sole unrefereed external dependency, R. de la Bretèche's `arXiv:2410.02480v2` (`Théorème 1.1`), used only for the leading $(\log H)^2$ endpoint-channel asymptotics in Theorems 7.2(2), 7.8(2)–(3), and 7.9(1).

**How can I verify a claim or report an error?**
Please open a [GitHub Issue](https://github.com/wmyung/singular-series-modular-asymptotics/issues) citing the theorem, equation, or line number. To reproduce all mechanical checks locally:
- **Interval certifier:** `cd code && python3 certify_corollary23.py`
- **C & Python suites:** `cd code && make all && ./verify_sigma5_theorem && ./probe_d2_exact && python3 verify_effective_length_primes.py --skip-primes && python3 verify_adversarial_stress.py && python3 verify_wallC_106bit_audit.py`
- **Lean 4 (194 theorems):** `cd lean && lake exe cache get && lake build && lake env lean AxiomCheck.lean`
- **Reproduce figures:** `cd code && python3 generate_readme_figures.py`

---

## 한국어 요약 (쉽게 읽는 연구 안내)

두 소수 $p$와 $p + h$가 정확히 짝수 $h$만큼 떨어져 있을 때(반드시 연속한 소수일 필요는 없음), 그 사이에는 소수가 몇 개쯤 있을까요? 하디–리틀우드(Hardy–Littlewood) 추측은 소수들의 나눗셈 규칙을 곱셈식으로 모은 **특이급수(singular series)**로 이를 예측합니다. 이 논문은 그 예측값의 정규화 내부 평균 $\Sigma_3(h)$와 고차 일반화 $\Sigma_k(h)$를 분석합니다. 이 산술 함수들에 대한 정리와 $z$-거친 정수($z$-rough integers)로의 확장은 무조건적으로 증명되지만, **실제 소수에 대한 결론은 균일 하디–리틀우드 추측을 가정해야만** 얻어집니다.

핵심 발견은 네 가지입니다.
1. **$-\log h$ 감소와 모듈러 편향의 정밀 공식:** 모든 짝수 $h \ge 4$에서 $\Sigma_3(h) = h - \log h + O((\log 3h)^{8/9}(1 + \log\log 3h)^B)$가 성립하며(자립 증명, 출판 문헌만 사용), 거리 $h$를 $M$으로 나눈 나머지에 따라 평균에 체계적인 편향 $\Delta_M^*(r)$이 나타납니다.
2. **소수 간섭과 인증된 순위 역전 (그림 1):** 3, 5, 7 같은 소수들의 효과가 서로 간섭하여 단순 단일-소수 모형과 다른 순위가 나타납니다. 특히 법 14에서는 르장드르 기호 $(\cdot/7)$의 $q = 3$ 오일러 인자가 정확히 $0$이 되어 순위가 뒤집힙니다. 60자리 방향성 구간 연산으로 법 10($2 > 6 > 0 > 4 > 8$), 법 14($6 > 2 > 4 > 0 > 10 > 12 > 8$), 법 30의 엄격한 순위를 인증했습니다.
3. **끝점 평활화 법칙 (그림 2):** $-\log h$ 감소와 $O(1)$ 점근 나머지 편향 $R(h)$는 모두 구간 $[0, h]$의 날카로운 양 끝($j = 0, h$)에서만 발생합니다. 양 끝에서 값과 기울기가 $0$으로 부드럽게 사라지는 가중치 $w(j/h)$를 곱하면 두 항이 점근식에서 제거되고 감소하는 오차항 $O_{w,\varepsilon}(h^{-1/8+\varepsilon})$만 남습니다.
4. **고차 상쇄·부호 반전·소수곱 발산:** 고차 누적량($k \ge 4$)에서는 편향이 상쇄되고, 4점 분산 채널(Channel-2)에서는 편향의 부호가 반대로 나타나며($-\Delta_M^*(r)$), 소수곱(primorial) 법에서는 편향이 최소 $e^\gamma \log x$ 이상으로 발산합니다.

**솔직한 검증 범위와 공개 취지 (그림 3):** 저자는 해석적 정수론 비전공자(분당서울대병원 정신건강의학과 연구자)이며, 본 프리프린트·코드·Lean 4 패키지는 AI 에이전트(Google Gemini / Antigravity 지휘, OpenAI Codex 및 Anthropic Claude 읽기 전용 적대적 교차 검토)와의 협업으로 작성되었습니다. Lean 4 정리 194개(`sorry` 0개, 표준 공리만 사용)와 60자리 구간 연산은 기계적으로 검증되었으나, **151쪽 분량의 해석적 증명 본문은 아직 인간 정수론 전문가의 독립 동료 심사를 거치지 않았습니다**. 5가지 조건부 항목(균일 하디–리틀우드, 짧은 클루스터만 합, $H(q)$, 리만 가설, 드 라 브르테슈의 미심사 프리프린트 `arXiv:2410.02480v2`)은 Remark 1.1에 별도 분리했습니다. 후속 확장 증명은 별도의 연계 논문으로 분리 공개할 예정입니다. 모든 원고·증명·코드를 투명하게 공개하오니, 수학자 및 연구자분들의 자유로운 검증·비판·오류 제보([GitHub Issues](https://github.com/wmyung/singular-series-modular-asymptotics/issues))를 진심으로 환영합니다.
