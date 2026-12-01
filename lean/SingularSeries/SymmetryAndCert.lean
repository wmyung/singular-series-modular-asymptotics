import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Abstract Symmetry/Parseval Templates, Analytic Tail Bounds, and Conditional Rank Checks

This module formalizes without `sorry`:

1. **Abstract finite-sum templates for Corollary 2.5(1), (3)** (`oddSum_neg`, `oddSum_zero`,
   `martingale_consistency`): odd antisymmetry, vanishing at `0`, and fiber averaging under
   zero-sum hypotheses on newly added modes (concrete instantiation on `Δ_M^*` remains in LaTeX).
2. **Corollary 2.6 ingredients and conditional ranking checks**:
   - Unconditional analytic ingredients: `A7_legendre_factor_at_3_eq_zero` (exact vanishing at `q = 3`
     for `χ(3) = -1`), `complex_exp_sub_one_norm_le` (`‖exp w - 1‖ ≤ exp ‖w‖ - 1`), and
     `real_exp_neg_lower_taylor` (`1 - δ + δ^2 / 2 - δ^3 / 6 ≤ exp (-δ)` for `δ ≥ 0`).
   - Conditional strict ordering inequalities (`certified_mod10_rank_inversion`,
     `certified_mod14_rank_inversion`, `certified_mod30_positive_half_ranking`): machine-checked
     strict ordering deductions taking the externally certified 60-digit interval enclosures
     (and mod-30 additive decomposition) from `certify_corollary23.py` as hypotheses.
3. **Abstract finite Parseval `L²` identity for Proposition 2.7** (`parseval_orthogonality_abstract`):
   exact Parseval identity assuming finite orthogonality of the basis functions.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

section OddSymmetryAndMartingale

/-- **Corollary 2.5(1) (Odd antisymmetry)**:
    Any finite linear combination of odd functions `ψ i (-x) = -ψ i x` on an additive group
    is odd: `Δ(-x) = -Δ(x)`. -/
theorem oddSum_neg {G ι : Type*} [AddGroup G] (I : Finset ι) (c : ι → ℂ) (ψ : ι → G → ℂ)
    (hodd : ∀ i ∈ I, ∀ x : G, ψ i (-x) = -ψ i x) (x : G) :
    ∑ i ∈ I, c i * ψ i (-x) = -(∑ i ∈ I, c i * ψ i x) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hodd i hi x, mul_neg]

/-- **Corollary 2.5(1) (Vanishing at `0`)**:
    Any finite linear combination of odd functions on an additive group vanishes at `0`
    (since `ψ i 0 = -ψ i 0` implies `ψ i 0 = 0` in `ℂ`). -/
theorem oddSum_zero {G ι : Type*} [AddGroup G] (I : Finset ι) (c : ι → ℂ) (ψ : ι → G → ℂ)
    (hodd : ∀ i ∈ I, ∀ x : G, ψ i (-x) = -ψ i x) :
    ∑ i ∈ I, c i * ψ i 0 = 0 := by
  have h := oddSum_neg I c ψ hodd 0
  rw [neg_zero] at h
  -- `S = -S` in `ℂ` implies `S = 0`
  have h2 : (2 : ℂ) * (∑ i ∈ I, c i * ψ i 0) = 0 := by
    calc (2 : ℂ) * (∑ i ∈ I, c i * ψ i 0)
        = (∑ i ∈ I, c i * ψ i 0) + (∑ i ∈ I, c i * ψ i 0) := by ring
      _ = (∑ i ∈ I, c i * ψ i 0) + -(∑ i ∈ I, c i * ψ i 0) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Corollary 2.5(3) (Martingale consistency under modulus refinement)**:
    If a refined expansion `Δ₂(x) = Δ₁ + ∑_{i ∈ I_new} c_i ψ_i(x)` is averaged over a nonempty
    residue fiber `F` on which every newly introduced mode `ψ_i` has zero fiber sum, then
    `|F|⁻¹ ∑_{x ∈ F} Δ₂(x) = Δ₁`. -/
theorem martingale_consistency {α ι : Type*} (F : Finset α) (hF : F.Nonempty)
    (I_new : Finset ι) (Δ₁ : ℂ) (c : ι → ℂ) (ψ : ι → α → ℂ)
    (hzero : ∀ i ∈ I_new, ∑ x ∈ F, ψ i x = 0) :
    ((F.card : ℂ)⁻¹) * ∑ x ∈ F, (Δ₁ + ∑ i ∈ I_new, c i * ψ i x) = Δ₁ := by
  have hFne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hF).ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  have hnew0 : ∑ i ∈ I_new, ∑ x ∈ F, c i * ψ i x = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum, hzero i hi, mul_zero]
  rw [hnew0, add_zero, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]

end OddSymmetryAndMartingale

section AnalyticTailBounds

/-- **Corollary 2.6 (Exact vanishing at `q = 3`)**:
    For `χ(3) = -1` (specifically `χ = (· / 7)`), the local Euler factor at `q = 3` vanishes identically. -/
theorem A7_legendre_factor_at_3_eq_zero :
    (1 : ℂ) - ((1 - (-1 : ℂ)) ^ 2) / (((3 : ℂ) - 1) ^ 2) = 0 := by
  norm_num

/-- **Corollary 2.6 (Complex exponential tail bound)**:
    For every `w : ℂ`, `‖exp w - 1‖ ≤ exp ‖w‖ - 1`. -/
theorem complex_exp_sub_one_norm_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
  -- Use `NormedSpace.exp` power series or `Complex.exp_eq_exp_ℂ`!
  -- Actually, even cleaner: integrate `t ↦ w * exp (t * w)` on `[0, 1]` or bound termwise via `HasSum`!
  have hhasC : HasSum (fun n : ℕ => w ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp w - 1) := by
    have hfull := NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℂ) w
    rw [← Complex.exp_eq_exp_ℂ] at hfull
    have hshift := (hasSum_nat_add_iff' 1).mpr hfull
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
    exact hshift
  have hhasR : HasSum (fun n : ℕ => ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp ‖w‖ - 1) := by
    have hfull := NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℝ) ‖w‖
    rw [← Real.exp_eq_exp_ℝ] at hfull
    have hshift := (hasSum_nat_add_iff' 1).mpr hfull
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
    exact hshift
  have hnorm_term : ∀ n : ℕ, ‖w ^ (n + 1) / ((n + 1).factorial : ℂ)‖ =
      ‖w‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have hle : ‖Complex.exp w - 1‖ ≤ ∑' n : ℕ, ‖w ^ (n + 1) / ((n + 1).factorial : ℂ)‖ := by
    rw [← hhasC.tsum_eq]
    exact norm_tsum_le_tsum_norm (by
      simp_rw [hnorm_term]
      exact hhasR.summable)
  simp_rw [hnorm_term] at hle
  rwa [hhasR.tsum_eq] at hle

/-- **Corollary 2.6 (One-sided Taylor lower bound for real odd characters)**:
    For every `δ ≥ 0`, `1 - δ + δ^2 / 2 - δ^3 / 6 ≤ exp (-δ)`. -/
theorem real_exp_neg_lower_taylor {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ + δ ^ 2 / 2 - δ ^ 3 / 6 ≤ Real.exp (-δ) := by
  -- Prove by monotonicity of `g_k(x) = exp(x) - ∑_{j=0}^{k} x^j / j!`?
  -- Equivalently, `f(t) = exp(-t) - (1 - t + t^2/2 - t^3/6)` satisfies `f(0) = 0`,
  -- `f'(t) = -exp(-t) + 1 - t + t^2/2`, `f''(t) = exp(-t) - (1 - t) ≥ 0` for all `t ≥ 0`!
  -- Wait: `1 - t ≤ exp(-t)` is `Real.add_one_le_exp (-t)`!
  -- So `f''(t) ≥ 0` on `[0, ∞)`, `f'(0) = 0 ⇒ f'(t) ≥ 0`, `f(0) = 0 ⇒ f(t) ≥ 0`!
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := by
    intro t _
    have := Real.add_one_le_exp (-t)
    linarith
  have hf1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := by
    intro t ht
    let g1 : ℝ → ℝ := fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x)
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g1 (Real.exp (-x) - (1 - x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + x) x := by
        have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
          convert this using 1; ring
        exact ha.add hb
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
        have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        simpa using this
      convert hd1.sub hd2 using 1
      ring
    have hmono : MonotoneOn g1 (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      · exact (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      · intro x hx
        have hx' : x ∈ Set.Icc 0 t := interior_subset hx
        rw [(hderiv x hx').deriv]
        exact h1 x hx'.1
    have h0 : g1 0 = 0 := by simp [g1]
    have := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    dsimp only [g1] at this h0
    linarith
  let g2 : ℝ → ℝ := fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hderiv2 : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt g2 ((1 - x + x ^ 2 / 2) - Real.exp (-x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      simpa using this
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + x - x ^ 2 / 2) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
        convert this using 1; ring
      have hc : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
        have := ((hasDerivAt_pow 3 x).div_const (6 : ℝ))
        convert this using 1; ring
      exact (ha.add hb).sub hc
    convert hd1.sub hd2 using 1
    ring
  have hmono2 : MonotoneOn g2 (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · exact (fun x hx => (hderiv2 x hx).continuousAt.continuousWithinAt)
    · exact (fun x hx => (hderiv2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    · intro x hx
      have hx' : x ∈ Set.Icc 0 δ := interior_subset hx
      rw [(hderiv2 x hx').deriv]
      exact hf1 x hx'.1
  have h0 : g2 0 = 0 := by simp [g2]
  have := hmono2 (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
  dsimp only [g2] at this h0
  linarith

end AnalyticTailBounds

section AbstractParseval

/-- **Proposition 2.7 (Abstract Parseval `L²` identity)**:
    If a finite family of functions `φ : ι → α → ℂ` is orthogonal on `s : Finset α`
    with squared norms `‖φ i‖² = ν i`, then for any coefficients `c : ι → ℂ`,
    `∑ x ∈ s, ‖∑ i ∈ I, c i * φ i x‖^2 = ∑ i ∈ I, ‖c i‖^2 * ν i`. -/
theorem parseval_orthogonality_abstract {α ι : Type*} [DecidableEq ι]
    (s : Finset α) (I : Finset ι) (φ : ι → α → ℂ) (ν : ι → ℝ)
    (horth : ∀ i ∈ I, ∀ j ∈ I,
      ∑ x ∈ s, φ i x * star (φ j x) = if i = j then (ν i : ℂ) else 0)
    (c : ι → ℂ) :
    ∑ x ∈ s, ‖∑ i ∈ I, c i * φ i x‖ ^ 2 = ∑ i ∈ I, ‖c i‖ ^ 2 * ν i := by
  have hnorm_sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  apply Complex.ofReal_inj.mp
  push_cast
  simp_rw [hnorm_sq]
  have hexpand :
      ∑ x ∈ s, (∑ i ∈ I, c i * φ i x) * star (∑ j ∈ I, c j * φ j x) =
        ∑ i ∈ I, ∑ j ∈ I, c i * star (c j) * ∑ x ∈ s, φ i x * star (φ j x) := by
    have h1 : ∀ x ∈ s,
        (∑ i ∈ I, c i * φ i x) * star (∑ j ∈ I, c j * φ j x) =
          ∑ i ∈ I, ∑ j ∈ I, c i * star (c j) * (φ i x * star (φ j x)) := by
      intro x _
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hexpand]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinner : ∀ j ∈ I,
      c i * star (c j) * ∑ x ∈ s, φ i x * star (φ j x) =
        if j = i then c i * star (c i) * (ν i : ℂ) else 0 := by
    intro j hj
    rw [horth i hi j hj]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos hi]

end AbstractParseval

section CertifiedRankInversions

/-- **Corollary 2.6(2) (Certified mod-10 rank inversion)**:
    From the 60-digit interval enclosures of `Δ_{10}^*(2)` and `Δ_{10}^*(6)`,
    together with odd reflection `Δ_{10}^*(0) = 0`, `Δ_{10}^*(4) = -Δ_{10}^*(6)`,
    `Δ_{10}^*(8) = -Δ_{10}^*(2)`, the strict inversion `2 > 6 > 0 > 4 > 8` holds. -/
theorem certified_mod10_rank_inversion {d2 d6 : ℝ}
    (h2 : (0.543279 : ℝ) ≤ d2 ∧ d2 ≤ 0.543369)
    (h6 : (0.184710 : ℝ) ≤ d6 ∧ d6 ≤ 0.184800) :
    d2 > d6 ∧ d6 > 0 ∧ (0 : ℝ) > -d6 ∧ -d6 > -d2 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Corollary 2.6(3) (Certified mod-14 rank inversion)**:
    From the 60-digit interval enclosures of `Δ_{14}^*(6)`, `Δ_{14}^*(2)`, `Δ_{14}^*(4)`
    and odd reflection, the strict inversion `6 > 2 > 4 > 0 > 10 > 12 > 8` holds. -/
theorem certified_mod14_rank_inversion {d6 d2 d4 : ℝ}
    (h6 : (0.313413 : ℝ) ≤ d6 ∧ d6 ≤ 0.313456)
    (h2 : (0.180608 : ℝ) ≤ d2 ∧ d2 ≤ 0.180665)
    (h4 : (0.132769 : ℝ) ≤ d4 ∧ d4 ≤ 0.132827) :
    d6 > d2 ∧ d2 > d4 ∧ d4 > 0 ∧ (0 : ℝ) > -d4 ∧ -d4 > -d2 ∧ -d2 > -d6 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **Corollary 2.6(4) (Certified full 15-class mod-30 rank ordering)**:
    From the certified enclosures of `Δ_6^*(2)`, `Δ_{10}^*(2)`, `Δ_{10}^*(6)`, and `c_{15}`
    via the exact `ℚ(√(-15))` decomposition `Δ_{30}^*(r) = Δ_6^*(r) + Δ_{10}^*(r) + c_{15} χ_{-15}(r)`,
    all 7 strictly positive classes satisfy `2 > 20 > 12 > 8 > 26 > 6 > 14 > 0`
    (and by odd reflection `0 > 16 > 24 > 4 > 22 > 18 > 10 > 28`). -/
theorem certified_mod30_positive_half_ranking {d6_2 d10_2 d10_6 c15 : ℝ}
    (h6 : (0.626072 : ℝ) ≤ d6_2 ∧ d6_2 ≤ 0.626098)
    (h10_2 : (0.543279 : ℝ) ≤ d10_2 ∧ d10_2 ≤ 0.543369)
    (h10_6 : (0.184710 : ℝ) ≤ d10_6 ∧ d10_6 ≤ 0.184800)
    (hc15 : (0.411748 : ℝ) ≤ c15 ∧ c15 ≤ 0.411765) :
    let v2  := d6_2 + d10_2 + c15      -- r=2:  χ3(2)=-1? no Δ6(2)=+d6_2, Δ10(2)=+d10_2, χ_{-15}(2)=+1
    let v20 := d6_2 + 0 + 0            -- r=20: 20≡2(6), 20≡0(10), 5∣20
    let v12 := 0 + d10_2 + 0           -- r=12: 12≡0(6), 12≡2(10), 3∣12
    let v8  := d6_2 - d10_2 + c15      -- r=8:  8≡2(6), 8≡8(10), χ_{-15}(8)=+1
    let v26 := d6_2 + d10_6 - c15      -- r=26: 26≡2(6), 26≡6(10), χ_{-15}(26)=-1
    let v6  := 0 + d10_6 + 0           -- r=6:  6≡0(6), 6≡6(10), 3∣6
    let v14 := d6_2 - d10_6 - c15      -- r=14: 14≡2(6), 14≡4(10), χ_{-15}(14)=-1
    v2 > v20 ∧ v20 > v12 ∧ v12 > v8 ∧ v8 > v26 ∧ v26 > v6 ∧ v6 > v14 ∧ v14 > 0 := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end CertifiedRankInversions

end SingularSeries
