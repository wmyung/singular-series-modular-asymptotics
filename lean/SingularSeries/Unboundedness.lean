import SingularSeries.HigherDFT
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic

/-!
# Algebraic and Elementary-Analytic Core of Unconditional Extremal Primorial Growth
# and Pointwise Unboundedness of `R(h)`

This module formalizes, unconditionally and without `sorry`, the core algebraic and
elementary-analytic lemmas underlying the Sine-Wave Product Measure Theorem:

1. `sineMeasure_nonneg` and `sineMeasure_sum_eq_one`:
   For every `p ≥ 3`, `μ_p(m) := (1 / p) (1 + sin(2π m / p))` is a valid probability
   distribution on `ZMod p`.
2. `sineMeasure_expect_char_even` and `sineMeasure_expect_char_odd`:
   For every odd prime `p ≥ 3` and every non-principal Dirichlet character `χ` mod `p`,
   `𝔼_{μ_p}[star (χ (2m))]` vanishes identically when `χ` is even (`χ (-1) = 1`), and equals
   `(i p)⁻¹ · star (χ 2) · τ(\overline{χ})` when `χ` is odd (`χ (-1) = -1`).
3. `bernoulli_B1_sum_sq`:
   Exact finite identity `∑_{a=1}^{d-1} (a / d - 1/2)^2 = (d - 1)(d - 2) / (12 d)` for all `d ≥ 1`
   (yielding the uniform `log d`-free second moment bound `∑_{χ prim, odd} |L(1, χ)|^2 ≤ (π^2/12) φ(d)`).
4. `unboundedness_euler_factor_collapse` and `unboundedness_two_factor_cancel`:
   Exact local Euler-factor collapse `1 - (q-1)⁻² + 2 q⁻¹(q-1)⁻² - q⁻²(q-1)⁻² = 1 - q⁻²`
   and `q = 2` cancellation `star z * (2 z - z^2) = 2 (1 - z / 2)` (`‖z‖ = 1`).
5. `martingale_max_mono`:
   Abstract martingale monotonicity: if every coarse fiber average of `f` equals `g r`,
   then every value `g r` is attained or exceeded by `f r'` for some fine element `r'`.
6. `am_gm_reciprocal_shifted_bound`:
   Uniform elementary AM–GM bound
   `∑_{n = P₀}^N 1 / (n · max(1, |n - t₀|)) ≤ (7 + 2 log P₀) / P₀`
   for every `P₀ ≥ 2`, `N ≥ P₀`, and `t₀ : ℝ`.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

/-! ## Section 1: Single-Prime Sine-Wave Probability Measure `μ_p` -/

/-- Single-prime sine-wave probability measure on `ZMod p`:
    `μ_p(m) := (1 + sin(2π m.val / p)) / p`. -/
noncomputable def sineMeasure (p : ℕ) (m : ZMod p) : ℝ :=
  (1 + Real.sin (2 * Real.pi * (m.val : ℝ) / (p : ℝ))) / (p : ℝ)

theorem sineMeasure_nonneg {p : ℕ} [NeZero p] (m : ZMod p) :
    0 ≤ sineMeasure p m := by
  unfold sineMeasure
  apply div_nonneg
  · linarith [Real.neg_one_le_sin (2 * Real.pi * (m.val : ℝ) / (p : ℝ))]
  · exact Nat.cast_nonneg p

private lemma sin_eq_eZMod_sub {p : ℕ} [NeZero p] (m : ZMod p) :
    ((Real.sin (2 * Real.pi * (m.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      (eZMod p m - eZMod p (-m)) / (2 * Complex.I) := by
  have h1 : ((Real.sin (2 * Real.pi * (m.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
      Complex.sin ((2 * Real.pi * (m.val : ℝ) / (p : ℝ) : ℝ) : ℂ) :=
    Complex.ofReal_sin _
  rw [h1, Complex.sin]
  have hpos : Complex.exp (((2 * Real.pi * (m.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      eZMod p m := by
    unfold eZMod; congr 1; push_cast; ring
  have hneg : Complex.exp (-((2 * Real.pi * (m.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      eZMod p (-m) := by
    rw [neg_mul, Complex.exp_neg, hpos, ← eZMod_neg]
  rw [hneg, hpos]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem sineMeasure_sum_eq_one {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    ∑ m : ZMod p, sineMeasure p m = 1 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ofReal_injective
  push_cast
  have hrew : ∀ m : ZMod p,
      ((sineMeasure p m : ℝ) : ℂ) =
        (1 + (eZMod p m - eZMod p (-m)) / (2 * Complex.I)) / (p : ℂ) := by
    intro m
    unfold sineMeasure
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
      sin_eq_eZMod_sub]
  simp_rw [hrew, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hsum_pos : ∑ m : ZMod p, eZMod p m = 0 := by
    have h := sum_eZMod_mul (1 : ZMod p)
    simp only [one_mul, if_neg h1ne0] at h
    exact h
  have hsum_neg : ∑ m : ZMod p, eZMod p (-m) = 0 := by
    have h1 : ∑ m : ZMod p, eZMod p (-m) = ∑ m : ZMod p, eZMod p m :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ => rfl)
    rw [h1, hsum_pos]
  rw [hsum_pos, hsum_neg, sub_self, zero_div, add_zero, div_self hpC]

/-- Common character expectation formula under `μ_p`:
    `∑ m, μ_p(m) * star (χ (2m)) = star (χ 2) * (1 - star (χ (-1))) / (2 i p) * τ(\overline{χ})`. -/
private lemma sineMeasure_expect_char_common {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∑ m : ZMod p, (sineMeasure p m : ℂ) * star (χ (2 * m)) =
      star (χ 2) * ((1 - star (χ (-1))) / (2 * Complex.I * (p : ℂ))) *
        ∑ t : ZMod p, star (χ t) * eZMod p t := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hrew : ∀ m : ZMod p,
      (sineMeasure p m : ℂ) * star (χ (2 * m)) =
        (star (χ 2) / (p : ℂ)) * star (χ m) +
        (star (χ 2) / (2 * Complex.I * (p : ℂ))) * (star (χ m) * eZMod p m) -
        (star (χ 2) / (2 * Complex.I * (p : ℂ))) * (star (χ m) * eZMod p (-m)) := by
    intro m
    unfold sineMeasure
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
      sin_eq_eZMod_sub, map_mul, star_mul']
    have hsplit : (1 + (eZMod p m - eZMod p (-m)) / (2 * Complex.I)) / (p : ℂ) =
        1 / (p : ℂ) + eZMod p m / (2 * Complex.I * (p : ℂ)) -
          eZMod p (-m) / (2 * Complex.I * (p : ℂ)) := by
      rw [add_div, div_div, sub_div]
      ring
    rw [hsplit]
    ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_chi : ∑ m : ZMod p, star (χ m) = 0 := by
    have h0 : ∑ m : ZMod p, χ m = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have hconj : star (∑ m : ZMod p, χ m) = ∑ m : ZMod p, star (χ m) := by
      simp only [Complex.star_def, map_sum]
    rw [← hconj, h0, star_zero]
  have hsum_neg : ∑ m : ZMod p, star (χ m) * eZMod p (-m) =
      star (χ (-1)) * ∑ t : ZMod p, star (χ t) * eZMod p t := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun m => ?_
    dsimp only [Equiv.neg_apply]
    have hneg_eq : (-m : ZMod p) = (-1 : ZMod p) * m := by ring
    have hmul : star (χ (-m)) = star (χ (-1)) * star (χ m) := by
      rw [hneg_eq, map_mul, star_mul']
    have hm1 : (-1 : ZMod p) * (-1 : ZMod p) = 1 := by ring
    have hsq : star (χ (-1)) * star (χ (-1)) = 1 := by
      rw [← star_mul', ← map_mul, hm1, map_one, star_one]
    calc star (χ m) * eZMod p (-m)
        = (star (χ (-1)) * star (χ (-1))) * (star (χ m) * eZMod p (-m)) := by rw [hsq, one_mul]
      _ = star (χ (-1)) * ((star (χ (-1)) * star (χ m)) * eZMod p (-m)) := by ring
      _ = star (χ (-1)) * (star (χ (-m)) * eZMod p (-m)) := by rw [← hmul]
  rw [hsum_chi, mul_zero, zero_add, hsum_neg]
  ring

/-- **Exact Vanishing for Even Characters under `μ_p`**:
    For every odd prime `p ≥ 3` and every even non-principal character `χ` mod `p`,
    `∑ m, μ_p(m) · star (χ (2m)) = 0`. -/
theorem sineMeasure_expect_char_even {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) (heven : χ (-1) = 1) :
    ∑ m : ZMod p, (sineMeasure p m : ℂ) * star (χ (2 * m)) = 0 := by
  rw [sineMeasure_expect_char_common hp χ hχ, heven, star_one, sub_self, zero_div, mul_zero,
      zero_mul]

/-- **Exact Gauss-Sum Evaluation for Odd Characters under `μ_p`**:
    For every odd prime `p ≥ 3` and every odd character `χ` mod `p` (`χ (-1) = -1`),
    `∑ m, μ_p(m) · star (χ (2m)) = (1 / (i p)) · star (χ 2) · τ(\overline{χ})`. -/
theorem sineMeasure_expect_char_odd {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (χ : DirichletCharacter ℂ p) (hodd : χ (-1) = -1) :
    ∑ m : ZMod p, (sineMeasure p m : ℂ) * star (χ (2 * m)) =
      (1 / (Complex.I * (p : ℂ))) * star (χ 2) * ∑ t : ZMod p, star (χ t) * eZMod p t := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hχ : χ ≠ 1 := by
    intro h1
    have hunit : IsUnit (-1 : ZMod p) := isUnit_iff_ne_zero.mpr (by
      intro h0
      have h2 : ((2 : ℕ) : ZMod p) = 0 := by
        have : (2 : ZMod p) = 0 := by linear_combination -h0 - h0
        simpa using this
      have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdiv
      omega)
    have hval : (1 : DirichletCharacter ℂ p) (-1) = 1 := MulChar.one_apply hunit
    rw [h1, hval] at hodd
    norm_num at hodd
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [sineMeasure_expect_char_common hp χ hχ, hodd, star_neg, star_one]
  congr 1
  field_simp [hpC, hI]
  ring

/-! ## Section 2: Exact `B_1` Variance Identity, Euler Collapses, and Martingale Monotonicity -/

/-- **Exact Finite `B_1` Variance Identity**:
    For every integer `d ≥ 1`,
    `∑_{a = 1}^{d - 1} (a / d - 1/2)^2 = (d - 1)(d - 2) / (12 d)`. -/
theorem bernoulli_B1_sum_sq (d : ℕ) (hd : 1 ≤ d) :
    ∑ a ∈ Finset.Ico 1 d, ((a : ℝ) / (d : ℝ) - 1 / 2) ^ 2 =
      ((d : ℝ) - 1) * ((d : ℝ) - 2) / (12 * (d : ℝ)) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ∑ a ∈ Finset.Ico 1 d, (a : ℝ) = ((d : ℝ) - 1) * (d : ℝ) / 2 := by
    have hind : ∀ n : ℕ, ∑ a ∈ Finset.range n, (a : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsp := Finset.sum_eq_sum_Ico_succ_bot hd (fun a : ℕ => (a : ℝ))
    rw [Nat.cast_zero, zero_add] at hsp
    have hrg : ∑ a ∈ Finset.range d, (a : ℝ) = ∑ a ∈ Finset.Ico 0 d, (a : ℝ) := by
      rw [Nat.Ico_zero_eq_range]
    rw [← hsp, ← hrg, hind d]; ring
  have hsum2 : ∑ a ∈ Finset.Ico 1 d, (a : ℝ) ^ 2 =
      ((d : ℝ) - 1) * (d : ℝ) * (2 * (d : ℝ) - 1) / 6 := by
    have hind : ∀ n : ℕ, ∑ a ∈ Finset.range n, (a : ℝ) ^ 2 =
        ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsp := Finset.sum_eq_sum_Ico_succ_bot hd (fun a : ℕ => (a : ℝ) ^ 2)
    rw [Nat.cast_zero, zero_pow two_ne_zero, zero_add] at hsp
    have hrg : ∑ a ∈ Finset.range d, (a : ℝ) ^ 2 = ∑ a ∈ Finset.Ico 0 d, (a : ℝ) ^ 2 := by
      rw [Nat.Ico_zero_eq_range]
    rw [← hsp, ← hrg, hind d]
  have hexp : ∀ a : ℕ,
      ((a : ℝ) / (d : ℝ) - 1 / 2) ^ 2 =
        (1 / (d : ℝ) ^ 2) * (a : ℝ) ^ 2 - (1 / (d : ℝ)) * (a : ℝ) + (1 / 4 : ℝ) := by
    intro a; ring
  have hcard : ((Finset.Ico 1 d).card : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.card_Ico, Nat.cast_sub hd, Nat.cast_one]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard, hsum2, hsum1]
  field_simp [hdR]
  ring

/-- **Exact Odd-Prime Euler-Factor Collapse**:
    For every `q : ℂ` with `q ≠ 0` and `q ≠ 1`,
    `1 - (q - 1)⁻² + 2 / (q (q - 1)²) - 1 / (q² (q - 1)²) = 1 - q⁻²`. -/
theorem unboundedness_euler_factor_collapse (q : ℂ) (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    1 - 1 / (q - 1) ^ 2 + 2 / (q * (q - 1) ^ 2) - 1 / (q ^ 2 * (q - 1) ^ 2) =
      1 - 1 / q ^ 2 := by
  field_simp [hq0, hq1]
  ring

/-- **Exact `q = 2` Factor Cancellation**:
    For any unit-modulus complex number `z` (`‖z‖ = 1`),
    `star z * (2 * z - z ^ 2) = 2 * (1 - z / 2)`. -/
theorem unboundedness_two_factor_cancel (z : ℂ) (hz : ‖z‖ = 1) :
    star z * (2 * z - z ^ 2) = 2 * (1 - z / 2) := by
  have hmul : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  calc star z * (2 * z - z ^ 2)
      = 2 * (star z * z) - (star z * z) * z := by ring
    _ = 2 * 1 - 1 * z := by rw [hmul]
    _ = 2 * (1 - z / 2) := by ring

/-- **Abstract Martingale Maximum Monotonicity**:
    If for every `r ∈ S₁` there is a nonempty fiber `F r ⊆ S₂` on which the average of `f`
    equals `g r`, then for every `r ∈ S₁` there exists `r' ∈ S₂` with `g r ≤ f r'`. -/
theorem martingale_max_mono {α β : Type*} [DecidableEq β]
    (S₁ : Finset α) (S₂ : Finset β) (F : α → Finset β)
    (f : β → ℝ) (g : α → ℝ)
    (hsub : ∀ r ∈ S₁, F r ⊆ S₂)
    (hne : ∀ r ∈ S₁, (F r).Nonempty)
    (havg : ∀ r ∈ S₁, ((F r).card : ℝ)⁻¹ * ∑ r' ∈ F r, f r' = g r) :
    ∀ r ∈ S₁, ∃ r' ∈ S₂, g r ≤ f r' := by
  intro r hr
  by_contra hnone
  push_neg at hnone
  have hcard_pos : (0 : ℝ) < ((F r).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hne r hr))
  have hlt : ∑ r' ∈ F r, f r' < ∑ _r' ∈ F r, g r :=
    Finset.sum_lt_sum_of_nonempty (hne r hr) fun r' hr' => hnone r' (hsub r hr hr')
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have havg_lt : ((F r).card : ℝ)⁻¹ * ∑ r' ∈ F r, f r' < g r := by
    calc ((F r).card : ℝ)⁻¹ * ∑ r' ∈ F r, f r'
        < ((F r).card : ℝ)⁻¹ * (((F r).card : ℝ) * g r) :=
          mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcard_pos)
      _ = g r := by field_simp [hcard_pos.ne']
  linarith [havg r hr]

/-! ## Section 3: Uniform AM–GM Shifted-Reciprocal Tail Bound -/

private lemma card_int_in_Ico_le_one (a : ℝ) :
    ∀ S : Finset ℕ, (∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) < a + 1) → S.card ≤ 1 := by
  intro S hS
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := hS x hx
  have hy' := hS y hy
  have hlt1 : (x : ℝ) < (y : ℝ) + 1 := by linarith
  have hlt2 : (y : ℝ) < (x : ℝ) + 1 := by linarith
  have hxlt : x < y + 1 := by exact_mod_cast hlt1
  have hylt : y < x + 1 := by exact_mod_cast hlt2
  omega

private lemma card_int_in_Ioc_le_one (a : ℝ) :
    ∀ S : Finset ℕ, (∀ n ∈ S, a < (n : ℝ) ∧ (n : ℝ) ≤ a + 1) → S.card ≤ 1 := by
  intro S hS
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := hS x hx
  have hy' := hS y hy
  have hlt1 : (x : ℝ) < (y : ℝ) + 1 := by linarith
  have hlt2 : (y : ℝ) < (x : ℝ) + 1 := by linarith
  have hxlt : x < y + 1 := by exact_mod_cast hlt1
  have hylt : y < x + 1 := by exact_mod_cast hlt2
  omega

private lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hk1
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have hinv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1pos.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        rw [Real.log_div hkpos.ne' hk1pos.ne', hinv] at hlog
        have hneg : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) =
            -(Real.log (k : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hk1pos.ne' hkpos.ne']; ring
        rw [hneg]
        linarith
      linarith

private lemma sum_inv_sq_Icc_le (P₀ M : ℕ) (hP : 2 ≤ P₀) :
    ∑ n ∈ Finset.Icc P₀ M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / (P₀ : ℝ) := by
  have hPpos : (0 : ℝ) < (P₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP1pos : (0 : ℝ) < ((P₀ : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP
    linarith
  have htel : ∑ n ∈ Finset.Icc P₀ M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((P₀ : ℝ) - 1) := by
    by_cases hle : M < P₀
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · push_neg at hle
      have hterm : ∀ n ∈ Finset.Icc P₀ M,
          (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
        intro n hn
        have hnP : P₀ ≤ n := (Finset.mem_Icc.mp hn).1
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hrhs : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
          field_simp [hn1_pos.ne', hn_pos.ne']
        rw [hrhs]
        exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) (by nlinarith)
      have hsum_le : ∑ n ∈ Finset.Icc P₀ M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
          ∑ n ∈ Finset.Icc P₀ M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum hterm
      have htelesc : ∀ k : ℕ, P₀ ≤ k →
          ∑ n ∈ Finset.Icc P₀ k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            1 / ((P₀ : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          by_cases hj : P₀ ≤ j
          · have hsplit : Finset.Icc P₀ (j + 1) = insert (j + 1) (Finset.Icc P₀ j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j + 1 ∉ Finset.Icc P₀ j := by simp
            rw [hsplit, Finset.sum_insert hnot, ih hj]
            push_cast; ring
          · have hEq : P₀ = j + 1 := by omega
            subst hEq
            simp
      rw [htelesc M hle] at hsum_le
      have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  have h2 : 1 / ((P₀ : ℝ) - 1) ≤ 2 / (P₀ : ℝ) := by
    rw [div_le_div_iff₀ hP1pos hPpos]
    have : (2 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP
    linarith
  linarith

/-- **Uniform AM–GM Shifted-Reciprocal Bound**:
    For every `P₀ ≥ 2`, every `N ≥ P₀`, and every real shift `t₀ : ℝ`,
    `∑_{n = P₀}^N 1 / (n · max(1, |n - t₀|)) ≤ (7 + 2 log P₀) / P₀`. -/
theorem am_gm_reciprocal_shifted_bound (P₀ N : ℕ) (hP : 2 ≤ P₀) (t₀ : ℝ) :
    ∑ n ∈ Finset.Icc P₀ N, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
      (7 + 2 * Real.log (P₀ : ℝ)) / (P₀ : ℝ) := by
  classical
  have hPpos : (0 : ℝ) < (P₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : Finset ℕ := Finset.Icc P₀ N
  let S_near : Finset ℕ := S.filter (fun n : ℕ => |(n : ℝ) - t₀| < (P₀ : ℝ))
  let S_far : Finset ℕ := S.filter (fun n : ℕ => (P₀ : ℝ) ≤ |(n : ℝ) - t₀|)
  have hsplit : ∑ n ∈ S, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) =
      (∑ n ∈ S_near, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|)) +
      (∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n : ℕ => |(n : ℝ) - t₀| < (P₀ : ℝ))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_filter, not_lt, S_far]
  -- Part 1: Near set `|n - t₀| < P₀`, partitioned by `r = ⌊|n - t₀|⌋ ∈ {0, 1, ..., P₀ - 1}`
  have hnear : ∑ n ∈ S_near, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
      (4 + 2 * Real.log (P₀ : ℝ)) / (P₀ : ℝ) := by
    let bin : ℕ → Finset ℕ := fun r =>
      S_near.filter (fun n : ℕ => (r : ℝ) ≤ |(n : ℝ) - t₀| ∧ |(n : ℝ) - t₀| < ((r + 1 : ℕ) : ℝ))
    have hcov : S_near ⊆ (Finset.range P₀).biUnion bin := by
      intro n hn
      have hlt : |(n : ℝ) - t₀| < (P₀ : ℝ) := (Finset.mem_filter.mp hn).2
      have hnn : 0 ≤ |(n : ℝ) - t₀| := abs_nonneg _
      let r : ℕ := Nat.floor |(n : ℝ) - t₀|
      have hr_lt : r < P₀ := (Nat.floor_lt hnn).mpr hlt
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      refine Finset.mem_filter.mpr ⟨hn, Nat.floor_le hnn, ?_⟩
      push_cast
      exact Nat.lt_floor_add_one _
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range P₀) : Set ℕ) bin := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      have hlt1 : (r₁ : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1.1 h2.2
      have hlt2 : (r₂ : ℝ) < ((r₁ + 1 : ℕ) : ℝ) := lt_of_le_of_lt h2.1 h1.2
      have hnat1 : r₁ < r₂ + 1 := by exact_mod_cast hlt1
      have hnat2 : r₂ < r₁ + 1 := by exact_mod_cast hlt2
      omega
    have hcard_bin : ∀ r : ℕ, (bin r).card ≤ 2 := by
      intro r
      let B_pos : Finset ℕ := (bin r).filter (fun n : ℕ => t₀ ≤ (n : ℝ))
      let B_neg : Finset ℕ := (bin r).filter (fun n : ℕ => (n : ℝ) < t₀)
      have hunion : bin r = B_pos ∪ B_neg := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter, B_pos, B_neg]
        constructor
        · intro h; rcases le_or_gt t₀ (n : ℝ) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have h1 : B_pos.card ≤ 1 := by
        apply card_int_in_Ico_le_one (t₀ + (r : ℝ))
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        have hge := (Finset.mem_filter.mp hn).2
        have habs := (Finset.mem_filter.mp hmem).2
        rw [abs_of_nonneg (by linarith)] at habs
        push_cast at habs
        exact ⟨by linarith, by linarith⟩
      have h2 : B_neg.card ≤ 1 := by
        apply card_int_in_Ioc_le_one (t₀ - ((r + 1 : ℕ) : ℝ))
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        have hlt := (Finset.mem_filter.mp hn).2
        have habs := (Finset.mem_filter.mp hmem).2
        rw [abs_of_neg (by linarith)] at habs
        push_cast at habs ⊢
        exact ⟨by linarith, by linarith⟩
      calc (bin r).card = (B_pos ∪ B_neg).card := by rw [hunion]
        _ ≤ B_pos.card + B_neg.card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by omega
    have hbin_sum : ∀ r ∈ Finset.range P₀,
        ∑ n ∈ bin r, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
          2 / ((P₀ : ℝ) * max 1 (r : ℝ)) := by
      intro r _
      have hle_each : ∀ n ∈ bin r,
          (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤ 1 / ((P₀ : ℝ) * max 1 (r : ℝ)) := by
        intro n hn
        have hn_near : n ∈ S_near := (Finset.mem_filter.mp hn).1
        have hn_S : n ∈ S := (Finset.mem_filter.mp hn_near).1
        have hnP : (P₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_S).1
        have hr_le : (r : ℝ) ≤ |(n : ℝ) - t₀| := (Finset.mem_filter.mp hn).2.1
        have hmax_le : max (1 : ℝ) (r : ℝ) ≤ max 1 |(n : ℝ) - t₀| := max_le_max_left 1 hr_le
        have hden_pos : (0 : ℝ) < (P₀ : ℝ) * max 1 (r : ℝ) :=
          mul_pos hPpos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
        exact one_div_le_one_div_of_le hden_pos (mul_le_mul hnP hmax_le (by positivity) (by linarith))
      calc ∑ n ∈ bin r, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|)
          ≤ ∑ _n ∈ bin r, (1 : ℝ) / ((P₀ : ℝ) * max 1 (r : ℝ)) := Finset.sum_le_sum hle_each
        _ = ((bin r).card : ℝ) * (1 / ((P₀ : ℝ) * max 1 (r : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / ((P₀ : ℝ) * max 1 (r : ℝ))) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast hcard_bin r
            · positivity
        _ = 2 / ((P₀ : ℝ) * max 1 (r : ℝ)) := by ring
    have hsum_step : ∑ n ∈ S_near, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
        ∑ r ∈ Finset.range P₀, (2 : ℝ) / ((P₀ : ℝ) * max 1 (r : ℝ)) := by
      calc ∑ n ∈ S_near, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|)
          ≤ ∑ n ∈ (Finset.range P₀).biUnion bin, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
        _ = ∑ r ∈ Finset.range P₀, ∑ n ∈ bin r, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) :=
            Finset.sum_biUnion hdisj
        _ ≤ ∑ r ∈ Finset.range P₀, (2 : ℝ) / ((P₀ : ℝ) * max 1 (r : ℝ)) :=
            Finset.sum_le_sum hbin_sum
    have hsplit_r : ∑ r ∈ Finset.range P₀, (2 : ℝ) / ((P₀ : ℝ) * max 1 (r : ℝ)) =
        2 / (P₀ : ℝ) + (2 / (P₀ : ℝ)) * ∑ r ∈ Finset.Icc 1 (P₀ - 1), (1 : ℝ) / (r : ℝ) := by
      have h0 : (0 : ℕ) ∈ Finset.range P₀ := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0]
      have hterm0 : (2 : ℝ) / ((P₀ : ℝ) * max 1 ((0 : ℕ) : ℝ)) = 2 / (P₀ : ℝ) := by
        simp [max_eq_left zero_le_one]
      rw [hterm0]
      congr 1
      have her : (Finset.range P₀).erase 0 = Finset.Icc 1 (P₀ - 1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [her, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      rw [max_eq_right hr1]; ring
    have hharm : ∑ r ∈ Finset.Icc 1 (P₀ - 1), (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (P₀ : ℝ) := by
      have h1 := harmonic_le_one_add_log (P₀ - 1) (by omega)
      have hlog : Real.log ((P₀ - 1 : ℕ) : ℝ) ≤ Real.log (P₀ : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : P₀ - 1 ≤ P₀))
      linarith
    rw [hsplit_r] at hsum_step
    have h2P : (0 : ℝ) ≤ 2 / (P₀ : ℝ) := by positivity
    have hbound : 2 / (P₀ : ℝ) + (2 / (P₀ : ℝ)) * ∑ r ∈ Finset.Icc 1 (P₀ - 1), (1 : ℝ) / (r : ℝ) ≤
        2 / (P₀ : ℝ) + (2 / (P₀ : ℝ)) * (1 + Real.log (P₀ : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left hharm h2P]
    have heq : 2 / (P₀ : ℝ) + (2 / (P₀ : ℝ)) * (1 + Real.log (P₀ : ℝ)) =
        (4 + 2 * Real.log (P₀ : ℝ)) / (P₀ : ℝ) := by ring
    linarith
  -- Part 2: Far set `|n - t₀| ≥ P₀` via AM–GM: `1/(ab) ≤ 1/(2a^2) + 1/(2b^2)`
  have hfar : ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤ 3 / (P₀ : ℝ) := by
    have hamgm : ∀ n ∈ S_far,
        (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
          (1 / 2 : ℝ) * (1 / ((n : ℝ) ^ 2)) + (1 / 2 : ℝ) * (1 / (|(n : ℝ) - t₀| ^ 2)) := by
      intro n hn
      have hgeP : (P₀ : ℝ) ≤ |(n : ℝ) - t₀| := (Finset.mem_filter.mp hn).2
      have hge1 : (1 : ℝ) ≤ |(n : ℝ) - t₀| := by
        have : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ P₀)
        linarith
      rw [max_eq_right hge1]
      have hsq : 0 ≤ (1 / (n : ℝ) - 1 / |(n : ℝ) - t₀|) ^ 2 := sq_nonneg _
      have hmul : (1 : ℝ) / ((n : ℝ) * |(n : ℝ) - t₀|) = (1 / (n : ℝ)) * (1 / |(n : ℝ) - t₀|) := by
        ring
      have hsq1 : (1 / (n : ℝ)) ^ 2 = 1 / ((n : ℝ) ^ 2) := by ring
      have hsq2 : (1 / |(n : ℝ) - t₀|) ^ 2 = 1 / (|(n : ℝ) - t₀| ^ 2) := by ring
      rw [hmul]; nlinarith
    have hsum_split : ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|) ≤
        (1 / 2 : ℝ) * ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ∑ n ∈ S_far, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) := by
      calc ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) * max 1 |(n : ℝ) - t₀|)
          ≤ ∑ n ∈ S_far, ((1 / 2 : ℝ) * (1 / ((n : ℝ) ^ 2)) +
              (1 / 2 : ℝ) * (1 / (|(n : ℝ) - t₀| ^ 2))) := Finset.sum_le_sum hamgm
        _ = (1 / 2 : ℝ) * ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) ^ 2) +
            (1 / 2 : ℝ) * ∑ n ∈ S_far, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpartA : ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / (P₀ : ℝ) := by
      calc ∑ n ∈ S_far, (1 : ℝ) / ((n : ℝ) ^ 2)
          ≤ ∑ n ∈ S, (1 : ℝ) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ 2 / (P₀ : ℝ) := sum_inv_sq_Icc_le P₀ N hP
    -- For part B: bin S_far by `r = ⌊|n - t₀|⌋ ∈ [P₀, M]` where `M := max P₀ (N + ⌈|t₀|⌉₊ + 1)`
    let M : ℕ := max P₀ (N + Nat.ceil |t₀| + 1)
    let binF : ℕ → Finset ℕ := fun r =>
      S_far.filter (fun n : ℕ => (r : ℝ) ≤ |(n : ℝ) - t₀| ∧ |(n : ℝ) - t₀| < ((r + 1 : ℕ) : ℝ))
    have hcovF : S_far ⊆ (Finset.Icc P₀ M).biUnion binF := by
      intro n hn
      have hn_S : n ∈ S := (Finset.mem_filter.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn_S).2
      have hgeP : (P₀ : ℝ) ≤ |(n : ℝ) - t₀| := (Finset.mem_filter.mp hn).2
      have hnn : 0 ≤ |(n : ℝ) - t₀| := abs_nonneg _
      let r : ℕ := Nat.floor |(n : ℝ) - t₀|
      have hrP : P₀ ≤ r := (Nat.le_floor_iff hnn).mpr hgeP
      have hle_abs : |(n : ℝ) - t₀| ≤ (n : ℝ) + |t₀| := by
        calc |(n : ℝ) - t₀| = |(n : ℝ) + (-t₀)| := by ring_nf
          _ ≤ |(n : ℝ)| + |-t₀| := abs_add_le _ _
          _ = (n : ℝ) + |t₀| := by rw [abs_of_nonneg (Nat.cast_nonneg n), abs_neg]
      have hle_M : |(n : ℝ) - t₀| < (M : ℝ) + 1 := by
        have h1 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        have h2 : |t₀| ≤ (Nat.ceil |t₀| : ℝ) := Nat.le_ceil _
        have h3 : ((N + Nat.ceil |t₀| + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_max_right P₀ (N + Nat.ceil |t₀| + 1)
        push_cast at h3; linarith
      have hrM : r ≤ M := by
        have hlt : r < M + 1 := (Nat.floor_lt hnn).mpr (by push_cast; linarith)
        omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hrP, hrM⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨hn, Nat.floor_le hnn, ?_⟩
      push_cast; exact Nat.lt_floor_add_one _
    have hdisjF : Set.PairwiseDisjoint (↑(Finset.Icc P₀ M) : Set ℕ) binF := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      have hlt1 : (r₁ : ℝ) < ((r₂ + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1.1 h2.2
      have hlt2 : (r₂ : ℝ) < ((r₁ + 1 : ℕ) : ℝ) := lt_of_le_of_lt h2.1 h1.2
      have hnat1 : r₁ < r₂ + 1 := by exact_mod_cast hlt1
      have hnat2 : r₂ < r₁ + 1 := by exact_mod_cast hlt2
      omega
    have hcardF : ∀ r : ℕ, (binF r).card ≤ 2 := by
      intro r
      let B_pos : Finset ℕ := (binF r).filter (fun n : ℕ => t₀ ≤ (n : ℝ))
      let B_neg : Finset ℕ := (binF r).filter (fun n : ℕ => (n : ℝ) < t₀)
      have hunion : binF r = B_pos ∪ B_neg := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter, B_pos, B_neg]
        constructor
        · intro h; rcases le_or_gt t₀ (n : ℝ) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have h1 : B_pos.card ≤ 1 := by
        apply card_int_in_Ico_le_one (t₀ + (r : ℝ))
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        have hge := (Finset.mem_filter.mp hn).2
        have habs := (Finset.mem_filter.mp hmem).2
        rw [abs_of_nonneg (by linarith)] at habs
        push_cast at habs; exact ⟨by linarith, by linarith⟩
      have h2 : B_neg.card ≤ 1 := by
        apply card_int_in_Ioc_le_one (t₀ - ((r + 1 : ℕ) : ℝ))
        intro n hn
        have hmem := (Finset.mem_filter.mp hn).1
        have hlt := (Finset.mem_filter.mp hn).2
        have habs := (Finset.mem_filter.mp hmem).2
        rw [abs_of_neg (by linarith)] at habs
        push_cast at habs ⊢; exact ⟨by linarith, by linarith⟩
      calc (binF r).card = (B_pos ∪ B_neg).card := by rw [hunion]
        _ ≤ B_pos.card + B_neg.card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by omega
    have hpartB : ∑ n ∈ S_far, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) ≤ 4 / (P₀ : ℝ) := by
      have hbin_le : ∀ r ∈ Finset.Icc P₀ M,
          ∑ n ∈ binF r, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) ≤ 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
        intro r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hr).1; omega)
        have heach : ∀ n ∈ binF r, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) ≤ (1 : ℝ) / ((r : ℝ) ^ 2) := by
          intro n hn
          have hge : (r : ℝ) ≤ |(n : ℝ) - t₀| := (Finset.mem_filter.mp hn).2.1
          exact one_div_le_one_div_of_le (sq_pos_of_pos hr_pos)
            (pow_le_pow_left₀ hr_pos.le hge 2)
        calc ∑ n ∈ binF r, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2)
            ≤ ∑ _n ∈ binF r, (1 : ℝ) / ((r : ℝ) ^ 2) := Finset.sum_le_sum heach
          _ = ((binF r).card : ℝ) * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hcardF r
              · positivity
      calc ∑ n ∈ S_far, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2)
          ≤ ∑ n ∈ (Finset.Icc P₀ M).biUnion binF, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcovF (fun _ _ _ => by positivity)
        _ = ∑ r ∈ Finset.Icc P₀ M, ∑ n ∈ binF r, (1 : ℝ) / (|(n : ℝ) - t₀| ^ 2) :=
            Finset.sum_biUnion hdisjF
        _ ≤ ∑ r ∈ Finset.Icc P₀ M, 2 * ((1 : ℝ) / ((r : ℝ) ^ 2)) := Finset.sum_le_sum hbin_le
        _ = 2 * ∑ r ∈ Finset.Icc P₀ M, (1 : ℝ) / ((r : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ 2 * (2 / (P₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le P₀ M hP) (by norm_num)
        _ = 4 / (P₀ : ℝ) := by ring
    have hcomb : (1 / 2 : ℝ) * (2 / (P₀ : ℝ)) + (1 / 2 : ℝ) * (4 / (P₀ : ℝ)) = 3 / (P₀ : ℝ) := by
      ring
    linarith
  rw [hsplit]
  have htot : (4 + 2 * Real.log (P₀ : ℝ)) / (P₀ : ℝ) + 3 / (P₀ : ℝ) =
      (7 + 2 * Real.log (P₀ : ℝ)) / (P₀ : ℝ) := by ring
  linarith

end SingularSeries
