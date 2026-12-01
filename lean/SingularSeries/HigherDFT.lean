import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Higher-Dimensional Local Singular Series Factors and Complete m-D DFT

This module formalizes **Proposition 2.9 (1)–(3)** of the paper unconditionally
and without `sorry`:

1. `fLocal_marginal_projection` (all odd primes `p ≥ 3`) and
   `fLocal_marginal_projection_two` (`p = 2`, even `h`): Marginal projection over `j_m mod p`.
2. `fLocal_endpoint_average`: Endpoint averaging over `h mod p` (all odd primes `p ≥ 3`).
3. `fLocal_mD_dft`: Complete closed-form `m`-dimensional discrete Fourier transform
   of `f_{m+2, p}(j_1, ..., j_m; h)` for all `m ≥ 1` and all odd primes `p ≥ 3`.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

section AdditiveChar

/-- Standard additive character `e(x / p) = exp(2πi · x.val / p)` on `ZMod p`. -/
noncomputable def eZMod (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

lemma eZMod_zero (p : ℕ) : eZMod p 0 = 1 := by
  simp [eZMod]

lemma eZMod_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    eZMod p (x + y) = eZMod p x * eZMod p y := by
  unfold eZMod
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) -
      (((x.val + y.val) / p : ℕ) : ℤ) * (p : ℤ) := by
    have hdiv := Nat.div_add_mod (x.val + y.val) p
    have hmod : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
    have hdivZ : (p : ℤ) * (((x.val + y.val) / p : ℕ) : ℤ) + ((x + y).val : ℤ) =
        (x.val : ℤ) + (y.val : ℤ) := by
      rw [hmod]
      exact_mod_cast hdiv
    linarith
  set q : ℕ := (x.val + y.val) / p
  have hvalC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (q : ℂ) * (p : ℂ) := by
    exact_mod_cast hval
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (p : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
       2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ)) +
      ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hvalC]
    push_cast
    field_simp [hp]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma eZMod_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    eZMod p (-x) = (eZMod p x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← eZMod_add, neg_add_cancel, eZMod_zero]

lemma eZMod_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    eZMod p a ≠ 1 := by
  unfold eZMod
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have ha_lt : a.val < p := a.val_lt
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hratio : ((a.val : ℂ) / (p : ℂ)) = (n : ℂ) := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((a.val : ℂ) / (p : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmul
  have hratioR : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    apply Complex.ofReal_inj.mp
    push_cast
    exact hratio
  have h0 : (0 : ℝ) < (n : ℝ) := by
    rw [← hratioR]
    exact div_pos (Nat.cast_pos.mpr ha_pos) hp_pos
  have h1 : (n : ℝ) < 1 := by
    rw [← hratioR, div_lt_one hp_pos]
    exact Nat.cast_lt.mpr ha_lt
  have h0Z : (0 : ℤ) < n := by exact_mod_cast h0
  have h1Z : n < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- Exact orthogonality of `eZMod p`: `∑ x, eZMod p (a * x) = p` if `a = 0`, else `0`. -/
lemma sum_eZMod_mul {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, eZMod p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eZMod_zero, ZMod.card]
  · simp only [ha, ↓reduceIte]
    set S : ℂ := ∑ x : ZMod p, eZMod p (a * x)
    have hshift : eZMod p a * S = S := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod p, eZMod p a * eZMod p (a * x) = eZMod p (a * (x + 1)) := by
        intro x
        rw [← eZMod_add]
        congr 1
        ring
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
    have hsub : (eZMod p a - 1) * S = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eZMod_ne_one_of_ne_zero ha))

lemma eZMod_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (f : ι → ZMod p) :
    eZMod p (∑ i ∈ s, f i) = ∏ i ∈ s, eZMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eZMod_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eZMod_add, ih]

end AdditiveChar

section LocalDefs

/-- Number of distinct residues in a Finset `S` of `ZMod p`. -/
def nuSet {p : ℕ} (S : Finset (ZMod p)) : ℕ := S.card

/-- Image finset `{0, j_1, ..., j_m}` in `ZMod p`. -/
def tupleSet0 {m p : ℕ} (j : Fin m → ZMod p) : Finset (ZMod p) :=
  insert 0 (Finset.univ.image j)

/-- Image finset `{0, j_1, ..., j_m, h}` in `ZMod p`. -/
def tupleSet0h {m p : ℕ} (j : Fin m → ZMod p) (h : ZMod p) : Finset (ZMod p) :=
  insert h (tupleSet0 j)

/-- Slot-indexed unconditioned local `(m+1)`-point factor `\widetilde{\mathfrak{S}}_{m+1,p}(0, j)`. -/
noncomputable def SLocalTilde (m p : ℕ) (j : Fin m → ZMod p) : ℂ :=
  ((p : ℂ) / ((p : ℂ) - 1)) ^ (m + 1) * (1 - ((tupleSet0 j).card : ℂ) / (p : ℂ))

/-- Conditional `(m+2)`-point local factor `f_{m+2,p}(j_1, ..., j_m; h)`. -/
noncomputable def fLocal (m p : ℕ) (j : Fin m → ZMod p) (h : ZMod p) : ℂ :=
  ((p : ℂ) ^ m * ((p : ℂ) - ((tupleSet0h j h).card : ℂ))) /
    (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))

/-- Key indicator identity: `p - ν_p({0, j_1, ..., j_m, h}) = ∑_{x ≠ 0, h} ∏_i (1 - 1_{j_i = x})`. -/
lemma p_sub_nu_eq_sum_indicator {m p : ℕ} [NeZero p] (j : Fin m → ZMod p) (h : ZMod p) :
    ((p : ℂ) - ((tupleSet0h j h).card : ℂ)) =
      ∑ x ∈ (Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h)),
        ∏ i : Fin m, (1 - (if j i = x then (1 : ℂ) else 0)) := by
  have hcompl : (Finset.univ \ tupleSet0h j h).card = p - (tupleSet0h j h).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  have hle : (tupleSet0h j h).card ≤ p := by
    simpa [ZMod.card] using Finset.card_le_univ (tupleSet0h j h)
  have hlhs : ((p : ℂ) - ((tupleSet0h j h).card : ℂ)) = ((Finset.univ \ tupleSet0h j h).card : ℂ) := by
    rw [hcompl, Nat.cast_sub hle]
  rw [hlhs, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  symm
  have hterm : ∀ x : ZMod p,
      (∏ i : Fin m, (1 - (if j i = x then (1 : ℂ) else 0))) =
        if ∀ i : Fin m, j i ≠ x then (1 : ℂ) else 0 := by
    intro x
    by_cases hall : ∀ i : Fin m, j i ≠ x
    · simp [hall]
    · push_neg at hall
      rcases hall with ⟨i₀, hi₀⟩
      rw [if_neg (by push_neg; exact ⟨i₀, hi₀⟩)]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    tupleSet0h, tupleSet0, Finset.mem_insert, Finset.mem_image, not_or, not_exists]
  tauto

/-- **Proposition 2.9(1) (Marginal projection)** for every prime `p ≥ 3` and all `m ≥ 1`. -/
theorem fLocal_marginal_projection {m p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (j : Fin m → ZMod p) (h : ZMod p) :
    ((p : ℂ)⁻¹) * ∑ y : ZMod p, fLocal (m + 1) p (Fin.snoc (α := fun _ => ZMod p) j y) h =
      fLocal m p j h := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hden_h : (p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ) ≠ 0 := by
    have hcard : ({0, h} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    have hlt : (({0, h} : Finset (ZMod p)).card : ℝ) < (p : ℝ) := by
      exact_mod_cast (by omega : ({0, h} : Finset (ZMod p)).card < p)
    exact sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  unfold fLocal
  simp_rw [p_sub_nu_eq_sum_indicator]
  have hpull :
      ∑ y : ZMod p,
        ((p : ℂ) ^ (m + 1) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod p) j y i = x then (1 : ℂ) else 0)) /
          (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) =
      ((p : ℂ) ^ (m + 1) /
          (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))) *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
          (∏ i : Fin m, (1 - if j i = x then (1 : ℂ) else 0)) *
            ∑ y : ZMod p, (1 - if y = x then (1 : ℂ) else 0) := by
    have hrew : ∀ y : ZMod p,
        ((p : ℂ) ^ (m + 1) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod p) j y i = x then (1 : ℂ) else 0)) /
          (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) =
        ((p : ℂ) ^ (m + 1) /
            (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod p) j y i = x then (1 : ℂ) else 0) :=
      fun _ => mul_div_right_comm _ _ _
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc]
  rw [hpull]
  have hinner : ∀ x : ZMod p, ∑ y : ZMod p, (1 - if y = x then (1 : ℂ) else 0) = (p : ℂ) - 1 := by
    intro x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    simp
  simp_rw [hinner, ← Finset.sum_mul]
  field_simp [hpC, hpm1, hden_h]
  ring

/-- **Proposition 2.9(1) (Marginal projection at `p = 2`, even `h`)**:
    For `p = 2`, `h = 0 : ZMod 2`, and all `m ≥ 0`,
    `(1/2) ∑_{y : ZMod 2} fLocal (m + 1) 2 (snoc j y) 0 = fLocal m 2 j 0`. -/
theorem fLocal_marginal_projection_two {m : ℕ} (j : Fin m → ZMod 2) :
    ((2 : ℂ)⁻¹) * ∑ y : ZMod 2, fLocal (m + 1) 2 (Fin.snoc (α := fun _ => ZMod 2) j y) 0 =
      fLocal m 2 j 0 := by
  have hden0 : (2 : ℂ) - (({0, (0 : ZMod 2)} : Finset (ZMod 2)).card : ℂ) ≠ 0 := by
    have hcard : ({0, (0 : ZMod 2)} : Finset (ZMod 2)).card = 1 := by simp
    rw [hcard]; norm_num
  unfold fLocal
  simp_rw [p_sub_nu_eq_sum_indicator]
  simp only [Nat.cast_ofNat]
  have hpull :
      ∑ y : ZMod 2,
        ((2 : ℂ) ^ (m + 1) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 => x ≠ 0 ∧ x ≠ 0),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod 2) j y i = x then (1 : ℂ) else 0)) /
          (((2 : ℂ) - 1) ^ (m + 1) * ((2 : ℂ) - (({0, (0 : ZMod 2)} : Finset (ZMod 2)).card : ℂ))) =
      ((2 : ℂ) ^ (m + 1) /
          (((2 : ℂ) - 1) ^ (m + 1) * ((2 : ℂ) - (({0, (0 : ZMod 2)} : Finset (ZMod 2)).card : ℂ)))) *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 => x ≠ 0 ∧ x ≠ 0),
          (∏ i : Fin m, (1 - if j i = x then (1 : ℂ) else 0)) *
            ∑ y : ZMod 2, (1 - if y = x then (1 : ℂ) else 0) := by
    have hrew : ∀ y : ZMod 2,
        ((2 : ℂ) ^ (m + 1) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 => x ≠ 0 ∧ x ≠ 0),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod 2) j y i = x then (1 : ℂ) else 0)) /
          (((2 : ℂ) - 1) ^ (m + 1) * ((2 : ℂ) - (({0, (0 : ZMod 2)} : Finset (ZMod 2)).card : ℂ))) =
        ((2 : ℂ) ^ (m + 1) /
            (((2 : ℂ) - 1) ^ (m + 1) * ((2 : ℂ) - (({0, (0 : ZMod 2)} : Finset (ZMod 2)).card : ℂ)))) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod 2 => x ≠ 0 ∧ x ≠ 0),
            ∏ i : Fin (m + 1), (1 - if Fin.snoc (α := fun _ => ZMod 2) j y i = x then (1 : ℂ) else 0) :=
      fun _ => mul_div_right_comm _ _ _
    simp_rw [hrew, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snoc]
  rw [hpull]
  have hinner : ∀ x : ZMod 2, ∑ y : ZMod 2, (1 - if y = x then (1 : ℂ) else 0) = (2 : ℂ) - 1 := by
    intro x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    simp
  simp_rw [hinner, ← Finset.sum_mul]
  have h2m1 : (2 : ℂ) - 1 ≠ 0 := by norm_num
  field_simp [h2m1, hden0]
  ring

/-- **Proposition 2.9(2) (Endpoint averaging)** for every odd prime `p ≥ 3` and all `m ≥ 1`. -/
theorem fLocal_endpoint_average {m p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (j : Fin m → ZMod p) :
    ((p : ℂ)⁻¹) * ∑ h : ZMod p, fLocal m p j h = SLocalTilde m p j := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  -- Split `h = 0` vs `h ≠ 0`
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  -- Compute `h = 0` term
  have h0_card : ({0, (0 : ZMod p)} : Finset (ZMod p)).card = 1 := by simp
  have h0_set : tupleSet0h j (0 : ZMod p) = tupleSet0 j := by
    simp [tupleSet0h, tupleSet0]
  have h0_term : fLocal m p j 0 =
      ((p : ℂ) ^ m * ((p : ℂ) - ((tupleSet0 j).card : ℂ))) / (((p : ℂ) - 1) ^ (m + 1)) := by
    unfold fLocal
    rw [h0_card, h0_set]
    simp [pow_succ, mul_assoc]
  -- Compute `h ≠ 0` sum via indicator identity
  have hne_card : ∀ h : ZMod p, h ≠ 0 → ({0, h} : Finset (ZMod p)).card = 2 := by
    intro h hh
    rw [Finset.card_pair hh.symm]
  have hne_sum :
      ∑ h ∈ Finset.univ.erase (0 : ZMod p), fLocal m p j h =
        ((p : ℂ) ^ m * ((p : ℂ) - ((tupleSet0 j).card : ℂ))) / ((p : ℂ) - 1) ^ m := by
    have hrew : ∀ h ∈ Finset.univ.erase (0 : ZMod p),
        fLocal m p j h =
          ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ m * ((p : ℂ) - 2))) *
            ∑ x ∈ (Finset.univ \ tupleSet0 j), (if x ≠ h then (1 : ℂ) else 0) := by
      intro h hh
      have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
      unfold fLocal
      rw [hne_card h hh0, mul_div_right_comm]
      simp only [Nat.cast_ofNat]
      congr 1
      have hsub : (Finset.univ \ tupleSet0h j h).card = p - (tupleSet0h j h).card := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      have hle : (tupleSet0h j h).card ≤ p := by
        simpa [ZMod.card] using Finset.card_le_univ (tupleSet0h j h)
      have hlhs : ((p : ℂ) - ((tupleSet0h j h).card : ℂ)) =
          ((Finset.univ \ tupleSet0h j h).card : ℂ) := by
        rw [hsub, Nat.cast_sub hle]
      rw [hlhs, Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1
      ext x
      simp [tupleSet0h]
      tauto
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ x ∈ Finset.univ \ tupleSet0 j,
        ∑ h ∈ Finset.univ.erase (0 : ZMod p), (if x ≠ h then (1 : ℂ) else 0) = (p : ℂ) - 2 := by
      intro x hx
      have hx0 : x ≠ 0 := by
        intro hEq
        subst hEq
        simp [tupleSet0] at hx
      have hxmem : x ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (Finset.univ.erase (0 : ZMod p)).filter (fun h => x ≠ h) =
          (Finset.univ.erase (0 : ZMod p)).erase x := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_comm]
        tauto
      rw [hfilt, Finset.card_erase_of_mem hxmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      have hp2 : 2 ≤ p := by omega
      have hsub2 : p - 1 - 1 = p - 2 := by omega
      rw [hsub2, Nat.cast_sub hp2]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hcard_sdiff : ((Finset.univ \ tupleSet0 j).card : ℂ) = (p : ℂ) - ((tupleSet0 j).card : ℂ) := by
      rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      have hle : (tupleSet0 j).card ≤ p := by
        simpa [ZMod.card] using Finset.card_le_univ (tupleSet0 j)
      rw [Nat.cast_sub hle]
    rw [hcard_sdiff]
    field_simp [hpm1, hpm2]
    ring
  rw [h0_term, hne_sum]
  unfold SLocalTilde
  field_simp [hpC, hpm1]
  ring

/-- `m`-dimensional discrete Fourier transform of `f_{m+2, p}(·; h)` at `a : Fin m → ZMod p`. -/
noncomputable def fLocalDFT (m p : ℕ) [NeZero p] (a : Fin m → ZMod p) (h : ZMod p) : ℂ :=
  ((p : ℂ) ^ m)⁻¹ * ∑ j : Fin m → ZMod p,
    fLocal m p j h * eZMod p (- ∑ i : Fin m, a i * j i)

/-- **Proposition 2.9(3) (Complete `m`-dimensional DFT)** for ALL `m ≥ 1` and ALL odd primes `p ≥ 3`. -/
theorem fLocal_mD_dft {m p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a : Fin m → ZMod p) (h : ZMod p) :
    let t : ℕ := (Finset.univ.filter (fun i : Fin m => a i ≠ 0)).card
    let A : ZMod p := ∑ i : Fin m, a i
    fLocalDFT m p a h =
      if A = 0 then
        ((-1 : ℂ) ^ t) / (((p : ℂ) - 1) ^ t)
      else if h = 0 then
        ((-1 : ℂ) ^ (t - 1)) / (((p : ℂ) - 1) ^ (t + 1))
      else
        ((-1 : ℂ) ^ (t - 1) * (1 + eZMod p (-A * h))) / (((p : ℂ) - 1) ^ t * ((p : ℂ) - 2)) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hden_h : (p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ) ≠ 0 := by
    have hcard : ({0, h} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    have hlt : (({0, h} : Finset (ZMod p)).card : ℝ) < (p : ℝ) := by
      exact_mod_cast (by omega : ({0, h} : Finset (ZMod p)).card < p)
    exact sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  intro t A
  -- Step 1: Substitute indicator identity and interchange `j` and `x` sums
  unfold fLocalDFT fLocal
  simp_rw [p_sub_nu_eq_sum_indicator]
  have hstep1 :
      ((p : ℂ) ^ m)⁻¹ *
        ∑ j : Fin m → ZMod p,
          ((p : ℂ) ^ m *
            ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
              ∏ i : Fin m, (1 - if j i = x then (1 : ℂ) else 0)) /
            (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) *
          eZMod p (-∑ i : Fin m, a i * j i) =
      (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
          ∏ i : Fin m, ∑ y : ZMod p, (1 - if y = x then (1 : ℂ) else 0) * eZMod p (-(a i * y)) := by
    have hterm : ∀ j : Fin m → ZMod p,
        ((p : ℂ) ^ m *
            ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
              ∏ i : Fin m, (1 - if j i = x then (1 : ℂ) else 0)) /
            (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) *
          eZMod p (-∑ i : Fin m, a i * j i) =
        ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h),
            ∏ i : Fin m, ((1 - if j i = x then (1 : ℂ) else 0) * eZMod p (-(a i * j i))) := by
      intro j
      have hexp : eZMod p (-∑ i : Fin m, a i * j i) = ∏ i : Fin m, eZMod p (-(a i * j i)) := by
        rw [← Finset.sum_neg_distrib, eZMod_sum]
      rw [hexp, mul_div_right_comm, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← mul_assoc]
    have hcancel : ((p : ℂ) ^ m)⁻¹ *
        ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))) =
        (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))⁻¹ := by
      field_simp [hpC, hpm1, hden_h]
    rw [hcancel]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sum]
  rw [hstep1]
  -- Step 2: Evaluate each 1D inner sum over `y : ZMod p`
  have h1d : ∀ (i : Fin m) (x : ZMod p),
      ∑ y : ZMod p, (1 - if y = x then (1 : ℂ) else 0) * eZMod p (-(a i * y)) =
        if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x)) := by
    intro i x
    have hsplit : ∀ y : ZMod p,
        (1 - if y = x then (1 : ℂ) else 0) * eZMod p (-(a i * y)) =
          eZMod p ((-a i) * y) - (if y = x then eZMod p (-(a i * y)) else 0) := by
      intro y
      split_ifs with hy
      · simp [hy, neg_mul]
      · simp [neg_mul]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [sum_eZMod_mul (-a i)]
    by_cases hai : a i = 0
    · simp [hai, eZMod_zero]
    · have hne : -a i ≠ 0 := neg_ne_zero.mpr hai
      simp [hai, hne]
  simp_rw [h1d]
  -- Step 3: Factor the product over `i : Fin m` into `a i = 0` (`m - t` factors) and `a i ≠ 0` (`t` factors)
  have hprod_x : ∀ x : ZMod p,
      (∏ i : Fin m, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) =
        ((p : ℂ) - 1) ^ (m - t) * (-1 : ℂ) ^ t * eZMod p (-A * x) := by
    intro x
    set T := Finset.univ.filter (fun i : Fin m => a i ≠ 0)
    have hcompl : (Finset.univ \ T) = Finset.univ.filter (fun i : Fin m => a i = 0) := by
      ext i; simp [T]
    have hsplit_prod :
        (∏ i : Fin m, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) =
        (∏ i ∈ Finset.univ \ T, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) *
        (∏ i ∈ T, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    rw [hsplit_prod]
    have hzero_part :
        (∏ i ∈ Finset.univ \ T, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) =
        ((p : ℂ) - 1) ^ (m - t) := by
      have hcongr : ∀ i ∈ Finset.univ \ T,
          (if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) = (p : ℂ) - 1 := by
        intro i hi
        rw [hcompl] at hi
        simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      rw [Finset.card_sdiff (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    have hnz_part :
        (∏ i ∈ T, if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) =
        (-1 : ℂ) ^ t * eZMod p (-A * x) := by
      have hcongr : ∀ i ∈ T,
          (if a i = 0 then (p : ℂ) - 1 else -eZMod p (-(a i * x))) =
            (-1 : ℂ) * eZMod p (-(a i * x)) := by
        intro i hi
        have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp [hai]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [← eZMod_sum]
      congr 1
      have hsumT : ∑ i ∈ T, -(a i * x) = -(∑ i ∈ T, a i) * x := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
      have hsumA : ∑ i ∈ T, a i = A := by
        change ∑ i ∈ Finset.univ.filter (fun i : Fin m => a i ≠ 0), a i = ∑ i : Fin m, a i
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h0 <;> simp_all
      rw [hsumT, hsumA]
    rw [hzero_part, hnz_part, mul_assoc]
  simp_rw [hprod_x, ← Finset.mul_sum]
  have ht_le : t ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin m => a i ≠ 0))
  have hpow_cancel :
      (((p : ℂ) - 1) ^ m * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ)))⁻¹ *
        (((p : ℂ) - 1) ^ (m - t) * (-1 : ℂ) ^ t) =
      (-1 : ℂ) ^ t / (((p : ℂ) - 1) ^ t * ((p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ))) := by
    have hpow : ((p : ℂ) - 1) ^ m = ((p : ℂ) - 1) ^ (m - t) * ((p : ℂ) - 1) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel ht_le]
    rw [hpow]
    field_simp [hpm1, hden_h]
    ring
  rw [← mul_assoc, hpow_cancel]
  -- Step 4: Evaluate the `x`-sum in the three cases (`A = 0`; `A ≠ 0, h = 0`; `A ≠ 0, h ≠ 0`)
  by_cases hA : A = 0
  · simp only [hA, ↓reduceIte, neg_zero, zero_mul, eZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_filt :
        ((Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h)).card : ℂ) =
        (p : ℂ) - (({0, h} : Finset (ZMod p)).card : ℂ) := by
      have hset : Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h) =
          Finset.univ \ ({0, h} : Finset (ZMod p)) := by
        ext x; simp [not_or]
      rw [hset, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      have hle : ({0, h} : Finset (ZMod p)).card ≤ p := by
        simpa [ZMod.card] using Finset.card_le_univ ({0, h} : Finset (ZMod p))
      rw [Nat.cast_sub hle]
    rw [hcard_filt]
    field_simp [hpm1, hden_h]
    ring
  · simp only [hA, ↓reduceIte]
    have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 => by
      have hTempty : Finset.univ.filter (fun i : Fin m => a i ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp ht0
      have hall0 : ∀ i : Fin m, a i = 0 := by
        intro i
        by_cases h0 : a i = 0
        · exact h0
        · exfalso
          have hmem : i ∈ Finset.univ.filter (fun i : Fin m => a i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
          rw [hTempty] at hmem
          exact Finset.notMem_empty i hmem
      exact hA (Finset.sum_eq_zero fun i _ => hall0 i)
    have hneg_pow : (-1 : ℂ) ^ t = -((-1 : ℂ) ^ (t - 1)) := by
      have hts : t = (t - 1) + 1 := by omega
      conv_lhs => rw [hts]
      rw [pow_succ]
      ring
    -- Full sum of `eZMod p (-A * x)` over all `x : ZMod p` is `0`
    have hfull0 : ∑ x : ZMod p, eZMod p (-A * x) = 0 := by
      rw [sum_eZMod_mul (-A), if_neg (neg_ne_zero.mpr hA)]
    have hfilt_eq : Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ h) =
        Finset.univ \ ({0, h} : Finset (ZMod p)) := by
      ext x; simp [not_or]
    rw [hfilt_eq]
    have hsum_sdiff :
        ∑ x ∈ Finset.univ \ ({0, h} : Finset (ZMod p)), eZMod p (-A * x) =
        - ∑ x ∈ ({0, h} : Finset (ZMod p)), eZMod p (-A * x) := by
      have := Finset.sum_sdiff (Finset.subset_univ ({0, h} : Finset (ZMod p)))
        (f := fun x : ZMod p => eZMod p (-A * x))
      rw [hfull0] at this
      linear_combination this
    rw [hsum_sdiff]
    by_cases hh : h = 0
    · subst hh
      simp only [↓reduceIte, Finset.pair_eq_singleton, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, mul_zero, eZMod_zero]
      rw [hneg_pow]
      field_simp [hpm1]
      ring
    · simp only [hh, ↓reduceIte]
      have hpair_card : ({0, h} : Finset (ZMod p)).card = 2 := Finset.card_pair (Ne.symm hh)
      have hpair_sum : ∑ x ∈ ({0, h} : Finset (ZMod p)), eZMod p (-A * x) =
          1 + eZMod p (-A * h) := by
        rw [Finset.sum_pair (Ne.symm hh), mul_zero, eZMod_zero]
      rw [hpair_card, hpair_sum, hneg_pow]
      norm_num
      field_simp [hpm1, hpm2]
      ring

end LocalDefs

end SingularSeries
