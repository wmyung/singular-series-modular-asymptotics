import SingularSeries.AnalyticLemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Conditional Algebraic & Finite-Average Assembly for Theorem 2.3(2)–(3) (`m ≥ 2`)

This module formalizes without `sorry` the **conditional** algebraic identities,
finite-average error propagation, and binomial remainder bound used in the assembly
of **Theorem 2.3(2)–(3)** for all `m ≥ 2`, taking the analytic reduction and error
bounds (Theorem 2.2, Theorem 2.3(1), the Fourier/Montgomery–Vaughan reduction of
`m! Σ_{m+2}(h)`, and Goldston's `R_2(h)` asymptotic) as explicit hypotheses:

1. `theorem23_part3_pointwise_identity` (`m ≥ 2`, `h ≠ 0`): exact algebraic rearrangement
   deducing the normalized residue-class expression from the pointwise reduction `hred`
   and `R_2` expansion `hR2`.
2. `theorem23_part3_limit_coeff`: exact identity `C(m, 2) + C(m+1, 2) C_MS + m Δ = m (C_MS + Δ) + C(m, 2) (1 + C_MS)`.
3. `theorem23_part3_average_assembly` (`m ≥ 2`): exact finite-average error propagation on
   any nonempty finite set `H`, given the Theorem 2.2 average bound and pointwise remainder bounds.
4. `cumulant_binomial_remainder` (`m ≥ 2`, `h ≥ 0`): exact binomial remainder inequality
   `|S_3^m - (m h^{m-1} S_3 - (m-1) h^m)| ≤ ∑_{j=2}^m C(m, j) h^{m-j} |S_3 - h|^j`.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

/-- Exact algebraic rearrangement underlying **Theorem 2.3(3)** for all `m ≥ 2`:
    given `S_m = m h^{m-1} S_3 - (m-1) h^m + C(m,2) h^{m-2} R_2 + E_m` and
    `R_2 = -h log h + (1 + C_MS) h + E_R`, dividing by `h^{m-1}` gives
    `(S_m - h^m + C(m+1, 2) h^{m-1} log h) / h^{m-1}
      = m (S_3 - h + log h) + C(m, 2) (1 + C_MS) + E_m / h^{m-1} + C(m, 2) E_R / h`. -/
theorem theorem23_part3_pointwise_identity (m : ℕ) (h S3 Sm R2 CMS Em ER : ℝ) (hh : h ≠ 0)
    (hred : Sm = (m : ℝ) * h ^ (m - 1) * S3 - ((m : ℝ) - 1) * h ^ m +
      ((Nat.choose m 2 : ℕ) : ℝ) * h ^ (m - 2) * R2 + Em)
    (hR2 : R2 = -h * Real.log h + (1 + CMS) * h + ER)
    (hm : 2 ≤ m) :
    (Sm - h ^ m + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * h ^ (m - 1) * Real.log h) / h ^ (m - 1) =
      (m : ℝ) * (S3 - h + Real.log h) + ((Nat.choose m 2 : ℕ) : ℝ) * (1 + CMS) +
      (Em / h ^ (m - 1) + ((Nat.choose m 2 : ℕ) : ℝ) * (ER / h)) := by
  have hchoose : ((Nat.choose (m + 1) 2 : ℕ) : ℝ) = ((Nat.choose m 2 : ℕ) : ℝ) + (m : ℝ) := by
    exact_mod_cast (choose_two_add_eq m).symm
  have hpow1 : h ^ m = h ^ (m - 1) * h := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  have hpow2 : h ^ (m - 1) = h ^ (m - 2) * h := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  have hpow_ne : h ^ (m - 1) ≠ 0 := pow_ne_zero _ hh
  rw [hred, hR2, hchoose]
  field_simp [hh, hpow_ne]
  rw [hpow1, hpow2]
  ring

/-- Exact coefficient identity for the residue-class limit of **Theorem 2.3(3)**:
    `m (C_MS + Δ) + C(m, 2) (1 + C_MS) = C(m, 2) + C(m+1, 2) C_MS + m Δ` for ALL `m : ℕ`. -/
theorem theorem23_part3_limit_coeff (m : ℕ) (CMS Delta : ℝ) :
    (m : ℝ) * (CMS + Delta) + ((Nat.choose m 2 : ℕ) : ℝ) * (1 + CMS) =
      ((Nat.choose m 2 : ℕ) : ℝ) + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * CMS + (m : ℝ) * Delta := by
  have hchoose : ((Nat.choose (m + 1) 2 : ℕ) : ℝ) = ((Nat.choose m 2 : ℕ) : ℝ) + (m : ℝ) := by
    exact_mod_cast (choose_two_add_eq m).symm
  rw [hchoose]
  ring

/-- Exact finite-average assembly of **Theorem 2.3(3)** for ALL `m ≥ 2`:
    on any nonempty finite set `H` of positive real numbers, combining:
    - the residue-class average error bound `|avg_H(S_3 - h + log h - C_MS) - Δ| ≤ ε_1`,
    - the pointwise reduction error bound `|E_m(h) / h^{m-1}| ≤ e_m(h)`,
    - Goldston's `R_2(h)` error bound `|E_R(h) / h| ≤ e_R(h)`,
    yields the exact average bound with total error
    `m · ε_1 + avg_H(e_m) + C(m, 2) · avg_H(e_R)`. -/
theorem theorem23_part3_average_assembly {ι : Type*} (H : Finset ι) (hH : H.Nonempty)
    (m : ℕ) (hm : 2 ≤ m) (CMS Delta ε1 : ℝ)
    (h S3 Sm R2 Em ER em eR : ι → ℝ)
    (hh_pos : ∀ i ∈ H, h i ≠ 0)
    (hred : ∀ i ∈ H, Sm i = (m : ℝ) * (h i) ^ (m - 1) * S3 i - ((m : ℝ) - 1) * (h i) ^ m +
      ((Nat.choose m 2 : ℕ) : ℝ) * (h i) ^ (m - 2) * R2 i + Em i)
    (hR2 : ∀ i ∈ H, R2 i = -(h i) * Real.log (h i) + (1 + CMS) * (h i) + ER i)
    (hEm : ∀ i ∈ H, |Em i / (h i) ^ (m - 1)| ≤ em i)
    (hER : ∀ i ∈ H, |ER i / h i| ≤ eR i)
    (hThm22 : |((H.card : ℝ)⁻¹ * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS)) - Delta| ≤ ε1) :
    |((H.card : ℝ)⁻¹ * ∑ i ∈ H,
        (Sm i - (h i) ^ m + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * (h i) ^ (m - 1) * Real.log (h i)) /
          (h i) ^ (m - 1)) -
      (((Nat.choose m 2 : ℕ) : ℝ) + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * CMS + (m : ℝ) * Delta)| ≤
      (m : ℝ) * ε1 +
      (H.card : ℝ)⁻¹ * ∑ i ∈ H, em i +
      ((Nat.choose m 2 : ℕ) : ℝ) * ((H.card : ℝ)⁻¹ * ∑ i ∈ H, eR i) := by
  have hN_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hN_ne : (H.card : ℝ) ≠ 0 := hN_pos.ne'
  have hpoint : ∀ i ∈ H,
      (Sm i - (h i) ^ m + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * (h i) ^ (m - 1) * Real.log (h i)) /
          (h i) ^ (m - 1) =
        (m : ℝ) * (S3 i - h i + Real.log (h i) - CMS) +
        (((Nat.choose m 2 : ℕ) : ℝ) + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * CMS) +
        (Em i / (h i) ^ (m - 1) + ((Nat.choose m 2 : ℕ) : ℝ) * (ER i / h i)) := by
    intro i hi
    have h1 := theorem23_part3_pointwise_identity m (h i) (S3 i) (Sm i) (R2 i) CMS (Em i) (ER i)
      (hh_pos i hi) (hred i hi) (hR2 i hi) hm
    have hchoose : ((Nat.choose (m + 1) 2 : ℕ) : ℝ) = ((Nat.choose m 2 : ℕ) : ℝ) + (m : ℝ) := by
      exact_mod_cast (choose_two_add_eq m).symm
    rw [h1, hchoose]
    ring
  rw [Finset.sum_congr rfl hpoint]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have havg_split :
      (H.card : ℝ)⁻¹ *
          ((m : ℝ) * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS) +
           ((H.card : ℝ) * ((Nat.choose m 2 : ℕ) : ℝ) +
            ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * ((H.card : ℝ) * CMS)) +
           (∑ i ∈ H, Em i / (h i) ^ (m - 1) +
            ((Nat.choose m 2 : ℕ) : ℝ) * ∑ i ∈ H, ER i / h i)) -
        (((Nat.choose m 2 : ℕ) : ℝ) + ((Nat.choose (m + 1) 2 : ℕ) : ℝ) * CMS + (m : ℝ) * Delta) =
      (m : ℝ) * (((H.card : ℝ)⁻¹ * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS)) - Delta) +
      ((H.card : ℝ)⁻¹ * ∑ i ∈ H, Em i / (h i) ^ (m - 1)) +
      ((Nat.choose m 2 : ℕ) : ℝ) * ((H.card : ℝ)⁻¹ * ∑ i ∈ H, ER i / h i) := by
    field_simp [hN_ne]
    ring
  rw [havg_split]
  have htri1 := abs_add_le
    ((m : ℝ) * (((H.card : ℝ)⁻¹ * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS)) - Delta) +
      ((H.card : ℝ)⁻¹ * ∑ i ∈ H, Em i / (h i) ^ (m - 1)))
    (((Nat.choose m 2 : ℕ) : ℝ) * ((H.card : ℝ)⁻¹ * ∑ i ∈ H, ER i / h i))
  have htri2 := abs_add_le
    ((m : ℝ) * (((H.card : ℝ)⁻¹ * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS)) - Delta))
    ((H.card : ℝ)⁻¹ * ∑ i ∈ H, Em i / (h i) ^ (m - 1))
  have hb1 : |(m : ℝ) * (((H.card : ℝ)⁻¹ * ∑ i ∈ H, (S3 i - h i + Real.log (h i) - CMS)) - Delta)| ≤
      (m : ℝ) * ε1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact mul_le_mul_of_nonneg_left hThm22 (Nat.cast_nonneg m)
  have hb2 : |(H.card : ℝ)⁻¹ * ∑ i ∈ H, Em i / (h i) ^ (m - 1)| ≤
      (H.card : ℝ)⁻¹ * ∑ i ∈ H, em i := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN_pos.le)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hEm)
  have hb3 : |((Nat.choose m 2 : ℕ) : ℝ) * ((H.card : ℝ)⁻¹ * ∑ i ∈ H, ER i / h i)| ≤
      ((Nat.choose m 2 : ℕ) : ℝ) * ((H.card : ℝ)⁻¹ * ∑ i ∈ H, eR i) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN_pos.le)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hER)
  linarith

/-- Exact binomial expansion bound for **Theorem 2.3(2)** (cumulant cancellation for all `m ≥ 2`):
    `|S_3^m - (m h^{m-1} S_3 - (m-1) h^m)| ≤ ∑_{j=2}^{m} C(m, j) h^{m-j} |S_3 - h|^j`. -/
theorem cumulant_binomial_remainder (m : ℕ) (hm : 2 ≤ m) (h S3 : ℝ) (hh : 0 ≤ h) :
    |S3 ^ m - ((m : ℝ) * h ^ (m - 1) * S3 - ((m : ℝ) - 1) * h ^ m)| ≤
      ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : ℕ) : ℝ) * h ^ (m - j) * |S3 - h| ^ j := by
  have hbinom : S3 ^ m = ∑ j ∈ Finset.range (m + 1),
      ((Nat.choose m j : ℕ) : ℝ) * (S3 - h) ^ j * h ^ (m - j) := by
    have h1 : S3 = (S3 - h) + h := by ring
    conv_lhs => rw [h1, add_pow]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Split `j = 0`, `j = 1`, and `j ∈ Icc 2 m`
  have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hbinom, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_one_right, pow_one]
  have hcancel :
      h ^ m + ((m : ℝ) * (S3 - h) * h ^ (m - 1) +
        ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : ℕ) : ℝ) * (S3 - h) ^ j * h ^ (m - j)) -
      ((m : ℝ) * h ^ (m - 1) * S3 - ((m : ℝ) - 1) * h ^ m) =
      ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : ℕ) : ℝ) * (S3 - h) ^ j * h ^ (m - j) := by
    have hpow : h ^ (m - 1) * h = h ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    linear_combination -(m : ℝ) * hpow
  rw [hcancel]
  calc |∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : ℕ) : ℝ) * (S3 - h) ^ j * h ^ (m - j)|
      ≤ ∑ j ∈ Finset.Icc 2 m, |((Nat.choose m j : ℕ) : ℝ) * (S3 - h) ^ j * h ^ (m - j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.Icc 2 m, ((Nat.choose m j : ℕ) : ℝ) * h ^ (m - j) * |S3 - h| ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
          abs_of_nonneg (pow_nonneg hh _)]
        ring

end SingularSeries
