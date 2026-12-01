import SingularSeries.LocalFactors
import Mathlib.Tactic

/-!
# Exact Four-Point 3D Joint DFT, Universal Factorization, All-Order Dirichlet Expansion,
# and Exact 3D Inclusion-Exclusion Kernel Identity

This module formalizes the exact algebraic theorems underlying the conditional variance
excess `D_2(h) - R_2(h)` and the Effective-Length Law, unconditionally and without `sorry`:

1. `fLocal_eq_dirichlet_chars` and `fLocal_avg_nonzero_eq_SLocalTilde`:
   Exact all-order (`k = m + 2 ≥ 3`) Dirichlet-character expansion of `f_{m+2, p}(j; h)`
   for every odd prime `p ≥ 3` and every `h ≠ 0` in `ZMod p`.
2. `g4Local_3d_ramanujan` and `g4Local_3d_dft`:
   Exact 3D Ramanujan polynomial and exact 6-case closed-form 3D joint additive DFT
   `\widehat{g}_p(a, b, c)` of `g_p(x_1, x_2, x_3) = f_{4, p}(x_1, x_1 + x_2; x_1 + x_2 + x_3)`
   for every odd prime `p ≥ 3`.
3. `g4Local_dft_endpoint_zero`, `g4Local_dft_planar_ab`, `g4Local_dft_planar_bc`,
   `g4Local_dft_axis_0b0`, `g4Local_universal_factorization`,
   `g4Local_universal_factorization_ne`, `g4Local_twisted_sum_v`, `g4Local_twisted_sum_u`,
   `g4Local_twisted_double_sum_zero`, and `f3Hat_shifted_char_expansion`:
   Exact endpoint vanishing `\widehat{g}_p(a, b, a) = 0` (`a ≠ 0`), exact planar matching
   with `\widehat{f}_{3,p}` and `\widehat{\mathfrak{S}}_{2,p}`, the Universal Factorization
   Identity `∑_{b : ZMod p} \widehat{g}_p(a, b, c) = (p / (p - 1)) \widehat{f}_{3,p}(a, c)`,
   the twisted Channel-2 factorization and double-sum vanishing laws, and the shifted
   `\widehat{f}_{3,p}` Dirichlet-character expansion underlying Theorem 7.3.
4. `g4Local_marginal_x3`, `g4Local_marginal_x1`, `g4Local_marginal_x2`:
   Exact closed-form marginals `M_{1,p}`, `M_{2,p}`, `M_{3,p}` of `g_p`.
5. `g4Local_mobius_pi4`:
   Exact 15-term partition-lattice Möbius expansion of `g_p` on `\Pi_4` for all primes `p ≥ 5`
   (with exact vanishing of the two double-pair partitions `{{0,1},{2,3}}` and `{{0,2},{1,3}}`).
6. `inclusion_exclusion_kernel_identity`:
   Exact finite 3D inclusion-exclusion identity relating `8 ∑_{y_1+y_2+y_3=m} K_odd(y_1,y_2,y_3)`
   to `E_2(2m) + 8 (Σ_3(2m) - 2m) + 4 (∑_{d < 2m} S_2(d) - 2m) + 16` for every `m ≥ 2`.
-/

namespace SingularSeries

open scoped BigOperators
open Finset

/-! ## Section 1: Exact All-Order (`k = m + 2 ≥ 3`) Dirichlet-Character Expansion -/

section AllOrderDirichlet

/-- Exact orthogonality helper on `ZMod p` for prime `p`: for `h ≠ 0` and `u ≠ 0`,
    `∑_{χ ≠ 1} star (χ h) * χ u = (p - 1) · 1_{h = u} - 1`. -/
lemma sum_dirichlet_ne_one_mul {p : ℕ} [NeZero p] (hp : p.Prime)
    (h u : ZMod p) (hh : h ≠ 0) (hu : u ≠ 0) :
    haveI := Classical.decEq (DirichletCharacter ℂ p)
    ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
        star (χ h) * χ u =
      (if h = u then ((p : ℂ) - 1) else 0) - 1 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hunit_h : IsUnit h := isUnit_iff_ne_zero.mpr hh
  have hunit_u : IsUnit u := isUnit_iff_ne_zero.mpr hu
  have hstar_eq_inv : ∀ χ : DirichletCharacter ℂ p, star (χ h) = χ h⁻¹ := by
    intro χ
    rcases hunit_h with ⟨uh, ruh⟩
    have hpow : (χ (uh : ZMod p)) ^ (Fintype.card (ZMod p)ˣ) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (uh : ZMod p)‖ = 1 := by
      have h1 : ‖χ (uh : ZMod p)‖ ^ (Fintype.card (ZMod p)ˣ) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
      have hnn : 0 ≤ ‖χ (uh : ZMod p)‖ := norm_nonneg _
      exact (pow_left_inj₀ hnn zero_le_one hpos.ne').mp (by simpa using h1)
    have hinv_star : star (χ (uh : ZMod p)) = (χ (uh : ZMod p))⁻¹ := by
      rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hmap_inv : χ ((uh : ZMod p)⁻¹) = (χ (uh : ZMod p))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel₀ (by simpa [ruh] using hh), map_one]
    rw [← ruh, hinv_star, hmap_inv]
  simp_rw [hstar_eq_inv]
  have hfull := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hunit_h u
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ p))
    (fun χ => χ h⁻¹ * χ u) (Finset.mem_univ (1 : DirichletCharacter ℂ p))).symm
  rw [hfull] at hsplit
  have hunit_hinv : IsUnit h⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero hh)
  have htriv : (1 : DirichletCharacter ℂ p) h⁻¹ * (1 : DirichletCharacter ℂ p) u = 1 := by
    rw [MulChar.one_apply hunit_hinv, MulChar.one_apply hunit_u, one_mul]
  rw [htriv] at hsplit
  have htot : (p.totient : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hhu : h = u
  · simp only [hhu, ↓reduceIte, htot] at hsplit ⊢
    linear_combination -hsplit
  · simp only [hhu, ↓reduceIte] at hsplit ⊢
    linear_combination -hsplit

/-- **All-Order Dirichlet-Character Expansion** of `f_{m+2, p}(j_1, ..., j_m; h)`:
    For every `m ≥ 1`, every odd prime `p ≥ 3`, every `j : Fin m → ZMod p`, and every `h ≠ 0`,
    `f_{m+2, p}(j; h) = \widetilde{\mathfrak{S}}_{m+1, p}(0, j)
       + (p^m / ((p-1)^{m+1}(p-2))) ∑_{χ ≠ 1} star (χ h) ∑_{u ∈ {0, j_1, ..., j_m} \ {0}} χ u`. -/
theorem fLocal_eq_dirichlet_chars {m p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (j : Fin m → ZMod p) (h : ZMod p) (hh : h ≠ 0) :
    haveI := Classical.decEq (DirichletCharacter ℂ p)
    fLocal m p j h =
      SLocalTilde m p j +
        ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - 2))) *
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
            star (χ h) * ∑ u ∈ (tupleSet0 j).erase 0, χ u := by
  classical
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  set S : Finset (ZMod p) := tupleSet0 j
  have h0S : (0 : ZMod p) ∈ S := Finset.mem_insert_self 0 _
  have hcard_erase : ((S.erase 0).card : ℂ) = (S.card : ℂ) - 1 := by
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    rw [Finset.card_erase_of_mem h0S, Nat.cast_sub h1, Nat.cast_one]
  have hsum_eval :
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
          star (χ h) * ∑ u ∈ S.erase 0, χ u =
        ((p : ℂ) - 1) * (if h ∈ S.erase 0 then (1 : ℂ) else 0) - ((S.card : ℂ) - 1) := by
    have hmul : ∀ χ : DirichletCharacter ℂ p,
        star (χ h) * ∑ u ∈ S.erase 0, χ u = ∑ u ∈ S.erase 0, star (χ h) * χ u :=
      fun _ => Finset.mul_sum _ _ _
    simp_rw [hmul]
    rw [Finset.sum_comm]
    have hinner : ∀ u ∈ S.erase 0,
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), star (χ h) * χ u =
          (if h = u then ((p : ℂ) - 1) else 0) - 1 := fun u hu =>
      sum_dirichlet_ne_one_mul hp h u hh (Finset.ne_of_mem_erase hu)
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, hcard_erase]
    congr 1
    have hite : ∑ u ∈ S.erase 0, (if h = u then ((p : ℂ) - 1) else 0) =
        if h ∈ S.erase 0 then ((p : ℂ) - 1) else 0 := by
      simp [Finset.sum_ite_eq]
    rw [hite]
    by_cases hmem : h ∈ S.erase 0 <;> simp [hmem]
  have hcard_0h : ((tupleSet0h j h).card : ℂ) =
      (S.card : ℂ) + 1 - (if h ∈ S.erase 0 then (1 : ℂ) else 0) := by
    have hmem_iff : h ∈ S.erase 0 ↔ h ∈ S := by
      simp [Finset.mem_erase, hh]
    unfold tupleSet0h
    by_cases hmem : h ∈ S
    · have hmem' : h ∈ S.erase 0 := hmem_iff.mpr hmem
      rw [Finset.insert_eq_of_mem hmem, if_pos hmem']
      ring
    · have hmem' : h ∉ S.erase 0 := mt hmem_iff.mp hmem
      rw [Finset.card_insert_of_notMem hmem, if_neg hmem']
      push_cast; ring
  have h0h : ({0, h} : Finset (ZMod p)).card = 2 := Finset.card_pair (Ne.symm hh)
  unfold fLocal SLocalTilde
  rw [h0h, hcard_0h, hsum_eval]
  change ((p : ℂ) ^ m * ((p : ℂ) - ((S.card : ℂ) + 1 - if h ∈ S.erase 0 then 1 else 0))) /
        (((p : ℂ) - 1) ^ m * ((p : ℂ) - (2 : ℕ))) =
      ((p : ℂ) / ((p : ℂ) - 1)) ^ (m + 1) * (1 - (S.card : ℂ) / (p : ℂ)) +
        ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - 2))) *
          (((p : ℂ) - 1) * (if h ∈ S.erase 0 then 1 else 0) - ((S.card : ℂ) - 1))
  simp only [Nat.cast_ofNat]
  rw [div_pow, pow_succ ((p : ℂ) - 1) m, pow_succ (p : ℂ) m]
  by_cases hmem : h ∈ S.erase 0
  · simp only [hmem, ↓reduceIte]; field_simp [hpC, hpm1, hpm2]; ring
  · simp only [hmem, ↓reduceIte]; field_simp [hpC, hpm1, hpm2]; ring

/-- **All-Order Principal Average over `h ∈ (ZMod p)^*`**:
    For every `m ≥ 1` and every odd prime `p ≥ 3`,
    `(p - 1)⁻¹ ∑_{h ≠ 0} f_{m+2, p}(j; h) = \widetilde{\mathfrak{S}}_{m+1, p}(0, j)`. -/
theorem fLocal_avg_nonzero_eq_SLocalTilde {m p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (j : Fin m → ZMod p) :
    ((p : ℂ) - 1)⁻¹ * ∑ h ∈ Finset.univ.erase (0 : ZMod p), fLocal m p j h =
      SLocalTilde m p j := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hcard_nz : ((Finset.univ.erase (0 : ZMod p)).card : ℂ) = (p : ℂ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hrew : ∀ h ∈ Finset.univ.erase (0 : ZMod p),
      fLocal m p j h =
        SLocalTilde m p j +
          ((p : ℂ) ^ m / (((p : ℂ) - 1) ^ (m + 1) * ((p : ℂ) - 2))) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
              star (χ h) * ∑ u ∈ (tupleSet0 j).erase 0, χ u :=
    fun h hh => fLocal_eq_dirichlet_chars hp hp3 j h (Finset.ne_of_mem_erase hh)
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard_nz, ← Finset.mul_sum, Finset.sum_comm]
  have hzero : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
      ∑ h ∈ Finset.univ.erase (0 : ZMod p),
          star (χ h) * ∑ u ∈ (tupleSet0 j).erase 0, χ u = 0 := by
    intro χ hχ
    rw [← Finset.sum_mul]
    have hsum_chi : ∑ h ∈ Finset.univ.erase (0 : ZMod p), star (χ h) = 0 := by
      have hfull : ∑ h : ZMod p, χ h = 0 :=
        MulChar.sum_eq_zero_of_ne_one (Finset.ne_of_mem_erase hχ)
      have h0 : χ (0 : ZMod p) = 0 := χ.map_nonunit not_isUnit_zero
      have hsplit : ∑ h : ZMod p, χ h =
          χ 0 + ∑ h ∈ Finset.univ.erase (0 : ZMod p), χ h :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
      have hnz : ∑ h ∈ Finset.univ.erase (0 : ZMod p), χ h = 0 := by
        rw [h0, zero_add] at hsplit; exact hsplit.symm.trans hfull
      have hconj : star (∑ h ∈ Finset.univ.erase (0 : ZMod p), χ h) =
          ∑ h ∈ Finset.univ.erase (0 : ZMod p), star (χ h) := by
        simp only [Complex.star_def, map_sum]
      rw [← hconj, hnz, star_zero]
    rw [hsum_chi, zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero, add_zero]
  field_simp [hpm1]

end AllOrderDirichlet

/-! ## Section 2: Exact 3D Joint DFT, Marginals, and Universal Factorization of `g_p` -/

section FourPoint3D

/-- Gap-coordinate local 4-point kernel:
    `g_p(x_1, x_2, x_3) = f_{4, p}(x_1, x_1 + x_2; x_1 + x_2 + x_3)`. -/
noncomputable def g4Local (p : ℕ) (x1 x2 x3 : ZMod p) : ℂ :=
  fLocal 2 p ![x1, x1 + x2] (x1 + x2 + x3)

/-- Explicit 6-case closed-form 3D joint additive DFT `\widehat{g}_p(a, b, c)`. -/
noncomputable def g4Hat (p : ℕ) (a b c : ZMod p) : ℂ :=
  if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ)
  else if a = c ∧ a ≠ 0 then 0
  else if (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) ∨
          (a = b ∧ c = 0) ∨ (a = 0 ∧ b = c) then
    1 / ((p : ℂ) - 1) ^ 2
  else if c = 0 ∨ a = 0 then
    -(1 / ((p : ℂ) - 1) ^ 3)
  else if b = a ∨ b = c then
    -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)))
  else
    1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2))

/-- Explicit 4-case 2D joint additive DFT `\widehat{f}_{3,p}(a, c)`. -/
noncomputable def f3Hat (p : ℕ) (a c : ZMod p) : ℂ :=
  if a = 0 ∧ c = 0 then (1 : ℂ)
  else if a = 0 ∨ c = 0 then 1 / ((p : ℂ) - 1) ^ 2
  else if a = c then 0
  else -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)))

/-- Local unconditioned 3-point singular series factor `\mathfrak{S}_{3,p}({0, u, v})`. -/
noncomputable def S3Local (p : ℕ) (u v : ZMod p) : ℂ :=
  SLocalTilde 2 p ![u, v]

lemma tupleSet0_pair {p : ℕ} (u v : ZMod p) :
    tupleSet0 (![u, v] : Fin 2 → ZMod p) = ({0, u, v} : Finset (ZMod p)) := by
  ext x
  simp [tupleSet0, Fin.exists_fin_two]
  tauto

lemma g4Local_eval {p : ℕ} (x1 x2 x3 : ZMod p) :
    g4Local p x1 x2 x3 =
      ((p : ℂ) ^ 2 * ((p : ℂ) - (({0, x1, x1 + x2, x1 + x2 + x3} : Finset (ZMod p)).card : ℂ))) /
        (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - (({0, x1 + x2 + x3} : Finset (ZMod p)).card : ℂ))) := by
  unfold g4Local fLocal tupleSet0h
  rw [tupleSet0_pair]
  have hset : insert (x1 + x2 + x3) ({0, x1, x1 + x2} : Finset (ZMod p)) =
      ({0, x1, x1 + x2, x1 + x2 + x3} : Finset (ZMod p)) := by
    ext z; simp; tauto
  rw [hset]

/-- Helper: exact cardinality of `{0, j1, j2, h}` in `ZMod p` by indicator formula. -/
private lemma card_quad_ZMod {p : ℕ} (j1 j2 h : ZMod p) :
    (({0, j1, j2, h} : Finset (ZMod p)).card : ℂ) =
      1 + (if j1 = 0 then 0 else 1)
        + (if j2 = 0 ∨ j2 = j1 then 0 else 1)
        + (if h = 0 ∨ h = j1 ∨ h = j2 then 0 else 1) := by
  have h1 : ({0, j1, j2, h} : Finset (ZMod p)) = insert h (insert j2 (insert j1 {0})) := by
    ext x; simp; tauto
  rw [h1]
  have step3 : ((insert h (insert j2 (insert j1 {0})) : Finset (ZMod p)).card : ℂ) =
      ((insert j2 (insert j1 {0}) : Finset (ZMod p)).card : ℂ) +
        (if h = 0 ∨ h = j1 ∨ h = j2 then 0 else 1) := by
    by_cases hm : h ∈ (insert j2 (insert j1 {0}) : Finset (ZMod p))
    · have hcond : h = 0 ∨ h = j1 ∨ h = j2 := by simp at hm; tauto
      rw [Finset.insert_eq_of_mem hm, if_pos hcond, add_zero]
    · have hcond : ¬(h = 0 ∨ h = j1 ∨ h = j2) := by simp at hm; tauto
      rw [Finset.card_insert_of_notMem hm, if_neg hcond]; push_cast; ring
  have step2 : ((insert j2 (insert j1 {0}) : Finset (ZMod p)).card : ℂ) =
      ((insert j1 {0} : Finset (ZMod p)).card : ℂ) +
        (if j2 = 0 ∨ j2 = j1 then 0 else 1) := by
    by_cases hm : j2 ∈ (insert j1 {0} : Finset (ZMod p))
    · have hcond : j2 = 0 ∨ j2 = j1 := by simp at hm; tauto
      rw [Finset.insert_eq_of_mem hm, if_pos hcond, add_zero]
    · have hcond : ¬(j2 = 0 ∨ j2 = j1) := by simp at hm; tauto
      rw [Finset.card_insert_of_notMem hm, if_neg hcond]; push_cast; ring
  have step1 : ((insert j1 {0} : Finset (ZMod p)).card : ℂ) =
      1 + (if j1 = 0 then 0 else 1) := by
    by_cases hm : j1 = 0
    · subst hm; simp
    · have hnot : j1 ∉ ({0} : Finset (ZMod p)) := by simp [hm]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton, if_neg hm]
      push_cast; ring
  rw [step3, step2, step1]

set_option maxHeartbeats 400000 in
/-- **Exact 3D Ramanujan Polynomial Identity for `g_p(x_1, x_2, x_3)`**:
    For every odd prime `p ≥ 3` and all `x_1, x_2, x_3 : ZMod p`, `g_p(x_1, x_2, x_3)` equals
    the exact 6-term Ramanujan combination matching `g4Hat`. -/
theorem g4Local_3d_ramanujan {p : ℕ} (_hp : p.Prime) (hp3 : 3 ≤ p) (x1 x2 x3 : ZMod p) :
    let c1 := ramanujanPrime p x1
    let c2 := ramanujanPrime p x2
    let c3 := ramanujanPrime p x3
    let c12 := ramanujanPrime p (x1 + x2)
    let c23 := ramanujanPrime p (x2 + x3)
    let c13 := ramanujanPrime p (x1 + x3)
    let c123 := ramanujanPrime p (x1 + x2 + x3)
    g4Local p x1 x2 x3 =
      1 + (c1 + c2 + c3 + c12 + c23) / ((p : ℂ) - 1) ^ 2
        - ((c1 * c2 - c12) + (c2 * c3 - c23)) / ((p : ℂ) - 1) ^ 3
        - ((c12 * c3 - c123) + (c1 * c23 - c123)) / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))
        + ((c1 * c3 - c13) * (1 + c2) - c12 * c3 - c1 * c23 + 2 * c123) /
            (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2)) := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hc13 : ramanujanPrime p (x1 + x3) * (1 + ramanujanPrime p x2) =
      ramanujanPrime p (x1 + x2 + x3) * (1 + ramanujanPrime p x2) := by
    unfold ramanujanPrime
    by_cases hx2 : x2 = 0
    · subst hx2; simp [add_zero]
    · simp only [hx2, ↓reduceIte]; ring
  dsimp only
  have hrw : (ramanujanPrime p x1 * ramanujanPrime p x3 - ramanujanPrime p (x1 + x3)) *
        (1 + ramanujanPrime p x2) =
      (ramanujanPrime p x1 * ramanujanPrime p x3 - ramanujanPrime p (x1 + x2 + x3)) *
        (1 + ramanujanPrime p x2) := by
    linear_combination -hc13
  rw [hrw, g4Local_eval, card_quad_ZMod]
  have hcard2 : (({0, x1 + x2 + x3} : Finset (ZMod p)).card : ℂ) =
      1 + (if x1 + x2 + x3 = 0 then 0 else 1) := by
    by_cases hm : x1 + x2 + x3 = 0
    · rw [hm]; simp
    · rw [Finset.card_pair (Ne.symm hm), if_neg hm]; norm_num
  rw [hcard2]
  -- Express everything in terms of j1 = x1, j2 = x1 + x2, h = x1 + x2 + x3 (15 reachable partition cases!)
  set j1 := x1
  set j2 := x1 + x2
  set h := x1 + x2 + x3
  have hx2 : x2 = j2 - j1 := by simp [j1, j2]
  have hx3 : x3 = h - j2 := by simp [j2, h]
  have hx23 : j2 - j1 + (h - j2) = h - j1 := by ring
  rw [hx2, hx3, hx23]
  clear_value j1 j2 h
  unfold ramanujanPrime
  have hsub0 : ∀ u v : ZMod p, (u - v = 0) ↔ (u = v) := fun _ _ => sub_eq_zero
  simp only [hsub0]
  -- Pruned 15-branch partition tree of {0, j1, j2, h}
  have h11 : (1 : ℂ) + 1 = 2 := by norm_num
  have h111 : (1 : ℂ) + 1 + 1 = 3 := by norm_num
  have h1111 : (1 : ℂ) + 1 + 1 + 1 = 4 := by norm_num
  by_cases h1 : j1 = 0
  · subst h1
    by_cases h2 : j2 = 0
    · subst h2
      by_cases h3 : h = 0
      · subst h3; simp only [↓reduceIte, or_self, add_zero]; field_simp [hpm1, hpm2]; ring
      · simp only [h3, ↓reduceIte, or_self, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
    · by_cases h3 : h = 0
      · subst h3; simp only [h2, Ne.symm h2, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
      · by_cases h32 : h = j2
        · subst h32; simp only [h3, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
        · simp only [h2, h3, h32, ↓reduceIte, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
  · by_cases h2 : j2 = 0
    · subst h2
      by_cases h3 : h = 0
      · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
      · by_cases h31 : h = j1
        · subst h31; simp only [h3, Ne.symm h3, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
        · simp only [h1, Ne.symm h1, h3, h31, ↓reduceIte, or_true, true_or, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
    · by_cases h21 : j2 = j1
      · subst h21
        by_cases h3 : h = 0
        · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
        · by_cases h32 : h = j2
          · subst h32; simp only [h3, ↓reduceIte, or_true, true_or, or_false, add_zero, h11]; field_simp [hpm1, hpm2]; ring
          · simp only [h1, h3, h32, ↓reduceIte, or_true, true_or, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
      · by_cases h3 : h = 0
        · subst h3; simp only [h1, h2, h21, Ne.symm h1, Ne.symm h2, ↓reduceIte, or_true, true_or, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
        · by_cases h31 : h = j1
          · subst h31; simp only [h1, h2, h21, Ne.symm h21, ↓reduceIte, or_true, true_or, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
          · by_cases h32 : h = j2
            · subst h32; simp only [h1, h2, h21, h31, ↓reduceIte, or_true, true_or, or_false, add_zero, h11, h111]; field_simp [hpm1, hpm2]; ring
            · simp only [h1, h2, h21, h3, h31, h32, ↓reduceIte, or_false, add_zero, h11, h111, h1111]; field_simp [hpm1, hpm2]; ring

/-- Helper: decompose `g4Hat p a b c` into elementary indicator functions on `(ZMod p)^3`. -/
private lemma g4Hat_indicator_decomp {p : ℕ} (hp3 : 3 ≤ p) (a b c : ZMod p) :
    g4Hat p a b c =
      (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0)
      + (1 / ((p : ℂ) - 1) ^ 2) *
          ((if a ≠ 0 ∧ b = 0 ∧ c = 0 then 1 else 0)
           + (if a = 0 ∧ b ≠ 0 ∧ c = 0 then 1 else 0)
           + (if a = 0 ∧ b = 0 ∧ c ≠ 0 then 1 else 0)
           + (if a ≠ 0 ∧ b = a ∧ c = 0 then 1 else 0)
           + (if a = 0 ∧ b ≠ 0 ∧ c = b then 1 else 0))
      - (1 / ((p : ℂ) - 1) ^ 3) *
          ((if a ≠ 0 ∧ b ≠ 0 ∧ c = 0 then 1 else 0)
           - (if a ≠ 0 ∧ b = a ∧ c = 0 then 1 else 0)
           + (if a = 0 ∧ b ≠ 0 ∧ c ≠ 0 then 1 else 0)
           - (if a = 0 ∧ b ≠ 0 ∧ c = b then 1 else 0))
      - (1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) *
          ((if a ≠ 0 ∧ b = a ∧ c ≠ 0 then 1 else 0)
           - (if a ≠ 0 ∧ b = a ∧ c = a then 1 else 0)
           + (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then 1 else 0)
           - (if a ≠ 0 ∧ b = a ∧ c = a then 1 else 0))
      + (1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2))) *
          ((if a ≠ 0 ∧ b = 0 ∧ c ≠ 0 then 1 else 0)
           - (if a ≠ 0 ∧ b = 0 ∧ c = a then 1 else 0)
           + (if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 1 else 0)
           - (if a ≠ 0 ∧ b = a ∧ c ≠ 0 then 1 else 0)
           - (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then 1 else 0)
           - (if a ≠ 0 ∧ b ≠ 0 ∧ c = a then 1 else 0)
           + 2 * (if a ≠ 0 ∧ b = a ∧ c = a then 1 else 0)) := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  unfold g4Hat
  -- Pruned 15-branch partition tree of {0, a, b, c}
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc; simp
      · simp [hc]
    · by_cases hc : c = 0
      · subst hc; simp [hb, Ne.symm hb]
      · by_cases hbc : b = c
        · subst hbc; simp [hb]
        · simp [hb, hc, hbc, Ne.symm hbc]
  · by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc; simp [ha, Ne.symm ha]
      · by_cases hac : a = c
        · subst hac; simp [ha, Ne.symm ha]
        · simp [ha, hc, hac, Ne.symm ha, Ne.symm hc, Ne.symm hac]
    · by_cases hc : c = 0
      · subst hc
        by_cases hab : a = b
        · subst hab; simp [ha, Ne.symm ha]
        · simp [ha, hb, hab, Ne.symm ha, Ne.symm hb, Ne.symm hab]
      · by_cases hac : a = c
        · subst hac
          by_cases hab : b = a
          · subst hab; simp [ha, Ne.symm ha]; norm_num
          · simp [ha, hb, hab, Ne.symm ha, Ne.symm hb, Ne.symm hab]
        · by_cases hba : b = a
          · subst hba; simp [ha, hc, hac, Ne.symm ha, Ne.symm hc, Ne.symm hac]
          · by_cases hbc : b = c
            · subst hbc; simp [ha, hc, hac, hba, Ne.symm ha, Ne.symm hc, Ne.symm hba, Ne.symm hac]
            · simp [ha, hb, hc, hac, hba, hbc, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hba, Ne.symm hbc, Ne.symm hac]

/-- Helper: inverse 3D DFT of `g4Hat` recovers `g_p(x_1, x_2, x_3)`. -/
theorem g4Local_eq_inv_3d_dft {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (x1 x2 x3 : ZMod p) :
    ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        g4Hat p a b c * eZMod p (a * x1 + b * x2 + c * x3) =
      g4Local p x1 x2 x3 := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have e_split : ∀ a b c : ZMod p,
      eZMod p (a * x1 + b * x2 + c * x3) =
        eZMod p (a * x1) * eZMod p (b * x2) * eZMod p (c * x3) := by
    intro a b c; rw [← eZMod_add, ← eZMod_add]
  have sum_nz : ∀ x : ZMod p,
      ∑ t : ZMod p, (if t ≠ 0 then (1 : ℂ) else 0) * eZMod p (t * x) = ramanujanPrime p x := by
    intro x
    rw [ramanujanPrime_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
  have sum_nz' : ∀ x : ZMod p,
      ∑ t : ZMod p, (if t = 0 then (0 : ℂ) else eZMod p (t * x)) = ramanujanPrime p x := by
    intro x
    rw [← sum_nz x]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = 0 <;> simp [ht]
  have s000 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) = 1 := by
    have h1 : ∀ a b c : ZMod p,
        (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if a = 0 then (if b = 0 then (if c = 0 then (1 : ℂ) else 0) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, eZMod_zero]
    simp_rw [h1]; simp
  have s100 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x1 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = 0 then (if c = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc]
    simp_rw [h1]; simp [sum_nz']
  have s010 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x2 := by
    have h1 : ∀ a b c : ZMod p,
        (if a = 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if a = 0 then (if c = 0 then (if b = 0 then (0 : ℂ) else eZMod p (b * x2)) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc]
    simp_rw [h1]; simp [sum_nz']
  have s001 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x3 := by
    have h1 : ∀ a b c : ZMod p,
        (if a = 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if a = 0 then (if b = 0 then (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc]
    simp_rw [h1]; simp [sum_nz']
  have s_aa0 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = a ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x1 + x2) := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = a ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = a then (if c = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x2))) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = a <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, mul_add]
    simp_rw [h1]; simp [sum_nz']
  have s_0bb : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ b ≠ 0 ∧ c = b then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x2 + x3) := by
    have h1 : ∀ a b c : ZMod p,
        (if a = 0 ∧ b ≠ 0 ∧ c = b then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if a = 0 then (if c = b then (if b = 0 then (0 : ℂ) else eZMod p (b * (x2 + x3))) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = b <;>
        simp [ha, hb, hc, mul_add]
    simp_rw [h1]; simp [sum_nz']
  have s_ab0 : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x1 * ramanujanPrime p x2 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if c = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
                      (if b = 0 then (0 : ℂ) else eZMod p (b * x2)) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, eZMod_add]
    simp_rw [h1]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, sum_nz']
  have s_0bc : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x2 * ramanujanPrime p x3 := by
    have h1 : ∀ a b c : ZMod p,
        (if a = 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if a = 0 then (if b = 0 then (0 : ℂ) else eZMod p (b * x2)) *
                      (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, eZMod_add]
    simp_rw [h1]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, sum_nz']
  have s_aac : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = a ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x1 + x2) * ramanujanPrime p x3 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = a ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x2))) *
                      (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = a <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, eZMod_add, mul_add]
    simp_rw [h1]
    have h2 : ∀ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (if b = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x2))) *
                       (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0) =
        (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x2))) *
          ∑ c : ZMod p, (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) := by
      intro a; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, sum_nz']
  have s_acc : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x1 * ramanujanPrime p (x2 + x3) := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = c then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
                      (if c = 0 then (0 : ℂ) else eZMod p (c * (x2 + x3))) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> by_cases hbc : b = c
      all_goals try simp [ha, hc, hbc]
      subst hbc; rw [← eZMod_add]; congr 1; ring
    simp_rw [h1]
    have h2 : ∀ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (if b = c then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
                       (if c = 0 then (0 : ℂ) else eZMod p (c * (x2 + x3))) else 0) =
        (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
          ∑ c : ZMod p, (if c = 0 then (0 : ℂ) else eZMod p (c * (x2 + x3))) := by
      intro a; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, sum_nz']
  have s_aaa : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = a ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x1 + x2 + x3) := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = a ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = a then (if c = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x2 + x3))) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = a <;> by_cases hc : c = a
      all_goals try simp [ha, hb, hc]
      subst hb; subst hc; congr 1; ring
    simp_rw [h1]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sum_nz']
  have s_a0c : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x1 * ramanujanPrime p x3 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
                      (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, eZMod_add]
    simp_rw [h1]
    have h2 : ∀ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        (if b = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
                       (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0) =
        (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
          ∑ c : ZMod p, (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) := by
      intro a; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, sum_nz']
  have s_a0a : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b = 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x1 + x3) := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b = 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if b = 0 then (if c = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x3))) else 0) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = a
      all_goals try simp [ha, hb, hc]
      subst hb; subst hc; congr 1; ring
    simp_rw [h1]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, sum_nz']
  have s_abc : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p x1 * ramanujanPrime p x2 * ramanujanPrime p x3 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
        (if b = 0 then (0 : ℂ) else eZMod p (b * x2)) *
        (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [ha, hb, hc, e_split]
    simp_rw [h1]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_nz']
  have s_aba : ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ b ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
      ramanujanPrime p (x1 + x3) * ramanujanPrime p x2 := by
    have h1 : ∀ a b c : ZMod p,
        (if a ≠ 0 ∧ b ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3) =
        if c = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x3))) *
                      (if b = 0 then (0 : ℂ) else eZMod p (b * x2)) else 0 := by
      intro a b c; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = a
      all_goals try simp [ha, hb, hc]
      subst hc; rw [← eZMod_add]; congr 1; ring
    simp_rw [h1]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul, sum_nz']
  -- Expand the triple sum cleanly using explicit distributivity
  have hexp : ∀ a b c : ZMod p,
      g4Hat p a b c * eZMod p (a * x1 + b * x2 + c * x3) =
        (if a = 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
        + (1 / ((p : ℂ) - 1) ^ 2) *
            ((if a ≠ 0 ∧ b = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a = 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a = 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a ≠ 0 ∧ b = a ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a = 0 ∧ b ≠ 0 ∧ c = b then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3))
        - (1 / ((p : ℂ) - 1) ^ 3) *
            ((if a ≠ 0 ∧ b ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b = a ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a = 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a = 0 ∧ b ≠ 0 ∧ c = b then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3))
        - (1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) *
            ((if a ≠ 0 ∧ b = a ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b = a ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b = a ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3))
        + (1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2))) *
            ((if a ≠ 0 ∧ b = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b = 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + (if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b = a ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ c ≠ 0 ∧ b = c then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             - (if a ≠ 0 ∧ b ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3)
             + 2 * ((if a ≠ 0 ∧ b = a ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + b * x2 + c * x3))) := by
    intro a b c; rw [g4Hat_indicator_decomp hp3]; ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [s000, s100, s010, s001, s_aa0, s_0bb, s_ab0, s_0bc, s_aac, s_acc, s_aaa, s_a0c, s_a0a,
      s_abc, s_aba]
  rw [g4Local_3d_ramanujan hp hp3 x1 x2 x3]
  field_simp [hpm1, hpm2]
  ring

/-- Helper: swap a 3-deep sum with another 3-deep sum over `ZMod p`. -/
private lemma sum_triple_comm {p : ℕ} [NeZero p]
    (F : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℂ) :
    ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
      F x1 x2 x3 u v w =
    ∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p, ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p,
      F x1 x2 x3 u v w := by
  have h_push1 : ∀ G : ZMod p → ZMod p → ZMod p → ZMod p → ℂ,
      ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, ∑ u : ZMod p, G x1 x2 x3 u =
      ∑ u : ZMod p, ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, G x1 x2 x3 u := by
    intro G
    calc ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, ∑ u : ZMod p, G x1 x2 x3 u
        = ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ u : ZMod p, ∑ x3 : ZMod p, G x1 x2 x3 u := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x1 : ZMod p, ∑ u : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, G x1 x2 x3 u := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : ZMod p, ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p, G x1 x2 x3 u :=
            Finset.sum_comm
  rw [h_push1 (fun x1 x2 x3 u => ∑ v : ZMod p, ∑ w : ZMod p, F x1 x2 x3 u v w)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h_push1 (fun x1 x2 x3 v => ∑ w : ZMod p, F x1 x2 x3 u v w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact h_push1 (fun x1 x2 x3 w => F x1 x2 x3 u v w)

/-- **Exact 6-Case 3D Joint Additive DFT of `g_p(x_1, x_2, x_3)`**:
    For every odd prime `p ≥ 3` and all `a, b, c : ZMod p`,
    `p⁻³ ∑_{x_1, x_2, x_3} g_p(x_1, x_2, x_3) e(-(a x_1 + b x_2 + c x_3) / p) = g4Hat p a b c`. -/
theorem g4Local_3d_dft {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (a b c : ZMod p) :
    ((p : ℂ) ^ 3)⁻¹ * ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p,
        g4Local p x1 x2 x3 * eZMod p (-(a * x1 + b * x2 + c * x3)) =
      g4Hat p a b c := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp_rw [← g4Local_eq_inv_3d_dft hp hp3]
  have hprod : ∀ x1 x2 x3 u v w : ZMod p,
      g4Hat p u v w * eZMod p (u * x1 + v * x2 + w * x3) *
          eZMod p (-(a * x1 + b * x2 + c * x3)) =
        g4Hat p u v w *
          (eZMod p ((u - a) * x1) * eZMod p ((v - b) * x2) * eZMod p ((w - c) * x3)) := by
    intro x1 x2 x3 u v w
    rw [mul_assoc, ← eZMod_add, ← eZMod_add, ← eZMod_add]
    congr 2; ring
  have h1 : ∑ x1 : ZMod p, ∑ x2 : ZMod p, ∑ x3 : ZMod p,
        (∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
          g4Hat p u v w * eZMod p (u * x1 + v * x2 + w * x3)) *
        eZMod p (-(a * x1 + b * x2 + c * x3)) =
      ∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p,
        g4Hat p u v w *
          ((∑ x1 : ZMod p, eZMod p ((u - a) * x1)) *
           (∑ x2 : ZMod p, eZMod p ((v - b) * x2)) *
           (∑ x3 : ZMod p, eZMod p ((w - c) * x3))) := by
    simp_rw [Finset.sum_mul, hprod]
    rw [sum_triple_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1]
  simp_rw [sum_eZMod_mul]
  have hcollapse : ∀ u v w : ZMod p,
      g4Hat p u v w *
        ((if u - a = 0 then (p : ℂ) else 0) *
         (if v - b = 0 then (p : ℂ) else 0) *
         (if w - c = 0 then (p : ℂ) else 0)) =
      if u = a then (if v = b then (if w = c then g4Hat p a b c * (p : ℂ) ^ 3 else 0) else 0) else 0 := by
    intro u v w
    by_cases hu : u = a
    · subst hu
      by_cases hv : v = b
      · subst hv
        by_cases hw : w = c
        · subst hw; simp only [sub_self, ↓reduceIte]; ring
        · have hne : w - c ≠ 0 := sub_ne_zero.mpr hw; simp [hw, hne]
      · have hne : v - b ≠ 0 := sub_ne_zero.mpr hv; simp [hv, hne]
    · have hne : u - a ≠ 0 := sub_ne_zero.mpr hu; simp [hu, hne]
  simp_rw [hcollapse]
  simp
  field_simp [hpC]

/-! ## Section 3: Endpoint Vanishing, Planar Reductions, and Universal Factorization -/

/-- **Exact Endpoint Vanishing**: `\widehat{g}_p(a, b, a) = 0` for all `a ≠ 0` and ALL `b`. -/
theorem g4Local_dft_endpoint_zero {p : ℕ} (a b : ZMod p) (ha : a ≠ 0) :
    g4Hat p a b a = 0 := by
  unfold g4Hat
  simp [ha]

/-- **Exact Planar Matching (`a = b`)**: `\widehat{g}_p(a, a, c) = \widehat{f}_{3,p}(a, c)`. -/
theorem g4Local_dft_planar_ab {p : ℕ} (a c : ZMod p) :
    g4Hat p a a c = f3Hat p a c := by
  unfold g4Hat f3Hat
  by_cases ha : a = 0
  · subst ha; by_cases hc : c = 0 <;> simp [hc]
  · by_cases hc : c = 0
    · subst hc; simp [ha]
    · by_cases hac : a = c
      · subst hac; simp [ha]
      · simp [ha, hc, hac]

/-- **Exact Planar Matching (`b = c`)**: `\widehat{g}_p(a, c, c) = \widehat{f}_{3,p}(a, c)`. -/
theorem g4Local_dft_planar_bc {p : ℕ} (a c : ZMod p) :
    g4Hat p a c c = f3Hat p a c := by
  unfold g4Hat f3Hat
  by_cases ha : a = 0
  · subst ha; by_cases hc : c = 0 <;> simp [hc]
  · by_cases hc : c = 0
    · subst hc; simp [ha]
    · by_cases hac : a = c
      · subst hac; simp [ha]
      · simp [ha, hc, hac]

/-- **Exact Axis Matching (`a = c = 0`)**: `\widehat{g}_p(0, b, 0) = \widehat{\mathfrak{S}}_{2,p}(b)`. -/
theorem g4Local_dft_axis_0b0 {p : ℕ} (b : ZMod p) :
    g4Hat p 0 b 0 = if b = 0 then (1 : ℂ) else 1 / ((p : ℂ) - 1) ^ 2 := by
  unfold g4Hat
  by_cases hb : b = 0 <;> simp [hb]

/-- **Exact Additive Resonance-Plane Matching (`b = a + c`)** (Theorem 7.4(1)):
    For every modulus `p` and all `a, c : ZMod p`, `\widehat{g}_p(a, a + c, c) = \widehat{g}_p(a, 0, c)`.
    This collapses the complete additive resonance plane `β = α + γ` of the 3D kernel
    to the translated second marginal `M₂`. -/
theorem g4Local_dft_additive_plane {p : ℕ} (a c : ZMod p) :
    g4Hat p a (a + c) c = g4Hat p a 0 c := by
  unfold g4Hat
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0 <;> simp [hc]
  · by_cases hc : c = 0
    · subst hc; simp [ha]
    · by_cases hac : a = c
      · subst hac; simp [ha]
      · have haca : a + c ≠ a := by
          intro h; apply hc
          have := congr_arg (fun x => x - a) h
          simpa using this
        have hacc : a + c ≠ c := by
          intro h; apply ha
          have := congr_arg (fun x => x - c) h
          simpa using this
        simp [ha, hc, hac, haca, hacc, Ne.symm ha, Ne.symm hc]

/-- **Universal Factorization Identity**:
    For every odd prime `p ≥ 3` and all `a, c : ZMod p`,
    `∑_{b : ZMod p} \widehat{g}_p(a, b, c) = (p / (p - 1)) · \widehat{f}_{3,p}(a, c)`. -/
theorem g4Local_universal_factorization {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a c : ZMod p) :
    ∑ b : ZMod p, g4Hat p a b c = ((p : ℂ) / ((p : ℂ) - 1)) * f3Hat p a c := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hcard_er1 : ∀ x : ZMod p, ((Finset.univ.erase x).card : ℂ) = (p : ℂ) - 1 := by
    intro x
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0
    · subst hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have h0 : g4Hat p 0 0 0 = 1 := by unfold g4Hat; simp
      have hnz : ∀ b ∈ Finset.univ.erase (0 : ZMod p), g4Hat p 0 b 0 = 1 / ((p : ℂ) - 1) ^ 2 := by
        intro b hb; unfold g4Hat; simp [Finset.ne_of_mem_erase hb]
      rw [h0, Finset.sum_congr rfl hnz, Finset.sum_const, nsmul_eq_mul, hcard_er1 0]
      unfold f3Hat; simp only [and_self, ↓reduceIte]
      field_simp [hpm1]; ring
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hc_mem : c ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have h0 : g4Hat p 0 0 c = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [hc]
      have hc_val : g4Hat p 0 c c = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [hc]
      have hrest : ∀ b ∈ (Finset.univ.erase (0 : ZMod p)).erase c,
          g4Hat p 0 b c = -(1 / ((p : ℂ) - 1) ^ 3) := by
        intro b hb
        have hbc : b ≠ c := Finset.ne_of_mem_erase hb
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
        unfold g4Hat; simp [hc, hb0, hbc]
      have hcard_er2 : (((Finset.univ.erase (0 : ZMod p)).erase c).card : ℂ) = (p : ℂ) - 2 := by
        rw [Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]
        have hp2 : 2 ≤ p := by omega
        have : p - 1 - 1 = p - 2 := by omega
        rw [this, Nat.cast_sub hp2]; norm_num
      rw [h0, hc_val, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er2]
      unfold f3Hat; simp only [hc, true_or, and_false, ↓reduceIte]
      field_simp [hpm1]; ring
  · by_cases hc : c = 0
    · subst hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have ha_mem : a ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ ha_mem]
      have h0 : g4Hat p a 0 0 = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [ha]
      have ha_val : g4Hat p a a 0 = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [ha]
      have hrest : ∀ b ∈ (Finset.univ.erase (0 : ZMod p)).erase a,
          g4Hat p a b 0 = -(1 / ((p : ℂ) - 1) ^ 3) := by
        intro b hb
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
        unfold g4Hat; simp [ha, hb0, Ne.symm hba]
      have hcard_er2 : (((Finset.univ.erase (0 : ZMod p)).erase a).card : ℂ) = (p : ℂ) - 2 := by
        rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, ZMod.card]
        have hp2 : 2 ≤ p := by omega
        have : p - 1 - 1 = p - 2 := by omega
        rw [this, Nat.cast_sub hp2]; norm_num
      rw [h0, ha_val, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er2]
      unfold f3Hat; simp only [ha, or_true, and_false, ↓reduceIte]
      field_simp [hpm1]; ring
    · by_cases hac : a = c
      · subst hac
        have hzero : ∀ b : ZMod p, g4Hat p a b a = 0 := fun b => g4Local_dft_endpoint_zero a b ha
        simp_rw [hzero, Finset.sum_const_zero]
        unfold f3Hat; simp [ha]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hc_mem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hc_mem]
        have ha_val : g4Hat p a a c = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
          unfold g4Hat; simp [ha, hc, hac]
        have hc_val : g4Hat p a c c = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
          unfold g4Hat; simp [ha, hc, hac]
        have hrest : ∀ b ∈ (Finset.univ.erase a).erase c,
            g4Hat p a b c = 1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2)) := by
          intro b hb
          have hbc : b ≠ c := Finset.ne_of_mem_erase hb
          have hba : b ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
          unfold g4Hat; simp [ha, hc, hac, hba, hbc]
        have hcard_er2 : (((Finset.univ.erase a).erase c).card : ℂ) = (p : ℂ) - 2 := by
          rw [Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, ZMod.card]
          have hp2 : 2 ≤ p := by omega
          have : p - 1 - 1 = p - 2 := by omega
          rw [this, Nat.cast_sub hp2]; norm_num
        rw [ha_val, hc_val, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er2]
        unfold f3Hat; simp only [ha, hc, hac, and_self, or_self, ↓reduceIte]
        field_simp [hpm1, hpm2]; ring

/-- **Universal Off-Diagonal Factorization Corollary**:
    `∑_{b ≠ a} \widehat{g}_p(a, b, c) = (1 / (p - 1)) · \widehat{f}_{3,p}(a, c)`. -/
theorem g4Local_universal_factorization_ne {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a c : ZMod p) :
    ∑ b ∈ Finset.univ.erase a, g4Hat p a b c = (1 / ((p : ℂ) - 1)) * f3Hat p a c := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hfull := g4Local_universal_factorization hp hp3 a c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), g4Local_dft_planar_ab] at hfull
  have hsub : ∑ b ∈ Finset.univ.erase a, g4Hat p a b c =
      ((p : ℂ) / ((p : ℂ) - 1) - 1) * f3Hat p a c := by
    linear_combination hfull
  rw [hsub]
  congr 1
  field_simp [hpm1]

/-! ## Section 3b: Twisted Channel-2 Factorization and Shifted Character Expansion -/

private lemma g4Hat_symm {p : ℕ} (a b c : ZMod p) :
    g4Hat p a b c = g4Hat p c b a := by
  unfold g4Hat
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · simp [ha, hb, hc]
  · by_cases hbc : b = c <;> simp [ha, hb, hc, hbc, eq_comm]
  · simp [ha, hb, hc]
  · by_cases hab : a = b <;> simp [ha, hb, hc, hab, eq_comm]
  · by_cases hac : a = c <;> simp [ha, hb, hc, hac, eq_comm]
  · by_cases hac : a = c
    · simp [ha, hb, hc, hac, eq_comm]
    · by_cases hba : b = a <;> by_cases hbc : b = c <;>
        simp [ha, hb, hc, hac, hba, hbc, Ne.symm hac]

private lemma f3Hat_symm {p : ℕ} (a c : ZMod p) :
    f3Hat p a c = f3Hat p c a := by
  unfold f3Hat
  by_cases ha : a = 0 <;> by_cases hc : c = 0
  · simp [ha, hc]
  · simp [ha, hc]
  · simp [ha, hc]
  · by_cases hac : a = c <;> simp [ha, hc, hac, Ne.symm]

private lemma g4Hat_sum_c_of_b_ne_zero {p : ℕ} [NeZero p] (_hp : p.Prime) (hp3 : 3 ≤ p)
    (x b : ZMod p) (hb : b ≠ 0) :
    ∑ c : ZMod p, g4Hat p x b c = ((p : ℂ) / ((p : ℂ) - 1)) * f3Hat p x b := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hcard_er2 : ∀ z : ZMod p, z ≠ 0 →
      (((Finset.univ.erase (0 : ZMod p)).erase z).card : ℂ) = (p : ℂ) - 2 := by
    intro z hz
    have hz_mem : z ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    have hp2 : 2 ≤ p := by omega
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub, Nat.cast_sub hp2]; norm_num
  by_cases hx : x = 0
  · subst hx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hb_mem : b ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]
    have h0 : g4Hat p 0 b 0 = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [hb]
    have hbb : g4Hat p 0 b b = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [hb]
    have hrest : ∀ c ∈ (Finset.univ.erase (0 : ZMod p)).erase b,
        g4Hat p 0 b c = -(1 / ((p : ℂ) - 1) ^ 3) := by
      intro c hc
      have hcb : c ≠ b := Finset.ne_of_mem_erase hc
      have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      unfold g4Hat; simp [hb, hc0, Ne.symm hcb]
    rw [h0, hbb, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er2 b hb]
    unfold f3Hat; simp only [hb, true_or, and_false, ↓reduceIte]
    field_simp [hpm1]; ring
  · by_cases hxb : x = b
    · subst hxb
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hb_mem : x ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hb_mem]
      have h0 : g4Hat p x x 0 = 1 / ((p : ℂ) - 1) ^ 2 := by unfold g4Hat; simp [hx]
      have hxx : g4Hat p x x x = 0 := g4Local_dft_endpoint_zero x x hx
      have hrest : ∀ c ∈ (Finset.univ.erase (0 : ZMod p)).erase x,
          g4Hat p x x c = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
        intro c hc
        have hcx : c ≠ x := Finset.ne_of_mem_erase hc
        have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
        unfold g4Hat; simp [hx, hc0, Ne.symm hcx]
      rw [h0, hxx, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er2 x hx]
      unfold f3Hat; simp only [hx, and_self, or_self, ↓reduceIte]
      field_simp [hpm1, hpm2]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hx_mem : x ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hx_mem]
      have hb_mem : b ∈ (Finset.univ.erase (0 : ZMod p)).erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxb, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hb_mem]
      have h0 : g4Hat p x b 0 = -(1 / ((p : ℂ) - 1) ^ 3) := by
        unfold g4Hat; simp [hx, hb, hxb]
      have hxx : g4Hat p x b x = 0 := g4Local_dft_endpoint_zero x b hx
      have hbb : g4Hat p x b b = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
        unfold g4Hat; simp [hx, hb, hxb]
      have hrest : ∀ c ∈ ((Finset.univ.erase (0 : ZMod p)).erase x).erase b,
          g4Hat p x b c = 1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2)) := by
        intro c hc
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        have hc1 := Finset.mem_of_mem_erase hc
        have hcx : c ≠ x := Finset.ne_of_mem_erase hc1
        have hc0 : c ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc1)
        unfold g4Hat; simp [hx, hb, hc0, Ne.symm hcx, Ne.symm hxb, Ne.symm hcb]
      have hcard_er3 : ((((Finset.univ.erase (0 : ZMod p)).erase x).erase b).card : ℂ) = (p : ℂ) - 3 := by
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem hx_mem,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        have hsub : p - 1 - 1 - 1 = p - 3 := by omega
        rw [hsub, Nat.cast_sub hp3]; norm_num
      rw [h0, hxx, hbb, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard_er3]
      unfold f3Hat; simp only [hx, hb, hxb, and_self, or_self, ↓reduceIte]
      field_simp [hpm1, hpm2]; ring

/-- **Twisted Channel-2 Factorization (`v`-sum)**:
    For every odd prime `p ≥ 3`, `a ≠ 0`, and `u : ZMod p`,
    `∑_{v : ZMod p} \widehat{g}_p(u - a, -a, v - a) = (p / (p - 1)) · \widehat{f}_{3,p}(u - a, -a)`. -/
theorem g4Local_twisted_sum_v {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a u : ZMod p) (ha : a ≠ 0) :
    ∑ v : ZMod p, g4Hat p (u - a) (-a) (v - a) =
      ((p : ℂ) / ((p : ℂ) - 1)) * f3Hat p (u - a) (-a) := by
  have hshift : ∑ v : ZMod p, g4Hat p (u - a) (-a) (v - a) =
      ∑ c : ZMod p, g4Hat p (u - a) (-a) c :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  rw [hshift]
  exact g4Hat_sum_c_of_b_ne_zero hp hp3 (u - a) (-a) (neg_ne_zero.mpr ha)

/-- **Twisted Channel-2 Factorization (`u`-sum)**:
    For every odd prime `p ≥ 3`, `a ≠ 0`, and `v : ZMod p`,
    `∑_{u : ZMod p} \widehat{g}_p(u - a, -a, v - a) = (p / (p - 1)) · \widehat{f}_{3,p}(-a, v - a)`. -/
theorem g4Local_twisted_sum_u {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a v : ZMod p) (ha : a ≠ 0) :
    ∑ u : ZMod p, g4Hat p (u - a) (-a) (v - a) =
      ((p : ℂ) / ((p : ℂ) - 1)) * f3Hat p (-a) (v - a) := by
  have hsym : ∑ u : ZMod p, g4Hat p (u - a) (-a) (v - a) =
      ∑ u : ZMod p, g4Hat p (v - a) (-a) (u - a) :=
    Finset.sum_congr rfl fun u _ => g4Hat_symm (u - a) (-a) (v - a)
  rw [hsym, g4Local_twisted_sum_v hp hp3 a v ha, f3Hat_symm]

/-- Helper: `∑_{x : ZMod p} \widehat{f}_{3,p}(x, b) = 0` for every `b ≠ 0`. -/
private lemma f3Hat_sum_first_zero {p : ℕ} [NeZero p] (_hp : p.Prime) (hp3 : 3 ≤ p)
    (b : ZMod p) (hb : b ≠ 0) :
    ∑ x : ZMod p, f3Hat p x b = 0 := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hb_mem : b ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hb_mem]
  have h0 : f3Hat p 0 b = 1 / ((p : ℂ) - 1) ^ 2 := by unfold f3Hat; simp [hb]
  have hbb : f3Hat p b b = 0 := by unfold f3Hat; simp [hb]
  have hrest : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)).erase b,
      f3Hat p x b = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
    intro x hx
    have hxb : x ≠ b := Finset.ne_of_mem_erase hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
    unfold f3Hat; simp [hb, hx0, hxb]
  have hcard : (((Finset.univ.erase (0 : ZMod p)).erase b).card : ℂ) = (p : ℂ) - 2 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    have hp2 : 2 ≤ p := by omega
    have hsub : p - 1 - 1 = p - 2 := by omega
    rw [hsub, Nat.cast_sub hp2]; norm_num
  rw [h0, hbb, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp [hpm1, hpm2]

/-- **Twisted Channel-2 Double-Sum Vanishing**:
    For every odd prime `p ≥ 3` and every `a ≠ 0`,
    `∑_{u : ZMod p} ∑_{v : ZMod p} \widehat{g}_p(u - a, -a, v - a) = 0`. -/
theorem g4Local_twisted_double_sum_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a : ZMod p) (ha : a ≠ 0) :
    ∑ u : ZMod p, ∑ v : ZMod p, g4Hat p (u - a) (-a) (v - a) = 0 := by
  have hinner : ∀ u : ZMod p,
      ∑ v : ZMod p, g4Hat p (u - a) (-a) (v - a) =
        ((p : ℂ) / ((p : ℂ) - 1)) * f3Hat p (u - a) (-a) :=
    fun u => g4Local_twisted_sum_v hp hp3 a u ha
  rw [Finset.sum_congr rfl (fun u _ => hinner u), ← Finset.mul_sum]
  have hshift : ∑ u : ZMod p, f3Hat p (u - a) (-a) = ∑ x : ZMod p, f3Hat p x (-a) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  rw [hshift, f3Hat_sum_first_zero hp hp3 (-a) (neg_ne_zero.mpr ha), mul_zero]

/-- **Shifted `f3Hat` Dirichlet-Character Expansion**:
    For every odd prime `p ≥ 3`, every `a ≠ 0`, and every `y : ZMod p`,
    `∑_{u : ZMod p} \widehat{f}_{3,p}(u - a, -a) e_p(u y)
       = ((p - 1)^2 (p - 2))⁻¹ ∑_{χ ≠ 1} χ(a) · τ(\overline{χ}) · χ(y)`,
    where `τ(\overline{χ}) = ∑_{t : ZMod p} star (χ t) · e_p(t)`. -/
theorem f3Hat_shifted_char_expansion {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p)
    (a y : ZMod p) (ha : a ≠ 0) :
    haveI := Classical.decEq (DirichletCharacter ℂ p)
    ∑ u : ZMod p, f3Hat p (u - a) (-a) * eZMod p (u * y) =
      (1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) *
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
          χ a * (∑ t : ZMod p, star (χ t) * eZMod p t) * χ y := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  by_cases hy : y = 0
  · subst hy
    have hlhs : ∑ u : ZMod p, f3Hat p (u - a) (-a) * eZMod p (u * 0) = 0 := by
      simp_rw [mul_zero, eZMod_zero, mul_one]
      have hshift : ∑ u : ZMod p, f3Hat p (u - a) (-a) = ∑ x : ZMod p, f3Hat p x (-a) :=
        Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
      rw [hshift]
      exact f3Hat_sum_first_zero hp hp3 (-a) (neg_ne_zero.mpr ha)
    have hrhs : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
        χ a * (∑ t : ZMod p, star (χ t) * eZMod p t) * χ 0 = 0 := by
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [χ.map_nonunit not_isUnit_zero, mul_zero]
    rw [hlhs, hrhs, mul_zero]
  · -- Both sides equal `((p - 1) * eZMod p (a * y) + 1) / ((p - 1)^2 * (p - 2))`.
    have hsum_e_y : ∑ u : ZMod p, eZMod p (u * y) = 0 := by
      have hmul : ∑ u : ZMod p, eZMod p (u * y) = ∑ u : ZMod p, eZMod p (y * u) :=
        Finset.sum_congr rfl fun u _ => by rw [mul_comm]
      rw [hmul, sum_eZMod_mul y, if_neg hy]
    have hsum_e_1 : ∑ t : ZMod p, eZMod p t = 0 := by
      have h1 : ∑ t : ZMod p, eZMod p t = ∑ t : ZMod p, eZMod p (1 * t) :=
        Finset.sum_congr rfl fun t _ => by rw [one_mul]
      rw [h1, sum_eZMod_mul (1 : ZMod p), if_neg one_ne_zero]
    have hlhs : ∑ u : ZMod p, f3Hat p (u - a) (-a) * eZMod p (u * y) =
        (((p : ℂ) - 1) * eZMod p (a * y) + 1) / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have ha_mem : a ∈ Finset.univ.erase (0 : ZMod p) := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ ha_mem]
      have h0 : f3Hat p (0 - a) (-a) = 0 := by
        rw [zero_sub]; unfold f3Hat; simp [neg_ne_zero.mpr ha]
      have ha_val : f3Hat p (a - a) (-a) = 1 / ((p : ℂ) - 1) ^ 2 := by
        rw [sub_self]; unfold f3Hat; simp [neg_ne_zero.mpr ha]
      have hrest : ∀ u ∈ (Finset.univ.erase (0 : ZMod p)).erase a,
          f3Hat p (u - a) (-a) * eZMod p (u * y) =
            -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) * eZMod p (u * y) := by
        intro u hu
        have hua : u ≠ a := Finset.ne_of_mem_erase hu
        have hu0 : u ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        have hsub0 : u - a ≠ 0 := sub_ne_zero.mpr hua
        have hsub_ne : u - a ≠ -a := by
          intro heq
          apply hu0
          linear_combination heq
        have hf : f3Hat p (u - a) (-a) = -(1 / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) := by
          unfold f3Hat; simp [hsub0, neg_ne_zero.mpr ha, hsub_ne]
        rw [hf]
      have hsum_rem : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase a, eZMod p (u * y) =
          -(1 : ℂ) - eZMod p (a * y) := by
        have hsp1 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun u => eZMod p (u * y)) (Finset.mem_univ (0 : ZMod p))
        have hsp2 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
          (fun u => eZMod p (u * y)) ha_mem
        dsimp only at hsp1 hsp2
        rw [← hsp2, zero_mul, eZMod_zero, hsum_e_y] at hsp1
        linear_combination hsp1
      rw [h0, zero_mul, zero_add, ha_val, Finset.sum_congr rfl hrest, ← Finset.mul_sum, hsum_rem]
      field_simp [hpm1, hpm2]; ring
    have hrhs : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
        χ a * (∑ t : ZMod p, star (χ t) * eZMod p t) * χ y =
        ((p : ℂ) - 1) * eZMod p (a * y) + 1 := by
      have hrew : ∀ χ : DirichletCharacter ℂ p,
          χ a * (∑ t : ZMod p, star (χ t) * eZMod p t) * χ y =
            ∑ t : ZMod p, (star (χ t) * χ (a * y)) * eZMod p t := by
        intro χ
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul]; ring
      simp_rw [hrew]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have ht0 : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
          (star (χ 0) * χ (a * y)) * eZMod p 0 = 0 := by
        refine Finset.sum_eq_zero fun χ _ => ?_
        rw [χ.map_nonunit not_isUnit_zero, star_zero, zero_mul, zero_mul]
      rw [ht0, zero_add]
      have hinner : ∀ t ∈ Finset.univ.erase (0 : ZMod p),
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
              (star (χ t) * χ (a * y)) * eZMod p t =
            ((if t = a * y then ((p : ℂ) - 1) else 0) - 1) * eZMod p t := by
        intro t ht
        rw [← Finset.sum_mul]
        congr 1
        exact sum_dirichlet_ne_one_mul hp t (a * y) (Finset.ne_of_mem_erase ht) (mul_ne_zero ha hy)
      rw [Finset.sum_congr rfl hinner]
      have hsplit : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          ((if t = a * y then ((p : ℂ) - 1) else 0) - 1) * eZMod p t =
          (∑ t ∈ Finset.univ.erase (0 : ZMod p),
              if t = a * y then ((p : ℂ) - 1) * eZMod p t else 0) -
            ∑ t ∈ Finset.univ.erase (0 : ZMod p), eZMod p t := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hteq : t = a * y
        · simp only [hteq, ↓reduceIte]; ring
        · simp only [hteq, ↓reduceIte]; ring
      rw [hsplit]
      have hay_mem : a * y ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨mul_ne_zero ha hy, Finset.mem_univ _⟩
      have hterm1 : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
          (if t = a * y then ((p : ℂ) - 1) * eZMod p t else 0) =
          ((p : ℂ) - 1) * eZMod p (a * y) := by
        simp [Finset.sum_ite_eq', hay_mem]
      have hterm2 : ∑ t ∈ Finset.univ.erase (0 : ZMod p), eZMod p t = -(1 : ℂ) := by
        have hsp := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun t => eZMod p t) (Finset.mem_univ (0 : ZMod p))
        dsimp only at hsp
        rw [eZMod_zero, hsum_e_1] at hsp
        linear_combination hsp
      rw [hterm1, hterm2]; ring
    rw [hlhs, hrhs]; ring

/-! ## Section 4: Exact Closed-Form Marginals `M_{1,p}`, `M_{2,p}`, `M_{3,p}` -/

/-- **Exact Marginal over `x_3`**: `p⁻¹ ∑_{x_3} g_p(x_1, x_2, x_3) = \mathfrak{S}_{3,p}({0, x_1, x_1+x_2})`. -/
theorem g4Local_marginal_x3 {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (x1 x2 : ZMod p) :
    ((p : ℂ))⁻¹ * ∑ x3 : ZMod p, g4Local p x1 x2 x3 = S3Local p x1 (x1 + x2) := by
  have hshift : ∑ x3 : ZMod p, g4Local p x1 x2 x3 =
      ∑ h : ZMod p, fLocal 2 p ![x1, x1 + x2] h :=
    Fintype.sum_equiv (Equiv.addLeft (x1 + x2)) _ _ (fun _ => rfl)
  rw [hshift]
  exact fLocal_endpoint_average hp hp3 ![x1, x1 + x2]

/-- **Exact Marginal over `x_1`** (by reversal symmetry):
    `p⁻¹ ∑_{x_1} g_p(x_1, x_2, x_3) = \mathfrak{S}_{3,p}({0, x_2, x_2 + x_3})`. -/
theorem g4Local_marginal_x1 {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (x2 x3 : ZMod p) :
    ((p : ℂ))⁻¹ * ∑ x1 : ZMod p, g4Local p x1 x2 x3 = S3Local p x2 (x2 + x3) := by
  have hsym : ∀ x1 : ZMod p, g4Local p x1 x2 x3 = g4Local p x3 x2 x1 := by
    intro x1
    rw [g4Local_eval, g4Local_eval]
    have hsum : x3 + x2 + x1 = x1 + x2 + x3 := by ring
    rw [hsum]
    set H : ZMod p := x1 + x2 + x3
    let φ : ZMod p ≃ ZMod p :=
      { toFun := fun z => H - z
        invFun := fun z => H - z
        left_inv := fun z => by ring
        right_inv := fun z => by ring }
    have himg : ({0, x1, x1 + x2, H} : Finset (ZMod p)).map φ.toEmbedding =
        ({0, x3, x3 + x2, H} : Finset (ZMod p)) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl
        · right; right; right; simp [φ, H]
        · right; right; left; simp [φ, H]; try ring
        · right; left; simp [φ, H]; try ring
        · left; simp [φ, H]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨H, by simp, by simp [φ]⟩
        · exact ⟨x1 + x2, by simp, by simp [φ, H]; try ring⟩
        · exact ⟨x1, by simp, by simp [φ, H]; try ring⟩
        · exact ⟨0, by simp, by simp [φ, H]⟩
    have hcard : ({0, x1, x1 + x2, H} : Finset (ZMod p)).card =
        ({0, x3, x3 + x2, H} : Finset (ZMod p)).card := by
      rw [← himg, Finset.card_map]
    rw [hcard]
  simp_rw [hsym]
  rw [g4Local_marginal_x3 hp hp3 x3 x2]
  unfold S3Local SLocalTilde
  rw [tupleSet0_pair, tupleSet0_pair]
  set S : ZMod p := x2 + x3
  let ψ : ZMod p ≃ ZMod p :=
    { toFun := fun z => S - z
      invFun := fun z => S - z
      left_inv := fun z => by ring
      right_inv := fun z => by ring }
  have himg : ({0, x3, x3 + x2} : Finset (ZMod p)).map ψ.toEmbedding =
      ({0, x2, S} : Finset (ZMod p)) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · right; right; simp [ψ, S]
      · right; left; simp [ψ, S]; try ring
      · left; simp [ψ, S]; try ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨x3 + x2, by simp, by simp [ψ, S]; try ring⟩
      · exact ⟨x3, by simp, by simp [ψ, S]; try ring⟩
      · exact ⟨0, by simp, by simp [ψ, S]⟩
  have hcard : ({0, x3, x3 + x2} : Finset (ZMod p)).card = ({0, x2, S} : Finset (ZMod p)).card := by
    rw [← himg, Finset.card_map]
  rw [hcard]

/-- **Exact Marginal over `x_2`**:
    `p⁻¹ ∑_{x_2} g_p(x_1, x_2, x_3) = \mathfrak{S}_{2,p}(x_1) \mathfrak{S}_{2,p}(x_3)
       - (p / ((p-1)^4 (p-2))) · 1_{x_1 ≠ 0, x_3 ≠ 0} ((p-1) 1_{x_1+x_3 = 0} - 1)`. -/
theorem g4Local_marginal_x2 {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 ≤ p) (x1 x3 : ZMod p) :
    ((p : ℂ))⁻¹ * ∑ x2 : ZMod p, g4Local p x1 x2 x3 =
      S2Local p x1 * S2Local p x3 -
        ((p : ℂ) / (((p : ℂ) - 1) ^ 4 * ((p : ℂ) - 2))) *
          (if x1 ≠ 0 ∧ x3 ≠ 0 then
            (((p : ℂ) - 1) * (if x1 + x3 = 0 then (1 : ℂ) else 0) - 1)
           else 0) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  simp_rw [← g4Local_eq_inv_3d_dft hp hp3]
  have havg : ((p : ℂ))⁻¹ * ∑ x2 : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
        g4Hat p a b c * eZMod p (a * x1 + b * x2 + c * x3) =
      ∑ a : ZMod p, ∑ c : ZMod p, g4Hat p a 0 c * eZMod p (a * x1 + c * x3) := by
    have hswap : ∑ x2 : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          g4Hat p a b c * eZMod p (a * x1 + b * x2 + c * x3) =
        ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          g4Hat p a b c * eZMod p (a * x1 + c * x3) * ∑ x2 : ZMod p, eZMod p (b * x2) := by
      have hfac : ∀ x2 a b c : ZMod p,
          g4Hat p a b c * eZMod p (a * x1 + b * x2 + c * x3) =
            g4Hat p a b c * eZMod p (a * x1 + c * x3) * eZMod p (b * x2) := by
        intro x2 a b c
        rw [mul_assoc, ← eZMod_add]; congr 2; ring
      simp_rw [hfac]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_eZMod_mul]
    have hcol : ∀ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p,
          g4Hat p a b c * eZMod p (a * x1 + c * x3) * (if b = 0 then (p : ℂ) else 0) =
        (p : ℂ) * ∑ c : ZMod p, g4Hat p a 0 c * eZMod p (a * x1 + c * x3) := by
      intro a
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have : ∑ b : ZMod p, g4Hat p a b c * eZMod p (a * x1 + c * x3) * (if b = 0 then (p : ℂ) else 0) =
          g4Hat p a 0 c * eZMod p (a * x1 + c * x3) * (p : ℂ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        have h0 : ∑ b ∈ Finset.univ.erase (0 : ZMod p),
            g4Hat p a b c * eZMod p (a * x1 + c * x3) * (if b = 0 then (p : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [Finset.ne_of_mem_erase hb]
        rw [h0, add_zero]; simp
      rw [this]; ring
    simp_rw [hcol, ← Finset.mul_sum]
    field_simp [hpC]
  rw [havg]
  have hhat0 : ∀ a c : ZMod p,
      g4Hat p a 0 c =
        (if a = 0 ∧ c = 0 then (1 : ℂ) else 0)
        + (1 / ((p : ℂ) - 1) ^ 2) *
            ((if a ≠ 0 ∧ c = 0 then 1 else 0) + (if a = 0 ∧ c ≠ 0 then 1 else 0))
        + (1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2))) *
            ((if a ≠ 0 ∧ c ≠ 0 then 1 else 0) - (if a ≠ 0 ∧ c = a then 1 else 0)) := by
    intro a c; unfold g4Hat
    by_cases ha : a = 0
    · subst ha; by_cases hc : c = 0 <;> simp [hc]
    · by_cases hc : c = 0
      · subst hc; simp [ha, Ne.symm ha]
      · by_cases hac : a = c
        · subst hac; simp [ha, Ne.symm ha]
        · simp [ha, hc, hac, Ne.symm ha, Ne.symm hc, Ne.symm hac]
  have sum_nz' : ∀ x : ZMod p,
      ∑ t : ZMod p, (if t = 0 then (0 : ℂ) else eZMod p (t * x)) = ramanujanPrime p x := by
    intro x; rw [ramanujanPrime_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
  have s00 : ∑ a : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) = 1 := by
    have h1 : ∀ a c : ZMod p,
        (if a = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
        if a = 0 then (if c = 0 then (1 : ℂ) else 0) else 0 := by
      intro a c; by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc, eZMod_zero]
    simp_rw [h1]; simp
  have s10 : ∑ a : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) = ramanujanPrime p x1 := by
    have h1 : ∀ a c : ZMod p,
        (if a ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
        if c = 0 then (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) else 0 := by
      intro a c; by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc]
    simp_rw [h1]; simp [sum_nz']
  have s01 : ∑ a : ZMod p, ∑ c : ZMod p,
      (if a = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) = ramanujanPrime p x3 := by
    have h1 : ∀ a c : ZMod p,
        (if a = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
        if a = 0 then (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) else 0 := by
      intro a c; by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc]
    simp_rw [h1]; simp [sum_nz']
  have s11 : ∑ a : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
      ramanujanPrime p x1 * ramanujanPrime p x3 := by
    have h1 : ∀ a c : ZMod p,
        (if a ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
        (if a = 0 then (0 : ℂ) else eZMod p (a * x1)) *
        (if c = 0 then (0 : ℂ) else eZMod p (c * x3)) :=
      fun a c => by by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc, eZMod_add]
    simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, sum_nz']
  have saa : ∑ a : ZMod p, ∑ c : ZMod p,
      (if a ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
      ramanujanPrime p (x1 + x3) := by
    have h1 : ∀ a c : ZMod p,
        (if a ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3) =
        if c = a then (if a = 0 then (0 : ℂ) else eZMod p (a * (x1 + x3))) else 0 := by
      intro a c; by_cases ha : a = 0 <;> by_cases hc : c = a <;> simp [ha, hc, mul_add]
    simp_rw [h1]; simp [sum_nz']
  have hexp0 : ∀ a c : ZMod p,
      g4Hat p a 0 c * eZMod p (a * x1 + c * x3) =
        (if a = 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3)
        + (1 / ((p : ℂ) - 1) ^ 2) *
            ((if a ≠ 0 ∧ c = 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3)
             + (if a = 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3))
        + (1 / (((p : ℂ) - 1) ^ 3 * ((p : ℂ) - 2))) *
            ((if a ≠ 0 ∧ c ≠ 0 then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3)
             - (if a ≠ 0 ∧ c = a then (1 : ℂ) else 0) * eZMod p (a * x1 + c * x3)) := by
    intro a c; rw [hhat0]; ring
  simp_rw [hexp0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [s00, s10, s01, s11, saa]
  unfold S2Local ramanujanPrime
  by_cases h1 : x1 = 0
  · subst h1; by_cases h3 : x3 = 0 <;> simp [h3] <;> field_simp [hpm1, hpm2] <;> ring
  · by_cases h3 : x3 = 0
    · subst h3; simp [h1]; field_simp [hpm1, hpm2]; ring
    · by_cases h13 : x1 + x3 = 0
      · simp [h1, h3, h13]; field_simp [hpm1, hpm2]; ring
      · simp [h1, h3, h13]; field_simp [hpm1, hpm2]; ring

/-! ## Section 5: Exact 15-Term Partition-Lattice Möbius Expansion on `\Pi_4` -/

/-- Indicator returning `1 : ℂ` if a Prop holds, else `0`. -/
private noncomputable def indC (P : Prop) [Decidable P] : ℂ := if P then 1 else 0

/-- **Exact 15-Term Partition-Lattice Möbius Expansion** of `g_p(x_1, x_2, x_3)` for all primes `p ≥ 5`:
    Every nonzero term among the 15 partitions of `{0, j_1, j_2, h}` is listed explicitly;
    in particular, the two double-pair partitions `{{0,1},{2,3}}` (`x_1 = 0 ∧ x_3 = 0`) and
    `{{0,2},{1,3}}` (`x_1 + x_2 = 0 ∧ x_2 + x_3 = 0`) have Möbius weight **identically `0`**. -/
theorem g4Local_mobius_pi4 {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) (x1 x2 x3 : ZMod p) :
    let j1 := x1
    let j2 := x1 + x2
    let h := x1 + x2 + x3
    g4Local p x1 x2 x3 =
      (((p : ℂ) ^ 2 * ((p : ℂ) - 4)) / (((p : ℂ) - 1) ^ 2 * ((p : ℂ) - 2))) *
        (1
         + (1 / ((p : ℂ) - 4)) *
             (indC (j1 = 0) + indC (j2 = j1) + indC (h = j2) + indC (j2 = 0) + indC (h = j1))
         + (2 / (((p : ℂ) - 1) * ((p : ℂ) - 4))) * indC (h = 0)
         - (1 / (((p : ℂ) - 1) * ((p : ℂ) - 4))) * indC (h = 0 ∧ j2 = j1)
         - (1 / ((p : ℂ) - 4)) * (indC (j1 = 0 ∧ j2 = 0) + indC (j2 = j1 ∧ h = j1))
         - ((p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4))) *
             (indC (j1 = 0 ∧ h = 0) + indC (j2 = 0 ∧ h = 0))
         + ((p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4))) * indC (j1 = 0 ∧ j2 = 0 ∧ h = 0)) := by
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm2 : (p : ℂ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  have hpm4 : (p : ℂ) - 4 ≠ 0 := by
    have : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
    exact sub_ne_zero.mpr (by exact_mod_cast this.ne')
  dsimp only
  rw [g4Local_eval, card_quad_ZMod]
  have hcard2 : (({0, x1 + x2 + x3} : Finset (ZMod p)).card : ℂ) =
      1 + (if x1 + x2 + x3 = 0 then 0 else 1) := by
    by_cases hm : x1 + x2 + x3 = 0
    · rw [hm]; simp
    · rw [Finset.card_pair (Ne.symm hm), if_neg hm]; norm_num
  rw [hcard2]
  set j1 := x1
  set j2 := x1 + x2
  set h := x1 + x2 + x3
  clear_value j1 j2 h
  unfold indC
  -- Pruned 15-branch partition tree of {0, j1, j2, h}
  have h11 : (1 : ℂ) + 1 = 2 := by norm_num
  have h111 : (1 : ℂ) + 1 + 1 = 3 := by norm_num
  have h1111 : (1 : ℂ) + 1 + 1 + 1 = 4 := by norm_num
  have hpm14 : ((p : ℂ) - 1) * ((p : ℂ) - 4) ≠ 0 := mul_ne_zero hpm1 hpm4
  by_cases h1 : j1 = 0
  · subst h1
    by_cases h2 : j2 = 0
    · subst h2
      by_cases h3 : h = 0
      · subst h3
        simp only [↓reduceIte, and_self, or_self, add_zero, zero_add, sub_zero, mul_one, one_mul]
        have ha : (1 : ℂ) + 1 / ((p : ℂ) - 4) * (1 + 1 + 1 + 1 + 1) - 1 / ((p : ℂ) - 4) * (1 + 1) =
            ((p : ℂ) - 1) / ((p : ℂ) - 4) := by field_simp [hpm4]; ring
        have hb : 2 / (((p : ℂ) - 1) * ((p : ℂ) - 4)) - 1 / (((p : ℂ) - 1) * ((p : ℂ) - 4)) -
            (p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4)) * (1 + 1) +
            (p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4)) =
            -(1 : ℂ) / ((p : ℂ) - 4) := by
          have hcomb : ∀ x : ℂ, 2 / x - 1 / x - (p : ℂ) / x * (1 + 1) + (p : ℂ) / x = (1 - (p : ℂ)) / x := by
            intro x; ring
          rw [hcomb]; field_simp [hpm1, hpm4]; ring
        have hc : ((p : ℂ) - 1) / ((p : ℂ) - 4) + -(1 : ℂ) / ((p : ℂ) - 4) =
            ((p : ℂ) - 2) / ((p : ℂ) - 4) := by field_simp [hpm4]; ring
        have hsum : (1 : ℂ) + 1 / ((p : ℂ) - 4) * (1 + 1 + 1 + 1 + 1) +
            2 / (((p : ℂ) - 1) * ((p : ℂ) - 4)) - 1 / (((p : ℂ) - 1) * ((p : ℂ) - 4)) -
            1 / ((p : ℂ) - 4) * (1 + 1) - (p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4)) * (1 + 1) +
            (p : ℂ) / (((p : ℂ) - 1) * ((p : ℂ) - 4)) =
            ((p : ℂ) - 2) / ((p : ℂ) - 4) := by linear_combination ha + hb + hc
        rw [hsum]; field_simp [hpm1, hpm2, hpm4]; ring
      · simp only [h3, ↓reduceIte, and_self, and_false, false_and, or_self, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
    · by_cases h3 : h = 0
      · subst h3; simp only [h2, Ne.symm h2, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
      · by_cases h32 : h = j2
        · subst h32; simp only [h3, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
        · simp only [h2, h3, h32, ↓reduceIte, and_true, true_and, and_false, false_and, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
  · by_cases h2 : j2 = 0
    · subst h2
      by_cases h3 : h = 0
      · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
      · by_cases h31 : h = j1
        · subst h31; simp only [h3, Ne.symm h3, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
        · simp only [h1, Ne.symm h1, h3, h31, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
    · by_cases h21 : j2 = j1
      · subst h21
        by_cases h3 : h = 0
        · subst h3; simp only [h1, Ne.symm h1, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
        · by_cases h32 : h = j2
          · subst h32; simp only [h3, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
          · simp only [h1, h3, h32, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
      · by_cases h3 : h = 0
        · subst h3; simp only [h1, h2, h21, Ne.symm h1, Ne.symm h2, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
        · by_cases h31 : h = j1
          · subst h31; simp only [h1, h2, h21, Ne.symm h21, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
          · by_cases h32 : h = j2
            · subst h32; simp only [h1, h2, h21, h31, ↓reduceIte, and_true, true_and, and_false, false_and, or_true, true_or, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111]; field_simp [hpm1, hpm2, hpm4, hpm14]; ring
            · simp only [h1, h2, h21, h3, h31, h32, ↓reduceIte, and_false, false_and, or_false, add_zero, zero_add, sub_zero, mul_one, mul_zero, one_mul, zero_mul, h11, h111, h1111]; ring

end FourPoint3D

/-! ## Section 6: Exact Finite 3D Inclusion-Exclusion Kernel Identity for `E_2(2m)` -/

section InclusionExclusion

/-- **Exact Finite 3D Inclusion-Exclusion Kernel Identity** (for every `m ≥ 2`, `h = 2m`):
    For ANY functions `G_odd : ℕ → ℕ → ℕ → ℝ`, `F3_odd : ℕ → ℕ → ℝ` (symmetric: `F3_odd u v = F3_odd v u`),
    and `S2_odd : ℕ → ℝ`:
    defining
    - `Σ_3(2m) = 2 ∑_{y=1}^{m-1} F3_odd y (m - y)`,
    - `2 Σ_4(2m) = 8 ∑_{y1=1}^{m-2} ∑_{y2=1}^{m-1-y1} G_odd y1 y2 (m - y1 - y2)`,
    - `R_2(2m) = 8 ∑_{y=1}^{m-1} (m - y) S2_odd y - (2m)^2`
      (since `2 ∑_{d=2, even}^{2m-2} (2m - d) (2 S2_odd (d/2)) - (2m)^2 = 8 ∑_{y=1}^{m-1} (m - y) S2_odd y - (2m)^2`),
    - `E_2(2m) = 2 Σ_4(2m) - 2 (2m) Σ_3(2m) + (2m)^2 - R_2(2m)`,
    - `K_odd(y1, y2, y3) = G_odd y1 y2 y3 - F3_odd y1 (y2 + y3) - F3_odd (y1 + y2) y3 - S2_odd y2 + 2`,
    we have the **exact algebraic identity**:
    `8 ∑_{y1+y2+y3=m} K_odd(y1, y2, y3) = E_2(2m) + 8 (Σ_3(2m) - 2m) + 4 (2 ∑_{y=1}^{m-1} S2_odd y - 2m) + 16`. -/
theorem inclusion_exclusion_kernel_identity
    (G_odd : ℕ → ℕ → ℕ → ℝ) (F3_odd : ℕ → ℕ → ℝ) (S2_odd : ℕ → ℝ)
    (hF3_sym : ∀ u v, F3_odd u v = F3_odd v u)
    (m : ℕ) (hm : 2 ≤ m) :
    let simplex := (Finset.Ico 1 m).biUnion (fun y1 => (Finset.Ico 1 (m - y1)).image (fun y2 => (y1, y2)))
    let K_sum : ℝ := 8 * ∑ p ∈ simplex,
      (G_odd p.1 p.2 (m - p.1 - p.2)
       - F3_odd p.1 (m - p.1)
       - F3_odd (p.1 + p.2) (m - p.1 - p.2)
       - S2_odd p.2
       + 2)
    let two_S4 : ℝ := 8 * ∑ p ∈ simplex, G_odd p.1 p.2 (m - p.1 - p.2)
    let S3 : ℝ := 2 * ∑ y ∈ Finset.Ico 1 m, F3_odd y (m - y)
    let R2 : ℝ := 8 * (∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - (y : ℝ)) * S2_odd y) - (2 * (m : ℝ)) ^ 2
    let sum_S2 : ℝ := 2 * ∑ y ∈ Finset.Ico 1 m, S2_odd y
    let E2 : ℝ := two_S4 - 2 * (2 * (m : ℝ)) * S3 + (2 * (m : ℝ)) ^ 2 - R2
    K_sum = E2 + 8 * (S3 - 2 * (m : ℝ)) + 4 * (sum_S2 - 2 * (m : ℝ)) + 16 := by
  intro simplex K_sum two_S4 S3 R2 sum_S2 E2
  have hbi : ∀ f : ℕ × ℕ → ℝ,
      ∑ p ∈ simplex, f p = ∑ y1 ∈ Finset.Ico 1 m, ∑ y2 ∈ Finset.Ico 1 (m - y1), f (y1, y2) := by
    intro f
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ hab; exact (Prod.mk.inj hab).2
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      rcases Finset.mem_image.mp hpa with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hpb with ⟨_, _, hEq⟩
      exact hab (Prod.mk.inj hEq).1.symm
  have hF1 : ∑ p ∈ simplex, F3_odd p.1 (m - p.1) =
      (((m : ℝ) - 2) / 2) * ∑ y ∈ Finset.Ico 1 m, F3_odd y (m - y) := by
    rw [hbi (fun p => F3_odd p.1 (m - p.1))]
    have hinner : ∀ y1 ∈ Finset.Ico 1 m,
        ∑ _y2 ∈ Finset.Ico 1 (m - y1), F3_odd y1 (m - y1) =
          ((m : ℝ) - 1 - (y1 : ℝ)) * F3_odd y1 (m - y1) := by
      intro y1 hy1
      have hy1_lt : y1 < m := (Finset.mem_Ico.mp hy1).2
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcast : ((m - y1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 - (y1 : ℝ) := by
        have h1 : 1 ≤ m - y1 := by omega
        have h2 : y1 ≤ m := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]; ring
      rw [hcast]
    rw [Finset.sum_congr rfl hinner]
    have hrev : ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * F3_odd y (m - y) =
        ∑ y ∈ Finset.Ico 1 m, ((y : ℝ) - 1) * F3_odd y (m - y) := by
      refine Finset.sum_bij (fun y _ => m - y) ?_ ?_ ?_ ?_
      · intro y hy; dsimp only; rw [Finset.mem_Ico] at hy ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; refine ⟨m - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro y hy
        dsimp only
        have hy_le : y ≤ m := (Finset.mem_Ico.mp hy).2.le
        have hsub : m - (m - y) = y := by omega
        rw [hsub, hF3_sym (m - y) y, Nat.cast_sub hy_le]
        ring
    have hadd : 2 * ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * F3_odd y (m - y) =
        ((m : ℝ) - 2) * ∑ y ∈ Finset.Ico 1 m, F3_odd y (m - y) := by
      calc 2 * ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * F3_odd y (m - y)
          = (∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * F3_odd y (m - y)) +
            (∑ y ∈ Finset.Ico 1 m, ((y : ℝ) - 1) * F3_odd y (m - y)) := by
              rw [← hrev]; ring
        _ = ∑ y ∈ Finset.Ico 1 m, (((m : ℝ) - 1 - (y : ℝ)) + ((y : ℝ) - 1)) * F3_odd y (m - y) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = ((m : ℝ) - 2) * ∑ y ∈ Finset.Ico 1 m, F3_odd y (m - y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hF2 : ∑ p ∈ simplex, F3_odd (p.1 + p.2) (m - p.1 - p.2) =
      (((m : ℝ) - 2) / 2) * ∑ y ∈ Finset.Ico 1 m, F3_odd y (m - y) := by
    have hbij : ∑ p ∈ simplex, F3_odd (p.1 + p.2) (m - p.1 - p.2) =
        ∑ p ∈ simplex, F3_odd p.1 (m - p.1) := by
      refine Finset.sum_bij (fun p _ => (m - p.1 - p.2, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨y1, hy1, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨y2, hy2, rfl⟩
        rw [Finset.mem_Ico] at hy1 hy2
        refine Finset.mem_biUnion.mpr ⟨m - y1 - y2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨y2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      · intro a ha b hb hab
        rcases Finset.mem_biUnion.mp ha with ⟨a1, ha1, hma⟩
        rcases Finset.mem_image.mp hma with ⟨a2, ha2, rfl⟩
        rcases Finset.mem_biUnion.mp hb with ⟨b1, hb1, hmb⟩
        rcases Finset.mem_image.mp hmb with ⟨b2, hb2, rfl⟩
        rw [Finset.mem_Ico] at ha1 ha2 hb1 hb2
        have h1 := (Prod.mk.inj hab).1
        have h2 := (Prod.mk.inj hab).2
        ext <;> dsimp at h1 h2 ⊢ <;> omega
      · intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨q1, hq1, hmq⟩
        rcases Finset.mem_image.mp hmq with ⟨q2, hq2, rfl⟩
        rw [Finset.mem_Ico] at hq1 hq2
        refine ⟨(m - q1 - q2, q2), ?_, ?_⟩
        · refine Finset.mem_biUnion.mpr ⟨m - q1 - q2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨q2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
        · ext
          · dsimp; omega
          · rfl
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨y1, hy1, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨y2, hy2, rfl⟩
        rw [Finset.mem_Ico] at hy1 hy2
        dsimp only
        have heq : m - (m - y1 - y2) = y1 + y2 := by omega
        rw [heq, hF3_sym]
    rw [hbij, hF1]
  have hS2 : ∑ p ∈ simplex, S2_odd p.2 =
      ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * S2_odd y := by
    have hswap : ∑ p ∈ simplex, S2_odd p.2 = ∑ p ∈ simplex, S2_odd p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨y1, hy1, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨y2, hy2, rfl⟩
        rw [Finset.mem_Ico] at hy1 hy2
        refine Finset.mem_biUnion.mpr ⟨y2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨y1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      · intro a _ b _ hab; ext; exact (Prod.mk.inj hab).2; exact (Prod.mk.inj hab).1
      · intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨q1, hq1, hmq⟩
        rcases Finset.mem_image.mp hmq with ⟨q2, hq2, rfl⟩
        rw [Finset.mem_Ico] at hq1 hq2
        refine ⟨(q2, q1), ?_, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨q2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨q1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      · intro _ _; rfl
    rw [hswap, hbi (fun p => S2_odd p.1)]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_lt : y < m := (Finset.mem_Ico.mp hy).2
    dsimp only
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcast : ((m - y - 1 : ℕ) : ℝ) = (m : ℝ) - 1 - (y : ℝ) := by
      have h1 : 1 ≤ m - y := by omega
      have h2 : y ≤ m := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]; ring
    rw [hcast]
  have hConst : ∑ _p ∈ simplex, (2 : ℝ) = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rw [hbi (fun _ => (2 : ℝ))]
    have hinner : ∀ y1 ∈ Finset.Ico 1 m,
        ∑ _y2 ∈ Finset.Ico 1 (m - y1), (2 : ℝ) = 2 * ((m : ℝ) - 1 - (y1 : ℝ)) := by
      intro y1 hy1
      have hy1_lt : y1 < m := (Finset.mem_Ico.mp hy1).2
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcast : ((m - y1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 - (y1 : ℝ) := by
        have h1 : 1 ≤ m - y1 := by omega
        have h2 : y1 ≤ m := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]; ring
      rw [hcast]; ring
    rw [Finset.sum_congr rfl hinner]
    have hrev : ∑ y ∈ Finset.Ico 1 m, 2 * ((m : ℝ) - 1 - (y : ℝ)) =
        ∑ y ∈ Finset.Ico 1 m, 2 * ((y : ℝ) - 1) := by
      refine Finset.sum_bij (fun y _ => m - y) ?_ ?_ ?_ ?_
      · intro y hy; dsimp only; rw [Finset.mem_Ico] at hy ⊢; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; refine ⟨m - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro y hy
        dsimp only
        have hy_le : y ≤ m := (Finset.mem_Ico.mp hy).2.le
        rw [Nat.cast_sub hy_le]; ring
    have hcard_ico : ((Finset.Ico 1 m).card : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hadd : 2 * ∑ y ∈ Finset.Ico 1 m, 2 * ((m : ℝ) - 1 - (y : ℝ)) =
        2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      calc 2 * ∑ y ∈ Finset.Ico 1 m, 2 * ((m : ℝ) - 1 - (y : ℝ))
          = (∑ y ∈ Finset.Ico 1 m, 2 * ((m : ℝ) - 1 - (y : ℝ))) +
            (∑ y ∈ Finset.Ico 1 m, 2 * ((y : ℝ) - 1)) := by rw [← hrev]; ring
        _ = ∑ _y ∈ Finset.Ico 1 m, 2 * ((m : ℝ) - 2) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((Finset.Ico 1 m).card : ℝ) * (2 * ((m : ℝ) - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by rw [hcard_ico]; ring
    linarith
  have hK_split : K_sum =
      two_S4
      - 8 * ∑ p ∈ simplex, F3_odd p.1 (m - p.1)
      - 8 * ∑ p ∈ simplex, F3_odd (p.1 + p.2) (m - p.1 - p.2)
      - 8 * ∑ p ∈ simplex, S2_odd p.2
      + 8 * ∑ _p ∈ simplex, (2 : ℝ) := by
    dsimp only [K_sum, two_S4]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hS2_rel : 8 * ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * S2_odd y =
      8 * ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - (y : ℝ)) * S2_odd y - 4 * sum_S2 := by
    dsimp only [sum_S2]
    have hsplit : ∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - 1 - (y : ℝ)) * S2_odd y =
        (∑ y ∈ Finset.Ico 1 m, ((m : ℝ) - (y : ℝ)) * S2_odd y) -
          ∑ y ∈ Finset.Ico 1 m, S2_odd y := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsplit]; ring
  rw [hK_split, hF1, hF2, hS2, hConst, hS2_rel]
  dsimp only [E2, R2, S3]
  ring

end InclusionExclusion

end SingularSeries
