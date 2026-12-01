import Mathlib
import SingularSeries.HigherDFT

/-!
# Machine-Checked Core Identities for Frontier Bounds (v1.4.0)

This module proves six exact finite/algebraic theorems underlying our two v1.4.0 frontier
results in `paper/sigma3_dirichlet_asymptotics.tex`:

1. `fejer_weight_sum`: exact triangle-weight sum `∑_{u=1}^{A-1} (1 - u/A) = (A - 1)/2`.
2. `unboundedness_Q_euler_factor`: exact odd-prime `Q`-divisibility Euler factor identity
   `(q(q-2)/(q-1)^2) * (q/(q^2-1) + 2q/((q-2)(q^2-1)) - 1/((q-2)(q^2-1))) = q/(q-1)^2`.
3. `fejer_local_totient_factor`: exact local totient-ratio sum
   `1 + ((q-1)/q) * (q/(q-1)^2) = q/(q-1)`.
4. `fejer_dilated_measure_nonneg`: nonnegativity of the band-limited dilated Fejér
   probability measure `ν_p(m) = (1/(p A)) ‖∑_{b=0}^{A-1} e(b (Qinv*m - m0)/p)‖²`.
5. `fejer_dilated_measure_sum_eq_one`: exact probability normalization `∑_{m : ZMod p} ν_p(m) = 1`
   for every prime `p`, bandwidth `1 ≤ A ≤ p`, nonzero dilation `Qinv : ZMod p`, and shift `m0`.
6. `shifted_divisor_reciprocity_identity`: exact 2D Kloosterman reciprocity identity
   `#{1 ≤ j < h : d₁ ∣ j ∧ d₂ ∣ (h - j)} = h/(d₁ d₂) - ((h u % d₂)/d₂ - 1/2) - ((h v % d₁)/d₁ - 1/2)`
   for all coprime `d₁, d₂ ≥ 2` with `d₁ ∤ h`, `d₂ ∤ h`, `u d₁ ≡ 1 (mod d₂)`, `v d₂ ≡ 1 (mod d₁)`.
-/

namespace SingularSeries

open scoped BigOperators

/-! ## Section 1: Exact Fejér & Euler Factor Identities for Theorem 2.10(2b) -/

/-- Exact sum of triangle Fejér weights: `∑_{u=1}^{A-1} (1 - u / A) = (A - 1) / 2`. -/
theorem fejer_weight_sum (A : ℕ) (hA : 1 ≤ A) :
    ∑ u ∈ Finset.Ico 1 A, (1 - (u : ℝ) / (A : ℝ)) = ((A : ℝ) - 1) / 2 := by
  have hAR : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_u : ∑ u ∈ Finset.Ico 1 A, (u : ℝ) = ((A : ℝ) - 1) * (A : ℝ) / 2 := by
    have hind : ∀ n : ℕ, ∑ u ∈ Finset.range n, (u : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hsp := Finset.sum_eq_sum_Ico_succ_bot hA (fun u : ℕ => (u : ℝ))
    rw [Nat.cast_zero, zero_add] at hsp
    have hrg : ∑ u ∈ Finset.range A, (u : ℝ) = ∑ u ∈ Finset.Ico 0 A, (u : ℝ) := by
      rw [Nat.Ico_zero_eq_range]
    rw [← hsp, ← hrg, hind A]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, hsum_u, Nat.cast_sub hA, Nat.cast_one]
  field_simp [hAR]
  ring

/-- Exact `Q`-divisibility Euler factor identity for odd primes `q | Q'` in Theorem 2.10(2b):
    `(q(q-2)/(q-1)^2) * (q/(q^2-1) + 2q/((q-2)(q^2-1)) - 1/((q-2)(q^2-1))) = q/(q-1)^2`. -/
theorem unboundedness_Q_euler_factor (q : ℂ)
    (hq1 : q - 1 ≠ 0) (hqm1 : q + 1 ≠ 0) (hq2 : q - 2 ≠ 0) :
    (q * (q - 2) / (q - 1) ^ 2) *
      (q / (q ^ 2 - 1) + 2 * q / ((q - 2) * (q ^ 2 - 1)) - 1 / ((q - 2) * (q ^ 2 - 1))) =
      q / (q - 1) ^ 2 := by
  have hqsq : q ^ 2 - 1 ≠ 0 := by
    have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hq1 hqm1
  have hinner : q / (q ^ 2 - 1) + 2 * q / ((q - 2) * (q ^ 2 - 1)) - 1 / ((q - 2) * (q ^ 2 - 1)) =
      1 / (q - 2) := by
    apply mul_right_cancel₀ (mul_ne_zero hq2 hqsq)
    field_simp [hq2, hqsq]
    ring
  rw [hinner]
  field_simp [hq1, hq2]
  ring

/-- Exact local totient-ratio identity summing `Q' | Q`:
    `1 + ((q - 1) / q) * (q / (q - 1)^2) = q / (q - 1)`. -/
theorem fejer_local_totient_factor (q : ℂ) (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) :
    1 + ((q - 1) / q) * (q / (q - 1) ^ 2) = q / (q - 1) := by
  field_simp [hq0, hq1]
  ring

/-! ## Section 2: Band-Limited Dilated Fejér Probability Measure -/

/-- Band-limited dilated Fejér probability measure on `ZMod p`:
    `ν_p(m) = (1 / (p * A)) * ‖∑_{b=0}^{A-1} eZMod p (b * (Qinv * m - m0))‖^2`. -/
noncomputable def fejerDilatedMeasure (p A : ℕ) [NeZero p] (Qinv m0 m : ZMod p) : ℝ :=
  (‖∑ b ∈ Finset.range A, eZMod p ((b : ZMod p) * (Qinv * m - m0))‖ ^ 2) / ((p : ℝ) * (A : ℝ))

theorem fejer_dilated_measure_nonneg {p A : ℕ} [NeZero p] (Qinv m0 m : ZMod p) :
    0 ≤ fejerDilatedMeasure p A Qinv m0 m := by
  unfold fejerDilatedMeasure
  positivity

theorem fejer_dilated_measure_sum_eq_one {p A : ℕ} [NeZero p] (hp : p.Prime)
    (hA1 : 1 ≤ A) (hAp : A ≤ p) (Qinv m0 : ZMod p) (hQ : Qinv ≠ 0) :
    ∑ m : ZMod p, fejerDilatedMeasure p A Qinv m0 m = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hAR : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hAC : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Bijection `m ↦ Qinv * m - m0` on `ZMod p`
  let eAff : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀ Qinv hQ).trans (Equiv.subRight m0)
  have hbij : ∑ m : ZMod p, fejerDilatedMeasure p A Qinv m0 m =
      (∑ t : ZMod p, ‖∑ b ∈ Finset.range A, eZMod p ((b : ZMod p) * t)‖ ^ 2) /
        ((p : ℝ) * (A : ℝ)) := by
    unfold fejerDilatedMeasure
    rw [← Finset.sum_div]
    congr 1
    exact Fintype.sum_equiv eAff _ _ (fun _ => rfl)
  rw [hbij]
  -- Evaluate the sum of squared norms in ℂ via `‖z‖^2 = z * conj z`
  have hsum_norm :
      ((∑ t : ZMod p, ‖∑ b ∈ Finset.range A, eZMod p ((b : ZMod p) * t)‖ ^ 2 : ℝ) : ℂ) =
        (p : ℂ) * (A : ℂ) := by
    push_cast
    have hsq : ∀ t : ZMod p,
        ((‖∑ b ∈ Finset.range A, eZMod p ((b : ZMod p) * t)‖ : ℂ) ^ 2) =
          ∑ b₁ ∈ Finset.range A, ∑ b₂ ∈ Finset.range A,
            eZMod p (((b₁ : ZMod p) - (b₂ : ZMod p)) * t) := by
      intro t
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      have hconj : (starRingEnd ℂ) (eZMod p ((b₂ : ZMod p) * t)) =
          eZMod p (-((b₂ : ZMod p) * t)) := by
        have h1 : (starRingEnd ℂ) (eZMod p ((b₂ : ZMod p) * t)) =
            (eZMod p ((b₂ : ZMod p) * t))⁻¹ := by
          unfold eZMod
          rw [← Complex.exp_conj, ← Complex.exp_neg]
          congr 1
          simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
          ring
        rw [h1, ← eZMod_neg]
      rw [hconj, ← eZMod_add]
      congr 1; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner : ∀ b₁ ∈ Finset.range A,
        ∑ t : ZMod p, ∑ b₂ ∈ Finset.range A, eZMod p (((b₁ : ZMod p) - (b₂ : ZMod p)) * t) =
          (p : ℂ) := by
      intro b₁ hb₁
      rw [Finset.sum_comm]
      have hterm : ∀ b₂ ∈ Finset.range A,
          ∑ t : ZMod p, eZMod p (((b₁ : ZMod p) - (b₂ : ZMod p)) * t) =
            if b₁ = b₂ then (p : ℂ) else 0 := by
        intro b₂ hb₂
        rw [sum_eZMod_mul]
        have hlt1 : b₁ < p := lt_of_lt_of_le (Finset.mem_range.mp hb₁) hAp
        have hlt2 : b₂ < p := lt_of_lt_of_le (Finset.mem_range.mp hb₂) hAp
        have hiff : ((b₁ : ZMod p) - (b₂ : ZMod p) = 0) ↔ (b₁ = b₂) := by
          rw [sub_eq_zero]
          constructor
          · intro heq
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
            exact hv
          · intro heq; rw [heq]
        simp [hiff]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hb₁]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hsum_real :
      ∑ t : ZMod p, ‖∑ b ∈ Finset.range A, eZMod p ((b : ZMod p) * t)‖ ^ 2 =
        (p : ℝ) * (A : ℝ) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_mul] using hsum_norm
  rw [hsum_real, div_self (mul_ne_zero hpR hAR)]

/-! ## Section 3: Exact 2D Kloosterman Reciprocity Identity (Theorem 2.11) -/

/-- **Exact 2D Shifted-Divisor Reciprocity Identity**:
    For all integers `d₁, d₂ ≥ 2` with `Nat.Coprime d₁ d₂`, any `h : ℕ` with `¬ d₁ ∣ h` and
    `¬ d₂ ∣ h`, and modular inverses `u d₁ ≡ 1 (mod d₂)`, `v d₂ ≡ 1 (mod d₁)`,
    `#{1 ≤ j < h : d₁ ∣ j ∧ d₂ ∣ (h - j)} = h/(d₁ d₂) - ((h u % d₂)/d₂ - 1/2) - ((h v % d₁)/d₁ - 1/2)`. -/
theorem shifted_divisor_reciprocity_identity
    (d₁ d₂ h u v : ℕ)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (hcop : Nat.Coprime d₁ d₂)
    (hnd₁ : ¬ d₁ ∣ h) (hnd₂ : ¬ d₂ ∣ h)
    (hu : (u * d₁) % d₂ = 1)
    (hv : (v * d₂) % d₁ = 1) :
    (((Finset.Ioo 0 h).filter (fun j => d₁ ∣ j ∧ d₂ ∣ (h - j))).card : ℝ) =
      (h : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))
      - ((((h * u) % d₂ : ℕ) : ℝ) / (d₂ : ℝ) - 1 / 2)
      - ((((h * v) % d₁ : ℕ) : ℝ) / (d₁ : ℝ) - 1 / 2) := by
  have hd₁_pos : 0 < d₁ := by omega
  have hd₂_pos : 0 < d₂ := by omega
  have hN_pos : 0 < d₁ * d₂ := Nat.mul_pos hd₁_pos hd₂_pos
  set N : ℕ := d₁ * d₂
  set r₂ : ℕ := (h * u) % d₂
  set r₁ : ℕ := (h * v) % d₁
  set c : ℕ := d₁ * r₂
  set c' : ℕ := d₂ * r₁
  -- Both remainders are strictly positive because `d₂ ∤ h` and `d₁ ∤ h`
  have hr₂_pos : 0 < r₂ := by
    by_contra h0
    have hr0 : (h * u) % d₂ = 0 := by omega
    have hdvd : d₂ ∣ h * u := Nat.dvd_of_mod_eq_zero hr0
    have hdvd_mul : d₂ ∣ h * (u * d₁) := by
      have : h * (u * d₁) = (h * u) * d₁ := by ring
      rw [this]; exact dvd_mul_of_dvd_left hdvd d₁
    have hmod1 : (h * (u * d₁)) % d₂ = h % d₂ := by
      rw [Nat.mul_mod, hu, mul_one, Nat.mod_mod]
    have hmod0 : (h * (u * d₁)) % d₂ = 0 := Nat.mod_eq_zero_of_dvd hdvd_mul
    exact hnd₂ (Nat.dvd_of_mod_eq_zero (hmod1.symm.trans hmod0))
  have hr₁_pos : 0 < r₁ := by
    by_contra h0
    have hr0 : (h * v) % d₁ = 0 := by omega
    have hdvd : d₁ ∣ h * v := Nat.dvd_of_mod_eq_zero hr0
    have hdvd_mul : d₁ ∣ h * (v * d₂) := by
      have : h * (v * d₂) = (h * v) * d₂ := by ring
      rw [this]; exact dvd_mul_of_dvd_left hdvd d₂
    have hmod1 : (h * (v * d₂)) % d₁ = h % d₁ := by
      rw [Nat.mul_mod, hv, mul_one, Nat.mod_mod]
    have hmod0 : (h * (v * d₂)) % d₁ = 0 := Nat.mod_eq_zero_of_dvd hdvd_mul
    exact hnd₁ (Nat.dvd_of_mod_eq_zero (hmod1.symm.trans hmod0))
  have hr₂_lt : r₂ < d₂ := Nat.mod_lt _ hd₂_pos
  have hr₁_lt : r₁ < d₁ := Nat.mod_lt _ hd₁_pos
  have hc_pos : 0 < c := Nat.mul_pos hd₁_pos hr₂_pos
  have hc_lt : c < N := Nat.mul_lt_mul_of_pos_left hr₂_lt hd₁_pos
  have hc'_pos : 0 < c' := Nat.mul_pos hd₂_pos hr₁_pos
  have hc'_lt : c' < N := by
    change d₂ * r₁ < d₁ * d₂
    rw [mul_comm d₁ d₂]
    exact Nat.mul_lt_mul_of_pos_left hr₁_lt hd₂_pos
  -- Key congruences for `c` and `c'`
  have hc_mod2 : c % d₂ = h % d₂ := by
    change (d₁ * ((h * u) % d₂)) % d₂ = h % d₂
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrew : d₁ * (h * u) = h * (u * d₁) := by ring
    rw [hrew, Nat.mul_mod, hu, mul_one, Nat.mod_mod]
  have hc'_mod1 : c' % d₁ = h % d₁ := by
    change (d₂ * ((h * v) % d₁)) % d₁ = h % d₁
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hrew : d₂ * (h * v) = h * (v * d₂) := by ring
    rw [hrew, Nat.mul_mod, hv, mul_one, Nat.mod_mod]
  -- Exact CRT characterization: for `j < h`, `d₁ ∣ j ∧ d₂ ∣ (h - j) ↔ j % N = c`
  have hchar : ∀ j : ℕ, j < h → ((d₁ ∣ j ∧ d₂ ∣ (h - j)) ↔ j % N = c) := by
    intro j hj
    constructor
    · rintro ⟨hd1j, hd2hj⟩
      have hj_mod1 : j % d₁ = c % d₁ := by
        rw [Nat.mod_eq_zero_of_dvd hd1j, Nat.mod_eq_zero_of_dvd (dvd_mul_right d₁ r₂)]
      have hj_mod2 : j % d₂ = c % d₂ := by
        rw [hc_mod2]
        obtain ⟨t, ht⟩ := hd2hj
        have hsum : h = j + d₂ * t := by omega
        rw [hsum, Nat.add_mul_mod_self_left]
      have hsub1 : (d₁ : ℤ) ∣ (j : ℤ) - (c : ℤ) := by
        have h1 : (j : ℤ) % (d₁ : ℤ) = (c : ℤ) % (d₁ : ℤ) := by exact_mod_cast hj_mod1
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
      have hsub2 : (d₂ : ℤ) ∣ (j : ℤ) - (c : ℤ) := by
        have h2 : (j : ℤ) % (d₂ : ℤ) = (c : ℤ) % (d₂ : ℤ) := by exact_mod_cast hj_mod2
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self, Int.zero_emod])
      have hcopZ : IsCoprime (d₁ : ℤ) (d₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hsubN : (N : ℤ) ∣ (j : ℤ) - (c : ℤ) := by
        change ((d₁ * d₂ : ℕ) : ℤ) ∣ (j : ℤ) - (c : ℤ)
        rw [Nat.cast_mul]
        exact hcopZ.mul_dvd hsub1 hsub2
      have hmodN : (j : ℤ) % (N : ℤ) = (c : ℤ) % (N : ℤ) := by
        obtain ⟨k, hk⟩ := hsubN
        have heq : (j : ℤ) = (c : ℤ) + (N : ℤ) * k := by linarith
        rw [heq, Int.add_mul_emod_self_left]
      have hmodNat : j % N = c % N := by exact_mod_cast hmodN
      rw [Nat.mod_eq_of_lt hc_lt] at hmodNat
      exact hmodNat
    · intro hmod
      have hdef : j = N * (j / N) + c := by
        have hdiv := Nat.div_add_mod j N
        omega
      constructor
      · rw [hdef]
        refine dvd_add ?_ (dvd_mul_right d₁ r₂)
        change d₁ ∣ (d₁ * d₂) * (j / N)
        exact dvd_mul_of_dvd_left (dvd_mul_right d₁ d₂) _
      · have hjmod2 : j % d₂ = h % d₂ := by
          rw [hdef, ← hc_mod2]
          have hrew : N * (j / N) + c = c + d₂ * (d₁ * (j / N)) := by
            change (d₁ * d₂) * (j / N) + c = c + d₂ * (d₁ * (j / N)); ring
          rw [hrew, Nat.add_mul_mod_self_left]
        have hZ : (d₂ : ℤ) ∣ (h : ℤ) - (j : ℤ) := by
          have h2 : (j : ℤ) % (d₂ : ℤ) = (h : ℤ) % (d₂ : ℤ) := by exact_mod_cast hjmod2
          exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self, Int.zero_emod])
        have hsub : ((h - j : ℕ) : ℤ) = (h : ℤ) - (j : ℤ) := Int.ofNat_sub (le_of_lt hj)
        rw [← hsub] at hZ
        exact Int.ofNat_dvd.mp hZ
  -- `N ∣ (h + N - c - c')` in `ℤ`, giving an exact quotient `Q_int : ℤ` with `h + N = c + c' + N * Q_int`
  have hdivN : (N : ℤ) ∣ (h : ℤ) - (c : ℤ) - (c' : ℤ) := by
    have hd1 : (d₁ : ℤ) ∣ (h : ℤ) - (c : ℤ) - (c' : ℤ) := by
      have h1 : (c' : ℤ) % (d₁ : ℤ) = (h : ℤ) % (d₁ : ℤ) := by exact_mod_cast hc'_mod1
      have hc1 : (d₁ : ℤ) ∣ (c : ℤ) := by exact_mod_cast dvd_mul_right d₁ r₂
      have hhc' : (d₁ : ℤ) ∣ (h : ℤ) - (c' : ℤ) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
      have hrew : (h : ℤ) - (c : ℤ) - (c' : ℤ) = ((h : ℤ) - (c' : ℤ)) - (c : ℤ) := by ring
      rw [hrew]; exact dvd_sub hhc' hc1
    have hd2 : (d₂ : ℤ) ∣ (h : ℤ) - (c : ℤ) - (c' : ℤ) := by
      have h2 : (c : ℤ) % (d₂ : ℤ) = (h : ℤ) % (d₂ : ℤ) := by exact_mod_cast hc_mod2
      have hc'2 : (d₂ : ℤ) ∣ (c' : ℤ) := by exact_mod_cast dvd_mul_right d₂ r₁
      have hhc : (d₂ : ℤ) ∣ (h : ℤ) - (c : ℤ) :=
        Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h2, sub_self, Int.zero_emod])
      exact dvd_sub hhc hc'2
    have hcopZ : IsCoprime (d₁ : ℤ) (d₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    change ((d₁ * d₂ : ℕ) : ℤ) ∣ _
    rw [Nat.cast_mul]
    exact hcopZ.mul_dvd hd1 hd2
  obtain ⟨q, hq⟩ := hdivN
  -- Since `c + c' < 2 N` and `h ≥ 0`, we have `q + 1 ≥ 0`, so set `M : ℕ := (q + 1).toNat`
  have hq1_nonneg : 0 ≤ q + 1 := by
    have hlt2 : (c : ℤ) + (c' : ℤ) < 2 * (N : ℤ) := by omega
    have hgt : -(2 * (N : ℤ)) < (N : ℤ) * q := by linarith
    have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
    nlinarith
  set M : ℕ := (q + 1).toNat
  have hM_cast : (M : ℤ) = q + 1 := Int.toNat_of_nonneg hq1_nonneg
  have hh_eq : (h : ℤ) + (N : ℤ) = (c : ℤ) + (c' : ℤ) + (N : ℤ) * (M : ℤ) := by
    rw [hM_cast]; linarith
  -- Bijection between `Finset.range M` and `(Finset.Ioo 0 h).filter (fun j => d₁ ∣ j ∧ d₂ ∣ (h - j))`
  -- given by `k ↦ c + N * k`
  have hcard :
      ((Finset.Ioo 0 h).filter (fun j => d₁ ∣ j ∧ d₂ ∣ (h - j))).card = M := by
    rw [← Finset.card_range M]
    symm
    refine Finset.card_bij (fun k _ => c + N * k) ?_ ?_ ?_
    · intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      have hj_pos : 0 < c + N * k := by omega
      have hj_lt : c + N * k < h := by
        have hkle : (k : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast hkM
        have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
        have h1 : (N : ℤ) * ((k : ℤ) + 1) ≤ (N : ℤ) * (M : ℤ) :=
          mul_le_mul_of_nonneg_left hkle (le_of_lt hNposZ)
        have hltZ : (c : ℤ) + (N : ℤ) * (k : ℤ) < (h : ℤ) := by linarith
        exact_mod_cast hltZ
      rw [Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨hj_pos, hj_lt⟩, (hchar _ hj_lt).mpr ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc_lt]
    · intro k₁ _ k₂ _ heq
      dsimp only at heq
      have hmul : N * k₁ = N * k₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hN_pos hmul
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ioo] at hj
      have hmod := (hchar j hj.1.2).mp hj.2
      refine ⟨j / N, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hjeq : j = N * (j / N) + c := by
          have hdiv := Nat.div_add_mod j N; omega
        have hltZ : (N : ℤ) * ((j / N : ℕ) : ℤ) + (c : ℤ) < (h : ℤ) := by
          exact_mod_cast (hjeq ▸ hj.1.2)
        have hltN : (N : ℤ) * ((j / N : ℕ) : ℤ) < (N : ℤ) * (M : ℤ) := by linarith
        have hNposZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
        have hltM : ((j / N : ℕ) : ℤ) < (M : ℤ) := lt_of_mul_lt_mul_left hltN (le_of_lt hNposZ)
        exact_mod_cast hltM
      · dsimp only
        have hdiv := Nat.div_add_mod j N; omega
  rw [hcard]
  have hd₁R : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂R : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhR : (h : ℝ) + (d₁ : ℝ) * (d₂ : ℝ) =
      (d₁ : ℝ) * (r₂ : ℝ) + (d₂ : ℝ) * (r₁ : ℝ) + (d₁ : ℝ) * (d₂ : ℝ) * (M : ℝ) := by
    have hhZ : (h : ℤ) + ((d₁ : ℤ) * (d₂ : ℤ)) =
        (d₁ : ℤ) * (r₂ : ℤ) + (d₂ : ℤ) * (r₁ : ℤ) + ((d₁ : ℤ) * (d₂ : ℤ)) * (M : ℤ) := by
      simpa [N, c, c', Nat.cast_mul] using hh_eq
    exact_mod_cast hhZ
  have hM_eq : (M : ℝ) =
      ((h : ℝ) + (d₁ : ℝ) * (d₂ : ℝ) - (d₁ : ℝ) * (r₂ : ℝ) - (d₂ : ℝ) * (r₁ : ℝ)) /
        ((d₁ : ℝ) * (d₂ : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hd₁R hd₂R)]
    linarith
  rw [hM_eq]
  field_simp [hd₁R, hd₂R]
  ring

end SingularSeries
