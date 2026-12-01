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

/-! ## Section 4: Short-Interval & Sieve Transfer Identities (Theorems 2.12–2.13) -/

/-- Centered periodic sawtooth `ψ̃₁(a / d) = {a / d} - 1/2` for `d ∤ a` and `0` for `d ∣ a`. -/
noncomputable def psiTilde (a : ℤ) (d : ℕ) : ℝ :=
  if a % (d : ℤ) = 0 then 0 else ((a % (d : ℤ) : ℤ) : ℝ) / (d : ℝ) - 1 / 2

/-- Raabe's exact distribution identity for the centered sawtooth `ψ̃₁` (used in Theorem 2.12
to eliminate non-zero frequencies across the entire Region II Corner and Small-`d₂` boxes without
Vaaler approximation): for all `q ≥ 1`, `d ≥ 1`, and `a ∈ ℤ`,
`∑_{u=0}^{q-1} ψ̃₁((a + u d)/(q d)) = ψ̃₁(a / d)`. -/
theorem raabe_psi_tilde_sum (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (a : ℤ) :
    ∑ u ∈ Finset.range q, psiTilde (a + (u : ℤ) * (d : ℤ)) (q * d) = psiTilde a d := by
  have hd_posZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hq_posZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  have hqd_posZ : (0 : ℤ) < ((q * d : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact mul_pos hq_posZ hd_posZ
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set r : ℤ := a % (d : ℤ)
  set k : ℤ := a / (d : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hd_posZ)
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos a hd_posZ
  have ha_eq : a = (d : ℤ) * k + r := (Int.ediv_add_emod a (d : ℤ)).symm
  -- Reindex `u ↦ ((k + u) % q).toNat` (bijection on `Finset.range q`)
  have hsum_reindex :
      ∑ u ∈ Finset.range q, psiTilde (a + (u : ℤ) * (d : ℤ)) (q * d) =
      ∑ v ∈ Finset.range q, psiTilde ((v : ℤ) * (d : ℤ) + r) (q * d) := by
    refine Finset.sum_bij (fun u _ => ((k + (u : ℤ)) % (q : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro u _
      dsimp only
      rw [Finset.mem_range]
      have h0 : 0 ≤ (k + (u : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_posZ)
      have h1 : (k + (u : ℤ)) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_posZ
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rw [Finset.mem_range] at hu₁ hu₂
      have h0₁ : 0 ≤ (k + (u₁ : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_posZ)
      have h0₂ : 0 ≤ (k + (u₂ : ℤ)) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_posZ)
      have hmod : (k + (u₁ : ℤ)) % (q : ℤ) = (k + (u₂ : ℤ)) % (q : ℤ) := by omega
      have hsub : ((u₁ : ℤ) - (u₂ : ℤ)) % (q : ℤ) = 0 := by
        have hrew : (u₁ : ℤ) - (u₂ : ℤ) = (k + (u₁ : ℤ)) - (k + (u₂ : ℤ)) := by ring
        rw [hrew, Int.sub_emod, hmod, sub_self, Int.zero_emod]
      have hdvd : (q : ℤ) ∣ (u₁ : ℤ) - (u₂ : ℤ) := Int.dvd_iff_emod_eq_zero.mpr hsub
      obtain ⟨t, ht⟩ := hdvd
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      omega
    · intro v hv
      rw [Finset.mem_range] at hv
      set u0 : ℕ := (((v : ℤ) - k) % (q : ℤ)).toNat
      have h0 : 0 ≤ ((v : ℤ) - k) % (q : ℤ) := Int.emod_nonneg _ (ne_of_gt hq_posZ)
      have h1 : ((v : ℤ) - k) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_posZ
      refine ⟨u0, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      have hu0Z : (u0 : ℤ) = ((v : ℤ) - k) % (q : ℤ) := Int.toNat_of_nonneg h0
      have hmod : (k + (u0 : ℤ)) % (q : ℤ) = (v : ℤ) := by
        rw [hu0Z, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have hrew : k + ((v : ℤ) - k) = (v : ℤ) := by ring
        rw [hrew, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]
      exact Int.toNat_natCast v
    · intro u _
      set vZ : ℤ := (k + (u : ℤ)) % (q : ℤ)
      have hv0 : 0 ≤ vZ := Int.emod_nonneg _ (ne_of_gt hq_posZ)
      have hv_cast : ((vZ.toNat : ℕ) : ℤ) = vZ := Int.toNat_of_nonneg hv0
      rw [hv_cast]
      -- Show `(a + u * d) % (q * d) = (vZ * d + r) % (q * d)`
      have hmod_eq : (a + (u : ℤ) * (d : ℤ)) % ((q * d : ℕ) : ℤ) =
          (vZ * (d : ℤ) + r) % ((q * d : ℕ) : ℤ) := by
        have hku : k + (u : ℤ) = (q : ℤ) * ((k + (u : ℤ)) / (q : ℤ)) + vZ :=
          (Int.ediv_add_emod (k + (u : ℤ)) (q : ℤ)).symm
        have hstep : a + (u : ℤ) * (d : ℤ) =
            (vZ * (d : ℤ) + r) + ((q * d : ℕ) : ℤ) * ((k + (u : ℤ)) / (q : ℤ)) := by
          rw [Nat.cast_mul]; nlinarith [ha_eq, hku]
        rw [hstep, Int.add_mul_emod_self_left]
      simp only [psiTilde, hmod_eq]
  rw [hsum_reindex]
  -- Evaluate `((v * d + r) % (q * d)) = v * d + r` for every `v < q`
  have hmod_small : ∀ v ∈ Finset.range q,
      ((v : ℤ) * (d : ℤ) + r) % ((q * d : ℕ) : ℤ) = (v : ℤ) * (d : ℤ) + r := by
    intro v hv
    rw [Finset.mem_range] at hv
    apply Int.emod_eq_of_lt
    · nlinarith
    · rw [Nat.cast_mul]; nlinarith
  have hsum_nat : (∑ v ∈ Finset.range q, (v : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
    clear hq hq_posZ hqd_posZ hqR hsum_reindex hmod_small
    induction q with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  by_cases hr0 : r = 0
  · -- Case `d ∣ a` (`r = 0`): `psiTilde a d = 0`
    have hrhs : psiTilde a d = 0 := by simp [psiTilde, r, hr0]
    rw [hrhs]
    have hterm : ∀ v ∈ Finset.range q,
        psiTilde ((v : ℤ) * (d : ℤ) + r) (q * d) =
          if v = 0 then 0 else (v : ℝ) / (q : ℝ) - 1 / 2 := by
      intro v hv
      have hm := hmod_small v hv
      rw [psiTilde, hm, hr0, add_zero]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hne : (v : ℤ) * (d : ℤ) ≠ 0 := mul_ne_zero (by omega) (ne_of_gt hd_posZ)
        rw [if_neg hne, if_neg hv0]
        push_cast
        field_simp [hqR, hdR]
        ring
    rw [Finset.sum_congr rfl hterm]
    have hsplit :
        ∑ v ∈ Finset.range q, (if v = 0 then (0 : ℝ) else (v : ℝ) / (q : ℝ) - 1 / 2) =
        (∑ v ∈ Finset.range q, ((v : ℝ) / (q : ℝ) - 1 / 2)) - ((0 : ℝ) / (q : ℝ) - 1 / 2) := by
      have h0mem : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
      simp only [↓reduceIte]
      have hcongr :
          ∑ v ∈ (Finset.range q).erase 0, (if v = 0 then (0 : ℝ) else (v : ℝ) / (q : ℝ) - 1 / 2) =
          ∑ v ∈ (Finset.range q).erase 0, ((v : ℝ) / (q : ℝ) - 1 / 2) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        simp [Finset.ne_of_mem_erase hv]
      rw [hcongr]
      ring
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_nat, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hqR]
    ring
  · -- Case `d ∤ a` (`0 < r < d`): every term has `0 < v * d + r < q * d`
    have hrhs : psiTilde a d = (r : ℝ) / (d : ℝ) - 1 / 2 := by
      simp [psiTilde, r, hr0]
    rw [hrhs]
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hterm : ∀ v ∈ Finset.range q,
        psiTilde ((v : ℤ) * (d : ℤ) + r) (q * d) =
          ((v : ℝ) * (d : ℝ) + (r : ℝ)) / ((q : ℝ) * (d : ℝ)) - 1 / 2 := by
      intro v hv
      have hm := hmod_small v hv
      have hvd : (0 : ℤ) ≤ (v : ℤ) * (d : ℤ) := mul_nonneg (Nat.cast_nonneg v) (le_of_lt hd_posZ)
      have hpos : (v : ℤ) * (d : ℤ) + r ≠ 0 := by omega
      rw [psiTilde, hm, if_neg hpos]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum_nat, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hqR, hdR]
    ring

/-- Exact `d₁ ∣ m` collapse identity (Theorem 2.12): when `m = d₁ m'` and `u d₁ ≡ 1 (mod d₂)`,
`ψ̃₁(m u / d₂) = ψ̃₁(m' / d₂)` identically, eliminating any `d₁ ∣ m` extension error in `T̂₁(m)`. -/
theorem div_reciprocity_dvd_collapse (d₁ d₂ m' u : ℕ) (hu : (u * d₁) % d₂ = 1) :
    psiTilde (((d₁ * m' * u : ℕ) : ℤ)) d₂ = psiTilde (m' : ℤ) d₂ := by
  have hmod : (((d₁ * m' * u : ℕ) : ℤ)) % (d₂ : ℤ) = (m' : ℤ) % (d₂ : ℤ) := by
    have hnat : (d₁ * m' * u) % d₂ = m' % d₂ := by
      calc
        (d₁ * m' * u) % d₂ = ((u * d₁) * m') % d₂ := by ring_nf
        _ = (((u * d₁) % d₂) * (m' % d₂)) % d₂ := Nat.mul_mod _ _ _
        _ = (1 * (m' % d₂)) % d₂ := by rw [hu]
        _ = m' % d₂ := by rw [one_mul, Nat.mod_mod]
    exact_mod_cast hnat
  simp only [psiTilde, hmod]

/-- Exact local Euler-product collapse at `p ≥ 5` for the 1D boundary sums `L₁(m)` and `L̃₂(m)`
in Theorem 2.12, proving that both boundary residues equal `1` identically (yielding `-log m`). -/
theorem boundary_euler_collapse_p (p : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (p * (p - 2) / (p - 1) ^ 2) * (1 + 1 / (p - 2)) * (1 - 1 / p) = 1 ∧
    (p * (p - 3) / ((p - 1) * (p - 2))) * (1 + 1 / (p - 3)) * (1 - 1 / p) = 1 := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
  have h3 : p - 3 ≠ 0 := sub_ne_zero.mpr hp3
  constructor <;> (field_simp [hp0, h1, h2, h3]; ring)

/-- Exact quadratic-decay local ratio in `C_{m,5}` (Theorem 2.12):
`(p - 2)² / ((p - 1)(p - 3)) = 1 + 1 / ((p - 1)(p - 3))`. -/
theorem cm5_quadratic_ratio (p : ℝ) (hp1 : p ≠ 1) (hp3 : p ≠ 3) :
    (p - 2) ^ 2 / ((p - 1) * (p - 3)) = 1 + 1 / ((p - 1) * (p - 3)) := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h3 : p - 3 ≠ 0 := sub_ne_zero.mpr hp3
  field_simp [h1, h3]
  ring

/-- Finite alternating binomial telescoping identity: for all `k, M ∈ ℕ`,
`∑_{j=0}^{M} (-1)^j C(k + 1, j) = (-1)^M C(k, M)`. -/
private lemma alternating_choose_sum_succ (k M : ℕ) :
    (∑ j ∈ Finset.range (M + 1), (-1 : ℤ) ^ j * (Nat.choose (k + 1) j : ℤ)) =
      (-1 : ℤ) ^ M * (Nat.choose k M : ℤ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- Exact finite Bonferroni upper and lower sieve inequalities (Brun's pure sieve core for
Theorem 2.13(1)): for every `n, R ∈ ℕ`,
`∑_{j < 2R} (-1)^j C(n, j) ≤ 1_{n = 0} ≤ ∑_{j ≤ 2R} (-1)^j C(n, j)`. -/
theorem bonferroni_even_odd_bounds (n R : ℕ) :
    (∑ j ∈ Finset.range (2 * R), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) ≤
      (if n = 0 then (1 : ℤ) else 0) ∧
    (if n = 0 then (1 : ℤ) else 0) ≤
      (∑ j ∈ Finset.range (2 * R + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ)) := by
  cases n with
  | zero =>
    simp only [↓reduceIte]
    have hsum_zero : ∀ M : ℕ, 1 ≤ M →
        (∑ j ∈ Finset.range M, (-1 : ℤ) ^ j * (Nat.choose 0 j : ℤ)) = 1 := by
      intro M hM
      have h0mem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hrest :
          ∑ j ∈ (Finset.range M).erase 0, (-1 : ℤ) ^ j * (Nat.choose 0 j : ℤ) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        simp [Nat.choose_zero_succ, Nat.exists_eq_succ_of_ne_zero hj0]
        cases j with
        | zero => contradiction
        | succ m => simp
      rw [hrest]; simp
    constructor
    · cases R with
      | zero => simp
      | succ r => rw [hsum_zero (2 * (r + 1)) (by omega)]
    · rw [hsum_zero (2 * R + 1) (by omega)]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    constructor
    · cases R with
      | zero => simp
      | succ r =>
        have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [h2r, alternating_choose_sum_succ]
        have hodd : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hodd]
        have hnonneg : (0 : ℤ) ≤ (Nat.choose k (2 * r + 1) : ℤ) := Nat.cast_nonneg _
        linarith
    · rw [alternating_choose_sum_succ]
      have heven : (-1 : ℤ) ^ (2 * R) = 1 := by rw [pow_mul]; norm_num
      rw [heven, one_mul]
      exact Nat.cast_nonneg _

/-!
## 5. Quadratic Primorial Lower Bound (`v1.6.0`: CRT Frequency Counting, Mixed-Block Annihilation,
Exact Diagonal Error Product, and External-Prime Transfer Operator)
-/

/-- Exact finite subset-product factorization for the CRT frequency-counting lemma
(Theorem 2.10(2c)): for any finite set of primes `F` and coordinate-dependent bandwidths `A : ℕ → ℝ`,
`∑_{S ⊆ F} (∏_{p ∈ S} (p - 1)) * (∏_{p ∈ F \ S} (2 A(p))) = ∏_{p ∈ F} ((p - 1) + 2 A(p))`. -/
theorem freq_counting_product_identity (F : Finset ℕ) (A : ℕ → ℝ) :
    (∑ S ∈ F.powerset, (∏ p ∈ S, ((p : ℝ) - 1)) * (∏ p ∈ F \ S, (2 * A p))) =
      ∏ p ∈ F, (((p : ℝ) - 1) + 2 * A p) := by
  rw [Finset.prod_add]

/-- Exact local prime bound for the CRT frequency-counting lemma (Theorem 2.10(2c)):
for every real `p ≥ 7` and `2 A ≤ p`,
`p * (p - 1 + 2 A) / ((p - 1)² * (p - 2)) ≤ 4 / p`. -/
theorem freq_counting_local_bound (p A : ℝ) (hp : 7 ≤ p) (hA : 2 * A ≤ p) :
    p * (p - 1 + 2 * A) / ((p - 1) ^ 2 * (p - 2)) ≤ 4 / p := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p - 2 := by linarith
  have hden : 0 < (p - 1) ^ 2 * (p - 2) := mul_pos (pow_pos h1 2) h2
  rw [div_le_div_iff₀ hden hp0]
  have hstep1 : p * (p - 1 + 2 * A) * p ≤ p * (2 * p - 1) * p := by nlinarith
  have hstep2 : p * (2 * p - 1) * p ≤ 4 * ((p - 1) ^ 2 * (p - 2)) := by
    have hpoly : 0 ≤ 2 * (p - 7) ^ 3 + 27 * (p - 7) ^ 2 + 104 * (p - 7) + 83 := by
      have hp7 : 0 ≤ p - 7 := by linarith
      nlinarith [sq_nonneg (p - 7)]
    linarith
  exact le_trans hstep1 hstep2

/-- Exact mixed-conductor annihilation in the small-`nr` regime (Theorem 2.10(2c)):
if `s > 1` is coprime to `Q * b` and `Q * b = ± (n * r * s * N_t)`, then no integer solution exists. -/
theorem mixed_conductor_coprime_zero (s Q b n r Nt : ℤ)
    (hs : 1 < s) (hcop : IsCoprime (Q * b) s)
    (heq : Q * b = n * r * s * Nt ∨ Q * b = -(n * r * s * Nt)) : False := by
  have hdvd : s ∣ Q * b := by
    rcases heq with h | h
    · exact ⟨n * r * Nt, by linarith⟩
    · exact ⟨-(n * r * Nt), by linarith⟩
  have hunit : IsUnit s := by
    rcases hcop with ⟨u, v, huv⟩
    rcases hdvd with ⟨k, hk⟩
    rw [hk] at huv
    exact isUnit_of_mul_eq_one s (u * k + v) (by linarith)
  have habs : s = 1 ∨ s = -1 := Int.isUnit_iff.mp hunit
  omega

/-- Exact local Euler factor of the Möbius–Riemann error product in the single-prime Fejér diagonal
sum `G_Q(v)` (Theorem 2.10(2c)): `1 + (q / (q - 1)²) * (2 / q) = 1 + 2 / (q - 1)²`. -/
theorem diagonal_tau_euler_factor (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    1 + (q / (q - 1) ^ 2) * (2 / q) = 1 + 2 / (q - 1) ^ 2 := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  field_simp [hq0, h1]
  ring

/-- Exact algebraic factorization powering the 2-term external-prime transfer operator `T_q`
on all residues modulo `M_odd` (Proposition 2.8(3)):
`(1 - χ / q)⁻¹ * (1 - (1 - χ)² / (q - 1)²) = (1 - 1 / (q - 1)²) * (1 + χ / (q - 2))`. -/
theorem external_prime_transfer_factor (q χ : ℂ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ≠ 2) (hqχ : q - χ ≠ 0) :
    (1 - χ / q)⁻¹ * (1 - (1 - χ) ^ 2 / (q - 1) ^ 2) =
      (1 - 1 / (q - 1) ^ 2) * (1 + χ / (q - 2)) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq2
  have hqχ' : 1 - χ / q ≠ 0 := by
    intro h
    apply hqχ
    have hmul : q * (1 - χ / q) = 0 := by rw [h, mul_zero]
    field_simp [hq0] at hmul
    exact hmul
  field_simp [hq0, h1, h2, hqχ']
  ring

/-- Exact closed-form multi-block Riemann sum giving the sharp leading constant `e^γ / 2`
in Theorem 2.10(2c): for every `J ≥ 1`, `∑_{j=2}^{J} (j - 1) = J * (J - 1) / 2`. -/
theorem multiblock_riemann_sum_identity (J : ℕ) (hJ : 1 ≤ J) :
    (∑ j ∈ Finset.Icc 2 J, ((j : ℝ) - 1)) = (J : ℝ) * ((J : ℝ) - 1) / 2 := by
  induction J, hJ using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-!
## 6. Three-Wall Frontier Identities (`v1.7.0`: 2D Lattice Packing & `10/9` Corner,
Single-Prime Diagonal Ceiling & Composite-Conductor Euler Factors, and Wall-C Plane/Wheel Laws)
-/

/-- Exact 2D congruence-lattice determinant divisibility (Lemma 9.1 / Theorem 2.11(2)):
if `(u₁, v₁)` and `(u₂, v₂)` lie in `Γ_λ = {(u, v) ∈ ℤ² : λ u ≡ v (mod M)}`, then
`M ∣ (u₁ v₂ - v₁ u₂)`. -/
theorem lattice_det_multiple_of_modulus (M lam u₁ v₁ u₂ v₂ : ℤ)
    (h1 : M ∣ lam * u₁ - v₁) (h2 : M ∣ lam * u₂ - v₂) :
    M ∣ u₁ * v₂ - v₁ * u₂ := by
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  refine ⟨u₂ * k₁ - u₁ * k₂, ?_⟩
  linear_combination u₂ * hk₁ - u₁ * hk₂

/-- Exact Case-2 slope injectivity in the self-contained Bourgain--Garaev prime reciprocal bound
(Lemma 9.1 / Theorem 2.11(2)): if `(u₁, v₁) ∈ Γ_{λ₁}` and `(u₂, v₂) ∈ Γ_{λ₂}` satisfy
`gcd(u₁, M) = gcd(u₂, M) = 1` and share the same rational slope `v₁ u₂ = v₂ u₁`, then
`λ₁ ≡ λ₂ (mod M)`. -/
theorem lattice_slope_injective (M lam₁ lam₂ u₁ v₁ u₂ v₂ : ℤ)
    (h1 : M ∣ lam₁ * u₁ - v₁) (h2 : M ∣ lam₂ * u₂ - v₂)
    (hcop1 : IsCoprime u₁ M) (hcop2 : IsCoprime u₂ M)
    (hslope : v₁ * u₂ = v₂ * u₁) :
    M ∣ lam₁ - lam₂ := by
  have hprod : M ∣ (lam₁ - lam₂) * (u₁ * u₂) := by
    rcases h1 with ⟨k₁, hk₁⟩
    rcases h2 with ⟨k₂, hk₂⟩
    refine ⟨u₂ * k₁ - u₁ * k₂, ?_⟩
    linear_combination u₂ * hk₁ - u₁ * hk₂ + hslope
  have hcop : IsCoprime (u₁ * u₂) M := hcop1.mul_left hcop2
  exact hcop.symm.dvd_of_dvd_mul_right hprod

/-- Exact prime-reciprocal multiplicity uniqueness (Lemma 9.1 / Theorem 2.11(2)):
if a prime `p` divides `α - β` in `ℤ` and `|α - β| < p`, then `α = β`. -/
theorem prime_reciprocal_coeff_unique (p : ℕ) (α β : ℤ)
    (hdvd : (p : ℤ) ∣ α - β) (hsmall : |α - β| < (p : ℤ)) :
    α = β := by
  rcases hdvd with ⟨k, hk⟩
  have hpk : |(p : ℤ) * k| < (p : ℤ) := by rwa [← hk]
  rw [abs_mul] at hpk
  have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
  rw [abs_of_nonneg hp_nonneg] at hpk
  have hk0 : k = 0 := by
    by_contra hk_ne
    have habs_ge : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have hmul : (p : ℤ) * 1 ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left habs_ge hp_nonneg
    linarith
  rw [hk0, mul_zero] at hk
  linarith

/-- Exact rational exponent bookkeeping for Theorem 2.11(2):
the `10/9` pointwise exponent strictly beats the `4/3` Korobov--Vinogradov wall,
and the `M₀ = d₁' m` trick in `T₂` sharpens the `log log h` exponent to `44/9`. -/
theorem corner_exponent_10_over_9_arith :
    (2 / 3 : ℚ) * (5 / 3) = 10 / 9 ∧
    (5 / 9 : ℚ) + 7 / 3 + 1 + 1 = 44 / 9 ∧
    (10 / 9 : ℚ) < 4 / 3 := by
  norm_num

/-- Exact local divisor-sum identities powering the single-prime additive diagonal ceiling
`sup_t |S_Q(t)| = π Q / (2 φ(Q))` (Theorem 2.10(4a)):
`(p - 1)² = 1 + p(p - 2)` and `1 + (p - 2) = p - 1`. -/
theorem single_prime_diag_divisor_identity (p : ℝ) :
    (p - 1) ^ 2 = 1 + p * (p - 2) ∧ 1 + (p - 2) = p - 1 := by
  constructor <;> ring

/-- Exact local Euler-factor identities for the composite-conductor first sine asymptotic
`h_d(t) = (2/(π t)) d/φ(d)² + O_ε((1+t) d^{-13/12+ε})` and its total `log p_k` sum
(Theorem 2.10(4b)). -/
theorem composite_conductor_euler_identities (p : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2) :
    (p / ((p - 1) ^ 2 * (p - 2))) * (p - 2) = p / (p - 1) ^ 2 ∧
    (1 - 1 / p) * (1 + p / (p - 1) ^ 2) = 1 + 1 / (p * (p - 1)) ∧
    1 - (1 - 1 / p) ^ 2 / (p - 1) ^ 2 = 1 - 1 / p ^ 2 := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hp0, h1, h2]; ring)

/-- Exact local pair-singular-series factorization and Dirichlet convolution identity
used in the additive large-sieve proof of the Wall-C resonance plane bound `|P(s)| ≪ 1/s`
(Theorem 7.4(1)): `S_p(n) = (1 - (p-1)^{-2})(1 + 1_{p ∣ n}/(p-2))` and
`(1 + 1/((p-2)x))(1 - 1/(p x)) = 1 + 2/(p(p-2)x) - 1/(p(p-2)x²)`. -/
theorem singular_series_pair_and_conv_identities (p x : ℝ)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp2 : p ≠ 2) (hx0 : x ≠ 0) :
    1 + (p - 1) / (p - 1) ^ 2 = (1 - 1 / (p - 1) ^ 2) * (1 + 1 / (p - 2)) ∧
    1 - 1 / (p - 1) ^ 2 = (1 - 1 / (p - 1) ^ 2) * (1 + 0 / (p - 2)) ∧
    (1 + 1 / ((p - 2) * x)) * (1 - 1 / (p * x)) =
      1 + 2 / (p * (p - 2) * x) - 1 / (p * (p - 2) * x ^ 2) := by
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have h2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp2
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hp0, h1, h2]; ring
  · simp
  · field_simp [hp0, h1, h2, hx0]; ring

/-- Exact finite-wheel odd Abel-limit channel coefficients (Theorem 7.4(3)):
end channels give `8 * (-1/2) * ((R - 1) + (R - 2)) / 4 = -(2R - 3)` and subtracting both
end channels from the total odd simplex coefficient `-(6R - 8)` leaves `-2(R - 1)` for Channel 2. -/
theorem wheel_odd_abel_coeff_identity (R : ℝ) :
    8 * (-(1 : ℝ) / 2) * ((R - 1) + (R - 2)) / 4 = -(2 * R - 3) ∧
    -(6 * R - 8) - 2 * (-(2 * R - 3)) = -2 * (R - 1) := by
  constructor <;> ring

end SingularSeries
