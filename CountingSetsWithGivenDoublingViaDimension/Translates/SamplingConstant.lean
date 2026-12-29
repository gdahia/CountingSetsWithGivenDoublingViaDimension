/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Tower
public import LargeSumsetsFromMediumSizedSubsets.AddCommGroup
import all LargeSumsetsFromMediumSizedSubsets.AddCommGroup
import all LargeSumsetsFromMediumSizedSubsets.ArithmeticRemoval
import all LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets.PopularSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# A tower bound for the sampling constant

The constant `c(σ, ε)` of Theorem 2 of Bollobás, Leader and Tiba, *Large sumsets from medium-sized
subsets*, comes from the triangle removal lemma, and so from the regularity lemma. Here it is
bounded by a tower of twos for the values of `σ` and `ε` used for sets of small rank.

## Main definitions

* `samplingHeight γ`: a third of the height of the tower, up to an additive constant.

## Main statements

* `c_le_tower`: the bound on the constant.
-/

public section

open Real SimpleGraph SzemerediRegularity LargeSumsetsFromMediumSizedSubsets
open LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets
open LargeSumsetsFromMediumSizedSubsets.ArithmeticRemoval

namespace CountingDoubling

/-- The number of the form `(2 ^ 22 / γ) ^ 600` that controls the heights of the towers. -/
@[expose] noncomputable def samplingHeight (γ : ℝ) : ℕ :=
  ⌈(2 ^ 22 / γ) ^ 600⌉₊

lemma pow_mul_pow_le_samplingHeight {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℕ}
    (ha : a ≤ 13200) (hb : b ≤ 600) : 2 ^ a * γ⁻¹ ^ b ≤ (samplingHeight γ : ℝ) := by
  have h1 : (1 : ℝ) ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ1
  grw [samplingHeight, ← Nat.le_ceil]
  rw [div_eq_mul_inv, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two ha) (pow_le_pow_right₀ h1 hb) (by positivity)
    (by positivity)

private lemma three_le_samplingHeight {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    3 ≤ samplingHeight γ := by
  have h := pow_mul_pow_le_samplingHeight hγ hγ1 (a := 2) (b := 0) (by norm_num) (by norm_num)
  rw [pow_zero, mul_one] at h
  exact_mod_cast (by linarith : (3 : ℝ) ≤ samplingHeight γ)

/-! ### The regularity and removal bounds -/

private lemma stepBound_le_tower {h n : ℕ} (hh : 3 ≤ h) (hn : n ≤ tower h) :
    stepBound n ≤ tower (h + 2) := by
  have h3 : stepBound n ≤ 2 ^ (3 * n) := by
    rw [stepBound, (by norm_num : (4 : ℕ) = 2 ^ 2), ← pow_mul,
      (by ring : 3 * n = n + 2 * n), pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  rw [tower_succ (h + 1)]
  grw [h3]
  exact Nat.pow_le_pow_right two_pos (by grind [sixteen_mul_tower_le hh])

private lemma bound_le_tower {ε : ℝ} {l N : ℕ} (hN : 3 ≤ N) (hl : initialBound ε l ≤ N)
    (hs : ⌊4 / ε ^ 5⌋₊ ≤ N) : SzemerediRegularity.bound ε l ≤ tower (3 * N + 2) := by
  have hiter (s : ℕ) : stepBound^[s] (initialBound ε l) ≤ tower (N + 2 * s) := by
    induction s with
    | zero => exact hl.trans (lt_tower N).le
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact stepBound_le_tower (by grind) ih
  unfold SzemerediRegularity.bound
  set x := stepBound^[⌊4 / ε ^ 5⌋₊] (initialBound ε l)
  have hx : x ≤ tower (3 * N) := (hiter _).trans (tower_mono (by grind))
  have h5 : x * 16 ^ x ≤ 2 ^ (5 * x) := by
    rw [(by norm_num : (16 : ℕ) = 2 ^ 4), ← pow_mul, (by ring : 5 * x = x + 4 * x), pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h16 := sixteen_mul_tower_le (by grind : 3 ≤ 3 * N)
  rw [tower_succ (3 * N + 1)]
  grw [h5]
  exact Nat.pow_le_pow_right two_pos (by grind)

private lemma mul_ceil_four_div_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ε * ⌈4 / ε⌉₊ ≤ 5 := by
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 / ε)
  have h4 : ε * (4 / ε) = 4 := by field_simp
  nlinarith

private lemma le_triangleRemovalBound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ε ^ 2 / (160 * SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊)) ^ 3 ≤
      triangleRemovalBound ε := by
  unfold triangleRemovalBound
  set B := SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊ with hBdef
  set n := ⌈4 / ε⌉₊ with hndef
  have hB : (1 : ℝ) ≤ B := mod_cast SzemerediRegularity.bound_pos (ε / 8) n
  have hn : (0 : ℝ) < n := mod_cast Nat.ceil_pos.2 (by positivity : 0 < 4 / ε)
  have hεn : ε * n ≤ 5 := mul_ceil_four_div_le hε hε1
  refine le_min ?_ ?_
  · have h : ε ^ 2 / (160 * B) ≤ (2 * n : ℝ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    grw [h]
    rw [inv_pow, mul_pow]
    gcongr
    norm_num
  · have h : ε ^ 2 / (160 * B) ≤ 1 / 2 * (ε / (16 * B)) := by
      rw [(by ring : 1 / 2 * (ε / (16 * B)) = ε / (32 * B)),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hε1.trans (by norm_num : (1 : ℝ) ≤ 5))
        (by positivity : (0 : ℝ) ≤ 32 * B * ε)]
    have h18 : (1 / 2 : ℝ) ^ 3 ≤ 1 - min 1 ε / 4 := by
      rw [min_eq_right hε1]
      linarith
    grw [h]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h18 (by positivity)

/-! ### The popularity threshold -/

/-- The error with which the triangle removal lemma is applied to define `alpha K ε`. -/
private noncomputable def removalError (K ε : ℝ) : ℝ :=
  rho K ε / D K / (36 * (1 + 16 * D K ^ 7) ^ 2)

private lemma removalError_pos {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : 0 < removalError K ε := by
  have hD : 0 < D K := by
    unfold D
    positivity
  unfold removalError rho
  positivity

private lemma removalError_le {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    removalError K ε ≤ rho K ε / 8 ∧ rho K ε ≤ 1 := by
  have hD : 100 ≤ D K := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hK)
  have hρ : 0 ≤ rho K ε := by
    unfold rho
    positivity
  refine ⟨?_, ?_⟩
  · have h7 : (1 : ℝ) ≤ 1 + 16 * D K ^ 7 := by
      linarith [pow_nonneg (by linarith : 0 ≤ D K) 7]
    unfold removalError
    rw [div_div]
    exact div_le_div_of_nonneg_left hρ (by norm_num) (by nlinarith [one_le_pow₀ (n := 2) h7])
  · unfold rho
    rw [div_le_one (by positivity)]
    nlinarith

private lemma removalError_le_one {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    removalError K ε ≤ 1 := by
  obtain ⟨h, h'⟩ := removalError_le hK hε hε1
  linarith

private lemma cube_sq_div_le {η : ℝ} {B : ℕ} (hη : 0 < η) (hη1 : η ≤ 1) (hB : 0 < B) :
    (η ^ 2 / (160 * B)) ^ 3 ≤ η := by
  have hB' : (1 : ℝ) ≤ B := mod_cast hB
  have hy : η ^ 2 / (160 * B) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  exact (pow_le_of_le_one (by positivity) (hy.trans hη1) three_ne_zero).trans hy

private lemma le_delta {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (removalError K ε ^ 2 / (160 * SzemerediRegularity.bound (removalError K ε / 8)
      ⌈4 / removalError K ε⌉₊)) ^ 3 / 2 ≤ delta K ε := by
  obtain ⟨hηρ, hρ⟩ := removalError_le hK hε hε1
  have hη : 0 < removalError K ε := removalError_pos hK hε
  have hx := cube_sq_div_le hη (removalError_le_one hK hε hε1)
    (SzemerediRegularity.bound_pos (removalError K ε / 8) ⌈4 / removalError K ε⌉₊)
  refine le_min (le_min (by linarith) (by linarith)) ?_
  rw [removalBound,
    (rfl : rho K ε / D K / (36 * (1 + 16 * D K ^ 7) ^ 2) = removalError K ε)]
  gcongr
  exact le_triangleRemovalBound hη (removalError_le_one hK hε hε1)

private lemma inv_removalError_le {K γ : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K)
    (hKγ : K ≤ 2 ^ 34 * γ⁻¹ ^ 2) : (removalError K (γ / 32))⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98 := by
  have hD : 1 ≤ D K := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hK)
  have hD' : D K ≤ 2 ^ 7 * K ^ 3 := by
    unfold D
    gcongr
    norm_num
  have h17 : 1 + 16 * D K ^ 7 ≤ 17 * D K ^ 7 := by linarith [one_le_pow₀ (n := 7) hD]
  have heq : (removalError K (γ / 32))⁻¹ =
      36000 * 1024 * D K ^ 2 * (1 + 16 * D K ^ 7) ^ 2 * γ⁻¹ ^ 2 := by
    have : D K ≠ 0 := by positivity
    have : 1 + 16 * D K ^ 7 ≠ 0 := by positivity
    unfold removalError rho
    field_simp
    ring
  rw [heq]
  calc 36000 * 1024 * D K ^ 2 * (1 + 16 * D K ^ 7) ^ 2 * γ⁻¹ ^ 2
      ≤ 36000 * 1024 * D K ^ 2 * (17 * D K ^ 7) ^ 2 * γ⁻¹ ^ 2 := by gcongr
    _ = 36000 * 1024 * 289 * D K ^ 16 * γ⁻¹ ^ 2 := by ring
    _ ≤ 2 ^ 34 * (2 ^ 7 * (2 ^ 34 * γ⁻¹ ^ 2) ^ 3) ^ 16 * γ⁻¹ ^ 2 := by
      grw [hD', hKγ]
      gcongr
      norm_num
    _ = 2 ^ 1778 * γ⁻¹ ^ 98 := by
      simp only [mul_pow, ← pow_mul]
      generalize (2 : ℝ) = t
      ring

/-! ### The regularity bound -/

private lemma two_pow_mul_inv_pow_le_samplingHeight {η γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 < η) (hηγ : η⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98) :
    2 ^ 22 * η⁻¹ ^ 5 ≤ (samplingHeight γ : ℝ) := by
  grw [← pow_mul_pow_le_samplingHeight hγ hγ1 (a := 22 + 1778 * 5) (b := 98 * 5) (by norm_num)
    (by norm_num), hηγ]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]

private lemma log_div_log_four_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    log (100 / (η / 8) ^ 5) / log 4 ≤ 3276800 * η⁻¹ ^ 5 - 1 := by
  have h5 : 1 ≤ η⁻¹ ^ 5 := one_le_pow₀ ((one_le_inv₀ hη).2 hη1)
  have h4 : 1 ≤ log 4 := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [exp_one_lt_d9]
  have hy : 100 / (η / 8) ^ 5 = 3276800 * η⁻¹ ^ 5 := by
    rw [inv_pow]
    ring
  rw [hy, div_le_iff₀ (by linarith)]
  exact (log_le_sub_one_of_pos (by positivity)).trans (le_mul_of_one_le_right (by linarith) h4)

private lemma initialBound_le {η : ℝ} {N : ℕ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ^ 22 * η⁻¹ ^ 5 ≤ N) : initialBound (η / 8) ⌈4 / η⌉₊ ≤ N := by
  have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
  have h5 : η⁻¹ ≤ η⁻¹ ^ 5 := le_self_pow₀ h1 (by norm_num)
  have h15 : 1 ≤ η⁻¹ ^ 5 := one_le_pow₀ h1
  refine max_le ?_ (max_le ?_ ?_)
  · exact_mod_cast (by linarith : (7 : ℝ) ≤ N)
  · rw [Nat.ceil_le, div_eq_mul_inv]
    linarith
  · rw [Nat.add_one_le_iff, Nat.floor_lt']
    · linarith [log_div_log_four_le hη hη1]
    · exact_mod_cast (by linarith : (0 : ℝ) < N).ne'

private lemma floor_four_div_pow_le {η : ℝ} {N : ℕ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ^ 22 * η⁻¹ ^ 5 ≤ N) : ⌊4 / (η / 8) ^ 5⌋₊ ≤ N := by
  have h5 : 1 ≤ η⁻¹ ^ 5 := one_le_pow₀ ((one_le_inv₀ hη).2 hη1)
  have hy : 4 / (η / 8) ^ 5 = 131072 * η⁻¹ ^ 5 := by
    rw [inv_pow]
    ring
  apply Nat.floor_le_of_le
  linarith

private lemma regularity_bound_le_tower {η γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hηγ : η⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98) :
    SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ ≤ tower (3 * samplingHeight γ + 2) := by
  have hM := two_pow_mul_inv_pow_le_samplingHeight hγ hγ1 hη hηγ
  exact bound_le_tower (three_le_samplingHeight hγ hγ1) (initialBound_le hη hη1 hM)
    (floor_four_div_pow_le hη hη1 hM)

/-! ### The sampling constant -/

private lemma c_two_mul_add_one {γ : ℝ} (hγ1 : γ ≤ 1) (r : ℕ) :
    MediumSizedSubsets.c (2 * (r + 1)) (γ / 16) =
      36 / (γ / 32 * (delta (2 * (2 * (r + 1))) (γ / 32) / (36 * (2 * (2 * (r + 1)))))) := by
  rw [MediumSizedSubsets.c, min_eq_left (by linarith : γ / 16 ≤ 1),
    max_eq_left (by linarith [r.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ 2 * (r + 1)),
    (by ring : γ / 16 / 2 = γ / 32), alpha]

private lemma thirty_six_div_le {K γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hK : 1 ≤ K) :
    36 / (γ / 32 * (delta K (γ / 32) / (36 * K))) ≤
      2 ^ 39 * K * γ⁻¹ * (removalError K (γ / 32))⁻¹ ^ 6 *
        SzemerediRegularity.bound (removalError K (γ / 32) / 8)
          ⌈4 / removalError K (γ / 32)⌉₊ ^ 3 := by
  have hη : 0 < removalError K (γ / 32) := removalError_pos hK (by positivity)
  have hδ := le_delta hK (by positivity : 0 < γ / 32) (by linarith)
  set η := removalError K (γ / 32)
  set B := SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ with hBdef
  have hB : (0 : ℝ) < B := mod_cast SzemerediRegularity.bound_pos (η / 8) ⌈4 / η⌉₊
  have heq : 36 / (γ / 32 * ((η ^ 2 / (160 * B)) ^ 3 / 2 / (36 * K))) =
      339738624000 * K * γ⁻¹ * η⁻¹ ^ 6 * B ^ 3 := by
    field_simp
    ring
  grw [← hδ]
  rw [heq]
  gcongr
  norm_num

private lemma mul_inv_pow_le_samplingHeight {K η γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hKγ : K ≤ 2 ^ 34 * γ⁻¹ ^ 2) (hηγ : η⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98) :
    2 ^ 39 * K * γ⁻¹ * η⁻¹ ^ 6 ≤ (samplingHeight γ : ℝ) := by
  grw [← pow_mul_pow_le_samplingHeight hγ hγ1 (a := 39 + 34 + 1778 * 6) (b := 2 + 1 + 98 * 6)
    (by norm_num) (by norm_num), hKγ, hηγ]
  apply le_of_eq
  generalize (2 : ℝ) = t
  ring

private lemma mul_pow_three_le_tower {Q B : ℝ} {N : ℕ} (hN : 3 ≤ N) (hQ : Q ≤ N) (hB : 1 ≤ B)
    (hBN : B ≤ tower (3 * N + 2)) : Q * B ^ 3 ≤ tower (3 * N + 3) := by
  grw [hQ, (mod_cast (lt_tower _).le.trans (tower_mono (by grind)) :
    (N : ℝ) ≤ tower (3 * N + 2)), hBN]
  rw [← pow_succ']
  grw [pow_le_pow_right₀ (hB.trans hBN) (by norm_num : 3 + 1 ≤ 16)]
  exact_mod_cast tower_succ_pow_le (h := 3 * N + 1) (by grind)

/-- The constant of Theorem 2 of Bollobás, Leader and Tiba, for the values of `σ` and `ε` used for
sets of rank `r ≤ 2 ^ 31 / γ ^ 2`, is at most a tower of twos. -/
lemma c_le_tower {γ : ℝ} {r : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hr : r ≤ 2 ^ 31 / γ ^ 2) :
    MediumSizedSubsets.c (2 * (r + 1)) (γ / 16) ≤ tower (3 * samplingHeight γ + 3) := by
  have hK : (1 : ℝ) ≤ 2 * (2 * (r + 1)) := by linarith [r.cast_nonneg (α := ℝ)]
  have hKγ : (2 * (2 * (r + 1)) : ℝ) ≤ 2 ^ 34 * γ⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow] at hr
    linarith [one_le_pow₀ (n := 2) ((one_le_inv₀ hγ).2 hγ1)]
  have hηγ := inv_removalError_le hγ hK hKγ
  have hη : 0 < removalError (2 * (2 * (r + 1))) (γ / 32) := removalError_pos hK (by positivity)
  rw [c_two_mul_add_one hγ1]
  exact (thirty_six_div_le hγ hγ1 hK).trans <| mul_pow_three_le_tower
    (three_le_samplingHeight hγ hγ1) (mul_inv_pow_le_samplingHeight hγ hγ1 hη hKγ hηγ)
    (Nat.one_le_cast.2 (SzemerediRegularity.bound_pos _ _))
    (Nat.cast_le.2 (regularity_bound_le_tower hγ hγ1 hη
      (removalError_le_one hK (by positivity) (by linarith)) hηγ))

end CountingDoubling
