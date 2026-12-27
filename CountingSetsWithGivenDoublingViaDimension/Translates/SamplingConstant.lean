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
  refine le_trans ?_ (Nat.le_ceil _)
  rw [div_eq_mul_inv, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two ha) (pow_le_pow_right₀ h1 hb) (by positivity)
    (by positivity)

lemma three_le_samplingHeight {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : 3 ≤ samplingHeight γ := by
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
  exact h3.trans (Nat.pow_le_pow_right two_pos
    (le_trans (by grind) (sixteen_mul_tower_le hh)))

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
  rw [tower_succ (3 * N + 1)]
  exact h5.trans (Nat.pow_le_pow_right two_pos
    (le_trans (by grind) (sixteen_mul_tower_le (by grind : 3 ≤ 3 * N))))

private lemma le_triangleRemovalBound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ε ^ 2 / (160 * SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊)) ^ 3 ≤
      triangleRemovalBound ε := by
  unfold triangleRemovalBound
  set B := SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊ with hBdef
  set n := ⌈4 / ε⌉₊ with hndef
  have hB : (1 : ℝ) ≤ B := mod_cast SzemerediRegularity.bound_pos (ε / 8) n
  have hn : (0 : ℝ) < n := mod_cast Nat.ceil_pos.2 (by positivity : 0 < 4 / ε)
  have hεn : ε * n ≤ 5 := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 / ε)
    rw [← hndef] at h
    have h4 : ε * (4 / ε) = 4 := by field_simp
    nlinarith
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
  · unfold removalError
    rw [div_div]
    exact div_le_div_of_nonneg_left hρ (by norm_num)
      (by nlinarith [one_le_pow₀ (n := 2) (by
        linarith [pow_nonneg (by linarith : 0 ≤ D K) 7] : (1 : ℝ) ≤ 1 + 16 * D K ^ 7)])
  · unfold rho
    rw [div_le_one (by positivity)]
    nlinarith

private lemma le_delta {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (removalError K ε ^ 2 / (160 * SzemerediRegularity.bound (removalError K ε / 8)
      ⌈4 / removalError K ε⌉₊)) ^ 3 / 2 ≤ delta K ε := by
  set η := removalError K ε with hηdef
  set B := SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ with hBdef
  have hη : 0 < η := removalError_pos hK hε
  obtain ⟨hηρ, hρ⟩ := removalError_le hK hε hε1
  rw [← hηdef] at hηρ
  have hη1 : η ≤ 1 := by linarith
  have hB : (1 : ℝ) ≤ B := mod_cast SzemerediRegularity.bound_pos (η / 8) ⌈4 / η⌉₊
  have hy : η ^ 2 / (160 * B) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hx : (η ^ 2 / (160 * B)) ^ 3 ≤ η :=
    (pow_le_of_le_one (by positivity) (hy.trans hη1) three_ne_zero).trans hy
  refine le_min (le_min (by linarith) (by linarith)) ?_
  rw [removalBound, (rfl : rho K ε / D K / (36 * (1 + 16 * D K ^ 7) ^ 2) = η)]
  gcongr
  exact le_triangleRemovalBound hη hη1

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

/-! ### The sampling constant -/

private lemma regularity_bound_le_tower {η γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hηγ : η⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98) :
    SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ ≤ tower (3 * samplingHeight γ + 2) := by
  have hg : (1 : ℝ) ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ1
  have hN := three_le_samplingHeight hγ hγ1
  have hM : 2 ^ 22 * η⁻¹ ^ 5 ≤ (samplingHeight γ : ℝ) := by
    refine le_trans ?_ (pow_mul_pow_le_samplingHeight hγ hγ1 (a := 22 + 1778 * 5) (b := 98 * 5)
      (by norm_num) (by norm_num))
    grw [hηγ]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).2 hη1
  have h5 : η⁻¹ ≤ η⁻¹ ^ 5 := le_self_pow₀ h1 (by norm_num)
  have h15 : 1 ≤ η⁻¹ ^ 5 := one_le_pow₀ h1
  refine bound_le_tower hN ?_ ?_
  · refine max_le ?_ (max_le ?_ ?_)
    · exact_mod_cast (by linarith : (7 : ℝ) ≤ samplingHeight γ)
    · rw [Nat.ceil_le, div_eq_mul_inv]
      linarith
    · have hy : 100 / (η / 8) ^ 5 = 3276800 * η⁻¹ ^ 5 := by
        rw [inv_pow]
        ring
      have h4 : 1 ≤ log 4 := by
        rw [le_log_iff_exp_le (by norm_num)]
        linarith [exp_one_lt_d9]
      have hlog : log (100 / (η / 8) ^ 5) / log 4 ≤ 3276800 * η⁻¹ ^ 5 - 1 := by
        rw [hy, div_le_iff₀ (by linarith)]
        exact (log_le_sub_one_of_pos (by positivity)).trans
          (le_mul_of_one_le_right (by linarith) h4)
      rw [Nat.add_one_le_iff, Nat.floor_lt']
      · linarith
      · grind
  · apply Nat.floor_le_of_le
    rw [(by rw [inv_pow]; ring : 4 / (η / 8) ^ 5 = 131072 * η⁻¹ ^ 5)]
    linarith

/-- The constant of Theorem 2 of Bollobás, Leader and Tiba, for the values of `σ` and `ε` used for
sets of rank `r ≤ 2 ^ 31 / γ ^ 2`, is at most a tower of twos. -/
lemma c_le_tower {γ : ℝ} {r : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hr : (r : ℝ) ≤ 2 ^ 31 / γ ^ 2) :
    MediumSizedSubsets.c (2 * (r + 1)) (γ / 16) ≤ tower (3 * samplingHeight γ + 3) := by
  have hg : (1 : ℝ) ≤ γ⁻¹ := (one_le_inv₀ hγ).2 hγ1
  have hg2 : (1 : ℝ) ≤ γ⁻¹ ^ 2 := one_le_pow₀ hg
  rw [div_eq_mul_inv, ← inv_pow] at hr
  set K : ℝ := 2 * (2 * (r + 1)) with hKdef
  have hK : 1 ≤ K := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hKγ : K ≤ 2 ^ 34 * γ⁻¹ ^ 2 := by linarith
  set η := removalError K (γ / 32) with hηdef
  set B := SzemerediRegularity.bound (η / 8) ⌈4 / η⌉₊ with hBdef
  have hη : 0 < η := removalError_pos hK (by positivity)
  have hη1 : η ≤ 1 := by
    obtain ⟨h, h'⟩ := removalError_le hK (by positivity : 0 < γ / 32) (by linarith)
    linarith
  have hηγ : η⁻¹ ≤ 2 ^ 1778 * γ⁻¹ ^ 98 := inv_removalError_le hγ hK hKγ
  have hBT : B ≤ tower (3 * samplingHeight γ + 2) :=
    regularity_bound_le_tower hγ hγ1 hη hη1 hηγ
  have hB : (1 : ℝ) ≤ B := mod_cast SzemerediRegularity.bound_pos (η / 8) ⌈4 / η⌉₊
  have hc : MediumSizedSubsets.c (2 * (r + 1)) (γ / 16) =
      36 / (γ / 32 * (delta K (γ / 32) / (36 * K))) := by
    rw [MediumSizedSubsets.c, min_eq_left (by linarith : γ / 16 ≤ 1),
      max_eq_left (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : (1 : ℝ) ≤ 2 * (r + 1)),
      ← hKdef, (by ring : γ / 16 / 2 = γ / 32), alpha]
  have hmain : MediumSizedSubsets.c (2 * (r + 1)) (γ / 16) ≤
      2 ^ 39 * K * γ⁻¹ * η⁻¹ ^ 6 * B ^ 3 := by
    have hδ := le_delta hK (by positivity : 0 < γ / 32) (by linarith)
    rw [← hηdef, ← hBdef] at hδ
    rw [hc]
    grw [← hδ]
    have heq : 36 / (γ / 32 * ((η ^ 2 / (160 * B)) ^ 3 / 2 / (36 * K))) =
        339738624000 * K * γ⁻¹ * η⁻¹ ^ 6 * B ^ 3 := by
      field_simp
      ring
    rw [heq]
    gcongr
    norm_num
  have hQ : 2 ^ 39 * K * γ⁻¹ * η⁻¹ ^ 6 ≤ (samplingHeight γ : ℝ) := by
    refine le_trans ?_ (pow_mul_pow_le_samplingHeight hγ hγ1 (a := 39 + 34 + 1778 * 6)
      (b := 2 + 1 + 98 * 6) (by norm_num) (by norm_num))
    grw [hKγ, hηγ]
    apply le_of_eq
    generalize (2 : ℝ) = t
    ring
  have hT : (samplingHeight γ : ℝ) ≤ tower (3 * samplingHeight γ + 2) :=
    mod_cast (lt_tower _).le.trans (tower_mono (by grind))
  have hBT' : (B : ℝ) ≤ tower (3 * samplingHeight γ + 2) := mod_cast hBT
  grw [hmain, hQ, hT, hBT']
  rw [← pow_succ']
  refine le_trans (pow_le_pow_right₀ (hB.trans hBT') (by norm_num : 3 + 1 ≤ 16)) ?_
  exact_mod_cast tower_succ_pow_le (h := 3 * samplingHeight γ + 1)
    (by grind [three_le_samplingHeight hγ hγ1])

end CountingDoubling
