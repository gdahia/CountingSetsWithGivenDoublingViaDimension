/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CountingSetsWithGivenDoublingViaDimension.FreimanLemma.Basic
import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Freiman's lemma via few translates in `Fin d → ℤ`

Theorem 1.2 of the paper: the lower bound of Freiman's lemma for the sumset of a set of rank at
least `r` holds up to a factor `1 - γ` with a number of translates polynomial in `r`.

The paper asks for `γ > C * log (2 * r) / r` and at most `C * r ^ C` translates. Here `C = 1` in the
first and there are at most `2 * r ^ 3` translates. If `(r + 2).choose 3 ≤ γ * (r + 1) * #X`, the
`2 * r` translates of the theorem of Song suffice. Otherwise `X` has at most `2 * r ^ 3` points, and
Freiman's lemma applies to `X + X`.

## Main statements

* `exists_subset_mul_card_le_card_add_and_card_le`: Theorem 1.2.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

private lemma one_sub_mul_le_card_add_self {d r : ℕ} {X : Finset (Fin d → ℤ)} (hrank : r ≤ rank X)
    {γ : ℝ} (hγ : 0 < γ) (hX : r / (2 * γ) ≤ #X) : (1 - γ) * (r + 1) * #X ≤ #(X + X) := by
  have h : (r + 1 : ℝ) * #X ≤ #(X + X) + (r + 1).choose 2 := by
    exact_mod_cast add_one_mul_card_le_of_le_rank hrank
  rw [Nat.cast_choose_two] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at hX
  nlinarith [mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ r + 1)]

private lemma card_le_two_mul_pow {r : ℕ} (hr : 1 ≤ r) {γ n : ℝ}
    (hγ : log (2 * r) / r < γ) (hn : γ * (r + 1) * n < (r + 2).choose 3) : n ≤ 2 * r ^ 3 := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hlog : (0.69 : ℝ) ≤ log (2 * r) := by
    linarith [log_two_gt_d9, log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * r)]
  have h1 : 0.69 < γ * r := by
    rw [div_lt_iff₀ (by positivity)] at hγ
    linarith
  by_contra! h
  have h2 : (γ * r) * (2 * r ^ 2 * (r + 1)) ≤ γ * (r + 1) * n := by
    have hγ0 : 0 ≤ γ := by nlinarith
    have := mul_le_mul_of_nonneg_left h.le (mul_nonneg hγ0 (by positivity : (0 : ℝ) ≤ r + 1))
    linear_combination this
  have h3 : 0.69 * (2 * r ^ 2 * (r + 1)) ≤ (γ * r) * (2 * r ^ 2 * (r + 1)) :=
    mul_le_mul_of_nonneg_right h1.le (by positivity)
  have h4 : (r : ℝ) * (r + 1) * (r + 2) ≤ r * (r + 1) * (3 * r) := by gcongr; linarith
  nlinarith [choose_add_two_three_mul_six r,
    mul_nonneg (sq_nonneg (r : ℝ)) (by positivity : (0 : ℝ) ≤ r + 1)]

/-- **Theorem 1.2**. Let `1 ≤ r` and `log (2 * r) / r < γ`, and let `X : Finset (Fin d → ℤ)` have at
least `r / (2 * γ)` elements and an affine span over `ℝ` of dimension at least `r`. Then some
`T ⊆ X` with at most `2 * r ^ 3` elements satisfies `(1 - γ) * (r + 1) * #X ≤ #(X + T)`. -/
theorem exists_subset_mul_card_le_card_add_and_card_le {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ Module.finrank ℝ (vectorSpan ℝ
      ((fun (x : Fin d → ℤ) i ↦ (x i : ℝ)) '' (X : Set (Fin d → ℤ)))))
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 2 * (r : ℝ) ^ 3 := by
  change r ≤ rank X at hrank
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hγ0 : 0 < γ :=
    (div_nonneg (log_nonneg (by linarith)) (Nat.cast_nonneg r)).trans_lt hγ
  by_cases h : ((r + 2).choose 3 : ℝ) ≤ γ * (r + 1) * #X
  · obtain ⟨T, hT, hcard, hadd⟩ := exists_subset_card_add_ge_of_le_rank hr hrank
    refine ⟨T, hT, ?_, ?_⟩
    · have h1 : (r + 1 : ℝ) * #X ≤ #(X + T) + (r + 2).choose 3 := mod_cast hadd
      linarith
    · have h1 : (#T : ℝ) ≤ 2 * r := mod_cast hcard
      grw [h1, ← le_self_pow₀ hr' three_ne_zero]
  · exact ⟨X, Subset.rfl, one_sub_mul_le_card_add_self hrank hγ0 hX,
      card_le_two_mul_pow hr hγ (not_le.1 h)⟩

end CountingDoubling
