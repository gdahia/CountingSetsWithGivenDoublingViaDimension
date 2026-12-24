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
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hγr : 0.69 < γ * r := by
    rw [div_lt_iff₀ (by positivity)] at hγ
    linarith [log_two_gt_d9, log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * r)]
  have hγ0 : 0 ≤ γ := (pos_of_mul_pos_left (by linarith) hr0).le
  by_contra! h
  refine hn.not_ge ?_
  calc ((r + 2).choose 3 : ℝ)
    _ ≤ r ^ 3 := by
      nlinarith [choose_add_two_three_mul_six r, mul_nonneg
        (mul_nonneg hr0 (sub_nonneg.2 hr')) (by positivity : (0 : ℝ) ≤ 5 * r + 2)]
    _ ≤ 0.69 * (2 * r ^ 2 * (r + 1)) := by nlinarith [pow_nonneg hr0 3]
    _ ≤ γ * r * (2 * r ^ 2 * (r + 1)) := by grw [hγr]
    _ = γ * (r + 1) * (2 * r ^ 3) := by ring
    _ ≤ γ * (r + 1) * n := by grw [h]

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
    · linarith [(mod_cast hadd : (r + 1 : ℝ) * #X ≤ #(X + T) + (r + 2).choose 3)]
    · grw [← le_self_pow₀ hr' three_ne_zero]
      exact_mod_cast hcard
  · exact ⟨X, Subset.rfl, one_sub_mul_le_card_add_self hrank hγ0 hX,
      card_le_two_mul_pow hr hγ (not_le.1 h)⟩

end CountingDoubling
