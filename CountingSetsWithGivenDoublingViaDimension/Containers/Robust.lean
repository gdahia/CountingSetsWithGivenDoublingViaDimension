/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Robust subsets

Lemma 4.1 of the paper: every finite `X ⊆ ℤ^d` has a subset `X'` with `|X'| ≥ (1 - δ * rank X) *
|X|` that is `δ`-robust, meaning that it has `δ`-robust rank `rank X'`.
-/

public section

open Finset

namespace CountingDoubling

private lemma exists_subset_rank_lt {d : ℕ} {X : Finset (Fin d → ℤ)} {δ : ℝ}
    (h : ¬HasRobustRank δ (rank X) X) : ∃ X'' ⊆ X, (1 - δ) * #X ≤ #X'' ∧ rank X'' < rank X := by
  simpa [HasRobustRank] using h

private lemma exists_robust_subset_of_rank_le {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {j : ℕ}
    {X : Finset (Fin d → ℤ)} (hX : rank X ≤ j) :
    ∃ X' ⊆ X, HasRobustRank δ (rank X') X' ∧ (#X - #X' : ℝ) ≤ j * δ * #X := by
  induction j generalizing X with
  | zero => exact ⟨X, Subset.rfl, fun X' _ _ ↦ hX.trans (Nat.zero_le _), by simp⟩
  | succ j ih =>
    by_cases hrob : HasRobustRank δ (rank X) X
    · exact ⟨X, Subset.rfl, hrob, by simpa using by positivity⟩
    obtain ⟨X'', hX'', hcard, hrank⟩ := exists_subset_rank_lt hrob
    obtain ⟨X', hX', hrob', hcard'⟩ := ih (X := X'') (by grind)
    refine ⟨X', hX'.trans hX'', hrob', ?_⟩
    have hle : (#X'' : ℝ) ≤ #X := mod_cast card_le_card hX''
    have : j * δ * #X'' ≤ j * δ * #X := by gcongr
    push_cast
    linarith

/-- **Lemma 4.1**. Every `X` has a `δ`-robust subset `X'` with
`|X'| ≥ (1 - δ * rank X) * |X|`. -/
theorem exists_robust_subset {d : ℕ} (X : Finset (Fin d → ℤ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ X' ⊆ X, HasRobustRank δ (rank X') X' ∧ (1 - δ * rank X) * #X ≤ #X' := by
  obtain ⟨X', hX', hrob, hcard⟩ := exists_robust_subset_of_rank_le hδ (le_refl (rank X))
  exact ⟨X', hX', hrob, by linarith⟩

end CountingDoubling
