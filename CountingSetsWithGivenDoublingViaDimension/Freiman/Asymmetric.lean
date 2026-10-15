/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SumOfSetsInSeveralDimensions.ClosedForm

/-!
# The asymmetric form of Freiman's lemma

Ruzsa's lower bound for the sum of two finite subsets `A` and `B` of `ℤ^d`: if `A + B` has rank at
least `ρ`, then

`|A + B| ≥ max |A| |B| + ρ * min |A| |B| - ρ * (ρ + 1) / 2`.

It is the statement for subsets of `ℝ^d` of the repository SumOfSetsInSeveralDimensions, applied
to the images of `A` and `B` in `ℝ^d`.

## Main statements

* `max_card_add_mul_min_card_le_of_le_rank`: the bound.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {d : ℕ}

/-- Ruzsa's asymmetric form of Freiman's lemma for subsets of `ℤ^d`. -/
theorem max_card_add_mul_min_card_le_of_le_rank {A B : Finset (Fin d → ℤ)} (hA : A.Nonempty)
    (hB : B.Nonempty) {ρ : ℕ} (hρ : ρ ≤ rank (A + B)) :
    max #A #B + ρ * min #A #B ≤ #(A + B) + ρ * (ρ + 1) / 2 := by
  classical
  have h := SumOfSetsInSeveralDimensions.max_card_add_mul_min_card_le_card_add_add (d := ρ)
    (A.image (toReal (Fin d))) (B.image (toReal (Fin d))) (hA.image _) (hB.image _)
  rw [SumOfSetsInSeveralDimensions.finsetAffineDim_eq_finrank_vectorSpan, ← image_add,
    coe_image] at h
  simpa [card_image_of_injective _ toReal_injective] using h hρ

end CountingDoubling
