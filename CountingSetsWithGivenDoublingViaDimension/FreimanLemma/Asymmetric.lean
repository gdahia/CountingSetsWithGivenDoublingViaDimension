/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import SumOfSetsInSeveralDimensions.ClosedForm

/-!
# The asymmetric form of Freiman's lemma

Ruzsa's lower bound for the sum of two finite subsets of `Fin d → ℤ`, deduced from the statement for
subsets of `Fin d → ℝ` in SumOfSetsInSeveralDimensions.

## Main statements

* `max_card_add_mul_min_card_le_of_le_rank`: if `ρ ≤ rank (A + B)`, then
  `max #A #B + ρ * min #A #B ≤ #(A + B) + ρ * (ρ + 1) / 2`.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {d : ℕ}

/-- Ruzsa's asymmetric form of Freiman's lemma for finite subsets of `Fin d → ℤ`. -/
lemma max_card_add_mul_min_card_le_of_le_rank {A B : Finset (Fin d → ℤ)} (hA : A.Nonempty)
    (hB : B.Nonempty) {ρ : ℕ} (hρ : ρ ≤ rank (A + B)) :
    max #A #B + ρ * min #A #B ≤ #(A + B) + ρ * (ρ + 1) / 2 := by
  classical
  have h := SumOfSetsInSeveralDimensions.max_card_add_mul_min_card_le_card_add_add (d := ρ)
    (hA.image (toReal (Fin d))) (hB.image (toReal (Fin d)))
  rw [affineDim_eq_finrank_vectorSpan, ← image_add, coe_image] at h
  simpa [card_image_of_injective _ toReal_injective] using h hρ

end CountingDoubling
