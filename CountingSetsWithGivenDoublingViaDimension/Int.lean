/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates

/-!
# Freiman's lemma via few translates in `Fin d → ℤ`

Theorem 1.2 of the paper: the lower bound of Freiman's lemma for the sumset of a set of rank at
least `r` holds up to a factor `1 - γ` with a number of translates polynomial in `r`.

## Main statements

* `exists_subset_mul_card_le_card_add_and_card_le`: Theorem 1.2.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

/-- **Theorem 1.2**. Let `1 ≤ r` and `4000 * log (2 * r) / r < γ`, and let `X : Finset (Fin d → ℤ)`
have at least `r / (2 * γ)` elements and an affine span over `ℝ` of dimension at least `r`. Then
some `T ⊆ X` with at most `12 * 28 ^ 204 * r ^ 206` elements satisfies
`(1 - γ) * (r + 1) * #X ≤ #(X + T)`. -/
theorem exists_subset_mul_card_le_card_add_and_card_le {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : 4000 * log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ Module.finrank ℝ (vectorSpan ℝ
      ((fun (x : Fin d → ℤ) i ↦ (x i : ℝ)) '' (X : Set (Fin d → ℤ)))))
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 :=
  exists_subset_card_add_ge_of_threshold_lt hr hγ hrank hX

end CountingDoubling
