/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CountingSetsWithGivenDoublingViaDimension.Int
import CountingSetsWithGivenDoublingViaDimension.Nat

/-!
# Counting sets with given doubling via dimension: proofs

Proofs of the statements of `Challenge.lean` from the library.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

theorem sum_le_card_filter_card_add_le_and_le' {n k m : ℕ} (hk : (2 ^ ·)^[2 ^ 40000] 1 ≤ k)
    (hmn : 4 * m ≤ n) (hm : m ≤ (k : ℝ) ^ (1 + 1 / 2000 : ℝ)) :
    (2 : ℝ) ^ (-((Nat.findGreatest (fun h ↦ (2 ^ ·)^[h] 1 ≤ k) k : ℝ) ^ (-(1 / 4000) : ℝ) * k)) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) ≤
      #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ∧
    #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ≤
      (2 : ℝ) ^ ((Nat.findGreatest (fun h ↦ (2 ^ ·)^[h] 1 ≤ k) k : ℝ) ^ (-(1 / 4000) : ℝ) * k) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) :=
  sum_le_card_filter_card_add_le_and_le hk hmn hm

theorem exists_subset_mul_card_le_card_add_and_card_le' {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : 4000 * log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ Module.finrank ℝ (vectorSpan ℝ
      ((fun (x : Fin d → ℤ) i ↦ (x i : ℝ)) '' (X : Set (Fin d → ℤ)))))
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 :=
  exists_subset_mul_card_le_card_add_and_card_le hr hγ hrank hX

end CountingDoubling
