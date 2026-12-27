/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Counting sets with given doubling via dimension

Theorems 1.1 and 1.2 of Campos, Dahia and Marciano, *Counting sets with given doubling via
dimension*, arXiv:2609.05384.

The proofs are in `Solution.lean`.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

/-- **Theorem 1.1**. Let `k` be at least a tower of twos of height `2 ^ 40000`, let `4 * m ≤ n` and
`m ≤ k ^ (1 + 1 / 2000)`, and let `ε = t ^ (-(1 / 4000))`, where `t` is the largest `h` such that a
tower of twos of height `h` is at most `k`. Then the number of sets `A ⊆ Icc 1 n` with `#A = k` and
`#(A + A) ≤ m` is between `2 ^ (-(ε * k)) * S` and `2 ^ (ε * k) * S`. Here `S` is the sum of
`n ^ (d + 1) * (l d).choose (k - d + 1)` over the `d ∈ Icc 1 (k - 1)` with
`(d + 1) * k ≤ m + (d + 1).choose 2`, and `l d` is
`(m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d`, whose subtractions do not truncate. -/
theorem sum_le_card_filter_card_add_le_and_le' {n k m : ℕ} (hk : (2 ^ ·)^[2 ^ 40000] 1 ≤ k)
    (hmn : 4 * m ≤ n) (hm : m ≤ (k : ℝ) ^ (1 + 1 / 2000 : ℝ)) :
    (2 : ℝ) ^ (-((Nat.findGreatest (fun h ↦ (2 ^ ·)^[h] 1 ≤ k) k : ℝ) ^ (-(1 / 4000) : ℝ) * k)) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) ≤
      #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ∧
    #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ≤
      (2 : ℝ) ^ ((Nat.findGreatest (fun h ↦ (2 ^ ·)^[h] 1 ≤ k) k : ℝ) ^ (-(1 / 4000) : ℝ) * k) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) := by
  sorry

/-- **Theorem 1.2**. Let `1 ≤ r` and `4000 * log (2 * r) / r < γ`, and let `X : Finset (Fin d → ℤ)`
have at least `r / (2 * γ)` elements and an affine span over `ℝ` of dimension at least `r`. Then
some `T ⊆ X` with at most `12 * 28 ^ 204 * r ^ 206` elements satisfies
`(1 - γ) * (r + 1) * #X ≤ #(X + T)`. -/
theorem exists_subset_mul_card_le_card_add_and_card_le' {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : 4000 * log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ Module.finrank ℝ (vectorSpan ℝ
      ((fun (x : Fin d → ℤ) i ↦ (x i : ℝ)) '' (X : Set (Fin d → ℤ)))))
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  sorry

end CountingDoubling
