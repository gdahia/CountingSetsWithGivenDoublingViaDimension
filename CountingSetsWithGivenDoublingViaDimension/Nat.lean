/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CountingSetsWithGivenDoublingViaDimension.Count.LowerBound
import CountingSetsWithGivenDoublingViaDimension.Count.UpperBound

/-!
# Counting sets of natural numbers with given doubling

Theorem 1.1 of the paper: up to a factor `2 ^ (ε * k)` with `ε = 2 ^ 1800 * k ^ (-(1 / 64))`, the
number of `k`-subsets `A` of `Icc 1 n` with `#(A + A) ≤ m` is a sum over the dimensions `d` that
Freiman's lemma allows. The statement is for `2 ≤ k`: for `k = 1` the sum is empty and the count is
not zero.

## Main statements

* `sum_le_card_filter_card_add_le_and_le`: Theorem 1.1.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

/-- **Theorem 1.1**. Let `2 ≤ k`, `4 * m ≤ n` and `m ≤ k ^ (1 + 1 / 2000)`, and let
`ε = 2 ^ 1800 * k ^ (-(1 / 64))`. Then the number of sets `A ⊆ Icc 1 n` with `#A = k` and
`#(A + A) ≤ m` is between `2 ^ (-(ε * k)) * S` and `2 ^ (ε * k) * S`. Here `S` is the sum of
`n ^ (d + 1) * (l d).choose (k - d + 1)` over the `d ∈ Icc 1 (k - 1)` with
`(d + 1) * k ≤ m + (d + 1).choose 2`, and `l d` is
`(m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d`, whose subtractions do not truncate. -/
theorem sum_le_card_filter_card_add_le_and_le {n k m : ℕ} (hk : 2 ≤ k) (hmn : 4 * m ≤ n)
    (hm : m ≤ (k : ℝ) ^ (1 + 1 / 2000 : ℝ)) :
    (2 : ℝ) ^ (-(2 ^ 1800 * (k : ℝ) ^ (-(1 / 64) : ℝ) * k)) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) ≤
      #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ∧
    #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ≤
      (2 : ℝ) ^ (2 ^ 1800 * (k : ℝ) ^ (-(1 / 64) : ℝ) * k) *
        ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
          ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) :=
  ⟨mainSum_le_card_sumsetFamily (by grind) hmn hm, card_sumsetFamily_le hk hm⟩

end CountingDoubling
