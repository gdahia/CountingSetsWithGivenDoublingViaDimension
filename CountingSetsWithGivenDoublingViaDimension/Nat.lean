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

Theorem 1.1 of the paper: up to a factor `2 ^ (ε k * k)` with `ε k` tending to zero, the number of
`k`-subsets `A` of `Icc 1 n` with `#(A + A) ≤ m` is a sum over the dimensions `d` that Freiman's
lemma allows. The statement is for `2 ≤ k`: for `k = 1` the sum is empty and the count is not zero.

## Main statements

* `exists_tendsto_zero_sum_le_card_filter_card_add_le_and_le`: Theorem 1.1.
-/

public section

open Filter Finset Real Topology
open scoped Pointwise

namespace CountingDoubling

private lemma mainSum_le_and_le {n k m : ℕ} (hk : 2 ≤ k) (hmn : 4 * m ≤ n)
    (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    (2 : ℝ) ^ (-(mainError k * k)) * mainSum n k m ≤ #(sumsetFamily n k m) ∧
      #(sumsetFamily n k m) ≤ (2 : ℝ) ^ (mainError k * k) * mainSum n k m := by
  have hl : lowerError k ≤ mainError k := le_max_right _ _
  have hu : upperError k ≤ mainError k := le_max_left _ _
  constructor
  · grw [← mainSum_le_card_sumsetFamily (by grind) hmn hm, hl]
    norm_num
  · grw [card_sumsetFamily_le hk hm, hu]
    norm_num

/-- **Theorem 1.1**. There is a sequence `ε` tending to zero such that, for `2 ≤ k`, `4 * m ≤ n` and
`m ≤ k ^ (1 + 1 / 2000)`, the number of sets `A ⊆ Icc 1 n` with `#A = k` and `#(A + A) ≤ m` is
between `2 ^ (-(ε k * k)) * S` and `2 ^ (ε k * k) * S`. Here `S` is the sum of
`n ^ (d + 1) * (l d).choose (k - d + 1)` over the `d ∈ Icc 1 (k - 1)` with
`(d + 1) * k ≤ m + (d + 1).choose 2`, and `l d` is
`(m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d`, whose subtractions do not truncate. -/
theorem exists_tendsto_zero_sum_le_card_filter_card_add_le_and_le :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n k m : ℕ, 2 ≤ k → 4 * m ≤ n → m ≤ (k : ℝ) ^ (1 + 1 / 2000 : ℝ) →
        (2 : ℝ) ^ (-(ε k * k)) *
            ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
              ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) ≤
          #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ∧
        #{A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m} ≤
          (2 : ℝ) ^ (ε k * k) *
            ∑ d ∈ Icc 1 (k - 1) with (d + 1) * k ≤ m + (d + 1).choose 2, n ^ (d + 1) *
              ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d).choose (k - d + 1) := by
  refine ⟨mainError, tendsto_mainError, ?_⟩
  intro n k m hk hmn hm
  exact mainSum_le_and_le hk hmn hm

end CountingDoubling
