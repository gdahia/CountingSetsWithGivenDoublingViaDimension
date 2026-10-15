/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import CountingSetsWithGivenDoublingViaDimension.Main.Parameters
import CountingSetsWithGivenDoublingViaDimension.Main.Lower
import CountingSetsWithGivenDoublingViaDimension.Main.Upper

/-!
# The main theorem

Theorem 1.1 of the paper: for `m ≤ n / 4` and `m ≤ k ^ (1 + α)`,

`|Λ_{n,k,m}| = 2 ^ o(k) * ∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)`,

the sum being over the `d ∈ {1, …, k - 1}` with `(d + 1) * k - (d + 1).choose 2 ≤ m`. The error
`2 ^ o(k)` is `2 ^ (± ε(k) * k)` for a sequence `ε(k) → 0` independent of `n` and `m`, and the
statement is for `k ≥ 2`: for `k = 1` the sum is empty while `Λ_{n,1,m}` is not.

## Main statements

* `card_sumsetFamily_bounds`: Theorem 1.1 with `α = alpha` and `ε = mainError`, which tends to
  zero by `tendsto_mainError`.
-/

public section

open Filter Finset Real Topology

namespace CountingDoubling

/-- **Theorem 1.1** with the explicit exponent `alpha` and error `mainError`. -/
theorem card_sumsetFamily_bounds {n k m : ℕ} (hk : 2 ≤ k) (hmn : 4 * m ≤ n)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    2 ^ (-(mainError k * k)) * (mainSum n k m : ℝ) ≤ #(sumsetFamily n k m) ∧
      (#(sumsetFamily n k m) : ℝ) ≤ 2 ^ (mainError k * k) * mainSum n k m := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS : (0 : ℝ) ≤ mainSum n k m := Nat.cast_nonneg _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hS)
      (mainSum_le_card_sumsetFamily (by grind) hmn hm)
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0))
  · refine (card_sumsetFamily_le hk hm).trans (mul_le_mul_of_nonneg_right ?_ hS)
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hk0)

end CountingDoubling
