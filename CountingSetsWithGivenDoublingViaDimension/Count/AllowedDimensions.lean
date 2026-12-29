/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Count.ErrorTerm
public import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Basic
import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Dimension
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma

/-!
# Allowed dimensions for small doubling

Consequences of `d ∈ dims k m` and `m ≤ k ^ (1 + alpha)` used for both bounds of Theorem 1.1: the
doubling `m / k` is at most `k ^ alpha` and the dimension `d` is at most `2 * k ^ alpha`.

## Main statements

* `doubling_le_rpow_alpha`: the bound on the doubling.
* `dim_le_two_mul_rpow_alpha`: the bound on the dimension.
-/

public section

open Finset Real

namespace CountingDoubling

variable {k m d : ℕ}

/-- If some dimension is allowed then `k ≤ m`. -/
lemma le_of_mem_dims (hd : d ∈ dims k m) : k ≤ m := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims.1 hd
  grind [three_mul_le_two_mul hd1 hdk h]

/-- The doubling `m / k` is at most `k ^ alpha`. -/
lemma doubling_le_rpow_alpha (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    m / k ≤ (k : ℝ) ^ alpha := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rwa [div_le_iff₀ hk0, mul_comm, ← rpow_one_add' hk0.le (by linarith [alpha_pos])]

/-- An allowed dimension is at most `2 * k ^ alpha`. -/
lemma dim_le_two_mul_rpow_alpha (hm : m ≤ (k : ℝ) ^ (1 + alpha)) (hd : d ∈ dims k m) :
    d ≤ 2 * (k : ℝ) ^ alpha := by
  obtain ⟨-, hdk, h⟩ := mem_dims.1 hd
  linarith [dim_le_two_mul_doubling hdk h, doubling_le_rpow_alpha (by grind) hm]

end CountingDoubling
