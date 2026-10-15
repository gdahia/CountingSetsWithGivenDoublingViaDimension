/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import CountingSetsWithGivenDoublingViaDimension.Main.Parameters
import CountingSetsWithGivenDoublingViaDimension.DimDoubling
import Mathlib.Algebra.Order.Algebra

/-!
# Allowed dimensions when `m ≤ k ^ (1 + α)`

Consequences of `d ∈ dims k m` and `m ≤ k ^ (1 + α)` used for both bounds of the main theorem:
the doubling `m / k` is at most `k ^ α` and the dimension `d` at most `2 * k ^ α`.
-/

public section

open Finset Real

namespace CountingDoubling

variable {k m d : ℕ}

lemma mem_dims : d ∈ dims k m ↔ 1 ≤ d ∧ d + 1 ≤ k ∧ (d + 1) * k ≤ m + (d + 1).choose 2 := by
  rw [dims, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, by grind, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, by grind⟩, h₃⟩

/-- If some dimension is allowed then `k ≤ m`. -/
lemma le_of_mem_dims (hd : d ∈ dims k m) : k ≤ m := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims.1 hd
  grind [three_mul_le_two_mul hd1 hdk h]

/-- The doubling `m / k` is at most `k ^ α`. -/
lemma doubling_le_rpow_alpha (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    (m : ℝ) / k ≤ (k : ℝ) ^ alpha := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk0]
  refine hm.trans_eq ?_
  rw [rpow_add hk0, rpow_one, mul_comm]

/-- An allowed dimension is at most `2 * k ^ α`. -/
lemma dim_le_two_mul_rpow_alpha (hm : (m : ℝ) ≤ k ^ (1 + alpha)) (hd : d ∈ dims k m) :
    (d : ℝ) ≤ 2 * (k : ℝ) ^ alpha := by
  obtain ⟨-, hdk, h⟩ := mem_dims.1 hd
  linarith [dim_le_two_mul_doubling hdk h, doubling_le_rpow_alpha (by grind) hm]

end CountingDoubling
