/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Count.ErrorTerm
public import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Basic
import CountingSetsWithGivenDoublingViaDimension.Count.AllowedDimensions
import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Choose
import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Construction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma

/-!
# The lower bound for the count

The lower bound of Theorem 1.1 of the paper, deduced from Theorem 7.1: for `m ≤ k ^ (1 + alpha)` the
factors `64 * m ^ 3 * (2 * d) ^ d` lost by the construction are at most `2 ^ (lowerError k * k)`.

## Main statements

* `mainSum_le_card_sumsetFamily`: the lower bound of Theorem 1.1.
-/

public section

open Finset Real

namespace CountingDoubling

variable {n k m d : ℕ}

private lemma choose_add_two_le (l j : ℕ) : l.choose (j + 2) ≤ l ^ 2 * (l - 2).choose j := by
  rcases l with _ | _ | l
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by grind)]
    exact Nat.zero_le _
  · have h₃ : (l + 1 + 1).choose (j + 2) ≤ (l + 1 + 1) * (l + 1).choose (j + 1) := by
      rw [Nat.add_one_mul_choose_eq (l + 1) (j + 1)]
      exact Nat.le_mul_of_pos_right _ (by grind)
    have h₄ : (l + 1).choose (j + 1) ≤ (l + 1) * l.choose j := by
      rw [Nat.add_one_mul_choose_eq l j]
      exact Nat.le_mul_of_pos_right _ (by grind)
    grw [h₃, h₄]
    rw [(by grind : l + 1 + 1 - 2 = l), sq, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by grind))

private lemma choose_progLength_le (hd : d ∈ dims k m) :
    (progLength k m d).choose (k - d + 1) ≤
      (m : ℝ) ^ 2 * (progLength k m d - 2).choose (k - d - 1) := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims.1 hd
  rw [(by grind : k - d + 1 = k - d - 1 + 2)]
  exact_mod_cast (choose_add_two_le (progLength k m d) (k - d - 1)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (progLength_le hd1 hdk h) 2))

/-- The quantity whose logarithm defines `lowerError`. -/
private noncomputable def lossBound (k : ℕ) : ℝ :=
  64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)

private lemma lossBound_pos (hk : 1 ≤ k) : 0 < lossBound k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lossBound]
  positivity

private lemma two_rpow_lowerError (hk : 1 ≤ k) : (2 : ℝ) ^ (lowerError k * k) = lossBound k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by grind : k ≠ 0)
  rw [lowerError, div_mul_cancel₀ _ hk0, ← lossBound,
    rpow_logb (by norm_num) (by norm_num) (lossBound_pos hk)]

private lemma cube_le_rpow (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    (m : ℝ) ^ 3 ≤ (k : ℝ) ^ (3 * (1 + alpha)) := by
  grw [hm]
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg k), mul_comm]
  norm_num

private lemma two_mul_pow_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) : (2 * d : ℝ) ^ d ≤ (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha) := by
  have hdim := dim_le_two_mul_rpow_alpha hm hd
  grw [(by linarith : (2 * d : ℝ) ≤ 4 * (k : ℝ) ^ alpha)]
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith [one_le_rpow_alpha hk]) hdim

private lemma loss_le_lossBound (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) : 64 * (m : ℝ) ^ 3 * (2 * d) ^ d ≤ lossBound k := by
  grw [lossBound, cube_le_rpow hm, two_mul_pow_le hk hm hd]

/-- A term of the main sum is at most `lossBound k` times the term of Theorem 7.1. -/
private lemma pow_mul_choose_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) :
    (n : ℝ) ^ (d + 1) * (progLength k m d).choose (k - d + 1) ≤
      lossBound k * ((n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
        (progLength k m d - 2).choose (k - d - 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hk.trans (le_of_mem_dims hd)
  obtain ⟨hd1, -⟩ := mem_dims.1 hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (choose_progLength_le hd)
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (d + 1) * (64 * m * (2 * d) ^ d)),
    mul_le_mul_of_nonneg_right (loss_le_lossBound hk hm hd) (by positivity :
      (0 : ℝ) ≤ (n : ℝ) ^ (d + 1) * (progLength k m d - 2).choose (k - d - 1))]

/-- The lower bound of **Theorem 1.1**. -/
lemma mainSum_le_card_sumsetFamily (hk : 1 ≤ k) (hmn : 4 * m ≤ n)
    (hm : m ≤ (k : ℝ) ^ (1 + alpha)) (hL : 2 ^ 40000 ≤ logStar k) :
    (2 : ℝ) ^ (-(errorTerm k * k)) * mainSum n k m ≤ #(sumsetFamily n k m) := by
  grw [← lowerError_le_errorTerm hL]
  swap
  · exact one_le_two
  rw [rpow_neg (by norm_num), two_rpow_lowerError hk, inv_mul_le_iff₀ (lossBound_pos hk)]
  rcases (dims k m).eq_empty_or_nonempty with hempty | ⟨d₀, hd₀⟩
  · simpa [mainSum, hempty] using mul_nonneg (lossBound_pos hk).le (Nat.cast_nonneg _)
  rw [mainSum]
  push_cast
  grw [sum_le_sum fun d hd ↦ pow_mul_choose_le (n := n) hk hm hd]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_div_mul_choose_le_card_sumsetFamily (le_of_mem_dims hd₀) hmn) (lossBound_pos hk).le

end CountingDoubling
