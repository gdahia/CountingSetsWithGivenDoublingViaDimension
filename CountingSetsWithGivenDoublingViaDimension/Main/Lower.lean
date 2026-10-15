/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import CountingSetsWithGivenDoublingViaDimension.Main.Parameters
import CountingSetsWithGivenDoublingViaDimension.Binomial
import CountingSetsWithGivenDoublingViaDimension.LowerBound
import CountingSetsWithGivenDoublingViaDimension.Main.Dims
import Mathlib.Algebra.Order.Algebra

/-!
# The lower bound

The lower bound of Theorem 1.1 of the paper, deduced from Theorem 7.1: for `m ≤ k ^ (1 + α)` the
factors `64 * m ^ 3 * (2 * d) ^ d` lost by the construction are at most `2 ^ (ε(k) * k)` with
`ε(k) = lowerError k → 0`.

## Main statements

* `mainSum_le_card_sumsetFamily`: the lower bound of Theorem 1.1.
-/

public section

open Finset Real

namespace CountingDoubling

variable {n k m d : ℕ}

/-- `(λ).choose (j + 2) ≤ λ ^ 2 * (λ - 2).choose j`. -/
private lemma choose_add_two_le (l j : ℕ) : l.choose (j + 2) ≤ l ^ 2 * (l - 2).choose j := by
  rcases l with _ | _ | l
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by grind)]
    exact Nat.zero_le _
  · have h₃ : (l + 2).choose (j + 2) ≤ (l + 2) * (l + 1).choose (j + 1) := by
      rw [Nat.add_one_mul_choose_eq (l + 1) (j + 1)]
      exact Nat.le_mul_of_pos_right _ (by grind)
    have h₄ : (l + 1).choose (j + 1) ≤ (l + 1) * l.choose j := by
      rw [Nat.add_one_mul_choose_eq l j]
      exact Nat.le_mul_of_pos_right _ (by grind)
    refine (h₃.trans (Nat.mul_le_mul_left _ h₄)).trans ?_
    rw [(by grind : l + 1 + 1 - 2 = l), sq, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by grind))

private lemma choose_progLength_le (hd : d ∈ dims k m) :
    ((progLength k m d).choose (k - d + 1) : ℝ) ≤
      (m : ℝ) ^ 2 * (progLength k m d - 2).choose (k - d - 1) := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims.1 hd
  rw [(by grind : k - d + 1 = k - d - 1 + 2)]
  exact_mod_cast (choose_add_two_le (progLength k m d) (k - d - 1)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (progLength_le hd1 hdk h) 2))

/-- The quantity `64 * k ^ (3 * (1 + α)) * (4 * k ^ α) ^ (2 * k ^ α)` whose logarithm defines
`lowerError`. -/
private noncomputable def lossBound (k : ℕ) : ℝ :=
  64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)

private lemma lossBound_pos (hk : 1 ≤ k) : 0 < lossBound k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := rpow_pos_of_pos hk0 alpha
  have := rpow_pos_of_pos hk0 (3 * (1 + alpha))
  rw [lossBound]
  positivity

private lemma two_rpow_lowerError (hk : 1 ≤ k) : (2 : ℝ) ^ (lowerError k * k) = lossBound k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by grind : k ≠ 0)
  rw [lowerError, div_mul_cancel₀ _ hk0, ← lossBound,
    rpow_logb (by norm_num) (by norm_num) (lossBound_pos hk)]

private lemma cube_le_rpow (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    (m : ℝ) ^ 3 ≤ (k : ℝ) ^ (3 * (1 + alpha)) := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 3).trans_eq ?_
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg k), mul_comm]
  norm_num

private lemma two_mul_pow_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) : (2 * (d : ℝ)) ^ d ≤ (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha) := by
  have hK := one_le_rpow_alpha hk
  have hdim := dim_le_two_mul_rpow_alpha hm hd
  refine (pow_le_pow_left₀ (by positivity)
    (by linarith : 2 * (d : ℝ) ≤ 4 * (k : ℝ) ^ alpha) d).trans ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith) hdim

private lemma loss_le_lossBound (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) : 64 * (m : ℝ) ^ 3 * (2 * (d : ℝ)) ^ d ≤ lossBound k := by
  have h₁ := cube_le_rpow hm
  have h₂ := two_mul_pow_le hk hm hd
  rw [lossBound]
  gcongr

/-- A term of the main sum is at most `lossBound k` times the term of Theorem 7.1. -/
private lemma term_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha)) (hd : d ∈ dims k m) :
    (n : ℝ) ^ (d + 1) * (progLength k m d).choose (k - d + 1) ≤
      lossBound k * ((n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
        (progLength k m d - 2).choose (k - d - 1)) := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast lt_of_lt_of_le (by grind : 0 < k) (le_of_mem_dims hd)
  obtain ⟨hd1, -⟩ := mem_dims.1 hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (choose_progLength_le hd)
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (d + 1) * (64 * m * (2 * d) ^ d)),
    mul_le_mul_of_nonneg_right (loss_le_lossBound hk hm hd) (by positivity :
      (0 : ℝ) ≤ (n : ℝ) ^ (d + 1) * (progLength k m d - 2).choose (k - d - 1))]

/-- The lower bound of **Theorem 1.1**: for `4 * m ≤ n` and `m ≤ k ^ (1 + α)`,
`|Λ_{n,k,m}| ≥ 2 ^ (-ε(k) * k) * ∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)` with
`ε(k) = lowerError k`. -/
lemma mainSum_le_card_sumsetFamily (hk : 1 ≤ k) (hmn : 4 * m ≤ n)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    2 ^ (-(lowerError k * k)) * (mainSum n k m : ℝ) ≤ #(sumsetFamily n k m) := by
  rw [rpow_neg (by norm_num), two_rpow_lowerError hk, inv_mul_le_iff₀ (lossBound_pos hk)]
  rcases (dims k m).eq_empty_or_nonempty with hempty | ⟨d₀, hd₀⟩
  · simpa [mainSum, hempty] using mul_nonneg (lossBound_pos hk).le (Nat.cast_nonneg _)
  rw [mainSum]
  push_cast
  refine (sum_le_sum fun d hd ↦ term_le hk hm hd).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_div_mul_choose_le_card_sumsetFamily (le_of_mem_dims hd₀) hmn) (lossBound_pos hk).le

end CountingDoubling
