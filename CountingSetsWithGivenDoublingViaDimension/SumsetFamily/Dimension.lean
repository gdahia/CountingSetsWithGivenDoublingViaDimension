/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# Dimension and doubling

Lemma 3.4 of the paper bounds the dimensions allowed by Freiman's lemma, that is, the `d ≤ k - 1`
with `(d + 1) * k ≤ m + (d + 1).choose 2`, in terms of the doubling `m / k`.

## Main statements

* `dim_le_two_mul_doubling`: `d ≤ 2 * (m / k) - 2`.
* `dim_le_doubling_add`: `d ≤ m / k - 1 + 2 * (m / k) ^ 2 / k`.
* `dim_le_doubling`: `d ≤ m / k` if `(m / k) ^ 2 ≤ k / 2`.
-/

public section

namespace CountingDoubling

variable {k m d : ℕ}

lemma two_mul_choose_two (d : ℕ) : 2 * (d + 1).choose 2 = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    linarith

private lemma add_two_mul_le (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    (d + 2) * k ≤ 2 * m := by
  linarith [two_mul_choose_two d, Nat.mul_le_mul_left d hdk]

private lemma cast_pos_of_succ_le (hdk : d + 1 ≤ k) : (0 : ℝ) < k := by
  exact_mod_cast (Nat.succ_pos d).trans_le hdk

private lemma add_two_le_two_mul_div (hdk : d + 1 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) : (d : ℝ) + 2 ≤ 2 * (m / k) := by
  rw [← mul_div_assoc, le_div_iff₀ (cast_pos_of_succ_le hdk)]
  exact_mod_cast add_two_mul_le hdk h

/-- **Lemma 3.4**, first bound. -/
lemma dim_le_two_mul_doubling (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    d ≤ 2 * (m / k : ℝ) - 2 := by
  linarith [add_two_le_two_mul_div hdk h]

private lemma succ_mul_le_doubling (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    (d + 1) * k ≤ m / k * k + 2 * (m / k : ℝ) ^ 2 := by
  have h1 := add_two_le_two_mul_div hdk h
  have h2 : 2 * (((d : ℝ) + 1) * k) ≤ 2 * m + d * (d + 1) := by
    exact_mod_cast (by linarith [two_mul_choose_two d] :
      2 * ((d + 1) * k) ≤ 2 * m + d * (d + 1))
  have hm : (m : ℝ) = m / k * k := by field_simp [(cast_pos_of_succ_le hdk).ne']
  nlinarith [mul_le_mul h1 (by linarith : (d : ℝ) + 1 ≤ 2 * (m / k) - 1) (by positivity)
    (by positivity), d.cast_nonneg (α := ℝ)]

/-- **Lemma 3.4**, second bound. -/
lemma dim_le_doubling_add (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    d ≤ m / k - 1 + 2 * (m / k : ℝ) ^ 2 / k := by
  have hk := cast_pos_of_succ_le hdk
  have h1 := (le_div_iff₀ hk).2 (succ_mul_le_doubling hdk h)
  rw [add_div, mul_div_cancel_right₀ _ hk.ne'] at h1
  linarith

/-- **Lemma 3.4**: if `(m / k) ^ 2 ≤ k / 2`, then `d ≤ m / k`. -/
lemma dim_le_doubling (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2)
    (hσ : (m / k : ℝ) ^ 2 ≤ k / 2) : d ≤ (m / k : ℝ) := by
  have h1 : 2 * (m / k : ℝ) ^ 2 / k ≤ 1 := by
    rw [div_le_one (cast_pos_of_succ_le hdk)]
    linarith
  linarith [dim_le_doubling_add hdk h]

/-- A dimension allowed by Freiman's lemma forces `3 * k ≤ 2 * m`. -/
lemma three_mul_le_two_mul (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) : 3 * k ≤ 2 * m :=
  (Nat.mul_le_mul_right k (by grind)).trans (add_two_mul_le hdk h)

end CountingDoubling
