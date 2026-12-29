/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Lemma

/-!
# Towers of twos

The tower of twos of a given height, and the iterated logarithm, the largest height of a tower that
is at most a given number.

## Main definitions

* `CountingDoubling.tower h`: the tower of twos of height `h`.
* `CountingDoubling.logStar k`: the largest `h` with `tower h ≤ k`.
-/

public section

namespace CountingDoubling

/-- The tower of twos of height `h`. -/
@[expose] def tower (h : ℕ) : ℕ :=
  (2 ^ ·)^[h] 1

/-- The largest `h` with `tower h ≤ k`. -/
@[expose] def logStar (k : ℕ) : ℕ :=
  Nat.findGreatest (fun h ↦ tower h ≤ k) k

lemma tower_succ (h : ℕ) : tower (h + 1) = 2 ^ tower h :=
  Function.iterate_succ_apply' _ _ _

lemma lt_tower (h : ℕ) : h < tower h := by
  induction h with
  | zero => exact Nat.one_pos
  | succ h ih =>
    rw [tower_succ]
    exact (Nat.succ_le_of_lt ih).trans_lt Nat.lt_two_pow_self

lemma tower_mono : Monotone tower := by
  apply monotone_nat_of_le_succ
  intro h
  rw [tower_succ]
  exact Nat.lt_two_pow_self.le

lemma le_logStar {h k : ℕ} (hk : tower h ≤ k) : h ≤ logStar k :=
  Nat.le_findGreatest ((lt_tower h).le.trans hk) hk

lemma logStar_le (k : ℕ) : logStar k ≤ k :=
  Nat.findGreatest_le k

lemma tower_logStar_le {k : ℕ} (hk : 1 ≤ k) : tower (logStar k) ≤ k :=
  Nat.findGreatest_spec (P := fun h ↦ tower h ≤ k) (Nat.zero_le k) hk

private lemma sixteen_mul_le_two_pow {n : ℕ} (hn : 7 ≤ n) : 16 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => grind
  | succ n hn ih =>
    rw [pow_succ]
    grind

private lemma seven_le_tower {h : ℕ} (hh : 3 ≤ h) : 7 ≤ tower h :=
  (by simp [tower] : 7 ≤ tower 3).trans (tower_mono hh)

lemma sixteen_mul_tower_le {h : ℕ} (hh : 3 ≤ h) : 16 * tower h ≤ tower (h + 1) := by
  rw [tower_succ]
  exact sixteen_mul_le_two_pow (seven_le_tower hh)

lemma tower_succ_pow_le {h : ℕ} (hh : 3 ≤ h) : tower (h + 1) ^ 16 ≤ tower (h + 2) := by
  rw [tower_succ (h + 1), tower_succ h, ← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right Nat.two_pos (sixteen_mul_le_two_pow (seven_le_tower hh))

end CountingDoubling
