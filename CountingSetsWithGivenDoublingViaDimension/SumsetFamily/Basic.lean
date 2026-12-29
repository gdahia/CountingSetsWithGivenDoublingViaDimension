/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma

/-!
# Sets with a given size and a small sumset

The family counted by Theorem 1.1 of the paper, and the sum that counts it up to a small factor.

## Main definitions

* `sumsetFamily n k m`: the `k`-subsets `A` of `Icc 1 n` with `#(A + A) ≤ m`, written `Λ_{n,k,m}`
  in the paper.
* `progLength k m d`: the length `λ_{k,m}(d)` of the progression in the extremal construction.
* `dims k m`: the dimensions `d` allowed by Freiman's lemma.
* `mainSum n k m`: the sum of `n ^ (d + 1) * (progLength k m d).choose (k - d + 1)` over the allowed
  dimensions.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- The `k`-subsets `A` of `Icc 1 n` with `#(A + A) ≤ m`. -/
def sumsetFamily (n k m : ℕ) : Finset (Finset ℕ) :=
  {A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m}

/-- The length of the progression in the extremal construction of dimension `d`. The subtractions do
not truncate when `1 ≤ d` and `(d + 1) * k ≤ m + (d + 1).choose 2`. -/
def progLength (k m d : ℕ) : ℕ :=
  (m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d

/-- The `d ∈ Icc 1 (k - 1)` with `(d + 1) * k ≤ m + (d + 1).choose 2`. -/
def dims (k m : ℕ) : Finset ℕ :=
  {d ∈ Icc 1 (k - 1) | (d + 1) * k ≤ m + (d + 1).choose 2}

/-- The sum of `n ^ (d + 1) * (progLength k m d).choose (k - d + 1)` over `d ∈ dims k m`. -/
def mainSum (n k m : ℕ) : ℕ :=
  ∑ d ∈ dims k m, n ^ (d + 1) * (progLength k m d).choose (k - d + 1)

lemma mem_dims {k m d : ℕ} :
    d ∈ dims k m ↔ 1 ≤ d ∧ d + 1 ≤ k ∧ (d + 1) * k ≤ m + (d + 1).choose 2 := by
  rw [dims, mem_filter, mem_Icc]
  grind

end CountingDoubling
