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

/-!
# The family `Λ_{n,k,m}` and the main term

* `sumsetFamily n k m`: the `k`-subsets `A` of `{1, …, n}` with `|A + A| ≤ m`.
* `progLength k m d`: the length `λ_{k,m}(d)` of the progression in the extremal construction.
* `dims k m`: the dimensions `d` allowed by Freiman's lemma.
* `mainSum n k m`: the sum `∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- `Λ_{n,k,m}`: the `k`-subsets `A` of `{1, …, n}` with `|A + A| ≤ m`. -/
def sumsetFamily (n k m : ℕ) : Finset (Finset ℕ) :=
  {A ∈ (Icc 1 n).powersetCard k | #(A + A) ≤ m}

/-- `λ_{k,m}(d) = ⌊(m - (d - 1) * k + (d + 1).choose 2) / 2⌋ - d + 1`. The subtractions do not
truncate when `1 ≤ d` and `(d + 1) * k ≤ m + (d + 1).choose 2`. -/
def progLength (k m d : ℕ) : ℕ :=
  (m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 - d

/-- The `d` in `{1, …, k - 1}` with `(d + 1) * k - (d + 1).choose 2 ≤ m`. -/
def dims (k m : ℕ) : Finset ℕ :=
  {d ∈ Icc 1 (k - 1) | (d + 1) * k ≤ m + (d + 1).choose 2}

/-- The main term `∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)`. -/
def mainSum (n k m : ℕ) : ℕ :=
  ∑ d ∈ dims k m, n ^ (d + 1) * (progLength k m d).choose (k - d + 1)

end CountingDoubling
