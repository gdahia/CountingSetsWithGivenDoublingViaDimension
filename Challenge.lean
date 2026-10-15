/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.Basic

/-!
# Counting sets with given doubling via dimension: statements

The main results of Campos, Dahia and Marciano, *Counting sets with given doubling via
dimension*, arXiv:2609.05384, in terms of Mathlib and the definitions below.

* `exists_card_sumsetFamily_bounds`: Theorem 1.1, the number of `k`-subsets `A` of `{1, …, n}`
  with `|A + A| ≤ m`, up to a factor `2 ^ o(k)`.
* `exists_card_add_ge_of_rank`: Theorem 1.2, Freiman's lemma via few translates.
* `exists_le_card_of_robust_rank`: Theorem 2.4, supersaturation.
* `sum_le_card_sumsetFamily`: Theorem 7.1, the lower bound construction.

The statements have no hypotheses beyond those of the paper. The exponent `α` and the constants
of Theorem 1.2 are explicit definitions; the error `ε(k)` and the constant `c₀` of Theorem 2.4
remain existential.
-/

@[expose] public section

open Filter Finset Real Topology
open scoped Pointwise

namespace CountingDoubling

universe u

/-! ### Definitions -/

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

/-- The dimension of the affine span of `s`. -/
noncomputable def affineRank {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ s)

/-- The coordinatewise inclusion `ℤ^ι → ℝ^ι`. -/
def toReal (ι : Type u) : (ι → ℤ) →+ (ι → ℝ) :=
  (Int.castAddHom ℝ).compLeft ι

/-- The rank of a finite subset of `ℤ^ι`: the dimension of its real affine span. -/
noncomputable def rank {ι : Type u} (X : Finset (ι → ℤ)) : ℕ :=
  affineRank (toReal ι '' (X : Set (ι → ℤ)))

/-! ### Constants -/

/-- The exponent `α` of Theorem 1.1. -/
noncomputable def alpha : ℝ := 1 / 2000

/-- Theorem 1.2 needs `γ > fewTranslatesThreshold * log (2 * r) / r`. -/
def fewTranslatesThreshold : ℝ := 4000

/-- The set of translates in Theorem 1.2 has at most
`fewTranslatesConst * r ^ fewTranslatesExp` elements. -/
def fewTranslatesConst : ℝ := 12 * 28 ^ 204

/-- The exponent of `r` in the bound on the number of translates in Theorem 1.2. -/
def fewTranslatesExp : ℕ := 206

/-! ### Statements -/

/-- **Theorem 1.1**. There is `ε(k) → 0` such that for `k ≥ 2`, `m ≤ n / 4` and
`m ≤ k ^ (1 + α)` with `α = 1 / 2000`, the number of `k`-subsets `A` of `{1, …, n}` with
`|A + A| ≤ m` is within a factor `2 ^ (ε(k) * k)` of
`∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)`, the sum being over the
`d ∈ {1, …, k - 1}` with `(d + 1) * k - (d + 1).choose 2 ≤ m`. -/
theorem exists_card_sumsetFamily_bounds :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n k m : ℕ, 2 ≤ k → 4 * m ≤ n → (m : ℝ) ≤ k ^ (1 + alpha) →
        2 ^ (-(ε k * k)) * (mainSum n k m : ℝ) ≤ #(sumsetFamily n k m) ∧
          (#(sumsetFamily n k m) : ℝ) ≤ 2 ^ (ε k * k) * mainSum n k m := by
  sorry

/-- **Theorem 1.2** (Freiman's lemma via few translates). If `γ > 4000 * log (2 * r) / r` and
`X ⊆ ℤ^d` has rank at least `r ≥ 1` and `|X| ≥ r / (2 * γ)`, then some `T ⊆ X` with
`|T| ≤ 12 * 28 ^ 204 * r ^ 206` has `|X + T| ≥ (1 - γ) * (r + 1) * |X|`. -/
theorem exists_card_add_ge_of_rank {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ rank X) (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ fewTranslatesConst * r ^ fewTranslatesExp := by
  sorry

/-- **Theorem 2.4** (supersaturation). For each `0 < γ < 1 / 2` there is `c₀ > 0` such that the
following holds for `r ≥ 1` and `0 < δ < γ`. Let `X ⊆ ℤ^d` have at least `40 * (r + 1) ^ 2 / γ`
elements and `δ`-robust rank `r`: every subset of `X` of size at least `(1 - δ) * |X|` has rank
at least `r`. If at most `c₀ * δ * r ^ (-206) * |X| ^ 2` pairs of elements of `X` have their sum
outside `Y`, then `|Y| ≥ (1 - γ) * (r + 1) * |X|`. -/
theorem exists_le_card_of_robust_rank {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (d r : ℕ) (δ : ℝ) (X Y : Finset (Fin d → ℤ)), 1 ≤ r → 0 < δ → δ < γ →
        40 * (r + 1) ^ 2 / γ ≤ #X → (∀ X' ⊆ X, (1 - δ) * #X ≤ #X' → r ≤ rank X') →
        #{p ∈ X ×ˢ X | p.1 + p.2 ∉ Y} ≤ c₀ * δ / r ^ fewTranslatesExp * #X ^ 2 →
        (1 - γ) * (r + 1) * #X ≤ #Y := by
  sorry

/-- **Theorem 7.1** (lower bound). If `k ≤ m ≤ n / 4` then
`|Λ_{n,k,m}| ≥ ∑ d, n ^ (d + 1) / (64 * m * (2 * d) ^ d) * (λ_{k,m}(d) - 2).choose (k - d - 1)`. -/
theorem sum_le_card_sumsetFamily {n k m : ℕ} (hkm : k ≤ m) (hmn : 4 * m ≤ n) :
    ∑ d ∈ dims k m, (n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
      (progLength k m d - 2).choose (k - d - 1) ≤ #(sumsetFamily n k m) := by
  sorry

end CountingDoubling
