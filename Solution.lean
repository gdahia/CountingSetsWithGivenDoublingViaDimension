/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import CountingSetsWithGivenDoublingViaDimension.Main.Parameters
public import CountingSetsWithGivenDoublingViaDimension.Rank
public import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CountingSetsWithGivenDoublingViaDimension.LowerBound
import CountingSetsWithGivenDoublingViaDimension.Main.Theorem
import Mathlib.Algebra.Order.Algebra

/-!
# Counting sets with given doubling via dimension: proofs

Proofs of the statements of `Challenge.lean` from the library. The definitions the statements
use are those of `Defs.lean` and `Rank.lean`, and the constants those of `Main/Parameters.lean`
and `Translates/FewTranslates.lean`.
-/

public section

open Filter Finset Real Topology
open scoped Pointwise

namespace CountingDoubling

theorem exists_card_sumsetFamily_bounds :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n k m : ℕ, 2 ≤ k → 4 * m ≤ n → (m : ℝ) ≤ k ^ (1 + alpha) →
        2 ^ (-(ε k * k)) * (mainSum n k m : ℝ) ≤ #(sumsetFamily n k m) ∧
          (#(sumsetFamily n k m) : ℝ) ≤ 2 ^ (ε k * k) * mainSum n k m := by
  refine ⟨mainError, tendsto_mainError, ?_⟩
  intro n k m hk hmn hm
  exact card_sumsetFamily_bounds hk hmn hm

theorem exists_card_add_ge_of_rank {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ rank X) (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ fewTranslatesConst * r ^ fewTranslatesExp :=
  exists_subset_card_add_ge_of_threshold_lt hr hγ hrank hX

theorem exists_le_card_of_robust_rank {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (d r : ℕ) (δ : ℝ) (X Y : Finset (Fin d → ℤ)), 1 ≤ r → 0 < δ → δ < γ →
        40 * (r + 1) ^ 2 / γ ≤ #X → (∀ X' ⊆ X, (1 - δ) * #X ≤ #X' → r ≤ rank X') →
        #{p ∈ X ×ˢ X | p.1 + p.2 ∉ Y} ≤ c₀ * δ / r ^ fewTranslatesExp * #X ^ 2 →
        (1 - γ) * (r + 1) * #X ≤ #Y := by
  refine ⟨supsatConst γ, supsatConst_pos hγ, ?_⟩
  intro _ _ _ _ _ hr hδ hδγ hX hrob hmiss
  exact le_card_of_hasRobustRank hγ hγ' hδ hδγ hr hX hrob hmiss

theorem sum_le_card_sumsetFamily {n k m : ℕ} (hkm : k ≤ m) (hmn : 4 * m ≤ n) :
    ∑ d ∈ dims k m, (n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
      (progLength k m d - 2).choose (k - d - 1) ≤ #(sumsetFamily n k m) :=
  sum_div_mul_choose_le_card_sumsetFamily hkm hmn

end CountingDoubling
