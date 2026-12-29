/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import PFR.WeakPFR

/-!
# The weak polynomial Freiman–Ruzsa theorem

A finite `X : Finset (Fin d → ℤ)` with `#(X + X) ≤ K * #X` has a large subset of rank at most a
constant multiple of `log K`. This is Theorem 1.3 of Gowers, Green, Manners and Tao, *On a
conjecture of Marton*, proved in the `PFR` project and restated here for `rank`.

## Main statements

* `exists_subset_rank_le_log`: there is `X₀ ⊆ X` with `K ^ (-34) * #X ≤ #X₀` and
  `rank X₀ ≤ 80 / log 2 * log K`.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

private lemma toReal_mem_span_range {ι : Type*} {n : ℕ} {L : Submodule ℤ (ι → ℤ)}
    (b : Module.Basis (Fin n) ℤ L) (x : L) :
    toReal ι x ∈ Submodule.span ℝ (Set.range fun i ↦ toReal ι (b i)) := by
  have h := congrArg (fun y : L ↦ toReal ι y) (b.sum_repr x)
  simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_zsmul] at h
  rw [← h]
  apply Submodule.sum_mem
  intro i _
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _

private lemma finrank_span_toReal_image_le {ι : Type*} [Finite ι] (S : Set (ι → ℤ)) :
    Module.finrank ℝ (Submodule.span ℝ (toReal ι '' S)) ≤
      Module.finrank ℤ (Submodule.span ℤ S) := by
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  have hle : Submodule.span ℝ (toReal ι '' S) ≤
      Submodule.span ℝ (Set.range fun i ↦ toReal ι (b i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact toReal_mem_span_range b ⟨s, Submodule.subset_span hs⟩
  grw [Submodule.finrank_mono hle]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin _)

private lemma affineRank_toReal_image_le {ι : Type*} [Finite ι] (S : Set (ι → ℤ)) :
    affineRank (toReal ι '' S) ≤ AffineSpace.finrank ℤ S := by
  have h : (toReal ι '' S) -ᵥ (toReal ι '' S) = toReal ι '' (S -ᵥ S) :=
    (Set.image_sub (toReal ι)).symm
  rw [affineRank, AffineSpace.finrank, vectorSpan_def, vectorSpan_def, h]
  exact finrank_span_toReal_image_le _

/-- The weak polynomial Freiman–Ruzsa theorem over the integers, with the constants `34` and
`80 / log 2` of the `PFR` project. -/
lemma exists_subset_rank_le_log {d : ℕ} {X : Finset (Fin d → ℤ)} (hX : X.Nonempty) {K : ℝ}
    (hK : #(X + X) ≤ K * #X) :
    ∃ X₀ ⊆ X, K ^ (-34 : ℝ) * #X ≤ #X₀ ∧ rank X₀ ≤ 80 / Real.log 2 * Real.log K := by
  classical
  obtain ⟨A', hA', hcard, hdim⟩ := weak_PFR_int_sumset (A := (X : Set (Fin d → ℤ)))
    X.finite_toSet (by simpa using hX) (K := K) (by simpa [← coe_add] using hK)
  have hcoe : ((X.filter (· ∈ A') : Finset _) : Set (Fin d → ℤ)) = A' := by
    ext x
    simpa using fun hx ↦ hA' hx
  refine ⟨X.filter (· ∈ A'), filter_subset _ _, ?_, ?_⟩
  · rw [← hcoe, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at hcard
    simpa using hcard
  · grw [← hdim]
    rw [rank, hcoe]
    exact_mod_cast affineRank_toReal_image_le A'

end CountingDoubling
