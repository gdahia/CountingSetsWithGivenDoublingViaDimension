/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import CountingSetsWithGivenDoublingViaDimension.FreimanLemma.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Freiman's lemma

A finite set `Z` of rank `r` satisfies `(r + 1) * #Z ≤ #(Z + Z) + (r + 1).choose 2`.

## Main statements

* `affineRank_add_one_mul_card_le`: Freiman's lemma in a real vector space.
* `add_one_mul_card_le_of_le_rank`: Freiman's lemma for finite subsets of `ι → ℤ`.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

private lemma exists_dual_lt_erase {Z : Finset E} (hZ : Z.Nonempty) :
    ∃ v ∈ Z, ∃ f₀ : Module.Dual ℝ E, ∀ z ∈ Z.erase v, f₀ z < f₀ v := by
  obtain ⟨f, hf⟩ := exists_dual_injOn Z
  obtain ⟨v, hv, hmax⟩ := Z.exists_max_image f hZ
  refine ⟨v, hv, f, ?_⟩
  intro z hz
  refine lt_of_le_of_ne (hmax z (mem_of_mem_erase hz)) ?_
  intro h
  exact ne_of_mem_erase hz (hf (mem_of_mem_erase hz) hv h)

omit [AddCommGroup E] [Module ℝ E] in
private lemma coe_eq_insert_coe_erase {Z : Finset E} {v : E} (hv : v ∈ Z) :
    (Z : Set E) = insert v (Z.erase v : Set E) := by
  rw [← coe_insert, insert_erase hv]

private lemma exists_erase_cases {Z : Finset E} (hZ : Z.Nonempty) :
    ∃ v ∈ Z,
      (affineRank (Z.erase v : Set E) = affineRank (Z : Set E) ∧ ∃ U ⊆ Z,
        affineRank (Z : Set E) + 1 ≤ #U ∧ ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v) ∨
      (affineRank (Z : Set E) = affineRank (Z.erase v : Set E) + 1 ∧
        ∀ u ∈ Z, v + u ∉ Z.erase v + Z.erase v) := by
  obtain ⟨v, hv, f₀, h₀⟩ := exists_dual_lt_erase hZ
  have hcoe := coe_eq_insert_coe_erase hv
  refine ⟨v, hv, ?_⟩
  by_cases hspan : v ∈ affineSpan ℝ (Z.erase v : Set E) ∨ Z.erase v = ∅
  · have hrank : affineRank (Z.erase v : Set E) = affineRank (Z : Set E) := by
      obtain h | h := hspan
      · rw [hcoe, affineRank_insert_of_mem h]
      · rw [hcoe, h]
        simp
    obtain ⟨U, hU, hcard, hadd⟩ := exists_forall_add_notMem_add hv h₀
    exact Or.inl ⟨hrank, U, hU, hrank ▸ hcard, hadd⟩
  · rw [not_or, ← ne_eq, ne_empty_iff_nonempty] at hspan
    obtain ⟨hspan, hne⟩ := hspan
    refine Or.inr ⟨?_, fun _ ↦ add_notMem_add_of_notMem_affineSpan hspan⟩
    rw [hcoe, affineRank_insert_of_notMem (finite_toSet _) (coe_nonempty.2 hne) hspan]

omit [Module ℝ E] in
private lemma card_add_erase_add_card_le {Z U : Finset E} {v : E} (hv : v ∈ Z) (hU : U ⊆ Z)
    (h : ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v) :
    #(Z.erase v + Z.erase v) + #U ≤ #(Z + Z) := by
  have hdisj : Disjoint (Z.erase v + Z.erase v) (U.image (v + ·)) := by
    rw [disjoint_right]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact h u hu
  have hsub : (Z.erase v + Z.erase v) ∪ U.image (v + ·) ⊆ Z + Z := by
    refine union_subset (add_subset_add (erase_subset _ _) (erase_subset _ _)) ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact add_mem_add hv (hU hu)
  rw [← card_image_of_injective U (add_right_injective v), ← card_union_of_disjoint hdisj]
  exact card_le_card hsub

private lemma choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]

/-- **Freiman's lemma**. -/
lemma affineRank_add_one_mul_card_le (Z : Finset E) :
    (affineRank (Z : Set E) + 1) * #Z ≤ #(Z + Z) + (affineRank (Z : Set E) + 1).choose 2 := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp
    obtain ⟨v, hv, ⟨hrank, U, hU, hcard, hadd⟩ | ⟨hrank, hadd⟩⟩ := exists_erase_cases hZ
    · have h := ih _ (erase_ssubset hv)
      rw [hrank] at h
      rw [← card_erase_add_one hv]
      linarith [card_add_erase_add_card_le hv hU hadd]
    · have hA := card_add_erase_add_card_le hv Subset.rfl hadd
      rw [← card_erase_add_one hv] at hA ⊢
      rw [hrank, choose_two_succ]
      linarith [ih _ (erase_ssubset hv)]

private lemma mul_add_choose_le {r ρ n : ℕ} (hr : r ≤ ρ) (hn : ρ + 1 ≤ n) :
    (r + 1) * n + (ρ + 1).choose 2 ≤ (ρ + 1) * n + (r + 1).choose 2 := by
  induction ρ, hr using Nat.le_induction with
  | base => rfl
  | succ ρ hr ih =>
    rw [choose_two_succ (ρ + 1)]
    linarith [ih (by grind)]

/-- Freiman's lemma for a lower bound on the rank. -/
private lemma add_one_mul_card_le_of_le_affineRank {Z : Finset E} {r : ℕ}
    (hr : r ≤ affineRank (Z : Set E)) : (r + 1) * #Z ≤ #(Z + Z) + (r + 1).choose 2 := by
  obtain rfl | hZ := Z.eq_empty_or_nonempty
  · simp
  linarith [affineRank_add_one_mul_card_le Z, mul_add_choose_le hr (affineRank_add_one_le_card hZ)]

variable {ι : Type*} [DecidableEq (ι → ℤ)]

/-- Freiman's lemma for finite subsets of `ι → ℤ`. -/
lemma add_one_mul_card_le_of_le_rank {X : Finset (ι → ℤ)} {r : ℕ} (hr : r ≤ rank X) :
    (r + 1) * #X ≤ #(X + X) + (r + 1).choose 2 := by
  classical
  have h := add_one_mul_card_le_of_le_affineRank (Z := X.image (toReal ι)) (r := r)
    (by rwa [coe_image])
  rwa [← image_add, card_image_of_injective _ toReal_injective,
    card_image_of_injective _ toReal_injective] at h

end CountingDoubling
