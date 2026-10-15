/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
import CountingSetsWithGivenDoublingViaDimension.Freiman.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Freiman's lemma

A finite set `Z` of rank `r` has `|Z + Z| ≥ (r + 1) * |Z| - (r + 1).choose 2`. The weighted form
bounds a sum over `Z + Z` from below and is the induction behind Proposition 5.3 of the paper.

## Main statements

* `affineRank_add_one_mul_card_le`, `add_one_mul_card_le_of_le_affineRank`: Freiman's lemma in a
  real vector space.
* `affineRank_add_one_mul_sum_le`: the weighted form.
* `add_one_mul_card_le_of_le_rank`: Freiman's lemma for subsets of `ℤ^ι`.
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
  · rw [not_or, ← ne_eq, ← nonempty_iff_ne_empty] at hspan
    obtain ⟨hspan, hne⟩ := hspan
    refine Or.inr ⟨?_, forall_add_notMem_add_of_notMem_affineSpan hspan⟩
    rw [hcoe, affineRank_insert_of_notMem (finite_toSet _) (coe_nonempty.2 hne) hspan]

omit [Module ℝ E] in
private lemma sum_add_erase_add_sum_le {Z U : Finset E} {v : E} (g : E → ℕ) (hv : v ∈ Z)
    (hU : U ⊆ Z) (h : ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v) :
    ∑ s ∈ Z.erase v + Z.erase v, g s + ∑ u ∈ U, g (v + u) ≤ ∑ s ∈ Z + Z, g s := by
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
  rw [← sum_image (add_right_injective v).injOn, ← sum_union hdisj]
  exact sum_le_sum_of_subset hsub

omit [Module ℝ E] in
private lemma card_add_erase_add_card_le {Z U : Finset E} {v : E} (hv : v ∈ Z) (hU : U ⊆ Z)
    (h : ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v) :
    #(Z.erase v + Z.erase v) + #U ≤ #(Z + Z) := by
  simpa using sum_add_erase_add_sum_le (fun _ ↦ 1) hv hU h

private lemma choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]

/-- **Freiman's lemma**. -/
theorem affineRank_add_one_mul_card_le (Z : Finset E) :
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
lemma add_one_mul_card_le_of_le_affineRank {Z : Finset E} {r : ℕ}
    (hr : r ≤ affineRank (Z : Set E)) : (r + 1) * #Z ≤ #(Z + Z) + (r + 1).choose 2 := by
  obtain rfl | hZ := Z.eq_empty_or_nonempty
  · simp
  linarith [affineRank_add_one_mul_card_le Z, mul_add_choose_le hr (affineRank_add_one_le_card hZ)]

omit [Module ℝ E] [DecidableEq E] in
private lemma card_mul_le_sum_add {Z U : Finset E} {v : E} {w g : E → ℕ} (hv : v ∈ Z)
    (hU : U ⊆ Z) (hw : ∀ z ∈ Z, 1 ≤ w z)
    (hg : ∀ x ∈ Z, ∀ y ∈ Z, w x + w y ≤ g (x + y) + 1) :
    #U * w v ≤ ∑ u ∈ U, g (v + u) := by
  rw [← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ ?_
  intro u hu
  grind [hg v hv u (hU hu), hw u (hU hu)]

omit [Module ℝ E] [DecidableEq E] in
private lemma sum_add_card_mul_le {Z : Finset E} {v : E} {w g : E → ℕ} (hv : v ∈ Z)
    (hg : ∀ x ∈ Z, ∀ y ∈ Z, w x + w y ≤ g (x + y) + 1) :
    ∑ z ∈ Z, w z + #Z * w v ≤ ∑ u ∈ Z, g (v + u) + #Z := by
  have h : ∑ u ∈ Z, (w v + w u) ≤ ∑ u ∈ Z, (g (v + u) + 1) :=
    sum_le_sum fun u hu ↦ hg v hv u hu
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  grind

private lemma mul_sum_le_of_affineRank_erase_eq {Z U : Finset E} {v : E} {w g : E → ℕ}
    (hv : v ∈ Z) (hU : U ⊆ Z) (hw : ∀ z ∈ Z, 1 ≤ w z)
    (hg : ∀ x ∈ Z, ∀ y ∈ Z, w x + w y ≤ g (x + y) + 1)
    (hcard : affineRank (Z : Set E) + 1 ≤ #U) (hadd : ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v)
    (ih : (affineRank (Z : Set E) + 1) * ∑ z ∈ Z.erase v, w z ≤
      ∑ s ∈ Z.erase v + Z.erase v, g s + (#(Z.erase v) + 1).choose 2) :
    (affineRank (Z : Set E) + 1) * ∑ z ∈ Z, w z ≤ ∑ s ∈ Z + Z, g s + (#Z + 1).choose 2 := by
  rw [← add_sum_erase Z w hv, ← card_erase_add_one hv, choose_two_succ (#(Z.erase v) + 1)]
  linarith [sum_add_erase_add_sum_le g hv hU hadd, card_mul_le_sum_add hv hU hw hg,
    Nat.mul_le_mul_right (w v) hcard]

private lemma mul_sum_le_of_affineRank_erase_succ {Z : Finset E} {v : E} {w g : E → ℕ}
    (hv : v ∈ Z) (hg : ∀ x ∈ Z, ∀ y ∈ Z, w x + w y ≤ g (x + y) + 1)
    (hrank : affineRank (Z : Set E) = affineRank (Z.erase v : Set E) + 1)
    (hadd : ∀ u ∈ Z, v + u ∉ Z.erase v + Z.erase v)
    (ih : (affineRank (Z.erase v : Set E) + 1) * ∑ z ∈ Z.erase v, w z ≤
      ∑ s ∈ Z.erase v + Z.erase v, g s + (#(Z.erase v) + 1).choose 2) :
    (affineRank (Z : Set E) + 1) * ∑ z ∈ Z, w z ≤ ∑ s ∈ Z + Z, g s + (#Z + 1).choose 2 := by
  have hS := sum_add_card_mul_le hv hg
  have hρ := affineRank_add_one_le_card (⟨v, hv⟩ : Z.Nonempty)
  rw [hrank] at hρ
  rw [card_erase_add_one hv] at ih
  rw [← add_sum_erase Z w hv] at hS ⊢
  rw [hrank, choose_two_succ]
  linarith [sum_add_erase_add_sum_le g hv Subset.rfl hadd,
    Nat.mul_le_mul_right (w v) (Nat.le_of_succ_le hρ)]

/-- Weighted Freiman's lemma: if `w` is positive on `Z` and `g (x + y) ≥ w x + w y - 1` for
`x, y ∈ Z`, then `∑ s ∈ Z + Z, g s ≥ (rank Z + 1) * ∑ z ∈ Z, w z - (|Z| + 1).choose 2`. -/
theorem affineRank_add_one_mul_sum_le (Z : Finset E) (w g : E → ℕ) (hw : ∀ z ∈ Z, 1 ≤ w z)
    (hg : ∀ x ∈ Z, ∀ y ∈ Z, w x + w y ≤ g (x + y) + 1) :
    (affineRank (Z : Set E) + 1) * ∑ z ∈ Z, w z ≤ ∑ s ∈ Z + Z, g s + (#Z + 1).choose 2 := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp
    obtain ⟨v, hv, ⟨hrank, U, hU, hcard, hadd⟩ | ⟨hrank, hadd⟩⟩ := exists_erase_cases hZ
    all_goals
      have h := ih _ (erase_ssubset hv) (fun z hz ↦ hw z (mem_of_mem_erase hz))
        fun x hx y hy ↦ hg x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    · rw [hrank] at h
      exact mul_sum_le_of_affineRank_erase_eq hv hU hw hg hcard hadd h
    · exact mul_sum_le_of_affineRank_erase_succ hv hg hrank hadd h

variable {ι : Type*} [DecidableEq (ι → ℤ)]

/-- Freiman's lemma for subsets of `ℤ^ι`. -/
theorem add_one_mul_card_le_of_le_rank (X : Finset (ι → ℤ)) {r : ℕ} (hr : r ≤ rank X) :
    (r + 1) * #X ≤ #(X + X) + (r + 1).choose 2 := by
  classical
  have h := add_one_mul_card_le_of_le_affineRank (Z := X.image (toReal ι)) (r := r)
    (by rwa [coe_image])
  rwa [← image_add, card_image_of_injective _ toReal_injective,
    card_image_of_injective _ toReal_injective] at h

end CountingDoubling
