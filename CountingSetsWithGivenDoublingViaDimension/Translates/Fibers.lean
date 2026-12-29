/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import CountingSetsWithGivenDoublingViaDimension.FreimanLemma.Basic
import CountingSetsWithGivenDoublingViaDimension.Translates.ThreeTranslates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Sumsets and fibers of a projection

For an additive map `π : G →+ V` and `X : Finset G`, the fibers of `X` are the sets
`{x ∈ X | π x = z}`. Sums of the fibers over `x` and `y` lie over `x + y`, so `#(X + T)` is bounded
below fiber by fiber. In the paper `π` is the projection of `Fin d → ℤ` along a subspace `W` of
`Fin d → ℝ`, and `X.image π` is the set `Z(X, W)`.

## Main definitions

* `fiber π X z`: the fiber of `X` over `z`.
* `fiberPairs π X z`: the pairs of points of `X.image π` with sum `z`, the larger fiber first.

## Main statements

* `exists_card_add_ge_of_ker`: Proposition 5.3 of the paper.
* `sum_sup_card_fiber_add_le`: Proposition 5.5 of the paper.
* `exists_card_add_ge_of_many_fibers`: many translates from distinct fibers, the argument of
  Proposition 4.2 of Campos, Dahia and Marciano, *On the independence number of sparser random
  Cayley graphs*.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

section Fiber

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [DecidableEq V] {π : G →+ V}
  {X : Finset G}

/-- The fiber of `X` over `z`. -/
def fiber (π : G →+ V) (X : Finset G) (z : V) : Finset G :=
  {x ∈ X | π x = z}

lemma mem_fiber {z : V} {x : G} : x ∈ fiber π X z ↔ x ∈ X ∧ π x = z :=
  mem_filter

private lemma fiber_subset (π : G →+ V) (X : Finset G) (z : V) : fiber π X z ⊆ X :=
  filter_subset _ _

private lemma fiber_nonempty_iff {z : V} : (fiber π X z).Nonempty ↔ z ∈ X.image π := by
  simp [Finset.Nonempty, mem_fiber]

private lemma sum_card_fiber_of_subset {S : Finset V} (hS : X.image π ⊆ S) :
    ∑ z ∈ S, #(fiber π X z) = #X :=
  (card_eq_sum_card_fiberwise fun _ hx ↦ hS (mem_image_of_mem _ hx)).symm

private lemma exists_subset_card_eq_injOn {N : ℕ} (hN : N ≤ #(X.image π)) :
    ∃ T ⊆ X, #T = N ∧ Set.InjOn π T := by
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hN
  obtain ⟨T, hTX, hinj, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (X : Set G) S
    fun z hz ↦ by simpa using hS hz
  exact ⟨T, mod_cast hTX, (card_image_of_injOn hinj).symm, hinj⟩

end Fiber

variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup V] [DecidableEq V]

/-- The pairs `(x, y)` of points of `X.image π` with `x + y = z` and
`#(fiber π X y) ≤ #(fiber π X x)`; the set `𝒮_Z(z)` of the paper. -/
def fiberPairs (π : G →+ V) (X : Finset G) (z : V) : Finset (V × V) :=
  (X.image π ×ˢ X.image π).filter fun (x, y) ↦ x + y = z ∧ #(fiber π X y) ≤ #(fiber π X x)

private lemma fiber_add_fiber_subset (π : G →+ V) (X T : Finset G) (x y : V) :
    fiber π X x + fiber π T y ⊆ fiber π (X + T) (x + y) := by
  rw [add_subset_iff]
  intro a ha b hb
  obtain ⟨haX, rfl⟩ := mem_fiber.1 ha
  obtain ⟨hbT, rfl⟩ := mem_fiber.1 hb
  exact mem_fiber.2 ⟨add_mem_add haX hbT, map_add ..⟩

private lemma image_add_subset_image_add_image (π : G →+ V) {X T : Finset G} (hT : T ⊆ X) :
    (X + T).image π ⊆ X.image π + X.image π := by
  rw [image_add]
  exact add_subset_add_left (image_subset_image hT)

/-- **Proposition 5.5**. For `T ⊆ X`, the size of `X + T` is at least the sum over `z` of the
largest `#(fiber π X x + fiber π T y)` with `(x, y) ∈ fiberPairs π X z`. -/
lemma sum_sup_card_fiber_add_le (π : G →+ V) {X T : Finset G} (hT : T ⊆ X) :
    ∑ z ∈ X.image π + X.image π,
      (fiberPairs π X z).sup (fun (x, y) ↦ #(fiber π X x + fiber π T y)) ≤ #(X + T) := by
  rw [← sum_card_fiber_of_subset (image_add_subset_image_add_image π hT)]
  apply sum_le_sum
  intro z _
  apply Finset.sup_le
  rintro ⟨x, y⟩ hp
  obtain ⟨-, rfl, -⟩ := mem_filter.1 hp
  exact card_le_card (fiber_add_fiber_subset ..)

private lemma card_fiber_zero_add (π : G →+ V) (X : Finset G) {T : Finset G}
    (hT : Set.InjOn π T) : #(fiber π X 0 + T) = #(fiber π X 0) * #T := by
  rw [card_add_iff]
  rintro ⟨a, s⟩ h ⟨b, t⟩ h' hab
  obtain ⟨ha, hs⟩ := Set.mem_prod.1 h
  obtain ⟨hb, ht⟩ := Set.mem_prod.1 h'
  obtain ⟨-, ha⟩ := mem_fiber.1 ha
  obtain ⟨-, hb⟩ := mem_fiber.1 hb
  obtain rfl : s = t := hT hs ht (by simpa [ha, hb] using congrArg π hab)
  simpa using hab

/-- If `X` has at least `N` nonempty fibers, then `N` translates of `X` by elements of distinct
fibers contain `N` disjoint copies of the fiber over `0`. -/
lemma exists_card_add_ge_of_many_fibers (π : G →+ V) (X : Finset G) {N : ℕ}
    (hN : N ≤ #(X.image π)) : ∃ T ⊆ X, #T = N ∧ N * #(fiber π X 0) ≤ #(X + T) := by
  obtain ⟨T, hTX, rfl, hinj⟩ := exists_subset_card_eq_injOn hN
  refine ⟨T, hTX, rfl, ?_⟩
  rw [mul_comm, ← card_fiber_zero_add π X hinj]
  exact card_le_card (add_subset_add_right (fiber_subset π X 0))

private lemma exists_translates_of_pair
    (hG : ∀ A B : Finset G, B.Nonempty → #B ≤ #A → ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1)
    (π : G →+ V) (X : Finset G) (x y : V) :
    ∃ T ⊆ fiber π X y, #T ≤ 3 ∧ (y ∈ X.image π → #(fiber π X y) ≤ #(fiber π X x) →
      #(fiber π X x) + #(fiber π X y) ≤ #(fiber π X x + T) + 1) := by
  by_cases h : y ∈ X.image π ∧ #(fiber π X y) ≤ #(fiber π X x)
  · obtain ⟨hy, hyx⟩ := h
    obtain ⟨T, hT, hT3, hle⟩ := hG _ _ (fiber_nonempty_iff.2 hy) hyx
    exact ⟨T, hT, hT3, fun _ _ ↦ hle⟩
  · exact ⟨∅, empty_subset _, by simp, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩

private lemma card_fiber_add_card_fiber_le (π : G →+ V) {X T S : Finset G} {x y : V}
    (hST : S ⊆ T) (hS : S ⊆ fiber π X y)
    (h : #(fiber π X x) + #(fiber π X y) ≤ #(fiber π X x + S) + 1) :
    #(fiber π X x) + #(fiber π X y) ≤ #(fiber π (X + T) (x + y)) + 1 := by
  have hST' : S ⊆ fiber π T y := by grind [mem_fiber]
  grw [h, hST', fiber_add_fiber_subset]

private lemma card_biUnion_translates_le {α β : Type*} [DecidableEq β] {Z : Finset α}
    {τ : α → α → Finset β} (hτ : ∀ x y, #(τ x y) ≤ 3) :
    #((Z ×ˢ Z).biUnion fun (x, y) ↦ τ x y) ≤ 3 * #Z ^ 2 := by
  grw [card_biUnion_le_card_mul _ _ 3 fun (x, y) _ ↦ hτ x y, card_product, mul_comm, sq]

private lemma card_fiber_add_card_fiber_le_of_translates (π : G →+ V) {X : Finset G}
    {τ : V → V → Finset G} (hτ : ∀ x y, τ x y ⊆ fiber π X y)
    (hle : ∀ x y, y ∈ X.image π → #(fiber π X y) ≤ #(fiber π X x) →
      #(fiber π X x) + #(fiber π X y) ≤ #(fiber π X x + τ x y) + 1)
    {x y : V} (hx : x ∈ X.image π) (hy : y ∈ X.image π) :
    #(fiber π X x) + #(fiber π X y) ≤
      #(fiber π (X + (X.image π ×ˢ X.image π).biUnion fun (a, b) ↦ τ a b) (x + y)) + 1 := by
  have hsub {a b : V} (ha : a ∈ X.image π) (hb : b ∈ X.image π) :
      τ a b ⊆ (X.image π ×ˢ X.image π).biUnion fun (a, b) ↦ τ a b :=
    subset_biUnion_of_mem (fun (a, b) ↦ τ a b) (mk_mem_product ha hb)
  obtain h | h := le_total #(fiber π X y) #(fiber π X x)
  · exact card_fiber_add_card_fiber_le π (hsub hx hy) (hτ x y) (hle x y hy h)
  · rw [add_comm, add_comm x y]
    exact card_fiber_add_card_fiber_le π (hsub hy hx) (hτ y x) (hle y x hx h)

variable [Module ℝ V]

/-- Proposition 5.3 for an additive map into a real vector space, in a group where three translates
suffice for the Cauchy–Davenport bound. -/
private lemma exists_card_add_ge_of_fibers
    (hG : ∀ A B : Finset G, B.Nonempty → #B ≤ #A → ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1)
    (π : G →+ V) (X : Finset G) :
    ∃ T ⊆ X, #T ≤ 3 * #(X.image π) ^ 2 ∧
      (affineRank (X.image π : Set V) + 1) * #X ≤ #(X + T) + (#(X.image π) + 1).choose 2 := by
  choose τ hτ hτ3 hle using exists_translates_of_pair hG π X
  have hTX : ((X.image π ×ˢ X.image π).biUnion fun (x, y) ↦ τ x y) ⊆ X :=
    biUnion_subset.2 fun (x, y) _ ↦ (hτ x y).trans (fiber_subset π X y)
  refine ⟨_, hTX, card_biUnion_translates_le hτ3, ?_⟩
  have h := affineRank_add_one_mul_sum_le (w := fun z ↦ #(fiber π X z))
    (g := fun s ↦ #(fiber π (X + (X.image π ×ˢ X.image π).biUnion fun (x, y) ↦ τ x y) s))
    (fun z hz ↦ card_pos.2 (fiber_nonempty_iff.2 hz))
    fun x hx y hy ↦ card_fiber_add_card_fiber_le_of_translates π hτ hle hx hy
  rwa [sum_card_fiber_of_subset Subset.rfl,
    sum_card_fiber_of_subset (image_add_subset_image_add_image π hTX)] at h

private lemma rank_le_affineRank_image_add_finrank_ker {d : ℕ} (X : Finset (Fin d → ℤ))
    (p : (Fin d → ℝ) →ₗ[ℝ] V) :
    rank X ≤ affineRank (X.image (p ∘ toReal (Fin d)) : Set V) + finrank ℝ (LinearMap.ker p) := by
  rw [coe_image, Set.image_comp]
  exact affineRank_le_image_add_finrank_ker p (X.finite_toSet.image _)

/-- **Proposition 5.3**. Let `X : Finset (Fin d → ℤ)` have rank at least `r`, let `p` be a linear
map on `Fin d → ℝ`, and let `Z` be the image of `X` under `p`. Then some `T ⊆ X` with
`#T ≤ 3 * #Z ^ 2` has
`(r + 1) * #X ≤ #(X + T) + finrank ℝ (LinearMap.ker p) * #X + (#Z + 1).choose 2`. -/
lemma exists_card_add_ge_of_ker {d r : ℕ} {X : Finset (Fin d → ℤ)} (hr : r ≤ rank X)
    (p : (Fin d → ℝ) →ₗ[ℝ] V) :
    ∃ T ⊆ X, #T ≤ 3 * #(X.image (p ∘ toReal (Fin d))) ^ 2 ∧
      (r + 1) * #X ≤ #(X + T) + finrank ℝ (LinearMap.ker p) * #X +
        (#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 := by
  obtain ⟨T, hTX, hT, h⟩ := exists_card_add_ge_of_fibers
    (fun A B hB hAB ↦ exists_subset_card_le_three_le_card_add_pi hB hAB)
    (p.toAddMonoidHom.comp (toReal (Fin d))) X
  refine ⟨T, hTX, hT, ?_⟩
  change (affineRank (X.image (p ∘ toReal (Fin d)) : Set V) + 1) * #X ≤
    #(X + T) + (#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 at h
  grw [hr, rank_le_affineRank_image_add_finrank_ker X p]
  linarith

end CountingDoubling
