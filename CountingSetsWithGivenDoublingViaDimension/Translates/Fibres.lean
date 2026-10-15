/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
public import Mathlib.Tactic.Continuity
import CountingSetsWithGivenDoublingViaDimension.Freiman.Lemma
import CountingSetsWithGivenDoublingViaDimension.Translates.ThreeTranslates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sumsets and fibres of a projection

For an additive map `π : G → V` and a finite `X ⊆ G`, the fibres of `X` are the sets
`{x ∈ X | π x = z}`. Sums of fibres over `x` and `y` lie over `x + y`, so `|X + T|` is bounded
below fibre by fibre. In the paper `π` is the projection of `ℤ^d ⊆ ℝ^d` along a subspace `W`, and
`π '' X` is the set `Z(X, W)`.

## Main statements

* `sum_sup_card_fibre_add_le`: Proposition 5.5.
* `exists_card_add_ge_of_many_fibres`: many translates from distinct fibres, the argument of
  Proposition 4.2 of Campos, Dahia and Marciano, *On the independence number of sparser random
  Cayley graphs*.
* `exists_card_add_ge_of_fibres`, `exists_card_add_ge_of_ker`: Proposition 5.3.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

section Fibre

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [DecidableEq V]

/-- The fibre of `X` over `z`. -/
@[expose] def fibre (π : G →+ V) (X : Finset G) (z : V) : Finset G :=
  {x ∈ X | π x = z}

/-- A point lies in the fibre over `z` exactly when it lies in `X` and maps to `z`. -/
lemma mem_fibre {π : G →+ V} {X : Finset G} {z : V} {x : G} :
    x ∈ fibre π X z ↔ x ∈ X ∧ π x = z :=
  mem_filter

/-- A fibre of `X` is a subset of `X`. -/
lemma fibre_subset (π : G →+ V) (X : Finset G) (z : V) : fibre π X z ⊆ X :=
  filter_subset _ _

/-- Fibres are monotone in the set. -/
lemma fibre_mono (π : G →+ V) {X T : Finset G} (hT : T ⊆ X) (z : V) :
    fibre π T z ⊆ fibre π X z :=
  filter_subset_filter _ hT

/-- The fibre over `z` is nonempty exactly when `z` lies in the image. -/
lemma fibre_nonempty_iff {π : G →+ V} {X : Finset G} {z : V} :
    (fibre π X z).Nonempty ↔ z ∈ X.image π := by
  simp [Finset.Nonempty, mem_fibre]

/-- The fibres over a set containing the image partition `X`. -/
lemma sum_card_fibre_of_subset {π : G →+ V} {X : Finset G} {S : Finset V} (hS : X.image π ⊆ S) :
    ∑ z ∈ S, #(fibre π X z) = #X :=
  (card_eq_sum_card_fiberwise fun _ hx ↦ hS (mem_image_of_mem _ hx)).symm

/-- The fibres over the image partition `X`. -/
lemma sum_card_fibre (π : G →+ V) (X : Finset G) : ∑ z ∈ X.image π, #(fibre π X z) = #X :=
  sum_card_fibre_of_subset Subset.rfl

private lemma exists_subset_card_eq_injOn {π : G →+ V} {X : Finset G} {N : ℕ}
    (hN : N ≤ #(X.image π)) : ∃ T ⊆ X, #T = N ∧ Set.InjOn π T := by
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hN
  obtain ⟨T, hTX, hinj, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (X : Set G) S
    fun z hz ↦ by simpa using hS hz
  exact ⟨T, mod_cast hTX, (card_image_of_injOn hinj).symm, hinj⟩

end Fibre

variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup V] [DecidableEq V]

/-- The pairs `(x, y)` of points of `π '' X` with `x + y = z` whose fibres satisfy
`|fibre y| ≤ |fibre x|`; the set `𝒮_Z(z)` of the paper. -/
@[expose] def fibrePairs (π : G →+ V) (X : Finset G) (z : V) : Finset (V × V) :=
  (X.image π ×ˢ X.image π).filter fun (x, y) ↦ x + y = z ∧ #(fibre π X y) ≤ #(fibre π X x)

/-- The sum of the fibres over `x` and `y` lies in the fibre over `x + y`. -/
lemma fibre_add_fibre_subset (π : G →+ V) (X T : Finset G) (x y : V) :
    fibre π X x + fibre π T y ⊆ fibre π (X + T) (x + y) := by
  refine add_subset_iff.2 ?_
  intro a ha b hb
  obtain ⟨haX, rfl⟩ := mem_fibre.1 ha
  obtain ⟨hbT, rfl⟩ := mem_fibre.1 hb
  exact mem_fibre.2 ⟨add_mem_add haX hbT, map_add ..⟩

/-- For `T ⊆ X`, the image of `X + T` lies in the sumset of the image of `X`. -/
lemma image_add_subset_image_add_image (π : G →+ V) {X T : Finset G} (hT : T ⊆ X) :
    (X + T).image π ⊆ X.image π + X.image π := by
  rw [image_add]
  exact add_subset_add_left (image_subset_image hT)

/-- **Proposition 5.5**. For `T ⊆ X`, the size of `X + T` is at least the sum over `z` of the
largest `|fibre x + (fibre y ∩ T)|` with `(x, y) ∈ 𝒮_Z(z)`. -/
theorem sum_sup_card_fibre_add_le (π : G →+ V) {X T : Finset G} (hT : T ⊆ X) :
    ∑ z ∈ X.image π + X.image π,
      (fibrePairs π X z).sup (fun (x, y) ↦ #(fibre π X x + fibre π T y)) ≤ #(X + T) := by
  rw [← sum_card_fibre_of_subset (image_add_subset_image_add_image π hT)]
  refine sum_le_sum ?_
  intro z _
  refine Finset.sup_le ?_
  rintro ⟨x, y⟩ hp
  obtain ⟨-, rfl, -⟩ := mem_filter.1 hp
  exact card_le_card (fibre_add_fibre_subset ..)

private lemma card_fibre_zero_add (π : G →+ V) (X : Finset G) {T : Finset G}
    (hT : Set.InjOn π T) : #(fibre π X 0 + T) = #(fibre π X 0) * #T := by
  rw [card_add_iff]
  rintro ⟨a, s⟩ h ⟨b, t⟩ h' hab
  obtain ⟨ha, hs⟩ := Set.mem_prod.1 h
  obtain ⟨hb, ht⟩ := Set.mem_prod.1 h'
  obtain ⟨-, ha⟩ := mem_fibre.1 ha
  obtain ⟨-, hb⟩ := mem_fibre.1 hb
  obtain rfl : s = t := hT hs ht (by simpa [ha, hb] using congrArg π hab)
  simpa using hab

/-- If `X` has at least `N` nonempty fibres, then `N` translates of `X` by elements of distinct
fibres contain `N` disjoint copies of the fibre over `0`. -/
theorem exists_card_add_ge_of_many_fibres (π : G →+ V) (X : Finset G) {N : ℕ}
    (hN : N ≤ #(X.image π)) : ∃ T ⊆ X, #T = N ∧ N * #(fibre π X 0) ≤ #(X + T) := by
  obtain ⟨T, hTX, rfl, hinj⟩ := exists_subset_card_eq_injOn hN
  refine ⟨T, hTX, rfl, ?_⟩
  rw [mul_comm, ← card_fibre_zero_add π X hinj]
  exact card_le_card (add_subset_add_right (fibre_subset π X 0))

private lemma exists_translates_of_pair
    (hG : ∀ A B : Finset G, B.Nonempty → #B ≤ #A → ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1)
    (π : G →+ V) (X : Finset G) (x y : V) :
    ∃ T ⊆ fibre π X y, #T ≤ 3 ∧ (y ∈ X.image π → #(fibre π X y) ≤ #(fibre π X x) →
      #(fibre π X x) + #(fibre π X y) ≤ #(fibre π X x + T) + 1) := by
  by_cases h : y ∈ X.image π ∧ #(fibre π X y) ≤ #(fibre π X x)
  · obtain ⟨hy, hyx⟩ := h
    obtain ⟨T, hT, hT3, hle⟩ := hG _ _ (fibre_nonempty_iff.2 hy) hyx
    exact ⟨T, hT, hT3, fun _ _ ↦ hle⟩
  · exact ⟨∅, empty_subset _, by simp, fun h₁ h₂ ↦ (h ⟨h₁, h₂⟩).elim⟩

private lemma card_fibre_add_card_fibre_le (π : G →+ V) {X T S : Finset G} {x y : V}
    (hST : S ⊆ T) (hS : S ⊆ fibre π X y)
    (h : #(fibre π X x) + #(fibre π X y) ≤ #(fibre π X x + S) + 1) :
    #(fibre π X x) + #(fibre π X y) ≤ #(fibre π (X + T) (x + y)) + 1 := by
  refine h.trans (Nat.add_le_add_right (card_le_card ?_) 1)
  refine (add_subset_add_left ?_).trans (fibre_add_fibre_subset π X T x y)
  intro s hs
  obtain ⟨-, hs'⟩ := mem_fibre.1 (hS hs)
  exact mem_fibre.2 ⟨hST hs, hs'⟩

private lemma card_biUnion_translates_le {α β : Type*} [DecidableEq β] {Z : Finset α}
    {τ : α → α → Finset β} (hτ : ∀ x y, #(τ x y) ≤ 3) :
    #((Z ×ˢ Z).biUnion fun (x, y) ↦ τ x y) ≤ 3 * #Z ^ 2 := by
  refine (card_biUnion_le_card_mul _ _ 3 fun (x, y) _ ↦ hτ x y).trans_eq ?_
  rw [card_product, mul_comm, sq]

private lemma card_fibre_add_card_fibre_le_of_translates (π : G →+ V) {X : Finset G}
    {τ : V → V → Finset G} (hτ : ∀ x y, τ x y ⊆ fibre π X y)
    (hle : ∀ x y, y ∈ X.image π → #(fibre π X y) ≤ #(fibre π X x) →
      #(fibre π X x) + #(fibre π X y) ≤ #(fibre π X x + τ x y) + 1)
    {x y : V} (hx : x ∈ X.image π) (hy : y ∈ X.image π) :
    #(fibre π X x) + #(fibre π X y) ≤
      #(fibre π (X + (X.image π ×ˢ X.image π).biUnion fun (a, b) ↦ τ a b) (x + y)) + 1 := by
  have hsub : ∀ {a b}, a ∈ X.image π → b ∈ X.image π →
      τ a b ⊆ (X.image π ×ˢ X.image π).biUnion fun (a, b) ↦ τ a b := fun ha hb ↦
    subset_biUnion_of_mem (fun (a, b) ↦ τ a b) (mk_mem_product ha hb)
  obtain h | h := le_total #(fibre π X y) #(fibre π X x)
  · exact card_fibre_add_card_fibre_le π (hsub hx hy) (hτ x y) (hle x y hy h)
  · rw [add_comm, add_comm x y]
    exact card_fibre_add_card_fibre_le π (hsub hy hx) (hτ y x) (hle y x hx h)

variable [Module ℝ V]

/-- Proposition 5.3 for an additive map into a real vector space, in a group where three
translates suffice for the Cauchy–Davenport bound. -/
lemma exists_card_add_ge_of_fibres
    (hG : ∀ A B : Finset G, B.Nonempty → #B ≤ #A → ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1)
    (π : G →+ V) (X : Finset G) :
    ∃ T ⊆ X, #T ≤ 3 * #(X.image π) ^ 2 ∧
      (affineRank (X.image π : Set V) + 1) * #X ≤ #(X + T) + (#(X.image π) + 1).choose 2 := by
  choose τ hτ hτ3 hle using exists_translates_of_pair hG π X
  set T := (X.image π ×ˢ X.image π).biUnion fun (x, y) ↦ τ x y
  have hTX : T ⊆ X := biUnion_subset.2 fun (x, y) _ ↦ (hτ x y).trans (fibre_subset π X y)
  refine ⟨T, hTX, card_biUnion_translates_le hτ3, ?_⟩
  have h := affineRank_add_one_mul_sum_le (X.image π) (fun z ↦ #(fibre π X z))
    (fun s ↦ #(fibre π (X + T) s)) (fun z hz ↦ card_pos.2 (fibre_nonempty_iff.2 hz))
    fun x hx y hy ↦ card_fibre_add_card_fibre_le_of_translates π hτ hle hx hy
  rwa [sum_card_fibre, sum_card_fibre_of_subset (image_add_subset_image_add_image π hTX)] at h

private lemma rank_le_affineRank_image_add_finrank_ker {d : ℕ} (X : Finset (Fin d → ℤ))
    (p : (Fin d → ℝ) →ₗ[ℝ] V) :
    rank X ≤ affineRank (X.image (p ∘ toReal (Fin d)) : Set V) + finrank ℝ (LinearMap.ker p) := by
  rw [coe_image, Set.image_comp]
  exact affineRank_le_image_add_finrank_ker p (X.finite_toSet.image _)

/-- **Proposition 5.3**. Let `X ⊆ ℤ^d` have rank at least `r` and let `p` be a linear map on
`ℝ^d` whose kernel has dimension `r'`. Then some `T ⊆ X` with `|T| ≤ 3 * |Z| ^ 2` has
`|X + T| ≥ (r - r' + 1) * |X| - (|Z| + 1).choose 2`, where `Z = p '' X`. -/
theorem exists_card_add_ge_of_ker {d r : ℕ} {X : Finset (Fin d → ℤ)} (hr : r ≤ rank X)
    (p : (Fin d → ℝ) →ₗ[ℝ] V) :
    ∃ T ⊆ X, #T ≤ 3 * #(X.image (p ∘ toReal (Fin d))) ^ 2 ∧
      (r + 1) * #X ≤ #(X + T) + finrank ℝ (LinearMap.ker p) * #X +
        (#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 := by
  obtain ⟨T, hTX, hT, h⟩ := exists_card_add_ge_of_fibres
    (fun A B hB hAB ↦ exists_three_translates_pi hB hAB)
    (p.toAddMonoidHom.comp (toReal (Fin d))) X
  refine ⟨T, hTX, hT, ?_⟩
  have hmul := Nat.mul_le_mul_right #X
    (Nat.succ_le_succ (hr.trans (rank_le_affineRank_image_add_finrank_ker X p)))
  change (affineRank (X.image (p ∘ toReal (Fin d)) : Set V) + 1) * #X ≤
    #(X + T) + (#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 at h
  linarith [add_mul (affineRank (X.image (p ∘ toReal (Fin d)) : Set V) + 1)
    (finrank ℝ (LinearMap.ker p)) #X]

end CountingDoubling
