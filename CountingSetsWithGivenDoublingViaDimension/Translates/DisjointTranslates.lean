/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Disjoint translates outside a sumset of small rank

Let `A`, `B` and `X` be finite subsets of `Fin d → ℤ`, with `A` and `B` nonempty, and let
`j ≤ rank X - rank (A + B)`. Then `X` has `j` points whose translates of `B` are pairwise disjoint
and disjoint from `A + B`.

Let `W` be the direction of the affine span of `A + B`. Modulo `W` each of `A` and `B` is a single
point, and `X` has at least `rank X - rank (A + B) + 1` points. The `j` points are taken in distinct
classes modulo `W`, none of them the class of `A`.

## Main statements

* `exists_translates_disjoint_add`: the `j` translates.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

section Hom

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]

private lemma card_add_of_injOn {φ : G →+ H} {U B : Finset G} (hU : Set.InjOn φ U)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, φ b = φ b') : #(U + B) = #U * #B := by
  rw [card_add_iff]
  rintro ⟨u, b⟩ ⟨hu, hb⟩ ⟨u', b'⟩ ⟨hu', hb'⟩ h
  have hφ : φ u + φ b = φ u' + φ b' := by simpa using congrArg φ h
  rw [hB b hb b' hb', add_left_inj] at hφ
  obtain rfl := hU hu hu' hφ
  simpa using h

private lemma disjoint_add_add (φ : G →+ H) {U A B : Finset G} (hU : ∀ u ∈ U, ∀ a ∈ A, φ u ≠ φ a)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, φ b = φ b') : Disjoint (U + B) (A + B) := by
  rw [disjoint_left]
  rintro z hz hz'
  obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.1 hz
  obtain ⟨a, ha, b', hb', h⟩ := mem_add.1 hz'
  have hφ : φ a + φ b' = φ u + φ b := by simpa using congrArg φ h
  rw [hB b' hb' b hb, add_left_inj] at hφ
  exact hU u hu a ha hφ.symm

end Hom

private lemma exists_subset_injOn_ne {α β : Type*} [DecidableEq β] (f : α → β) (e : β)
    {X : Finset α} {j : ℕ} (hj : j ≤ #(X.image f) - 1) :
    ∃ U ⊆ X, #U = j ∧ Set.InjOn f U ∧ ∀ u ∈ U, f u ≠ e := by
  obtain ⟨T, hT, hTj⟩ := exists_subset_card_eq (hj.trans (card_sub_one_le_card_erase (a := e)))
  obtain ⟨U, hU, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) X T
    (by grind [Set.SurjOn])
  have hUj : #U = j := by rw [← hTj, ← himg, card_image_of_injOn hinj]
  refine ⟨U, mod_cast hU, hUj, hinj, ?_⟩
  intro u hu
  exact ne_of_mem_erase (hT (himg ▸ mem_image_of_mem f hu))

variable {d : ℕ}

private lemma le_card_image_mkQ_sub_one (W : Submodule ℝ (Fin d → ℝ))
    [DecidableEq ((Fin d → ℝ) ⧸ W)] {X : Finset (Fin d → ℤ)} {j : ℕ}
    (hj : j ≤ rank X - finrank ℝ W) : j ≤ #(X.image fun x ↦ W.mkQ (toReal (Fin d) x)) - 1 := by
  obtain rfl | hX := X.eq_empty_or_nonempty
  · simp_all
  have h := affineRank_le_image_add_finrank_ker W.mkQ (X.finite_toSet.image (toReal (Fin d)))
  have hc := affineRank_add_one_le_card (hX.image fun x ↦ W.mkQ (toReal (Fin d) x))
  rw [coe_image, ← Set.image_image W.mkQ] at hc
  rw [Submodule.ker_mkQ] at h
  unfold rank at hj
  grind

private lemma mkQ_toReal_eq_of_add_mem {S : Finset (Fin d → ℤ)} {x y z : Fin d → ℤ}
    (hx : x + z ∈ S) (hy : y + z ∈ S) :
    (vectorSpan ℝ (toReal (Fin d) '' (S : Set (Fin d → ℤ)))).mkQ (toReal (Fin d) x) =
      (vectorSpan ℝ (toReal (Fin d) '' (S : Set (Fin d → ℤ)))).mkQ (toReal (Fin d) y) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  simpa using vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem (toReal (Fin d)) hx)
    (Set.mem_image_of_mem (toReal (Fin d)) hy)

/-- If `j ≤ rank X - rank (A + B)`, then `X` has `j` points whose translates of `B` are pairwise
disjoint and disjoint from `A + B`. -/
lemma exists_translates_disjoint_add {A B X : Finset (Fin d → ℤ)} (hA : A.Nonempty)
    (hB : B.Nonempty) {j : ℕ} (hj : j ≤ rank X - rank (A + B)) :
    ∃ U ⊆ X, #U = j ∧ #(U + B) = j * #B ∧ Disjoint (U + B) (A + B) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  let W := vectorSpan ℝ (toReal (Fin d) '' ((A + B : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))
  let φ : (Fin d → ℤ) →+ (Fin d → ℝ) ⧸ W := W.mkQ.toAddMonoidHom.comp (toReal (Fin d))
  have hφA (a' : Fin d → ℤ) (ha' : a' ∈ A) : φ a' = φ a :=
    mkQ_toReal_eq_of_add_mem (add_mem_add ha' hb) (add_mem_add ha hb)
  have hφB (b₁ : Fin d → ℤ) (hb₁ : b₁ ∈ B) (b₂ : Fin d → ℤ) (hb₂ : b₂ ∈ B) : φ b₁ = φ b₂ :=
    mkQ_toReal_eq_of_add_mem (z := a) (by simpa [add_comm] using add_mem_add ha hb₁)
      (by simpa [add_comm] using add_mem_add ha hb₂)
  obtain ⟨U, hUX, hUj, hinj, hne⟩ :=
    exists_subset_injOn_ne φ (φ a) (le_card_image_mkQ_sub_one W hj)
  refine ⟨U, hUX, hUj, hUj ▸ card_add_of_injOn hinj hφB, disjoint_add_add φ ?_ hφB⟩
  intro u hu a' ha'
  exact hφA a' ha' ▸ hne u hu

end CountingDoubling
