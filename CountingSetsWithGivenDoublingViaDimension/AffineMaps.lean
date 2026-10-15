/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Counting affine images

Lemma 3.3 of the paper: a full rank `B ⊆ ℤ^d` has at most `n ^ (d + 1)` images in `{1, …, n}`
under affine maps, since an affine map is determined by its values at `d + 1` affinely
independent points.
-/

public section

open Finset

namespace CountingDoubling

variable {d : ℕ}

/-- `A` is the image of `B` under an affine map `ℝ^d → ℝ`. -/
@[expose] def IsAffineImage (B : Finset (Fin d → ℤ)) (A : Finset ℕ) : Prop :=
  ∃ φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∀ x ∈ B, ∃ a ∈ A, φ (toReal (Fin d) x) = a) ∧
    ∀ a ∈ A, ∃ x ∈ B, φ (toReal (Fin d) x) = a

private lemma exists_finset_affineSpan_eq_top {B : Finset (Fin d → ℤ)} (hB : rank B = d)
    (hne : B.Nonempty) :
    ∃ t : Finset (Fin d → ℝ), (t : Set (Fin d → ℝ)) ⊆ toReal (Fin d) '' B ∧
      affineSpan ℝ (t : Set (Fin d → ℝ)) = ⊤ ∧ #t = d + 1 := by
  have htop : affineSpan ℝ (toReal (Fin d) '' (B : Set (Fin d → ℤ))) = ⊤ :=
    (affineSpan_eq_top_iff_affineRank ((B.coe_nonempty.2 hne).image _)).2 (by simpa [rank] using hB)
  obtain ⟨s, hs, hspan, hind⟩ := exists_affineIndependent ℝ (Fin d → ℝ) (toReal (Fin d) '' ↑B)
  lift s to Finset (Fin d → ℝ) using (B.finite_toSet.image _).subset hs
  refine ⟨s, hs, hspan.trans htop, ?_⟩
  simpa using hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by simpa using hspan.trans htop)

private lemma floor_mem_and_cast_eq {B : Finset (Fin d → ℤ)} {A : Finset ℕ}
    {φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ} (hφ : ∀ x ∈ B, ∃ a ∈ A, φ (toReal (Fin d) x) = a)
    {t : Finset (Fin d → ℝ)} (ht : (t : Set (Fin d → ℝ)) ⊆ toReal (Fin d) '' B)
    {p : Fin d → ℝ} (hp : p ∈ t) : ⌊φ p⌋₊ ∈ A ∧ (⌊φ p⌋₊ : ℝ) = φ p := by
  obtain ⟨x, hx, rfl⟩ := ht hp
  obtain ⟨a, ha, hφa⟩ := hφ x hx
  simp [hφa, ha]

private lemma subset_of_image_eq {B : Finset (Fin d → ℤ)} {A A' : Finset ℕ}
    {φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ} (hA : ∀ a ∈ A, ∃ x ∈ B, φ (toReal (Fin d) x) = a)
    (hA' : ∀ x ∈ B, ∃ a ∈ A', φ (toReal (Fin d) x) = a) : A ⊆ A' := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := hA a ha
  obtain ⟨a', ha', hxa'⟩ := hA' x hx
  rwa [Nat.cast_injective (hxa.symm.trans hxa')]

private lemma eq_of_floor_eq {B : Finset (Fin d → ℤ)} {A A' : Finset ℕ}
    {φ φ' : (Fin d → ℝ) →ᵃ[ℝ] ℝ}
    (hφ : (∀ x ∈ B, ∃ a ∈ A, φ (toReal (Fin d) x) = a) ∧
      ∀ a ∈ A, ∃ x ∈ B, φ (toReal (Fin d) x) = a)
    (hφ' : (∀ x ∈ B, ∃ a ∈ A', φ' (toReal (Fin d) x) = a) ∧
      ∀ a ∈ A', ∃ x ∈ B, φ' (toReal (Fin d) x) = a)
    {t : Finset (Fin d → ℝ)} (ht : (t : Set (Fin d → ℝ)) ⊆ toReal (Fin d) '' B)
    (htop : affineSpan ℝ (t : Set (Fin d → ℝ)) = ⊤) (h : ∀ p ∈ t, ⌊φ p⌋₊ = ⌊φ' p⌋₊) :
    A = A' := by
  obtain ⟨hφ₁, hφ₂⟩ := hφ
  obtain ⟨hφ'₁, hφ'₂⟩ := hφ'
  obtain rfl : φ = φ' := by
    refine AffineMap.ext_on htop ?_
    intro p hp
    obtain ⟨-, hp₁⟩ := floor_mem_and_cast_eq hφ₁ ht hp
    obtain ⟨-, hp₂⟩ := floor_mem_and_cast_eq hφ'₁ ht hp
    rw [← hp₁, ← hp₂, h p hp]
  exact (subset_of_image_eq hφ₂ hφ'₁).antisymm (subset_of_image_eq hφ'₂ hφ₁)

open scoped Classical in
/-- The values on `t` of a chosen affine map with image `A`. -/
private noncomputable def affineCode (B : Finset (Fin d → ℤ)) (t : Finset (Fin d → ℝ))
    (A : Finset ℕ) (p : t) : ℕ :=
  if h : IsAffineImage B A then ⌊h.choose p⌋₊ else 0

private lemma affineCode_apply {B : Finset (Fin d → ℤ)} {t : Finset (Fin d → ℝ)} {A : Finset ℕ}
    (h : IsAffineImage B A) (p : t) : affineCode B t A p = ⌊h.choose p⌋₊ :=
  dite_eq_left h

private lemma affineCode_mem {n : ℕ} {B : Finset (Fin d → ℤ)} {t : Finset (Fin d → ℝ)}
    (ht : (t : Set (Fin d → ℝ)) ⊆ toReal (Fin d) '' B) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (h : IsAffineImage B A) : affineCode B t A ∈ Fintype.piFinset fun _ : t ↦ Icc 1 n := by
  refine Fintype.mem_piFinset.2 ?_
  rintro ⟨p, hp⟩
  apply hA
  rw [affineCode_apply h]
  obtain ⟨hφ, -⟩ := h.choose_spec
  obtain ⟨hA, -⟩ := floor_mem_and_cast_eq hφ ht hp
  exact hA

private lemma affineCode_injOn {B : Finset (Fin d → ℤ)} {t : Finset (Fin d → ℝ)}
    (ht : (t : Set (Fin d → ℝ)) ⊆ toReal (Fin d) '' B)
    (htop : affineSpan ℝ (t : Set (Fin d → ℝ)) = ⊤) :
    Set.InjOn (affineCode B t) {A | IsAffineImage B A} := by
  intro A hA A' hA' h
  refine eq_of_floor_eq hA.choose_spec hA'.choose_spec ht htop ?_
  intro p hp
  simpa [affineCode_apply hA, affineCode_apply hA'] using congrFun h ⟨p, hp⟩

/-- **Lemma 3.3**. A nonempty full rank `B ⊆ ℤ^d` has at most `n ^ (d + 1)` affine images in
`{1, …, n}`. -/
theorem card_affine_images_le (n : ℕ) {B : Finset (Fin d → ℤ)} (hB : rank B = d)
    (hne : B.Nonempty) :
    open scoped Classical in
    #{A ∈ (Icc 1 n).powerset | IsAffineImage B A} ≤ n ^ (d + 1) := by
  classical
  obtain ⟨t, ht, htop, hcard⟩ := exists_finset_affineSpan_eq_top hB hne
  refine (card_le_card_of_injOn (affineCode B t) ?_ ((affineCode_injOn ht htop).mono ?_)).trans_eq
    (by simp [hcard] : #(Fintype.piFinset fun _ : t ↦ Icc 1 n) = n ^ (d + 1))
  · intro A hA
    obtain ⟨hA, hAB⟩ := mem_filter.1 hA
    exact affineCode_mem ht (mem_powerset.1 hA) hAB
  · intro A hA
    simp_all

end CountingDoubling
