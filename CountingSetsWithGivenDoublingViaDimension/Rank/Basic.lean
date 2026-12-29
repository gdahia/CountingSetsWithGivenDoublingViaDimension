/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Rank of finite sets

The rank of a set is the dimension of its affine span. `affineRank` is the rank of a subset of a
real vector space, and `rank` that of a finite subset of `ι → ℤ`, viewed inside `ι → ℝ`.

## Main definitions

* `CountingDoubling.affineRank`: the dimension of the affine span of a set.
* `CountingDoubling.toReal`: the inclusion of `ι → ℤ` in `ι → ℝ`.
* `CountingDoubling.rank`: the rank of a finite subset of `ι → ℤ`.
* `CountingDoubling.HasRobustRank`: `X` has `δ`-robust rank `r` if every subset of `X` of size at
  least `(1 - δ) * #X` has rank at least `r`.

## Main statements

* `CountingDoubling.affineRank_le_image_add_finrank_ker`: a linear map lowers the rank by at most
  the dimension of its kernel.
* `CountingDoubling.exists_toReal_notMem_affineSpan`: a set of larger rank has a point outside the
  affine span of the other.
-/

@[expose] public section

open Module
open scoped Finset

namespace CountingDoubling

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The dimension of the affine span of `s`. -/
noncomputable def affineRank (s : Set E) : ℕ :=
  finrank ℝ (vectorSpan ℝ s)

@[simp]
lemma affineRank_empty : affineRank (∅ : Set E) = 0 := by
  rw [affineRank, vectorSpan_empty, finrank_bot]

@[simp]
lemma affineRank_singleton (x : E) : affineRank ({x} : Set E) = 0 := by
  simp [affineRank]

private lemma affineRank_insert_le (v : E) (s : Set E) :
    affineRank (insert v s) ≤ affineRank s + 1 :=
  finrank_vectorSpan_insert_le_set ℝ s v

lemma affineRank_insert_of_mem {v : E} {s : Set E} (hv : v ∈ affineSpan ℝ s) :
    affineRank (insert v s) = affineRank s := by
  rw [affineRank, vectorSpan_insert_eq_vectorSpan hv, affineRank]

private lemma vectorSpan_lt_vectorSpan_insert {v p : E} {s : Set E} (hp : p ∈ s)
    (hv : v ∉ affineSpan ℝ s) : vectorSpan ℝ s < vectorSpan ℝ (insert v s) := by
  refine lt_of_le_of_ne (vectorSpan_mono ℝ (Set.subset_insert v s)) ?_
  intro h
  apply hv
  have hmem : v -ᵥ p ∈ vectorSpan ℝ (insert v s) :=
    vsub_mem_vectorSpan ℝ (Set.mem_insert v s) (Set.mem_insert_of_mem v hp)
  rw [← h, ← direction_affineSpan] at hmem
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ s hp) v).1 hmem

lemma affineRank_insert_of_notMem {v : E} {s : Set E} (hs : s.Finite) (hne : s.Nonempty)
    (hv : v ∉ affineSpan ℝ s) : affineRank (insert v s) = affineRank s + 1 := by
  obtain ⟨p, hp⟩ := hne
  have := finite_vectorSpan_of_finite ℝ (hs.insert v)
  exact le_antisymm (affineRank_insert_le v s)
    (Submodule.finrank_lt_finrank_of_lt (vectorSpan_lt_vectorSpan_insert hp hv))

/-- A nonempty finite set has more points than its rank. -/
lemma affineRank_add_one_le_card {Z : Finset E} (hZ : Z.Nonempty) :
    affineRank (Z : Set E) + 1 ≤ #Z := by
  have := hZ.to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ ((↑) : Z → E)
  rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem, Fintype.card_coe] at h

private lemma vectorSpan_le_of_subset_affineSpan {s t : Set E} (h : t ⊆ affineSpan ℝ s) :
    vectorSpan ℝ t ≤ vectorSpan ℝ s := by
  rw [← direction_affineSpan, ← direction_affineSpan]
  exact AffineSubspace.direction_le (affineSpan_le.2 h)

/-- A set of larger rank has a point outside the affine span. -/
lemma exists_notMem_affineSpan {s t : Set E} (hs : s.Finite) (h : affineRank s < affineRank t) :
    ∃ x ∈ t, x ∉ affineSpan ℝ s := by
  by_contra! hsub
  have := finite_vectorSpan_of_finite ℝ hs
  exact h.not_ge (Submodule.finrank_mono (vectorSpan_le_of_subset_affineSpan hsub))

private lemma vectorSpan_image_eq_map (f : E →ₗ[ℝ] F) (s : Set E) :
    vectorSpan ℝ (f '' s) = (vectorSpan ℝ s).map f :=
  (f.toAffineMap.map_vectorSpan (s := s)).symm

private lemma finrank_ker_domRestrict_le (f : E →ₗ[ℝ] F) [FiniteDimensional ℝ (LinearMap.ker f)]
    (V : Submodule ℝ E) :
    finrank ℝ (LinearMap.ker (f.domRestrict V)) ≤ finrank ℝ (LinearMap.ker f) := by
  rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  exact Submodule.finrank_mono inf_le_right

/-- A linear map lowers the rank by at most the dimension of its kernel. -/
lemma affineRank_le_image_add_finrank_ker (f : E →ₗ[ℝ] F) [FiniteDimensional ℝ (LinearMap.ker f)]
    {s : Set E} (hs : s.Finite) :
    affineRank s ≤ affineRank (f '' s) + finrank ℝ (LinearMap.ker f) := by
  have := finite_vectorSpan_of_finite ℝ hs
  have h := (f.domRestrict (vectorSpan ℝ s)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← vectorSpan_image_eq_map] at h
  unfold affineRank
  grind [finrank_ker_domRestrict_le f (vectorSpan ℝ s)]

lemma affineSpan_eq_top_iff_affineRank [FiniteDimensional ℝ E] {s : Set E} (hs : s.Nonempty) :
    affineSpan ℝ s = ⊤ ↔ affineRank s = finrank ℝ E := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hs]
  refine ⟨?_, Submodule.eq_top_of_finrank_eq⟩
  intro h
  rw [affineRank, h, finrank_top]

/-- The linear span exceeds the affine span by at most one dimension. -/
lemma finrank_span_le_affineRank_add_one (s : Set E) :
    finrank ℝ (Submodule.span ℝ s) ≤ affineRank s + 1 := by
  have h := vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (0 : E) s)
  simp only [vsub_eq_sub, sub_zero, Set.image_id', Submodule.span_insert_zero] at h
  rw [← h]
  exact affineRank_insert_le 0 s

universe u

variable {ι : Type u}

/-- The coordinatewise inclusion of `ι → ℤ` in `ι → ℝ`. -/
def toReal (ι : Type u) : (ι → ℤ) →+ (ι → ℝ) :=
  (Int.castAddHom ℝ).compLeft ι

@[simp]
lemma toReal_apply (x : ι → ℤ) (i : ι) : toReal ι x i = x i :=
  rfl

lemma toReal_injective : Function.Injective (toReal ι) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (α := ℝ) (congrFun h i)

/-- The rank of a finite subset of `ι → ℤ`: the dimension of its real affine span. -/
noncomputable def rank (X : Finset (ι → ℤ)) : ℕ :=
  affineRank (toReal ι '' (X : Set (ι → ℤ)))

@[simp]
lemma rank_empty : rank (∅ : Finset (ι → ℤ)) = 0 := by
  simp [rank]

private lemma finite_toReal_image (X : Finset (ι → ℤ)) :
    (toReal ι '' (X : Set (ι → ℤ))).Finite :=
  X.finite_toSet.image _

lemma rank_mono {X Y : Finset (ι → ℤ)} (h : X ⊆ Y) : rank X ≤ rank Y :=
  have := finite_vectorSpan_of_finite ℝ (finite_toReal_image Y)
  Submodule.finrank_mono (vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.2 h)))

lemma rank_le_card_index [Fintype ι] (X : Finset (ι → ℤ)) : rank X ≤ Fintype.card ι :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)

lemma rank_add_one_le_card {X : Finset (ι → ℤ)} (hX : X.Nonempty) : rank X + 1 ≤ #X := by
  classical
  have h := affineRank_add_one_le_card (hX.image (toReal ι))
  rwa [Finset.coe_image, Finset.card_image_of_injective _ toReal_injective] at h

/-- A set with at least two points has rank at least one. -/
lemma one_le_rank {X : Finset (ι → ℤ)} (hX : 2 ≤ #X) : 1 ≤ rank X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hX
  have := finite_vectorSpan_of_finite ℝ (finite_toReal_image X)
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨toReal ι x -ᵥ toReal ι y, ?_⟩, ?_⟩
  · exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
  · simpa [Subtype.ext_iff, sub_eq_zero] using toReal_injective.ne hxy

/-- A set of larger rank has a point outside the affine span of the other. -/
lemma exists_toReal_notMem_affineSpan {X Y : Finset (ι → ℤ)} (h : rank X < rank Y) :
    ∃ y ∈ Y, toReal ι y ∉ affineSpan ℝ (toReal ι '' (X : Set (ι → ℤ))) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, hnot⟩ := exists_notMem_affineSpan (finite_toReal_image X) h
  exact ⟨y, hy, hnot⟩

lemma rank_insert_of_notMem [DecidableEq (ι → ℤ)] {X : Finset (ι → ℤ)} {y : ι → ℤ} (hX : X.Nonempty)
    (hy : toReal ι y ∉ affineSpan ℝ (toReal ι '' (X : Set (ι → ℤ)))) :
    rank (insert y X) = rank X + 1 := by
  rw [rank, Finset.coe_insert, Set.image_insert_eq]
  exact affineRank_insert_of_notMem (finite_toReal_image X) ((Finset.coe_nonempty.2 hX).image _) hy

/-- `X` has `δ`-robust rank `r`: every subset of `X` of size at least `(1 - δ) * #X` has rank at
least `r`. -/
def HasRobustRank (δ : ℝ) (r : ℕ) (X : Finset (ι → ℤ)) : Prop :=
  ∀ X' ⊆ X, (1 - δ) * #X ≤ #X' → r ≤ rank X'

lemma HasRobustRank.mono {δ : ℝ} {r r' : ℕ} {X : Finset (ι → ℤ)} (h : HasRobustRank δ r X)
    (hr : r' ≤ r) : HasRobustRank δ r' X :=
  fun X' hX' hcard ↦ hr.trans (h X' hX' hcard)

end CountingDoubling
