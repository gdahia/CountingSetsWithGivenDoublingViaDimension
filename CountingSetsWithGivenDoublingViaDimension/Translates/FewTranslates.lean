/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import CountingSetsWithGivenDoublingViaDimension.Translates.Heller
import CountingSetsWithGivenDoublingViaDimension.Translates.Periods
import CountingSetsWithGivenDoublingViaDimension.Translates.VertexBasis
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Freiman's lemma via few translates

A polytope `P` of dimension at least `r` has `2 * r` vertices `T` such that every finite
`A ⊆ P` satisfies `(r + 1) * #A ≤ #(A + T) + (r + 2).choose 3`. This is Theorem 1.1 of Song, *Few
translates via period lattices*, hexagon:2612.07036, with the periods stopped after `r` steps.

Apply Lemma 2.3 to `P - P`. The `r` differences `x j - y j` of vertices given by the first `r`
vectors of the basis are periods, so by Corollary 2.2 it suffices that `A` loses at most
`(i + 1).choose 2` points modulo the first `i` periods. The points of `P - P` in the lattice of
these periods are vertices, hence differences of `A` in at most one way, and Heller's bound counts
them.

## Main statements

* `exists_subset_card_le_two_mul_forall_le_card_add`: the theorem for polytopes.
* `exists_subset_card_add_ge_of_le_rank`: the theorem for finite subsets of `ι → ℤ`.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A difference of points of `P` which is a vertex of `P - P` is such a difference only once. -/
private lemma eq_of_sub_mem_extremePoints {P : Set E} {a a' b b' : E}
    (ha : a ∈ P) (ha' : a' ∈ P) (hb : b ∈ P) (hb' : b' ∈ P)
    (hext : a - a' ∈ (P - P).extremePoints ℝ) (h : a - a' = b - b') : a = b := by
  have hmid : a - a' ∈ openSegment ℝ (a - b') (b - a') := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have : a - b' + (b - a') = (2 : ℝ) • (a - a') := by
      rw [two_smul]
      nth_rw 2 [h]
      abel
    rw [← smul_add, this, smul_smul]
    norm_num
  obtain ⟨h1, -⟩ := (mem_extremePoints.1 hext).2 _ (Set.sub_mem_sub ha hb') _
    (Set.sub_mem_sub hb ha') hmid
  rw [sub_right_inj.1 h1] at h
  exact sub_left_injective h

/-- If the points identified by `f` form at most `n` ordered pairs of distinct points, then `f`
loses at most `n / 2` points. -/
private lemma two_mul_card_le {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) {n : ℕ}
    (hn : #(A.offDiag.filter fun x ↦ f x.1 = f x.2) ≤ n) : 2 * #A ≤ 2 * #(A.image f) + n := by
  classical
  obtain ⟨R, hRA, himage, hinj⟩ : ∃ R ⊆ A, R.image f = A.image f ∧ Set.InjOn f R := by
    obtain ⟨R, hRA, hinj, himage⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) A (A.image f)
      (by rw [coe_image]; exact Set.surjOn_image _ _)
    exact ⟨R, mod_cast hRA, himage, hinj⟩
  have hrep : ∀ a ∈ A, ∃ b ∈ R, f b = f a := by
    intro a ha
    exact mem_image.1 (himage ▸ mem_image_of_mem f ha)
  choose! rep hrepR hrepf using hrep
  set l := (A \ R).image fun a ↦ (a, rep a)
  set u := (A \ R).image fun a ↦ (rep a, a)
  have hne : ∀ a ∈ A \ R, a ≠ rep a := by
    intro a ha h
    exact (mem_sdiff.1 ha).2 (h ▸ hrepR a (mem_sdiff.1 ha).1)
  have hsub : l ∪ u ⊆ A.offDiag.filter fun x ↦ f x.1 = f x.2 := by
    refine union_subset (image_subset_iff.2 fun a ha ↦ ?_) (image_subset_iff.2 fun a ha ↦ ?_)
    · have haA := (mem_sdiff.1 ha).1
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨haA, hRA (hrepR a haA), hne a ha⟩, (hrepf a haA).symm⟩
    · have haA := (mem_sdiff.1 ha).1
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨hRA (hrepR a haA), haA, (hne a ha).symm⟩, hrepf a haA⟩
  have hdisj : Disjoint l u := by
    rw [disjoint_left]
    intro x hl hu
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
    obtain ⟨b, hb, hab⟩ := mem_image.1 hu
    have h1 : rep b = a := (Prod.ext_iff.1 hab).1
    exact (mem_sdiff.1 ha).2 (h1 ▸ hrepR b (mem_sdiff.1 hb).1)
  have h := (card_le_card hsub).trans hn
  rw [card_union_of_disjoint hdisj,
    card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.1 h).1,
    card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.1 h).2] at h
  have hR : #(A.image f) = #R := by rw [← himage, card_image_of_injOn hinj]
  have := card_sdiff_add_card_eq_card hRA
  omega

/-- The determinant of the first `i` vectors of a basis completed by the rest of the basis is the
determinant of their coefficients. -/
private lemma det_sum_smul_append {i k : ℕ} (h : Basis (Fin (i + k)) ℝ E)
    (z : Fin i → Fin i → ℤ) :
    h.det (Fin.append (fun a ↦ ∑ j, (z a j : ℝ) • h (Fin.castAdd k j))
      fun a ↦ h (Fin.natAdd i a)) = (Matrix.of z).det := by
  set w := Fin.append (fun a ↦ ∑ j, (z a j : ℝ) • h (Fin.castAdd k j))
    fun a ↦ h (Fin.natAdd i a) with hw
  have hblocks : (h.toMatrix w).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((Matrix.of z).map (Int.castRingHom ℝ)).transpose 0 0 1 := by
    have hne : ∀ (a : Fin i) (b : Fin k), Fin.castAdd k a ≠ Fin.natAdd i b := by
      intro a b hab
      have := congrArg Fin.val hab
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    ext x y
    obtain x | x := x <;> obtain y | y := y
    · simp [Basis.toMatrix_apply, hw, map_sum, Finsupp.single_apply, Fin.castAdd_inj]
    · simp [Basis.toMatrix_apply, hw, (hne _ _).symm]
    · simp [Basis.toMatrix_apply, hw, map_sum, hne]
    · simp [Basis.toMatrix_apply, hw, Finsupp.single_apply, Matrix.one_apply]
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_transpose]
  exact (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of z)).symm

/-- A lattice of the first `i` vectors of a maximal basis of `K` has at most `i * (i + 1)` nonzero
points in `K`. -/
private lemma card_le_of_forall_mem_span {n i : ℕ} (hi : i ≤ n) {K : Set E}
    (h : Basis (Fin n) ℝ E) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → E, (∀ a, z a ∈ K) → |h.det z| ≤ 1) (D : Finset E) (hD0 : 0 ∉ D)
    (hDK : ∀ x ∈ D, x ∈ K) (hD : ∀ x ∈ D, x ∈ Submodule.span ℤ (h '' {j | j.val < i})) :
    #D ≤ i * (i + 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  set v : (Fin i → ℤ) → E := fun c ↦ ∑ j, (c j : ℝ) • h (Fin.castAdd k j)
  have himage : h '' {j : Fin (i + k) | j.val < i} = Set.range fun j ↦ h (Fin.castAdd k j) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, j.isLt, rfl⟩
  have hv : ∀ x ∈ D, ∃ c, v c = x := by
    intro x hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (himage ▸ hD x hx)
    exact ⟨c, by simp_rw [v, Int.cast_smul_eq_zsmul, hc]⟩
  choose! c hc using hv
  have hinj : Set.InjOn c D := fun x hx y hy hxy ↦ by rw [← hc x hx, ← hc y hy, hxy]
  rw [← card_image_of_injOn hinj]
  refine card_le_of_isUnimodularFamily ?_ ?_
  · rw [mem_image]
    rintro ⟨x, hx, h0⟩
    refine hD0 (?_ : (0 : E) ∈ D)
    rwa [(by rw [← hc x hx, h0]; simp [v] : x = 0)] at hx
  intro z hz
  have hzK : ∀ a, v (z a) ∈ K := by
    intro a
    obtain ha | ⟨j, hj⟩ := hz a
    · obtain ⟨x, hx, hxa⟩ := mem_image.1 ha
      rw [← hxa, hc x hx]
      exact hDK x hx
    · have : v (z a) = h (Fin.castAdd k j) := by
        simp only [v, hj]
        rw [sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
        simp
      exact this ▸ hK _
  have := hmax (Fin.append (fun a ↦ v (z a)) fun a ↦ h (Fin.natAdd i a)) fun a ↦ by
    induction a using Fin.addCases with
    | left a => simpa using hzK a
    | right a => simpa using hK _
  rw [det_sum_smul_append] at this
  exact_mod_cast this

/-- **Theorem 1.1** of Song, for a basis given by Lemma 2.3 on the differences of the polytope. -/
private lemma card_le_card_image_mk_add {W : Submodule ℝ E} {n i : ℕ} (hi : i ≤ n) {P : Set E}
    {K : Set W} (hKP : ∀ x : W, x ∈ K ↔ (x : E) ∈ P - P)
    (h : Basis (Fin n) ℝ W) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → W, (∀ a, z a ∈ K) → |h.det z| ≤ 1)
    (hext : ∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ)
    (hPW : P - P ⊆ W) {A : Finset E} (hA : (A : Set E) ⊆ P) {Γ : AddSubgroup E}
    (hΓ : ∀ x ∈ Γ, ∃ y : W, (y : E) = x ∧ y ∈ Submodule.span ℤ (h '' {j | j.val < i}))
    [DecidableEq (E ⧸ Γ)] :
    #A ≤ #(A.image (QuotientAddGroup.mk' Γ)) + (i + 1).choose 2 := by
  classical
  set f := QuotientAddGroup.mk' Γ
  have hpair : ∀ x ∈ A.offDiag.filter (fun x ↦ f x.1 = f x.2), ∃ y : W, (y : E) = x.1 - x.2 ∧
      y ∈ Submodule.span ℤ (h '' {j | j.val < i}) ∧ y ≠ 0 ∧ y ∈ K ∧
      (y : E) ∈ (P - P).extremePoints ℝ := by
    intro x hx
    obtain ⟨hx, hf⟩ := mem_filter.1 hx
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 hx
    have hmem : x.1 - x.2 ∈ Γ := by
      have := (QuotientAddGroup.eq.1 hf.symm : -x.2 + x.1 ∈ Γ)
      rwa [neg_add_eq_sub] at this
    obtain ⟨y, hy, hyspan⟩ := hΓ _ hmem
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [ZeroMemClass.coe_zero, eq_comm, sub_eq_zero] at hy
      exact hne hy
    have hyK : y ∈ K := (hKP y).2 (hy ▸ Set.sub_mem_sub (hA h1) (hA h2))
    have hyext := hext y hyK (Submodule.span_mono (Set.image_subset_range _ _) hyspan) hy0
    refine ⟨y, hy, hyspan, hy0, hyK, mem_extremePoints.2 ⟨(hKP y).1 hyK, fun u hu w hw hseg ↦ ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have huw := (mem_extremePoints.1 hyext).2 ⟨u, hPW hu⟩ ((hKP _).2 hu) ⟨w, hPW hw⟩ ((hKP _).2 hw)
      ⟨a, b, ha, hb, hab, Subtype.ext (by simpa using hcomb)⟩
    exact ⟨congrArg Subtype.val huw.1, congrArg Subtype.val huw.2⟩
  choose! d hd hdspan hd0 hdK hdext using hpair
  have hinj : Set.InjOn d (A.offDiag.filter fun x ↦ f x.1 = f x.2) := by
    intro x hx y hy hxy
    have hsub : x.1 - x.2 = y.1 - y.2 := by rw [← hd x hx, ← hd y hy, hxy]
    obtain ⟨hx1, hx2, -⟩ := mem_offDiag.1 (mem_filter.1 hx).1
    obtain ⟨hy1, hy2, -⟩ := mem_offDiag.1 (mem_filter.1 hy).1
    have h1 : x.1 = y.1 := eq_of_sub_mem_extremePoints (hA hx1) (hA hx2) (hA hy1) (hA hy2)
      (hd x hx ▸ hdext x hx) hsub
    rw [h1, sub_right_inj] at hsub
    exact Prod.ext h1 hsub
  have hcard : #(A.offDiag.filter fun x ↦ f x.1 = f x.2) ≤ i * (i + 1) := by
    rw [← card_image_of_injOn hinj]
    refine card_le_of_forall_mem_span hi h hK hmax _ ?_ ?_ ?_
    · rw [mem_image]
      rintro ⟨x, hx, h0⟩
      exact hd0 x hx h0
    · exact forall_mem_image.2 hdK
    · exact forall_mem_image.2 hdspan
  have := two_mul_card_le A f hcard
  have hchoose : (i + 1).choose 2 * 2 = i * (i + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm i]
    exact Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self i |>.imp fun _ h ↦ by
      rwa [mul_comm])
  omega

lemma choose_add_two_three_mul_six (r : ℕ) :
    ((r + 2).choose 3 : ℝ) * 6 = r * (r + 1) * (r + 2) := by
  have : (r + 2).choose 3 * 6 = r * (r + 1) * (r + 2) := by
    rw [mul_comm, (by rfl : 6 = Nat.factorial 3), ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
    ring
  exact_mod_cast this

private lemma sum_choose_two (r : ℕ) :
    ∑ i ∈ range (r + 1), (i + 1).choose 2 = (r + 2).choose 3 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ']

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- **Theorem 1.1** of Song: a polytope of dimension at least `r` has `2 * r` vertices whose
translates of any finite subset of the polytope cover at least as much as Freiman's lemma predicts,
up to an error depending only on `r`. -/
theorem exists_subset_card_le_two_mul_forall_le_card_add {Q : Finset E} {r : ℕ} (hr : 1 ≤ r)
    (hrank : r ≤ affineRank (Q : Set E)) :
    ∃ T ⊆ Q, #T ≤ 2 * r ∧ ∀ A : Finset E, (A : Set E) ⊆ convexHull ℝ (Q : Set E) →
      (r + 1) * #A ≤ #(A + T) + (r + 2).choose 3 := by
  classical
  set W := vectorSpan ℝ (Q : Set E) with hW
  set n := finrank ℝ W with hn
  have hrn : r ≤ n := hrank
  have hsubW : ((Q - Q : Finset E) : Set E) ⊆ W := by
    rw [coe_sub, hW, vectorSpan_def]
    exact Submodule.subset_span
  set V : Finset W := (Q - Q).subtype (· ∈ W)
  have hVimage : W.subtype '' (V : Set W) = ((Q - Q : Finset E) : Set E) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_subtype.1 hy
    · exact fun hx ↦ ⟨⟨x, hsubW hx⟩, mem_subtype.2 hx, rfl⟩
  have hneg : ∀ v ∈ V, -v ∈ V := by
    intro v hv
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.1 (mem_subtype.1 hv)
    exact mem_subtype.2 (mem_sub.2 ⟨b, hb, a, ha, by rw [NegMemClass.coe_neg, ← hab, neg_sub]⟩)
  have hVspan : Submodule.span ℝ (V : Set W) = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, hVimage, Submodule.map_top, Submodule.range_subtype, hW,
      vectorSpan_def, coe_sub]
    rfl
  obtain ⟨h, hK, hmax, hext⟩ := exists_basis_forall_mem_extremePoints hn.symm V hneg hVspan
  set K := convexHull ℝ (V : Set W)
  set P := convexHull ℝ (Q : Set E)
  have hPP : P - P = convexHull ℝ ((Q - Q : Finset E) : Set E) := by
    rw [coe_sub, convexHull_sub]
  have hPW : P - P ⊆ W := hPP ▸ convexHull_min hsubW W.convex
  have hKP : ∀ x : W, x ∈ K ↔ (x : E) ∈ P - P := by
    intro x
    rw [hPP, ← hVimage, ← W.subtype.image_convexHull]
    exact ⟨fun hx ↦ Set.mem_image_of_mem _ hx, fun ⟨y, hy, hyx⟩ ↦
      W.injective_subtype hyx ▸ hy⟩
  -- the periods
  have hdiff : ∀ j : Fin r, ∃ x ∈ Q, ∃ y ∈ Q, x - y = (h (Fin.castLE hrn j) : E) := by
    intro j
    have hj := hext _ (hK (Fin.castLE hrn j)) (Submodule.subset_span (Set.mem_range_self _))
      (h.ne_zero _)
    exact mem_sub.1 (mem_subtype.1 (extremePoints_convexHull_subset hj))
  choose x hx y hy hxy using hdiff
  set T := univ.image x ∪ univ.image y
  refine ⟨T, union_subset (image_subset_iff.2 fun j _ ↦ hx j)
    (image_subset_iff.2 fun j _ ↦ hy j), ?_, fun A hA ↦ ?_⟩
  · grw [card_union_le, card_image_le, card_image_le, card_univ, Fintype.card_fin, two_mul]
  have hperiod : (fun j ↦ x j - y j) = fun j ↦ W.subtype (h (Fin.castLE hrn j)) := funext hxy
  have hind : LinearIndependent ℤ fun j ↦ x j - y j := by
    rw [hperiod]
    exact ((h.linearIndependent.map' W.subtype W.ker_subtype).comp _
      (Fin.castLE_injective hrn)).restrict_scalars' ℤ
  have hmemx : ∀ j, x j ∈ T := fun j ↦ mem_union_left _ (mem_image_of_mem x (mem_univ j))
  have hmemy : ∀ j, y j ∈ T := fun j ↦ mem_union_right _ (mem_image_of_mem y (mem_univ j))
  have hsum := sum_card_image_mk_le_card_add (a := y) (b := x) hind (A := A) hmemy hmemx
    ⟨_, hmemx ⟨0, hr⟩⟩
  have hloss : ∀ i ∈ range (r + 1), #A ≤ #(A.image (QuotientAddGroup.mk'
      (AddSubgroup.closure ((fun j ↦ x j - y j) '' {j : Fin r | j.val < i})))) +
      (i + 1).choose 2 := by
    intro i hi
    refine card_le_card_image_mk_add ((mem_range_succ_iff.1 hi).trans hrn)
      hKP h hK hmax hext hPW hA fun z hz ↦ ?_
    have hle : AddSubgroup.closure ((fun j ↦ x j - y j) '' {j : Fin r | j.val < i}) ≤
        ((Submodule.span ℤ (h '' {j | j.val < i})).map
          (W.subtype.restrictScalars ℤ)).toAddSubgroup := by
      refine (AddSubgroup.closure_le _).2 (Set.image_subset_iff.2 fun j hj ↦ ?_)
      exact ⟨h (Fin.castLE hrn j), Submodule.subset_span (Set.mem_image_of_mem _ hj), (hxy j).symm⟩
    obtain ⟨w, hw, hwz⟩ := hle hz
    exact ⟨w, hwz, hw⟩
  have := sum_le_sum hloss
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_choose_two] at this
  omega

/-- The theorem of Song for finite subsets of `ι → ℤ` of rank at least `r`. -/
lemma exists_subset_card_add_ge_of_le_rank {ι : Type*} [Finite ι] [DecidableEq (ι → ℤ)]
    {X : Finset (ι → ℤ)} {r : ℕ} (hr : 1 ≤ r) (hrank : r ≤ rank X) :
    ∃ T ⊆ X, #T ≤ 2 * r ∧ (r + 1) * #X ≤ #(X + T) + (r + 2).choose 3 := by
  classical
  have := Fintype.ofFinite ι
  have h := exists_subset_card_le_two_mul_forall_le_card_add (Q := X.image (toReal ι)) hr
    (by rwa [coe_image])
  obtain ⟨T, hT, hcard, hadd⟩ := h
  obtain ⟨T', hT', rfl⟩ := subset_image_iff.1 hT
  rw [card_image_of_injective _ toReal_injective] at hcard
  refine ⟨T', hT', hcard, ?_⟩
  have := hadd _ (subset_convexHull ℝ _)
  rwa [← image_add, card_image_of_injective _ toReal_injective,
    card_image_of_injective _ toReal_injective] at this

end CountingDoubling
