/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
public import Mathlib.Analysis.Normed.Module.Basic -- shake: keep
import CountingSetsWithGivenDoublingViaDimension.Translates.Heller
import CountingSetsWithGivenDoublingViaDimension.Translates.Periods
import CountingSetsWithGivenDoublingViaDimension.Translates.VertexBasis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.AddTorsor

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

* `exists_subset_card_add_ge_of_le_rank`: the theorem for finite subsets of `ι → ℤ`.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A difference of points of `P` which is a vertex of `P - P` is such a difference only once. -/
private lemma eq_of_sub_mem_extremePoints {P : Set E} {a a' b b' : E} (ha : a ∈ P) (ha' : a' ∈ P)
    (hb : b ∈ P) (hb' : b' ∈ P) (hext : a - a' ∈ (P - P).extremePoints ℝ) (h : a - a' = b - b') :
    a = b := by
  have hsum : a - b' + (b - a') = (2 : ℝ) • (a - a') := by
    rw [two_smul]
    nth_rw 2 [h]
    abel
  have hmid : a - a' ∈ openSegment ℝ (a - b') (b - a') := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← smul_add, hsum, smul_smul]
    norm_num
  obtain ⟨-, hends⟩ := mem_extremePoints.1 hext
  obtain ⟨h₁, -⟩ := hends _ (Set.sub_mem_sub ha hb') _ (Set.sub_mem_sub hb ha') hmid
  rw [sub_right_inj.1 h₁] at h
  exact sub_left_injective h

/-- A vertex of the part of a set inside a submodule containing it is a vertex of the set. -/
private lemma mem_extremePoints_of_preimage_val {W : Submodule ℝ E} {s : Set E} (hsW : s ⊆ W)
    {y : W} (hy : y ∈ (Subtype.val ⁻¹' s : Set W).extremePoints ℝ) :
    (y : E) ∈ s.extremePoints ℝ := by
  have hys : y ∈ (Subtype.val ⁻¹' s : Set W) := extremePoints_subset hy
  refine mem_extremePoints.2 ⟨hys, ?_⟩
  rintro u hu w hw ⟨a, b, ha, hb, hab, hcomb⟩
  obtain ⟨-, hends⟩ := mem_extremePoints.1 hy
  obtain ⟨h₁, h₂⟩ := hends ⟨u, hsW hu⟩ hu ⟨w, hsW hw⟩ hw ⟨a, b, ha, hb, hab, Subtype.ext hcomb⟩
  exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩

/-- The points identified by `f` lose at most half as many points as they form ordered pairs. -/
private lemma two_mul_card_le_two_mul_card_image_add {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) : 2 * #A ≤ 2 * #(A.image f) + #(A.offDiag.filter fun (x, y) ↦ f x = f y) := by
  classical
  have hpairs : A.offDiag.filter (fun (x, y) ↦ f x = f y) =
      (A.image f).biUnion fun z ↦ {x ∈ A | f x = z}.offDiag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hxy⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩, hne⟩
    · rintro ⟨z, -, ⟨hx, rfl⟩, ⟨hy, hyz⟩, hne⟩
      exact ⟨⟨hx, hy, hne⟩, hyz.symm⟩
  have hdisj : (A.image f : Set β).PairwiseDisjoint fun z ↦ {x ∈ A | f x = z}.offDiag := by
    intro z _ w _ hzw
    rw [Function.onFun, disjoint_left]
    grind
  rw [hpairs, card_biUnion hdisj, card_eq_sum_card_image f A, card_eq_sum_ones (A.image f),
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  have hpos : 0 < #{y ∈ A | f y = f x} := card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩
  rw [offDiag_card]
  obtain ⟨n, hn⟩ : ∃ n, #{y ∈ A | f y = f x} = n := ⟨_, rfl⟩
  rw [hn] at hpos ⊢
  obtain rfl | rfl | h : n = 1 ∨ n = 2 ∨ 3 ≤ n := by grind
  · simp
  · simp
  · have := Nat.mul_le_mul_right n h
    grind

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
    have hne (a : Fin i) (b : Fin k) : Fin.castAdd k a ≠ Fin.natAdd i b := by
      simp [Fin.ext_iff]
      grind
    ext (x | x) (y | y)
    · simp [Basis.toMatrix_apply, hw, map_sum, Finsupp.single_apply, Fin.castAdd_inj]
    · simp [Basis.toMatrix_apply, hw, (hne _ _).symm]
    · simp [Basis.toMatrix_apply, hw, map_sum, hne]
    · simp [Basis.toMatrix_apply, hw, Finsupp.single_apply, Matrix.one_apply]
  rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_transpose]
  exact (RingHom.map_det (Int.castRingHom ℝ) (Matrix.of z)).symm

/-- The coefficients in the first `i` vectors of a maximal basis of `K` of points of `K` form a
unimodular family. -/
private lemma isUnimodularFamily_of_sum_smul_mem {i k : ℕ} {K : Set E}
    (h : Basis (Fin (i + k)) ℝ E) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin (i + k) → E, (∀ a, z a ∈ K) → |h.det z| ≤ 1) {S : Set (Fin i → ℤ)}
    (hS : ∀ c ∈ S, ∑ j, (c j : ℝ) • h (Fin.castAdd k j) ∈ K) : IsUnimodularFamily S := by
  intro z hz
  have hrow (a) : ∑ j, (z a j : ℝ) • h (Fin.castAdd k j) ∈ K := by
    obtain ha | ⟨j, hj⟩ := hz a
    · exact hS _ ha
    · simpa [hj, Pi.single_apply, ite_smul] using hK (Fin.castAdd k j)
  have happend (a) : Fin.append (fun a ↦ ∑ j, (z a j : ℝ) • h (Fin.castAdd k j))
      (fun a ↦ h (Fin.natAdd i a)) a ∈ K := by
    induction a using Fin.addCases with
    | left a => simpa using hrow a
    | right a => simpa using hK _
  have := hmax _ happend
  rw [det_sum_smul_append] at this
  exact_mod_cast this

/-- A lattice of the first `i` vectors of a maximal basis of `K` has at most `i * (i + 1)` nonzero
points in `K`. -/
private lemma card_le_of_forall_mem_span {n i : ℕ} (hi : i ≤ n) {K : Set E}
    (h : Basis (Fin n) ℝ E) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → E, (∀ a, z a ∈ K) → |h.det z| ≤ 1) {D : Finset E} (hD0 : 0 ∉ D)
    (hDK : ∀ x ∈ D, x ∈ K) (hD : ∀ x ∈ D, x ∈ Submodule.span ℤ (h '' {j | j.val < i})) :
    #D ≤ i * (i + 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have himage : h '' {j : Fin (i + k) | j.val < i} = Set.range fun j ↦ h (Fin.castAdd k j) := by
    rw [← Fin.range_castLE (Nat.le_add_right i k), ← Set.range_comp]
    rfl
  have hcoeff (x) (hx : x ∈ D) : ∃ c : Fin i → ℤ, ∑ j, (c j : ℝ) • h (Fin.castAdd k j) = x := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (himage ▸ hD x hx)
    refine ⟨c, ?_⟩
    rw [← hc]
    congr with j
    exact Int.cast_smul_eq_zsmul ℝ _ _
  choose! c hc using hcoeff
  have hinj : Set.InjOn c D :=
    Set.LeftInvOn.injOn (f₁' := fun c ↦ ∑ j, (c j : ℝ) • h (Fin.castAdd k j)) hc
  rw [← card_image_of_injOn hinj]
  refine card_le_of_isUnimodularFamily ?_ (isUnimodularFamily_of_sum_smul_mem h hK hmax ?_)
  · rw [mem_image]
    rintro ⟨x, hx, h0⟩
    have : x = 0 := by
      rw [← hc x hx, h0]
      simp
    exact hD0 (this ▸ hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [hc x hx]
    exact hDK x hx

/-- The lattice of the first `i` vectors of a basis given by Lemma 2.3 on the differences of `P`
identifies at most `i * (i + 1)` ordered pairs of distinct points of `P`. -/
private lemma card_offDiag_filter_le {W : Submodule ℝ E} {n i : ℕ} (hi : i ≤ n) {P : Set E}
    {K : Set W} (hKP : K = Subtype.val ⁻¹' (P - P)) (h : Basis (Fin n) ℝ W) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → W, (∀ a, z a ∈ K) → |h.det z| ≤ 1)
    (hext : ∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ)
    (hPW : P - P ⊆ W) {A : Finset E} (hA : (A : Set E) ⊆ P) {Γ : AddSubgroup E}
    (hΓ : ∀ x ∈ Γ, ∃ y : W, (y : E) = x ∧ y ∈ Submodule.span ℤ (h '' {j | j.val < i}))
    [DecidableEq (E ⧸ Γ)] :
    #(A.offDiag.filter fun (x, y) ↦ QuotientAddGroup.mk' Γ x = QuotientAddGroup.mk' Γ y) ≤
      i * (i + 1) := by
  classical
  have hpair : ∀ x y, (x, y) ∈ A.offDiag.filter
      (fun (x, y) ↦ QuotientAddGroup.mk' Γ x = QuotientAddGroup.mk' Γ y) →
      ∃ d : W, (d : E) = x - y ∧ d ∈ Submodule.span ℤ (h '' {j | j.val < i}) ∧ d ≠ 0 ∧
        d ∈ K := by
    intro x y hp
    obtain ⟨hp, hxy⟩ := mem_filter.1 hp
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.1 hp
    have hmem : x - y ∈ Γ := by
      have := QuotientAddGroup.eq.1 hxy.symm
      rwa [neg_add_eq_sub] at this
    obtain ⟨d, hd, hdspan⟩ := hΓ _ hmem
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hne (sub_eq_zero.1 hd.symm)
    refine ⟨d, hd, hdspan, hd0, ?_⟩
    rw [hKP, Set.mem_preimage, hd]
    exact Set.sub_mem_sub (hA hx) (hA hy)
  choose! d hd hdspan hd0 hdK using hpair
  have hinj : Set.InjOn (fun (x, y) ↦ d x y : E × E → W) ↑(A.offDiag.filter
      fun (x, y) ↦ QuotientAddGroup.mk' Γ x = QuotientAddGroup.mk' Γ y) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq hpq
    dsimp only at hpq
    have hsub : x - y = x' - y' := (hd _ _ hp).symm.trans (hpq ▸ hd _ _ hq)
    have hvertex : d x y ∈ K.extremePoints ℝ := hext _ (hdK _ _ hp)
      (Submodule.span_mono (Set.image_subset_range _ _) (hdspan _ _ hp)) (hd0 _ _ hp)
    rw [hKP] at hvertex
    have hvertex' := mem_extremePoints_of_preimage_val hPW hvertex
    rw [hd _ _ hp] at hvertex'
    obtain ⟨hp, -⟩ := mem_filter.1 hp
    obtain ⟨hq, -⟩ := mem_filter.1 hq
    obtain ⟨hx, hy, -⟩ := mem_offDiag.1 hp
    obtain ⟨hx', hy', -⟩ := mem_offDiag.1 hq
    obtain rfl := eq_of_sub_mem_extremePoints (hA hx) (hA hy) (hA hx') (hA hy') hvertex' hsub
    rw [sub_right_inj.1 hsub]
  rw [← card_image_of_injOn hinj]
  refine card_le_of_forall_mem_span hi h hK hmax ?_ ?_ ?_
  · rw [mem_image]
    rintro ⟨⟨x, y⟩, hp, h0⟩
    exact hd0 x y hp h0
  · rw [forall_mem_image]
    rintro ⟨x, y⟩ hp
    exact hdK x y hp
  · rw [forall_mem_image]
    rintro ⟨x, y⟩ hp
    exact hdspan x y hp

/-- Modulo the first `i` periods, `A` loses at most `(i + 1).choose 2` points. -/
private lemma card_le_card_image_mk_add {W : Submodule ℝ E} {n i : ℕ} (hi : i ≤ n) {P : Set E}
    {K : Set W} (hKP : K = Subtype.val ⁻¹' (P - P)) (h : Basis (Fin n) ℝ W) (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → W, (∀ a, z a ∈ K) → |h.det z| ≤ 1)
    (hext : ∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ)
    (hPW : P - P ⊆ W) {A : Finset E} (hA : (A : Set E) ⊆ P) {Γ : AddSubgroup E}
    (hΓ : ∀ x ∈ Γ, ∃ y : W, (y : E) = x ∧ y ∈ Submodule.span ℤ (h '' {j | j.val < i}))
    [DecidableEq (E ⧸ Γ)] :
    #A ≤ #(A.image (QuotientAddGroup.mk' Γ)) + (i + 1).choose 2 := by
  classical
  have hloss := two_mul_card_le_two_mul_card_image_add A (QuotientAddGroup.mk' Γ)
  have hpairs := card_offDiag_filter_le hi hKP h hK hmax hext hPW hA hΓ
  have hchoose : (i + 1).choose 2 * 2 = i * (i + 1) := by
    rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _),
      Nat.add_sub_cancel, mul_comm]
  grind

/-- Lemma 2.3 applied to the differences of the convex hull of `Q`. -/
private lemma exists_basis_sub_convexHull [FiniteDimensional ℝ E] (Q : Finset E) {n : ℕ}
    (hn : finrank ℝ (vectorSpan ℝ (Q : Set E)) = n) {K : Set (vectorSpan ℝ (Q : Set E))}
    (hK : K = Subtype.val ⁻¹' (convexHull ℝ (Q : Set E) - convexHull ℝ (Q : Set E))) :
    ∃ h : Basis (Fin n) ℝ (vectorSpan ℝ (Q : Set E)), (∀ j, h j ∈ K) ∧
      (∀ z : Fin n → vectorSpan ℝ (Q : Set E), (∀ i, z i ∈ K) → |h.det z| ≤ 1) ∧
      (∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ) ∧
      ∀ j, (h j : E) ∈ (Q : Set E) - Q := by
  classical
  subst hK
  set W := vectorSpan ℝ (Q : Set E) with hW
  have hsubW : (Q : Set E) - Q ⊆ W := by
    rw [hW, vectorSpan_def]
    exact Submodule.subset_span
  set V : Finset W := (Q - Q).subtype (· ∈ W)
  have hV : W.subtype '' (V : Set W) = (Q : Set E) - Q := by
    ext x
    rw [← coe_sub]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_subtype.1 hy
    · intro hx
      have hxW : x ∈ W := hsubW (by rwa [← coe_sub])
      exact ⟨⟨x, hxW⟩, mem_subtype.2 hx, rfl⟩
  have hneg (v : W) (hv : v ∈ V) : -v ∈ V := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sub.1 (mem_subtype.1 hv)
    exact mem_subtype.2 (mem_sub.2 ⟨b, hb, a, ha, by simp [← hab]⟩)
  have hspan : Submodule.span ℝ (V : Set W) = ⊤ := by
    refine Submodule.map_injective_of_injective W.injective_subtype ?_
    rw [Submodule.map_span, hV, Submodule.map_top, Submodule.range_subtype, hW, vectorSpan_def]
    rfl
  have hKV : convexHull ℝ (V : Set W) =
      Subtype.val ⁻¹' (convexHull ℝ (Q : Set E) - convexHull ℝ (Q : Set E)) := by
    refine W.injective_subtype.image_injective ?_
    rw [W.subtype.image_convexHull, hV, convexHull_sub]
    refine (Set.image_preimage_eq_of_subset ?_).symm
    rw [Submodule.coe_subtype, Subtype.range_coe_subtype, ← convexHull_sub]
    exact convexHull_min hsubW W.convex
  obtain ⟨h, hhK, hmax, hext⟩ := exists_basis_forall_mem_extremePoints hn V hneg hspan
  rw [hKV] at hhK hmax hext
  refine ⟨h, hhK, hmax, hext, ?_⟩
  intro j
  have := hext _ (hhK j) (Submodule.subset_span (Set.mem_range_self j)) (h.ne_zero j)
  rw [← hKV] at this
  rw [← hV]
  exact Set.mem_image_of_mem _ (extremePoints_convexHull_subset this)

/-- A difference of the first `i` periods lies in the lattice of the first `i` vectors of `h`. -/
private lemma exists_mem_span_of_mem_closure {W : Submodule ℝ E} {n r i : ℕ}
    (h : Basis (Fin n) ℝ W) (hrn : r ≤ n) {x : E} (hx : x ∈ AddSubgroup.closure
      ((fun j ↦ (h (Fin.castLE hrn j) : E)) '' {j : Fin r | j.val < i})) :
    ∃ y : W, (y : E) = x ∧ y ∈ Submodule.span ℤ (h '' {j | j.val < i}) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup] at hx
  have hsub : (fun j ↦ (h (Fin.castLE hrn j) : E)) '' {j : Fin r | j.val < i} ⊆
      W.subtype.restrictScalars ℤ '' (h '' {j | j.val < i}) := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, Set.mem_image_of_mem h (by simpa : Fin.castLE hrn j ∈ {j : Fin n | j.val < i}), rfl⟩
  have := Submodule.span_mono hsub hx
  rw [Submodule.span_image, Submodule.mem_map] at this
  obtain ⟨y, hy, rfl⟩ := this
  exact ⟨y, rfl, hy⟩

lemma choose_add_two_three_mul_six (r : ℕ) :
    ((r + 2).choose 3 : ℝ) * 6 = r * (r + 1) * (r + 2) := by
  have : (r + 2).choose 3 * Nat.factorial 3 = r * (r + 1) * (r + 2) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ]
    ring
  exact_mod_cast this

private lemma sum_choose_two (r : ℕ) :
    ∑ i ∈ range (r + 1), (i + 1).choose 2 = (r + 2).choose 3 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ']

/-- **Theorem 1.1** of Song: a polytope of dimension at least `r` has `2 * r` vertices whose
translates of any finite subset of the polytope cover at least as much as Freiman's lemma predicts,
up to an error depending only on `r`. -/
private lemma exists_subset_card_le_two_mul_forall_le_card_add [FiniteDimensional ℝ E]
    [DecidableEq E] {Q : Finset E} {r : ℕ} (hr : 1 ≤ r) (hrank : r ≤ affineRank (Q : Set E)) :
    ∃ T ⊆ Q, #T ≤ 2 * r ∧ ∀ A : Finset E, (A : Set E) ⊆ convexHull ℝ (Q : Set E) →
      (r + 1) * #A ≤ #(A + T) + (r + 2).choose 3 := by
  classical
  set W := vectorSpan ℝ (Q : Set E) with hW
  set P := convexHull ℝ (Q : Set E)
  set K : Set W := Subtype.val ⁻¹' (P - P) with hKP
  obtain ⟨h, hK, hmax, hext, hQ⟩ := exists_basis_sub_convexHull Q rfl hKP
  have hrn : r ≤ finrank ℝ W := hrank
  have hdiff (j : Fin r) : ∃ x ∈ Q, ∃ y ∈ Q, x - y = (h (Fin.castLE hrn j) : E) := hQ _
  choose x hx y hy hxy using hdiff
  refine ⟨univ.image x ∪ univ.image y, ?_, ?_, ?_⟩
  · simp [union_subset_iff, image_subset_iff, hx, hy]
  · grw [card_union_le, card_image_le, card_image_le, card_univ, Fintype.card_fin, two_mul]
  intro A hA
  have hind : LinearIndependent ℤ fun j ↦ x j - y j := by
    simp_rw [hxy]
    exact ((h.linearIndependent.map' W.subtype W.ker_subtype).comp _
      (Fin.castLE_injective hrn)).restrict_scalars' ℤ
  have hmemx (j) : x j ∈ univ.image x ∪ univ.image y :=
    mem_union_left _ (mem_image_of_mem x (mem_univ j))
  have hmemy (j) : y j ∈ univ.image x ∪ univ.image y :=
    mem_union_right _ (mem_image_of_mem y (mem_univ j))
  have hsum := sum_card_image_mk_le_card_add (a := y) (b := x) hind (A := A) hmemy hmemx
    ⟨_, hmemx ⟨0, hr⟩⟩
  rw [funext hxy] at hsum
  have hPW : P - P ⊆ W := by
    rw [← convexHull_sub, hW, vectorSpan_def]
    exact convexHull_min Submodule.subset_span (Submodule.convex _)
  have hloss (i) (hi : i ∈ range (r + 1)) : #A ≤ #(A.image (QuotientAddGroup.mk'
      (AddSubgroup.closure ((fun j ↦ (h (Fin.castLE hrn j) : E)) '' {j : Fin r | j.val < i})))) +
      (i + 1).choose 2 :=
    card_le_card_image_mk_add ((mem_range_succ_iff.1 hi).trans hrn) hKP h hK hmax hext hPW hA
      fun _ ↦ exists_mem_span_of_mem_closure h hrn
  have := sum_le_sum hloss
  rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_choose_two] at this
  grind

/-- The theorem of Song for finite subsets of `ι → ℤ` of rank at least `r`. -/
lemma exists_subset_card_add_ge_of_le_rank {ι : Type*} [Finite ι] [DecidableEq (ι → ℤ)]
    {X : Finset (ι → ℤ)} {r : ℕ} (hr : 1 ≤ r) (hrank : r ≤ rank X) :
    ∃ T ⊆ X, #T ≤ 2 * r ∧ (r + 1) * #X ≤ #(X + T) + (r + 2).choose 3 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨T, hT, hcard, hadd⟩ := exists_subset_card_le_two_mul_forall_le_card_add
    (Q := X.image (toReal ι)) hr (by rwa [coe_image])
  obtain ⟨T', hT', rfl⟩ := subset_image_iff.1 hT
  rw [card_image_of_injective _ toReal_injective] at hcard
  refine ⟨T', hT', hcard, ?_⟩
  have := hadd _ (subset_convexHull ℝ _)
  rwa [← image_add, card_image_of_injective _ toReal_injective,
    card_image_of_injective _ toReal_injective] at this

end CountingDoubling
