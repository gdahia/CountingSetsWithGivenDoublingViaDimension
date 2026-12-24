/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Linarith

/-!
# A basis of vertices with a unimodular lattice

Let `K` be the convex hull of a finite symmetric spanning set of a real vector space `E`. There is a
basis `h` of `E` made of points of `K`, maximal in the sense that `|h.det z| ≤ 1` for all tuples `z`
of points of `K`, such that every nonzero point of `K` in the lattice of `h` is a vertex of `K`.
This is Lemma 2.3 of Song, *Few translates via period lattices*, hexagon:2612.07036.

The proof is by induction on the dimension. A vector `v` of a maximal basis is fixed and `K` is
projected along it. The basis of the projection is lifted to `K` by a linear function lying above
the top of the fibres over one half of the lattice points.

## Main statements

* `CountingDoubling.exists_basis_forall_mem_extremePoints`
-/

public section

open Finset Module
open scoped Matrix Pointwise

namespace CountingDoubling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of a finite set that are vertices of its convex hull already span the hull. -/
private lemma convexHull_filter_extremePoints (V : Finset E)
    [DecidablePred (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E)))] :
    convexHull ℝ ((V.filter (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E)))) : Set E) =
      convexHull ℝ (V : Set E) := by
  refine (convexHull_mono (coe_subset.2 (filter_subset _ _))).antisymm ?_
  have hcompact := (V.filter (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E))))
    |>.finite_toSet.isCompact_convexHull ℝ
  refine (closure_convexHull_extremePoints (V.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)).ge.trans (closure_minimal (convexHull_mono ?_) hcompact.isClosed)
  intro x hx
  exact mem_filter.2 ⟨extremePoints_convexHull_subset hx, hx⟩

private lemma neg_mem_extremePoints {K : Set E} (hneg : ∀ x ∈ K, -x ∈ K) {v : E}
    (hv : v ∈ K.extremePoints ℝ) : -v ∈ K.extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨hneg _ hv.1, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  obtain ⟨h1, h2⟩ := (mem_extremePoints.1 hv).2 _ (hneg x hx) _ (hneg y hy)
    ⟨a, b, ha, hb, hab, by rw [smul_neg, smul_neg, ← neg_add, h, neg_neg]⟩
  exact ⟨neg_eq_iff_eq_neg.1 h1, neg_eq_iff_eq_neg.1 h2⟩

/-- A multilinear function bounded by one on a set is bounded by one on its convex hull. -/
private lemma abs_le_one_of_mem_convexHull {n : ℕ} (f : E [⋀^Fin n]→ₗ[ℝ] ℝ) {V : Set E}
    (h : ∀ z : Fin n → E, (∀ i, z i ∈ V) → |f z| ≤ 1) {z : Fin n → E}
    (hz : ∀ i, z i ∈ convexHull ℝ V) : |f z| ≤ 1 := by
  have key : ∀ s : Finset (Fin n), ∀ z : Fin n → E, (∀ i, z i ∈ convexHull ℝ V) →
      (∀ i ∉ s, z i ∈ V) → |f z| ≤ 1 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun z _ hV ↦ h z fun i ↦ hV i (notMem_empty i)
    | insert j s _ ih =>
      intro z hz hV
      have hsub : V ⊆ f.toMultilinearMap.toLinearMap z j ⁻¹' Set.Icc (-1) 1 := by
        intro x hx
        refine abs_le.1 (ih (Function.update z j x) (fun i ↦ ?_) fun i hi ↦ ?_)
        · obtain rfl | hij := eq_or_ne i j
          · simpa using subset_convexHull ℝ V hx
          · simpa [hij] using hz i
        · obtain rfl | hij := eq_or_ne i j
          · simpa
          · rw [Function.update_of_ne hij]
            exact hV i (by grind)
      have := convexHull_min hsub ((convex_Icc _ _).linear_preimage _) (hz j)
      rw [Set.mem_preimage, MultilinearMap.toLinearMap_apply, Function.update_eq_self] at this
      exact abs_le.2 this
  exact key univ z hz fun i hi ↦ (hi (mem_univ i)).elim

/-- The determinant of a basis with one vector replaced is the corresponding coordinate. -/
private lemma det_update_eq_repr {n : ℕ} (h : Basis (Fin n) ℝ E) (x : E) (j : Fin n) :
    h.det (Function.update h j x) = h.repr x j := by
  conv_lhs => rw [← h.sum_repr x]
  rw [AlternatingMap.map_update_sum, sum_eq_single j]
  · rw [AlternatingMap.map_update_smul, Function.update_eq_self, h.det_self, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [AlternatingMap.map_update_smul, h.det.map_update_self _ hij.symm, smul_zero]
  · simp

/-- Coordinates in a maximal basis made of points of `K` are at most one on `K`. -/
private lemma abs_repr_le_one {n : ℕ} {K : Set E} {h : Basis (Fin n) ℝ E} (hK : ∀ j, h j ∈ K)
    (hmax : ∀ z : Fin n → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1) {x : E} (hx : x ∈ K) (j : Fin n) :
    |h.repr x j| ≤ 1 := by
  rw [← det_update_eq_repr]
  refine hmax _ fun i ↦ ?_
  obtain rfl | hij := eq_or_ne i j
  · simpa
  · simpa [hij] using hK i

/-- A point of `K` over a vertex of the projection that is extreme in its fibre is a vertex. -/
private lemma mem_extremePoints_of_isMaxOn {F : Type*} [AddCommGroup F] [Module ℝ F] {K : Set E}
    (π : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ) (hinj : ∀ x y, π x = π y → φ x = φ y → x = y) {y : E}
    (hy : y ∈ K) (hπ : π y ∈ (π '' K).extremePoints ℝ) (hmax : ∀ x ∈ K, π x = π y → φ x ≤ φ y) :
    y ∈ K.extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨hy, fun x₁ h₁ x₂ h₂ hseg ↦ ?_⟩
  have hπseg : π y ∈ openSegment ℝ (π x₁) (π x₂) := by
    rw [← π.coe_toAffineMap, ← image_openSegment]
    exact Set.mem_image_of_mem _ hseg
  obtain ⟨hx₁, hx₂⟩ := (mem_extremePoints.1 hπ).2 _ (Set.mem_image_of_mem π h₁) _
    (Set.mem_image_of_mem π h₂) hπseg
  obtain ⟨a, b, ha, hb, hab, hyx⟩ := hseg
  have hφ : a * φ x₁ + b * φ x₂ = φ y := by rw [← hyx]; simp
  have hle₁ := hmax x₁ h₁ hx₁
  have hle₂ := hmax x₂ h₂ hx₂
  have hsum : a * (φ y - φ x₁) + b * (φ y - φ x₂) = 0 := by linear_combination hab * φ y - hφ
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.2 hle₁))
    (mul_nonneg hb.le (sub_nonneg.2 hle₂))).1 hsum
  exact ⟨hinj _ _ hx₁ (by grind [mul_eq_zero]), hinj _ _ hx₂ (by grind [mul_eq_zero])⟩

/-- Among the linear functions above `u` on a set of points spanning the space in an open
half-space, some function touches `u` at a spanning set of points. -/
private lemma exists_dual_le_span_eq_top {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (P : Finset F) (η : Dual ℝ F) (hη : ∀ p ∈ P, 0 < η p)
    (hP : Submodule.span ℝ (P : Set F) = ⊤) (u : F → ℝ) :
    ∃ ℓ : Dual ℝ F, (∀ p ∈ P, u p ≤ ℓ p) ∧
      Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p} = ⊤ := by
  classical
  let good (k : ℕ) : Prop := ∃ ℓ : Dual ℝ F, (∀ p ∈ P, u p ≤ ℓ p) ∧
    finrank ℝ (Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p}) = k
  obtain ⟨M, hM⟩ := (P.image fun p ↦ u p / η p).bddAbove
  have hfeas : ∀ p ∈ P, u p ≤ (M • η) p := by
    intro p hp
    rw [LinearMap.smul_apply, smul_eq_mul, ← div_le_iff₀ (hη p hp)]
    exact hM (mem_image_of_mem _ hp)
  have hgood : good (Nat.findGreatest good (finrank ℝ F)) :=
    Nat.findGreatest_spec (Submodule.finrank_le _) ⟨M • η, hfeas, rfl⟩
  obtain ⟨ℓ, hℓ, hrank⟩ := hgood
  refine ⟨ℓ, hℓ, by_contra fun hne ↦ ?_⟩
  set W := Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p}
  obtain ⟨δ, hδ0, hδW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  have hvanish : ∀ w ∈ W, δ w = 0 := by
    intro w hw
    have : δ w ∈ W.map δ := Submodule.mem_map_of_mem hw
    rwa [hδW, Submodule.mem_bot] at this
  obtain ⟨p, hp, hpδ⟩ : ∃ p ∈ P, δ p ≠ 0 := by
    by_contra! h0
    exact hδ0 (LinearMap.ext_on hP fun p hp ↦ by simp [h0 p hp])
  obtain ⟨ε, hε, hεW⟩ : ∃ ε : Dual ℝ F, ε p < 0 ∧ ∀ w ∈ W, ε w = 0 := by
    obtain h | h := hpδ.lt_or_gt
    · exact ⟨δ, h, hvanish⟩
    · exact ⟨-δ, by simpa using h, fun w hw ↦ by simp [hvanish w hw]⟩
  obtain ⟨q, hq, hmin⟩ := (P.filter fun q ↦ ε q < 0).exists_min_image
    (fun q ↦ (ℓ q - u q) / -ε q) ⟨p, mem_filter.2 ⟨hp, hε⟩⟩
  obtain ⟨hqP, hqε⟩ := mem_filter.1 hq
  set s := (ℓ q - u q) / -ε q with hs
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 (hℓ q hqP)) (by linarith)
  have hfeas' : ∀ x ∈ P, u x ≤ (ℓ + s • ε) x := by
    intro x hx
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    obtain h | h := lt_or_ge (ε x) 0
    · have := hmin x (mem_filter.2 ⟨hx, h⟩)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · linarith [hℓ x hx, mul_nonneg hs0 h]
  have hqW : q ∉ W := fun h ↦ hqε.ne (hεW q h)
  have hlt : W < Submodule.span ℝ {x | x ∈ P ∧ u x = (ℓ + s • ε) x} := by
    have hsub : W ≤ Submodule.span ℝ {x | x ∈ P ∧ u x = (ℓ + s • ε) x} := by
      refine Submodule.span_le.2 fun x hx ↦ Submodule.subset_span ⟨hx.1, ?_⟩
      rw [LinearMap.add_apply, LinearMap.smul_apply, hεW x (Submodule.subset_span hx), smul_zero,
        add_zero, hx.2]
    refine lt_of_le_of_ne hsub fun heq ↦ hqW (heq ▸ Submodule.subset_span ⟨hqP, ?_⟩)
    have : s * -ε q = ℓ q - u q := div_mul_cancel₀ _ (by linarith : -ε q ≠ 0)
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hrank] at h1
  exact h1.not_ge (Nat.le_findGreatest (Submodule.finrank_le _) ⟨_, hfeas', rfl⟩)

/-- The lattice of a basis `p` of vectors of a maximal basis `h` of `K` with `p` in `K` is that of
`h`. -/
private lemma abs_det_eq_one_and_span_eq {n : ℕ} {h p : Basis (Fin n) ℝ E}
    (hp : ∀ j, p j ∈ Submodule.span ℤ (Set.range h)) (hle : |h.det p| ≤ 1) :
    |h.det p| = 1 ∧ Submodule.span ℤ (Set.range p) = Submodule.span ℤ (Set.range h) := by
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hp j)
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ c j i
  have hM : h.toMatrix p = M.map (Int.castRingHom ℝ) := by
    ext i j
    rw [Basis.toMatrix_apply, ← hc j]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ]
    rw [h.repr_sum_self]
    rfl
  have hdet : h.det p = M.det := by
    rw [Basis.det_apply, hM]
    exact (RingHom.map_det (Int.castRingHom ℝ) M).symm
  have hne : M.det ≠ 0 := by
    intro h0
    exact (h.isUnit_det p).ne_zero (by rw [hdet, h0, Int.cast_zero])
  have hone : |M.det| = 1 := by
    refine le_antisymm ?_ (Int.one_le_abs hne)
    rw [hdet] at hle
    exact_mod_cast hle
  refine ⟨by rw [hdet]; exact_mod_cast hone, le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 ?_)⟩
  · exact Set.range_subset_iff.2 hp
  have hunit : IsUnit M.det := Int.isUnit_iff_abs_eq.2 hone
  refine Set.range_subset_iff.2 fun k ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).2
    ⟨fun j ↦ M⁻¹ j k, ?_⟩
  have hpj : ∀ j, p j = ∑ i, M i j • h i := fun j ↦ (hc j).symm
  simp_rw [hpj, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, mul_comm (M⁻¹ _ k), ← Matrix.mul_apply, M.mul_nonsing_inv hunit,
    Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- A maximal basis made of points of the finite set `V`. -/
private lemma exists_basis_maximal [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (V : Finset E) (hV : Submodule.span ℝ (V : Set E) = ⊤) :
    ∃ b : Basis (Fin n) ℝ E, (∀ j, b j ∈ V) ∧
      ∀ z : Fin n → E, (∀ i, z i ∈ V) → |b.det z| ≤ 1 := by
  classical
  obtain ⟨s, hsV, hsspan, hsind⟩ := exists_linearIndependent ℝ (V : Set E)
  set b₁ : Basis s ℝ E := Basis.mk hsind (by rw [Subtype.range_coe, hsspan, hV])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b₁
  set b₀ : Basis (Fin n) ℝ E :=
    b₁.reindex (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis b₁, hn]))
  have hb₀ : ∀ j, b₀ j ∈ V := by
    intro j
    simp only [b₀, b₁, Basis.reindex_apply, Basis.mk_apply]
    exact hsV (Subtype.coe_prop _)
  obtain ⟨w, hw, hmax⟩ := (Fintype.piFinset fun _ : Fin n ↦ V).exists_max_image
    (fun z ↦ |b₀.det z|) ⟨b₀, Fintype.mem_piFinset.2 hb₀⟩
  rw [Fintype.mem_piFinset] at hw
  have h1 : 1 ≤ |b₀.det w| := by
    have := hmax b₀ (Fintype.mem_piFinset.2 hb₀)
    rwa [b₀.det_self, abs_one] at this
  have hwne : b₀.det w ≠ 0 := abs_pos.1 (one_pos.trans_le h1)
  obtain ⟨hwind, hwspan⟩ := b₀.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hwne)
  set b : Basis (Fin n) ℝ E := Basis.mk hwind hwspan.ge
  have hbw : ⇑b = w := Basis.coe_mk _ _
  refine ⟨b, hbw ▸ hw, fun z hz ↦ ?_⟩
  have hz' := hmax z (Fintype.mem_piFinset.2 hz)
  have : b₀.det z = b₀.det w * b.det z := by
    conv_lhs => rw [b₀.det.eq_smul_basis_det b]
    rw [smul_apply, smul_eq_mul, hbw]
  rw [this, abs_mul] at hz'
  exact (mul_le_iff_le_one_right (one_pos.trans_le h1)).1 hz'

/-- A basis `p` of the projection lifts, with the vector `v` of the projection's kernel, to a basis
of the space whose coordinates are those of the projection and the height above `ℓ`. -/
private lemma exists_lifted_basis {m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (hm : finrank ℝ E = m + 1) (π : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ) {v : E}
    (s : F →ₗ[ℝ] E) (hdecomp : ∀ x, x = s (π x) + φ x • v) (p : Basis (Fin m) ℝ F)
    (ℓ : Dual ℝ F) (x : Fin m → E) (hx : ∀ j, x j = s (p j) + ℓ (p j) • v) :
    ∃ h : Basis (Fin (m + 1)) ℝ E, ⇑h = Fin.snoc x v ∧
      ∀ y, ⇑(h.repr y) = Fin.snoc (fun j ↦ p.repr (π y) j) (φ y - ℓ (π y)) := by
  set g : Fin (m + 1) → E := Fin.snoc x v
  have hcoord : ∀ y, y = ∑ i, (Fin.snoc (fun j ↦ p.repr (π y) j) (φ y - ℓ (π y)) :
      Fin (m + 1) → ℝ) i • g i := by
    intro y
    have hsπ : s (π y) = ∑ j, p.repr (π y) j • s (p j) := by
      have := congrArg s (p.sum_repr (π y))
      simp only [map_sum, map_smul] at this
      exact this.symm
    have hℓπ : ℓ (π y) = ∑ j, p.repr (π y) j * ℓ (p j) := by
      have := congrArg ℓ (p.sum_repr (π y))
      simp only [map_sum, map_smul, smul_eq_mul] at this
      exact this.symm
    rw [Fin.sum_univ_castSucc]
    simp_rw [g, Fin.snoc_castSucc, Fin.snoc_last, hx, smul_add, smul_smul]
    rw [sum_add_distrib, ← sum_smul, ← hsπ, ← hℓπ, add_assoc, ← add_smul, add_sub_cancel]
    exact hdecomp y
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range g) := by
    intro y _
    rw [hcoord y]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  set h : Basis (Fin (m + 1)) ℝ E :=
    basisOfTopLeSpanOfCardEqFinrank g hspan (by rw [hm, Fintype.card_fin])
  have hhg : ⇑h = g := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  refine ⟨h, hhg, fun y ↦ ?_⟩
  conv_lhs => rw [hcoord y]
  rw [← hhg, h.repr_sum_self]

/-- Against a basis whose coordinates extend those of the projection, the determinant of a basis
sharing its last vector is that of the projection. -/
private lemma det_eq_det_proj {m : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F] (π : E →ₗ[ℝ] F)
    (h b : Basis (Fin (m + 1)) ℝ E) (p : Basis (Fin m) ℝ F) (hb : b (Fin.last m) = h (Fin.last m))
    (hrepr : ∀ y (j : Fin m), h.repr y j.castSucc = p.repr (π y) j) :
    h.det b = p.det fun j ↦ π (b j.castSucc) := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_column _ (Fin.last m),
    sum_eq_single (Fin.last m)]
  · have hlast : h.toMatrix b (Fin.last m) (Fin.last m) = 1 := by
      rw [Basis.toMatrix_apply, hb, h.repr_self, Finsupp.single_eq_same]
    have hsub : (h.toMatrix b).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        p.toMatrix fun j ↦ π (b j.castSucc) := by
      ext i j
      simp [Basis.toMatrix_apply, hrepr]
    rw [hlast, hsub]
    simp [← two_mul, pow_mul]
  · intro i _ hi
    have : h.toMatrix b i (Fin.last m) = 0 := by
      rw [Basis.toMatrix_apply, hb, h.repr_self, Finsupp.single_eq_of_ne hi]
    rw [this, mul_zero, zero_mul]
  · simp

/-- Lifting step: a basis as in `exists_basis_forall_mem_extremePoints` for the projection of `K`
along a vector `v` of a maximal basis of `K` lifts to such a basis for `K`. -/
private lemma exists_basis_of_projection [FiniteDimensional ℝ E] {m : ℕ} {K : Set E}
    (hK : IsCompact K) (hneg : ∀ x ∈ K, -x ∈ K) (b : Basis (Fin (m + 1)) ℝ E)
    (hbK : ∀ j, b j ∈ K) (hbmax : ∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |b.det z| ≤ 1)
    (v : E) (hbv : b (Fin.last m) = v) (hv : v ∈ K.extremePoints ℝ) (φ : E →ₗ[ℝ] ℝ)
    (hφ : b.coord (Fin.last m) = φ) (π : E →ₗ[ℝ] LinearMap.ker φ)
    (hπ : ∀ x, (π x : E) = x - φ x • v)
    (h' : Basis (Fin m) ℝ (LinearMap.ker φ)) (h'K : ∀ j, h' j ∈ π '' K)
    (h'max : ∀ z, (∀ i, z i ∈ π '' K) → |h'.det z| ≤ 1)
    (h'ext : ∀ q ∈ π '' K, q ∈ Submodule.span ℤ (Set.range h') → q ≠ 0 →
      q ∈ (π '' K).extremePoints ℝ) :
    ∃ h : Basis (Fin (m + 1)) ℝ E, (∀ j, h j ∈ K) ∧
      (∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1) ∧
      ∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ := by
  classical
  have hφv : φ v = 1 := by simp [← hφ, ← hbv]
  have hdecomp : ∀ x, x = (π x : E) + φ x • v := fun x ↦ by rw [hπ, sub_add_cancel]
  have hπv : π v = 0 := Subtype.ext (by rw [hπ, hφv, one_smul, sub_self, ZeroMemClass.coe_zero])
  have hπF : ∀ q : LinearMap.ker φ, π q = q := fun q ↦
    Subtype.ext (by rw [hπ, LinearMap.mem_ker.1 q.property, zero_smul, sub_zero])
  have hinj : ∀ x y, π x = π y → φ x = φ y → x = y := by
    intro x y h1 h2
    rw [hdecomp x, hdecomp y, h1, h2]
  set K' := π '' K
  have hneg' : ∀ q ∈ K', -q ∈ K' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hneg x hx, map_neg π x⟩
  -- the nonzero lattice points of the projection
  set F := ((Fintype.piFinset fun _ : Fin m ↦ Icc (-1 : ℤ) 1).image
    fun c ↦ ∑ j, c j • h' j).filter fun q ↦ q ∈ K' ∧ q ≠ 0 with hF
  have hmemF : ∀ q ∈ K', q ∈ Submodule.span ℤ (Set.range h') → q ≠ 0 → q ∈ F := by
    intro q hqK hq hq0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hq
    refine mem_filter.2 ⟨mem_image.2 ⟨c, Fintype.mem_piFinset.2 fun j ↦ ?_, hc⟩, hqK, hq0⟩
    have hrepr : h'.repr q j = c j := by
      rw [← hc]
      simp_rw [← Int.cast_smul_eq_zsmul ℝ]
      rw [h'.repr_sum_self]
    have := abs_repr_le_one h'K h'max hqK j
    rw [hrepr] at this
    rw [mem_Icc, ← abs_le]
    exact_mod_cast this
  obtain ⟨η, hη⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun q : F ↦ (q : LinearMap.ker φ))
    fun q ↦ (mem_filter.1 q.property).2.2
  set P := F.filter fun q ↦ 0 < η q
  have hP : Submodule.span ℝ (P : Set (LinearMap.ker φ)) = ⊤ := by
    refine top_le_iff.1 (h'.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ ?_))
    have hj : h' j ∈ F :=
      hmemF _ (h'K j) (Submodule.subset_span (Set.mem_range_self j)) (h'.ne_zero j)
    obtain h | h := (hη ⟨_, hj⟩).lt_or_gt
    · have : -h' j ∈ P := by
        refine mem_filter.2 ⟨hmemF _ (hneg' _ (h'K j))
          (neg_mem (Submodule.subset_span (Set.mem_range_self j)))
          (neg_ne_zero.2 (h'.ne_zero j)), ?_⟩
        rw [map_neg, neg_pos]
        exact h
      simpa using neg_mem (Submodule.subset_span (R := ℝ) (mem_coe.2 this))
    · exact Submodule.subset_span (mem_filter.2 ⟨hj, h⟩)
  -- the top of each fibre
  have htop : ∀ q ∈ K', ∃ x ∈ K, π x = q ∧ ∀ y ∈ K, π y = q → φ y ≤ φ x := by
    intro q hq
    have hcomp : IsCompact (K ∩ π ⁻¹' {q}) :=
      hK.inter_right (isClosed_singleton.preimage π.continuous_of_finiteDimensional)
    obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn hq φ.continuous_of_finiteDimensional.continuousOn
    exact ⟨x, hx.1, hx.2, fun y hy hyq ↦ hmax ⟨hy, hyq⟩⟩
  choose! top htopK htopπ htopmax using htop
  have hPK : ∀ q ∈ P, q ∈ K' := fun q hq ↦ (mem_filter.1 (mem_filter.1 hq).1).2.1
  obtain ⟨ℓ, hℓ, hspan⟩ := exists_dual_le_span_eq_top P η (fun q hq ↦ (mem_filter.1 hq).2) hP
    (fun q ↦ φ (top q))
  -- a basis of the projection made of points where `ℓ` touches the fibres
  obtain ⟨p, hpP⟩ : ∃ p : Basis (Fin m) ℝ (LinearMap.ker φ),
      ∀ j, p j ∈ P ∧ φ (top (p j)) = ℓ (p j) := by
    obtain ⟨p, hp, -⟩ := exists_basis_maximal
      (finrank_eq_card_basis h' |>.trans (Fintype.card_fin m)) (P.filter fun q ↦ φ (top q) = ℓ q)
      (by rwa [coe_filter])
    exact ⟨p, fun j ↦ mem_filter.1 (hp j)⟩
  have hpK : ∀ j, p j ∈ K' := fun j ↦ hPK _ (hpP j).1
  have hph : ∀ j, p j ∈ Submodule.span ℤ (Set.range h') := by
    intro j
    obtain ⟨hF', -⟩ := mem_filter.1 (hpP j).1
    obtain ⟨c, -, hc⟩ := mem_image.1 (mem_filter.1 hF').1
    exact hc ▸ sum_mem fun i _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  obtain ⟨hph1, hpspan⟩ := abs_det_eq_one_and_span_eq hph (h'max p hpK)
  have hpmax : ∀ z, (∀ i, z i ∈ K') → |p.det z| ≤ 1 := by
    intro z hz
    have : h'.det z = h'.det p * p.det z := by
      conv_lhs => rw [h'.det.eq_smul_basis_det p]
      rw [smul_apply, smul_eq_mul]
    have h1 := h'max z hz
    rwa [this, abs_mul, hph1, one_mul] at h1
  -- the lifted basis
  have htopp : ∀ j, top (p j) = (p j : E) + ℓ (p j) • v := by
    intro j
    have := hdecomp (top (p j))
    rwa [htopπ _ (hpK j), (hpP j).2] at this
  obtain ⟨h, hhg, hrepr⟩ := exists_lifted_basis (finrank_eq_card_basis b |>.trans
    (Fintype.card_fin _)) π φ (LinearMap.ker φ).subtype hdecomp p ℓ (fun j ↦ top (p j)) htopp
  have hhK : ∀ j, h j ∈ K := by
    intro j
    rw [hhg]
    induction j using Fin.lastCases with
    | last => simpa using hv.1
    | cast j => simpa using htopK _ (hpK j)
  have hdetb : h.det b = p.det fun j ↦ π (b j.castSucc) :=
    det_eq_det_proj π h b p (by simp [hhg, hbv]) fun y j ↦ by simp [hrepr]
  have hhmax : ∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1 := by
    intro z hz
    have : h.det z = h.det b * b.det z := by
      conv_lhs => rw [h.det.eq_smul_basis_det b]
      rw [smul_apply, smul_eq_mul]
    rw [this, abs_mul, hdetb]
    exact (mul_le_mul (hpmax _ fun j ↦ Set.mem_image_of_mem π (hbK _)) (hbmax z hz)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨h, hhK, hhmax, ?_⟩
  have hheight : ∀ x ∈ K, |φ x - ℓ (π x)| ≤ 1 := by
    intro x hx
    simpa [hrepr] using abs_repr_le_one hhK hhmax hx (Fin.last m)
  intro y hy hyh hy0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hyh
  have hcrepr : ∀ i, h.repr y i = c i := by
    intro i
    rw [← hc]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ]
    rw [h.repr_sum_self]
  simp only [hrepr] at hcrepr
  have hcast : ∀ j : Fin m, p.repr (π y) j = c j.castSucc := by
    intro j
    simpa using hcrepr j.castSucc
  have hlast : φ y - ℓ (π y) = c (Fin.last m) := by simpa using hcrepr (Fin.last m)
  have hclast : |c (Fin.last m)| ≤ 1 := by
    have := hheight y hy
    rw [hlast] at this
    exact_mod_cast this
  by_cases hq0 : π y = 0
  · have hyv : y = (c (Fin.last m) : ℝ) • v := by
      rw [hq0, map_zero, sub_zero] at hlast
      conv_lhs => rw [hdecomp y, hq0, ZeroMemClass.coe_zero, zero_add, hlast]
    obtain h1 | h1 | h1 : c (Fin.last m) = 0 ∨ c (Fin.last m) = 1 ∨ c (Fin.last m) = -1 := by
      rw [abs_le] at hclast
      omega
    · exact (hy0 (by rw [hyv, h1, Int.cast_zero, zero_smul])).elim
    · rwa [hyv, h1, Int.cast_one, one_smul]
    · rw [hyv, h1, Int.cast_neg, Int.cast_one, neg_one_smul]
      exact neg_mem_extremePoints hneg hv
  have hqK : π y ∈ K' := Set.mem_image_of_mem π hy
  have hqp : π y ∈ Submodule.span ℤ (Set.range p) := by
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun j ↦ c j.castSucc, ?_⟩
    conv_rhs => rw [← p.sum_repr (π y)]
    simp_rw [hcast, Int.cast_smul_eq_zsmul]
  rw [hpspan] at hqp
  have hqext := h'ext _ hqK hqp hq0
  have hmaxcase : (∀ x ∈ K, π x = π y → φ x ≤ φ y) → y ∈ K.extremePoints ℝ :=
    mem_extremePoints_of_isMaxOn π φ hinj hy hqext
  have hmincase : (∀ x ∈ K, π x = π y → φ y ≤ φ x) → y ∈ K.extremePoints ℝ := fun hmin ↦
    mem_extremePoints_of_isMaxOn π (-φ) (fun x z h1 h2 ↦ hinj x z h1 (neg_injective h2)) hy hqext
      fun x hx hxy ↦ neg_le_neg (hmin x hx hxy)
  obtain h1 | h1 | h1 : c (Fin.last m) = 0 ∨ c (Fin.last m) = 1 ∨ c (Fin.last m) = -1 := by
    rw [abs_le] at hclast
    omega
  · rw [h1, Int.cast_zero, sub_eq_zero] at hlast
    have hqF := hmemF _ hqK hqp hq0
    obtain h2 | h2 := (hη ⟨_, hqF⟩).lt_or_gt
    · refine hmincase fun x hx hxy ↦ ?_
      have hnq : -π y ∈ P := by
        refine mem_filter.2 ⟨hmemF _ (hneg' _ hqK) (neg_mem hqp) (neg_ne_zero.2 hq0), ?_⟩
        rw [map_neg, neg_pos]
        exact h2
      have h3 := htopmax _ (hneg' _ hqK) (-x) (hneg x hx) (by rw [map_neg, hxy])
      have h4 := hℓ _ hnq
      rw [map_neg] at h3 h4
      linarith
    · refine hmaxcase fun x hx hxy ↦ ?_
      have h3 := htopmax _ hqK x hx hxy
      have h4 := hℓ _ (mem_filter.2 ⟨hqF, h2⟩ : π y ∈ P)
      linarith
  · refine hmaxcase fun x hx hxy ↦ ?_
    have h3 := (abs_le.1 (hheight x hx)).2
    rw [hxy] at h3
    rw [h1, Int.cast_one] at hlast
    linarith
  · refine hmincase fun x hx hxy ↦ ?_
    have h3 := (abs_le.1 (hheight x hx)).1
    rw [hxy] at h3
    rw [h1, Int.cast_neg, Int.cast_one] at hlast
    linarith

/-- **Lemma 2.3**. A real vector space has a basis of points of the convex hull of a finite
symmetric spanning set which is maximal and whose lattice meets the hull only in vertices. -/
theorem exists_basis_forall_mem_extremePoints [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n) (V : Finset E) (hneg : ∀ v ∈ V, -v ∈ V)
    (hV : Submodule.span ℝ (V : Set E) = ⊤) :
    ∃ h : Basis (Fin n) ℝ E, (∀ j, h j ∈ convexHull ℝ (V : Set E)) ∧
      (∀ z : Fin n → E, (∀ i, z i ∈ convexHull ℝ (V : Set E)) → |h.det z| ≤ 1) ∧
      ∀ y ∈ convexHull ℝ (V : Set E), y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 →
        y ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ := by
  classical
  induction n generalizing E with
  | zero =>
    have := (Module.finrank_zero_iff (R := ℝ) (M := E)).1 hn
    set h : Basis (Fin 0) ℝ E := Basis.empty E
    refine ⟨h, fun j ↦ j.elim0, fun z _ ↦ ?_, fun y _ _ hy ↦ (hy (Subsingleton.elim _ _)).elim⟩
    rw [Subsingleton.elim z h, h.det_self, abs_one]
  | succ m ih =>
    set K := convexHull ℝ (V : Set E) with hKdef
    set W := V.filter (· ∈ K.extremePoints ℝ) with hWdef
    have hWK : convexHull ℝ (W : Set E) = K := convexHull_filter_extremePoints V
    have hneg' : (-(V : Set E)) = V := by
      ext x
      exact ⟨fun hx ↦ by simpa using hneg _ hx, fun hx ↦ hneg x hx⟩
    have hKneg : ∀ x ∈ K, -x ∈ K := by
      intro x hx
      have : -x ∈ -K := Set.neg_mem_neg.2 hx
      rwa [hKdef, ← convexHull_neg, hneg'] at this
    have hWspan : Submodule.span ℝ (W : Set E) = ⊤ := by
      refine top_le_iff.1 (hV ▸ Submodule.span_le.2 ((subset_convexHull ℝ _).trans ?_))
      rw [← hKdef, ← hWK]
      exact convexHull_min Submodule.subset_span (Submodule.convex _)
    obtain ⟨b, hbW, hbmax⟩ := exists_basis_maximal hn W hWspan
    have hbK : ∀ j, b j ∈ K := fun j ↦ hWK ▸ subset_convexHull ℝ _ (hbW j)
    have hbmaxK : ∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |b.det z| ≤ 1 := by
      intro z hz
      exact abs_le_one_of_mem_convexHull b.det (V := W) hbmax fun i ↦ by rw [hWK]; exact hz i
    have hφv : b.coord (Fin.last m) (b (Fin.last m)) = 1 := by simp
    set π : E →ₗ[ℝ] LinearMap.ker (b.coord (Fin.last m)) :=
      (LinearMap.id - (b.coord (Fin.last m)).smulRight (b (Fin.last m))).codRestrict _
        (fun x ↦ by simp) with hπdef
    have hπ : ∀ x, (π x : E) = x - b.coord (Fin.last m) x • b (Fin.last m) := fun x ↦ rfl
    have hπsurj : Function.Surjective π := fun q ↦
      ⟨q, Subtype.ext (by rw [hπ, LinearMap.mem_ker.1 q.property, zero_smul, sub_zero])⟩
    have hfin : finrank ℝ (LinearMap.ker (b.coord (Fin.last m))) = m := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := b.coord (Fin.last m)) (by
        intro h0
        rw [h0, LinearMap.zero_apply] at hφv
        exact zero_ne_one hφv)
      omega
    have hK' : convexHull ℝ ((W.image π : Finset _) : Set (LinearMap.ker (b.coord (Fin.last m)))) =
        π '' K := by
      rw [coe_image, ← π.image_convexHull, hWK]
    obtain ⟨h', h'K, h'max, h'ext⟩ := ih hfin (W.image π) (by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
      obtain ⟨hxV, hxK⟩ := mem_filter.1 hx
      refine mem_image.2 ⟨-x, mem_filter.2 ⟨hneg x hxV, ?_⟩, map_neg π x⟩
      exact neg_mem_extremePoints hKneg hxK) (by
      rw [coe_image, Submodule.span_image, hWspan, Submodule.map_top,
        LinearMap.range_eq_top.2 hπsurj])
    rw [hK'] at h'K h'max h'ext
    exact exists_basis_of_projection (V.finite_toSet.isCompact_convexHull ℝ) hKneg b hbK hbmaxK
      _ rfl (mem_filter.1 (hbW _)).2 _ rfl π hπ h' h'K h'max h'ext

end CountingDoubling
