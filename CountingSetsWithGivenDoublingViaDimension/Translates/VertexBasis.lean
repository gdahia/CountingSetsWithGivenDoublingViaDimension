/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A basis of vertices with a unimodular lattice

Let `K` be the convex hull of a finite symmetric spanning set of a real vector space `E`. There is a
basis `h` of `E` made of points of `K`, maximal in the sense that `|h.det z| ≤ 1` for all tuples `z`
of points of `K`, such that every nonzero point of `K` in the lattice of `h` is a vertex of `K`.
This is Lemma 2.3 of Song, *Few translates via period lattices*, hexagon:2612.07036.

The proof is by induction on the dimension. The last vector `v` of a maximal basis of vertices is
fixed and `K` is projected along it. The basis of the projection is lifted to `K` by a linear
function lying above the tops of the fibers over one half of the lattice points.

## Main statements

* `CountingDoubling.exists_basis_forall_mem_extremePoints`
-/

public section

open Finset Module
open scoped Matrix Pointwise

namespace CountingDoubling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The points of a finite set that are vertices of its convex hull already span the hull. -/
private lemma convexHull_filter_extremePoints (V : Finset E)
    [DecidablePred (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E)))] :
    convexHull ℝ ((V.filter (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E)))) : Set E) =
      convexHull ℝ (V : Set E) := by
  obtain ⟨W, hW⟩ : ∃ W, V.filter (· ∈ Set.extremePoints ℝ (convexHull ℝ (V : Set E))) = W :=
    ⟨_, rfl⟩
  have hWV : W ⊆ V := hW ▸ filter_subset _ _
  have hext : (convexHull ℝ (V : Set E)).extremePoints ℝ ⊆ W := by
    intro x hx
    rw [← hW]
    exact mem_filter.2 ⟨extremePoints_convexHull_subset hx, hx⟩
  rw [hW]
  refine (convexHull_mono (coe_subset.2 hWV)).antisymm ?_
  rw [← closure_convexHull_extremePoints (V.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)]
  exact closure_minimal (convexHull_mono hext) (W.finite_toSet.isCompact_convexHull ℝ).isClosed

private lemma neg_mem_extremePoints {K : Set E} (hneg : ∀ x ∈ K, -x ∈ K) {v : E}
    (hv : v ∈ K.extremePoints ℝ) : -v ∈ K.extremePoints ℝ := by
  obtain ⟨hvK, hext⟩ := mem_extremePoints.1 hv
  refine mem_extremePoints.2 ⟨hneg _ hvK, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, h⟩
  have hsum : a • -x + b • -y = v := by rw [smul_neg, smul_neg, ← neg_add, h, neg_neg]
  obtain ⟨h₁, h₂⟩ := hext _ (hneg x hx) _ (hneg y hy) ⟨a, b, ha, hb, hab, hsum⟩
  exact ⟨neg_eq_iff_eq_neg.1 h₁, neg_eq_iff_eq_neg.1 h₂⟩

private lemma neg_mem_convexHull {V : Set E} (hneg : ∀ v ∈ V, -v ∈ V) {x : E}
    (hx : x ∈ convexHull ℝ V) : -x ∈ convexHull ℝ V := by
  have hV : -V = V := by
    ext y
    exact ⟨fun hy ↦ by simpa using hneg _ hy, fun hy ↦ hneg y hy⟩
  rw [← hV, convexHull_neg]
  exact Set.neg_mem_neg.2 hx

/-- A multilinear function bounded by one on a set is bounded by one on its convex hull. -/
private lemma abs_le_one_of_mem_convexHull {n : ℕ} (f : E [⋀^Fin n]→ₗ[ℝ] ℝ) {V : Set E}
    (h : ∀ z : Fin n → E, (∀ i, z i ∈ V) → |f z| ≤ 1) {z : Fin n → E}
    (hz : ∀ i, z i ∈ convexHull ℝ V) : |f z| ≤ 1 := by
  suffices key : ∀ s : Finset (Fin n), ∀ z : Fin n → E, (∀ i, z i ∈ convexHull ℝ V) →
      (∀ i ∉ s, z i ∈ V) → |f z| ≤ 1 from
    key univ z hz fun i hi ↦ (hi (mem_univ i)).elim
  intro s
  induction s using Finset.induction with
  | empty =>
    intro z _ hV
    exact h z fun i ↦ hV i (notMem_empty i)
  | insert j s _ ih =>
    intro z hz hV
    have hsub : V ⊆ f.toMultilinearMap.toLinearMap z j ⁻¹' Set.Icc (-1) 1 := by
      intro x hx
      have hhull (i) : Function.update z j x i ∈ convexHull ℝ V := by
        obtain rfl | hij := eq_or_ne i j
        · simpa using subset_convexHull ℝ V hx
        · simpa [hij] using hz i
      have hmem (i) (hi : i ∉ s) : Function.update z j x i ∈ V := by
        obtain rfl | hij := eq_or_ne i j
        · simpa
        · rw [Function.update_of_ne hij]
          exact hV i (by grind)
      exact abs_le.1 (ih _ hhull hmem)
    have := convexHull_min hsub ((convex_Icc _ _).linear_preimage _) (hz j)
    rw [Set.mem_preimage, MultilinearMap.toLinearMap_apply, Function.update_eq_self] at this
    exact abs_le.2 this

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
  have hmem (i) : Function.update h j x i ∈ K := by
    obtain rfl | hij := eq_or_ne i j
    · simpa
    · simpa [hij] using hK i
  rw [← det_update_eq_repr]
  exact hmax _ hmem

private lemma repr_sum_intCast_smul {n : ℕ} (h : Basis (Fin n) ℝ E) (c : Fin n → ℤ) (i : Fin n) :
    h.repr (∑ j, c j • h j) i = c i := by
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  rw [h.repr_sum_self]

/-- A point of `K` over a vertex of the projection that is extreme in its fiber is a vertex. -/
private lemma mem_extremePoints_of_isMaxOn {K : Set E} (π : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ)
    (hinj : ∀ x y, π x = π y → φ x = φ y → x = y) {y : E} (hy : y ∈ K)
    (hπ : π y ∈ (π '' K).extremePoints ℝ) (hmax : ∀ x ∈ K, π x = π y → φ x ≤ φ y) :
    y ∈ K.extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨hy, ?_⟩
  intro x₁ h₁ x₂ h₂ hseg
  have hπseg : π y ∈ openSegment ℝ (π x₁) (π x₂) := by
    rw [← π.coe_toAffineMap, ← image_openSegment]
    exact Set.mem_image_of_mem _ hseg
  obtain ⟨-, hends⟩ := mem_extremePoints.1 hπ
  obtain ⟨hx₁, hx₂⟩ := hends _ (Set.mem_image_of_mem π h₁) _ (Set.mem_image_of_mem π h₂) hπseg
  obtain ⟨a, b, ha, hb, hab, hyx⟩ := hseg
  have hφ : a * φ x₁ + b * φ x₂ = φ y := by simp [← hyx]
  have hle₁ := hmax x₁ h₁ hx₁
  have hle₂ := hmax x₂ h₂ hx₂
  have hsum : a * (φ y - φ x₁) + b * (φ y - φ x₂) = 0 := by linear_combination hab * φ y - hφ
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (sub_nonneg.2 hle₁))
    (mul_nonneg hb.le (sub_nonneg.2 hle₂))).1 hsum
  exact ⟨hinj _ _ hx₁ (by grind [mul_eq_zero]), hinj _ _ hx₂ (by grind [mul_eq_zero])⟩

section Touching

variable [FiniteDimensional ℝ F] {P : Finset F} {u : F → ℝ}

omit [FiniteDimensional ℝ F] in
/-- A linear function above `u` whose points of contact do not span can be tilted to touch `u` on a
larger subspace. -/
private lemma exists_dual_le_span_lt {ℓ : Dual ℝ F} (hP : Submodule.span ℝ (P : Set F) = ⊤)
    (hℓ : ∀ p ∈ P, u p ≤ ℓ p) (hne : Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p} ≠ ⊤) :
    ∃ ℓ' : Dual ℝ F, (∀ p ∈ P, u p ≤ ℓ' p) ∧
      Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p} <
        Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ' p} := by
  classical
  set W := Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p}
  obtain ⟨δ, hδ0, hδW⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  have hvanish (w) (hw : w ∈ W) : δ w = 0 := by
    have : δ w ∈ W.map δ := Submodule.mem_map_of_mem hw
    rwa [hδW, Submodule.mem_bot] at this
  obtain ⟨p, hp, hpδ⟩ : ∃ p ∈ P, δ p ≠ 0 := by
    by_contra! h0
    refine hδ0 (LinearMap.ext_on hP ?_)
    intro p hp
    simp [h0 p hp]
  obtain ⟨ε, hε, hεW⟩ : ∃ ε : Dual ℝ F, ε p < 0 ∧ ∀ w ∈ W, ε w = 0 := by
    obtain h | h := hpδ.lt_or_gt
    · exact ⟨δ, h, hvanish⟩
    · refine ⟨-δ, by simpa, ?_⟩
      intro w hw
      simp [hvanish w hw]
  obtain ⟨q, hq, hmin⟩ := (P.filter fun q ↦ ε q < 0).exists_min_image
    (fun q ↦ (ℓ q - u q) / -ε q) ⟨p, mem_filter.2 ⟨hp, hε⟩⟩
  obtain ⟨hqP, hqε⟩ := mem_filter.1 hq
  set s := (ℓ q - u q) / -ε q with hs
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 (hℓ q hqP)) (by linarith)
  have hfeas (x) (hx : x ∈ P) : u x ≤ (ℓ + s • ε) x := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    obtain h | h := lt_or_ge (ε x) 0
    · have := hmin x (mem_filter.2 ⟨hx, h⟩)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · linarith [hℓ x hx, mul_nonneg hs0 h]
  have hsub : W ≤ Submodule.span ℝ {x | x ∈ P ∧ u x = (ℓ + s • ε) x} := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨hxP, hx⟩
    refine Submodule.subset_span ⟨hxP, ?_⟩
    rw [LinearMap.add_apply, LinearMap.smul_apply, hεW x (Submodule.subset_span ⟨hxP, hx⟩),
      smul_zero, add_zero, hx]
  have htouch : u q = (ℓ + s • ε) q := by
    have : s * -ε q = ℓ q - u q := div_mul_cancel₀ _ (by linarith : -ε q ≠ 0)
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  refine ⟨ℓ + s • ε, hfeas, lt_of_le_of_ne hsub ?_⟩
  intro heq
  have hqW : q ∈ W := heq ▸ Submodule.subset_span ⟨hqP, htouch⟩
  exact hqε.ne (hεW q hqW)

/-- Among the linear functions above `u` on a set of points spanning the space in an open
half-space, some function touches `u` at a spanning set of points. -/
private lemma exists_dual_le_span_eq_top (η : Dual ℝ F) (hη : ∀ p ∈ P, 0 < η p)
    (hP : Submodule.span ℝ (P : Set F) = ⊤) (u : F → ℝ) :
    ∃ ℓ : Dual ℝ F, (∀ p ∈ P, u p ≤ ℓ p) ∧
      Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p} = ⊤ := by
  classical
  set good : ℕ → Prop := fun k ↦ ∃ ℓ : Dual ℝ F, (∀ p ∈ P, u p ≤ ℓ p) ∧
    finrank ℝ (Submodule.span ℝ {p | p ∈ P ∧ u p = ℓ p}) = k with hgood
  obtain ⟨M, hM⟩ := (P.image fun p ↦ u p / η p).bddAbove
  have hfeas (p) (hp : p ∈ P) : u p ≤ (M • η) p := by
    rw [LinearMap.smul_apply, smul_eq_mul, ← div_le_iff₀ (hη p hp)]
    exact hM (mem_image_of_mem _ hp)
  obtain ⟨ℓ, hℓ, hrank⟩ : good (Nat.findGreatest good (finrank ℝ F)) :=
    Nat.findGreatest_spec (Submodule.finrank_le _) ⟨M • η, hfeas, rfl⟩
  refine ⟨ℓ, hℓ, ?_⟩
  by_contra hne
  obtain ⟨ℓ', hℓ', hlt⟩ := exists_dual_le_span_lt hP hℓ hne
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [hrank] at this
  exact this.not_ge (Nat.le_findGreatest (Submodule.finrank_le _) ⟨ℓ', hℓ', rfl⟩)

end Touching

/-- The lattice of a basis `p` of vectors of the lattice of a maximal basis `h` with `|h.det p| ≤ 1`
is that of `h`. -/
private lemma abs_det_eq_one_and_span_eq {n : ℕ} {h p : Basis (Fin n) ℝ E}
    (hp : ∀ j, p j ∈ Submodule.span ℤ (Set.range h)) (hle : |h.det p| ≤ 1) :
    |h.det p| = 1 ∧ Submodule.span ℤ (Set.range p) = Submodule.span ℤ (Set.range h) := by
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hp j)
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ c j i with hM
  have hmatrix : h.toMatrix p = (Int.castRingHom ℝ).mapMatrix M := by
    ext i j
    rw [Basis.toMatrix_apply, ← hc j, repr_sum_intCast_smul]
    rfl
  have hdet : h.det p = M.det := by
    rw [Basis.det_apply, hmatrix, ← RingHom.map_det]
    rfl
  have hne : M.det ≠ 0 := by
    intro h0
    exact (h.isUnit_det p).ne_zero (by rw [hdet, h0, Int.cast_zero])
  have hone : |M.det| = 1 := by
    refine le_antisymm ?_ (Int.one_le_abs hne)
    rw [hdet] at hle
    exact_mod_cast hle
  have hunit : IsUnit M.det := Int.isUnit_iff_abs_eq.2 hone
  have hpj (j) : p j = ∑ i, M i j • h i := (hc j).symm
  refine ⟨by rw [hdet]; exact_mod_cast hone,
    le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hp)) (Submodule.span_le.2 ?_)⟩
  rw [Set.range_subset_iff]
  intro k
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun j ↦ M⁻¹ j k, ?_⟩
  simp_rw [hpj, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, mul_comm (M⁻¹ _ k), ← Matrix.mul_apply, M.mul_nonsing_inv hunit,
    Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- A basis of points of `K` in the lattice of a maximal basis of `K` is maximal and has the same
lattice. -/
private lemma abs_det_le_one_and_span_eq {n : ℕ} {K : Set E} {h p : Basis (Fin n) ℝ E}
    (hp : ∀ j, p j ∈ Submodule.span ℤ (Set.range h)) (hpK : ∀ j, p j ∈ K)
    (hmax : ∀ z : Fin n → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1) :
    (∀ z : Fin n → E, (∀ i, z i ∈ K) → |p.det z| ≤ 1) ∧
      Submodule.span ℤ (Set.range p) = Submodule.span ℤ (Set.range h) := by
  obtain ⟨hdet, hspan⟩ := abs_det_eq_one_and_span_eq hp (hmax p hpK)
  refine ⟨?_, hspan⟩
  intro z hz
  have heq : h.det z = h.det p * p.det z := by
    conv_lhs => rw [h.det.eq_smul_basis_det p]
    rw [smul_apply, smul_eq_mul]
  have := hmax z hz
  rwa [heq, abs_mul, hdet, one_mul] at this

/-- A maximal basis made of points of the finite set `V`. -/
private lemma exists_basis_maximal [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (V : Finset E) (hV : Submodule.span ℝ (V : Set E) = ⊤) :
    ∃ b : Basis (Fin n) ℝ E, (∀ j, b j ∈ V) ∧
      ∀ z : Fin n → E, (∀ i, z i ∈ V) → |b.det z| ≤ 1 := by
  classical
  obtain ⟨s, hsV, hsspan, hsind⟩ := exists_linearIndependent ℝ (V : Set E)
  set b₁ : Basis s ℝ E := Basis.mk hsind (by rw [Subtype.range_coe, hsspan, hV]) with hb₁
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b₁
  set b₀ : Basis (Fin n) ℝ E :=
    b₁.reindex (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis b₁, hn])) with hb₀def
  have hb₀ (j) : b₀ j ∈ V := by
    simp only [hb₀def, hb₁, Basis.reindex_apply, Basis.mk_apply]
    exact hsV (Subtype.coe_prop _)
  obtain ⟨w, hw, hmax⟩ := (Fintype.piFinset fun _ : Fin n ↦ V).exists_max_image
    (fun z ↦ |b₀.det z|) ⟨b₀, Fintype.mem_piFinset.2 hb₀⟩
  rw [Fintype.mem_piFinset] at hw
  have hone : 1 ≤ |b₀.det w| := by
    have := hmax b₀ (Fintype.mem_piFinset.2 hb₀)
    rwa [b₀.det_self, abs_one] at this
  have hne : b₀.det w ≠ 0 := abs_pos.1 (one_pos.trans_le hone)
  obtain ⟨hwind, hwspan⟩ := b₀.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hne)
  set b : Basis (Fin n) ℝ E := Basis.mk hwind hwspan.ge
  have hbw : ⇑b = w := Basis.coe_mk _ _
  refine ⟨b, hbw ▸ hw, ?_⟩
  intro z hz
  have heq : b₀.det z = b₀.det w * b.det z := by
    conv_lhs => rw [b₀.det.eq_smul_basis_det b]
    rw [smul_apply, smul_eq_mul, hbw]
  have := hmax z (Fintype.mem_piFinset.2 hz)
  rw [heq, abs_mul] at this
  exact (mul_le_iff_le_one_right (one_pos.trans_le hone)).1 this

/-- A maximal basis of the convex hull of `V` made of vertices. -/
private lemma exists_basis_extremePoints_maximal [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n) (V : Finset E) (hV : Submodule.span ℝ (V : Set E) = ⊤) :
    ∃ b : Basis (Fin n) ℝ E, (∀ j, b j ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ) ∧
      ∀ z : Fin n → E, (∀ i, z i ∈ convexHull ℝ (V : Set E)) → |b.det z| ≤ 1 := by
  classical
  set W := V.filter (· ∈ (convexHull ℝ (V : Set E)).extremePoints ℝ) with hW
  have hWV : convexHull ℝ (W : Set E) = convexHull ℝ (V : Set E) :=
    convexHull_filter_extremePoints V
  have hWspan : Submodule.span ℝ (W : Set E) = ⊤ := by
    refine top_le_iff.1 (hV ▸ Submodule.span_le.2 ?_)
    refine Set.Subset.trans (subset_convexHull ℝ _) ?_
    rw [← hWV]
    exact convexHull_min Submodule.subset_span (Submodule.convex _)
  obtain ⟨b, hbW, hbmax⟩ := exists_basis_maximal hn W hWspan
  refine ⟨b, ?_, ?_⟩
  · intro j
    obtain ⟨-, hj⟩ := mem_filter.1 (hbW j)
    exact hj
  · intro z hz
    refine abs_le_one_of_mem_convexHull b.det (V := W) hbmax ?_
    rwa [hWV]

section Projection

variable {m : ℕ} (b : Basis (Fin (m + 1)) ℝ E)

/-- The projection along the last vector of `b` onto the kernel of the last coordinate. -/
private noncomputable def projLast : E →ₗ[ℝ] LinearMap.ker (b.coord (Fin.last m)) :=
  (LinearMap.id - (b.coord (Fin.last m)).smulRight (b (Fin.last m))).codRestrict _ fun x ↦ by simp

private lemma coe_projLast (x : E) :
    (projLast b x : E) = x - b.coord (Fin.last m) x • b (Fin.last m) :=
  rfl

private lemma projLast_add_smul (x : E) :
    x = (projLast b x : E) + b.coord (Fin.last m) x • b (Fin.last m) := by
  rw [coe_projLast, sub_add_cancel]

private lemma eq_of_projLast_eq {x y : E} (hproj : projLast b x = projLast b y)
    (hcoord : b.coord (Fin.last m) x = b.coord (Fin.last m) y) : x = y := by
  rw [projLast_add_smul b x, projLast_add_smul b y, hproj, hcoord]

private lemma projLast_coe (q : LinearMap.ker (b.coord (Fin.last m))) : projLast b q = q :=
  Subtype.ext (by rw [coe_projLast, LinearMap.mem_ker.1 q.property, zero_smul, sub_zero])

private lemma range_projLast : LinearMap.range (projLast b) = ⊤ :=
  LinearMap.range_eq_top.2 fun q ↦ ⟨q, projLast_coe b q⟩

private lemma finrank_ker_coord_last : finrank ℝ (LinearMap.ker (b.coord (Fin.last m))) = m := by
  have hne : b.coord (Fin.last m) ≠ 0 := by
    intro h0
    simpa using LinearMap.congr_fun h0 (b (Fin.last m))
  have := Module.Finite.of_basis b
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [finrank_eq_card_basis b, Fintype.card_fin] at this
  grind

/-- A basis `p` of the kernel of the last coordinate lifts, with the last vector of `b`, to a basis
whose coordinates are those of the projection and the height above `ℓ`. -/
private lemma exists_lifted_basis (p : Basis (Fin m) ℝ (LinearMap.ker (b.coord (Fin.last m))))
    (ℓ : Dual ℝ (LinearMap.ker (b.coord (Fin.last m)))) :
    ∃ h : Basis (Fin (m + 1)) ℝ E,
      ⇑h = Fin.snoc (fun j ↦ (p j : E) + ℓ (p j) • b (Fin.last m)) (b (Fin.last m)) ∧
      ∀ y, ⇑(h.repr y) = Fin.snoc (fun j ↦ p.repr (projLast b y) j)
        (b.coord (Fin.last m) y - ℓ (projLast b y)) := by
  set g : Fin (m + 1) → E :=
    Fin.snoc (fun j ↦ (p j : E) + ℓ (p j) • b (Fin.last m)) (b (Fin.last m)) with hg
  have hcoord (y : E) : y = ∑ i, (Fin.snoc (fun j ↦ p.repr (projLast b y) j)
      (b.coord (Fin.last m) y - ℓ (projLast b y)) : Fin (m + 1) → ℝ) i • g i := by
    have hproj : (projLast b y : E) = ∑ j, p.repr (projLast b y) j • (p j : E) := by
      have := congrArg (LinearMap.ker (b.coord (Fin.last m))).subtype (p.sum_repr (projLast b y))
      simp_rw [map_sum, map_smul] at this
      exact this.symm
    have hℓ : ℓ (projLast b y) = ∑ j, p.repr (projLast b y) j * ℓ (p j) := by
      have := congrArg ℓ (p.sum_repr (projLast b y))
      simp_rw [map_sum, map_smul, smul_eq_mul] at this
      exact this.symm
    rw [Fin.sum_univ_castSucc]
    simp_rw [hg, Fin.snoc_castSucc, Fin.snoc_last, smul_add, smul_smul]
    rw [sum_add_distrib, ← sum_smul, ← hproj, ← hℓ, add_assoc, ← add_smul, add_sub_cancel]
    exact projLast_add_smul b y
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range g) := by
    intro y _
    rw [hcoord y]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  set h : Basis (Fin (m + 1)) ℝ E := basisOfTopLeSpanOfCardEqFinrank g hspan
    (by rw [finrank_eq_card_basis b])
  have hhg : ⇑h = g := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  refine ⟨h, hhg, ?_⟩
  intro y
  conv_lhs => rw [hcoord y]
  rw [← hhg, h.repr_sum_self]

/-- Against a basis whose coordinates extend those of the projection, the determinant of a basis
sharing its last vector is that of the projection. -/
private lemma det_eq_det_projLast (h : Basis (Fin (m + 1)) ℝ E)
    (p : Basis (Fin m) ℝ (LinearMap.ker (b.coord (Fin.last m))))
    (hlast : b (Fin.last m) = h (Fin.last m))
    (hrepr : ∀ y (j : Fin m), h.repr y j.castSucc = p.repr (projLast b y) j) :
    h.det b = p.det fun j ↦ projLast b (b j.castSucc) := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_column _ (Fin.last m),
    sum_eq_single (Fin.last m)]
  · have hone : h.toMatrix b (Fin.last m) (Fin.last m) = 1 := by
      rw [Basis.toMatrix_apply, hlast, h.repr_self, Finsupp.single_eq_same]
    have hsub : (h.toMatrix b).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        p.toMatrix fun j ↦ projLast b (b j.castSucc) := by
      ext i j
      simp [Basis.toMatrix_apply, hrepr]
    rw [hone, hsub]
    simp [← two_mul, pow_mul]
  · intro i _ hi
    have : h.toMatrix b i (Fin.last m) = 0 := by
      rw [Basis.toMatrix_apply, hlast, h.repr_self, Finsupp.single_eq_of_ne hi]
    rw [this, mul_zero, zero_mul]
  · simp

end Projection

/-- Every point of the image of a compact set has a highest point of the set over it. -/
private lemma exists_forall_le_of_mem_image [FiniteDimensional ℝ E] [TopologicalSpace F]
    [T1Space F] {K : Set E} (hK : IsCompact K) (π : E →ₗ[ℝ] F) (hπ : Continuous π)
    (φ : E →ₗ[ℝ] ℝ) {q : F} (hq : q ∈ π '' K) :
    ∃ x ∈ K, π x = q ∧ ∀ y ∈ K, π y = q → φ y ≤ φ x := by
  have hcomp : IsCompact (K ∩ π ⁻¹' {q}) := hK.inter_right (isClosed_singleton.preimage hπ)
  obtain ⟨x, ⟨hxK, hxq⟩, hmax⟩ :=
    hcomp.exists_isMaxOn hq φ.continuous_of_finiteDimensional.continuousOn
  exact ⟨x, hxK, hxq, fun y hy hyq ↦ hmax ⟨hy, hyq⟩⟩

/-- The nonzero points of `K` in the lattice of a maximal basis of `K` form a finite set. -/
private lemma finite_setOf_mem_span_ne_zero {n : ℕ} {K : Set E} {h : Basis (Fin n) ℝ E}
    (hK : ∀ j, h j ∈ K) (hmax : ∀ z : Fin n → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1) :
    {q | q ∈ K ∧ q ∈ Submodule.span ℤ (Set.range h) ∧ q ≠ 0}.Finite := by
  classical
  refine (((Fintype.piFinset fun _ : Fin n ↦ Icc (-1 : ℤ) 1).image
    fun c ↦ ∑ j, c j • h j).finite_toSet).subset ?_
  rintro q ⟨hqK, hq, -⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hq
  refine mem_image.2 ⟨c, Fintype.mem_piFinset.2 ?_, hc⟩
  intro j
  have := abs_repr_le_one hK hmax hqK j
  rw [← hc, repr_sum_intCast_smul] at this
  rw [mem_Icc, ← abs_le]
  exact_mod_cast this

/-- A symmetric set spanning the space spans it with one of its halves. -/
private lemma span_filter_pos_eq_top {S : Finset F} (hneg : ∀ q ∈ S, -q ∈ S)
    (hS : Submodule.span ℝ (S : Set F) = ⊤) (η : Dual ℝ F) (hη : ∀ q ∈ S, η q ≠ 0) :
    Submodule.span ℝ (S.filter (0 < η ·) : Set F) = ⊤ := by
  refine top_le_iff.1 (hS ▸ Submodule.span_le.2 ?_)
  intro q hq
  obtain h | h := (hη q hq).lt_or_gt
  · have : -q ∈ S.filter (0 < η ·) := mem_filter.2 ⟨hneg q hq, by simpa⟩
    simpa using neg_mem (Submodule.subset_span (R := ℝ) (mem_coe.2 this))
  · exact Submodule.subset_span (mem_filter.2 ⟨hq, h⟩)

/-- A point of `K` whose height above a function lying over one half of the lattice points is `-1`,
`0` or `1` is highest or lowest in its fiber. -/
private lemma forall_le_or_forall_ge_of_sub_eq {K : Set E} (hneg : ∀ x ∈ K, -x ∈ K)
    (π : E →ₗ[ℝ] F) (φ : E →ₗ[ℝ] ℝ) (ℓ η : Dual ℝ F) {y : E} (hη : η (π y) ≠ 0)
    (hℓ : ∀ x ∈ K, π x = π y → 0 < η (π y) → φ x ≤ ℓ (π y))
    (hℓneg : ∀ x ∈ K, π x = -π y → 0 < η (-π y) → φ x ≤ ℓ (-π y))
    (hheight : ∀ x ∈ K, |φ x - ℓ (π x)| ≤ 1) {c : ℤ} (hc : |c| ≤ 1) (hy : φ y - ℓ (π y) = c) :
    (∀ x ∈ K, π x = π y → φ x ≤ φ y) ∨ (∀ x ∈ K, π x = π y → φ y ≤ φ x) := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = -1 := by grind
  · rw [Int.cast_zero, sub_eq_zero] at hy
    obtain h | h := hη.lt_or_gt
    · right
      intro x hx hxy
      have := hℓneg (-x) (hneg x hx) (by rw [map_neg, hxy]) (by rwa [map_neg, neg_pos])
      rw [map_neg, map_neg] at this
      linarith
    · left
      intro x hx hxy
      linarith [hℓ x hx hxy h]
  · left
    intro x hx hxy
    obtain ⟨-, h⟩ := abs_le.1 (hheight x hx)
    rw [hxy] at h
    rw [Int.cast_one] at hy
    linarith
  · right
    intro x hx hxy
    obtain ⟨h, -⟩ := abs_le.1 (hheight x hx)
    rw [hxy] at h
    rw [Int.cast_neg, Int.cast_one] at hy
    linarith

/-- A nonzero multiple of a vertex of a symmetric set by an integer of size at most one is a
vertex. -/
private lemma intCast_smul_mem_extremePoints {K : Set E} (hneg : ∀ x ∈ K, -x ∈ K) {v : E}
    (hv : v ∈ K.extremePoints ℝ) {c : ℤ} (hc : |c| ≤ 1) (h0 : (c : ℝ) • v ≠ 0) :
    (c : ℝ) • v ∈ K.extremePoints ℝ := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = -1 := by grind
  · simp at h0
  · simpa
  · simpa using neg_mem_extremePoints hneg hv

/-- The nonzero points of `K` in the lattice of the lifted basis are vertices. -/
private lemma mem_extremePoints_of_mem_span_lift {m : ℕ} {K : Set E} (hneg : ∀ x ∈ K, -x ∈ K)
    (b : Basis (Fin (m + 1)) ℝ E) (hv : b (Fin.last m) ∈ K.extremePoints ℝ)
    {h : Basis (Fin (m + 1)) ℝ E} (hhK : ∀ j, h j ∈ K)
    (hhmax : ∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1)
    {p : Basis (Fin m) ℝ (LinearMap.ker (b.coord (Fin.last m)))}
    {ℓ η : Dual ℝ (LinearMap.ker (b.coord (Fin.last m)))}
    (hrepr : ∀ y, ⇑(h.repr y) = Fin.snoc (fun j ↦ p.repr (projLast b y) j)
      (b.coord (Fin.last m) y - ℓ (projLast b y)))
    (hext : ∀ q ∈ projLast b '' K, q ∈ Submodule.span ℤ (Set.range p) → q ≠ 0 →
      q ∈ (projLast b '' K).extremePoints ℝ)
    (hη : ∀ q ∈ projLast b '' K, q ∈ Submodule.span ℤ (Set.range p) → q ≠ 0 → η q ≠ 0)
    (hℓ : ∀ x ∈ K, projLast b x ∈ Submodule.span ℤ (Set.range p) → projLast b x ≠ 0 →
      0 < η (projLast b x) → b.coord (Fin.last m) x ≤ ℓ (projLast b x))
    {y : E} (hy : y ∈ K) (hyh : y ∈ Submodule.span ℤ (Set.range h)) (hy0 : y ≠ 0) :
    y ∈ K.extremePoints ℝ := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hyh
  have hcrepr (i) : h.repr y i = c i := by rw [← hc, repr_sum_intCast_smul]
  have hcast (j : Fin m) : p.repr (projLast b y) j = c j.castSucc := by
    simpa [hrepr] using hcrepr j.castSucc
  have hlast : b.coord (Fin.last m) y - ℓ (projLast b y) = c (Fin.last m) := by
    simpa [hrepr] using hcrepr (Fin.last m)
  have hheight (x) (hx : x ∈ K) : |b.coord (Fin.last m) x - ℓ (projLast b x)| ≤ 1 := by
    simpa [hrepr] using abs_repr_le_one hhK hhmax hx (Fin.last m)
  have hclast : |c (Fin.last m)| ≤ 1 := by
    have := hheight y hy
    rw [hlast] at this
    exact_mod_cast this
  by_cases hq0 : projLast b y = 0
  · have hyv : y = (c (Fin.last m) : ℝ) • b (Fin.last m) := by
      rw [hq0, map_zero, sub_zero] at hlast
      conv_lhs => rw [projLast_add_smul b y, hq0, ZeroMemClass.coe_zero, zero_add, hlast]
    rw [hyv] at hy0 ⊢
    exact intCast_smul_mem_extremePoints hneg hv hclast hy0
  have hqK : projLast b y ∈ projLast b '' K := Set.mem_image_of_mem _ hy
  have hqp : projLast b y ∈ Submodule.span ℤ (Set.range p) := by
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun j ↦ c j.castSucc, ?_⟩
    conv_rhs => rw [← p.sum_repr (projLast b y)]
    simp_rw [hcast, Int.cast_smul_eq_zsmul]
  have hover (x) (hx : x ∈ K) (hxy : projLast b x = projLast b y) (hpos : 0 < η (projLast b y)) :
      b.coord (Fin.last m) x ≤ ℓ (projLast b y) := by
    rw [← hxy] at hqp hq0 hpos ⊢
    exact hℓ x hx hqp hq0 hpos
  have hunder (x) (hx : x ∈ K) (hxy : projLast b x = -projLast b y)
      (hpos : 0 < η (-projLast b y)) : b.coord (Fin.last m) x ≤ ℓ (-projLast b y) := by
    rw [← hxy] at hpos ⊢
    exact hℓ x hx (hxy ▸ neg_mem hqp) (hxy ▸ neg_ne_zero.2 hq0) hpos
  have hqext := hext _ hqK hqp hq0
  obtain hmax | hmin := forall_le_or_forall_ge_of_sub_eq hneg (projLast b) (b.coord (Fin.last m))
    ℓ η (hη _ hqK hqp hq0) hover hunder hheight hclast hlast
  · exact mem_extremePoints_of_isMaxOn _ _ (fun _ _ ↦ eq_of_projLast_eq b) hy hqext hmax
  · refine mem_extremePoints_of_isMaxOn (projLast b) (-b.coord (Fin.last m)) ?_ hy hqext ?_
    · intro x z hproj hcoord
      exact eq_of_projLast_eq b hproj (neg_injective hcoord)
    · intro x hx hxy
      exact neg_le_neg (hmin x hx hxy)

/-- A maximal basis `h` of the image of a symmetric compact set `K` can be replaced by one `p` with
the same lattice, over which a linear function `ℓ` lies above the heights `φ` of the lattice points
of a half-space, and is attained at the vectors of `p`. -/
private lemma exists_basis_dual_above_heights {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] {m : ℕ} {K : Set E} (hK : IsCompact K) (hneg : ∀ x ∈ K, -x ∈ K)
    (π : E →ₗ[ℝ] G) (φ : E →ₗ[ℝ] ℝ) (h : Basis (Fin m) ℝ G) (hhK : ∀ j, h j ∈ π '' K)
    (hmax : ∀ z : Fin m → G, (∀ i, z i ∈ π '' K) → |h.det z| ≤ 1) :
    ∃ p : Basis (Fin m) ℝ G, Submodule.span ℤ (Set.range p) = Submodule.span ℤ (Set.range h) ∧
      (∀ z : Fin m → G, (∀ i, z i ∈ π '' K) → |p.det z| ≤ 1) ∧
      ∃ η ℓ : Dual ℝ G,
        (∀ q ∈ π '' K, q ∈ Submodule.span ℤ (Set.range p) → q ≠ 0 → η q ≠ 0) ∧
        (∀ x ∈ K, π x ∈ Submodule.span ℤ (Set.range p) → π x ≠ 0 → 0 < η (π x) → φ x ≤ ℓ (π x)) ∧
        ∀ j, ∃ x ∈ K, π x = p j ∧ φ x = ℓ (p j) := by
  classical
  have := Module.Finite.of_basis h
  have hfin := finite_setOf_mem_span_ne_zero hhK hmax
  set S := hfin.toFinset with hSdef
  have hS (q) : q ∈ S ↔ q ∈ π '' K ∧ q ∈ Submodule.span ℤ (Set.range h) ∧ q ≠ 0 :=
    hfin.mem_toFinset
  have hhS (j) : h j ∈ S :=
    (hS _).2 ⟨hhK j, Submodule.subset_span (Set.mem_range_self j), h.ne_zero j⟩
  have hSneg (q) (hq : q ∈ S) : -q ∈ S := by
    obtain ⟨⟨x, hx, rfl⟩, hqspan, hq0⟩ := (hS q).1 hq
    exact (hS _).2 ⟨⟨-x, hneg x hx, map_neg _ x⟩, neg_mem hqspan, neg_ne_zero.2 hq0⟩
  have hSspan : Submodule.span ℝ (S : Set G) = ⊤ :=
    top_le_iff.1 (h.span_eq ▸ Submodule.span_mono (Set.range_subset_iff.2 hhS))
  have hS0 (q : S) : (q : G) ≠ 0 := by
    obtain ⟨-, -, hq0⟩ := (hS _).1 q.property
    exact hq0
  obtain ⟨η, hη⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun q : S ↦ (q : G)) hS0
  set P := S.filter (0 < η ·) with hPdef
  choose! top htopK htopπ htopmax using fun q (hq : q ∈ π '' K) ↦
    exists_forall_le_of_mem_image hK π π.continuous_of_finiteDimensional φ hq
  obtain ⟨ℓ, hℓ, hspan⟩ := exists_dual_le_span_eq_top (P := P) η (by simp [hPdef])
    (span_filter_pos_eq_top hSneg hSspan η fun q hq ↦ hη ⟨q, hq⟩) (fun q ↦ φ (top q))
  obtain ⟨p, hp, -⟩ := exists_basis_maximal (by simpa using finrank_eq_card_basis h)
    (P.filter fun q ↦ φ (top q) = ℓ q) (by rwa [coe_filter])
  have hpdata (j) : p j ∈ π '' K ∧ p j ∈ Submodule.span ℤ (Set.range h) ∧
      φ (top (p j)) = ℓ (p j) := by
    obtain ⟨hpP, htouch⟩ := mem_filter.1 (hp j)
    obtain ⟨hpK, hph, -⟩ := (hS _).1 (filter_subset _ _ hpP)
    exact ⟨hpK, hph, htouch⟩
  rw [forall_and, forall_and] at hpdata
  obtain ⟨hpK, hph, htouch⟩ := hpdata
  obtain ⟨hpmax, hpspan⟩ := abs_det_le_one_and_span_eq hph hpK hmax
  refine ⟨p, hpspan, hpmax, η, ℓ, ?_, ?_, ?_⟩
  · intro q hqK hq hq0
    rw [hpspan] at hq
    exact hη ⟨q, (hS q).2 ⟨hqK, hq, hq0⟩⟩
  · intro x hx hq hq0 hpos
    rw [hpspan] at hq
    have hqK : π x ∈ π '' K := Set.mem_image_of_mem _ hx
    have hqP : π x ∈ P := mem_filter.2 ⟨(hS _).2 ⟨hqK, hq, hq0⟩, hpos⟩
    exact (htopmax _ hqK x hx rfl).trans (hℓ _ hqP)
  · intro j
    exact ⟨top (p j), htopK _ (hpK j), htopπ _ (hpK j), htouch j⟩

/-- Lifting step: a basis as in `exists_basis_forall_mem_extremePoints` for the projection of `K`
along the last vector of a maximal basis of `K` lifts to such a basis for `K`. -/
private lemma exists_basis_of_projLast [FiniteDimensional ℝ E] {m : ℕ} {K : Set E}
    (hK : IsCompact K) (hneg : ∀ x ∈ K, -x ∈ K) (b : Basis (Fin (m + 1)) ℝ E)
    (hbK : ∀ j, b j ∈ K) (hbmax : ∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |b.det z| ≤ 1)
    (hv : b (Fin.last m) ∈ K.extremePoints ℝ)
    (h' : Basis (Fin m) ℝ (LinearMap.ker (b.coord (Fin.last m))))
    (h'K : ∀ j, h' j ∈ projLast b '' K)
    (h'max : ∀ z, (∀ i, z i ∈ projLast b '' K) → |h'.det z| ≤ 1)
    (h'ext : ∀ q ∈ projLast b '' K, q ∈ Submodule.span ℤ (Set.range h') → q ≠ 0 →
      q ∈ (projLast b '' K).extremePoints ℝ) :
    ∃ h : Basis (Fin (m + 1)) ℝ E, (∀ j, h j ∈ K) ∧
      (∀ z : Fin (m + 1) → E, (∀ i, z i ∈ K) → |h.det z| ≤ 1) ∧
      ∀ y ∈ K, y ∈ Submodule.span ℤ (Set.range h) → y ≠ 0 → y ∈ K.extremePoints ℝ := by
  obtain ⟨p, hpspan, hpmax, η, ℓ, hη, hℓ, htouch⟩ :=
    exists_basis_dual_above_heights hK hneg (projLast b) (b.coord (Fin.last m)) h' h'K h'max
  obtain ⟨h, hhp, hrepr⟩ := exists_lifted_basis b p ℓ
  have hhK (j) : h j ∈ K := by
    rw [hhp]
    induction j using Fin.lastCases with
    | last => simpa using hbK _
    | cast j =>
      obtain ⟨x, hx, hxp, hxℓ⟩ := htouch j
      have := projLast_add_smul b x
      rw [hxp, hxℓ] at this
      simpa [← this]
  have hhmax (z : Fin (m + 1) → E) (hz : ∀ i, z i ∈ K) : |h.det z| ≤ 1 := by
    have heq : h.det z = h.det b * b.det z := by
      conv_lhs => rw [h.det.eq_smul_basis_det b]
      rw [smul_apply, smul_eq_mul]
    have hb : h.det b = p.det fun j ↦ projLast b (b j.castSucc) :=
      det_eq_det_projLast b h p (by simp [hhp]) fun y j ↦ by simp [hrepr]
    rw [heq, abs_mul, hb]
    grw [hpmax _ fun j ↦ Set.mem_image_of_mem _ (hbK _), hbmax z hz, one_mul]
  refine ⟨h, hhK, hhmax, ?_⟩
  intro y hy hyh hy0
  refine mem_extremePoints_of_mem_span_lift hneg b hv hhK hhmax (p := p) (ℓ := ℓ) (η := η) hrepr
    ?_ hη hℓ hy hyh hy0
  rwa [hpspan]

/-- **Lemma 2.3**. A real vector space has a basis of points of the convex hull of a finite
symmetric spanning set which is maximal and whose lattice meets the hull only in vertices. -/
lemma exists_basis_forall_mem_extremePoints [FiniteDimensional ℝ E] {n : ℕ}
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
    refine ⟨h, ?_, ?_, ?_⟩
    · exact fun j ↦ j.elim0
    · intro z _
      rw [Subsingleton.elim z h, h.det_self, abs_one]
    · intro y _ _ hy
      exact (hy (Subsingleton.elim _ _)).elim
  | succ m ih =>
    obtain ⟨b, hb, hbmax⟩ := exists_basis_extremePoints_maximal hn V hV
    have hneg' (q) (hq : q ∈ V.image (projLast b)) : -q ∈ V.image (projLast b) := by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
      exact mem_image.2 ⟨-x, hneg x hx, map_neg _ x⟩
    have hspan : Submodule.span ℝ
        (↑(V.image (projLast b)) : Set (LinearMap.ker (b.coord (Fin.last m)))) = ⊤ := by
      rw [coe_image, Submodule.span_image, hV, Submodule.map_top, range_projLast]
    have hhull : convexHull ℝ
        (↑(V.image (projLast b)) : Set (LinearMap.ker (b.coord (Fin.last m)))) =
        projLast b '' convexHull ℝ (V : Set E) := by
      rw [coe_image, ← LinearMap.image_convexHull]
    obtain ⟨h', h'K, h'max, h'ext⟩ := ih (finrank_ker_coord_last b) _ hneg' hspan
    rw [hhull] at h'K h'max h'ext
    exact exists_basis_of_projLast (V.finite_toSet.isCompact_convexHull ℝ)
      (fun _ ↦ neg_mem_convexHull hneg) b (fun j ↦ extremePoints_subset (hb j)) hbmax (hb _) h' h'K
      h'max h'ext

end CountingDoubling
