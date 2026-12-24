/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# Heller's bound

A set of nonzero vectors of `ℤⁿ` which, together with the unit vectors, only has determinants in
`[-1, 1]` has at most `n * (n + 1)` elements (I. Heller, *On linear systems with integral valued
solutions*, 1957).

## Main definitions

* `CountingDoubling.IsUnimodularFamily`: every determinant of vectors of the set and unit vectors
  lies in `[-1, 1]`.

## Main statements

* `CountingDoubling.card_le_of_isUnimodularFamily`
-/

public section

open Finset Matrix

namespace CountingDoubling

/-- Every determinant of vectors of `S` and unit vectors lies in `[-1, 1]`. -/
@[expose] def IsUnimodularFamily {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ z : Fin n → Fin n → ℤ, (∀ i, z i ∈ S ∨ ∃ j, z i = Pi.single j 1) → |(of z).det| ≤ 1

variable {m n : ℕ}

/-- Appending the row `a • e_last` multiplies the determinant of the other rows by `a`. -/
private lemma det_snoc_single (w : Fin m → Fin (m + 1) → ℤ) (a : ℤ) :
    (of (Fin.snoc w (Pi.single (Fin.last m) a) : Fin (m + 1) → Fin (m + 1) → ℤ)).det =
      a * (of fun i ↦ Fin.init (w i)).det := by
  rw [det_succ_row _ (Fin.last m), sum_eq_single (Fin.last m)]
  · have hsub : (of (Fin.snoc w (Pi.single (Fin.last m) a) : Fin (m + 1) → _)).submatrix
        (Fin.last m).succAbove (Fin.last m).succAbove = of fun i ↦ Fin.init (w i) := by
      ext i j
      simp [Fin.init]
    rw [hsub]
    simp [← two_mul, pow_mul]
  · intro j _ hj
    simp [hj]
  · simp

private lemma IsUnimodularFamily.union_neg {S : Set (Fin n → ℤ)} (h : IsUnimodularFamily S) :
    IsUnimodularFamily {x | x ∈ S ∨ -x ∈ S} := by
  intro z hz
  have hsign : ∀ i, ∃ ε : ℤ, |ε| = 1 ∧ (ε • z i ∈ S ∨ ∃ j, ε • z i = Pi.single j 1) := by
    intro i
    obtain (h | h) | h := hz i
    · exact ⟨1, abs_one, .inl (by rwa [one_smul])⟩
    · exact ⟨-1, by simp, .inl (by rwa [neg_one_smul])⟩
    · exact ⟨1, abs_one, .inr (by rwa [one_smul])⟩
  choose ε hε hmem using hsign
  have hdet : (of fun i ↦ ε i • z i).det = (∏ i, ε i) * (of z).det := by
    exact det_mul_column ε (of z)
  have := h _ hmem
  rwa [hdet, abs_mul, Finset.abs_prod, prod_eq_one fun i _ ↦ hε i, one_mul] at this

private lemma abs_apply_le_one {S : Set (Fin n → ℤ)} (h : IsUnimodularFamily S) {x : Fin n → ℤ}
    (hx : x ∈ S) (j : Fin n) : |x j| ≤ 1 := by
  have hdet := h (Function.update (fun i ↦ Pi.single i 1) j x) (fun i ↦ by
    obtain rfl | hij := eq_or_ne i j
    · exact .inl (by simpa)
    · exact .inr ⟨i, Function.update_of_ne hij _ _⟩)
  have : (of (Function.update (fun i ↦ Pi.single i 1) j x)).det = x j := by
    have h1 : of (Function.update (fun i ↦ Pi.single i 1) j x) =
        (1 : Matrix (Fin n) (Fin n) ℤ).updateRow j (∑ k, x k • (1 : Matrix _ _ ℤ) k) := by
      ext i k
      obtain rfl | hij := eq_or_ne i j
      · simp [Matrix.one_apply]
      · simp [hij, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h1, det_updateRow_sum, det_one, smul_eq_mul, mul_one]
  rwa [this] at hdet

private lemma IsUnimodularFamily.image_init {S : Set (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily S) : IsUnimodularFamily (Fin.init '' S) := by
  intro z hz
  have hlift : ∀ i, ∃ w : Fin (m + 1) → ℤ, Fin.init w = z i ∧ (w ∈ S ∨ ∃ j, w = Pi.single j 1) := by
    intro i
    obtain ⟨w, hw, hwz⟩ | ⟨j, hj⟩ := hz i
    · exact ⟨w, hwz, .inl hw⟩
    · refine ⟨Pi.single j.castSucc 1, ?_, .inr ⟨_, rfl⟩⟩
      ext k
      simp [hj, Fin.init, Pi.single_apply]
  choose w hw hmem using hlift
  have := h (Fin.snoc w (Pi.single (Fin.last m) 1)) (fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact .inr ⟨Fin.last m, by simp⟩
    | cast i => simpa using hmem i)
  rwa [det_snoc_single, one_mul, funext hw] at this

/-- A determinant formed by lifts of a basis and one further lift is the error of the further
height against the linear combination of the basis heights. -/
private lemma abs_sub_sum_le_one {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {w : Fin m → Fin (m + 1) → ℤ} (hw : ∀ i, w i ∈ S ∨ ∃ j, w i = Pi.single j 1)
    {p : Fin (m + 1) → ℤ} (hp : p ∈ S) {c : Fin m → ℤ} (hc : ∑ i, c i • Fin.init (w i) = Fin.init p)
    (hdet : |(of fun i ↦ Fin.init (w i)).det| = 1) :
    |p (Fin.last m) - ∑ i, c i * w i (Fin.last m)| ≤ 1 := by
  set a := p (Fin.last m) - ∑ i, c i * w i (Fin.last m)
  have hpa : p = Pi.single (Fin.last m) a + ∑ i, c i • w i := by
    ext k
    induction k using Fin.lastCases with
    | last => simp [a]
    | cast k =>
      have := congrFun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, Fin.init] at this
      simpa using this.symm
  have hrow : (of (Fin.snoc w p : Fin (m + 1) → _)).det =
      (of (Fin.snoc w (Pi.single (Fin.last m) a) : Fin (m + 1) → _)).det := by
    have hupd : ∀ y : Fin (m + 1) → ℤ,
        (Fin.snoc w y : Fin (m + 1) → _) = Function.update (Fin.snoc w 0) (Fin.last m) y :=
      fun y ↦ (Fin.update_snoc_last _ _ _).symm
    have hzero : ∀ i : Fin m, detRowAlternating
        (Function.update (Fin.snoc w 0 : Fin (m + 1) → _) (Fin.last m) (w i)) = (0 : ℤ) := by
      intro i
      have := (detRowAlternating (n := Fin (m + 1)) (R := ℤ)).map_update_self
        (Fin.snoc w 0 : Fin (m + 1) → _) (Fin.castSucc_lt_last i).ne'
      rwa [Fin.snoc_castSucc] at this
    change detRowAlternating (Fin.snoc w p : Fin (m + 1) → _) =
      detRowAlternating (Fin.snoc w (Pi.single (Fin.last m) a) : Fin (m + 1) → _)
    rw [hupd p, hupd (Pi.single _ _)]
    conv_lhs => rw [hpa]
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_sum,
      sum_eq_zero fun i _ ↦ by rw [AlternatingMap.map_update_smul, hzero, smul_zero], add_zero]
  have := h (Fin.snoc w p) (fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact .inl (by simpa)
    | cast i => simpa using hw i)
  rwa [hrow, det_snoc_single, abs_mul, hdet, mul_one] at this

/-- A vector in the rational span of an independent subset `I` of a unimodular family is an integer
combination of a basis of `ℤᵐ` made of `I` and unit vectors, with coefficients zero on the unit
vectors. -/
private lemma exists_basis_sum_eq {P : Set (Fin m → ℤ)} (h : IsUnimodularFamily P)
    {I : Set (Fin m → ℤ)} (hIP : I ⊆ P)
    (hI : LinearIndepOn ℚ id ((fun x i ↦ (x i : ℚ)) '' I)) {p : Fin m → ℤ} (hp : p ∈ P)
    (hpI : (fun i ↦ (p i : ℚ)) ∈ Submodule.span ℚ ((fun x i ↦ (x i : ℚ)) '' I)) :
    ∃ B : Fin m → Fin m → ℤ, (∀ i, B i ∈ I ∨ ∃ j, B i = Pi.single j 1) ∧
      |(of B).det| = 1 ∧ ∃ c : Fin m → ℤ, ∑ i, c i • B i = p ∧ (∀ i, |c i| ≤ 1) ∧
        ∀ i, B i ∉ I → c i = 0 := by
  classical
  let q : (Fin m → ℤ) → (Fin m → ℚ) := fun x i ↦ x i
  set U : Set (Fin m → ℤ) := Set.range fun j ↦ Pi.single j 1
  have hU : ⊤ ≤ Submodule.span ℚ (q '' (I ∪ U)) := by
    rw [← (Pi.basisFun ℚ (Fin m)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, .inr ⟨j, rfl⟩, ?_⟩
    ext k
    simp [q, Pi.single_apply]
  have hsub : q '' I ⊆ q '' (I ∪ U) := Set.image_mono Set.subset_union_left
  set b := Module.Basis.extendLe hI hsub hU
  have hmem : ∀ x : hI.extend hsub, ∃ y ∈ I ∪ U, q y = b x := by
    intro x
    rw [Module.Basis.extendLe_apply_self]
    exact hI.extend_subset hsub x.property
  choose y hy hyb using hmem
  have : Fintype (hI.extend hsub) := FiniteDimensional.fintypeBasisIndex b
  let e : Fin m ≃ hI.extend hsub :=
    (finCongr (by rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun])).trans
      (Fintype.equivFin _).symm
  set B : Fin m → Fin m → ℤ := fun i ↦ y (e i)
  have hqB : ∀ i, q (B i) = b.reindex e.symm i := by
    intro i
    simp [B, hyb]
  have hB : ∀ i, B i ∈ I ∨ ∃ j, B i = Pi.single j 1 := by
    intro i
    obtain h | ⟨j, hj⟩ := hy (e i)
    exacts [.inl h, .inr ⟨j, hj.symm⟩]
  have hdetne : (of B).det ≠ 0 := by
    have hunit : IsUnit (of fun i ↦ q (B i)) := by
      rw [← linearIndependent_row_iff_isUnit]
      change LinearIndependent ℚ fun i ↦ q (B i)
      simp_rw [hqB]
      exact (b.reindex e.symm).linearIndependent
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
    have hmap : (of fun i ↦ q (B i)) = (of B).map (Int.castRingHom ℚ) := rfl
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hunit
    exact fun h0 ↦ hunit (by rw [h0, map_zero])
  have hBP : ∀ i, B i ∈ P ∨ ∃ j, B i = Pi.single j 1 := fun i ↦ (hB i).imp_left (@hIP _)
  have hdet : |(of B).det| = 1 :=
    le_antisymm (h B hBP) (Int.one_le_abs hdetne)
  have hcramer : ∑ i, (of fun k ↦ Function.update B i p k).det • B i = (of B).det • p := by
    have := mulVec_cramer (of B)ᵀ p
    rw [det_transpose] at this
    rw [← this]
    ext k
    rw [mulVec_eq_sum, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [cramer_transpose_apply]
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      transpose_apply, of_apply]
    rw [mul_comm]
    rfl
  set c : Fin m → ℤ := fun i ↦ (of B).det * (of fun k ↦ Function.update B i p k).det
  have hsq : (of B).det * (of B).det = 1 := by
    rw [← abs_mul_abs_self, hdet, mul_one]
  have hc : ∑ i, c i • B i = p := by
    simp_rw [c, mul_smul, ← smul_sum, hcramer, smul_smul, hsq, one_smul]
  have hcle : ∀ i, |c i| ≤ 1 := by
    intro i
    rw [abs_mul, hdet, one_mul]
    refine h _ fun k ↦ ?_
    obtain rfl | hk := eq_or_ne k i
    · exact .inl (by simpa)
    · rw [Function.update_of_ne hk]
      exact hBP k
  refine ⟨B, hB, hdet, c, hc, hcle, ?_⟩
  intro i hi
  have hsum : ∑ k, (c k : ℚ) • b.reindex e.symm k = q p := by
    simp_rw [← hqB, ← hc]
    ext j
    simp [q]
  have hrepr : (b.reindex e.symm).repr (q p) i = c i := by
    rw [← hsum, Module.Basis.repr_sum_self]
  have hzero : (b.reindex e.symm).repr (q p) i = 0 := by
    have hle : Submodule.span ℚ (q '' I) ≤
        Submodule.span ℚ (b.reindex e.symm '' {k | B k ∈ I}) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxb : q x ∈ Set.range (b.reindex e.symm) := by
        rw [Module.Basis.range_reindex, Module.Basis.range_extendLe]
        exact hI.subset_extend hsub (Set.mem_image_of_mem _ hx)
      obtain ⟨k, hk⟩ := hxb
      rw [← hk]
      refine Submodule.subset_span (Set.mem_image_of_mem _ ?_)
      have : B k = x := by
        have hinj : Function.Injective q := fun u v huv ↦
          funext fun j ↦ Int.cast_injective (α := ℚ) (congrFun huv j)
        exact hinj (by rw [hqB, hk])
      simpa [this]
    have := (b.reindex e.symm).repr_support_subset_of_mem_span _ (hle hpI)
    by_contra hne
    exact hi (this (Finsupp.mem_support_iff.2 hne))
  exact_mod_cast hrepr.symm.trans hzero

/-- Two consecutive heights over each of the vectors of an independent set `I` and over `p` force
`p` to be `±` an element of `I`. -/
private lemma mem_or_neg_mem_of_two_lifts {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {I : Set (Fin m → ℤ)} {p : Fin m → ℤ} (hp0 : p ≠ 0) (τ : (Fin m → ℤ) → ℤ)
    (hτ : ∀ x, x ∈ I ∨ x = p → ∀ ε : ℤ, ε = 0 ∨ ε = 1 → Fin.snoc x (τ x + ε) ∈ S)
    (hI : LinearIndepOn ℚ id ((fun x i ↦ (x i : ℚ)) '' I))
    (hpI : (fun i ↦ (p i : ℚ)) ∈ Submodule.span ℚ ((fun x i ↦ (x i : ℚ)) '' I)) :
    p ∈ I ∨ -p ∈ I := by
  classical
  have hmemS : ∀ x, x ∈ I ∨ x = p → x ∈ Fin.init '' S := fun x hx ↦
    ⟨_, hτ x hx 0 (.inl rfl), Fin.init_snoc _ _⟩
  obtain ⟨B, hB, hdet, c, hc, hcle, hc0⟩ := exists_basis_sum_eq h.image_init
    (fun x hx ↦ hmemS x (.inl hx)) hI (hmemS p (.inr rfl)) hpI
  have key : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → ∀ δ : Fin m → ℤ, (∀ i, δ i = 0 ∨ δ i = 1) →
      |τ p + ε - ∑ i, c i * (τ (B i) + δ i)| ≤ 1 := by
    intro ε hε δ hδ
    let w : Fin m → Fin (m + 1) → ℤ := fun i ↦
      if B i ∈ I then Fin.snoc (B i) (τ (B i) + δ i) else Fin.snoc (B i) 0
    have hinit : ∀ i, Fin.init (w i) = B i := by
      intro i
      simp only [w]
      split <;> exact Fin.init_snoc _ _
    have := abs_sub_sum_le_one h (w := w) (p := Fin.snoc p (τ p + ε)) (c := c) (fun i ↦ by
        by_cases hi : B i ∈ I
        · exact .inl (by simpa [w, hi] using hτ (B i) (.inl hi) _ (hδ i))
        · obtain ⟨j, hj⟩ := (hB i).resolve_left hi
          refine .inr ⟨j.castSucc, ?_⟩
          ext k
          simp only [w, ite_eq_right hi]
          induction k using Fin.lastCases with
          | last => simp [(Fin.castSucc_lt_last j).ne']
          | cast k => simp [hj, Pi.single_apply])
      (hτ p (.inr rfl) ε hε) (by simpa [hinit] using hc) (by simpa [hinit] using hdet)
    rw [Fin.snoc_last] at this
    convert this using 3
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : B i ∈ I
    · simp [w, hi]
    · simp [hc0 i hi]
  have hsum : ∑ i, |c i| ≤ 1 := by
    have hmax := key 1 (.inr rfl) (fun i ↦ if 0 ≤ c i then 0 else 1) (fun i ↦ by grind)
    have hmin := key 0 (.inl rfl) (fun i ↦ if 0 ≤ c i then 1 else 0) (fun i ↦ by grind)
    have hdiff : ∑ i, c i * (τ (B i) + if 0 ≤ c i then 1 else 0) -
        ∑ i, c i * (τ (B i) + if 0 ≤ c i then 0 else 1) = ∑ i, |c i| := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      split
      · rw [abs_of_nonneg ‹_›]; ring
      · rw [abs_of_neg (not_le.1 ‹_›)]; ring
    rw [abs_le] at hmax hmin
    linarith
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h0
    exact hp0 (by rw [← hc]; simp [h0])
  have hrest : ∀ k ≠ i, c k = 0 := by
    intro k hk
    have := sum_le_sum_of_subset_of_nonneg (subset_univ {i, k}) fun j _ _ ↦ abs_nonneg (c j)
    rw [sum_pair hk.symm] at this
    exact abs_nonpos_iff.1 (by linarith [Int.one_le_abs hi])
  have hpi : p = c i • B i := by
    rw [← hc, sum_eq_single i (fun k _ hk ↦ by rw [hrest k hk, zero_smul]) (by simp)]
  have hBi : B i ∈ I := by_contra fun hn ↦ hi (hc0 i hn)
  obtain hci | hci : c i = 1 ∨ c i = -1 := by grind
  · exact .inl (by rwa [hpi, hci, one_smul])
  · exact .inr (by rwa [hpi, hci, neg_one_smul, neg_neg])

/-- A symmetric set of vectors with two consecutive heights in a unimodular family has at most
`2 * m` elements. -/
private lemma card_le_two_mul_of_two_lifts {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {D : Finset (Fin m → ℤ)} (hD0 : 0 ∉ D) (τ : (Fin m → ℤ) → ℤ)
    (hτ : ∀ x ∈ D, ∀ ε : ℤ, ε = 0 ∨ ε = 1 → Fin.snoc x (τ x + ε) ∈ S) : #D ≤ 2 * m := by
  classical
  let q : (Fin m → ℤ) → (Fin m → ℚ) := fun x i ↦ x i
  have hq : Function.Injective q := fun u v huv ↦
    funext fun j ↦ Int.cast_injective (α := ℚ) (congrFun huv j)
  obtain ⟨I, hI, hmax⟩ := (D.powerset.filter fun I : Finset (Fin m → ℤ) ↦
    LinearIndepOn ℚ id (q '' I)).exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset D, by simp⟩⟩
  rw [mem_filter, mem_powerset] at hI
  obtain ⟨hID, hI⟩ := hI
  have hIm : #I ≤ m := by
    have := (show LinearIndependent ℚ (fun x : I ↦ q x) from
      (linearIndepOn_iff_image hq.injOn).2 hI).fintype_card_le_finrank
    simpa using this
  have hcover : D ⊆ I ∪ I.image Neg.neg := by
    intro p hp
    rw [mem_union, mem_image]
    by_cases hpI : p ∈ I
    · exact .inl hpI
    have hspan : q p ∈ Submodule.span ℚ (q '' I) := by
      by_contra hn
      have hins : LinearIndepOn ℚ id (q '' (insert p I : Finset _)) := by
        rw [coe_insert, Set.image_insert_eq]
        exact hI.id_insert hn
      have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (insert_subset hp hID), hins⟩)
      rw [card_insert_of_notMem hpI] at this
      omega
    obtain h' | h' := mem_or_neg_mem_of_two_lifts h (I := I) (p := p)
      (fun h0 ↦ hD0 (h0 ▸ hp)) τ
      (fun x hx ↦ hτ x (hx.elim (@hID _) (· ▸ hp))) hI hspan
    · exact .inl h'
    · exact .inr ⟨-p, h', neg_neg p⟩
  grw [card_le_card hcover, card_union_le, card_image_le]
  omega

private lemma card_le_of_symmetric {S : Finset (Fin n → ℤ)} (h0 : 0 ∉ S)
    (h : IsUnimodularFamily (S : Set (Fin n → ℤ))) (hneg : ∀ x ∈ S, -x ∈ S) :
    #S ≤ n * (n + 1) := by
  classical
  induction n with
  | zero =>
    have : S = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h0 (by rwa [Subsingleton.elim x 0] at hx)
    simp [this]
  | succ m ih =>
    set fib : (Fin m → ℤ) → Finset (Fin (m + 1) → ℤ) := fun p ↦ S.filter (Fin.init · = p)
    set P := (S.image Fin.init).erase 0 with hP
    have hPcard : #P ≤ m * (m + 1) := by
      refine ih (notMem_erase 0 _) ?_ ?_
      · intro z hz
        refine h.image_init z fun i ↦ (hz i).imp_left fun hi ↦ ?_
        have := mem_of_mem_erase (mem_coe.1 hi)
        rwa [mem_image] at this
      · intro x hx
        obtain ⟨hx0, hx⟩ := mem_erase.1 hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_erase.2 ⟨neg_ne_zero.2 hx0, mem_image.2 ⟨-y, hneg y hy, rfl⟩⟩
    have hsnoc : ∀ p, ∀ x ∈ fib p, x = Fin.snoc p (x (Fin.last m)) := by
      intro p x hx
      rw [← (mem_filter.1 hx).2, Fin.snoc_init_self]
    have hcardle : ∀ (p) (t : Finset ℤ), (∀ x ∈ fib p, x (Fin.last m) ∈ t) → #(fib p) ≤ #t := by
      intro p t ht
      refine card_le_card_of_injOn _ ht fun x hx y hy hxy ↦ ?_
      rw [hsnoc p x hx, hsnoc p y hy, hxy]
    have hfib0 : #(fib 0) ≤ 2 := by
      refine hcardle 0 {-1, 1} fun x hx ↦ ?_
      have hx0 : x (Fin.last m) ≠ 0 := by
        intro h'
        refine h0 ?_
        have := hsnoc 0 x hx
        rw [h', (by ext k; induction k using Fin.lastCases <;> simp :
          (Fin.snoc 0 0 : Fin (m + 1) → ℤ) = 0)] at this
        exact this ▸ (mem_filter.1 hx).1
      have := abs_le.1 (abs_apply_le_one h (mem_coe.2 (mem_filter.1 hx).1) (Fin.last m))
      grind
    have hclose : ∀ p ≠ 0, ∀ x ∈ fib p, ∀ y ∈ fib p, x (Fin.last m) - y (Fin.last m) ≤ 1 := by
      intro p hp x hx y hy
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
      let e : Fin m → Fin (m + 1) → ℤ := fun i ↦ Pi.single i.castSucc 1
      have hw : ∀ i, Function.update e j y i ∈
          (S : Set (Fin (m + 1) → ℤ)) ∨
          ∃ k, Function.update e j y i = Pi.single k 1 := by
        intro i
        obtain rfl | hij := eq_or_ne i j
        · exact .inl (by simpa using (mem_filter.1 hy).1)
        · exact .inr ⟨i.castSucc, Function.update_of_ne hij _ _⟩
      have hinit : (fun i ↦ Fin.init (Function.update e j y i)) =
          Function.update (fun i ↦ Pi.single i 1) j p := by
        ext i k
        obtain rfl | hij := eq_or_ne i j
        · simp [← (mem_filter.1 hy).2]
        · simp [e, hij, Fin.init, Pi.single_apply]
      have hdet : (of (Function.update (fun i ↦ Pi.single i 1) j p)).det = p j := by
        have h1 : of (Function.update (fun i ↦ Pi.single i 1) j p) =
            (1 : Matrix (Fin m) (Fin m) ℤ).updateRow j (∑ k, p k • (1 : Matrix _ _ ℤ) k) := by
          ext i k
          obtain rfl | hij := eq_or_ne i j
          · simp [Matrix.one_apply]
          · simp [hij, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [h1, det_updateRow_sum, det_one, smul_eq_mul, mul_one]
      have hpj : |p j| = 1 := by
        refine le_antisymm ?_ (Int.one_le_abs hj)
        have := abs_apply_le_one h (mem_coe.2 (mem_filter.1 hy).1) j.castSucc
        rwa [(by rw [← (mem_filter.1 hy).2]; rfl : y j.castSucc = p j)] at this
      have hsum : ∑ i, (Pi.single j 1 : Fin m → ℤ) i •
          Fin.init (Function.update e j y i) = Fin.init x := by
        rw [sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul]) (by simp),
          Pi.single_eq_same, one_smul, Function.update_self, (mem_filter.1 hy).2,
          (mem_filter.1 hx).2]
      have := abs_sub_sum_le_one h hw (mem_coe.2 (mem_filter.1 hx).1) hsum
        (by rw [hinit, hdet, hpj])
      rw [sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_mul]) (by simp),
        Pi.single_eq_same, one_mul, Function.update_self] at this
      exact (le_abs_self _).trans this
    have htwo : ∀ p ≠ 0, ∃ τ : ℤ, ∀ x ∈ fib p, x (Fin.last m) ∈ ({τ, τ + 1} : Finset ℤ) := by
      intro p hp
      obtain he | hne := (fib p).eq_empty_or_nonempty
      · exact ⟨0, by simp [he]⟩
      obtain ⟨y, hy, hmin⟩ := (fib p).exists_min_image (· (Fin.last m)) hne
      refine ⟨y (Fin.last m), fun x hx ↦ ?_⟩
      have h1 : y (Fin.last m) ≤ x (Fin.last m) := hmin x hx
      have h2 := hclose p hp x hx y hy
      rw [mem_insert, mem_singleton]
      omega
    choose! τ hτ using htwo
    have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp ↦ (mem_erase.1 hp).1
    set D := P.filter fun p ↦ 2 ≤ #(fib p)
    have hfib : ∀ p ∈ P, #(fib p) ≤ 1 + if p ∈ D then 1 else 0 := by
      intro p hp
      have h2 : #(fib p) ≤ 2 := (hcardle p _ (hτ p (hP0 p hp))).trans card_le_two
      simp only [D, mem_filter, hp, true_and]
      split <;> omega
    have hD : #D ≤ 2 * m := by
      refine card_le_two_mul_of_two_lifts h (fun hmem ↦ hP0 0 (mem_filter.1 hmem).1 rfl) τ ?_
      intro p hp ε hε
      obtain ⟨hpP, hp2⟩ := mem_filter.1 hp
      have himage : (fib p).image (· (Fin.last m)) = {τ p, τ p + 1} := by
        refine eq_of_subset_of_card_le (image_subset_iff.2 (hτ p (hP0 p hpP))) ?_
        rw [card_image_of_injOn fun x hx y hy hxy ↦ by
          rw [hsnoc p x hx, hsnoc p y hy, hxy]]
        exact card_le_two.trans hp2
      have : τ p + ε ∈ (fib p).image (· (Fin.last m)) := by
        rw [himage]
        grind
      obtain ⟨x, hx, hxε⟩ := mem_image.1 this
      rw [← hxε, ← hsnoc p x hx]
      exact (mem_filter.1 hx).1
    have hsplit : #S ≤ #(fib 0) + ∑ p ∈ P, #(fib p) := by
      have : S ⊆ fib 0 ∪ P.biUnion fib := by
        intro x hx
        rw [mem_union, mem_biUnion]
        by_cases hx0 : Fin.init x = 0
        · exact .inl (mem_filter.2 ⟨hx, hx0⟩)
        · exact .inr ⟨_, mem_erase.2 ⟨hx0, mem_image_of_mem _ hx⟩, mem_filter.2 ⟨hx, rfl⟩⟩
      grw [card_le_card this, card_union_le, card_biUnion_le]
    have hsum : ∑ p ∈ P, #(fib p) ≤ #P + #D := by
      refine (sum_le_sum hfib).trans_eq ?_
      rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id,
        filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
    nlinarith

/-- **Heller's bound**. -/
lemma card_le_of_isUnimodularFamily {S : Finset (Fin n → ℤ)} (h0 : 0 ∉ S)
    (h : IsUnimodularFamily (S : Set (Fin n → ℤ))) : #S ≤ n * (n + 1) := by
  classical
  refine (card_le_card (subset_union_left (s₂ := S.image Neg.neg))).trans
    (card_le_of_symmetric ?_ ?_ ?_)
  · simp [h0]
  · intro z hz
    refine h.union_neg z fun i ↦ (hz i).imp_left fun hi ↦ ?_
    simp only [coe_union, coe_image, Set.mem_union, mem_coe, Set.mem_image] at hi
    obtain hi | ⟨y, hy, hyz⟩ := hi
    · exact .inl hi
    · exact .inr (by rwa [← hyz, neg_neg])
  · intro x hx
    rw [mem_union, mem_image] at hx ⊢
    obtain hx | ⟨y, hy, rfl⟩ := hx
    · exact .inr ⟨x, hx, rfl⟩
    · exact .inl (by rwa [neg_neg])

end CountingDoubling
