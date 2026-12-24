/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Heller's bound

A set of nonzero vectors of `ℤⁿ` which, together with the unit vectors, only has determinants in
`[-1, 1]` has at most `n * (n + 1)` elements (I. Heller, *On linear systems with integral valued
solutions*, 1957). The proof is by induction on `n`, deleting the last coordinate.

## Main definitions

* `CountingDoubling.IsUnimodularFamily`: every determinant of vectors of the set and unit vectors
  lies in `[-1, 1]`.

## Main statements

* `CountingDoubling.card_le_of_isUnimodularFamily`
-/

public section

open Finset Matrix Module

namespace CountingDoubling

/-- Every determinant of vectors of `S` and unit vectors lies in `[-1, 1]`. -/
@[expose] def IsUnimodularFamily {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ z : Fin n → Fin n → ℤ, (∀ i, z i ∈ S ∨ ∃ j, z i = Pi.single j 1) → |(of z).det| ≤ 1

variable {m n : ℕ}

private lemma IsUnimodularFamily.mono {S T : Set (Fin n → ℤ)} (hT : IsUnimodularFamily T)
    (h : S ⊆ T) : IsUnimodularFamily S :=
  fun z hz ↦ hT z fun i ↦ (hz i).imp_left (@h _)

private lemma IsUnimodularFamily.union_neg {S : Set (Fin n → ℤ)} (h : IsUnimodularFamily S) :
    IsUnimodularFamily {x | x ∈ S ∨ -x ∈ S} := by
  intro z hz
  have hsign (i) : ∃ ε : ℤ, |ε| = 1 ∧ (ε • z i ∈ S ∨ ∃ j, ε • z i = Pi.single j 1) := by
    obtain (hi | hi) | hi := hz i
    · exact ⟨1, abs_one, .inl (by simpa)⟩
    · exact ⟨-1, by simp, .inl (by simpa)⟩
    · exact ⟨1, abs_one, .inr (by simpa)⟩
  choose ε hε hmem using hsign
  have hdet : (of fun i ↦ ε i • z i).det = (∏ i, ε i) * (of z).det := det_mul_column ε (of z)
  have := h _ hmem
  rwa [hdet, abs_mul, Finset.abs_prod, prod_eq_one fun i _ ↦ hε i, one_mul] at this

/-- The determinant of the unit vectors with one of them replaced by `x` is a coordinate of `x`. -/
private lemma det_of_update_single (x : Fin n → ℤ) (j : Fin n) :
    (of (Function.update (fun i ↦ Pi.single i 1) j x)).det = x j := by
  have hone : of (fun i ↦ Pi.single i 1 : Fin n → Fin n → ℤ) = 1 := by
    ext i k
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  change ((of fun i ↦ Pi.single i 1).updateRow j x).det = x j
  rw [hone, ← cramer_transpose_apply, transpose_one, cramer_one, one_apply_eq_self]

private lemma abs_apply_le_one {S : Set (Fin n → ℤ)} (h : IsUnimodularFamily S) {x : Fin n → ℤ}
    (hx : x ∈ S) (j : Fin n) : |x j| ≤ 1 := by
  set z : Fin n → Fin n → ℤ := Function.update (fun i ↦ Pi.single i 1) j x with hz
  have hrows (i) : z i ∈ S ∨ ∃ k, z i = Pi.single k 1 := by
    rw [hz]
    obtain rfl | hij := eq_or_ne i j
    · left
      simpa
    · exact .inr ⟨i, Function.update_of_ne hij _ _⟩
  have := h _ hrows
  rwa [hz, det_of_update_single] at this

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

private lemma IsUnimodularFamily.image_init {S : Set (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily S) : IsUnimodularFamily (Fin.init '' S) := by
  intro z hz
  have hlift (i) : ∃ w : Fin (m + 1) → ℤ, Fin.init w = z i ∧ (w ∈ S ∨ ∃ j, w = Pi.single j 1) := by
    obtain ⟨w, hw, hwz⟩ | ⟨j, hj⟩ := hz i
    · exact ⟨w, hwz, .inl hw⟩
    · refine ⟨Pi.single j.castSucc 1, ?_, .inr ⟨_, rfl⟩⟩
      ext k
      simp [hj, Fin.init, Pi.single_apply]
  choose w hw hmem using hlift
  have hrows (i) :
      (Fin.snoc w (Pi.single (Fin.last m) 1) : Fin (m + 1) → Fin (m + 1) → ℤ) i ∈ S ∨
        ∃ j, (Fin.snoc w (Pi.single (Fin.last m) 1) : Fin (m + 1) → Fin (m + 1) → ℤ) i =
          Pi.single j 1 := by
    induction i using Fin.lastCases with
    | last => exact .inr ⟨Fin.last m, by simp⟩
    | cast i => simpa using hmem i
  have := h _ hrows
  rwa [det_snoc_single, one_mul, funext hw] at this

/-- Subtracting a combination of the other rows from the last row leaves only its height. -/
private lemma det_snoc_eq_sub_sum_mul_det (w : Fin m → Fin (m + 1) → ℤ) {p : Fin (m + 1) → ℤ}
    (c : Fin m → ℤ) (hc : ∑ i, c i • Fin.init (w i) = Fin.init p) :
    (of (Fin.snoc w p : Fin (m + 1) → _)).det =
      (p (Fin.last m) - ∑ i, c i * w i (Fin.last m)) * (of fun i ↦ Fin.init (w i)).det := by
  set a := p (Fin.last m) - ∑ i, c i * w i (Fin.last m) with ha
  set A := of (Fin.snoc w (Pi.single (Fin.last m) a) : Fin (m + 1) → Fin (m + 1) → ℤ) with hA
  have hp : ∑ k, (Fin.snoc c 1 : Fin (m + 1) → ℤ) k • A k = p := by
    ext k
    induction k using Fin.lastCases with
    | last => simp [Fin.sum_univ_castSucc, hA, ha]
    | cast k =>
      simpa [Fin.sum_univ_castSucc, hA, Fin.init, (Fin.castSucc_lt_last k).ne] using congrFun hc k
  have hrow : of (Fin.snoc w p : Fin (m + 1) → _) = A.updateRow (Fin.last m) p := by
    change _ = of (Function.update (Fin.snoc w _) (Fin.last m) p)
    rw [Fin.update_snoc_last]
  have := det_updateRow_sum A (Fin.last m) (Fin.snoc c 1)
  rwa [hp, ← hrow, Fin.snoc_last, one_smul, hA, det_snoc_single] at this

/-- A determinant formed by lifts of a basis and one further lift is the error of the further
height against the linear combination of the basis heights. -/
private lemma abs_sub_sum_le_one {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {w : Fin m → Fin (m + 1) → ℤ} (hw : ∀ i, w i ∈ S ∨ ∃ j, w i = Pi.single j 1)
    {p : Fin (m + 1) → ℤ} (hp : p ∈ S) {c : Fin m → ℤ} (hc : ∑ i, c i • Fin.init (w i) = Fin.init p)
    (hdet : |(of fun i ↦ Fin.init (w i)).det| = 1) :
    |p (Fin.last m) - ∑ i, c i * w i (Fin.last m)| ≤ 1 := by
  have hrows (i) : (Fin.snoc w p : Fin (m + 1) → Fin (m + 1) → ℤ) i ∈ S ∨
      ∃ j, (Fin.snoc w p : Fin (m + 1) → Fin (m + 1) → ℤ) i = Pi.single j 1 := by
    induction i using Fin.lastCases with
    | last =>
      left
      simpa
    | cast i => simpa using hw i
  have := h _ hrows
  rwa [det_snoc_eq_sub_sum_mul_det w c hc, abs_mul, hdet, mul_one] at this

/-- A vector of `ℤᵐ` as a vector of `ℚᵐ`. -/
private def toRat (x : Fin m → ℤ) : Fin m → ℚ :=
  fun i ↦ x i

private lemma toRat_injective : Function.Injective (toRat (m := m)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun h i)

/-- An independent set of integer vectors extends by unit vectors to a basis of `ℚᵐ`. -/
private lemma exists_basis_extending {I : Set (Fin m → ℤ)}
    (hI : LinearIndepOn ℚ id (toRat '' I)) :
    ∃ (B : Fin m → Fin m → ℤ) (b : Basis (Fin m) ℚ (Fin m → ℚ)), (∀ i, b i = toRat (B i)) ∧
      (∀ i, B i ∈ I ∨ ∃ j, B i = Pi.single j 1) ∧ ∀ x ∈ I, ∃ i, B i = x := by
  classical
  set U : Set (Fin m → ℤ) := Set.range fun j ↦ Pi.single j 1
  have hspan : ⊤ ≤ Submodule.span ℚ (toRat '' (I ∪ U)) := by
    rw [← (Pi.basisFun ℚ (Fin m)).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, .inr ⟨j, rfl⟩, ?_⟩
    ext k
    simp [toRat, Pi.single_apply]
  have hsub : toRat '' I ⊆ toRat '' (I ∪ U) := Set.image_mono Set.subset_union_left
  set b := Basis.extendLe hI hsub hspan
  have hmem (x : hI.extend hsub) : ∃ y ∈ I ∪ U, toRat y = b x := by
    rw [Basis.extendLe_apply_self]
    exact hI.extend_subset hsub x.property
  choose y hy hyb using hmem
  have : Fintype (hI.extend hsub) := FiniteDimensional.fintypeBasisIndex b
  set e : Fin m ≃ hI.extend hsub :=
    (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_basis b, finrank_fin_fun])).symm
  refine ⟨fun i ↦ y (e i), b.reindex e.symm, ?_, ?_, ?_⟩
  · intro i
    simp [hyb]
  · intro i
    obtain h | ⟨j, hj⟩ := hy (e i)
    exacts [.inl h, .inr ⟨j, hj.symm⟩]
  · intro x hx
    have hxb : toRat x ∈ Set.range (b.reindex e.symm) := by
      rw [Basis.range_reindex, Basis.range_extendLe]
      exact hI.subset_extend hsub (Set.mem_image_of_mem _ hx)
    obtain ⟨k, hk⟩ := hxb
    exact ⟨k, toRat_injective (by simpa [hyb] using hk)⟩

private lemma det_ne_zero_of_basis {B : Fin m → Fin m → ℤ} (b : Basis (Fin m) ℚ (Fin m → ℚ))
    (hb : ∀ i, b i = toRat (B i)) : (of B).det ≠ 0 := by
  have hunit : IsUnit (of fun i ↦ toRat (B i)) := by
    rw [← linearIndependent_row_iff_isUnit, ← funext hb]
    exact b.linearIndependent
  have hmap : (of fun i ↦ toRat (B i)) = (Int.castRingHom ℚ).mapMatrix (of B) := rfl
  rw [isUnit_iff_isUnit_det, hmap, ← RingHom.map_det, isUnit_iff_ne_zero] at hunit
  exact fun h ↦ hunit (by rw [h, map_zero])

/-- **Cramer's rule** for a combination of the rows of an integer matrix. -/
private lemma sum_det_update_smul (B : Fin m → Fin m → ℤ) (p : Fin m → ℤ) :
    ∑ i, (of (Function.update B i p)).det • B i = (of B).det • p := by
  have := mulVec_cramer (of B)ᵀ p
  rw [det_transpose, mulVec_transpose, vecMul_eq_sum] at this
  simp_rw [cramer_transpose_apply] at this
  exact this

/-- The coefficients of a vector in the span of `I` vanish outside `I`. -/
private lemma eq_zero_of_mem_span {B : Fin m → Fin m → ℤ} (b : Basis (Fin m) ℚ (Fin m → ℚ))
    (hb : ∀ i, b i = toRat (B i)) {I : Set (Fin m → ℤ)} (hIB : ∀ x ∈ I, ∃ i, B i = x)
    {c p : Fin m → ℤ} (hc : ∑ i, c i • B i = p) (hp : toRat p ∈ Submodule.span ℚ (toRat '' I))
    {i : Fin m} (hi : B i ∉ I) : c i = 0 := by
  have hsum : ∑ k, (c k : ℚ) • b k = toRat p := by
    simp_rw [hb, ← hc]
    ext j
    simp [toRat]
  have hle : Submodule.span ℚ (toRat '' I) ≤ Submodule.span ℚ (b '' {k | B k ∈ I}) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, rfl⟩ := hIB x hx
    exact Submodule.subset_span ⟨k, hx, hb k⟩
  have hrepr : b.repr (toRat p) i = c i := by rw [← hsum, b.repr_sum_self]
  by_contra hne
  exact hi (b.repr_support_subset_of_mem_span _ (hle hp)
    (Finsupp.mem_support_iff.2 (by simpa [hrepr])))

/-- A vector in the rational span of an independent subset `I` of a unimodular family is an integer
combination of a basis of `ℤᵐ` made of `I` and unit vectors, with coefficients zero on the unit
vectors. -/
private lemma exists_basis_sum_eq {P : Set (Fin m → ℤ)} (h : IsUnimodularFamily P)
    {I : Set (Fin m → ℤ)} (hIP : I ⊆ P) (hI : LinearIndepOn ℚ id (toRat '' I)) {p : Fin m → ℤ}
    (hpI : toRat p ∈ Submodule.span ℚ (toRat '' I)) :
    ∃ B : Fin m → Fin m → ℤ, (∀ i, B i ∈ I ∨ ∃ j, B i = Pi.single j 1) ∧
      |(of B).det| = 1 ∧ ∃ c : Fin m → ℤ, ∑ i, c i • B i = p ∧ ∀ i, B i ∉ I → c i = 0 := by
  obtain ⟨B, b, hb, hB, hIB⟩ := exists_basis_extending hI
  have hdet : |(of B).det| = 1 :=
    le_antisymm (h B fun i ↦ (hB i).imp_left (@hIP _))
      (Int.one_le_abs (det_ne_zero_of_basis b hb))
  set c : Fin m → ℤ := fun i ↦ (of B).det * (of (Function.update B i p)).det
  have hsq : (of B).det * (of B).det = 1 := by rw [← abs_mul_abs_self, hdet, mul_one]
  have hc : ∑ i, c i • B i = p := by
    simp_rw [c, mul_smul, ← smul_sum, sum_det_update_smul, smul_smul, hsq, one_smul]
  exact ⟨B, hB, hdet, c, hc, fun i hi ↦ eq_zero_of_mem_span b hb hIB hc hpI hi⟩

/-- The height of a lift of `p` differs from the combination of the heights of lifts of a basis by
at most one. -/
private lemma abs_height_sub_sum_le_one {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {I : Set (Fin m → ℤ)} {p : Fin m → ℤ} (τ : (Fin m → ℤ) → ℤ)
    (hτ : ∀ x, x ∈ I ∨ x = p → ∀ ε : ℤ, ε = 0 ∨ ε = 1 → Fin.snoc x (τ x + ε) ∈ S)
    {B : Fin m → Fin m → ℤ} (hB : ∀ i, B i ∈ I ∨ ∃ j, B i = Pi.single j 1)
    (hdet : |(of B).det| = 1) {c : Fin m → ℤ} (hc : ∑ i, c i • B i = p)
    (hc0 : ∀ i, B i ∉ I → c i = 0) {ε : ℤ} (hε : ε = 0 ∨ ε = 1) {δ : Fin m → ℤ}
    (hδ : ∀ i, δ i = 0 ∨ δ i = 1) : |τ p + ε - ∑ i, c i * (τ (B i) + δ i)| ≤ 1 := by
  classical
  set w : Fin m → Fin (m + 1) → ℤ := fun i ↦
    if B i ∈ I then Fin.snoc (B i) (τ (B i) + δ i) else Fin.snoc (B i) 0 with hw
  have hinit : (fun i ↦ Fin.init (w i)) = B := by
    ext1 i
    simp only [hw]
    split <;> exact Fin.init_snoc _ _
  have hrows (i) : w i ∈ S ∨ ∃ j, w i = Pi.single j 1 := by
    by_cases hi : B i ∈ I
    · left
      simpa [hw, hi] using hτ (B i) (.inl hi) _ (hδ i)
    obtain ⟨j, hj⟩ := (hB i).resolve_left hi
    refine .inr ⟨j.castSucc, ?_⟩
    ext k
    simp only [hw, ite_eq_right hi]
    induction k using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last j).ne']
    | cast k => simp [hj, Pi.single_apply]
  have hsum : ∑ i, c i * w i (Fin.last m) = ∑ i, c i * (τ (B i) + δ i) := by
    congr with i
    by_cases hi : B i ∈ I
    · simp [hw, hi]
    · simp [hc0 i hi]
  have := abs_sub_sum_le_one h hrows (hτ p (.inr rfl) ε hε) (c := c)
    (by simpa [congrFun hinit] using hc) (by rwa [hinit])
  rwa [Fin.snoc_last, hsum] at this

/-- Choosing the heights according to the signs of the coefficients bounds their total size. -/
private lemma sum_abs_le_one_of_forall_abs_le_one {c t : Fin m → ℤ} {a : ℤ}
    (H : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → ∀ δ : Fin m → ℤ, (∀ i, δ i = 0 ∨ δ i = 1) →
      |a + ε - ∑ i, c i * (t i + δ i)| ≤ 1) : ∑ i, |c i| ≤ 1 := by
  have hmax := H 1 (.inr rfl) (fun i ↦ if 0 ≤ c i then 0 else 1) (by grind)
  have hmin := H 0 (.inl rfl) (fun i ↦ if 0 ≤ c i then 1 else 0) (by grind)
  have hdiff : ∑ i, c i * (t i + if 0 ≤ c i then 1 else 0) -
      ∑ i, c i * (t i + if 0 ≤ c i then 0 else 1) = ∑ i, |c i| := by
    rw [← sum_sub_distrib]
    congr with i
    grind
  grind

/-- A nonzero integer combination with coefficients of total size at most one is plus or minus one
of the vectors. -/
private lemma exists_eq_or_eq_neg_of_sum_abs_le_one {B : Fin m → Fin m → ℤ} {c p : Fin m → ℤ}
    (hc : ∑ i, c i • B i = p) (hp0 : p ≠ 0) (hsum : ∑ i, |c i| ≤ 1) :
    ∃ i, c i ≠ 0 ∧ (p = B i ∨ p = -B i) := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hp0 (by simp [← hc, h])
  have hrest (k) (hk : k ≠ i) : c k = 0 := by
    have := sum_le_sum_of_subset_of_nonneg (subset_univ {i, k}) fun j _ _ ↦ abs_nonneg (c j)
    rw [sum_pair hk.symm] at this
    exact abs_nonpos_iff.1 (by linarith [Int.one_le_abs hi])
  have hpi : p = c i • B i := by
    rw [← hc, Fintype.sum_eq_single i]
    intro k hk
    rw [hrest k hk, zero_smul]
  have hci : c i = 1 ∨ c i = -1 := by
    have := single_le_sum (fun j _ ↦ abs_nonneg (c j)) (mem_univ i)
    grind
  refine ⟨i, hi, ?_⟩
  obtain h | h := hci <;> simp [hpi, h]

/-- Two consecutive heights over each of the vectors of an independent set `I` and over `p` force
`p` to be `±` an element of `I`. -/
private lemma mem_or_neg_mem_of_two_lifts {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {I : Set (Fin m → ℤ)} {p : Fin m → ℤ} (hp0 : p ≠ 0) (τ : (Fin m → ℤ) → ℤ)
    (hτ : ∀ x, x ∈ I ∨ x = p → ∀ ε : ℤ, ε = 0 ∨ ε = 1 → Fin.snoc x (τ x + ε) ∈ S)
    (hI : LinearIndepOn ℚ id (toRat '' I)) (hpI : toRat p ∈ Submodule.span ℚ (toRat '' I)) :
    p ∈ I ∨ -p ∈ I := by
  have hmemS (x) (hx : x ∈ I ∨ x = p) : x ∈ Fin.init '' S :=
    ⟨_, hτ x hx 0 (.inl rfl), Fin.init_snoc _ _⟩
  obtain ⟨B, hB, hdet, c, hc, hc0⟩ :=
    exists_basis_sum_eq h.image_init (fun x hx ↦ hmemS x (.inl hx)) hI hpI
  have hsum : ∑ i, |c i| ≤ 1 :=
    sum_abs_le_one_of_forall_abs_le_one (a := τ p) (t := fun i ↦ τ (B i)) fun _ hε _ hδ ↦
      abs_height_sub_sum_le_one h τ hτ hB hdet hc hc0 hε hδ
  obtain ⟨i, hi, hp⟩ := exists_eq_or_eq_neg_of_sum_abs_le_one hc hp0 hsum
  have hBi : B i ∈ I := by_contra fun hn ↦ hi (hc0 i hn)
  obtain rfl | rfl := hp
  · exact .inl hBi
  · right
    rwa [neg_neg]

/-- A symmetric set of vectors with two consecutive heights in a unimodular family has at most
`2 * m` elements. -/
private lemma card_le_two_mul_of_two_lifts {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {D : Finset (Fin m → ℤ)} (hD0 : 0 ∉ D) (τ : (Fin m → ℤ) → ℤ)
    (hτ : ∀ x ∈ D, ∀ ε : ℤ, ε = 0 ∨ ε = 1 → Fin.snoc x (τ x + ε) ∈ S) : #D ≤ 2 * m := by
  classical
  obtain ⟨b, hbD, hspan, hind⟩ := exists_linearIndependent ℚ (toRat '' (D : Set (Fin m → ℤ)))
  set I := {x ∈ D | toRat x ∈ b} with hIdef
  have himage : toRat '' (I : Set (Fin m → ℤ)) = b := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨-, hx⟩ := mem_filter.1 hx
      exact hx
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hbD hy
      exact ⟨x, mem_filter.2 ⟨hx, hy⟩, rfl⟩
  have hI : LinearIndepOn ℚ id (toRat '' (I : Set (Fin m → ℤ))) := himage ▸ hind
  have hIm : #I ≤ m := by
    have hI' : LinearIndependent ℚ fun x : I ↦ toRat (x : Fin m → ℤ) :=
      (linearIndepOn_iff_image toRat_injective.injOn).2 hI
    simpa using hI'.fintype_card_le_finrank
  have hcover : D ⊆ I ∪ I.image Neg.neg := by
    intro p hp
    have hpI : toRat p ∈ Submodule.span ℚ (toRat '' (I : Set (Fin m → ℤ))) := by
      rw [himage, hspan]
      exact Submodule.subset_span (Set.mem_image_of_mem _ hp)
    have hlifts (x) (hx : x ∈ (I : Set (Fin m → ℤ)) ∨ x = p) :=
      hτ x (hx.elim (fun hx ↦ filter_subset _ _ hx) (· ▸ hp))
    rw [mem_union, mem_image]
    obtain hmem | hmem := mem_or_neg_mem_of_two_lifts h (fun h0 ↦ hD0 (h0 ▸ hp)) τ hlifts hI hpI
    · exact .inl hmem
    · exact .inr ⟨-p, hmem, neg_neg p⟩
  grw [card_le_card hcover, card_union_le, card_image_le, hIm, two_mul]

/-- Vectors with the same first coordinates are determined by their height. -/
private lemma injOn_last_filter (S : Finset (Fin (m + 1) → ℤ)) (p : Fin m → ℤ) :
    Set.InjOn (fun x : Fin (m + 1) → ℤ ↦ x (Fin.last m))
      ↑({x ∈ S | Fin.init x = p} : Finset (Fin (m + 1) → ℤ)) := by
  intro x hx y hy hxy
  obtain ⟨-, hx⟩ := mem_filter.1 hx
  obtain ⟨-, hy⟩ := mem_filter.1 hy
  dsimp only at hxy
  rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hx, hy, hxy]

/-- At most two vectors of a unimodular family lie over zero. -/
private lemma card_filter_init_zero_le_two {S : Finset (Fin (m + 1) → ℤ)} (h0 : 0 ∉ S)
    (h : IsUnimodularFamily (S : Set (Fin (m + 1) → ℤ))) : #{x ∈ S | Fin.init x = 0} ≤ 2 := by
  have hsub : {x ∈ S | Fin.init x = 0}.image (fun x ↦ x (Fin.last m)) ⊆ {-1, 1} := by
    rw [image_subset_iff]
    intro x hx
    obtain ⟨hxS, hx0⟩ := mem_filter.1 hx
    have hne : x (Fin.last m) ≠ 0 := by
      intro hlast
      have : x = 0 := by
        rw [← Fin.snoc_init_self x, hx0, hlast]
        ext k
        induction k using Fin.lastCases <;> simp
      exact h0 (this ▸ hxS)
    have := abs_le.1 (abs_apply_le_one h (mem_coe.2 hxS) (Fin.last m))
    grind
  rw [← card_image_of_injOn (injOn_last_filter S 0)]
  grw [card_le_card hsub, card_le_two]

/-- Two vectors of a unimodular family over the same nonzero vector have consecutive heights. -/
private lemma sub_le_one_of_init_eq {S : Set (Fin (m + 1) → ℤ)} (h : IsUnimodularFamily S)
    {x y : Fin (m + 1) → ℤ} (hx : x ∈ S) (hy : y ∈ S) (hxy : Fin.init x = Fin.init y)
    (h0 : Fin.init y ≠ 0) : x (Fin.last m) - y (Fin.last m) ≤ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  set e : Fin m → Fin (m + 1) → ℤ := fun i ↦ Pi.single i.castSucc 1 with he
  set w := Function.update e j y with hw
  have hrows (i) : w i ∈ S ∨ ∃ k, w i = Pi.single k 1 := by
    obtain rfl | hij := eq_or_ne i j
    · left
      simpa [hw]
    · exact .inr ⟨i.castSucc, Function.update_of_ne hij _ _⟩
  have hinit : (fun i ↦ Fin.init (w i)) =
      Function.update (fun i ↦ Pi.single i 1) j (Fin.init y) := by
    ext i k
    obtain rfl | hij := eq_or_ne i j
    · simp [hw]
    · simp [hw, he, hij, Fin.init, Pi.single_apply]
  have hyj : |Fin.init y j| = 1 :=
    le_antisymm (abs_apply_le_one h hy j.castSucc) (Int.one_le_abs hj)
  have hsum : ∑ i, (Pi.single j 1 : Fin m → ℤ) i • Fin.init (w i) = Fin.init x := by
    rw [Fintype.sum_eq_single j]
    · simp [hw, hxy]
    · intro i hi
      rw [Pi.single_eq_of_ne hi, zero_smul]
  have := abs_sub_sum_le_one h hrows hx hsum (by rw [hinit, det_of_update_single, hyj])
  rw [Fintype.sum_eq_single j] at this
  · rw [Pi.single_eq_same, one_mul, hw, Function.update_self] at this
    exact (le_abs_self _).trans this
  · intro i hi
    rw [Pi.single_eq_of_ne hi, zero_mul]

/-- The heights over a nonzero vector are among two consecutive integers. -/
private lemma exists_forall_height_eq {S : Finset (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily (S : Set (Fin (m + 1) → ℤ))) {p : Fin m → ℤ} (hp : p ≠ 0) :
    ∃ τ : ℤ, ∀ x ∈ {x ∈ S | Fin.init x = p}, x (Fin.last m) = τ ∨ x (Fin.last m) = τ + 1 := by
  obtain he | hne := {x ∈ S | Fin.init x = p}.eq_empty_or_nonempty
  · exact ⟨0, by simp [he]⟩
  obtain ⟨y, hy, hmin⟩ := exists_min_image _ (fun x ↦ x (Fin.last m)) hne
  refine ⟨y (Fin.last m), ?_⟩
  intro x hx
  have hle := hmin x hx
  obtain ⟨hyS, hyp⟩ := mem_filter.1 hy
  obtain ⟨hxS, hxp⟩ := mem_filter.1 hx
  have := sub_le_one_of_init_eq h (mem_coe.2 hxS) (mem_coe.2 hyS) (hxp.trans hyp.symm) (hyp ▸ hp)
  grind

private lemma card_filter_init_le_two {S : Finset (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily (S : Set (Fin (m + 1) → ℤ))) {p : Fin m → ℤ} (hp : p ≠ 0) :
    #{x ∈ S | Fin.init x = p} ≤ 2 := by
  obtain ⟨τ, hτ⟩ := exists_forall_height_eq h hp
  have hsub : {x ∈ S | Fin.init x = p}.image (fun x ↦ x (Fin.last m)) ⊆ {τ, τ + 1} := by
    rw [image_subset_iff]
    simpa using hτ
  rw [← card_image_of_injOn (injOn_last_filter S p)]
  grw [card_le_card hsub, card_le_two]

/-- At most `2 * m` nonzero vectors have two vectors of the family over them. -/
private lemma card_filter_two_le_le {S : Finset (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily (S : Set (Fin (m + 1) → ℤ))) {P : Finset (Fin m → ℤ)} (hP0 : 0 ∉ P) :
    #{p ∈ P | 2 ≤ #{x ∈ S | Fin.init x = p}} ≤ 2 * m := by
  classical
  choose! τ hτ using fun p (hp : p ≠ (0 : Fin m → ℤ)) ↦ exists_forall_height_eq h hp
  refine card_le_two_mul_of_two_lifts h (fun hmem ↦ hP0 (filter_subset _ _ hmem)) τ ?_
  intro p hp ε hε
  obtain ⟨hpP, hp2⟩ := mem_filter.1 hp
  have himage : {x ∈ S | Fin.init x = p}.image (fun x ↦ x (Fin.last m)) = {τ p, τ p + 1} := by
    refine eq_of_subset_of_card_le ?_ ?_
    · rw [image_subset_iff]
      simpa using hτ p (ne_of_mem_of_not_mem hpP hP0)
    · rw [card_image_of_injOn (injOn_last_filter S p)]
      exact card_le_two.trans hp2
  have : τ p + ε ∈ {x ∈ S | Fin.init x = p}.image (fun x ↦ x (Fin.last m)) := by
    rw [himage]
    grind
  obtain ⟨x, hx, hxε⟩ := mem_image.1 this
  obtain ⟨hxS, hxp⟩ := mem_filter.1 hx
  rw [← hxε, ← hxp, Fin.snoc_init_self]
  exact hxS

/-- The fibers over nonzero vectors have one element each, apart from those with two. -/
private lemma sum_card_filter_init_le {S : Finset (Fin (m + 1) → ℤ)}
    (h : IsUnimodularFamily (S : Set (Fin (m + 1) → ℤ))) {P : Finset (Fin m → ℤ)} (hP0 : 0 ∉ P) :
    ∑ p ∈ P, #{x ∈ S | Fin.init x = p} ≤ #P + #{p ∈ P | 2 ≤ #{x ∈ S | Fin.init x = p}} := by
  have hfib (p) (hp : p ∈ P) : #{x ∈ S | Fin.init x = p} ≤
      1 + if 2 ≤ #{x ∈ S | Fin.init x = p} then 1 else 0 := by
    have := card_filter_init_le_two h (ne_of_mem_of_not_mem hp hP0)
    grind
  grw [sum_le_sum hfib, sum_add_distrib, sum_boole, sum_const, smul_eq_mul, mul_one, Nat.cast_id]

private lemma card_le_of_symmetric {S : Finset (Fin n → ℤ)} (h0 : 0 ∉ S)
    (h : IsUnimodularFamily (S : Set (Fin n → ℤ))) (hneg : ∀ x ∈ S, -x ∈ S) :
    #S ≤ n * (n + 1) := by
  classical
  induction n with
  | zero =>
    have : S = ∅ := eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x 0 ▸ hx)
    simp [this]
  | succ m ih =>
    set P := (S.image Fin.init).erase 0 with hP
    have hP0 : 0 ∉ P := notMem_erase 0 _
    have hPcard : #P ≤ m * (m + 1) := by
      refine ih hP0 (h.image_init.mono ?_) ?_
      · rw [hP, ← coe_image]
        exact coe_subset.2 (erase_subset _ _)
      · intro x hx
        obtain ⟨hx0, hx⟩ := mem_erase.1 hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_erase.2 ⟨neg_ne_zero.2 hx0, mem_image.2 ⟨-y, hneg y hy, rfl⟩⟩
    have hsplit : #S ≤ #{x ∈ S | Fin.init x = 0} + ∑ p ∈ P, #{x ∈ S | Fin.init x = p} := by
      rw [card_eq_sum_card_image Fin.init S,
        ← sum_insert (f := fun p ↦ #{x ∈ S | Fin.init x = p}) hP0]
      exact sum_le_sum_of_subset (subset_insert_iff.2 subset_rfl)
    nlinarith [card_filter_init_zero_le_two h0 h, sum_card_filter_init_le h hP0,
      card_filter_two_le_le h hP0]

/-- **Heller's bound**. -/
lemma card_le_of_isUnimodularFamily {S : Finset (Fin n → ℤ)} (h0 : 0 ∉ S)
    (h : IsUnimodularFamily (S : Set (Fin n → ℤ))) : #S ≤ n * (n + 1) := by
  classical
  grw [card_le_card (subset_union_left (s₁ := S) (s₂ := S.image Neg.neg))]
  refine card_le_of_symmetric (by simpa) (h.union_neg.mono ?_) ?_
  · intro x hx
    rw [mem_coe, mem_union, mem_image] at hx
    obtain hx | ⟨y, hy, rfl⟩ := hx
    · exact .inl hx
    · right
      simpa
  · intro x hx
    rw [mem_union, mem_image] at hx ⊢
    obtain hx | ⟨y, hy, rfl⟩ := hx
    · exact .inr ⟨x, hx, rfl⟩
    · left
      rwa [neg_neg]

end CountingDoubling
