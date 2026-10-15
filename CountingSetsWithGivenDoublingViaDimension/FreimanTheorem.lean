/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.Integers
public import CountingSetsWithGivenDoublingViaDimension.Rank

/-!
# A full rank version of Freiman's theorem

Theorem 3.2 of the paper: a finite set `A` of integers with small doubling is the image, under a
Freiman isomorphism that is the restriction of an affine map, of a full rank subset `B` of a
small box in `ℤ^d`.

Chang's theorem puts `A` in a `2`-proper progression, whose coordinate map is a Freiman
isomorphism onto a subset of a box. Projecting onto a suitable set of coordinates makes the image
full rank. This replaces the change of basis of the paper, taken from Green and Hunter.

## Main statements

* `exists_full_rank_freiman_iso`: Theorem 3.2.
-/

public section

open Finset Module ChangFreimanRuzsa
open scoped Pointwise

namespace CountingDoubling

section LinearAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

private lemma finrank_map_of_injOn {f : E →ₗ[ℝ] F} {V : Submodule ℝ E} (hf : Set.InjOn f V) :
    finrank ℝ (V.map f) = finrank ℝ V := by
  have h : V.map f = LinearMap.range (f ∘ₗ V.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [h, LinearMap.finrank_range_of_inj]
  exact fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ Subtype.ext (hf hx hy hxy)

private lemma exists_linearMap_leftInvOn {f : E →ₗ[ℝ] F} {V : Submodule ℝ E}
    (hf : Set.InjOn f V) : ∃ g : F →ₗ[ℝ] E, ∀ v ∈ V, g (f v) = v := by
  obtain ⟨g, hg⟩ := (f ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ Subtype.ext (hf hx hy hxy))
  exact ⟨V.subtype ∘ₗ g, fun v hv ↦ congrArg Subtype.val (LinearMap.congr_fun hg ⟨v, hv⟩)⟩

private lemma exists_affineMap_leftInvOn {f : E →ₗ[ℝ] F} {s : Set E}
    (hf : Set.InjOn f (vectorSpan ℝ s)) : ∃ g : F →ᵃ[ℝ] E, ∀ x ∈ s, g (f x) = x := by
  obtain ⟨g, hg⟩ := exists_linearMap_leftInvOn hf
  obtain rfl | ⟨p, hp⟩ := s.eq_empty_or_nonempty
  · exact ⟨g.toAffineMap, by simp⟩
  refine ⟨g.toAffineMap + AffineMap.const ℝ F (p - g (f p)), ?_⟩
  intro x hx
  have h := hg _ (vsub_mem_vectorSpan ℝ hx hp)
  rw [vsub_eq_sub, map_sub, map_sub] at h
  simp [(by abel : g (f x) + (p - g (f p)) = g (f x) - g (f p) + p), h]

end LinearAlgebra

section CoordinateSelection

private lemma exists_single_notMem {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} (hV : V ≠ ⊤) :
    ∃ j, (Pi.single j 1 : Fin n → ℝ) ∉ V := by
  by_contra! h
  refine hV (eq_top_iff.mpr ?_)
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  simpa using h j

private lemma injOn_funLeft_succAbove {n : ℕ} {V : Submodule ℝ (Fin (n + 1) → ℝ)}
    {j : Fin (n + 1)} (hj : (Pi.single j 1 : Fin (n + 1) → ℝ) ∉ V) :
    Set.InjOn (LinearMap.funLeft ℝ ℝ j.succAbove) V := by
  rw [← LinearMap.disjoint_ker_iff_injOn, LinearMap.disjoint_ker]
  intro x hx hx0
  have hxj : x = x j • Pi.single j 1 := by
    ext i
    obtain rfl | hi := eq_or_ne i j
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simpa [LinearMap.funLeft_apply] using congrFun hx0 k
  by_cases h : x j = 0
  · rw [hxj, h, zero_smul]
  · exact absurd ((V.smul_mem_iff h).mp (hxj ▸ hx)) hj

private lemma exists_funLeft_injOn_of_eq_top {n ρ : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    (hV : V = ⊤) (hρ : finrank ℝ V = ρ) :
    ∃ e : Fin ρ → Fin n, Set.InjOn (LinearMap.funLeft ℝ ℝ e) V := by
  subst hV
  rw [finrank_top, finrank_fin_fun] at hρ
  subst hρ
  exact ⟨id, fun x _ y _ hxy ↦ hxy⟩

private lemma exists_funLeft_injOn {n ρ : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    (hρ : finrank ℝ V = ρ) : ∃ e : Fin ρ → Fin n, Set.InjOn (LinearMap.funLeft ℝ ℝ e) V := by
  induction n generalizing ρ with
  | zero => exact exists_funLeft_injOn_of_eq_top (Subsingleton.elim _ _) hρ
  | succ n ih =>
    by_cases hV : V = ⊤
    · exact exists_funLeft_injOn_of_eq_top hV hρ
    obtain ⟨j, hj⟩ := exists_single_notMem hV
    have hinj := injOn_funLeft_succAbove hj
    obtain ⟨e, he⟩ := ih (V := V.map (LinearMap.funLeft ℝ ℝ j.succAbove))
      ((finrank_map_of_injOn hinj).trans hρ)
    refine ⟨j.succAbove ∘ e, ?_⟩
    intro x hx y hy hxy
    exact hinj hx hy (he (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy) hxy)

end CoordinateSelection

section Projection

variable {n m : ℕ} {X : Finset (Fin n → ℤ)} {e : Fin m → Fin n}

private lemma rank_image_comp
    (he : Set.InjOn (LinearMap.funLeft ℝ ℝ e) (vectorSpan ℝ (toReal (Fin n) '' (X : Set _)))) :
    rank (X.image (· ∘ e)) = rank X := by
  have h : toReal (Fin m) '' ↑(X.image (· ∘ e)) =
      LinearMap.funLeft ℝ ℝ e '' (toReal (Fin n) '' (X : Set _)) := by
    rw [coe_image, Set.image_image, Set.image_image]
    rfl
  have h' := (LinearMap.funLeft ℝ ℝ e).toAffineMap.map_vectorSpan
    (s := toReal (Fin n) '' (X : Set _))
  rw [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear] at h'
  rw [rank, affineRank, h, ← h']
  exact finrank_map_of_injOn he

private lemma add_eq_add_of_comp_eq
    (he : Set.InjOn (LinearMap.funLeft ℝ ℝ e) (vectorSpan ℝ (toReal (Fin n) '' (X : Set _))))
    {a b c d : Fin n → ℤ} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : (a + b) ∘ e = (c + d) ∘ e) : a + b = c + d := by
  have hmem := add_mem
    (vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem (toReal (Fin n)) (mem_coe.mpr ha))
      (Set.mem_image_of_mem (toReal (Fin n)) (mem_coe.mpr hc)))
    (vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem (toReal (Fin n)) (mem_coe.mpr hb))
      (Set.mem_image_of_mem (toReal (Fin n)) (mem_coe.mpr hd)))
  have h' : LinearMap.funLeft ℝ ℝ e (toReal (Fin n) (a + b)) =
      LinearMap.funLeft ℝ ℝ e (toReal (Fin n) (c + d)) := congrArg (toReal (Fin m)) h
  have hz := he hmem (zero_mem _) <| by
    rw [map_zero, ← sub_eq_zero.mpr h', map_add (toReal (Fin n)), map_add (toReal (Fin n)),
      ← map_sub]
    congr 1
    simp only [vsub_eq_sub]
    abel
  apply toReal_injective
  rw [← sub_eq_zero, map_add, map_add, ← hz, vsub_eq_sub, vsub_eq_sub]
  abel

private lemma isAddFreimanIso_comp
    (he : Set.InjOn (LinearMap.funLeft ℝ ℝ e) (vectorSpan ℝ (toReal (Fin n) '' (X : Set _)))) :
    IsAddFreimanIso 2 (X : Set (Fin n → ℤ)) (X.image (· ∘ e) : Set (Fin m → ℤ)) (· ∘ e) := by
  have hinj : Set.InjOn (fun w : Fin n → ℤ ↦ w ∘ e) X := fun a ha b hb hab ↦
    add_right_cancel (add_eq_add_of_comp_eq he ha hb hb hb (congrArg (· + b ∘ e) hab))
  refine isAddFreimanIso_two.mpr ⟨?_, fun a ha b hb c hc d hd ↦
    ⟨add_eq_add_of_comp_eq he ha hb hc hd, fun h ↦ congrArg (· ∘ e) h⟩⟩
  rw [coe_image]
  exact hinj.bijOn_image

private lemma exists_projection (X : Finset (Fin n → ℤ)) (Ψ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (e : Fin (rank X) → Fin n) (φ : (Fin (rank X) → ℝ) →ᵃ[ℝ] ℝ),
      rank (X.image (· ∘ e)) = rank X ∧
      IsAddFreimanIso 2 (X : Set (Fin n → ℤ)) (X.image (· ∘ e) : Set (Fin (rank X) → ℤ))
        (· ∘ e) ∧
      ∀ w ∈ X, φ (toReal _ (w ∘ e)) = Ψ (toReal _ w) := by
  obtain ⟨e, he⟩ := exists_funLeft_injOn (ρ := rank X)
    (V := vectorSpan ℝ (toReal (Fin n) '' (X : Set _))) (by rw [rank, affineRank])
  obtain ⟨g, hg⟩ := exists_affineMap_leftInvOn he
  refine ⟨e, Ψ.comp g, rank_image_comp he, isAddFreimanIso_comp he, ?_⟩
  intro w hw
  exact congrArg Ψ (hg _ (Set.mem_image_of_mem (toReal (Fin n)) (mem_coe.mpr hw)))

end Projection

section Progression

variable (P : GAP ℤ)

private lemma coordinateMap_nonneg_and_le (hP : P.Proper) (x : ℤ) (i : Fin P.dim) :
    0 ≤ P.coordinateMap x i ∧ P.coordinateMap x i ≤ #P.carrier := by
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [P.card_eq_prod_length hP]
  exact Int.ofNat_le.mpr <| (P.coefficientsFin x i).isLt.le.trans <|
    Nat.le_of_dvd (prod_pos fun j _ ↦ P.length_pos j) (dvd_prod_of_mem _ (mem_univ i))

private lemma exists_affineMap_coordinateMap :
    ∃ Ψ : (Fin P.dim → ℝ) →ᵃ[ℝ] ℝ, ∀ x ∈ P.carrier, Ψ (toReal _ (P.coordinateMap x)) = x := by
  refine ⟨(Fintype.linearCombination ℝ fun i ↦ (P.step i : ℝ)).toAffineMap +
    AffineMap.const ℝ _ (P.origin : ℝ), ?_⟩
  intro x hx
  have h := congrArg (Int.cast : ℤ → ℝ) (stepHom_coordinateMap P hx)
  simp only [stepHom, stepsHom_apply, smul_eq_mul] at h
  push_cast at h
  simp [Fintype.linearCombination_apply, h]

private lemma exists_full_rank_of_subset_gap {A : Finset ℤ} (hP : P.TwoProper)
    (hAP : A ⊆ P.carrier) :
    ∃ (d : ℕ) (B : Finset (Fin d → ℤ)) (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (g : ℤ → Fin d → ℤ),
      rank B = d ∧ IsAddFreimanIso 2 (A : Set ℤ) (B : Set (Fin d → ℤ)) g ∧
      (∀ x ∈ A, φ (toReal _ (g x)) = x) ∧ ∀ x i, 0 ≤ g x i ∧ g x i ≤ #P.carrier := by
  obtain ⟨Ψ, hΨ⟩ := exists_affineMap_coordinateMap P
  obtain ⟨e, φ, hrank, hiso, hφ⟩ := exists_projection (A.image P.coordinateMap) Ψ
  have hbij : Set.BijOn P.coordinateMap A (A.image P.coordinateMap : Finset _) :=
    coe_image (f := P.coordinateMap) ▸
      ((P.coordinateMap_injective_on (P.twoProper_proper hP)).mono
        (coe_subset.mpr hAP)).bijOn_image
  refine ⟨_, _, φ, (· ∘ e) ∘ P.coordinateMap, hrank,
    hiso.comp ((P.coordinateMap_isAddFreimanIso hP).subset (coe_subset.mpr hAP) hbij),
    ?_, fun x i ↦ coordinateMap_nonneg_and_le P (P.twoProper_proper hP) x (e i)⟩
  intro x hx
  exact (hφ _ (mem_image_of_mem _ hx)).trans (hΨ x (hAP hx))

end Progression

/-- **Theorem 3.2**. If `|A + A| ≤ κ * |A|` with `κ ≥ 2`, then `A` is the image of a full rank
`B ⊆ ℤ^d` with coordinates in `[0, exp (changIntExponent κ) * |A|]` under a Freiman
isomorphism `f` that is the restriction of an affine map `φ`. -/
theorem exists_full_rank_freiman_iso {A : Finset ℤ} (hA : A.Nonempty) {κ : ℝ} (hκ : 2 ≤ κ)
    (hAA : (#(A + A) : ℝ) ≤ κ * #A) :
    ∃ (d : ℕ) (B : Finset (Fin d → ℤ)) (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (f : (Fin d → ℤ) → ℤ),
      rank B = d ∧ IsAddFreimanIso 2 (B : Set (Fin d → ℤ)) (A : Set ℤ) f ∧
      (∀ x ∈ B, φ (toReal (Fin d) x) = f x) ∧
      ∀ x ∈ B, ∀ i, 0 ≤ x i ∧ (x i : ℝ) ≤ Real.exp (changIntExponent κ) * #A := by
  obtain ⟨P, hP, hAP, -, hcard⟩ := exists_twoProperGAP_of_small_sumset A hA hκ hAA
  obtain ⟨d, B, φ, g, hrank, hg, hφ, hbound⟩ := exists_full_rank_of_subset_gap P hP hAP
  let f : (Fin d → ℤ) → ℤ := fun b ↦ ⌊φ (toReal _ b)⌋
  have hfg : ∀ x ∈ A, f (g x) = x := fun x hx ↦ by simp [f, hφ x hx]
  have hB : ∀ b ∈ B, ∃ x ∈ A, g x = b := fun b hb ↦ hg.bijOn.surjOn hb
  refine ⟨d, B, φ, f, hrank, hg.symm ?_ ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := hB b hb
    rw [hfg x hx]
    exact hx
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := hB b hb
    exact congrArg g (hfg x hx)
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := hB b hb
    rw [hfg x hx, hφ x hx]
  · intro b hb i
    obtain ⟨x, -, rfl⟩ := hB b hb
    obtain ⟨h0, hle⟩ := hbound x i
    exact ⟨h0, (Int.cast_le.mpr hle).trans (by exact_mod_cast hcard)⟩

end CountingDoubling
