/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Additive.FreimanHom
import ChangFreimanRuzsa.Explicit
import ChangFreimanRuzsa.GAP.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A full rank version of Freiman's theorem

A finite set `A` of integers with small doubling is the image, under a Freiman isomorphism that is
the restriction of an affine map, of a subset `B` of a small box in `Fin d → ℤ` with `rank B = d`.

Chang's theorem puts `A` in a `2`-proper progression, and the map sending a point of the progression
to its coefficients is a Freiman isomorphism onto a subset of a box. Projecting onto a suitable set
of coordinates makes the image full rank. This replaces the change of basis of the paper, taken from
Green and Hunter.

## Main definitions

* `changExponent κ`: the exponent in the size bound of Chang's theorem for `2`-proper progressions.

## Main statements

* `changExponent_le`: `changExponent κ ≤ 10 ^ 59 * κ ^ 20` for `κ ≥ 2`.
* `exists_rank_eq_isAddFreimanIso`: Theorem 3.2 of the paper.
-/

public section

open Finset Module ChangFreimanRuzsa
open scoped Pointwise

namespace CountingDoubling

/-- The exponent in Chang's theorem for `2`-proper progressions: a finite set `X` of integers with
`#(X + X) ≤ κ * #X`, where `κ ≥ 2`, lies in a `2`-proper progression with at most
`Real.exp (changExponent κ) * #X` points. -/
noncomputable def changExponent (κ : ℝ) : ℝ :=
  2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log 2

lemma sq_le_changExponent {κ : ℝ} (hκ : 2 ≤ κ) : κ ^ 2 ≤ changExponent κ := by
  have h : 1 ≤ (1 + Real.log κ) ^ 3 :=
    one_le_pow₀ (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ κ)])
  rw [changExponent]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg κ),
    mul_nonneg (by linarith : (0 : ℝ) ≤ κ) (Real.log_nonneg one_le_two)]

lemma changExponent_le {κ : ℝ} (hκ : 2 ≤ κ) : changExponent κ ≤ 10 ^ 59 * κ ^ 20 := by
  have hL : 1 + Real.log κ ≤ κ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < κ)]
  calc changExponent κ
    _ ≤ 2 * 10 ^ 11 * κ ^ 2 * κ ^ 3 + 2 * κ * 1 := by
      rw [changExponent]
      gcongr
      · linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ κ)]
      · exact (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    _ ≤ 10 ^ 59 * κ ^ 20 := by
      nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ κ) (by norm_num : 5 ≤ 20),
        le_self_pow₀ (by linarith : (1 : ℝ) ≤ κ) (by norm_num : 20 ≠ 0),
        pow_nonneg (by linarith : (0 : ℝ) ≤ κ) 20]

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
  have hz : toReal (Fin n) a -ᵥ toReal (Fin n) c +
      (toReal (Fin n) b -ᵥ toReal (Fin n) d) = 0 := by
    apply he hmem (zero_mem _)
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
  rw [coe_image, isAddFreimanIso_two]
  refine ⟨hinj.bijOn_image, ?_⟩
  intro a ha b hb c hc d hd
  exact ⟨add_eq_add_of_comp_eq he ha hb hc hd, congrArg (· ∘ e)⟩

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

variable {d : ℕ}

/-- The coefficients `0 ≤ w ≤ P.bound` of a point `x` of `P`, so that
`x = P.origin + P.stepsHom w`. -/
private noncomputable def coefficients (P : GAP (Fin d) ℤ) : ℤ → Fin d → ℤ :=
  Function.invFunOn (fun w ↦ P.origin + P.stepsHom w) (Set.Icc 0 fun i ↦ (P.bound i : ℤ))

private lemma coefficients_mem_Icc_and_eq {P : GAP (Fin d) ℤ} {x : ℤ} (hx : x ∈ P.pointFinset) :
    coefficients P x ∈ Set.Icc 0 (fun i ↦ (P.bound i : ℤ)) ∧
      P.origin + P.stepsHom (coefficients P x) = x := by
  apply Function.invFunOn_pos
  obtain ⟨w, hw, rfl⟩ := GAP.mem_iff_exists_point.1 (GAP.mem_pointFinset.1 hx)
  exact ⟨fun i ↦ w i, ⟨fun i ↦ by simp, fun i ↦ by simpa using hw i⟩,
    (P.point_eq_stepsHom w).symm⟩

private lemma coefficients_nonneg_and_le {P : GAP (Fin d) ℤ} {x : ℤ} (hx : x ∈ P.pointFinset)
    (i : Fin d) :
    0 ≤ coefficients P x i ∧ coefficients P x i ≤ P.bound i := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := coefficients_mem_Icc_and_eq hx
  exact ⟨h₀ i, h₁ i⟩

private lemma bound_le_card {P : GAP (Fin d) ℤ} (hP : P.IsProper (2 : ℕ)) (i : Fin d) :
    P.bound i ≤ #P.pointFinset := by
  rw [GAP.isProper_one_iff_card_eq_size.1 (hP.mono zero_le_one (by norm_num)), GAP.size]
  exact (Nat.le_succ _).trans (single_le_prod (fun j _ ↦ Nat.le_add_left 1 _) (mem_univ i))

private lemma coefficients_injOn {P : GAP (Fin d) ℤ} {A : Finset ℤ} (hAP : A ⊆ P.pointFinset) :
    Set.InjOn (coefficients P) A := by
  intro a ha b hb h
  obtain ⟨-, ha'⟩ := coefficients_mem_Icc_and_eq (hAP ha)
  obtain ⟨-, hb'⟩ := coefficients_mem_Icc_and_eq (hAP hb)
  rw [← ha', ← hb', h]

/-- On a `2`-proper progression, equal sums of two points have equal sums of coefficients. -/
private lemma add_eq_add_of_isProper {P : GAP (Fin d) ℤ} (hP : P.IsProper (2 : ℕ)) {a b c e : ℤ}
    (ha : a ∈ P.pointFinset) (hb : b ∈ P.pointFinset) (hc : c ∈ P.pointFinset)
    (he : e ∈ P.pointFinset) (h : a + b = c + e) :
    coefficients P a + coefficients P b = coefficients P c + coefficients P e := by
  obtain ⟨-, ha'⟩ := coefficients_mem_Icc_and_eq ha
  obtain ⟨-, hb'⟩ := coefficients_mem_Icc_and_eq hb
  obtain ⟨-, hc'⟩ := coefficients_mem_Icc_and_eq hc
  obtain ⟨-, he'⟩ := coefficients_mem_Icc_and_eq he
  rw [← sub_eq_zero]
  apply (GAP.isProper_natCast_iff_relations 2 P).1 hP
  · rw [GAP.relations, AddMonoidHom.mem_ker, map_sub, map_add, map_add, sub_eq_zero]
    linear_combination ha' + hb' - hc' - he' + h
  · intro i
    obtain ⟨_, _⟩ := coefficients_nonneg_and_le ha i
    obtain ⟨_, _⟩ := coefficients_nonneg_and_le hb i
    obtain ⟨_, _⟩ := coefficients_nonneg_and_le hc i
    obtain ⟨_, _⟩ := coefficients_nonneg_and_le he i
    rw [abs_le, Pi.sub_apply, Pi.add_apply, Pi.add_apply]
    push_cast
    constructor <;> linarith

private lemma coefficients_isAddFreimanIso {P : GAP (Fin d) ℤ} (hP : P.IsProper (2 : ℕ))
    {A : Finset ℤ} (hAP : A ⊆ P.pointFinset) :
    IsAddFreimanIso 2 (A : Set ℤ) (A.image (coefficients P) : Set (Fin d → ℤ))
      (coefficients P) := by
  rw [coe_image, isAddFreimanIso_two]
  refine ⟨(coefficients_injOn hAP).bijOn_image, ?_⟩
  intro a ha b hb c hc e he
  refine ⟨?_, add_eq_add_of_isProper hP (hAP ha) (hAP hb) (hAP hc) (hAP he)⟩
  intro h
  obtain ⟨-, ha'⟩ := coefficients_mem_Icc_and_eq (hAP ha)
  obtain ⟨-, hb'⟩ := coefficients_mem_Icc_and_eq (hAP hb)
  obtain ⟨-, hc'⟩ := coefficients_mem_Icc_and_eq (hAP hc)
  obtain ⟨-, he'⟩ := coefficients_mem_Icc_and_eq (hAP he)
  have hh := congrArg P.stepsHom h
  rw [map_add, map_add] at hh
  linear_combination hh - ha' - hb' + hc' + he'

private lemma exists_affineMap_coefficients (P : GAP (Fin d) ℤ) :
    ∃ Ψ : (Fin d → ℝ) →ᵃ[ℝ] ℝ, ∀ x ∈ P.pointFinset, Ψ (toReal _ (coefficients P x)) = x := by
  refine ⟨(Fintype.linearCombination ℝ fun i ↦ (P.step i : ℝ)).toAffineMap +
    AffineMap.const ℝ _ (P.origin : ℝ), ?_⟩
  intro x hx
  obtain ⟨-, h⟩ := coefficients_mem_Icc_and_eq hx
  rw [GAP.stepsHom_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  simp [Fintype.linearCombination_apply, toReal_apply, ← h', add_comm]

private lemma exists_full_rank_of_subset_gap {P : GAP (Fin d) ℤ} {A : Finset ℤ}
    (hP : P.IsProper (2 : ℕ)) (hAP : A ⊆ P.pointFinset) :
    ∃ (m : ℕ) (B : Finset (Fin m → ℤ)) (φ : (Fin m → ℝ) →ᵃ[ℝ] ℝ) (g : ℤ → Fin m → ℤ),
      rank B = m ∧ IsAddFreimanIso 2 (A : Set ℤ) (B : Set (Fin m → ℤ)) g ∧
      (∀ x ∈ A, φ (toReal _ (g x)) = x) ∧ ∀ x ∈ A, ∀ i, 0 ≤ g x i ∧ g x i ≤ #P.pointFinset := by
  obtain ⟨Ψ, hΨ⟩ := exists_affineMap_coefficients P
  obtain ⟨e, φ, hrank, hiso, hφ⟩ := exists_projection (A.image (coefficients P)) Ψ
  refine ⟨_, _, φ, (· ∘ e) ∘ coefficients P, hrank,
    hiso.comp (coefficients_isAddFreimanIso hP hAP), ?_, ?_⟩
  · intro x hx
    exact (hφ _ (mem_image_of_mem _ hx)).trans (hΨ x (hAP hx))
  · intro x hx i
    obtain ⟨h₀, h₁⟩ := coefficients_nonneg_and_le (hAP hx) (e i)
    exact ⟨h₀, h₁.trans (mod_cast bound_le_card hP (e i))⟩

end Progression

/-- **Theorem 3.2**. If `#(A + A) ≤ κ * #A` with `2 ≤ κ`, then `A` is the image of some
`B : Finset (Fin d → ℤ)` of rank `d`, with coordinates between `0` and
`Real.exp (changExponent κ) * #A`, under a Freiman isomorphism `f` that is the restriction of an
affine map `φ`. -/
lemma exists_rank_eq_isAddFreimanIso {A : Finset ℤ} (hA : A.Nonempty) {κ : ℝ} (hκ : 2 ≤ κ)
    (hAA : #(A + A) ≤ κ * #A) :
    ∃ (d : ℕ) (B : Finset (Fin d → ℤ)) (φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (f : (Fin d → ℤ) → ℤ),
      rank B = d ∧ IsAddFreimanIso 2 (B : Set (Fin d → ℤ)) (A : Set ℤ) f ∧
      (∀ x ∈ B, φ (toReal (Fin d) x) = f x) ∧
      ∀ x ∈ B, ∀ i, 0 ≤ x i ∧ x i ≤ Real.exp (changExponent κ) * #A := by
  obtain ⟨n, P, hP, hAP, -, hcard⟩ := exists_tProperGAP_subset_dim_le_card_le A hA le_rfl hκ hAA
  obtain ⟨d, B, φ, g, hrank, hg, hφ, hbound⟩ := exists_full_rank_of_subset_gap hP hAP
  let f : (Fin d → ℤ) → ℤ := fun b ↦ ⌊φ (toReal _ b)⌋
  have hfg (x) (hx : x ∈ A) : f (g x) = x := by simp [f, hφ x hx]
  refine ⟨d, B, φ, f, hrank, hg.symm ?_ ?_, ?_, ?_⟩ <;> intro b hb <;>
    obtain ⟨x, hx, rfl⟩ := hg.bijOn.surjOn hb
  · rwa [hfg x hx]
  · exact congrArg g (hfg x hx)
  · rw [hfg x hx, hφ x hx]
  · intro i
    obtain ⟨h0, hle⟩ := hbound x hx i
    rw [changExponent]
    exact ⟨h0, (Int.cast_le.mpr hle).trans (by exact_mod_cast hcard)⟩

end CountingDoubling
