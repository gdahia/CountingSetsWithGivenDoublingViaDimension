/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Supporting hyperplanes of finite sets

The geometric step in the proof of Freiman's lemma (Appendix B of the paper). A point `v` of a
finite set `Z` that is strictly separated from `Z' = Z \ {v}` by a linear functional is also
separated from it by a hyperplane containing at least `rank Z'` points of `Z'`. The sums `v + u`,
for `u` equal to `v` or on that hyperplane, then lie outside `Z' + Z'`.

## Main statements

* `exists_supporting_functional`: the supporting hyperplane, for a point separated by a
  functional.
* `exists_forall_add_notMem_add`: the translates outside `Z' + Z'`.
* `exists_hyperplane_of_mem_extremePoints`: Observation B.2.
* `exists_card_eq_forall_add_notMem_add`: Proposition B.1.
-/

public section

open Finset Module
open scoped Pointwise

namespace CountingDoubling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma exists_forall_le_lt {Z : Finset E} {v : E} {f : Dual ℝ E}
    (h : ∀ z ∈ Z, f z < f v) : ∃ c, (∀ z ∈ Z, f z ≤ c) ∧ c < f v := by
  obtain rfl | hZ := Z.eq_empty_or_nonempty
  · exact ⟨f v - 1, by simp, by linarith⟩
  · obtain ⟨z₀, hz₀, hmax⟩ := Z.exists_max_image f hZ
    exact ⟨f z₀, hmax, h z₀ hz₀⟩

private lemma exists_dual_eq_lt {T : Finset E} {s₀ z₁ : E} (hs₀ : s₀ ∈ T)
    (hz₁ : z₁ ∉ affineSpan ℝ (T : Set E)) :
    ∃ g : Dual ℝ E, (∀ t ∈ T, g t = g s₀) ∧ g s₀ < g z₁ := by
  have hnot : z₁ - s₀ ∉ vectorSpan ℝ (T : Set E) := by
    rwa [← direction_affineSpan, ← vsub_eq_sub,
      AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ _ hs₀)]
  obtain ⟨g, hg, hbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hT (t) (ht : t ∈ T) : g t = g s₀ := by
    have h := Submodule.mem_map_of_mem (f := g) (vsub_mem_vectorSpan ℝ (mem_coe.2 ht) hs₀)
    rwa [hbot, Submodule.mem_bot, vsub_eq_sub, map_sub, sub_eq_zero] at h
  rw [map_sub, sub_ne_zero] at hg
  obtain h | h := hg.lt_or_gt
  · exact ⟨-g, fun t ht ↦ by simp [hT t ht], by simpa using h⟩
  · exact ⟨g, hT, h⟩

private lemma exists_tilt {Z : Finset E} {f g : Dual ℝ E} {c a : ℝ} (hle : ∀ z ∈ Z, f z ≤ c)
    {z₁ : E} (hz₁ : z₁ ∈ Z) (hg : a < g z₁) :
    ∃ t : ℝ, ∃ z' ∈ Z, a < g z' ∧ f z' + t * (g z' - a) = c ∧
      ∀ z ∈ Z, f z + t * (g z - a) ≤ c := by
  obtain ⟨z', hz', hmin⟩ := exists_min_image {z ∈ Z | a < g z}
    (fun z ↦ (c - f z) / (g z - a)) ⟨z₁, mem_filter.2 ⟨hz₁, hg⟩⟩
  obtain ⟨hz'Z, hz'a⟩ := mem_filter.1 hz'
  have hpos : 0 < g z' - a := sub_pos.2 hz'a
  refine ⟨(c - f z') / (g z' - a), z', hz'Z, hz'a, by grind, ?_⟩
  intro z hz
  obtain hlt | hge := lt_or_ge a (g z)
  · linarith [(le_div_iff₀ (sub_pos.2 hlt)).1 (hmin z (mem_filter.2 ⟨hz, hlt⟩))]
  · nlinarith [hle z hz, mul_nonneg (div_nonneg (sub_nonneg.2 (hle z' hz'Z)) hpos.le)
      (sub_nonneg.2 hge)]

private lemma card_filter_lt_of_tilt {Z : Finset E} {f g : Dual ℝ E} {c a t : ℝ} {z' : E}
    (hS : ∀ z ∈ Z, f z = c → g z = a) (hz' : z' ∈ Z) (hg : a < g z')
    (heq : f z' + t * (g z' - a) = c) :
    #{z ∈ Z | f z = c} < #{z ∈ Z | (f + t • g) z = c + t * a} := by
  have hiff (z : E) : (f + t • g) z = c + t * a ↔ f z + t * (g z - a) = c := by
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub]
    constructor <;> intro h <;> linarith
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
  · intro z hz
    obtain ⟨hzZ, hfz⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzZ, (hiff z).2 (by simp [hS z hzZ hfz, hfz])⟩
  · intro h
    have hmem : z' ∈ {z ∈ Z | f z = c} := h ▸ mem_filter.2 ⟨hz', (hiff z').2 heq⟩
    exact hg.ne' (hS z' hz' (mem_filter.1 hmem).2)

private lemma exists_notMem_affineSpan_insert {Z S : Finset E} [DecidableEq E] (v : E)
    (hlt : #S < affineRank (Z : Set E)) :
    ∃ z₁ ∈ Z, z₁ ∉ affineSpan ℝ ((insert v S : Finset E) : Set E) := by
  exact exists_notMem_affineSpan (finite_toSet _)
    (by grind [affineRank_add_one_le_card (insert_nonempty v S), card_insert_le v S])

private lemma exists_card_filter_lt_of_nonempty {Z : Finset E} {v : E} {f : Dual ℝ E} {c : ℝ}
    (hle : ∀ z ∈ Z, f z ≤ c) (hc : c < f v) (hne : {z ∈ Z | f z = c}.Nonempty)
    (hlt : #{z ∈ Z | f z = c} < affineRank (Z : Set E)) :
    ∃ (f' : Dual ℝ E) (c' : ℝ), (∀ z ∈ Z, f' z ≤ c') ∧ c' < f' v ∧
      #{z ∈ Z | f z = c} < #{z ∈ Z | f' z = c'} := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨z₁, hz₁, hspan⟩ := exists_notMem_affineSpan_insert v hlt
  obtain ⟨g, hconst, hg⟩ := exists_dual_eq_lt (mem_insert_of_mem hs₀) hspan
  obtain ⟨t, z', hz', hgz', heq, hall⟩ := exists_tilt (g := g) hle hz₁ hg
  have hS : ∀ z ∈ Z, f z = c → g z = g s₀ := fun z hz hfz ↦
    hconst z (mem_insert_of_mem (mem_filter.2 ⟨hz, hfz⟩))
  refine ⟨f + t • g, c + t * g s₀, ?_, ?_, card_filter_lt_of_tilt hS hz' hgz' heq⟩
  · intro z hz
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [hall z hz]
  · rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hconst v (mem_insert_self v _)]
    linarith

private lemma exists_card_filter_lt {Z : Finset E} {v : E} {f : Dual ℝ E} {c : ℝ}
    (hle : ∀ z ∈ Z, f z ≤ c) (hc : c < f v) (hlt : #{z ∈ Z | f z = c} < affineRank (Z : Set E)) :
    ∃ (f' : Dual ℝ E) (c' : ℝ), (∀ z ∈ Z, f' z ≤ c') ∧ c' < f' v ∧
      #{z ∈ Z | f z = c} < #{z ∈ Z | f' z = c'} := by
  obtain hS | hS := {z ∈ Z | f z = c}.eq_empty_or_nonempty
  · obtain rfl | hZ := Z.eq_empty_or_nonempty
    · simp at hlt
    obtain ⟨z₀, hz₀, hmax⟩ := Z.exists_max_image f hZ
    refine ⟨f, f z₀, hmax, (hle z₀ hz₀).trans_lt hc, ?_⟩
    rw [hS, card_empty, card_pos]
    exact ⟨z₀, mem_filter.2 ⟨hz₀, rfl⟩⟩
  · exact exists_card_filter_lt_of_nonempty hle hc hS hlt

/-- A point strictly separated from a finite set `Z` by a functional is separated from it by a
hyperplane meeting `Z` in at least `affineRank Z` points. -/
lemma exists_supporting_functional {Z : Finset E} {v : E} {f₀ : Dual ℝ E}
    (h₀ : ∀ z ∈ Z, f₀ z < f₀ v) :
    ∃ (f : Dual ℝ E) (c : ℝ), (∀ z ∈ Z, f z ≤ c) ∧ c < f v ∧
      affineRank (Z : Set E) ≤ #{z ∈ Z | f z = c} := by
  by_contra! H
  have key : ∀ n, ∃ (f : Dual ℝ E) (c : ℝ), (∀ z ∈ Z, f z ≤ c) ∧ c < f v ∧
      n ≤ #{z ∈ Z | f z = c} := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c, hle, hc⟩ := exists_forall_le_lt h₀
      exact ⟨f₀, c, hle, hc, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨f, c, hle, hc, hn⟩ := ih
      obtain ⟨f', c', hle', hc', hlt⟩ := exists_card_filter_lt hle hc (H f c hle hc)
      exact ⟨f', c', hle', hc', by grind⟩
  obtain ⟨f, c, hle, hc, hn⟩ := key (affineRank (Z : Set E))
  exact (H f c hle hc).not_ge hn

/-- Every finite set has a linear functional that is injective on it. -/
lemma exists_dual_injOn (Z : Finset E) : ∃ f : Dual ℝ E, Set.InjOn f Z := by
  obtain ⟨f, hf⟩ := exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun (⟨(x, y), _⟩ : {p : Z × Z // (p.1 : E) ≠ p.2}) ↦ (x : E) - y)
    (fun ⟨_, h⟩ ↦ sub_ne_zero.2 h)
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  exact hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩ (by simp [hxy])

variable [DecidableEq E]

/-- If `v ∈ Z` is strictly separated from `Z \ {v}` by a functional, then at least
`affineRank (Z \ {v}) + 1` elements `u` of `Z` have `v + u ∉ (Z \ {v}) + (Z \ {v})`. -/
lemma exists_forall_add_notMem_add {Z : Finset E} {v : E} (hv : v ∈ Z) {f₀ : Dual ℝ E}
    (h₀ : ∀ z ∈ Z.erase v, f₀ z < f₀ v) :
    ∃ U ⊆ Z, affineRank (Z.erase v : Set E) + 1 ≤ #U ∧
      ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v := by
  obtain ⟨f, c, hle, hc, hrank⟩ := exists_supporting_functional h₀
  refine ⟨insert v {z ∈ Z.erase v | f z = c}, ?_, ?_, ?_⟩
  · exact insert_subset hv ((filter_subset _ _).trans (erase_subset _ _))
  · rw [card_insert_of_notMem (by simp)]
    exact Nat.add_le_add_right hrank 1
  · intro u hu hmem
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hmem
    have hsum : f a + f b = f v + f u := by rw [← map_add, ← map_add, hab]
    have hu' : c ≤ f u := by
      obtain rfl | hu := mem_insert.1 hu
      · exact hc.le
      · obtain ⟨-, hfu⟩ := mem_filter.1 hu
        exact hfu.ge
    linarith [hle a ha, hle b hb]

/-- If `v` is outside the affine span of `Z \ {v}`, then no `v + u` with `u ∈ Z` lies in
`(Z \ {v}) + (Z \ {v})`. -/
lemma forall_add_notMem_add_of_notMem_affineSpan {Z : Finset E} {v : E}
    (hv : v ∉ affineSpan ℝ (Z.erase v : Set E)) :
    ∀ u ∈ Z, v + u ∉ Z.erase v + Z.erase v := by
  intro u hu hmem
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hmem
  have hdir : ∃ w ∈ vectorSpan ℝ (Z.erase v : Set E), v = w + a := by
    obtain rfl | huv := eq_or_ne u v
    · refine ⟨(1 / 2 : ℝ) • (b - a), Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hb ha), ?_⟩
      linear_combination (norm := module) (-1 / 2 : ℝ) • hab
    · refine ⟨b - u, vsub_mem_vectorSpan ℝ hb (mem_coe.2 (mem_erase.2 ⟨huv, hu⟩)), ?_⟩
      linear_combination (norm := module) -hab
  obtain ⟨w, hw, rfl⟩ := hdir
  rw [← direction_affineSpan] at hw
  exact hv (AffineSubspace.vadd_mem_of_mem_direction hw (subset_affineSpan ℝ _ ha))

variable {d : ℕ}

private lemma exists_dual_lt_of_mem_extremePoints {Z : Finset (Fin d → ℝ)} {v : Fin d → ℝ}
    (hv : v ∈ (convexHull ℝ (Z : Set (Fin d → ℝ))).extremePoints ℝ) :
    ∃ f₀ : Dual ℝ (Fin d → ℝ), ∀ z ∈ Z.erase v, f₀ z < f₀ v := by
  obtain ⟨-, hv'⟩ := (convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1 hv
  have hsub : (Z.erase v : Set (Fin d → ℝ)) ⊆ convexHull ℝ (Z : Set (Fin d → ℝ)) \ {v} :=
    fun z hz ↦ ⟨subset_convexHull ℝ _ (mem_of_mem_erase (mem_coe.1 hz)),
      ne_of_mem_erase (mem_coe.1 hz)⟩
  have hnot : v ∉ convexHull ℝ (Z.erase v : Set (Fin d → ℝ)) := fun h ↦
    hv' (convexHull_mono hsub h)
  obtain ⟨f, u, hlt, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Z.erase v).finite_toSet.isClosed_convexHull ℝ) hnot
  exact ⟨f.toLinearMap, fun z hz ↦ (hlt z (subset_convexHull ℝ _ hz)).trans hu⟩

/-- **Observation B.2**. If `v` is a vertex of the convex hull of `Z ⊆ ℝ^d`, some hyperplane has
`v` strictly on one side and `Z \ {v}` on the other, and contains at least `rank (Z \ {v})`
points of `Z \ {v}`. -/
theorem exists_hyperplane_of_mem_extremePoints {Z : Finset (Fin d → ℝ)} {v : Fin d → ℝ}
    (hv : v ∈ (convexHull ℝ (Z : Set (Fin d → ℝ))).extremePoints ℝ) :
    ∃ (f : Dual ℝ (Fin d → ℝ)) (c : ℝ), (∀ z ∈ Z.erase v, f z ≤ c) ∧ c < f v ∧
      affineRank (Z.erase v : Set (Fin d → ℝ)) ≤ #{z ∈ Z.erase v | f z = c} := by
  obtain ⟨f₀, h₀⟩ := exists_dual_lt_of_mem_extremePoints hv
  exact exists_supporting_functional h₀

/-- **Proposition B.1**. If `v` is a vertex of the convex hull of `Z ⊆ ℝ^d` and removing it does
not lower the rank `r` of `Z`, then `Z` has `r + 1` elements `u` with
`v + u ∉ (Z \ {v}) + (Z \ {v})`. -/
theorem exists_card_eq_forall_add_notMem_add {Z : Finset (Fin d → ℝ)} {v : Fin d → ℝ}
    (hv : v ∈ (convexHull ℝ (Z : Set (Fin d → ℝ))).extremePoints ℝ)
    (hrank : affineRank (Z.erase v : Set (Fin d → ℝ)) = affineRank (Z : Set (Fin d → ℝ))) :
    ∃ U ⊆ Z, #U = affineRank (Z : Set (Fin d → ℝ)) + 1 ∧
      ∀ u ∈ U, v + u ∉ Z.erase v + Z.erase v := by
  obtain ⟨f₀, h₀⟩ := exists_dual_lt_of_mem_extremePoints hv
  obtain ⟨U, hU, hcard, hadd⟩ :=
    exists_forall_add_notMem_add (extremePoints_convexHull_subset hv) h₀
  rw [hrank] at hcard
  obtain ⟨U', hU', hcard'⟩ := exists_subset_card_eq hcard
  exact ⟨U', hU'.trans hU, hcard', fun u hu ↦ hadd u (hU' hu)⟩

end CountingDoubling
