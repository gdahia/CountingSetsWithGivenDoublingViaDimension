/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CountingSetsWithGivenDoublingViaDimension.FreimanLemma.Basic
import CountingSetsWithGivenDoublingViaDimension.Translates.Fibers
import CountingSetsWithGivenDoublingViaDimension.Translates.LargeDoubling
import CountingSetsWithGivenDoublingViaDimension.Translates.WeakPFR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Freiman's lemma via few translates

A finite `X : Finset (Fin d → ℤ)` of rank at least `r` has a subset `T` of size polynomial in `r`
with `(1 - γ) * (r + 1) * #X ≤ #(X + T)`, if `γ` exceeds a constant multiple of `log (2 * r) / r`
and `r / (2 * γ) ≤ #X`.

If the doubling of `X` is large, the theorem of Fox, Luo, Pham and Zhou gives `T`. Otherwise, by the
weak polynomial Freiman–Ruzsa theorem, a large part of `X` lies in a subspace `W` of small
dimension. If `X` meets many cosets of `W`, take translates by elements of distinct cosets.
Otherwise, apply Proposition 5.3 to the projection along `W`.

## Main definitions

* `fewTranslatesThreshold`, `fewTranslatesConst`, `fewTranslatesExp`: the constants.

## Main statements

* `exists_subset_card_add_ge_of_threshold_lt`: Theorem 1.2 of the paper.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- The constant in the lower bound `fewTranslatesThreshold * log (2 * r) / r` for `γ`. -/
@[expose] def fewTranslatesThreshold : ℝ := 4000

/-- The constant in the bound `fewTranslatesConst * r ^ fewTranslatesExp` on the number of
translates. -/
@[expose] def fewTranslatesConst : ℝ := 12 * 28 ^ 204

/-- The exponent of `r` in the bound on the number of translates. -/
@[expose] def fewTranslatesExp : ℕ := 206

section Numerics

private lemma log_fourteen_le : Real.log 14 ≤ 2.7 := by
  have h7 : Real.log 7 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), (by norm_num : (2 : ℝ) = (2 : ℕ) * 1),
      Real.exp_natCast_mul]
    nlinarith [Real.exp_one_gt_d9]
  rw [(by norm_num : (14 : ℝ) = 2 * 7), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

private lemma log_le_of_le_pow {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 < κ) (h : κ ≤ (28 * x) ^ 3) :
    Real.log κ ≤ 3 * (2.7 + Real.log (2 * x)) := by
  grw [h]
  rw [Real.log_pow, (by ring : 28 * x = 14 * (2 * x)),
    Real.log_mul (by norm_num) (by positivity)]
  push_cast
  linarith [log_fourteen_le]

private lemma log_mul_add_one_le {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 < κ) (h : κ ≤ (28 * x) ^ 3) :
    80 / Real.log 2 * Real.log κ + 1 ≤ 2000 * Real.log (2 * x) := by
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 < Real.log 2 := by linarith
  have hL : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log (by norm_num) (by linarith)
  grw [log_le_of_le_pow hx hκ h]
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, div_le_iff₀ hl0]
  nlinarith [mul_nonneg (hl0.le.trans hL) (sub_nonneg.2 hl)]

private lemma le_pow_three_of_rpow_lt {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 ≤ κ)
    (h : κ ^ (1 / 3 : ℝ) < 14 * (x + 1)) : κ ≤ (28 * x) ^ 3 := by
  have h3 : (κ ^ (1 / 3 : ℝ)) ^ 3 = κ := by
    rw [← Real.rpow_mul_natCast hκ]
    norm_num
  rw [← h3]
  gcongr
  linarith

private lemma add_one_mul_pow_le {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 ≤ κ) (h : κ ≤ (28 * x) ^ 3) :
    (x + 1) * κ ^ 34 ≤ 2 * 28 ^ 102 * x ^ 103 := by
  rw [(by ring : (2 : ℝ) * 28 ^ 102 * x ^ 103 = 2 * x * ((28 * x) ^ 3) ^ 34)]
  gcongr
  linarith

private lemma three_mul_sq_le {x z : ℝ} (hz : 0 ≤ z) (h : z ≤ 2 * 28 ^ 102 * x ^ 103) :
    3 * z ^ 2 ≤ 12 * 28 ^ 204 * x ^ 206 := by
  rw [(by ring : (12 : ℝ) * 28 ^ 204 * x ^ 206 = 3 * (2 * 28 ^ 102 * x ^ 103) ^ 2)]
  gcongr

private lemma two_mul_pow_add_one_le {x : ℝ} (hx : 1 ≤ x) :
    2 * 28 ^ 102 * x ^ 103 + 1 ≤ 12 * 28 ^ 204 * x ^ 206 := by
  have h : (1 : ℝ) ≤ 28 ^ 102 * x ^ 103 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hx)
  rw [(by ring : (12 : ℝ) * 28 ^ 204 * x ^ 206 = 12 * (28 ^ 102 * x ^ 103) ^ 2)]
  nlinarith

private lemma one_sub_mul_mul_le {γ a n b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a * n) (h : a * n ≤ b) :
    (1 - γ) * a * n ≤ b := by
  nlinarith [mul_nonneg hγ ha]

private lemma choose_two_le_sq (z : ℕ) : (z + 1).choose 2 ≤ z ^ 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  apply Nat.div_le_of_le_mul
  nlinarith

private lemma pos_and_lt_mul_of_threshold_lt {r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) :
    0 < γ ∧ 4000 * Real.log (2 * r) < γ * r ∧ 2 ≤ γ * (r + 1) := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hl : Real.log 2 ≤ Real.log (2 * r) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : 4000 * Real.log (2 * r) < γ * r := by
    rwa [fewTranslatesThreshold, div_lt_iff₀ (by positivity)] at hγ
  have hγ0 : 0 < γ := by nlinarith [Real.log_two_gt_d9]
  exact ⟨hγ0, h4, by nlinarith [Real.log_two_gt_d9]⟩

end Numerics

private lemma exists_translates_of_le_rpow {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) {r : ℕ} (hr : 1 ≤ r)
    (h : 14 * (r + 1) ≤ (#(X + X) / #X : ℝ) ^ (1 / 3 : ℝ)) :
    ∃ T ⊆ X, (r + 1 : ℝ) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  obtain ⟨T, hT, hcard, hadd⟩ := exists_subset_card_add_ge hX (s := 14 * (r + 1)) (by grind)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [min_eq_right (by exact_mod_cast h)] at hadd
    push_cast at hadd
    linarith
  · linarith [(mod_cast hcard : (#T : ℝ) ≤ 14 * (r + 1)),
      mul_le_mul (by norm_num : (28 : ℝ) ≤ 12 * 28 ^ 204) (le_self_pow₀ hr' (by norm_num : 206 ≠ 0))
        (by positivity) (by positivity)]

private lemma exists_translates_of_many_fibers {G V : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup V] [DecidableEq V] (π : G →+ V) {X X₀ : Finset G} (h₀ : X₀ ⊆ fiber π X 0)
    {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) (hκr : κ ≤ (28 * r) ^ 3)
    (hcard : #X ≤ κ ^ 34 * #X₀) (hZ : (r + 1) * κ ^ 34 ≤ #(X.image π)) :
    ∃ T ⊆ X, (r + 1 : ℝ) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  obtain ⟨T, hT, hTcard, hadd⟩ := exists_card_add_ge_of_many_fibers π X (Nat.ceil_le.2 hZ)
  refine ⟨T, hT, ?_, ?_⟩
  · grw [← hadd, hcard, h₀, ← mul_assoc]
    push_cast
    grw [← Nat.le_ceil]
  · rw [hTcard]
    linarith [Nat.ceil_lt_add_one (a := (r + 1) * κ ^ 34) (by positivity),
      add_one_mul_pow_le hr' hκ hκr, two_mul_pow_add_one_le hr']

private lemma one_sub_mul_le_card_add_self {ι : Type*} [DecidableEq (ι → ℤ)]
    {X : Finset (ι → ℤ)} {r : ℕ} (hrank : r ≤ rank X) {γ : ℝ} (hγ : 0 < γ)
    (hX : r / (2 * γ) ≤ #X) : (1 - γ) * (r + 1) * #X ≤ #(X + X) := by
  have h : (r + 1 : ℝ) * #X ≤ #(X + X) + (r + 1).choose 2 := by
    exact_mod_cast add_one_mul_card_le_of_le_rank hrank
  rw [Nat.cast_choose_two] at h
  push_cast at h
  rw [div_le_iff₀ (by positivity)] at hX
  nlinarith [mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ r + 1)]

variable {d r : ℕ} {X : Finset (Fin d → ℤ)}

private lemma exists_subset_submodule (hX : X.Nonempty) (hr : 1 ≤ r)
    (hκ : (#(X + X) / #X : ℝ) ≤ (28 * r) ^ 3) :
    ∃ X₀ ⊆ X, ∃ W : Submodule ℝ (Fin d → ℝ), (∀ x ∈ X₀, toReal (Fin d) x ∈ W) ∧
      #X ≤ (#(X + X) / #X : ℝ) ^ 34 * #X₀ ∧
      Module.finrank ℝ W ≤ 2000 * Real.log (2 * r) := by
  have hn : (0 : ℝ) < #X := mod_cast hX.card_pos
  have hκ0 : 0 < (#(X + X) / #X : ℝ) := div_pos (mod_cast (hX.add hX).card_pos) hn
  obtain ⟨X₀, h₀, hcard, hrank⟩ :=
    exists_subset_rank_le_log hX (div_mul_cancel₀ _ hn.ne').ge
  refine ⟨X₀, h₀, Submodule.span ℝ (toReal (Fin d) '' X₀),
    fun x hx ↦ Submodule.subset_span (Set.mem_image_of_mem _ hx), ?_, ?_⟩
  · rwa [Real.rpow_neg hκ0.le, Real.rpow_ofNat, inv_mul_le_iff₀ (by positivity)] at hcard
  · have hspan : Module.finrank ℝ (Submodule.span ℝ (toReal (Fin d) '' X₀)) ≤ rank X₀ + 1 :=
      finrank_span_le_affineRank_add_one _
    grw [hspan]
    push_cast
    linarith [log_mul_add_one_le (mod_cast hr) hκ0 hκ]

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {γ : ℝ}

private lemma one_sub_mul_le_of_choose_le {T : Finset (Fin d → ℤ)} {f z : ℕ} (hγ : 0 < γ)
    (hf : f ≤ γ * r / 2) (hadd : (r + 1) * #X ≤ #(X + T) + f * #X + (z + 1).choose 2)
    (hc : (z + 1).choose 2 ≤ γ * (r + 1) * #X / 2) :
    (1 - γ) * (r + 1) * #X ≤ #(X + T) := by
  have h : (r + 1 : ℝ) * #X ≤ #(X + T) + f * #X + (z + 1).choose 2 := mod_cast hadd
  grw [hf, hc] at h
  nlinarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) #X)]

private lemma card_le_of_lt_choose {z : ℕ} (hγr : 2 ≤ γ * (r + 1))
    (hz : z ≤ 2 * 28 ^ 102 * (r : ℝ) ^ 103) (hc : γ * (r + 1) * #X / 2 < (z + 1).choose 2) :
    #X ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  nlinarith [mul_le_mul_of_nonneg_right hγr (Nat.cast_nonneg (α := ℝ) #X), sq_nonneg (z : ℝ),
    (mod_cast choose_two_le_sq z : ((z + 1).choose 2 : ℝ) ≤ (z : ℝ) ^ 2),
    three_mul_sq_le (Nat.cast_nonneg z) hz]

private lemma exists_translates_of_few_fibers (hrank : r ≤ rank X)
    (p : (Fin d → ℝ) →ₗ[ℝ] V) (hγ : 0 < γ) (hγr : 2 ≤ γ * (r + 1)) (hX : r / (2 * γ) ≤ #X)
    (hker : Module.finrank ℝ (LinearMap.ker p) ≤ γ * r / 2)
    (hZ : #(X.image (p ∘ toReal (Fin d))) ≤ 2 * 28 ^ 102 * (r : ℝ) ^ 103) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  obtain ⟨T, hT, hTcard, hadd⟩ := exists_card_add_ge_of_ker hrank p
  by_cases hc : (#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 ≤ γ * (r + 1) * #X / 2
  · refine ⟨T, hT, one_sub_mul_le_of_choose_le hγ hker hadd hc, ?_⟩
    grw [hTcard]
    push_cast
    exact three_mul_sq_le (Nat.cast_nonneg _) hZ
  · exact ⟨X, Subset.rfl, one_sub_mul_le_card_add_self hrank hγ hX,
      card_le_of_lt_choose hγr hZ (not_le.1 hc)⟩

end Quotient

private lemma exists_translates_of_rpow_lt {γ : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ)
    (hγr : 4000 * Real.log (2 * r) < γ * r) (hγ2 : 2 ≤ γ * (r + 1)) (hrank : r ≤ rank X)
    (hX : r / (2 * γ) ≤ #X) (hXne : X.Nonempty)
    (h : (#(X + X) / #X : ℝ) ^ (1 / 3 : ℝ) < 14 * (r + 1)) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  classical
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hκ0 : 0 ≤ (#(X + X) / #X : ℝ) := by positivity
  have hκr := le_pow_three_of_rpow_lt hr' hκ0 h
  obtain ⟨X₀, h₀, W, hW, hcard, hfin⟩ := exists_subset_submodule hXne hr hκr
  let π : (Fin d → ℤ) →+ (Fin d → ℝ) ⧸ W := W.mkQ.toAddMonoidHom.comp (toReal (Fin d))
  have hfib : X₀ ⊆ fiber π X 0 := by
    intro x hx
    exact mem_fiber.2 ⟨h₀ hx, (Submodule.Quotient.mk_eq_zero W).2 (hW x hx)⟩
  by_cases hZ : (r + 1) * (#(X + X) / #X : ℝ) ^ 34 ≤ #(X.image π)
  · obtain ⟨T, hT, hadd, hTcard⟩ := exists_translates_of_many_fibers π hfib hr hκ0 hκr hcard hZ
    exact ⟨T, hT, one_sub_mul_mul_le hγ.le (by positivity) hadd, hTcard⟩
  · refine exists_translates_of_few_fibers hrank W.mkQ hγ hγ2 hX ?_ ?_
    · rw [Submodule.ker_mkQ]
      linarith
    · exact (not_le.1 hZ).le.trans (add_one_mul_pow_le hr' hκ0 hκr)

private lemma exists_translates_of_nonempty {γ : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ)
    (hγr : 4000 * Real.log (2 * r) < γ * r) (hγ2 : 2 ≤ γ * (r + 1)) (hrank : r ≤ rank X)
    (hX : r / (2 * γ) ≤ #X) (hXne : X.Nonempty) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  rcases le_or_gt (14 * (r + 1 : ℝ)) ((#(X + X) / #X : ℝ) ^ (1 / 3 : ℝ)) with h | h
  · obtain ⟨T, hT, hadd, hTcard⟩ := exists_translates_of_le_rpow hXne hr h
    exact ⟨T, hT, one_sub_mul_mul_le hγ.le (by positivity) hadd, hTcard⟩
  · exact exists_translates_of_rpow_lt hr hγ hγr hγ2 hrank hX hXne h

/-- **Theorem 1.2**, in terms of `rank` and the constants of this file. -/
lemma exists_subset_card_add_ge_of_threshold_lt {γ : ℝ} (hr : 1 ≤ r)
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) (hrank : r ≤ rank X)
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      #T ≤ fewTranslatesConst * r ^ fewTranslatesExp := by
  obtain ⟨hγ0, hγr, hγ2⟩ := pos_and_lt_mul_of_threshold_lt hr hγ
  obtain rfl | hXne := X.eq_empty_or_nonempty
  · grind [rank_empty]
  · exact exists_translates_of_nonempty hr hγ0 hγr hγ2 hrank hX hXne

end CountingDoubling
