/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CountingSetsWithGivenDoublingViaDimension.Freiman.Lemma
import CountingSetsWithGivenDoublingViaDimension.Translates.Fibres
import CountingSetsWithGivenDoublingViaDimension.Translates.WeakPFR
import LargeSumsetsFromSubsets.FewTranslates
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Freiman's lemma via few translates

Theorem 1.2 of the paper: a finite `X ⊆ ℤ^d` of rank at least `r` has a subset `T` of size
polynomial in `r` with `|X + T| ≥ (1 - γ) * (r + 1) * |X|`, provided `γ` exceeds a constant
multiple of `log (2 * r) / r` and `|X| ≥ r / (2 * γ)`.

## Main definitions

* `fewTranslatesThreshold`, `fewTranslatesConst`, `fewTranslatesExp`: the constants.

## Main statements

* `exists_subset_card_add_ge_of_threshold_lt`: Theorem 1.2 with explicit constants.
* `exists_few_translates`: Theorem 1.2 with a single constant, as in the paper.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- Theorem 1.2 needs `γ > fewTranslatesThreshold * log (2 * r) / r`. -/
@[expose] def fewTranslatesThreshold : ℝ := 4000

/-- The set of translates in Theorem 1.2 has at most
`fewTranslatesConst * r ^ fewTranslatesExp` elements. -/
@[expose] def fewTranslatesConst : ℝ := 12 * 28 ^ 204

/-- The exponent of `r` in the bound on the number of translates in Theorem 1.2. -/
@[expose] def fewTranslatesExp : ℕ := 206

section Numerics

private lemma log_fourteen_le : Real.log 14 ≤ 2.7 := by
  have h7 : Real.log 7 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h2]
    nlinarith [Real.exp_one_gt_d9]
  have h : Real.log 14 = Real.log 2 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [Real.log_two_lt_d9]

private lemma log_le_of_le_pow {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 < κ) (h : κ ≤ (28 * x) ^ 3) :
    Real.log κ ≤ 3 * (2.7 + Real.log (2 * x)) := by
  have h28 : Real.log (28 * x) = Real.log 14 + Real.log (2 * x) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    ring_nf
  refine (Real.log_le_log hκ h).trans ?_
  rw [Real.log_pow, h28]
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
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ]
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

private lemma one_sub_mul_le {γ a b : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (h : a ≤ b) :
    (1 - γ) * a ≤ b := by
  nlinarith [mul_nonneg hγ ha]

private lemma choose_two_le_sq (z : ℕ) : (z + 1).choose 2 ≤ z ^ 2 := by
  rw [Nat.choose_two_right]
  refine Nat.div_le_of_le_mul ?_
  simp only [Nat.add_sub_cancel]
  nlinarith

private lemma fewTranslatesConst_pos : 0 < fewTranslatesConst := by
  rw [fewTranslatesConst]
  positivity

private lemma fewTranslatesThreshold_le_const : fewTranslatesThreshold ≤ fewTranslatesConst := by
  rw [fewTranslatesThreshold, fewTranslatesConst]
  norm_num

private lemma fewTranslatesExp_le_const : (fewTranslatesExp : ℝ) ≤ fewTranslatesConst := by
  rw [fewTranslatesExp, fewTranslatesConst]
  norm_num

private lemma threshold_facts {r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) :
    0 < γ ∧ 4000 * Real.log (2 * r) < γ * r ∧ 2 ≤ γ * (r + 1) := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hl : Real.log 2 ≤ Real.log (2 * r) := Real.log_le_log (by norm_num) (by linarith)
  have h4 : 4000 * Real.log (2 * r) < γ * r := by
    rwa [fewTranslatesThreshold, div_lt_iff₀ (by positivity)] at hγ
  have hγ0 : 0 < γ := by nlinarith [Real.log_two_gt_d9]
  exact ⟨hγ0, h4, by nlinarith [Real.log_two_gt_d9]⟩

end Numerics

private lemma few_translates_of_rpow_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X : Finset G} (hX : X.Nonempty) {r : ℕ} (hr : 1 ≤ r)
    (h : 14 * ((r : ℝ) + 1) ≤ ((#(X + X) : ℝ) / #X) ^ (1 / 3 : ℝ)) :
    ∃ T ⊆ X, ((r : ℝ) + 1) * #X ≤ #(X + T) ∧ (#T : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  obtain ⟨T, hT, hcard, hadd⟩ :=
    LargeSumsetsFromSubsets.exists_subset_card_add_ge hX (s := 14 * (r + 1)) (by grind)
  refine ⟨T, hT, ?_, ?_⟩
  · rw [min_eq_right (by exact_mod_cast h)] at hadd
    push_cast at hadd
    linarith
  · linarith [(mod_cast hcard : (#T : ℝ) ≤ 14 * (r + 1)),
      mul_le_mul (by norm_num : (28 : ℝ) ≤ 12 * 28 ^ 204) (le_self_pow₀ hr' (by norm_num : 206 ≠ 0))
        (by positivity) (by positivity)]

private lemma few_translates_of_many_fibres {G V : Type*} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup V] [DecidableEq V] (π : G →+ V) {X X₀ : Finset G} (h₀ : X₀ ⊆ fibre π X 0)
    {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 ≤ κ) (hκr : κ ≤ (28 * r) ^ 3)
    (hcard : (#X : ℝ) ≤ κ ^ 34 * #X₀) (hZ : ((r : ℝ) + 1) * κ ^ 34 ≤ #(X.image π)) :
    ∃ T ⊆ X, ((r : ℝ) + 1) * #X ≤ #(X + T) ∧ (#T : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  obtain ⟨T, hT, hTcard, hadd⟩ := exists_card_add_ge_of_many_fibres π X (Nat.ceil_le.2 hZ)
  refine ⟨T, hT, ?_, ?_⟩
  · calc ((r : ℝ) + 1) * #X ≤ (r + 1) * (κ ^ 34 * #X₀) := by gcongr
      _ = (r + 1) * κ ^ 34 * #X₀ := by ring
      _ ≤ ⌈((r : ℝ) + 1) * κ ^ 34⌉₊ * #(fibre π X 0) := by
        gcongr
        exact Nat.le_ceil _
      _ ≤ #(X + T) := mod_cast hadd
  · rw [hTcard]
    linarith [Nat.ceil_lt_add_one (a := ((r : ℝ) + 1) * κ ^ 34) (by positivity),
      add_one_mul_pow_le hr' hκ hκr, two_mul_pow_add_one_le hr']

private lemma one_sub_mul_le_card_add_self {ι : Type*} [DecidableEq (ι → ℤ)]
    {X : Finset (ι → ℤ)} {r : ℕ} (hrank : r ≤ rank X) {γ : ℝ} (hγ : 0 < γ)
    (hX : r / (2 * γ) ≤ #X) : (1 - γ) * (r + 1) * #X ≤ #(X + X) := by
  have hc : ((r + 1).choose 2 : ℝ) = r * (r + 1) / 2 := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have h : ((r : ℝ) + 1) * #X ≤ #(X + X) + r * (r + 1) / 2 := by
    rw [← hc]
    exact_mod_cast add_one_mul_card_le_of_le_rank X hrank
  rw [div_le_iff₀ (by positivity)] at hX
  nlinarith [mul_le_mul_of_nonneg_right hX (by positivity : (0 : ℝ) ≤ r + 1)]

variable {d r : ℕ} {X : Finset (Fin d → ℤ)}

private lemma exists_subset_submodule (hX : X.Nonempty) (hr : 1 ≤ r)
    (hκ : (#(X + X) : ℝ) / #X ≤ (28 * r) ^ 3) :
    ∃ X₀ ⊆ X, ∃ W : Submodule ℝ (Fin d → ℝ), (∀ x ∈ X₀, toReal (Fin d) x ∈ W) ∧
      (#X : ℝ) ≤ ((#(X + X) : ℝ) / #X) ^ 34 * #X₀ ∧
      (Module.finrank ℝ W : ℝ) ≤ 2000 * Real.log (2 * r) := by
  have hn : (0 : ℝ) < #X := mod_cast hX.card_pos
  have hκ0 : 0 < (#(X + X) : ℝ) / #X := div_pos (mod_cast (hX.add hX).card_pos) hn
  obtain ⟨X₀, h₀, hcard, hrank⟩ :=
    exists_subset_rank_le_log hX (div_mul_cancel₀ _ hn.ne').ge
  refine ⟨X₀, h₀, Submodule.span ℝ (toReal (Fin d) '' X₀),
    fun x hx ↦ Submodule.subset_span (Set.mem_image_of_mem _ hx), ?_, ?_⟩
  · rwa [Real.rpow_neg hκ0.le, Real.rpow_ofNat, inv_mul_le_iff₀ (by positivity)] at hcard
  · have hspan : Module.finrank ℝ (Submodule.span ℝ (toReal (Fin d) '' X₀)) ≤ rank X₀ + 1 :=
      finrank_span_le_affineRank_add_one _
    have hspan' : (Module.finrank ℝ (Submodule.span ℝ (toReal (Fin d) '' X₀)) : ℝ) ≤
        rank X₀ + 1 := mod_cast hspan
    linarith [log_mul_add_one_le (mod_cast hr) hκ0 hκ]

section Quotient

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {γ : ℝ}

private lemma few_translates_of_choose_le {T : Finset (Fin d → ℤ)} {f z : ℕ} (hγ : 0 < γ)
    (hf : (f : ℝ) ≤ γ * r / 2) (hadd : (r + 1) * #X ≤ #(X + T) + f * #X + (z + 1).choose 2)
    (hc : ((z + 1).choose 2 : ℝ) ≤ γ * (r + 1) * #X / 2) :
    (1 - γ) * (r + 1) * #X ≤ #(X + T) := by
  have h : ((r : ℝ) + 1) * #X ≤ #(X + T) + f * #X + (z + 1).choose 2 := mod_cast hadd
  have hf' : (f : ℝ) * #X ≤ γ * r / 2 * #X := by gcongr
  nlinarith [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) #X)]

private lemma card_le_of_choose_gt {z : ℕ} (hγr : 2 ≤ γ * (r + 1))
    (hz : (z : ℝ) ≤ 2 * 28 ^ 102 * r ^ 103)
    (hc : γ * (r + 1) * #X / 2 < ((z + 1).choose 2 : ℝ)) :
    (#X : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  nlinarith [mul_le_mul_of_nonneg_right hγr (Nat.cast_nonneg (α := ℝ) #X), sq_nonneg (z : ℝ),
    (mod_cast choose_two_le_sq z : ((z + 1).choose 2 : ℝ) ≤ (z : ℝ) ^ 2),
    three_mul_sq_le (Nat.cast_nonneg z) hz]

private lemma few_translates_of_few_fibres (hrank : r ≤ rank X)
    (p : (Fin d → ℝ) →ₗ[ℝ] V) (hγ : 0 < γ) (hγr : 2 ≤ γ * (r + 1)) (hX : r / (2 * γ) ≤ #X)
    (hker : (Module.finrank ℝ (LinearMap.ker p) : ℝ) ≤ γ * r / 2)
    (hZ : (#(X.image (p ∘ toReal (Fin d))) : ℝ) ≤ 2 * 28 ^ 102 * r ^ 103) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  obtain ⟨T, hT, hTcard, hadd⟩ := exists_card_add_ge_of_ker hrank p
  by_cases hc : ((#(X.image (p ∘ toReal (Fin d))) + 1).choose 2 : ℝ) ≤ γ * (r + 1) * #X / 2
  · refine ⟨T, hT, few_translates_of_choose_le hγ hker hadd hc, ?_⟩
    exact (mod_cast hTcard : (#T : ℝ) ≤ 3 * (#(X.image (p ∘ toReal (Fin d))) : ℝ) ^ 2).trans
      (three_mul_sq_le (Nat.cast_nonneg _) hZ)
  · exact ⟨X, Subset.rfl, one_sub_mul_le_card_add_self hrank hγ hX,
      card_le_of_choose_gt hγr hZ (not_le.1 hc)⟩

end Quotient

private lemma few_translates_of_rpow_lt {γ : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ)
    (hγr : 4000 * Real.log (2 * r) < γ * r) (hγ2 : 2 ≤ γ * (r + 1)) (hrank : r ≤ rank X)
    (hX : r / (2 * γ) ≤ #X) (hXne : X.Nonempty)
    (h : ((#(X + X) : ℝ) / #X) ^ (1 / 3 : ℝ) < 14 * (r + 1)) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  classical
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hκ0 : 0 ≤ (#(X + X) : ℝ) / #X := by positivity
  have hκr := le_pow_three_of_rpow_lt hr' hκ0 h
  obtain ⟨X₀, h₀, W, hW, hcard, hfin⟩ := exists_subset_submodule hXne hr hκr
  let π : (Fin d → ℤ) →+ (Fin d → ℝ) ⧸ W := W.mkQ.toAddMonoidHom.comp (toReal (Fin d))
  have hfib : X₀ ⊆ fibre π X 0 := fun x hx ↦
    mem_filter.2 ⟨h₀ hx, (Submodule.Quotient.mk_eq_zero W).2 (hW x hx)⟩
  by_cases hZ : ((r : ℝ) + 1) * ((#(X + X) : ℝ) / #X) ^ 34 ≤ #(X.image π)
  · obtain ⟨T, hT, hadd, hTcard⟩ := few_translates_of_many_fibres π hfib hr hκ0 hκr hcard hZ
    refine ⟨T, hT, ?_, hTcard⟩
    rw [mul_assoc]
    exact one_sub_mul_le hγ.le (by positivity) hadd
  · refine few_translates_of_few_fibres hrank W.mkQ hγ hγ2 hX ?_ ?_
    · rw [Submodule.ker_mkQ]
      linarith
    · exact (not_le.1 hZ).le.trans (add_one_mul_pow_le hr' hκ0 hκr)

private lemma few_translates_of_lt_one {γ : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ)
    (hγr : 4000 * Real.log (2 * r) < γ * r) (hγ2 : 2 ≤ γ * (r + 1)) (hrank : r ≤ rank X)
    (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ 12 * 28 ^ 204 * (r : ℝ) ^ 206 := by
  obtain rfl | hXne := X.eq_empty_or_nonempty
  · grind [rank_empty]
  rcases le_or_gt (14 * ((r : ℝ) + 1)) (((#(X + X) : ℝ) / #X) ^ (1 / 3 : ℝ)) with h | h
  · obtain ⟨T, hT, hadd, hTcard⟩ := few_translates_of_rpow_ge hXne hr h
    refine ⟨T, hT, ?_, hTcard⟩
    rw [mul_assoc]
    exact one_sub_mul_le hγ.le (by positivity) hadd
  · exact few_translates_of_rpow_lt hr hγ hγr hγ2 hrank hX hXne h

/-- **Theorem 1.2** (Freiman's lemma via few translates), with explicit constants. -/
theorem exists_subset_card_add_ge_of_threshold_lt {d r : ℕ} (hr : 1 ≤ r) {γ : ℝ}
    (hγ : fewTranslatesThreshold * Real.log (2 * r) / r < γ) {X : Finset (Fin d → ℤ)}
    (hrank : r ≤ rank X) (hX : r / (2 * γ) ≤ #X) :
    ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧
      (#T : ℝ) ≤ fewTranslatesConst * r ^ fewTranslatesExp := by
  obtain ⟨hγ0, hγr, hγ2⟩ := threshold_facts hr hγ
  rcases le_or_gt 1 γ with h1 | h1
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · rw [add_empty, card_empty, Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (by positivity)) (by positivity)
    · rw [card_empty, Nat.cast_zero, fewTranslatesConst]
      positivity
  · exact few_translates_of_lt_one hr hγ0 hγr hγ2 hrank hX

/-- **Theorem 1.2**, with a single constant `C`. -/
theorem exists_few_translates :
    ∃ C : ℝ, 0 < C ∧ ∀ (d r : ℕ) (γ : ℝ) (X : Finset (Fin d → ℤ)), 1 ≤ r →
      C * Real.log (2 * r) / r < γ → r ≤ rank X → r / (2 * γ) ≤ #X →
      ∃ T ⊆ X, (1 - γ) * (r + 1) * #X ≤ #(X + T) ∧ #T ≤ C * r ^ C := by
  refine ⟨fewTranslatesConst, fewTranslatesConst_pos, ?_⟩
  intro d r γ X hr hγ hrank hX
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  have hlog : 0 ≤ Real.log (2 * r) := Real.log_nonneg (by linarith)
  have hγ' : fewTranslatesThreshold * Real.log (2 * r) / r < γ := by
    refine lt_of_le_of_lt ?_ hγ
    gcongr
    exact fewTranslatesThreshold_le_const
  obtain ⟨T, hT, hadd, hcard⟩ := exists_subset_card_add_ge_of_threshold_lt hr hγ' hrank hX
  refine ⟨T, hT, hadd, hcard.trans ?_⟩
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr' fewTranslatesExp_le_const) fewTranslatesConst_pos.le

end CountingDoubling
