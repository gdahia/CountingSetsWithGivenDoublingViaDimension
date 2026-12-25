/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank.Basic
import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.CastCard

/-!
# Supersaturation

Theorem 2.4 of the paper: if `X : Finset (Fin d → ℤ)` has `δ`-robust rank `r` and few pairs of
elements of `X` have their sum outside `Y`, then `(1 - γ) * (r + 1) * #X ≤ #Y`.

The paper takes the translates from Theorem 1.2 and, for small `r`, from a theorem of Jing and
Mudgal. Here they are the `2 * r` translates of the theorem of Song, for every rank `r`, so that
`c(γ)` is linear in `γ` and the exponent of `r` is one.

## Main definitions

* `supsatConst γ`: the constant `c(γ)` of Theorem 2.4.

## Main statements

* `le_card_of_hasRobustRank`: Theorem 2.4.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- The constant `c(γ)` of Theorem 2.4. -/
noncomputable def supsatConst (γ : ℝ) : ℝ :=
  γ / 16

section Translates

variable {d : ℕ} {X : Finset (Fin d → ℤ)} {γ : ℝ} {r : ℕ}

private lemma exists_translates_of_rank (hγ : 0 < γ) (hr : 1 ≤ r) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) :
    ∃ T ⊆ X, (#T : ℝ) ≤ 2 * r ∧ (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  obtain ⟨T, hT, hcard, hadd⟩ := exists_subset_card_add_ge_of_le_rank hr hrank
  refine ⟨T, hT, mod_cast hcard, ?_⟩
  rw [div_le_iff₀ hγ] at hX
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith [(mod_cast hadd : ((r + 1) * #X : ℝ) ≤ #(X + T) + (r + 2).choose 3),
    choose_add_two_three_mul_six r,
    mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ r + 1),
    mul_nonneg hr0 hr0, mul_nonneg (mul_nonneg hr0 hr0) hr0]

end Translates

section Pigeonhole

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma card_add_sdiff_le_sum (X T Y : Finset G) :
    #((X + T) \ Y) ≤ ∑ x ∈ T, #{y ∈ X | y + x ∉ Y} := by
  have hsub : (X + T) \ Y ⊆ T.biUnion fun x ↦ ({y ∈ X | y + x ∉ Y}).image (· + x) := by
    intro z hz
    obtain ⟨hz, hzY⟩ := mem_sdiff.1 hz
    obtain ⟨y, hy, x, hx, rfl⟩ := mem_add.1 hz
    exact mem_biUnion.2 ⟨x, hx, mem_image.2 ⟨y, mem_filter.2 ⟨hy, hzY⟩, rfl⟩⟩
  grw [hsub, card_biUnion_le]
  apply sum_le_sum
  intro x _
  exact card_image_le

private lemma exists_lt_card_filter {X T Y : Finset G} {K θ : ℝ} (hθ : 0 ≤ θ) (hT : #T ≤ K)
    (h : K * θ < #((X + T) \ Y)) : ∃ x ∈ T, θ < #{y ∈ X | y + x ∉ Y} := by
  by_contra! hcon
  have h1 : (#((X + T) \ Y) : ℝ) ≤ ∑ x ∈ T, (#{y ∈ X | y + x ∉ Y} : ℝ) :=
    mod_cast card_add_sdiff_le_sum X T Y
  have h2 : ∑ x ∈ T, (#{y ∈ X | y + x ∉ Y} : ℝ) ≤ #T * θ := by
    simpa using sum_le_card_nsmul T _ θ hcon
  linarith [mul_le_mul_of_nonneg_right hT hθ]

private lemma card_pairs_eq_sum (X Y : Finset G) :
    #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) = ∑ x ∈ X, #{y ∈ X | y + x ∉ Y} := by
  simp_rw [card_filter, sum_product_right]

private lemma card_mul_lt_card_pairs {X Y : Finset G} {θ : ℝ}
    (hB : {x ∈ X | θ < #{y ∈ X | y + x ∉ Y}}.Nonempty) :
    #{x ∈ X | θ < #{y ∈ X | y + x ∉ Y}} * θ < #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) := by
  rw [card_pairs_eq_sum, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  exact (sum_lt_sum_of_nonempty hB (by grind)).trans_le
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _)

private lemma card_filter_ge_of_forall_subset {X Y : Finset G} {δ θ : ℝ}
    (hkey : ∀ X' ⊆ X, (1 - δ / 4) * #X ≤ #X' → ∃ x ∈ X', θ < #{y ∈ X' | y + x ∉ Y}) :
    δ / 4 * #X ≤ #{x ∈ X | θ < #{y ∈ X | y + x ∉ Y}} := by
  by_contra! hB
  have hcard : (1 - δ / 4) * #X ≤ #(X \ {x ∈ X | θ < #{y ∈ X | y + x ∉ Y}}) := by
    rw [cast_card_sdiff (filter_subset _ _)]
    linarith
  obtain ⟨x, hx, hlt⟩ := hkey _ sdiff_subset hcard
  obtain ⟨hxX, hxB⟩ := mem_sdiff.1 hx
  exact hxB (mem_filter.2 ⟨hxX, hlt.trans_le
    (mod_cast card_le_card (filter_subset_filter _ sdiff_subset))⟩)

private lemma mul_lt_card_pairs_of_forall_subset {X Y : Finset G} {δ θ : ℝ} (hδ : 0 < δ)
    (hX : X.Nonempty) (hθ : 0 ≤ θ)
    (hkey : ∀ X' ⊆ X, (1 - δ / 4) * #X ≤ #X' → ∃ x ∈ X', θ < #{y ∈ X' | y + x ∉ Y}) :
    δ / 4 * #X * θ < #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) := by
  have hB := card_filter_ge_of_forall_subset hkey
  have hn : (0 : ℝ) < #X := mod_cast hX.card_pos
  have hpos : (0 : ℝ) < #{x ∈ X | θ < #{y ∈ X | y + x ∉ Y}} := hB.trans_lt' (by positivity)
  grw [hB]
  exact card_mul_lt_card_pairs (card_pos.1 (mod_cast hpos))

end Pigeonhole

section Supersaturation

private lemma two_mul_threshold (γ : ℝ) {r : ℕ} (hr : 1 ≤ r) (n : ℝ) :
    2 * r * (4 * supsatConst γ * n / r) = γ / 2 * n := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by grind)
  rw [supsatConst]
  field_simp
  ring

lemma supsatConst_eq (γ : ℝ) : supsatConst γ = γ / 16 := by
  rw [supsatConst]

lemma supsatConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < supsatConst γ :=
  div_pos hγ (by norm_num)

lemma supsatConst_le {γ : ℝ} (hγ : 0 < γ) : supsatConst γ ≤ γ / 8 :=
  div_le_div_of_nonneg_left hγ.le (by norm_num) (by norm_num)

private lemma half_mul_lt_of_bounds {γ δ n ρ m s y t : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2)
    (hδ : 0 < δ) (hδγ : δ < γ) (hn : 0 ≤ n) (hρ : 1 ≤ ρ) (hm : (1 - δ / 4) * n ≤ m)
    (hs : (1 - γ / 4) * ρ * m ≤ s) (hy : y < (1 - γ) * ρ * n) (ht : s ≤ t + y) :
    γ / 2 * n < t := by
  have h2 : 1 - γ / 2 ≤ (1 - γ / 4) * (1 - δ / 4) := by nlinarith [mul_pos hγ hδ]
  linarith [(mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith) (by linarith))).trans hs,
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (zero_le_one.trans hρ) hn),
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hn hρ) (by linarith : 0 ≤ γ / 2)]

private lemma twenty_mul_div_le {γ δ x n n' : ℝ} (hγ : 0 < γ) (hδγ : δ < γ) (hγ' : γ < 1 / 2)
    (hx : 0 ≤ x) (hn : 40 * x / γ ≤ n) (hn' : (1 - δ / 4) * n ≤ n') : 20 * x / γ ≤ n' := by
  rw [div_le_iff₀ hγ] at hn ⊢
  nlinarith [mul_le_mul_of_nonneg_right hn' hγ.le]

private lemma threshold_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (r : ℕ) {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ 4 * supsatConst γ * n / r :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hγ (by norm_num))) hn)
    (Nat.cast_nonneg r)

variable {γ δ : ℝ} {d r : ℕ} {X Y : Finset (Fin d → ℤ)}

private lemma exists_lt_card_filter_of_subset (hγ : 0 < γ)
    (hγ' : γ < 1 / 2) (hδ : 0 < δ) (hδγ : δ < γ) (hr : 1 ≤ r) (hX : 40 * (r + 1) ^ 2 / γ ≤ #X)
    (hrob : HasRobustRank δ r X) (hY : #Y < (1 - γ) * (r + 1) * #X) {X' : Finset (Fin d → ℤ)}
    (hX' : X' ⊆ X) (hcard : (1 - δ / 4) * #X ≤ #X') :
    ∃ x ∈ X', 4 * supsatConst γ * #X / r < #{y ∈ X' | y + x ∉ Y} := by
  have hn : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  obtain ⟨T, hT, hcardT, hXT⟩ := exists_translates_of_rank hγ hr
    (hrob X' hX' (hcard.trans' (by nlinarith)))
    (twenty_mul_div_le hγ hδγ hγ' (by positivity) hX hcard)
  have hlt : 2 * r * (4 * supsatConst γ * #X / r) < #((X' + T) \ Y) := by
    rw [two_mul_threshold γ hr]
    exact half_mul_lt_of_bounds hγ hγ' hδ hδγ hn (by simp) hcard hXT hY
      (mod_cast card_le_card_sdiff_add_card)
  obtain ⟨x, hx, hlt⟩ := exists_lt_card_filter (threshold_nonneg hγ.le r hn) hcardT hlt
  exact ⟨x, hT hx, hlt⟩

/-- **Theorem 2.4** (supersaturation), with the constant `supsatConst γ` and the exponent one. -/
lemma le_card_of_hasRobustRank (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hδ : 0 < δ) (hδγ : δ < γ)
    (hr : 1 ≤ r) (hX : 40 * (r + 1) ^ 2 / γ ≤ #X) (hrob : HasRobustRank δ r X)
    (hmiss : #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) ≤
      supsatConst γ * δ / r * #X ^ 2) :
    (1 - γ) * (r + 1) * #X ≤ #Y := by
  by_contra! hY
  have hn : (0 : ℝ) < #X := hX.trans_lt' (by positivity)
  have hlt := mul_lt_card_pairs_of_forall_subset (Y := Y) hδ (card_pos.1 (mod_cast hn))
    (threshold_nonneg hγ.le r hn.le) fun X' hX' hcard ↦
      exists_lt_card_filter_of_subset hγ hγ' hδ hδγ hr hX hrob hY hX' hcard
  have heq : δ / 4 * #X * (4 * supsatConst γ * #X / r) =
      supsatConst γ * δ / r * #X ^ 2 := by ring
  linarith

end Supersaturation

end CountingDoubling
