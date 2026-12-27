/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates
public import CountingSetsWithGivenDoublingViaDimension.Translates.SamplingConstant
import CountingSetsWithGivenDoublingViaDimension.Translates.SmallRank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.CastCard

/-!
# Supersaturation

Theorem 2.4 of the paper: if `X : Finset (Fin d → ℤ)` has `δ`-robust rank `r` and few pairs of
elements of `X` have their sum outside `Y`, then `(1 - γ) * (r + 1) * #X ≤ #Y`.

For large `r` the translates come from Theorem 1.2. For small `r` the paper takes them from a
theorem of Jing and Mudgal. Here they come from `exists_subset_card_add_ge_of_le_rank`, which rests
on Theorem 2 of Bollobás, Leader and Tiba and on Ruzsa's asymmetric form of Freiman's lemma.

## Main definitions

* `supsatConst γ`: the constant `c(γ)` of Theorem 2.4.

## Main statements

* `le_card_of_hasRobustRank`: Theorem 2.4.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

/-- Theorem 1.2 applies with `γ / 4` to every rank above `smallRankBound γ`. -/
private noncomputable def smallRankBound (γ : ℝ) : ℕ :=
  ⌊128 * fewTranslatesThreshold ^ 2 / γ ^ 2⌋₊

/-- The largest of the numbers of translates `smallRankTranslates r γ` for a rank `r` up to
`smallRankBound γ`, or `1` if that is larger. -/
private noncomputable def translateFactor (γ : ℝ) : ℕ :=
  max 1 ((range (smallRankBound γ + 1)).sup fun r ↦ smallRankTranslates r γ)

/-- The constant `c(γ)` of Theorem 2.4. -/
noncomputable def supsatConst (γ : ℝ) : ℝ :=
  γ / (8 * translateFactor γ * fewTranslatesConst)

section Translates

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

private lemma mul_sqrt_le {γ : ℝ} (hγ : 0 < γ) {r : ℕ} (hr : 1 ≤ r)
    (h : γ / 4 * r ≤ fewTranslatesThreshold * Real.log (2 * r)) :
    γ * √(2 * r) ≤ 16 * fewTranslatesThreshold := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : 0 < √(2 * r) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  have hlog := mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt (x := 2 * r) (by positivity))
    (by norm_num [fewTranslatesThreshold] : (0 : ℝ) ≤ fewTranslatesThreshold)
  refine le_of_mul_le_mul_right ?_ hs
  nlinarith

private lemma le_smallRankBound {γ : ℝ} (hγ : 0 < γ) {r : ℕ} (hr : 1 ≤ r)
    (h : γ / 4 ≤ fewTranslatesThreshold * Real.log (2 * r) / r) : r ≤ smallRankBound γ := by
  rw [le_div_iff₀ (by exact_mod_cast hr)] at h
  have h2 := pow_le_pow_left₀ (by positivity) (mul_sqrt_le hγ hr h) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma one_le_translateFactor (γ : ℝ) : (1 : ℝ) ≤ translateFactor γ :=
  mod_cast le_max_left _ _

private lemma one_le_fewTranslatesConst : 1 ≤ fewTranslatesConst := by
  rw [fewTranslatesConst]
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

private lemma one_le_pow_fewTranslatesExp {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) ≤ (r : ℝ) ^ fewTranslatesExp :=
  one_le_pow₀ (mod_cast hr)

variable {d : ℕ} {X : Finset (Fin d → ℤ)} {γ : ℝ} {r : ℕ}

private lemma exists_translates_of_large_rank (hγ : 0 < γ) (hr : 1 ≤ r)
    (hrank : r ≤ rank X) (hX : 20 * (r + 1) ^ 2 / γ ≤ #X)
    (h : fewTranslatesThreshold * Real.log (2 * r) / r < γ / 4) :
    ∃ T ⊆ X, #T ≤ translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp ∧
      (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  have hX' : r / (2 * (γ / 4)) ≤ #X := by
    grw [← hX]
    rw [div_le_div_iff₀ (by positivity) hγ]
    nlinarith [sq_nonneg (r : ℝ)]
  obtain ⟨T, hT, hXT, hcard⟩ := exists_subset_card_add_ge_of_threshold_lt hr h hrank hX'
  refine ⟨T, hT, ?_, hXT⟩
  rw [mul_assoc]
  exact hcard.trans (le_mul_of_one_le_left
    (mul_nonneg (zero_le_one.trans one_le_fewTranslatesConst) (by positivity))
    (one_le_translateFactor γ))

private lemma le_translateFactor_mul (hr : 1 ≤ r) {a : ℝ} (ha : a ≤ translateFactor γ) :
    a ≤ translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp :=
  ha.trans <| (le_mul_of_one_le_right (Nat.cast_nonneg _) one_le_fewTranslatesConst).trans <|
    le_mul_of_one_le_right
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans one_le_fewTranslatesConst))
      (one_le_pow_fewTranslatesExp hr)

private lemma smallRankTranslates_le_translateFactor (hr : r ≤ smallRankBound γ) :
    smallRankTranslates r γ ≤ translateFactor γ :=
  (le_sup (f := fun r ↦ smallRankTranslates r γ) (mem_range.2 (Nat.lt_succ_of_le hr))).trans
    (le_max_right _ _)

private lemma exists_translates_of_small_rank (hγ : 0 < γ) (hr : 1 ≤ r) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) (h : r ≤ smallRankBound γ) :
    ∃ T ⊆ X, #T ≤ translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp ∧
      (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  obtain ⟨T, hT, hcard, hXT⟩ := exists_subset_card_add_ge_of_le_rank hγ hrank hX
  exact ⟨T, hT, le_translateFactor_mul hr
    (mod_cast hcard.trans (smallRankTranslates_le_translateFactor h)), hXT⟩

private lemma exists_translates_of_rank (hγ : 0 < γ) (hr : 1 ≤ r) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) :
    ∃ T ⊆ X, #T ≤ translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp ∧
      (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  obtain h | h := lt_or_ge (fewTranslatesThreshold * Real.log (2 * r) / r) (γ / 4)
  · exact exists_translates_of_large_rank hγ hr hrank hX h
  · exact exists_translates_of_small_rank hγ hr hrank hX (le_smallRankBound hγ hr h)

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

private lemma translateFactor_mul_threshold (γ : ℝ) {r : ℕ} (hr : 1 ≤ r) (n : ℝ) :
    translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp *
      (4 * supsatConst γ * n / r ^ fewTranslatesExp) = γ / 2 * n := by
  have hM := zero_lt_one.trans_le (one_le_translateFactor γ)
  have hC := zero_lt_one.trans_le one_le_fewTranslatesConst
  have hr := zero_lt_one.trans_le (one_le_pow_fewTranslatesExp hr)
  rw [supsatConst]
  field_simp
  ring

private lemma supsatConst_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ supsatConst γ :=
  div_nonneg hγ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (zero_le_one.trans one_le_fewTranslatesConst))

lemma supsatConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < supsatConst γ :=
  div_pos hγ (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_translateFactor γ)))
    (zero_lt_one.trans_le one_le_fewTranslatesConst))

private lemma translateFactor_le_tower {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    translateFactor γ ≤ tower (3 * samplingHeight γ + 4) := by
  refine max_le ((Nat.zero_le _).trans_lt (lt_tower _)) (Finset.sup_le ?_)
  intro r hr
  apply smallRankTranslates_le_tower hγ hγ1
  have h : r ≤ smallRankBound γ := by grind
  rw [smallRankBound, Nat.le_floor_iff (by positivity)] at h
  grw [h]
  gcongr
  norm_num [fewTranslatesThreshold]

/-- A lower bound for `c(γ)` in terms of a tower of twos. -/
lemma le_supsatConst {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    γ / (8 * tower (3 * samplingHeight γ + 4) * fewTranslatesConst) ≤ supsatConst γ := by
  have hM : (0 : ℝ) < translateFactor γ := zero_lt_one.trans_le (one_le_translateFactor γ)
  have hC : 0 < fewTranslatesConst := zero_lt_one.trans_le one_le_fewTranslatesConst
  refine div_le_div_of_nonneg_left hγ.le (by positivity) ?_
  gcongr
  exact translateFactor_le_tower hγ hγ1

lemma supsatConst_le {γ : ℝ} (hγ : 0 < γ) : supsatConst γ ≤ γ / 8 := by
  refine div_le_div_of_nonneg_left hγ.le (by norm_num) ?_
  nlinarith [mul_le_mul (one_le_translateFactor γ) one_le_fewTranslatesConst zero_le_one
    (by linarith [one_le_translateFactor γ])]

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
    0 ≤ 4 * supsatConst γ * n / r ^ fewTranslatesExp :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (supsatConst_nonneg hγ)) hn) (by positivity)

variable {γ δ : ℝ} {d r : ℕ} {X Y : Finset (Fin d → ℤ)}

private lemma exists_lt_card_filter_of_subset (hγ : 0 < γ)
    (hγ' : γ < 1 / 2) (hδ : 0 < δ) (hδγ : δ < γ) (hr : 1 ≤ r) (hX : 40 * (r + 1) ^ 2 / γ ≤ #X)
    (hrob : HasRobustRank δ r X) (hY : #Y < (1 - γ) * (r + 1) * #X) {X' : Finset (Fin d → ℤ)}
    (hX' : X' ⊆ X) (hcard : (1 - δ / 4) * #X ≤ #X') :
    ∃ x ∈ X', 4 * supsatConst γ * #X / r ^ fewTranslatesExp < #{y ∈ X' | y + x ∉ Y} := by
  have hn : (0 : ℝ) ≤ #X := Nat.cast_nonneg _
  obtain ⟨T, hT, hcardT, hXT⟩ := exists_translates_of_rank hγ hr
    (hrob X' hX' (hcard.trans' (by nlinarith)))
    (twenty_mul_div_le hγ hδγ hγ' (by positivity) hX hcard)
  have hlt : translateFactor γ * fewTranslatesConst * r ^ fewTranslatesExp *
      (4 * supsatConst γ * #X / r ^ fewTranslatesExp) < #((X' + T) \ Y) := by
    rw [translateFactor_mul_threshold γ hr]
    exact half_mul_lt_of_bounds hγ hγ' hδ hδγ hn (by simp) hcard hXT hY
      (mod_cast card_le_card_sdiff_add_card)
  obtain ⟨x, hx, hlt⟩ := exists_lt_card_filter (threshold_nonneg hγ.le r hn) hcardT hlt
  exact ⟨x, hT hx, hlt⟩

/-- **Theorem 2.4** (supersaturation), with the constants `supsatConst γ` and
`fewTranslatesExp`. -/
lemma le_card_of_hasRobustRank (hγ : 0 < γ) (hγ' : γ < 1 / 2) (hδ : 0 < δ) (hδγ : δ < γ)
    (hr : 1 ≤ r) (hX : 40 * (r + 1) ^ 2 / γ ≤ #X) (hrob : HasRobustRank δ r X)
    (hmiss : #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) ≤
      supsatConst γ * δ / r ^ fewTranslatesExp * #X ^ 2) :
    (1 - γ) * (r + 1) * #X ≤ #Y := by
  by_contra! hY
  have hn : (0 : ℝ) < #X := hX.trans_lt' (by positivity)
  have hlt := mul_lt_card_pairs_of_forall_subset (Y := Y) hδ (card_pos.1 (mod_cast hn))
    (threshold_nonneg hγ.le r hn.le) fun X' hX' hcard ↦
      exists_lt_card_filter_of_subset hγ hγ' hδ hδγ hr hX hrob hY hX' hcard
  have heq : δ / 4 * #X * (4 * supsatConst γ * #X / r ^ fewTranslatesExp) =
      supsatConst γ * δ / r ^ fewTranslatesExp * #X ^ 2 := by ring
  linarith

end Supersaturation

end CountingDoubling
