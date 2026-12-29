/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Translates.FewTranslates
public import CountingSetsWithGivenDoublingViaDimension.Translates.SamplingConstant
import ContainersForSumsets.Sumset.Containers
import CountingSetsWithGivenDoublingViaDimension.Containers.ApproximateSumset
import CountingSetsWithGivenDoublingViaDimension.FreimanLemma.Basic
import CountingSetsWithGivenDoublingViaDimension.Rank.Robust
import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Dimension
import Mathlib.Tactic.Lemma

/-!
# Containers for full rank sets with small sumset

Theorem 3.1 of the paper: a small family of subsets of a finite set `S` in `Fin d → ℤ` contains
every `k`-subset of `S` of full rank with sumset of size at most `m`, and each member has size at
most `(1 + 5 * γ) * (m - (d - r) * k) / (r + 1)` for some `1 ≤ r ≤ d`.

## Main definitions

* `containersExp`, `containersConst γ`: the constants `C` and `M(γ)` of Theorem 3.1.

## Main statements

* `exists_containers`: Theorem 3.1.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

/-- The exponent of `d` in the bound on the number of containers. -/
@[expose] def containersExp : ℕ := fewTranslatesExp + 2

/-- The constant `M(γ)` in the bound on the number of containers. -/
noncomputable def containersConst (γ : ℝ) : ℝ :=
  2 ^ 17 / (supsatConst γ * γ)

lemma containersConst_nonneg {γ : ℝ} (hγ : 0 < γ) : 0 ≤ containersConst γ := by
  have := supsatConst_pos hγ
  unfold containersConst
  positivity

private lemma fewTranslatesConst_le : fewTranslatesConst ≤ 2 ^ 1024 := by
  rw [fewTranslatesConst]
  grw [(by norm_num : (12 : ℝ) ≤ 2 ^ 4), (by norm_num : (28 : ℝ) ≤ 2 ^ 5)]
  rw [← pow_mul, ← pow_add]

private lemma containersConst_le_mul_tower {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    containersConst γ ≤ 2 ^ 1044 * γ⁻¹ ^ 2 * tower (3 * samplingHeight γ + 4) := by
  have hlow := le_supsatConst hγ hγ1
  set T := tower (3 * samplingHeight γ + 4)
  have hT : (0 : ℝ) < T := mod_cast (Nat.zero_le _).trans_lt (lt_tower _)
  have hC : 0 < fewTranslatesConst := by
    rw [fewTranslatesConst]
    positivity
  calc containersConst γ ≤ 2 ^ 17 / (γ / (8 * T * fewTranslatesConst) * γ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right hlow hγ.le)
    _ = 2 ^ 20 * fewTranslatesConst * γ⁻¹ ^ 2 * T := by
        field_simp
        ring
    _ ≤ 2 ^ 20 * 2 ^ 1024 * γ⁻¹ ^ 2 * T := by grw [fewTranslatesConst_le]
    _ = 2 ^ 1044 * γ⁻¹ ^ 2 * T := by rw [← pow_add]

/-- An upper bound for `M(γ)` in terms of a tower of twos. -/
lemma containersConst_le_tower {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    containersConst γ ≤ tower (3 * samplingHeight γ + 5) := by
  have hbig : 2 ^ 1044 * γ⁻¹ ^ 2 ≤ (tower (3 * samplingHeight γ + 4) : ℝ) :=
    (pow_mul_pow_le_samplingHeight hγ hγ1 (by norm_num) (by norm_num)).trans
      (mod_cast (lt_tower _).le.trans (tower_mono (by grind)))
  grw [containersConst_le_mul_tower hγ hγ1, hbig, ← sq]
  grw [pow_le_pow_right₀ (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt (lt_tower _)))
    (by norm_num : 2 ≤ 16)]
  exact_mod_cast tower_succ_pow_le (h := 3 * samplingHeight γ + 3) (by grind)

/-- The square of the parameter `ε` with which the containers for sumsets are applied. -/
private noncomputable def epsSq (γ σ : ℝ) (d : ℕ) : ℝ :=
  supsatConst γ * γ / (2 * σ * d ^ containersExp)

/-- The parameter `δ` of the robust subsets of the containers. -/
private noncomputable def robustDelta (γ σ : ℝ) (d : ℕ) : ℝ :=
  γ / (σ * d ^ 2)

private lemma epsSq_pos {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {d : ℕ} (hd : 1 ≤ d) :
    0 < epsSq γ σ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos (mul_pos (supsatConst_pos hγ) hγ) (by positivity)

private lemma epsSq_lt {γ σ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8) (hσ : 1 ≤ σ)
    {d : ℕ} (hd : 1 ≤ d) : epsSq γ σ d < 1 / 16 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ σ * (d : ℝ) ^ containersExp :=
    one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hd')
  have hc := supsatConst_le hγ
  rw [epsSq, div_lt_iff₀ (by positivity)]
  nlinarith [mul_le_mul hc hγ'.le hγ.le (by positivity : (0 : ℝ) ≤ γ / 8)]

private lemma robustDelta_pos {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {d : ℕ} (hd : 1 ≤ d) :
    0 < robustDelta γ σ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_pos hγ (by positivity)

private lemma robustDelta_mul_le {γ σ : ℝ} (hγ : 0 < γ) (hσ : 3 / 2 ≤ σ) {d : ℕ} (hd : 1 ≤ d) :
    robustDelta γ σ d * d ≤ γ * (2 / 3) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : (d : ℝ) ≤ 2 / 3 * (σ * d ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hσ (sq_nonneg (d : ℝ))]
  rw [robustDelta, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hγ.le]

private lemma robustDelta_lt {γ σ : ℝ} (hγ : 0 < γ) (hσ : 3 / 2 ≤ σ) {d : ℕ} (hd : 1 ≤ d) :
    robustDelta γ σ d < γ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h := robustDelta_mul_le hγ hσ hd
  have hδ : 0 < robustDelta γ σ d := robustDelta_pos hγ (by linarith) hd
  nlinarith [mul_le_mul_of_nonneg_left hd' hδ.le]

private lemma robustDelta_mul_mul {γ σ : ℝ} (hσ : 0 < σ) {d : ℕ} (hd : 1 ≤ d) :
    robustDelta γ σ d * d * σ = γ / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [robustDelta]
  field_simp

private lemma two_mul_epsSq_eq {γ σ : ℝ} (hγ : 0 < γ) {d : ℕ} (hd : (0 : ℝ) < d) :
    2 * epsSq γ σ d = supsatConst γ * robustDelta γ σ d / d ^ fewTranslatesExp := by
  have hc := supsatConst_pos hγ
  rw [epsSq, robustDelta, containersExp, pow_add]
  field_simp

private lemma two_mul_epsSq_le {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {d r : ℕ}
    (hr : 1 ≤ r) (hrd : r ≤ d) :
    2 * epsSq γ σ d ≤ supsatConst γ * robustDelta γ σ d / r ^ fewTranslatesExp := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hδ := robustDelta_pos hγ hσ (hr.trans hrd)
  have hc := supsatConst_pos hγ
  rw [two_mul_epsSq_eq hγ (hr'.trans_le (by exact_mod_cast hrd))]
  gcongr

private lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √(L ^ 3) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]
  norm_num

private lemma sqrt_div_pow_three_mul {m k : ℕ} (hk : (0 : ℝ) < k) (L : ℝ) :
    √((m / k : ℝ) ^ 3 * k * L ^ 3) = m / k * (√m * √(L ^ 3)) := by
  rw [(by field_simp : (m / k : ℝ) ^ 3 * k * L ^ 3 = (m / k) ^ 2 * (m * L ^ 3)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (Nat.cast_nonneg m)]

private lemma exponent_eq {γ : ℝ} (hγ : 0 < γ) {m d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k)
    {L : ℝ} (hL : 0 ≤ L) :
    2 ^ 16 / epsSq γ (m / k) d * √m * L ^ (3 / 2 : ℝ) =
      containersConst γ * d ^ containersExp * √((m / k : ℝ) ^ 3 * k * L ^ 3) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc := supsatConst_pos hγ
  rw [rpow_three_halves hL, sqrt_div_pow_three_mul hk', epsSq, containersConst]
  field_simp

private lemma le_card_of_bound {d k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) : (640 : ℝ) ≤ k := by
  grw [← hk]
  rw [le_div_iff₀ hγ]
  nlinarith [sq_nonneg (d : ℝ), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

private lemma doubling_sq_le {σ k L m : ℝ} (hk : 8 ≤ k) (hσ : 1 ≤ σ) (hm : m = σ * k)
    (hσL : σ ^ 2 ≤ L) (hL : L ≤ √m) : σ ^ 2 ≤ k / 2 := by
  have hL0 : 0 ≤ L := (sq_nonneg σ).trans hσL
  have hLm : L ^ 2 ≤ σ * k := by
    grw [hL]
    rw [hm, Real.sq_sqrt (by nlinarith)]
  have h4 : σ ^ 4 ≤ σ * k := by linarith [pow_le_pow_left₀ (sq_nonneg σ) hσL 2]
  have h3 : σ ^ 3 ≤ k := le_of_mul_le_mul_left (by linarith) (by linarith : (0 : ℝ) < σ)
  rcases le_or_gt 2 σ with h2 | h2
  · nlinarith [sq_nonneg σ]
  · nlinarith

private lemma dims_of_card_eq {m d k : ℕ} (hk : 2 ≤ k) {B : Finset (Fin d → ℤ)} (hB : #B = k)
    (hBB : #(B + B) ≤ m) (hrank : rank B = d) :
    1 ≤ d ∧ d + 1 ≤ k ∧ (d + 1) * k ≤ m + (d + 1).choose 2 := by
  have hdk := rank_add_one_le_card (X := B) (card_pos.1 (by grind))
  have hF := add_one_mul_card_le_of_le_rank hrank.ge
  exact ⟨hrank ▸ one_le_rank (hB ▸ hk), by grind, by grind⟩

private lemma one_le_dim_and_le_doubling {m d k : ℕ} {γ L : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    (hσt : (m / k : ℝ) ^ 2 ≤ L) (htm : L ≤ √m) (hk : 80 * (d + 1) ^ 2 / γ ≤ k)
    {B : Finset (Fin d → ℤ)} (hB : #B = k) (hBB : #(B + B) ≤ m) (hrank : rank B = d) :
    1 ≤ d ∧ 3 / 2 ≤ (m / k : ℝ) ∧ d ≤ (m / k : ℝ) := by
  have hk640 := le_card_of_bound hγ hγ' hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hd, hdk, hF⟩ := dims_of_card_eq (by exact_mod_cast (by linarith : (2 : ℝ) ≤ k)) hB hBB
    hrank
  have h3 : (3 * k : ℝ) ≤ 2 * m := by exact_mod_cast three_mul_le_two_mul hd hdk hF
  have hσ : 3 / 2 ≤ (m / k : ℝ) := by
    rw [le_div_iff₀ hk0]
    linarith
  exact ⟨hd, hσ, dim_le_doubling hdk hF
    (doubling_sq_le (by linarith) (by linarith) (by field_simp) hσt htm)⟩

private lemma lt_card_mul_log {m k : ℕ} {x L : ℝ} (hk : (0 : ℝ) < k) (hσ : 3 / 2 ≤ (m / k : ℝ))
    (hL : (m / k : ℝ) ^ 2 ≤ L) (hx : k ≤ x) : m < x * L := by
  have hL0 : 0 ≤ L := (sq_nonneg _).trans hL
  grw [← hx, ← hL]
  rw [(by field_simp : (k : ℝ) * (m / k) ^ 2 = m / k * m)]
  have hm : (0 : ℝ) < m := by
    rw [le_div_iff₀ hk] at hσ
    linarith
  nlinarith

private lemma hasRobustRank_one {d : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 2) {X : Finset (Fin d → ℤ)}
    (hX : (4 : ℝ) ≤ #X) : HasRobustRank δ 1 X := by
  intro X' _ hcard
  apply one_le_rank
  exact_mod_cast (by nlinarith : (2 : ℝ) ≤ #X')

private lemma forty_mul_div_le {γ k x : ℝ} {d : ℕ} (hγ : 0 < γ) (hd : 1 ≤ d)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) (hkx : k ≤ x) : 40 * (1 + 1) ^ 2 / γ ≤ x := by
  grw [← hkx, ← hk, ← hd]
  gcongr <;> norm_num

private lemma epsSq_mul_le {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    epsSq γ σ d * x ^ 2 ≤ supsatConst γ * robustDelta γ σ d * x ^ 2 := by
  have h := two_mul_epsSq_le hγ hσ le_rfl hd
  rw [Nat.cast_one, one_pow, div_one] at h
  gcongr
  linarith [epsSq_pos hγ hσ hd]

private lemma le_of_one_sub_mul_le {γ x y m : ℝ} (hγ' : γ < 1 / 8) (hx : 0 ≤ x)
    (h : (1 - γ) * (1 + 1) * x ≤ y) (hy : y ≤ m) : x ≤ m := by
  nlinarith

private lemma card_container_le {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8) {m d k : ℕ}
    (hd : 1 ≤ d) (hσ : 3 / 2 ≤ (m / k : ℝ)) (hk : 80 * (d + 1) ^ 2 / γ ≤ k)
    {X Y : Finset (Fin d → ℤ)} (hkX : k ≤ #X) (hY : #Y ≤ m)
    (hmiss : #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) ≤ epsSq γ (m / k) d * #X ^ 2) :
    #X ≤ m := by
  have hσ0 : 0 < (m / k : ℝ) := by linarith
  have hδγ := robustDelta_lt hγ hσ hd
  have hkX' : (k : ℝ) ≤ #X := by exact_mod_cast hkX
  have h := le_card_of_hasRobustRank hγ (by linarith) (robustDelta_pos hγ hσ0 hd) hδγ le_rfl
    (by simpa using forty_mul_div_le hγ hd hk hkX')
    (hasRobustRank_one (by linarith) (by linarith [le_card_of_bound hγ hγ' hk]))
    (by simpa using hmiss.trans (epsSq_mul_le hγ hσ0 hd _))
  rw [Nat.cast_one] at h
  exact_mod_cast le_of_one_sub_mul_le (m := (m : ℝ)) hγ' (Nat.cast_nonneg _) h (mod_cast hY)

private lemma card_filter_missing_le {d : ℕ} {X X' Y : Finset (Fin d → ℤ)} (hX' : X' ⊆ X) :
    #((X' ×ˢ X').filter fun (a, b) ↦ a + b ∉ Y ∩ (X' + X')) ≤
      #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) := by
  apply card_le_card
  rintro ⟨a, b⟩ hp
  simp only [mem_filter, mem_product, mem_inter, not_and] at hp ⊢
  obtain ⟨⟨ha, hb⟩, hY⟩ := hp
  exact ⟨⟨hX' ha, hX' hb⟩, fun h ↦ hY h (add_mem_add ha hb)⟩

private lemma sq_le_two_mul_sq {a x x' : ℝ} (ha : a ≤ 1 / 12) (hx : 0 ≤ x)
    (h : (1 - a) * x ≤ x') : x ^ 2 ≤ 2 * x' ^ 2 := by
  have h1 : 11 / 12 * x ≤ x' := by nlinarith
  nlinarith

private lemma missing_robust_le {γ σ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    (hσ : 3 / 2 ≤ σ) {d : ℕ} (hd : 1 ≤ d) {X X' Y : Finset (Fin d → ℤ)} (hX' : X' ⊆ X)
    (hcard : (1 - robustDelta γ σ d * d) * #X ≤ #X') (hr : 1 ≤ rank X') (hrd : rank X' ≤ d)
    (hmiss : #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) ≤ epsSq γ σ d * #X ^ 2) :
    #((X' ×ˢ X').filter fun (a, b) ↦ a + b ∉ Y ∩ (X' + X')) ≤
      supsatConst γ * robustDelta γ σ d / rank X' ^ fewTranslatesExp * #X' ^ 2 := by
  have hσ0 : 0 < σ := by linarith
  have h2 : (#X : ℝ) ^ 2 ≤ 2 * #X' ^ 2 :=
    sq_le_two_mul_sq (by linarith [robustDelta_mul_le hγ hσ hd]) (Nat.cast_nonneg _) hcard
  grw [card_filter_missing_le hX']
  linarith [mul_le_mul_of_nonneg_left h2 (epsSq_pos hγ hσ0 hd).le,
    mul_le_mul_of_nonneg_right (two_mul_epsSq_le hγ hσ0 hr hrd) (sq_nonneg (#X' : ℝ))]

private lemma le_sub_mul_and_le_one_add_mul {γ m k d r : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    (hr : 1 ≤ r) (hrd : r ≤ d) (hdσ : d ≤ m / k) :
    k ≤ m - (d - r) * k ∧ m - (1 - γ / d) * (d - r) * k ≤ (1 + γ) * (m - (d - r) * k) := by
  have hN : k ≤ m - (d - r) * k := by nlinarith [(le_div_iff₀ hk).1 hdσ]
  have h1 : γ / d * (d - r) ≤ γ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact ⟨hN, by nlinarith [mul_le_mul_of_nonneg_right h1 hk.le, mul_le_mul_of_nonneg_left hN hγ.le]⟩

private lemma card_le_of_bounds {γ m k d r x x' y : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    (hk : 0 < k) (hr : 1 ≤ r) (hrd : r ≤ d) (hdσ : d ≤ m / k) (hxx' : (1 - γ) * x ≤ x')
    (hx'y : (1 - γ) * (r + 1) * x' ≤ y) (hy : y ≤ m - (1 - γ / d) * (d - r) * k) :
    x ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1)) := by
  obtain ⟨hN, h2⟩ := le_sub_mul_and_le_one_add_mul hγ hk hr hrd hdσ
  have h3 : 1 + γ ≤ (1 - γ) ^ 2 * (1 + 5 * γ) := by
    nlinarith [pow_pos hγ 3, mul_pos hγ (sub_pos.2 hγ')]
  have h4 : (1 - γ) ^ 2 * (x * (r + 1)) ≤ (1 - γ) ^ 2 * ((1 + 5 * γ) * (m - (d - r) * k)) := by
    linarith [mul_le_mul_of_nonneg_left hxx'
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ) (by linarith : (0 : ℝ) ≤ r + 1)),
      mul_le_mul_of_nonneg_right h3 (hk.le.trans hN)]
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_left h4 (by nlinarith)

private lemma exists_robust_subset_of_rank_eq {γ σ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    (hσ : 3 / 2 ≤ σ) {d : ℕ} (hd : 1 ≤ d) {X : Finset (Fin d → ℤ)} (hXrank : rank X = d)
    (hX : (640 : ℝ) ≤ #X) :
    ∃ X' ⊆ X, HasRobustRank (robustDelta γ σ d) (rank X') X' ∧
      (1 - robustDelta γ σ d * d) * #X ≤ #X' ∧ (1 - γ) * #X ≤ #X' ∧ 1 ≤ rank X' ∧
      rank X' ≤ d := by
  obtain ⟨X', hX', hrob, hcard⟩ :=
    exists_robust_subset X (robustDelta_pos (σ := σ) hγ (by linarith) hd).le
  rw [hXrank] at hcard
  have hXX' : (1 - γ) * #X ≤ #X' := by nlinarith [robustDelta_mul_le hγ hσ hd]
  exact ⟨X', hX', hrob, hcard, hXX', one_le_rank (by exact_mod_cast (by nlinarith : (2 : ℝ) ≤ #X')),
    (rank_mono hX').trans hXrank.le⟩

private lemma exists_card_container_le {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8) {m d k : ℕ}
    (hd : 1 ≤ d) (hσ : 3 / 2 ≤ (m / k : ℝ)) (hdσ : d ≤ (m / k : ℝ))
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) {X Y B : Finset (Fin d → ℤ)}
    (hB : #B = k) (hBB : #(B + B) ≤ m) (hBrank : rank B = d) (hBX : B ⊆ X) (hYB : Y ⊆ B + B)
    (hY : #Y ≤ m)
    (hmiss : #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ Y) ≤ epsSq γ (m / k) d * #X ^ 2) :
    ∃ r ∈ Icc 1 d, #X ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1)) := by
  have hσ0 : 0 < (m / k : ℝ) := by linarith
  have hkX : k ≤ #X := hB.ge.trans (card_le_card hBX)
  have hXrank : rank X = d :=
    le_antisymm (by simpa using rank_le_card_index X) (hBrank.ge.trans (rank_mono hBX))
  have hk640 := le_card_of_bound hγ hγ' hk
  obtain ⟨X', hX', hrob, hcard, hXX', hr, hrd⟩ := exists_robust_subset_of_rank_eq hγ hγ' hσ hd
    hXrank (by linarith [(mod_cast hkX : (k : ℝ) ≤ #X)])
  obtain ⟨h1, h2⟩ := card_inter_add_bounds (robustDelta_pos hγ hσ0 hd)
    (by linarith [robustDelta_mul_le hγ hσ hd]) (robustDelta_lt hγ hσ hd) hγ
    (by linarith) hk (card_container_le hγ hγ' hd hσ hk hkX hY hmiss) hB hBB hBrank hBX hYB
    hX' hcard hrob (missing_robust_le hγ hγ' hσ hd hX' hcard hr hrd hmiss)
  rw [robustDelta_mul_mul hσ0 hd] at h2
  exact ⟨rank X', mem_Icc.2 ⟨hr, hrd⟩, card_le_of_bounds hγ hγ' (by linarith)
    (by exact_mod_cast hr) (by exact_mod_cast hrd) hdσ hXX' h1 h2⟩

private lemma exists_pairs_card_le_exp {m d k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    {S : Finset (Fin d → ℤ)} (hσt : (m / k : ℝ) ^ 2 ≤ log #S) (hk : 0 < k) (hd : 1 ≤ d)
    (hσ : 3 / 2 ≤ (m / k : ℝ)) :
    ∃ 𝒜 : Finset (Finset (Fin d → ℤ) × Finset (Fin d → ℤ)),
      #𝒜 ≤ exp (containersConst γ * d ^ containersExp * √((m / k : ℝ) ^ 3 * k * log #S ^ 3)) ∧
      (∀ X T, (X, T) ∈ 𝒜 → X ⊆ S ∧ #T ≤ m ∧ (k ≤ #X →
        #((X ×ˢ X).filter fun (a, b) ↦ a + b ∉ T) ≤ epsSq γ (m / k) d * #X ^ 2)) ∧
      ∀ J ⊆ S, ∀ I : Finset (Fin d → ℤ), J + J ⊆ I → #I ≤ m →
        ∃ X T, (X, T) ∈ 𝒜 ∧ T ⊆ I ∧ J ⊆ X := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he := epsSq_pos hγ (by linarith : 0 < (m / k : ℝ)) hd
  have hε : √(epsSq γ (m / k) d) < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [epsSq_lt hγ hγ' (by linarith : 1 ≤ (m / k : ℝ)) hd]
  obtain ⟨𝒜, hcard, hprop, hcover⟩ :=
    SumsetContainers.exists_family_card_le_exp_forall_exists_subset m S (Real.sqrt_pos.2 he) hε
  simp only [Real.sq_sqrt he.le] at hcard hprop
  rw [exponent_eq hγ hd hk ((sq_nonneg _).trans hσt)] at hcard
  refine ⟨𝒜, hcard, ?_, hcover⟩
  intro X T hXT
  obtain ⟨hX, -, hT, hmiss⟩ := hprop X T hXT
  refine ⟨hX, hT, ?_⟩
  intro hkX
  exact hmiss.resolve_left (not_le.2 (lt_card_mul_log hk' hσ hσt (by exact_mod_cast hkX)))

private lemma exists_containers_of_doubling {m d k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    {S : Finset (Fin d → ℤ)} (hσt : (m / k : ℝ) ^ 2 ≤ log #S)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) (hd : 1 ≤ d) (hσ : 3 / 2 ≤ (m / k : ℝ))
    (hdσ : d ≤ (m / k : ℝ)) :
    ∃ 𝒳 : Finset (Finset (Fin d → ℤ)),
      #𝒳 ≤ exp (containersConst γ * d ^ containersExp * √((m / k : ℝ) ^ 3 * k * log #S ^ 3)) ∧
      (∀ X ∈ 𝒳, X ⊆ S) ∧
      (∀ B ⊆ S, #B = k → #(B + B) ≤ m → rank B = d → ∃ X ∈ 𝒳, B ⊆ X) ∧
      ∀ X ∈ 𝒳, ∃ r ∈ Icc 1 d, #X ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1)) := by
  classical
  have hk0 : 0 < k := by exact_mod_cast (by linarith [le_card_of_bound hγ hγ' hk] : (0 : ℝ) < k)
  obtain ⟨𝒜, hcard, hprop, hcover⟩ := exists_pairs_card_le_exp hγ hγ' hσt hk0 hd hσ
  refine ⟨(𝒜.filter fun (X, T) ↦ ∃ B ⊆ S, #B = k ∧ #(B + B) ≤ m ∧ rank B = d ∧ B ⊆ X ∧
    T ⊆ B + B).image Prod.fst, ?_, ?_, ?_, ?_⟩
  · grw [card_image_le, card_filter_le]
    exact hcard
  · intro X hX
    obtain ⟨⟨X, T⟩, hXT, rfl⟩ := mem_image.1 hX
    obtain ⟨hXT, -⟩ := mem_filter.1 hXT
    obtain ⟨hXS, -⟩ := hprop X T hXT
    exact hXS
  · intro B hBS hB hBB hr
    obtain ⟨X, T, hXT, hTB, hBX⟩ := hcover B hBS (B + B) subset_rfl hBB
    exact ⟨X, mem_image.2 ⟨(X, T), mem_filter.2 ⟨hXT, B, hBS, hB, hBB, hr, hBX, hTB⟩, rfl⟩, hBX⟩
  · intro X hX
    obtain ⟨⟨X, T⟩, hXT, rfl⟩ := mem_image.1 hX
    obtain ⟨hXT, B, -, hB, hBB, hr, hBX, hTB⟩ := mem_filter.1 hXT
    obtain ⟨-, hT, hmiss⟩ := hprop X T hXT
    exact exists_card_container_le hγ hγ' hd hσ hdσ hk hB hBB hr hBX hTB hT
      (hmiss (hB.ge.trans (card_le_card hBX)))

/-- **Theorem 3.1** (containers), with `σ = m / k` and `t = #S`. -/
lemma exists_containers {m d k : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 8)
    {S : Finset (Fin d → ℤ)} (hσt : (m / k : ℝ) ^ 2 ≤ log #S) (htm : log #S ≤ √m)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) :
    ∃ 𝒳 : Finset (Finset (Fin d → ℤ)),
      #𝒳 ≤ exp (containersConst γ * d ^ containersExp * √((m / k : ℝ) ^ 3 * k * log #S ^ 3)) ∧
      (∀ X ∈ 𝒳, X ⊆ S) ∧
      (∀ B ⊆ S, #B = k → #(B + B) ≤ m → rank B = d → ∃ X ∈ 𝒳, B ⊆ X) ∧
      ∀ X ∈ 𝒳, ∃ r ∈ Icc 1 d, #X ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1)) := by
  by_cases hex : ∃ B ⊆ S, #B = k ∧ #(B + B) ≤ m ∧ rank B = d
  · obtain ⟨B, -, hB, hBB, hr⟩ := hex
    obtain ⟨hd, hσ, hdσ⟩ := one_le_dim_and_le_doubling hγ hγ' hσt htm hk hB hBB hr
    exact exists_containers_of_doubling hγ hγ' hσt hk hd hσ hdσ
  · exact ⟨∅, by simpa using exp_nonneg _, by simp,
      fun B hBS hB hBB hr ↦ (hex ⟨B, hBS, hB, hBB, hr⟩).elim, by simp⟩

end CountingDoubling
