/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Count.ErrorTerm
public import CountingSetsWithGivenDoublingViaDimension.Count.FullRankSets
import CountingSetsWithGivenDoublingViaDimension.Count.AllowedDimensions
import CountingSetsWithGivenDoublingViaDimension.SumsetFamily.Choose
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The upper bound for the count

The upper bound of Theorem 1.1 of the paper, through Lemma 2.3, which bounds the size of
`boxFamily (boxSize k m) d k m` for `m ≤ k ^ (1 + alpha)` and an allowed dimension `d`. For large
`k`, namely `k ≥ 2 ^ 1536`, the bound comes from the containers of Theorem 3.1 and the binomial
estimates of Appendix A. For the remaining `k` every `k`-subset of the box is counted.

## Main statements

* `card_boxFamily_le`: Lemma 2.3.
* `card_sumsetFamily_le`: the upper bound of Theorem 1.1.
-/

public section

open Finset Real
open scoped Pointwise

namespace CountingDoubling

variable {n k m d : ℕ}

/-! ### The exponent in Freiman's theorem -/

private lemma two_le_max_doubling : 2 ≤ max 2 (m / k : ℝ) :=
  le_max_left _ _

private lemma max_doubling_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    max 2 (m / k : ℝ) ≤ 2 * (k : ℝ) ^ alpha :=
  max_le (by linarith [one_le_rpow_alpha hk])
    (by linarith [one_le_rpow_alpha hk, doubling_le_rpow_alpha hk hm])

private lemma changExponent_max_doubling_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    changExponent (max 2 (m / k : ℝ)) ≤ 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 := by
  grw [changExponent_le two_le_max_doubling, max_doubling_le hk hm]

/-! ### The size of the box -/

private lemma one_le_exp_mul (hk : 1 ≤ k) : 1 ≤ exp (changExponent (max 2 (m / k : ℝ))) * k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_exp ((sq_nonneg _).trans (sq_le_changExponent two_le_max_doubling))) (mod_cast hk)

private lemma exp_mul_le_two_mul_boxSize_add_one (k m : ℕ) :
    exp (changExponent (max 2 (m / k : ℝ))) * k ≤ 2 * boxSize k m + 1 := by
  have h := Nat.lt_floor_add_one (exp (changExponent (max 2 (m / k : ℝ))) * k)
  rw [boxSize]
  linarith [Nat.cast_nonneg (α := ℝ) ⌊exp (changExponent (max 2 (m / k : ℝ))) * k⌋₊]

private lemma two_mul_boxSize_add_one_le (hk : 1 ≤ k) :
    2 * boxSize k m + 1 ≤ 3 * (exp (changExponent (max 2 (m / k : ℝ))) * k) := by
  have h := one_le_exp_mul (m := m) hk
  rw [boxSize]
  linarith [Nat.floor_le (zero_le_one.trans h)]

private lemma sq_le_log_boxSize (hk : 1 ≤ k) :
    (m / k : ℝ) ^ 2 ≤ log (2 * boxSize k m + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  calc (m / k : ℝ) ^ 2 ≤ max 2 (m / k : ℝ) ^ 2 := by gcongr; exact le_max_right _ _
    _ ≤ changExponent (max 2 (m / k : ℝ)) := sq_le_changExponent two_le_max_doubling
    _ ≤ changExponent (max 2 (m / k : ℝ)) + log k := by linarith [log_nonneg hk1]
    _ = log (exp (changExponent (max 2 (m / k : ℝ))) * k) := by
      rw [log_mul (exp_pos _).ne' hk0.ne', log_exp]
    _ ≤ log (2 * boxSize k m + 1) :=
      log_le_log (by positivity) (exp_mul_le_two_mul_boxSize_add_one k m)

private lemma log_boxSize_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    log (2 * boxSize k m + 1) ≤ 2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc log (2 * boxSize k m + 1)
    _ ≤ log (3 * (exp (changExponent (max 2 (m / k : ℝ))) * k)) :=
      log_le_log (by positivity) (two_mul_boxSize_add_one_le hk)
    _ = log 3 + changExponent (max 2 (m / k : ℝ)) + log k := by
      rw [log_mul (by norm_num) (by positivity), log_mul (exp_pos _).ne' hk0.ne', log_exp,
        add_assoc]
    _ ≤ 2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k := by
      linarith [changExponent_max_doubling_le hk hm]

private lemma log_card_box (s d : ℕ) : log #(box s d) = d * log (2 * s + 1) := by
  rw [card_box]
  push_cast
  rw [log_pow]

private lemma sq_le_log_card_box (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (m / k : ℝ) ^ 2 ≤ log #(box (boxSize k m) d) := by
  have h := sq_le_log_boxSize (m := m) hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [log_card_box]
  nlinarith [sq_nonneg (m / k : ℝ)]

private lemma log_card_box_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) : log #(box (boxSize k m) d) ≤ logBoxBound k := by
  rw [log_card_box, logBoxBound]
  exact mul_le_mul (dim_le_two_mul_rpow_alpha hm hd) (log_boxSize_le hk hm)
    ((sq_nonneg _).trans (sq_le_log_boxSize (m := m) hk)) (by positivity)

/-! ### Small `k`: all subsets of the box -/

private lemma card_boxFamily_le_pow (s d k m : ℕ) :
    #(boxFamily s d k m) ≤ (2 * s + 1) ^ (d * k) := by
  have h : boxFamily s d k m ⊆ (box s d).powersetCard k := by
    intro B hB
    obtain ⟨hBs, hBk, -⟩ := mem_boxFamily.1 hB
    exact mem_powersetCard.2 ⟨hBs, hBk⟩
  grw [h, card_powersetCard, Nat.choose_le_pow]
  rw [card_box, pow_mul]

private lemma two_mul_boxSize_add_one_le_exp (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    2 * boxSize k m + 1 ≤ 2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1 := by
  grw [boxSize, Nat.floor_le (zero_le_one.trans (one_le_exp_mul hk)),
    changExponent_max_doubling_le hk hm]

private lemma two_rpow_crudeError (k : ℕ) : (2 : ℝ) ^ (crudeError k * k) =
    (2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1) ^ (k * k) := by
  rw [crudeError, mul_right_comm, mul_comm, rpow_mul (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity), ← Nat.cast_mul, rpow_natCast]

private lemma card_boxFamily_le_crude (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) :
    #(boxFamily (boxSize k m) d k m) ≤ (2 : ℝ) ^ (crudeError k * k) := by
  have hdk : d * k ≤ k * k := Nat.mul_le_mul_right k (by grind [mem_dims.1 hd])
  rw [two_rpow_crudeError]
  grw [card_boxFamily_le_pow]
  push_cast
  grw [two_mul_boxSize_add_one_le_exp hk hm]
  exact pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hdk

/-! ### Large `k`: containers -/

private lemma sq_rpow_alpha_le (hk : 1 ≤ k) {γ : ℝ} (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    ((k : ℝ) ^ alpha) ^ 2 ≤ γ * k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  calc ((k : ℝ) ^ alpha) ^ 2 = (k : ℝ) ^ (alpha * 2) := by
        rw [← rpow_natCast, ← rpow_mul hk0.le]; norm_num
    _ ≤ (k : ℝ) ^ (-(1 / 4) + 1 : ℝ) :=
      rpow_le_rpow_of_exponent_le hk1 (by rw [alpha]; norm_num)
    _ = (k : ℝ) ^ (-(1 / 4) : ℝ) * k := by rw [rpow_add hk0, rpow_one]
    _ ≤ γ * k := mul_le_mul_of_nonneg_right hγ hk0.le

private lemma one_le_sq_mul (hk : 1 ≤ k) {γ : ℝ} (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    1 ≤ γ ^ 2 * k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h0 : 0 ≤ (k : ℝ) ^ (-(1 / 4) : ℝ) := rpow_nonneg hk0.le _
  calc (1 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := one_le_rpow hk1 (by norm_num)
    _ = ((k : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 * k := by
      rw [← rpow_natCast, ← rpow_mul hk0.le, ← rpow_add_one hk0.ne']; norm_num
    _ ≤ γ ^ 2 * k := by gcongr

private lemma inv_le_rpow (hk : 1 ≤ k) {γ : ℝ} (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    1 / γ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  grw [← hγ]
  rw [rpow_neg hk0.le, one_div, inv_inv]

private lemma eighty_mul_div_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ}
    (h : 80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) : 80 * (d + 1) ^ 2 / γ ≤ k := by
  rw [div_eq_mul_one_div]
  grw [inv_le_rpow hk hγ, dim_le_two_mul_rpow_alpha hm hd]
  exact h

private lemma doubling_cube_mul_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) :
    (m / k : ℝ) ^ 3 * k * log #(box (boxSize k m) d) ^ 3 ≤
      (k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3 := by
  have hlog0 : 0 ≤ log (#(box (boxSize k m) d) : ℝ) := log_natCast_nonneg _
  have hpow : (k : ℝ) ^ (3 * alpha) = ((k : ℝ) ^ alpha) ^ 3 := by
    rw [mul_comm, rpow_mul (Nat.cast_nonneg k), rpow_ofNat]
  grw [hpow, doubling_le_rpow_alpha hk hm, log_card_box_le hk hm hd]

private lemma containers_exponent_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) {M : ℝ}
    (h : (2 * (k : ℝ) ^ alpha) ^ containersExp *
      √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤ (k : ℝ) ^ (13 / 16 : ℝ))
    (hM : M ≤ (k : ℝ) ^ (1 / 16 : ℝ)) :
    M * d ^ containersExp * √((m / k : ℝ) ^ 3 * k * log #(box (boxSize k m) d) ^ 3) ≤
      (k : ℝ) ^ (7 / 8 : ℝ) := by
  grw [hM, dim_le_two_mul_rpow_alpha hm hd, doubling_cube_mul_le hk hm hd, mul_assoc, h,
    ← rpow_add (by exact_mod_cast hk)]
  norm_num

private lemma one_le_log_inv_mul_log_two {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 9) :
    1 ≤ log (1 / γ) * log 2 := by
  have h9 : (2 : ℝ) ≤ log 9 := by
    rw [le_log_iff_exp_le (by norm_num), (by norm_num : (2 : ℝ) = 1 + 1), exp_add]
    nlinarith [exp_one_lt_d9, exp_one_gt_d9]
  have hlog : log 9 ≤ log (1 / γ) :=
    log_le_log (by norm_num) (by rw [le_div_iff₀ hγ0]; linarith)
  nlinarith [log_two_gt_d9]

private lemma sub_one_mul_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    (d - 1 : ℕ) * (2 * (k : ℝ) ^ alpha) ≤ log 2 * (4 * γ * log (1 / γ) * k) := by
  have h : (d - 1 : ℕ) * (2 * (k : ℝ) ^ alpha) ≤ 4 * ((k : ℝ) ^ alpha) ^ 2 := by
    grw [Nat.sub_le d 1, dim_le_two_mul_rpow_alpha hm hd]
    linarith
  nlinarith [(by positivity : 0 ≤ γ * k), sq_rpow_alpha_le hk hγ,
    one_le_log_inv_mul_log_two hγ0 hγ9]

private lemma two_mul_doubling_pow_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    (2 * (m / k : ℝ)) ^ (d - 1) ≤ 2 ^ (4 * γ * log (1 / γ) * k) := by
  have hbase : 2 * (m / k : ℝ) ≤ exp (2 * (k : ℝ) ^ alpha) := by
    linarith [add_one_le_exp (2 * (k : ℝ) ^ alpha), one_le_rpow_alpha hk,
      doubling_le_rpow_alpha hk hm]
  grw [hbase]
  rw [← exp_natCast_mul, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact exp_le_exp.2 (sub_one_mul_le hk hm hd hγ0 hγ9 hγ)

private lemma two_rpow_fineError (hk : 1 ≤ k) :
    (2 : ℝ) ^ (fineError k * k) = exp ((k : ℝ) ^ (7 / 8 : ℝ)) *
      2 ^ (30 * gammaSeq k * log (1 / gammaSeq k) * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have h78 : (k : ℝ) ^ (7 / 8 : ℝ) = log 2 * ((k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 * k) := by
    rw [(by norm_num : (7 / 8 : ℝ) = -(1 / 8) + 1), rpow_add_one hk0.ne']
    field_simp
  rw [fineError, add_mul, rpow_add (by norm_num), h78, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)
    ((k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 * k)]

/-- The number of `k`-subsets of a container. -/
private lemma choose_card_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hsize : 80 * (d + 1) ^ 2 / γ ≤ k) (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ)
    {X : Finset (Fin d → ℤ)} {r : ℕ} (hr : r ∈ Icc 1 d)
    (hX : #X ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))) :
    (#X).choose k ≤
      (2 : ℝ) ^ (30 * γ * log (1 / γ) * k) * (progLength k m d).choose (k - d + 1) := by
  obtain ⟨hd1, -, hcond⟩ := mem_dims.1 hd
  have hdk : (d + 1) ^ 2 ≤ k := by
    rw [div_le_iff₀ hγ0] at hsize
    exact_mod_cast (by nlinarith [sq_nonneg (d + 1 : ℝ)] : (d + 1 : ℝ) ^ 2 ≤ k)
  have hσγ : (m / k : ℝ) ^ 2 ≤ γ * k := by
    grw [doubling_le_rpow_alpha hk hm]
    exact sq_rpow_alpha_le hk hγ
  grw [Nat.choose_le_choose k (Nat.le_floor hX)]
  exact choose_floor_le_two_rpow_mul_choose_progLength hd1 hdk hcond hr hγ0 (by linarith) hσγ
    (one_le_sq_mul hk hγ) (two_mul_doubling_pow_le hk hm hd hγ0 hγ9 hγ)

private lemma card_boxFamily_le_sum {𝒳 : Finset (Finset (Fin d → ℤ))}
    (hcover : ∀ B ⊆ box (boxSize k m) d, #B = k → #(B + B) ≤ m → rank B = d → ∃ X ∈ 𝒳, B ⊆ X) :
    #(boxFamily (boxSize k m) d k m) ≤ ∑ X ∈ 𝒳, (#X).choose k := by
  have hsub : boxFamily (boxSize k m) d k m ⊆ 𝒳.biUnion fun X ↦ X.powersetCard k := by
    intro B hB
    obtain ⟨hBS, hBk, hBB, hBr⟩ := mem_boxFamily.1 hB
    obtain ⟨X, hX, hBX⟩ := hcover B hBS hBk hBB hBr
    exact mem_biUnion.2 ⟨X, hX, mem_powersetCard.2 ⟨hBX, hBk⟩⟩
  grw [hsub, card_biUnion_le]
  simp

private lemma card_boxFamily_le_fine (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha))
    (hd : d ∈ dims k m) (hL : 2 ^ 1536 ≤ (k : ℝ)) :
    #(boxFamily (boxSize k m) d k m) ≤
      (2 : ℝ) ^ (fineError k * k) * (progLength k m d).choose (k - d + 1) := by
  have h1 := logBoxBound_le_sqrt hL
  have h2 := eighty_mul_sq_le hL
  have h3 := containers_factor_le hL
  have h4 := containersConst_gammaSeq_le hk
  have h5 := rpow_neg_quarter_le_gammaSeq hk
  have hγ9 := gammaSeq_le hL
  have hγ0 := gammaSeq_pos hk
  have hsize := eighty_mul_div_le hk hm hd h2 h5
  have htm : log #(box (boxSize k m) d) ≤ √m :=
    (log_card_box_le hk hm hd).trans
      (h1.trans (sqrt_le_sqrt (by exact_mod_cast le_of_mem_dims hd)))
  obtain ⟨hd1, -⟩ := mem_dims.1 hd
  obtain ⟨𝒳, hcard, -, hcover, hbound⟩ := exists_containers hγ0 (by linarith)
    (sq_le_log_card_box (m := m) hk hd1) htm hsize
  grw [containers_exponent_le hk hm hd h3 h4] at hcard
  have hsum : ∑ X ∈ 𝒳, ((#X).choose k : ℝ) ≤ #𝒳 *
      (2 ^ (30 * gammaSeq k * log (1 / gammaSeq k) * k) *
        (progLength k m d).choose (k - d + 1)) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro X hX
    obtain ⟨r, hr, hXr⟩ := hbound X hX
    exact choose_card_le hk hm hd hγ0 hγ9 hsize h5 hr hXr
  grw [card_boxFamily_le_sum hcover, Nat.cast_sum, hsum, hcard]
  rw [two_rpow_fineError hk]
  exact (mul_assoc _ _ _).ge

/-! ### The upper bound -/

/-- **Lemma 2.3**, with the error `errorTerm k`. -/
lemma card_boxFamily_le (hk : 1 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) (hd : d ∈ dims k m) :
    #(boxFamily (boxSize k m) d k m) ≤
      (2 : ℝ) ^ (errorTerm k * k) * (progLength k m d).choose (k - d + 1) := by
  rcases le_total (2 ^ 1536) (k : ℝ) with hL | hL
  · grw [card_boxFamily_le_fine hk hm hd hL, fineError_le_errorTerm hL]
    exact one_le_two
  · obtain ⟨hd1, hdk, hcond⟩ := mem_dims.1 hd
    have hpos : (1 : ℝ) ≤ (progLength k m d).choose (k - d + 1) := by
      exact_mod_cast Nat.choose_pos (le_progLength hd1 hdk hcond)
    grw [← hpos, mul_one, card_boxFamily_le_crude hk hm hd, crudeError_le_errorTerm hk hL]
    exact one_le_two

/-- The upper bound of **Theorem 1.1**. -/
lemma card_sumsetFamily_le (hk : 2 ≤ k) (hm : m ≤ (k : ℝ) ^ (1 + alpha)) :
    #(sumsetFamily n k m) ≤ (2 : ℝ) ^ (errorTerm k * k) * mainSum n k m := by
  grw [card_sumsetFamily_le_sum hk]
  rw [mainSum]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  grw [mul_left_comm, card_boxFamily_le (by grind) hm hd]

end CountingDoubling
