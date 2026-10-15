/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Main.Parameters
public import CountingSetsWithGivenDoublingViaDimension.Main.Reduction
import ChangFreimanRuzsa.Bound
import CountingSetsWithGivenDoublingViaDimension.Binomial
import CountingSetsWithGivenDoublingViaDimension.Main.Dims
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper bound

The upper bound of Theorem 1.1 of the paper, through Lemma 2.3: for `m ≤ k ^ (1 + α)` and an
allowed dimension `d`,

`|Λ^{(d)}_{k,m}| ≤ 2 ^ (ε(k) * k) * (λ_{k,m}(d)).choose (k - d + 1)`

with `ε(k) = upperError k → 0`. For large `k` the bound comes from the containers of Theorem
3.1 and the binomial estimates of Appendix A; for the remaining `k` every `k`-subset of the box
is counted.

## Main statements

* `card_boxFamily_le`: Lemma 2.3.
* `card_sumsetFamily_le`: the upper bound of Theorem 1.1.
-/

public section

open Finset Real ChangFreimanRuzsa
open scoped Pointwise

namespace CountingDoubling

variable {n k m d : ℕ}

/-! ### The doubling of the model -/

private lemma two_le_kappa : (2 : ℝ) ≤ max 2 ((m : ℝ) / k) :=
  le_max_left _ _

private lemma kappa_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    max 2 ((m : ℝ) / k) ≤ 2 * (k : ℝ) ^ alpha :=
  max_le (by linarith [one_le_rpow_alpha hk])
    (by linarith [one_le_rpow_alpha hk, doubling_le_rpow_alpha hk hm])

private lemma changIntExponent_kappa_le (hk : 1 ≤ k)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    changIntExponent (max 2 ((m : ℝ) / k)) ≤ 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 := by
  refine (changIntExponent_le two_le_kappa).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans (by norm_num) two_le_kappa) (kappa_le hk hm) 20) (by positivity)

/-! ### The size of the box -/

private lemma one_le_exp_mul (hk : 1 ≤ k) :
    1 ≤ exp (changIntExponent (max 2 ((m : ℝ) / k))) * k :=
  one_le_mul_of_one_le_of_one_le
    (one_le_exp ((sq_nonneg _).trans (sq_le_changIntExponent two_le_kappa))) (mod_cast hk)

private lemma le_two_mul_boxSize_add_one (k m : ℕ) :
    exp (changIntExponent (max 2 ((m : ℝ) / k))) * k ≤ ((2 * boxSize k m + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_floor_add_one (exp (changIntExponent (max 2 ((m : ℝ) / k))) * k)
  rw [boxSize]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) ⌊exp (changIntExponent (max 2 ((m : ℝ) / k))) * k⌋₊]

private lemma two_mul_boxSize_add_one_le (hk : 1 ≤ k) :
    ((2 * boxSize k m + 1 : ℕ) : ℝ) ≤
      3 * (exp (changIntExponent (max 2 ((m : ℝ) / k))) * k) := by
  have h₁ := one_le_exp_mul (m := m) hk
  have h₂ := Nat.floor_le (le_trans zero_le_one h₁)
  rw [boxSize]
  push_cast
  linarith

private lemma sq_le_log_boxSize (hk : 1 ≤ k) :
    ((m : ℝ) / k) ^ 2 ≤ log ((2 * boxSize k m + 1 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hσ : 0 ≤ (m : ℝ) / k := by positivity
  calc ((m : ℝ) / k) ^ 2 ≤ max 2 ((m : ℝ) / k) ^ 2 := by gcongr; exact le_max_right _ _
    _ ≤ changIntExponent (max 2 ((m : ℝ) / k)) := sq_le_changIntExponent two_le_kappa
    _ ≤ changIntExponent (max 2 ((m : ℝ) / k)) + log k := by
      linarith [log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ k)]
    _ = log (exp (changIntExponent (max 2 ((m : ℝ) / k))) * k) := by
      rw [log_mul (exp_pos _).ne' hk0.ne', log_exp]
    _ ≤ log ((2 * boxSize k m + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (le_two_mul_boxSize_add_one k m)

private lemma log_boxSize_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    log ((2 * boxSize k m + 1 : ℕ) : ℝ) ≤
      2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : log 3 ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith [add_one_le_exp (2 : ℝ)]
  calc log ((2 * boxSize k m + 1 : ℕ) : ℝ)
    _ ≤ log (3 * (exp (changIntExponent (max 2 ((m : ℝ) / k))) * k)) :=
      log_le_log (by positivity) (two_mul_boxSize_add_one_le hk)
    _ = log 3 + changIntExponent (max 2 ((m : ℝ) / k)) + log k := by
      rw [log_mul (by norm_num) (by positivity), log_mul (exp_pos _).ne' hk0.ne', log_exp,
        add_assoc]
    _ ≤ 2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k := by
      linarith [changIntExponent_kappa_le hk hm]

private lemma log_card_box (s d : ℕ) :
    log (#(box s d) : ℝ) = d * log ((2 * s + 1 : ℕ) : ℝ) := by
  rw [card_box, Nat.cast_pow, log_pow]

private lemma sq_le_log_card_box (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ((m : ℝ) / k) ^ 2 ≤ log (#(box (boxSize k m) d) : ℝ) := by
  have h := sq_le_log_boxSize (m := m) hk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [log_card_box]
  nlinarith [sq_nonneg ((m : ℝ) / k)]

private lemma log_card_box_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) : log (#(box (boxSize k m) d) : ℝ) ≤ logBoxBound k := by
  rw [log_card_box, logBoxBound]
  exact mul_le_mul (dim_le_two_mul_rpow_alpha hm hd) (log_boxSize_le hk hm)
    ((sq_nonneg _).trans (sq_le_log_boxSize (m := m) hk)) (by positivity)

/-! ### Small `k`: all subsets of the box -/

private lemma card_boxFamily_le_pow (s d k m : ℕ) :
    #(boxFamily s d k m) ≤ (2 * s + 1) ^ (d * k) := by
  calc #(boxFamily s d k m) ≤ #((box s d).powersetCard k) :=
      card_le_card (by rw [boxFamily]; exact filter_subset _ _)
    _ = (#(box s d)).choose k := card_powersetCard _ _
    _ ≤ #(box s d) ^ k := Nat.choose_le_pow _ _
    _ = (2 * s + 1) ^ (d * k) := by rw [card_box, pow_mul]

private lemma two_mul_boxSize_add_one_le_exp (hk : 1 ≤ k)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    ((2 * boxSize k m + 1 : ℕ) : ℝ) ≤ 2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1 := by
  have h₁ := Nat.floor_le (le_trans zero_le_one (one_le_exp_mul (m := m) hk))
  have h₂ : exp (changIntExponent (max 2 ((m : ℝ) / k))) * k ≤
      exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k :=
    mul_le_mul_of_nonneg_right (exp_le_exp.2 (changIntExponent_kappa_le hk hm)) (by positivity)
  rw [boxSize]
  push_cast
  linarith

private lemma card_boxFamily_le_crude (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) :
    (#(boxFamily (boxSize k m) d k m) : ℝ) ≤ 2 ^ (crudeError k * k) := by
  have hs := two_mul_boxSize_add_one_le_exp hk hm
  set b : ℝ := 2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1 with hb
  have hb1 : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  have hdk : d * k ≤ k * k := Nat.mul_le_mul_right k (by grind [mem_dims.1 hd])
  calc (#(boxFamily (boxSize k m) d k m) : ℝ)
    _ ≤ ((2 * boxSize k m + 1 : ℕ) : ℝ) ^ (d * k) := by
      exact_mod_cast card_boxFamily_le_pow (boxSize k m) d k m
    _ ≤ b ^ (d * k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hs _
    _ ≤ b ^ (k * k) := pow_le_pow_right₀ hb1 hdk
    _ = 2 ^ (crudeError k * k) := by
      have h2 : (2 : ℝ) ^ (crudeError k * k) = ((2 : ℝ) ^ logb 2 b) ^ ((k * k : ℕ) : ℝ) := by
        rw [← rpow_mul (by norm_num), crudeError, ← hb]
        congr 1
        push_cast
        ring
      rw [h2, rpow_logb (by norm_num) (by norm_num) (by linarith), rpow_natCast]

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
  have h0 : 0 < (k : ℝ) ^ (-(1 / 4) : ℝ) := rpow_pos_of_pos hk0 _
  refine (one_div_le_one_div_of_le h0 hγ).trans_eq ?_
  rw [rpow_neg hk0.le, one_div, inv_inv]

private lemma container_size_hyp (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ)
    (h2 : 80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) : 80 * ((d : ℝ) + 1) ^ 2 / γ ≤ k := by
  have h₁ := dim_le_two_mul_rpow_alpha hm hd
  have h₂ := inv_le_rpow hk hγ
  refine le_trans ?_ h2
  rw [div_eq_mul_one_div]
  gcongr

private lemma doubling_cube_mul_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) :
    ((m : ℝ) / k) ^ 3 * k * log (#(box (boxSize k m) d) : ℝ) ^ 3 ≤
      (k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3 := by
  have hσ := doubling_le_rpow_alpha hk hm
  have hlog0 : 0 ≤ log (#(box (boxSize k m) d) : ℝ) := log_natCast_nonneg _
  have hlog := log_card_box_le hk hm hd
  have hpow : ((k : ℝ) ^ alpha) ^ 3 = (k : ℝ) ^ (3 * alpha) := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg k), mul_comm]
    norm_num
  rw [← hpow]
  gcongr

private lemma containers_exponent_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) {M : ℝ}
    (h3 : (2 * (k : ℝ) ^ alpha) ^ containersExp *
      √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤ (k : ℝ) ^ (13 / 16 : ℝ))
    (h4 : M ≤ (k : ℝ) ^ (1 / 16 : ℝ)) :
    M * d ^ containersExp *
      √(((m : ℝ) / k) ^ 3 * k * log (#(box (boxSize k m) d) : ℝ) ^ 3) ≤
        (k : ℝ) ^ (7 / 8 : ℝ) := by
  have hD := (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg d) (dim_le_two_mul_rpow_alpha hm hd) _)
    (sqrt_le_sqrt (doubling_cube_mul_le hk hm hd)) (sqrt_nonneg _) (by positivity)).trans h3
  rw [mul_assoc]
  refine (mul_le_mul h4 hD (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_add (by exact_mod_cast hk)]
  norm_num

private lemma one_le_log_inv_mul_log_two {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 9) :
    1 ≤ log (1 / γ) * log 2 := by
  have h9 : (2 : ℝ) ≤ log 9 := by
    rw [le_log_iff_exp_le (by norm_num), (by norm_num : (2 : ℝ) = 1 + 1), exp_add]
    nlinarith [exp_one_lt_d9, exp_one_gt_d9]
  have hlog : log 9 ≤ log (1 / γ) :=
    log_le_log (by norm_num) (by rw [le_div_iff₀ hγ0]; linarith)
  nlinarith [log_two_gt_d9]

private lemma sub_one_mul_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    ((d - 1 : ℕ) : ℝ) * (2 * (k : ℝ) ^ alpha) ≤ log 2 * (4 * γ * log (1 / γ) * k) := by
  have hd' : ((d - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ alpha :=
    le_trans (by exact_mod_cast Nat.sub_le d 1) (dim_le_two_mul_rpow_alpha hm hd)
  have h₁ : ((d - 1 : ℕ) : ℝ) * (2 * (k : ℝ) ^ alpha) ≤ 4 * ((k : ℝ) ^ alpha) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hd' (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ alpha)]
  nlinarith [(by positivity : 0 ≤ γ * k), sq_rpow_alpha_le hk hγ,
    one_le_log_inv_mul_log_two hγ0 hγ9]

private lemma two_mul_doubling_pow_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ) :
    (2 * ((m : ℝ) / k)) ^ (d - 1) ≤ 2 ^ (4 * γ * log (1 / γ) * k) := by
  have hbase : 2 * ((m : ℝ) / k) ≤ exp (2 * (k : ℝ) ^ alpha) := by
    linarith [add_one_le_exp (2 * (k : ℝ) ^ alpha), one_le_rpow_alpha hk,
      doubling_le_rpow_alpha hk hm]
  refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
  rw [← exp_nat_mul, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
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
private lemma choose_card_le (hk : 1 ≤ k) (hm : (m : ℝ) ≤ k ^ (1 + alpha))
    (hd : d ∈ dims k m) {γ : ℝ} (hγ0 : 0 < γ) (hγ9 : γ ≤ 1 / 9)
    (hsize : 80 * ((d : ℝ) + 1) ^ 2 / γ ≤ k) (hγ : (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ γ)
    {X : Finset (Fin d → ℤ)} {r : ℕ} (hr : r ∈ Icc 1 d)
    (hX : (#X : ℝ) ≤ (1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))) :
    (((#X).choose k : ℕ) : ℝ) ≤
      2 ^ (30 * γ * log (1 / γ) * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
  obtain ⟨hd1, -, hcond⟩ := mem_dims.1 hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hdk : (d + 1) ^ 2 ≤ k := by
    rw [div_le_iff₀ hγ0] at hsize
    exact_mod_cast (by nlinarith [sq_nonneg ((d : ℝ) + 1)] : ((d : ℝ) + 1) ^ 2 ≤ k)
  have hσγ : ((m : ℝ) / k) ^ 2 ≤ γ * k :=
    (pow_le_pow_left₀ (by positivity) (doubling_le_rpow_alpha hk hm) 2).trans
      (sq_rpow_alpha_le hk hγ)
  refine le_trans ?_ (choose_floor_le_main hd1 hdk hcond hr hγ0 (by linarith) hσγ
    (one_le_sq_mul hk hγ) (two_mul_doubling_pow_le hk hm hd hγ0 hγ9 hγ))
  exact_mod_cast Nat.choose_le_choose k (Nat.le_floor hX)

private lemma card_boxFamily_le_sum {𝒳 : Finset (Finset (Fin d → ℤ))}
    (hcover : ∀ B ⊆ box (boxSize k m) d, #B = k → #(B + B) ≤ m → rank B = d → ∃ X ∈ 𝒳, B ⊆ X) :
    #(boxFamily (boxSize k m) d k m) ≤ ∑ X ∈ 𝒳, (#X).choose k := by
  have hsub : boxFamily (boxSize k m) d k m ⊆ 𝒳.biUnion fun X ↦ X.powersetCard k := by
    intro B hB
    obtain ⟨hBS, hBk, hBB, hBr⟩ := mem_boxFamily.1 hB
    obtain ⟨X, hX, hBX⟩ := hcover B hBS hBk hBB hBr
    exact mem_biUnion.2 ⟨X, hX, mem_powersetCard.2 ⟨hBX, hBk⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (by simp))

private lemma card_boxFamily_le_fine (hk : 1 ≤ k)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) (hd : d ∈ dims k m) (hL : IsLarge k) :
    (#(boxFamily (boxSize k m) d k m) : ℝ) ≤
      2 ^ (fineError k * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL
  have hγ0 := gammaSeq_pos k
  have hsize := container_size_hyp hk hm hd hγ0 h2 h5
  have htm : log (#(box (boxSize k m) d) : ℝ) ≤ √m :=
    (log_card_box_le hk hm hd).trans
      (h1.trans (sqrt_le_sqrt (by exact_mod_cast le_of_mem_dims hd)))
  obtain ⟨hd1, -⟩ := mem_dims.1 hd
  obtain ⟨𝒳, hcard, -, hcover, hbound⟩ := exists_containers hγ0 (by linarith [gammaSeq_le k])
    (sq_le_log_card_box (m := m) hk hd1) htm hsize
  have h𝒳 : (#𝒳 : ℝ) ≤ exp ((k : ℝ) ^ (7 / 8 : ℝ)) :=
    hcard.trans (exp_le_exp.2 (containers_exponent_le hk hm hd h3 h4))
  calc (#(boxFamily (boxSize k m) d k m) : ℝ)
    _ ≤ ∑ X ∈ 𝒳, (((#X).choose k : ℕ) : ℝ) := by exact_mod_cast card_boxFamily_le_sum hcover
    _ ≤ ∑ _X ∈ 𝒳, (2 : ℝ) ^ (30 * gammaSeq k * log (1 / gammaSeq k) * k) *
        ((progLength k m d).choose (k - d + 1) : ℕ) := sum_le_sum fun X hX ↦ by
      obtain ⟨r, hr, hXr⟩ := hbound X hX
      exact choose_card_le hk hm hd hγ0 (gammaSeq_le k) hsize h5 hr hXr
    _ = #𝒳 * (2 ^ (30 * gammaSeq k * log (1 / gammaSeq k) * k) *
        ((progLength k m d).choose (k - d + 1) : ℕ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ exp ((k : ℝ) ^ (7 / 8 : ℝ)) * (2 ^ (30 * gammaSeq k * log (1 / gammaSeq k) * k) *
        ((progLength k m d).choose (k - d + 1) : ℕ)) :=
      mul_le_mul_of_nonneg_right h𝒳 (by positivity)
    _ = 2 ^ (fineError k * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
      rw [two_rpow_fineError hk]
      ring

/-! ### The upper bound -/

/-- **Lemma 2.3**. For `m ≤ k ^ (1 + α)` and an allowed dimension `d`,
`|Λ^{(d)}_{k,m}| ≤ 2 ^ (ε(k) * k) * (λ_{k,m}(d)).choose (k - d + 1)` with
`ε(k) = upperError k`. -/
theorem card_boxFamily_le (hk : 1 ≤ k)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) (hd : d ∈ dims k m) :
    (#(boxFamily (boxSize k m) d k m) : ℝ) ≤
      2 ^ (upperError k * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
  classical
  rw [upperError]
  split_ifs with hL
  · exact card_boxFamily_le_fine hk hm hd hL
  · obtain ⟨hd1, hdk, hcond⟩ := mem_dims.1 hd
    have hpos : (1 : ℝ) ≤ ((progLength k m d).choose (k - d + 1) : ℕ) := by
      exact_mod_cast Nat.choose_pos (le_progLength hd1 hdk hcond)
    exact (card_boxFamily_le_crude hk hm hd).trans (le_mul_of_one_le_right (by positivity) hpos)

/-- The upper bound of **Theorem 1.1**: for `k ≥ 2` and `m ≤ k ^ (1 + α)`,
`|Λ_{n,k,m}| ≤ 2 ^ (ε(k) * k) * ∑ d, n ^ (d + 1) * (λ_{k,m}(d)).choose (k - d + 1)` with
`ε(k) = upperError k`. -/
lemma card_sumsetFamily_le (hk : 2 ≤ k)
    (hm : (m : ℝ) ≤ k ^ (1 + alpha)) :
    (#(sumsetFamily n k m) : ℝ) ≤ 2 ^ (upperError k * k) * mainSum n k m := by
  calc (#(sumsetFamily n k m) : ℝ)
    _ ≤ ∑ d ∈ dims k m, (n : ℝ) ^ (d + 1) * #(boxFamily (boxSize k m) d k m) := by
      exact_mod_cast card_sumsetFamily_le_sum (n := n) (m := m) hk
    _ ≤ ∑ d ∈ dims k m, (n : ℝ) ^ (d + 1) * (2 ^ (upperError k * k) *
        ((progLength k m d).choose (k - d + 1) : ℕ)) := sum_le_sum fun d hd ↦
      mul_le_mul_of_nonneg_left (card_boxFamily_le (by grind) hm hd) (by positivity)
    _ = 2 ^ (upperError k * k) * mainSum n k m := by
      rw [mainSum, Nat.cast_sum, mul_sum]
      refine sum_congr rfl ?_
      intro d _
      push_cast
      ring

end CountingDoubling
