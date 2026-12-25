/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Containers.FullRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The error term of the count

The exponent `α` of Theorem 1.1, the error term `ε(k) = 2 ^ 1800 * k ^ (-(1 / 64))`, the parameter
`γ(k)` of the container argument, and the inequalities that hold for `k ≥ 2 ^ 1536`.

## Main definitions

* `alpha`: the exponent `α = 1 / 2000` in the hypothesis `m ≤ k ^ (1 + α)`.
* `logBoxBound k`: an upper bound for the logarithm of the size of the box.
* `gammaSeq k`: the parameter `γ = 2 ^ 11 * k ^ (-(1 / 32))` used for `k`.
* `errorTerm k`: the exponent `ε(k)` of Theorem 1.1, in the factors `2 ^ (ε(k) * k)`.
* `fineError`, `crudeError`, `lowerError`: the exponents that the proof gives for large `k`, for
  small `k` and for the lower bound.

## Main statements

* `fineError_le_errorTerm`, `crudeError_le_errorTerm`, `lowerError_le_errorTerm`: each of these
  exponents is at most `errorTerm k` where it is used.
-/

public section

open Real

namespace CountingDoubling

/-- The exponent `α` of Theorem 1.1. -/
@[expose] noncomputable def alpha : ℝ := 1 / 2000

/-- An upper bound for the logarithm of the size of the box when `m ≤ k ^ (1 + alpha)`. -/
@[expose] noncomputable def logBoxBound (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ alpha * (2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k)

/-- The parameter `γ` used for sets of size `k`. -/
@[expose] noncomputable def gammaSeq (k : ℕ) : ℝ :=
  2 ^ 11 * (k : ℝ) ^ (-(1 / 32) : ℝ)

/-- The error exponent for large `k`. -/
@[expose] noncomputable def fineError (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 + 30 * gammaSeq k * log (1 / gammaSeq k)

/-- The error exponent from counting all `k`-subsets of the box. -/
@[expose] noncomputable def crudeError (k : ℕ) : ℝ :=
  k * logb 2 (2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1)

/-- The error exponent of the lower bound. -/
@[expose] noncomputable def lowerError (k : ℕ) : ℝ :=
  logb 2 (64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)) / k

/-- The error exponent of Theorem 1.1. -/
@[expose] noncomputable def errorTerm (k : ℕ) : ℝ :=
  2 ^ 1800 * (k : ℝ) ^ (-(1 / 64) : ℝ)

lemma alpha_pos : 0 < alpha := by
  norm_num [alpha]

lemma gammaSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gammaSeq k := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  rw [gammaSeq]
  positivity

/-! ### Powers of `k` -/

/-- A constant `2 ^ e` is absorbed by a gap between exponents once `k ≥ 2 ^ 1536`. -/
private lemma two_pow_mul_rpow_le {k p q : ℝ} {e : ℕ} (hk : 2 ^ 1536 ≤ k)
    (he : e ≤ 1536 * (q - p)) : 2 ^ e * k ^ p ≤ k ^ q := by
  have hk0 : 0 < k := (by positivity : (0 : ℝ) < 2 ^ 1536).trans_le hk
  have hpq : 0 ≤ q - p := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have h : (2 : ℝ) ^ e ≤ k ^ (q - p) := by
    grw [← hk]
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two he
  grw [h]
  rw [← rpow_add hk0, sub_add_cancel]

private lemma one_le_of_two_pow_le {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) : 1 ≤ k :=
  mod_cast (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ 1536).trans hk

lemma one_le_rpow_alpha {k : ℕ} (hk : 1 ≤ k) : 1 ≤ (k : ℝ) ^ alpha :=
  Real.one_le_rpow (mod_cast hk) alpha_pos.le

private lemma rpow_natCast_mul_alpha (k n : ℕ) :
    (k : ℝ) ^ ((n : ℝ) * alpha) = ((k : ℝ) ^ alpha) ^ n := by
  rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg k), Real.rpow_natCast]

private lemma log_natCast_le (k : ℕ) : log k ≤ 2000 * (k : ℝ) ^ alpha :=
  (Real.log_le_rpow_div (Nat.cast_nonneg k) alpha_pos).trans_eq (by rw [alpha]; ring)

/-! ### The bound on the logarithm of the box -/

private noncomputable def boxConst : ℝ := 2 * (2 + 10 ^ 59 * 2 ^ 20 + 2000)

private lemma one_le_boxConst : 1 ≤ boxConst := by
  norm_num [boxConst]

private lemma logBoxBound_nonneg (k : ℕ) : 0 ≤ logBoxBound k := by
  rw [logBoxBound]
  positivity

private lemma logBoxBound_le_pow {k : ℕ} (hk : 1 ≤ k) :
    logBoxBound k ≤ boxConst * ((k : ℝ) ^ alpha) ^ 21 := by
  have hx := one_le_rpow_alpha hk
  have hlog := log_natCast_le k
  rw [logBoxBound, boxConst]
  set x := (k : ℝ) ^ alpha
  have h1 : 1 ≤ x ^ 20 := one_le_pow₀ hx
  have h2 : x ≤ x ^ 20 := le_self_pow₀ hx (by norm_num)
  linarith [mul_le_mul_of_nonneg_left (by linarith : 2 + log k ≤ 2002 * x ^ 20)
    (by linarith : (0 : ℝ) ≤ 2 * x)]

private lemma boxConst_le : boxConst ≤ 2 ^ 218 := by
  norm_num [boxConst]

lemma logBoxBound_le_sqrt {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) : logBoxBound k ≤ √k := by
  have hk1 := one_le_of_two_pow_le hk
  have h21 : (k : ℝ) ^ (21 * alpha) = ((k : ℝ) ^ alpha) ^ 21 :=
    mod_cast rpow_natCast_mul_alpha k 21
  grw [logBoxBound_le_pow hk1, boxConst_le, ← h21, Real.sqrt_eq_rpow]
  exact two_pow_mul_rpow_le hk (by norm_num [alpha])

lemma eighty_mul_sq_le {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) :
    80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k := by
  have hk1 := one_le_of_two_pow_le hk
  have hx := one_le_rpow_alpha hk1
  have h2 : (k : ℝ) ^ (2 * alpha) = ((k : ℝ) ^ alpha) ^ 2 := mod_cast rpow_natCast_mul_alpha k 2
  have h : 2 ^ 10 * (k : ℝ) ^ (2 * alpha + 1 / 4) ≤ (k : ℝ) ^ (1 : ℝ) :=
    two_pow_mul_rpow_le hk (by norm_num [alpha])
  rw [Real.rpow_one, Real.rpow_add (mod_cast hk1), h2] at h
  set x := (k : ℝ) ^ alpha
  calc 80 * (2 * x + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ)
      ≤ 80 * (3 * x) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        linarith
    _ = 720 * (x ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ 2 ^ 10 * (x ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ)) := by
      gcongr
      norm_num
    _ ≤ k := h

private lemma sqrt_mul_logBoxBound_le {k : ℕ} (hk : 1 ≤ k) :
    √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤
      boxConst ^ 2 * ((k : ℝ) ^ alpha) ^ 33 * √k := by
  have hL := logBoxBound_le_pow hk
  have hL0 := logBoxBound_nonneg k
  have hx := one_le_rpow_alpha hk
  have hC := one_le_boxConst
  rw [(mod_cast rpow_natCast_mul_alpha k 3 : (k : ℝ) ^ (3 * alpha) = ((k : ℝ) ^ alpha) ^ 3)]
  set x := (k : ℝ) ^ alpha
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc x ^ 3 * k * logBoxBound k ^ 3 ≤ x ^ 3 * k * (boxConst * x ^ 21) ^ 3 := by gcongr
    _ = boxConst ^ 3 * (x ^ 66 * k) := by ring
    _ ≤ boxConst ^ 4 * (x ^ 66 * k) := by
      gcongr
      norm_num
    _ = (boxConst ^ 2 * x ^ 33 * √k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      ring

lemma containers_factor_le {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) :
    (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤
      (k : ℝ) ^ (13 / 16 : ℝ) := by
  have hk1 := one_le_of_two_pow_le hk
  have h36 : (k : ℝ) ^ (36 * alpha) = ((k : ℝ) ^ alpha) ^ 36 :=
    mod_cast rpow_natCast_mul_alpha k 36
  have h : 2 ^ 439 * (k : ℝ) ^ (36 * alpha + 1 / 2) ≤ (k : ℝ) ^ (13 / 16 : ℝ) :=
    two_pow_mul_rpow_le hk (by norm_num [alpha])
  rw [Real.rpow_add (mod_cast hk1), h36, ← Real.sqrt_eq_rpow] at h
  have hC : 2 ^ 3 * boxConst ^ 2 ≤ 2 ^ 439 := by
    grw [boxConst_le]
    · rw [← pow_mul, ← pow_add]
    · exact zero_le_one.trans one_le_boxConst
  calc (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3)
      ≤ (2 * (k : ℝ) ^ alpha) ^ 3 * (boxConst ^ 2 * ((k : ℝ) ^ alpha) ^ 33 * √k) := by
        rw [containersExp]
        gcongr
        exact sqrt_mul_logBoxBound_le hk1
    _ = 2 ^ 3 * boxConst ^ 2 * (((k : ℝ) ^ alpha) ^ 36 * √k) := by ring
    _ ≤ 2 ^ 439 * (((k : ℝ) ^ alpha) ^ 36 * √k) := by gcongr
    _ ≤ (k : ℝ) ^ (13 / 16 : ℝ) := h

/-! ### The parameter `γ(k)` -/

lemma containersConst_gammaSeq_le {k : ℕ} (hk : 1 ≤ k) :
    containersConst (gammaSeq k) ≤ (k : ℝ) ^ (1 / 16 : ℝ) := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  have hsq : ((k : ℝ) ^ (-(1 / 32) : ℝ)) ^ 2 = ((k : ℝ) ^ (1 / 16 : ℝ))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hk0.le, ← rpow_neg hk0.le]
    norm_num
  have h : containersConst (gammaSeq k) = (k : ℝ) ^ (1 / 16 : ℝ) / 2 := by
    rw [containersConst_eq, gammaSeq, mul_pow, hsq]
    field_simp
  rw [h]
  exact half_le_self (by positivity)

lemma rpow_neg_quarter_le_gammaSeq {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ gammaSeq k := by
  rw [gammaSeq]
  exact (rpow_le_rpow_of_exponent_le (mod_cast hk) (by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))

lemma gammaSeq_le {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) : gammaSeq k ≤ 1 / 9 := by
  have h : 2 ^ 15 * (k : ℝ) ^ (-(1 / 32) : ℝ) ≤ (k : ℝ) ^ (0 : ℝ) :=
    two_pow_mul_rpow_le hk (by norm_num)
  rw [rpow_zero] at h
  rw [gammaSeq]
  linarith [(by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 32) : ℝ))]

/-! ### The error terms -/

private lemma log_inv_gammaSeq_le {k : ℕ} (hk : 1 ≤ k) :
    log (1 / gammaSeq k) ≤ 2 * (k : ℝ) ^ (1 / 64 : ℝ) := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  have h : 1 / gammaSeq k ≤ (k : ℝ) ^ (1 / 32 : ℝ) := by
    rw [gammaSeq, rpow_neg hk0.le, one_div, mul_inv, inv_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  grw [log_le_log (one_div_pos.2 (gammaSeq_pos hk)) h, log_rpow hk0,
    log_le_rpow_div hk0.le (by norm_num : (0 : ℝ) < 1 / 64)]
  linarith

lemma fineError_le_errorTerm {k : ℕ} (hk : 2 ^ 1536 ≤ (k : ℝ)) : fineError k ≤ errorTerm k := by
  have hk1 := one_le_of_two_pow_le hk
  have hk0 : (0 : ℝ) < k := mod_cast hk1
  have hγ0 := gammaSeq_pos hk1
  have hlog : 0 ≤ log (1 / gammaSeq k) :=
    log_nonneg ((one_le_div hγ0).2 ((gammaSeq_le hk).trans (by norm_num)))
  have h1 : (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 ≤ 2 * (k : ℝ) ^ (-(1 / 64) : ℝ) := by
    rw [div_le_iff₀ (log_pos one_lt_two)]
    grw [rpow_le_rpow_of_exponent_le (mod_cast hk1 : (1 : ℝ) ≤ k)
      (by norm_num : (-(1 / 8) : ℝ) ≤ -(1 / 64))]
    nlinarith [log_two_gt_d9, (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(1 / 64) : ℝ))]
  have h2 : 30 * gammaSeq k * log (1 / gammaSeq k) ≤
      60 * 2 ^ 11 * (k : ℝ) ^ (-(1 / 64) : ℝ) := by
    grw [log_inv_gammaSeq_le hk1, gammaSeq,
      (by norm_num : (-(1 / 64) : ℝ) = -(1 / 32) + 1 / 64), rpow_add hk0]
    exact le_of_eq (by ring)
  rw [fineError, errorTerm]
  grw [h1, h2, ← add_mul]
  gcongr
  exact (by norm_num : (2 + 60 * 2 ^ 11 : ℝ) ≤ 2 ^ 17).trans
    (pow_le_pow_right₀ one_le_two (by norm_num))

private lemma logb_crude_le {k : ℕ} (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ 2 ^ 1536) :
    logb 2 (2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1) ≤ 2 ^ 234 := by
  have hk1 : (1 : ℝ) ≤ k := mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h20 : ((k : ℝ) ^ alpha) ^ 20 ≤ 2 ^ 16 := by
    grw [← rpow_natCast_mul_alpha, hk']
    · rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]
      exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num [alpha])
    · exact mul_nonneg (Nat.cast_nonneg _) alpha_pos.le
  have hB : 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 ≤ 2 ^ 232 := by
    rw [mul_pow]
    grw [h20, (by norm_num : (10 ^ 59 : ℝ) ≤ 2 ^ 196)]
    rw [← pow_add, ← pow_add]
  set B := 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 with hBdef
  have hE : 1 ≤ exp B * k :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) hk1
  have hlogk : log k ≤ 1536 := by
    grw [hk']
    rw [log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have harg : log (2 * (exp B * k) + 1) ≤ 2 + B + log k := by
    grw [log_le_log (by positivity) (by linarith : 2 * (exp B * k) + 1 ≤ 3 * (exp B * k))]
    rw [log_mul (by norm_num) (by positivity), log_mul (exp_pos _).ne' hk0.ne', log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [← log_div_log, div_le_iff₀ (log_pos one_lt_two)]
  have h232 : (2 : ℝ) ^ 234 = 4 * 2 ^ 232 := by
    rw [pow_add _ 232 2]
    ring
  have hbig : (1538 : ℝ) ≤ 2 ^ 232 :=
    (by norm_num : (1538 : ℝ) ≤ 2 ^ 11).trans (pow_le_pow_right₀ one_le_two (by norm_num))
  nlinarith [log_two_gt_d9]

lemma crudeError_le_errorTerm {k : ℕ} (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ 2 ^ 1536) :
    crudeError k ≤ errorTerm k := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  have h64 : (k : ℝ) ^ (1 / 64 : ℝ) ≤ 2 ^ 24 := by
    grw [hk']
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [crudeError, errorTerm, rpow_neg hk0.le, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  grw [logb_crude_le hk hk', h64, hk']
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by norm_num)

private lemma three_mul_log_le (k : ℕ) : 3 * (1 + alpha) * log k ≤ 6003 * (k : ℝ) ^ alpha := by
  have h := log_natCast_le k
  set x := (k : ℝ) ^ alpha
  rw [alpha]
  linarith

private lemma log_lowerError_arg_le {k : ℕ} (hk : 1 ≤ k) :
    log (64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)) ≤
      6074 * ((k : ℝ) ^ alpha) ^ 2 := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  have hx := one_le_rpow_alpha hk
  have h4 : log (4 * (k : ℝ) ^ alpha) ≤ 4 * (k : ℝ) ^ alpha :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hk0, Real.log_rpow (by positivity)]
  linarith [three_mul_log_le k, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 64),
    le_self_pow₀ hx (by norm_num : 2 ≠ 0),
    mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ alpha)]

private lemma lowerError_le {k : ℕ} (hk : 1 ≤ k) :
    lowerError k ≤ 6074 / log 2 * (k : ℝ) ^ (-(1 - 2 * alpha)) := by
  have hk0 : (0 : ℝ) < k := mod_cast hk
  have hlog2 : 0 < log 2 := Real.log_pos one_lt_two
  have h2 : (k : ℝ) ^ (2 * alpha) = ((k : ℝ) ^ alpha) ^ 2 := mod_cast rpow_natCast_mul_alpha k 2
  rw [neg_sub, Real.rpow_sub_one hk0.ne', h2, lowerError, ← Real.log_div_log, (by ring :
    6074 / log 2 * (((k : ℝ) ^ alpha) ^ 2 / k) = 6074 * ((k : ℝ) ^ alpha) ^ 2 / log 2 / k)]
  gcongr
  exact log_lowerError_arg_le hk

private lemma six_thousand_div_log_two_le : 6074 / log 2 ≤ 2 ^ 14 := by
  rw [div_le_iff₀ (log_pos one_lt_two)]
  linarith [log_two_gt_d9]

lemma lowerError_le_errorTerm {k : ℕ} (hk : 1 ≤ k) : lowerError k ≤ errorTerm k := by
  have hk1 : (1 : ℝ) ≤ k := mod_cast hk
  grw [lowerError_le hk, errorTerm, six_thousand_div_log_two_le,
    pow_le_pow_right₀ one_le_two (by norm_num : 14 ≤ 1800),
    rpow_le_rpow_of_exponent_le hk1
      (by norm_num [alpha] : -(1 - 2 * alpha) ≤ -(1 / 64))]

end CountingDoubling
