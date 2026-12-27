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

The exponent `α` of Theorem 1.1, the error term `ε(k) = logStar k ^ (-(1 / 4000))`, the parameter
`γ(k)` of the container argument, and the inequalities that hold when `logStar k ≥ 2 ^ 40000`.

## Main definitions

* `alpha`: the exponent `α = 1 / 2000` in the hypothesis `m ≤ k ^ (1 + α)`.
* `logBoxBound k`: an upper bound for the logarithm of the size of the box.
* `gammaSeq k`: the parameter `γ = logStar k ^ (-(1 / 1000))` used for `k`.
* `errorTerm k`: the exponent `ε(k)` of Theorem 1.1, in the factors `2 ^ (ε(k) * k)`.
* `fineError`, `lowerError`: the exponents that the proof gives for the upper and lower bounds.

## Main statements

* `fineError_le_errorTerm`, `lowerError_le_errorTerm`: each of these exponents is at most
  `errorTerm k`.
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
  (logStar k : ℝ) ^ (-(1 / 1000) : ℝ)

/-- The error exponent of the upper bound. -/
@[expose] noncomputable def fineError (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 + 30 * gammaSeq k * log (1 / gammaSeq k)

/-- The error exponent of the lower bound. -/
@[expose] noncomputable def lowerError (k : ℕ) : ℝ :=
  logb 2 (64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)) / k

/-- The error exponent of Theorem 1.1. -/
@[expose] noncomputable def errorTerm (k : ℕ) : ℝ :=
  (logStar k : ℝ) ^ (-(1 / 4000) : ℝ)

lemma alpha_pos : 0 < alpha := by
  norm_num [alpha]

/-! ### Powers of large numbers -/

private lemma two_pow_le_cast {n m : ℕ} (h : 2 ^ n ≤ m) : (2 : ℝ) ^ n ≤ m := by
  exact_mod_cast h

/-- A constant `2 ^ e` is absorbed by a gap between exponents of a number that is at least
`2 ^ n`. -/
private lemma two_pow_mul_rpow_le {y p q : ℝ} {e n : ℕ} (hy : 2 ^ n ≤ y) (hpq : p ≤ q)
    (he : e ≤ n * (q - p)) : 2 ^ e * y ^ p ≤ y ^ q := by
  have hy0 : 0 < y := (by positivity : (0 : ℝ) < 2 ^ n).trans_le hy
  have h : (2 : ℝ) ^ e ≤ y ^ (q - p) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hy (sub_nonneg.2 hpq))
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two he
  grw [h]
  rw [← rpow_add hy0, sub_add_cancel]

private lemma two_le_of_two_pow_le {e n : ℕ} (he : e ≠ 0) (h : 2 ^ e ≤ n) : 2 ≤ n :=
  (Nat.le_self_pow he 2).trans h

lemma two_le_of_two_pow_le_logStar {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : 2 ≤ k :=
  two_le_of_two_pow_le (by norm_num) (hL.trans (logStar_le k))

private lemma one_le_of_two_pow_le_logStar {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : 1 ≤ k :=
  one_le_two.trans (two_le_of_two_pow_le_logStar hL)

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

lemma logBoxBound_le_sqrt {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : logBoxBound k ≤ √k := by
  have hk := two_pow_le_cast (hL.trans (logStar_le k))
  have h21 : (k : ℝ) ^ (21 * alpha) = ((k : ℝ) ^ alpha) ^ 21 :=
    mod_cast rpow_natCast_mul_alpha k 21
  grw [logBoxBound_le_pow (one_le_of_two_pow_le_logStar hL), boxConst_le, ← h21,
    Real.sqrt_eq_rpow]
  exact two_pow_mul_rpow_le hk (by norm_num [alpha]) (by norm_num [alpha])

lemma eighty_mul_sq_le {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k := by
  have hk := two_pow_le_cast (hL.trans (logStar_le k))
  have hk1 := one_le_of_two_pow_le_logStar hL
  have hx := one_le_rpow_alpha hk1
  have h2 : (k : ℝ) ^ (2 * alpha) = ((k : ℝ) ^ alpha) ^ 2 := mod_cast rpow_natCast_mul_alpha k 2
  have h : 2 ^ 10 * (k : ℝ) ^ (2 * alpha + 1 / 4) ≤ (k : ℝ) ^ (1 : ℝ) :=
    two_pow_mul_rpow_le hk (by norm_num [alpha]) (by norm_num [alpha])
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

lemma containers_factor_le {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤
      (k : ℝ) ^ (13 / 16 : ℝ) := by
  have hk := two_pow_le_cast (hL.trans (logStar_le k))
  have hk1 := one_le_of_two_pow_le_logStar hL
  have h241 : (k : ℝ) ^ (241 * alpha) = ((k : ℝ) ^ alpha) ^ 241 :=
    mod_cast rpow_natCast_mul_alpha k 241
  have h : 2 ^ 644 * (k : ℝ) ^ (241 * alpha + 1 / 2) ≤ (k : ℝ) ^ (13 / 16 : ℝ) :=
    two_pow_mul_rpow_le hk (by norm_num [alpha]) (by norm_num [alpha])
  rw [Real.rpow_add (mod_cast hk1), h241, ← Real.sqrt_eq_rpow] at h
  have hC : 2 ^ 208 * boxConst ^ 2 ≤ 2 ^ 644 := by
    grw [boxConst_le]
    · rw [← pow_mul, ← pow_add]
    · exact zero_le_one.trans one_le_boxConst
  calc (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3)
      ≤ (2 * (k : ℝ) ^ alpha) ^ 208 * (boxConst ^ 2 * ((k : ℝ) ^ alpha) ^ 33 * √k) := by
        rw [(by rfl : containersExp = 208)]
        gcongr
        exact sqrt_mul_logBoxBound_le hk1
    _ = 2 ^ 208 * boxConst ^ 2 * (((k : ℝ) ^ alpha) ^ 241 * √k) := by
      rw [mul_pow]
      ring
    _ ≤ 2 ^ 644 * (((k : ℝ) ^ alpha) ^ 241 * √k) := by gcongr
    _ ≤ (k : ℝ) ^ (13 / 16 : ℝ) := h

/-! ### The parameter `γ(k)` -/

lemma gammaSeq_pos {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : 0 < gammaSeq k := by
  have hL0 : (0 : ℝ) < logStar k := mod_cast (Nat.two_pow_pos _).trans_le hL
  rw [gammaSeq]
  positivity

lemma gammaSeq_le {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : gammaSeq k ≤ 1 / 9 := by
  have h : 2 ^ 4 * (logStar k : ℝ) ^ (-(1 / 1000) : ℝ) ≤ (logStar k : ℝ) ^ (0 : ℝ) :=
    two_pow_mul_rpow_le (two_pow_le_cast hL) (by norm_num) (by norm_num)
  rw [rpow_zero] at h
  rw [gammaSeq]
  linarith [(by positivity : (0 : ℝ) ≤ (logStar k : ℝ) ^ (-(1 / 1000) : ℝ))]

private lemma three_mul_samplingHeight_le {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    3 * samplingHeight (gammaSeq k) + 6 ≤ logStar k := by
  have hx := two_pow_le_cast hL
  have hx1 : (1 : ℝ) ≤ logStar k := (one_le_pow₀ one_le_two).trans hx
  have hx0 : (0 : ℝ) < logStar k := one_pos.trans_le hx1
  have hγ0 := gammaSeq_pos hL
  have hN : (samplingHeight (gammaSeq k) : ℝ) ≤ (2 ^ 22 / gammaSeq k) ^ 600 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hpow : (2 ^ 22 / gammaSeq k) ^ 600 = 2 ^ 13200 * (logStar k : ℝ) ^ (3 / 5 : ℝ) := by
    rw [div_pow, ← pow_mul, gammaSeq, ← rpow_mul_natCast hx0.le,
      (by norm_num : (-(1 / 1000) : ℝ) * (600 : ℕ) = -(3 / 5)), rpow_neg hx0.le, div_inv_eq_mul]
  have h : 2 ^ (4 + 13200) * (logStar k : ℝ) ^ (3 / 5 : ℝ) ≤ (logStar k : ℝ) ^ (1 : ℝ) :=
    two_pow_mul_rpow_le hx (by norm_num) (by norm_num)
  have h1 : 1 ≤ 2 ^ 13200 * (logStar k : ℝ) ^ (3 / 5 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_rpow hx1 (by norm_num))
  rw [rpow_one, pow_add, mul_assoc] at h
  rw [hpow] at hN
  suffices 3 * (samplingHeight (gammaSeq k) : ℝ) + 6 ≤ logStar k by exact_mod_cast this
  generalize 2 ^ 13200 * (logStar k : ℝ) ^ (3 / 5 : ℝ) = c at hN h h1
  linarith only [hN, h, h1]

lemma containersConst_gammaSeq_le {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    containersConst (gammaSeq k) ≤ (k : ℝ) ^ (1 / 16 : ℝ) := by
  have hγ0 := gammaSeq_pos hL
  have h0 := containersConst_nonneg hγ0
  have hT : tower (3 * samplingHeight (gammaSeq k) + 5) ^ 16 ≤ k :=
    (tower_succ_pow_le (h := 3 * samplingHeight (gammaSeq k) + 4) (by grind)).trans
      ((tower_mono (three_mul_samplingHeight_le hL)).trans
        (tower_logStar_le (one_le_of_two_pow_le_logStar hL)))
  have h16 : containersConst (gammaSeq k) ^ 16 ≤ k := by
    grw [containersConst_le_tower hγ0 ((gammaSeq_le hL).trans (by norm_num))]
    exact_mod_cast hT
  rw [one_div, le_rpow_inv_iff_of_pos h0 (Nat.cast_nonneg _) (by norm_num), rpow_ofNat]
  exact h16

lemma rpow_neg_quarter_le_gammaSeq {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ gammaSeq k := by
  have hL1 : (1 : ℝ) ≤ logStar k := mod_cast (Nat.two_pow_pos _).trans_le hL
  rw [gammaSeq]
  exact (rpow_le_rpow_of_nonpos (by linarith) (mod_cast logStar_le k) (by norm_num)).trans
    (rpow_le_rpow_of_exponent_le hL1 (by norm_num))

/-! ### The error terms -/

lemma fineError_le_errorTerm {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) : fineError k ≤ errorTerm k := by
  have hx := two_pow_le_cast hL
  have hx1 : (1 : ℝ) ≤ logStar k := (one_le_pow₀ one_le_two).trans hx
  have hx0 : (0 : ℝ) < logStar k := one_pos.trans_le hx1
  have h1 : (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 ≤ 2 * (logStar k : ℝ) ^ (-(1 / 2000) : ℝ) := by
    have h : (k : ℝ) ^ (-(1 / 8) : ℝ) ≤ (logStar k : ℝ) ^ (-(1 / 2000) : ℝ) :=
      (rpow_le_rpow_of_nonpos hx0 (mod_cast logStar_le k) (by norm_num)).trans
        (rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    rw [div_le_iff₀ (log_pos one_lt_two)]
    nlinarith only [h, log_two_gt_d9, rpow_nonneg hx0.le (-(1 / 2000) : ℝ)]
  have hlog : log (1 / gammaSeq k) ≤ 2 * (logStar k : ℝ) ^ (1 / 2000 : ℝ) := by
    rw [gammaSeq, one_div, rpow_neg hx0.le, inv_inv, log_rpow hx0]
    grw [log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2000)]
    exact le_of_eq (by ring)
  have h2 : 30 * gammaSeq k * log (1 / gammaSeq k) ≤
      60 * (logStar k : ℝ) ^ (-(1 / 2000) : ℝ) := by
    have := gammaSeq_pos hL
    grw [hlog, gammaSeq, (by norm_num : (-(1 / 2000) : ℝ) = -(1 / 1000) + 1 / 2000), rpow_add hx0]
    exact le_of_eq (by ring)
  have h3 : 2 ^ 6 * (logStar k : ℝ) ^ (-(1 / 2000) : ℝ) ≤
      (logStar k : ℝ) ^ (-(1 / 4000) : ℝ) :=
    two_pow_mul_rpow_le hx (by norm_num) (by norm_num)
  rw [fineError, errorTerm]
  grw [h1, h2, ← h3, ← add_mul]
  gcongr
  norm_num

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

lemma lowerError_le_errorTerm {k : ℕ} (hL : 2 ^ 40000 ≤ logStar k) :
    lowerError k ≤ errorTerm k := by
  have hx := two_pow_le_cast hL
  have hx0 : (0 : ℝ) < logStar k := (by positivity : (0 : ℝ) < 2 ^ 40000).trans_le hx
  have h : 2 ^ 14 * (logStar k : ℝ) ^ (-(1 - 2 * alpha)) ≤
      (logStar k : ℝ) ^ (-(1 / 4000) : ℝ) :=
    two_pow_mul_rpow_le hx (by norm_num [alpha]) (by norm_num [alpha])
  grw [lowerError_le (one_le_of_two_pow_le_logStar hL), errorTerm, ← h,
    six_thousand_div_log_two_le,
    rpow_le_rpow_of_nonpos hx0 (mod_cast logStar_le k) (by norm_num [alpha])]

end CountingDoubling
