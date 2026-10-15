/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Containers.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Parameters of the main theorem

The exponent `α`, the sequence `γ(k)` tending to zero, the inequalities that make `k` large
enough for the container argument, and the resulting error terms.

## Main definitions

* `alpha`: the exponent `α = 1 / 2000` in the hypothesis `m ≤ k ^ (1 + α)`.
* `logBoxBound k`: an upper bound for the logarithm of the size of the box.
* `gammaSeq k`: the parameter `γ` used for `k`, the reciprocal of the largest `j ≥ 9` with
  `j ^ 4 ≤ k` and `containersConst (1 / j) ≤ k ^ (1 / 16)`.
* `IsLarge k`: the inequalities required of `k`.
* `fineError`, `crudeError`, `upperError`, `lowerError`, `mainError`: the exponents `ε(k)` in the
  factors `2 ^ (ε(k) * k)`.

## Main statements

* `eventually_isLarge`: all large `k` satisfy `IsLarge k`.
* `tendsto_mainError`: `mainError k → 0`.
-/

@[expose] public section

open Filter Real Topology

namespace CountingDoubling

/-- The exponent `α` of the main theorem. -/
noncomputable def alpha : ℝ := 1 / 2000

/-- An upper bound for `log |[-s, s]^d|` when `m ≤ k ^ (1 + α)`. -/
noncomputable def logBoxBound (k : ℕ) : ℝ :=
  2 * (k : ℝ) ^ alpha * (2 + 10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20 + log k)

open scoped Classical in
/-- The largest `j ≥ 9` with `j ^ 4 ≤ k` and `containersConst (1 / j) ≤ k ^ (1 / 16)`, or `9`
if there is none. -/
noncomputable def gammaIndex (k : ℕ) : ℕ :=
  max 9 (Nat.findGreatest
    (fun j ↦ 9 ≤ j ∧ (j : ℝ) ^ 4 ≤ k ∧ containersConst (1 / j) ≤ (k : ℝ) ^ (1 / 16 : ℝ)) k)

/-- The parameter `γ` used for sets of size `k`. -/
noncomputable def gammaSeq (k : ℕ) : ℝ :=
  1 / gammaIndex k

/-- The inequalities that make `k` large enough for the container argument. -/
def IsLarge (k : ℕ) : Prop :=
  logBoxBound k ≤ √k ∧
  80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k ∧
  (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤
    (k : ℝ) ^ (13 / 16 : ℝ) ∧
  containersConst (gammaSeq k) ≤ (k : ℝ) ^ (1 / 16 : ℝ) ∧
  (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ gammaSeq k

/-- The error exponent for large `k`. -/
noncomputable def fineError (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2 + 30 * gammaSeq k * log (1 / gammaSeq k)

/-- The error exponent from counting all `k`-subsets of the box. -/
noncomputable def crudeError (k : ℕ) : ℝ :=
  k * logb 2 (2 * (exp (10 ^ 59 * (2 * (k : ℝ) ^ alpha) ^ 20) * k) + 1)

open scoped Classical in
/-- The error exponent of the upper bound. -/
noncomputable def upperError (k : ℕ) : ℝ :=
  if IsLarge k then fineError k else crudeError k

/-- The error exponent of the lower bound. -/
noncomputable def lowerError (k : ℕ) : ℝ :=
  logb 2 (64 * (k : ℝ) ^ (3 * (1 + alpha)) * (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha)) / k

/-- The error exponent of the main theorem. -/
noncomputable def mainError (k : ℕ) : ℝ :=
  max (upperError k) (lowerError k)

lemma alpha_pos : 0 < alpha := by
  norm_num [alpha]

private lemma nine_le_gammaIndex (k : ℕ) : (9 : ℝ) ≤ gammaIndex k := by
  have h : 9 ≤ gammaIndex k := le_max_left 9 _
  exact mod_cast h

lemma gammaSeq_pos (k : ℕ) : 0 < gammaSeq k :=
  one_div_pos.2 (by linarith [nine_le_gammaIndex k])

lemma gammaSeq_le (k : ℕ) : gammaSeq k ≤ 1 / 9 :=
  one_div_le_one_div_of_le (by norm_num) (nine_le_gammaIndex k)

/-! ### Powers of `k` -/

private lemma eventually_const_mul_rpow_le (C : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ p ≤ (k : ℝ) ^ q := by
  have h : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (q - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop C, eventually_gt_atTop 0] with k hk hk0
  have hk' : (0 : ℝ) < k := mod_cast hk0
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hk', sub_add_cancel]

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

private lemma eventually_logBoxBound_le_sqrt : ∀ᶠ k : ℕ in atTop, logBoxBound k ≤ √k := by
  filter_upwards [eventually_const_mul_rpow_le boxConst (p := 21 * alpha) (q := 1 / 2)
    (by norm_num [alpha]), eventually_ge_atTop 1] with k hk hk1
  have h21 : (k : ℝ) ^ (21 * alpha) = ((k : ℝ) ^ alpha) ^ 21 :=
    mod_cast rpow_natCast_mul_alpha k 21
  rw [Real.sqrt_eq_rpow]
  exact (logBoxBound_le_pow hk1).trans (h21 ▸ hk)

private lemma eventually_quarter_le : ∀ᶠ k : ℕ in atTop,
    80 * (2 * (k : ℝ) ^ alpha + 1) ^ 2 * (k : ℝ) ^ (1 / 4 : ℝ) ≤ k := by
  filter_upwards [eventually_const_mul_rpow_le 720 (p := 2 * alpha + 1 / 4) (q := 1)
    (by norm_num [alpha]), eventually_ge_atTop 1] with k hk hk1
  have hx := one_le_rpow_alpha hk1
  have h2 : (k : ℝ) ^ (2 * alpha) = ((k : ℝ) ^ alpha) ^ 2 := mod_cast rpow_natCast_mul_alpha k 2
  rw [Real.rpow_one, Real.rpow_add (mod_cast hk1), h2] at hk
  set x := (k : ℝ) ^ alpha
  refine le_trans ?_ hk
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (2 * x + 1) ^ 2 ≤ (3 * x) ^ 2)
    (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ))]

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

private lemma eventually_containers_le : ∀ᶠ k : ℕ in atTop,
    (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3) ≤
      (k : ℝ) ^ (13 / 16 : ℝ) := by
  filter_upwards [eventually_const_mul_rpow_le (2 ^ 208 * boxConst ^ 2)
    (p := 241 * alpha + 1 / 2) (q := 13 / 16) (by norm_num [alpha]),
    eventually_ge_atTop 1] with k hk hk1
  have h241 : (k : ℝ) ^ (241 * alpha) = ((k : ℝ) ^ alpha) ^ 241 :=
    mod_cast rpow_natCast_mul_alpha k 241
  rw [Real.rpow_add (mod_cast hk1), h241, ← Real.sqrt_eq_rpow] at hk
  calc (2 * (k : ℝ) ^ alpha) ^ containersExp * √((k : ℝ) ^ (3 * alpha) * k * logBoxBound k ^ 3)
      ≤ (2 * (k : ℝ) ^ alpha) ^ 208 * (boxConst ^ 2 * ((k : ℝ) ^ alpha) ^ 33 * √k) := by
        simp only [containersExp, fewTranslatesExp, Nat.reduceAdd]
        gcongr
        exact sqrt_mul_logBoxBound_le hk1
    _ = 2 ^ 208 * boxConst ^ 2 * (((k : ℝ) ^ alpha) ^ 241 * √k) := by ring
    _ ≤ (k : ℝ) ^ (13 / 16 : ℝ) := hk

/-! ### The sequence `γ(k)` -/

private lemma le_max_findGreatest_and_spec {P : ℕ → Prop} [DecidablePred P] {n j k : ℕ}
    (hn : n ≤ j) (hjk : j ≤ k) (hP : P j) :
    j ≤ max n (Nat.findGreatest P k) ∧ P (max n (Nat.findGreatest P k)) := by
  have h := Nat.le_findGreatest hjk hP
  rw [max_eq_right (hn.trans h)]
  exact ⟨h, Nat.findGreatest_spec hjk hP⟩

open scoped Classical in
private lemma gammaIndex_spec {k j : ℕ} (hj : 9 ≤ j) (h4 : (j : ℝ) ^ 4 ≤ k)
    (hc : containersConst (1 / j) ≤ (k : ℝ) ^ (1 / 16 : ℝ)) :
    j ≤ gammaIndex k ∧ (gammaIndex k : ℝ) ^ 4 ≤ k ∧
      containersConst (1 / gammaIndex k) ≤ (k : ℝ) ^ (1 / 16 : ℝ) := by
  have hjk : j ≤ k := (Nat.le_self_pow (by norm_num) j).trans (mod_cast h4)
  obtain ⟨h₁, -, h₂⟩ := le_max_findGreatest_and_spec (P := fun j : ℕ ↦ 9 ≤ j ∧
    (j : ℝ) ^ 4 ≤ k ∧ containersConst (1 / j) ≤ (k : ℝ) ^ (1 / 16 : ℝ)) hj hjk ⟨hj, h4, hc⟩
  exact ⟨h₁, h₂⟩

private lemma eventually_gammaIndex_spec {J : ℕ} (hJ : 9 ≤ J) :
    ∀ᶠ k : ℕ in atTop, J ≤ gammaIndex k ∧ (gammaIndex k : ℝ) ^ 4 ≤ k ∧
      containersConst (1 / gammaIndex k) ≤ (k : ℝ) ^ (1 / 16 : ℝ) := by
  have h : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_ge_atTop (containersConst (1 / J)),
    eventually_ge_atTop (J ^ 4)] with k hk hk4
  exact gammaIndex_spec hJ (mod_cast hk4) hk

private lemma rpow_neg_quarter_le {k j : ℕ} (hj : (0 : ℝ) < j) (h4 : (j : ℝ) ^ 4 ≤ k) :
    (k : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 / j := by
  have h : (j : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    refine Eq.trans_le ?_ (Real.rpow_le_rpow (by positivity) h4 (by norm_num))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]
    norm_num
  rw [Real.rpow_neg (Nat.cast_nonneg k), one_div (j : ℝ)]
  exact inv_anti₀ hj h

/-- All large `k` satisfy `IsLarge k`. -/
lemma eventually_isLarge : ∀ᶠ k in atTop, IsLarge k := by
  filter_upwards [eventually_logBoxBound_le_sqrt, eventually_quarter_le,
    eventually_containers_le, eventually_gammaIndex_spec le_rfl] with k h1 h2 h3 h4
  obtain ⟨-, h4, h5⟩ := h4
  exact ⟨h1, h2, h3, h5, rpow_neg_quarter_le (by linarith [nine_le_gammaIndex k]) h4⟩

lemma tendsto_gammaSeq : Tendsto gammaSeq atTop (𝓝 0) := by
  have h : Tendsto gammaIndex atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro J
    filter_upwards [eventually_gammaIndex_spec (le_max_right J 9)] with k hk
    obtain ⟨hk, -⟩ := hk
    exact (le_max_left J 9).trans hk
  exact tendsto_one_div_atTop_nhds_zero_nat.comp h

/-! ### The error terms -/

private lemma tendsto_fineError : Tendsto fineError atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 8) : ℝ) / log 2) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop).div_const (log 2)
  have h2 : Tendsto (fun k ↦ gammaSeq k * log (gammaSeq k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.tendsto 0).comp tendsto_gammaSeq
  have h3 := h1.add (h2.const_mul (-30))
  rw [mul_zero, add_zero] at h3
  refine h3.congr ?_
  intro k
  rw [fineError, one_div (gammaSeq k), Real.log_inv]
  ring

lemma tendsto_upperError : Tendsto upperError atTop (𝓝 0) := by
  refine tendsto_fineError.congr' ?_
  filter_upwards [eventually_isLarge] with k hk
  rw [upperError, ite_eq_left hk]

private lemma lowerError_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ lowerError k := by
  have hx := one_le_rpow_alpha hk
  have h1 : 1 ≤ (k : ℝ) ^ (3 * (1 + alpha)) :=
    Real.one_le_rpow (mod_cast hk) (by linarith [alpha_pos])
  have h2 : 1 ≤ (4 * (k : ℝ) ^ alpha) ^ (2 * (k : ℝ) ^ alpha) :=
    Real.one_le_rpow (by linarith) (by linarith)
  refine div_nonneg (Real.logb_nonneg one_lt_two ?_) (Nat.cast_nonneg k)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h1) h2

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

lemma tendsto_lowerError : Tendsto lowerError atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ 6074 / log 2 * (k : ℝ) ^ (-(1 - 2 * alpha))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num [alpha] : 0 < 1 - 2 * alpha)).comp
      tendsto_natCast_atTop_atTop).const_mul (6074 / log 2)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with k hk using lowerError_nonneg hk
  · filter_upwards [eventually_ge_atTop 1] with k hk using lowerError_le hk

/-- The error exponent of the main theorem tends to zero. -/
lemma tendsto_mainError : Tendsto mainError atTop (𝓝 0) := by
  have h := tendsto_upperError.max tendsto_lowerError
  rwa [max_self] at h

end CountingDoubling
