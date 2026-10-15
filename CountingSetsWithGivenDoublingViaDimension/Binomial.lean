/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CountingSetsWithGivenDoublingViaDimension.DimDoubling
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binomial calculations

Appendix A of the paper. With `σ = m / k`, a dimension `d` allowed by Freiman's lemma and
`1 ≤ r ≤ d`, the number of `k`-subsets of a container of size
`(1 + 5 * γ) * (m - (d - r) * k) / (r + 1)` is at most
`2 ^ (30 * γ * log (1 / γ) * k) * (λ_{k,m}(d)).choose (k - d + 1)`.

The paper asks for `k` large, `σ ≤ k ^ α` and `γ > k ^ (-1 / 2)`. Here these are replaced by the
inequalities the proofs use: `(d + 1) ^ 2 ≤ k`, `σ ^ 2 ≤ γ * k`, `1 ≤ γ ^ 2 * k` and
`(2 * σ) ^ (d - 1) ≤ 2 ^ (4 * γ * log (1 / γ) * k)`. Binomial coefficients with a real upper
index are taken at its floor.

## Main statements

* `progLength_add_eq`, `le_progLength`, `progLength_le`: the size of `λ_{k,m}(d)`.
* `choose_floor_le_choose_floor`: Lemma A.2.
* `choose_floor_le_choose_progLength`: Lemma A.3.
* `choose_floor_le_main`: Lemma A.1.
-/

public section

open Finset Real

namespace CountingDoubling

variable {k m d r : ℕ} {γ : ℝ}

/-! ### The size of `λ_{k,m}(d)` -/

private lemma le_half (hd : 1 ≤ d) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    k ≤ (m + (d + 1).choose 2 - (d - 1) * k) / 2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.le_div_iff_mul_le two_pos, Nat.add_sub_cancel]
  grind

private lemma half_le (hd : 1 ≤ d) (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    (m + (d + 1).choose 2 - (d - 1) * k) / 2 ≤ m := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h3 : (e + 1 + 1).choose 2 ≤ m + e * k := by
    linarith [two_mul_choose_two (e + 1), Nat.mul_le_mul_left (e + 1) hdk]
  rw [Nat.add_sub_cancel]
  grind

/-- `λ_{k,m}(d) + d - 1 = ⌊(m - (d - 1) * k + (d + 1).choose 2) / 2⌋`. -/
lemma progLength_add_eq (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    progLength k m d + d = (m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1 := by
  rw [progLength]
  grind [le_half hd h]

/-- `λ_{k,m}(d) ≥ k - d + 1`. -/
lemma le_progLength (hd : 1 ≤ d) (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    k - d + 1 ≤ progLength k m d := by
  rw [progLength]
  grind [le_half hd h]

/-- `λ_{k,m}(d) ≤ m`. -/
lemma progLength_le (hd : 1 ≤ d) (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    progLength k m d ≤ m := by
  rw [progLength]
  grind [half_le hd hdk h]

/-! ### Ratios of binomial coefficients -/

private lemma choose_succ_le_mul {n k : ℕ} {c : ℝ} (hkn : k ≤ n)
    (hc : (n + 1 : ℝ) ≤ c * (n + 1 - k)) : ((n + 1).choose k : ℝ) ≤ c * n.choose k := by
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have h1 : (n.choose k : ℝ) * (n + 1) = (n + 1).choose k * (n + 1 - k) := by
    rw [← Nat.cast_add_one, ← Nat.cast_sub (by grind : k ≤ n + 1)]
    exact_mod_cast Nat.choose_mul_succ_eq n k
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < n + 1 - k)
  rw [← h1]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (n.choose k))]

private lemma choose_add_le_pow_mul {b k : ℕ} {c : ℝ} (hkb : k ≤ b) (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, b ≤ n → (n + 1 : ℝ) ≤ c * (n + 1 - k)) (j : ℕ) :
    ((b + j).choose k : ℝ) ≤ c ^ j * b.choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (choose_succ_le_mul (by grind) (hc _ (by grind))).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr
    exact ih

private lemma choose_add_le_inv_pow_mul {a k : ℕ} (hγ : 0 < γ) (hγ' : γ ≤ 2 / 3) (hka : k ≤ a)
    (ha : 3 * γ * k ≤ a + 1 - k) (j : ℕ) :
    ((a + j).choose k : ℝ) ≤ (1 / γ) ^ j * a.choose k := by
  refine choose_add_le_pow_mul hka (by positivity) ?_ j
  intro n hn
  have hn' : (a : ℝ) ≤ n := by exact_mod_cast hn
  have hka' : (k : ℝ) ≤ a := by exact_mod_cast hka
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hγ]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - γ - 1 / 3) (by linarith : (0 : ℝ) ≤ n + 1 - k)]

private lemma choose_add_le_exp_mul {b k : ℕ} (hkb : k ≤ b) (j : ℕ) :
    ((b + j).choose k : ℝ) ≤ exp (j * (k / (b + 1 - k))) * b.choose k := by
  have hkb' : (k : ℝ) ≤ b := by exact_mod_cast hkb
  have hpos : (0 : ℝ) < b + 1 - k := by linarith
  have hc (n : ℕ) (hn : b ≤ n) : (n + 1 : ℝ) ≤ (1 + k / (b + 1 - k)) * (n + 1 - k) := by
    have hn' : (b : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (k : ℝ) / (b + 1 - k) * (b + 1 - k) ≤ k / (b + 1 - k) * (n + 1 - k) := by gcongr
    linarith [div_mul_cancel₀ (k : ℝ) hpos.ne']
  refine (choose_add_le_pow_mul hkb (by positivity) hc j).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((k : ℝ) / (b + 1 - k))]) j

private lemma choose_add_add_le (k t j : ℕ) :
    (k + t + j).choose k ≤ (k + t).choose k * (k + j).choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Nat.choose_mul_succ_eq (k + t + j) k
    have h2 := Nat.choose_mul_succ_eq (k + j) k
    rw [(by grind : k + t + j + 1 - k = t + j + 1)] at h1
    rw [(by grind : k + j + 1 - k = j + 1)] at h2
    have h3 : (k + t + j + 1) * (j + 1) ≤ (k + j + 1) * (t + j + 1) := by
      nlinarith [Nat.zero_le (k * t)]
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < (t + j + 1) * (j + 1))
    calc (k + t + j + 1).choose k * ((t + j + 1) * (j + 1))
        = (k + t + j).choose k * (k + t + j + 1) * (j + 1) := by rw [h1]; ring
      _ = (k + t + j).choose k * ((k + t + j + 1) * (j + 1)) := by ring
      _ ≤ (k + t).choose k * (k + j).choose k * ((k + j + 1) * (t + j + 1)) := by gcongr
      _ = (k + t).choose k * ((k + j).choose k * (k + j + 1)) * (t + j + 1) := by ring
      _ = (k + t).choose k * (k + j + 1).choose k * ((t + j + 1) * (j + 1)) := by rw [h2]; ring

private lemma choose_add_le_mul {b k : ℕ} (hkb : k ≤ b) (j : ℕ) :
    (b + j).choose k ≤ b.choose k * (k + j).choose k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkb
  exact choose_add_add_le k t j

private lemma choose_le_exp_mul_div_pow {n j : ℕ} (hj : 1 ≤ j) :
    (n.choose j : ℝ) ≤ (exp 1 * n / j) ^ j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  calc (n.choose j : ℝ) ≤ n ^ j / j.factorial := Nat.choose_le_pow_div j n
    _ = (n / j) ^ j * (j ^ j / j.factorial) := by rw [div_pow]; field_simp
    _ ≤ (n / j) ^ j * exp j := by gcongr; exact pow_div_factorial_le_exp _ j.cast_nonneg j
    _ = (exp 1 * n / j) ^ j := by rw [← exp_one_pow, ← mul_pow]; ring

private lemma choose_add_le_inv_pow {k j : ℕ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5) (hj : 1 ≤ j)
    (hkj : 10 * γ * k ≤ j) : ((k + j).choose k : ℝ) ≤ (1 / γ) ^ j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Nat.choose_symm_add]
  refine (choose_le_exp_mul_div_pow hj).trans (pow_le_pow_left₀ (by positivity) ?_ j)
  rw [div_le_div_iff₀ hj' hγ]
  push_cast
  have he := exp_one_lt_d9
  nlinarith [mul_nonneg (exp_pos 1).le (by nlinarith : 0 ≤ 3 / 10 * j - (k + j) * γ),
    mul_nonneg hj'.le (by linarith : 0 ≤ 3 - exp 1)]

private lemma choose_le_mul_choose_pred {n j k m : ℕ} (hk : 0 < k) (hnm : n + 1 ≤ m)
    (hjk : k ≤ 2 * (j + 1)) :
    ((n + 1).choose (j + 1) : ℝ) ≤ 2 * (m / k) * n.choose j := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((n : ℝ) + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have h4 : (n : ℝ) + 1 ≤ m / k * k := by
    rw [div_mul_cancel₀ _ hk'.ne']
    exact_mod_cast hnm
  have h2 : (n : ℝ) + 1 ≤ 2 * (m / k) * (j + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (mod_cast hjk : (k : ℝ) ≤ 2 * (j + 1))
      (by positivity : (0 : ℝ) ≤ m / k)]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < j + 1)
  rw [← h1]
  linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (n.choose j))]

private lemma choose_le_pow_mul_choose_sub {b k m i : ℕ} (hkb : k ≤ b) (hbm : b ≤ m)
    (hik : 2 * i ≤ k) :
    (b.choose k : ℝ) ≤ (2 * (m / k)) ^ i * (b - i).choose (k - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := choose_le_mul_choose_pred (n := b - (i + 1)) (j := k - (i + 1)) (m := m)
      (k := k) (by grind) (by grind) (by grind)
    rw [(by grind : b - (i + 1) + 1 = b - i), (by grind : k - (i + 1) + 1 = k - i)] at h1
    refine (ih (by grind)).trans ?_
    rw [pow_succ, mul_assoc]
    gcongr

/-! ### Exponential bounds -/

private lemma inv_pow_le_exp {j : ℕ} {t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hjt : (j : ℝ) ≤ t) :
    (1 / γ) ^ j ≤ exp (t * log (1 / γ)) := by
  have hlog : 0 ≤ log (1 / γ) := log_nonneg ((one_le_div hγ).2 hγ')
  rw [← exp_log (pow_pos (by positivity : 0 < 1 / γ) j), log_pow]
  exact exp_le_exp.2 (by gcongr)

private lemma exp_le_two_rpow {x y : ℝ} (h : x ≤ log 2 * y) : exp x ≤ 2 ^ y := by
  rw [rpow_def_of_pos two_pos]
  exact exp_le_exp.2 h

private lemma one_le_log_inv (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5) : 1 ≤ log (1 / γ) := by
  rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hγ]
  nlinarith [exp_one_lt_three]

private lemma inv_pow_ceil_le_two_rpow {s : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (hs : 1 ≤ s) :
    (1 / γ) ^ ⌈2 * s⌉₊ ≤ (2 : ℝ) ^ (10 * s * log (1 / γ)) := by
  have hlog : 0 ≤ log (1 / γ) := log_nonneg ((one_le_div hγ).2 hγ')
  have hceil : (⌈2 * s⌉₊ : ℝ) ≤ 3 * s := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * s)]
  refine (inv_pow_le_exp hγ hγ' hceil).trans (exp_le_two_rpow ?_)
  nlinarith [mul_nonneg (by linarith : 0 ≤ s) hlog, log_two_gt_d9]

/-! ### Lemma A.2 -/

private lemma container_sub_eq {M K D R : ℝ} (g : ℝ) (hR : 0 ≤ R) :
    g * ((M - (D - R) * K) / (R + 1)) - g * ((M - (D - 1) * K) / 2) =
      g * (R - 1) / (2 * (R + 1)) * ((D + 1) * K - M) := by
  have : R + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma container_le_add {M K D R s : ℝ} (hR : 1 ≤ R) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hs : 0 ≤ s) (hη : (D + 1) * K - M ≤ s) :
    (1 + 5 * γ) * ((M - (D - R) * K) / (R + 1)) ≤ (1 + 5 * γ) * ((M - (D - 1) * K) / 2) + s := by
  have h := container_sub_eq (M := M) (K := K) (D := D) (1 + 5 * γ) (by linarith : 0 ≤ R)
  have hc0 : 0 ≤ (1 + 5 * γ) * (R - 1) / (2 * (R + 1)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hR)) (by positivity)
  have hc1 : (1 + 5 * γ) * (R - 1) / (2 * (R + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - (1 + 5 * γ)) (sub_nonneg.2 hR)]
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) hs, mul_nonneg hc0 (sub_nonneg.2 hη)]

private lemma one_add_mul_le_container {M K D s : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hK : 0 ≤ K) (hη : (D + 1) * K - M ≤ 2 * s) (hs : s ≤ γ * K) :
    (1 + 3 * γ) * K ≤ (1 + 5 * γ) * ((M - (D - 1) * K) / 2) := by
  have h1 : (1 - γ) * K ≤ (M - (D - 1) * K) / 2 := by linarith
  nlinarith [mul_nonneg (mul_nonneg hγ.le (by linarith : 0 ≤ 1 - 5 * γ)) hK,
    mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + 5 * γ)]

private lemma floor_add_le_floor_add_ceil {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌊x + y⌋₊ ≤ ⌊x⌋₊ + ⌈y⌉₊ := by
  rw [← Nat.lt_add_one_iff, Nat.floor_lt (by positivity)]
  push_cast
  linarith [Nat.lt_floor_add_one x, Nat.le_ceil y]

private lemma succ_mul_sub_le (hdk : d + 1 ≤ k) (h : (d + 1) * k ≤ m + (d + 1).choose 2) :
    ((d : ℝ) + 1) * k - m ≤ 2 * ((m : ℝ) / k) ^ 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_pos d).trans_le hdk
  have h1 := dim_le_doubling_add hdk h
  have h2 : (d : ℝ) + 1 ≤ (m + 2 * ((m : ℝ) / k) ^ 2) / k := by
    rw [add_div]
    linarith
  linarith [(le_div_iff₀ hk).1 h2]

private lemma one_le_doubling_sq (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) : 1 ≤ ((m : ℝ) / k) ^ 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_pos d).trans_le hdk
  exact one_le_pow₀ ((one_le_div hk).2
    (by exact_mod_cast (by grind [three_mul_le_two_mul hd hdk h] : k ≤ m)))

private lemma succ_le_of_sq_le (hdk : (d + 1) ^ 2 ≤ k) : d + 1 ≤ k :=
  (Nat.le_self_pow two_ne_zero _).trans hdk

private lemma le_container_and_floor_le (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) (hr : r ∈ Icc 1 d) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hσγ : ((m : ℝ) / k) ^ 2 ≤ γ * k) :
    (1 + 3 * γ) * k ≤ (1 + 5 * γ) * ((m - (d - 1) * k) / 2) ∧
      ⌊(1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))⌋₊ ≤
        ⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊ + ⌈2 * ((m : ℝ) / k) ^ 2⌉₊ := by
  have hη := succ_mul_sub_le (succ_le_of_sq_le hdk) h
  obtain ⟨hr1, -⟩ := mem_Icc.1 hr
  have hx₁ := one_add_mul_le_container hγ hγ' k.cast_nonneg hη hσγ
  refine ⟨hx₁, (Nat.floor_le_floor ?_).trans (floor_add_le_floor_add_ceil
    (k.cast_nonneg.trans ((le_mul_of_one_le_left k.cast_nonneg (by linarith)).trans hx₁))
    (by positivity))⟩
  exact container_le_add (D := d) (by exact_mod_cast hr1) hγ hγ' (by positivity) hη

/-- **Lemma A.2**. Up to a factor `2 ^ (10 * σ ^ 2 * log (1 / γ))`, the container bound is
largest at `r = 1`. -/
theorem choose_floor_le_choose_floor (hd : 1 ≤ d) (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) (hr : r ∈ Icc 1 d) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hσγ : ((m : ℝ) / k) ^ 2 ≤ γ * k) :
    ((⌊(1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))⌋₊.choose k : ℕ) : ℝ) ≤
      2 ^ (10 * ((m : ℝ) / k) ^ 2 * log (1 / γ)) *
        (⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊.choose k : ℕ) := by
  have hσ := one_le_doubling_sq hd (succ_le_of_sq_le hdk) h
  obtain ⟨hx₁, hfl⟩ := le_container_and_floor_le hdk h hr hγ hγ' hσγ
  have hx₀ : (k : ℝ) ≤ (1 + 5 * γ) * ((m - (d - 1) * k) / 2) :=
    (le_mul_of_one_le_left k.cast_nonneg (by linarith)).trans hx₁
  calc ((⌊(1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))⌋₊.choose k : ℕ) : ℝ)
      ≤ ((⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊ + ⌈2 * ((m : ℝ) / k) ^ 2⌉₊).choose k : ℕ) := by
        exact_mod_cast Nat.choose_le_choose k hfl
    _ ≤ (1 / γ) ^ ⌈2 * ((m : ℝ) / k) ^ 2⌉₊ *
        (⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊.choose k : ℕ) :=
        choose_add_le_inv_pow_mul hγ (by linarith) (Nat.le_floor hx₀)
          (by linarith [Nat.lt_floor_add_one ((1 + 5 * γ) * ((m - (d - 1) * k) / 2))]) _
    _ ≤ _ := by
        gcongr
        exact inv_pow_ceil_le_two_rpow hγ (by linarith) hσ

/-! ### Lemma A.3 -/

private lemma choose_le_exp_mul_of_lt_four {a b k : ℕ} (hkb : k ≤ b) (hγ : 0 < γ)
    (hγ' : γ ≤ 1 / 5) (hγk : 1 ≤ γ * k) (hab : (a : ℝ) < b + 1 + 10 * γ * k) :
    (a.choose k : ℝ) ≤ exp (11 * γ * k * log (1 / γ)) * b.choose k := by
  have hj1 : 10 * γ * k ≤ (⌊10 * γ * k⌋₊ + 1 : ℕ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hj2 : ((⌊10 * γ * k⌋₊ + 1 : ℕ) : ℝ) ≤ 11 * γ * k := by
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 10 * γ * k)]
  have haj : a ≤ b + (⌊10 * γ * k⌋₊ + 1) := by
    rw [← Nat.lt_add_one_iff, ← Nat.cast_lt (α := ℝ)]
    push_cast
    linarith [Nat.lt_floor_add_one (10 * γ * k)]
  calc (a.choose k : ℝ) ≤ (b + (⌊10 * γ * k⌋₊ + 1)).choose k := by
        exact_mod_cast Nat.choose_le_choose k haj
    _ ≤ b.choose k * (k + (⌊10 * γ * k⌋₊ + 1)).choose k := by
        exact_mod_cast choose_add_le_mul hkb _
    _ ≤ b.choose k * (1 / γ) ^ (⌊10 * γ * k⌋₊ + 1) := by
        gcongr
        exact choose_add_le_inv_pow hγ hγ' (by grind) hj1
    _ ≤ b.choose k * exp (11 * γ * k * log (1 / γ)) := by
        gcongr
        exact inv_pow_le_exp hγ (by linarith) hj2
    _ = exp (11 * γ * k * log (1 / γ)) * b.choose k := mul_comm _ _

private lemma one_add_mul_le_mul_div {k : ℕ} {N : ℝ} (hγ : 0 < γ) (hγk : 1 ≤ γ * k)
    (hN : 4 * k ≤ N) : (1 + 5 * γ * N / 2) * k ≤ 11 * γ * k * (N / 4) := by
  have h3 : 4 ≤ γ * N := by nlinarith [mul_le_mul_of_nonneg_left hN hγ.le]
  nlinarith [mul_nonneg k.cast_nonneg (sub_nonneg.2 h3)]

private lemma choose_le_exp_mul_of_four_le {a b k : ℕ} {N : ℝ} (hkb : k ≤ b) (hγ : 0 < γ)
    (hγk : 1 ≤ γ * k) (hN : 4 * k ≤ N) (hNb : N / 2 < b + 1)
    (hab : (a : ℝ) < b + 1 + 5 * γ * N / 2) (hba : b ≤ a) :
    (a.choose k : ℝ) ≤ exp (11 * γ * k) * b.choose k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hba
  refine (choose_add_le_exp_mul hkb j).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (Nat.cast_nonneg _))
  push_cast at hab
  have h1 : (j : ℝ) * k ≤ (1 + 5 * γ * N / 2) * k := by gcongr; linarith
  have h2 : 11 * γ * k * (N / 4) ≤ 11 * γ * k * (b + 1 - k) := by gcongr; linarith
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith [one_add_mul_le_mul_div hγ hγk hN]

private lemma choose_floor_le_exp_mul {b k : ℕ} {N : ℝ} (hkb : k ≤ b) (hγ : 0 < γ)
    (hγ' : γ ≤ 1 / 5) (hγk : 1 ≤ γ * k) (hN0 : 0 ≤ N) (hNb : N / 2 < b + 1) :
    (⌊(1 + 5 * γ) * (N / 2)⌋₊.choose k : ℝ) ≤ exp (11 * γ * k * log (1 / γ)) * b.choose k := by
  have ha : (⌊(1 + 5 * γ) * (N / 2)⌋₊ : ℝ) < b + 1 + 5 * γ * N / 2 := by
    linarith [Nat.floor_le (by positivity : 0 ≤ (1 + 5 * γ) * (N / 2))]
  have hL := one_le_log_inv hγ hγ'
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rcases lt_or_ge N (4 * k) with hN | hN
  · exact choose_le_exp_mul_of_lt_four hkb hγ hγ' hγk (by nlinarith)
  rcases le_total ⌊(1 + 5 * γ) * (N / 2)⌋₊ b with hab | hba
  · refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp (by positivity)))
    exact_mod_cast Nat.choose_le_choose k hab
  · exact (choose_le_exp_mul_of_four_le hkb hγ hγk hN hNb ha hba).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hL))
        (Nat.cast_nonneg _))

private lemma exp_le_two_rpow_mul (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5) (k : ℕ) :
    exp (11 * γ * k * log (1 / γ)) ≤ 2 ^ (16 * γ * log (1 / γ) * k) := by
  have hL := one_le_log_inv hγ hγ'
  refine exp_le_two_rpow ?_
  nlinarith [mul_nonneg (mul_nonneg hγ.le k.cast_nonneg) (by linarith : 0 ≤ log (1 / γ)),
    log_two_gt_d9]

private lemma two_mul_choose_le (hdk : (d + 1) ^ 2 ≤ k) : 2 * (d + 1).choose 2 ≤ k := by
  rw [two_mul_choose_two]
  nlinarith

private lemma sub_mul_le (hd : 1 ≤ d) (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) : (d - 1) * k ≤ m := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  grind [two_mul_choose_le hdk]

private lemma sub_mul_nonneg (hd : 1 ≤ d) (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) : (0 : ℝ) ≤ m - (d - 1) * k := by
  rw [sub_nonneg]
  exact_mod_cast sub_mul_le hd hdk h

private lemma sub_mul_div_two_lt (hd : 1 ≤ d) :
    ((m : ℝ) - (d - 1) * k) / 2 <
      ((m + (d + 1).choose 2 - (d - 1) * k) / 2 : ℕ) + 1 := by
  have h1 : m < 2 * ((m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1) + (d - 1) * k := by grind
  have h2 : (m : ℝ) < 2 * (((m + (d + 1).choose 2 - (d - 1) * k) / 2 : ℕ) + 1) + (d - 1) * k := by
    exact_mod_cast h1
  linarith

private lemma half_sub_eq_progLength (hd : 1 ≤ d) :
    (m + (d + 1).choose 2 - (d - 1) * k) / 2 - (d - 1) = progLength k m d := by
  rw [progLength]
  grind

/-- **Lemma A.3**. The container bound at `r = 1` is at most
`2 ^ (20 * γ * log (1 / γ) * k) * (λ_{k,m}(d)).choose (k - d + 1)`. -/
theorem choose_floor_le_choose_progLength (hd : 1 ≤ d) (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hγk : 1 ≤ γ ^ 2 * k)
    (hpow : (2 * ((m : ℝ) / k)) ^ (d - 1) ≤ 2 ^ (4 * γ * log (1 / γ) * k)) :
    ((⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊.choose k : ℕ) : ℝ) ≤
      2 ^ (20 * γ * log (1 / γ) * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
  have hγk' : 1 ≤ γ * k := by nlinarith [mul_nonneg hγ.le (k.cast_nonneg (α := ℝ))]
  have h1 := choose_floor_le_exp_mul (le_half hd h) hγ hγ' hγk' (sub_mul_nonneg hd hdk h)
    (sub_mul_div_two_lt hd)
  have h2 := choose_le_pow_mul_choose_sub (i := d - 1) (le_half hd h)
    (half_le hd (succ_le_of_sq_le hdk) h) (by nlinarith [Nat.sub_le d 1])
  rw [half_sub_eq_progLength hd,(by grind [succ_le_of_sq_le hdk] : k - (d - 1) = k - d + 1)]
    at h2
  calc ((⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊.choose k : ℕ) : ℝ)
      ≤ exp (11 * γ * k * log (1 / γ)) * ((m + (d + 1).choose 2 - (d - 1) * k) / 2).choose k := h1
    _ ≤ 2 ^ (16 * γ * log (1 / γ) * k) *
        (2 ^ (4 * γ * log (1 / γ) * k) * (progLength k m d).choose (k - d + 1)) := by
        gcongr
        · exact exp_le_two_rpow_mul hγ hγ' k
        · exact h2.trans (by gcongr)
    _ = 2 ^ (20 * γ * log (1 / γ) * k) * (progLength k m d).choose (k - d + 1) := by
        rw [← mul_assoc, ← rpow_add two_pos]
        ring_nf

/-- **Lemma A.1**. -/
theorem choose_floor_le_main (hd : 1 ≤ d) (hdk : (d + 1) ^ 2 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2) (hr : r ∈ Icc 1 d) (hγ : 0 < γ) (hγ' : γ ≤ 1 / 5)
    (hσγ : ((m : ℝ) / k) ^ 2 ≤ γ * k) (hγk : 1 ≤ γ ^ 2 * k)
    (hpow : (2 * ((m : ℝ) / k)) ^ (d - 1) ≤ 2 ^ (4 * γ * log (1 / γ) * k)) :
    ((⌊(1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))⌋₊.choose k : ℕ) : ℝ) ≤
      2 ^ (30 * γ * log (1 / γ) * k) * ((progLength k m d).choose (k - d + 1) : ℕ) := by
  have hL : 0 ≤ log (1 / γ) := by linarith [one_le_log_inv hγ hγ']
  calc ((⌊(1 + 5 * γ) * ((m - (d - r) * k) / (r + 1))⌋₊.choose k : ℕ) : ℝ)
      ≤ 2 ^ (10 * ((m : ℝ) / k) ^ 2 * log (1 / γ)) *
        (⌊(1 + 5 * γ) * ((m - (d - 1) * k) / 2)⌋₊.choose k : ℕ) :=
        choose_floor_le_choose_floor hd hdk h hr hγ hγ' hσγ
    _ ≤ 2 ^ (10 * γ * log (1 / γ) * k) *
        (2 ^ (20 * γ * log (1 / γ) * k) * (progLength k m d).choose (k - d + 1)) := by
        refine mul_le_mul (rpow_le_rpow_of_exponent_le one_le_two ?_)
          (choose_floor_le_choose_progLength hd hdk h hγ hγ' hγk hpow) (Nat.cast_nonneg _)
          (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hσγ hL]
    _ = 2 ^ (30 * γ * log (1 / γ) * k) * (progLength k m d).choose (k - d + 1) := by
        rw [← mul_assoc, ← rpow_add two_pos]
        ring_nf

end CountingDoubling
