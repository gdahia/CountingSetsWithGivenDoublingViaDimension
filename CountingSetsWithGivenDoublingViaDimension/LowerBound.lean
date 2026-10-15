/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Defs
public import Mathlib.Basic.Real.Basic
import CountingSetsWithGivenDoublingViaDimension.Binomial
import CountingSetsWithGivenDoublingViaDimension.DimDoubling
import Mathlib.Data.Finset.Sym

/-!
# The lower bound construction

Theorem 7.1 of the paper. For each allowed `d`, take a progression `P ⊆ {1, …, ⌊n / 2⌋}` of
length `λ_{k,m}(d)`, a `(k - d + 1)`-subset of `P` containing its first two terms, and `d - 1`
further elements of `{⌊n / 2⌋ + 1, …, n}`. The resulting `k`-sets have sumset of size at most
`m`, and distinct choices give distinct sets.

## Main statements

* `sum_mul_choose_le_card_sumsetFamily`: the count of the construction, as a sum of natural
  numbers.
* `sum_div_mul_choose_le_card_sumsetFamily`: Theorem 7.1.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {n k m : ℕ}

/-! ### The subset of the progression -/

private def core (a b : ℕ) (R : Finset ℕ) : Finset ℕ :=
  insert a (insert (a + b) (R.image fun i ↦ a + i * b))

private lemma lt_of_mem_image {a b z : ℕ} {R : Finset ℕ} (hb : 1 ≤ b) (hR : ∀ i ∈ R, 2 ≤ i)
    (hz : z ∈ R.image fun i ↦ a + i * b) : a + b < z := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  grind [Nat.mul_le_mul_right b (hR i hi)]

private lemma lt_of_mem_insert {a b z : ℕ} {R : Finset ℕ} (hb : 1 ≤ b) (hR : ∀ i ∈ R, 2 ≤ i)
    (hz : z ∈ insert (a + b) (R.image fun i ↦ a + i * b)) : a < z := by
  rcases mem_insert.1 hz with rfl | hz
  · grind
  · grind [lt_of_mem_image hb hR hz]

private lemma injective_add_mul {a b : ℕ} (hb : 1 ≤ b) : Function.Injective fun i ↦ a + i * b :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h)

private lemma card_core {a b : ℕ} {R : Finset ℕ} (hb : 1 ≤ b) (hR : ∀ i ∈ R, 2 ≤ i) :
    #(core a b R) = #R + 2 := by
  rw [core, card_insert_of_notMem fun h ↦ (lt_of_mem_insert hb hR h).false,
    card_insert_of_notMem fun h ↦ (lt_of_mem_image hb hR h).false,
    card_image_of_injective _ (injective_add_mul hb)]

private lemma insert_eq_insert_of_lt {x y : ℕ} {s t : Finset ℕ} (hx : ∀ z ∈ s, x < z)
    (hy : ∀ z ∈ t, y < z) (h : insert x s = insert y t) : x = y ∧ s = t := by
  have hxy : x = y := by
    rcases mem_insert.1 (h ▸ mem_insert_self x s) with h₁ | h₁
    · exact h₁
    rcases mem_insert.1 (h ▸ mem_insert_self y t) with h₂ | h₂
    · exact h₂.symm
    · exact absurd (hx y h₂) (hy x h₁).not_gt
  subst hxy
  refine ⟨rfl, ?_⟩
  rw [← erase_insert (a := x) (s := s) fun h ↦ (hx x h).false, h]
  exact erase_insert fun h ↦ (hy x h).false

private lemma core_inj {a b a' b' : ℕ} {R R' : Finset ℕ} (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (hR : ∀ i ∈ R, 2 ≤ i) (hR' : ∀ i ∈ R', 2 ≤ i) (h : core a b R = core a' b' R') :
    a = a' ∧ b = b' ∧ R = R' := by
  obtain ⟨rfl, h⟩ := insert_eq_insert_of_lt (fun _ ↦ lt_of_mem_insert hb hR)
    (fun _ ↦ lt_of_mem_insert hb' hR') h
  obtain ⟨hab, h⟩ := insert_eq_insert_of_lt (fun _ ↦ lt_of_mem_image hb hR)
    (fun _ ↦ lt_of_mem_image hb' hR') h
  obtain rfl : b = b' := Nat.add_left_cancel hab
  exact ⟨rfl, rfl, image_injective (injective_add_mul hb) h⟩

private lemma core_subset_image_range {a b L : ℕ} {R : Finset ℕ} (hL : 2 ≤ L)
    (hR : R ⊆ Icc 2 (L - 1)) : core a b R ⊆ (range L).image fun i ↦ a + i * b := by
  intro x hx
  simp only [core, mem_insert, mem_image] at hx
  rcases hx with rfl | rfl | ⟨i, hi, rfl⟩
  · exact mem_image.2 ⟨0, mem_range.2 (by grind), by simp⟩
  · exact mem_image.2 ⟨1, mem_range.2 (by grind), by simp⟩
  · obtain ⟨-, hiL⟩ := mem_Icc.1 (hR hi)
    exact mem_image_of_mem _ (mem_range.2 (by grind))

private lemma image_range_subset_Icc {a b L : ℕ} (ha : a ∈ Icc 1 (n / 4))
    (hb : b ≤ n / (4 * m)) (hL : L ≤ m) :
    ((range L).image fun i ↦ a + i * b) ⊆ Icc 1 (n / 2) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  have h₁ : i * b ≤ m * (n / (4 * m)) := Nat.mul_le_mul ((mem_range.1 hi).le.trans hL) hb
  have h₂ : 4 * (m * (n / (4 * m))) ≤ n := by
    rw [← mul_assoc]
    exact Nat.mul_div_le n (4 * m)
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.1 ha
  exact mem_Icc.2 ⟨by grind, by grind⟩

/-! ### The sumset of the construction -/

private lemma card_image_range_add_self_le (a b L : ℕ) :
    #(((range L).image fun i ↦ a + i * b) + (range L).image fun i ↦ a + i * b) ≤ 2 * L - 1 := by
  have h : (((range L).image fun i ↦ a + i * b) + (range L).image fun i ↦ a + i * b) ⊆
      (range (2 * L - 1)).image fun i ↦ 2 * a + i * b := by
    intro x hx
    obtain ⟨_, hy, _, hz, rfl⟩ := mem_add.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨i + j, mem_range.2 (by grind [mem_range.1 hi, mem_range.1 hj]), by ring⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_range _))

private lemma card_add_self_le (T : Finset ℕ) : #(T + T) ≤ (#T + 1).choose 2 := by
  have h : T + T ⊆ T.sym2.image (Sym2.lift ⟨(· + ·), add_comm⟩) := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
    exact mem_image.2 ⟨s(y, z), mk_mem_sym2_iff.2 ⟨hy, hz⟩, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans_eq (card_sym2 T))

private lemma card_union_add_union_le (S T : Finset ℕ) :
    #((S ∪ T) + (S ∪ T)) ≤ #(S + S) + #S * #T + (#T + 1).choose 2 := by
  have h : (S ∪ T) + (S ∪ T) = S + S ∪ (S + T) ∪ (T + T) := by
    rw [union_add, add_union, add_union, add_comm T S, ← union_assoc, union_right_idem]
  rw [h]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_add_le _)) (card_add_self_le T))

private lemma sumset_arith {d L : ℕ} (hd : 1 ≤ d) (hdk : d + 1 ≤ k)
    (h : (d + 1) * k ≤ m + (d + 1).choose 2)
    (hL : L + d = (m + (d + 1).choose 2 - (d - 1) * k) / 2 + 1) :
    2 * L - 1 + (k - d - 1 + 2) * (d - 1) + (d - 1 + 1).choose 2 ≤ m := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hdk
  have hc' : (e + 1 + 1).choose 2 = e + 1 + (e + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  rw [hc'] at h hL
  rw [Nat.add_sub_cancel] at hL
  rw [Nat.add_sub_cancel, (by grind : e + 1 + 1 + j - (e + 1) - 1 + 2 = j + 2)]
  grind [two_mul_choose_two e]

/-! ### The parameters and the construction -/

private def params (n k m d : ℕ) : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ) :=
  Icc 1 (n / 4) ×ˢ Icc 1 (n / (4 * m)) ×ˢ (Ioc (n / 2) n).powersetCard (d - 1) ×ˢ
    (Icc 2 (progLength k m d - 1)).powersetCard (k - d - 1)

private def build : ℕ × ℕ × Finset ℕ × Finset ℕ → Finset ℕ
  | (a, b, T, R) => core a b R ∪ T

private lemma card_params (n k m d : ℕ) :
    #(params n k m d) = n / 4 * (n / (4 * m)) * (n - n / 2).choose (d - 1) *
      (progLength k m d - 2).choose (k - d - 1) := by
  simp only [params, card_product, card_powersetCard, Nat.card_Icc, Nat.card_Ioc]
  rw [(by grind : progLength k m d - 1 + 1 - 2 = progLength k m d - 2)]
  simp [mul_assoc]

private lemma mem_dims {d : ℕ} (hd : d ∈ dims k m) :
    1 ≤ d ∧ d + 1 ≤ k ∧ (d + 1) * k ≤ m + (d + 1).choose 2 := by
  obtain ⟨h, h'⟩ := mem_filter.1 hd
  obtain ⟨h₁, h₂⟩ := mem_Icc.1 h
  exact ⟨h₁, by grind, h'⟩

private lemma params_spec {d a b : ℕ} {T R : Finset ℕ} (hd : d ∈ dims k m)
    (hp : (a, b, T, R) ∈ params n k m d) :
    1 ≤ b ∧ (∀ i ∈ R, 2 ≤ i) ∧ core a b R ⊆ Icc 1 (n / 2) ∧ T ⊆ Ioc (n / 2) n ∧
      #T = d - 1 ∧ #R = k - d - 1 := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims hd
  simp only [params, mem_product, mem_powersetCard] at hp
  obtain ⟨ha, hb, ⟨hT, hT'⟩, hR, hR'⟩ := hp
  have hL := le_progLength hd1 hdk h
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.1 hb
  refine ⟨hb₁, fun i hi ↦ (mem_Icc.1 (hR hi)).1, ?_, hT, hT', hR'⟩
  exact (core_subset_image_range (by grind) hR).trans
    (image_range_subset_Icc ha hb₂ (progLength_le hd1 hdk h))

private lemma card_build_add_build_le {d a b : ℕ} {T R : Finset ℕ} (hd : d ∈ dims k m)
    (hp : (a, b, T, R) ∈ params n k m d) : #(build (a, b, T, R) + build (a, b, T, R)) ≤ m := by
  obtain ⟨hd1, hdk, h⟩ := mem_dims hd
  obtain ⟨hb, hR, -, -, hT, hR'⟩ := params_spec hd hp
  simp only [params, mem_product, mem_powersetCard] at hp
  obtain ⟨-, -, -, hRL, -⟩ := hp
  have hsub : core a b R ⊆ (range (progLength k m d)).image fun i ↦ a + i * b :=
    core_subset_image_range (by grind [le_progLength hd1 hdk h]) hRL
  rw [build]
  refine (card_union_add_union_le _ _).trans
    (le_trans ?_ (sumset_arith hd1 hdk h (progLength_add_eq hd1 hdk h)))
  rw [card_core hb hR, hT, hR']
  gcongr
  exact (card_le_card (add_subset_add hsub hsub)).trans (card_image_range_add_self_le ..)

private lemma build_mem_sumsetFamily {d : ℕ} {p : ℕ × ℕ × Finset ℕ × Finset ℕ}
    (hd : d ∈ dims k m) (hp : p ∈ params n k m d) : build p ∈ sumsetFamily n k m := by
  obtain ⟨a, b, T, R⟩ := p
  obtain ⟨hd1, hdk, -⟩ := mem_dims hd
  obtain ⟨hb, hR, hcore, hT, hT', hR'⟩ := params_spec hd hp
  have hdisj : Disjoint (core a b R) T := disjoint_left.2 fun x hx hx' ↦ by
    grind [mem_Icc.1 (hcore hx), mem_Ioc.1 (hT hx')]
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset (hcore.trans ?_) (hT.trans ?_), ?_⟩,
    card_build_add_build_le hd hp⟩
  · exact Icc_subset_Icc_right (Nat.div_le_self n 2)
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.1 hx
    exact mem_Icc.2 ⟨by grind, hx₂⟩
  · rw [build, card_union_of_disjoint hdisj, card_core hb hR, hT', hR']
    grind

/-! ### Injectivity -/

private lemma eq_of_union_eq_union {c : ℕ} {S S' T T' : Finset ℕ} (hS : ∀ x ∈ S, x ≤ c)
    (hS' : ∀ x ∈ S', x ≤ c) (hT : ∀ x ∈ T, c < x) (hT' : ∀ x ∈ T', c < x)
    (h : S ∪ T = S' ∪ T') : S = S' ∧ T = T' := by
  have key : ∀ {S T : Finset ℕ}, (∀ x ∈ S, x ≤ c) → (∀ x ∈ T, c < x) →
      {x ∈ S ∪ T | x ≤ c} = S ∧ {x ∈ S ∪ T | c < x} = T := fun hS hT ↦ by
    rw [filter_union, filter_union, filter_true_of_mem hS, filter_true_of_mem hT,
      filter_false_of_mem fun x hx ↦ (hT x hx).not_ge,
      filter_false_of_mem fun x hx ↦ (hS x hx).not_gt, union_empty, empty_union]
    exact ⟨rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := key hS hT
  obtain ⟨h₁', h₂'⟩ := key hS' hT'
  exact ⟨h₁.symm.trans (h ▸ h₁'), h₂.symm.trans (h ▸ h₂')⟩

private lemma build_injOn :
    Set.InjOn (fun (⟨_, p⟩ : Σ _ : ℕ, ℕ × ℕ × Finset ℕ × Finset ℕ) ↦ build p)
      ((dims k m).sigma (params n k m)) := by
  rintro ⟨d, a, b, T, R⟩ hx ⟨d', a', b', T', R'⟩ hy h
  obtain ⟨hd, hp⟩ : d ∈ dims k m ∧ (a, b, T, R) ∈ params n k m d := mem_sigma.1 hx
  obtain ⟨hd', hp'⟩ : d' ∈ dims k m ∧ (a', b', T', R') ∈ params n k m d' := mem_sigma.1 hy
  replace h : core a b R ∪ T = core a' b' R' ∪ T' := h
  obtain ⟨hb, hR, hcore, hT, hT', -⟩ := params_spec hd hp
  obtain ⟨hb', hR', hcore', hU, hU', -⟩ := params_spec hd' hp'
  obtain ⟨hc, rfl⟩ := eq_of_union_eq_union (fun x hx ↦ (mem_Icc.1 (hcore hx)).2)
    (fun x hx ↦ (mem_Icc.1 (hcore' hx)).2) (fun x hx ↦ (mem_Ioc.1 (hT hx)).1)
    (fun x hx ↦ (mem_Ioc.1 (hU hx)).1) h
  obtain ⟨rfl, rfl, rfl⟩ := core_inj hb hb' hR hR' hc
  obtain ⟨hd1, -⟩ := mem_dims hd
  obtain ⟨hd1', -⟩ := mem_dims hd'
  obtain rfl : d = d' := by grind
  rfl

/-- The number of sets given by the construction. -/
theorem sum_mul_choose_le_card_sumsetFamily :
    ∑ d ∈ dims k m, n / 4 * (n / (4 * m)) * (n - n / 2).choose (d - 1) *
      (progLength k m d - 2).choose (k - d - 1) ≤ #(sumsetFamily n k m) := by
  refine Eq.trans_le ?_ (card_le_card_of_injOn _ ?_ (build_injOn (n := n) (k := k) (m := m)))
  · simp [card_params]
  · rintro ⟨d, p⟩ hx
    obtain ⟨hd, hp⟩ := mem_sigma.1 hx
    exact build_mem_sumsetFamily hd hp

/-! ### The estimate of the count -/

private lemma pow_le_pow_mul_choose {N j : ℕ} (hj : j ≤ N) : N ^ j ≤ j ^ j * N.choose j := by
  induction j generalizing N with
  | zero => simp
  | succ j ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by grind : N ≠ 0)
    have h₁ : (N + 1) * j ≤ (j + 1) * N := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_self_pos (n := j))
    calc j ^ j * (N + 1) ^ (j + 1)
      _ = ((N + 1) * j) ^ j * (N + 1) := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ ((j + 1) * N) ^ j * (N + 1) := by gcongr
      _ = (j + 1) ^ j * (N + 1) * N ^ j := by
        rw [mul_pow]
        ring
      _ ≤ (j + 1) ^ j * (N + 1) * (j ^ j * N.choose j) := by
        gcongr
        exact ih (by grind)
      _ = j ^ j * ((j + 1) ^ j * ((N + 1) * N.choose j)) := by ring
      _ = j ^ j * ((j + 1) ^ (j + 1) * (N + 1).choose (j + 1)) := by
        rw [Nat.add_one_mul_choose_eq]
        ring

private lemma pow_le_mul_choose {d : ℕ} (hd : 1 ≤ d) (hdn : d - 1 ≤ n - n / 2) :
    n ^ (d - 1) ≤ (2 * d) ^ d * (n - n / 2).choose (d - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel] at *
  calc n ^ j ≤ (2 * (n - n / 2)) ^ j := Nat.pow_le_pow_left (by grind) j
    _ = 2 ^ j * (n - n / 2) ^ j := mul_pow ..
    _ ≤ 2 ^ j * (j ^ j * (n - n / 2).choose j) := by
      gcongr
      exact pow_le_pow_mul_choose hdn
    _ = (2 * j) ^ j * (n - n / 2).choose j := by rw [mul_pow, mul_assoc]
    _ ≤ (2 * (j + 1)) ^ (j + 1) * (n - n / 2).choose j := by
      gcongr ?_ * _
      exact (Nat.pow_le_pow_left (by grind) j).trans (Nat.pow_le_pow_right (by grind) (by grind))

private lemma le_eight_mul_mul_div (hm : 0 < m) (hmn : 4 * m ≤ n) :
    n ≤ 8 * m * (n / (4 * m)) := by
  have hq : 1 ≤ n / (4 * m) := (Nat.one_le_div_iff (by grind)).2 hmn
  nlinarith [Nat.lt_mul_div_succ n (by grind : 0 < 4 * m)]

private lemma pow_le_mul_card {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hmn : 4 * m ≤ n) :
    n ^ (d + 1) ≤
      64 * m * (2 * d) ^ d * (n / 4 * (n / (4 * m)) * (n - n / 2).choose (d - 1)) := by
  have h₁ : n ≤ 8 * (n / 4) := by grind
  have h₂ := le_eight_mul_mul_div (by grind) hmn
  have h₃ := pow_le_mul_choose (n := n) hd (by grind)
  calc n ^ (d + 1) = n * n * n ^ (d - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hd
        rw [Nat.add_sub_cancel]
        ring
    _ ≤ 8 * (n / 4) * (8 * m * (n / (4 * m))) *
        ((2 * d) ^ d * (n - n / 2).choose (d - 1)) := by gcongr
    _ = _ := by ring

private lemma term_le {d : ℕ} (hkm : k ≤ m) (hmn : 4 * m ≤ n) (hd : d ∈ dims k m) :
    (n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
      ((progLength k m d - 2).choose (k - d - 1) : ℕ) ≤
      ((n / 4 * (n / (4 * m)) * (n - n / 2).choose (d - 1) *
        (progLength k m d - 2).choose (k - d - 1) : ℕ) : ℝ) := by
  obtain ⟨hd1, hdk, -⟩ := mem_dims hd
  have h := pow_le_mul_card hd1 (by grind : d ≤ m) hmn
  have hm : (0 : ℝ) < m := by exact_mod_cast (by grind : 0 < m)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [Nat.cast_mul]
  gcongr
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast h

/-- **Theorem 7.1**. -/
theorem sum_div_mul_choose_le_card_sumsetFamily (hkm : k ≤ m) (hmn : 4 * m ≤ n) :
    ∑ d ∈ dims k m, (n : ℝ) ^ (d + 1) / (64 * m * (2 * d) ^ d) *
      (progLength k m d - 2).choose (k - d - 1) ≤ #(sumsetFamily n k m) := by
  refine (sum_le_sum fun _ hd ↦ term_le hkm hmn hd).trans ?_
  exact_mod_cast sum_mul_choose_le_card_sumsetFamily

end CountingDoubling
