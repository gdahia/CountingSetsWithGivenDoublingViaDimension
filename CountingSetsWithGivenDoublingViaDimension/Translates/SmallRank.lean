/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Rank
public import LargeSumsetsFromSubsets.MediumSizedSubsets.Constants
import CountingSetsWithGivenDoublingViaDimension.Freiman.Asymmetric
import CountingSetsWithGivenDoublingViaDimension.Freiman.Lemma
import CountingSetsWithGivenDoublingViaDimension.Translates.DisjointTranslates
import LargeSumsetsFromSubsets.MediumSizedSubsets
import Mathlib.Data.Nat.Choose.Cast

/-!
# Freiman's lemma via few translates for sets of bounded rank

Let `X ⊆ ℤ^d` have rank at least `r` and at least `20 * (r + 1) ^ 2 / γ` elements. Then some
`T ⊆ X` whose size is bounded in terms of `r` and `γ` has
`|X + T| ≥ (1 - γ / 4) * (r + 1) * |X|`. The paper takes this from a theorem of Jing and Mudgal,
with a bound that depends on `r` alone. Here it is proved from Theorem 2 of Bollobás, Leader and
Tiba, *Large sumsets from medium-sized subsets*, and Ruzsa's asymmetric form of Freiman's lemma.

Let `c = smallRankSample r γ`. If `|X| < c`, take `T = X` and apply Freiman's lemma. Otherwise the
theorem of Bollobás, Leader and Tiba, with `σ = 2 * (r + 1)` and `ε = γ / 16`, gives `A₀, B₀ ⊆ X`
with more than `(1 - ε) * |X|` elements each and `A' ⊆ A₀` with at most `c` elements such that
`|A' + B₀|` exceeds one of `(1 - ε) * |A₀ + B₀|`, `σ * |A₀|` and `σ * |B₀|`. Let `ρ` be the smaller
of `r` and the rank of `A₀ + B₀`. Ruzsa's lemma gives
`|A₀ + B₀| ≥ (ρ + 1) * (1 - ε) * |X| - ρ * (ρ + 1) / 2`, and `X` has `r - ρ` points whose
translates of `B₀` are pairwise disjoint and disjoint from `A₀ + B₀`. The set `T` consists of
these points and `A'`.

## Main definitions

* `smallRankSample r γ`: the bound `c` on the size of `A'`.
* `smallRankTranslates r γ`: the bound `c + r` on the size of `T`.

## Main statements

* `exists_subset_card_add_ge_of_le_rank`: the set `T`.
-/

public section

open Finset LargeSumsetsFromSubsets
open scoped Pointwise

namespace CountingDoubling

/-- The number of points of `X` sampled when the theorem of Bollobás, Leader and Tiba is applied
with `σ = 2 * (r + 1)` and `ε = γ / 16`: one more than the integer part of its constant. -/
@[expose] noncomputable def smallRankSample (r : ℕ) (γ : ℝ) : ℕ :=
  ⌊bltSampleConst (2 * max (2 * ((r : ℝ) + 1)) 1) (min (γ / 16) 1 / 2)⌋₊ + 1

/-- The number of translates that give `|X + T| ≥ (1 - γ / 4) * (r + 1) * |X|` for a set `X` of
rank at least `r`. -/
@[expose] noncomputable def smallRankTranslates (r : ℕ) (γ : ℝ) : ℕ :=
  smallRankSample r γ + r

section Sample

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma exists_sample_card_add_gt {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) {X : Finset G}
    (hX : ⌊bltSampleConst (2 * max σ 1) (min ε 1 / 2)⌋₊ + 1 ≤ #X) :
    ∃ A' A₀ B₀ : Finset G, A' ⊆ A₀ ∧ A₀ ⊆ X ∧ B₀ ⊆ X ∧ A₀.Nonempty ∧ B₀.Nonempty ∧
      #A' ≤ ⌊bltSampleConst (2 * max σ 1) (min ε 1 / 2)⌋₊ + 1 ∧ (1 - ε) * #X < #A₀ ∧
      (1 - ε) * #X < #B₀ ∧ min (min ((1 - ε) * #(A₀ + B₀)) (σ * #A₀)) (σ * #B₀) < #(A' + B₀) := by
  have hXne : X.Nonempty := card_pos.1 (by grind)
  have hprod : originalBltConstant σ ε hσ hε * max (#X : ℝ) #X <
      (⌊bltSampleConst (2 * max σ 1) (min ε 1 / 2)⌋₊ + 1 : ℕ) * #X := by
    rw [max_self]
    exact mul_lt_mul_of_pos_right (mod_cast Nat.lt_floor_add_one _) (mod_cast hXne.card_pos)
  obtain ⟨A₀, B₀, hA₀, hB₀, hA₀X, hB₀X, hA₀card, hB₀card, hexp⟩ :=
    exists_medium_sized_subsets_with_large_sumset_sample hσ hε hXne hXne _ #X (by grind) hX
      hXne.card_pos le_rfl hprod
  let : Nonempty ↥A₀ := hA₀.to_subtype
  let : Nonempty ↥B₀ := hB₀.to_subtype
  obtain ⟨⟨a, b⟩, -, hab⟩ := exists_lt_of_lt_expect univ_nonempty hexp
  refine ⟨bltSample A₀ a, A₀, B₀, bltSample_subset A₀ a, hA₀X, hB₀X, hA₀, hB₀,
    card_bltSample_le A₀ a, hA₀card, hB₀card, hab.trans_le ?_⟩
  exact mod_cast card_le_card (add_subset_add_left (bltSample_subset B₀ b))

private lemma card_add_add_card_add_le {A' A₀ B₀ U X : Finset G} (hA' : A' ⊆ A₀) (hB₀ : B₀ ⊆ X)
    (hdisj : Disjoint (U + B₀) (A₀ + B₀)) : #(A' + B₀) + #(U + B₀) ≤ #(X + (A' ∪ U)) := by
  rw [← card_union_of_disjoint (hdisj.symm.mono_left (add_subset_add_right hA')), ← union_add,
    add_comm X]
  exact card_le_card (add_subset_add_left hB₀)

end Sample

section Arithmetic

private lemma half_mul_le {γ n r : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r) (hn : 20 * (r + 1) ^ 2 / γ ≤ n) :
    r * (r + 1) / 2 ≤ γ / 8 * ((r + 1) * n) := by
  rw [div_le_iff₀ hγ] at hn
  nlinarith [mul_le_mul_of_nonneg_left hn (add_nonneg hr zero_le_one), mul_nonneg hr hr,
    mul_nonneg (mul_nonneg hr hr) hr]

private lemma le_of_two_mul_le {γ n r x Q : ℝ} (hγ : 0 < γ) (hr : 0 ≤ r) (hn : 0 ≤ n)
    (hx : (1 - γ / 16) * n ≤ x) (hQ : 2 * (r + 1) * x ≤ Q) : (1 - γ / 4) * (r + 1) * n ≤ Q := by
  nlinarith [mul_le_mul_of_nonneg_left hx (add_nonneg hr zero_le_one),
    mul_nonneg (add_nonneg hr zero_le_one) hn, mul_nonneg hγ.le (mul_nonneg hr hn)]

private lemma sub_half_le {e n ρ j b P Q N : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hn : 0 ≤ n)
    (hρ : 0 ≤ ρ) (hj : 0 ≤ j) (hb : (1 - e) * n ≤ b)
    (hR : (ρ + 1) * ((1 - e) * n) ≤ P + ρ * (ρ + 1) / 2) (hQ : (1 - e) * P ≤ Q)
    (hN : Q + j * b ≤ N) :
    (1 - 2 * e) * (ρ + j + 1) * n - (ρ + j) * (ρ + j + 1) / 2 ≤ N := by
  nlinarith [mul_le_mul_of_nonneg_left hR (sub_nonneg.2 he'), mul_le_mul_of_nonneg_left hb hj,
    mul_nonneg (mul_nonneg he he) (mul_nonneg (add_nonneg hρ zero_le_one) hn),
    mul_nonneg he (mul_nonneg hj hn), mul_nonneg he (mul_nonneg hρ (add_nonneg hρ zero_le_one)),
    mul_nonneg hj (add_nonneg (add_nonneg hρ hρ) (add_nonneg hj zero_le_one))]

private lemma le_of_sample_bounds {γ n ρ j r a b P Q N : ℝ} (hγ : 0 < γ) (hγ4 : γ < 4)
    (hρ : 0 ≤ ρ) (hj : 0 ≤ j) (hr : ρ + j = r) (hn : 20 * (r + 1) ^ 2 / γ ≤ n)
    (ha : (1 - γ / 16) * n ≤ a) (hb : (1 - γ / 16) * n ≤ b)
    (hR : (ρ + 1) * ((1 - γ / 16) * n) ≤ P + ρ * (ρ + 1) / 2)
    (hmin : min (min ((1 - γ / 16) * P) (2 * (r + 1) * a)) (2 * (r + 1) * b) ≤ Q)
    (hN : Q + j * b ≤ N) : (1 - γ / 4) * (r + 1) * n ≤ N := by
  subst hr
  have hr : 0 ≤ ρ + j := add_nonneg hρ hj
  have hn0 : 0 ≤ n := le_trans (by positivity) hn
  have hb0 : 0 ≤ b := (mul_nonneg (by linarith) hn0).trans hb
  have hQN : Q ≤ N := by linarith [mul_nonneg hj hb0]
  obtain (h | h) | h := by simpa only [min_le_iff] using hmin
  · linarith [sub_half_le (by linarith) (by linarith) hn0 hρ hj hb hR h hN, half_mul_le hγ hr hn]
  · exact (le_of_two_mul_le hγ hr hn0 ha h).trans hQN
  · exact (le_of_two_mul_le hγ hr hn0 hb h).trans hQN

end Arithmetic

variable {d r : ℕ} {γ : ℝ} {X : Finset (Fin d → ℤ)}

private lemma mul_le_card_add_add {A B : Finset (Fin d → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty)
    {ρ : ℕ} (hρ : ρ ≤ rank (A + B)) {m : ℝ} (ha : m ≤ #A) (hb : m ≤ #B) :
    (ρ + 1) * m ≤ #(A + B) + ρ * (ρ + 1) / 2 := by
  have h : (max #A #B : ℝ) + ρ * min (#A : ℝ) #B ≤ #(A + B) + (ρ * (ρ + 1) / 2 : ℕ) :=
    mod_cast max_card_add_mul_min_card_le_of_le_rank hA hB hρ
  have hdiv : ((ρ * (ρ + 1) / 2 : ℕ) : ℝ) ≤ ρ * (ρ + 1) / 2 := mod_cast Nat.cast_div_le
  linarith [ha.trans (le_max_left (#A : ℝ) #B),
    mul_le_mul_of_nonneg_left (le_min ha hb) (Nat.cast_nonneg (α := ℝ) ρ)]

private lemma exists_translates_of_card_lt (hγ : 0 < γ) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) (hc : #X < smallRankSample r γ) :
    ∃ T ⊆ X, #T ≤ smallRankTranslates r γ ∧ (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  refine ⟨X, Subset.rfl, by grind [smallRankTranslates], ?_⟩
  have h : ((r : ℝ) + 1) * #X ≤ #(X + X) + ((r + 1).choose 2 : ℕ) :=
    mod_cast add_one_mul_card_le_of_le_rank X hrank
  rw [Nat.cast_choose_two] at h
  push_cast at h
  linarith [half_mul_le hγ (Nat.cast_nonneg r) hX,
    mul_nonneg hγ.le (mul_nonneg (add_nonneg r.cast_nonneg zero_le_one) (#X).cast_nonneg)]

private lemma exists_translates_of_le_card (hγ : 0 < γ) (hγ4 : γ < 4) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) (hc : smallRankSample r γ ≤ #X) :
    ∃ T ⊆ X, #T ≤ smallRankTranslates r γ ∧ (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  obtain ⟨A', A₀, B₀, hA', hA₀, hB₀, hA₀ne, hB₀ne, hcard, ha, hb, hmin⟩ :=
    exists_sample_card_add_gt (σ := 2 * (r + 1)) (ε := γ / 16) (by positivity) (by positivity) hc
  obtain ⟨U, hUX, hU, hUB, hdisj⟩ := exists_translates_disjoint_add hA₀ne hB₀ne (X := X)
    (j := r - min r (rank (A₀ + B₀))) (by grind)
  have hN := card_add_add_card_add_le hA' hB₀ hdisj
  rw [hUB] at hN
  refine ⟨A' ∪ U, union_subset (hA'.trans hA₀) hUX,
    (card_union_le _ _).trans (by grind [smallRankTranslates, smallRankSample]), ?_⟩
  exact le_of_sample_bounds hγ hγ4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (mod_cast Nat.add_sub_cancel' (min_le_left r (rank (A₀ + B₀)))) hX ha.le hb.le
    (mul_le_card_add_add hA₀ne hB₀ne (min_le_right _ _) ha.le hb.le) hmin.le (mod_cast hN)

/-- A set `X ⊆ ℤ^d` of rank at least `r` with at least `20 * (r + 1) ^ 2 / γ` elements has a
subset `T` of at most `smallRankTranslates r γ` elements with
`|X + T| ≥ (1 - γ / 4) * (r + 1) * |X|`. -/
theorem exists_subset_card_add_ge_of_le_rank (hγ : 0 < γ) (hrank : r ≤ rank X)
    (hX : 20 * (r + 1) ^ 2 / γ ≤ #X) :
    ∃ T ⊆ X, #T ≤ smallRankTranslates r γ ∧ (1 - γ / 4) * (r + 1) * #X ≤ #(X + T) := by
  obtain hγ4 | hγ4 := le_or_gt 4 γ
  · refine ⟨∅, empty_subset _, Nat.zero_le _, ?_⟩
    rw [add_empty, card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)
  obtain hc | hc := lt_or_ge #X (smallRankSample r γ)
  · exact exists_translates_of_card_lt hγ hrank hX hc
  · exact exists_translates_of_le_card hγ hγ4 hrank hX hc

end CountingDoubling
