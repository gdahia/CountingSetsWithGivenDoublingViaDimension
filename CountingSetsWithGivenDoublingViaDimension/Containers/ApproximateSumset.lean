/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import CountingSetsWithGivenDoublingViaDimension.Supersaturation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma

/-!
# The size of the approximate sumset of a robust subset

Lemma 4.3 of the paper. Let `B ⊆ X` be finite subsets of `Fin d → ℤ` with `#B = k`, `#(B + B) ≤ m`
and `B` of full rank, and let `Y ⊆ B + B`. If `X'` is a large `δ`-robust subset of `X` of rank `r`,
and few pairs of elements of `X'` have their sum outside `Y' = Y ∩ (X' + X')`, then

`(1 - γ) * (r + 1) * #X' ≤ #Y' ≤ m - (1 - δ * d * (m / k)) * (d - r) * k`.

The lower bound is supersaturation. For the upper bound, `B` has `d - r` points whose translates of
`B ∩ X'` are pairwise disjoint, disjoint from `X' + X'`, and contained in `B + B`.

## Main statements

* `card_inter_add_bounds`: Lemma 4.3.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {d : ℕ}

private lemma add_ne_add_of_toReal_notMem {T : Finset (Fin d → ℤ)} {x b p q : Fin d → ℤ}
    (hx : toReal (Fin d) x ∉ affineSpan ℝ (toReal (Fin d) '' (T : Set (Fin d → ℤ))))
    (hb : b ∈ T) (hp : p ∈ T) (hq : q ∈ T) : x + b ≠ p + q := by
  intro h
  have hmem (y : Fin d → ℤ) (hy : y ∈ T) :
      toReal (Fin d) y ∈ affineSpan ℝ (toReal (Fin d) '' (T : Set (Fin d → ℤ))) :=
    subset_affineSpan ℝ _ ⟨y, hy, rfl⟩
  refine hx ?_
  have hxe : toReal (Fin d) x = (toReal (Fin d) q -ᵥ toReal (Fin d) b) +ᵥ toReal (Fin d) p := by
    rw [eq_sub_of_add_eq h, map_sub, map_add, vsub_eq_sub, vadd_eq_add]
    abel
  rw [hxe]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (AffineSubspace.vsub_mem_direction (hmem q hq) (hmem b hb)) (hmem p hp)

private lemma disjoint_singleton_add {T D : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : toReal (Fin d) x ∉ affineSpan ℝ (toReal (Fin d) '' (T : Set (Fin d → ℤ))))
    (hD : D ⊆ T) : Disjoint ({x} + D) (T + T) := by
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hy
  obtain rfl := mem_singleton.1 ha
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_add.1 hy'
  exact add_ne_add_of_toReal_notMem hx (hD hb) hp hq hpq.symm

/-- Each point of `U` raises the rank of `S ∪ U` by one, and the translates of `D` by the points of
`U` are pairwise disjoint and disjoint from `S + S`. -/
private def IsTranslateSet (S D U : Finset (Fin d → ℤ)) : Prop :=
  rank (S ∪ U) = rank S + #U ∧ #(U + D) = #U * #D ∧ Disjoint (U + D) (S + S)

private lemma isTranslateSet_insert {S D U : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (hS : S.Nonempty) (hD : D ⊆ S) (hU : IsTranslateSet S D U)
    (hx : toReal (Fin d) x ∉ affineSpan ℝ (toReal (Fin d) '' ((S ∪ U : Finset _) : Set _))) :
    x ∉ U ∧ IsTranslateSet S D (insert x U) := by
  obtain ⟨hrank, hcard, hdisj⟩ := hU
  have hxU : x ∉ U := fun h ↦ hx (subset_affineSpan ℝ _ ⟨x, by simp [h], rfl⟩)
  have hdis := disjoint_singleton_add hx (hD.trans subset_union_left)
  have hadd : insert x U + D = ({x} + D) ∪ (U + D) := by rw [insert_eq, union_add]
  refine ⟨hxU, ?_, ?_, ?_⟩
  · rw [union_insert, rank_insert_of_notMem (hS.mono subset_union_left) hx, hrank,
      card_insert_of_notMem hxU, add_assoc]
  · rw [hadd, card_union_of_disjoint (hdis.mono_right (add_subset_add subset_union_right
      (hD.trans subset_union_left))), card_singleton_add, hcard, card_insert_of_notMem hxU]
    ring
  · rw [hadd, disjoint_union_left]
    exact ⟨hdis.mono_right (add_subset_add subset_union_left subset_union_left), hdisj⟩

private lemma exists_isTranslateSet {B S D : Finset (Fin d → ℤ)} (hB : rank B = d)
    (hS : S.Nonempty) (hD : D ⊆ S) {j : ℕ} (hj : j ≤ d - rank S) :
    ∃ U ⊆ B, #U = j ∧ IsTranslateSet S D U := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [IsTranslateSet]⟩
  | succ j ih =>
    obtain ⟨U, hUB, hUj, hU⟩ := ih (by grind)
    obtain ⟨x, hxB, hx⟩ := exists_toReal_notMem_affineSpan (X := S ∪ U) (Y := B)
      (by grind [IsTranslateSet])
    obtain ⟨hxU, hU'⟩ := isTranslateSet_insert hS hD hU hx
    exact ⟨insert x U, insert_subset hxB hUB, by rw [card_insert_of_notMem hxU, hUj], hU'⟩

private lemma card_index_le_card_of_rank_eq {B : Finset (Fin d → ℤ)} (hB : rank B = d) :
    d ≤ #B := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [← hB]
  · grind [rank_add_one_le_card hne]

/-- If `B` has full rank `d`, then `B` has `d - rank S` points whose translates of any `D ⊆ S` are
pairwise disjoint and disjoint from `S + S`. -/
private lemma exists_translates_disjoint_of_rank_eq {B S D : Finset (Fin d → ℤ)} (hB : rank B = d)
    (hD : D ⊆ S) :
    ∃ U ⊆ B, #U = d - rank S ∧ #(U + D) = #U * #D ∧ Disjoint (U + D) (S + S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · obtain ⟨U, hUB, hU⟩ := exists_subset_card_eq (card_index_le_card_of_rank_eq hB)
    exact ⟨U, hUB, by simp [hU], by simp [subset_empty.1 hD]⟩
  · obtain ⟨U, hUB, hU, -, hcard, hdisj⟩ := exists_isTranslateSet hB hS hD le_rfl
    exact ⟨U, hUB, hU, hcard, hdisj⟩

private lemma card_inter_add_mul_le {B X' Y : Finset (Fin d → ℤ)} (hBrank : rank B = d)
    (hYB : Y ⊆ B + B) : #(Y ∩ (X' + X')) + (d - rank X') * #(B ∩ X') ≤ #(B + B) := by
  obtain ⟨U, hUB, hU, hcard, hdisj⟩ :=
    exists_translates_disjoint_of_rank_eq (S := X') hBrank (inter_subset_right (s₁ := B))
  rw [← hU, ← hcard, ← card_union_of_disjoint (hdisj.symm.mono_left inter_subset_right)]
  exact card_le_card (union_subset (inter_subset_left.trans hYB)
    (add_subset_add hUB inter_subset_left))

private lemma sub_le_card_inter {δ : ℝ} {m : ℕ} {X B X' : Finset (Fin d → ℤ)} (hδ : 0 ≤ δ * d)
    (hXm : #X ≤ m) (hBX : B ⊆ X) (hX' : X' ⊆ X) (hX'card : (1 - δ * d) * #X ≤ #X') :
    #B - δ * d * m ≤ #(B ∩ X') := by
  have h₁ : #B + #X' ≤ #(B ∩ X') + (#X : ℝ) := by
    norm_cast
    grw [← card_inter_add_card_sdiff B X', ← card_sdiff_add_card_eq_card hX',
      sdiff_subset_sdiff hBX Subset.rfl]
    grind
  linarith [(by gcongr : δ * d * #X ≤ δ * d * m)]

private lemma le_card_of_le_card {k : ℕ} {δ γ : ℝ} (hδd : δ * d ≤ 1 / 2)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) {X B X' : Finset (Fin d → ℤ)} (hB : #B = k) (hBX : B ⊆ X)
    (hX'card : (1 - δ * d) * #X ≤ #X') : 40 * (d + 1) ^ 2 / γ ≤ #X' := by
  have h₁ : (k : ℝ) ≤ #X := mod_cast hB ▸ card_le_card hBX
  have h₂ : 1 / 2 * (#X : ℝ) ≤ (1 - δ * d) * #X := by gcongr; linarith
  have h₃ : 40 * (d + 1) ^ 2 / γ = 80 * (d + 1) ^ 2 / γ / 2 := by ring
  linarith

private lemma card_inter_add_le {k m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ * d) (hk : 0 < k)
    {X Y B X' : Finset (Fin d → ℤ)} (hXm : #X ≤ m) (hB : #B = k) (hBB : #(B + B) ≤ m)
    (hBrank : rank B = d) (hBX : B ⊆ X) (hYB : Y ⊆ B + B) (hX' : X' ⊆ X)
    (hX'card : (1 - δ * d) * #X ≤ #X') :
    #(Y ∩ (X' + X')) ≤ m - (1 - δ * d * (m / k)) * (d - rank X') * k := by
  have hr : rank X' ≤ d := by simpa using rank_le_card_index X'
  have h₁ : #(Y ∩ (X' + X')) + (d - rank X') * #(B ∩ X') ≤ (m : ℝ) := by
    rw [← Nat.cast_sub hr]
    exact_mod_cast (card_inter_add_mul_le hBrank hYB (X' := X')).trans hBB
  have h₂ := sub_le_card_inter hδ hXm hBX hX' hX'card
  rw [hB] at h₂
  rw [(by field_simp : (1 - δ * d * (m / k)) * (d - rank X') * k =
    (d - rank X') * (k - δ * d * m))]
  linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 (mod_cast hr : (rank X' : ℝ) ≤ d))]

/-- **Lemma 4.3**. The hypotheses `δ < γ` and `(1 - δ * d) * #X ≤ #X'` are used in the paper's proof
and hold where the lemma is applied. -/
lemma card_inter_add_bounds {k m : ℕ} {δ γ : ℝ} (hδ : 0 < δ)
    (hδd : δ * d ≤ 1 / 2) (hδγ : δ < γ) (hγ : 0 < γ) (hγ' : γ < 1 / 5)
    (hk : 80 * (d + 1) ^ 2 / γ ≤ k) {X Y B X' : Finset (Fin d → ℤ)}
    (hXm : #X ≤ m) (hB : #B = k) (hBB : #(B + B) ≤ m) (hBrank : rank B = d) (hBX : B ⊆ X)
    (hYB : Y ⊆ B + B) (hX' : X' ⊆ X) (hX'card : (1 - δ * d) * #X ≤ #X')
    (hrob : HasRobustRank δ (rank X') X')
    (hmiss : #((X' ×ˢ X').filter fun (a, b) ↦ a + b ∉ Y ∩ (X' + X')) ≤
      supsatConst γ * δ / rank X' ^ fewTranslatesExp * #X' ^ 2) :
    (1 - γ) * (rank X' + 1) * #X' ≤ #(Y ∩ (X' + X')) ∧
      #(Y ∩ (X' + X')) ≤ m - (1 - δ * d * (m / k)) * (d - rank X') * k := by
  have hr : (rank X' : ℝ) ≤ d := mod_cast (by simpa using rank_le_card_index X' : rank X' ≤ d)
  have hcard := le_card_of_le_card hδd hk hB hBX hX'card
  have h2 : (2 : ℝ) ≤ 40 * (d + 1) ^ 2 / γ := by
    rw [le_div_iff₀ hγ]
    nlinarith [(one_le_pow₀ (by linarith [d.cast_nonneg (α := ℝ)]) : (1 : ℝ) ≤ (d + 1) ^ 2)]
  refine ⟨le_card_of_hasRobustRank hγ (by linarith) hδ hδγ
    (one_le_rank (by exact_mod_cast h2.trans hcard)) (by grw [← hcard, hr]) hrob hmiss,
    card_inter_add_le (by positivity)
    (by exact_mod_cast (by positivity : (0 : ℝ) < 80 * (d + 1) ^ 2 / γ).trans_le hk)
    hXm hB hBB hBrank hBX hYB hX' hX'card⟩

end CountingDoubling
