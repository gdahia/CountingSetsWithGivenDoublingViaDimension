/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Equiv
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Large sumsets from three translates

Theorem 1 of Bollobás, Leader and Tiba, *Large sumsets from small subsets*: if `A` and `B` are
finite sets of integers with `1 ≤ #B ≤ #A`, then some `T ⊆ B` with at most three elements has
`#A + #B ≤ #(A + T) + 1`. The proof works in any linearly ordered abelian group, which gives the
statement in `Fin d → ℤ` through the lexicographic order.

## Main statements

* `exists_subset_card_le_three_le_card_add`: the theorem in a linearly ordered abelian group.
* `exists_subset_card_le_three_le_card_add_pi`: the theorem in `Fin d → ℤ`, Corollary 5.4.1 of the
  paper.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

section Counting

variable {G Q : Type*} [AddCommGroup Q] [DecidableEq Q]

private lemma card_sub_card_le_card_filter_add_notMem (c : Q) (S B' : Finset Q) :
    #B' - #S ≤ #{β ∈ B' | c + β ∉ S} := by
  have hle : #{β ∈ B' | c + β ∈ S} ≤ #S :=
    card_le_card_of_injOn (c + ·) (by grind [Set.MapsTo]) (add_right_injective c).injOn
  grind [card_filter_add_card_filter_not (s := B') (c + · ∈ S)]

private lemma exists_card_le_card_filter_add_card_image (q : G → Q) {A : Finset G}
    {B' : Finset Q} (hB' : B'.Nonempty) (hAB : #B' ≤ #A) :
    ∃ β ∈ B', #B' ≤ #{a ∈ A | q a + β ∉ A.image q} + #(A.image q) := by
  by_contra! hlt
  have h₁ : ∑ β ∈ B', #{a ∈ A | q a + β ∉ A.image q} < ∑ _β ∈ B', (#B' - #(A.image q)) := by
    apply sum_lt_sum_of_nonempty hB'
    intro β hβ
    exact Nat.lt_sub_of_add_lt (hlt β hβ)
  have h₂ : ∑ _a ∈ A, (#B' - #(A.image q)) ≤ ∑ a ∈ A, #{β ∈ B' | q a + β ∉ A.image q} := by
    apply sum_le_sum
    intro a _
    exact card_sub_card_le_card_filter_add_notMem (q a) _ _
  have h₃ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B')
    fun a β ↦ q a + β ∉ A.image q
  simp only [bipartiteAbove, bipartiteBelow] at h₃
  rw [h₃] at h₂
  simp only [sum_const, smul_eq_mul] at h₁ h₂
  exact (h₂.trans_lt h₁).not_ge (Nat.mul_le_mul_right _ hAB)

end Counting

section Ordered

variable {G Q : Type*} [LinearOrder G] [DecidableEq Q]

/-- The largest elements of the fibers of `q` in `A`. -/
private def fiberMax (q : G → Q) (A : Finset G) : Finset G :=
  {a ∈ A | ∀ a' ∈ A, q a' = q a → a' ≤ a}

private lemma image_fiberMax (q : G → Q) (A : Finset G) :
    (fiberMax q A).image q = A.image q := by
  refine (image_subset_image (filter_subset _ _)).antisymm ?_
  intro c hc
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
  have hne : {a' ∈ A | q a' = q a}.Nonempty := ⟨a, mem_filter.2 ⟨ha, rfl⟩⟩
  obtain ⟨hmA, hm⟩ := mem_filter.1 (max'_mem _ hne)
  refine mem_image.2 ⟨_, mem_filter.2 ⟨hmA, ?_⟩, hm⟩
  intro a' ha' h
  exact le_max' _ _ (mem_filter.2 ⟨ha', h.trans hm⟩)

private lemma card_fiberMax (q : G → Q) (A : Finset G) : #(fiberMax q A) = #(A.image q) := by
  rw [← image_fiberMax, card_image_of_injOn]
  intro a ha a' ha' h
  obtain ⟨ha, hmax⟩ := mem_filter.1 (mem_coe.1 ha)
  obtain ⟨ha', hmax'⟩ := mem_filter.1 (mem_coe.1 ha')
  exact le_antisymm (hmax' a ha h) (hmax a' ha' h.symm)

variable [AddCommGroup G] [AddCommGroup Q]

private lemma disjoint_add_pair_filter_add_singleton {q : G →+ Q} (A : Finset G) (b₁ b : G)
    {g : G} (hqg : q g = 0) :
    Disjoint (A + {b₁, b₁ + g}) ({a ∈ A | q a + q (b - b₁) ∉ A.image q} + {b}) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_add.1 hx
  obtain ⟨a', ha', _, hb, h⟩ := mem_add.1 hx'
  obtain rfl := mem_singleton.1 hb
  obtain ⟨-, ha'⟩ := mem_filter.1 ha'
  have hqt : q t = q b₁ := by
    obtain rfl | ht := mem_insert.1 ht
    · rfl
    · rw [mem_singleton.1 ht, map_add, hqg, add_zero]
  refine ha' (mem_image.2 ⟨a, ha, ?_⟩)
  have hq := congrArg q h
  rw [map_add, map_add, hqt] at hq
  rw [map_sub, ← add_sub_assoc, hq, add_sub_cancel_right]

variable [IsOrderedAddMonoid G]

private lemma disjoint_add_singleton_fiberMax_add_singleton {q : G →+ Q} (A : Finset G) (b₁ : G)
    {g : G} (hg : 0 < g) (hqg : q g = 0) :
    Disjoint (A + {b₁}) (fiberMax q A + {b₁ + g}) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, _, hb, rfl⟩ := mem_add.1 hx
  obtain ⟨m, hm, _, hb', h⟩ := mem_add.1 hx'
  rw [mem_singleton.1 hb', mem_singleton.1 hb, add_left_comm, add_comm a, add_right_inj] at h
  subst h
  obtain ⟨-, hmax⟩ := mem_filter.1 hm
  exact (lt_add_of_pos_right m hg).not_ge (hmax _ ha (by simp [hqg]))

private lemma card_add_card_image_le_card_add_pair {q : G →+ Q} (A : Finset G) (b₁ : G) {g : G}
    (hg : 0 < g) (hqg : q g = 0) : #A + #(A.image q) ≤ #(A + {b₁, b₁ + g}) := by
  rw [← card_fiberMax, ← card_add_singleton A b₁, ← card_add_singleton (fiberMax q A) (b₁ + g),
    ← card_union_of_disjoint (disjoint_add_singleton_fiberMax_add_singleton A b₁ hg hqg)]
  exact card_le_card (union_subset (add_subset_add_left (by simp))
    (add_subset_add (filter_subset _ _) (by simp)))

private lemma card_add_card_image_add_card_filter_le {q : G →+ Q} (A : Finset G) (b₁ b : G)
    {g : G} (hg : 0 < g) (hqg : q g = 0) :
    #A + #(A.image q) + #{a ∈ A | q a + q (b - b₁) ∉ A.image q} ≤ #(A + {b₁, b₁ + g, b}) := by
  grw [card_add_card_image_le_card_add_pair A b₁ hg hqg]
  rw [← card_add_singleton {a ∈ A | q a + q (b - b₁) ∉ A.image q} b,
    ← card_union_of_disjoint (disjoint_add_pair_filter_add_singleton A b₁ b hqg)]
  exact card_le_card (union_subset (add_subset_add_left (by grind))
    (add_subset_add (filter_subset _ _) (by simp)))

private lemma add_le_of_sub_eq_zsmul {b₁ b b' g : G} (hg : 0 ≤ g) (hb' : b₁ ≤ b') {n : ℤ}
    (hn : 0 < n) (h : b - b' = n • g) : b₁ + g ≤ b := by
  have hng : g ≤ n • g := by simpa using zsmul_le_zsmul_left hg (by grind : (1 : ℤ) ≤ n)
  rw [sub_eq_iff_eq_add] at h
  rw [h, add_comm]
  exact add_le_add hng hb'

omit [DecidableEq Q] in
private lemma injOn_map_sub_erase {q : G →+ Q} {B : Finset G} {b₁ g : G} (hg : 0 ≤ g)
    (hq : ∀ x, q x = 0 → x ∈ AddSubgroup.zmultiples g) (hB : ∀ b ∈ B, b₁ ≤ b ∧ b ≤ b₁ + g) :
    Set.InjOn (fun b ↦ q (b - b₁)) (B.erase (b₁ + g) : Set G) := by
  intro b hb b' hb' h
  obtain ⟨hne, hbB⟩ := mem_erase.1 (mem_coe.1 hb)
  obtain ⟨hne', hbB'⟩ := mem_erase.1 (mem_coe.1 hb')
  have h0 : q (b - b') = 0 := by
    rw [← sub_sub_sub_cancel_right b b' b₁, map_sub]
    exact sub_eq_zero.2 h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq _ h0)
  obtain ⟨hb₁b, hbg⟩ := hB b hbB
  obtain ⟨hb₁b', hb'g⟩ := hB b' hbB'
  obtain hn0 | rfl | hn0 := lt_trichotomy n 0
  · exact absurd (hb'g.antisymm (add_le_of_sub_eq_zsmul hg hb₁b (neg_pos.2 hn0)
      (by simp [neg_zsmul, hn]))) hne'
  · rw [zero_zsmul] at hn
    exact sub_eq_zero.1 hn.symm
  · exact absurd (hbg.antisymm (add_le_of_sub_eq_zsmul hg hb₁b' hn0 hn.symm)) hne

private lemma card_le_card_image_map_sub_add_one {q : G →+ Q} {B : Finset G} {b₁ g : G}
    (hg : 0 ≤ g) (hq : ∀ x, q x = 0 → x ∈ AddSubgroup.zmultiples g)
    (hB : ∀ b ∈ B, b₁ ≤ b ∧ b ≤ b₁ + g) : #B ≤ #(B.image fun b ↦ q (b - b₁)) + 1 := by
  grw [← image_subset_image (erase_subset (b₁ + g) B),
    card_image_of_injOn (injOn_map_sub_erase hg hq hB)]
  exact Nat.le_add_of_sub_le card_sub_one_le_card_erase

private lemma exists_three_translates_of_pos {A B : Finset G} {b₁ g : G} (hg : 0 < g)
    (hb₁ : b₁ ∈ B) (hb₂ : b₁ + g ∈ B) (hB : ∀ b ∈ B, b₁ ≤ b ∧ b ≤ b₁ + g) (hAB : #B ≤ #A) :
    ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1 := by
  classical
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples g)
  have hqg : q g = 0 := (QuotientAddGroup.eq_zero_iff g).2 (AddSubgroup.mem_zmultiples g)
  have h₃ := card_le_card_image_map_sub_add_one (q := q) hg.le
    (fun x ↦ (QuotientAddGroup.eq_zero_iff x).1) hB
  obtain ⟨β, hβ, h₄⟩ := exists_card_le_card_filter_add_card_image q
    (B' := B.image fun b ↦ q (b - b₁)) (image_nonempty.2 ⟨b₁, hb₁⟩) (card_image_le.trans hAB)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hβ
  have h₂ := card_add_card_image_add_card_filter_le A b₁ b hg hqg
  exact ⟨{b₁, b₁ + g, b}, by grind, card_le_three, by grind⟩

end Ordered

/-- **Theorem 1** of Bollobás, Leader and Tiba. If `#B ≤ #A`, some `T ⊆ B` with at most three
elements has `#A + #B ≤ #(A + T) + 1`. -/
lemma exists_subset_card_le_three_le_card_add {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A B : Finset G} (hB : B.Nonempty) (hAB : #B ≤ #A) :
    ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1 := by
  obtain h1 | h1 := le_or_gt #B 1
  · refine ⟨{B.min' hB}, singleton_subset_iff.2 (min'_mem _ _), by simp, ?_⟩
    rw [card_add_singleton]
    grind
  · refine exists_three_translates_of_pos (sub_pos.2 (min'_lt_max'_of_card B h1))
      (min'_mem B hB) ?_ ?_ hAB
    · rw [add_sub_cancel]
      exact max'_mem B hB
    · intro b hb
      rw [add_sub_cancel]
      exact ⟨min'_le _ _ hb, le_max' _ _ hb⟩

/-- The three translates theorem in `Fin d → ℤ`. -/
lemma exists_subset_card_le_three_le_card_add_pi {d : ℕ} {A B : Finset (Fin d → ℤ)}
    (hB : B.Nonempty) (hAB : #B ≤ #A) : ∃ T ⊆ B, #T ≤ 3 ∧ #A + #B ≤ #(A + T) + 1 := by
  let e := toLexAddEquiv (Fin d → ℤ)
  obtain ⟨T, hT, hT₃, h⟩ := exists_subset_card_le_three_le_card_add (A := A.image e)
    (B := B.image e) (hB.image e) (by simpa [card_image_of_injective _ e.injective] using hAB)
  refine ⟨T.image e.symm, ?_, card_image_le.trans hT₃, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hT ht)
    simpa using hb
  · rw [card_image_of_injective _ e.injective, card_image_of_injective _ e.injective] at h
    rw [← card_image_of_injective (A + T.image e.symm) e.injective, image_add,
      (by simp [image_image] : (T.image e.symm).image e = T)]
    convert h

end CountingDoubling
