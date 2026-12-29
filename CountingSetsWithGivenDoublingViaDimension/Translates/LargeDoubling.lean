/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Large sumsets from few translates of a set with large doubling

Theorem 1.1 of Fox, Luo, Pham and Zhou, *Small subsets with large sumset: beyond the
Cauchy–Davenport bound*, with the constant `1 / 14` of their proof. A finite nonempty subset `A` of
an abelian group with `#(A + A) = κ * #A` has, for each `1 ≤ s`, a subset `T` of at most `s`
elements with `1 / 14 * min (κ ^ (1 / 3)) s * #A ≤ #(A + T)`.

The proof adds the elements of `T` one at a time. If `C = A + T` has fewer than
`1 / 14 * κ ^ (1 / 3) * #A` elements, then some `b ∈ A` has `a + b ∉ C` for at least `1 / 14 * #A`
of the `a ∈ A`, and adding `b` to `T` adds these `a + b` to `C`. Otherwise, every `b ∈ A` has
`a + b ∈ C` for most `a ∈ A`. Then every `x + y` with `x, y ∈ A` has many representations
`(a + x) - (a + b) + (b + y)` by elements of `C`, more than the `#C ^ 3` triples of `C` allow.

## Main statements

* `exists_subset_card_add_ge`: Theorem 1.1 of Fox, Luo, Pham and Zhou.
-/

public section

open Finset
open scoped Pointwise

namespace CountingDoubling

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A C T : Finset G} {x y : G}

/-- The pairs `(a, b)` of elements of `A` with `a + x`, `a + b` and `b + y` in `C`. Each gives the
representation `x + y = (a + x) - (a + b) + (b + y)` by elements of `C`. -/
private def walks (A C : Finset G) (x y : G) : Finset (G × G) :=
  (A ×ˢ A).filter fun (a, b) ↦ a + x ∈ C ∧ a + b ∈ C ∧ b + y ∈ C

private lemma card_walks_le_card_filter (A C : Finset G) (x y : G) :
    #(walks A C x y) ≤ #((C ×ˢ C ×ˢ C).filter fun (c, c', c'') ↦ c - c' + c'' = x + y) := by
  apply card_le_card_of_injOn fun (a, b) ↦ (a + x, a + b, b + y)
  · rintro ⟨a, b⟩ hab
    obtain ⟨-, h₁, h₂, h₃⟩ := mem_filter.1 hab
    simpa [h₁, h₂, h₃] using by abel
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    simp_all

private lemma sum_card_filter_le (A C : Finset G) :
    ∑ z ∈ A + A, #((C ×ˢ C ×ˢ C).filter fun (c, c', c'') ↦ c - c' + c'' = z) ≤ #C ^ 3 := by
  rw [sum_card_fiberwise_eq_card_filter]
  grw [card_filter_le]
  simp [pow_succ, mul_assoc]

private lemma card_add_mul_le_card_pow {w : ℝ} (h : ∀ x ∈ A, ∀ y ∈ A, w ≤ #(walks A C x y)) :
    #(A + A) * w ≤ #C ^ 3 := by
  calc #(A + A) * w
    _ = ∑ _z ∈ A + A, w := by simp
    _ ≤ ∑ z ∈ A + A, (#((C ×ˢ C ×ˢ C).filter fun (c, c', c'') ↦ c - c' + c'' = z) : ℝ) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      grw [h x hx y hy]
      exact mod_cast card_walks_le_card_filter A C x y
    _ ≤ #C ^ 3 := mod_cast sum_card_filter_le A C

private lemma card_filter_add_notMem_le {m : ℕ} (hm : ∀ b ∈ A, #{a ∈ A | a + b ∉ C} ≤ m) :
    #((A ×ˢ A).filter fun (a, b) ↦ a + b ∉ C) ≤ #A * m := by
  simp only [card_filter, sum_product_right]
  simpa [card_filter] using sum_le_card_nsmul _ _ _ hm

private lemma product_subset_walks_union (A C : Finset G) (x y : G) :
    A ×ˢ A ⊆ walks A C x y ∪ ({a ∈ A | a + x ∉ C} ×ˢ A ∪
      ((A ×ˢ A).filter (fun (a, b) ↦ a + b ∉ C) ∪ A ×ˢ {b ∈ A | b + y ∉ C})) := by
  rintro ⟨a, b⟩ hab
  simp only [walks, mem_union, mem_filter, mem_product] at hab ⊢
  tauto

private lemma card_mul_card_le_card_walks_add (hx : x ∈ A) (hy : y ∈ A) {m : ℕ}
    (hm : ∀ b ∈ A, #{a ∈ A | a + b ∉ C} ≤ m) :
    #A * #A ≤ #(walks A C x y) + 3 * (#A * m) := by
  have h := card_le_card (product_subset_walks_union A C x y)
  rw [card_product] at h
  grw [card_union_le, card_union_le, card_union_le, card_product, card_product,
    card_filter_add_notMem_le hm, hm x hx, hm y hy] at h
  linarith

private lemma card_pow_three_lt (hA : A.Nonempty)
    (hC : #C < 1 / 14 * (#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ) * #A) :
    #C ^ 3 < (1 / 14 : ℝ) ^ 3 * (#(A + A) * (#A * #A)) := by
  have hn : (0 : ℝ) < #A := mod_cast hA.card_pos
  have h := pow_lt_pow_left₀ hC (by positivity) three_ne_zero
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity)] at h
  norm_num at h ⊢
  exact h.trans_eq (by field_simp)

private lemma exists_card_filter_add_notMem_ge (hA : A.Nonempty)
    (hC : #C < 1 / 14 * (#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ) * #A) :
    ∃ b ∈ A, 1 / 14 * (#A : ℝ) ≤ #{a ∈ A | a + b ∉ C} := by
  by_contra! h
  have hn : (0 : ℝ) < #A := mod_cast hA.card_pos
  have hm : ⌊1 / 14 * (#A : ℝ)⌋₊ ≤ 1 / 14 * (#A : ℝ) := Nat.floor_le (by positivity)
  have hw (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      #A * #A - 3 * (#A * ⌊1 / 14 * (#A : ℝ)⌋₊) ≤ (#(walks A C x y) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast card_mul_card_le_card_walks_add hx hy fun b hb ↦ Nat.le_floor (h b hb).le
  nlinarith [card_add_mul_le_card_pow hw, card_pow_three_lt hA hC,
    mul_nonneg (mul_pos (Nat.cast_pos.2 (hA.add hA).card_pos) hn).le (sub_nonneg.2 hm),
    mul_pos (Nat.cast_pos.2 (hA.add hA).card_pos) (mul_pos hn hn)]

private lemma card_add_insert (A T : Finset G) (b : G) :
    #(A + insert b T) = #(A + T) + #{a ∈ A | a + b ∉ A + T} := by
  have h : (A + {b}) \ (A + T) = {a ∈ A | a + b ∉ A + T}.image (· + b) := by
    have hb : A + {b} = A.image (· + b) := image₂_singleton_right
    rw [hb, sdiff_eq_filter, filter_image]
  rw [insert_eq, add_union, ← card_sdiff_add_card, h,
    card_image_of_injective _ (add_left_injective b), add_comm]

private lemma exists_subset_card_add_ge_succ (hA : A.Nonempty) {s : ℕ} (hT : T ⊆ A)
    (hTs : #T ≤ s) (h : 1 / 14 * min ((#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ)) s * #A ≤ #(A + T)) :
    ∃ T ⊆ A, #T ≤ s + 1 ∧
      1 / 14 * min ((#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ)) (s + 1 : ℕ) * #A ≤ #(A + T) := by
  obtain hC | hC := le_or_gt (1 / 14 * (#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ) * #A) #(A + T)
  · refine ⟨T, hT, by lia, ?_⟩
    grw [← hC, min_le_left]
  obtain ⟨b, hb, hbad⟩ := exists_card_filter_add_notMem_ge hA hC
  refine ⟨insert b T, insert_subset hb hT, (card_insert_le _ _).trans (by lia), ?_⟩
  have hmin : min ((#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ)) (s + 1) ≤
      min ((#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ)) s + 1 := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) le_rfl
  rw [card_add_insert]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg' (n := #A) (α := ℝ))]

/-- **Theorem 1.1** of Fox, Luo, Pham and Zhou. For `κ = #(A + A) / #A`, some `T ⊆ A` with at most
`s` elements has `1 / 14 * min (κ ^ (1 / 3)) s * #A ≤ #(A + T)`. -/
lemma exists_subset_card_add_ge (hA : A.Nonempty) {s : ℕ} (hs : 1 ≤ s) :
    ∃ T ⊆ A, #T ≤ s ∧ 1 / 14 * min ((#(A + A) / #A : ℝ) ^ (1 / 3 : ℝ)) s * #A ≤ #(A + T) := by
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨a, ha⟩ := hA
    refine ⟨{a}, singleton_subset_iff.2 ha, by simp, ?_⟩
    grw [card_add_singleton, min_le_right]
    linarith [Nat.cast_nonneg' (n := #A) (α := ℝ)]
  | succ s _ ih =>
    obtain ⟨T, hT, hTs, h⟩ := ih
    exact exists_subset_card_add_ge_succ hA hT hTs h

end CountingDoubling
