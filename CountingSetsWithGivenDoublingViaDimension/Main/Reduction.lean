/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.Integers
public import CountingSetsWithGivenDoublingViaDimension.AffineMaps
public import CountingSetsWithGivenDoublingViaDimension.Defs
import CountingSetsWithGivenDoublingViaDimension.Freiman.Lemma
import CountingSetsWithGivenDoublingViaDimension.FreimanTheorem

/-!
# Reduction to full rank sets in a box

Definition 2.1 and inequality (4) of the paper. Every set in `Λ_{n,k,m}` is an affine image of a
full rank `k`-subset `B` of a box `[-s, s]^d` with `|B + B| ≤ m`, for some `d` allowed by
Freiman's lemma. Counting the affine images of each `B` gives

`|Λ_{n,k,m}| ≤ ∑ d, n ^ (d + 1) * |Λ^{(d)}_{k,m}|`.

## Main definitions

* `box s d`: the box `[-s, s]^d` in `ℤ^d`.
* `boxFamily s d k m`: the family `Λ^{(d)}_{k,m}` of full rank `k`-subsets `B` of `box s d` with
  `|B + B| ≤ m`.
* `boxSize k m`: the side `s` of the box used for `Λ_{n,k,m}`.

## Main statements

* `card_sumsetFamily_le_sum`: inequality (4).
-/

public section

open Finset Real ChangFreimanRuzsa
open scoped Pointwise

namespace CountingDoubling

/-- The box `[-s, s]^d` in `ℤ^d`. -/
@[expose] def box (s d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Icc (-(s : ℤ)) s

lemma mem_box {s d : ℕ} {x : Fin d → ℤ} : x ∈ box s d ↔ ∀ i, -(s : ℤ) ≤ x i ∧ x i ≤ s := by
  simp [box]

lemma card_box (s d : ℕ) : #(box s d) = (2 * s + 1) ^ d := by
  simp [box, Int.card_Icc, (by grind : ((s : ℤ) + 1 + s).toNat = 2 * s + 1)]

open scoped Classical in
/-- The family `Λ^{(d)}_{k,m}`: the full rank `k`-subsets `B` of `[-s, s]^d` with
`|B + B| ≤ m`. -/
@[expose] noncomputable def boxFamily (s d k m : ℕ) : Finset (Finset (Fin d → ℤ)) :=
  {B ∈ (box s d).powersetCard k | #(B + B) ≤ m ∧ rank B = d}

lemma mem_boxFamily {s d k m : ℕ} {B : Finset (Fin d → ℤ)} :
    B ∈ boxFamily s d k m ↔ B ⊆ box s d ∧ #B = k ∧ #(B + B) ≤ m ∧ rank B = d := by
  simp [boxFamily, mem_powersetCard, and_assoc]

/-- The side of the box containing a full rank model of every set in `Λ_{n,k,m}`. -/
@[expose] noncomputable def boxSize (k m : ℕ) : ℕ :=
  ⌊exp (changIntExponent (max 2 ((m : ℝ) / k))) * k⌋₊

/-- Maps with the same fibres on a finite set have images of the same size. -/
private lemma card_image_eq_card_image {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset ι} {g₁ : ι → α} {g₂ : ι → β}
    (h : ∀ p ∈ s, ∀ q ∈ s, g₁ p = g₁ q ↔ g₂ p = g₂ q) : #(s.image g₁) = #(s.image g₂) := by
  have h₁ : #((s.image fun p ↦ (g₁ p, g₂ p)).image Prod.fst) =
      #(s.image fun p ↦ (g₁ p, g₂ p)) := by
    refine card_image_of_injOn ?_
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact Prod.ext hxy ((h p hp q hq).1 hxy)
  have h₂ : #((s.image fun p ↦ (g₁ p, g₂ p)).image Prod.snd) =
      #(s.image fun p ↦ (g₁ p, g₂ p)) := by
    refine card_image_of_injOn ?_
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact Prod.ext ((h p hp q hq).2 hxy) hxy
  rw [image_image] at h₁ h₂
  exact h₁.trans h₂.symm

/-- A Freiman isomorphism preserves the size of the sumset. -/
private lemma card_add_eq_of_isAddFreimanIso {α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq α] [DecidableEq β] {B : Finset α} {A : Finset β} {f : α → β}
    (hf : IsAddFreimanIso 2 (B : Set α) (A : Set β) f) : #(B + B) = #(A + A) := by
  have hA : A = B.image f := by
    rw [← coe_inj, coe_image]
    exact hf.bijOn.image_eq.symm
  have hAA : B.image f + B.image f = (B ×ˢ B).image fun p ↦ f p.1 + f p.2 := by
    ext z
    simp only [mem_add, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  rw [hA, hAA, ← image_add_product]
  refine card_image_eq_card_image ?_
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
  obtain ⟨ha, hb⟩ := mem_product.1 hp
  obtain ⟨hc, hd⟩ := mem_product.1 hq
  exact (hf.add_eq_add (mem_coe.2 ha) (mem_coe.2 hb) (mem_coe.2 hc) (mem_coe.2 hd)).symm

private lemma card_image_natCast_add (A : Finset ℕ) :
    #(A.image (Nat.cast : ℕ → ℤ) + A.image (Nat.cast : ℕ → ℤ)) = #(A + A) := by
  have h := image_add (Nat.castAddMonoidHom ℤ) (s := A) (t := A)
  rw [Nat.coe_castAddMonoidHom] at h
  rw [← h]
  exact card_image_of_injective _ Nat.cast_injective

/-- The coordinates given by Theorem 3.2 lie in the box of side `boxSize k m`. -/
private lemma subset_box_of_le {k m d : ℕ} {B : Finset (Fin d → ℤ)}
    (h : ∀ x ∈ B, ∀ i, 0 ≤ x i ∧
      (x i : ℝ) ≤ exp (changIntExponent (max 2 ((m : ℝ) / k))) * k) :
    B ⊆ box (boxSize k m) d := by
  intro x hx
  refine mem_box.2 ?_
  intro i
  obtain ⟨hi, hle⟩ := h x hx i
  have hle' : ((x i).toNat : ℝ) ≤ exp (changIntExponent (max 2 ((m : ℝ) / k))) * k := by
    rwa [(by exact_mod_cast Int.toNat_of_nonneg hi : ((x i).toNat : ℝ) = (x i : ℝ))]
  rw [boxSize]
  grind [Nat.le_floor hle']

/-- A full rank `k`-set with sumset of size at most `m` has an allowed dimension. -/
private lemma mem_dims_of_rank {k m d : ℕ} (hk : 2 ≤ k) {B : Finset (Fin d → ℤ)} (hB : #B = k)
    (hBB : #(B + B) ≤ m) (hrank : rank B = d) : d ∈ dims k m := by
  have h₂ := rank_add_one_le_card (card_pos.1 (by grind) : B.Nonempty)
  have h₃ := add_one_mul_card_le_of_le_rank B (le_refl (rank B))
  rw [hrank, hB] at h₂
  rw [hrank, hB] at h₃
  rw [dims, mem_filter, mem_Icc]
  exact ⟨⟨hrank ▸ one_le_rank (by grind), by grind⟩, by grind⟩

private lemma le_max_two_mul {m k : ℕ} (hk : (0 : ℝ) < k) : (m : ℝ) ≤ max 2 ((m : ℝ) / k) * k :=
  (div_mul_cancel₀ (m : ℝ) hk.ne').symm.le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hk.le)

private lemma card_add_le_max_mul {k m : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hcard : #(A.image (Nat.cast : ℕ → ℤ)) = k) (hAA : #(A + A) ≤ m) :
    (#(A.image (Nat.cast : ℕ → ℤ) + A.image (Nat.cast : ℕ → ℤ)) : ℝ) ≤
      max 2 ((m : ℝ) / k) * #(A.image (Nat.cast : ℕ → ℤ)) := by
  rw [card_image_natCast_add, hcard]
  exact (mod_cast hAA : (#(A + A) : ℝ) ≤ m).trans (le_max_two_mul (by positivity))

/-- Every set in `Λ_{n,k,m}` is an affine image of a member of `Λ^{(d)}_{k,m}`, for an allowed
`d`. -/
lemma exists_mem_boxFamily_isAffineImage {n k m : ℕ} (hk : 2 ≤ k) {A : Finset ℕ}
    (hA : A ∈ sumsetFamily n k m) :
    ∃ d ∈ dims k m, ∃ B ∈ boxFamily (boxSize k m) d k m, IsAffineImage B A := by
  rw [sumsetFamily, mem_filter, mem_powersetCard] at hA
  obtain ⟨⟨-, hcard⟩, hAA⟩ := hA
  have hcard' : #(A.image (Nat.cast : ℕ → ℤ)) = k := by
    rw [card_image_of_injective _ Nat.cast_injective, hcard]
  obtain ⟨d, B, φ, f, hrank, hiso, hφ, hbox⟩ := exists_full_rank_freiman_iso
    (card_pos.1 (by grind)) (le_max_left 2 _) (card_add_le_max_mul hk hcard' hAA)
  have hB : #B = k := (hiso.bijOn.finsetCard_eq f).trans hcard'
  have hBB : #(B + B) ≤ m := by
    rw [card_add_eq_of_isAddFreimanIso hiso, card_image_natCast_add]
    exact hAA
  rw [hcard'] at hbox
  refine ⟨d, mem_dims_of_rank hk hB hBB hrank, B,
    mem_boxFamily.2 ⟨subset_box_of_le hbox, hB, hBB, hrank⟩, φ, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hbx⟩ := mem_image.1 (mem_coe.1 (hiso.bijOn.mapsTo (mem_coe.2 hx)))
    refine ⟨b, hb, ?_⟩
    rw [hφ x hx, ← hbx]
    simp
  · intro a ha
    obtain ⟨x, hx, hxa⟩ := hiso.bijOn.surjOn (mem_coe.2 (mem_image_of_mem _ ha))
    refine ⟨x, hx, ?_⟩
    rw [hφ x hx, hxa]
    simp

/-- **Inequality (4)**: `|Λ_{n,k,m}| ≤ ∑ d, n ^ (d + 1) * |Λ^{(d)}_{k,m}|`. -/
theorem card_sumsetFamily_le_sum {n k m : ℕ} (hk : 2 ≤ k) :
    #(sumsetFamily n k m) ≤
      ∑ d ∈ dims k m, n ^ (d + 1) * #(boxFamily (boxSize k m) d k m) := by
  classical
  have hsub : sumsetFamily n k m ⊆ (dims k m).biUnion fun d ↦
      (boxFamily (boxSize k m) d k m).biUnion fun B ↦
        {A ∈ (Icc 1 n).powerset | IsAffineImage B A} := by
    intro A hA
    obtain ⟨d, hd, B, hB, hAB⟩ := exists_mem_boxFamily_isAffineImage hk hA
    rw [sumsetFamily, mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨hAn, -⟩, -⟩ := hA
    exact mem_biUnion.2 ⟨d, hd, mem_biUnion.2 ⟨B, hB, mem_filter.2 ⟨mem_powerset.2 hAn, hAB⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro d _
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (n ^ (d + 1)) ?_).trans ?_)
  · intro B hB
    obtain ⟨-, hcard, -, hrank⟩ := mem_boxFamily.1 hB
    convert card_affine_images_le n hrank (card_pos.1 (by grind))
  · rw [smul_eq_mul, mul_comm]

end CountingDoubling
