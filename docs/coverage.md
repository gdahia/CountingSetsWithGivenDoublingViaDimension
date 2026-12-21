# Paper coverage

Numbering follows arXiv:2609.05384v2. Lean names are in the namespace `CountingDoubling`, and paths
are relative to `CountingSetsWithGivenDoublingViaDimension/`.

| Result | Lean | Module | Status |
| --- | --- | --- | --- |
| Theorem 1.1 | `exists_tendsto_zero_sum_le_card_filter_card_add_le_and_le` | `Nat.lean` | proved |
| Theorem 1.2 | `exists_subset_mul_card_le_card_add_and_card_le` | `Int.lean` | proved |
| Definition 2.1 | `box`, `boxFamily`, `boxSize` | `Count/FullRankSets.lean` | defined |
| Lemma 2.2 (Freiman's lemma, cited) | `affineRank_add_one_mul_card_le`, `add_one_mul_card_le_of_le_rank` | `FreimanLemma/Basic.lean` | proved |
| Inequality (4) | `card_sumsetFamily_le_sum` | `Count/FullRankSets.lean` | proved |
| Lemma 2.3 | `card_boxFamily_le` | `Count/UpperBound.lean` | proved |
| Theorem 2.4 | `le_card_of_hasRobustRank` | `Supersaturation.lean` | proved |
| Theorem 3.1 | `exists_containers` | `Containers/FullRank.lean` | proved |
| Theorem 3.2 | `exists_rank_eq_isAddFreimanIso` | `FreimanTheorem.lean` | proved |
| Lemma 3.3 | `card_filter_isAffineImage_le` | `AffineImages.lean` | proved |
| Lemma 3.4 | `dim_le_two_mul_doubling`, `dim_le_doubling_add`, `dim_le_doubling` | `SumsetFamily/Dimension.lean` | proved |
| Lemma 4.1 | `exists_robust_subset` | `Rank/Robust.lean` | proved |
| Theorem 4.2 (Campos, cited) | `SumsetContainers.exists_family_card_le_exp_forall_exists_subset` | `ContainersForSumsets.Sumset.Containers` | from the `ContainersForSumsets` project |
| Lemma 4.3 | `card_inter_add_bounds` | `Containers/ApproximateSumset.lean` | proved |
| Theorem 5.1 (Jing–Mudgal, cited) | | | not used; `exists_subset_card_add_ge_of_le_rank` in `Translates/SmallRank.lean` takes its place |
| Definition 5.2 | `fiber`, `fiberPairs` | `Translates/Fibers.lean` | defined |
| Proposition 5.3 | `exists_card_add_ge_of_ker`, `affineRank_add_one_mul_sum_le` | `Translates/Fibers.lean`, `FreimanLemma/Basic.lean` | proved |
| Theorem 5.4 (Bollobás–Leader–Tiba, cited) | `exists_subset_card_le_three_le_card_add` | `Translates/ThreeTranslates.lean` | proved |
| Corollary 5.4.1 | `exists_subset_card_le_three_le_card_add_pi` | `Translates/ThreeTranslates.lean` | proved |
| Proposition 5.5 | `sum_sup_card_fiber_add_le` | `Translates/Fibers.lean` | proved |
| Theorem 5.6 (weak PFR, cited) | `exists_subset_rank_le_log` | `Translates/WeakPFR.lean` | from the `PFR` project |
| Theorem 5.7 (Fox–Luo–Pham–Zhou, cited) | `exists_subset_card_add_ge` | `Translates/LargeDoubling.lean` | proved |
| Proposition 5.8 (cited) | `exists_card_add_ge_of_many_fibers` | `Translates/Fibers.lean` | proved |
| Theorem 6.1 (Chang, cited) | `ChangFreimanRuzsa.exists_tProperGAP_subset_dim_le_card_le` | `ChangFreimanRuzsa.Explicit` | from the `ChangFreimanRuzsa` project, with explicit constants |
| Lemma 6.2 (Green–Hunter, cited) | | | not needed |
| Theorem 7.1 | `sum_div_mul_choose_le_card_sumsetFamily`, `sum_mul_choose_le_card_sumsetFamily` | `SumsetFamily/Construction.lean` | proved |
| Lemma A.1 | `choose_floor_le_two_rpow_mul_choose_progLength` | `SumsetFamily/Choose.lean` | proved |
| Lemma A.2 | `choose_floor_le_two_rpow_mul_choose_floor` | `SumsetFamily/Choose.lean` | proved |
| Lemma A.3 | `choose_floor_half_le_two_rpow_mul_choose_progLength` | `SumsetFamily/Choose.lean` | proved |
| Proposition B.1 | `exists_card_eq_forall_add_notMem_add` | `FreimanLemma/Separation.lean` | proved |
| Observation B.2 | `exists_hyperplane_of_mem_extremePoints` | `FreimanLemma/Separation.lean` | proved |

## Results not in the paper

These take the place of the theorem of Jing and Mudgal in the proof of Theorem 2.4.

| Result | Lean | Module |
| --- | --- | --- |
| Few translates for sets of rank at least `r`, with a bound depending on `r` and `γ` | `exists_subset_card_add_ge_of_le_rank`, `smallRankTranslates` | `Translates/SmallRank.lean` |
| Disjoint translates of `B` outside `A + B` when `A + B` has smaller rank than `X` | `exists_translates_disjoint_add` | `Translates/DisjointTranslates.lean` |
| Ruzsa's asymmetric form of Freiman's lemma for finite subsets of `Fin d → ℤ` | `max_card_add_mul_min_card_le_of_le_rank` | `FreimanLemma/Asymmetric.lean` |

## Differences from the paper

- **Theorem 1.1** is stated for `2 ≤ k`. For `k = 1` the sum is empty and the count is not zero. The
  factor `2 ^ o(k)` is replaced by the bounds `2 ^ (-(ε k * k))` and `2 ^ (ε k * k)` with `ε k`
  tending to zero and independent of `n` and `m`. The proof takes `ε = mainError`. The exponent `α`
  is `1 / 2000`.
- **Theorem 1.2** needs `1 ≤ r`. The constant `C` of the paper is replaced by `4000` in the lower
  bound for `γ` and by `12 * 28 ^ 204 * r ^ 206` in the bound for `#T`.
- **Theorem 2.4** needs `1 ≤ r` and does not need `Y ⊆ X + X`. The proof bounds the set of
  translates with many missing sums directly, without the iteration of the paper. For ranks
  `r ≤ 128 * 4000 ^ 2 / γ ^ 2`, where Theorem 1.2 does not apply, the paper takes the translates
  from the theorem of Jing and Mudgal (Theorem 5.1). The formalization does not use that theorem. It
  proves `exists_subset_card_add_ge_of_le_rank`: a set `X : Finset (Fin d → ℤ)` of rank at least `r`
  with `20 * (r + 1) ^ 2 / γ ≤ #X` has a subset `T` of at most `smallRankTranslates r γ` elements
  with `(1 - γ / 4) * (r + 1) * #X ≤ #(X + T)`. The proof applies Theorem 2 of Bollobás, Leader and
  Tiba, *Large sumsets from medium-sized subsets*, to the pair `(X, X)` with `σ = 2 * (r + 1)` and
  `ε = γ / 16`. This gives subsets `A₀` and `B₀` of `X` and a bounded `A' ⊆ A₀` with `#(A' + B₀)`
  close to `#(A₀ + B₀)`. Ruzsa's asymmetric form of Freiman's lemma (I. Z. Ruzsa, *Sum of sets in
  several dimensions*, Combinatorica 14 (1994), 485–490) bounds `#(A₀ + B₀)` from below in terms of
  the rank `ρ` of `A₀ + B₀`. If `ρ < r`, then `r - ρ` further points of `X` give translates of `B₀`
  that are pairwise disjoint and disjoint from `A₀ + B₀`. The bound on `#T` depends on `γ` as well
  as on `r`, and it is of tower type, because the constant of the theorem of Bollobás, Leader and
  Tiba comes from the triangle removal lemma. So `supsatConst γ`, the constant `c(γ)` of Theorem
  2.4, and `containersConst γ`, the constant `M(γ)` of Theorem 3.1, are explicit but of tower type
  in `1 / γ`.
- **Theorem 4.2** is used for every `m`, without the lower bound `(log #Y) ^ 2 ≤ m`, and for every
  finite `I` with `J + J ⊆ I`.
- **Theorem 3.2** and **Definition 2.1** use coordinates between `0` and
  `exp (changExponent κ) * #A`, with `κ ≥ 2` a bound on the doubling, in place of the bound
  `exp (C₀ * (σ * log σ) ^ 3) * k ^ (2 * σ)`. The full rank model is a coordinate projection of the
  coefficients of the points of `A` in the progression, so its coordinates are at most the size of
  the progression and Lemma 6.2 is not used.
- **Lemma 3.3** assumes `B` nonempty.
- **Lemma 4.1** needs neither full rank nor `δ < 1 / d`.
- **Lemma 4.3** assumes `δ < γ` and `(1 - δ * d) * #X ≤ #X'`, which the paper's proof uses, and
  neither `#Y ≤ m` nor `k ≤ m`.
- **Proposition 5.3** is for `X : Finset (Fin d → ℤ)` and a linear map `p` on `Fin d → ℝ`. The
  subspace `W` of the paper is the kernel of `p`, and `Z` is the image of `X` under `p`.
- **Theorem 5.4** is proved in any linearly ordered abelian group, by averaging over the residues
  modulo `max B - min B`.
- **Appendix A**: binomial coefficients with real upper index are taken at the floor. The condition
  that `k` is large, `σ ≤ k ^ α` and `γ > k ^ (-1 / 2)` is replaced by the inequalities among the
  hypotheses of the three lemmas.
- **Appendix B**: the supporting hyperplane is found by rotating a separating hyperplane until it
  contains `affineRank Z'` points, not through the facets of a polytope.
- **Theorem 6.1** gives a `2`-proper progression of dimension at most `2 * κ - 1` and size at most
  `exp (changExponent κ) * #X`, where
  `changExponent κ = 2 * 10 ^ 11 * κ ^ 2 * (1 + log κ) ^ 3 + 2 * κ * log 2`, in place of
  `exp (C * κ ^ 2 * (log κ) ^ 3) * #X`. The dimension bound is not used, and the size bound is used
  through `changExponent κ ≤ 10 ^ 59 * κ ^ 20`.
