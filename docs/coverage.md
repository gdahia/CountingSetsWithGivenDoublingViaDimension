# Paper coverage

Numbering follows arXiv:2609.05384v2. Lean names are in the namespace `CountingDoubling`, and paths
are relative to `CountingSetsWithGivenDoublingViaDimension/`.

| Result | Lean | Module | Status |
| --- | --- | --- | --- |
| Theorem 1.1 | `exists_tendsto_zero_sum_le_card_filter_card_add_le_and_le` | `Nat.lean` | proved |
| Theorem 1.2 | `exists_subset_mul_card_le_card_add_and_card_le` | `Int.lean` | proved, by the argument of Song |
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
| Theorem 5.1 (Jing–Mudgal, cited) | | | not needed |
| Definition 5.2 | | | not needed |
| Proposition 5.3 | | | not needed |
| Theorem 5.4 (Bollobás–Leader–Tiba, cited) | | | not needed |
| Corollary 5.4.1 | | | not needed |
| Proposition 5.5 | | | not needed |
| Theorem 5.6 (weak PFR, cited) | | | not needed |
| Theorem 5.7 (Fox–Luo–Pham–Zhou, cited) | | | not needed |
| Proposition 5.8 (cited) | | | not needed |
| Theorem 6.1 (Chang, cited) | `ChangFreimanRuzsa.exists_tProperGAP_subset_dim_le_card_le` | `ChangFreimanRuzsa.Explicit` | from the `ChangFreimanRuzsa` project, with explicit constants |
| Lemma 6.2 (Green–Hunter, cited) | | | not needed |
| Theorem 7.1 | `sum_div_mul_choose_le_card_sumsetFamily`, `sum_mul_choose_le_card_sumsetFamily` | `SumsetFamily/Construction.lean` | proved |
| Lemma A.1 | `choose_floor_le_two_rpow_mul_choose_progLength` | `SumsetFamily/Choose.lean` | proved |
| Lemma A.2 | `choose_floor_le_two_rpow_mul_choose_floor` | `SumsetFamily/Choose.lean` | proved |
| Lemma A.3 | `choose_floor_half_le_two_rpow_mul_choose_progLength` | `SumsetFamily/Choose.lean` | proved |
| Proposition B.1 | `exists_card_eq_forall_add_notMem_add` | `FreimanLemma/Separation.lean` | proved |
| Observation B.2 | `exists_hyperplane_of_mem_extremePoints` | `FreimanLemma/Separation.lean` | proved |

## Results not in the paper

These are from Zeyan Song, *Few translates via period lattices*, hexagon:2612.07036v1. They take the
place of the arguments of Section 5 of the paper and of the theorem of Jing and Mudgal.

| Result of Song | Lean | Module |
| --- | --- | --- |
| Theorem 1.1, with the periods stopped after `r` steps | `exists_subset_card_le_two_mul_forall_le_card_add`, `exists_subset_card_add_ge_of_le_rank` | `Translates/FewTranslates.lean` |
| Lemma 2.1 and Corollary 2.2 | `sum_card_image_mk_le_card_add` | `Translates/Periods.lean` |
| Lemma 2.3 | `exists_basis_forall_mem_extremePoints` | `Translates/VertexBasis.lean` |
| Lemma 3.1 (Heller, cited) | `card_le_of_isUnimodularFamily` | `Translates/Heller.lean` |

Theorem 1.1 of Song is for a full-dimensional polytope `P`, with `d` the dimension. Here `Q` is any
finite set of rank at least `r ≥ 1` in a finite-dimensional real vector space and `P` is its convex
hull. The `2 * r` translates lie in `Q` and the loss is `(r + 2).choose 3`. Proposition 5.1 of Song,
the sharpness of `2 * d`, is not formalized.

## Differences from the paper

- **Theorem 1.1** is stated for `2 ≤ k`. For `k = 1` the sum is empty and the count is not zero. The
  factor `2 ^ o(k)` is replaced by the bounds `2 ^ (-(ε k * k))` and `2 ^ (ε k * k)` with `ε k`
  tending to zero and independent of `n` and `m`. The proof takes `ε = mainError`. The exponent `α`
  is `1 / 2000`.
- **Theorem 1.2** needs `1 ≤ r`. The constant `C` of the paper is replaced by `1` in the lower bound
  for `γ`, and the bound on `#T` is `2 * r ^ 3`. If `(r + 2).choose 3 ≤ γ * (r + 1) * #X`, the `2 * r`
  translates of the theorem of Song suffice. Otherwise `#X ≤ 2 * r ^ 3`, and `T = X` works by
  Freiman's lemma.
- **Theorem 2.4** needs `1 ≤ r` and does not need `Y ⊆ X + X`. The proof bounds the set of
  translates with many missing sums directly, without the iteration of the paper. It takes the
  translates from the theorem of Song for every rank, so the exponent of `r` is `1` and
  `supsatConst γ`, the constant `c(γ)`, is `γ / 16`. Accordingly `containersExp`, the constant `C` of
  Theorem 3.1, is `3`.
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
