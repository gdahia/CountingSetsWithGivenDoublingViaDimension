# Paper coverage

Numbering follows arXiv:2609.05384v2. Lean names are in the namespace `CountingDoubling`; paths
are relative to `CountingSetsWithGivenDoublingViaDimension/`.

| Result | Lean | Module | Status |
| --- | --- | --- | --- |
| Theorem 1.1 | `card_sumsetFamily_bounds` | `Main/Theorem.lean` | proved |
| Theorem 1.2 | `exists_subset_card_add_ge_of_threshold_lt`, `exists_few_translates` | `Translates/FewTranslates.lean` | proved |
| Definition 2.1 | `box`, `boxFamily`, `boxSize` | `Main/Reduction.lean` | defined |
| Lemma 2.2 (Freiman's lemma, cited) | `affineRank_add_one_mul_card_le`, `add_one_mul_card_le_of_le_rank` | `Freiman/Lemma.lean` | proved |
| Inequality (4) | `card_sumsetFamily_le_sum` | `Main/Reduction.lean` | proved |
| Lemma 2.3 | `card_boxFamily_le` | `Main/Upper.lean` | proved |
| Theorem 2.4 | `le_card_of_hasRobustRank` | `Supersaturation.lean` | proved |
| Theorem 3.1 | `exists_containers` | `Containers/Main.lean` | proved |
| Theorem 3.2 | `exists_full_rank_freiman_iso` | `FreimanTheorem.lean` | proved |
| Lemma 3.3 | `card_affine_images_le` | `AffineMaps.lean` | proved |
| Lemma 3.4 | `dim_le_two_mul_doubling`, `dim_le_doubling_add`, `dim_le_doubling` | `DimDoubling.lean` | proved |
| Lemma 4.1 | `exists_robust_subset` | `Containers/Robust.lean` | proved |
| Theorem 4.2 (Campos, cited) | `SumsetContainers.exists_containers` | `ContainersForSumsets.Sumset.Containers` | from the `ContainersForSumsets` project |
| Lemma 4.3 | `card_inter_add_bounds` | `Containers/SizeOfY.lean` | proved |
| Theorem 5.1 (Jing–Mudgal, cited) | | | not used; `exists_subset_card_add_ge_of_le_rank` in `Translates/SmallRank.lean` takes its place |
| Definition 5.2 | `fibre`, `fibrePairs` | `Translates/Fibres.lean` | defined |
| Proposition 5.3 | `exists_card_add_ge_of_ker`, `affineRank_add_one_mul_sum_le` | `Translates/Fibres.lean`, `Freiman/Lemma.lean` | proved |
| Theorem 5.4 (Bollobás–Leader–Tiba, cited) | `exists_three_translates` | `Translates/ThreeTranslates.lean` | proved |
| Corollary 5.4.1 | `exists_three_translates_pi` | `Translates/ThreeTranslates.lean` | proved |
| Proposition 5.5 | `sum_sup_card_fibre_add_le` | `Translates/Fibres.lean` | proved |
| Theorem 5.6 (weak PFR, cited) | `exists_subset_rank_le_log` | `Translates/WeakPFR.lean` | from the `PFR` project |
| Theorem 5.7 (Fox–Luo–Pham–Zhou, cited) | `LargeSumsetsFromSubsets.exists_subset_card_add_ge` | `LargeSumsetsFromSubsets.FewTranslates` | from the `LargeSumsetsFromSubsets` project |
| Proposition 5.8 (cited) | `exists_card_add_ge_of_many_fibres` | `Translates/Fibres.lean` | proved |
| Theorem 6.1 (Chang, cited) | `ChangFreimanRuzsa.exists_twoProperGAP_of_small_sumset` | `ChangFreimanRuzsa.Integers` | from the `ChangFreimanRuzsa` project, with larger constants |
| Lemma 6.2 (Green–Hunter, cited) | | | not needed |
| Theorem 7.1 | `sum_div_mul_choose_le_card_sumsetFamily`, `sum_mul_choose_le_card_sumsetFamily` | `LowerBound.lean` | proved |
| Lemma A.1 | `choose_floor_le_main` | `Binomial.lean` | proved |
| Lemma A.2 | `choose_floor_le_choose_floor` | `Binomial.lean` | proved |
| Lemma A.3 | `choose_floor_le_choose_progLength` | `Binomial.lean` | proved |
| Proposition B.1 | `exists_card_eq_forall_add_notMem_add` | `Freiman/Separation.lean` | proved |
| Observation B.2 | `exists_hyperplane_of_mem_extremePoints` | `Freiman/Separation.lean` | proved |

## Results not in the paper

These take the place of the theorem of Jing and Mudgal in the proof of Theorem 2.4.

| Result | Lean | Module |
| --- | --- | --- |
| Few translates for sets of rank at least `r`, with a bound depending on `r` and `γ` | `exists_subset_card_add_ge_of_le_rank`, `smallRankTranslates` | `Translates/SmallRank.lean` |
| Disjoint translates of `B` outside `A + B` when `A + B` has smaller rank than `X` | `exists_translates_disjoint_add` | `Translates/DisjointTranslates.lean` |
| Ruzsa's asymmetric form of Freiman's lemma for subsets of `ℤ^d` | `max_card_add_mul_min_card_le_of_le_rank` | `Freiman/Asymmetric.lean` |

## Differences from the paper

- **Theorem 1.1** is stated for `k ≥ 2`; for `k = 1` the sum is empty while `Λ_{n,1,m}` is not.
  The error `2^{o(k)}` is `2 ^ (± mainError k * k)` with `mainError k → 0`, uniformly in `n`
  and `m`, and `α = 1 / 2000`.
- **Theorem 1.2** needs `r ≥ 1`. Its constants are `fewTranslatesThreshold = 4000`,
  `fewTranslatesConst = 12 * 28 ^ 204` and `fewTranslatesExp = 206`.
- **Theorem 2.4** needs `r ≥ 1` and does not need `Y ⊆ X + X`. The proof bounds the set of
  translates with many missing sums directly, without the iteration of the paper. For ranks
  `r ≤ 128 * 4000 ^ 2 / γ ^ 2`, where Theorem 1.2 does not apply, the paper takes the translates
  from the theorem of Jing and Mudgal (Theorem 5.1). The formalization does not use that
  theorem. It proves `exists_subset_card_add_ge_of_le_rank`: a set `X ⊆ ℤ^d` of rank at least
  `r` with `|X| ≥ 20 * (r + 1) ^ 2 / γ` has a subset `T` of at most `smallRankTranslates r γ`
  elements with `|X + T| ≥ (1 - γ / 4) * (r + 1) * |X|`. The proof applies Theorem 2 of
  Bollobás, Leader and Tiba, *Large sumsets from medium-sized subsets*, to the pair `(X, X)`
  with `σ = 2 * (r + 1)` and `ε = γ / 16`. This gives `A₀, B₀ ⊆ X` and a bounded `A' ⊆ A₀`
  with `|A' + B₀|` close to `|A₀ + B₀|`. Ruzsa's asymmetric form of Freiman's lemma (I. Z.
  Ruzsa, *Sum of sets in several dimensions*, Combinatorica 14 (1994), 485–490) bounds
  `|A₀ + B₀|` from below in terms of the rank `ρ` of `A₀ + B₀`, and if `ρ < r` then `r - ρ`
  further points of `X` give translates of `B₀` that are pairwise disjoint and disjoint from
  `A₀ + B₀`. The bound on `|T|` depends on `γ` as well as on `r`, and it is of tower type,
  because the constant of the theorem of Bollobás, Leader and Tiba comes from the triangle
  removal lemma. So `supsatConst γ`, the constant `c(γ)` of Theorem 2.4, and
  `containersConst γ`, the constant `M(γ)` of Theorem 3.1, are explicit but of tower type in
  `1 / γ`.
- **Theorem 4.2** is used for every `m`, without `m ≥ (log |Y|) ^ 2`, and for every finite `I`
  with `J + J ⊆ I`, as ContainersForSumsets states it.
- **Theorem 3.2** and **Definition 2.1** use the box `[0, s]^d` with
  `s = exp (changIntExponent κ) * |A|`, `κ ≥ 2` a bound on the doubling, in place of
  `s = exp (C₀ * (σ * log σ) ^ 3) * k ^ (2 * σ)`. The full rank model is a coordinate projection
  of the image of `A` in the box of the progression, so its coordinates are at most the size of
  the progression and Lemma 6.2 is not used.
- **Lemma 3.3** assumes `B` nonempty.
- **Lemma 4.1** needs neither full rank nor `δ < 1 / d`.
- **Lemma 4.3** assumes `δ < γ` and `(1 - δ * d) * |X| ≤ |X'|`, which the paper's proof uses, and
  not `|Y| ≤ m` or `k ≤ m`.
- **Proposition 5.3** is for `X ⊆ ℤ^d` and a linear map `p` on `ℝ^d`, with `W = ker p` and
  `Z = p '' X`.
- **Theorem 5.4** is proved in any linearly ordered abelian group, by a short averaging argument
  over the residues modulo `max B - min B`.
- **Appendix A**: binomial coefficients with real upper index are taken at the floor, and
  "`k` large, `σ ≤ k ^ α`, `γ > k ^ (-1 / 2)`" is replaced by the inequalities listed in
  `Binomial.lean`.
- **Appendix B**: the supporting hyperplane is found by rotating a separating hyperplane until
  it contains `rank Z'` points, not through the facets of a polytope.
- **Chang's theorem** gives a `2`-proper progression of size at most
  `exp (changIntExponent κ) * |X|` with `changIntExponent κ ≤ 10 ^ 59 * κ ^ 20`, in place of
  `exp (C * κ ^ 2 * (log κ) ^ 3) * |X|`. Its dimension is at most
  `changContainerExponent (2 * κ) ≤ 3 * 10 ^ 14 * κ ^ 5`, in place of `2 * κ`; this bound is not
  used here. It is proved in the repository
  [ChangFreimanRuzsa](https://github.com/gdahia/ChangFreimanRuzsa), which adapts the proof for
  `ZMod q` of
  [DenseSetsWithoutLargeSumsets](https://github.com/gdahia/DenseSetsWithoutLargeSumsets). The
  first step of that proof is applied to the reduction of `X` modulo a large prime `q` and gives
  a proper progression inside `2X - 2X`. The reduction is a Freiman isomorphism of order `8` on
  `X`, so this progression is carried back to `ℤ`, where the covering argument and the passage
  to a `2`-proper progression are done. A set too small for the first step is thickened by a
  progression beforehand. The names `changIntExponent`, `GAP` and `GAP.TwoProper` are in the
  namespace `ChangFreimanRuzsa`.
