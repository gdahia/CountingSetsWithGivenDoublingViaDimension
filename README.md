# Counting sets with given doubling via dimension

Lean 4 formalization of Marcelo Campos, Gabriel Dahia and João Pedro Marciano,
[*Counting sets with given doubling via dimension*](https://arxiv.org/abs/2609.05384), laid out
for the [Palomar registry](https://palomar-registry.org/).

The main theorem (`CountingDoubling.exists_card_sumsetFamily_bounds`): let $\alpha = 1/2000$. There
is $\varepsilon(k) \to 0$ such that for $k \ge 2$, $m \le n / 4$ and $m \le k^{1 + \alpha}$, the
number of $k$-subsets $A$ of $\lbrace 1, \dots, n \rbrace$ with
$\left\lvert A + A\right\rvert \le m$ is within a factor $2^{\varepsilon(k) k}$ of

$$\sum_d n^{d + 1} \binom{\lambda_{k,m}(d)}{k - d + 1},$$

the sum being over $1 \le d \le k - 1$ with $(d + 1) k - \binom{d + 1}{2} \le m$.

## Status

Every result proved in the paper is formalized, with no `sorry` and no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. The theorems have no hypotheses beyond those of the paper:
the results the paper cites are proved here or in the repositories below.
[docs/coverage.md](docs/coverage.md) lists the results with their Lean names and the differences
from the paper.

- Freiman's lemma and the three translates theorem of Bollobás–Leader–Tiba are proved in this
  repository, and weak PFR over $\mathbb{Z}$ in [PFR](https://github.com/teorth/pfr).
- The container theorem for sumsets of Campos (Theorem 4.2 of the paper) is
  `SumsetContainers.exists_containers`, from the repository ContainersForSumsets.
- Theorem 1.1 of Fox–Luo–Pham–Zhou (Theorem 5.7 of the paper) is
  `LargeSumsetsFromSubsets.exists_subset_card_add_ge`, from the repository
  LargeSumsetsFromSubsets.
- The theorem of Jing and Mudgal (Theorem 5.1 of the paper) is not used. The paper needs it for
  sets of small rank in the proof of Theorem 2.4. Here that case is
  `CountingDoubling.exists_subset_card_add_ge_of_le_rank`, proved from Theorem 2 of Bollobás,
  Leader and Tiba, *Large sumsets from medium-sized subsets*, in LargeSumsetsFromSubsets, and from
  the asymmetric form of Freiman's lemma of I. Z. Ruzsa, *Sum of sets in several dimensions*,
  Combinatorica 14 (1994), 485–490, in the repository SumOfSetsInSeveralDimensions.
- Chang's theorem is `ChangFreimanRuzsa.exists_twoProperGAP_of_small_sumset`: a finite set $X$ of
  integers with $\left\lvert X + X\right\rvert \le \kappa \left\lvert X\right\rvert$ lies in a
  $2$-proper progression with at most $e^{f(\kappa)} \left\lvert X\right\rvert$ points, where $f$ is
  `changIntExponent`. The repository ChangFreimanRuzsa proves it with Chang's lemma on large spectra
  from [APAP](https://github.com/YaelDillies/apap) and Minkowski's second theorem from [Tau
  Ceti](https://github.com/TauCetiProject/TauCeti). `APAP` and `PFR` both declare
  `Submodule.finrank`; ChangFreimanRuzsa does not import the modules of `APAP` that depend on it, so
  it can be imported next to `PFR`.

[ChangFreimanRuzsa](https://github.com/gdahia/ChangFreimanRuzsa),
[ContainersForSumsets](https://github.com/gdahia/ContainersForSumsets),
[LargeSumsetsFromSubsets](https://github.com/gdahia/LargeSumsetsFromSubsets) and
[SumOfSetsInSeveralDimensions](https://github.com/gdahia/SumOfSetsInSeveralDimensions) are Lake
dependencies. The last three are pinned to a commit in `lakefile.toml`. ChangFreimanRuzsa is
required by the path `../ChangFreimanRuzsa`, because its revision with the bound linear in
$\left\lvert X\right\rvert$ is not pushed yet. These four repositories are private for now.

## Constants

| Name | Value | Role |
| --- | --- | --- |
| `alpha` | `1 / 2000` | $m \le k^{1 + \alpha}$ in Theorem 1.1 |
| `mainError k` | `max (upperError k) (lowerError k)` | $\varepsilon(k)$ in Theorem 1.1 |
| `fewTranslatesThreshold` | `4000` | $\gamma > 4000 \log(2r) / r$ in Theorem 1.2 |
| `fewTranslatesConst`, `fewTranslatesExp` | `12 * 28 ^ 204`, `206` | $\left\lvert T\right\rvert \le 12 \cdot 28^{204} r^{206}$ in Theorem 1.2 |
| `smallRankTranslates r γ` | `⌊bltSampleConst (2 * max (2 * (r + 1)) 1) (min (γ / 16) 1 / 2)⌋₊ + 1 + r` | $\left\lvert T\right\rvert$ for sets of rank at least $r$, in place of the theorem of Jing and Mudgal |
| `translateFactor γ` | the largest `smallRankTranslates r γ` for $r \le 128 \cdot 4000^2 / \gamma^2$, or `1` | number of translates for small rank in Theorem 2.4 |
| `supsatConst γ` | `γ / (8 * translateFactor γ * fewTranslatesConst)` | $c(\gamma)$ in Theorem 2.4 |
| `containersConst γ`, `containersExp` | `2 ^ 17 / (supsatConst γ * γ)`, `208` | $M(\gamma)$ and $C$ in Theorem 3.1 |
| `ChangFreimanRuzsa.changIntExponent κ` | at most `10 ^ 59 * κ ^ 20` | $f(\kappa)$ in the bound $\left\lvert P\right\rvert \le e^{f(\kappa)} \left\lvert X\right\rvert$ of Chang's theorem |
| `boxSize k m` | `⌊exp (changIntExponent (max 2 (m / k))) * k⌋₊` | side $s$ of the box in Definition 2.1 |

`LargeSumsetsFromSubsets.bltSampleConst` is the constant of Theorem 2 of Bollobás, Leader and
Tiba. It is defined through the arithmetic removal lemma, whose constant is a multiple of
Mathlib's `triangleRemovalBound`. So `supsatConst γ` and `containersConst γ` are explicit, but
they are of tower type in $1 / \gamma$.

## Layout

- `Challenge.lean` states Theorems 1.1, 1.2, 2.4 and 7.1 in terms of Mathlib; `Solution.lean`
  proves them from the library. `comparator.json` lists what `lake comparator` compares.
- `CountingSetsWithGivenDoublingViaDimension/` is the library:

| Module | Contents |
| --- | --- |
| `Defs`, `Rank` | $\Lambda_{n,k,m}$, $\lambda_{k,m}(d)$, rank |
| `Freiman/` | Appendix B, Freiman's lemma, plain and weighted, and Ruzsa's asymmetric form for subsets of $\mathbb{Z}^d$ |
| `Translates/` | three translates, fibres (Propositions 5.3 and 5.5), weak PFR, Theorem 1.2, disjoint translates outside a sumset of small rank, few translates for sets of bounded rank |
| `Supersaturation` | Theorem 2.4 |
| `Containers/` | Lemmas 4.1 and 4.3, Theorem 3.1 |
| `FreimanTheorem` | Theorem 3.2, from Chang's theorem |
| `AffineMaps`, `DimDoubling`, `Binomial` | Lemmas 3.3 and 3.4, Appendix A |
| `LowerBound` | Theorem 7.1 |
| `Main/` | the reduction to $\mathbb{Z}^d$, the parameters, both bounds, Theorem 1.1 |

- `paper/` holds the arXiv source; `formalization.yaml` the registry metadata.

All files use the module system: `public import` for what statements mention, `import` for what
only proofs use. Proofs use the default heartbeat limit.

## Verification

`Challenge.lean` states Theorems 1.1, 1.2, 2.4 and 7.1 of the paper as
`CountingDoubling.exists_card_sumsetFamily_bounds`, `CountingDoubling.exists_card_add_ge_of_rank`,
`CountingDoubling.exists_le_card_of_robust_rank` and `CountingDoubling.sum_le_card_sumsetFamily`,
together with the definitions they use: `sumsetFamily`, `progLength`, `dims`, `mainSum`,
`affineRank`, `toReal` and `rank`, and the constants `alpha`, `fewTranslatesThreshold`,
`fewTranslatesConst` and `fewTranslatesExp`. The error $\varepsilon(k)$ of Theorem 1.1 and the
constant $c_0$ of Theorem 2.4 are existential. It imports Mathlib alone and leaves the four
proofs as `sorry`. `Solution.lean` proves the same declarations from the library, whose
`Defs.lean`, `Rank.lean`, `Main/Parameters.lean` and `Translates/FewTranslates.lean` give the
same definitions.

`comparator.json` sets up the comparison of the two modules: it names the four theorems and
permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. A comparator checks that
each declaration in `Solution` has the same statement as in `Challenge` and that its proof uses
no other axioms.

## Build and checks

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Lean and Mathlib are pinned to `v4.35.0-rc4`. The build needs checkouts of ChangFreimanRuzsa,
ContainersForSumsets, LargeSumsetsFromSubsets and SumOfSetsInSeveralDimensions next to this
repository. `verify-comparator.sh` needs Linux with `bwrap`.
Submissions go through <https://submit.palomar-registry.org/>.
