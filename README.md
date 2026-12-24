# Counting sets with given doubling via dimension

Lean 4 proof of the main results of Marcelo Campos, Gabriel Dahia and João Pedro Marciano,
[*Counting sets with given doubling via dimension*](https://arxiv.org/abs/2609.05384): the number of
sets $A \subseteq \lbrace 1, \dots, n \rbrace$ with $\left\lvert A \right\rvert = k$ and
$\left\lvert A + A \right\rvert \le m$, up to a factor $2^{o(k)}$, and a form of Freiman's lemma in
which one of the two summands is replaced by a small subset. Here $A + B$ is the set of sums of an
element of $A$ and an element of $B$.

## Results

**Theorem 1.1**
(`CountingDoubling.exists_tendsto_zero_sum_le_card_filter_card_add_le_and_le`). Let $k \ge 2$,
$m \le n / 4$ and $m \le k^{1 + 1/2000}$, and let $\Lambda$ be the family of sets
$A \subseteq \lbrace 1, \dots, n \rbrace$ with $\left\lvert A \right\rvert = k$ and
$\left\lvert A + A \right\rvert \le m$. Then

$$2^{-\varepsilon(k) k} \sum_d n^{d + 1} \binom{\lambda(d)}{k - d + 1} \le
\left\lvert \Lambda \right\rvert \le
2^{\varepsilon(k) k} \sum_d n^{d + 1} \binom{\lambda(d)}{k - d + 1},$$

where $\varepsilon(k)$ depends only on $k$ and tends to zero, the sums are over the integers
$1 \le d \le k - 1$ with $(d + 1) k - \binom{d + 1}{2} \le m$, and

$$\lambda(d) = \left\lfloor \frac{m - (d - 1) k + \binom{d + 1}{2}}{2} \right\rfloor - d + 1.$$

**Theorem 1.2** (`CountingDoubling.exists_subset_mul_card_le_card_add_and_card_le`). Let $r \ge 1$
and let $X$ be a finite subset of $\mathbb{Z}^d$ whose affine span over $\mathbb{R}$ has dimension
at least $r$. If $\gamma > \log(2 r) / r$ and
$\left\lvert X \right\rvert \ge r / (2 \gamma)$, then there is $T \subseteq X$ with

$$\left\lvert X + T \right\rvert \ge (1 - \gamma) (r + 1) \left\lvert X \right\rvert
\quad \text{and} \quad \left\lvert T \right\rvert \le 2 r^3,$$

where $\log$ is the natural logarithm.

The paper proves Theorem 1.2 with the weak polynomial Freiman–Ruzsa theorem. The formalization
follows instead Zeyan Song, *Few translates via period lattices*
([hexagon:2612.07036](https://hexagonmath.org/2612.07036v1)). If $X$ has rank at least $r \ge 1$,
then some $T \subseteq X$ with $\left\lvert T \right\rvert \le 2 r$ satisfies

$$\left\lvert X + T \right\rvert \ge (r + 1) \left\lvert X \right\rvert - \binom{r + 2}{3}$$

(`CountingDoubling.exists_subset_card_add_ge_of_le_rank`). This implies Theorem 1.2 and is also what
the proof of Theorem 1.1 uses.

[Challenge.lean](CountingSetsWithGivenDoublingViaDimensionPalomar/Challenge.lean) contains these two
statements in terms of Mathlib, under the library names with a prime and with `sorry` placeholders.
[Solution.lean](CountingSetsWithGivenDoublingViaDimensionPalomar/Solution.lean) proves each
statement by the library theorem. The library and the solution contain no `sorry`, and the theorems
depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

## Files

| Files in `CountingSetsWithGivenDoublingViaDimension/` | Contents |
| --- | --- |
| `Rank/` | The dimension of the affine span, and subsets whose rank is robust |
| `FreimanLemma/` | Freiman's lemma and the separation arguments behind it |
| `AffineImages.lean` | The number of affine images of a set of full rank in an interval |
| `SumsetFamily/` | The family of Theorem 1.1, its extremal construction and the binomial estimates |
| `Translates/` | The theorem of Song: periods, Heller's bound, the basis of vertices and large sumsets |
| `Supersaturation.lean` | Sets that contain most sums of a set of robust rank |
| `Containers/` | Containers for sets of full rank with a small sumset |
| `FreimanTheorem.lean` | Freiman's theorem with a model of full rank |
| `Count/` | The reduction to sets of full rank, the error term and both bounds for the count |
| `Nat.lean` | Theorem 1.1 |
| `Int.lean` | Theorem 1.2 |

[docs/coverage.md](docs/coverage.md) lists the Lean name of each numbered result of the paper and
the differences from the paper. [formalization.yaml](formalization.yaml) records the sources, the
dependencies, the scope, and the use of AI coding agents.

## Verification

`Challenge.lean` imports only Mathlib. It contains the two theorems above with a prime and with
`sorry`, and no definitions. `comparator.json` names these two theorems,
`CountingSetsWithGivenDoublingViaDimensionPalomar.Challenge` and
`CountingSetsWithGivenDoublingViaDimensionPalomar.Solution` as the modules to compare, and
`propext`, `Classical.choice` and `Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
challenge, whose `sorry` warnings are expected.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
