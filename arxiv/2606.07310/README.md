# On growth rates of infinite and finite sumsets (`arXiv:2606.07310v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Felipe Hernández** and **Luke Hetzel**, *On growth rates of infinite and
finite sumsets* (`arXiv:2606.07310v1`, `main.tex`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Strict density relaxation in Theorem B (and Theorem 4.1)

- **Source location**: `main.tex` (`arXiv:2606.07310v1`),
  Section 1 (Theorem B, lines 300–303) and Section 4.1
  (restatement as Theorem 4.1 and proof, lines 552–586).
- **Note**: The 1-dimensional finitistic intersectivity lemma is stated with the
  same density parameter `δ ∈ (0, 1)` in both the hypothesis `|A_m| ≥ δ N` and the lower-bound
  exponent `N ^ (1 - σ log(δ⁻¹))`, for `0 < σ < 1 / log(δ⁻¹)`, `α > 0`, `M = ω(N^α)`, and
  `|B| ≥ σ log N`. In the proof (lines 582–584), the hypergeometric ratio
  `binom(δ M, ⌈σ log N⌉) / binom(M, ⌈σ log N⌉)` is replaced by `δ ^ (σ log N)`. This step loses
  both from the sub-asymptotic inequality `binom(δ M, u) / binom(M, u) < δ ^ u` (for `u ≥ 2`) and
  from the integer ceiling rounding `⌈σ log N⌉ > σ log N` whenever `σ log N ∉ ℤ` (which can shift
  the bound downward by a factor arbitrarily close to `δ`). Because of the ceiling gap, the
  unmodified conclusion does not hold for all sufficiently large `N`.
- **Lean counterexample**: `Papers.arxiv_2606_07310.finitisticIntersectivity_unmodified_counterexample`
  and `Papers.arxiv_2606_07310.not_finitisticIntersectivityLemma_unmodified` in
  `Papers/arxiv_2606_07310/FinitisticIntersectivity.lean`. Choosing `δ = 1 / 2`,
  `σ = 1 / (2 log 2) ∈ (0, 1 / log 2)`, `α = 1 / 2`, and `M(N) = N = ω(N ^ (1 / 2))`, along
  `N = 2 ^ (2m + 1)` we have `σ log N = m + 1 / 2`, so `|B| ≥ σ log N` forces `|B| ≥ m + 1`. An
  elementary exponential-moment counting argument (`(7 / 5) ^ X`) over families of `N / 2`-element
  subsets of `[N]` produces, for all sufficiently large `m`, a family `A_1, ..., A_N ⊆ [N]` with
  `|A_m| = N / 2 = δ N` such that every `(m + 1)`-fold intersection has cardinality strictly less
  than `√N = N ^ (1 - σ log(δ⁻¹))`.
- **Formalized statement**: Replacing `δ` in the conclusion exponent with any `δ' ∈ (0, δ)` (as the
  paper itself does in its `k`-dimensional generalization, Theorem 4.2) yields the
  sharp amended statement `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_repaired` in
  `Papers/arxiv_2606_07310/FinitisticIntersectivity.lean`, derived directly from the `k = 1`
  specialization of `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_gen`.

### 2. Continuous convex threshold in the binomial extension `Ψ`

- **Source location**: `main.tex` (`arXiv:2606.07310v1`),
  Section 4.1 (lines 570–576) and Section 4.2 (lines 658–665).
- **Note**: The manuscript defines the piecewise extension `Ψ(x)` as `0` for `x < y` and
  `binom(x, y)` for `x ≥ y`. For integers `y ≥ 2`, this formula has a jump discontinuity at `x = y`
  (where `(∏_{j < y} (x - j)) / y!` is positive on `(y - 1, y)`) and is not globally convex on `ℝ`.
- **Formalized statement**: In `Papers/arxiv_2606_07310/BinomialJensen.lean`, `fallingBinomPsi u x`
  sets `1` for `u = 0`, `0` for `u ≠ 0` and `x < u - 1`, and `(∏_{j < u} (x - j)) / u!` for
  `u - 1 ≤ x`, which agrees with `Nat.choose n u` for every `n : ℕ` and is continuous and
  globally convex on `ℝ` (`continuous_fallingBinomPsi`, `convexOn_fallingBinomPsi`).

### 3. Implicit domain and asymptotic guards

- **Stirling binomial asymptotic (`main.tex`, Section 4.2, lines 592–597)**:
  `Papers.arxiv_2606_07310.choose_isEquivalent_stirling` in
  `Papers/arxiv_2606_07310/BinomialJensen.lean` includes the implicit `u → ∞` hypothesis
  required for Stirling's factorial approximation `u! ~ √(2 π u) (u / e)^u`, whereas Eq. (7)
  (`choose_ratio_isEquivalent`) holds for arbitrary `u : ℕ → ℕ` with `n₁, n₂ = ω(u²)`.
- **Lower asymptotics for `ϕ_k(δ, N)` (Theorem 4.3, `main.tex`, lines 696–704)**:
  `Papers.arxiv_2606_07310.theoremB_general_form` in
  `Papers/arxiv_2606_07310/FiniteSumsets.lean` explicitly states the domain guards `2 ≤ k`
  (needed for `(k - 1)⁻¹` and the `(k - 1)`-dimensional intersectivity reduction) and `0 < δ < 1`
  (needed for `log(1 / δ) > 0` and a nonempty feasible family `{A ⊆ [N] | |A| ≥ δ N}`). Its
  `liminf` inequality is proved unconditionally in `EReal` (with `ℝ` counterparts
  `theoremB_general_form_real` and `finiteSumsetsGrowthRate_real` under upper coboundedness, as
  the finiteness of the corresponding `limsup` in Conjecture 1.3 Eq. (2) remains open).

## Source & Attribution

- **Title**: *On growth rates of infinite and finite sumsets*
- **Author(s)**: Felipe Hernández, Luke Hetzel
- **Copyright**: Copyright © 2026 Felipe Hernández, Luke Hetzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07310 (`arXiv:2606.07310v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and open
questions/conjectures from `main.tex`:

- **Section 1 & Section 2 (Preliminaries, Questions, Conjectures)**: asymptotic little-omega and
  equivalence (`Papers.arxiv_2606_07310.IsLittleOmega`, `Asymptotics.IsEquivalent`), natural and
  upper Banach densities (`ProbabilityTheory.lowerAsymptoticDensity`, `Dynamics.upperNaturalDensity`,
  `Papers.arxiv_2606_07310.upperBanachDensity`), finite Schnirelmann density on `[0, N)`
  (`Papers.arxiv_2606_07310.finiteSchnirelmannDensity`), binary words and shifts, extremal `k`-fold
  sumset growth functions `ϕ_k(δ, N)` (`Papers.arxiv_2606_07310.phiK`) and `ϕ_δ(N)`
  (`Papers.arxiv_2606_07310.phi`), and the open problems
  (`Papers.arxiv_2606_07310.InfiniteDensityQuestion`,
  `Papers.arxiv_2606_07310.FiniteGrowthRateConj`,
  `Papers.arxiv_2606_07310.StrongInfiniteDensityQuestion`,
  `Papers.arxiv_2606_07310.StrongInfiniteColoringQuestion`).
- **Section 3 (Growth Rates for Infinite Sumsets)**:
  - **2-coloring non-existence (Theorem A Part 1, Theorem 3.1)**:
    `Papers.arxiv_2606_07310.no_growth_rate_coloring_nat0` and
    `Papers.arxiv_2606_07310.no_growth_rate_coloring`.
  - **Hypergraph-Ramsey gap extraction (Lemma 3.7, Corollary 3.8)**:
    `Papers.arxiv_2606_07310.exists_geom_block_sum_partition` and
    `Papers.arxiv_2606_07310.exists_geom_gaps_subset`.
  - **Modular shift avoidance (Lemma 3.9, Proposition 3.3)**:
    `Papers.arxiv_2606_07310.forbiddingIncreasingGaps` and
    `Papers.arxiv_2606_07310.forbiddingFinitePatterns`.
  - **Density-1 non-existence and refutation of Question 1.1 (Theorem A Part 2, Theorem 3.4)**:
    `Papers.arxiv_2606_07310.no_growth_rate_density_nat0`,
    `Papers.arxiv_2606_07310.no_growth_rate_density`,
    `Papers.arxiv_2606_07310.no_growth_rate_infinite_sumsets`, and
    `Papers.arxiv_2606_07310.not_infiniteDensityQuestion`.
- **Section 4 (Asymptotics for Finite Sumsets)**:
  - **Stirling/binomial estimates and convexity (Eq. (7), Jensen step)**:
    `Papers.arxiv_2606_07310.choose_isEquivalent_stirling`,
    `Papers.arxiv_2606_07310.choose_ratio_isEquivalent`,
    `Papers.arxiv_2606_07310.fallingBinomPsi`, and
    `Papers.arxiv_2606_07310.fallingBinomPsi_avg_le_avg_choose`.
  - **General finitistic intersectivity lemma (Theorem 4.2)**:
    `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_gen`.
  - **1-dimensional finitistic intersectivity lemma (Theorem B / Theorem 4.1)**:
    `Papers.arxiv_2606_07310.not_finitisticIntersectivityLemma_unmodified` disproves the unmodified
    `δ' = δ` formulation, and `Papers.arxiv_2606_07310.finitisticIntersectivityLemma_repaired` proves
    the sharp repaired form using any `δ' < δ` (see `## Formalization Notes`).
  - **Lower asymptotics for `k`-fold sumsets (Theorem 4.3, Corollary C, Conjecture 1.3 Eq. (1))**:
    `Papers.arxiv_2606_07310.theoremB_general_form`,
    `Papers.arxiv_2606_07310.finiteSumsetsGrowthRate`, and
    `Papers.arxiv_2606_07310.finiteGrowthRateConjLower_of_mem_Ioo`.

**Scope notes:**
- Open problems (`Papers.arxiv_2606_07310.FiniteGrowthRateConjUpper`,
  `Papers.arxiv_2606_07310.StrongInfiniteDensityQuestion`,
  `Papers.arxiv_2606_07310.StrongInfiniteColoringQuestion`) are formalized as `Prop` definitions.
- The unproved literature remark in Remark 1.4 (Eq. (3), citing Theorem 2 of
  Konyagin–Shkredov 2018) is not formalized.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §§1–2 (Notation & questions) | `Papers/arxiv_2606_07310/Defs.lean` | `IsLittleOmega`, `upperBanachDensity`, `finiteSchnirelmannDensity`, `exists_shift_le_finiteSchnirelmannDensity`, `lowerAsymptoticDensity_concatBlocks_eq_one`, `phiK`, `phi` |
| §3.1 (2-coloring) | `Papers/arxiv_2606_07310/InfiniteColoring.lean` | `no_growth_rate_coloring_nat0`, `no_growth_rate_coloring` |
| §3.3 (Gap Ramsey) | `Papers/arxiv_2606_07310/GapRamsey.lean` | `exists_geom_block_sum_partition`, `exists_geom_gaps_subset`, `exists_geom_gaps_subset_with_edge_gap` |
| §3.3 (Pattern avoidance) | `Papers/arxiv_2606_07310/ForbiddingPatterns.lean` | `forbiddingIncreasingGaps`, `forbiddingFinitePatterns` |
| §3.2 (Density 1) | `Papers/arxiv_2606_07310/InfiniteDensity.lean` | `no_growth_rate_density_nat0`, `no_growth_rate_density`, `no_growth_rate_infinite_sumsets`, `not_infiniteDensityQuestion` |
| §4.1–4.2 (Analytic prep) | `Papers/arxiv_2606_07310/BinomialJensen.lean` | `fallingBinomPsi`, `fallingBinomPsi_avg_le_avg_choose`, `choose_isEquivalent_stirling`, `choose_ratio_isEquivalent` |
| §4.2 (Intersectivity) | `Papers/arxiv_2606_07310/FinitisticIntersectivity.lean` | `finitisticIntersectivityLemma_gen`, `not_finitisticIntersectivityLemma_unmodified`, `finitisticIntersectivityLemma_repaired` |
| §4.3 (Sumset growth) | `Papers/arxiv_2606_07310/FiniteSumsets.lean` | `eventually_le_phiK_div_rpow_log`, `theoremB_general_form`, `finiteSumsetsGrowthRate`, `finiteGrowthRateConjLower_of_mem_Ioo` |
