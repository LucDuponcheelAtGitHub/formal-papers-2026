# Formalized $q$-series: The Rogers--Ramanujan Identities and Beyond (`arXiv:2607.01544v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2607.01544v3`). In both items below, the authors' accompanying Lean code listings in the same paper already contain the corrected definition or hypothesis; the discrepancies appear only in the informal LaTeX display statements.

### 1. Base case in the recursive definition of $q$-binomial coefficients (Section 3.2, `main.tex:639-647`)

- **Compiled source statement**: In the informal display equation defining the $q$-binomial coefficients (`main.tex:643`), the second branch prints $\binom{0}{k+1}_q := 1$, whereas the accompanying Lean listing immediately below (`main.tex:668`) defines `| 0, _ + 1 => 0`.
- **Note**: Under the printed base case $\binom{0}{k+1}_q := 1$, the recurrence yields $\binom{1}{1}_q = \binom{0}{0}_q + q \binom{0}{1}_q = 1 + q$, for which the $q$-binomial theorem (Lemma 3.4.1, `main.tex:812`) fails at $n = 1, a = 1, q = 1$ over $\mathbb{Z}$ (where $(1; 1)_1 = 0$, whereas $\sum_{k=0}^{1} \binom{1}{k}_1 (-1)^k 1^{\binom{k}{2}} = 1 - 2 = -1$).
- **Counterexample in Lean**: `Papers.arxiv_2607_01544.qBinomPrintedTypo_fails_qBinomial_theorem` in `Papers/arxiv_2607_01544/FiniteQIdentities.lean`.
- **Amended formalization**: Uses the canonical `QAnalogue.qBinom` with base case $\binom{0}{k+1}_q = 0$ (matching `main.tex:668`), under which `Papers.arxiv_2607_01544.qPochhammer_eq_sum_qBinom` holds over every commutative ring.

### 2. Missing positivity hypothesis in the informal Splitting lemma (Section 3.5, Lemma 3.5.2, `main.tex:946-950`)

- **Compiled source statement**: Lemma 3.5.2 (`main.tex:948-949`) states that for any natural number $n \in \mathbb{N}$ (where Section 2.1.1, `main.tex:473`, explicitly sets $0 \in \mathbb{N}$ and denotes $\mathbb{N} \setminus \{0\}$ by $\mathbb{N}^+$), $(a; q)_\infty = (a; q^n)_\infty (aq; q^n)_\infty \cdots (aq^{n-1}; q^n)_\infty$. The accompanying Lean listing (`main.tex:960`) includes the guard `(hm : m ≠ 0)`.
- **Note**: At $n = 0$, the empty product on the right-hand side equals $1$, whereas $(a; q)_\infty$ need not equal $1$. Over $\mathbb{Z}$ with the discrete topology (a complete Hausdorff strongly non-archimedean ring) and $q = 0$ (topologically nilpotent), taking $a = 1$ gives $(1; 0)_\infty = 0 \ne 1$.
- **Counterexample in Lean**: `Papers.arxiv_2607_01544.qPochhammerInf_split_counterexample_zero` in `Papers/arxiv_2607_01544/InfiniteQPochhammer.lean`.
- **Amended formalization**: `Papers.arxiv_2607_01544.qPochhammerInf_eq_prod_range` requires `hm : m ≠ 0` (matching `main.tex:960`).

### Minor Typographical Notes in Proof Prose

For completeness, a few harmless typographical slips inside informal proof steps (not affecting any theorem statements) were resolved straightforwardly during formalization:
- `main.tex:1464`: "$n \leftarrow n + r$" should read "$n \leftarrow n - r$" when applying Lemma 3.6.5.
- `main.tex:1477`: the denominator "$(aq)_n$" in the auxiliary Bailey equation (Section 3.6) should read "$(aq)_\infty$" (as written on `main.tex:1471`).
- `main.tex:1887, 1889`: the right-hand sides omit the base $q$ in $q^{\frac{3n^2 \mp n}{2}}$.
- `main.tex:1919`: the bound variable $k$ is written as $n$ inside the summand $1 + t + \cdots + t^{2n}$ and $\binom{n+1}{2}$.
- `main.tex:2096`: the right-hand side omits the base $p$ in $p^{\frac{4}{27} m^3 - \binom{m}{2}}$.

## Source & Attribution

- **Title**: *Formalized $q$-series: The Rogers-Ramanujan Identities and Beyond*
- **Author(s)**: Kenny Lau, Seewoo Lee, Ken Ono
- **Copyright**: Copyright © 2026 Kenny Lau, Seewoo Lee, Ken Ono (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01544v3 (`arXiv:2607.01544v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, lemma, theorem, example, and counterexample in the compiled source `main.tex` (`arXiv:2607.01544v3`, Sections 1--6 and 8), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations live in `namespace Papers.arxiv_2607_01544` and are stated directly on canonical upstream carriers:
- Finite $q$-analogues: `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, and `QAnalogue.qPochhammer` (`PaperLib.RingTheory.HabiroRing.QAnalogue`).
- Totalized inverses: Mathlib's `Ring.inverse` (agreeing with the paper's `bInv` on all units and with field inversion `x⁻¹` everywhere on fields).
- Infinite products and summation filters: Mathlib's `SummationFilter`, `SummationFilter.unconditional`, `SummationFilter.conditional`, `HasProd`, `Multipliable`, and `tprod`.
- Non-archimedean and Huber ring primitives: Mathlib's `NonarchimedeanRing`, `IsTopologicallyNilpotent`, `IsLinearTopology`, `HahnSeries`, `PowerSeries`, `MvPowerSeries`, `LaurentSeries`, `Padic` ($\mathbb{Q}_p$), `pentagonal`, and TauCeti's `TauCeti.Huber.IsBounded`, `TauCeti.Huber.IsPowerBounded`, `TauCeti.Huber.powerBoundedSubring`, and `TauCeti.Huber.IsHuberRing`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2607_01544.*`) |
|:--- |:--- |:--- |
| §1.1 Theorem 1.1.1 (Analytic Jacobi Triple Product over $\mathbb{C}$) | `JacobiTripleProduct.lean` | `jacobi_triple_product_complex`, `hasSum_jacobi_triple_product_complex`, `hasProd_jacobi_triple_product_complex` |
| §1.1 Theorem 1.1.2 (Rogers--Ramanujan formal power series) | `RogersRamanujan.lean` | `rogersRamanujanG`, `rogersRamanujanH`, `rogers_ramanujan_identities_powerSeries`, `rogers_ramanujan_identities_powerSeries_mul` |
| §2.1.5 Multivariate Laurent series | `MvLaurentSeries.lean` | `TotalDeg`, `MvLaurentSeries`, `instStrongNonarchimedeanRingMvLaurentSeries`, `instCompleteSpaceMvLaurentSeries`, `mvLaurentVarUnit`, `mvPowerSeriesToMvLaurent` |
| §3.1 Summation filters and controlled limits (Theorem 3.1.5) | `StrongNonarchimedean.lean` | `hasProd_unconditional_iff`, `hasProd_conditional_nat_iff` |
| §3.2 Basic $q$-objects and functoriality (Theorem 3.2.7) | `FiniteQIdentities.lean`, `InfiniteQPochhammer.lean` | `map_qInt`, `map_qFactorial`, `map_qBinom`, `map_qPochhammer`, `qPochhammerInf` |
| §3.3 Strongly non-archimedean rings, examples, Theorem 3.3.5, Lemma 3.3.6, Lemma 3.3.7 | `StrongNonarchimedean.lean`, `InfiniteQPochhammer.lean` | `StrongNonarchimedeanRing`, `strongNonarchimedeanRing_iff_exists_open_subrng`, `instStrongNonarchimedeanRingOfUltrametric`, `instStrongNonarchimedeanRingLaurentSeries`, `instStrongNonarchimedeanRingOfIsLinearTopology`, `instStrongNonarchimedeanRingOfIsHuberRing`, `instStrongNonarchimedeanRingPi`, `prod_tendsto_zero`, `multipliable_one_add_of_tendsto_zero`, `multipliable_one_sub_mul_pow`, `map_qPochhammerInf` |
| §3.4 Finite $q$-identities (Lemmas 3.4.1--3.4.4) | `FiniteQIdentities.lean` | `qPochhammer_eq_sum_qBinom`, `qPochhammer_mul_eq_sum_qBinom`, `qBinom_mul`, `sum_qBinom_mul_qPochhammer_eq_qPochhammer_mul` |
| §3.5 Shifting, splitting, infinite $q$-binomial, $q$-binomial series, inverse expansion (Lemmas 3.5.1, 3.5.2, 3.5.4, Theorem 3.5.5, Lemma 3.5.6) | `InfiniteQPochhammer.lean` | `qPochhammerInf_shift_eq_ringInverse_qPochhammer_mul`, `qPochhammerInf_eq_prod_range`, `qPochhammerInf_eq_tsum`, `qPochhammerInf_div_qPochhammerInf_eq_tsum`, `ringInverse_qPochhammerInf_eq_tsum` |
| §3.5 Basic hypergeometric series, Heine, $q$-Gauss, $q$-Pfaff--Saalschütz (Theorems 3.5.7--3.5.10) | `FiniteQIdentities.lean`, `QHypergeometric.lean` | `qPfaffSaalschutz_denom_cleared`, `qHypergeometric`, `qHypergeometric_one_zero`, `qHypergeometric_Heine'`, `qHypergeometric_Heine`, `qHypergeometric_Gauss'`, `qHypergeometric_Gauss`, `qHypergeometric_PfaffSaalschutz` |
| §3.6 Bailey pairs, Bailey's lemma, and limiting versions (Lemmas 3.6.1--3.6.6) | `FiniteQIdentities.lean`, `InfiniteQPochhammer.lean` | `IsBaileyPair`, `qBaileyLemma`, `bailey_lemma_basic`, `qBaileyLemma_limit`, `qBaileyLemma_limit'`, `qBinom_qPochhammer_sum`, `qBinom_qPochhammer_tsum` |
| §3.7 Topological boundedness and Theorem 3.7.2 | `StrongNonarchimedean.lean` | `isBounded_iff_mul_right`, `IsJointlyTopologicallyNilpotent`, `mvPowerSeriesEvalHom`, `continuous_mvPowerSeriesEvalHom`, `powerSeriesEvalInt` |
| §4 Jacobi Triple Product (Lemmas 4.1.2--4.1.3, Theorem 4.1.4) | `JacobiTripleProduct.lean` | `jacobi_triple_product_units_of_isTopologicallyNilpotent`, `jacobi_triple_product_units_alt`, `tsum_ringInverse_qPochhammer_mul_ringInverse_qPochhammer_mul_pow`, `abPow`, `jacobi_triple_product`, `jacobi_triple_product'` |
| §5 Rogers--Ramanujan Bailey pairs and identities (Theorems 5.1.1--5.1.2, §5.2--§5.3) | `FiniteQIdentities.lean`, `RogersRamanujan.lean` | `isBaileyPair_rrAlpha₁_rrBeta`, `isBaileyPair_rrAlpha₂_rrBeta`, `isBaileyPair_rrAlphaT₁_rrBetaT`, `isBaileyPair_rrAlphaT₂_rrBetaT`, `first_rogers_ramanujan_hasSum_strong`, `second_rogers_ramanujan_hasSum_strong`, `first_rogers_ramanujan`, `second_rogers_ramanujan` |
| §6 Euler's Pentagonal Number Theorem (Theorem 6.1.1) and Jacobi's identity (Theorem 6.1.2) | `BonusIdentities.lean` | `tsum_qPochhammerInf_self`, `tsum_qPochhammerInf_self_neg`, `tsum_qPochhammerInf_self_pow_three`, `tsum_qPochhammerInf_self_pow_three_div_two` |
| §8 Counterexamples (§8.1, Lemma 8.2.1, Theorems 8.2.2--8.2.3) | `Counterexamples.lean` | `not_isOpen_powerBoundedSubring_nat_padic_two`, `not_isOpen_nilpotentStableSet_nat_padic_two`, `not_isHuberRing_nat_padic_two`, `FrechetSpace`, `instNonarchimedeanRingFrechetSpace`, `instCompleteSpaceFrechetSpace`, `isTopologicallyNilpotent_p`, `not_tendsto_a_pow_mul_p_pow_choose_two_zero`, `not_strongNonarchimedean`, `not_tendsto_qPochhammer`, `not_multipliable_qPochhammer` |
