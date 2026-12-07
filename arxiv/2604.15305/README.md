# Counterexamples to a dimension-free variant of Erdős's diameter conjecture for separated distances (`arXiv:2604.15305v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boon Suan Ho's paper proving that Erdős's conjectured $(1 + o(1)) n^2$ lower bound on the diameter of $n$-point Euclidean configurations whose pairwise distances are mutually at least $1$ apart fails when the ambient dimension grows with $n$.

## Formalization Notes

**Source**: Boon Suan Ho, *Counterexamples to a dimension-free variant of Erdős's diameter conjecture for separated distances*, `arXiv:2604.15305v2` (`erdos670_dcg_submission.tex`).

None.

## Source & Attribution

- **Title**: *Counterexamples to a dimension-free variant of Erdős's diameter conjecture for separated distances*
- **Author(s)**: Boon Suan Ho
- **Copyright**: Copyright © 2026 Boon Suan Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15305v2 (`arXiv:2604.15305v2`); arXiv math.CO (2026) (`erdos670_dcg_submission.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every numbered definition, lemma, proposition, corollary, Theorem 1 (`thm:main`), the refutation of the dimension-free conjecture in Equation (B) (`eq:uniform-d`), and Remark 10's closed-form optimal one-frequency threshold $\varepsilon_*$ are proved unconditionally in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- Remark 9's fixed-dimension open question (Equation (A), `eq:fixed-d`, Section 5) is stated cleanly as `Papers.arxiv_2604_15305.FixedDimErdosDiameterConjecture`.

## Module Architecture

- [`Papers/arxiv_2604_15305.lean`](Papers/arxiv_2604_15305/): Root module re-exporting all paper modules.
- [`SingerProfile.lean`](Papers/arxiv_2604_15305/SingerProfile.lean):
  - `IsSeparatedDistances` (Equation (1), `eq:sep-condition`) and `DimensionFreeErdosDiameterConjecture` (Equation (B), `eq:uniform-d`).
  - `singer_difference_set` (Proposition 2, `prop:singer`) and `singerSet` reusing canonical `Finset.singerDifferenceSet` from `PaperLib.Combinatorics.DifferenceSet.Singer`.
  - `cyclicSep`, `separations_unique`, `powersetCardTwoEquivIcc`, and `powersetCardTwoEquivIcc_eq_iff` (Lemma 3, `lem:separations`).
  - `cyclicProfileVec`, `profileDist`, `dist_cyclicProfileVec_sq`, `dist_cyclicProfileVec_eq`, and `pairwiseDistances_multiset_eq` (Proposition 4, `prop:distance-realization`).
- [`FourierProfile.lean`](Papers/arxiv_2604_15305/FourierProfile.lean):
  - `eps0`, `epsStar`, `pertCoeff`, `foldedWeight`, and `foldedWeight_pos` (Section 3 folded weights, Equation (3), `eq:Wr`).
  - `seriesF`, `hasSum_seriesF`, `profileH`, `profileHClosed`, `profileG`, `profileH_eq_closed`, and `profileH_grid_eq_sum` (Proposition 5, `prop:explicit-distances`).
  - `profileG_strictMonoOn` and `profileG_strictConcaveOn` (Lemma 6, `lem:monotone-concave`, proved for all $0 < \varepsilon \le \varepsilon_*$).
  - `profileG_grid_strictMono`, `profileG_grid_gap_strictAnti`, and `profileG_grid_smallest_gap` (Corollary 7, `cor:smallest-gap`).
- [`MainTheorem.lean`](Papers/arxiv_2604_15305/MainTheorem.lean):
  - `unscaledPointSet`, `scaleFactor`, `scaledPointSet`, `counterexampleSet`, `isSeparatedDistances_scaledPointSet`, and `diam_scaledPointSet` (Equation (7), `eq:diam-lambda`).
  - `primePowAtTop`, `diam_counterexampleSet_tendsto_m`, `diam_counterexampleSet_tendsto_n_sq`, and `diam_counterexampleSet_isLittleO` (Proposition 8, `prop:asymptotic-diameter`).
  - `cStar`, `cStar_bounds`, `main_theorem`, and `not_dimensionFreeErdosDiameterConjecture` (Theorem 1, `thm:main`).
  - `FixedDimErdosDiameterConjecture` (Remark 9) and `asymptoticConst_epsStar_eq`, `asymptoticConst_epsStar_bounds`, `remark_epsStar_counterexample` (Remark 10).
