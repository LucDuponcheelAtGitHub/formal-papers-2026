# Failure of Dimension Drop for Harmonic Measure on Ahlfors Regular Flat Boundaries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries*
- **Author(s)**: Yingying Cai, Cole Jeznach, Xavier Tolsa
- **Copyright**: Copyright © 2026 Yingying Cai, Cole Jeznach, Xavier Tolsa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15805 (`arXiv:2610.15805v1`, submitted 2026-10-11, `nodrop12d.tex`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Cai, Jeznach, and Tolsa's construction showing that for every
$0 < s < 1/2$, there exists a nonempty compact $s$-Ahlfors regular subset
$K \subset \mathbb{R} \subset \mathbb{C}$ whose exterior harmonic measure $\omega^\infty$ of
$\mathbb{C} \setminus K$ with pole at infinity is comparable on all Borel subsets of $K$ to
$\mathcal{H}^s|_K$, and hence satisfies $\dim_{\mathcal{H}} \omega^\infty = s$.

All results in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). All declarations in `Papers/arxiv_2610_15805/` live in
`namespace Papers.arxiv_2610_15805` and are stated on canonical `Mathlib` and `PaperLib`
carriers (`IsAhlforsDavidRegularSet`, `IsAhlforsRegularUpTo`, `planarLogPotential`,
`IsDirichletRegularCompact`, `exteriorHarmonicMeasureInf`, `HasMeasureHausdorffDim`, and
`measureHausdorffDim`).

## Section-to-Module Mapping

| Paper Section | Compiled Statements | Lean Module |
|---|---|---|
| Section 1 | Theorem 1.1 (`thm:main`) | `Papers/arxiv_2610_15805/MainConstruction.lean` (`theorem_main`) |
| Section 2 | Lemmas `lem:cheb0`, `lem:cheb`, `lem:weighted` | `Papers/arxiv_2610_15805/ChebyshevNodes.lean` |
| Section 2 | Lemma `lem:ahlf_reg` (NCA partitions, Ahlfors regularity, potential limit) | `Papers/arxiv_2610_15805/TreeAhlfors.lean` (`lemma_ahlfors_regular`) |
| Section 3 | Lemmas `lem:basic-error`, `lem:basic-ind`; Theorem `thm:one-third` | `Papers/arxiv_2610_15805/BasicConstruction.lean` (`lemma_basic_error`, `lemma_basic_ind`, `theorem_one_third`) |
| Sections 4 & 5.1 | Quadratic/cubic models, operator $L$, Lemma `lem:L_prop` | `Papers/arxiv_2610_15805/CorrectionOperator.lean` (`chebCorrOp`, `chebCorrInv`, `polyC1IccNorm_chebCorrInv_le`) |
| Section 5.2 | Relative scale & geometric sum estimates, Lemma `lem:prev_estimates` | `Papers/arxiv_2610_15805/CorrectedGeometry.lean` (`lemma_prev_estimates`) |
| Section 5.3 | Expansions of $\Delta_1$ and $\Delta_2$ | `Papers/arxiv_2610_15805/Delta12Profiles.lean` (`lemma_delta1_profile`, `lemma_delta2_profile`) |
| Section 5.3 | Expansion of $\Delta_3$ and combined errors | `Papers/arxiv_2610_15805/Delta3Profiles.lean` (`lemma_delta3_profile`, `lemma_higher_basic_error`) |
| Section 6 | Field decomposition, local/evaluation/cluster bounds, discrete potential estimates | `Papers/arxiv_2610_15805/DiscretePotentials.lean` (`lemma_field_decomposition`, `lemma_field_local`, `lemma_field_evaluation`, `lemma_field_cluster`, `lemma_higher_potential`) |
| Section 7 | Polynomial renormalization, finite-order induction, Theorem `thm:main-general-new` | `Papers/arxiv_2610_15805/MainConstruction.lean` (`lemma_polynomial_renormalization`, `lemma_finite_order_induction`, `theorem_main_general`) |

## Formalization Notes

All 22 theorems and lemmas from `nodrop12d.tex` are faithfully formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive divergences, omitted hypotheses, or `sorry` placeholders (`fidelity.divergences` in `formalization.yaml` is `None`). Minor representational conventions in Lean:

- **Indexing of Chebyshev nodes**: `chebNode N j` is 0-indexed over `j : Fin N` with angle `(2 * j + 1) * π / (2 * N)`, corresponding to the 1-indexed nodes `(2 * j - 1) * π / (2 * N)` (`1 ≤ j ≤ N`) in the preprint; `sum_chebNode_eq_zero` holds for all `1 ≤ N` (slightly generalizing `2 ≤ N` in Lemma `lem:cheb0`).
- **Planar potential and harmonic measure carriers**: $K \subset \mathbb{R} \subset \mathbb{C}$, $s$-Ahlfors regularity, logarithmic potentials, Dirichlet regularity, exterior harmonic measure with pole at infinity, and measure Hausdorff dimension are formulated using canonical `Mathlib` and `PaperLib` definitions (`IsAhlforsDavidRegularSet`, `IsDirichletRegularCompact`, `exteriorHarmonicMeasureInf`, `HasMeasureHausdorffDim`, `measureHausdorffDim`).

## Supporting Library Modules

The paper-independent potential-theoretic foundations for planar logarithmic potentials and
exterior harmonic measure with pole at infinity are formalized under standard Lean axioms in:

- `PaperLib/Analysis/Complex/HarmonicMeasure/Basic.lean`
- `PaperLib/Analysis/Complex/HarmonicMeasure/ExteriorHarmonicMeasure.lean`
