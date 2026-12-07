# Quotients of $L_1$ by Subsequences of the Haar System Have Cotype 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Stephen Dilworth, Denka Kutzarova, Mikhail Ostrovskii, and Thomas Speckhofer
- **Source**: `arXiv:2609.31542v1` (*Quotients of $L_1$ by subsequences of the Haar system have cotype 2*, 2026-09-25)
- **Lean Entrypoint**: [`Papers/arxiv_2609_31542.lean`](Papers/arxiv_2609_31542/)

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Quotients of $L_1$ by subsequences of the Haar system have cotype 2*
- **Author(s)**: Stephen Dilworth, Denka Kutzarova, Mikhail Ostrovskii, Thomas Speckhofer
- **Copyright**: Copyright © 2026 Stephen Dilworth, Denka Kutzarova, Mikhail Ostrovskii, Thomas Speckhofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31542 (`arXiv:2609.31542v1`, formalized version `arXiv:2609.31542v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory contains a complete formalization of `arXiv:2609.31542v1` in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axioms, open conjectures,
or conditional hypotheses are used, and no sections of the paper are omitted.

For every subcollection $\mathcal{A} \subseteq \mathcal{D}$ of the dyadic intervals in $[0, 1)$,
let $Y = \overline{\mathrm{span}}\{h_I : I \in \mathcal{A}\}$ denote the closed linear span of the
corresponding Haar wavelets in $L_1([0, 1)) = \mathrm{Lp}\;\mathbb{R}\;1\;\mu_{[0, 1)}$. The main
theorem (`Papers.arxiv_2609_31542.haar_quotient_hasCotype_two` and its uniform-constant refinement
`Papers.arxiv_2609_31542.haar_quotient_hasCotype_two_uniform`) establishes that the Banach
quotient space $L_1([0, 1)) / Y$ has Rademacher cotype $2$ (`TauCeti.HasCotype`) with universal
constant $1024 + 1152\sqrt{2}$ independent of $\mathcal{A}$.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Introduction: Haar system, finite-level subspaces $L_1^N$, and main statements) | [`HaarSystem.lean`](Papers/arxiv_2609_31542/HaarSystem.lean), [`MainTheorem.lean`](Papers/arxiv_2609_31542/MainTheorem.lean) | `unitIntervalMeasure`, `dyadicIntervals`, `dyadicIntervalsUpTo`, `haarFunc`, `haarLp`, `haarLevelSubspace`, `haarSpan`, `haarClosedSpan`, `dyadicStepEquiv`, `exists_mem_haarLevelSubspace_norm_sub_lt`, `dyadicFiltration`, `haar_quotient_finite_cotype_two`, `haar_quotient_hasCotype_two`, `evenLevel_haar_quotient_witness` |
| Section 2 (A weighted orthogonal projection) | [`WeightedProjection.lean`](Papers/arxiv_2609_31542/WeightedProjection.lean), [`MartingaleConjugation.lean`](Papers/arxiv_2609_31542/MartingaleConjugation.lean), [`MainTheorem.lean`](Papers/arxiv_2609_31542/MainTheorem.lean) | `weightedHaarInner`, `weightedHaarProj`, `weightedTreeFunc_eq_add_of_notMem`, `weightedTreeFunc_eq_smul_add_of_mem`, `weightedOrthogHaar`, `weightedConjMeasure`, `measureHaarFunc`, `coeFn_weightedHaarProj_ae_eq_martingaleTransform`, `weighted_haar_projection_mixed_norm` |
| Section 3 (Proof of the main result) | [`MainTheorem.lean`](Papers/arxiv_2609_31542/MainTheorem.lean) | `rademacherWeight`, `integral_rademacherWeight_eq`, `integral_rademacher_weightedHaarProj_rpow_half_pow_four_div_le`, `integral_rademacher_weightedHaarProj_rpow_half_sq_le`, `sqrt_sum_norm_sq_le_integral_sqrt_sum_sq`, `haarQuotientCotypeConst`, `haar_quotient_finite_cotype_two_explicit` |
| Section 4 (The Bourgain–Davis inequality) | [`BourgainDavisExcess.lean`](Papers/arxiv_2609_31542/BourgainDavisExcess.lean), [`BourgainDavis.lean`](Papers/arxiv_2609_31542/BourgainDavis.lean) | `bourgainDavisConst`, `condExpMartingaleTransform`, `condExp_mean_partialSups_sub_condExpMartingaleTransform_rpow_le`, `integral_posPart_partialSups_condExpMartingaleTransform_le`, `bourgain_davis_lintegral`, `bourgain_davis`, `bourgain_davis_half` |

Reusable prerequisites developed alongside this formalization are exported in
`PaperLib.Probability.Martingale.WeakTransform.BurkholderWeak` (Burkholder's sharp constant-$2$
weak-type $(1, 1)$ maximal inequality and conditional fractional $L^p$ maximal estimates for
discrete martingale transforms on arbitrary filtrations) and
`PaperLib.Analysis.Normed.FractionalKhintchine` (fractional-moment Khintchine–Kahane
inequalities for $0 < p < 2$ and Rademacher moment criteria for Banach-space type and cotype).
