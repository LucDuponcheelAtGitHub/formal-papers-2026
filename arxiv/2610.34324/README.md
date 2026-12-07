# Optimal Solution Ranks in the Max-Cut Semidefinite Relaxation (`arXiv:2610.34324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Avinash Bhardwaj and Vishnu Narayanan,
*Optimal solution ranks in the Max-Cut semidefinite relaxation* (`arXiv:2610.34324`, compiled source
`kneser.tex`, dated 2026-10-25).

## Source & Attribution

- **Title**: *Optimal solution ranks in the Max-Cut semidefinite relaxation*
- **Author(s)**: Avinash Bhardwaj, Vishnu Narayanan
- **Copyright**: Copyright © 2026 Avinash Bhardwaj, Vishnu Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34324 (`arXiv:2610.34324v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, theorems, corollaries, and remarks in
  Sections 1–6 of `kneser.tex` are formalized, and the open conjecture `\label{conj:typical}` is
  formulated as a `Prop` predicate (`MaxCut.TypicalRankTwoFifthsConjecture`).
- **Proof note on Section 6 (Step 3)**: In `kneser.tex`, the resolvent contour estimate uses an
  exterior local semicircle law down to $\eta > 0$. Here, `RandomSpectral.lean` derives the same
  spectral-competitor lower bound `\eqref{eq:fullbound}` by combining the local semicircle law on
  $\eta \ge n^{-11/20}$ with a deterministic layer-cake Kolmogorov-distance and eigenvector
  delocalization shift estimate on $0 \le \eta < n^{-11/20}$, keeping every step unconditional in
  standard Lean axioms.

## Section-to-Module Mapping

| Paper Section | Source Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 (Introduction) | `\label{sec:intro}`, `\eqref{eq:bp}` | `Papers/arxiv_2610_34324/Defs.lean` | `MaxCut.WeightedGraph`, `MaxCut.WeightedGraph.sdpVal`, `MaxCut.WeightedGraph.optRank`, `MaxCut.WeightedGraph.IsUniqueOpt`, `MaxCut.rbp`, `MaxCut.WeightedGraph.optRank_le_rbp` |
| Sec. 2 (Optimal face) | `\label{sec:prelim}`, `\label{lem:span}` | `Papers/arxiv_2610_34324/OptimalFace.lean` | `MaxCut.WeightedGraph.topEig_bound`, `MaxCut.bijOn_paramOptSet`, `MaxCut.optFace_eq_singleton_of_span`, `MaxCut.isUniqueOpt_completeGraph_one`, `MaxCut.completeGraph_three_spec` |
| Sec. 2 (Pendant vertex) | `\label{lem:pendant}` | `Papers/arxiv_2610_34324/Pendant.lean` | `SimpleGraph.attachPendant`, `SimpleGraph.attachPendantLeaves`, `MaxCut.WeightedGraph.sdpVal_attachPendant`, `MaxCut.WeightedGraph.optRank_attachPendant`, `MaxCut.WeightedGraph.isUniqueOpt_attachPendant_iff` |
| Sec. 3 (Kneser graphs) | `\label{sec:kneser}`, `\label{rem:value}` | `Papers/arxiv_2610_34324/Kneser.lean` | `MaxCut.kneserGraphFin`, `MaxCut.kneserSpec`, `MaxCut.kneserOptMatrix`, `MaxCut.kneser_spec`, `MaxCut.kneserSqMatrix_eigenvalues`, `MaxCut.sdpVal_kneserGraphFin` |
| Sec. 4 (Rank three) | `\label{sec:rank3}`, `\label{rem:wheel-slack}` | `Papers/arxiv_2610_34324/Wheel.lean` | `SimpleGraph.wheelGraph6`, `MaxCut.wheelOpt`, `MaxCut.wheelSlack`, `MaxCut.wheelGraph6_spec`, `MaxCut.maxCut_wheelGraph6`, `MaxCut.no_elliptope_range_le_topEigenspace_wheelGraph6` |
| Sec. 5 (Realization) | `\label{sec:proofs}`, `\label{cor:extremal}` | `Papers/arxiv_2610_34324/Realization.lean` | `MaxCut.exists_connected_simpleGraph_isUniqueOpt_rank`, `MaxCut.extremal_optRank_eq_rbp` |
| Sec. 6 (Ensembles & `c_r`) | `\label{sec:open}` | `Papers/arxiv_2610_34324/RandomDefs.lean` | `MaxCut.gnpMeasure`, `MaxCut.gnpGraph`, `MaxCut.wignerSignMatrix`, `MaxCut.lowRankMax`, `MaxCut.gaussianNormRatio`, `MaxCut.two_mul_gaussianNormRatio_sub_asymp` |
| Sec. 6 (Step 1 GOE) | `\label{sec:open}`, `\eqref{eq:gaussian}` | `Papers/arxiv_2610_34324/RandomGaussian.lean`, `Papers/arxiv_2610_34324/RandomGaussianBound.lean` | `MaxCut.goeMatrix`, `MaxCut.zeroDiagGoeMatrix`, `MaxCut.integral_lowRankMax_goeMatrix_eq_zeroDiag`, `MaxCut.integral_sqrt_quadForm_le_gaussianNormRatio`, `MaxCut.integral_lowRankMax_goeMatrix_le` |
| Sec. 6 (Step 2 Lindeberg) | `\label{sec:open}` | `Papers/arxiv_2610_34324/RandomLindeberg.lean` | `MaxCut.rowNet`, `MaxCut.smoothNetMax`, `MaxCut.abs_integral_lowRankMax_wignerSignMatrix_sub_gaussian_le`, `MaxCut.measureReal_lowRankMax_wignerSignMatrix_sub_integral_ge_le` |
| Sec. 6 (Step 3 Competitor) | `\label{sec:open}`, `\eqref{eq:fullbound}` | `Papers/arxiv_2610_34324/RandomSemicircle.lean`, `Papers/arxiv_2610_34324/RandomCompetitor.lean`, `Papers/arxiv_2610_34324/RandomSpectral.lean` | `MaxCut.semicircleInvMoment`, `MaxCut.normalizedSpectralCompetitor`, `MaxCut.exists_const_spectralCompetitor_lower_bound`, `MaxCut.exists_const_tendsto_maxNormalizedCutObj_ge` |
| Sec. 6 (Assembly & Conjecture) | `\eqref{eq:rankbound}`, `\label{conj:typical}` | `Papers/arxiv_2610_34324/RandomRankBound.lean` | `MaxCut.measureReal_lowRankMax_wignerSignMatrix_div_gt_le`, `MaxCut.exists_const_tendsto_optRank_ge`, `MaxCut.TypicalRankTwoFifthsConjecture` |
| Umbrella Export | All sections | `Papers/arxiv_2610_34324.lean` | Re-exports all 14 modules above |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_34324'
```
