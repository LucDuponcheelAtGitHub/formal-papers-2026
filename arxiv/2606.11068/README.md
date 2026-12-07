# The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased Nearest-Neighbour Random Walks (`arXiv:2606.11068`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of the frog model on $\mathbb{Z}$ with particle-wise random discrete Weibull lifetimes and biased nearest-neighbour random walks.

## Formalization Notes

- **Source**: J. H. Ramírez-González and Fabio Prates Machado, *The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased Nearest-Neighbour Random Walks*, `arXiv:2606.11068v1` (`2026-06-09`).

None.

All compiled definitions, lemmas, propositions, theorems, and corollaries of `drift_frog.tex` (`arXiv:2606.11068`, `2026-06-09`) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For faithful handling of unbounded slowly varying factors $L$ (such as $\log$) and $\mathbb{E}[\eta] = \infty$, `PhaseTransition.lean` states the canonical critical-regime $\beta = 1 / \gamma$ criterion in $\mathbb{R}_{\ge 0}^\infty$ (`ℝ≥0∞`) alongside guarded $\mathbb{R}$-valued corollaries, and the walk-drift results in `BiasedWalkHitting.lean`, `TransferDisplacement.lean`, and `PhaseTransition.lean` cover the full biased range $r \in [0, 1] \setminus \{1/2\}$.

## Source & Attribution

- **Title**: *The Frog Model on $\mathbb{Z}$ with Random Discrete Weibull Lifetimes and Biased Nearest-Neighbour Random Walks*
- **Author(s)**: J. H. Ramírez-González and Fabio Prates Machado
- **Copyright**: Copyright © 2026 J. H. Ramírez-González and Fabio Prates Machado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11068 (`arXiv:2606.11068`, `2026-06-09`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: All mathematical definitions, lemmas, propositions, theorems, and corollaries in `drift_frog.tex` (`arXiv:2606.11068`, `2026-06-09`) are formalized and proved inside `namespace Papers.arxiv_2606_11068` with zero `sorry`s.
- **Source Figure Note**: `Rplot.pdf` referenced by `fig:diagrama_Weibull` is absent from the staged arXiv LaTeX archive; as described in `drift_frog.tex`, it is solely an illustrative plot of the phase boundary $\gamma_c(\beta) = 1/\beta$ proved in Theorem 2.4 (off-critical phase transition) and Corollary 2.6 (critical regime).

## Formalization Structure & Correspondence

| Source item | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Model construction & survival definition (`sec:model`) | `Defs.lean`, `Activation.lean` | `frogMeasure`, `expectedEta`, `weibullLife`, `tailG`, `actTime`, `frogSurvives`, `frogSurvivesRight`, `frogSurvivesLeft`, `frogDiesOut` |
| Comparison criterion (`prop:frog-criterion`) | `FrogCriterion.lean` | `frogDiesOut_ae_of_limsup_dispStar_lt`, `frogSurvivesRight_pos_of_liminf_dispRight_gt`, `frogSurvivesLeft_pos_of_liminf_dispLeft_gt`, `frogSurvives_pos_of_criterion` |
| Abelian lifetime tail (`lem:lifetime-tail`) | `LifetimeTail.lean` | `integral_rpow_mul_isEquivalent`, `tailG_isEquivalent`, `tailG_isRegularlyVarying` |
| Basic hitting-time identity (`lem:basic-identity`) | `BiasedWalkHitting.lean` | `probDispStar_eq_integral_tailGExt`, `probDispRight_eq_integral_tailGExt`, `probDispLeft_eq_integral_tailGExt`, `prob_pathDispStar_eq_integral_tail`, `prob_pathDispRight_eq_integral_tail`, `prob_pathDispLeft_eq_integral_tail` |
| Biased hitting-time SLLN (`lem:drifted-hitting-time`) | `BiasedWalkHitting.lean` | `ae_hitTimeStar_tendsto`, `ae_hitTimePos_tendsto_of_one_half_lt`, `ae_hitTimeNeg_tendsto_of_lt_one_half` |
| Regular-variation transfer (`lem:transfer-drift`) | `TransferDisplacement.lean` | `tendsto_integral_tailOfExt_hitTimeStar_div`, `tendsto_integral_tailOfExt_hitTimePos_div`, `tendsto_integral_tailOfExt_hitTimeNeg_div`, `integral_tailOfExt_hitTime*_isEquivalent` |
| Displacement tail asymptotics (`prop:Dstar-drift`) | `TransferDisplacement.lean` | `probDispStar_isEquivalent`, `probDispRight_isEquivalent`, `probDispLeft_isEquivalent` |
| Off-critical phase transition (`thm:drift-weibull-frog`) | `PhaseTransition.lean` | `frogDiesOut_ae_of_beta_gt`, `frogSurvivesRight_pos_of_beta_lt`, `frogSurvivesLeft_pos_of_beta_lt`, `frogSurvives_pos_of_beta_lt` |
| Critical regime $\beta = 1/\gamma$ (`cor:critical-drift-weibull`) | `PhaseTransition.lean` | `frogDiesOut_ae_of_critical_limsup_lt`, `frogSurvivesRight_pos_of_critical_liminf_gt`, `frogSurvivesLeft_pos_of_critical_liminf_gt`, `frogSurvives_pos_of_critical_liminf_gt` (plus `_real` bounded variants) |
| Joint non-vacuity examples | `PhaseTransition.lean` | `betaEdgeDensity_integral_eq_one`, `frogDiesOut_ae_betaEdge_example`, `frogSurvivesRight_pos_betaEdge_example`, `frogDiesOut_ae_critical_betaEdge_example`, `frogSurvivesRight_pos_critical_betaEdge_example` |
