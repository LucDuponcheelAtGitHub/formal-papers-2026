# Formalization of *Distributed Vector Assembly via Selector-Anchored Diffusion with Local Innovation*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Distributed Vector Assembly via Selector-Anchored Diffusion with Local Innovation*
- **Author(s)**: Diana Vieira Fernandes, Carlos Santos Silva
- **Copyright**: Copyright © 2026 Diana Vieira Fernandes, Carlos Santos Silva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10201 (`arXiv:2609.10201v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2609_10201` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no
assumed open conjectures.

The formalization covers all mathematical definitions, selector-partition identities, Laplacian
diffusion and stacked D+LI inner-loop dynamics, impossibility of additive-source averaging,
coordinate-subspace spectral characterization, global inner-loop contraction, finite-$T$
input-to-state stability, bounded-variation tracking, two-time-scale estimator–controller
small-gain bounds, composite Lyapunov descent inequalities, estimator $\ell_2$-gain and
summed-absorption thresholds, Kurdyka–Łojasiewicz finite-length convergence theorems (including
exact local block substitution), and the analytical 12-bus radial feeder models across
Sections II–VI and Appendices B–H of the compiled LaTeX source
(`arXiv_version_1.tex`). The qualitative comparison table
(`tab:comparison`, Appendix A) and empirical simulation trajectory / diagnostic plots in the
figures are outside the analytical scope. No mathematical discrepancies were found in the compiled
source; see `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_10201`](Papers/arxiv_2609_10201/) | Root export | Re-exports all eight paper modules |
| [`RecurrenceGain`](Papers/arxiv_2609_10201/RecurrenceGain.lean) | Sections II, IV–V, Appendices B–E, H | Block Lipschitz aggregates, small-gain and $\ell_2$-gain factors, Lyapunov descent constants, contractive affine recurrences, guarded `limsup`, finite-horizon tracking, and summed absorption |
| [`SelectorDynamics`](Papers/arxiv_2609_10201/SelectorDynamics.lean) | Sections III–IV.A | `SelectorPartition`, selector matrices $\mathbf E_i$, projectors $\mathbf P_i$, assembled vectors, diffusion matrix $W = I_N - \alpha L$, stacked D+LI dynamics, warm start, and error recurrences |
| [`ContractionAndISS`](Papers/arxiv_2609_10201/ContractionAndISS.lean) | Section IV.B–D, Appendix B | Failure of additive-source averaging (`prop:no_avg`), coordinate-subspace spectrum (`rem:subspace`), global contraction (`lem:contraction`), finite-$T$ contraction and outer-step ISS (`thm:iss_2ts`), and bounded-variation tracking (`cor:tracking`) |
| [`OuterLoopSmallGain`](Papers/arxiv_2609_10201/OuterLoopSmallGain.lean) | Sections II, IV.D, VI.C, Appendices B, H.3 | Product feasible set $\mathcal U = \prod_i \mathcal U_i$, coordination maps $g_i, g$, projected fixed-point and normal-cone stationarity, potential specialization (`rem:pot_special`), block-to-global Lipschitz bounds, decentralized outer update, Theorem 2 (`thm:small_gain_2ts`), and exact local block substitution (`rem:exact_local_substitution`) |
| [`LyapunovDescent`](Papers/arxiv_2609_10201/LyapunovDescent.lean) | Section V, Appendices C–E, H.3 | Estimator-increment spectral bound, composite Lyapunov potential $\Psi$, perturbed one-step descent (`thm:suffdec_conf`), pointwise sufficient decrease (`cor:pointwise_descent`), estimator $\ell_2$-gain (`lem:l2_gain`), and summed absorption (`cor:absorption`) |
| [`KLConvergence`](Papers/arxiv_2609_10201/KLConvergence.lean) | Section V, Appendices F, G, H.3 | Limiting subdifferential identity for $\Psi$, relative-error bound (`lem:relerr_conf`), semialgebraic KL property (`ass:kl`), and KL finite-length convergence (`thm:kl_conf`, including exact local substitution) |
| [`NumericalModels`](Papers/arxiv_2609_10201/NumericalModels.lean) | Section VI.A–C, Appendix H | 12-bus radial feeder and 4-agent communication graph, Experiment A discrete repair and tracking bounds, and Experiment B potential voltage regulation with joint small-gain and KL parameter verification |
| [`SaddlePointModel`](Papers/arxiv_2609_10201/SaddlePointModel.lean) | Section VI.D, Appendix H.5 | Experiment C non-potential saddle-point outer map on unequal blocks $(6,3,4,3)$, two-time-scale small-gain bound, and proof of non-existence of any scalar potential |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.Optimization.TrustRegion.ProjectedGradient`,
`PaperLib.Optimization.NonlinearProgramming.MeritFunction`,
`PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL`, and
`PaperLib.Optimization.ProximalAlternating.Basic`).
