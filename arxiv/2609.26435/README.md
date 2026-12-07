# Formalization of `arXiv:2609.26435v1`: One-Step Generative Surrogate Models via Block-Triangular Joint Drifting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Nicholas Geissler, Shreya Jha, Ricardo Baptista, Benjamin Peherstorfer, *One-Step Generative Surrogate Models via Block-Triangular Joint Drifting*, `arXiv:2609.26435v1` (`maintext.tex`).

None.

## Source & Attribution

- **Title**: *One-Step Generative Surrogate Models via Block-Triangular Joint Drifting*
- **Author(s)**: Nicholas Geissler, Shreya Jha, Ricardo Baptista, Benjamin Peherstorfer
- **Copyright**: Copyright © 2026 Nicholas Geissler, Shreya Jha, Ricardo Baptista, Benjamin Peherstorfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26435 (`arXiv:2609.26435v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework and theoretical results of Geissler, Jha, Baptista, and Peherstorfer (`arXiv:2609.26435v1`, `maintext.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2609_26435`.

## Module Map

- [`Papers/arxiv_2609_26435.lean`](Papers/arxiv_2609_26435/) — Umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2609_26435/Defs.lean) — Euclidean state space `State n = EuclideanSpace ℝ (Fin n)`, product joint space `Joint n = WithLp 2 (State n × State n)`, orthogonal second-block projection `blockSecondProj`, recursive Markov time marginals `marginalLaw`, consecutive-state joint target laws `jointTargetLaw`, block-triangular parametrization `blockTriangularMap` (`\eqref{eq:btidform}`), conditional generator predicate `IsConditionalGenerator` (`\eqref{eq:conditionalmap}`), quadratic Sinkhorn divergence `sinkhornDiv`, directional first variation `IsFirstVariationAt` / `wassersteinFirstVariation`, unregularized/entropic drifting field `driftField` (`\eqref{eq:WFlowVelocity}`), and projected drifting field `projectedDriftField` (`\eqref{eq:ProjectedDrift}`).
- [`BlockTriangular.lean`](Papers/arxiv_2609_26435/BlockTriangular.lean) — Marginal preservation (`fst_jointTargetLaw`, `snd_jointTargetLaw`, `fst_modelJointLaw_blockTriangular`, `snd_modelJointLaw_blockTriangular`), composition-product disintegration `ofLp_modelJointLaw_blockTriangular_eq_compProd`, and conditional distribution recovery equivalence `modelJointLaw_eq_jointTargetLaw_iff` / `conditionalRecovery_of_jointLaw_eq`.
- [`Loss.lean`](Papers/arxiv_2609_26435/Loss.lean) — Vanilla drifting transport update `vanillaDriftUpdate`, joint projected drifting loss `projectedJointLoss` (`\eqref{eq:JointDriftLoss}`), reduced conditional drifting loss `conditionalDriftLoss` (`\eqref{eq:ConditionalDriftLoss}`), exact loss equivalence `projectedJointLoss_eq_conditionalDriftLoss`, and time-averaged objective `timeAveragedProjectedLoss` (`\eqref{eq:ProjectedLoss}`).
- [`DriftingField.lean`](Papers/arxiv_2609_26435/DriftingField.lean) — Lipschitz and affine-growth inheritance under orthogonal second-block projection (`norm_projectedDriftField_sub_le`, `lipschitzWith_projectedDriftField_of_lipschitzWith`, `norm_projectedDriftField_affine_growth`, Section 3.5, lines 320–334) and equilibrium fixed-point invariance (`map_vanillaDriftUpdate_projectedDriftField_eq_self`).
- [`PotentialVariation.lean`](Papers/arxiv_2609_26435/PotentialVariation.lean) — Compactly supported quadratic $c$-transforms `cTransformOn`, Kantorovich dual attainment `exists_cTransformOn_dualMax`, and almost-everywhere / continuous uniqueness of quadratic Kantorovich potentials up to additive constants (`kantorovichPotential_unique_continuous_on_support`, `kantorovichPotential_unique_on_support`; Santambrogio Proposition 7.18).
- [`FirstVariation.lean`](Papers/arxiv_2609_26435/FirstVariation.lean) — Directional first variation of $\rho \mapsto \frac{1}{2} W_2^2(\rho, p_t)$ in `TauCeti.WassersteinSpace 2 E` (`isFirstVariationAt_half_w2_sq`; Santambrogio Proposition 7.17), representation of the zero-temperature drifting field as the Brenier displacement $V^0_{p_t, q}(y) = \nabla u(y) - y$ (`exists_convex_potential_driftField_zero`, Section 3.5, lines 395–413), and self-equilibrium $V^0_{q, q} = 0$ $q$-a.e. (`driftField_zero_self_ae_eq_zero`, lines 415–439).
- [`Equilibrium.lean`](Papers/arxiv_2609_26435/Equilibrium.lean) — **Theorem 1** (`\label{thm:ProjectedEquilibriumW2}`, lines 350–601): `projectedEquilibriumW2`, proving that for $\varepsilon = 0$ and joint distributions $q, p_t \in \mathcal{P}_2(\mathbb{R}^{2n})$ with common first marginal $\mu_t$ and positive bounded densities on a bounded open convex product domain $\Omega_1 \times \Omega_2$, $P V^0_{p_t, q} = 0$ $q$-a.e. if and only if $q = p_t$, together with the joint-hypothesis non-vacuity witness `exists_nontrivial_projectedEquilibriumW2`.
- [`Empirical.lean`](Papers/arxiv_2609_26435/Empirical.lean) — Empirical mini-batch measures (`empiricalMeasure`, `empiricalTargetLaw`, `empiricalModelLaw`, `\eqref{eq:EmpiricalTarget}`, `\eqref{eq:EmpiricalModel}`), empirical projected/conditional loss equivalence `empiricalProjectedJointLoss_eq_empiricalProjectedLoss`, autoregressive rollout marginal invariance `autoregressiveRolloutLaw_eq_marginalLaw`, Stratonovich midpoint scheme and ensemble QoIs (`stratonovichMidpointQoI`, `ensembleStratonovichQoI`), Duffing double-well barrier crossing indicator (`duffingBarrierQoIField`), and divergence-free / energy-enstrophy identities for the Rayleigh–Bénard / Navier–Stokes modal dynamics (`rayleighBenardRotationalField`, `inner_rayleighBenardRotationalField_self`, `discreteEnergy`, `discreteEnstrophy`).

## Scope

- Every theorem and lemma in `Papers/arxiv_2609_26435/` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 4 (`Experiments`, lines 794–1150) reports numerical simulations and empirical benchmark metrics; the mathematical formulations of the test systems, numerical time-steppers, and Quantities of Interest (QoIs) are formalized in `Empirical.lean`, while empirical benchmark plots and runtime tables are outside the scope of formal proof.
