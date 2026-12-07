# Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs*
- **Author(s)**: Omayra Yago Nieto, Leonardo Colombo
- **Copyright**: Copyright © 2026 Omayra Yago Nieto, Leonardo Colombo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19362 (`arXiv:2609.19362v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization in Lean 4 of the mathematical definitions, propositions, theorems, corollaries, and proofs in Omayra Yago Nieto and Leonardo Colombo, *"Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs"* (`arXiv:2609.19362v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2609_19362.lean`](Papers/arxiv_2609_19362/): Public umbrella export importing all six modules below.
- [`Papers/arxiv_2609_19362/Dynamics.lean`](Papers/arxiv_2609_19362/Dynamics.lean): Rigid-body multi-quadrotor translational/rotational dynamics on $SO(3)$, pairwise squared-distance barrier $h_{ij}(x) = \|p_i - p_j\|^2 - d_{\min}^2$, second-order HOCBF decomposition $\varphi_{2,ij}$ and thrust-singular set $\Sigma_{ij}^{\mathrm{th}}$ (Section II-A, Definition 2.1), and second-order relative-degree loss characterization.
- [`Papers/arxiv_2609_19362/ExtendedDynamics.lean`](Papers/arxiv_2609_19362/ExtendedDynamics.lean): Dynamically extended thrust-rate/thrust-acceleration quadrotor system $z_i = (p_i, v_i, R_i, \Omega_i, f_i, q_i)$ with input $w_i = (\nu_i, \tau_i)$, team-input embeddings, fourth-order reference/true drift and extended input row $A_{ij}^{\mathrm{ext}}(z)$, and four-times trajectory differentiation chains along `IsExtendedQuadrotorTraj` (Section III-A–B, Eqs. (10)–(14)).
- [`Papers/arxiv_2609_19362/ExtendedBarriers.lean`](Papers/arxiv_2609_19362/ExtendedBarriers.lean): Recursive fourth-order collision HOCBF hierarchy $\eta_{0,ij}, \dots, \eta_{4,ij}$, fourth-order residual $\delta_{ij}^{(4)}(z_{ij})$ with pairwise invariance, auxiliary thrust HOCBFs $g_{i,\pm}, \vartheta_{1,i}^\pm, \vartheta_{2,i}^\pm$, and convexity, closedness, and compactness of $\mathcal{W}_a(z)$ (Section III-B and Section IV).
- [`Papers/arxiv_2609_19362/AggregateFeasibility.lean`](Papers/arxiv_2609_19362/AggregateFeasibility.lean): Minimax duality on the probability simplex via Sion's minimax theorem, aggregate robust thrust-feasibility margin $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$ (Section II-B, Definition 2.2 and Theorem 2.4), closed-form box support function $\sigma_{\mathcal{F}}(y)$ and explicit margin formula (Corollary 2.5), and aggregate robust extended-input feasibility margin $\Gamma_{\mathrm{ext}}^{\mathrm{rob}}(z)$ (Section III-B, Proposition 3.3).
- [`Papers/arxiv_2609_19362/SingularityAndSafety.lean`](Papers/arxiv_2609_19362/SingularityAndSafety.lean): Spectral bounds for positive-definite inertia matrices $J_i \succ 0$, singularity removal $A_{ij}^{\mathrm{ext}}(z) \ne 0$, thrust-singularity lower bound on $\Sigma_{ij}^{\mathrm{th}}$, and uniform extended effectiveness lower bound (Section III-A, Theorem 3.1), nonlinear scalar comparison principle, and forward invariance of $\mathcal{C}_{\mathrm{H}} \cap \mathcal{C}_f$, collision avoidance $\|p_i(t) - p_j(t)\| \ge d_{\min}$, thrust bounds $f_i(t) \in [f_i^{\min}, f_i^{\max}]$, and exact nominal input recovery $w^\star = w^{\mathrm{nom}}$ for the torque-aware QP (Section III-B, Theorem 3.4).
- [`Papers/arxiv_2609_19362/RobustFeasibility.lean`](Papers/arxiv_2609_19362/RobustFeasibility.lean): Gaussian-process fourth-order residual envelope $\rho_{ij}^{(4)}(z)$ on $\mathcal{E}_{\mathrm{GP}}$, single-edge and multi-edge local feasibility via the Moore–Penrose pseudoinverse $(A_{\mathrm{ext}}^S(z))^\dagger$ (Section IV-A, Propositions 4.1 and 4.2), decentralized product decomposition and communication mismatch margin $\rho_{ij}^{\mathrm{comm}}(z)$ (Section IV-B), and non-vacuity and separation witnesses on the Section V three-quadrotor benchmark system.

## Scope

- All definitions, lemmas, propositions, theorems, and corollaries in Sections II–IV of `arXiv:2609.19362v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with exact algebraic and structural witnesses for the three-quadrotor benchmark configuration of Section V.
- Numerical fourth-order Runge–Kutta time-stepping trajectories and empirical Gaussian-process hyperparameter training plots in Section V are simulation diagnostics rather than mathematical theorems and are not simulated in Lean.
