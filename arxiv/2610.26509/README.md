# First-Order Primal-Dual Repairs for Scalable Branch and Bound (`arXiv:2610.26509`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All mathematical definitions, propositions, lemmas, theorems, and closed-form repair formulas in the compiled text of *First-Order Primal-Dual Repairs for Scalable Branch and Bound* (`arXiv:2610.26509`, submitted October 19, 2026) were verified and formalized as stated.

## Source & Attribution

- **Title**: *First-Order Primal-Dual Repairs for Scalable Branch and Bound*
- **Author(s)**: Francesco Pivi, Jiachang Liu, Andrea Lodi
- **Copyright**: Copyright © 2026 Francesco Pivi, Jiachang Liu, Andrea Lodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26509 (`arXiv:2610.26509v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical theory of Pivi, Liu, and Lodi (`arXiv:2610.26509`, submitted October 19, 2026) in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered in full**: Sections 1, 3, and 4 (problem formulation, Condat–Vũ splitting, lifted Fenchel dual, safe lower bounds, residual convergence-rate theorem, matrix-free quadratic conjugates, primal segment repairs, and branch-and-bound early termination) and Appendices A, B, C, D, E, F, and G (duality proofs, preconditioned metric averagedness and $O((t+1)^{-1/2})$ residual decay, conjugate Bregman and one-step estimates, quadratic conjugate evaluation, segment repair feasibility/displacement/convergence, Phase-I anchor equivalence and closed-form Table 1 repair coefficients, and structural equivalences for sparse regression, SQUFL, and sparse portfolio models).
- **Outside scope**: Section 5 and Appendix H, which present empirical CPU/GPU runtime benchmarks, solver comparisons, and numerical trajectory plots.
- **Reusable optimization theory**: General real-Hilbert-space Condat–Vũ three-operator primal–dual splitting is formalized in `PaperLib.Optimization.ProximalSplitting.CondatVu`.

## Module Structure

| Paper Section / Appendix | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 1, 3.1, 3.3, 4.1, 4.3, 4.4; Appendices A, D | [`NodeRelaxation.lean`](Papers/arxiv_2610_26509/NodeRelaxation.lean) | MINLP & node box relaxation (`nodeBox`, `nodePrimalObj`), `stackedIdOp` spectral norm `‖K‖² = m + 1`, support functions & box support formula, lifted Fenchel dual, `weak_duality`, `kkt_strong_duality`, `proposition_absorbing_repair`, bounded-domain conjugate finiteness, `proposition_residual_correction`, `fenchelConjugate_quadLoss_grad`, pseudoinverse range formulas, and BnB pruning / early stopping |
| Section 3.2; Appendix B | [`CondatVuSplitting.lean`](Papers/arxiv_2610_26509/CondatVuSplitting.lean) | Preconditioned metric `nodeMetricOp`, Schur complement `nodeSchurConst`, `nodeCondatVuStep` & Moreau identity, `kkt_of_isNodeSaddlePoint`, `isMetricAveraged_nodeCondatVuStep`, `fejer_descent_nodeCondatVuStep`, `metricNorm_sub_nodeCondatVuIter_le`, and `tendsto_nodeCondatVuIter` |
| Section 4.2 (Alg. 1, Lemmas 1–2); Appendix C | [`SafeLowerBounds.lean`](Papers/arxiv_2610_26509/SafeLowerBounds.lean) | Dual tuple reconstruction (`algDualZeta`, `algDualU`, `algRepairedDualU`), `algSafeLowerBoundRepair`, `algSafeLowerBoundViolation`, conjugate Bregman terms `totalBregman`, `lemma_lower_bounds_are_valid`, and `lemma_surrogate_lower_bounds` |
| Section 4.2 (Lemma 3, Thm. 1); Appendix C | [`DualConvergenceRate.lean`](Papers/arxiv_2610_26509/DualConvergenceRate.lean) | `lemma_one_step_bregman_part_a`, `lemma_one_step_bregman_part_b`, `lemma_one_step_bregman_part_c`, `theorem_convergence_rate`, $O((t+1)^{-1/2})$ dual-gap convergence corollaries, and `exists_nontrivial_joint_primal_dual_witness` |
| Section 4.4 (Alg. 2); Appendices E, F, G | [`PrimalRepair.lean`](Papers/arxiv_2610_26509/PrimalRepair.lean) | `segmentThreshold`, `proposition_full_block_segment`, `proposition_segment_repair`, `conservative_repair_bounds`, `proposition_vanishing_repair`, `anchor_margin_eq_phase_one`, `retained_affine_equalities`, closed-form Table 1 coefficients (affine, box, $\ell_2$-ball, $\ell_1$-ball, SOC, SQUFL), and Appendix G structural equivalences |
| Top-level re-export | [`../arxiv-2610.26509.lean`](Papers/arxiv_2610_26509/) | Public umbrella importing all five modules above |
