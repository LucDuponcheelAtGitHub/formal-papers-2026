# Formalization of the Neural Jacobian Conjecture in Low Width (`arXiv:2606.10806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, conjecture statement, geometric reformulations, theorems, lemmas, and appendix remarks in:

> Xiaoyang Chen and Xiang Jiang, *Moonshine: An Autonomous Mathematical Research Agent Centered on Conjecture Generation*, `arXiv:2606.10806v1`.

## Source & Attribution

- **Title**: *Moonshine: An Autonomous Mathematical Research Agent Centered on Conjecture Generation*
- **Author(s)**: Xiaoyang Chen, Xiang Jiang
- **Copyright**: Copyright © 2026 Xiaoyang Chen, Xiang Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10806 (`arXiv:2606.10806v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- All proofs in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- All declarations live inside `namespace Papers.arxiv_2606_10806`.
- The general Neural Jacobian Conjecture for arbitrary widths $N \ge n + 2$ (Conjecture 2.3) is an open problem and is formalized as the explicit `Prop` definition `NeuralJacobianConjecture` rather than asserted as an axiom.
- All three independent proofs of Theorem 3.2 ($N = n + 1$) given in Sections 3.2.1–3.2.3 are formalized separately (`injective_of_succ_width_algebraic₁`, `injective_of_succ_width_algebraic₂`, and `injective_of_succ_width_geometric`), alongside every intermediate lemma and all four supplementary remarks in Appendix A.

## Module Map

- [`Papers/arxiv_2606_10806.lean`](Papers/arxiv_2606_10806/): Root umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2606_10806/Defs.lean):
  - Section 2.1 (Definitions 2.1–2.2): `vecSigmoid`, `vecLogit`, `jacobianMatrix`, `AffineRidgeSigmoidNet`, `AffineRidgeSigmoidNet.IsPositiveJacobian`, and `positiveJacobianNetworks`.
  - Section 2.2 (Conjecture 2.3): `NeuralJacobianConjectureFor` and `NeuralJacobianConjecture`.
  - Section 2.3: hidden-layer manifold `hiddenManifold`, output kernel `outputKernel`, fiber uniqueness `geometricFiberUnique`, equivalence `injective_iff_geometricFiberUnique_of_injective_inputWeights`, and transversality characterization `det_jacobianMatrix_ne_zero_iff_transversal`.
  - Section 3.1 (Proposition 3.1): global injectivity `AffineRidgeSigmoidNet.injective_of_eq_width` for equal width $N = n$.
- [`ConvexInjectivity.lean`](Papers/arxiv_2606_10806/ConvexInjectivity.lean):
  - Section 3.2.1: rank-one matrix determinant lemma `det_add_mulVec_mul_row`, injectivity lemma on convex sets `injective_of_graph_projection_det_ne_zero` (Lemma 3.3), normalized form reduction `exists_normalized_succ_width`, and the first algebraic proof of Theorem 3.2 (`AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₁`).
- [`KernelMonotonicity.lean`](Papers/arxiv_2606_10806/KernelMonotonicity.lean):
  - Section 3.2.2: rank-one perturbation identities `det_add_vecMulVec_eq_add_dotProduct_adjugate` and `det_add_mulVec_mul_row_of_rank_sub_one` for rank $n - 1$ matrices via the adjugate factorization, and the second algebraic proof of Theorem 3.2 (`AffineRidgeSigmoidNet.injective_of_succ_width_algebraic₂`) via one-dimensional monotonicity along the output kernel direction.
- [`GeometricFibers.lean`](Papers/arxiv_2606_10806/GeometricFibers.lean):
  - Section 3.2.3: logit-coordinate defining functional `logitLevelSet`, fiber interval `fiberInterval`, level-set characterization `mem_hiddenManifold_iff_logitLevelSet_eq_zero`, non-tangency of the output kernel `kernel_not_mem_tangentSpace` (Lemma 3.4), derivative nondegeneracy `pairing_inv_sigmoidDerivDiag_ne_zero`, determinant comparison `det_mul_mul_eq_const_mul_det_mul_pairing` and sign identity `sign_det_mul_mul_eq_mul_sign_pairing` (Lemma 3.5), adjacent-zero derivative sign alternation `opposite_sign_deriv_of_adjacent_zeros`, compactness isolation `eq_zero_of_same_sign_deriv_at_zeros`, and the third (geometric-topological) proof of Theorem 3.2 (`AffineRidgeSigmoidNet.injective_of_succ_width_geometric`).
- [`AppendixRemarks.lean`](Papers/arxiv_2606_10806/AppendixRemarks.lean):
  - Appendix A, Remark A.1: ray decay `tendsto_det_jacobianMatrix_ray` and non-constancy `not_const_det_jacobianMatrix_of_lt_width` of $\det DF(x)$ for $1 \le n < N$.
  - Appendix A, Remark A.2: necessity of full rank $\operatorname{rank} W^{(1)} = \operatorname{rank} W^{(2)} = n$ and $N \ge n$ (`rank_eq_of_det_jacobianMatrix_ne_zero`, `width_ge_of_isPositiveJacobian`).
  - Appendix A, Remark A.3: `GeneralActivationNet` and global injectivity for arbitrary strictly increasing $C^1$ activations with smooth inverse on their open interval image (`injective_of_eq_width`, `injective_of_succ_width`).
  - Appendix A, Remark A.4: complex logistic sigmoid `complexSigmoid`, complex shallow networks `ComplexAffineRidgeSigmoidNet`, holomorphic domain `holomorphicDomain`, period lattice `periodLattice`, non-injectivity in the square complex case $N = n$ (`not_injOn_of_eq_width`), and the $(n, N) = (2, 3)$ kernel-cancellation counterexample (`complexWidthTwoThreeCounterexample_not_injOn`).
- `## Formalization Notes`: Notes on source statement verification (`None.`).
