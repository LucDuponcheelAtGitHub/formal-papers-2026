# Robustness of Hidden-Variable Theories and Matrix Scaling (`arXiv:2609.14519v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Giulio Malavolta, Harold Nieuwboer, Akshay Ramachandran, Michael Walter
- **Title**: *Robustness of Hidden-Variable Theories and Matrix Scaling*
- **Source**: `arXiv:2609.14519v1` (https://arxiv.org/abs/2609.14519)
- **Namespace**: `Papers.arxiv_2609_14519`
- **Umbrella module**: `Papers/arxiv_2609_14519.lean` (`Papers.arxiv_2609_14519`)

## Verification Scope

All definitions, lemmas, propositions, theorems, and remarks in `arXiv:2609.14519v1` are formalized
inside `namespace Papers.arxiv_2609_14519` and verified solely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or external
conjecture hypotheses.

## Module Structure & Main Results

- `Papers/arxiv_2609_14519/Defs.lean`:
  - Quantum states, Born marginals (`bornMarginal`), rank-one pure states (`pureState`),
    lexicographic Kronecker products (`kronProd`, `kronVec`), entrywise $\ell^\infty$ and $\ell^1$
    norms (`maxNorm`, `l1Norm`), and total variation distance (`tvDist`).
  - Hidden-variable theories (`HiddenVariableTheory`, `HiddenVariableTheory.jointDist`), the
    product theory (`productTheory`), Aaronson's axioms (`IsSymmetric`, `IsBlock`,
    `IsMinimalBlock`, `IsIndifferent`, `IsPositivePoly`, `IsRobust`, `IsBlockRobust`,
    `IsDecompositionInvariant`, `IsCommutative`, `IsProductCommutative`,
    `IsDistributionalCommutative`, `IsDistributionalProductCommutative`), and transportation /
    capacity-constrained polytopes (`transportPolytope`, `cappedTransportPolytope`,
    `capacityMatrix`, `cstPolytope`).
- `Papers/arxiv_2609_14519/MatrixScaling.lean`:
  - Matrix scaling problem (`expScaling`, `IsDeltaScaling`, `IsScalable`,
    `IsAsymptoticallyScalable`), extended relative entropy (`erealRelEntropy`), Csiszár's KL
    projection and Sinkhorn convergence theorem (`isAsymptoticallyScalable_iff`, `klProjection`,
    `tendsto_of_isDeltaScaling`, `tendsto_sinkhornMatIter`).
  - Existence and KL-projection characterization of Schrödinger's joint distribution
    (`sinkhornIter`, `schrodingerJoint`, `tendsto_sinkhornIter`,
    `schrodingerJoint_eq_klProjection`), Schrödinger's hidden-variable theory
    (`schrodingerHiddenVariableTheory`, `schrodingerTheory`), and depolarized continuity
    (`depolarizedState`, `tendsto_schrodingerJoint_depolarized`).
- `Papers/arxiv_2609_14519/SchrodingerCounterexample.lean`:
  - Unique doubly stochastic scaling of the $(n \times n)$ perturbed cycle matrix $M_\delta$
    (`counterexampleMat`, `counterexampleScaling`,
    `unique_doublyStochastic_scaling_counterexampleMat`).
  - Quantum lift to $(2n + 1) \times (2n + 1)$ orthogonal unitaries $U_\delta$ and state $\rho$,
    quantitative Sinkhorn instability (`liftedUnitaryReal_mem_orthogonalGroup`,
    `schrodingerJoint_instability`), strictly positive marginal perturbation
    (`exists_pos_bornMarginal_schrodingerJoint_instability`), and failure of block-robustness and
    robustness for Schrödinger's hidden-variable theory
    (`not_isBlockRobust_schrodingerHiddenVariableTheory`,
    `not_isRobust_schrodingerHiddenVariableTheory`, `not_isBlockRobust_schrodingerTheory`,
    `not_isRobust_schrodingerTheory`).
- `Papers/arxiv_2609_14519/CappedFeasibility.lean`:
  - Max-flow min-cut characterization of capped transportation polytopes
    (`nonempty_cappedTransportPolytope_iff`), feasibility of $\mathcal{C}(\rho, U)$ and tightness
    of the constant $2$ (`nonempty_cstPolytope`, `exists_unitary_empty_scaled_cstPolytope`).
  - Finite Pinsker inequality and $\ell^1$-strong convexity of relative entropy
    (`half_l1Norm_sq_le_relEntropy`, `relEntropy_strongConvexOn`), definition of the capped
    Schrödinger theory (`cappedSchrodingerJoint`, `cappedSchrodingerTheory`), symmetry and
    indifference (`isSymmetric_cappedSchrodingerTheory`,
    `isIndifferent_cappedSchrodingerTheory`), and tensor factorization / distributional product
    commutativity (`cappedSchrodingerJoint_kron_left`, `cappedSchrodingerJoint_kron_right`,
    `cappedSchrodingerTheory_kron_left`, `cappedSchrodingerTheory_kron_right`,
    `cappedSchrodingerTheory_distributional_comm_kronProd`,
    `isDistributionalProductCommutative_cappedSchrodingerTheory`).
- `Papers/arxiv_2609_14519/TransportationRounding.lean`:
  - Bipartite cycle-canceling flow rounding (`exists_mem_cappedTransportPolytope_l1Norm_le`) and
    scalar / matrix entropy stability estimates (`abs_negMulLog_sub_le`,
    `abs_eta_sub_eta_of_same_cap`, `abs_eta_sub_eta_le`, `abs_relEntropy_sub_relEntropy_le`).
- `Papers/arxiv_2609_14519/CappedRobustness.lean`:
  - Quantitative $\delta^{1/8}$ robustness of $P_{\mathrm{CST}}$
    (`cappedSchrodingerJoint_quantitative_robust`), polynomial robustness and axiom profile of
    `cappedSchrodingerTheory` (`isRobust_cappedSchrodingerTheory`,
    `cappedSchrodingerTheory_satisfies_axioms`,
    `not_isDecompositionInvariant_cappedSchrodingerTheory`,
    `not_isProductCommutative_cappedSchrodingerTheory`,
    `not_isDistributionalCommutative_cappedSchrodingerTheory`,
    `not_isCommutative_cappedSchrodingerTheory`), and polynomial robustness of `productTheory`
    (`isRobust_productTheory`, `productTheory_satisfies_axioms`).
- `Papers/arxiv_2609_14519/Limitations.lean`:
  - Incompatibility of indifference with distributional commutativity
    (`not_indifferent_and_distributionalCommutative`), strong product commutativity
    (`not_indifferent_and_productCommutative`), and decomposition invariance
    (`not_indifferent_and_decompositionInvariant`,
    `not_indifferent_robust_and_decompositionInvariant`), together with discontinuity of
    indifferent transition maps (`exists_unitary_not_continuousOn_trans_of_isIndifferent`).

## Source & Attribution

- **Title**: *Robustness of Hidden-Variable Theories and Matrix Scaling*
- **Author(s)**: Giulio Malavolta, Harold Nieuwboer, Akshay Ramachandran, Michael Walter
- **Copyright**: Copyright © 2026 Giulio Malavolta, Harold Nieuwboer, Akshay Ramachandran, Michael Walter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14519 (`arXiv:2609.14519v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
