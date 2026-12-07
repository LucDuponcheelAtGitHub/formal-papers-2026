# Spectral Analysis of Heavy-Ball Q-Value Iteration (`arXiv:2607.22627`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Donghwan Lee, *"Spectral Analysis of Heavy-Ball Q-Value Iteration"*, `arXiv:2607.22627` (`paper.tex`).

## Source & Attribution

- **Title**: *Spectral Analysis of Heavy-Ball Q-value Iteration*
- **Author(s)**: Donghwan Lee
- **Copyright**: Copyright © 2026 Donghwan Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22627 (`arXiv:2607.22627v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 44 compiled mathematical items (3 Assumptions, 2 Definitions, 34 Lemmas, 3 Propositions, and 2 Theorems) of `paper.tex` (`arXiv:2607.22627`), **100% under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- **Empirical simulation plots (`sec:example`, `sec:example2`)**: The simulation plots (`fig:stochastic-two-action-example`, `fig:taxi-qvi-hb-example`) and the simulated Taxi benchmark trajectory counts are numerical experiments rather than formal theorem statements. The exact finite 2-state 2-action MDP data from Section 6 (`sec:example`, $\gamma = 0.95$, $\alpha = 1$) is formalized as `sec6MdpP` and `sec6MdpR`, and `sec6_hb_global_jsr_improvement_witness` certifies that `exists_hb_global_jsr_improvement` applies non-vacuously to it.

## Module Architecture

### Reusable Library Prerequisites (`PaperLib.LinearAlgebra.Matrix`)

- `PaperLib.LinearAlgebra.Matrix.JointSpectralConvex`: convex-hull invariance of the joint spectral radius (`Matrix.jointSpectralRadius_convexHull`) and convex-combination backward-product convergence.
- `PaperLib.LinearAlgebra.Matrix.JointSpectralBlock`: Euclidean (`L²`) operator-norm equivalence (`Matrix.tendsto_jointSpectralRadius_l2OpNorm`), block-column norm bound (`Matrix.l2OpNorm_fromBlocks_zero_col`), similarity/isometric conjugation invariance (`Matrix.jointSpectralRadius_conj_isometry`), zero-momentum lag invariance (`Matrix.jointSpectralRadius_lagZero`), and block upper-triangular JSR decomposition (`Matrix.jointSpectralRadius_fromBlocks_upper`, `Matrix.jointSpectralRadius_of_blockTriangular`).
- `PaperLib.LinearAlgebra.Matrix.JointSpectralLyapunov`: piecewise-quadratic common JSR Lyapunov function and norm (`Matrix.jsrLyapunovFun`, `Matrix.jsrLyapunovNorm`) and uniform exponential decay under convex-hull switching (`Matrix.jsrLyapunov_trajectory_decay`, `Matrix.tendsto_trajectory_zero_of_jointSpectralRadius_lt_one`).
- `PaperLib.LinearAlgebra.Matrix.JointSpectralContinuity`: continuity of the Perron root (`Matrix.continuous_perronRoot`), the Berger–Wang spectral formula (`Matrix.jointSpectralRadius_eq_iSup_perronRoot_prod`), and continuity of the finite-family JSR (`Matrix.continuous_jointSpectralRadius_family`).

### Paper Formalization (`Papers.arxiv_2607_22627`)

- `Papers/arxiv_2607_22627.lean`: root module exporting the paper formalization.
- `Papers/arxiv_2607_22627/MdpSetup.lean`: action-block index equivalence, finite discounted MDP matrices (`stateTransitionMat`, `policySelectorMat`, `detPolicySelectorMat`), Bellman optimality operator `bellmanOptOp`, unique fixed point `optQValue`, stochastic policy convex-hull and row-stochasticity lemmas, explicit Bellman-difference selector `bellmanDiffSelector`, and orthonormal complement existence (`exists_orthonormalComplement_vec`, `exists_orthonormalComplement_ones`).
- `Papers/arxiv_2607_22627/StandardQVI.lean`: `α`-relaxed standard QVI recursion (`stdQVIUpdate`), exact SLS error dynamics (`stdQVI_error_eq`), JSR equality (`jointSpectralRadius_stdQVIFamily`), common eigenvector `onesVec` (`stdQVI_common_eigenvector_recursion`), orthogonal complement projection (`projStdQVIStep`, `projStdQVI_error_eq`), block upper-triangular form (`stdQVIDetStep_block_form`), projected product-norm bound (`l2OpNorm_projStdQVI_prod_le`), projected JSR decomposition (`jointSpectralRadius_stdQVIFamily_eq_max`), and weak bound (`jointSpectralRadius_projStdQVIFamily_le`).
- `Papers/arxiv_2607_22627/HeavyBallQVI.lean`: heavy-ball QVI recursion (`hbQVIUpdate`), augmented map fixed-point invariance (`hbAugMap_isFixedPt_iff`), exact augmented SLS (`hbQVI_error_eq`), augmented invariant subspace and companion matrices `companionMinus` and `companionPlus` (`hbQVIStep_mulVec_commonEig`, `perronRoot_companionMinus_le_jointSpectralRadius`), Jury-criterion acceleration (`perronRoot_companionMinus_lt_iff`), sufficient stability upper bound (`jointSpectralRadius_hbQVIFamily_le_perronRoot_companionPlus`), projected heavy-ball SLS (`projHbQVI_error_eq`), exact JSR decomposition (`jointSpectralRadius_hbQVIFamily_eq_max`), zero-momentum reduction (`jointSpectralRadius_hbQVIFamily_zero`, `jointSpectralRadius_projHbQVIFamily_zero`), JSR continuity (`continuous_jointSpectralRadius_projHbQVIFamily`), and the global JSR improvement certificate (`exists_hb_global_jsr_improvement`).
- `Papers/arxiv_2607_22627/LinearFunctionApprox.lean`: Appendix B extension to projected Q-value iteration with linear function approximation (`weightedGram`, `weightedProj`, `lfaValueVec_sub_eq_bellmanDiffSelector`, `stdPQVI_error_eq`, `hbPQVI_error_eq`, `projStdPQVI_error_eq`, `projHbPQVI_error_eq`, `jointSpectralRadius_stdPQVIFamily_eq_max`, `jointSpectralRadius_stdPQVIFamily_eq_iff`, `jointSpectralRadius_stdPQVIFamily_eq_of_lt`, `exists_linearFA_jsr_improvement`), together with joint non-vacuity witnesses (`sec6_hb_global_jsr_improvement_witness`, `lfa_global_jsr_improvement_witness`).
- `## Formalization Notes`: source discrepancy record (`None.`).

## Verification

Verified on a single frozen `HEAD` commit with scoped `lake build`, `lake exe runLinter --no-build`, scoped `lake exe module-system`, `lake exe axioms --module`, and static hygiene checks under standard Lean axioms.
