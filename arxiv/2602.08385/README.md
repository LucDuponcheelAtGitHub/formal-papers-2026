# Formalization of *Testing Backward-Flatness of Nonlinear Discrete-Time Systems* (`arXiv:2602.08385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Johannes Schrotshamer, Bernd Kolar, and Markus Schöberl's *Testing Backward-Flatness of Nonlinear Discrete-Time Systems* (`arXiv:2602.08385v1`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus one allowlisted external `megatheorem` axiom (`Dynamics.DiscreteTime.exists_state_forwardFlatRepresentation_of_algorithmSequence`; see [`## Axioms`](#axioms)). All sound definitions, theorems, propositions, corollaries, algorithms, and examples are formalized, while the unqualified `< m` rank inequalities in Corollary 4.4 (`main.tex:704-705`) are refuted under standard Lean axioms (`Papers.arxiv_2602_08385.not_cor_flatness_rank_forward_lt_m` and `Papers.arxiv_2602_08385.not_cor_flatness_rank_backward_lt_m`, alongside exact `= m` and `< m ↔ ¬Injective` characterizations; no downstream results omitted — see [`## Formalization Notes`](#formalization-notes)), and the printed `- \bar{z}^1_2` sign typo in the Example 4.2 triangular normal form (Eq. (24), `main.tex:637`) is refuted and repaired (`academicAssociated_triangular_form_printed_sign_false`, `academicAssociated_triangular_form`).

## Source & Attribution

- **Title**: *Testing Backward-Flatness of Nonlinear Discrete-Time Systems*
- **Author(s)**: Johannes Schrotshamer, Bernd Kolar, Markus Schöberl
- **Copyright**: Copyright © 2026 Johannes Schrotshamer, Bernd Kolar, Markus Schöberl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.08385 (`arXiv:2602.08385v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2602_08385` across seven submodules and are re-exported by [`Papers/arxiv_2602_08385.lean`](Papers/arxiv_2602_08385/):

1. **[`Defs.lean`](Papers/arxiv_2602_08385/Defs.lean)** (Section 2 — Preliminaries on Discrete-Time Flatness, Distribution Sequences & Theorem 2.4):
   - Re-exports canonical discrete-time flatness carriers (`ShiftIndex`, `ShiftJet`, `trajJet`, `shiftJetReflect`, `shiftJetProj`, `shiftJetStep`, `sliceInject`, `sliceEval`, `finrank_shiftJet`, `DiscretePlant`, `ExtendedPlant`, `exists_extendedPlant_around`, `ExtendedPlant.associated`, `IsEquilibrium`, `IsTrajectory`, `IsExtendedTrajectory`, `IsExtendedTrajectoryOn`, `jetCylinder`, `FlatRepresentation`, `IsFlatAt`, `IsForwardFlatAt`, `IsBackwardFlatAt`, `IsSmoothDistributionOn`, `ProjectableVectorFieldOn`, `ProjectableDistributionOn`, `IsLargestProjectableSubdistOn`, `AlgorithmStep`, `AlgorithmSequenceOn`) from `PaperLib.Optimization.Control.DiscreteTimeFlatness.*`.
   - Recalls **Theorem 2.4**: `dimE_eq_of_isForwardFlatAt` (necessity direction, proved under standard Lean axioms) and `thm_forward_flatness_criterion` (equivalence under constant-rank regularity of `ker(df_p) ⊓ E_k(p)`), and **Algorithm 2, Footnote 3**: `exists_state_forwardFlat_output`.

2. **[`AssociatedSystems.lean`](Papers/arxiv_2602_08385/AssociatedSystems.lean)** (Section 3 & Section 4.1 — Associated Systems, Flatness Duality, Algorithm 2, and Remark 4.1):
   - **One-to-one trajectory correspondence (Theorem 3.1)**: `mirrorState`, `mirrorSignal`, and `isExtendedTrajectory_associated_iff`.
   - **Involutivity (Remark 3.2)**: `associated_involution` (`E.associated.associated = E`).
   - **Invariance of difference flatness (Theorem 3.3)**: Explicit mirrored flat representation `FlatRepresentation.associated` with flat-output reflection law `FlatRepresentation.associated_flat_output_mirror` ($\hat{y}(k + l) = y(k - l)$), double-reflection recovery `FlatRepresentation.associated_associated_φ_eq`, and equivalence `isFlatAt_associated_iff`.
   - **Forward/backward flatness duality (Corollary 3.4)**: `isBackwardFlatAt_associated_iff` and `isForwardFlatAt_associated_iff`.
   - **Algorithmic test & `(x, u)`-output lifting (Algorithm 2 & Remark 4.1)**: `not_isBackwardFlatAt_of_not_isForwardFlatAt_associated`, `isBackwardFlatAt_of_isForwardFlatAt_associated`, `isBackwardFlatAt_iff_associated_dimE_eq`, `exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence`, `exists_xu_backwardFlatRepresentation_of_state_forwardFlat`, and `IsBackwardFlatAt.exists_xu_flatOutput`.

3. **[`JacobianRank.lean`](Papers/arxiv_2602_08385/JacobianRank.lean)** (Section 4.2 — Jacobian Submatrices of Flat Parameterizations):
   - **Slice Jacobians (Eq. (26))**: `jacSliceFx`, `jacSliceFu`, and `jacSliceG`.
   - **Highest-shift rank equality (Proposition 4.3)**: `fderiv_jacSliceFx_top_eq_comp_jacSliceFu_top`, `rank_jacSliceFx_top_eq_rank_jacSliceFu_top`, and `rank_jacSliceFx_top_eq_rank_jacSliceFu_top_at_eq`, proving $\mathrm{rank}(\partial_{y_{[R_2 - 1]}} F_x) = \mathrm{rank}(\partial_{y_{[R_2]}} F_u)$.
   - **Forward/backward rank conditions (Corollary 4.4)**: Exact `= m` rank identities (`cor_flatness_rank_forward_eq_m`, `cor_flatness_rank_forward_eq_m_at_eq`, `cor_flatness_rank_backward_eq_m`, `cor_flatness_rank_backward_eq_m_at_eq`) and sharp `< m` characterizations (`cor_flatness_rank_forward_lt_m`, `rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom`).

4. **[`RankCounterexamples.lean`](Papers/arxiv_2602_08385/RankCounterexamples.lean)** (Section 4.2 — Counterexamples & Universal Refutations for Corollary 4.4):
   - **Pure-delay counterexamples (`delayExtendedPlant`, `delayForwardFlatRep`, `delayAssocBackwardFlatRep`)**: `forwardFlat_rank_top_eq_m_counterexample`, `forwardFlat_rank_top_eq_m_counterexample_1d`, `forwardFlat_rank_top_eq_m_counterexample_2d`, `backwardFlat_rank_bottom_eq_m_counterexample`, `backwardFlat_rank_bottom_eq_m_counterexample_1d`, and `backwardFlat_rank_bottom_eq_m_counterexample_2d` showing rank $= m \not< m$ when $m \ge 1$.
   - **Universal refutations & non-vacuity (Corollary 4.4)**: Standard-Lean-axioms disproofs `not_cor_flatness_rank_forward_lt_m` and `not_cor_flatness_rank_backward_lt_m`, plus `standing_hypotheses_nonvacuous_witness`.

5. **[`AcademicExample.lean`](Papers/arxiv_2602_08385/AcademicExample.lean)** (Section 4.1 — Example 4.2 Plant, Associated System & Algorithm 1 Distribution Sequences):
   - `academicPlant`, `academicExtendedPlant`, `academicExtendedPlant_associated_eq`, `academicPlant_isEquilibrium`, `academicOrigSeq_valid` (proving non-forward-flatness `academicExtendedPlant_not_isForwardFlatAt` under standard Lean axioms), `academicAssocRegSet`, `academicAssocSeq_valid` (reaching $\dim E_3 = 6 = n + m$ on the regular locus $z^4 + v^1 \neq 0$), `academicAssocSeq_ker_const_rank` (proving constant rank `0, 0, 1, 2` of $\ker(df_p) \cap E_k(p)$ on $z^4 + v^1 \neq 0$), `academicAssocSeq_surj_regSet`, and `academicExtendedPlant_assoc_algorithm_witness`.

6. **[`AcademicExampleFlatness.lean`](Papers/arxiv_2602_08385/AcademicExampleFlatness.lean)** (Section 4.1 — Example 4.2 Triangular Normal Form & Explicit Flat Representations):
   - `academicTriangularCoords`, `academicAssociated_triangular_form` (and printed-sign refutation `academicAssociated_triangular_form_printed_sign_false`), `academicAssocForwardRep` (`academicExtendedPlant_associated_isForwardFlatAt`), `academicOrigBackwardRep` (`academicExtendedPlant_isBackwardFlatAt`), and `academicOrig_backward_shifts`, together with `academicOrigOutput_eq_assocOutput_comp_f`, `academicOrigBackwardRep_associated_φ`, `academicOrigBackwardRep_associated_Fx`, and `academicOrigBackwardRep_associated_Fu`, establishing forward-flatness of the associated system and backward-flatness of the original system around every regular equilibrium $(x_0, u_0) = ((c, 0, d, c), (c, 0))$ with $c \neq 0$ (plus `academicExtendedPlant_algorithm2_joint_witness`).

7. **[`AcademicExampleJacobians.lean`](Papers/arxiv_2602_08385/AcademicExampleJacobians.lean)** (Section 4.2 — Example 4.5 `8 × 7` Parameterization Jacobians & Submatrix Ranks):
   - `academicOrigParamJacobian` (Fig. 3), `academicAssocParamJacobian` (Fig. 4), Fréchet-derivative identification theorems (`academicOrigParamJacobian_eq_toMatrix_fderiv`, `academicAssocParamJacobian_eq_toMatrix_fderiv`, `rank_academicOrigRep_jacSlices`, `rank_academicAssocRep_jacSlices`), and proofs of all eight highlighted submatrix ranks (`1 < 2` and `2 = 2`).

## Axioms

All new results of the paper — Theorem 3.1, Remark 3.2, Theorem 3.3, the flatness-duality equivalences and explicit witness transfers of Corollary 3.4, Proposition 4.3, Corollary 4.4 (both the positive `= m` / `< m ↔ ¬Injective` characterizations and the universal refutations and delay counterexamples), the necessity direction of Theorem 2.4 (`dimE_eq_of_isForwardFlatAt`), the Example 4.2 non-forward-flatness proof (`academicExtendedPlant_not_isForwardFlatAt`), Algorithm 1/2 witnesses (`academicExtendedPlant_assoc_algorithm_witness`, `academicExtendedPlant_algorithm2_joint_witness`), triangular normal form and explicit flat representations (`academicAssocForwardRep`, `academicOrigBackwardRep`), and all Example 4.5 Jacobian and submatrix-rank proofs — are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

One allowlisted external `megatheorem` axiom from `PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmTest` encodes the cited background sufficiency and state-only flat-output existence result from Kolar et al. (2021, 2023) recalled in Section 2.2 (Theorem 2.4) and Algorithm 2 (Footnote 3):

1. `Dynamics.DiscreteTime.exists_state_forwardFlatRepresentation_of_algorithmSequence`: Encodes the cited background existence result (Theorem 12 of Kolar, Schöberl, & Diwold, 2021, and Theorem 1 of Kolar, Diwold, & Schöberl, 2023) stating that whenever Algorithm 1 terminates with $\dim(E_{\bar{k}-1}) = n + m$ and $\ker(df_p) \cap E_k(p)$ has constant rank on $U$ for all $k < \bar{k}$, the system admits a forward-flat representation whose flat output depends only on the state variables.

(The necessity direction `Dynamics.DiscreteTime.dimE_eq_of_isForwardFlatAt` of Theorem 2.4 is proved in `PaperLib` under standard Lean axioms.)

**Declarations depending on this external axiom:**

- `Defs.lean`: `thm_forward_flatness_criterion` and `exists_state_forwardFlat_output`.
- `AssociatedSystems.lean`: The Algorithm 2 criterion and Remark 4.1 `(x, u)`-flat-output lifting theorems (`isBackwardFlatAt_iff_associated_dimE_eq`, `exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence`, `IsBackwardFlatAt.exists_xu_flatOutput`).

## Formalization Notes

1. **Unqualified strict inequality `< m` in Corollary 4.4 (`main.tex:704-705`, `arXiv:2602.08385v1`)**:
   - Corollary 4.4(i) states unconditionally for any forward-flat system that $\mathrm{rank}(\partial_{y_{[R_2 - 1]}} F_x) = \mathrm{rank}(\partial_{y_{[R_2]}} F_u) < m$, and Corollary 4.4(ii) states unconditionally for any backward-flat system that $\mathrm{rank}(\partial_{y_{[-R_1]}} F_x) = \mathrm{rank}(\partial_{y_{[-R_1]}} g(F_x, F_u)) < m$. Under the paper's multi-index shift notation (`main.tex:91`), $y_{[R_2]} = (y^1_{[R_{2,1}]}, \dots, y^m_{[R_{2,m}]})$ differentiates each flat-output component at its own highest shift order $R_{2,j}$. Consequently, $\mathrm{rank}(\partial_{y_{[R_2 - 1]}} F_x) = \mathrm{rank}(\partial_{y_{[R_2]}} F_u) \le m$ holds in general, attaining full rank $m$ whenever $\partial_{y_{[R_2]}} F_u$ is injective (such as for the pure $1$-step delay system $x^+ = u$, $\zeta = x$ on $\mathbb{R}^m \times \mathbb{R}^m$ with $m \ge 1$ and $R_2 = (1, \dots, 1)$ for forward-flatness or $R_1 = (1, \dots, 1)$ for backward-flatness, where the respective top-shift and bottom-shift Jacobian blocks equal $I_m$ and have rank $m \not< m$, or any Brunovsky integrator-chain system with $u^j = y^j_{[R_{2,j}]}$) and dropping strictly below $m$ if and only if $\partial_{y_{[R_2]}} F_u$ fails to be injective (as in Example 4.2 with $R_1 = (3, 2)$, where the extremal-shift coordinates enter $F_x$ through a single rank-$1$ combination).
   - Both unqualified strict inequalities `< m` are negated under standard Lean axioms (`Papers.arxiv_2602_08385.not_cor_flatness_rank_forward_lt_m` and `Papers.arxiv_2602_08385.not_cor_flatness_rank_backward_lt_m`), with explicit pure-delay counterexamples formalized in `Papers.arxiv_2602_08385.forwardFlat_rank_top_eq_m_counterexample`, `Papers.arxiv_2602_08385.forwardFlat_rank_top_eq_m_counterexample_1d`, `Papers.arxiv_2602_08385.forwardFlat_rank_top_eq_m_counterexample_2d`, `Papers.arxiv_2602_08385.backwardFlat_rank_bottom_eq_m_counterexample`, `Papers.arxiv_2602_08385.backwardFlat_rank_bottom_eq_m_counterexample_1d`, and `Papers.arxiv_2602_08385.backwardFlat_rank_bottom_eq_m_counterexample_2d`. No downstream results in the paper depend on the unqualified `< m` inequality, and no downstream claims are omitted: we formalize the exact `= m` rank identities (`Papers.arxiv_2602_08385.cor_flatness_rank_forward_eq_m`, `Papers.arxiv_2602_08385.cor_flatness_rank_backward_eq_m`) and sharp equivalences characterizing `< m` via non-injectivity (`Papers.arxiv_2602_08385.cor_flatness_rank_forward_lt_m`, `Papers.arxiv_2602_08385.rank_jacSliceFx_bottom_eq_rank_jacSliceG_bottom`) under standard Lean axioms, and Example 4.5's strict inequalities `1 < 2` are proved directly in `Papers.arxiv_2602_08385.rank_academicOrigRep_jacSlices` and `Papers.arxiv_2602_08385.rank_academicAssocRep_jacSlices`.

2. **Sign in the triangular normal form (Eq. (24), Example 4.2, `main.tex:637`, `arXiv:2602.08385v1`)**:
   - Under the coordinate transformation $\bar{z}^1_3 = z^4$, $\bar{z}^1_2 = z^3 + z^2 z^4$, $\bar{z}^2_2 = z^1$, $\bar{z}^1_1 = z^2$ applied to the associated system (Eq. (22)), direct substitution yields $\bar{z}^{1,+}_2 = z^{3,+} + z^{2,+} z^{4,+} = (z^3 - z^1 v^2 - z^2 v^1) + v^2 z^1 = z^3 - z^2 v^1 = -\bar{z}^1_1(v^1 + \bar{z}^1_3) + \bar{z}^1_2$, so the sign preceding $\bar{z}^1_2$ is `+` rather than `-`. We formalize the explicit regular-locus equilibrium counterexample refuting the printed `-` sign (`Papers.arxiv_2602_08385.academicAssociated_triangular_form_printed_sign_false`) and prove the corrected normal form (`Papers.arxiv_2602_08385.academicAssociated_triangular_form`) together with all downstream Example 4.2 flatness and Example 4.5 Jacobian results (`academicAssocForwardRep`, `academicOrigBackwardRep`, `rank_academicOrigRep_jacSlices`, `rank_academicAssocRep_jacSlices`).

3. **Constant-rank $\ker(df_p) \cap E_k(p)$ regularity hypothesis in Theorem 2.4 / Algorithm 2**:
   - Following the upstream `PaperLib` soundness fix in `PaperLib.Optimization.Control.DiscreteTimeFlatness.AlgorithmTest`, the sufficiency direction and state-only flat-output existence results (`thm_forward_flatness_criterion`, `exists_state_forwardFlat_output`, `isBackwardFlatAt_iff_associated_dimE_eq`, `exists_xu_backwardFlatRepresentation_of_associated_algorithmSequence`, `IsBackwardFlatAt.exists_xu_flatOutput`) include the explicit constant-rank regularity hypothesis that $\dim(\ker(df_p) \cap E_k(p))$ is constant on $U$ for all $k < \bar{k}$ (equivalently constant rank of $df_p(E_k(p))$). This hypothesis is verified on the regular locus $z^4 + v^1 \neq 0$ of Example 4.2 in `academicAssocSeq_ker_const_rank` (constant ranks `0, 0, 1, 2` for $k = 0, 1, 2, 3$). The necessity direction (`dimE_eq_of_isForwardFlatAt`) does not require this extra hypothesis and holds unconditionally under standard Lean axioms.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2602_08385
```
