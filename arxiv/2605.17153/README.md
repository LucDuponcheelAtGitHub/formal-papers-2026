# Stress-Testing Neural Network Verifiers with Provably Robust Instances (`arXiv:2605.17153v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Troxell, Yulia Alexandr, Sofia Hunt, Stephanie Lei, and Guido Montúfar, *Stress-Testing Neural Network Verifiers with Provably Robust Instances* (`arXiv:2605.17153v1`).

## Source & Attribution

- **Title**: *Stress-Testing Neural Network Verifiers with Provably Robust Instances*
- **Author(s)**: David Troxell, Yulia Alexandr, Sofia Hunt, Stephanie Lei, Guido Montúfar
- **Copyright**: Copyright © 2026 David Troxell, Yulia Alexandr, Sofia Hunt, Stephanie Lei, Guido Montúfar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17153 (`arXiv:2605.17153v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, proposition, lemma, and construction from Sections 2–3 and Appendices A–B of `main.tex` (`arXiv:2605.17153v1`) is formalized in `Papers.arxiv_2605_17153` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **ReLU Network Constructors (`ReluConstructors`)**: Exact big-$M$ MILP equivalence and robustness certificate, constant-on-box embedding with concrete depth-2 ReLU projector `constOnBoxProjANN`, Mutually Exclusive Activation Patterns (MEAP) constructor with instability intervals and depth-3 ReLU realization `meapPairANN`, and the input-corner convex-hull robustness certificate with ReLU hinge implementation.
- **CNN Constructors (`CnnConstructors`)**: Concrete padded/strided 2D convolution layers, depth-$D$ contractive chains (`ConvStack`) and both centered and uncentered contractive CNN certificates, and paired-bias CNN global robustness certificates with interval-instability bias parameterization.
- **Attention Constructors (`AttentionConstructors`)**: Fixed-ordering softmax attention score-gap perturbation, score-pattern stability, $\ell_1$ attention-weight perturbation via `Convexity.sum_abs_softmax_sub_le`, $(2,\infty)$ and Frobenius output perturbation, and classification robustness; dominant-key linear attention row closeness, $(2,\infty)$ perturbation, and classification robustness.
- **Polynomial Network Constructor (`PolynomialConstructor`)**: Global connectedness separation certificate (`Disjoint (Metric.closedBall x₀ ε) (decisionBoundary μ)`), one-hidden-layer `(n, h, 2)` polynomial networks via `MvPolynomial`, univariate affine line slicing, and $\ell_\infty$ gradient-sign normal push properties.
- **Difficulty Profile (`DifficultyProfile`)**: All five difficulty profile components (`mHatMin`, `ibpRelativeGap`, `unstableFraction`, `aTauEmpirical` / `aTauStar`, `effectiveGradDim`) with core bounds and the smooth affine-cover upper bound (`prop:beta_bound`) proved via Clarke subdifferential calculus and finite-dimensional covering numbers.
- **Empirical and Benchmark Sections**: Section 4 and Appendices C–F report empirical benchmark experiments, verifier runtime tables and trajectories, a verifier certificate taxonomy, an open-source solver bug report, and component-selection design discussions rather than formal mathematical theorems.

A supporting paper-independent Euclidean Lipschitz bound for `Finset.univ.softmax` (`norm_softmaxDerivCLM_l2_le`, `lipschitzWith_softmax_l2`, `sum_abs_softmax_sub_le`, and sharpness witness `l2_norm_softmaxDerivCLM_finTwo_eq`) was added to `PaperLib/Analysis/Convex/SoftmaxLipschitz.lean`.

## Module Structure

| Source section / item (`arXiv:2605.17153v1`) | Lean file | Key declarations (`Papers.arxiv_2605_17153`) |
| :--- | :--- | :--- |
| Section 2, Appendices A.6–A.7 (setup & norms) | [`Basic.lean`](Papers/arxiv_2605_17153/Basic.lean) | `perClassMargin`, `margin`, `linftyClosedBall`, `IsRobustOn`, `IsRobustWithMarginOn`, `IsBinaryRobustOn`, `l1Norm`, `l2Norm`, `matrixTwoInftyNorm`, `matrixFrobeniusNorm`, `matrixL2OpNorm` |
| Section 2.1, Appendices A.1–A.3 | [`ReluConstructors.lean`](Papers/arxiv_2605_17153/ReluConstructors.lean) | `relu_eq_iff_exists_binary_milp`, `chainMilpFeasible_iff_realize`, `exactRadius_milp_robust`, `constOnBoxProjANN_comp_robust`, `meap_robust`, `meap_unstable_of_lt`, `meapPairANN`, `inputCorner_robust`, `convexOn_reluHingeSum`, `reluConstructors_joint_witness` |
| Section 2.2, Appendices A.4–A.5 | [`CnnConstructors.lean`](Papers/arxiv_2605_17153/CnnConstructors.lean) | `conv2dPre`, `lipschitz_conv2dReluBlock`, `lipschitz_convStack_comp`, `contractiveCnn_robust`, `contractiveCnnUncentered_robust`, `pairedBiasCnn_robust`, `pairedBiasCnn_instability_robust`, `cnnConstructors_nonvacuous_witness` |
| Section 2.3, Appendices A.6–A.7 | [`AttentionConstructors.lean`](Papers/arxiv_2605_17153/AttentionConstructors.lean) | `abs_scoreGap_sub_le`, `attentionScorePattern_stable`, `l1Norm_attnWeights_sub_le`, `softmaxAttn_frobenius_sub_le`, `fixedPatternAttention_robust`, `dominantKey_closeness`, `dominantKeyAttention_perturbation`, `dominantKeyAttention_robust`, `attentionConstructors_joint_witness` |
| Section 2.4, Appendix A.8 | [`PolynomialConstructor.lean`](Papers/arxiv_2605_17153/PolynomialConstructor.lean) | `binaryRobustOn_of_disjoint_decisionBoundary`, `pnn_global_certificate`, `shallowPolyMarginPoly`, `totalDegree_shallowPolyMarginPoly_le`, `lineSlicePoly`, `mvPolyGrad`, `signNormal`, `smooth_boundary_push_properties`, `shallowPolyNet_quadratic_witness` |
| Section 3, Appendix B (`def:profile`, `prop:beta_bound`) | [`DifficultyProfile.lean`](Papers/arxiv_2605_17153/DifficultyProfile.lean) | `mHatMin`, `ibpRelativeGap`, `slopeOscillation`, `unstableFraction`, `affCoverNumber`, `localClarkeLipschitz`, `aTauStar`, `aTauEmpirical`, `effectiveGradDim`, `difficultyProfile`, `smoothAffineCoverBound`, `smoothAffineCoverBound_piLp`, `difficultyProfile_joint_witness` |
| Root umbrella export | [`../arxiv-2605.17153.lean`](Papers/arxiv_2605_17153/) | Imports and exports all six `Papers.arxiv_2605_17153` submodules |
| Source discrepancy notes | [Formalization Notes](#formalization-notes) | `None.` (no mathematical errata identified in `arXiv:2605.17153v1`) |

## Related formalizations

- [https://github.com/AIQ-Kitware/aiq-veristressgt-formalization](https://github.com/AIQ-Kitware/aiq-veristressgt-formalization) — Independent Lean 4 formalization (AIQ VeriStressGT formalization: robustness-certificate libraries for the UCLA TA1 thread) of arXiv:2605.17153.
