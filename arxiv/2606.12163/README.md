# Kernel-based identification of nonlinear port-Hamiltonian systems (`arXiv:2606.12163`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Brayan M. Shali and Henk J. van Waarde, *"Kernel-based identification of nonlinear port-Hamiltonian systems"* (`arXiv:2606.12163v1`).

## Formalization Notes

Formalization notes for Brayan M. Shali and Henk J. van Waarde, *"Kernel-based identification of nonlinear port-Hamiltonian systems"* (`arXiv:2606.12163v1`), compiled against `kernel_pH_identification.tex`. All disproofs and adjusted formulations below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

---

### 1. Norm Equality in Lemma A.9 (Appendix A.3)

- **Source location**: Lemma A.9 (Appendix A.3, `kernel_pH_identification.tex:1298`).
- **Note**: The lemma statement writes `‖Q̄‖_HS = ‖Q‖_HS` for the finite-sample projected operator `Q̄ = Π Q Π`, whereas line `1307` of its proof derives the contraction inequality `‖Q̄‖_HS ≤ ‖Π‖² ‖Q‖_HS = ‖Q‖_HS`. Equality fails whenever `Q` acts nontrivially on `W̄⊥`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_12163.disproof_lem_representer_F_norm_eq` (with explicit two-dimensional witness `exists_counterexample_lem_representer_F_norm_eq` using `W = ℝ²`, rank-`1` feature subspace `span{e₀}`, and the nonnegative identity operator `Q = I₂` (`ContinuousLinearMap.id ℝ W`), where `‖Q̄‖_HS = 1 < √2 = ‖Q‖_HS` while `φ(x_i)* Q̄ φ(x_i) = φ(x_i)* Q φ(x_i)` holds).
- **Formalization**: `Papers.arxiv_2606_12163.representer_F_lemma` establishes the sharp inequality `‖Q̄‖_HS ≤ ‖Q‖_HS`, which suffices for `prop_representer_F` and `thm_representer_main`.

---

### 2. Missing Nonnegativity Guard `0 ≤ p_i` in the Schur-Complement LMI (§5.1)

- **Source location**: Section 5.1 (`kernel_pH_identification.tex:441–445`; also carried over to Remark 5 in Section 5.2 at `574–585`).
- **Note**: The equivalence between `‖r_i‖² ≤ p_i²` (where `r_i = ẋ_i + F_i M F_iᵀ H_i c - u_i G_i v`) and the symmetric block matrix inequality `[[p_i I, r_i], [r_iᵀ, p_i]] ≥ 0` omits the condition `0 ≤ p_i`. When `p_i < 0`, `‖r_i‖² ≤ p_i²` can hold while the diagonal blocks `p_i I` and `p_i` fail positive semidefiniteness.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_12163.disproof_lmi_schur_without_p_nonneg` (`n = 1`, `p = -1`, `r = 0`).
- **Formalization**: `Papers.arxiv_2606_12163.lmi_constraint_iff` (and `outLmi_constraint_iff` for output data) proves `(0 ≤ p_i ∧ ‖r_i‖² ≤ p_i²) ↔ 0 ≤ LMI_i`. Furthermore, `isMinOn_finCost_iff_feasibleSet` proves exact equivalence of minimizers between `finCost` and the guarded feasible set `feasibleSet` (since replacing `p_i` by `√(‖r_i‖²)` leaves `p_i²` unchanged while ensuring `0 ≤ p_i`).

---

### 3. Missing Square on `p_i⁰` in Strict Feasibility (§5.2 & Algorithm 1)

- **Source location**: Section 5.2 and Algorithm 1 (`kernel_pH_identification.tex:542–544`, `559`).
- **Note**: The strict feasibility condition `B_i(M⁰, c⁰) - A_i(M⁰, c⁰) - Z_i(v⁰) - p_i⁰ I < 0` is rewritten as `‖ẋ_i + F_i M⁰ F_iᵀ H_i c⁰ - u_i G_i v⁰‖² < p_i⁰`, omitting the square `(p_i⁰)²` on the right-hand side. When `0 < p_i⁰ < 1`, `‖r_i‖² < p_i⁰` does not imply `‖r_i‖² < (p_i⁰)²`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_12163.disproof_strict_feasibility_without_sq` (`n = 1`, `p = 3/8`, `r = 1/2`, where `rᵀ r = 1/4 < 3/8` while `1/4 > 9/64 = p²`, so the Schur matrix fails positive definiteness).
- **Formalization**: `Papers.arxiv_2606_12163.strict_feasible_iff_posDef` establishes the exact equivalence `-(B(θ) - A(θ)) > 0 ↔ (M + Mᵀ > 0 ∧ ∀ i, 0 < p_i ∧ ‖r_i‖² < p_i²)`. The explicit initialization `initTheta xDot` (`p_i⁰ = ‖ẋ_i‖² + 1 ≥ 1`, `M⁰ = I`, `c⁰ = 0`, `v⁰ = 0`) satisfies `‖ẋ_i‖² < (‖ẋ_i‖² + 1)²` and is verified strictly feasible in `strictly_feasible_initTheta`.

---

### 4. One-Sided Lower Boundedness in Remark 3 (§4)

- **Source location**: Remark 3 (Section 4, `kernel_pH_identification.tex:421`).
- **Note**: The remark asserts that if the partial derivative kernel sections `∂ˢ_j h(·, x)` are bounded from below for all `x ∈ ℝⁿ` and `j ∈ [n]`, then the Hamiltonian `H` obtained by solving the problem of Theorem 1 is bounded from below. Because representer coefficients `c_{ij}` can be negative, one-sided lower boundedness of kernel sections is negated whenever `c_{ij} < 0`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_12163.disproof_rem_passivity_bddBelow` (representer span) and `Papers.arxiv_2606_12163.disproof_rem_passivity_minimizer_bddBelow` (global minimizer of `regCost`), both witnessed on `ℝ` with the `C∞` rank-`1` kernel `h(x, y) = exp(x + y)` (`∂ˢ h(z, x) = exp(x + z) > 0` bounded below by `0`, while an actual regularized minimizer has `c < 0` and diverges to `-∞` as `z → +∞`).
- **Formalization**: Strengthening the hypothesis to *two-sided* boundedness of `∂ˢ_j h(·, x_i)` guarantees boundedness from below (and above) of every representer (`bddBelow_derivBlockOp_of_bdd`) and passivity (`passive_of_bddBelow_derivBlockOp`), which applies in particular to the Gaussian kernel (`bdd_dirDerivKer_gaussianKernel`).

---

### 5. Missing Minus Sign in the Gaussian Kernel Formula (§6)

- **Source location**: Section 6 (`kernel_pH_identification.tex:817`).
- **Note**: The three Gaussian kernels for the nonlinear RLC circuit numerical example are printed with positive exponents `exp(‖x - y‖² / (2σ²))` instead of `exp(-‖x - y‖² / (2σ²))`. With a positive exponent, the kernel is never positive semidefinite.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2606_12163.disproof_posExpGaussianKernel_not_psd` proves that for every dimension `n ≥ 1` and every `σ ≠ 0`, `posExpGaussianKernel σ` fails positive semidefiniteness (at `x₀ = 0, x₁ = σ e₀` with weights `(1, -1)`, the quadratic form evaluates to `2 - 2 exp(1/2) < 0`).
- **Formalization**: Using the standard negative-exponent Gaussian kernel `RKHS.gaussianKernel (√2 * σ)`, `gaussian_kernel_repaired_valid` verifies strict positive definiteness, `C²` regularity, and uniform two-sided boundedness of partial derivative kernel sections.

## Source & Attribution

- **Title**: *Kernel-based identification of nonlinear port-Hamiltonian systems*
- **Author(s)**: Brayan M. Shali, Henk J. van Waarde
- **Copyright**: Copyright © 2026 Brayan M. Shali, Henk J. van Waarde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12163 (`arXiv:2606.12163v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Source coverage corresponds to the compiled text of `kernel_pH_identification.tex` (`arXiv:2606.12163v1`) up to the end of the document (covering all definitions, theorems, lemmas, propositions, corollaries, mathematical remarks, Section 6 RLC and structured-prior-knowledge models, and joint `N = 2, n = 2` non-vacuity witnesses):

- Empirical simulation trajectories, numerical misfits (`4.2e-3` and `2.9e-6`), and TikZ plots (Figures 1–3 and `plot_data/` files) represent finite-precision numerical experiments rather than mathematical theorems; the mathematical RLC model (`rlcF`, `rlcG`, `rlcH`, `rlcResistor`), its `IsReformulatedPHSystem` verification, and the structured prior-knowledge representer theorem (`thm_representer_structured`) are formalized in `ExamplesAndNonVacuity.lean`.
- Five compiled statement discrepancies are formally disproved and replaced with exact sharp formulations; see [Formalization Notes](#formalization-notes).
- Minor benign typographical slips in the source TeX (`L576` writing `H_i v` instead of `H_i c` in `Ŷ_i(c)`; `L959` sign convention `[[0, 1], [-1, 0]]` opposite `L788`; `L1019`/`L1043`/`L1206`/`L1236`/`L1305` dummy index swaps `n` vs `p`/`N` and `∂ᶠ` vs `∂ˢ`) are resolved seamlessly in the formalized typed signatures.

## Architecture & Shared Reusable Modules

Paper-independent mathematical foundations are factored into four reusable leaves under `PaperLib/`:

- `PaperLib.Analysis.ReproducingKernel.DerivativeExt`: vector-valued RKHS sample subspaces and feature-map characterizations (`RKHS.vecSampleSubspace`, `RKHS.vecSampleProj`, `RKHS.posSemidef_matrixKernel_iff_exists_feature`), directional/Fréchet derivative reproducing property for `C²` scalar RKHSs (`RKHS.dirDerivKer`, `RKHS.hasFDerivAt_rkhs`, `RKHS.contDiff_one_rkhs`), derivative Gram kernel `RKHS.derivKernel`, and derivative representers (`RKHS.derivSampleSubspace`, `RKHS.derivSampleProj`).
- `PaperLib.Analysis.ReproducingKernel.HilbertSchmidtRepresenter`: nonnegative operator cone `ContinuousLinearMap.IsNonnegOp`, feature-block synthesis operator `ContinuousLinearMap.featureBlockOp`, range projection `ContinuousLinearMap.projOp`, pseudoinverse factorization (`ContinuousLinearMap.exists_projOp_eq_featureBlockOp`), Hilbert–Schmidt representer theorem, and Kronecker Gram trace identities.
- `PaperLib.Optimization.Conic.PsdConvex`: Loewner positive semidefinite matrix convexity (`Matrix.IsPsdConvexOn`), linearization underestimation (`IsPsdConvexOn.add_fderiv_sub_le`), Schur-complement LMI equivalences (`Matrix.posSemidef_fromBlocks_scalar_one_iff`, `Matrix.posDef_fromBlocks_scalar_one_iff`), and semidefinite KKT optimality under Slater's condition (`Optimization.isMinOn_iff_exists_kkt_of_psdConvex_slater`).
- `PaperLib.Optimization.NonlinearProgramming.MonotoneFixedPoint`: Meyer's monotone fixed-point global convergence theorem (`Optimization.meyer_monotone_convergence`) built on `Optimization.clusterSet` and Ostrowski's connectedness theorem.

## Module Map (`Papers/arxiv_2606_12163/`)

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_12163.lean` | Root export module | Public re-export of all 7 submodules |
| [`Defs.lean`](Papers/arxiv_2606_12163/Defs.lean) | Matrix/operator bridges, port-Hamiltonian systems, kernel models, Gram matrices (§3–§4) | `clmToMat`, `IsSkewSymmMat`, `IsNonnegMat`, `lambdaMin`, `IsPHSystem`, `IsReformulatedPHSystem`, `dataMisfit`, `regCost`, `featureKer`, `modelF`, `phiBlockOp`, `derivBlockOp`, `kerFunBlockOp`, `gramF`, `gramH`, `gramG`, `finCost` |
| [`AlgorithmDefs.lean`](Papers/arxiv_2606_12163/AlgorithmDefs.lean) | Hilbert parameter space `Theta N n`, biaffine LMI maps, compact block maps (§5) | `Theta`, `mkTheta`, `lmiX`, `lmiY`, `lmiZ`, `lmiA`, `lmiB`, `lmiAk`, `objF`, `blockA`, `blockB`, `blockD`, `subproblemSet`, `feasibleSet`, `sublevelSet`, `rhoF` |
| [`AppendixRKHS.lean`](Papers/arxiv_2606_12163/AppendixRKHS.lean) | Vector-valued RKHSs, derivative reproducing property, operator representers, trace convexity (Appendix A) | `prop_feature_map`, `lem_representer_G`, `prop_representer_G`, `prop_partial_reproducing`, `lem_representer_H`, `prop_representer_H`, `prop_partial_Gram`, `lem_representer_H_norm`, `disproof_lem_representer_F_norm_eq`, `representer_F_lemma`, `prop_representer_F`, `lem_representer_F_norm`, `rem_tr_convex` |
| [`Representer.lean`](Papers/arxiv_2606_12163/Representer.lean) | Port-Hamiltonian equivalence, passivity, main representer theorem & finite reduction (§3–§4) | `isReformulatedPHSystem_of_isPHSystem`, `isPHSystem_of_isReformulatedPHSystem`, `phVectorField_multiInput_eq_sum`, `energy_balance_interval`, `cycloPassive_closedTrajectory`, `thm_representer_main`, `cor_representer`, `thm_representer_main_out`, `cor_representer_out`, `disproof_rem_passivity_bddBelow`, `disproof_rem_passivity_minimizer_bddBelow`, `passive_of_bddBelow_derivBlockOp`, `bdd_dirDerivKer_gaussianKernel` |
| [`AlgorithmReformulation.lean`](Papers/arxiv_2606_12163/AlgorithmReformulation.lean) | Schur LMI & biaffine reformulation, PSD-convexity, strong convexity, strict feasibility (§5.1–§5.2) | `disproof_lmi_schur_without_p_nonneg`, `lmi_constraint_iff`, `isMinOn_finCost_iff_feasibleSet`, `isPsdConvexOn_blockA`, `isPsdConvexOn_blockB`, `hasFDerivAt_blockA`, `subproblem_lmi_equivalence`, `strongConvexOn_objF`, `existsUnique_isMinOn_subproblemSet_of_posDef`, `disproof_strict_feasibility_without_sq`, `strict_feasible_iff_posDef`, `initTheta`, `strictly_feasible_initTheta`, `outLmi_constraint_iff`, `outLmi_subproblem_lmi_equivalence` |
| [`Convergence.lean`](Papers/arxiv_2606_12163/Convergence.lean) | Sequential SDP map, uniform continuity, KKT characterization, global convergence, singular reduction (§5.3) | `algMap`, `algSeq`, `isCompact_sublevelSet`, `lem_monotone_mem_subproblemSet_self`, `lem_monotone_quadratic_growth`, `lem_bar_vartheta`, `lem_dense`, `lem_continuous_algMap`, `IsKKTStationary`, `algMap_eq_self_iff_isKKTStationary`, `thm_convergence`, `subspace_reduction_gram` |
| [`ExamplesAndNonVacuity.lean`](Papers/arxiv_2606_12163/ExamplesAndNonVacuity.lean) | Nonlinear RLC example (§6), Gaussian formalization note, structured prior variant, joint `N = 2, n = 2` non-vacuity | `rlcF`, `rlcG`, `rlcH`, `gradient_rlcH`, `rlc_isReformulatedPHSystem`, `rlcResistor`, `disproof_posExpGaussianKernel_not_psd`, `gaussian_kernel_repaired_valid`, `thm_representer_structured`, `gramG_gaussian_two_posDef`, `gramF_gaussian_two_posDef`, `gramH_gaussian_two_posDef`, `nonvacuity_representer_and_convergence` |

## Source-to-Lean Correspondence Summary

| Paper Item | Source Location (`kernel_pH_identification.tex`) | Lean Formalization | Notes |
|:--- |:--- |:--- |:--- |
| `(J,R,H)` ↔ `(F,H)` equivalence & multi-input/output | §3 (`L224–L268`) | `isReformulatedPHSystem_of_isPHSystem`, `isPHSystem_of_isReformulatedPHSystem`, `phVectorField_multiInput_eq_sum`, `thm_representer_main_out`, `cor_representer_out` | Exact bidirectional equivalence; cyclo-passivity proved in `cycloPassive_closedTrajectory` |
| RKHS defs, Gram & feature map | Appendix A.1 (Definition A.1, Proposition A.1, `L993–L1030`) | `RKHS` / `RKHS.IsPsdKernel`, `prop_feature_map`, `symm_posSemidef_iff_gram_posSemidef` | Uses `Mathlib` `RKHS` and `PaperLib` vector-valued RKHS representers |
| Vector RKHS representer | Appendix A.1 (Lemma A.2, Proposition A.3, `L1042–L1066`) | `lem_representer_G`, `prop_representer_G`, `prop_representer_G_sq`, `fin_representer_G_iff` | Proved for both unsquared and squared norms |
| Derivative reproducing property & representer | Appendix A.2 (Proposition A.4, Lemma A.5, Proposition A.6, Proposition A.7, Lemma A.8, `L1104–L1254`) | `prop_partial_reproducing`, `lem_representer_H`, `prop_representer_H`, `prop_partial_Gram`, `lem_representer_H_norm`, `fin_representer_H_iff` | Holds for every `C²` scalar RKHS on `ℝⁿ` |
| Nonnegative operator representer & trace convexity | Appendix A.3 (Lemma A.9, Proposition A.10, Lemma A.11, trace-convexity remark, `L1293–L1399`) | `disproof_lem_representer_F_norm_eq`, `representer_F_lemma`, `prop_representer_F`, `representer_F_eval`, `lem_representer_F_norm`, `rem_tr_convex` | Repaired `≤` norm contraction in Lemma A.9 (see [Formalization Notes](#formalization-notes) §1) |
| Main representer theorem & finite reduction | §4 (Theorem 1, Corollary 2, Remarks 2–3, `L305–L422`) | `thm_representer_main`, `cor_representer`, `thm_representer_main_out`, `cor_representer_out`, `disproof_rem_passivity_bddBelow`, `disproof_rem_passivity_minimizer_bddBelow`, `passive_of_bddBelow_derivBlockOp` | Passivity remark (Remark 3) repaired under two-sided derivative section bounds (see [Formalization Notes](#formalization-notes) §4) |
| Biaffine LMI & subproblem reformulation | §5.1–§5.2 (Remark 4, Algorithm 1, Remark 5, `L432–L603`) | `disproof_lmi_schur_without_p_nonneg`, `lmi_constraint_iff`, `isMinOn_finCost_iff_feasibleSet`, `subproblem_lmi_equivalence`, `existsUnique_isMinOn_subproblemSet_of_posDef`, `disproof_strict_feasibility_without_sq`, `strict_feasible_iff_posDef`, `strictly_feasible_initTheta`, `outLmi_constraint_iff` | Missing `0 ≤ p_i` and `(p_i⁰)²` guards disproved and repaired (see [Formalization Notes](#formalization-notes) §§2–3) |
| Convergence analysis & singular Gram reduction | §5.3 (Lemmas 3–6, Theorem 7, Remark 6, `L605–L777`) | `lem_monotone_mem_subproblemSet_self`, `lem_monotone_quadratic_growth`, `lem_bar_vartheta`, `lem_dense`, `lem_continuous_algMap`, `algMap_eq_self_iff_isKKTStationary`, `thm_convergence`, `subspace_reduction_gram` | Proved via Meyer's monotone fixed-point theorem and semidefinite KKT optimality under Slater's condition |
| RLC circuit, Gaussian kernel, structured variant & non-vacuity | §6 (`L779–L968`) | `rlc_isReformulatedPHSystem`, `disproof_posExpGaussianKernel_not_psd`, `gaussian_kernel_repaired_valid`, `thm_representer_structured`, `nonvacuity_representer_and_convergence` | Gaussian exponent sign disproved & repaired ([Formalization Notes](#formalization-notes) §5); joint `N = 2, n = 2` non-vacuity proved |
