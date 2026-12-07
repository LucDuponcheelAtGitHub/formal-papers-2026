# Spectral Superposition: A Theory of Feature Geometry (`arXiv:2602.02224v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Georgi Ivanov, Narmeen Oozeer, Shivam Raval,
Tasana Pejovic, Shriyash Upadhyay, and Amir Abdullah**, *Spectral Superposition: A Theory of
Feature Geometry* (`arXiv:2602.02224v1`, 2026).

## Source & Attribution

- **Title**: *Spectral Superposition: A Theory of Feature Geometry*
- **Author(s)**: Georgi Ivanov, Narmeen Oozeer, Shivam Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah
- **Copyright**: Copyright © 2026 Georgi Ivanov, Narmeen Oozeer, Shivam Raval, Tasana Pejovic, Shriyash Upadhyay, Amir Abdullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02224 (`arXiv:2602.02224v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2602.02224v1` across Sections 2–4 and Appendices A, B, and F (Gradient Flow; listed as
Appendix D in the manuscript's manual appendix table of contents) are formalized inside
`namespace Papers.arxiv_2602_02224` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Empirical parameter-sweep plots and literature discussions in Section 4 (3,200-run
sweeps) and the remaining commentary/empirical appendices (HT-SR and Anderson localization
commentary, non-uniform sparsity plots, related work, and jump/volatility plots) contain no
additional mathematical theorems beyond the formalized static, perturbative, and dynamical
statements. Three statement discrepancies identified during formalization are documented with
compiling counterexamples and repaired theorems under `## Formalization Notes` below.

## Formalization Notes

1. **Dual Eigenmatrix Row Identity $D_{(0,i)}$ and Column-Orthogonality Index in Lemma A.6**
   (Appendix A.2, `paper_components/7_appendix.tex:100,103`, `arXiv:2602.02224v1`):
   - In Part (i), the printed display $D_{(0,i)} = a_i$ equates the $0$-th row of $D = C^{-1}$ with
     the valency $a_i$ of the $i$-th associate class. Because $S_0 = |\Omega|^{-1} J = \sum_i |\Omega|^{-1} A_i$
     and $\{A_i\}$ is a basis of the Bose–Mesner algebra, the $0$-th row of $D$ is constant and
     equal to $D_{(0,i)} = |\Omega|^{-1}$ for every $i \in \mathcal{K}$ (consistent with the
     paper's Section 2.1 calculation $D = \frac{1}{3}\begin{bsmallmatrix} 1 & 1 \\ 2 & -1 \end{bsmallmatrix}$
     at `paper_components/2_warm_up.tex:61-63` and $D' = \frac{1}{2}\begin{bsmallmatrix} 1 & 1 \\ 1 & -1 \end{bsmallmatrix}$
     at `paper_components/7_appendix.tex:146`).
   - In Part (iii), the printed identity $\sum_{i \in \mathcal{K}} a_i^{-1} C_{(i,e)} C_{(i,f)} = \delta_{ij} |\Omega| / d_e$
     has an unbound index $j$ on the left-hand side; the intended Kronecker symbol on stratum
     indices $e, f \in \mathcal{E}$ is $\delta_{ef}$.
   - **Counterexample**: `Papers.arxiv_2602_02224.lemma_characters_D0_counterexample`
     (`Papers/arxiv_2602_02224/OrbitScheme.lean`), on the equilateral-triangle scheme
     ($\Omega = \mathrm{Fin}\,3$, $A_0 = I_3$, $A_1 = J_3 - I_3$, valencies $a_0 = 1$, $a_1 = 2$,
     character matrix $C = \begin{bsmallmatrix} 1 & 1 \\ 2 & -1 \end{bsmallmatrix}$), where any right
     inverse $D$ satisfying $C D = I_2$ has $D_{(0,0)} = 1/3 \neq a_0$ and $D_{(0,1)} = 1/3 \neq a_1$.
   - **Repaired theorems**: `Papers.arxiv_2602_02224.schemeDualMatrix_e₀` ($D_{(e_0, i)} = |\Omega|^{-1}$)
     and `Papers.arxiv_2602_02224.schemeCharMatrix_orthogonality_col`
     ($\sum_i a_i^{-1} C_{(i,e)} C_{(i,f)} = \delta_{ef} |\Omega| / d_e$).

2. **Denominator Sign in Spectral Mass Transport (Corollary 16 / Theorem 21 [parenthetically "(Corollary 9)"] and Corollary 14 / Theorem 19 [parenthetically "(Corollary 7)"])**
   (Appendix F, `paper_components/7_appendix.tex:1163,1172,1389,1411`, `arXiv:2602.02224v1`):
   - In the proved Theorem 19 (*Projector Dynamics*, parenthetically labeled "(Corollary 7)" by the
     authors; `paper_components/7_appendix.tex:1302-1341`), substituting $\dot M = -(M\Phi + \Phi M)$
     and $S_{\lambda_e} = \sum_{f \neq e} (\lambda_f - \lambda_e)^{-1} E_f$ into Kato's
     eigenprojection drift formula gives
     $$\dot E_e = \sum_{f \neq e} \frac{\lambda_e + \lambda_f}{\lambda_f - \lambda_e} (E_e \Phi E_f + E_f \Phi E_e).$$
     In the summary display of Corollary 14 (*Projector Dynamics*; `paper_components/7_appendix.tex:1163`,
     which also duplicates $E_e \Phi E_f$ in place of $E_f \Phi E_e$) and in Corollary 16 / Theorem 21
     (*Per-Feature Spectral Mass Transport*, parenthetically labeled "(Corollary 9)";
     `paper_components/7_appendix.tex:1172,1389,1411`), the denominator is written with the opposite
     sign $\lambda_e - \lambda_f$, reversing the sign of $\dot q_{i,e} = (\dot E_e)_{ii}$.
   - **Counterexample**: `Papers.arxiv_2602_02224.corollary9_denominator_sign_counterexample`
     (`Papers/arxiv_2602_02224/KatoPerturbation.lean`), on the full-rank weight matrix
     $W_0 = \frac{1}{2}\begin{bsmallmatrix} \sqrt{3}+1 & \sqrt{3}-1 \\ \sqrt{3}-1 & \sqrt{3}+1 \end{bsmallmatrix}$
     with Gram matrix $M_0 = W_0^\top W_0 = \begin{bsmallmatrix} 2 & 1 \\ 1 & 2 \end{bsmallmatrix}$
     driven by the active-ReLU autoencoder MSE gradient kernel
     $\Phi = \begin{bsmallmatrix} 2 & 1 \\ 1 & 0 \end{bsmallmatrix}$ at $x = (1, 0)^\top$,
     $I = (1, 1)$, $b = (0, 0)$, where $\dot q_{0, 3}(0) = -2$ whereas the $\lambda_e - \lambda_f$
     expression evaluates to $+2$.
   - **Repaired theorems**: `Papers.arxiv_2602_02224.hasDerivAt_groupSpectralProj_gramFlow` and
     `Papers.arxiv_2602_02224.hasDerivAt_spectralMass_gramFlow`, proving
     $\dot q_{i,e}(t_0) = \sum_{f \neq e} 2 \frac{\lambda_e + \lambda_f}{\lambda_f - \lambda_e} (E_e \Phi E_f)_{ii}$.

3. **Symmetry Hypothesis for Tight Frames under Uniform Sparsity in Corollary 17 / Theorem 22 (parenthetically "(Corollary 10)")**
   (Appendix F, `paper_components/7_appendix.tex:1175-1176,1560-1585`, `arXiv:2602.02224v1`):
   - The first statement of Corollary 17 / Theorem 22 (parenthetically labeled "(Corollary 10)")—that
     $[E_e, \Phi] = 0$ for all $e$ implies $\dot E_e = 0$ and $\dot q_{i,e} = 0$—holds
     unconditionally (`Papers.arxiv_2602_02224.commute_spectralProj_imp_zero_drift`).
   - The second statement asserts that tight-frame geometries under uniform sparsity satisfy
     $[E_e, \Phi] = 0$. As reflected in the proof (`paper_components/7_appendix.tex:1576-1584`),
     this requires $M$ and $\Phi$ to belong to a common **commutative** permutation centralizer
     algebra $\mathcal{A}_\Gamma$ (such as the Bose–Mesner algebra of a symmetric association scheme)
     under a $\Gamma$-invariant loss; an arbitrary unit-norm tight frame need not admit a transitive
     coordinate-permutation symmetry with commutative centralizer (and signed orthogonal
     transformations do not preserve the nonnegative uniform-sparsity ReLU objective).
   - **Counterexample**: `Papers.arxiv_2602_02224.corollary10_tightFrame_noncommute_counterexample`
     (`Papers/arxiv_2602_02224/GradientFlow.lean`), on the unit-column $3$-tight frame
     $W = \begin{bmatrix} 1 & 1 & -1 \end{bmatrix} \in \mathbb{R}^{1 \times 3}$ under the
     uniform-sparsity ReLU objective at $S = 0$ ($x_0, x_1, x_2 \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}(0, 1)$,
     $I = (1, 1, 1)$, $b = 0$), where $[E_3, \Phi(M_0)] \neq 0$.
   - **Repaired theorems**: `Papers.arxiv_2602_02224.expectedReluLoss_conj_permMat`,
     `Papers.arxiv_2602_02224.frobeniusGrad_mem_orbitCentralizer`, and
     `Papers.arxiv_2602_02224.commute_spectralProj_of_comm_orbitCentralizer` (which together with
     `Papers.arxiv_2602_02224.commute_spectralProj_imp_zero_drift` prove spectral fixed-point
     stability for all symmetric Bose–Mesner schemes, regular simplices, and dihedral polygons).

## Shared Mathematical Foundations

The formalization states its definitions and theorems directly on canonical upstream carriers:

- **Frames & Column Geometry**: `Matrix.frameCol`, `Matrix.IsTightFrameMatrix`
  (`PaperLib.Analysis.EquiangularTightFrame.Basic`), `InnerProductSpace.IsTightFrame`
  (`PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame`), and `TauCeti.frameOperator`
  (`TauCeti.Analysis.InnerProductSpace.Frame`).
- **Functional Calculus, Pseudoinverses & Fractional Powers**: `cfc`,
  `Matrix.hermitianPseudoInverse`, `Matrix.hermitianRangeProj`
  (`PaperLib.Analysis.Matrix.SpectralPseudoinverse`), `Matrix.posSemidefRpow`
  (`PaperLib.Analysis.Matrix.FractionalPower`), `Matrix.IsReducedResolvent`
  (`PaperLib.Analysis.Matrix.DegeneratePerturbation`), and `Matrix.spectralFun` /
  `Matrix.daleckiiKreinCLM` (`PaperLib.Analysis.Matrix.SpectralFunction`).
- **Association Schemes & Bose–Mesner Algebras**: `IsAssociationScheme`,
  `IsSymmAssociationScheme`, `AssociationScheme.firstEigenmatrix`,
  `AssociationScheme.secondEigenmatrix`, and `AssociationScheme.isSymmAssociationScheme_of_real`
  (`PaperLib.Combinatorics.AssociationScheme.{Defs,BoseMesner,Eigenmatrix,CoherentAlgebra}`).
- **Spectral Probability Measures, $L^2(\mu)$, Frobenius Calculus & ODEs**:
  `MeasureTheory.Measure`, `MeasureTheory.Measure.dirac`, `MeasureTheory.Lp`,
  `ProbabilityTheory.variance`, `Matrix.frobeniusInnerProductSpace`
  (`TauCeti.Analysis.Matrix.Frobenius`), and Gronwall's inequality (`Mathlib.Analysis.ODE.Gronwall`).

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2602.02224v1`) | Lean Module | Principal Formalized Results |
| :--- | :--- | :--- |
| Section 2.2, Appendix A.1 (Lemma A.1), Appendix B (Lemma B.1) | `Papers/arxiv_2602_02224/Basic.lean` | `permMat`, `inv_permMat`, `gramMatrix`, `frameMatrix`, `gramMatrix_mul_permMat`, `frameMatrix_mul_permMat`, `spectralProj`, `sum_spectralProj`, `eq_sum_smul_spectralProj`, `toEuclideanLin_spectralProj_zero` |
| Section 3, Appendix B (Lemmas B.2–B.4, B.9–B.10) | `Papers/arxiv_2602_02224/SpectralBridge.lean` | `ker_frameMatrix_eq_ker_transpose`, `ker_gramMatrix_eq_ker`, `inducedFrameProj`, `frameMatrix_eq_sum_inducedFrameProj`, `range_inducedFrameProj_eq_map_range`, `finrank_range_inducedFrameProj_eq`, `isCompl_iSup_range_inducedFrameProj_ker_transpose`, `inducedFrameProj_eq_spectralProj_frameMatrix`, `featureDim_eq_gram_sq_div`, `featureDim_eq_norm_sq_div_rayleighQuotient` |
| Section 2.1, Appendix A.1–A.4 (Lemmas A.2–A.8), Appendix B (Corollary 6) | `Papers/arxiv_2602_02224/OrbitScheme.lean` | `orbitCentralizer`, `mem_orbitCentralizer_iff_const_on_orbits`, `orbitalBasis`, `orbitalMatrix_mul_eq_sum`, `IsRealSymmAssociationScheme`, `schemeCharMatrix`, `schemeDualMatrix`, `scheme_reciprocity`, `lemma_characters_D0_counterexample`, `simplexGramMatrix_eq_smul_simplexStratumProj`, `warmupWeightMatrix`, `digon_scheme_and_gram`, `frameMatrix_warmupWeightMatrix`, `featureDim_of_isTightFrame` |
| Section 3, Appendix B (Lemmas B.11–B.16, Corollary 7) | `Papers/arxiv_2602_02224/SpectralMeasure.lean` | `featureSpectralMeasure`, `isProbabilityMeasure_featureSpectralMeasure`, `spectralWeight_eq_gram_proj_diag`, `integral_pow_featureSpectralMeasure`, `integral_inv_featureSpectralMeasure`, `rayleighQuotient_eq_integral`, `hasDerivAt_dynamic_rayleigh`, `cyclicSubspace_eq_span_spectralProj`, `sq_inner_hermitianRangeProj_le`, `sq_inner_hermitianRangeProj_eq_iff`, `atomicL2Equiv`, `sq_abs_inner_Lp_eq_iff_ae_eq`, `cyclicIsometry` |
| Appendix B (Lemmas B.5–B.8), Appendix F (Gradient Flow: Corollaries 14–16 / Theorems 19–21, parenthetically "(Corollaries 7–9)") | `Papers/arxiv_2602_02224/KatoPerturbation.lean` | `katoCoeff`, `hasFPowerSeriesAt_katoPowerSeries`, `reducedResolvent`, `isReducedResolvent_neg_reducedResolvent`, `groupSpectralProj`, `hasDerivAt_groupSpectralProj`, `hasDerivAt_groupMeanEigenvalue`, `hasDerivAt_groupSpectralProj_gramFlow`, `hasDerivAt_groupMeanEigenvalue_gramFlow`, `hasDerivAt_spectralMass_gramFlow`, `corollary9_denominator_sign_counterexample` |
| Section 4 (Theorems 1, 3, 4; Corollaries 2, 5), Appendix B (Theorems 8–12) | `Papers/arxiv_2602_02224/Localization.lean` | `leverageScore`, `relativeSlack`, `sum_leverageScore_eq_rank`, `featureDim_eq_leverageScore_iff`, `rank_sub_sum_featureDim_eq`, `spectral_localization`, `projective_linearity`, `decomposition_into_tight_frames`, `spectral_identification_of_geometry`, `simplex_identification_of_unit_norm`, `delocalized_tail_mass_bound`, `eigenvector_residual_eq_spectralVariance`, `kantorovich_band_bound`, `near_saturation_taxonomy`, `warmupWeightMatrix_joint_nonvacuity` |
| Appendix F (Gradient Flow: Theorem 13 / Theorem 18 [parenthetically "(Theorem 6)"], Corollary 17 / Theorem 22 [parenthetically "(Corollary 10)"], and equivariance / commutant-algebra / stability lemmas) | `Papers/arxiv_2602_02224/GradientFlow.lean` | `HasFrobeniusGradAt`, `gramFlow_of_weightGradientFlow`, `hasFrobeniusGradAt_discreteReluLoss`, `orbital_gramFlow_coeff_ode`, `scheme_gramFlow_coeff_ode`, `frobeniusGrad_conj_permMat`, `frobeniusGrad_mem_orbitCentralizer`, `orbitCentralizer_invariant_of_gramFlow`, `commute_spectralProj_imp_zero_drift`, `commute_spectralProj_of_comm_orbitCentralizer`, `expectedReluLoss_conj_permMat`, `corollary10_tightFrame_noncommute_counterexample` |

## Verification

Build and check the umbrella module from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2602_02224
```
