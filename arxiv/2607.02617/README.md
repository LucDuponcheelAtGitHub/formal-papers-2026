# Formalization of `arXiv:2607.02617v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Operator-theoretic approach to the partial integration of randomly coupled phase oscillators* (`arXiv:2607.02617v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all declarations scoped inside `namespace Papers.arxiv_2607_02617`.

## Formalization Notes

This file logs mathematical discrepancies identified in the compiled LaTeX source `paper_partial_integration.tex` of Vincent Thibeault, Benjamin Claveau, Antoine Allard, and Patrick Desrosiers, *Operator-theoretic approach to the partial integration of randomly coupled phase oscillators* (`arXiv:2607.02617v1`), together with the formal counterexamples (`Papers/arxiv-2607.02617/ErrataCounterexamples.lean`) and adjusted formulations proved under standard Lean axioms.

### 1. Inline Witt operator exponent (`paper_partial_integration.tex:220`)

- **Compiled statement**: Following Eq. (4), the paper defines the vector of Witt operators as $\bm{L}_n = (z_1^{n-1}\partial_1\;\cdots\;z_N^{n-1}\partial_N)^\top$ with exponent $n - 1$.
- **Note**: Substituting $n = -1$ and $n = 1$ with exponent $n - 1$ gives $z_j^{-2}\partial_j$ and $z_j^0\partial_j$, producing $\dot{z}_j = p_j(\bm{z}) z_j^{-2} - \overline{p_j(\bm{z})}$ rather than Eq. (2) ($\dot{z}_j = p_j(\bm{z}) - \overline{p_j(\bm{z})} z_j^2$).
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_witt_exponent` evaluates both operators on the $N = 1$ Kuramoto network with $\omega_1 = -2$, $W = 0$, $z_1 = i$, $f(u) = u_0$: the true Koopman generator gives $2 = \dot{z}_1$, whereas the literal exponent $n - 1$ gives $-2 \neq 2$.
- **Formalization**: Use the standard Witt exponent $\bm{L}_n = (z_1^{n+1}\partial_1\;\cdots\;z_N^{n+1}\partial_N)^\top$ (`wittCoordOp` in `Defs.lean`), which matches the rest of the paper (e.g., Eq. (9) and SI Section SIII).

### 2. Witt algebra commutator sign (`paper_partial_integration.tex:512`)

- **Compiled statement**: Section III.B states $[L_n^\gamma, L_m^\gamma] = (n - m) L_{n+m}^\gamma$ for $L_n^\gamma = \sum_{j \in \mathcal{C}_\gamma} z_j^{n+1} \partial_j$.
- **Note**: For differential operators $L_n = \sum_j z_j^{n+1} \partial_j$ (and likewise for the paper's $2 \times 2$ matrix representation $L_{-1}, L_0, L_1$ in SI Section SII, lines 815-824), the commutator is $[L_n, L_m] = (m - n) L_{n+m}$, the opposite sign.
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_witt_commutator_sign` evaluates $[L_{-1}, L_0](f)(1)$ on $f(u) = u_0^2$: the commutator equals $+2 = +L_{-1}(f)(1)$, whereas $(-1 - 0) L_{-1}(f)(1) = -2 \neq 2$.
- **Formalization**: `wittSubsetOp_comm` and `sl2Mat_comm_*` in `MatoneFormula.lean` prove $[L_n^S, L_m^S] = (m - n) L_{n+m}^S$ for all $C^2$ observables and the corresponding matrix identities.

### 3. Sign in Matone's `SL_2(ℂ)` / `PSU(1, 1)` exponential formula (`paper_partial_integration.tex:516, 812, 869`)

- **Compiled statement**: Eq. (26), SI Section SII (line 812), and Eq. (S11) write
  $$\exp(a L_{-1})\exp(b L_0)\exp(c L_1) = \exp\!\left\{ \nu(u)\bigl[V L_{-1} + (U - \bar{U}) L_0 - \bar{V} L_1\bigr] \right\}$$
  for $\gamma = \begin{pmatrix} U & V \\ \bar{V} & \bar{U} \end{pmatrix} \in \mathrm{SU}(1, 1)$ with $a = -V/\bar{U}$, $b = 2\ln\bar{U}$, $c = \bar{V}/\bar{U}$, and $\nu(x) = \frac{1}{2\sqrt{x^2-1}}\ln\!\left(\frac{x+\sqrt{x^2-1}}{x-\sqrt{x^2-1}}\right) > 0$.
- **Note**: With the paper's matrix basis $L_{-1} = \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix}$, $L_0 = \begin{pmatrix} -1/2 & 0 \\ 0 & 1/2 \end{pmatrix}$, $L_1 = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$, the Gauss product $\exp(a L_{-1})\exp(b L_0)\exp(c L_1)$ equals $\gamma$, whereas $\exp(+\nu M)$ equals $\gamma^{-1}$, which differs from both $\pm \gamma$ in $\mathrm{SL}_2(\mathbb{C})$ and represents a distinct coset in $\mathrm{PSU}(1, 1)$. (Remark 2 at line 872 notes a sign discrepancy with Matone's Eq. (4.7) and attributes it to Matone, when in fact Matone's sign is the consistent one for this matrix basis.)
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_matone_sign` takes $U = \sqrt{2}$, $V = 1$ ($\gamma \in \mathrm{SU}(1, 1)$) and proves that $\exp(-\nu(u) M) = \gamma$ while $\exp(+\nu(u) M) = \begin{pmatrix} \sqrt{2} & -1 \\ -1 & \sqrt{2} \end{pmatrix} = \gamma^{-1}$, which equals neither $\gamma$ nor $-\gamma$ and defines a distinct element of $\mathrm{PSU}(1, 1)$.
- **Formalization**: `matone_exp_sl2` and `matone_exp_su11` in `MatoneFormula.lean` prove the exact identity with the negated exponent $\exp(-\nu M) = \gamma$ (and `matone_exp_sl2_unnegated_eq_inv` proves $\exp(+\nu M) = \gamma^{-1}$).

### 4. Missing factor in the Watanabe-Strogatz time derivative (`paper_partial_integration.tex:557`)

- **Compiled statement**: Eq. (30) states
  $$\dot{z}_j = \frac{\dot{Z}_\gamma + \dot{Z}_\gamma \bar{Z}_\gamma - Z_\gamma \dot{\bar{Z}}_\gamma + i(1 - |Z_\gamma|^2)\dot{\varphi}_\gamma e^{i\varphi_\gamma} w_j - \dot{\bar{Z}}_\gamma e^{2i\varphi_\gamma} w_j^2}{1 + 2\bar{Z}_\gamma e^{i\varphi_\gamma} w_j + \bar{Z}_\gamma^2 e^{2i\varphi_\gamma} w_j^2}.$$
- **Note**: Differentiating $z_j = (e^{i\varphi_\gamma} w_j + Z_\gamma)/(1 + \bar{Z}_\gamma e^{i\varphi_\gamma} w_j)$ yields $(\dot{Z}_\gamma \bar{Z}_\gamma - Z_\gamma \dot{\bar{Z}}_\gamma) e^{i\varphi_\gamma} w_j$ in the numerator; the paper omits the factor $e^{i\varphi_\gamma} w_j$.
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_ws_derivative_factor` evaluates $Z(t) = \frac{1}{2} + i t$, $\zeta = 1$, $w = -1$ at $t = 0$: the true derivative is $4i$, whereas Eq. (30) evaluates to $12i \neq 4i$.
- **Formalization**: `hasDerivWithinAt_wsMap` in `CrossRatioIntegration.lean` proves the exact derivative with $(\dot{Z}_\gamma \bar{Z}_\gamma - Z_\gamma \dot{\bar{Z}}_\gamma) \zeta_\gamma w_j$, from which Eq. (32) and the reduced ODEs for $\dot{Z}_\gamma, \dot{\zeta}_\gamma$ follow without change.

### 5. Exponent sign in the inverse Watanabe-Strogatz map (`paper_partial_integration.tex:561`)

- **Compiled statement**: Eq. (31) writes $w_j = e^{i\varphi_\gamma} \frac{z_j - Z_\gamma}{1 - \bar{Z}_\gamma z_j}$.
- **Note**: Solving $z_j = (e^{i\varphi_\gamma} w_j + Z_\gamma)/(1 + \bar{Z}_\gamma e^{i\varphi_\gamma} w_j)$ for $w_j$ yields $e^{-i\varphi_\gamma}$ (i.e. $\bar{\zeta}_\gamma$), not $e^{i\varphi_\gamma}$.
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_ws_inv_sign` evaluates $Z = 0$, $\varphi = \pi/2$ ($\zeta = i$), $w = 1$, $z = M_{Z,\zeta}(w) = i$: the repaired inverse gives $1 = w$, whereas Eq. (31) gives $i \cdot i = -1 \neq 1$.
- **Formalization**: `wsInvMap` (`Defs.lean`), `wsInvMap_wsMap`, and `wsMap_wsInvMap` (`CrossRatioIntegration.lean`) use $\bar{\zeta}_\gamma (z_j - Z_\gamma)/(1 - \bar{Z}_\gamma z_j)$ and establish a two-sided inverse on the closed unit disk.

### 6. Principal-branch failure of the hyperbolic constraint `ν(X)` (`paper_partial_integration.tex:527, 1095, 1109-1117`)

- **Compiled statement**: Section III.B (line 527) and SI Section SIII (lines 1095-1117, Fig. S1) claim that for all $R_\gamma(t) = |B_\gamma(t)|$ and $Y_\gamma(t) \in \mathbb{R}$, the principal branch $\nu(X)$ satisfies $(X^2 - 1)\nu(X)^2 + Y_\gamma^2 - R_\gamma^2 = 0$ via $X = \pm\cosh(\sqrt{R_\gamma^2 - Y_\gamma^2})$ (or $\pm\cos(\sqrt{Y_\gamma^2 - R_\gamma^2})$ when $R_\gamma^2 < Y_\gamma^2$).
- **Note**: On the odd $k = 0$ principal branch plotted in Fig. S1, $\nu(-x) = -\nu(x)$ ($x \neq 0$) and $\nu(x) \neq 0$ everywhere, so $-(\pi/2)^2 \leq (x^2 - 1)\nu(x)^2$ for every $x \in \mathbb{R}$ (`matoneNu_constraint_ge_neg_pi_div_two_sq`, whence $-\pi^2 < (x^2 - 1)\nu(x)^2$ in `matoneNu_constraint_gt_neg_pi_sq`); even on the unwrapped elliptic continuation $\nu_{\mathrm{ell}}(x) = \arccos(x)/\sqrt{1 - x^2}$ on $(-1, 1)$, $-\pi^2 < (x^2 - 1)\nu_{\mathrm{ell}}(x)^2$ (`matoneNuElliptic_constraint_gt_neg_pi_sq`). Consequently, no real $X$ solves the principal-branch constraint whenever $Y^2 - |B|^2 > (\pi/2)^2$ (nor the unwrapped constraint when $Y^2 - |B|^2 \geq \pi^2$).
- **Counterexample**: `Papers.arxiv_2607_02617.erratum_matone_nu_principal_branch` takes $B = 0$, $Y = 3\pi/2$: $X_0 = \cos(3\pi/2) = 0$ gives $(X_0^2 - 1)\nu(X_0)^2 + Y^2 - |B|^2 = 2\pi^2 \neq 0$, and in fact $\forall X \in \mathbb{R},\; (X^2 - 1)\nu(X)^2 + Y^2 - |B|^2 \neq 0$.
- **Formalization**: In `MatoneFormula.lean`, `matoneNu_hyperbolic_inversion`, `matoneNu_elliptic_inversion`, and `matoneNuElliptic_inversion` prove the sharp domains ($Y^2 \leq |B|^2$, $0 < Y^2 - |B|^2 < (\pi/2)^2$ for the $k = 0$ principal branch, and $0 < Y^2 - |B|^2 < \pi^2$ for the unwrapped elliptic branch), while `su11ExpCoords_norm_sq_sub` and `exp_neg_su11LieElem_eq_su11ExpCoords` parametrize $\exp(-\mathcal{L}_\gamma)$ globally for **all** $(B, Y) \in \mathbb{C} \times \mathbb{R}$ via the entire analytic functions $\cosh(\sqrt{\Delta})$ / $\cos(\sqrt{-\Delta})$ and $\operatorname{sinhc}$ / $\operatorname{sinc}$ without any branch cut.

## Source & Attribution

- **Title**: *Operator-theoretic approach to the partial integration of randomly coupled phase oscillators*
- **Author(s)**: Vincent Thibeault, Benjamin Claveau, Antoine Allard, Patrick Desrosiers
- **Copyright**: Copyright © 2026 Vincent Thibeault, Benjamin Claveau, Antoine Allard, Patrick Desrosiers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02617 (`arXiv:2607.02617v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical results from the main text (Sections I–III, Tables I–II) and Supplementary Information (Sections SI–SIV, Lemmas S1–S2, Remarks S1–S2, and Examples 1–2) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `megatheorem`s. Six minor compiled-source sign/factor/branch discrepancies are documented in `## Formalization Notes`, proved false on genuine carriers in `ErrataCounterexamples.lean`, and amended so that all downstream results—including the operator-theoretic Watanabe-Strogatz derivation and the full bidirectional Table II partial integration reduction—hold in full generality. Numerical simulation plots (Fig. 1) are outside mathematical proof scope; the analytical figures (Fig. 2 procedure summary and Fig. S1 principal branch of $\nu(X)$) are formalized directly.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2607.02617.lean` | Root umbrella | Re-exports all 12 modules |
| `Defs.lean` | Secs. I–III | `KuramotoGraph`, `interactionMatrix`, `kuramotoPhaseVec`, `kuramotoComplexVec`, `koopmanGen`, `wittCoordOp`, `phaseMonomial`, `oscillatorCrossRatio`, `VertexMotifPartition`, `IsMonomialMotif`, `IsCrossRatioMotif`, `diskAut`, `wsMap`, `wsInvMap` |
| `ModularGraph.lean` | Table I & Table II | `ModularKuramotoGraph`, `symmBlockS`, `skewLagKappa`, `crossCouplingA`, `effectiveFreq`, `consecMonomialExp`, `reducedCouplingF`, `reducedCouplingG` |
| `RiccatiCorrespondence.lean` | SI Sec. SI (Lemmas S1–S2, Remark S1) | `kuramotoPhase_to_complex_ivp`, `exists_kuramotoPhase_of_complex_ivp`, `exists_unique_kuramotoComplex_ivp`, `riccati_correspondence_nonautonomous`, `riccatiKoopmanGen_eq_along_trajectory`, `riccati_no_correspondence_of_mismatch` |
| `PartiallyIntegrableModel.lean` | Secs. II.A–II.B | `exists_monomialEigenfunction_iff_isMonomialMotif`, `rowSymmetrizable_iff_support_and_cycle`, `conserved_oscillatorCrossRatio_iff_isCrossRatioQuadruple`, `wittSubsetOp_*_oscillatorCrossRatio` |
| `ModularDynamics.lean` | Sec. II.C, Table I, SI Sec. SIII.1 | `RandomModularKuramotoEnsemble`, `prob_integrable_eq_one`, `kuramotoComplexVec_of_mem_monomialPart`, `kuramotoComplexVec_of_mem_crossRatioPart`, `koopmanGen_eq_split` |
| `MonomialIntegration.lean` | Sec. III.A | `finrank_monomialFreqVec_orthogonal`, `linearIndependent_consecMonomialExp`, `det_monomialCoordMatrix`, `inv_monomialCoordMatrix`, `monomial_phase_reduction_forward`, `monomial_phase_reduction_converse`, `monomial_complex_reduction_forward`, `monomial_complex_reduction_converse`, `ae_isUnit_det_monomialCoordMatrix` |
| `MatoneFormula.lean` | SI Sec. SII, Sec. III.B, SI Sec. SIII.2–4 | `sl2Mat_comm_*`, `wittSubsetOp_comm`, `magnus_first_term_eq`, `magnus_second_term_eq`, `magnusThirdTerm_mem_su11LieSubspace`, `su11Subgroup`, `center_su11Subgroup_eq`, `diskAut_eq_unitDiscStandardAutomorphismEquiv`, `matone_exp_sl2`, `matone_exp_su11`, `matoneNu_hyperbolic_inversion`, `matoneNu_elliptic_inversion`, `exp_neg_su11LieElem_eq_su11ExpCoords`, `koopman_motif_precomp_flow`, `diskAut_halfAngle_eq_wsMap`, `ws_real_tan_half_eq` |
| `CrossRatioIntegration.lean` | Sec. III.C | `wsInvMap_wsMap`, `wsMap_wsInvMap`, `hasDerivWithinAt_wsMap`, `hasDerivWithinAt_wsMap_riccati_form`, `ws_dae_iff_reduced_ode`, `norm_ws_reduced_trapping`, `ws_ivp_unique_on_Icc`, `ws_reduced_system_trapping` |
| `TableIIReduction.lean` | Sec. III.C, Table II | `table2_reduction_crossRatioOnly_forward`, `table2_reduction_crossRatioOnly_converse`, `table2_reduction_forward`, `table2_monomial_forward_from_complex`, `table2_reduction_converse` |
| `DimensionAndIndependence.lean` | Sec. III.C (`N = n + q`, independence) | `origDim_eq_card`, `reducedDim_eq_sum_sub_one`, `card_eq_reducedDim_add_numConstantsOfMotion`, `linearIndependent_invariantGradRow`, `CrossRatioAnchor.free_eq_of_crossRatio_eq`, `table2_joint_intended_domain_nonvacuity` |
| `ExamplesAndErrata.lean` | SI Sec. SIV (Examples 1–2) | `example1_isCrossRatioMotif`, `example1_crossRatio_conserved`, `example1_reduced_dynamics_lift`, `example1_dim_count`, `example2_isCrossRatioMotif_C1`, `example2_isCrossRatioMotif_C2`, `example2_crossRatio_conserved`, `example2_reduced_dynamics_lift`, `example2_dim_count`, `example2_crossRatio_anchored_injective` |
| `ErrataCounterexamples.lean` | Formalization notes (6 items) | `erratum_witt_exponent`, `erratum_witt_commutator_sign`, `erratum_matone_sign`, `erratum_ws_derivative_factor`, `erratum_ws_inv_sign`, `matoneNu_constraint_gt_neg_pi_sq`, `erratum_matone_nu_principal_branch` |

## Upstream Carriers Reused

- `Mathlib.Analysis.Complex.Circle` / `Metric.sphere (0 : ℂ) 1`, `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup`, `Mathlib.Analysis.Normed.Algebra.MatrixExponential`, `Mathlib.Analysis.ODE.{PicardLindelof,ExistUnique,Gronwall}`, `Mathlib.MeasureTheory.Measure.MeasureSpace`
- `TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Basic` (`TauCeti.unitDiscStandardAutomorphismEquiv`)
- `PaperLib.Algebra.Field.CrossRatio` (`Field.crossRatio`)
