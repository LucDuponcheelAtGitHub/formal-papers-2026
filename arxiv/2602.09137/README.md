# Formalization of `arXiv:2602.09137v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document mathematical discrepancies verified in the compiled LaTeX source `PRF2026_channel_wnl_arxiv_final.tex` of Dušan Božić, Anubhav Dwivedi, and Mihailo R. Jovanović, *"From oblique-wave forcing to streak reinforcement: A perturbation-based frequency-response framework"*, `arXiv:2602.09137v3`.

### 1. Missing $k_x$ Factor in Entry $(1,1)$ of $\mathcal{A}_{\mathbf{k}}$ (Eq. `(A1)` and Appendix G, Eq. `(G1)`)

- **Source location**: `PRF2026_channel_wnl_arxiv_final.tex`, Eq. `(A1)` (label `eq.NSveta`, line 1993) and repeated in Appendix G Eq. `(G1)` (label `app.GalilTrEven`, line 2442) of `arXiv:2602.09137v3`.
- **Note**: Entry $(1,1)$ of the Orr–Sommerfeld/Squire operator $\mathcal{A}_{\mathbf{k}}$ is printed as
  $$\Delta_{\mathbf{k}}^{-1}\!\left(\frac{1}{\mathrm{Re}}\Delta_{\mathbf{k}}^2 - \mathrm{i} k_x (U - c)\Delta_{\mathbf{k}} + \mathrm{i} U''\right),$$
  omitting the streamwise wavenumber factor $k_x$ on the final curvature term $+\mathrm{i} k_x U''$. For streamwise-constant modes ($k_x = 0$), the Orr–Sommerfeld operator decouples from the base flow and reduces to $\tfrac{1}{\mathrm{Re}}\Delta_{\mathbf{k}}^{-1}\Delta_{\mathbf{k}}^2$, whereas the printed formula retains a nonzero $\Delta_{\mathbf{k}}^{-1}(\mathrm{i} U'')$ term whenever $U'' \ne 0$.
- **Lean counterexample**: `erratum_osSqAPrinted_fails_kx0_decoupling` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean), instantiated on Poiseuille channel flow $U(y) = 1 - y^2$ ($U'' = -2$), wavenumber $\mathbf{k} = (0, 1)$, and clamped wall-normal test profile $v_0(y) = (1 - y^2)^2 \in H_0^3(-1, 1)$, showing that `osSqAPrinted11` disagrees with the streamwise-constant Orr–Sommerfeld operator `osSqARepaired11` on $[-1, 1]$.
- **Formalized statement**: `osSqARepaired11` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean) (including the factor $k_x$ in $+\mathrm{i} k_x U''$), verified in `osSq_system_equivalence` and `kx0_stream_vorticity_bridge`.

### 2. Wavenumber Component in Entry $(1,3)$ of $\mathcal{B}_{\mathbf{k}}$ (Eq. `(A1)`)

- **Source location**: `PRF2026_channel_wnl_arxiv_final.tex`, Eq. `(A1)` (label `eq.NSveta`, line 2002) of `arXiv:2602.09137v3`.
- **Note**: Entry $(1,3)$ of the forcing input matrix $\mathcal{B}_{\mathbf{k}}$ is printed as $-\mathrm{i} k_x \Delta_{\mathbf{k}}^{-1} \partial_y$ instead of $-\mathrm{i} k_z \Delta_{\mathbf{k}}^{-1} \partial_y$. In the $(v, \eta)$ elimination of the pressure gradient $\nabla_{\mathbf{k}}\varphi = [\mathrm{i} k_x \varphi,\, \partial_y \varphi,\, \mathrm{i} k_z \varphi]^\top$, $\mathcal{B}_{\mathbf{k}}$ must annihilate $\nabla_{\mathbf{k}}\varphi$, which requires the spanwise derivative weight $-\mathrm{i} k_z$ on the third forcing component $d_w$.
- **Lean counterexample**: `erratum_osSqBPrinted_fails_pressure_annihilation` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean), showing at $\mathbf{k} = (1, 2)$ and $\varphi(y) = 1 - y^2 \in H^2(-1, 1)$ that `osSqBPrinted1 (1, 2) (modeGrad (1, 2) φ)` is nonzero on $[-1, 1]$.
- **Formalized statement**: `osSqBRepaired1` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean) (using $-\mathrm{i} k_z \partial_y$), proved to annihilate $\nabla_{\mathbf{k}}\varphi$ for every $\varphi \in H^2(-1, 1)$ in `osSqBRepaired_modeGrad_eq_zero` and verified against the momentum equations in `osSq_system_equivalence`.

### 3. Sign discrepancy in Entry $(1,1)$ of $\mathcal{C}_{\mathbf{k}}$ (Eq. `(A1)`)

- **Source location**: `PRF2026_channel_wnl_arxiv_final.tex`, Eq. `(A1)` (label `eq.NSveta`, line 2012) of `arXiv:2602.09137v3`.
- **Note**: Entry $(1,1)$ of the velocity-reconstruction matrix $\mathcal{C}_{\mathbf{k}}$ is printed as $-\mathrm{i} k_x \partial_y$ rather than $+\mathrm{i} k_x \partial_y$ in
  $$\mathbf{u} = \mathcal{C}_{\mathbf{k}}\begin{bmatrix} v \\ \eta \end{bmatrix}, \qquad u = \frac{1}{k_x^2 + k_z^2}\bigl(\mathrm{i} k_x \partial_y v - \mathrm{i} k_z \eta\bigr).$$
  With the printed minus sign, the reconstructed field $\mathcal{C}_{\mathbf{k}}[v, \eta]^\top$ is in general neither divergence-free ($\nabla_{\mathbf{k}}\cdot\mathbf{u} \ne 0$) nor compatible with the wall-normal vorticity $\eta = \mathrm{i} k_z u - \mathrm{i} k_x w$.
- **Lean counterexamples**: `erratum_osSqCPrinted_fails_divergence` and `erratum_osSqCPrinted_fails_vorticity` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean), evaluating `osSqCPrinted (1, 1) clampedQuartic 0` for $\mathbf{k} = (1, 1)$, $v_0(y) = (1 - y^2)^2 \in H_0^3(-1, 1)$, and $\eta = 0$ at $y = 1/2$, where both `modeDiv` and `modeVorticity` equal $-3/2 \ne 0$.
- **Formalized statement**: `osSqCRepaired` in [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean) (with $+\mathrm{i} k_x \partial_y$), verified divergence-free (`modeDiv_osSqCRepaired`) and an exact inverse to `(v, η)` (`modeVorticity_osSqCRepaired`, `eq_osSqCRepaired_of_modeDiv_zero`).

### 4. Reversed Mode-Gain Inequality Direction Above $2k_z \approx 0.9$ (Appendix I)

- **Source location**: `PRF2026_channel_wnl_arxiv_final.tex`, Appendix I (label `app.Galerkin`, lines 2831–2835) of `arXiv:2602.09137v3`.
- **Note**: Appendix I compares the leading symmetric-input streak-gain estimate $A_1(2k_z)/(\lambda_1(2k_z)\gamma_2(2k_z))$ and antisymmetric-input estimate $B_2(2k_z)/(\lambda_2(2k_z)\gamma_1(2k_z))$, notes that they cross near $2k_z \approx 0.9$, and writes that for $2k_z > 0.9$ one has
  $$\frac{B_2(2k_z)}{\lambda_2(2k_z)\gamma_1(2k_z)} > \frac{A_1(2k_z)}{\lambda_1(2k_z)\gamma_2(2k_z)}.$$
  The inequality direction is reversed relative to the $2k_z \approx 0.9$ threshold: the antisymmetric estimate dominates below the crossover ($2k_z < 0.9$), while the symmetric estimate dominates above it ($2k_z > 0.9$).
- **Lean counterexample**: `erratum_galerkin_gain_ineq_reversed_at_one` in [`GalerkinModel.lean`](Papers/arxiv_2602_09137/GalerkinModel.lean), proving that at $k_z = 1$ ($2k_z = 2 > 0.9$) one has `galerkinAntiModeGain 1 < galerkinSymModeGain 1`.
- **Formalized statement**: `galerkin_gain_antisymmetric_gt_at_tenth` in [`GalerkinModel.lean`](Papers/arxiv_2602_09137/GalerkinModel.lean), proving that below the crossover at $k_z = 1/10$ ($2k_z = 0.2 < 0.9$) one has `galerkinSymModeGain (1 / 10) < galerkinAntiModeGain (1 / 10)`.

### 5. Missing $1 / \sigma_{\mathbf{k},1}(c)$ Factor in Eq. `(31)` (`eq.d4app`, Section 4.1)

- **Source location**: `PRF2026_channel_wnl_arxiv_final.tex`, Section 4.1, Eq. `(31)` (label `eq.d4app`, lines 1530–1539; cf. `eq.uhat-eps1` line 858 and `eq.u3app` line 1525) of `arXiv:2602.09137v3`.
- **Note**: Substituting $\mathbf{u}_{(\pm k_x, k_z)}^{(1)} = \sigma_1 \boldsymbol{\vartheta}_{(\pm k_x, k_z), 1}$ (`eq.uhat-eps1`) and the phase-shifted approximation $\mathbf{u}_{(\pm k_x, k_z)}^{(3)} \approx \boldsymbol{\vartheta}_{(\pm k_x, k_z), 1} \mathrm{e}^{\pm \mathrm{i}\varphi}$ (`eq.u3app`) into $\widetilde{\mathcal{N}}_2(\mathbf{u}_{(k_x,k_z)}^{(1)}, \mathbf{u}_{(-k_x,k_z)}^{(3)}) + \widetilde{\mathcal{N}}_2(\mathbf{u}_{(-k_x,k_z)}^{(1)}, \mathbf{u}_{(k_x,k_z)}^{(3)})$ yields
  $$\frac{2\cos\varphi}{\sigma_1}\,\widetilde{\mathcal{N}}_2\!\left(\mathbf{u}_{(k_x,k_z)}^{(1)}, \mathbf{u}_{(-k_x,k_z)}^{(1)}\right),$$
  whereas Eq. `(31)` (`eq.d4app`) prints $2\widetilde{\mathcal{N}}_2(\mathbf{u}_{(k_x,k_z)}^{(1)}, \mathbf{u}_{(-k_x,k_z)}^{(1)})\cos\varphi$, omitting the $1/\sigma_1$ singular-value normalization factor when $\sigma_1 \ne 1$ (since $\boldsymbol{\vartheta}_1$ is unit-norm while $\mathbf{u}^{(1)} = \sigma_1 \boldsymbol{\vartheta}_1$).
- **Lean counterexample**: `erratum_obliqueThirdOrder_d4_unscaled_fails` in [`ObliqueWaveSymmetry.lean`](Papers/arxiv_2602_09137/ObliqueWaveSymmetry.lean), verified on the divergence-free clamped channel mode $\boldsymbol{\vartheta}_{(\pm 1, 1)}(y) = [\mathrm{i}(1-y^2)^2,\, 0,\, \mp \mathrm{i}(1-y^2)^2]^\top$ at $\sigma_1 = 2$, $\varphi = 0$, and $y = 0$ (where the exact LHS evaluates to $(0, 0, -16\mathrm{i})$ while the unscaled RHS evaluates to $(0, 0, -32\mathrm{i})$).
- **Formalized statement**: `obliqueThirdOrder_d4_phase_cosine` in [`ObliqueWaveSymmetry.lean`](Papers/arxiv_2602_09137/ObliqueWaveSymmetry.lean) (incorporating the exact $2\cos\varphi / \sigma_1$ factor for general $\sigma_1 \ne 0$).

## Source & Attribution

- **Title**: *From oblique-wave forcing to streak reinforcement: A perturbation-based frequency-response framework*
- **Author(s)**: Dušan Božić, Anubhav Dwivedi, Mihailo R. Jovanović
- **Copyright**: Copyright © 2026 Dušan Božić, Anubhav Dwivedi, Mihailo R. Jovanović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09137 (`arXiv:2602.09137v3`); DOI: https://doi.org/10.1103/sgrw-g148; arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2602_09137`
- **Root Module**: [`Papers/arxiv-2602.09137.lean`](Papers/arxiv_2602_09137/Umbrella.lean)

## Scope

This formalization covers the analytical mathematical framework of `arXiv:2602.09137v3` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

- **Formalized**: Channel Poiseuille base flow, Navier–Stokes perturbation recursion, Galilean frame shift, `(v, η)` state-space reduction and `k_x = 0` streamfunction-vorticity bridge, bounded streamwise-constant channel operators (`L_{2k_z}⁻¹`, `S_{2k_z}⁻¹`, `C_{p,2k_z}`, weak `Δ_ξ⁻¹ ∂_y`, `∂_y L_ξ⁻¹`), wall-normal parity involution and even/odd operator algebra, nonlinear oblique-to-streak forcing derivations, Theorem 1 `O(ε²)` streak scaling and Reynolds-number cascade factorization, compactness (`IsCompactOperator`) and rank-one SVD projection of `poiseuilleSteadyStreakOp`, Appendix C quartic homogeneity and divergence-free Poiseuille witness, frequency-response Galilean symmetry and `H_∞` norm bounds, Appendix G `3 × 3` block-parity conjugation, Poiseuille `(v, η)` state-space and `(u, v, w)` frequency-response parity with Hilbert adjoints, universal antisymmetry of `d_{ψ,2k_z}^{(2)}`, Section 4.1 alignment cosine `cos θ` (Eq. `(29)`) and `2 cos φ / σ₁` phase-shift scaling, harmonic-support parity cascade and Appendix J Vandermonde DNS extraction, Appendix K root-test / Shanks acceleration, rectangular `(x, z)`-box averaging and Appendix L `O(ε²)` (`(0, 0)` mean forcing and `u_{(0,0)}^{(2)}` annihilation) + fourth-order `(0, 0)` mean-flow forcing, Appendix H Squire and Orr–Sommerfeld spectral analysis including Rellich compactness and `H₀¹(-1, 1; ℂ)` energy `HilbertBasis` completeness (`Parseval` & modal expansion), Appendix I Galerkin Eq. `(I5)` closed form and mode-gain crossover, and Section 5 streaky base flows, Bloch-wave decomposition, 3D linearized incompressible Navier–Stokes projection onto lifted block-diagonal + asymmetric block-Toeplitz operators (including vertical Fourier modes `secStabUncoupledBlock`), and clamped Poiseuille channel Bloch witness.
- **Outside Formalization Scope**: Direct numerical simulations (DNS), numerical harmonic-balance comparisons (Appendix D), numerical resolvent SVD computations, and numerical eigenvalue, optimal-gain, or Floquet growth-rate parameter sweeps presented in the paper's figures and tables.
- **Formalization notes Documented**: Five typographical/sign/factor discrepancies in printed Eq. `(A1)` (Appendix A / Appendix G Eq. `(G1)`), the Appendix I mode-gain inequality direction, and Section 4.1 Eq. `(31)` (`eq.d4app`) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Appendix | Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 (`eq.NS`–`eq.dnMN`), Sec. 3.1 (`eq.dow`–`eq.NS-c`) | [`PerturbationHierarchy.lean`](Papers/arxiv_2602_09137/PerturbationHierarchy.lean) | `poiseuilleFlow_isClassicalNavierStokesOn`, `navierStokes_perturbation_truncation`, `obliqueHarmonic_galilean` |
| App. F (`Π`), App. H (`⟨·, ·⟩_{OS}`) | [`ParitySpaces.lean`](Papers/arxiv_2602_09137/ParitySpaces.lean) | `crossReflectL`, `h1ZeroReflectL`, `h2ZeroReflectL`, `osEnergyInner`, `existsUnique_riesz_coercive` |
| App. H (`app.OS-Sq-modes`, `eq.eigSquire`, `eq.pn1`, `eq.pn2`) | [`SpectralModes.lean`](Papers/arxiv_2602_09137/SpectralModes.lean) | `squireMode`, `osEvenRoot`, `osOddRoot`, `osRoot`, `osMode`, `osMode_eigen_eq`, `integral_osMode_energy_eq_ite` |
| Sec. 2 (`eq.ss-On`, `eq.ss-kx0-epsn`), App. A (`eq.NSveta`) | [`OrrSommerfeldSquire.lean`](Papers/arxiv_2602_09137/OrrSommerfeldSquire.lean) | `osSq_system_equivalence`, `kx0_stream_vorticity_bridge`, `erratum_osSqAPrinted_fails_kx0_decoupling`, `erratum_osSqBPrinted_fails_pressure_annihilation`, `erratum_osSqCPrinted_fails_divergence` |
| Sec. 3.3, App. E (`app.stream-const`), App. F (`L_{2k_z}⁻¹`, `S_{2k_z}⁻¹`, `C_{p,2k_z}`) | [`ChannelOperators.lean`](Papers/arxiv_2602_09137/ChannelOperators.lean) | `squireInv`, `osInv`, `poiseuilleLiftUp`, `norm_squireInv_le`, `norm_osInv_le`, `squireInv_reflect`, `osInv_reflect`, `poiseuilleLiftUp_reflect` |
| App. F (`app.ParityOp`), Sec. 3.3 (`sec.streak-shape`) | [`ParityOperatorAlgebra.lean`](Papers/arxiv_2602_09137/ParityOperatorAlgebra.lean) | `IsParityInvolution`, `IsEvenOp`, `IsOddOp`, `IsEvenLinear.definite_parity_of_simple_eigenspace`, `liftUpStreakOp_odd_forcing_selection` |
| Sec. 3.1, App. G (`Δ_ξ⁻¹ ∂_y`, `∂_y L_ξ⁻¹`) | [`HelmholtzDerivOps.lean`](Papers/arxiv_2602_09137/HelmholtzDerivOps.lean) | `h1ZeroDerivL`, `helmholtzEnergyMap`, `helmholtzDerivInvH1`, `helmholtzDerivInvL`, `osDeriv1L`, `isOddOp_helmholtzDerivInvL`, `isOddOp_osDeriv1L` |
| App. H (`app.OS-Sq-modes`, `eq.eigSquire`, Rellich compactness) | [`SquireBasisCompactness.lean`](Papers/arxiv_2602_09137/SquireBasisCompactness.lean) | `squireBasisVec`, `squireHilbertBasis`, `squireInv_squireBasisVec`, `isCompactOperator_h1ZeroToCrossL2` |
| App. B (`app.terms-eval`), App. J (`app.dns-higher-order`) | [`HigherOrderCascadeAndDns.lean`](Papers/arxiv_2602_09137/HigherOrderCascadeAndDns.lean) | `harmonicSupport_odd_parity`, `harmonicSupport_even_parity`, `dns_extract_even_order_iff`, `dns_extract_third_order_iff` |
| Sec. 4.2, App. K (`app.nth-root-test`, Figs. 18, 20, 28, 29) | [`RootTestAndMeanForcing.lean`](Papers/arxiv_2602_09137/RootTestAndMeanForcing.lean) | `tendsto_nthRoot_smul`, `nthRoot_lt_one_of_abs_lt`, `one_lt_nthRoot_of_lt_abs`, `shanksTransform_geometric`, `shanksTransform_critical_witness` |
| App. L (`app.mean-higher-order`) | [`SpatialBoxAverage.lean`](Papers/arxiv_2602_09137/SpatialBoxAverage.lean) | `fourierNlCross`, `realPartField`, `xzBoxAvg`, `xzBoxAvg_nlCross_realPartField`, `xzBoxAvg_nlSelf_realPartField` |
| Sec. 3.1 (`eq.u-eps2`), App. L (`app.mean-higher-order`, `eq.o4mean`) | [`MeanFlowForcing.lean`](Papers/arxiv_2602_09137/MeanFlowForcing.lean) | `meanFlowSecondOrderField`, `nlSelf_meanFlowSecondOrderField`, `o2MeanForcing`, `xzBoxAvg_pertForcing_two_o2Mean`, `o4MeanForcing`, `xzBoxAvg_pertForcing_four_o4Mean` |
| Sec. 3.1–3.2 (`tab.ow-ss`, `eq.u-eps2`), App. E (`eq.dpsi-du-eps2`) | [`ObliqueToStreakForcing.lean`](Papers/arxiv_2602_09137/ObliqueToStreakForcing.lean) | `obliqueVelocityField`, `streakVelocityField`, `obliqueVelocityField_nlSelf_streamwiseAvg`, `obliqueVelocityField_nlSelf_harmonic2kz`, `obliqueStreakDPsiNum2kz_eq_vorticity_forcing` |
| Sec. 3.3 (`thm1`, `eq.psi-u-eps2`–`eq.us1-us2-eps2`, `eq:proj1`) | [`Theorem1StreakScaling.lean`](Papers/arxiv_2602_09137/Theorem1StreakScaling.lean) | `theorem1_steady_streak_solution`, `theorem1_poiseuille_steady_streak_solution`, `steadyStreak_cascade_factorization`, `isCompactOperator_poiseuilleSteadyStreakOp`, `poiseuilleSteadyStreakOp_svd_projection` |
| App. C (`app.optim`, Eq. `(C1)`) | [`StreakOptimizationWitness.lean`](Papers/arxiv_2602_09137/StreakOptimizationWitness.lean) | `IsStreakCascadeResponse`, `IsFeasibleStreakOpt`, `isPoiseuilleLinearizedResponse_to_osSq`, `streakCascade_quartic_homogeneity`, `poiseuille_streakOpt_nonvacuous_witness` |
| Sec. 2.1 (`eq.Hfr`, `eq.Hinf`), Sec. 3.1, Sec. 4.1 (Eq. `(29)`, Eq. `(31)`/`eq.d4app`), App. G (`app.GalilTrEven`) | [`ObliqueWaveSymmetry.lean`](Papers/arxiv_2602_09137/ObliqueWaveSymmetry.lean) | `galileanFreqResp_eq`, `galilean_hinfNormSq_eq`, `obliqueWave_simple_eigenmode_parity`, `obliqueStreakDPsiNum2kz_odd`, `approxThirdOrderForcing_eq_nlCross`, `obliqueThirdOrder_d4_phase_cosine`, `erratum_obliqueThirdOrder_d4_unscaled_fails` |
| App. G (`app.GalilTrEven`, Eqs. `(G2)`–`(G4)`) | [`PoiseuilleOperatorParity.lean`](Papers/arxiv_2602_09137/PoiseuilleOperatorParity.lean) | `osSqARepaired11_poiseuille_reflectFun`, `poiseuille_strongFreqResp_parity`, `signedParity3Lp`, `isParityBlock3_comp_adjoint`, `isEvenOp_signedParity3Lp_comp_adjoint` |
| App. G (`G_{0,k_z}(0)`), App. H (`(Δ_ξ(H₀²))⊥`, ODE uniqueness) | [`PoiseuilleFreqResp.lean`](Papers/arxiv_2602_09137/PoiseuilleFreqResp.lean) | `poiseuilleFreqRespZero`, `poiseuilleFreqRespZeroLp`, `poiseuilleFreqRespZero_simple_eigenmode_parity`, `poiseuilleFreqRespZero_strong_sol`, `orth_range_osLapMap_eq_span_cosh_sinh`, `eq_zero_of_d2_add_sq_mul_eq_zero_ivp` |
| App. H (`app.OS-Sq-modes`, line 2713; App. I `eq.Galerkin` basis) | [`OrrSommerfeldCompleteness.lean`](Papers/arxiv_2602_09137/OrrSommerfeldCompleteness.lean) | `osModeH1`, `osEnergyEquiv`, `osResolvEnergy`, `exists_osModeH1_of_osResolvH1_eq_smul`, `eq_zero_of_forall_osEnergyInner_osModeH1_eq_zero`, `osEnergyHilbertBasis`, `hasSum_osModeH1_energy_sq`, `hasSum_osModeH1_expansion` |
| App. I (`app.Galerkin`, Eq. `(I5)`) | [`GalerkinModel.lean`](Papers/arxiv_2602_09137/GalerkinModel.lean) | `galerkin_projection_os_equation`, `galerkin_projection_squire_equation`, `galerkinI5TermPrinted_eq`, `galerkinCoupling_even_eq_i5`, `galerkinCoupling_m1_m2_pos`, `erratum_galerkin_gain_ineq_reversed_at_one`, `galerkin_gain_antisymmetric_gt_at_tenth` |
| Sec. 5 (`sec.sec-instab`, `eq.streaky-base`, `eq.theta-decomp`, `eq.app-streaky-base`) | [`SecondaryStability.lean`](Papers/arxiv_2602_09137/SecondaryStability.lean) | `isClassicalDivergenceFreeOn_multiHarmonicStreakyFlow`, `blochWaveDecomp_quasiperiodic`, `blochEnvelope_intertwine_secondOrder`, `liftedSecStabOp`, `asymMultiHarmonicCoupling`, `liftedCouplingToeplitz_mulVec_fft`, `asymMultiHarmonic_blochEnvelope_proj_eq_toeplitz` |
| Sec. 5 (`sec.sec-instab`, 3D linearized NS & clamped Bloch witness) | [`SecondaryStabilityNS.lean`](Papers/arxiv_2602_09137/SecondaryStabilityNS.lean) | `blochVelocityField`, `directionalConvection_multiHarmonicStreakyFlow_left`, `secStabLinNS`, `secStabFullOp`, `secStabUncoupledBlock`, `secStabSinBlock_asym_of_ne_zero`, `secStabDiv_eq_zero_iff`, `secStabFullOp_proj_eq_liftedSecStabOp`, `secStabFullOp_proj_fourierY_eq_liftedSecStabOp`, `secStabFullOp_laminar_decouples`, `clampedBlochWitness_solves_channel_ns` |

## Upstream Canonical Carriers

Built directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `TauCeti.PDE.{pointwiseDiv, directionalConvection, IsClassicalDivergenceFreeOn, IsClassicalNavierStokesOn, poiseuilleProfile}` (`PaperLib.Analysis.FluidVortexInstability.RayleighShear`, `PaperLib.Analysis.PDE.IncompressibleFluid`)
- `TauCeti.PDE.ChannelStokes.{CrossSectionL2, H1ZeroComplex, H2ZeroComplex, HMinusOneComplex, IsInH2Interval, IsInH2ZeroInterval, IsInH3Interval, IsInH3ZeroInterval, h2ZeroToH1ZeroL, existsUnique_helmholtz_dirichlet, existsUnique_clamped_biharmonic}` (`PaperLib.Analysis.PDE.ChannelStokes.*`)
- `ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`, `HilbertBasis.hasSum_norm_sq_inner` (`TauCeti.Analysis.InnerProductSpace.{Spectrum, Parseval}`)
- `Matrix.blockDiagRect`, `Matrix.blockToeplitz`, `Matrix.IsBlockToeplitz`, `Matrix.mulVec_blockToeplitz_complex_eq_fft` (`PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT`)
- `Fourier.floquetFreq`, `Fourier.floquetMode`, `Fourier.floquetSynth` (`PaperLib.Analysis.Fourier.FloquetBloch`)
