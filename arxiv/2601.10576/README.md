# Achievable Degrees of Freedom Analysis and Optimization in Massive MIMO via Characteristic Mode Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and analytical bounds of `arXiv:2601.10576v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Lemma 1, Display Equation (12) (`main_final_v0_f.tex`, lines 291–297 vs. Appendix A, lines 725–742)

In Section II-D, Lemma 1 (Equation (12)) writes the receive modal superposition vector $\bm{\beta}_R \in \mathbb{C}^{n_R \times 1}$ as

$$\bm{\beta}_R = \mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R(\overline{\mathbf{E}}_R^H\overline{\mathbf{E}}_R)^{-1}\overline{\mathbf{E}}_R^H\bm{e}_R,$$

where $\bm{m}_R \in \mathbb{C}^{n_R \times 1}$ and $\overline{\mathbf{E}}_R \in \mathbb{C}^{3N_R \times n_R}$. Because $\mathrm{diag}\{\bm{m}_R\}^{-1}$ has size $n_R \times n_R$ while $\overline{\mathbf{E}}_R(\overline{\mathbf{E}}_R^H\overline{\mathbf{E}}_R)^{-1}\overline{\mathbf{E}}_R^H\bm{e}_R = \bm{e}_{R,\mathrm{proj}}$ has size $3N_R \times 1$, the extra left factor $\overline{\mathbf{E}}_R$ is not conformable whenever $3N_R \neq n_R$, and even in the square case $3N_R = n_R$ it multiplies $\bm{\beta}_R$ by $\overline{\mathbf{E}}_R$.

Appendix A (Equation (41), line 741) derives the intended formula without the extraneous $\overline{\mathbf{E}}_R$ factor:

$$\bm{\beta}_R = \mathrm{diag}\{\bm{m}_R\}^{-1}(\overline{\mathbf{E}}_R^H\overline{\mathbf{E}}_R)^{-1}\overline{\mathbf{E}}_R^H\bm{e}_R = \mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R^\dagger\bm{e}_R,$$

which also matches the subsequent receive mapping $\mathbf{U}_R = \mathbf{V}_R^\dagger \mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R^\dagger$ in equation (14).

- **Formalized statement**: `Papers.arxiv_2601_10576.lemma1_rxSuperpositionCoeff` and `Papers.arxiv_2601_10576.lemma1_rxSuperpositionCoeff_pinv` in `Papers/arxiv_2601_10576/SystemModel.lean` prove the Appendix A / equation (14) formula under full column rank of $\overline{\mathbf{E}}_R$.
- **Counterexample to unedited display equation (12)**: `Papers.arxiv_2601_10576.eq12_counterexample` in `Papers/arxiv_2601_10576/SystemModel.lean` exhibits a square full-rank receive system ($N_R = 1$, $n_R = 3$, $\overline{\mathbf{E}}_R = 2I_3$, $\bm{\lambda}_R = 0$, $\bm{m}_R = \mathbf{1}$, $\bm{e}_{R,\mathrm{res}} = 0$, $\bm{\beta}_R = \mathbf{1}$, $\bm{e}_R = 2\cdot\mathbf{1}$) satisfying all standing assumptions of Section II-D, for which $\mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R(\overline{\mathbf{E}}_R^H\overline{\mathbf{E}}_R)^{-1}\overline{\mathbf{E}}_R^H\bm{e}_R = 2\cdot\mathbf{1} \neq \bm{\beta}_R$.

### 2. Lemma 3, Display Equation (30) (`main_final_v0_f.tex`, lines 463–473)

In Section III-C, Lemma 3 (Equation (30)) states that for an uncoupled identical-element conventional receive array, the CMA receive operator $\mathbf{U}_R = \mathbf{V}_R^\dagger \mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R^\dagger$ converts to

$$\mathbf{U}_R = \mathrm{blkdiag}\{\hat{\bm{e}}_{e,R}, \dots, \hat{\bm{e}}_{e,R}\}^\dagger,$$

where $\hat{\bm{e}}_{e,R} = \overline{\mathbf{E}}_{e,R}\mathrm{diag}\{\bm{m}_{e,R}\}\bm{v}_{e,R}$ is the element electric field at $s_R = 1$. When an antenna element supports $n_{e,R} \ge 2$ characteristic modes, the Moore–Penrose reverse-order identity $(\overline{\mathbf{E}}_{e,R}\mathrm{diag}\{\bm{m}_{e,R}\}\bm{v}_{e,R})^\dagger = \bm{v}_{e,R}^\dagger\mathrm{diag}\{\bm{m}_{e,R}\}^{-1}\overline{\mathbf{E}}_{e,R}^\dagger$ does not hold in general as a matrix identity on all vectors in $\mathbb{C}^{3N_R}$.

- **Formalized statements**:
  - `Papers.arxiv_2601_10576.lemma3_convRxMapping_of_cmaElements` in `Papers/arxiv_2601_10576/ConventionalMIMO.lean` proves the exact matrix identity in the single-mode element regime ($n_{e,R} = 1$, $v_{e,R} \neq 0$).
  - `Papers.arxiv_2601_10576.lemma3_convRxMapping_mulVec_of_modalField` proves that for arbitrary $n_{e,R}$, both $\mathbf{U}_R\bm{e}_R$ and $\mathrm{blkdiag}\{\hat{\bm{e}}_{e,R}, \dots, \hat{\bm{e}}_{e,R}\}^\dagger\bm{e}_R$ recover $\bm{s}_R$ identically on every port-consistent modal electric field $\bm{e}_R = \overline{\mathbf{E}}_R\mathrm{diag}\{\bm{m}_R\}\mathbf{V}_R\bm{s}_R + \bm{e}_{R,\mathrm{res}}$ with $\overline{\mathbf{E}}_R^H\bm{e}_{R,\mathrm{res}} = 0$.
- **Counterexample to unconditioned multi-mode matrix identity**: `Papers.arxiv_2601_10576.lemma3_multiMode_matrix_counterexample` exhibits a single-element, two-mode system ($L_R = 1$, $N_R = 1$, $n_R = 2$, $\overline{\mathbf{E}}_R = [e_1, e_2]$, $\bm{\lambda}_R = [0, 1]^T$, $\mathbf{V}_R = [1, 1]^T$) satisfying all CMA characteristic-mode, orthonormality, and full-column-rank assumptions, for which entry $(0, 0)$ of $\mathbf{V}_R^\dagger\mathrm{diag}\{\bm{m}_R\}^{-1}\overline{\mathbf{E}}_R^\dagger$ is $1/2$ while entry $(0, 0)$ of $\hat{\bm{e}}_{e,R}^\dagger$ is $2/3$.

### 3. Point-Source Reduction, Display Equations (32)–(33) (`main_final_v0_f.tex`, lines 483–496)

In Section III-C, lines 483–488 state that reducing $\hat{\bm{e}}_{e,R}$ to a nonzero complex scalar $\rho_R$ in Lemma 3 ($\mathbf{U}_R = \mathrm{blkdiag}\{\hat{\bm{e}}_{e,R}, \dots, \hat{\bm{e}}_{e,R}\}^\dagger$) yields equation (32) $\mathbf{U}_R = \rho_R \mathbf{I}_{L_R}$ and Proposition 3 (equation (33)) $\bm{s}_R = \rho_T\rho_R\tilde{\mathbf{G}}\bm{s}_T + \bm{n}$. Because $(\rho_R \mathbf{I}_{L_R})^\dagger = \rho_R^{-1}\mathbf{I}_{L_R}$ for $\rho_R \neq 0$, substituting a scalar unit-port electric field $e_{R,\mathrm{scalar}} \neq 0$ into Lemma 3 produces $e_{R,\mathrm{scalar}}^{-1}\mathbf{I}_{L_R}$, so equations (32)–(33) hold as written when $\rho_R = e_{R,\mathrm{scalar}}^{-1}$ denotes the inverse (field-to-port) scalar gain.

- **Formalized statements**: `Papers.arxiv_2601_10576.prop3_convPointSource_specialization`, `Papers.arxiv_2601_10576.prop3_convMIMO_signalModel_of_blockMatrices`, and `Papers.arxiv_2601_10576.prop3_cmaSignalModel_pointSource` in `Papers/arxiv_2601_10576/ConventionalMIMO.lean` prove the exact pseudoinverse specialization and end-to-end signal equation $( \rho_T e_{R,\mathrm{scalar}}^{-1})\tilde{\mathbf{G}}\bm{s}_T + \bm{n}$ (together with `prop3_convMIMO_signalModel` and `prop3_convMIMO_rank_eq` parameterized directly by the receive operator gain $\rho_R$).
- **Counterexample to uninverted scalar pseudoinverse**: `Papers.arxiv_2601_10576.eq31_pointSource_pinv_counterexample` shows that for $L_R = 1$ and $\rho_R = 2$, $\mathrm{blkdiag}(\rho_R)^\dagger = \frac{1}{2}\mathbf{I}_1 \neq 2\mathbf{I}_1$.

### 4. Display Constraint (35b) (`main_final_v0_f.tex`, line 541 vs. lines 537 and 562)

Display constraint (35b) prints $\bm{\phi}_R \in \{0,1\}^{L_T N_{L,R} \times 1}$, whereas the preceding prose (line 537) and joint vector dimension in equation (36) (line 562) specify $L_R N_{L,R} \times 1$. `IsBinaryRhsConfig`, `rhsEquivalentChannel`, and `rhsJointConfig` in `Papers/arxiv_2601_10576/Optimization.lean` use $L_R N_{L,R}$.

### 5. Thresholded DoF and CMA-GA Fitness, Display Equations (37)–(38) (`main_final_v0_f.tex`, lines 566–576)

1. **Zero-channel behavior in Equation (37)**: Counting indices satisfying $\sigma_l^2 \ge \gamma\sigma_1^2$ without requiring $\sigma_l > 0$ evaluates to $L_m = \min\{L_T, L_R\}$ on the zero channel $\tilde{\mathbf{H}} = 0$ (where $0 \ge 0$), even though $\mathrm{DoF}_{\mathbf{H}} = \mathrm{Rank}(0) = 0$. `Papers.arxiv_2601_10576.thresholdDoF` in `Papers/arxiv_2601_10576/Optimization.lean` includes the active-subchannel positivity condition $0 < \sigma_l$—which is equivalent to $\sigma_l^2 \ge \gamma\sigma_1^2$ whenever $\tilde{\mathbf{H}} \neq 0$ and $\gamma > 0$ (`thresholdDoF_eq_card_filter_sq_of_pos`)—so that `channelThresholdDoF 0 gamma = 0` and the algebraic upper bounds `channelThresholdDoF_le_achievableDoF`, `rhsThresholdDoF_le_achievableDoF`, `rhsThresholdDoF_le_channelDoF`, and `rhsThresholdDoF_le_min` hold unconditionally.
2. **Scale dependence in Equation (38)**: Section IV-C2 defines the fitness function $f_{\mathrm{CMA}}(\bm{\phi}) = -\sqrt{\frac{1}{L_m}\sum_{l=1}^{L_m}(\sigma_l - \overline{\sigma})^2}$ and states that a larger fitness score indicates a more balanced singular-value distribution and leads to a higher $\mathrm{DoF}_{\mathbf{H}}$. Because $f_{\mathrm{CMA}}$ is positively $1$-homogeneous (`cmaFitness_smul_of_nonneg`), it attains its global maximum $0$ at the zero channel $\tilde{\mathbf{H}} = 0$ where $\mathrm{DoF}_{\mathbf{H}} = 0$, and among nonzero channels it can assign a strictly higher score to a small rank-$1$ channel than to a full-rank multi-stream channel:
   - **Counterexample 1 (`cmaFitness_zeroChannel_counterexample`)**: For $L_T = L_R = 4$ and $\gamma = 1/2$, $\mathbf{H}_{\mathrm{zero}} = 0$ attains the global maximum $f_{\mathrm{CMA}} = 0$ with $\mathrm{DoF}_{\mathbf{H}} = 0$ and thresholded DoF $0$, strictly exceeding $\mathbf{H}_{\mathrm{strong}} = \mathrm{diag}(10, 9, 8, 1)$ ($f_{\mathrm{CMA}} = -\sqrt{25/2}$, $\mathrm{DoF}_{\mathbf{H}} = 4$, thresholded DoF $3$).
   - **Counterexample 2 (`cmaFitness_nonzero_inversion_counterexample`)**: Among nonzero $4 \times 4$ channels at $\gamma = 1/2$, $\mathbf{H}_{\mathrm{weak}} = \mathrm{diag}(1/10, 0, 0, 0)$ ($\mathrm{DoF}_{\mathbf{H}} = 1$, thresholded DoF $1$, $f_{\mathrm{CMA}} = -\sqrt{3/1600}$) strictly exceeds $\mathbf{H}_{\mathrm{strong}} = \mathrm{diag}(10, 9, 8, 1)$ ($\mathrm{DoF}_{\mathbf{H}} = 4$, thresholded DoF $3$, $f_{\mathrm{CMA}} = -\sqrt{25/2}$).
   - **Scale-invariant formulation (`normalizedCmaFitness`, `channelNormalizedCmaFitness`, `rhsNormalizedCmaFitness`)**: Normalizing by the mean singular value $\overline{\sigma} > 0$ ($-{\mathrm{std}(\bm{\sigma})}/{\overline{\sigma}}$, with penalty $-\sqrt{L_m}$ when $\overline{\sigma} \le 0$) is invariant under positive rescaling (`normalizedCmaFitness_smul_of_pos`), agrees with $f_{\mathrm{CMA}}$ on any constant positive-mean slice (`cmaFitness_le_iff_normalizedCmaFitness_le`), strictly ranks every nonzero channel above $\tilde{\mathbf{H}} = 0$ (`channelNormalizedCmaFitness_zero_lt_of_ne_zero`), forces $\tilde{\mathbf{H}} \neq 0$ and $\mathrm{DoF}_{\mathbf{H}} = \min\{L_T, L_R\}$ whenever zero dispersion is attained (`rhsThresholdDoF_eq_min_of_rhsNormalizedCmaFitness_eq_zero`), and restores $\mathbf{H}_{\mathrm{zero}} < \mathbf{H}_{\mathrm{weak}} < \mathbf{H}_{\mathrm{strong}}$ (`normalizedCmaFitness_resolves_inversion`).

## Source & Attribution

- **Title**: *Achievable Degrees of Freedom Analysis and Optimization in Massive MIMO via Characteristic Mode Analysis*
- **Author(s)**: Shaohua Yue, Siyu Miao, Shuhao Zeng, Fenghan Lin, Boya Di
- **Copyright**: Copyright © 2026 Shaohua Yue, Siyu Miao, Shuhao Zeng, Fenghan Lin, Boya Di (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10576 (`arXiv:2601.10576v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2601_10576` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical matrix rank, singular value, Euclidean space, and Moore–Penrose pseudoinverse carriers from `Mathlib`, `TauCeti`, and `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`.

- **Formalized mathematical content**:
  - **Section II & Appendix A (`SystemModel.lean`)**: Weighted characteristic mode eigenvalue equation (`IsCharacteristicMode`), normalized mode transpose-orthonormality (`IsTransposeOrthonormalModes`, `isTransposeOrthonormalModes_iff_dotProduct`), modal significance coefficients `m_i = 1 / (1 + j λ_i)` and their magnitude bounds (`0 < ‖m_i‖ ≤ 1`, `‖m_i‖ = 1 ↔ λ_i = 0`, invertibility of `diagonal m`), the free-space line-of-sight dyadic Green's tensor on `EuclideanSpace ℝ (Fin 3)` (`dyadicGreenTensor`) with transpose symmetry and spatial reciprocity, the CMA transmit and receive mappings (`txMapping`, `rxMapping`), the equivalent channel and MIMO signal model (`cmaEquivalentChannel`, `cmaSignalModel`), **Lemma 1** (`lemma1_rxSuperpositionCoeff`, `lemma1_rxSuperpositionCoeff_pinv`), and the counterexample to the extraneous factor in display equation (12) (`eq12_counterexample`).
  - **Sections III-A, III-B & Appendices B, C (`DegreesOfFreedom.lean`)**: Wireless channel DoF `DoF_G = rank(G Gᴴ)` (`channelDoF`) and achievable DoF `DoF_H = rank(H̃ H̃ᴴ)` (`achievableDoF`), **Proposition 1** (`prop1_modeCoupling_extract`, `prop1_cmaEquivalentChannel_eq`, `prop1_achievableDoF_eq_rank`), **Remark 1** (`remark1_achievableDoF_le_min`), **Proposition 2** (`prop2_achievableDoF_le_channelDoF`, `prop2_achievableDoF_ge_rank_sub`, `prop2_achievableDoF_ge_rank_sub_nat`), and an explicit non-degenerate 2-port, 2-mode system (`nonvacuity_cmaDoFSystem`) verifying `IsCharacteristicMode`, orthonormal modes, and sharp attainment `DoF_H = DoF_G = 2`.
  - **Section III-C (`ConventionalMIMO.lean`)**: Block-diagonal transmit and receive operators for half-wavelength-spaced identical-element discrete arrays (`convTxBlockMatrix`, `convRxBlockMatrix`, `convMeshEquiv`), **Lemma 2** (`lemma2_convTxMapping`, `lemma2_convTxMapping_of_cmaElements`, `lemma2_convTxMapping_linear`), **Lemma 3** in both single-mode matrix and multi-mode modal-field regimes together with the multi-mode matrix counterexample (`lemma3_convRxMapping`, `lemma3_convRxMapping_of_cmaElements`, `lemma3_convRxMapping_mulVec_of_modalField`, `lemma3_convRxBlockMatrix_mulVec_of_ne_zero`, `lemma3_multiMode_matrix_counterexample`), and **Proposition 3** end-to-end from `cmaSignalModel` and block operators together with the scalar pseudoinverse note (`prop3_convPointSource_specialization`, `eq31_pointSource_pinv_counterexample`, `prop3_convMIMO_signalModel`, `prop3_convMIMO_signalModel_of_blockMatrices`, `prop3_cmaSignalModel_pointSource`, `prop3_convMIMO_rank_eq`).
  - **Section IV (`Optimization.lean`)**: Reconfigurable Holographic Surface (RHS) 1-bit PIN-diode configuration space and joint transceiver concatenation (`IsBinaryRhsConfig`, `rhsJointConfig`, `rhsEquivalentChannel`), equivalent-channel singular values (`channelSingularValues`, `card_pos_channelSingularValues_eq_achievableDoF`), SNR-thresholded effective DoF count with unconditional algebraic upper bounds (`thresholdDoF`, `channelThresholdDoF`, `rhsThresholdDoF`, `channelThresholdDoF_le_achievableDoF`, `rhsThresholdDoF_le_achievableDoF`, `rhsThresholdDoF_le_channelDoF`, `rhsThresholdDoF_le_min`), unnormalized and scale-invariant normalized CMA-GA dispersion fitness functions (`cmaFitness`, `channelCmaFitness`, `rhsCmaFitness`, `cmaFitness_smul_of_nonneg`, `cmaFitness_zeroChannel_counterexample`, `cmaFitness_nonzero_inversion_counterexample`, `normalizedCmaFitness`, `channelNormalizedCmaFitness`, `rhsNormalizedCmaFitness`, `rhsThresholdDoF_eq_min_of_rhsNormalizedCmaFitness_eq_zero`, `normalizedCmaFitness_resolves_inversion`), and a 2-port, 2-mode RHS optimization witness (`nonvacuity_rhsOptimization`). See `## Formalization Notes` for statement notes on Equations (12), (30), (32)–(33), (35b), and (37)–(38).
- **Non-theorem simulation & heuristic boundary**: The CST Microwave Studio full-wave Method-of-Moments solver calls, stochastic genetic-algorithm selection/crossover/mutation heuristics (Algorithm 1), and numerical simulation plots in Section V are empirical computational procedures rather than mathematical theorems and are outside the theorem scope.

## Module Map

| File | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_10576/SystemModel.lean` | Section II, Section V-A, Appendix A | `modalSignificance`, `dyadicGreenTensor`, `txMapping`, `rxMapping`, `cmaEquivalentChannel`, `lemma1_rxSuperpositionCoeff`, `eq12_counterexample` |
| `Papers/arxiv_2601_10576/DegreesOfFreedom.lean` | Sections III-A–B, Appendices B–C | `channelDoF`, `achievableDoF`, `prop1_achievableDoF_eq_rank`, `remark1_achievableDoF_le_min`, `prop2_achievableDoF_le_channelDoF`, `prop2_achievableDoF_ge_rank_sub` |
| `Papers/arxiv_2601_10576/ConventionalMIMO.lean` | Section III-C | `convTxBlockMatrix`, `convRxBlockMatrix`, `lemma2_convTxMapping`, `lemma3_convRxMapping`, `prop3_convMIMO_signalModel` |
| `Papers/arxiv_2601_10576/Optimization.lean` | Section IV | `IsBinaryRhsConfig`, `rhsJointConfig`, `channelSingularValues`, `rhsThresholdDoF`, `rhsCmaFitness`, `rhsThresholdDoF_eq_min_of_rhsCmaFitness_eq_zero` |
| `Papers/arxiv_2601_10576.lean` | Umbrella | Re-exports all four modules |
