# Latent Space Inference via Paired Autoencoders (`arXiv:2601.11397v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emma Hart, Bas Peters, Julianne Chung, and Matthias Chung, *"Latent Space Inference via Paired Autoencoders"* (`arXiv:2601.11397v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in Section 3.2 of Emma Hart, Bas Peters, Julianne Chung, and Matthias Chung, *"Latent Space Inference via Paired Autoencoders"* (`arXiv:2601.11397v1`), together with compiling Lean 4 counterexamples and amended formulations.

### 1. Restricted Upper Lipschitz Factor in Proposition 1 (Section 3.2)

#### Source Statement

In `arXiv:2601.11397v1` (Section 3.2, Proposition 1), under the hypotheses of Statement 1 — namely that $P : \mathcal{Y} \to \mathcal{Y}_{\mathrm{sub}}$ is globally $L_P$-Lipschitz on $\mathcal{Y}$ and $\|(d_y \circ e_y)(\mathbf{w}) - \mathbf{w}\| \le \varepsilon_y$ for all $\mathbf{w} \in \mathcal{Y}$ — together with $\mathbf{y} \in \mathcal{S}$, $d_y(\widehat{\mathbf{z}}) \in \mathcal{S}$, and the restricted bi-Lipschitz condition

$$
\alpha_P \|\mathbf{w}_1 - \mathbf{w}_2\| \le \|P(\mathbf{w}_1) - P(\mathbf{w}_2)\| \le \beta_P \|\mathbf{w}_1 - \mathbf{w}_2\|
\qquad \forall \mathbf{w}_1, \mathbf{w}_2 \in \mathcal{S},
$$

Proposition 1 states the reconstruction error bound

$$
\|\widehat{\mathbf{x}} - \mathbf{x}\| \le L_{d_x} \left( L_{m^\gets} L_{e_y} \left( \frac{\beta_P}{\alpha_P} \varepsilon_y + \delta \right) + \gamma_m \right) + \varepsilon_x.
$$

#### Note

In the proof of Proposition 1, Statement 1 yields $\|P(d_y(\widehat{\mathbf{z}})) - P(\mathbf{y})\| \le L_P \varepsilon_y$ using the **global** Lipschitz constant $L_P$ of $P$, because $(d_y \circ e_y)(\mathbf{y})$ is not assumed to lie in $\mathcal{S}$. The proof replaces $L_P$ by the restricted upper Lipschitz constant $\beta_P$ on $\mathcal{S}$ without assuming $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$. When $(d_y \circ e_y)(\mathbf{y}) \notin \mathcal{S}$ and $\beta_P < L_P$, the stated bound with $\beta_P / \alpha_P$ does not hold in general.

#### Counterexamples and Repairs

- **Compiling counterexamples** (`Papers/arxiv_2601_11397/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2601_11397.proposition_counterexample_euclidean`: On `EuclideanSpace ℝ (Fin 1)` with $\mathcal{S} = \{0, 11/2\}$, $L_P = 1$, $\alpha_P = \beta_P = 1/110$, $L_{d_x} = L_{m^\gets} = L_{e_y} = 1$, $\varepsilon_x = 0$, $\varepsilon_y = 1$, $\gamma_m = 0$, and $\delta = 1$, every stated hypothesis of Statement 1 and Proposition 1 holds, yet $\|\widehat{\mathbf{x}} - \mathbf{x}\| = 11/2 > 2$.
  - `Papers.arxiv_2601_11397.proposition_counterexample_linear_manifold`: A second counterexample with observation space `EuclideanSpace ℝ (Fin 2)` and parameter/latent spaces `EuclideanSpace ℝ (Fin 1)` in which all eight maps $(e_x, d_x, e_y, d_y, m^\to, m^\gets, P, A)$ are linear and the $\delta$ surrogate bound holds uniformly over all inputs and bounded noise, yet $\|\widehat{\mathbf{x}} - \mathbf{x}\| = 11/2 > 1/5$.
- **Amended theorems** (`Papers/arxiv_2601_11397/PAIRFramework.lean`):
  - `Papers.arxiv_2601_11397.lsi_error_bound_global_lip` (and subset variant `lsi_error_bound_on_global_lip`): Retains the exact hypotheses of Proposition 1 and proves the bound with $L_P / \alpha_P$ in place of $\beta_P / \alpha_P$.
  - `Papers.arxiv_2601_11397.lsi_error_bound_of_mem_range` (and subset variant `lsi_error_bound_on_of_mem_range`): Adds the hypothesis $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$ and proves the exact printed bound with $\beta_P / \alpha_P$.

---

### 2. Restricted Upper Lipschitz Factor in Statement 2 (Section 3.2)

#### Source Statement

In `arXiv:2601.11397v1` (Section 3.2, Statement 2), under all assumptions of Proposition 1 together with global $L_A$-Lipschitz continuity of $A : \mathcal{X} \to \mathcal{Y}$, Statement 2 asserts

$$
\|P(A(\widehat{\mathbf{x}})) - \mathbf{y}_{\mathrm{sub}}\| \le \beta_P L_A \left( L_{d_x} \left( L_{m^\gets} L_{e_y} \left( \frac{\beta_P}{\alpha_P} \varepsilon_y + \delta \right) + \gamma_m \right) + \varepsilon_x \right) + \beta_P \|\boldsymbol{\varepsilon}\|.
$$

#### Note

In addition to inheriting the $\beta_P / \alpha_P$ discrepancy from Proposition 1 when $(d_y \circ e_y)(\mathbf{y}) \notin \mathcal{S}$, the first inequality of the proof,

$$
\|P(A(\widehat{\mathbf{x}})) - P(\mathbf{y})\| \le \beta_P \|A(\widehat{\mathbf{x}}) - \mathbf{y}\|,
$$

applies the restricted upper Lipschitz constant $\beta_P$ on $\mathcal{S}$ to the pair $(A(\widehat{\mathbf{x}}), \mathbf{y})$ without assuming $A(\widehat{\mathbf{x}}) \in \mathcal{S}$. Even when $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$ holds (so Proposition 1 holds verbatim), $A(\widehat{\mathbf{x}})$ can lie outside $\mathcal{S}$, where $P$ has global Lipschitz constant $L_P > \beta_P$.

#### Counterexamples and Repairs

- **Compiling counterexamples** (`Papers/arxiv_2601_11397/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2601_11397.fact_actual_proj_res_counterexample_euclidean`: On `EuclideanSpace ℝ (Fin 1)` with $\mathcal{S} = (-\infty, 2]$, $L_P = 10$, $\alpha_P = \beta_P = 1$, $L_A = 1$, and $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$, we have $A(\widehat{\mathbf{x}}) = 4 \notin \mathcal{S}$ and $\|P(A(\widehat{\mathbf{x}})) - P(\mathbf{y})\| = 20 > 2$.
  - `Papers.arxiv_2601_11397.fact_actual_proj_res_unrepaired_counterexample`: On `EuclideanSpace ℝ (Fin 1)` with $A(\widehat{\mathbf{x}}) \in \mathcal{S}$ satisfied, omitting $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$ yields $\|P(A(\widehat{\mathbf{x}})) - P(\mathbf{y})\| = 1/20 > 1/55$.
- **Amended theorems** (`Papers/arxiv_2601_11397/PAIRFramework.lean`):
  - `Papers.arxiv_2601_11397.actual_proj_res_bound_global_lip`: Unconditional repair using global $L_P$ for both the outer Lipschitz factor and inner ratio $L_P / \alpha_P$.
  - `Papers.arxiv_2601_11397.actual_proj_res_bound_of_autoY_mem`: Assumes $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$, giving outer factor $L_P$ and inner ratio $\beta_P / \alpha_P$.
  - `Papers.arxiv_2601_11397.actual_proj_res_bound_of_fwd_mem`: Assumes $A(\widehat{\mathbf{x}}) \in \mathcal{S}$, giving outer factor $\beta_P$ and inner ratio $L_P / \alpha_P$.
  - `Papers.arxiv_2601_11397.actual_proj_res_bound_of_mem_S` (and subset variant `actual_proj_res_bound_on_of_mem_S`): Assumes both $(d_y \circ e_y)(\mathbf{y}) \in \mathcal{S}$ and $A(\widehat{\mathbf{x}}) \in \mathcal{S}$, recovering the exact printed bound.

## Source & Attribution

- **Title**: *Latent Space Inference via Paired Autoencoders*
- **Author(s)**: Emma Hart, Bas Peters, Julianne Chung, Matthias Chung
- **Copyright**: Copyright © 2026 Emma Hart, Bas Peters, Julianne Chung, Matthias Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11397 (`arXiv:2601.11397v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, algebraic derivations, stability bounds, masking operator properties, out-of-distribution (OOD) diagnostic bounds, multi-level ResNet-ASPP Lipschitz bounds, and Model-Based LSI bounds from Sections 1–4 of `arXiv:2601.11397v1` under standard Lean axioms:

1. **PAIR and LSI Formulation (Sections 1–3)**: Forward observation model $A(\mathbf{x}) + \boldsymbol{\varepsilon} = \mathbf{y}$, variational inverse formulation, `PairedAutoencoder` architecture $(e_x, d_x, e_y, d_y, m^{\to}, m^{\gets})$, empirical PAIR training loss, and parameter-latent vs. observation-latent inference objectives.
2. **Linear Paired Autoencoders (Section 3.1)**: First- and second-moment propagation $\mathbb{E}[Y] = \mathbf{A}\boldsymbol{\mu}_x$ and $\boldsymbol{\Gamma}_y = \mathbf{A}\boldsymbol{\Gamma}_x\mathbf{A}^\top + \boldsymbol{\Gamma}_\varepsilon$ with positive definiteness, Bayes-optimal truncated-SVD PAIR construction, closed-form Moore–Penrose solutions and unique minimum-norm optimality, full-dimension specialization ($\mathbf{A}^\dagger \mathbf{y}$ vs. $\boldsymbol{\Gamma}_x\mathbf{A}^\top\boldsymbol{\Gamma}_y^{-1}\mathbf{y}$), and an explicit `Fin 2` separation witness.
3. **Residual and Reconstruction Error Bounds (Section 3.2)**: Projected residual bound (Statement 1) and both global-Lipschitz and $\mathcal{S}$-membership repairs of the reconstruction error bound (Proposition 1) and forward-model residual bound (Statement 2), accompanied by explicit Euclidean counterexamples demonstrating the necessity of the amended hypotheses (see `## Formalization Notes`) and a nonlinear non-vacuity witness.
4. **Numerical Models, Masking Projections, ResNet-ASPP, and M-LSI (Section 4)**: Frobenius norm and encoder-decoder/PAIR empirical losses, column-masking orthogonal projections ($P_{\mathrm{rand}}, P_{\mathrm{rect}}, \widetilde{P}_{\mathrm{rand}}, \widetilde{P}_{\mathrm{rect}}$) on $96 \times 181$ CT sinograms, OOD diagnostic metrics and coupling bound, 3-level $64 \to 128 \to 256$ ResNet-ASPP encoder recursion and Lipschitz propagation, VPAE diagonal Gaussian covariance and reparameterization, Model-Based LSI (M-LSI) residual stability, and feedforward ReLU neural-network realization.

The empirical training runs and L-BFGS optimizations on the 2DeteCT CT sinogram dataset and DeepWave seismic full-waveform inversion dataset reported in Section 4 are numerical experiments rather than mathematical theorems; their mathematical objective functionals, masking operators, network architectures, and finite-dimensional witnesses are formalized here.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–3 (Eqs. (1)–(2), (4)–(9)) | `Papers/arxiv_2601_11397/Defs.lean` | `forwardObs`, `IsVarInverseSol`, `PairedAutoencoder`, `pairLoss`, `IsParamLatentMin`, `IsObsLatentMin`, `lsiParamRecon`, `lsiObsRecon` |
| Section 3.1 (Linear Constructions) | `Papers/arxiv_2601_11397/LinearPAIR.lean` | `linearObsRV`, `integral_linearObsRV`, `secondMomentMatrix_linearObsRV`, `posDef_secondMomentMatrix_linearObsRV`, `linearPairedAutoencoder`, `eq_linearLatentZHatX_of_minNorm`, `existsUnique_paramLatentMin_linear`, `eq_linearLatentZHatY_of_minNorm`, `existsUnique_obsLatentMin_linear`, `linearReconXFromZX_full`, `linearReconXFromZY_full`, `exists_linearReconXFromZX_ne_linearReconXFromZY` |
| Section 3.2 (Statement 1, Proposition 1, Statement 2) | `Papers/arxiv_2601_11397/PAIRFramework.lean` | `proj_res_bound`, `lsi_error_bound_global_lip`, `lsi_error_bound_of_mem_range`, `actual_proj_res_bound_global_lip`, `actual_proj_res_bound_of_mem_S`, `exists_nonlinear_lsi_bound_witness` |
| Section 3.2 (Proposition 1 & Statement 2 counterexamples) | `Papers/arxiv_2601_11397/ErrataCounterexamples.lean` | `proposition_counterexample_euclidean`, `proposition_counterexample_linear_manifold`, `fact_actual_proj_res_counterexample_euclidean`, `fact_actual_proj_res_unrepaired_counterexample` |
| Section 4.1 (Encoder-decoder loss, Table 1, Figure 3) | `Papers/arxiv_2601_11397/NumericalModels.lean` | `frobeniusNorm`, `edLoss`, `matrixPairLoss`, `colMaskMat`, `colMaskMat_best_approx`, `colMask_lsi_error_bound`, `ctPRect`, `ctPRectTilde`, `ctPRand`, `ctPRandTilde`, `relReconError`, `relResidualEstimate`, `relAutoencodedDataDiff`, `relResidualEstimate_lsi_le` |
| Section 4.2 (ResNet-ASPP Eq. (15), M-LSI Eq. (16)) | `Papers/arxiv_2601_11397/ResNetAndMLSI.lean` | `resnetBlockStep`, `heteroResNetBlockStep`, `resnetEncoderFold`, `isSeismicTransitionLayer`, `seismicResNetChannels`, `seismicResNet_schedule`, `resnetEncoderFold_lipschitz`, `seismicResNet_encoderFold_lipschitz`, `seismicLevelEncoder`, `seismicThreeLevelEncoder`, `seismicThreeLevelEncoder_lipschitz`, `vpaeDiagCov`, `posDef_vpaeDiagCov`, `vpaeReparam`, `vpaeReparamRV`, `integral_vpaeReparamRV`, `secondMomentMatrix_vpaeReparamRV_sub`, `covMatrix_map_vpaeReparamRV`, `IsModelBasedLSIMin`, `modelBasedLSI_proj_res_bound`, `annPairedAutoencoder`, `exists_relu_ann_pairedAutoencoder` |
| Umbrella export | `Papers/arxiv_2601_11397.lean` | Re-exports all six paper modules |

Supporting general-purpose rectangular SVD, square Gram inversion, unitary Moore–Penrose pseudoinverse equivariance, and coordinate least-squares results are housed in `PaperLib/NumericalAnalysis/LinearAlgebra/UnitaryGramPinv.lean`.
