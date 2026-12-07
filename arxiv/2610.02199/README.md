# TACO: Ternary Absolute-max Column-wise One-sparse Optimizer for LLM Fine-Tuning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **TACO** (`arXiv:2610.02199v2`), isolated inside `namespace Papers.arxiv_2610_02199` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing `arXiv:2610.02199v2` (*TACO: Ternary Absolute-max Column-wise One-sparse Optimizer for LLM Fine-Tuning* by Jichao Jiang, Cristian McGee, El Houcine Bergou, HanQin Cai, and Aritra Dutta), together with Lean counterexamples on canonical matrix carriers and the corresponding amended statements.

---

### 1. Sign of the Multilayer Steepest-Descent Minimizer (Appendix A.1.1)

- **Source location (`arXiv:2610.02199v2`)**: `Appendix.tex`, Section A.1.1 (*Multilayer analysis*), lines 83–98.
- **Note**: Lines 83–85 pose the multilayer linear steepest-descent problem over $W = (W^{(1)}, \dots, W^{(L)}) \in \mathbb{R}^{m_1 \times n_1} \times \cdots \times \mathbb{R}^{m_L \times n_L}$ equipped with $\mathcal{N}(D) = \max_\ell \|D^{(\ell)}\|_{(1, n_\ell \to 1, m_\ell)}$:
  $$\min_{D} \sum_{\ell=1}^L \langle G^{(\ell)}, D^{(\ell)} \rangle_F \quad \text{s.t. } \mathcal{N}(D) \le 1.$$
  Lines 91–94 then write
  $$D^{(\ell)} = \frac{m_\ell}{n_\ell} \mathcal{S}(G^{(\ell)}), \quad \ell = 1, \dots, L,$$
  followed in lines 96–98 by the parameter update $W_{t+1}^{(\ell)} = W_t^{(\ell)} - \eta_t D_t^{(\ell)}$. While the unsigned step direction $D_t^{(\ell)} = \frac{m_\ell}{n_\ell}\mathcal{S}(G_t^{(\ell)})$ is subtracted in line 97 to produce descent, it maximizes rather than minimizes the linear objective in line 84 whenever $G \ne 0$: since $\langle G^{(\ell)}, \mathcal{S}(G^{(\ell)}) \rangle_F = \sum_j \|g_j^{(\ell)}\|_\infty \ge 0$, the unsigned tuple achieves $+\mathcal{N}^*(G) > 0$, whereas the feasible minimum is $-\mathcal{N}^*(G) < 0$, attained by $D_\star^{(\ell)} = -\frac{m_\ell}{n_\ell}\mathcal{S}(G^{(\ell)})$ (matching the single-layer minimizer $D^\star = -\frac{m}{n}\mathcal{S}(G)$ in `taco.tex`, line 321).
- **Lean counterexamples**:
  - `Papers.arxiv_2610_02199.erratum_multilayer_sign_counterexample` (`Papers/arxiv_2610_02199/Selector.lean`): single-layer witness showing $\mathcal{N}(D_{\mathrm{pos}}) \le 1$, $\mathcal{N}(D_{\mathrm{neg}}) \le 1$, $\langle G, D_{\mathrm{pos}} \rangle_F = +1$, and $\langle G, D_{\mathrm{neg}} \rangle_F = -1 < +1$.
  - `Papers.arxiv_2610_02199.erratum_multilayer_two_layer_counterexample` (`Papers/arxiv_2610_02199/Selector.lean`): two-layer rectangular witness ($2 \times 3$ and $3 \times 2$) with $0 < \mathcal{N}^*(G)$, showing $\langle G, D_{\mathrm{pos}} \rangle_F = +\mathcal{N}^*(G)$ and $\langle G, D_{\mathrm{neg}} \rangle_F = -\mathcal{N}^*(G) < \langle G, D_{\mathrm{pos}} \rangle_F$.
- **Formalized statement**:
  - `Papers.arxiv_2610_02199.multilayer_local_minimizer` (`Papers/arxiv_2610_02199/Selector.lean`) proves that $D_\star^{(\ell)} = -\frac{m_\ell}{n_\ell}\mathcal{S}(G^{(\ell)})$ satisfies $\mathcal{N}(D_\star) \le 1$, $\sum_\ell \langle G^{(\ell)}, D_\star^{(\ell)} \rangle_F = -\mathcal{N}^*(G)$, and $\sum_\ell \langle G^{(\ell)}, D_\star^{(\ell)} \rangle_F \le \sum_\ell \langle G^{(\ell)}, D^{(\ell)} \rangle_F$ for all $D$ with $\mathcal{N}(D) \le 1$, while `multilayerTacoStep` formalizes the parameter update $W^{(\ell)} - \eta D_t^{(\ell)}$ using the unsigned direction $D_t^{(\ell)} = \frac{m_\ell}{n_\ell}\mathcal{S}(G_t^{(\ell)})$.

---

### 2. Zero-Column Case in the Spectral Norm Identity and $\mu$P Scaling (Section 4 & Appendix A.2)

- **Source location (`arXiv:2610.02199v2`)**: `taco.tex`, Assumption 4 (lines 444–446) and Theorem 4 (lines 448–454); `Appendix.tex`, Theorem 4 and proof, lines 351–377.
- **Note**: Assumption 4 defines $c_i$ as the number of columns of $G \in \mathbb{R}^{m \times n}$ whose TACO winner lies in row $i$, and Theorem 4 (`taco.tex` line 449; `Appendix.tex` lines 353 and 369–372) states that $D = \frac{m}{n}\mathcal{S}(G)$ satisfies
  $$\|D\|_2 = \frac{m}{n}\sqrt{\max_i c_i}$$
  for every $G \in \mathbb{R}^{m \times n}$ (with `Appendix.tex` line 362 writing $\mathcal{S}(G)\mathcal{S}(G)^\top = \mathrm{diag}(c_1, \dots, c_m)$ and line 372 noting that the identity holds for every $G$ without assumptions). By the definition of the ternary selector (`taco.tex` lines 313–318, equation (4), $\mathcal{S}(G)_{ij} = \mathrm{sign}(G_{ij})$ if $i = i_j$ and $0$ otherwise, with $\mathrm{sign}(0) = 0$; cf. `Appendix.tex` line 192), an identically zero column $g_j = 0$ still selects a winning row $i_j \in \arg\max_i |G_{ij}|$ (contributing $+1$ to $c_{i_j}$), but sets $\mathcal{S}(G)_{i_j, j} = \mathrm{sign}(0) = 0$, contributing $0$ rather than $1$ to $(\mathcal{S}(G)\mathcal{S}(G)^\top)_{i_j, i_j}$. Consequently, $(\mathcal{S}(G)\mathcal{S}(G)^\top)_{ii}$ equals the active winner count $c_i^{\mathrm{act}}(G) = |\{j : i_j = i \text{ and } G_{i_j, j} \ne 0\}|$; this coincides with $c_i(G)$ when every column of $G$ is nonzero, but can differ when $G$ has zero columns.
- **Lean counterexamples**:
  - `Papers.arxiv_2610_02199.erratum_mup_zero_matrix_counterexample` (`Papers/arxiv_2610_02199/SpectralScaling.lean`): for $G = 0 \in \mathbb{R}^{2 \times 2}$, $\max_i c_i(G) = 2$ and $\frac{m}{n}\sqrt{\max_i c_i(G)} = \sqrt{2}$, whereas $\|D\|_2 = 0$.
  - `Papers.arxiv_2610_02199.erratum_mup_zero_col_counterexample` (`Papers/arxiv_2610_02199/SpectralScaling.lean`): for the nonzero matrix $G = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$, $\max_i c_i(G) = 2$ and $\frac{m}{n}\sqrt{\max_i c_i(G)} = \sqrt{2}$, whereas $\|D\|_2 = 1 \ne \sqrt{2}$.
  - `Papers.arxiv_2610_02199.erratum_mup_balanced_asymptotic_counterexample` (`Papers/arxiv_2610_02199/SpectralScaling.lean`): for the sequence of nonzero $2 \times 2(k+1)$ matrices $G_k = E_{0,0}$ ($k \ge 0$), raw winner counts satisfy Assumption 4 ($\max_i c_i(G_k) = 2(k+1) = \Theta(n_k / m_k)$ as $k \to \infty$), yet $\|D_k\|_2 = (k+1)^{-1}$ fails both $\|D_k\|_2 = \frac{m_k}{n_k}\sqrt{\max_i c_i(G_k)}$ and $\|D_k\|_2 = \Theta(\sqrt{m_k / n_k})$.
- **Amended statements**:
  - Under the nonzero-column hypothesis ($\forall j, \exists i, G_{ij} \ne 0$): `tacoSelectorWith_mul_transpose_of_cols_ne_zero`, `l2_opNorm_tacoDirection_eq`, `taco_mup_scaling_iff`, and `taco_mup_scaling_of_balanced` (`Papers/arxiv_2610_02199/SpectralScaling.lean`) establish $\mathcal{S}(G)\mathcal{S}(G)^\top = \mathrm{diag}(c_1, \dots, c_m)$, $\|D\|_2 = \frac{m}{n}\sqrt{\max_i c_i}$, and $\|D_k\|_2 = \Theta(\sqrt{m_k / n_k}) \iff \max_i c_i(G_k) = \Theta(n_k / m_k)$.
  - For arbitrary matrices $G$ (allowing zero columns): `tacoSelectorWith_mul_transpose_eq_diagonal`, `l2_opNorm_tacoDirectionWith_eq_active`, and `taco_mup_scaling_active_iff` (`Papers/arxiv_2610_02199/SpectralScaling.lean`) establish the exact Gram identity, spectral-norm formula, and $\mu$P scaling equivalence in terms of active winner counts `activeWinnerCount`.

## Source & Attribution

- **Title**: *TACO: Ternary Absolute-max Column-wise One-sparse Optimizer for LLM Fine-Tuning*
- **Author(s)**: Jichao Jiang, Cristian McGee, El Houcine Bergou, HanQin Cai, Aritra Dutta
- **Copyright**: Copyright © 2026 Jichao Jiang, Cristian McGee, El Houcine Bergou, HanQin Cai, Aritra Dutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02199 (`arXiv:2610.02199v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical content of `arXiv:2610.02199v2` across Sections 3–5 (`taco.tex`, `TACOalgorithm.tex`, `Figures/hk_then_selector_cleanlabels.pdf`) and Appendix A (`Appendix.tex` lines 27–460) under standard Lean axioms, with zero external megatheorems or open-conjecture hypotheses:

- **Section 3 & Appendix A.1 (Steepest-descent geometry, TACO selector, nonconvex stationarity, and multilayer extension)**: dimension-normalized vector norms $\|x\|_{r,d}$, induced $(p,n \to q,m)$ matrix operator norms, the TACO norm $\|D\|_{(1,n \to 1,m)} = \frac{n}{m}\max_j \|d_j\|_1$ and its dual $\|G\|_{(1,n \to 1,m)^*} = \frac{m}{n}\sum_j \|g_j\|_\infty$, the ternary columnwise one-sparse selector $\mathcal{S}(G)$, exact local linear minimization over the unit TACO ball (alongside Muon's polar-factor minimizer over the spectral ball), nonconvex descent and $\mathcal{O}(\varepsilon^{-2})$ first-order stationarity (Theorem 1), and product-space multilayer geometry.
- **Section 4 & Appendix A.2 (Continuation geometry, implicit bias, layerwise fine-tuning, least-squares example, and $\mu$P spectral scaling)**: rank-1 affine continuation manifolds $\mathcal{C}(W_0, w)$, coherent rank-1 gradient factorization for $F(W) = \phi(Wz)$, equivalence of TACO and zero-$\epsilon$ Adam continuation trajectories and limiting solutions (Theorem 2), separation from Muon's polar-factor continuation trajectory and endpoint (Theorem 3), inductive depth-$L$ sequential layerwise network equivalence (Remark 4), minimum max-norm vs. minimum spectral-norm displacement optimality in the least-squares specialization $F_{\mathrm{LS}}(W) = \frac{1}{2}\|Wz - u^\star\|_2^2$ with an explicit $2 \times 3$ joint trajectory witness, and width-dependent $\mu$P spectral scaling (Theorem 4).
- **Section 5 & Appendix A.3 (Dynamic heavy-hitter hard thresholding and sparse gradient history)**: columnwise top-$k$ hard thresholding $\mathcal{H}_k$ (including exact selector preservation $\mathcal{S}(\mathcal{H}_k(X)) = \mathcal{S}(X)$ for $k \ge 1$ and the concrete $8 \times 6$ workflow of Figure 2), and dense-vs.-sparse EMA winner-margin preservation under $\gamma_{t,j} > 2\varepsilon_{t,j}$ (Theorem 5).

Empirical LLM fine-tuning experiments, memory/throughput measurements, and hyperparameter ablation tables in Section 6 (`taco.tex` lines 637–883) and Appendix B (`Appendix.tex` lines 465–688) contain no mathematical theorems or proofs and are outside the scope of this formalization. Two minor statement discrepancies in `arXiv:2610.02199v2` (an omitted leading minus sign in the displayed multilayer minimizer in Appendix A.1.1, and the zero-column case in the spectral norm identity of Theorem 4) are documented with counterexamples and amended statements in `## Formalization Notes`.

## Canonical Upstream Carriers

All definitions and theorems are stated directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Real matrices `Matrix m n ℝ`, `Matrix.mulVec`, `Matrix.vecMulVec`, `Matrix.single`, `Matrix.diagonal`, and `Matrix.trace` (`Mathlib.Analysis.CStarAlgebra.Matrix`).
- Matrix operator, Frobenius, and elementwise max norms via `Matrix.Norms.Operator`, `Matrix.Norms.L2Operator`, `Matrix.Norms.Elementwise`, `WithLp`, `EuclideanSpace`, and `TauCeti.Analysis.Matrix.Frobenius`.
- Fréchet derivatives `fderiv` / `HasFDerivAt` / `Differentiable` (`Mathlib.Analysis.Calculus.FDeriv.Basic`), real sign `Real.sign` (`Mathlib.Basic.Real.Sign`), and asymptotic $\Theta$-equivalence `Asymptotics.IsTheta` (`Mathlib.Analysis.Asymptotics.Theta`).
- Canonical Adam optimizer state and step `Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamStep` (`PaperLib.Optimization.FirstOrder.Adam`).
- Canonical matrix polar factor and compact thin SVD `Matrix.polarFactor`, `Matrix.CompactSVD`, `Matrix.canonicalThinSVD` (`PaperLib.Analysis.MatrixSign.PolarFactor`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_02199.lean` | Paper root import file | Exports all nine leaf modules in `namespace Papers.arxiv_2610_02199` |
| `Papers/arxiv_2610_02199/Geometry.lean` | Section 3 (`taco.tex` lines 213–310) | `normalizedLpNorm`, `inducedOpNorm`, `opNormOneTo`, `opNormOneTo_eq_sup`, `tacoNorm`, `tacoNorm_eq`, `tacoNorm_eq_linfty_opNorm_transpose`, `spectralNormalizedOpNorm_eq`, `frobInner`, `tacoDualNorm`, `tacoDualNorm_eq`, `abs_frobInner_le_tacoDualNorm_mul_tacoNorm` |
| `Papers/arxiv_2610_02199/Selector.lean` | Section 3 (`taco.tex` lines 311–340), Section 5 (`taco.tex` lines 545–550), Appendix A.1.1 & A.2 (`Appendix.tex` lines 72–99, line 188) | `IsArgmaxAbs`, `rowIndexPick`, `tacoSelectorWith`, `tacoSelector`, `tacoDirectionWith`, `tacoDirection`, `taco_local_minimizer`, `heavyHitter`, `tacoSelector_heavyHitter`, `multilayerNorm`, `multilayerDualNorm_eq`, `multilayer_local_minimizer`, `erratum_multilayer_two_layer_counterexample`, `multilayerTacoStep` |
| `Papers/arxiv_2610_02199/Convergence.lean` | Section 3 (Theorem 1, `taco.tex` lines 337–366) & Appendix A.1 (Theorem 1, `Appendix.tex` lines 31–70) | `matGrad`, `descent_inequality`, `vanillaTacoIterates`, `objGap`, `taco_convergence_general`, `vanillaTaco_convergence_general`, `taco_convergence_const`, `vanillaTaco_convergence_const`, `IsTacoEpsStationary`, `vanillaTaco_convergence_eps_stationary` |
| `Papers/arxiv_2610_02199/Continuation.lean` | Section 4 (Theorem 2, `taco.tex` lines 386–432), Algorithm 1 (`TACOalgorithm.tex`), Appendix A.2 (`Appendix.tex` lines 101–199, 261–271, 337–345) | `continuationSet`, `isClosed_continuationSet`, `continuationSet_unique_target`, `continuationSet_eq_iff_pos_smul`, `coherent_matGrad`, `practicalTacoState`, `practicalTacoWeight_eq_vanilla`, `adamProxyStep`, `adamProxyWeight`, `taco_adam_continuation_equiv`, `vanillaTaco_adam_continuation_equiv` |
| `Papers/arxiv_2610_02199/MuonSeparation.lean` | Section 3 (equation (2), `taco.tex` lines 274–281), Section 4 (Theorem 3, `taco.tex` lines 433–436), Appendix A.2 (Theorem 3, `Appendix.tex` lines 149–160, 201–218, 266–270) | `muon_local_minimizer_of_svd`, `muon_local_minimizer_polar`, `polarFactor_vecMulVec`, `muonProxyStep`, `muonProxyWeight`, `muon_continuation_limit`, `muon_continuation_separation`, `muon_ne_taco_endpoint_of_not_pos_smul` |
| `Papers/arxiv_2610_02199/LayerwiseNetwork.lean` | Appendix A.2 (Remark 4, `Appendix.tex` lines 222–235) | `layerwiseHidden`, `layerwiseLoss`, `layerwiseStagePhi`, `layerwiseLoss_update_eq`, `differentiable_layerwiseStagePhi`, `layerwise_taco_adam_equiv` |
| `Papers/arxiv_2610_02199/LeastSquares.lean` | Appendix A.2 (`Appendix.tex` lines 240–345) | `leastSquaresObj`, `matGrad_leastSquaresObj`, `taco_min_maxNorm_correction`, `muon_min_spectralNorm_correction`, `leastSquaresObj_smooth`, `ls_vanillaTaco_convergence_witness`, `ls_example_joint_witness_and_norms`, `signGDIterates`, `vecMulVec_sign_ne_comm` |
| `Papers/arxiv_2610_02199/SpectralScaling.lean` | Section 4 (Assumption 4, Theorem 4, `taco.tex` lines 444–461) & Appendix A.2 (Theorem 4, `Appendix.tex` lines 346–380) | `winnerCount`, `activeWinnerCount`, `tacoSelectorWith_mul_transpose_eq_diagonal`, `l2_opNorm_tacoDirection_eq`, `taco_mup_scaling_iff`, `taco_mup_scaling_of_balanced`, `taco_mup_single_row_concentration`, `taco_mup_scaling_active_iff`, `erratum_mup_balanced_asymptotic_counterexample` |
| `Papers/arxiv_2610_02199/SparseHistory.lean` | Section 5 (Figure 2, `taco.tex` lines 542–553, 569–630) & Appendix A.3 (Theorem 5, `Appendix.tex` lines 381–460) | `denseEMAHistory`, `sparseEMAHistory`, `historyApproxErr`, `winnerMargin`, `taco_exact_history_preservation`, `fig2Gradient`, `fig2History`, `fig2Selector`, `fig2_heavyHitter_selector_eq`, `sparse_history_strict_error_witness` |
