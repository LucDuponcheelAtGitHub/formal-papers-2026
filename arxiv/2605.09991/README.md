# Optimizer-Induced Mode Connectivity: From AdamW to Muon (`arXiv:2605.09991v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Optimizer-Induced Mode Connectivity: From AdamW to Muon** by Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang, and Mert Pilanci (`arXiv:2605.09991v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the source preprint *Optimizer-Induced Mode Connectivity: From AdamW to Muon* (`arXiv:2605.09991v1`), together with their machine-checked counterexamples in `Papers/arxiv_2605_09991/Errata.lean` and amended theorems in `Papers/arxiv_2605_09991/ImplicitBias.lean` and `Papers/arxiv_2605_09991/FiniteWidthSeparation.lean`.

---

### 1. Decoupled AdamW KKT Stationarity (Proposition A.2)

- **Compiled statement**: Proposition A.2 writes the decoupled AdamW update with a general denominator offset $\epsilon$ in $\sqrt{v_{k+1}} + \epsilon$ without restricting to $\epsilon = 0$, and asserts that any convergent limit $(W, \alpha)$ is a KKT point of $\min_{W, \alpha} \mathcal{L}(W, \alpha)$ subject to $\max\{\|W\|_{\max}, \|\alpha\|_\infty\} \le 1 / \lambda$, citing Theorem 1.1 of Xie and Li (2024).
- **Analysis**: Theorem 1.1 of Xie and Li (2024) establishes KKT stationarity for AdamW without numerical offset ($\epsilon = 0$). When $\epsilon > 0$, a convergent limit point $(W^*, \alpha^*)$ still satisfies the $\ell_\infty$ bound $\max\{\|W^*\|_{\max}, \|\alpha^*\|_\infty\} \le 1 / \lambda$, because each coordinate satisfies the fixed-point equation
  $$
    \lambda \theta_j^* + \frac{g_j^*}{|g_j^*| + \epsilon} = 0,
  $$
  whose second term has magnitude strictly less than $1$ whenever $\epsilon > 0$. Consequently, if $g_j^* \ne 0$ and $\epsilon > 0$, then $|\theta_j^*| = |g_j^*| / (\lambda(|g_j^*| + \epsilon)) < 1 / \lambda$ lies strictly in the interior of the box $[-1/\lambda, 1/\lambda]$, so complementary slackness forces all box multipliers to vanish while $\nabla \mathcal{L}(\theta^*) = g^* \ne 0$, violating KKT stationarity.
- **Counterexample (`erratum_appxprop2_adamW_eps_pos` in `Errata.lean`)**: On the realizable two-layer ReLU squared-loss problem $n = d = m = 1$, $X = [1]$, $y = 5/4$, $\mathcal{L}(W, \alpha) = \frac{1}{2}((XW)_+ \alpha - y)^2$ with $\lambda = 1$, $\eta = 1/2 \in (0, 1/\lambda)$, $\beta_1 = 1/4 \le \beta_2 = 1/2 < 1$, and $\epsilon = 1/2 > 0$, the constant trajectory $W_k = [1/2]$, $\alpha_k = [1/2]$ ($m_k = [-1/2, -1/2]$, $v_k = [1/4, 1/4]$) satisfies exact gradient updates and converges to $(W^*, \alpha^*) = ([1/2], [1/2])$, which is strictly interior to $[-1, 1]^2$ with $\nabla \mathcal{L}(W^*, \alpha^*) = (-1/2, -1/2) \ne 0$ and therefore is not a KKT point.
- **Formalized resolution (`ImplicitBias.lean`)**:
  - `appxprop2_adamW_norm_le_inv_lambda`: proves $\max\{\|W^*\|_{\max}, \|\alpha^*\|_\infty\} \le 1 / \lambda$ for all $\epsilon \ge 0$.
  - `appxprop2_adamW_eps_fixedPoint`: proves $\lambda \theta_j^* + g_j^* / (|g_j^*| + \epsilon) = 0$ for all $\epsilon > 0$.
  - `appxprop2_adamW_kkt_of_eps_zero` and `appxprop2_adamW_kkt_contDiff`: prove full KKT stationarity for `adamWBoxNLP` at $\epsilon = 0$.

---

### 2. Asymptotic Value of $R_{\mathrm{op}}(\mathcal{C}_{h_2 \mid -h_2})$ at $L = \sqrt{d}/2$ (Proposition A.15)

- **Compiled statement**: In Proposition A.15, the general formula proves $R_{\mathrm{op}}(\mathcal{C}_{h_2 \mid -h_2}) = \sqrt{2L}$ for $1 < L < \sqrt{d}$, and the proof substitutes $L = \sqrt{d}/2$ to obtain $R_{\mathrm{op}}(\mathcal{C}_{h_2 \mid -h_2}) = \sqrt{2 \cdot (\sqrt{d}/2)} = d^{1/4}$. However, the displayed formula in the asymptotic specialization of Proposition A.15 writes $R_{\mathrm{op}}(\mathcal{C}_{h_2 \mid -h_2}) = \frac{d^{1/4}}{\sqrt{2}}$.
- **Counterexample (`erratum_prop5_computation_Rop_min` in `Errata.lean`)**: For every $d \ge 16$ at $L = \sqrt{d}/2$, `compOpVal d L (h2 d)` equals $d^{1/4}$ and is strictly unequal to $d^{1/4} / \sqrt{2}$ (for example, at $d = 16$ and $L = 2$, $\sqrt{2L} = 2 = 16^{1/4} \ne \sqrt{2}$).
- **Formalized resolution (`FiniteWidthSeparation.lean`)**: `prop5_computation_asymptotic` proves the exact value `R_op_1 d (Real.sqrt d / 2) = (d : ℝ) ^ (1 / 4 : ℝ)` (and exact runner-up formulas without $o(1)$ shorthand) for all $d \ge 16$.

---

### 3. Strict Runner-Up Upper Bounds in the Finite-Width Separation (Theorem A.4)

- **Compiled statement**: Theorem A.4 states non-strict upper bounds $R_{\mathrm{op}}^{(1)} \le \frac{1}{\lambda_{\mathrm{Muon}}} \le R_{\mathrm{op}}^{(2)}$ and $R_{\max}^{(1)} \le \frac{1}{\lambda_{\mathrm{AdamW}}} \le R_{\max}^{(2)}$, whereas its proof explicitly invokes strict upper bounds $R_{\mathrm{op}}^{(1)} \le \frac{1}{\lambda_{\mathrm{Muon}}} < R_{\mathrm{op}}^{(2)}$ and $R_{\max}^{(1)} \le \frac{1}{\lambda_{\mathrm{AdamW}}} < R_{\max}^{(2)}$ to exclude runner-up components.
- **Analysis**: Because the component norm infima $R_{\mathrm{op}}(\mathcal{C}_{\sigma \mid -\sigma})$ and $R_{\max}(\mathcal{C}_{\sigma \mid -\sigma})$ are attained on each component, setting $1 / \lambda_{\mathrm{Muon}} = R_{\mathrm{op}}^{(2)}$ admits solutions in the runner-up component, breaking component containment, same-optimizer connectivity modulo neuron permutation, and (when the runner-up component coincides with $\mathcal{C}_{\pm h_1 \mid \mp h_1}$) cross-optimizer separation.
- **Counterexample (`erratum_appxt1_nonstrict_upper_bound` in `Errata.lean`)**: At $d = 4$, $L = 3/2 \in (1, \sqrt{4})$, $\lambda_{\mathrm{Muon}} = 1/2$ ($1 / \lambda_{\mathrm{Muon}} = 2 = R_{\mathrm{op}}^{(2)}$), and $\lambda_{\mathrm{AdamW}} = 1$ ($1 / \lambda_{\mathrm{AdamW}} = 1 = R_{\max}^{(1)} < R_{\max}^{(2)}$), the parameter pair $W_1 = \frac{1}{\sqrt{2}}[\mathbf{1}_4, -\mathbf{1}_4]$, $\alpha_1 = (\sqrt{2}, \sqrt{2})$ lies in $\mathcal{C}_{h_1 \mid -h_1} \cap \mathcal{O}_{\|\cdot\|_{\mathrm{op}}}(\lambda_{\mathrm{Muon}})$. Thus $\mathcal{O}_{\|\cdot\|_{\mathrm{op}}}(\lambda_{\mathrm{Muon}}) \not\subseteq \mathcal{C}_{h_2 \mid -h_2} \sqcup \mathcal{C}_{-h_2 \mid h_2}$, two solutions in $\mathcal{O}_{\|\cdot\|_{\mathrm{op}}}(\lambda_{\mathrm{Muon}})$ cannot be joined in $\mathcal{O}$ even modulo neuron swap, and $(W_1, \alpha_1) \in \mathcal{O}_{\|\cdot\|_{\mathrm{op}}}(\lambda_{\mathrm{Muon}})$ connects by a zero-loss path in $\mathcal{C}_{h_1 \mid -h_1}$ to $([\mathbf{1}_4, -\mathbf{1}_4], (1, 1)) \in \mathcal{O}_{\|\cdot\|_{\max}}(\lambda_{\mathrm{AdamW}})$.
- **Formalized resolution (`FiniteWidthSeparation.lean`)**: `appxt1_finiteWidth_construction` requires the strict upper bounds `1 / lam_Muon < R_op_2 d L` and `1 / lam_AdamW < R_max_2 d L` used in the proof of Theorem A.4, and `t1_finiteWidth_construction` instantiates those strict bounds unconditionally at $d = 16$, $L = 2$, $\lambda_{\mathrm{Muon}} = 1/2$, $\lambda_{\mathrm{AdamW}} = 1$.

## Source & Attribution

- **Title**: *Optimizer-Induced Mode Connectivity: From AdamW to Muon*
- **Author(s)**: Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang, Mert Pilanci
- **Copyright**: Copyright © 2026 Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang, Mert Pilanci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09991 (`arXiv:2605.09991v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, assumptions, lemmas, propositions, and theorems in Sections 2–3 and Appendix A of `arXiv:2605.09991v1`, together with machine-checked counterexamples and amended statements for three statement discrepancies documented in `## Formalization Notes`. Section 4 and Appendix B report empirical GPT-2 training experiments, singular-value histograms, and out-of-distribution loss-barrier plots and contain no mathematical theorems.
- **Namespace**: Every declaration resides inside `namespace Papers.arxiv_2605_09991`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_09991/Defs.lean` | Matrix and vector norms (`matMaxNorm`, `matEntryL1Norm`, `matFrobNorm`, `matOpNorm`, `matNuclearNorm`, `vecInfNorm`, `vecTwoNorm`, `vecOneNorm`), two-layer ReLU networks (`twoLayerReLU`, `twoLayerSqLoss`, `TwoLayerRealizable`), hyperplane arrangement patterns (`actPattern`, `patternsFinset`, `patternCount`), regularized solution sets (`regSolSet`, `twoLayerRegSolSet`, `zeroLossSet`), connectivity predicates (`IsIntraConnected`, `IsInterConnected`), non-mergeable and equalized solution sets, and convexified `(t, s)` sets (`convexifiedSet`). |
| `Papers/arxiv_2605_09991/ImplicitBias.lean` | Dual-norm identities (`dualSeminorm_joint_eq_max`, `dualSeminorm_nuclearSeminorm_eq_matOpNorm`, `dualSeminorm_l2_eq_l2`, `dualSeminorm_frobSeminorm_eq_matFrobNorm`, `dualSeminorm_l1Mat_eq_matMaxNorm`, `dualSeminorm_l1Vec_eq_vecInfNorm`), exact Lion-`K` limit set (`prop_exact`), and decoupled weight-decay KKT stationarity for AdamW (`ε = 0`), Lion-`K`, and Muon (`appxprop2_adamW_kkt_of_eps_zero`, `appxprop2_adamW_kkt_contDiff`, `appxprop2_lionK_kkt`, `appxprop2_lionK_kkt_contDiff`, `appxprop2_muon_kkt`, `appxprop2_muon_kkt_contDiff`). |
| `Papers/arxiv_2605_09991/IntraRot.lean` | Sparse-solution connectivity (`lemma1_smaller`), continuous neuron-merging reduction (`prop3_reduction`), and intra-optimizer connectivity for Normalized GD with Momentum and Muon at width `m ≥ 4 P` (`thm1_intra_rot`). |
| `Papers/arxiv_2605_09991/IntraSignum.lean` | Dickson's lemma on minimal convexified `(t, s)` supports (`prop5_dickson`), minimal-support lifting (`prop4_connectPandTh`), $\ell_1$-equalization and sparsity reduction (`prop6_l1reduction_card`, `prop6_l1reduction_path`), and intra-optimizer connectivity for Signum and AdamW (`thm2_intra_signum`). |
| `Papers/arxiv_2605_09991/InterConnectivity.lean` | Critical fitting regularization (`appxlem2_regcrit_fit`), connected `(m, λ)` regimes (`appxprop7_regime_FOP`, `appxprop8_signum_reg`, `prop9_nontrivial_l1`), and large-width inter-optimizer connectivity overlap and `λ₂*(λ₁)` phase transition (`thm_inter_connectivity_overlap`, `thm_inter_connectivity_disjoint`). |
| `Papers/arxiv_2605_09991/FiniteWidth.lean` | Path-connectivity and finiteness of connected components of `zeroLossSet` (`connectedComponentIn_zeroLossSet_eq_pathComponentIn`, `prop2_connectivity`, `prop2_connectivity_components`), width-2 orthogonality barrier (`prop1_barrier`), component decomposition and counts `2 ^ d` and `2 ^ (d - 1)` (`appxp2_connectedComponentChar`), and closed-form norm infima on `C(p, q)` (`regInf_compPair`, `regOp_compPair`, `regOp_compPair_eq_max_norm`). |
| `Papers/arxiv_2605_09991/FiniteWidthSeparation.lean` | Component norm formulas for `y = 1_{2d}` (`prop4_formula_Rinf`, `prop4_formula_Rop`), explicit invertible matrix `A_mat` and inverse `B_mat`, minimizer and runner-up formulas (`prop5_computation_minimizers`, `prop5_computation_runners`, `prop5_computation_asymptotic`), and width-2 separation between AdamW and Muon with squared-loss barrier `≥ 1 / 2` (`appxt1_finiteWidth_construction`, `t1_finiteWidth_construction`). |
| `Papers/arxiv_2605_09991/Errata.lean` | Genuine-carrier counterexamples for the three statement discrepancies in `## Formalization Notes` (`erratum_appxprop2_adamW_eps_pos`, `erratum_prop5_computation_Rop_min`, `erratum_appxt1_nonstrict_upper_bound`) and intended-domain joint satisfiability witnesses (`nonvacuity_large_width_disjoint_and_overlap`). |

## Source Correspondence

| Source item (`arXiv:2605.09991v1`) | Lean declaration(s) |
|:--- |:--- |
| Definition 3.1 (regularized solution sets), intra-/inter-connectivity, and realizability assumption | `regSolSet`, `twoLayerRegSolSet`, `IsIntraConnected`, `IsInterConnected`, `TwoLayerRealizable` |
| Lemma 3.1 / Lemma A.1 | `lemma1_smaller` |
| Proposition 3.1 / Proposition A.3 | `prop3_reduction` |
| Theorem 3.1 / Theorem A.1 | `isPreconnected_regSolSet_of_ge`, `thm1_intra_rot` |
| Proposition A.4 | `prop5_dickson` |
| Proposition A.5 | `prop4_connectPandTh` |
| Proposition 3.2 / Proposition A.6 | `prop6_l1reduction_card`, `prop6_l1reduction_path` |
| Theorem 3.2 / Theorem A.2 | `isPreconnected_regSolSet_maxRegNorm_of_ge`, `thm2_intra_signum` |
| Lemma A.2 | `appxlem2_regcrit_fit` |
| Proposition A.7 | `appxprop7_regime_FOP`, `appxprop7_regime_FOP_intra` |
| Proposition A.8 | `appxprop8_signum_reg` |
| Proposition A.9 | `prop9_nontrivial_l1`, `prop9_nontrivial_l1_intra` |
| Theorem 3.3 / Theorem A.3 | `thm_inter_connectivity_overlap`, `thm_inter_connectivity_overlap_loss`, `thm_inter_connectivity_disjoint`, `thm_inter_connectivity_disjoint_loss` |
| Proposition 3.3 / Proposition A.10 | `prop2_connectivity`, `prop2_connectivity_components` |
| Proposition A.11 | `prop1_barrier` |
| Proposition A.12 | `appxp2_connectedComponentChar` |
| Proposition A.13 (norm infima on $\mathcal{C}(p, q)$) | `regInf_compPair`, `regOp_compPair`, `regOp_compPair_eq_max_norm` |
| Proposition A.14 | `prop4_formula_Rinf`, `prop4_formula_Rop` |
| Proposition A.15 | `prop5_computation_minimizers`, `prop5_computation_runners`, `prop5_computation_asymptotic` |
| Theorem 3.4 / Theorem A.4 | `appxt1_finiteWidth_construction`, `t1_finiteWidth_construction` |
| Proposition A.1 | `prop_exact` |
| Proposition A.2 | `appxprop2_adamW_norm_le_inv_lambda`, `appxprop2_adamW_eps_fixedPoint`, `appxprop2_adamW_kkt_of_eps_zero`, `appxprop2_adamW_kkt_contDiff`, `appxprop2_lionK_kkt`, `appxprop2_lionK_kkt_contDiff`, `appxprop2_muon_kkt`, `appxprop2_muon_kkt_contDiff` |
