# Structured Proper Loss Geometries for Multiclass Classification (`arXiv:2606.29471v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical formulations, curvature envelopes, proper-scoring guarantees, and conditional-target displacement bounds from Soumyadip Sarkar's preprint *"Structured Proper Loss Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation"* (`arXiv:2606.29471v1`).

## Source & Attribution

- **Title**: *Structured Proper Loss Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation*
- **Author(s)**: Soumyadip Sarkar
- **Copyright**: Copyright © 2026 Soumyadip Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29471 (`arXiv:2606.29471v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All theoretical definitions, propositions, theorems, and proofs in **Section 3** and **Appendix A** of `arXiv:2606.29471v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 3.1 & Appendices A.1–A.2 (`Preliminaries`)**: The probability simplex $\Delta^{K-1}$ in Euclidean space, negatively oriented categorical Bregman scores $\ell_F(p, y) = D_F(e_y, p)$, the conditional regret identity $R_F(\eta, p) - R_F(\eta, \eta) = D_F(\eta, p)$ (**Lemma 1**), strict propriety from strict convexity, two-sided quadratic regret bounds under strong convexity and smoothness, probability-space gradients $\nabla_p \ell_F(p, y) = H_F(p)(p - e_y)$ with norm bound $M\sqrt{2}$, the softmax Jacobian operator norm bound $\|J_{\mathrm{softmax}}(p)\| \le 1/2$ via Popoviciu's variance inequality, and the temperature-scaled logit gradient bound $\|\nabla_z \ell_F(\mathrm{softmax}(z/T), y)\|_2 \le M / (\sqrt{2}\,T)$.
- **Section 3.2 & Appendix A.3 (`CAPM`)**: The Class-Aware Proper Mahalanobis matrix $A = \lambda I + B B^\top + \gamma L_G + \delta D_{\mathrm{tail}}$, quadratic Bregman generator $F_{\mathrm{C}}(p)$, loss $\ell_{\mathrm{C}}(p, y)$, positive definiteness, Rayleigh-quotient bounds, **Proposition 1** (strict propriety, conditional regret, quadratic divergence sandwich, loss range $0 \le \ell_{\mathrm{C}}(p, y) \le M$, and temperature-scaled logit gradient bound), plus a concrete three-class witness.
- **Section 3.3 & Appendix A.4 (`HPG`)**: The Hyperbolic Proper Generator $F_{\mathrm{H}}(p)$ with $\log\cosh$ ridges, exact Euclidean gradient and Hessian, **Proposition 2** (analytical curvature envelope $mI \preceq H_{F_{\mathrm{H}}}(p) \preceq MI$, strict propriety, quadratic regret bounds, loss range $0 \le \ell_{\mathrm{H}}(p, y) \le M$, logit gradient bound, and global Hessian Lipschitz constant $L_H \le s \sum_r \frac{4 a_r}{3\sqrt{3}\,\rho_r} \|w_r\|_2^3$), plus a concrete $K = 3, R = 2$ non-parallel ridge witness.
- **Section 3.4 & Appendices A.5–A.6 (`APMS`)**: Annealed Probability-Margin Shaping with smoothed probability margin $m_\tau(p, y)$, bounded softplus margin penalty $r(p, y)$, polynomial schedule $\beta_t$, and **Theorem 3** (exact global margin extrema $m_{\min}$ and $m_{\max}$ on $\Delta^{K-1}$ with simplex attainment witnesses, exact penalty bounds $r(p, y) \in [\cdot, C_r]$, Euclidean gradient norm bound $\sqrt{2}$, existence of conditional minimizers $p_\beta^\star \in \Delta^{K-1}$, square-root displacement bound $\|p_\beta^\star - \eta\|_2 \le \sqrt{2\beta C_r / m}$, linear displacement bound $\|p_\beta^\star - \eta\|_2 \le \sqrt{2}\beta / m$, convergence $p_\beta^\star \to \eta$ as $\beta \to 0^+$, terminal coincidence with HPG for $t \ge T_s$, and the explicit binary non-propriety counterexample for $\beta > 0$).

Sections 4–5, Discussion/Limitations/Conclusion, and Appendix B report controlled five-seed empirical evaluations and descriptive diagnostic figures, which lie outside the scope of formal mathematical theorem proving.

## Module Overview

| File | Paper Section / Labels | Main Lean Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_29471.lean](Papers/arxiv_2606_29471/) | Umbrella export | Re-exports all four formalization modules |
| [Preliminaries.lean](Papers/arxiv_2606_29471/Preliminaries.lean) | Sec. 3.1, App. A.1–A.2 (`\label{lem:regret}`, `\label{eq:bregman}`–`\label{eq:logit-gradient}`) | `probSimplex`, `bregmanScore`, `conditionalRisk`, `IsProperScore`, `IsStrictlyProperScore`, `conditionalRisk_sub_self_eq_bregmanDivergence`, `norm_softmaxJacobian_le`, `norm_gradient_bregmanScore_softmax_div_le` |
| [CAPM.lean](Papers/arxiv_2606_29471/CAPM.lean) | Sec. 3.2, App. A.3 (`\label{prop:capm}`, `\label{eq:capm-generator}`–`\label{eq:capm-loss}`) | `capmMatrix`, `capmGenerator`, `capmLoss`, `posDef_capmMatrix`, `capm_properties`, `capm_structured_properties`, `capmWitness_properties` |
| [HPG.lean](Papers/arxiv_2606_29471/HPG.lean) | Sec. 3.3, App. A.4 (`\label{prop:hpg}`, `\label{eq:hpg-generator}`–`\label{eq:hessian-lipschitz}`) | `hpgGenerator`, `hpgGradient`, `hpgHessian`, `hpgLoss`, `hpg_properties`, `hpg_properties_unit_ridges`, `hpgWitness_properties` |
| [APMS.lean](Papers/arxiv_2606_29471/APMS.lean) | Sec. 3.4, App. A.5–A.6 (`\label{thm:apms}`, `\label{eq:apms-penalty}`–`\label{eq:apms-linear-bound}`) | `softplus`, `smoothedProbMargin`, `apmsPenalty`, `apmsAnnealCoeff`, `apmsLoss`, `apmsMarginMin_le_smoothedProbMargin`, `smoothedProbMargin_le_apmsMarginMax`, `apmsPenalty_bounds`, `norm_sub_le_sqrt_of_isMinOn_apmsRisk`, `norm_sub_le_linear_of_isMinOn_apmsRisk`, `tendsto_apms_minimizer_nhds`, `apms_hpg_displacement_bounds`, `not_isProperScore_apmsLoss` |
