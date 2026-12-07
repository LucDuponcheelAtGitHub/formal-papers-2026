# Minimax Optimal Submatrix Detection: Sharp Non-Asymptotic Rates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Parker Knight and Julien Chhor, *"Minimax optimal submatrix detection: Sharp non-asymptotic rates"*, `arXiv:2605.09569v2` ([https://arxiv.org/abs/2605.09569](https://arxiv.org/abs/2605.09569)).

## Source & Attribution

- **Title**: *Minimax optimal submatrix detection: Sharp non-asymptotic rates*
- **Author(s)**: Parker Knight, Julien Chhor
- **Copyright**: Copyright © 2026 Parker Knight, Julien Chhor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.09569 (`arXiv:2605.09569v2`, staged as `arxiv-May182026.tex`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every compiled definition, test construction, theorem, proposition, corollary, technical lemma, and regime comparison in `arXiv:2605.09569v2` is formalized inside `namespace Papers.arxiv_2605_09569` under standard Lean axioms. Two statement discrepancies in the sparsity-adaptive testing subsections (Appendix B.6.2 Lemma 19, and Appendix B.6.3 Lemma 20 / Section 3.1 Proposition 2) are accompanied by compiling genuine-carrier counterexamples and sharp repairs:

1. **Candidate grid filter $s_2 \ge 3$ in Appendix B.6.2, Lemma 19 (`arxiv-May182026.tex`, lines 2138–2188, `arXiv:2605.09569v2`)**:
   - Lemma 19 assumes $\frac{d_2}{(s_2^*)^2} \ge c > 0$ and $s_2^* \ge 3$, defines $S_2 = \{s_2 : c s_2^2 \le d_2,\; s_2 \ge 3\}$, and sets $\Omega_2 = \{d_2 / 2^m \in S_2 : m \in \{0, \dots, \lfloor \log_2(d_2) \rfloor\}\}$ with $C = (\log(1 + c))^{-1}$. When $s_2^* = 3$, $d_2$ is a power of $2$, and $\frac{d_2}{16} < c \le \frac{d_2}{9}$, we have $s_2^- = 2 < 3$ and $\Omega_2 = \emptyset$ (whereas line 2171 of the proof decomposes $S_2$ by separating out $\{1, 2\} \subseteq S_2$); also $C < 1$ when $c > e - 1$ (whereas Lemmas 16, 17, and 20 take $C = (\log(1 + c))^{-1} \lor 2$).
   - **Counterexamples**: `Papers.arxiv_2605_09569.lem_ub_ada_linear_literal_S2_counterexample` (`AdaptiveConstituents.lean`) at $\alpha = 1/2, c = 8/9, d_1 = d_2 = 8, s_1^* = 1, s_2^* = 3$ and `Papers.arxiv_2605_09569.lem_ub_ada_linear_literal_S2_counterexample_three` (`AdaptiveCounterexamples.lean`) at $d_1 = d_2 = 16, s_1^* = s_2^* = 3, c = 16/9$ prove `adaTruncChiSqGridLiteral` is empty and the testing risk equals $1 > 1/2$ for all $C_h, \mu$.
   - **Sharp repair**: Replacing $s_2 \ge 3$ by $s_2 \ge 1$ in `adaTruncChiSqGrid` and using $C = (\log(1 + c))^{-1} \lor 2$ proves `Papers.arxiv_2605_09569.lem_ub_ada_linear` and `lem_ub_ada_linear₂` (`AdaptiveConstituents.lean`) for all $1 \le s_1^* \le d_1$ and $1 \le s_2^* \le d_2$.

2. **Additive shape condition in Appendix B.6.3, Lemma 20 (lines 2206–2255 & 2300–2308) and Section 3.1, Proposition 2 (lines 450–455 & 2316–2340, `arxiv-May182026.tex`, `arXiv:2605.09569v2`)**:
   - Lemma 20 imposes $s_2^* + \log \log d_1 \ge C' \log \log d_2$ (and Proposition 2 imposes $s_i^* + \log \log d_j \ge C' \log \log d_i$ for $i \neq j$). Applying Liu–Gao–Samworth Lemma 6 requires $s_1^* \mu^2 \ge \tau(s_1^+, s_2^-)^2$ per elevated column rather than the aggregate $s_1^* s_2^- \mu^2 \ge \tau(s_1^+, s_2^-)^2$ (line 2221). With $d_1, s_1^*$ fixed and $s_2^* \to \infty$, $d_2 \asymp (s_2^*)^2$, the additive condition holds automatically and the signal rate remains $O(1)$ while $\tau(p_1, p_2)^2 \asymp \log \log d_2 \to \infty$.
   - **Counterexamples**: `Papers.arxiv_2605_09569.lem_ub_ada_max_shape_counterexample` and `not_lem_ub_ada_max_literal` (`AdaptiveCounterexamples.lean`) refute literal Lemma 20 at $\alpha = 1/10, c = 1/20, C' = 1$, and `Papers.arxiv_2605_09569.prop_ada_ub_shape_counterexample`, `not_prop_ada_ub_literal_at`, `not_prop_ada_ub_literal`, `not_prop_ada_ub_literal_exists_shape` (`AdaptiveProp2Counterexample.lean`) refute literal Proposition 2 on `deltaStarAda` at $\eta = 1/10$ for all positive constants $C', C, C_{h_1}, \dots, C_{h_4'}$.
   - **Sharp repair**: Replacing the additive $s_2^*$ shape inequality by $C' \log \log d_2 \le \log d_1 + \log(1 + d_2 / (s_2^*)^2)$ (and symmetrically $C' \log \log d_i \le \log d_j + \log(1 + d_i / (s_i^*)^2)$ for $i \neq j$ in Proposition 2) yields `Papers.arxiv_2605_09569.lem_ub_ada_max` (`AdaptiveMaxTrunc.lean`) and `Papers.arxiv_2605_09569.prop_ada_ub` (`AdaptiveTests.lean`), with joint intended-domain non-vacuity verified in `prop_ada_ub_nonvacuous`.

## Mathematical Overview & Shared Carriers

Given an observed random matrix $\mathbf{Y} = \mathbf{X} + \mathbf{E} \in \mathbb{R}^{d_1 \times d_2}$ with $\mathbf{E}_{ij} \stackrel{\mathrm{i.i.d.}}{\sim} N(0, 1)$ modeled via `TauCeti.Probability.matrixNormalMeasure X 1 1` (`obsLaw`), the paper characterizes the non-asymptotic minimax separation rate $\mu^*(s_1, s_2, d_1, d_2)$ for testing $H_0 : \mathbf{X} = 0$ against the composite planted-submatrix alternative $H_1(\mu) : \mathbf{X} \in \Theta(s_1, s_2, d_1, d_2, \mu)$ (`submatrixClass`). Across all configurations $1 \le s_1 \le d_1$ and $1 \le s_2 \le d_2$ and every target risk $\eta \in (0, 1)$, Theorem 1 (`thm_main`, `minimaxSep_sq_bounds`) establishes

$$(\mu^*)^2 \asymp_\eta \big(\psi(s_1, s_2, d_1, d_2) + \psi(s_2, s_1, d_2, d_1)\big) \land \phi(s_1, s_2, d_1, d_2) \land \phi(s_2, s_1, d_2, d_1),$$

where

$$\psi(s_1, s_2, d_1, d_2) = \frac{1}{s_1} \log\!\left(1 + \frac{d_2}{s_2^2} \log\!\left(e \binom{d_1}{s_1}\right)\right), \qquad \phi(s_1, s_2, d_1, d_2) = \frac{d_1}{s_1^2} \log\!\left(1 + \frac{d_2}{s_2^2}\right).$$

The formalization builds directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` probability and decision-theoretic carriers:

- `TauCeti.Probability.matrixNormalMeasure` and `TauCeti.Probability.matrixNormalPDFReal` for the Gaussian matrix observation model and likelihood-ratio factorization;
- `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasLaw`, and `ProbabilityTheory.iIndepFun` for submatrix column/row sample means;
- `TauCeti.Probability.truncatedNormalMeasure` for the conditional tail expectation $\nu_\tau = \mathbb{E}[Z^2 \mid |Z| > \tau]$ (`nuTau`);
- `PaperLib.Probability.Decision.NeymanPearson` (`IsRandomizedTest`, `testPower`) for binary hypothesis tests and minimax testing risk;
- `PaperLib.Probability.Concentration.SubGamma` for sub-Gamma MGF tail bounds on centered truncated $\chi^2$ statistics;
- `PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments` and `TauCeti.Probability.Distributions.{Binomial,Hypergeometric,Uniform}` for the uniform mixture prior, hypergeometric-to-binomial coupling, and Le Cam $\chi^2$-divergence lower bound.

## Module Map

| Module | Source sections | Key Lean declarations |
| :--- | :--- | :--- |
| `Model.lean` | Section 1 | `obsLaw`, `submatrixClassOn`, `submatrixClass`, `constSubmatrix`, `IsBinaryTest`, `testRisk`, `minimaxRisk`, `minimaxSep`, `psi`, `phi`, `beta`, `mainRate`, `ubRate` |
| `TruncatedChiSq.lean` | Appendix B preliminaries (Liu–Gao–Samworth Lemmas 5–7) | `nuTau`, `truncSqTerm`, `lgs_lemma5`, `lgs_lemma6`, `lgs_lemma7` |
| `UpperBoundTests.lean` | Sections 2–3, Appendices B.1–B.5 (Proposition 1, Lemmas 14–17) | `linTest`, `maxLinTest₁`, `maxLinTest₂`, `truncChiSqTest₁`, `truncChiSqTest₂`, `maxTruncChiSqTest₁`, `maxTruncChiSqTest₂`, `lem_linear_test`, `lem_maxlinear_test`, `lem_linear_trunc_test`, `lem_max_trunc_test`, `deltaStar`, `prop_ub` |
| `LowerBoundCore.lean` | Appendices A & C | `priorMixture`, `lem_two_six`, `prob_binomial_eq_le`, `antitoneOn_div_log_one_add`, `strictAntiOn_div_log_one_add`, `lem_logs_i`, `lem_logs_ii`, `mul_log_one_add_le_log_one_add_mul`, `log_one_add_mul_le_mul_log_one_add` |
| `LowerBoundMGF.lean` | Appendix A.3 (Lemmas 1–7) | `lem_lb_principal_term`, `lem_geom_series`, `lem_max_test_lower_bound`, `lem_lb_s1d1big_truncchi2`, `lem_lb_s2d2big_maxlin`, `lem_lb_s2d2big_truncchi2`, `lem_lb_dense_allrates` |
| `LowerBoundRates.lean` | Appendix A.3.1 (Lemmas 8, 10) | `lem_simplify_dense_allrates`, `lem_simplify_s2d2big_maxlin` |
| `LowerBoundTruncRates.lean` | Appendix A.3.1 (Lemmas 9, 11) | `lem_simplify_s1d1big_truncchi2`, `lem_simplify_s2d2big_truncchi2` |
| `LowerBoundGeneral.lean` | Appendices A.1–A.3.1 (Lemmas 12–13, lower bound) | `lem_simplification_rate_max_test`, `lem_simplified_rate_for_UB`, `minimaxRisk_lower_bound` |
| `MainTheorem.lean` | Section 2 (Theorem 1) | `thm_main`, `minimaxSep_sq_bounds` |
| `Comparison.lean` | Section 4.1, Appendices A.4 & D.1 (Corollaries 1–2) | `biRate`, `cor_match_bi`, `cor_match_bi_eq481`, `cor_match_bi_asymptotic`, `cor_pt` |
| `ImbalancedRegimes.lean` | Section 4.2, Appendix D.1 (Corollaries 3–4, Proposition 3) | `cor_simplify_newregime`, `cor_simplify_newregime_imbalanced`, `cor_suboptimal_regime`, `cor_suboptimal_violates_bi_balance`, `prop_suboptimal`, `prop_suboptimal_witness`, `prop_suboptimal_instantiated` |
| `SpecialRegimes.lean` | Sections 4.3–4.4, Appendix D.2 | `s1_one_row1_rate`, `s1_one_row2_rate`, `s1_one_row3_rate`, `s1_one_row1_test_risk`, `s1_one_row2_test_risk`, `s1_one_row3_test_risk`, `vector_case_dense_rows`, `vector_case_dense_cols`, `vector_case_s1_d1_one`, `colMean_sufficient_statistic`, `matrixNormalPDFReal_colConst_div` |
| `AdaptiveConstituents.lean` | Appendix B.6.1–B.6.2 (Lemmas 18–19) | `dyadicGrid`, `finsetMaxTest`, `adaMaxLinTest₁`, `lem_ub_ada_maxlinear`, `adaTruncChiSqGridLiteral`, `lem_ub_ada_linear_literal_S2_counterexample`, `adaTruncChiSqTest₁`, `lem_ub_ada_linear`, `lem_ub_ada_linear₂` |
| `AdaptiveMaxTrunc.lean` | Appendix B.6.3 (Lemma 20) | `tauAdaMax₁`, `uAdaMax₁`, `adaMaxOmegaGrid`, `adaMaxTruncChiSqTest₁`, `prob_adaMaxTruncChiSqTest₁_null_le`, `lem_ub_ada_max`, `lem_ub_ada_max_of_log_le` |
| `AdaptiveTests.lean` | Section 3.1, Appendix B.6.4 (Proposition 2) | `deltaCAda`, `deltaDAda`, `deltaStarParam`, `deltaStarAda`, `prop_ada_ub`, `prop_ada_ub_nonvacuous` |
| `AdaptiveCounterexamples.lean` | Appendix B.6.2–B.6.3 counterexamples | `lem_ub_ada_max_shape_counterexample`, `not_lem_ub_ada_max_literal`, `lem_ub_ada_linear_literal_S2_counterexample_three` |
| `AdaptiveProp2Helpers.lean`, `AdaptiveProp2Events.lean`, `AdaptiveProp2Counterexample.lean` | Section 3.1 Proposition 2 counterexample | `colMeanMat`, `rowMeanMat`, `priorMixture_one_row_real_le_obsLaw`, `deltaStarAda_eq_one_subset`, `prop_ada_ub_shape_counterexample`, `not_prop_ada_ub_literal_at`, `not_prop_ada_ub_literal`, `not_prop_ada_ub_literal_exists_shape` |
