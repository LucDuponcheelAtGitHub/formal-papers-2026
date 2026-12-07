# Relaxed Triangle Inequality for Kullback-Leibler Divergence Between Multivariate Gaussian Distributions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.02577v2`, exported via `Papers/arxiv_2602_02577.lean` inside
`namespace Papers.arxiv_2602_02577`.

## Formalization Notes

The notes below record four minor boundary and intermediate-display discrepancies encountered while
formalizing *Relaxed Triangle Inequality for Kullback-Leibler Divergence Between Multivariate
Gaussian Distributions* (`arXiv:2602.02577v2`). None of these items affect the main results of the
paper (Core Lemma IV.1, Theorem IV.2, Remark IV.3, or Theorem IV.4, where $\Delta_1, \Delta_2 > 0$
are strictly positive or handled separately on the axes).

### 1. Single-Zero-Sum Boundary in Lemma B.3 (`\label{lem_MaxF}`, `appendix/MaxSigmaFun.tex:107-113`)

- **Source statement**: For $x_1, x_2 \ge 0$ and $y_1, y_2 \ge 0$,
  $F(x_1, y_1) + F(x_2, y_2) \le F(x_1 + x_2, y_1 + y_2)$, with equality if and only if
  $x_1 = y_1 = 0$ or $x_2 = y_2 = 0$.
- **Boundary behavior**: Because $w_2(0) = 1$, $F(0, y) = (w_2(0) - 1)(w_2(y) - 1) + 0 + y = y$ is
  additive in $y$. When $x_1 = x_2 = 0$ and $y_1 = y_2 = 1$, both sides equal $2$, even though
  neither $(x_1, y_1)$ nor $(x_2, y_2)$ is $(0, 0)$ (in the $\Delta_1 = 0$ branch of the proof at
  `appendix/MaxSigmaFun.tex:131-141`, lines 135–136 write $F(0, y_i) = 0$ and
  $F(0, y_1 + y_2) = 0$ rather than $F(0, y) = y$ before passing to $\Delta_1, \Delta_2 > 0$ at
  line 143; equality still holds identically on $x_1 = x_2 = 0$ because $y_1 + y_2 = y_1 + y_2$ for
  all $y_1, y_2 \ge 0$).
- **Formalization**: `Papers.arxiv_2602_02577.auxF_add_le` proves the inequality on all
  $x_1, x_2, y_1, y_2 \ge 0$; `Papers.arxiv_2602_02577.auxF_add_eq_iff_of_pos` proves the paper's
  equality characterization under $x_1 + x_2 > 0$ and $y_1 + y_2 > 0$;
  `Papers.arxiv_2602_02577.auxF_add_eq_iff` gives the exact characterization on all
  $x_1, x_2, y_1, y_2 \ge 0$; and `Papers.arxiv_2602_02577.counterexample_lem_MaxF_zero_sum`
  (`Papers/arxiv_2602_02577/LambertAux.lean`) exhibits $(x_1, x_2, y_1, y_2) = (0, 0, 1, 1)$.

### 2. Single-Zero Boundary in Lemma B.1 (`\label{lem_MaxSigmaFun}`, `appendix/MaxSigmaFun.tex:3-23`)

- **Source statement**: For positive-definite $\Sigma_1, \Sigma_2 \in \mathbb{S}^n_{++}$ satisfying
  $-\log|\Sigma_1| + \mathrm{Tr}(\Sigma_1) = n + x$ and
  $-\log|\Sigma_2^{-1}| + \mathrm{Tr}(\Sigma_2^{-1}) = n + y$ with $x, y \ge 0$,
  $-\log(|\Sigma_2^{-1}||\Sigma_1|) + \mathrm{Tr}(\Sigma_2^{-1}\Sigma_1) - n \le F(x, y)$, with
  equality if and only if $\Sigma_1 = Q \mathrm{diag}(w_2(x), 1, \dots, 1) Q^\top$ and
  $\Sigma_2 = Q \mathrm{diag}(w_2(y)^{-1}, 1, \dots, 1) Q^\top$ for an orthogonal matrix $Q$.
- **Boundary behavior**: When $x = 0$ and $y > 0$ in dimension $n \ge 2$, the first constraint
  forces $\Sigma_1 = I_n$, so the objective reduces identically to
  $-\log|\Sigma_2^{-1}| + \mathrm{Tr}(\Sigma_2^{-1}) - n = y = F(0, y)$ for *every* feasible
  $\Sigma_2 \succ 0$, including diagonal matrices whose inverse has two non-unit eigenvalues (for
  instance, $\Sigma_1 = I_2$ and $\Sigma_2 = \mathrm{diag}(w_2(1/2)^{-1}, w_2(1/2)^{-1})$ on
  $\mathbb{R}^2$ with $x = 0$ and $y = 1$, since $2 f(w_2(1/2)) = 2(1 + 1/2) = 2 + 1$, whereas both
  eigenvalues of $\Sigma_2$ equal $w_2(1/2)^{-1} < 1$ so $\Sigma_2$ has no unit eigenvalue $1$ and
  cannot equal $Q \mathrm{diag}(w_2(1)^{-1}, 1) Q^\top$).
- **Formalization**: `Papers.arxiv_2602_02577.neg_log_det_add_trace_mul_sub_le_auxF` proves the
  inequality for all $x, y \ge 0$;
  `Papers.arxiv_2602_02577.neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos` proves the
  simultaneous rank-one spike characterization for $x > 0$ and $y > 0$ (which is how Lemma B.1 is
  invoked at the optimal corner $(2\Delta_1, 2\Delta_2)$ with $\Delta_1, \Delta_2 > 0$ in
  Appendix D); and `Papers.arxiv_2602_02577.counterexample_lem_MaxSigmaFun_zero_x`
  (`Papers/arxiv_2602_02577/MatrixOptimization.lean`) verifies the $n = 2$, $x = 0$, $y = 1$
  counterexample above.

### 3. Whitening Covariance Display in Section IV.B and Appendix E (`sections/method.tex:196,198`; `appendix/KLSupremumForGeneral.tex:44,45,52,54`)

- **Source display**: Under $\Sigma_2 = B_2 B_2^\top$ and the whitening transformation
  $T(X) = B_2^{-1}(X - \mu_2)$, the intermediate covariance formulas in Problem $(P')$
  (`sections/method.tex:196,198`) and Equation `\label{eq_mu'sigma'B}`
  (`appendix/KLSupremumForGeneral.tex:44,45,52,54`) write $\Sigma_i' = B_2^{-1} \Sigma_i B_2^\top$
  for $i \in \{1, 3\}$.
- **Derivation note**: By Lemma E.2 (`\label{lem_MultivariateNormalDistribution}`,
  `appendix/KLSupremumForGeneral.tex:23`) applied to $A = B_2^{-1}$, the pushforward covariance is
  $A \Sigma_i A^\top = B_2^{-1} \Sigma_i (B_2^{-1})^\top$ (for instance, at $i = 2$ with
  $B_2 = 2 I_n$ and $\Sigma_2 = 4 I_n$, $B_2^{-1} \Sigma_2 (B_2^{-1})^\top = I_n$ whereas
  $B_2^{-1} \Sigma_2 B_2^\top = 4 I_n \ne I_n$). When inverting the transformation at the end of the
  proof (`appendix/KLSupremumForGeneral.tex:96-97`) and in the statement of Theorem IV.2
  (`sections/method.tex:158-159`), the paper writes the exact inverse relation
  $\Sigma_i = B_2 \Sigma_i' B_2^\top$, which corresponds to
  $\Sigma_i' = B_2^{-1} \Sigma_i (B_2^{-1})^\top$.
- **Formalization**: `Papers.arxiv_2602_02577.whitening_multivariateGaussian` formalizes the
  whitening identity with $B_2^{-1} \Sigma_i (B_2^{-1})^\top$, and
  `Papers.arxiv_2602_02577.counterexample_whitening_cov_typo`
  (`Papers/arxiv_2602_02577/GeneralSupremum.lean`) exhibits the pushforward discrepancy on
  `ProbabilityTheory.multivariateGaussian`.

### 4. Domain Threshold in the 1D Parametric Equation (`sections/experiment.tex:66,78`)

- **Source prose**: Line 66 of `sections/experiment.tex` remarks that for parameters $k > 0$ and
  $t \ge 0$, the equation $k x - \log x = 1 + t$ admits positive solutions
  $x = w_1(t - \log k) / k$ or $x = w_2(t - \log k) / k$.
- **Domain note**: Writing $k x - \log x = f(k x) + \log k$ shows $\min_{x > 0}(k x - \log x) =
  1 + \log k$, so positive real solutions exist if and only if $\log k \le t$ (so that the argument
  $t - \log k$ of $w_1, w_2$ is nonnegative). In the immediately following specialization
  (`sections/experiment.tex:74-78`, $k = 1 + \mu_2^2$, $t = 2\Delta_2$), the authors explicitly
  impose the exact threshold $\mu_2 \in [-\sqrt{e^{2\Delta_2} - 1}, \sqrt{e^{2\Delta_2} - 1}]$,
  i.e., $\log(1 + \mu_2^2) \le 2\Delta_2$.
- **Formalization**: `Papers.arxiv_2602_02577.mul_sub_log_eq_one_add_iff` proves the two-branch
  equivalence under $\log k \le t$, and
  `Papers.arxiv_2602_02577.counterexample_parametric_eq_log_gt`
  (`Papers/arxiv_2602_02577/AsymptoticsAndExamples.lean`) verifies that at $k = e > 0$ and
  $t = 0 \ge 0$ no positive real solution exists.

## Source & Attribution

- **Title**: *Relaxed Triangle Inequality for Kullback-Leibler Divergence Between Multivariate Gaussian Distributions*
- **Author(s)**: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan Ding, Keqin Li, Kenli Li
- **Copyright**: Copyright © 2026 Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan Ding, Keqin Li, Kenli Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02577 (`arXiv:2602.02577v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, proposition, lemma, definition, remark, and analytical specialization in the
compiled TeX of `arXiv:2602.02577v2` is formalized under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture
hypotheses.

- **Main results**: Given any finite-dimensional Euclidean space `EuclideanSpace ℝ ι` (`[Nonempty ι]`)
  and three nondegenerate multivariate Gaussian distributions $\mathcal{N}_i = \mathcal{N}(\mu_i, \Sigma_i)$
  satisfying $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \Delta_1$ and
  $\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \Delta_2$ ($\Delta_1, \Delta_2 > 0$), Theorem IV.2
  establishes the tight dimension-free supremum
  $$\sup \mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) = H^*(\Delta_1, \Delta_2)
    = \frac{1}{2}\bigl(w_2(2\Delta_1) - 1\bigr)\bigl(w_2(2\Delta_2) - 1\bigr) + \Delta_1 + \Delta_2,$$
  where $w_2(t) = -W_{-1}(-e^{-(1+t)}) \ge 1$ is the lower Lambert $W$ branch root of
  $x - \log x = 1 + t$, together with necessary and sufficient simultaneous rank-one spike
  attainment conditions and the small-divergence expansion
  $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le \varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2} + o(\varepsilon_1) + o(\varepsilon_2)$
  (Theorem IV.4).
- **Canonical carriers**: Statements use `InformationTheory.klDiv`,
  `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.stdGaussian`,
  `ProbabilityTheory.gaussianReal`, `Matrix.PosDef`, `Matrix.orthogonalGroup`,
  `Diffeomorph` (`≃ₘ[ℝ]`), `ProbabilityTheory.HasLaw`, `Real.lambertW`, and `Real.lambertWLower`.
- **Numerical plots**: Heatmap and density-surface plots (`Figures 1–5` in Section IV.C and
  Appendix G) are visual illustrations; all underlying analytical properties — symmetry and strict
  monotonicity of $H^*$, the 1D constrained Gaussian family and its unique $(0, 0)$ maximizer, the
  2D $\Delta_1 = \Delta_2 = 1/10$ covariance benchmark, and the global maximum of $\bar{H}$ on
  $[0, 2]^2$ — are proved formally.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2602_02577/LambertAux.lean` | Section III (`klAuxFun`, `w1`, `w2`, Lemma III.2, Table I `omegaDomain`, `auxF`, `auxG`, `auxH`), Lemma B.2 (`sqrt_two_mul_w2_half_sub_one_le`), Lemma B.3 (`auxF_add_le`, `auxF_add_eq_iff_of_pos`, `auxF_add_eq_iff`), Remark B.4 (`klAuxFun_w2_mul_w2`), and Lemma C.3 (`sqrt_two_mul_lt_w2_sub_one`, `w2_sub_one_lt_sqrt_two_mul_add`). |
| `Papers/arxiv_2602_02577/MaxH.lean` | Appendix C Lemma C.2 (`hasDerivAt_auxH_left`, `hasDerivAt_auxH_right`, `not_criticalPoint_auxH_intOmegaDomain`), Lemma C.1 (`auxH_le_half_auxF`, `auxH_eq_half_auxF_iff`), and Appendix G (`normalizedAuxH`, `normalizedAuxH_le_half`, `normalizedAuxH_eq_half_iff`). |
| `Papers/arxiv_2602_02577/MatrixOptimization.lean` | Appendix A Lemma A.2 (`weighted_sq_sub_sum_le`, `weighted_sq_sub_sum_eq_iff_of_pos`), spectral eigenvalue bounds (`eigenvalues_le_w2`), Lemma A.1 (`quadForm_sub_le_of_trace_log_det`, `quadForm_sub_eq_iff_of_pos`), and Appendix B.1 Lemma B.1 (`neg_log_det_add_trace_mul_sub_le_auxF`, `neg_log_det_add_trace_mul_sub_eq_auxF_iff_of_pos`). |
| `Papers/arxiv_2602_02577/GaussianCore.lean` | Equation (1) (`toReal_klDiv_multivariateGaussian_eq_paperForm`), parameter injectivity (`multivariateGaussian_eq_iff`), Section IV.A Steps 1–5 (`exists_omegaDomain_coords_of_klDiv_stdGaussian`, `exists_multivariateGaussian_eq_auxH`), and Core Lemma IV.1 (`toReal_klDiv_le_klSupremumBound_stdGaussian`, `toReal_klDiv_eq_klSupremumBound_stdGaussian_iff`, `sSup_klDiv_stdGaussian_eq_klSupremumBound`). |
| `Papers/arxiv_2602_02577/GeneralSupremum.lean` | Appendix E Proposition E.1 (`klDiv_map_diffeomorph`, `klDiv_eq_of_hasLaw_diffeomorph`), Lemma E.2 (`map_invertible_affine_multivariateGaussian`, `hasLaw_invertible_affine_multivariateGaussian`), whitening reduction (`whitening_multivariateGaussian`), Theorem IV.2 (`toReal_klDiv_le_klSupremumBound`, `toReal_klDiv_eq_klSupremumBound_iff`, `sSup_klDiv_general_eq_klSupremumBound`), Remark IV.3 (`toReal_klDiv_eq_add_of_mul_eq_zero`), and Section V.A (`toReal_klDiv_le_klSupremumBound_of_le`). |
| `Papers/arxiv_2602_02577/AsymptoticsAndExamples.lean` | Theorem IV.4 and Appendix F (`isLittleO_auxF_sub_quad`, `isLittleO_klSupremumBound_sub`, `toReal_klDiv_le_add_klAsymptoticRemainder`, `exists_isLittleO_klDiv_upper_bound`), comparison with Equation (2) (`klSupremumBound_lt_zhang2023RelaxedBound`), Section V.B applications (`ood_flow_klDiv_lower_bound`, `isLittleO_klSupremumBound_diag`), Section IV.C.2 1D/2D examples (`oneDim_constrained_klDiv_gaussianReal`, `twoDim_stdGaussian_benchmark`), and joint non-isotropic witness (`intended_domain_nonvacuity_general_fin2`). |

## Statement & Derivation Notes

See `## Formalization Notes` for four minor boundary-case and intermediate-display notes in
`arXiv:2602.02577v2` (none of which affect the main theorems Lemma IV.1, Theorem IV.2, or
Theorem IV.4) together with their corresponding Lean counterexamples and characterizations.
