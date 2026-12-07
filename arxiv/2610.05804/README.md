# Multi-Type Branching Diffusions with Small Mutation Rates (`arXiv:2610.05804`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Conrad J. Burden, *Multi-type branching diffusions with small mutation
rates* (`arXiv:2610.05804`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms or unproven conjectures. All paper declarations are scoped
inside `namespace Papers.arxiv_2610_05804`.

## Formalization Notes

All items below refer to the compiled LaTeX source
`Multitype_branching_paper_ArXiv.tex` of Conrad J. Burden,
*Multi-type branching diffusions with small mutation rates* (`arXiv:2610.05804`, staged
2026-10-05). Each item is accompanied by a compiling Lean 4 counterexample on genuine normalized
mutation generators and a proof of the amended statement inside
`namespace Papers.arxiv_2610_05804`.

---

### 1. Post-Critical Remainder Order in Proposition 1 (Section 3, line 277)

- **Source statement**: For $\alpha > 0$ and $t > t_{\mathrm{c}} = -\alpha^{-1}\log\theta$, the
  second branch of Eq. (12) writes the approximation error as
  $+\mathcal{O}(\theta)$ as $\theta \to 0^+$.
- **Note**: In the pre-critical interval $[0, t_{\mathrm{c}}]$ of length
  $t_{\mathrm{c}} = -\alpha^{-1}\log\theta$, the omitted mutation coupling
  $-\frac{1}{2}\theta \sum_{j=1}^d Q_{ij}\phi_j(s)$ integrates to a discrepancy of size
  $\Theta(\theta t_{\mathrm{c}}) = \Theta(\theta |\log\theta|)$ at $s = 0$ whenever the
  coordinates of $\bm{\phi}$ do not lie on the diagonal. Consequently, the post-critical Laplace
  transform difference is $\mathcal{O}(\theta |\log\theta|)$ rather than $\mathcal{O}(\theta)$.
- **Counterexample**: `not_isBigO_theta_leadingOrderPost_counterexample` in
  `Papers/arxiv_2610_05804/LeadingOrder.lean` proves that for $d = 2$, $\alpha = 1$, symmetric
  normalized mutation generator `symmTwoAlleleGenerator`, $\mathbf{x}(0) = (1, 0)$,
  $\bm{\phi} = (2, 1)$, and $t(\theta) = t_{\mathrm{c}} + 1 > t_{\mathrm{c}}$, the difference
  between `exactBranchingLT` and the Laplace transform of `leadingOrderPostMeasure` is not
  $\mathcal{O}(\theta)$ as $\theta \to 0^+$.
- **Formalized statement**: `isBigO_exactBranchingLT_sub_leadingOrderPostMeasure` (and the
  forward-equation corollary `isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure`) in
  `Papers/arxiv_2610_05804/LeadingOrder.lean` establishes the sharp
  $\mathcal{O}(\theta |\log\theta|)$ bound uniformly for every post-critical schedule
  $t(\theta) \ge t_{\mathrm{c}}$ (while `isBigO_exactBranchingLT_sub_leadingOrderPreMeasure`
  confirms the $\mathcal{O}(\theta)$ bound for fixed $t > 0$ in the pre-critical regime).

---

### 2. Vector-Exponential Exponent in the Parent-Independent Example (Section 3, line 334)

- **Source statement**: For a parent-independent rate matrix $\gamma = \frac{1}{2}\theta Q$ with
  $Q_{ij} = p_j - \delta_{ij}$ ($\sum_{j=1}^d p_j = 1$), line 334 writes
  $$(\mathbf{z}^{\mathrm{T}} e^{-\gamma(t - t_{\mathrm{c}})})_i = |\mathbf{z}| p_i + (z_i - |\mathbf{z}| p_i)\, e^{\frac{1}{2}(d - 1)\theta(t - t_{\mathrm{c}})}.$$
- **Note**: Because $Q^2 = -Q$ has nonzero eigenvalue $-1$ independent of $d$,
  $e^{-\gamma(t - t_{\mathrm{c}})} = I + (1 - e^{\frac{1}{2}\theta(t - t_{\mathrm{c}})}) Q$. The
  exponent in the vector action is therefore $\frac{1}{2}\theta(t - t_{\mathrm{c}})$ rather than
  the trace exponent $\frac{1}{2}(d - 1)\theta(t - t_{\mathrm{c}})$ (which appears in the
  determinant on line 330). The two expressions coincide only when $d = 2$, $\theta = 0$,
  $t = t_{\mathrm{c}}$, or $z_i = |\mathbf{z}| p_i$.
- **Counterexample**: `parentIndep_vecMul_exp_ne_paper_formula` (and the exact characterization
  `vecMul_exp_neg_parentIndep_eq_paper_iff`) in `Papers/arxiv_2610_05804/LeadingOrder.lean` exhibit
  the $d = 3$ normalized generator `parentIndepMutationGenerator (fun _ ↦ 1/3)` at $\theta = 1$,
  $t_{\mathrm{c}} = 0$, $t = 2$, $\mathbf{z} = (1, 0, 0)$, where coordinate $0$ disagrees with the
  printed formula.
- **Formalized statement**: `vecMul_exp_neg_parentIndep` in `Papers/arxiv_2610_05804/LeadingOrder.lean`
  proves $(\mathbf{z}^{\mathrm{T}} e^{-\gamma(t - t_{\mathrm{c}})})_i = |\mathbf{z}| p_i +
  (z_i - |\mathbf{z}| p_i)\, e^{\frac{1}{2}\theta(t - t_{\mathrm{c}})}$ for all $d \ge 1$.

---

### 3. Sign in the Rescaled Characteristic Equation Display (Appendix A, line 675)

- **Source statement**: Substituting $\tau = t / t_{\mathrm{c}}$ with
  $t_{\mathrm{c}} = -\alpha^{-1}\log\theta$ into the characteristic ODE on line 674, line 675
  writes
  $$\frac{d\phi_j}{d\tau} = -(2\alpha)^{-1}\log\theta \left\{\theta^\tau \phi_j^2 + \theta \sum_{i=1}^d Q_{ji}\phi_i\right\}.$$
- **Note**: Factoring $\frac{1}{2} t_{\mathrm{c}} = -(2\alpha)^{-1}\log\theta$ out of
  $\frac{1}{2} t_{\mathrm{c}} e^{-\alpha t_{\mathrm{c}}\tau}\phi_j^2 - \frac{1}{2} t_{\mathrm{c}}\theta \sum_i Q_{ji}\phi_i$
  preserves the minus sign before $\theta \sum_i Q_{ji}\phi_i$. Subsequent Eq. (27) returns to unrescaled time $t$ with the intended minus sign.
- **Counterexample**: `criticalTime_smul_charVectorField_ne_plus` in
  `Papers/arxiv_2610_05804/LeadingOrderFlow.lean` gives a $d = 2$ normalized generator witness at
  $\alpha = 1$, $\theta = e^{-2}$, $\tau = 0$, $\bm{\phi} = (0, 1)$.
- **Formalized statement**: `criticalTime_smul_charVectorField` in
  `Papers/arxiv_2610_05804/LeadingOrderFlow.lean` proves the identity with the minus sign.

---

### 4. Power of $\beta(t)$ in the Sub-Critical Quasi-Stationary Single-Type Moment (Appendix E, lines 1121 and 1130)

- **Source statement**: Starting from Eq. (24), line 1121 writes
  $\beta(t; -|\alpha|)$ rather than $\beta(t; -|\alpha|)^m$, leading to line 1130:
  $$\mathbb{E}_{\mathrm{QS}}[X_i^m] = \frac{1}{2|\alpha|}\pi_i m! + \frac{\theta}{4|\alpha|^2}\pi_i Q_{ii}(m - 1)!(m^2 - m - 1 + m H_m).$$
  (Minor typographical slips also appear in intermediate lines: $U_i(t)^n$ for $U_i(t)^m$ on line
  1122, $Q_{ij}$ for $Q_{ji}$ on line 1125, and $l^{-m}$ for $l^{-1}$ in $H_m$ on line 1132.)
- **Note**: By Eq. (20) and Eq. (24), the $m$-th moment
  scales by $\beta(t; \alpha)^m \to (2|\alpha|)^{-m}$ as $t \to \infty$ ($\alpha < 0$), yielding
  prefactors $(2|\alpha|)^{-m}$ and $\theta / (2|\alpha|)^{m+1}$ instead of $(2|\alpha|)^{-1}$
  and $\theta / (4|\alpha|^2)$. The two expressions agree when $2|\alpha| = 1$ (i.e.
  $\alpha = -1/2$, the sub-critical scaling of Burden & Griffiths (2023)), and differ for general
  $\alpha < 0$ whenever $m \ge 2$.
- **Counterexample**: `appendixE_singleMoment_ne_paper_formula` in
  `Papers/arxiv_2610_05804/QSMoments.lean` proves that for `finTwoAsymmGenerator` with stationary
  left distribution $\bm{\pi} = (2/3, 1/3)$, $\alpha = -1$, $\theta = 1/10$, $i = 0$, and $m = 2$,
  the true limit is $29 / 90$, whereas the printed line 1130 formula evaluates to $29 / 45$.
- **Formalized statement**: `tendsto_qsSingleMomentAtTime_atTop` (with `qsSingleMomentLimit` and
  specialization `qsSingleMomentLimit_neg_half`) in `Papers/arxiv_2610_05804/QSMoments.lean` proves
  $$\lim_{t \to \infty} \beta(t; \alpha)^m \sum_{k=1}^d \pi_k \mathbb{E}[U_i(t)^m \mid \mathcal{E}_k] = \frac{\pi_i m!}{(2|\alpha|)^m} + \frac{\theta \pi_i Q_{ii} (m - 1)!}{(2|\alpha|)^{m + 1}}(m^2 - m - 1 + m H_m)$$
  for all $\alpha < 0$ and $m \ge 1$.

---

### 5. Scaling, $\theta$-Factor, and Sign in the Sub-Critical Quasi-Stationary Cross Moment (Appendix E, lines 1135–1140)

- **Source statement**: Starting from Eq. (24), line 1135 writes
  $\beta(t; -|\alpha|)^2$ instead of $\beta(t; -|\alpha|)^{n_i + n_j}$, and line 1140 writes
  $$\mathbb{E}_{\mathrm{QS}}[X_i^{n_i} X_j^{n_j}] = \frac{1}{8|\alpha|^3} \pi_i Q_{ij} \frac{(n_j - 1)! n_i!}{n_j + 1}(n_i - 2 n_j - 1) + (i \leftrightarrow j), \quad n_i \ne n_j;\, n_i, n_j \ge 1;\, i \ne j.$$
- **Note**: Three discrepancies appear in line 1140:
  1. Scaling by $\beta(t; \alpha)^{n_i + n_j} \to (2|\alpha|)^{-(n_i + n_j)}$ gives
     $(2|\alpha|)^{-(n_i + n_j + 1)}$ rather than $(8|\alpha|^3)^{-1}$.
  2. The mutation-rate factor $\theta$ present on line 1136 is dropped on line 1140.
  3. Distributing the leading minus sign on line 1136 into $-\frac{n_i + 2 n_j + 1}{n_j + 1}$ on
     line 1137 gives $+(n_i + 2 n_j + 1)$ rather than $(n_i - 2 n_j - 1)$. With the printed sign,
     the cross moment of nonnegative random variables becomes strictly negative (for example at
     $n_i = 1, n_j = 2$). Moreover, the limit holds for all $n_i, n_j \ge 1$, without requiring
     $n_i \ne n_j$.
- **Counterexamples**:
  - `appendixE_crossMoment_ne_paper_formula` in `Papers/arxiv_2610_05804/QSMoments.lean` proves
    that for `finTwoAsymmGenerator`, $\bm{\pi} = (2/3, 1/3)$, $\alpha = -1$, $\theta = 1/10$,
    $i = 0$, $j = 1$, $n_i = 1$, $n_j = 2$, the true limit is $7 / 720 > 0$ whereas the printed line
    1140 expression is $-7 / 108 < 0$.
  - `appendixE_crossMoment_sign_ne_at_neg_half` isolates the sign discrepancy at $\alpha = -1/2$
    and $\theta = 1$ (where $(2|\alpha|)^k = 1$ and $\theta = 1$), showing the true limit is
    $14 / 9 > 0$ while the printed expression is $-14 / 27 < 0$.
- **Formalized statement**: `tendsto_qsCrossMomentAtTime_atTop` (and positivity
  `qsCrossMomentLimit_pos`) in `Papers/arxiv_2610_05804/QSMoments.lean` proves
  $$\lim_{t \to \infty} \beta(t; \alpha)^{n_i + n_j} \left(\pi_i \mathbb{E}[U_i(t)^{n_i} U_j(t)^{n_j} \mid \mathcal{E}_i] + \pi_j \mathbb{E}[U_j(t)^{n_j} U_i(t)^{n_i} \mid \mathcal{E}_j]\right) = \frac{\theta}{(2|\alpha|)^{n_i + n_j + 1}} \left[\pi_i Q_{ij} \frac{(n_j - 1)! n_i!}{n_j + 1}(n_i + 2 n_j + 1) + \pi_j Q_{ji} \frac{(n_i - 1)! n_j!}{n_i + 1}(n_j + 2 n_i + 1)\right]$$
  for all $\alpha < 0$, $i \ne j$, and $n_i, n_j \ge 1$.

---

### 6. Uniform Positivity and Boundedness of Boundary Exponents $\lambda_{ij}(u_i)$ (Section 4.2, Theorem 1, line 461)

- **Source statement**: Theorem 1 states that the undetermined off-diagonal boundary exponents
  $\lambda_{ij}(u_i) > 0$ ($j \ne i$) are "finite, analytic functions on $\mathbb{R}_{>0}$."
- **Note**: Mere pointwise positivity and real analyticity on $(0, \infty)$ do not suffice for
  convergence of the integrals in $F_0(u_i)$ and $F_j^{\mathrm{surface}}(u_i, u_j)$ or for uniform
  $\mathcal{O}(\theta^2)$ remainder control.
- **Counterexamples**:
  - `not_integrableOn_ancestralZero_exp_neg_two` in
    `Papers/arxiv_2610_05804/BoundaryProfiles.lean` proves that for the positive real-analytic
    function $\lambda_{ij}(u_i) = e^{-2 u_i}$, `ancestralZeroProfile` fails to be integrable on
    $(0, \infty)$.
  - `not_integrableOn_surface_rpow_of_id` (`Papers/arxiv_2610_05804/SpecialIntegrals.lean`) and
    `not_integrableOn_surfaceProfile_of_id` (`Papers/arxiv_2610_05804/InverseLT.lean`) prove that for
    the positive real-analytic function $\lambda_{ij}(u_i) = u_i$, the surface-profile integrand
    fails to be integrable on $(0, \infty)$ for every $\theta > 0$.
- **Formalized statement**: The inversion and moment theorems in `InverseLT.lean`, `Moments.lean`,
  and `QSMoments.lean` explicitly assume `IsUniformPosBounded lam i` (measurability and uniform
  positive lower/upper bounds $0 < c_1 \le \lambda_{ij}(u_i) \le c_2$ on $(0, \infty)$), which is
  satisfied by all positive analytic constants (`isUniformPosBounded_const_analyticOnNhd`).

---

### 7. Measure and Laplace-Transform Formulation of Proposition 1 (Section 3, Eq. (12))

- **Source statement**: Proposition 1 writes the leading-order solution $f(t, \mathbf{z}; \mathbf{x}(0))$
  in Eq. (12) using products of $f_{\text{1-allele}}$ (which carries a Dirac $\delta$-atom at $0$),
  with a post-critical Jacobian determinant $\det(e^{-\gamma(t - t_{\mathrm{c}})})$ and shifted
  argument $(\mathbf{z}^{\mathrm{T}} e^{-\gamma(t - t_{\rm c})})_i$, while Appendix A proves the
  approximation at the level of Laplace transforms.
- **Note**: Because $f_{\text{1-allele}}$ contains a boundary Dirac $\delta$-atom, for $t > t_{\mathrm{c}}$
  the leading-order measure `leadingOrderPostMeasure` concentrates singular mass on the boundary
  hyperplanes $(\mathbf{z}^{\mathrm{T}} e^{-\gamma(t - t_{\mathrm{c}})})_i = 0$ of the wedge
  `leadingOrderPostWedge` inside $\mathbb{R}_{\ge 0}^d$, so pointwise density or total-variation
  $\mathcal{O}(\theta)$ closeness to a positive-$\theta$ diffusion cannot hold.
- **Formalized statement**: `leadingOrderPreMeasure` and `leadingOrderPostMeasure` in
  `Papers/arxiv_2610_05804/LeadingOrder.lean` formalize both branches as genuine probability
  measures carrying the exact printed Lebesgue densities (including $\det(e^{-\gamma(t - t_{\mathrm{c}})})$)
  on the open orthant and open wedge interior (`leadingOrderPreMeasure_restrict_posOrthant`,
  `leadingOrderPostMeasure_restrict_openWedge`), while `integral_exp_neg_eq_exactBranchingLT_of_forward`
  (`Characteristics.lean`) and `isBigO_forwardMeasure_LT_sub_leadingOrderPreMeasure` /
  `isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure` (`LeadingOrder.lean`) prove the
  Laplace-transform approximation directly for any forward-equation solution.

## Source & Attribution

- **Title**: *Multi-type branching diffusions with small mutation rates*
- **Author(s)**: Conrad J. Burden
- **Copyright**: Copyright © 2026 Conrad J. Burden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05804 (`arXiv:2610.05804v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, equations, propositions, lemmas, theorems,
examples, integral tables, and proofs in `Multitype_branching_paper_ArXiv.tex`
(staged 2026-10-05; version number not specified separately in `SOURCE_LICENSE.txt`), spanning
Sections 1–5, Table 1, and Appendices A–E:

- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Numerical figure**: Figure 1 (`3alleleCharacteristics_theta0.001.pdf`) illustrates a numerical
  ODE integration for $d = 3$ and is not numerically plotted here; the exact and approximate
  characteristic ODE systems and their quantitative
  comparison are proved analytically.
- **Statement discrepancies & regularity notes**: Five statement discrepancies and two
  regularity/formulation clarifications found while formalizing Sections 3–4 and Appendices A & E
  are documented in `## Formalization Notes`, backed by compiling Lean counterexamples and proofs
  of the sharp repaired statements.

## Module Structure & Source Correspondence

| Source section / result | Lean module | Key declarations (`Papers.arxiv_2610_05804`) |
|:--- |:--- |:--- |
| Section 1, Section 2, Section 2.1 | `Defs.lean` | `IsNormalizedMutationGenerator`, `IsLeftStationaryDist`, `mutationRateMatrix`, `multitypeBranchingGen`, `scaledBranchingGen`, `laplaceDualOp`, `scaledBranchingGen_exp_eq_laplaceDualOp`, `hasDerivAt_laplaceTransform_of_forward`, `fellerMu`, `fellerBeta` |
| Section 2 & Section 2.1 | `FellerOneAllele.lean` | `fellerMeasure`, `isProbabilityMeasure_fellerMeasure`, `scaledFellerMeasure`, `scaledFellerMeasure_eq_map`, `scaledFellerLimitMeasure`, `zetaOneAllele`, `integral_exp_neg_scaledFellerMeasure`, `hasDerivAt_charOneAllele`, `hasDerivAt_zetaOneAllele_pde`, `oneAncestorOneAlleleDensity`, `tendsto_oneAncestorOneAlleleDensity` |
| Appendix A & Section 2.1 (Eq. (7)) | `Characteristics.lean` | `charVectorField`, `IsBackwardCharCurve`, `exists_isBackwardCharCurve`, `backwardCharCurve`, `backwardCharInit`, `backwardCharCurve_cocycle`, `exactBranchingLT`, `exactBranchingLT_zero_gamma`, `exactBranchingLT_diag`, `eq_exactBranchingLT_of_laplaceDualOp`, `integral_exp_neg_eq_exactBranchingLT_of_forward` |
| Section 3 & Appendix A (Eq. (27), rescaled $\tau$-ODE, flow estimates) | `LeadingOrderFlow.lean` | `criticalTime`, `criticalTime_smul_charVectorField`, `criticalTime_smul_charVectorField_ne_plus`, `approxCharVectorField`, `hasDerivAt_approxCharPhaseTwo`, `isBigO_boundaryMatch_fellerMu_criticalTime`, `backwardCharInit_postCritical_approx_bound` |
| Section 3 (Proposition 1, Eq. (12), wedge support, parent-independent Example) & Appendix A | `LeadingOrder.lean` | `leadingOrderPreMeasure`, `leadingOrderPostMeasure`, `leadingOrderPreMeasure_restrict_posOrthant`, `leadingOrderPostMeasure_restrict_openWedge`, `leadingOrderPostWedge`, `support_leadingOrderPostMeasure_subset_wedge`, `integral_exp_neg_leadingOrderPostMeasure`, `parentIndepMutationGenerator`, `exp_smul_mutationRateMatrix_parentIndep`, `det_exp_neg_parentIndep`, `vecMul_exp_neg_parentIndep`, `parentIndep_vecMul_exp_ne_paper_formula`, `isBigO_exactBranchingLT_sub_leadingOrderPreMeasure`, `isBigO_exactBranchingLT_sub_leadingOrderPostMeasure`, `isBigO_forwardMeasure_LT_sub_leadingOrderPreMeasure`, `isBigO_forwardMeasure_LT_sub_leadingOrderPostMeasure`, `not_isBigO_theta_leadingOrderPost_counterexample` |
| Section 4.1, Appendix B, & Appendix C (Eqs. (37)–(42)) | `PerturbativeLT.lean` | `zetaZero`, `phiZero`, `xiZero`, `phiOne`, `hasDerivAt_phiOne`, `xiOne`, `xiOneClosedForm`, `xiOne_eq_xiOneClosedForm`, `isBigO_exactBranchingLT_sub_firstOrder`, `isBigO_exactBranchingLT_sub_xiOneClosedForm`, `zetaOneAncestorExact`, `tendsto_zetaOneAncestorExact`, `isBigO_zetaOneAncestorExact_sub_firstOrder`, `tildeFOne`, `tildeT1`, `tildeT2`, `tildeT3`, `tildeT3_eq_partialFractions`, `tildeFOne_eq_parts` |
| Table 1 & Appendix D (Eqs. (51)–(56)) | `SpecialIntegrals.lean` | `expIntegralE1_eq_integral_Ioi_one`, `eulerHypergeomOneNat`, `eulerHypergeomOneNat_eq_ordinaryHypergeometric`, `integral_Ioi_pow_mul_expIntegralE1`, `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_eulerHypergeomOneNat`, `integral_Ioi_pow_mul_exp_mul_expIntegralE1_eq_sum`, `exists_laplace_regularized_rpow_exp_neg_sub_log_le`, `isBigO_integral_Ioi_rpow_mul_theta_sub_one_exp_neg`, `laplace_linear_exp_neg_sub_one`, `laplace_expIntegralE1_sub_mul_exp`, `not_integrableOn_surface_rpow_of_id` |
| Section 4.2 & Section 5 | `BoundaryProfiles.lean` | `coordAxisMeasure`, `coordPlaneMeasure`, `ancestralZeroProfile`, `lineParProfile`, `linePerpProfile`, `surfaceProfile`, `oneAncestorUBoundaryIntegral`, `oneAncestorZBoundaryIntegral`, `monomialProd`, `multiIndexDeg`, `oneAncestorXBoundaryMoment`, `oneAncestorXBoundaryMoment_eq_fellerBeta_pow_mul`, `IsUniformPosBounded`, `isUniformPosBounded_of_bounds`, `not_integrableOn_ancestralZero_exp_neg_two` |
| Section 4.2 & Appendix C (Eqs. (44)–(49)) | `InverseLT.lean` | `laplace_T1_eq_tildeT1`, `laplace_T2_eq_tildeT2`, `isBigO_laplace_T3Part1`, `isBigO_laplace_T3_sub_tildeT3`, `appendixC_orderZero_assembly`, `appendixC_linePar_assembly`, `appendixC_linePerp_assembly`, `appendixC_surface_assembly`, `integrable_exp_neg_sum_mul_surfaceProfile`, `boundaryFirstOrderLT_eq_tildeFOne`, `isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder`, `isBigO_oneAncestorZBoundaryIntegral_sub_zetaOneAncestorExact`, `not_integrableOn_surfaceProfile_of_id` |
| Section 5 (moments, normalization, hypergeometric forms, $\alpha \to 0$ limits) | `Moments.lean` | `momentUii`, `momentUij`, `momentUiij`, `isBigO_oneAncestorZBoundaryIntegral_const_one`, `oneAncestorXBoundaryMoment_eq_zero_of_two_off_diag`, `isBigO_oneAncestorUMoment_self`, `isBigO_oneAncestorUMoment_other`, `isBigO_oneAncestorUMoment_cross`, `isBigO_oneAncestorXMoment_self`, `momentUij_eq_eulerHypergeom`, `momentUiij_eq_ordinaryHypergeometric`, `tendsto_momentUii_zero`, `tendsto_momentUij_zero`, `tendsto_momentUiij_zero` |
| Section 5.1 & Appendix E | `QSMoments.lean` | `unperturbedQSMeasure`, `isProbabilityMeasure_unperturbedQSMeasure`, `integral_unperturbedQSMeasure_pow`, `qsSingleMomentAtTime`, `qsCrossMomentAtTime`, `qsSingleMomentLimit`, `qsCrossMomentLimit`, `isBigO_sum_oneAncestorXMoment_single_sub_qsSingleMomentAtTime`, `isBigO_sum_oneAncestorXMoment_cross_sub_qsCrossMomentAtTime`, `tendsto_qsSingleMomentAtTime_atTop`, `qsSingleMomentLimit_one`, `tendsto_qsCrossMomentAtTime_atTop`, `appendixE_singleMoment_ne_paper_formula`, `appendixE_crossMoment_ne_paper_formula`, `appendixE_crossMoment_sign_ne_at_neg_half` |

## Building

```bash
lake build
```
