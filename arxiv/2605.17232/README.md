# Formalization of `arXiv:2605.17232v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher,
and Markos A. Katsoulakis, *"Vocabulary-size-independent Convergence of Discrete Diffusion Models:
adjoint equations induce the right space"* (`arXiv:2605.17232v5`,
`main.tex`).

## Source & Attribution

- **Title**: *Vocabulary-size-independent Convergence of Discrete Diffusion Models: adjoint equations induce the right space*
- **Author(s)**: Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis
- **Copyright**: Copyright © 2026 Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Markos A. Katsoulakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17232 (`arXiv:2605.17232v5`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The paper establishes vocabulary-size-independent ($S$-independent) convergence guarantees for
score-based continuous-time Markov chain (CTMC) discrete diffusion models on product sequence
spaces $\mathcal{X} = S^d$ across **masked (absorbing)**, **uniform**, and **general** rate
matrices, allowing singular priors and time-inhomogeneous schedules
$\beta : [0, T] \to \mathbb{R}_{\ge 0}$, together with early-stopping IPM bounds and expected
uniformization step complexities. All declarations reside strictly inside
`namespace Papers.arxiv_2605_17232` and are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

### Verification & Scope Notes

- **Regularity of the reverse dynamics**: In addition to Assumption 1 (`IsIntegrableRateMatrix` of
  the forward generator $Q_t$, equivalent to `IntervalIntegrable β volume 0 T` for masked/uniform
  product generators), well-posedness of the approximate reverse CTMC ODE and Kolmogorov backward equation requires
  entrywise integrability of the approximate reverse generator $\tilde{Q}_t^{\leftarrow}$. We
  formalize both full-horizon `[0, T]` bounds (`MainTheorem.lean`, `GeneralRateBounds.lean`) under
  `IsIntegrableRateMatrix (approxRevGen Q sTil) T` and early-stopping `[δ, T]` bounds
  (`EarlyStopping.lean`) with score-estimator hypotheses restricted strictly to `Icc δ T`, covering
  singular clean data where $s_t(\mathbf{x})_{\mathbf{y}} \sim 1/t$ as $t \to 0^+$.
- **Integrability of $\mathcal{L}_{\mathrm{WSM}}$**: In bounds involving the weighted
  score-matching loss $\mathcal{L}_{\mathrm{WSM}}$ (or its $\delta$-truncated counterpart
  $\mathcal{L}_{\mathrm{WSM}}^\delta$), we include `IntervalIntegrable` of the integrand so the
  Bochner interval integral is genuinely defined rather than defaulted to zero.
- **Joint intended-domain non-vacuity**: Concrete multi-token witnesses on `Fin 2 → Fin 3` with
  non-exact score estimators verify joint satisfiability of all hypotheses across all main results:
  `joint_nonvacuity_masked_thm_5_1` and `joint_nonvacuity_uniform_thm_5_1` (`NonVacuity.lean`),
  `joint_nonvacuity_uniform_se_thm_spec` and `joint_nonvacuity_general_rate_thm_spec`
  (`GeneralRateBounds.lean`), `joint_nonvacuity_cor_ES_masked` and
  `joint_nonvacuity_cor_ES_uniform` (`EarlyStopping.lean`), and
  `joint_nonvacuity_cor_stepComplexity_masked` and `joint_nonvacuity_cor_stepComplexity_uniform`
  (`StepComplexity.lean`).
- **Table 2 normalization note**: A factor-of-2 normalization mismatch in Rows 1–3 of
  `Table 2` (`main.tex:315-317`) is documented in
  [Formalization Notes](#formalization-notes) with machine-checked counterexamples in
  [`Errata.lean`](Papers/arxiv_2605_17232/Errata.lean) and both consistent conventions proved in
  [`IpmInstances.lean`](Papers/arxiv_2605_17232/IpmInstances.lean).

## Module Map

| Module | Role |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2605_17232/Defs.lean) | Token and Kronecker-sum generators, base distributions, `Assumption 1` (`IsIntegrableRateMatrix`), discrete scores, reverse generators, exit/entrance rates (`exitRate`, `entranceRate`), full and `[a, b]`-truncated training losses ($\mathcal{L}_{\mathrm{WSM}}$, $\mathcal{L}_{\mathrm{SE}}$, $\mathcal{L}_{\mathrm{WRSM}}$, $\mathcal{L}_3$), successor sets, and IPMs |
| [`ForwardProcess.lean`](Papers/arxiv_2605_17232/ForwardProcess.lean) | Regularized rate evolutions (`Matrix.markovEvolution` / `Matrix.markovFlow`), KFE, Kronecker-sum product factorization, positive marginal lower bounds, and a.e. score-marginal cancellation |
| [`Adjoint.lean`](Papers/arxiv_2605_17232/Adjoint.lean) | Exact reverse KFE, approximate reverse process, error ODE, adjoint KBE, sup-norm/oscillation contraction, and duality identity |
| [`TrainingLosses.lean`](Papers/arxiv_2605_17232/TrainingLosses.lean) | Uniform flux bound, conditional expectation re-indexing, Bregman cubic inequality, and masked prior mismatch |
| [`GeneralRateLosses.lean`](Papers/arxiv_2605_17232/GeneralRateLosses.lean) | General-rate forward evolution (`forwardMarginalGeneral`), a.e. score-marginal cancellation and adjoint duality, general/masked/uniform $\mathcal{L}_3$ equivalence, general-rate $\mathcal{L}_{\mathrm{WRSM}} \le 2\mathcal{L}_{\mathrm{SE}} + \frac{4}{3}\mathcal{L}_3$, and general SE/WSM error bounds |
| [`PoissonUniformization.lean`](Papers/arxiv_2605_17232/PoissonUniformization.lean) | Per-site uniformization of `uniformTokGenerator`, time-inhomogeneous Poisson intensity `scheduleIntensityMeasure`, path regularity, and multi-time finite-dimensional Markov cylinder laws |
| [`UniformCoupling.lean`](Papers/arxiv_2605_17232/UniformCoupling.lean) | Coupling TV characterization, synchronous joint CTMC coupling with multi-time Markov verification, and uniform prior-mismatch bound |
| [`EarlyStoppingLemmas.lean`](Papers/arxiv_2605_17232/EarlyStoppingLemmas.lean) | Diagonal-dominance TV helper, early-stopping TV bounds for uniform and masked forward processes, and IPM triangle/TV-comparison helpers |
| [`StepComplexityLemmas.lean`](Papers/arxiv_2605_17232/StepComplexityLemmas.lean) | Factorized posteriors and score representations, masked score-rate sum bound, logarithmic time-ratio bounds, and expected uniformization step-count bounds |
| [`MainTheoremBase.lean`](Papers/arxiv_2605_17232/MainTheoremBase.lean) | `Assumption 1` equivalences, oscillation centering, masked weak-error bounds (Case 1 of `Lemma 3.2`), and uniform TV-parameterized weak-error bound |
| [`MainTheorem.lean`](Papers/arxiv_2605_17232/MainTheorem.lean) | Uniform $\mathcal{L}_{\mathrm{WSM}}$ weak-error bounds (Case 2(b) of `Lemma 3.2`), TV-IPM duality identities, and TV bounds for Cases 1 and 2(b) |
| [`GeneralRateBounds.lean`](Papers/arxiv_2605_17232/GeneralRateBounds.lean) | Case 2(a) (uniform $\mathcal{L}_{\mathrm{SE}} + \frac{2}{3}\mathcal{L}_3$) and Case 3(a,b) (general rate with $\mu^{\mathrm{out}}$ and $\mu^{\mathrm{in}}$) of `Lemma 3.2`, and `Corollary D.1`, plus joint non-vacuity witnesses |
| [`EarlyStopping.lean`](Papers/arxiv_2605_17232/EarlyStopping.lean) | Early-stopping IPM convergence bounds across all 5 rate/loss combinations with genuinely $\delta$-truncated losses, plus joint non-vacuity witnesses |
| [`StepComplexity.lean`](Papers/arxiv_2605_17232/StepComplexity.lean) | Geometric time-grid existence and `Corollary 3.4` (Cases 1 and 2: $\varepsilon$-accuracy IPM guarantees paired with expected uniformization step-complexity bounds), plus joint non-vacuity witnesses |
| [`IpmInstances.lean`](Papers/arxiv_2605_17232/IpmInstances.lean) | Unified IPM specialization (`Theorem 3.1` Cases 1 and 2(b)) and all 8 rows of `Table 2` (TV, per-position TV & union class, $k$-gram TV, bounded Lipschitz, Hamming $W_1$, embedding $W_1$ / `TauCeti.wassersteinEDist`, unit-diagonal and general RKHS MMD / `RKHS.mmd`) |
| [`NonVacuity.lean`](Papers/arxiv_2605_17232/NonVacuity.lean) | Joint intended-domain non-vacuity witnesses for Cases 1 and 2(b) of `Theorem 3.1` / `Lemma 3.2` |
| [`Errata.lean`](Papers/arxiv_2605_17232/Errata.lean) | Machine-checked genuine-carrier counterexamples for the `Table 2` Rows 1–3 factor-of-2 normalization note documented in [Formalization Notes](#formalization-notes) |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`, `v5`) | Description | Lean Declaration(s) (`Papers.arxiv_2605_17232`) |
| :--- | :--- | :--- |
| `Eq. (2)` (`main.tex:181`), `Eq. (3)` (`main.tex:187`) | Masked/uniform token & Kronecker-sum generators | `maskedTokGenerator`, `uniformTokGenerator`, `productTokGenerator`, `scaledProdGen`, `maskedRateMatrix`, `uniformRateMatrix` |
| `Eq. (1)` (`main.tex:174`) & factorization | Forward marginal KFE & product kernel | `forwardMarginal`, `forwardMarginalGeneral`, `ae_hasDerivAt_forwardMarginal`, `forwardMarginal_eq_sum_prod` |
| `Eq. (5)` (`main.tex:201`), `Eq. (6)` (`main.tex:211`) | Discrete score & reverse generator | `discreteScore`, `revRateMatrix`, `ae_hasDerivAt_reverse_forwardMarginal_{masked,uniform}`, `ae_score_marginal_cancel_general` |
| `Eq. (7)` (`main.tex:216`), `Eq. (8)` (`main.tex:221`), `Eq. (68)` (`main.tex:1510`) | WSM, SE, WRSM, and $\mathcal{L}_3$ losses (full & $\delta$-truncated) | `wsmLoss`, `wsmLossIcc`, `bregmanDiv`, `seLoss`, `seLossIcc`, `wrsmLoss`, `wrsmLossIcc`, `cubicRemainderLoss{,Icc,Uniform,UniformIcc,General,GeneralIcc}` |
| `Eq. (11)` (`main.tex:243`) | Integral probability metric $\gamma_\Psi(p, q)$ | `ipmDist`, `ipmDist_le`, `abs_expectation_sub_le_ipmDist` |
| `Eq. (9)` (`main.tex:231`), `Eq. (12)` (`main.tex:251`), `Eq. (13)` (`main.tex:256`) | Approximate reverse process, error ODE, adjoint KBE | `approxRevGen`, `approxReverseMarginal{,Icc}`, `errorMarginal`, `adjointBackwardSol{,Icc}`, `ae_hasDerivAt_adjointBackwardSol` |
| `Assumption 1` (`main.tex:266-270`) | Entrywise rate-matrix integrability | `IsIntegrableRateMatrix`, `isIntegrableRateMatrix_{masked,uniform}RateMatrix_iff` |
| `Theorem 3.1` (`main.tex:276-326`, Cases 1, 2a, 2b, 3a, 3b) | Unified IPM convergence bounds across all 5 rate/loss combinations | `ipmDist_masked{,_of_osc}_le`, `ipmDist_uniform_se{,_of_osc}_le`, `ipmDist_uniform{,_of_osc}_le`, `ipmDist_general_se{,_of_osc}_le`, `ipmDist_general_wsm{,_of_osc}_le` |
| `Table 2` (`main.tex:307-325`, Rows 1–8) | TV, per-pos TV, $k$-gram TV, BL, $W_1^{d_H}$, $W_1^{d_{\mathrm{embed}}}$, MMD | `ipmDist_supBall_*`, `tvDistVec_coordMarginal_*`, `perPosUnionTestClass`, `ipmDist_perPosUnionTestClass_*`, `ipmDist_kGramTestClass_*`, `ipmDist_boundedLipschitz_*`, `ipmDist_hammingW1_*`, `wassersteinEDist_*`, `ipmDist_mmd_*`, `rkhs_mmd_*` |
| `Lemma 3.2` (`main.tex:366-388`) & `Table 3` (`main.tex:375-387`) | Weak error bounds across all 5 rate/loss combinations | `abs_expectation_sub_masked{,_centered}_le`, `abs_expectation_sub_uniform_se{,_centered}_le`, `abs_expectation_sub_uniform{,_centered}_le`, `abs_expectation_sub_general_se{,_centered}_le`, `abs_expectation_sub_general_wsm{,_centered}_le` |
| `Corollary D.1` (`main.tex:1010-1030`, Cases 1, 2a, 2b, 3a, 3b) | Total variation convergence bounds across all 5 combinations | `tvDistVec_masked_le`, `tvDistVec_uniform_se_le`, `tvDistVec_uniform_le`, `tvDistVec_general_se_le`, `tvDistVec_general_wsm_le` |
| `Corollary 3.3` (`Eq. (20)` at `main.tex:466`, all 5 cases) | Early-stopping IPM bounds with $\delta$-truncated losses | `ipmDist_early_stopped_{masked,uniform_se,uniform_wsm,general_se,general_wsm}{,_of_osc}_le`, `abs_expectation_sub_{masked,uniform_se,uniform_wsm,general_se,general_wsm}_Icc_truncated_le` |
| `Corollary 3.4` (`main.tex:476-495`, Cases 1 & 2) | Expected uniformization step complexity for $\gamma_\Psi(p_{\mathrm{data}}, \tilde{p}_\delta) < \varepsilon$ | `exists_geometric_timeGrid`, `ipmDist_early_stopped_{masked,uniform_se}{,_of_osc}_lt_of_params`, `cor_stepComplexity_{masked,uniform}{,_bigO}` |
| `Eq. (43)` (`main.tex:905`) & `Lemma E.1` (`main.tex:1130-1135`) | Adjoint duality identity & KBE sup-norm/oscillation contraction | `expectation_sub_approxReverseMarginal_{masked,uniform}`, `expectation_sub_approxReverseMarginalGeneral{,Icc}_eq`, `norm_adjointBackwardSol_le`, `abs_sub_adjointBackwardSolIcc_le` |
| `Lemma E.2` (`main.tex:1194-1202`) | Uniform forward flux symmetry & integral bound | `sum_uniformRateMatrix_swap_eq`, `integral_sum_uniformRateMatrix_le`, `sqrt_integral_sum_uniformRateMatrix_le`, `sqrt_integral_sum_uniformRateMatrix_eq_and_le` |
| `Lemma E.3` (`main.tex:1228-1234`) | Conditional non-mask expectation identity | `sum_nonMask_successor_eq_condExpect` |
| `Lemma E.4` (`main.tex:1247-1254`), `Lemma E.5` (`main.tex:1295-1308`) | Elementary log-cubic and Bregman cubic inequalities | `elementary_log_cubic_bound`, `half_rel_sq_le_bregmanDiv_add_cubic` |
| `Lemma E.6` (`main.tex:1324-1330`) & `Corollary E.7` (`main.tex:1350-1365`) | General-rate error bound by $\mathcal{L}_{\mathrm{SE}} + \frac{2}{3}\mathcal{L}_3$ and exit rate $\mu^{\mathrm{out}}$ | `abs_integral_error_le_se_general{,_Icc}`, `abs_integral_error_le_exitRate_se{,_Icc}`, `integral_exitRate_Icc_le` |
| `Lemma E.9` (`main.tex:1410-1415`) & `Corollary E.10` (`main.tex:1428-1443`) | General-rate error bound by $\mathcal{L}_{\mathrm{WSM}}$ and entrance rate $\mu^{\mathrm{in}}$ | `abs_integral_error_le_wsm_general{,_Icc}`, `abs_integral_error_le_entranceRate_wsm{,_Icc}`, `integral_entranceRate_Icc_le` |
| `Lemma E.12` (`main.tex:1508-1527`) | $\mathcal{L}_{\mathrm{WRSM}} \le 2\mathcal{L}_{\mathrm{SE}} + \frac{4}{3}\mathcal{L}_3$ (masked and general rate) | `wrsmLoss_le_two_seLoss_add_cubic_masked`, `wrsmLoss_le_two_seLoss_add_cubic_general`, `wrsmLossIcc_le_two_seLossIcc_add_cubic_general` |
| `Lemma E.13` (`main.tex:1539-1557`) | Equivalence of general, masked, and uniform $\mathcal{L}_3$ formulations | `cubicRemainderLossGeneral{,Icc}_eq_exit`, `cubicRemainderLossGeneral{,Icc}_masked_eq`, `cubicRemainderLossGeneral{,Icc}_uniform_eq` |
| `Lemma E.14` (`main.tex:1595-1600`) | Masked prior-mismatch TV bound | `singleTokenMaskProb`, `tvDistVec_forwardMarginal_masked_le` |
| `Lemma F.1` (`main.tex:1647-1661`) | Coupling characterization of TV distance | `probTvDist_isLeast_coupling`, `probTvDist_le_of_isCoupling`, `tvDistVec_le_of_hasLaw` |
| `Lemma F.2` (`main.tex:1702-1709`) | Poisson uniformization & per-site CTMC Markov law | `scheduleIntensityMeasure`, `uniformizedSiteState`, `ae_uniformizedSiteState_{zero,right_constant}`, `uniformizedSiteState_fin_time_measureReal_eq`, `uniformizedSiteState_markov_property` |
| `Remark F.3` (`main.tex:1737-1746`) & `Theorem F.4` (`main.tex:1750-1757`) | Joint CTMC coupling, finite-dim Markov laws & uniform prior bound | `syncCouplingMeasure`, `ae_coupled{X,Y}_zero`, `coupled{X,Y}_fin_time_measureReal_eq`, `coupled{X,Y}_markov_property`, `tvDistVec_forwardMarginal_uniform_le{,_of_log_le}` |
| `Lemma G.1` (`main.tex:1833-1838`) | Early-stopping TV bound under uniform transitions | `tvDistVec_forwardMarginal_uniform_early_stop{,_self}_le{,_one_sub_pow,_one_sub_exp}` |
| `Lemma G.2` (`main.tex:1862-1867`) | Early-stopping TV bound under masked transitions | `tvDistVec_forwardMarginal_masked_early_stop{,_self}_le{,_one_sub_exp}` |
| `Lemma I.1` (`main.tex:2056-2061`) | Conditional Bayes expectation formula for discrete scores | `discreteScore_prodKernelMarginal_eq_posterior_expectation` |
| `Lemma I.2` (`main.tex:2078-2083`) | Masked score representation via posterior coordinate marginals | `discreteScore_masked_eq_ratio_mul_posteriorCoord` |
| `Lemma I.3` (`main.tex:2119-2124`) | Masked score-rate sum bound $\sum_{\mathbf{y} \neq \mathbf{x}} s_t(\mathbf{x})_{\mathbf{y}} Q_t(\mathbf{y}, \mathbf{x})$ | `sum_discreteScore_mul_maskedRateMatrix_le{,_div_integral}` |
| `Lemma I.4` (`main.tex:2143-2148`) | Elementary logarithmic ratio inequality $r - 1 \le \frac{R - 1}{\log R} \log r$ | `sub_one_le_div_log_mul_log` |
| `Lemma I.5` (`main.tex:2167-2173`), `Eq. (104)` (`main.tex:2221`), `Eq. (111)` (`main.tex:2272`) | Time-grid ratio bound and expected uniformization step bounds | `time_ratio_sub_div_le`, `timeGrid_ratio_sub_div_le`, `uniformizationPoissonRate`, `expectedUniformizationSteps`, `expectedUniformizationSteps_{masked,uniform}_le` |

## Formalization Notes

This section documents two aspects of the formalization relative to `arXiv:2605.17232v5`
(`main.tex`): a minor factor-of-2 normalization discrepancy in `Table 2` Rows 1–3, and the
explicit regularity/totalization hypotheses needed for Carathéodory ODE well-posedness and Bochner
integrability.

### Factor-of-2 Normalization in Table 2 Rows 1–3

- **Compiled Location (`arXiv:2605.17232v5`)**: `main.tex`,
  `Theorem 3.1` (`main.tex:276-326`) and `Table 2` (rows 1–3, `main.tex:315-317`).
- **Discrepancy**: `Theorem 3.1` states $\gamma_\Psi(p_{\mathrm{data}}, \tilde{p}_0) \le 2 C_\Psi B$,
  where $B$ is the bracketed parenthetical factor from `Lemma 3.2` (`main.tex:366-388`), and `Table 2`
  lists for Total Variation (and similarly Per-position TV and Block / $k$-gram TV):
  $$\Psi = \{\psi : \mathcal{X} \to \mathbb{R} \mid \|\psi\|_\infty \le 1\}, \qquad C_\Psi = \frac{1}{2}.$$
  Because $\sup_{\|\psi\|_\infty \le 1} |\mathbb{E}_p[\psi] - \mathbb{E}_q[\psi]| = 2\,\mathrm{TV}(p, q)$
  (as explicitly used in the proof of `Corollary D.1`, `main.tex:1043-1050`), substituting
  $\Psi = \{\|\psi\|_\infty \le 1\}$ and $C_\Psi = \frac{1}{2}$ into $2 C_\Psi B$ yields
  $\gamma_{\{\|\psi\|_\infty \le 1\}}(p_{\mathrm{data}}, \tilde{p}_0) \le B$, i.e.,
  $\mathrm{TV}(p_{\mathrm{data}}, \tilde{p}_0) \le B / 2$, which is smaller than the true bound in
  `Corollary D.1` (`main.tex:1013-1029`) by a factor of $2$.
- **Machine-Checked Counterexamples**: In [`Errata.lean`](Papers/arxiv_2605_17232/Errata.lean),
  `Papers.arxiv_2605_17232.Table2UnitBallFailsHalf` encodes the concrete uniform diffusion model
  on `Fin 1 → Fin 3` ($S = 3$, $d = 1$, $T = 1$, $\beta(t) \equiv \frac{1}{100}$, strictly positive
  $p_0 = (\frac{9}{10}, \frac{1}{20}, \frac{1}{20})$, and exact score $\tilde{s} = s$ so
  $\mathcal{L}_{\mathrm{WSM}}(s, \tilde{s}) = 0$), where all convergence hypotheses hold,
  $2 \cdot \frac{1}{2} \cdot B = e^{-1/100} \le 1$, and
  $$\gamma_\Psi(p_0, \tilde{p}_0) > 1 \ge 2 C_\Psi B.$$
  Three theorems instantiate this model across `Table 2` Rows 1–3 with
  $C_\Psi = \frac{1}{2}$:
  - Row 1 (TV): `Papers.arxiv_2605_17232.counterexample_table2_tv_unit_ball_constant` for
    $\Psi = \{\psi \mid \|\psi\|_\infty \le 1\}$;
  - Row 2 (Per-position TV): `Papers.arxiv_2605_17232.counterexample_table2_per_pos_tv_unit_ball_constant`
    for both the coordinate class `perPosTestClass 1 (Fin 3) 0 1` and the union class
    `perPosUnionTestClass 1 (Fin 3) 1`;
  - Row 3 (Block / $k$-gram TV): `Papers.arxiv_2605_17232.counterexample_table2_kgram_tv_unit_ball_constant`
    for `kGramTestClass 1 1 (Fin 3) 1`.
- **Resolution in Formalization**: Both consistent conventions are formalized in
  [`Papers/arxiv_2605_17232/IpmInstances.lean`](Papers/arxiv_2605_17232/IpmInstances.lean):
  - With $\Psi = \{\psi \mid \|\psi\|_\infty \le \frac{1}{2}\}$ (so $\gamma_\Psi = \mathrm{TV}$) and
    $C_\Psi = \frac{1}{2}$, yielding $\gamma_\Psi(p_0, \tilde{p}_0) \le B$ (`ipmDist_supBall_half_masked_le`,
    `ipmDist_supBall_half_uniform_le`, `tvDistVec_coordMarginal_*`, `ipmDist_perPosUnionTestClass_half_*`,
    `tvDistVec_blockMarginal_*`, `ipmDist_kGramTestClass_half_*`);
  - With $\Psi = \{\psi \mid \|\psi\|_\infty \le 1\}$ (so $\gamma_\Psi = 2\,\mathrm{TV}$) and
    $C_\Psi = 1$, yielding $\gamma_\Psi(p_0, \tilde{p}_0) \le 2 B$ (`ipmDist_supBall_one_masked_le`,
    `ipmDist_supBall_one_uniform_le`, `ipmDist_perPosTestClass_*`, `ipmDist_perPosUnionTestClass_one_*`,
    `ipmDist_kGramTestClass_one_*`).

### Explicit Reverse-Generator Integrability, Totalization Guards, and Score-Ratio Hypotheses

- **Approximate reverse-generator integrability (`IsIntegrableRateMatrix (approxRevGen Q sTil) T` /
  `IntegrableOn ... (Icc δ T)`)**: `Assumption 1` (`main.tex:266-270`) requires local integrability
  only of the forward rate matrix $Q_t$. When $p_0$ is singular ($p_0(\mathbf{x}) = 0$), the true
  score $s_t(\mathbf{x})_{\mathbf{y}}$ can behave like $1/t$ near $t = 0$ (`main.tex:459`), and the
  Carathéodory ODEs for the approximate reverse flow `Eqs. (9)–(10)` (`main.tex:231-238`) and
  adjoint backward equation `Eq. (13)` (`main.tex:256`) require entrywise integrability of
  $\tilde{Q}_t^{\leftarrow}$ on $[0, T]$ (or $[\delta, T]$ under early stopping in `Corollary 3.3`,
  `main.tex:463-471`). This regularity condition is made explicit on the general convergence
  theorems (`MainTheoremBase.lean`, `MainTheorem.lean`, `GeneralRateBounds.lean`,
  `EarlyStopping.lean`). In [`StepComplexity.lean`](Papers/arxiv_2605_17232/StepComplexity.lean),
  `cor_stepComplexity_masked{,_bigO}` and `cor_stepComplexity_uniform{,_bigO}` (`Corollary 3.4`,
  `main.tex:476-495`) derive `IntegrableOn` of $\tilde{Q}_t^{\leftarrow}$ on $[\delta, T]$
  internally from $\delta > 0$, $0 < \beta_{\min} \le \beta \le \beta_{\max}$, `hsTil_upper`, and
  (in the uniform case) `hscore`.
- **WSM integrand `IntervalIntegrable` guard**: Mathlib's `intervalIntegral` (`∫ t in a..b, f t`)
  totalizes non-integrable integrands to `0`. Without `IntervalIntegrable` of the `Eq. (7)`
  (`main.tex:216-219`) integrand, an estimator such as $\tilde{s}_t \sim t^{-1/2}$ can have an
  integrable reverse generator while $(s_t - \tilde{s}_t)^2 \sim t^{-1}$ is non-integrable, making
  `wsmLoss` evaluate to `0` by totalization. All WSM bounds (`MainTheorem.lean`,
  `GeneralRateBounds.lean`, `EarlyStopping.lean`) explicitly assume `IntervalIntegrable` of the WSM
  integrand.
- **Relative score-ratio condition (`hsTil_bdd`)**: All $\mathcal{L}_{\mathrm{SE}}$-based bounds
  require $\tilde{s}_t(\mathbf{x})_{\mathbf{y}} \in [s_t(\mathbf{x})_{\mathbf{y}}/2,\, 3 s_t(\mathbf{x})_{\mathbf{y}}/2]$
  for $p_t(\mathbf{x}) Q_t(\mathbf{y}, \mathbf{x}) > 0$, matching 1:1 the standing hypothesis stated in
  `Theorem 3.1` (`main.tex:278`) and `Lemma E.5` (`main.tex:1295-1308`).
