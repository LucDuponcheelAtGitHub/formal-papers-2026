# Heath-Brown Identities for Fractional Powers of $\zeta$ (`arXiv:2608.07198`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicolas Robles, *"Heath-Brown identities for fractional powers of $\zeta$"* (`arXiv:2608.07198`), establishing fractional Heath-Brown identities for the generalized divisor functions $d_{\pm a/b}$ ($1 \le a < b$, $\gcd(a, b) = 1$) and the Möbius function $\mu = d_{-1}$, Vinogradov-type exponential sum estimates, minor-arc savings, arbitrary-precision major-arc expansions, exact uniform supremum bounds, and $L^s$ moment asymptotics for $s > 2$.

## Formalization Notes

Source paper: Nicolas Robles, *"Heath-Brown identities for fractional powers of $\zeta$"* (`arXiv:2608.07198`, compiled source `main_HB_fractional.tex`).

### 1. Omitted lower bound $M \ge 1$ in Proposition 5.1

- **Source location**: Proposition 5.1 (`main_HB_fractional.tex:3053–3076`, proof at lines `3115–3125`, `arXiv:2608.07198`).
- **Note**: In the proof of Proposition 5.1 (lines 3119–3124), the Dirichlet series $F(s) = \sum_{n \ge 1} a_n n^{-s}$ with $|a_n| \le 1$ and property $\mathcal{P}(w; c_0, \delta, M)$ is majorized by $\zeta(s)$, which has property $\mathcal{P}(1; c_0, \delta, 1)$, yielding Tenenbaum's type $\mathcal{T}(w, 1; c_0, \delta, \max(M, 1))$. The final sentence and statement replace $\max(M, 1)$ by $M$, which omits the requirement $M \ge 1$. Without $M \ge 1$, the stated uniform error bound
  $$O_{c_0, \delta, J}\big(M\, x\, (\log x)^{\mathrm{Re}\, w - 1 - J}\big)$$
  fails for arbitrarily small $M \in (0, 1)$: taking $w = 0$, $J = 1$, $c_0 = 1/4$, $\delta = 1/2$, and $a_N = 1$, $a_{N+1} = -1$ ($a_n = 0$ otherwise) gives an entire Dirichlet polynomial $G(s) = N^{-s} - (N+1)^{-s}$ satisfying $\mathcal{P}(0; 1/4, 1/2, 4 N^{-5/4})$, while at $x = N$ the partial sum equals $1$ and the main term vanishes, contradicting the $O(M N (\log N)^{-2}) = O(N^{-1/4} (\log N)^{-2})$ bound for large $N$.
- **Formalized counterexample**: `Papers.arxiv_2608_07198.prop_LSD_false_without_one_le_M` (`Papers/arxiv_2608_07198/SelbergDelangeInput.lean`), proved under standard Lean axioms.
- **Adjusted formulation and downstream impact**: Adding the hypothesis $M \ge 1$ (equivalently replacing the error factor $M$ by $\max(M, 1)$) restores the theorem in full, formalized as `Papers.arxiv_2608_07198.prop_LSD` (`Papers/arxiv_2608_07198/SelbergDelangeInput.lean`) via `AnalyticNumberTheory.selberg_delange_bounded`. Every application of Proposition 5.1 in the paper satisfies $M \ge 1$ automatically (in Lemma 5.8, $M = 3^{\omega(q)} \ge 1$ for all $q \ge 1$, including $q = 1$ with $M = 1$), so all downstream propositions, theorems, and corollaries hold as stated without modification.

## Source & Attribution

- **Title**: *Heath-Brown identities for fractional powers of $\zeta$*
- **Author(s)**: Nicolas Robles
- **Copyright**: Copyright © 2026 Nicolas Robles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07198 (`arXiv:2608.07198v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every compiled definition, lemma, proposition, theorem, and corollary in `main_HB_fractional.tex` is formalized in `namespace Papers.arxiv_2608_07198` with zero `sorry`s.
- All declarations in `Papers/arxiv_2608_07198/` and the reusable Selberg–Delange library in `PaperLib/NumberTheory/Analytic/SelbergDelange/` depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- The Selberg–Delange method (Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Ch. II.5, Theorem 5.2, cited as Proposition 5.1) is proved in full in the paper-independent modules `PaperLib/NumberTheory/Analytic/SelbergDelange/{HankelGamma,CesaroPerron,ZetaPower,Coefficients,CesaroAsymptotic,Theorem}.lean` and instantiated in `SelbergDelangeInput.lean` via `PropertyP` (which pairs `AnalyticNumberTheory.HasPropertyP` with strict positivity $M > 0$ and explicit Dirichlet-series convergence on $\mathrm{Re}\,s > 1$).
- The Siegel–Walfisz theorem for character twists $d_z \chi$ (Proposition 5.2, Appendix A) is proved directly from Siegel's zero-free region in `TauCeti` via Euler products and the Borel–Carathéodory theorem (`SiegelWalfiszLogBound.lean`, `SiegelWalfiszTwist.lean`).
- See `## Formalization Notes` for one minor source-paper formalization note (the omitted lower bound $M \ge 1$ in Proposition 5.1, disproved without $M \ge 1$ by `prop_LSD_false_without_one_le_M` and repaired in `prop_LSD`; all downstream applications in the paper satisfy $M = 3^{\omega(q)} \ge 1$).

## Module Map

### Paper Modules (`Papers/arxiv_2608_07198/`)

| Module | Contents |
|---|---|
| `DivisorTools.lean` | Divisor functions $\tau_m$, submultiplicativity, maximal order, mean/mean-square bounds, integral domain & $b$-th root uniqueness in $\mathcal{A}$ (Sections 2.2, 2.4) |
| `FractionalDivisor.lean` | Newton binomial series, generalized divisor functions $d_z$, Dirichlet convolution laws, exponential sums $S_z(x, \alpha)$, and Parseval's identity (Section 2.3) |
| `ExpSumTools.lean` | Geometric series, Type I, Type II, mean-square min-bound, and Dirichlet approximation estimates (Sections 2.5, 2.6) |
| `ArithAppTools.lean` | Radicals, Ramanujan sums, twisted Gauss sums, Fourier expansion, radical tail sums, local Dirichlet series $\sigma_{p^k}, \Sigma_q$, character reduction, and Theorem `thm:local` for $\mathfrak{g}_z(q)$ (Sections 2.6, 5.2) |
| `AnalyticKernelTools.lean` | Binomial Taylor bounds, logarithmic integrals, oscillatory kernels $W_w, \Phi_w, K_0$, kernel moments $A_s$, $L^s$ perturbation, and singular series $\mathfrak{G}_s(z)$ (Section 2.7) |
| `HeathBrownIdentity.lean` | General-depth and fifth-order fractional Heath-Brown identities for $d_{-h/b}$, $d_{h/b}$, $\mu$, and explicit warm-ups $z = \pm 1/2, \pm 1/3$ (Section 3) |
| `DyadicEstimates.lean` | Dyadic decomposition, window-or-long-variable lemma, grouped Type I (mean-square and pointwise), and divisor-bounded Type II estimates (Sections 4.2, 4.3) |
| `MainMinorArcs.lean` | Common multilinear estimate (`prop:common-multilinear`), Vinogradov-type bounds `thm:main` and `thm:mu`, and minor-arc Corollary `cor:minor` (Sections 4.1, 4.4, 4.5) |
| `SiegelWalfiszLogBound.lean` | Euler product identity for $L(s, d_z \chi)$ and Borel–Carathéodory bound for $\log L(s, \chi)$ on the Siegel zero-free rectangle (Appendix A) |
| `SiegelWalfiszTwist.lean` | Perron contour shift and Siegel–Walfisz bound `prop:SW` for character twists $d_z \chi$ (Section 5.1, Appendix A) |
| `SelbergDelangeInput.lean` | Instantiation of `prop:LSD`, Property $\mathcal{P}$ (`lem:propertyP`), and major-arc coefficients $\theta_j(z, q), \lambda_j(z, q)$ (Sections 5.1, 5.3) |
| `MajorArcSmoothTools.lean` | Character sum bounds, radical tail estimates, and smoothing lemmas supporting $\beta = 0$ major-arc analysis (Section 5.3) |
| `MajorArcPrincipal.lean` | Principal character contribution at $\beta = 0$ via Selberg–Delange and Taylor expansion of $\log(x/a)$ (Section 5.3) |
| `MajorArcBetaZero.lean` | Assembly of the $\beta = 0$ major-arc expansion Proposition `prop:beta0` (Section 5.3) |
| `MajorArcs.lean` | Partial summation from $\beta = 0$ to $|\beta| \le (\log x)^B / x$ proving Theorem `thm:major` (Section 5.3) |
| `SupremumBound.lean` | Exact supremum evaluation and asymptotics for $d_{a/b}$ and two-sided order $\asymp x / (\log x)^{1 + a/b}$ for $d_{-a/b}$ proving Theorem `thm:sup` (Section 5.4) |
| `MomentMajorModel.lean` | Major/minor arc geometry on $[-P/X, 1 - P/X)$, minor-arc moment bound `prop:minor-arcs`, and model integral evaluation `lem:model-integral` (Section 5.5) |
| `MomentAsymptotic.lean` | Major-arc model replacement `lem:model-replacement`, leading constant $\gamma_0 > 0$, and $L^s$ moment asymptotic Theorem `thm:scalar` (Section 5.5) |

### Supporting Reusable Library (`PaperLib/NumberTheory/Analytic/SelbergDelange/`)

| Module | Contents |
|---|---|
| `HankelGamma.lean` | Hankel contour integral representation of $1 / \Gamma(z)$ and truncation bounds |
| `CesaroPerron.lean` | Smoothed Cesàro–Perron integral representation for Dirichlet series |
| `ZetaPower.lean` | Analytic continuation and bounds for $(s - 1)^w \zeta(s)^w$ in the zero-free region |
| `Coefficients.lean` | Selberg–Delange coefficients $\mu_j(F, w)$ and Cauchy bounds |
| `CesaroAsymptotic.lean` | Cesàro-mean asymptotic expansion via Hankel contour deformation |
| `Theorem.lean` | Selberg–Delange theorem (Tenenbaum, Ch. II.5, Theorem 5.2) via finite-difference Tauberian deduction |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2608_07198.*`) |
|---|---|---|
| Theorem `thm:main` | `main_HB_fractional.tex:363` | `thm_main`, `thm_main_pos`, `thm_main_neg`, `thm_main_rat` (`MainMinorArcs.lean`) |
| Corollary `cor:minor` | `main_HB_fractional.tex:397` | `cor_minor`, `cor_minor_rat` (`MainMinorArcs.lean`) |
| Theorem `thm:mu` | `main_HB_fractional.tex:420` | `thm_mu` (`MainMinorArcs.lean`) |
| Theorem `thm:local` | `main_HB_fractional.tex:502` | `thm_local`, `localFactor` (`ArithAppTools.lean`) |
| Theorem `thm:major` | `main_HB_fractional.tex:526` | `thm_major`, `thm_major_strong` (`MajorArcs.lean`), `majorArcCoeff_zero`, `exists_norm_majorArcCoeff_le` (`SelbergDelangeInput.lean`) |
| Theorem `thm:sup` | `main_HB_fractional.tex:588` | `thm_sup`, `iSup_norm_expSum_pos`, `thm_sup_pos_asymptotic`, `thm_sup_half_asymptotic`, `thm_sup_neg_lower`, `thm_sup_neg_upper` (`SupremumBound.lean`) |
| Theorem `thm:scalar` | `main_HB_fractional.tex:633` | `thm_scalar`, `scalarMomentConst`, `scalarMomentConst_pos` (`MomentAsymptotic.lean`) |
| Lemma `lem:tau-basic` | `main_HB_fractional.tex:757` | `tauFunc_isMultiplicative`, `tauFunc_prime_pow`, `tauFunc_le_tau_pow` (`DivisorTools.lean`) |
| Lemma `lem:submult` | `main_HB_fractional.tex:793` | `tauFunc_mul_le` (`DivisorTools.lean`) |
| Lemma `lem:taujk` | `main_HB_fractional.tex:833` | `tauFunc_mul_tauFunc_le` (`DivisorTools.lean`) |
| Lemma `lem:tau-max` | `main_HB_fractional.tex:857` | `exists_tau_le_exp_log_div_log_log`, `exists_tauFunc_le_exp_log_div_log_log` (`DivisorTools.lean`) |
| Lemma `lem:tau-mean` | `main_HB_fractional.tex:908` | `exists_sum_tauFunc_le` (`DivisorTools.lean`) |
| Lemma `lem:tau-meansq` | `main_HB_fractional.tex:934` | `exists_sum_tauFunc_sq_le` (`DivisorTools.lean`) |
| Lemma `lem:binom` | `main_HB_fractional.tex:958` | `differentiableOn_binomSeriesFun`, `hasSum_binomSeriesFun`, `binomSeriesFun_mul`, `binomCoeff_pos_and_le_one`, `abs_binomCoeff_neg_le`, `sum_binomCoeff_mul_binomCoeff` (`FractionalDivisor.lean`) |
| Lemma `lem:dz` | `main_HB_fractional.tex:1027` | `generalizedDivisor_mul_generalizedDivisor`, `norm_generalizedDivisor_le_one`, `realGeneralizedDivisor_pos`, `abs_realGeneralizedDivisor_neg_prime_pow_le`, `generalizedDivisor_zero`, `generalizedDivisor_one`, `generalizedDivisor_natCast`, `generalizedDivisor_neg_one` (`FractionalDivisor.lean`) |
| Lemma `lem:domain` | `main_HB_fractional.tex:1074` | `arithmeticFunction_isDomain` (`DivisorTools.lean`) |
| Lemma `lem:root` | `main_HB_fractional.tex:1099` | `eq_of_pow_eq_of_apply_one_eq_one` (`DivisorTools.lean`) |
| Lemma `lem:geom` | `main_HB_fractional.tex:1137` | `norm_sum_Ico_stdExp_le`, `norm_sum_Icc_stdExp_le`, `norm_sum_Ioc_stdExp_le` (`ExpSumTools.lean`) |
| Lemma `lem:typeI` | `main_HB_fractional.tex:1167` | `exists_sum_typeI_le`, `sum_typeI_le_explicit` (`ExpSumTools.lean`) |
| Lemma `lem:typeII` | `main_HB_fractional.tex:1236` | `exists_norm_sum_conv_stdExp_le`, `norm_sum_conv_stdExp_le_explicit` (`ExpSumTools.lean`) |
| Lemma `lem:minsq` | `main_HB_fractional.tex:1259` | `exists_sum_minsq_le` (`ExpSumTools.lean`) |
| Lemma `lem:ramanujan` | `main_HB_fractional.tex:1291` | `lem_ramanujan_kluyver`, `lem_ramanujan_one`, `lem_ramanujan_prime_pow`, `lem_ramanujan_abs_le` (`ArithAppTools.lean`) |
| Lemma `lem:cq-mult` | `main_HB_fractional.tex:1344` | `lem_cq_mult` (`ArithAppTools.lean`) |
| Lemma `lem:fourier` | `main_HB_fractional.tex:1364` | `lem_fourier` (`ArithAppTools.lean`) |
| Lemma `lem:rad-sums` | `main_HB_fractional.tex:1395` | `hasSum_rad_rpow_neg`, `summable_rad_rpow_neg`, `tsum_rad_tail_le` (`ArithAppTools.lean`) |
| Lemma `lem:gz-primepower` | `main_HB_fractional.tex:1437` | `lem_gz_primepower` (`ArithAppTools.lean`) |
| Lemma `lem:dirichlet` | `main_HB_fractional.tex:1487` | `exists_coprime_rat_approx` (`ExpSumTools.lean`) |
| Lemma `lem:taylor` | `main_HB_fractional.tex:1508` | `abs_realChoose_le`, `exists_rpow_one_sub_taylor_bound` (`AnalyticKernelTools.lean`) |
| Lemma `lem:log-integral` | `main_HB_fractional.tex:1549` | `integral_log_rpow_le` (`AnalyticKernelTools.lean`) |
| Lemma `lem:Wj-bounds` | `main_HB_fractional.tex:1592` | `exists_norm_logOscIntegral_le`, `exists_norm_logOscIntegral_le_all` (`AnalyticKernelTools.lean`) |
| Lemma `lem:kernel-approx` | `main_HB_fractional.tex:1622` | `exists_scaledKernel_approx`, `exists_scaledKernel_approx_uniform` (`AnalyticKernelTools.lean`) |
| Lemma `lem:kernel-moments` | `main_HB_fractional.tex:1717` | `integral_norm_modelKernel_rpow`, `kernelMomentConst_pos`, `exists_integral_norm_modelKernel_tail_le` (`AnalyticKernelTools.lean`) |
| Lemma `lem:perturbation` | `main_HB_fractional.tex:1740` | `abs_norm_rpow_sub_norm_rpow_le`, `exists_abs_norm_rpow_sub_norm_rpow_le_alt` (`AnalyticKernelTools.lean`) |
| Lemma `lem:singular-series` | `main_HB_fractional.tex:1778` | `singularSeries_summable`, `one_le_singularSeries`, `exists_singularSeries_trunc_approx`, `exists_sum_totient_mul_rpow_le` (`AnalyticKernelTools.lean`) |
| Proposition `prop:negative-identity` | `main_HB_fractional.tex:2028` | `prop_negative_identity`, `heathBrown_negative_identity_depth`, `heathBrown_positive_identity`, `heathBrown_moebius_identity` (`HeathBrownIdentity.lean`) |
| Proposition `prop:common-multilinear` | `main_HB_fractional.tex:2258` | `prop_common_multilinear` (`MainMinorArcs.lean`) |
| Lemma `lem:dyadic-loss` | `main_HB_fractional.tex:2333` | `card_dyadic_choices_le` (`DyadicEstimates.lean`) |
| Lemma `lem:window` | `main_HB_fractional.tex:2374` | `lem_window` (`DyadicEstimates.lean`) |
| Lemma `lem:type-I-ms` | `main_HB_fractional.tex:2456` | `lem_typeI_ms` (`DyadicEstimates.lean`) |
| Lemma `lem:type-I-pw` | `main_HB_fractional.tex:2530` | `lem_typeI_pw` (`DyadicEstimates.lean`) |
| Corollary `cor:type-II-divisor` | `main_HB_fractional.tex:2608` | `cor_typeII_divisor`, `cor_typeII_divisor_window` (`DyadicEstimates.lean`) |
| Proposition `prop:LSD` | `main_HB_fractional.tex:3053` | `prop_LSD`, `prop_LSD_false_without_one_le_M` (`SelbergDelangeInput.lean`) |
| Proposition `prop:SW` | `main_HB_fractional.tex:3139` | `prop_SW`, `prop_SW_of_abs_le_one`, `prop_SW_charTwistedSum` (`SiegelWalfiszTwist.lean`) |
| Definition `def:local-series` | `main_HB_fractional.tex:3176` | `localPrimeSeries`, `localModulusSeries` (`ArithAppTools.lean`) |
| Lemma `lem:Sigma` | `main_HB_fractional.tex:3187` | `lem_Sigma_i`, `lem_Sigma_ii`, `lem_Sigma_iii`, `lem_Sigma_iv` (`ArithAppTools.lean`) |
| Lemma `lem:reduction` | `main_HB_fractional.tex:3268` | `lem_reduction` (`ArithAppTools.lean`) |
| Lemma `lem:propertyP` | `main_HB_fractional.tex:3433` | `lem_propertyP`, `PropertyP` (`SelbergDelangeInput.lean`) |
| Proposition `prop:beta0` | `main_HB_fractional.tex:3477` | `prop_beta0_asymptotic` (`MajorArcBetaZero.lean`), `majorArcTheta_zero`, `exists_norm_majorArcTheta_le` (`SelbergDelangeInput.lean`) |
| Proposition `prop:minor-arcs` | `main_HB_fractional.tex:4050` | `prop_minor_arcs` (`MomentMajorModel.lean`) |
| Lemma `lem:model-replacement` | `main_HB_fractional.tex:4158` | `lem_model_replacement` (`MomentAsymptotic.lean`) |
| Lemma `lem:model-integral` | `main_HB_fractional.tex:4218` | `lem_model_integral` (`MomentMajorModel.lean`) |
