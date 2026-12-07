# Formalization of *A Class of Gaussian Fields on $\mathbb{Z}_q^d$* (`arXiv:2602.19469v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*
(`arXiv:2602.19469v2`, `GaussianCircle21SPARevision.tex`).

## Source & Attribution

- **Title**: *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*
- **Author(s)**: Robert Griffiths, Shuhei Mano
- **Copyright**: Copyright © 2026 Robert Griffiths, Shuhei Mano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19469 (`arXiv:2602.19469v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every compiled mathematical definition, proposition, lemma, theorem, corollary, remark, and
example across Sections 1–4 of `GaussianCircle21SPARevision.tex`
(`arXiv:2602.19469v2`) has been formalized faithfully inside `namespace Papers.arxiv_2602_19469`.
Several typographical and algebraic discrepancies in `GaussianCircle21SPARevision.tex` were
resolved by proving explicit genuine-carrier counterexamples to the literal source expressions
alongside sharp repaired formulations in `Papers/arxiv_2602_19469/ErrataCounterexamples.lean`,
`Papers/arxiv_2602_19469/ErrataTorusCounterexamples.lean`, and the corresponding domain modules:

1. **Circulant spectral domain (Proposition 1, Eq. (2), `GaussianCircle21SPARevision.tex:239`)**:
   Eq. (2) writes the Fourier sum over $r \in \mathcal{V}_q$ instead of $r \in \mathcal{V}_{q,d}$.
   `Papers.arxiv_2602_19469.erratum1_pcirc_diag_ne_one` and
   `Papers.arxiv_2602_19469.erratum1_pcirc_not_representable` show that no function on
   $\mathbb{Z}_2$ represents the identity kernel on $\mathbb{Z}_2^2$; `circulantKernel` and
   `circulantKernel_isStochastic_iff` sum over `Fin d → ZMod q`.
2. **Coordinate-subset truncation factors (Example 1, `GaussianCircle21SPARevision.tex:259, 265`)**:
   The $c = 1, 2$ Example equations include $1/d$ and ordered-pair $2/(d(d-1))$ factors inside
   each coordinate/pair term; on genuine stochastic circulant kernels at $q = 2, d = 2$,
   `erratum2_truncOne_counterexample` (using the $c = 1$ coordinate-choice walk with $p_1 = \delta_0$)
   and `erratum2_truncTwo_counterexample` exhibit diagonal values $3/8 \ne 1/2$ and $2 \ne 1$.
   `circulantKernel_trunc_one` and `circulantKernel_trunc_two` prove the exact coordinate and
   unordered-pair decompositions.
3. **Torus Fourier frequency lattice (Proposition 2, Proposition 6, Subsection 4.3 / Proposition 12; `GaussianCircle21SPARevision.tex:280, 524, 537, 1372, 1379`)**:
   The text writes $\mathbb{N}^d$ where the wrapped torus character basis requires $\mathbb{Z}^d$,
   and line 1380/1396 drops the inner-product dot / $2\pi$ factor (while requiring $\rho_{-r} =
   \rho_r$ if inner products are transposed). `erratum3_torusCharFun_neg_one` and
   `erratum3_mFourier_neg_one_orthogonal_nat` exhibit the missing orthogonal mode $r = -1$;
   `TorusAndContinuousWalk`, `KilledGreenFunction`, and `TorusGaussianField` work over `Fin d → ℤ`
   with explicit conjugacy/evenness hypotheses.
4. **Continuous-time Lévy rate matrix & count-space process (Subsection 2.1, `GaussianCircle21SPARevision.tex:389, 413, 422`)**:
   Line 389 includes $\exp(\tau \int \cdots)$ inside the infinitesimal generator $Q_{xy}$.
   `erratum4_ctstime_offDiag_mismatch` disproves this at $q = 2, d = 1$; `levyRateMatrix` and
   `exp_levyRateMatrix_eq_circulant` prove the true Markov generator and matrix exponential, and
   `torus_levyKhintchine_eigenvalue_limit` formalizes the Poisson-embedded $[0,1]^d$ torus
   Lévy–Khintchine limit (`lines 397–407`). For the continuous-time count process (`lines 413,
   422`), interpreting $(h_l Q_l(\zeta) - 1)/(d - \zeta_0)$ as $1$ at $\zeta_0 = d$ adds the atom
   mass $c = \gamma(\delta_0 d)$ (`erratum_countLevy_atom_c`), whereas centering by subtracting $c$
   yields `countLevyRateRealMatrix` (`countLevyRateRealMatrix_isMarkovGenerator`) and
   `countLevyEigenvalRepaired` (`exp_countLevyRateRealMatrix_eq`). Also at `lines 350–354`
   (Corollary 1, unnumbered $t = 1$ display), the literal `1 + ∑_{|l| ≤ d}` double-counts the
   $l = 0$ mode (`erratum_spectral0011_double_count`).
5. **Continuous-time resolvent relation (Remark 3, `GaussianCircle21SPARevision.tex:516`)**:
   Line 516 writes $(-Q)_{xy} = u^\varkappa(x,y)$ instead of $(\varkappa I - Q) u^\varkappa = I$.
   `erratum6_poissonRem_negQ_ne_resolvent` disproves $(-Q)_{01} = u^1(0,1)$ at $q = 2, d = 1$;
   `erratum6_resolvent_left_inv_q2` and `levyResolventKernel_mul_eq_one` prove the exact resolvent
   identity for all $q, d, \varkappa > 0$.
6. **Fiber constancy of the killed Green function (Proposition 5, Eq. (8), `GaussianCircle21SPARevision.tex:457-465`)**:
   Line 458 sets $(1 - \alpha) G(x, y; \alpha)$ equal to the count-space Krawtchouk expansion.
   `erratum10_nonexchangeable_counterexample` and `erratum10_exchangeable_counterexample` show that
   even under exchangeability, $G(x, y; \alpha)$ varies within a fixed `(counts x, counts y)` fiber;
   `killedGreenCountSpace_eq` and `killedGreenMatrix_fiberAvg_eq` prove that the Krawtchouk
   expansion equals the count-space transition Green function and the uniform fiber average.
7. **Uniform simplex normalization (Example 6, `DeFinettiWalk`, `GaussianCircle21SPARevision.tex:838-843`)**:
   Line 838 writes density $1/(q-1)!$ on $\mathcal{P}_{\mathcal{V}_q}$; in Lebesgue coordinates
   $\mu_{\mathrm{leb}}(\Delta_q) = 1/((q-1)!)$, so the normalized uniform probability density on
   $\Delta_q$ is $(q-1)!$ (`uniformSimplex_pgfl`).
8. **Asymmetric polar cross-covariance & grouped count field (Proposition 10, Remark 6 and Eq. (31) (`gQ:00`), `GaussianCircle21SPARevision.tex:1121-1137, 1160-1200`)**:
   Lines 1135 and 1162–1177 write $\mathrm{Cov}(h^+_x, h^-_y) = (1 - \alpha) G(x, y; \alpha)$;
   because $1 + \frac{\alpha}{1-\alpha}(1 - \rho_r) = R_r \theta_1^{\varphi_r}$ has inverse phase
   $-\varphi_r$ while $g_x^+$ carries $+\varphi_r/2$ and $g_y^-$ carries $-\varphi_r/2$, the exact
   identities are $\mathrm{Cov}(h^-_x, h^+_y) = \Re((1-\alpha) G(x, y; \alpha))$
   (`cov_realFieldMinus_realFieldPlus`) and $\mathrm{Cov}(h^+_x, h^-_y) =
   \Re((1-\alpha) G(y, x; \alpha))$ (`cov_realFieldPlus_realFieldMinus`).
   `erratum_complextoreal01_cross_cov_mismatch` exhibits the resulting $1/7 \ne 2/7$ mismatch at
   $(x_0, x_1) = (0, 1)$ for the asymmetric clockwise $+1$ walk on $\mathbb{Z}_3$ ($q = 3, d = 1,
   \alpha = 1/2$). In addition, lines 1185–1191 (Eq. (31) (`gQ:00`) in Remark 6) equate $g_x$
   directly to the grouped count-space expansion; `spectralGaussianField_eq_groupedCountField`
   proves the exact count-fiber average over $\{x \in \mathbb{Z}_q^d \mid \mathrm{counts}(x) = m\}$.
9. **Point-process product representation (Remark 7, `GaussianCircle21SPARevision.tex:1331-1337`)**:
   Lines 1331–1337 omit $q^{-d}$ and write $(\sum_{k=0}^{q-1} Y[k] \theta_1^{x[k]-y[k]})^d$ instead of
   $\prod_{i=1}^d \sum_{k=0}^{q-1} Y[k] \theta_1^{(x_i-y_i)k}$.
   `erratum11_gn00_counterexample` disproves both expressions on a valid de Finetti realization
   ($\mu = \delta_{(3/4, 1/4)}$ via `killedGreenSpectral_deFinetti_realization`: $61/21 \ne 61/84$ at
   $x = y = 0$, and $5/21$ and $5/84 \ne 3/28$ at $x = (1, 0), y = 0$);
   `killedGreenSpectral_eq_expectation_prod` and `killedGreenSpectral_deFinetti_realization` prove
   the exact formula.
10. **Multinomial local CLT scaling & pointwise series convergence (Corollary 4, Proposition 13, Eq. (45), and Eq. (46), `GaussianCircle21SPARevision.tex:1533-1591`)**:
    Lines 1533, 1547, and 1571 write $d^{-(q-1)/2}$ (or $d^{-(q-1)}$) instead of $d^{+(q-1)/2}$, and
    Eq. (45) (line 1539) / Eq. (46) (line 1591) do not converge pointwise at $\mathfrak{m} =
    \mathfrak{n} = 0$ for $q = 2$.
    `erratum12_neg_pow_zero`, `erratum12_limitG_series_not_summable`, `erratum16_gfclt_neg_pow_zero`,
    and `erratum16_cov55_series_not_summable` prove these counterexamples; `LimitPolynomials` proves
    the local CLT (`tendsto_uniformMultinomialProb_localCLT`), and `CentralLimitField` proves
    modewise convergence, finite-truncation covariance limits (`tendsto_cov_countScaledDeFinettiField_trunc`),
    and the rigorous $L^2(P)$ construction (`limitDeFinettiFieldLp`, `cov_limitDeFinettiFieldLp`).
11. **Fourier transform density factor (Proposition 14, `GaussianCircle21SPARevision.tex:1616-1618`)**:
    Line 1617 integrates $e^{i\omega \cdot \mathfrak{m}_+} g_{\mathfrak{m}_+}^\infty$ against an
    extra factor $\varphi(\mathfrak{m}_+; d)$ even though $g_{\mathfrak{m}_+}^\infty$ already
    includes $\varphi(\mathfrak{m}_+; d)$.
    `erratum8_limitDensityQTwo_fourier` and `erratum8_gftransform_doubled_density` show the extra
    density gives $1/\sqrt{\pi} \ne 1$ at $\omega = 0$; `transformedLimitFieldLp`,
    `integral_cexp_I_mul_limitField_mode`, and `cov_transformedLimitFieldLp` formalize the
    Fourier-transformed field and its complex covariance formula cleanly against Lebesgue measure on
    $\mathbb{R}^{q-1}$.
12. **Sparse Poisson-jump exponent & stability (Subsection 4.6, `GaussianCircle21SPARevision.tex:1772-1810`)**:
    Lines 1789–1795 evaluate $\frac{1}{q}\sum_{k=1}^{q-1} (-|z| + \sum_{j=1}^{q-1} z[j] \theta_k^j)$
    to $-\frac{2q-1}{q}|z|$ instead of $-|z|$, and line 1772 applies macroscopic scaling where sparse
    jump rates require total intensity $z$ (coordinates $z_k / d$). Moreover, stability as
    $\alpha \to 1^-$ (line 1810) holds iff $0 < |Z|$ a.e. and $\max(-\log |Z|, 0)$ is integrable
    (`condition_1234_convergence_iff`), while assuming $\mathbb{E}[|Z|] < \infty$ (which bounds
    $\max(\log |Z|, 0)$) makes convergence equivalent to $0 < |Z|$ a.e. and
    $-\log |Z| \in L^1$ (`condition_1234_convergence_iff_of_integrable`).
    `erratum9_finallimit_counterexample` and `erratum13_finallimit_macroscopic_zero` prove the
    counterexamples; `finallimit_exponent_identity`,
    `tendsto_two_div_q_pow_log_partitionFunction_sparse`, and
    `condition_1234_convergence_iff` prove the exact exponent, deterministic and quenched partition
    limits, and sharp stability criteria.
13. **Potts model Remark and Examples (Subsection 4.7, `GaussianCircle21SPARevision.tex:1849-1856, 1931-1934, 1942-1945`)**:
    In the $q = 3, d = 2$ Remark, line 1849 writes `+ J_{02}`, line 1854 repeats $(\theta_1^{y_2})^2$,
    and line 1856 writes $y_i \in \{0, 1\}$, $\theta_1 = -1$; Example (b) (lines 1931–1934) drops
    the leading minus sign; Example (c) (lines 1942–1945) omits $q^{-d/2}$ and $\sqrt{h_l}$, writes
    $\mathfrak{g}_x$ instead of $\mathfrak{g}_l$, and conflates $d$ with $q - 1$.
    `erratum15_potts_remark_counterexample` verifies the Remark discrepancies; `PottsModel` proves
    the repaired expansions (`gaussianPottsHamiltonian_q3_d2_expanded`,
    `deFinettiCountField_eq_negBinom_spins`).
14. **Torus Green density and pointwise $L^2(\mathbb{T}^d \times \Omega)$ field (Proposition 6, Subsection 4.3 / Proposition 12, `GaussianCircle21SPARevision.tex:534-553, 1362-1401`)**:
    Because `torusKilledGreenMeasure μ α a` carries a $t = 0$ Dirac atom $(1-\alpha)\delta_a$ for
    $\alpha \in [0, 1)$, its spectral eigenvalues satisfy $w_r^{-1} \ge \frac{1-\alpha}{1+\alpha} > 0$,
    so `torusKilledGreenMeasure` has no Lebesgue/Haar density for $d \ge 1$, the Proposition 6
    pointwise Fourier series diverges everywhere on $\mathbb{T}^d$, the Proposition 12 series
    diverges in mean square, and no $L^2(\mathbb{T}^d \times \Omega)$ pointwise field has covariance
    $w_r^{-1}$.
    `ErrataTorusCounterexamples` proves these unconditional refutations
    (`erratum17_torusKilledGreen_not_absCont`, `erratum17_torusSpectralWeight_inv_not_summable`,
    `erratum17_torusGreen_spectral_not_summable`,
    `erratum18_sqrt_torusSpectralWeight_inv_not_summable`, `erratum18_torusGaussianField_not_memLp`);
    `KilledGreenFunction` proves the sharp unconditional test-function spectral expansion
    (`integral_torusKilledGreenMeasure_hasSum`) and the post-step $t \ge 1$ density expansion
    (`torusKilledGreenPostStep_hasSum_L2`, `torusKilledGreenPostStep_hasSum_apply`, witnessed
    non-vacuously by `torusKilledGreenPostStep_volume`); and `TorusGaussianField` formalizes
    Proposition 12 (Subsection 4.3) unconditionally as a continuous generalized/distributional
    Gaussian field `torusTestFieldLp` on `Lp ℂ 2 volume` with exact `torusKilledGreenMeasure`
    covariance (`inner_torusTestFieldLp_eq_killedGreen`) and canonical `Measure.infinitePi`
    realization (`torusTestFieldLp_infinitePi_realization`).

## Module Structure & Source Correspondence

| Module | Source Coverage (`GaussianCircle21SPARevision.tex`) | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2602_19469.lean`](Papers/arxiv_2602_19469/) | Umbrella re-export | Imports all 21 leaf modules inside `Papers.arxiv_2602_19469` |
| [`CirculantWalk.lean`](Papers/arxiv_2602_19469/CirculantWalk.lean) | §2 (Prop 1, Eq. (2), Remark 1 & Example 1) | `circulantKernel`, `charFuncZMod`, `circulantKernel_isStochastic_iff`, `circulantKernel_eigenvector`, `circulantKernel_trunc_one`, `circulantKernel_trunc_two` |
| [`TorusAndContinuousWalk.lean`](Papers/arxiv_2602_19469/TorusAndContinuousWalk.lean) | §2 (Prop 2), §2.1 (continuous-time Lévy–Khintchine limit) | `torusCharFun`, `torusWalkKernel`, `torusConvPow`, `torusKernel_eq_torusWalkKernel_of_eigenfunction`, `poissonTransition_eq_exp_generator`, `levyRateMatrix_isMarkovGenerator`, `exp_levyRateMatrix_eq_circulant`, `torus_levyKhintchine_eigenvalue_limit` |
| [`MultivariateKrawtchouk.lean`](Papers/arxiv_2602_19469/MultivariateKrawtchouk.lean) | §2 (Prop 3, Eq. (4)) & §4.6 (Krawtchouk duality) | `counts`, `uniformMultinomialProb`, `krawtchoukGenFun`, `mvKrawtchouk`, `mvKrawtchoukScale`, `mvKrawtchouk_orthog`, `mvKrawtchouk_duality` |
| [`CountSpaceWalk.lean`](Papers/arxiv_2602_19469/CountSpaceWalk.lean) | §2 (Prop 3, Eq. (3), Cor 1, Eq. (5)), §4.6 | `groupedEigenval`, `mvKrawtchouk_dual_orthog`, `countTransitionProb_eq`, `krawtchoukExpansion_nonneg_iff`, `erratum_spectral0011_double_count` |
| [`CountSpaceLevyWalk.lean`](Papers/arxiv_2602_19469/CountSpaceLevyWalk.lean) | §2.1 (continuous-time count process) | `countLevyKernel`, `countLevyExponent`, `countLevyEigenvalRepaired`, `countLevyRateRealMatrix_isMarkovGenerator`, `exp_countLevyRateRealMatrix_eq`, `countLevyEigenvalRepaired_poisson_limit`, `erratum_countLevy_atom_c` |
| [`DeFinettiWalk.lean`](Papers/arxiv_2602_19469/DeFinettiWalk.lean) | §3.1 (Eqs. (10)–(17), Lemma 1, Cor 2, Lemma 2, Example 6) & §3 (Remark 2, Eq. (9)) | `deFinettiProb`, `simplexCharFun`, `invSimplexCharFun`, `deFinettiKappa`, `pointProcess_superposition_pgfl`, `starlimit_pgfl_tendsto`, `mainlemma_moments_partition`, `jointLaplaceTransform_meanPointProd`, `halflemma_prod_eq`, `uniformSimplex_pgfl` |
| [`KilledGreenFunction.lean`](Papers/arxiv_2602_19469/KilledGreenFunction.lean) | §3 (Eq. (6), Prop 4, Prop 5, Eqs. (7)–(8), Remark 3, Prop 6, Example 2) | `killedGreenMatrix`, `killedGreenCountSpace_eq`, `killedGreenMatrix_fiberAvg_eq`, `levyResolventKernel_mul_eq_one`, `integral_mFourier_torusKilledGreenMeasure`, `integral_torusKilledGreenMeasure_hasSum`, `torusKilledGreenPostStep`, `torusKilledGreenPostStep_hasSum_L2`, `torusKilledGreenPostStep_volume` |
| [`DeFinettiTorusWalk.lean`](Papers/arxiv_2602_19469/DeFinettiTorusWalk.lean) | §3.2 (Eqs. (18)–(20), Lemma 3 & Prop 7) | `torusCharFun1D`, `deFinettiTorusMeasure`, `torusPartitionPointProd`, `torus_pointProcess_superposition_pgfl`, `torus_multitype_pgfl_eq_resolvent`, `torusInfLemma_moments_nat`, `integral_mFourier_torusKilledGreenMeasure_deFinetti`, `deFinettiY_geomSeries_factorization` |
| [`LimitPolynomials.lean`](Papers/arxiv_2602_19469/LimitPolynomials.lean) | §4.4 (Eq. (40), Lemma 4, Eq. (41), Cor 4 CLT) | `multinomialPlusCov`, `tendsto_map_scaleCenterMultinomial`, `limitDensity`, `tendsto_uniformMultinomialProb_localCLT`, `hermiteChebyshev`, `hasSum_hermiteChebyshev`, `mvHermiteLimit`, `mvHermiteLimitGenFun` |
| [`CentralLimitTransforms.lean`](Papers/arxiv_2602_19469/CentralLimitTransforms.lean) | §4.4 (Lemma 4, Eq. (41), generating series & Krawtchouk scaling limit) | `hasSum_mvHermiteLimitGenFun`, `tendsto_mvKrawtchouk_scaleLimit` |
| [`CentralLimitBiorthogonality.lean`](Papers/arxiv_2602_19469/CentralLimitBiorthogonality.lean) | §4.4 (Lemma 4, Cor 3, Eqs. (42)–(44)) & §4.5 | `integral_cexp_I_linear_multivariateGaussian`, `integral_mvHermiteLimit_mul_star`, `integral_cexp_I_mul_mvHermiteLimit`, `integral_cexp_neg_I_mul_star_mvHermiteLimit` |
| [`GaussianFreeFields.lean`](Papers/arxiv_2602_19469/GaussianFreeFields.lean) | §4 (Prop 8, Eq. (23)), §4.1 (Prop 11, Eqs. (35)–(38), Remark 7), §4.2 (Eq. (39)) | `simpleGaussianField_isGaussianProcess`, `cov_simpleGaussianField_eq_killedGreenSpectral`, `spectralGaussianField_equivalence`, `cov_hammingShellField`, `deFinettiCountField_eq_negBinom`, `killedGreenSpectral_eq_expectation_prod`, `hammingShellField_two_eq_powersetCard` |
| [`RealGaussianFields.lean`](Papers/arxiv_2602_19469/RealGaussianFields.lean) | §4 (Prop 9, Eqs. (24)–(25), Prop 10, Remark 6, Eqs. (31)–(32)), §4.1 (Eq. (37)), §4.6 (Hartley transform) | `hartleyTransformMatrix`, `indepFun_re_im_spectralGaussianField`, `realHartleyGaussianField`, `cov_realHartleyGaussianField`, `killedGreenSpectral_re_eq_hartley`, `realFieldPlus`, `realFieldMinus`, `cov_realFieldMinus_realFieldPlus`, `cov_realFieldPlus_realFieldMinus`, `groupedStdGaussian`, `spectralGaussianField_eq_groupedCountField`, `deFinettiRealCountField` |
| [`TorusGaussianField.lean`](Papers/arxiv_2602_19469/TorusGaussianField.lean) | §4.3 (Prop 12) | `torusSpectralWeight`, `torusTestFieldLp`, `hasSum_torusTestFieldLp`, `continuous_torusTestFieldLp`, `inner_torusTestFieldLp_eq_killedGreen`, `torusTestFieldLp_mode`, `torusTestFieldLp_infinitePi_realization`, `torusTestMode_re_iIndepFun_of_isGaussianProcess` |
| [`CentralLimitField.lean`](Papers/arxiv_2602_19469/CentralLimitField.lean) | §4.4 (Prop 13, Eq. (46), Cor 4 modewise & $L^2$ limit) | `countScaledDeFinettiField`, `tendsto_pos_pow_countScaledDeFinettiField_mode`, `tendsto_cov_countScaledDeFinettiField_trunc`, `spatialModes_orthonormal_multinomialLimit`, `limitDeFinettiFieldLp`, `cov_limitDeFinettiFieldLp` |
| [`CentralLimitTransformField.lean`](Papers/arxiv_2602_19469/CentralLimitTransformField.lean) | §4.5 (Prop 14, transformed covariance & MGF) | `charFun_multinomialPlus_eq`, `transformedLimitFieldLp`, `hasSum_transformedLimitFieldLp`, `integral_cexp_I_mul_limitField_mode`, `doubleFourier_cov55_eq`, `cov_transformedLimitFieldLp` |
| [`GaussianHamiltonian.lean`](Papers/arxiv_2602_19469/GaussianHamiltonian.lean) | §4.6 (Hamiltonian, Jacobian $J$, partition $Z$) | `quadraticForm_identity`, `greenInvMatrix_mul_killedGreenMatrix`, `greenInvMatrix_hartley_decomp`, `scaledHartleyField`, `hamiltonian_eq_hartley`, `hamiltonian_eq_hermitian`, `norm_det_spectralTransform`, `partitionFunction_eq`, `neg_half_avg_log_eq_multinomial`, `two_div_q_pow_log_partitionFunction_eq` |
| [`PartitionLimit.lean`](Papers/arxiv_2602_19469/PartitionLimit.lean) | §4.6 (sparse partition limit & stability) | `sparseStepDist`, `multinomial_uniform_wlln`, `tendsto_expectation_two_div_q_pow_log_partitionFunction_sparse`, `tendsto_two_div_q_pow_log_partitionFunction_sparse`, `condition_1234_convergence_iff`, `condition_1234_divergence` |
| [`PottsModel.lean`](Papers/arxiv_2602_19469/PottsModel.lean) | §4.7 (Potts model, Remark, Moments, $q=2$ limits, Free Energy, Examples (a)–(c)) | `pottsHamiltonian_min_const`, `gaussianPottsHamiltonian_q3_d2_expanded`, `hasLaw_realPottsHamTwo`, `tendsto_probMeasure_realPottsHamTwo_one_left`, `expectation_pottsPartitionComplex`, `pottsFreeEnergy_isBigO`, `deFinettiCountField_eq_negBinom_spins` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2602_19469/ErrataCounterexamples.lean) | Counterexamples & sharp repairs for discrete, polar (Prop 10), CLT, and Potts claims in `GaussianCircle21SPARevision.tex` | `erratum1_*`–`erratum4_*`, `erratum6_*`, `erratum8_*`–`erratum13_*`, `erratum15_*`, `erratum16_*`, `erratum_complextoreal01_cross_cov_mismatch`, `finallimit_exponent_identity`, `mvHermiteLimit_two_even_zero` |
| [`ErrataTorusCounterexamples.lean`](Papers/arxiv_2602_19469/ErrataTorusCounterexamples.lean) | Counterexamples for impossible torus Green-density & $L^2$ field claims (Prop 6, Prop 12) | `erratum17_torusKilledGreen_not_absCont`, `erratum17_torusSpectralWeight_inv_not_summable`, `erratum17_torusGreen_spectral_not_summable`, `erratum18_sqrt_torusSpectralWeight_inv_not_summable`, `erratum18_torusGaussianField_not_memLp` |
