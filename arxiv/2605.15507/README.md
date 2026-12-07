# PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture Sources

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, corollaries, and proofs of
Bumsu Park, Chanho Park, Youngmok Park, and Namyoon Lee, *"PrismQuant: Rate-Distortion-Optimal
Vector Quantization for Gaussian-Mixture Sources"* (`arXiv:2605.15507v1`).

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers inside `namespace Papers.arxiv_2605_15507` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All main mathematical results (Lemmas 1–2,
Theorems 1–3, and Corollary 1) hold unconditionally and are formalized without omitted downstream
theorems; secondary appendix derivations requiring refinement are documented with exact disproofs
and sharp repairs in [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *PrismQuant: Rate-Distortion-Optimal Vector Quantization for Gaussian-Mixture Sources*
- **Author(s)**: Bumsu Park, Chanho Park, Youngmok Park, Namyoon Lee
- **Copyright**: Copyright © 2026 Bumsu Park, Chanho Park, Youngmok Park, Namyoon Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15507 (`arXiv:2605.15507v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical statements and proofs in `arXiv:2605.15507v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), backed by operational discrete
and Euclidean rate–distortion coding theorems formalized from first principles in `PaperLib/`:

1. **Gaussian-Mixture Source, $L^1$ Universality, and Entropy Decomposition (Sections 1 & 3)**:
   - Finite multivariate Gaussian-mixture density and law on `EuclideanSpace ℝ ι`
     (`\label{eq:mixture}`, represented on `TauCeti.Probability.multivariateGaussianMixturePDFReal`
     and `TauCeti.Probability.multivariateGaussianMixtureMeasure`), plus the augmented joint law
     `augmentedSourceMeasure` on `κ × EuclideanSpace ℝ ι`.
   - **Lemma 1**: Universality of Gaussian mixtures in $L^1$ — any continuous
     integrable probability density (and more generally any Lebesgue probability density) on
     $\mathbb{R}^d$ can be approximated within arbitrary $\varepsilon > 0$ in $L^1$ norm by a
     finite Gaussian mixture with positive-definite component covariances
     (`exists_multivariateGaussianMixturePDFReal_l1_approx`,
     `exists_multivariateGaussianMixturePDFReal_l1_approx_of_continuous`).
   - **Lemma 2**: Entropy decomposition
     $h(X) = h(X \mid C) + I(X; C)$ and sandwich bounds
     $h(X \mid C) \le h(X) \le h(X \mid C) + H(C)$ with closed-form conditional differential
     entropy $h(X \mid C) = \frac{1}{2}\sum_{c=1}^K \pi_c \log_2[(2\pi e)^n \det R_c]$ independent
     of the component means $\{\mu_c\}_{c=1}^K$, bridged to `TauCeti` / `PaperLib`
     `multivariateDiffEntropy` and `mutualInfo`.
2. **The PrismQuant Codec, EM Dictionary Updates, and MAP Bhattacharyya Error Bound (Section 4 &
   Appendices D, E)**:
   - Measurable deterministic maximum-a-posteriori (MAP) component label classifier
     `mapClassifier`, equivalence with the Mahalanobis plus log-determinant criterion, and Bayes
     optimality for misclassification probability `augmentedSourceMeasure_mapClassifier_err_le`
     (`\label{sec:prismquant}`, Step (1)).
   - Lossless label rate $R_{\mathrm{lbl}} = H(C)/n$, blocklength-$n$ prefix-free coding within
     $1/n$ bits/symbol, and the 4-component dyadic prior
     $(\tfrac{1}{2}, \tfrac{1}{4}, \tfrac{1}{8}, \tfrac{1}{8})$ Huffman prefix-free code attaining
     $H(\pi) = 7/4 = 1.75$ bits/symbol and $H(\pi)/2 = 7/8 = 0.875$ bits/dim
     (`normalizedLabelRate_two_dyadicFourPrior`, `Fig6.pdf`).
   - Component-matched Karhunen–Loève transform (KLT) $s = U_c^\top(x - \mu_c)$ and synthesis
     reconstruction $\hat{x} = \mu_c + U_c \hat{s}$, Parseval norm conservation, covariance
     diagonalization $U_c^\top R_c U_c = \mathrm{diag}(\lambda_{c,1}, \dots, \lambda_{c,n})$,
     Gaussian pushforward $s \sim \mathcal{N}(0, \Lambda_c)$ and mutual independence of
     coordinates (`kltEncode_map_multivariateGaussian`, `iIndepFun_kltEncode_multivariateGaussian`),
     reverse-waterfilling allocation, and cross-component eigenmode
     pruning.
   - Offline EM responsibilities $r_{j,c}$, M-step updates
     $(\pi_c^{\mathrm{new}}, \mu_c^{\mathrm{new}}, R_c^{\mathrm{new}})$, and strict positive
     definiteness of Tikhonov-regularized covariance updates $R_c^{\mathrm{new}} + \lambda I$ for
     both real mixtures and proper-complex CSI mixtures $\mathcal{CN}(\mu_c, C_c)$.
   - Pairwise real and proper-complex Gaussian Bhattacharyya distance and overlap integral
     $\rho_{c,j}^{(n)} = \exp(-B_{c,j}^{(n)})$, exact factor-1 Bhattacharyya union bound
     `prob_mapClassifier_ne_le_bhattacharyya` over $c < j$, Cauchy–Schwarz prior root sum bound
     $\sum_{c < j} \sqrt{\pi_c \pi_j} \le (K - 1)/2$, and exponential decay
     $P_e^{\mathrm{MAP}} \le \frac{K - 1}{2} e^{-\beta n} \to 0$.
3. **Operational Rate–Distortion Characterization and Transform-Coding Dominance (Section 5 &
   Appendices A, B, C, F)**:
   - **Theorem 1 (`\label{thm:water}`, Appendix A `\label{app:proof_water}`)**: Single global
     reverse-waterfilling level $\mu \ge 0$ characterizing `condERDFunction` in `[0, ∞]`
     (`condERDFunction_eq_globalEWaterfillingRate`, `exists_globalWaterfilling_for_condERDFunction`,
     `theorem_water_single_global_level`), monotonicity in $\mu$, and piecewise derivatives
     (`hasDerivAt_componentWaterfillingRate`, `hasDerivAt_componentWaterfillingDistortion`).
   - **Theorem 2 (`\label{thm:converse}`, Appendix B
     `\label{app:proof_converse}`)**: Genuine operational genie-aided converse
     $R_{\mathrm{cond}}(D) \le R^\star(D)$ for arbitrary measurable blocklength-$m$ Euclidean codes
     (`condERDFunction_le_operationalEuclideanRD_mix`, `theorem_converse_operationalEuclideanRD`) and
     for two-stage label-aware codes (`prismQuantOperationalRD_ge_condERDFunction`), proved via
     KLT coordinate superadditivity and Markov-chain mixture disaggregation.
   - **Theorem 3 (`\label{thm:ach}`, Appendix C `\label{app:proof_ach}`)**:
     Genuine operational two-stage label-aware achievability
     $R_{\mathrm{PQ}}(D) \le R_{\mathrm{cond}}(D) + H(C)/n$ via `AugmentedLossyBlockCode`,
     finite-cell $L^2$ quantization, and Shannon's discrete lossy coding theorem
     (`prismQuantOperationalRD_le_condERDFunction_add_labelRate`,
     `operationalEuclideanRD_mix_le_condERDFunction_add_labelRate`,
     `theorem_achievability_prismQuantOperationalRD`).
   - **Corollary 1**:
     Full operational converse–achievability sandwich `operational_rd_sandwich_bounds` and
     `operational_rd_sandwich_bounds_toReal`, asymptotic optimality
     `tendsto_operational_rd_gap_zero_of_subexponential` under sub-exponential growth
     $(\log_2 K_n)/n \to 0$ (including polynomial $K_n = (n+1)^k$, stretched-exponential
     $K_n = \lceil 2^{(n+1)^\alpha}\rceil$ for $\alpha < 1$, and strict weakness vs. fixed $K$),
     exactness for all $n$ and $D$ when $H(C) = 0$, and non-degenerate concrete witnesses
     `witness_nondegenerate_mixture_rd` and `witness_zero_entropy_mixture_rd`.
   - **Appendix F**: Constraint-set
     inclusion, equality-vs-inequality WUTC constraint equivalence (`wutcMinDistortion_eq_sInf_eq_rate`),
     distortion dominance $D_{\mathrm{PQ}}(R) \le D_{\mathrm{WUTC}}(R)$, exact necessary and
     sufficient equality characterization and uniform strict dominance
     (`prismQuantMinDistortion_eq_wutcMinDistortion_iff_componentWaterfillingRate_eq`), and
     single-covariance transform-coding mixture-mismatch KL divergence identity.

Empirical ray-tracing simulations on the DeepMIMO dataset and numerical benchmark plots in
Section 6 and Appendix G are experimental evaluations rather than mathematical theorems and are out
of scope.

## Formalization Notes

All main theorems, lemmas, and corollaries of `arXiv:2605.15507v1` are true and formalized
unconditionally; no downstream results were omitted. Three secondary derivations/assertions in the
appendices require precision refinements, each accompanied by an explicit `0`-`sorry` standard Lean
axioms counterexample and sharp repair:

1. **Appendix F.2(C) WUTC equality characterization (`\label{app:tc_wutc_pq}`, `main.tex:850–862`, `arXiv:2605.15507v1`)**:
   - The text states that $D_{\mathrm{PQ}}(R) = D_{\mathrm{WUTC}}(R)$ occurs *"only in the
     degenerate symmetric case $\Lambda_1 = \cdots = \Lambda_K$ (all classes have identical
     eigenvalue spectrum)"* and that *"for any non-degenerate mixture the inequality is strict"*,
     and describes the WUTC feasible set as a *"proper subset"* without excluding $K = 1$.
   - **Disproofs**: `Papers.arxiv_2605_15507.exists_distinct_spectra_prismQuantMinDistortion_eq_wutcMinDistortion_pos`
     exhibits a non-degenerate uniform 2-component mixture with genuinely distinct eigenvalue
     multisets $\Lambda_0 = (4, 1)$ and $\Lambda_1 = (2, 2)$ ($\det \Lambda_0 = \det \Lambda_1$)
     at positive rate $R = 1 > 0$ attaining $D_{\mathrm{PQ}}(1) = D_{\mathrm{WUTC}}(1) = 1/2$;
     `Papers.arxiv_2605_15507.twoComponent_prismQuantMinDistortion_eq_wutcMinDistortion_zero`
     establishes equality at $R = 0$ for $(16, 16) \ne (1, 1)$; and
     `Papers.arxiv_2605_15507.wutcFeasibleDistortions_eq_prismQuantFeasibleDistortions_of_unique`
     shows feasible-set equality for $K = 1$.
   - **Sharp repair**: For $R = R_{\mathrm{cond}}(\mu) > 0$ ($\mu > 0$) and $\pi_c > 0$,
     `Papers.arxiv_2605_15507.prismQuantMinDistortion_eq_wutcMinDistortion_iff_componentWaterfillingRate_eq`
     proves $D_{\mathrm{PQ}}(R) = D_{\mathrm{WUTC}}(R) \iff \forall c,\, R_c(\mu) = R$ (with strict
     dominance whenever any positive-weight component satisfies $R_c(\mu) \ne R$, witnessed by
     `Papers.arxiv_2605_15507.twoComponent_prismQuantMinDistortion_lt_wutcMinDistortion`). Also
     `Papers.arxiv_2605_15507.wutcMinDistortion_eq_sInf_eq_rate` confirms that WUTC's `= R`
     (`main.tex:840`) and `≤ R` programs share the exact same infimum for $R \ge 0$.
2. **Appendix A derivative ratio and active-component KKT (`\label{app:proof_water}`, `main.tex:584–593`, `arXiv:2605.15507v1`)**:
   - Eqs. (14)–(15) omit the factor of $2$ coming from $r_{c,i}^\star = \frac{1}{2}[\log_2(\lambda_{c,i}/\mu)]_+$,
     writing $dR_c/dD_c = -1/(\mu_c \ln 2)$ and $\mu_c = 1/(\nu \ln 2)$, and assert that this holds
     for any component with $D_c > 0$.
   - **Disproofs**: `Papers.arxiv_2605_15507.appA_deriv_ratio_missing_factor_two_disproof` shows
     the true active-mode ratio is $-1/(2\mu_c \ln 2) \ne -1/(\mu_c \ln 2)$ and the stationarity level
     is $1/(2\nu \ln 2) \ne 1/(\nu \ln 2)$; `Papers.arxiv_2605_15507.appA_pruned_positive_distortion_deriv_zero`
     exhibits a pruned component ($\lambda_c = (1)$, $\mu_c = 2$) with $D_c(2) = 1 > 0$ whose rate
     and distortion derivatives vanish identically.
   - **Sharp repair**: Theorem 1 (`Papers.arxiv_2605_15507.theorem_water_single_global_level`) is
     proved unconditionally via convex KKT inequalities (`modeRate_add_sub_div_le_modeRate`) without
     calculus assumptions, alongside corrected piecewise derivatives
     (`hasDerivAt_componentWaterfillingRate`, `hasDerivAt_componentWaterfillingDistortion`,
     `componentWaterfilling_deriv_ratio`, and `kkt_stationarity_waterLevel_eq`).
3. **Appendix E eq. (25) proper-complex Bhattacharyya coefficients (`\label{app:map}`, `main.tex:707–720`, `arXiv:2605.15507v1`)**:
   - Eq. (25) uses conjugate-transpose notation $(\mu_c - \mu_j)^{\mathrm{H}}$ (explicitly
     referencing proper-complex CSI $\mathcal{CN}(\mu_c, R_c)$) alongside the real-Gaussian
     coefficients $(1/8, 1/2)$.
   - **Disproofs**: `Papers.arxiv_2605_15507.exists_properComplex_bhattacharyyaOverlap_ne_naive`
     and `Papers.arxiv_2605_15507.exists_zeroMean_properComplex_bhattacharyyaOverlap_ne_naive` prove
     that the $(1/8, 1/2)$ formula fails to match $\int_{\mathbb{C}^n} \sqrt{f_c(z) f_j(z)}\,dz$ on
     proper-complex Gaussians.
   - **Sharp repair**: `gaussianBhattacharyyaDist` uses $(1/8, 1/2)$ for real Gaussians
     $\mathcal{N}(\mu_c, R_c)$, while `complexGaussianBhattacharyyaDist` uses $(1/4, 1)$ for
     proper-complex Gaussians $\mathcal{CN}(\mu_c, C_c)$ matching
     `complexGaussianBhattacharyyaOverlap_eq_exp_neg`.
4. **Diagram annotation note (`Fig1.pdf`)**: The small inset schematic in the top-right corner of
   `Fig1.pdf` writes $r_{\hat{c},i}^\star = \lfloor \pi_{\hat{c}} \log_2(\lambda_{\hat{c},i}/\gamma)
   \rfloor$, whereas the formal statement in Section 4 (`\label{eq:water_alloc}`, `main.tex:274`)
   and `Fig3.pdf` define $r_{c,i}^\star(\mu) = \frac{1}{2}[\log_2(\lambda_{c,i}/\mu)]_+$ with weight
   $\pi_c/n$; the formalization follows Eq. (3) and Theorem 1.

## Section-to-Module Mapping

| Paper Section / Appendix | Module |
| :--- | :--- |
| Shared definitions | `Papers/arxiv_2605_15507/Defs.lean` |
| Sections 1 & 3 | `Papers/arxiv_2605_15507/MixtureSource.lean` |
| Section 4 Steps (2)–(6), Figure 2, Appendix D | `Papers/arxiv_2605_15507/TransformAndEM.lean` |
| Section 4 Step (1), Section 5 MAP decay, Appendix E | `Papers/arxiv_2605_15507/MAPError.lean` |
| Section 5 Theorem 1 & Appendix A | `Papers/arxiv_2605_15507/Waterfilling.lean` |
| Section 5 Theorem 2 & Appendix B | `Papers/arxiv_2605_15507/GaussianRD.lean` |
| Section 5 Theorem 3 & Appendix C | `Papers/arxiv_2605_15507/PrismQuantAchievability.lean` |
| Sections 3–5 headlines, Corollary 1, and witnesses | `Papers/arxiv_2605_15507/RateDistortion.lean` |
| Appendix F dominance, KL gap, and appendix disproofs | `Papers/arxiv_2605_15507/Dominance.lean` |
| Operational coding foundations (`EuclideanCoding`, `GaussianBenchmark`) | `PaperLib/InformationTheory/RateDistortion/` |
| Independent coordinate mutual-information superadditivity | `PaperLib/InformationTheory/KullbackLeibler/CoordinateMutualInformation.lean` |
| Root paper export | `Papers/arxiv_2605_15507.lean` |
