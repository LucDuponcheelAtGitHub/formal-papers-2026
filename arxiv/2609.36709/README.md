# Into the Danger Zone: Stable Extrapolation in High-Dimensional Function and Operator Learning (`arXiv:2609.36709v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger zone: stable extrapolation in high-dimensional function and operator learning"*, `arXiv:2609.36709v2` (2026), https://arxiv.org/abs/2609.36709.

All main theorems, lemmas, and propositions in the main article (`arxiv_main_renamed.tex`) and companion supplement (`arXiv_supplement_renamed.tex`) hold as stated. During the formalization of the companion supplement, two localized proof-level adjustments were documented: (1) a constant-factor correction to an intermediate displayed Cauchy–Legendre inequality in the proof of Theorem SM1.2, and (2) an explicit $\sqrt{2}$ factor when passing from the root-mean-square bound proved in Lemma SM1.12 to squared-loss approximate minimizers. Neither affects any theorem statement in the main article or supplement.

### 1. Intermediate Cauchy–Legendre Coefficient Bound (Section SM1.2, Eq. (SM1.18))

- **Source location**: `arXiv_supplement_renamed.tex`, Section SM1.2, proof of Theorem SM1.2, line 408, Eq. (SM1.18) (`arXiv:2609.36709v2`).
- **Source statement**: For $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$, $\bm{n} \in \mathcal{F}$, and any $\bm{\rho} \in [1, \infty)^{\mathbb{N}}$ satisfying $\sum_{i=1}^\infty ((\rho_i + \rho_i^{-1})/2 - 1) b_i \le \varepsilon$ and $\{k : \rho_k > 1\} \supseteq \mathrm{supp}(\bm{n})$, Eq. (SM1.18) states (citing Adcock, Brugiapaglia, Dexter, and Moraga, *IMA J. Numer. Anal.* (2025), Lemma 5.4):
  $$\|c_{\bm{n}}\|_{\mathcal{Y}} \le \prod_{k \in \mathrm{supp}(\bm{n})} \frac{\rho_k^{-n_k + 1}}{(\rho_k - 1)^2} (n_k + 1).$$
- **Note**: For a single active coordinate $n_0 = 1$ and large Bernstein parameter $\rho_0 > 1$, the right-hand side scales as $2 \rho_0^0 / (\rho_0 - 1)^2 = O(\rho_0^{-2})$, whereas for a linear function bounded by $1$ on the Bernstein ellipse $\mathcal{E}_{\rho_0}$ (whose semi-major axis is $(\rho_0 + \rho_0^{-1})/2 \sim \rho_0 / 2$), the normalized Legendre coefficient $c_{e_0} = \langle f, \sqrt{3}\, x_0 \rangle_{L^2_\varrho}$ scales as $O(\rho_0^{-1})$. Concretely, taking $\mathcal{Y} = \mathbb{R}$, $\bm{b} = (1/16, 0, 0, \dots)$, $\varepsilon = 1$, $\bm{\omega} = (1, 1, \dots)$, $p = 1/2$, $f(\bm{x}) = x_0 / 17 \in \mathcal{H}(\bm{b}, \varepsilon)$, $\bm{n} = e_0$, and $\bm{\rho} = (16, 1, 1, \dots)$ (so $((\rho_0 + \rho_0^{-1})/2 - 1) b_0 = (16 + 1/16 - 2)/32 < 1 = \varepsilon$), one has
  $$\|c_{e_0}\| = \frac{1}{17\sqrt{3}} \approx 0.03396 > \frac{2}{225} \approx 0.00889 = \frac{16^{-1+1}}{(16 - 1)^2}(1 + 1).$$
- **Formal witness & adjusted formulation**:
  - Counterexample under all standing and local hypotheses (`ExtrapCondMonotone`, `UnitHoloBall`, `IsAdmissibleRho`, and $\rho_k > 1$ on $\mathrm{supp}(\bm{n})$): `Papers.arxiv_2609_36709.counterexample_legCoeff_bound` in `Papers/arxiv_2609_36709/Errata.lean`.
  - Sharp repaired Cauchy–Legendre bound: `Papers.arxiv_2609_36709.norm_legCoeff_le_of_mem_UnitHoloBall` in `Papers/arxiv_2609_36709/CauchyLegendreBounds.lean` proves
    $$\|c_{\bm{n}}\|_{\mathcal{Y}} \le \prod_{k \in \mathrm{supp}(\bm{n})} \frac{2 \rho_k}{\rho_k - 1} \rho_k^{-n_k}$$
    (verified on the counterexample witness by `Papers.arxiv_2609_36709.repaired_legCoeff_bound_on_witness`, where $1/(17\sqrt{3}) \le 2/15$). Because $\xi(\rho) = 2\rho / (\rho - 1)$ is continuous and strictly positive on $(1, \infty)$, Lemma SM1.4 (`abstract_summability_lp`) and Lemma SM1.5 (`abstract_summability_anchored`) apply verbatim with $\xi(\rho) = 2\rho/(\rho - 1)$, leaving the statements of Theorems SM1.2 and SM1.3 and all downstream results in the paper unchanged.

### 2. Squared-Loss vs. Root-Mean-Square Parameters in Lemma SM1.12 (Section SM1.5.2, Eq. (SM1.39))

- **Source location**: `arXiv_supplement_renamed.tex`, Section SM1.5.2, Lemma SM1.12 and Eq. (SM1.39), lines 929–990 (`arXiv:2609.36709v2`).
- **Source statement**: Given a $(\sigma, \tau)$-approximate minimizer $\hat{N} \in \mathcal{N}$ of the empirical DNO training problem (Eq. (5.3)), Lemma SM1.12 states that the associated polynomial $\hat{P} \in \mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$ is a $(\sigma', \tau')$-approximate minimizer of the polynomial training problem (Eq. (SM1.36)) with $(\sigma', \tau')$ satisfying Eq. (SM1.39).
- **Note**: The proof of Lemma SM1.12 establishes the root-mean-square perturbation bound $\sqrt{J(\hat{P})} \le \sigma' \sqrt{J(P)} + \tau'$ verbatim with $(\sigma', \tau')$ from Eq. (SM1.39) for every $P \in \mathcal{P}_{\mathcal{S}; \hat{\mathcal{Y}}}$. When squared into the squared-loss approximate-minimizer convention $J(\hat{P}) \le \tilde{\sigma}^2 J(P) + \tilde{\tau}^2$ (`IsApproxMinimizer`), the cross term $2\sigma'\tau'\sqrt{J(P)}$ is bounded via $(a + b)^2 \le 2a^2 + 2b^2$, introducing at most a universal factor of $\sqrt{2}$ in both parameters ($(\sqrt{2}\,\sigma', \sqrt{2}\,\tau')$).
- **Formal formulation**: `Papers.arxiv_2609_36709.poly_approx_minimizer_of_dnn_approx_minimizer` in `Papers/arxiv_2609_36709/TanhPerturbation.lean` proves both the exact root-mean-square inequality with $(\sigma', \tau')$ and the squared-loss `IsApproxMinimizer` bound with $(\sqrt{2}\,\sigma', \sqrt{2}\,\tau')$. This constant factor $\sqrt{2}$ is absorbed into the universal constant of Theorem SM1.13 (`opl_ood_approx`), leaving Theorem SM1.13, Theorem 4.4 (`deep_learning_extrap`), and Theorem 5.6 (`operator_learning_extrap`) completely unchanged.

## Source & Attribution

- **Title**: *Into the danger zone: stable extrapolation in high-dimensional function and operator learning*
- **Author(s)**: Ben Adcock, Simone Brugiapaglia, Xuemeng Wang
- **Copyright**: Copyright © 2026 Ben Adcock, Simone Brugiapaglia, Xuemeng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36709 (`arXiv:2609.36709v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, examples, and analytical benchmark constructions of Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger zone: stable extrapolation in high-dimensional function and operator learning"* (`arXiv:2609.36709v2`, submitted October 3, 2026; updated October 6, 2026), together with the full proof development in its companion mathematical supplement (`arXiv_supplement_renamed.tex`).

All declarations live in `namespace Papers.arxiv_2609_36709`.

## Axioms

All declarations in `Papers.arxiv_2609_36709` depend solely on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero unproved megatheorems.

In particular, the high-probability sample-complexity analysis invokes one upstream theorem from `PaperLib.Statistics.HighDimensional.BoundedRieszRIP`, which is itself fully proved under standard Lean axioms in `PaperLib`:

- `ProbabilityTheory.bounded_riesz_system_rip`: Brugiapaglia, Dirksen, Jung, and Rauhut, *"Sparse recovery in bounded Riesz systems with applications to numerical methods for PDEs"*, *Appl. Comput. Harmon. Anal.* **53** (2021), 231–269, Theorem 2.13, giving uniform restricted isometry concentration for continuous bounded Riesz systems without the $\log m$ oversampling factor.

This theorem is invoked once directly in `exists_sample_const_alpha_prob_bound` (Lemma SM1.9) to establish the sample-complexity stability bound, from which the high-probability sample-efficient out-of-distribution guarantees for polynomial least squares (`poly_optimized_least_squares_hilbert`, `poly_optimized_least_squares`), feedforward `tanh` deep neural networks (`deep_learning_extrap`), and PCA-encoder / linear-decoder deep neural operators (`opl_ood_approx`, `operator_learning_extrap`) follow. All deterministic approximation, summability, complex-analytic Cauchy–Legendre, neural-network emulation, perturbation, and Karhunen–Loève results are proved directly without this concentration input.

### Non-Theorem Empirical Plots

Section 6 and Section SM2 also describe numerical experiments and empirical convergence plots (Figures 1–5). Empirical simulation runs and fitted plot slopes ($q_{\mathrm{fit}}$) are not mathematical theorem statements and lie outside the formalization scope; however, every mathematical object and formula introduced in those sections—the rational benchmark family `rationalTestFun` (Eq. (6.1)), its Bernstein polyellipse and $(\bm{b}, \varepsilon)$-holomorphy domains (Eqs. (6.2)–(6.3)), the theoretical OOD rate formulas `qThyConst` (Eq. (6.4)) and `pThyUnbounded` / `qThyUnbounded` (Eq. (6.5)), and the adaptive least-squares margin, reduced margin, and bulk-chasing estimator definitions (`alsMargin`, `alsReducedMargin`, `IsBulkSet`, `alsBulkEstimator` in Section SM2.1, Eq. (SM2.1))—is formalized.

## Module Map

| Module | Main Formalized Content |
|:--- |:--- |
| `Defs.lean` | Joukowsky inverse `zeta`, hyperrectangles `hyperrectBox`, infinite-product uniform measure `uniformProdMeasure`, tensor Legendre basis `tensorLegPoly` and coefficients `legCoeff`, Bernstein polyellipses `bernsteinPolyEllipse`, $(\bm{b},\varepsilon;\mathcal{Y})$-holomorphic unit ball `UnitHoloBall`, sequence spaces (`InLpSeq`, `InMonotoneLp`, `InWeightedLpw`, `IsLowerIndexSet`, `IsAnchoredIndexSet`, `InAnchoredLp`), weights `idWeight` / `oodWeight`, `ExtrapCondMain` / `ExtrapCondMonotone`, and distribution shift constant `distShiftConst` (Sections 1.2, 2.1–2.2, 3.1, 4.1, and SM1.1; Definition 2.1). |
| `LegendreL2.lean` | Orthonormality and Hilbert-space density of tensor Legendre polynomials in $L^2_\varrho([-1,1]^{\mathbb{N}}; \mathcal{Y})$, Parseval identity, and unconditional expansion `hasSum_legCoeff_tensorLegPoly` (Sections 2.1 and SM1.1). |
| `BernsteinChebyshev.lean` | Laplace-integral Bernstein growth bound `abs_tensorLegPoly_le_oodWeight` on `hyperrectBox ω` (Section SM1.2, Eq. (SM1.6)). |
| `CauchyLegendreBounds.lean` | Laurent–Chebyshev expansion on Bernstein slices, Chebyshev-to-Legendre change of basis, and sharp Cauchy–Legendre coefficient bound `norm_legCoeff_le_of_mem_UnitHoloBall` (Section SM1.2). |
| `Errata.lean` | Formal counterexample `counterexample_legCoeff_bound` to the intermediate inequality Eq. (SM1.18) (`arXiv_supplement_renamed.tex:408`) and verification `repaired_legCoeff_bound_on_witness` of the amended bound (see `## Formalization Notes`). |
| `Stechkin.lean` | Weighted best $k$-term Stechkin approximation (`weightedStechkinFinset`, `weightedLpwNorm_sub_truncSeq_weightedStechkin_le`, `weightedStechkin_envelope_bound`) and anchored Stechkin truncation (`anchoredStechkinFinset`, `weightedLpwNorm_sub_truncSeq_anchoredStechkin_le`; Section SM1.1, Lemma SM1.1, Eqs. (SM1.3)–(SM1.4)). |
| `SummabilityTools.lean` | Combinatorial multi-index counting, multinomial factorial bounds, and geometric polyellipse tail estimates used in the abstract summability theorems (Section SM1.2). |
| `AbstractSummability.lean` | Weighted $\ell^p(\mathcal{F})$ summability of product sequences over admissible Bernstein radii (`exists_lp_majorant_of_cauchy_bound`, `abstract_summability_lp`; Section SM1.2, Lemma SM1.4). |
| `AbstractAnchoredSummability.lean` | Anchored $\ell^p_{\mathsf{A}}(\mathcal{F})$ summability under monotone majorant decay (`exists_anchored_majorant_of_cauchy_bound`, `abstract_summability_anchored`; Section SM1.2, Lemma SM1.5). |
| `WeightedCoeffSummability.lean` | Exponentially weighted Legendre coefficient summability and $k$-term approximation bounds `weighted_summability_coeffics_1` and `weighted_summability_coeffics_2`, plus uniform convergence and continuity on `hyperrectBox ω` (Section SM1.2, Theorems SM1.2 and SM1.3). |
| `BestTermAndOOD.lean` | Finite-dimensional holomorphy embedding (`finDimAnisotropy`, `finDimExtend_mem_UnitHoloBall`; Remark 2.3), best $n$-term algebraic convergence (`best_s_term_approx`, `best_s_term_approx_real`, `best_s_term_approx_top`, `best_s_term_approx_finDim`; Theorem 2.4, Remark 2.5), multiplicative OOD lemma (`multiplicative_ood_generalization_bound`; Lemma 3.1), polynomial OOD $s$-term theorem (`distShiftConst_polySubspace_le`, `ood_s_term_hilbert`, `ood_s_term`; Theorem 3.2, Section SM1.3, Theorem SM1.6), and 1D exponential-to-algebraic stability trade-off (`onedim_ood_rate_reduction`; Remark 3.3). |
| `AnchoredIndexBounds.lean` | Anchored index envelope `polyLambda`, candidate subspace collection `polyCalS`, cardinality and coordinate-support bounds (Section SM1.4, Eqs. (SM1.21)–(SM1.22)). |
| `PolynomialLeastSquares.lean` | Empirical least-squares minimizers (`IsApproxMinimizer`, `IsExactMinimizer`), stability constant `polyStabilityAlpha`, deterministic error bound (`poly_least_squares_alpha_bound`; Lemma SM1.8), RIP high-probability event (`exists_sample_const_alpha_prob_bound`; Lemma SM1.9), and unknown-anisotropy polynomial OOD recovery (`poly_optimized_least_squares_hilbert`, `poly_optimized_least_squares`; Sections 4.1 and SM1.4, Theorems 4.1 and SM1.7). |
| `ConditionExamples.lean` | Equivalence of `ExtrapCondMain` and `ExtrapCondMonotone` for nonincreasing $\bm{b}\odot\bm{r}_p$ (Remark 4.2), constant side lengths (`omegaStar`; Example 4.5), unbounded algebraic side lengths (Example 4.6), uniform-noise accuracy exponent $(1/p - 1)/(1/p - 1/2)$ (Remark 4.8), rational benchmark family and theoretical rates (`rationalTestFun`, `qThyConst`, `qThyUnbounded`; Section 6.1), and ALS bulk-chasing definitions (`alsMargin`, `alsReducedMargin`, `alsBulkEstimator`; Section SM2.1). |
| `TanhPolyEmulation.lean` | Feedforward `tanh` neural network emulation of squaring, binary product trees, Jacobi root factorizations of univariate Legendre polynomials, and uniform emulation `exists_tanh_ann_family_approx_tensorLegPoly` on `hyperrectBox ω` (Sections 4.2 and SM1.5.1; Lemma SM1.10). |
| `TanhModelClass.lean` | Fixed-architecture parallelized `tanh` network family `tanhDNOClass`, width and depth bounds (`annWidth_of_mem_tanhDNOClass_le_sample`, `annDepth_of_mem_tanhDNOClass_le`), and basis emulation bound `closeness_polys_dnns_sqrt_k` (Sections SM1.5.1–SM1.5.2; Lemma SM1.11). |
| `TanhPerturbation.lean` | Perturbation reduction from DNN/DNO approximate minimizers to polynomial approximate minimizers (`poly_approx_minimizer_of_dnn_approx_minimizer`; Lemma SM1.12), $L^2_\varrho$ norm control, OOD triangle inequality, and existence of exact minimizers `exists_isExactMinimizer_tanhDNOClass` (Section SM1.5.2). |
| `OperatorFoundations.lean` | Infinite and truncated PCA encoders/decoders (`infEncoder`, `finEncoder`, `infDecoder`; Remark 5.5), in-distribution and OOD measure assumptions (`OplInDistAssump`, `OplOODAssump`; Assumptions 5.1–5.3), $(\bm{b},\varepsilon)$-holomorphic operators (`IsBEpsHoloOperator`, `HoloOpBall`; Definition 5.4), Karhunen–Loève pushforward isometry, rougher eigenvalue laws (`exists_extrapCondMonotone_rougher_alg`; Example 5.7), and piecewise-constant vs. sine-basis test distributions (`oplOODAssump_piecewiseConstLaw`; Example 5.8; Sections 5.1 and 5.3). |
| `OperatorExtrapolation.lean` | General $(\sigma,\tau)$-approximate DNO OOD theorem `opl_ood_approx` (Theorem SM1.13), main operator learning extrapolation theorem `operator_learning_extrap` (Theorem 5.6), and scalar DNN extrapolation theorem `deep_learning_extrap` (Theorem 4.4; Sections 4.2, 5.2, and SM1.5.2–SM1.5.3). |
