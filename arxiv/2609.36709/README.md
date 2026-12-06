# Into the Danger Zone: Stable Extrapolation in High-Dimensional Function and Operator Learning (`arXiv:2609.36709v2`)

## Formalization Notes

Source: Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger zone: stable extrapolation in high-dimensional function and operator learning"*, `arXiv:2609.36709v2` (2026), https://arxiv.org/abs/2609.36709.

All main theorems, lemmas, and propositions in the main article (`arxiv_main_renamed.tex`) and companion supplement (`arXiv_supplement_renamed.tex`) hold as stated. During the formalization of the supplement's proof of Theorem `thm:weighted-summability-coeffics-1`, one intermediate displayed inequality required a constant-factor adjustment to match the cited Chebyshev-to-Legendre estimate.

### 1. Intermediate Cauchy–Legendre Coefficient Bound (`arXiv_supplement_renamed.tex:408`, Eq. `Leg-coeffics-bd`)

- **Source location**: `arXiv_supplement_renamed.tex`, Section A.2 (`ss:summability-bound`), proof of Theorem `thm:weighted-summability-coeffics-1`, line 408, Equation `Leg-coeffics-bd` (`arXiv:2609.36709v2`).
- **Source statement**: For $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$, $\bm{n} \in \mathcal{F}$, and any $\bm{\rho} \in [1, \infty)^{\mathbb{N}}$ satisfying $\sum_{i=1}^\infty ((\rho_i + \rho_i^{-1})/2 - 1) b_i \le \varepsilon$ and $\{k : \rho_k > 1\} \supseteq \mathrm{supp}(\bm{n})$, line 408 states (citing Adcock, Brugiapaglia, Dexter, and Moraga, *IMA J. Numer. Anal.* (2025), Lemma 5.4):
  $$\|c_{\bm{n}}\|_{\mathcal{Y}} \le \prod_{k \in \mathrm{supp}(\bm{n})} \frac{\rho_k^{-n_k + 1}}{(\rho_k - 1)^2} (n_k + 1).$$
- **Note**: For a single active coordinate $n_0 = 1$ and large Bernstein parameter $\rho_0 > 1$, the right-hand side scales as $2 \rho_0^0 / (\rho_0 - 1)^2 = O(\rho_0^{-2})$, whereas for a linear function bounded by $1$ on the Bernstein ellipse $\mathcal{E}_{\rho_0}$ (whose semi-major axis is $(\rho_0 + \rho_0^{-1})/2 \sim \rho_0 / 2$), the normalized Legendre coefficient $c_{e_0} = \langle f, \sqrt{3}\, x_0 \rangle_{L^2_\varrho}$ scales as $O(\rho_0^{-1})$. Concretely, taking $\mathcal{Y} = \mathbb{R}$, $\bm{b} = (1/16, 0, 0, \dots)$, $\varepsilon = 1$, $\bm{\omega} = (1, 1, \dots)$, $p = 1/2$, $f(\bm{x}) = x_0 / 17 \in \mathcal{H}(\bm{b}, \varepsilon)$, $\bm{n} = e_0$, and $\bm{\rho} = (16, 1, 1, \dots)$ (so $((\rho_0 + \rho_0^{-1})/2 - 1) b_0 = (16 + 1/16 - 2)/32 < 1 = \varepsilon$), one has
  $$\|c_{e_0}\| = \frac{1}{17\sqrt{3}} \approx 0.03396 > \frac{2}{225} \approx 0.00889 = \frac{16^{-1+1}}{(16 - 1)^2}(1 + 1).$$
- **Formal witness & adjusted formulation**:
  - Counterexample under all standing and local hypotheses (`ExtrapCondMonotone`, `UnitHoloBall`, `IsAdmissibleRho`, and $\rho_k > 1$ on $\mathrm{supp}(\bm{n})$): `Papers.arxiv_2609_36709.counterexample_legCoeff_bound` in `Papers/arxiv_2609_36709/Errata.lean`.
  - Sharp repaired Cauchy–Legendre bound: `Papers.arxiv_2609_36709.norm_legCoeff_le_of_mem_UnitHoloBall` in `Papers/arxiv_2609_36709/CauchyLegendreBounds.lean` proves
    $$\|c_{\bm{n}}\|_{\mathcal{Y}} \le \prod_{k \in \mathrm{supp}(\bm{n})} \frac{2 \rho_k}{\rho_k - 1} \rho_k^{-n_k}$$
    (verified on the counterexample witness by `Papers.arxiv_2609_36709.repaired_legCoeff_bound_on_witness`, where $1/(17\sqrt{3}) \le 2/15$). Because $\xi(\rho) = 2\rho / (\rho - 1)$ is continuous and strictly positive on $(1, \infty)$, Lemma `lem:abstract-summability-1` (`abstract_summability_lp`) and Lemma `lem:abstract-summability-2` (`abstract_summability_anchored`) apply verbatim with $\xi(\rho) = 2\rho/(\rho - 1)$, leaving the statements of Theorems `thm:weighted-summability-coeffics-1`, `thm:weighted-summability-coeffics-2`, and all downstream results in the paper unchanged.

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

This theorem is invoked once directly in `exists_sample_const_alpha_prob_bound` (`lem:alpha-bound-prob`) to establish the sample-complexity stability bound, from which the high-probability sample-efficient out-of-distribution guarantees for polynomial least squares (`poly_optimized_least_squares_hilbert`, `poly_optimized_least_squares`), feedforward `tanh` deep neural networks (`deep_learning_extrap`), and PCA-encoder / linear-decoder deep neural operators (`opl_ood_approx`, `operator_learning_extrap`) follow. All deterministic approximation, summability, complex-analytic Cauchy–Legendre, neural-network emulation, perturbation, and Karhunen–Loève results are proved directly without this concentration input.

### Non-Theorem Empirical Plots

Section 6 (`s:experiments`) and Appendix B (`app:experiments`) also describe numerical experiments and empirical convergence plots (Figures 1–5). Empirical simulation runs and fitted plot slopes ($q_{\mathrm{fit}}$) are not mathematical theorem statements and lie outside the formalization scope; however, every mathematical object and formula introduced in those sections—the rational benchmark family `rationalTestFun` (`Eq. delta-fun`), its Bernstein polyellipse and $(\bm{b}, \varepsilon)$-holomorphy domains (`Eqs. f-delta-holo-region`, `b-delta-relation`), the theoretical OOD rate formulas `qThyConst` (`Eq. q-thy-const-side lengths`) and `pThyUnbounded` / `qThyUnbounded` (`Eq. q-thy-unbounded-side lengths`), and the adaptive least-squares margin, reduced margin, and bulk-chasing estimator definitions (`alsMargin`, `alsReducedMargin`, `IsBulkSet`, `alsBulkEstimator` in `§B.1`)—is formalized.

## Module Map

| Module | Main Formalized Content |
|:--- |:--- |
| `Defs.lean` | Joukowsky inverse `zeta`, hyperrectangles `hyperrectBox`, infinite-product uniform measure `uniformProdMeasure`, tensor Legendre basis `tensorLegPoly` and coefficients `legCoeff`, Bernstein polyellipses `bernsteinPolyEllipse`, $(\bm{b},\varepsilon;\mathcal{Y})$-holomorphic unit ball `UnitHoloBall`, sequence spaces (`InLpSeq`, `InMonotoneLp`, `InWeightedLpw`, `IsLowerIndexSet`, `IsAnchoredIndexSet`, `InAnchoredLp`), weights `idWeight` / `oodWeight`, `ExtrapCondMain` / `ExtrapCondMonotone`, and distribution shift constant `distShiftConst` (`§1.2`, `§2.1–2.2`, `§3.1`, `§4.1`, `§A.1`). |
| `LegendreL2.lean` | Orthonormality and Hilbert-space density of tensor Legendre polynomials in $L^2_\varrho([-1,1]^{\mathbb{N}}; \mathcal{Y})$, Parseval identity, and unconditional expansion `hasSum_legCoeff_tensorLegPoly` (`§2.1`, `§A.1`). |
| `BernsteinChebyshev.lean` | Laplace-integral Bernstein growth bound `abs_tensorLegPoly_le_oodWeight` on `hyperrectBox ω` (`§A.2`, `Eq. Psi-OOD-bound`). |
| `CauchyLegendreBounds.lean` | Laurent–Chebyshev expansion on Bernstein slices, Chebyshev-to-Legendre change of basis, and sharp Cauchy–Legendre coefficient bound `norm_legCoeff_le_of_mem_UnitHoloBall` (`§A.2`). |
| `Errata.lean` | Formal counterexample `counterexample_legCoeff_bound` to the intermediate inequality `Eq. Leg-coeffics-bd` (`arXiv_supplement_renamed.tex:408`) and verification `repaired_legCoeff_bound_on_witness` of the amended bound (see `## Formalization Notes`). |
| `Stechkin.lean` | Weighted best $k$-term Stechkin approximation (`weightedStechkinFinset`, `weightedLpwNorm_sub_truncSeq_weightedStechkin_le`, `weightedStechkin_envelope_bound`) and anchored Stechkin truncation (`anchoredStechkinFinset`, `weightedLpwNorm_sub_truncSeq_anchoredStechkin_le`, `§A.1`, `lem:weighted-stechkin`). |
| `SummabilityTools.lean` | Combinatorial multi-index counting, multinomial factorial bounds, and geometric polyellipse tail estimates used in the abstract summability theorems (`§A.2`). |
| `AbstractSummability.lean` | Weighted $\ell^p(\mathcal{F})$ summability of product sequences over admissible Bernstein radii (`exists_lp_majorant_of_cauchy_bound`, `abstract_summability_lp`, `§A.2`, `lem:abstract-summability-1`). |
| `AbstractAnchoredSummability.lean` | Anchored $\ell^p_{\mathsf{A}}(\mathcal{F})$ summability under monotone majorant decay (`exists_anchored_majorant_of_cauchy_bound`, `abstract_summability_anchored`, `§A.2`, `lem:abstract-summability-2`). |
| `WeightedCoeffSummability.lean` | Exponentially weighted Legendre coefficient summability and $k$-term approximation bounds `weighted_summability_coeffics_1` and `weighted_summability_coeffics_2`, plus uniform convergence and continuity on `hyperrectBox ω` (`§A.2`, `thm:weighted-summability-coeffics-1`, `thm:weighted-summability-coeffics-2`). |
| `BestTermAndOOD.lean` | Finite-dimensional holomorphy embedding (`finDimAnisotropy`, `finDimExtend_mem_UnitHoloBall`, `rem:fin-dim`), best $n$-term algebraic convergence (`best_s_term_approx`, `best_s_term_approx_real`, `best_s_term_approx_top`, `best_s_term_approx_finDim`, `t:best-s-term`, `rem:fin-dim-funs`), multiplicative OOD lemma (`multiplicative_ood_generalization_bound`, `lem:multiplicative-OOD`), polynomial OOD $s$-term theorem (`distShiftConst_polySubspace_le`, `ood_s_term_hilbert`, `ood_s_term`, `t:OOD-s-term`, `t:OOD-s-term-hilbert`), and 1D exponential-to-algebraic stability trade-off (`onedim_ood_rate_reduction`, `rem:blessing`). |
| `AnchoredIndexBounds.lean` | Anchored index envelope `polyLambda`, candidate subspace collection `polyCalS`, cardinality and coordinate-support bounds (`§A.4`, `Eqs. Lambda-def`, `S-def`). |
| `PolynomialLeastSquares.lean` | Empirical least-squares minimizers (`IsApproxMinimizer`, `IsExactMinimizer`), stability constant `polyStabilityAlpha`, deterministic error bound (`poly_least_squares_alpha_bound`), RIP high-probability event (`exists_sample_const_alpha_prob_bound`), and unknown-anisotropy polynomial OOD recovery (`poly_optimized_least_squares_hilbert`, `poly_optimized_least_squares`, `thm:poly-optimized-least-squares`, `§4.1`, `§A.4`). |
| `ConditionExamples.lean` | Equivalence of `ExtrapCondMain` and `ExtrapCondMonotone` for nonincreasing $\bm{b}\odot\bm{r}_p$, constant side lengths (`omegaStar`, `ex:const-side lengths`), unbounded algebraic side lengths (`ex:unbounded-side lengths`), uniform-noise accuracy exponent $(1/p - 1)/(1/p - 1/2)$ (`rem:condition-number`), rational benchmark family and theoretical rates (`rationalTestFun`, `qThyConst`, `qThyUnbounded`, `§6.1`), and ALS bulk-chasing definitions (`alsMargin`, `alsReducedMargin`, `alsBulkEstimator`, `§B.1`). |
| `TanhPolyEmulation.lean` | Feedforward `tanh` neural network emulation of squaring, binary product trees, Jacobi root factorizations of univariate Legendre polynomials, and uniform emulation `exists_tanh_ann_family_approx_tensorLegPoly` on `hyperrectBox ω` (`§4.2`, `§A.5.1`). |
| `TanhModelClass.lean` | Fixed-architecture parallelized `tanh` network family `tanhDNOClass`, width and depth bounds (`annWidth_of_mem_tanhDNOClass_le_sample`, `annDepth_of_mem_tanhDNOClass_le`), and basis emulation bound `closeness_polys_dnns_sqrt_k` (`§A.5.1–A.5.2`, `lem:closeness-polys-dnns`). |
| `TanhPerturbation.lean` | Perturbation reduction from DNN/DNO approximate minimizers to polynomial approximate minimizers (`poly_approx_minimizer_of_dnn_approx_minimizer`, `lem:poly-dnn-minimizers`), $L^2_\varrho$ norm control, OOD triangle inequality, and existence of exact minimizers `exists_isExactMinimizer_tanhDNOClass` (`§A.5.2`). |
| `OperatorFoundations.lean` | Infinite and truncated PCA encoders/decoders (`infEncoder`, `finEncoder`, `infDecoder`, `rem:inf-enc-dec`), in-distribution and OOD measure assumptions (`OplInDistAssump`, `OplOODAssump`, `ass:opl`, `ass:opl-2`, `ass:opl-ood`), $(\bm{b},\varepsilon)$-holomorphic operators (`IsBEpsHoloOperator`, `HoloOpBall`, `def:holo-op`), Karhunen–Loève pushforward isometry, rougher eigenvalue laws (`exists_extrapCondMonotone_rougher_alg`, `ex:opl-rougher-test`), and piecewise-constant vs. sine-basis test distributions (`oplOODAssump_piecewiseConstLaw`, `ex:opl-arbitrarily-rough`, `§5.1`, `§5.3`). |
| `OperatorExtrapolation.lean` | General $(\sigma,\tau)$-approximate DNO OOD theorem `opl_ood_approx` (`thm:opl-ood-app`), main operator learning extrapolation theorem `operator_learning_extrap` (`thm:operator-learning-extrap`), and scalar DNN extrapolation theorem `deep_learning_extrap` (`thm:deep-learning-extrap`, `§4.2`, `§5.2`, `§A.5.2–A.5.3`). |
