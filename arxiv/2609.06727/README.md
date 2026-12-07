# Phase Transitions and Approximations of Mean Squared Error for State-Space Models with Fractional Differencing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prabir Burman, Xiucai Ding, and Robert H. Shumway, *"Phase transitions and approximations of mean squared error for state-space models with fractional differencing"*, [`arXiv:2609.06727`](https://arxiv.org/abs/2609.06727) (`arXiv:2609.06727v1`, submitted 2026-09-06).

## Formalization Notes

**Paper**: Prabir Burman, Xiucai Ding, and Robert H. Shumway, *"Phase transitions and approximations of mean squared error for state-space models with fractional differencing"*, `arXiv:2609.06727` (`arXiv:2609.06727v1`, submitted 2026-09-06, https://arxiv.org/abs/2609.06727).

The notes below record two minor statement and proof notes encountered when formalizing `manu.tex` in Lean 4. Neither item affects any main theorem of the paper (Theorem 3.1, Proposition 3.4, Theorem A.1, or the statement of Lemma B.4). All counterexamples and amended formulations in `Papers/arxiv_2609_06727/Errata.lean` are machine-checked with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Zero-Frequency Spectral Positivity in the Multiplicative Variance Display of Lemma A.3

- **Source location**: Appendix A, Lemma A.3 (`manu.tex`, lines 1606–1620; variance display at lines 1608–1612 and proof conclusion at lines 1689–1695), referencing Assumption 2.1 (lines 206–230) and invoked in the proof of Theorem 3.1 (lines 516–556 and 857–882).
- **Source statement**: Under Assumption 2.1 with $d = 1/2$, $\nu \to \infty$, and $\nu / n \to 0$, Lemma A.3 writes the variance scaled-sum asymptotic in multiplicative $(1 + \mathrm{o}(1))$ form:
  $$
  \frac{1}{n}\sum_{j=1}^n \frac{f(\mathsf{x}_j)}{(1 + \nu s(\mathsf{x}_j)^{1/2})^2}
  = \frac{f(0)}{\pi \nu}\bigl(1 + \mathrm{o}(1)\bigr).
  $$
- **Mathematical note**: Assumption 2.1 requires positive lag-$0$ error variance $\sigma_\varepsilon^2 = \rho(0) > 0$ and algebraic autocovariance decay $\rho(|h|) = \mathrm{O}(|h|^{-2-\delta})$, which allows over-differenced short-range-dependent stationary processes whose spectral density $f(\omega) = \sum_{h \in \mathbb{Z}} \rho(h) e^{\mathrm{i} h \omega}$ vanishes at $\omega = 0$ while remaining strictly positive on $(0, \pi)$. Theorem 3.1 (line 517) explicitly assumes $f(0) > 0$, whereas Lemma A.3 omits $f(0) > 0$ from its stated hypotheses. When $f(0) = 0$ and $f(\mathsf{x}_j) > 0$ at the interior grid points $\mathsf{x}_j \in (0, \pi)$, the left-hand side is strictly positive for every $n \ge 2$, whereas the right-hand side $\frac{f(0)}{\pi \nu}(1 + r_n) = 0$ vanishes identically for every sequence $r_n \to 0$. In the proof of Lemma A.3 (lines 1675–1695), dominated convergence gives $\int_{a_n}^{b_n} f(\nu^{-1} w)(1 + w \psi(\nu^{-1} w))^{-2}\,\mathrm{d}w \to f(0)$ additively, which converts to $f(0)(1 + \mathrm{o}(1))$ when $f(0) > 0$.
- **Lean counterexample**: `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_unguarded_counterexample` in `Papers/arxiv_2609_06727/Errata.lean` constructs the product fair-coin probability space $(\Omega, \mathcal{F}, P)$ carrying the first-differenced Rademacher error process $\varepsilon_t(\omega) = r_t(\omega_1) - r_{t-1}(\omega_1)$ (with $\rho(0) = 2 > 0$, $\rho(\pm 1) = -1$, and $\rho(h) = 0$ for $|h| \ge 2$, hence $f(\omega) = 2(1 - \cos\omega) = s(\omega)$ and $f(0) = 0$), independent i.i.d. Rademacher-scaled trend innovations $\gamma_{n,t}$ of variance $\sigma_\gamma^2(1/2, n)$, $\beta = 0$, and $\nu_n = \sqrt{n}$, and verifies that all stated hypotheses of Lemma A.3 hold jointly while the normalized variance sum is strictly positive for all $n \ge 2$ and admits no remainder $r_n \to 0$ satisfying the multiplicative equality.
- **Sharp amended formulations**: `Papers/arxiv_2609_06727/Errata.lean` establishes both natural formulations directly on `AssumptionMain` and `spectralDensity`:
  1. `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_repaired_mul` (specializing `tendsto_boundary_var_sum_mul` and `tendsto_boundary_bias_sum` from `Papers/arxiv_2609_06727/RiemannAsymptotics.lean`): under `AssumptionMain` at $d = 1/2$ together with $f(0) > 0$ (matching Theorem 3.1), $\nu_n \to \infty$, and $\nu_n / n \to 0$, both multiplicative $(1 + \mathrm{o}(1))$ limits hold.
  2. `Papers.arxiv_2609_06727.lemma_boundary_scaled_sums_repaired_add` (specializing `tendsto_boundary_var_sum` and `tendsto_boundary_bias_sum`): under `AssumptionMain` at $d = 1/2$, $\nu_n \to \infty$, and $\nu_n / n \to 0$ alone (without assuming $f(0) > 0$), the rescaled variance sum $(\nu_n / n)\sum_{j=1}^n f(\mathsf{x}_j)/(1 + \nu_n s(\mathsf{x}_j)^{1/2})^2$ converges to $f(0)/\pi$ (i.e., $\frac{f(0)}{\pi \nu_n} + \mathrm{o}(\nu_n^{-1})$), which also suffices directly for the downstream risk bound Eq. (3.9) in Theorem 3.1.

---

### 2. Integer-Order Symbol Factor in the Proof of Lemma B.4

- **Source location**: Appendix B.1, proof of Lemma B.4 (`manu.tex`, lines 1978–1984, 1995–2000, and 2005–2012), citing P. Burman, *"Approximate singular values of the fractional difference and summation operators"*, *Linear Algebra and its Applications* 416(2):677–687, 2006 (Theorems 6(a) and 7(b), (d)).
- **Source display**: Writing $d = \ell + \beta$ with integer $\ell \ge 0$ and $0 < \beta \le 1$, lines 1980–1982 display the finite-rank matrix comparison target as
  $$
  (1 - \beta) s(p)^\beta I + \beta s(p)^{\beta - 1} T_n(s)^{\ell + 1},
  $$
  and lines 2007–2011 display the corresponding scalar eigenvalue evaluation at $p = \mathsf{x}_{n+1-j} \in (0, \pi)$ as
  $$
  (1 - \beta) s(p)^\beta + \beta s(p)^{\beta - 1} s(p)^{\ell + 1} = s(p)^d.
  $$
- **Mathematical note**: In Burman (2006, Theorems 6(a) and 7(b), (d)), the fractional comparison for order $\beta \in (0, 1]$ yields $(1 - \beta) s(p)^\beta I + \beta s(p)^{\beta - 1} T_n(s)$, and composing with the $\ell$-fold integer difference operator multiplies *both* terms by $T_n(s)^\ell$ up to a symmetric perturbation of rank at most $2\ell$, producing $(1 - \beta) s(p)^\beta T_n(s)^\ell + \beta s(p)^{\beta - 1} T_n(s)^{\ell + 1}$. In the displayed expressions at lines 1980, 1996, and 2007, the factor $T_n(s)^\ell$ (and its eigenvalue $s(p)^\ell$) on the first term was replaced by $I$ (and $1$), which agrees when $\ell = 0$ ($0 < d \le 1$) but differs when $\ell \ge 1$ and $s(p) \ne 1$. The statement and conclusion of Lemma B.4 (lines 1934–1960) are unaffected once $T_n(s)^\ell$ and $s(p)^\ell$ are retained on the first term.
- **Counterexample and formalization**:
  1. `Papers.arxiv_2609_06727.trace_approx_proof_display_counterexample` in `Papers/arxiv_2609_06727/Errata.lean`: for $\ell = 1$, $\beta = 1/2$, $d = 3/2 = \ell + \beta$, and $p = \pi/2 \in (0, \pi)$ (where $s(\pi/2) = 2$), proves $(1 - \beta) s(p)^\beta + \beta s(p)^{\beta - 1} s(p)^{\ell + 1} \ne s(p)^d$ (specifically $\frac{3}{2}\sqrt{2} \ne 2\sqrt{2}$).
  2. `Papers.arxiv_2609_06727.trace_approx_proof_display_repaired` in `Papers/arxiv_2609_06727/Errata.lean`: proves that for all $\ell \in \mathbb{N}$, $\beta \in \mathbb{R}$, and $p \in (0, \pi)$,
     $$
     (1 - \beta) s(p)^\beta s(p)^\ell + \beta s(p)^{\beta - 1} s(p)^{\ell + 1} = s(p)^{\ell + \beta}.
     $$

## Source & Attribution

- **Title**: *Phase transitions and approximations of mean squared error for state-space models with fractional differencing*
- **Author(s)**: Prabir Burman, Xiucai Ding, Robert H. Shumway
- **Copyright**: Copyright © 2026 Prabir Burman, Xiucai Ding, Robert H. Shumway (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06727 (`arXiv:2609.06727v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized statements and proofs in `Papers.arxiv_2609_06727` compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved open-conjecture hypotheses.

- **Formalized coverage**: All mathematical definitions, operator identities, optimization and Mallows parameter-selection properties, probabilistic and spectral regularity results, Riemann-sum asymptotics, Toeplitz/Hankel/sine-quadrature norm bounds, radial Parseval and finite-rank fractional comparisons, bounded-variation trace approximations, uniform finite-sample error bounds, bias-variance asymptotics, all three regimes of Theorem 3.1, balanced optimal and logarithmic consistency rates (`d > 1/2`, `d = 1/2`), subcritical inconsistency (`0 < d < 1/2`), and Remark 3.6 weighted MSE equivalence across Sections 2–4 and Appendices A–B of `manu.tex` (`arXiv:2609.06727v1`).
- **Non-theorem computational boundary**: Section 5 (Figures `phase_transition_mse.pdf` and `selection_plugin_mse.pdf`) reports Monte Carlo simulation experiments and empirical plots rather than mathematical theorem claims and lies outside the formalization scope.

## Canonical Upstream Carriers Reused

Built over `Mathlib`, `TauCeti`, and `PaperLib` canonical carriers:
- `ProbabilityTheory.IsWeaklyStationary`, `ProbabilityTheory.autocovariance`, and `ProbabilityTheory.IsWhiteNoise` (`PaperLib.Statistics.TimeSeries.{Autocovariance,WhiteNoise}`).
- `DiscreteFractional.cesaroKernel` and `DiscreteFractional.cesaroFracSum` (`PaperLib.Analysis.DiscreteFractional.{CaputoDifference,CesaroKernel}`), plus `Ring.choose` (`Mathlib.RingTheory.Binomial`).
- `Matrix.realToeplitzSymbol`, `Matrix.trigPoly`, `Matrix.exchangeMatrix`, `Matrix.dstOneMatrix`, `Matrix.poissonTridiag`, `Matrix.nuclearNorm`, `Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}`, `Matrix.IsHermitian.eigenvalues₀_le_of_rank_sub_le` (`PaperLib.Analysis.Matrix.{ToeplitzSymbol,HermitianInverse,NuclearNorm}`, `PaperLib.Analysis.SignRegularity.Basic`, `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`, `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `Mathlib.Analysis.Matrix.PosDef`).
- `ProbabilityTheory.beta`, `TauCeti.integral_rpow_mul_one_add_rpow`, and `BoundedVariationOn` (`Mathlib.Probability.Distributions.Beta`, `TauCeti.Analysis.SpecialFunctions.Beta`, `Mathlib.Topology.EMetricSpace.BoundedVariation`, `PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring`).

## Module Map

All modules reside strictly inside `namespace Papers.arxiv_2609_06727`:

| Module | Contents & Source References |
|:--- |:--- |
| [Papers/arxiv_2609_06727.lean](Papers/arxiv_2609_06727/) | Top-level module re-exporting all 12 submodules |
| [Defs.lean](Papers/arxiv_2609_06727/Defs.lean) | Core definitions: `fracOp`, `fracMatrix`, `Smat`, `Sbar`, `hatMatrix`, `penalizedObj`, `wlsEstimator`, `AssumptionMain`, `spectralDensity`, `sigmaGammaSq`, `mseAvg`, `biasSqAvg`, `varAvg`, `refinedApprox`, `mallowsCriterion`, `localLinearObj` |
| [Operators.lean](Papers/arxiv_2609_06727/Operators.lean) | Semigroup/inverse laws (Eqs. (2.2)–(2.3)), penalized LS & WLS minimizers, `mu1Term` annihilation, low-rank resolvent bounds, `weightedMSE_bounds_of_posDef`, Mallows & local-linear minimizer existence |
| [StochasticModel.lean](Papers/arxiv_2609_06727/StochasticModel.lean) | Algebraic autocovariance summability, `C¹` and bounded-variation spectral density `f`, Toeplitz covariance `T_n(f)`, `condExp` bias-variance orthogonality, exact trace formulas, `σ_γ²` asymptotics, and joint `MA(1)` witness |
| [RiemannAsymptotics.lean](Papers/arxiv_2609_06727/RiemannAsymptotics.lean) | Bounded-variation Riemann-sum error bounds, Lemma A.2 (`lemma_general_scaled_sum`), Beta integrals for `c₁, c₂`, Lemma A.3 (`lemma_boundary_scaled_sums`, repaired & additive), and subcritical positive lower bounds |
| [ToeplitzApprox.lean](Papers/arxiv_2609_06727/ToeplitzApprox.lean) | Lemmas B.1–B.3 (`lem_aux_toeplitz`): DST orthogonal basis, Toeplitz–Hankel–sine decomposition, operator-norm and Hankel trace-norm bounds (`O(1)`) |
| [RadialParseval.lean](Papers/arxiv_2609_06727/RadialParseval.lean) | Radial Parseval inequality proving `(S_{-γ})ᵀ S_{-γ} ≤ T_n(s^γ)` in the Loewner order for `γ ≥ 0` |
| [FractionalComparison.lean](Papers/arxiv_2609_06727/FractionalComparison.lean) | Concavity tangent bounds and uniform finite-rank Loewner upper/lower comparisons of `(S_{-d})ᵀ S_{-d}` against polynomials/rational functions of `poissonTridiag` |
| [TraceApprox.lean](Papers/arxiv_2609_06727/TraceApprox.lean) | Bounded-variation Jordan decomposition on `[0, π]` and Lemma B.4 (`thm_aux_trace_approx`) uniform trace approximations |
| [TechnicalTrace.lean](Papers/arxiv_2609_06727/TechnicalTrace.lean) | Nuclear-norm rank bounds and Theorem A.1 (`thm_maintechinicaltheorem`) uniform variance and bias spectral-sum bounds |
| [MainProp.lean](Papers/arxiv_2609_06727/MainProp.lean) | Proposition 3.4 (`propo_mainprop`) asymptotic bias and variance approximations across `d > 1/2`, `d = 1/2`, and `0 < d < 1/2` |
| [MainResults.lean](Papers/arxiv_2609_06727/MainResults.lean) | Theorem 3.1 (`thm_mainthm`, all three regimes), optimal balanced rate (`d > 1/2`), model-penalty `O(log log n / log n)` consistency (`d = 1/2`), subcritical inconsistency (`0 < d < 1/2`), Remark 3.6 spectral bounds & weighted MSE equivalence, and three-regime joint `MA(1)` non-vacuity witnesses |
| [Errata.lean](Papers/arxiv_2609_06727/Errata.lean) | Machine-checked counterexamples and sharp amended formulations for Appendix A (Lemma A.3) and Appendix B.1 (Lemma B.4) |
