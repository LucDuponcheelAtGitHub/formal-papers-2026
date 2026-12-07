# Sharp Adaptive Nonparametric Testing for Constant Volatility (`arXiv:2604.25668`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johannes Brutsche and Lukas Riepl, *"Sharp adaptive nonparametric testing for constant volatility"* (`arXiv:2604.25668`, staged 2026-04-28 source `Volatility_testing.tex`), under namespace `Papers.arxiv_2604_25668` via entry module `Papers/arxiv_2604_25668.lean`.

## Formalization Notes

Source preprint: Johannes Brutsche and Lukas Riepl, *"Sharp adaptive nonparametric testing for constant volatility"*, `arXiv:2604.25668` (staged 2026-04-28 source `Volatility_testing.tex`).

### 1. Missing upper-bound and interval-width dependence in Lemmas 4.1–4.2

- **Location**: `Volatility_testing.tex`, Section 4, Lemma 4.1 (lines 444–448) and Lemma 4.2 (lines 452–458).
- **Source statement**:
  - Lemma 4.1 states that for `f ∈ \mathcal{H}(β, L)` (`β, L > 0`) and `x^* = argmax_{x ∈ [-a, a]} |f(x)|`, there exists `c = c(β, L) > 0` such that `|f(x)| ≥ (1/2) |f(x^*)|` on a closed interval `I(f) ⊂ [-a, a]` with Lebesgue measure `λ(I(f)) ≥ c |f(x^*)|^{1/β}`.
  - Lemma 4.2 assumes `|f_n(x^*)| = sup_{t ∈ [-a, a]} |f_n(t)| = ρ_n ≤ 1` and states that there exists `c = c(β, L) > 0` (continuous in `(β, L)` and independent of `a`) such that `|f_n(x)| ≥ (1/2) ρ_n` on `[-a, a] ∩ [x^* - c ρ_n^{1/β}, x^* + c ρ_n^{1/β}]`.
- **Note**:
  1. In Lemma 4.1, without an upper bound `M` on `|f(x^*)|` and `a`-dependence in `c`, a constant function `f ≡ M` with `M > (2 a / c)^β` lies in `\mathcal{H}(β, L)` with `0 ∈ [-a, a]` as maximizer, while any subinterval `I(f) ⊆ [-a, a]` has length at most `2a < c |f(0)|^{1/β}`.
  2. Even under `|f(x^*)| ≤ 1`, `c` in Lemma 4.1 must depend on `a`: taking `a = min 1 (c / 4)` and `f ≡ 1` gives `|f(0)| = 1` and maximum subinterval length `2a < c`.
  3. In Lemma 4.2, `c` must likewise depend on `a` when `β > 1`: for any `c > 0`, taking `a = min 1 (c / 4)`, `f(x) = x / a`, and `x^* = a` satisfies `f ∈ \mathcal{H}(β, L)` (since `⌈β⌉ - 1 ≥ 1`, so the `(⌈β⌉ - 1)`-th derivative of `f` is constant and thus `L`-Hölder for every `L`), `|f(a)| = sup_{[-a, a]} |f| = 1 ≤ 1`, and `0 ∈ [-a, a] ∩ [a - c, a + c]`, yet `|f(0)| = 0 < (1/2) |f(a)|`.
- **Lean verification and resolution**:
  - `Papers.arxiv_2604_25668.erratum_rohde1_unguarded`, `Papers.arxiv_2604_25668.erratum_rohde1_a_dependence`, and `Papers.arxiv_2604_25668.erratum_rohde2_a_dependence` in `Papers/arxiv_2604_25668/Errata.lean` construct these explicit counterexamples.
  - In `Papers/arxiv_2604_25668/HolderBounds.lean`, `rohde1` / `rohde1_unit` and `rohde2` / `rohde2_unit` include the `a`-dependent constants `rohdeIntervalConst a M β L` and `rohdeLowerWidthConst a β L := rohdeIntervalConst a 1 β L` (verified continuous in `(β, L)` on `(0, ∞)^2` for fixed `a > 0`), without adding any unassumed `0 < |f(x^*)|` hypothesis (`erratum_rohde1_repaired_on_const` checks `rohde1_of_holderClass` on constants). In Theorems 3.4–3.5 (`UpperBoundSignal.lean`), the uniform supremum bound `M` follows from Lemma 4.5 (`holder_density_sup_le_rect`).

### 2. Missing uniform positive lower bound on `(b_n)` in Lemma 3.2

- **Location**: `Volatility_testing.tex`, Section 3.2, Lemma 3.2 (lines 386–388; proof in Section 4.2, lines 640–650).
- **Source statement**: For `β ≤ 1` and `(b_n)_{n ∈ \mathbb{N}}` a *bounded sequence*, there exists `n_0 ∈ \mathbb{N}` such that `(σ_{n,j}^{b_n})^2 / ‖σ_{n,j}^{b_n}‖_{L^2}^2 ∈ \mathcal{H}(β, L)` for all `n ≥ n_0`.
- **Note**: In the bandwidth definition `h_n^b = (c_*/L)^{1/β} (\log(n) / (b n))^{1/(2β+1)}` (Equation (3.4), line 377), `b_n` appears in the denominator; the proof on lines 648–649 requires `(h_n^{b_n})^β \sqrt{\log n} → 0` and `(h_n^{b_n})^β ε_n^{-1} → 0`. Mere boundedness (e.g. `0 < b_n ≤ B`) is insufficient because `b_n` can decay to `0`: for `β = 1`, `L = 1`, `ε_n = (\log(n + 2))^{-1/4}`, and `b_n = c_*(1,1)^3 (\log(n) / n) / (1/10)^3` (`n ≥ 2`, `b_0 = b_1 = 1`), `(b_n)` is positive and bounded with `b_n → 0`, while `h_n^{b_n} = 1/10` remains constant. Consequently `‖σ_{n,j}^{b_n}‖_{L^2}^2 ≤ 2041 / 2000`, whereas between `t_{n,j}` and `t_{n,j} - 1/10` the difference `(σ_{n,j}^{b_n})^2(t_{n,j}) - (σ_{n,j}^{b_n})^2(t_{n,j} - 1/10) = 2a + a^2` with `a = (1 - ε_n)/20 → 1/20` yields Hölder ratio at least `(0.102395) / (1.0205 · 0.1) > 1 = L` for all large `n`, both at `t = 1/2` and at the packed grid center `t_{n,0}^{b_n} ∈ [1/4, 3/4]`.
- **Lean verification and resolution**:
  - `Papers.arxiv_2604_25668.erratum_hypotheses_holder_without_lower_bound` and `Papers.arxiv_2604_25668.erratum_hypotheses_holder_center_without_lower_bound` in `Papers/arxiv_2604_25668/Errata.lean` prove this failure for all sufficiently large `n`.
  - In `Papers/arxiv_2604_25668/LowerBoundHypotheses.lean`, `hypotheses_holder`, `hypotheses_holder_on`, and `hypotheses_holder_center` assume a uniform positive lower bound `0 < b_min ≤ b n` (satisfied in Theorem 3.1 because Lemma 3.3 produces `b_n → 1`).

### 3. Non-differentiability of `F(x, y, z)` in the proof of Lemma 3.3

- **Location**: `Volatility_testing.tex`, Section 4.2, proof of Lemma 3.3 (lines 661–672).
- **Source proof**: Sets `(x, y, z) = (h_n^1, ε_n (h_n^1)^β, b)` in the 3-variable map `F(x, y, z)` (lines 665–667) and applies the implicit function theorem at `(0, 0, 1)`.
- **Note**: For `0 < β < 1` and `L > 0`, `F(x, y, z)` contains the fractional powers `x^β`, `x^{1+β}`, and `x^{2β+1}`. Near `x = 0`, the leading `(L/4) x^β` term makes `x ↦ F(x, 0, 1)` have right difference quotient `(F(x, 0, 1) - F(0, 0, 1)) / x → +∞` as `x → 0⁺`, so `F` is not differentiable at `(0, 0, 1)`. (Line 671 also omits squares under the norm `\sqrt{h_n^1 + ε_n (h_n^1)^β}`, which likewise does not reflect the `(h_n^1)^β` coordinate needed for `C^1` regularity.)
- **Lean verification and resolution**:
  - `Papers.arxiv_2604_25668.erratum_paperImplicitF_not_differentiableAt` in `Papers/arxiv_2604_25668/Errata.lean` proves `¬ DifferentiableAt ℝ (fun x ↦ paperImplicitF β L intPsi normSqPsi x 0 1) 0` for all `0 < β < 1` and `L > 0`.
  - In `Papers/arxiv_2604_25668/LowerBoundHypotheses.lean`, replacing `(x, y, z)` with the smooth 4-variable map `lowerIFTMap β L ((x, u, y), z)`—where `u` represents `(h_n^1)^β` separately from `x = h_n^1`, and `x^{2β+1}` is written `x * u^2`—makes `lowerIFTMap` strictly differentiable at `((0, 0, 0), 1)` with invertible `z`-derivative `-β / (2β + 1)`. Evaluating at `(h_n^1, (h_n^1)^β, ε_n (h_n^1)^β)` recovers `b_sol n → 1` and `log n * |b_sol n - 1| → 0` in `hypotheses_solution`.

### 4. Minor typographical discrepancies in the source text

1. **Kernel condition in Theorem 2.1 (Section 2, line 271)**: States `1 = ψ(0) ≥ ψ(x)` for `x ≠ 1` rather than for all `x ∈ ℝ` (or `x ≠ 0`). Because `ψ` is Hölder continuous and supported in `[-1, 1]`, continuity from the right forces `ψ(1) = 0 ≤ 1`; `thm_tightness_paper` in `Papers/arxiv_2604_25668/Calibration.lean` verifies the theorem directly under the literal `x ≠ 1` phrasing.
2. **Sign in lower-bound proof (`Volatility_testing.tex`, Section 4.2, line 715)**: Writes `d_J(σ_{n,j}^{b_n}, H_0) ≥ (1 + ε_n) c_* ρ_n`, whereas Theorem 3.1 (Section 3.2, line 360) and Equation (3.6) (Section 3.2, line 397) use `(1 - ε_n) c_* ρ_n`.
3. **Scaling and grid offset for `β > 1` (Section 4.2, lines 764, 767)**: Line 764 prints `h_n = (4^{β/(2β+1)} c / L)^β (log(n)/n)^{1/(2β+1)}` instead of outer exponent `1 / β` (as used on line 776, `(h_n)^β = 4^{β/(2β+1)} c ρ_n / L`, and line 788), and line 767 prints `h_n^b` in `N_n` and omits the interval left endpoint `J_1 +` in `t_{n,j}` (which is assumed when claiming `J_1 + h_n ≤ t_{n,j} ≤ J_2 - h_n` on line 768). The formalization in `Papers/arxiv_2604_25668/LowerBound.lean` uses `(A / L)^{1/β}` and centers shifted by `J_1`.

## Source & Attribution

- **Title**: *Sharp adaptive nonparametric testing for constant volatility*
- **Author(s)**: Johannes Brutsche, Lukas Riepl
- **Copyright**: Copyright © 2026 Johannes Brutsche, Lukas Riepl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25668 (`arXiv:2604.25668v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers every formalizable definition, construction, intermediate lemma, remark, and theorem of `Volatility_testing.tex` (Sections 2–4):
  - **Model & stochastic realization**: Discrete observation measure `obsMeasure z₀ σ n`, continuous-time Wiener-integral realization `dZ_t = σ(t) dW_t` (`hasLaw_discreteGrid_wienerIntegral`), chi-squared laws of standardized increments and `estConstVarSq`, null scale/shift invariance, and likelihood ratios `likRatio`.
  - **Calibration & level control (Theorem 2.1, Remark 2.2, Lemma 4.4)**: Laurent–Massart weighted chi-squared Bernstein tail bound (`bernstein_chi_squared`), sub-gamma process bounds `(i)` and `(ii)`, bounded-variation capacity bound `(iii)` (`exists_capacity_bound`), tightness of `Ψ_n^1` and `Ψ_n^2` (`thm_tightness`, `thm_tightness_paper`), boundedness of quantiles (`critValue_bdd`), detection-region equivalence (`multiscaleTest_eq_one_iff_detectionRegion_nonempty`), and non-asymptotic level control (`multiscaleTest_level_le`).
  - **Hölder bounds & optimal recovery kernel (Section 3.2, Lemmas 4.1–4.2, 4.5)**: Smoothness classes `HolderClass` and `HolderClassOn`, forward-difference derivative interpolation (`deriv_interpolation_Icc`), uniform supremum bound on Hölder densities (`holder_density_sup_le`, `holder_density_sup_le_rect`), optimal recovery kernel `optKernel` (`isMinOn_realL2Sq_optKernel`, smooth approximants `exists_smooth_holderKernel`), and Rohde's interval lemmas (`rohde1`, `rohde2`).
  - **Minimax lower bound (Theorem 3.1, Lemmas 3.2–3.3)**: Localized alternatives `lowerHypSigma` (`hypotheses_holder`), smooth 4-variable implicit function construction (`hypotheses_solution`), Brutsche–Rohde Proposition 8.1 (`brutsche_rohde_prop8_1`), sharp minimax constant `optConst β L` for `0 < β ≤ 1`, rate optimality for `β > 1` (`thm_lower_bound_uniform`, `thm_lower_bound`, `thm_lower_bound_limsup`), and joint non-vacuity check (`exists_lowerBound_alternative`).
  - **Minimax upper bound & sharp adaptivity (Theorems 3.4–3.5)**: Change-of-measure decomposition (`upper_change_of_measure`), uniform error tightness (`upperErrTerm_tail_uniform`), deterministic signal excess bounds (`upperSignalTerm_sub_corrTerm_tendsto_sharp`, `upperSignalTerm_sub_corrTerm_tendsto_general`), smooth `ContDiffBump` witness (`exists_upperBound_alternative_uniform`), uniform rate-adaptivity over compact rectangles `[β₁, β₂] × [L₁, L₂]` (`thm_adaptivity_rate`), sharp adaptivity in `L ∈ [L₁, L₂]` for `0 < β ≤ 1` (`thm_adaptivity_sharp`), and Theorems 3.4 (`thm_upper_bound`, `thm_upper_bound_sharp`).
- **Source discrepancies**: Substantive statement/proof discrepancies and minor typographical slips in `Volatility_testing.tex` are documented in `## Formalization Notes` with Lean-verified counterexamples in `Papers/arxiv_2604_25668/Errata.lean`.

## Module Map

| Module | Contents | Main Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Core observation model, test statistics, Hölder classes, minimax rates | `obsMeasure`, `IsValidVolatility`, `localStat`, `multiscaleStat`, `critValue`, `multiscaleTest`, `detectionRegion`, `IsAdmissibleKernel`, `devDist`, `HolderClass`, `HolderClassOn`, `optKernel`, `rateSeq`, `optConst`, `lowerHypSigma` |
| `ModelLaw.lean` | Wiener realization, chi-squared laws, invariance, likelihood ratios | `hasLaw_discreteGrid_wienerIntegral`, `hasLaw_estConstVarSq_const`, `obsMeasure_map_multiscaleStat_const`, `likRatio`, `obsMeasure_eq_withDensity_likRatio` |
| `KernelAnalysis.lean` | Optimal recovery kernel, `Λ_n` bounds, measurability, capacity bound `(iii)` | `isMinOn_realL2Sq_optKernel`, `exists_smooth_holderKernel`, `bigLambdaSq_ge_mul_h`, `measurable_multiscaleStat`, `exists_capacity_bound`, `abs_bigLambdaSq_optKernel_sub_le` |
| `HolderBounds.lean` | Derivative interpolation, Lemma 4.5 density sup bound, Rohde's lemmas | `deriv_interpolation_Icc`, `holder_density_sup_le`, `rohde2`, `rohde1`, `rohde1_unit` |
| `Calibration.lean` | Laurent–Massart inequality, chaining tightness, Theorem 2.1, level bound | `bernstein_chi_squared`, `isTightMeasureSet_multiscaleDriftDiff`, `isTightMeasureSet_multiscaleStatKnown`, `thm_tightness`, `thm_tightness_paper`, `critValue_bdd`, `multiscaleTest_level_le` |
| `LowerBoundHypotheses.lean` | Localized alternatives & 4-variable IFT rate (Lemmas 3.2–3.3) | `lowerIFTMap`, `hypotheses_holder`, `hypotheses_holder_on`, `hypotheses_holder_center`, `hypotheses_solution` |
| `LowerBound.lean` | Brutsche–Rohde Prop. 8.1 and minimax lower bound (Theorem 3.1) | `brutsche_rohde_prop8_1`, `thm_lower_bound_uniform`, `thm_lower_bound`, `thm_lower_bound_limsup`, `exists_lowerBound_alternative` |
| `UpperBoundError.lean` | Change of measure and uniform stochastic remainder tightness | `upperSignalTerm`, `upperErrTerm`, `upper_change_of_measure`, `holder_density_sup_le_rect`, `upperErrTerm_tail_uniform` |
| `UpperBoundSignal.lean` | Deterministic signal excess for sharp (`β ≤ 1`) and general (`β > 0`) cases | `rateSeq_pos`, `rateSeq_tendsto_zero`, `rateSeq_mono_beta`, `upperSignalTerm_sub_corrTerm_tendsto_sharp`, `upperSignalTerm_sub_corrTerm_tendsto_general` |
| `UpperBound.lean` | Nonemptiness witnesses, Theorems 3.4 (upper bound) & 3.5 (adaptivity) | `exists_upperBound_alternative_uniform`, `thm_adaptivity_rate`, `thm_adaptivity_sharp`, `thm_upper_bound`, `thm_upper_bound_sharp` |
| `Errata.lean` | Counterexamples to Lemma 3.2, Lemmas 4.1–4.2, and `F(x, y, z)` differentiability | `erratum_rohde1_unguarded`, `erratum_rohde1_a_dependence`, `erratum_rohde2_a_dependence`, `erratum_hypotheses_holder_without_lower_bound`, `erratum_hypotheses_holder_center_without_lower_bound`, `erratum_paperImplicitF_not_differentiableAt` |
