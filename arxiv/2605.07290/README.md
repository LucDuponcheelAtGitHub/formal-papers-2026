# A Revisit via Slicing Method on a Quadratic Semilinear Wave Equation in Two Space Dimensions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.07290v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture
hypotheses.

## Formalization Notes

1. **Section 1 heat-like vs. wave-like exponent comparison (`Japan-Spain_KTW_arxiv_revised.tex`, lines 142 and 162–165, `arXiv:2605.07290v2`)**
   - **Source text**: Under the standing range $1 < p < p_S(2) = \frac{3 + \sqrt{17}}{2} \approx 3.56155$, Section 1 notes after Eq. (1.3) and Eq. (1.4) that
     $$\frac{p - 1}{3 - p} < \frac{p(p - 1)}{\gamma(2, p)} \Longleftrightarrow 1 < p < 2.$$
   - **Note**: In Eq. (1.3), the heat-like lifespan exponent $(p - 1) / (3 - p)$ is considered in the regime $1 < p < 2$ (where $3 - p > 0$), whereas $p_S(2) > 3$. Within the broader ambient interval $(1, p_S(2))$, the denominator $3 - p$ vanishes at $p = 3$ and becomes negative on $(3, p_S(2))$, while $\gamma(2, p) > 0$ throughout $(1, p_S(2))$. Consequently, for $3 < p < p_S(2)$ one has $(p - 1) / (3 - p) < 0 < p(p - 1) / \gamma(2, p)$, so the left-hand inequality also holds on $(3, p_S(2))$ rather than exclusively on $(1, 2)$.
   - **Formalization**: `Papers.arxiv_2605_07290.strauss_heat_lt_wave_iff` proves the equivalence $(p - 1)/(3 - p) < p(p - 1)/\gamma(2, p) \leftrightarrow p < 2$ under the explicit domain restriction `1 < p` and `p < 3`; `Papers.arxiv_2605_07290.strauss_heat_lt_wave_iff_of_lt_straussExponent2D` characterizes the inequality across `(1, p_S(2)) \ {3}` as `p < 2 ∨ 3 < p`; and `Papers.arxiv_2605_07290.strauss_heat_lt_wave_counterexample` exhibits the concrete point $p = 7 / 2 \in (3, p_S(2))$, where $3 - p = -1 / 2 \neq 0$, $\gamma(2, 7 / 2) = 1 / 8 \neq 0$, and $(p - 1)/(3 - p) = -5 < 70 = p(p - 1)/\gamma(2, p)$ with $\neg(p < 2)$. This introductory exponent comparison is purely motivational and does not affect Section 2 or Theorem 2.1 ($p = 2$).

## Source & Attribution

- **Title**: *A revisit via slicing method on a quadratic semilinear wave equation in two space dimensions*
- **Author(s)**: Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa
- **Copyright**: Copyright © 2026 Masakazu Kato, Hiroyuki Takamura, Kyouhei Wakasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07290 (`arXiv:2605.07290v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, remarks, and theorems of `arXiv:2605.07290v2`
for the two-dimensional quadratic semilinear wave initial value problem

$$\partial_t^2 u - \Delta_x u = u^2 \quad \text{in } \mathbb{R}^2 \times (0, T), \qquad u(x, 0) = \varepsilon f(x), \quad \partial_t u(x, 0) = \varepsilon g(x),$$

stated on `EuclideanSpace ℝ (Fin 2)` using the Euclidean Laplacian `Δ` (`Laplacian.laplacian`),
origin-centered spherical means (`TauCeti.sphericalMean`), and the two-dimensional Poisson and
Duhamel wave operators (`PlanarWave.wavePoisson2D`, `PlanarWave.waveDuhamel2D`):

- **Section 1 (`Papers/arxiv_2605_07290/Defs.lean`)**: classical `C^2(\mathbb{R}^2 \times [0, T))`
  solutions (`IsQuadraticWaveSol`), the `ℝ≥0∞`-valued lifespan `T(\varepsilon) \in [0, \infty]`
  (`lifespan`, `le_lifespan_of_isQuadraticWaveSol`, `lifespan_le_of_forall_not_exists`,
  `lifespan_zero`), the two-dimensional Strauss polynomial
  `\gamma(2, p) = 1 + \frac{3}{2}p - \frac{1}{2}p^2` and critical exponent
  `p_S(2) = \frac{3 + \sqrt{17}}{2}` (`straussGamma`, `straussExponent2D`,
  `straussGamma_straussExponent2D`, `straussGamma_two`), the heat-like vs. wave-like exponent
  comparison (`strauss_heat_lt_wave_iff`, `strauss_heat_lt_wave_iff_of_lt_straussExponent2D`,
  `strauss_heat_lt_wave_counterexample`; see `## Formalization Notes` for the implicit $p < 3$ denominator
  restriction relative to $1 < p < p_S(2)$), and the lifespan scale `a(\varepsilon) > 0` uniquely
  solving `a^2 \varepsilon^2 \log(1 + a) = 1` (`existsUnique_lifespanScale`, `lifespanScale`,
  `lifespanScale_strictAntiOn`, `tendsto_lifespanScale_atTop`).
- **Section 2 Preliminaries & Slicing Frame (`Papers/arxiv_2605_07290/FrameAndLinear.lean`)**:
  finite propagation speed outside `\|x\| \le t + k` (`isQuadraticWaveSol_eq_zero_of_lt`),
  equivalence with the Duhamel integral equation `u = \varepsilon u^0 + L(u^2)`
  (`isQuadraticWaveSol_integral_eq`), Lemma 2.1 (`agemi_sphericalMean_ineq`), Lemma 2.2
  (`linear_wave_estimate_of_support`), the free-wave spherical mean lower bound
  `\widetilde{u^0}(r, t) \ge B / (\sqrt{t + r}\sqrt{t - r})` when `\int_{\mathbb{R}^2} g > 0`
  (`exists_linear_lower_bound`), and the sliced characteristic iteration frame on `\Sigma_j`
  (`slicing_frame_ineq`).
- **Section 2 Slicing Iteration (`Papers/arxiv_2605_07290/SlicingIteration.lean`)**: the first
  logarithmic iteration step on `\Sigma_1` via integration by parts
  (`integral_sub_div_eq_integral_log`, `first_step_estimate`), the inductive slicing upgrade from
  `\Sigma_j` to `\Sigma_{j+1}` (`inductive_step_single`, `inductive_step_estimate`), the d'Alembert
  series bound `S_j \le 4` (`iterSeriesWeight_le_four`), and the doubly-exponential lower bound on
  the limiting domain `\Sigma_\infty` (`limit_domain_pow_estimate`, `limit_domain_estimate`).
- **Section 2 Main Theorem & Remarks (`Papers/arxiv_2605_07290/MainResults.lean`)**: Theorem 2.1
  (`main_theorem`), Remark 2.1 giving `T(\varepsilon) \le C a(\varepsilon)` in `ℝ≥0∞` with the same
  `\varepsilon_0` and `C` (`main_theorem_and_lifespan_upper_bound`, `lifespan_upper_bound`),
  Remark 2.3 showing absence of logarithmic loss and wave-like blow-up `T(\varepsilon) \le C \varepsilon^{-1}`
  under a `(t - r)^{-3/2}` linear lower bound (`remark_zero_moment_first_step`,
  `remark_zero_moment_blowup`), and an explicit smooth compactly supported witness
  (`main_theorem_witness`).

All results depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
