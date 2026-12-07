# Formalization of `arXiv:2609.19222`: TV between Bernoulli products, up to constants

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov, *"TV between Bernoulli products, up to constants"*
(`arXiv:2609.19222v2`), proving matching two-sided total variation bounds between product
Bernoulli measures up to an absolute constant factor, together with the equivalent
one-dimensional Lévy subordinator integral representation.

## Formalization Notes

All main results of Gleb Smirnov, *"TV between Bernoulli products, up to constants"*
(`arXiv:2609.19222v2`, submitted `2026-09-22`, `main.tex`) are formalized faithfully under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor formalization
conventions are noted:

1. **Inclusion of $n = 0$ in Theorem 1**: Theorem 1 is stated in `main.tex` for $n \ge 1$.
   Both sides equal $0$ when $n = 0$ (since $\{0, 1\}^0$ is a singleton and the empty sum
   $G = 0$ vanishes identically), so `Papers.arxiv_2609_19222.tv_bernoulliProd_bounds` and
   `tv_bernoulliProd_bounds_real` are stated uniformly for all $n : \mathbb{N}$.
2. **Explicit numerical constants**: Where the paper proves the existence of an absolute constant
   $c > 0$ using asymptotic $O(\cdot)$ notation (Theorem 2 and Theorem 1), the formalization
   establishes the existential statements directly and also exports explicit rational witnesses
   ($c = 1/20$ in `one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli` and $c = 1/40$ in
   `one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd` and
   `tv_bernoulliProd_integral_equiv`).

## Source & Attribution

- **Title**: *TV between Bernoulli products, up to constants*
- **Author(s)**: Gleb Smirnov
- **Copyright**: Copyright © 2026 Gleb Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19222 (`arXiv:2609.19222v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized version**: `arXiv:2609.19222v2` (submitted `2026-09-22`, updated `2026-09-23`,
  compiled source `main.tex`).
- **Main results formalized**:
  1. **Theorem 1 (`tv_bernoulliProd_bounds` / `tv_bernoulliProd_bounds_real`)**: For every
     $n \ge 0$ and $p, q \in [0, 1]^n$,
     $$c\,\mathbb{E}\min\{1, \sqrt{G}\}
       \le d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q))
       \le \mathbb{E}\min\{1, \sqrt{G}\}$$
     with explicit absolute lower-bound constant $c = 1/40$
     (`one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd`) and sharp upper-bound
     constant $1$ (`tv_bernoulliProd_one_eq_abs_sub`, `integral_min_one_sqrt_one_eq_abs_sub` at
     $n = 1$).
  2. **Lévy density & Laplace transform (`integral_levyDensity_Ioi`,
     `integral_levyDensity_mul_exp_Ioi`)**: Normalization $\int_0^\infty w(t)\,dt = 1$ and
     Laplace transform $\int_0^\infty w(t)\,e^{-tu}\,dt = e^{-\sqrt{u}}$ ($u \ge 0$) for
     $w(t) = \frac{1}{2\sqrt{\pi}} t^{-3/2} e^{-1/(4t)}$ (Equations (1.1)–(1.2)).
  3. **One-dimensional integral equivalence (`tv_bernoulliProd_integral_equiv`)**: Two-sided
     constant-factor equivalence (Equation (1.3)) between
     $d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q))$ and
     $$\int_0^\infty w(t)\Bigl(1 - \prod_{i=1}^n \bigl(1 - \lambda_i + \lambda_i e^{-t a_i^2}\bigr)\Bigr)\,dt$$
     with explicit constants $c_1 = 1/40$ and $c_2 = (1 - e^{-1})^{-1}$.
  4. **Section 2 upper bound (`doubling_bounds`, `lecam_hellinger_bound`,
     `probTvDist_prod_bernoulliProd_eq_integral_condMirror`, `probTvDist_bernoulliProd_le`)**:
     Symmetrized doubling $d_{\mathrm{TV}} \le \widehat{d} \le 2\,d_{\mathrm{TV}}$ (Lemma 1),
     Le Cam's Bhattacharyya bound $d_{\mathrm{TV}}(\mu, \nu) \le \sqrt{1 - \mathrm{BC}(\mu, \nu)^2}$
     (Lemma 2), the CNOT/XOR coupling bijection $(x, y) \mapsto (x, x \oplus y)$, conditional
     mirror-pair decomposition $\widehat{d} = \mathbb{E}[\tau_D]$, and Bhattacharyya product
     envelope $\Delta_d$.
  5. **Section 3 lower bound (`abs_im_phaseCharacteristic_le_probTvDist`,
     `one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli`, `dephasing_lower_bound`)**:
     Oscillatory phase test function $f_t(x) = \exp(i t \sum_{i=1}^m \alpha_i z_i)$, imaginary-part
     bound $d_{\mathrm{TV}}(R^+, R^-) \ge |\Im\zeta|$ (Equation (3.1)), and the mirror-pair lower
     bound $d_{\mathrm{TV}}(R^+, R^-) \ge \frac{1}{20}\min\{1, (\sum_{i=1}^m \alpha_i^2)^{1/2}\}$
     (Theorem 2).

## Module Inventory

- [`Papers/arxiv_2609_19222.lean`](Papers/arxiv_2609_19222/): Top-level umbrella module
  exporting all paper definitions and theorems.
- [`Papers/arxiv_2609_19222/Defs.lean`](Papers/arxiv_2609_19222/Defs.lean): Core definitions
  (`disagreementProb`, `disagreementVec`, `mirrorBias`, `mirrorAmp`, `weightedDisagreementSum`,
  `mirrorBernoulliPlus`, `mirrorBernoulliMinus`, `condMirrorPlus`, `condMirrorMinus`,
  `condUpperEnvelope`, `levyDensity`, `levyIntegralScore`) and basic API lemmas.
- [`Papers/arxiv_2609_19222/UpperBound.lean`](Papers/arxiv_2609_19222/UpperBound.lean): Section 2
  symmetrized doubling (Lemma 1), Le Cam Bhattacharyya bound (Lemma 2), CNOT/XOR bijection,
  conditional mirror decomposition, and upper bound chain.
- [`Papers/arxiv_2609_19222/LowerBound.lean`](Papers/arxiv_2609_19222/LowerBound.lean): Section 3
  characteristic test function, imaginary-part TV bound, complex-logarithm estimates, and
  Theorem 2.
- [`Papers/arxiv_2609_19222/MainTheorem.lean`](Papers/arxiv_2609_19222/MainTheorem.lean): Section 4
  combination proof, Theorem 1, $n = 1$ sharpness, Lévy density Laplace transform, one-dimensional
  integral equivalence, and a non-degenerate $n = 2$ non-vacuity witness
  (`exists_bernoulliProd_tv_bounds_pos`).

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2609_19222` |
|:--- |:--- |
| Section 1 definitions ($\lambda_i$, $a_i$, $G$) | `disagreementProb`, `disagreementVec`, `mirrorAmp`, `weightedDisagreementSum` |
| Theorem 1 | `tv_bernoulliProd_bounds`, `tv_bernoulliProd_bounds_real`, `one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd` |
| Section 1 $n = 1$ sharpness remark | `tv_bernoulliProd_one_eq_abs_sub`, `integral_min_one_sqrt_one_eq_abs_sub` |
| Equations (1.1), (1.2) | `levyDensity`, `integral_levyDensity_Ioi`, `integral_levyDensity_mul_exp_Ioi` |
| Equation (1.3) | `levyIntegralScore`, `min_one_asymp_one_sub_exp`, `integral_one_sub_exp_sqrt_eq_levyIntegralScore`, `tv_bernoulliProd_integral_equiv` |
| Lemma 1 | `doubling_bounds` |
| Lemma 2 | `lecam_hellinger_bound` |
| Section 2 CNOT bijection & Equation (2.1) | `cnotMeasurableEquiv`, `probTvDist_prod_bernoulliProd_eq_map_cnot` |
| Equations (2.2), (2.3) | `condMirrorPlus`, `condMirrorMinus`, `probTvDist_prod_bernoulliProd_eq_integral_condMirror` |
| Equations (2.4), (2.5) | `condUpperEnvelope`, `hellingerAffinity_condMirror_eq`, `probTvDist_condMirror_le_condUpperEnvelope`, `condUpperEnvelope_le_min_one_sqrt`, `probTvDist_bernoulliProd_le` |
| Theorem 2 & Equation (3.1) | `phaseTestFun`, `phaseCharacteristic`, `abs_im_phaseCharacteristic_le_probTvDist`, `one_twentieth_min_one_sqrt_le_probTvDist_mirrorBernoulli`, `dephasing_lower_bound` |
| Section 4 (Proof of Theorem 1) | `probTvDist_condMirror_ge`, `one_fortieth_integral_min_one_sqrt_le_probTvDist_bernoulliProd`, `tv_bernoulliProd_bounds` |
