# On certain mapping properties of a weighted totally geodesic $k$-plane transform on the real hyperbolic space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pratyay Datta, Aniruddha Deshmukh, and Ashisha Kumar, *"On certain mapping properties of a weighted totally geodesic $k$-plane transform on the real hyperbolic space"* (`arXiv:2610.39502v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Source & Attribution

- **Title**: *On certain mapping properties of a weighted totally geodesic $k$-plane transform on the real hyperbolic space*
- **Author(s)**: Pratyay Datta, Aniruddha Deshmukh, Ashisha Kumar
- **Copyright**: Copyright © 2026 Pratyay Datta, Aniruddha Deshmukh, Ashisha Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.39502 (`arXiv:2610.39502v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Ambient real hyperbolic space of dimension $n = m + 1$ ($1 \le k \le m$, i.e. $1 \le k < n$) is formalized on `TauCeti.Mostow.HypSpace m` with its canonical Riemannian volume measure `riemannianVolume (𝓡 (m + 1)) (HypSpace m)`. Weighted Lebesgue spaces $L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$ and $L^r_{\nu_1, \nu_2}(\Xi_k(\mathbb{H}^n))$ and weighted Lorentz spaces $L^{p,1}_{\mu_1, \mu_2}(\mathbb{H}^n)$ are realized as `MeasureTheory.MemLp` and `MeasureTheory.MemLorentz` with respect to the weighted hyperbolic measures `hypWeightMeasure` and `xiKWeightMeasure`.

All definitions, lemmas, propositions, theorems, examples, and remarks in Sections 2–7 of `arXiv:2610.39502v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2610_39502`. Where a compiled source statement contains a mathematical discrepancy, we prove both a compiling counterexample to the printed claim and the sharp repaired theorem (documented in [Formalization Notes](#formalization-notes)). The three open problems posed in Section 8 (`\label{OpenQuestion1}`–`\label{OpenQuestion3}`, Questions 7–9: whether Theorem 5.6 holds at $\nu_1 = 0, p = (\mu_1 + n)/\alpha$; whether Theorem 7.3 extends to $(\mu_1 + \mu_2 + n + 1)/(\alpha + 1) < p < (\mu_1 + \mu_2 + n - 1)/(\alpha - 1)$; and the exact $L^p_{\mu_1, \mu_2} \to L^p_{\nu_1, \nu_2}$ operator norm of $R_\alpha$) remain open problems in the paper and are not claimed as theorems.

## Module Map

Root export: [`Papers/arxiv_2610_39502.lean`](Papers/arxiv_2610_39502/).

### Section 2: Hyperbolic Space, Totally Geodesic $k$-Planes, and Weighted Spaces
- `HyperbolicGeometry.lean`: unit sphere area `sphereArea`, hyperboloid and Poincaré ball models (`hypSpaceToHyperboloid`, `poincareBallHomeomorph`), geodesic polar integration (`lintegral_hypSpace_polar`, `integral_hypSpace_polar`, Proposition 2.1, Eq. `(2.1)`), totally geodesic submanifolds `IsTotallyGeodesic` and `XiK m k` (Definition 2.2, Proposition 2.5), unique foot of the perpendicular `footOfPerp` / `originFoot`, orthogonality, and right-angled hyperbolic Pythagorean law (Theorem 2.3, Remark 2.4).
- `NormalBundleMeasure.lean`: Grassmannian normal bundle equivalence `XiKNormalBundle`, `xiKNormalBundleEquiv` (Proposition 2.7), second-countable Hausdorff Borel structure on `XiK m k`, and continuity/measurability of the `O(m + 1)` and `LorentzGroup m` actions.
- `SubmanifoldMeasure.lean`: intrinsic `k`-dimensional hyperbolic parametrization `xiKIsoParam` and submanifold measure `xiKSubmanifoldMeasure` on each `ξ ∈ Ξ_k(ℍ^{m+1})` (Remark 2.6), with polar decomposition centered at `originFoot ξ`.
- `WeightedMeasures.lean`: standard `k`-plane orbit `stdXiKAt`, invariant polar measure `xiKMeasure` (Eq. `(2.2)`), and weighted Lebesgue/Lorentz spaces `hypWeightMeasure`, `MemWeightedLpHyp`, `xiKWeightMeasure`, `MemWeightedLpXiK`, `weightedLinftyNormXiK`, and `MemWeightedLorentzHyp` (Eqs. `(2.3)`–`(2.6)`).

### Section 3: Weighted $k$-Plane Transform, Dual Transform, Duality, and Radial Formulas
- `BisphericalGeometry.lean`: orthogonal sphere averaging, bispherical coordinates on `S^m`, and hyperbolic perpendicular-foot identities along coset plane pencils.
- `TransformOperators.lean`: extended nonnegative and Bochner-valued weighted `k`-plane transform `eWeightedKPlaneTransform` / `weightedKPlaneTransform` (Definition 3.1, Eq. `(3.1)`), dual transform `eDualWeightedKPlaneTransform` / `dualWeightedKPlaneTransform` (Definition 3.4, Remark 3.6, Eqs. `(3.3)`–`(3.4)`), coset independence, and strong measurability.
- `OrthogonalIntertwiner.lean`: orthogonal intertwiner between boosted plane pencils and `stdXiKAt`.
- `TransformDuality.lean`: extended nonnegative Tonelli formal duality `lintegral_eWeightedKPlaneTransform_mul_eq` (Proposition 3.7, Eq. `(3.5)`).
- `BochnerDuality.lean`: null-set transfer and scalar/Bochner formal duality `integral_weightedKPlaneTransform_mul_eq` for `RCLike 𝕂` (Proposition 3.7).
- `RadialTransforms.lean`: radial functions `IsRadialHyp` / `IsRadialXiK` (Definitions 3.8 & 3.11), hyperbolic cosine and Pythagorean rules (Theorem 3.9, Eqs. `(3.7)`–`(3.8)`), and one-dimensional integral formulas for `R_α` and `R_α^*` on radial functions (Propositions 3.10 & 3.12, Eqs. `(3.9)` & `(3.11)`).
- `RadialPowerDual.lean`: explicit evaluation of `R_α^*` on $\sinh^{\gamma_1} d(0, \xi) \cosh^{\gamma_2} d(0, \xi)$ in terms of Gamma and Gauss hypergeometric functions `dualWeightedKPlaneTransform_sinh_cosh` (Proposition 3.13, Eq. `(3.12)`, repaired factor `1/2`), with counterexample `erratum1_dualSinhCoshPowers_missing_half`.

### Section 4: Existence on Weighted Lebesgue Spaces
- `Existence.lean`: existence of `R_α` a.e. on $L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$ (`existence_on_weightedLp`, `existence_on_weightedL1_boundary`, Question 1, Theorem 4.1), optimality counterexamples (`counterexample_existence_1`, `counterexample_existence_2`, `counterexample_existence_sharp`, Examples 4.2–4.3), and the `0 < α < 1` existence theorem and Example 4.3 / Remark 4.4 discrepancy witnesses (`existence_of_alpha_lt_one`, `erratum_example4_3_alpha_one`, `erratum_example4_3_alpha_lt_one`).

### Section 5: Radial $L^p$-Improving and $L^p \to L^\infty$ Estimates
- `RadialLpImproving.lean`: boundedness predicate `RadialLpImprovingBound` (Question 2, Eq. `(5.1)`), exponent condition `RadialLpImprovingCond`, necessary conditions `lpImprovingNecessary` (Theorem 5.2, Eq. `(5.3)`), necessity of $1/p - 1/r \le \alpha/2$ (`one_div_p_sub_one_div_r_le_of_radialLpImprovingBound`, Remark 5.4), and the $L^1$-critical counterexample (`not_radialLpImprovingBound_of_L1_critical`, `erratum2_L1_critical_counterexample`).
- `RadialLpImprovingSufficient.lean`: sufficiency and sharp `iff` characterizations for Theorem 5.3(A)–(B) (`lpImprovingSufficient_alpha_ge_two`, `lpImprovingSufficient_alpha_lt_two_subcritical`, `lpImprovingSufficient_alpha_lt_two_critical`, `lpImprovingSufficient_alpha_lt_two`, `lpImprovingIff_alpha_ge_two`, `lpImprovingIff_alpha_lt_two`), incorporating the sharp $p = 1$ boundary condition.
- `RadialLInfinityImproving.lean`: radial $L^p \to L^\infty$ predicate `RadialLInfinityBound` (Question 3, Eq. `(5.2)`), condition `RadialLInfinityCond`, necessary conditions `lpLInfinityNecessary` (Theorem 5.5, Eq. `(5.10)`), sufficiency `lpLInfinitySufficient_alpha_ge_two` and `lpLInfinitySufficient_alpha_lt_two` (Theorem 5.6), annulus lower bound `example5_7_p_ge_two_div_alpha` (Example 5.7, Eq. `(5.15)`), critical failure at $p = 2/\alpha$ `remark5_8_p_eq_two_div_alpha_fail` (Remark 5.8), and full `iff` characterizations (`lpLInfinityIff_alpha_ge_two`, `lpLInfinityIff_alpha_lt_two`).

### Section 6: Endpoint Weighted Lorentz Estimates for Radial Functions
- `EndpointLemmas.lean`: one-dimensional indicator inequalities (Lemmas 6.2–6.4, Eqs. `(6.3)`–`(6.7)`) and the restricted weak-type upgrade from indicator bounds to general radial functions in $L^{p,1}_{\mu_1, \mu_2}(\mathbb{H}^n; E)$.
- `RadialEndpoint1.lean`: Question 4 (`Endpoint1Bound`, Eq. `(6.1)`) necessary and sufficient conditions for arbitrary nontrivial real Banach spaces `E` (including `ℂ` and `ℝ`; `endpoint1Necessary`, `endpoint1Sufficient_banach`, `endpoint1Sufficient`, Theorems 6.5–6.6), Example 6.7 (`example6_7_fail_of_mul_lt_two`), and discrepancy witnesses (`example6_7_concavity_counterexample`, `erratum3_thm6_6_witness`, `line1091_p_gt_one_sub_mu2_counterexample`).
- `RadialEndpointLorentz.lean`: Question 5 (`Endpoint2Bound`, Eq. `(6.2)`) necessary and sufficient conditions for arbitrary nontrivial real Banach spaces `E` (`endpoint2Necessary`, `endpoint2Sufficient_banach`, `endpoint2Sufficient`, Theorems 6.8–6.9) and discrepancy witness (`erratum3_thm6_9_witness`).

### Section 7: Spherical-Cap Representations and General Weighted $L^p \to L^p$ Boundedness
- `SphericalRepresentation.lean`: canonical sphere embedding `stdCapSphereEmbed` and extended nonnegative orbit spherical-cap representation `eWeightedKPlaneTransform_orthAct_stdXiKAt_eq_cap` (Theorem 7.2, Eq. `(7.4)`).
- `SphericalCapXRay.lean`: Bochner-valued and coordinate-free spherical-cap representations (Theorem 7.2, Eqs. `(7.3)`–`(7.4)`), geodesic X-ray formula on $\mathbb{H}^2$ (`xrayTransformH2_eq_cap`, `xrayTransformH2_poincare_eq_cap`, Theorem 7.1, Eq. `(7.2)`), and counterexamples to the printed `1/2` factor (`erratum4_xrayH2_half_artanh_false`, `erratum4_xrayH2_half_artanh_false_complex`).
- `GeneralLpBoundedness.lean`: general $L^p_{\mu_1, \mu_2}(\mathbb{H}^n) \to L^p_{\nu_1, \nu_2}(\Xi_k(\mathbb{H}^n))$ boundedness and explicit operator-norm bounds for Question 6 / Theorem 7.3(A)–(B) (`lpLpBoundedness_partA_sharp`, `lpLpBoundedness_partA`, `weightedLpLpBounded_partA`, `weightedLpLpBoundedComplex_partA`, `lpLpBoundedness_partB_sharp`, `lpLpBoundedness_partB`, `weightedLpLpBounded_partB`, `weightedLpLpBoundedComplex_partB`, Eqs. `(7.1)`, `(7.5)`–`(7.6)`).
- `GeneralLpBoundednessErrata.lean`: necessity of Eq. `(7.1)` (`lpLpNecessaryConditions_of_weightedLpLpBounded`, `lpLpNecessaryConditions_of_weightedLpLpBoundedComplex`), Theorem 7.3(B) `iff` equivalences (`theorem7_3_partB_iff`, `theorem7_3_partB_complex_iff`), and counterexamples to the printed Eq. `(7.5)` denominator sign (`erratum5_printed_eq_7_5_neg_denom`, `erratum5_printed_eq_7_5_exceeded`).

## Formalization Notes

This document records mathematical statement discrepancies identified in the compiled LaTeX source of Pratyay Datta, Aniruddha Deshmukh, and Ashisha Kumar, *"On certain mapping properties of a weighted totally geodesic $k$-plane transform on the real hyperbolic space"* (`arXiv:2610.39502v1`, `Weighted_KPlane_Transform_On_Hyperbolic_Space.tex`), together with the corresponding compiling Lean 4 counterexamples and sharp repaired theorems under standard Lean axioms.

### 1. Proposition 3.13 (`\label{DualSinhCoshPowers}`, Eq. `(3.12)`, lines 404–432): Missing Factor `1/2`

- **Printed statement**: In Eq. `(3.12)`, the evaluation of $R_\alpha^* \varphi(x)$ for $\varphi(\xi) = \sinh^{\gamma_1} d(0, \xi) \cosh^{\gamma_2} d(0, \xi)$ ($\gamma_1 > k - n$) omits an overall factor $\frac{1}{2}$.
- **Cause**: In line 424, substituting $s^2 = \sinh^2 d(0, x) \, t$ yields $\mathrm{d}s = \frac{1}{2} \sinh^2 d(0, x) \, s^{-1} \, \mathrm{d}t$, whose factor $\frac{1}{2}$ was dropped in lines 425–431.
- **Counterexample**: `Papers.arxiv_2610_39502.erratum1_dualSinhCoshPowers_missing_half` (`RadialPowerDual.lean`) exhibits $n = 3$ ($m = 2$), $k = 1$, $\alpha = 1$, $\gamma_1 = \gamma_2 = 0$ ($\varphi \equiv 1$) at $x \in \mathbb{H}^3$ with $d(0, x) = 1$: since `xiKThroughMeasure` is a probability measure and $\sinh^{1-1} = 1$, $R_1^* 1(x) = 1$, whereas the printed right-hand side evaluates to $2$.
- **Repaired theorem**: `Papers.arxiv_2610_39502.dualWeightedKPlaneTransform_sinh_cosh` (and `eDualWeightedKPlaneTransform_sinh_cosh` in `RadialPowerDual.lean`) proves the exact identity with the restored factor $\frac{1}{2}$.

### 2. Example 4.3 (`\label{CounterExampleExistence2}`, lines 509–525) & Remark 4.4 (lines 528–531): Critical Decay and `0 < α < 1` Existence

- **Printed statement**: Example 4.3 asserts that for any $\alpha > 0$, $\mu_1 + \mu_2 \le \alpha - n$, and $p \ge 1$, the function
  $$f(x) = \frac{\sinh^{-\mu_1/p} d(0, x) \cosh^{(1-\mu_2)/p} d(0, x) (2 + \sinh d(0, x))^{-n/p}}{\ln^{1 + 1/p}(2 + \sinh d(0, x))}$$
  belongs to $L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$ and has $R_\alpha f(\xi) = +\infty$ for every $\xi \in \Xi_k(\mathbb{H}^n)$ whenever $(\mu_1 + \mu_2 < \alpha - n, p \ge 1)$ or $(\mu_1 + \mu_2 = \alpha - n, p > 1)$. Remark 4.4 further conjectures that the hypothesis $\alpha \ge 1$ in Theorem 4.1 is optimal.
- **Cause**: The exponential growth exponent in $u = \ln(2 + \sqrt{t^2 - 1})$ is $\alpha - 1 - (\mu_1 + \mu_2 + n - 1)/p$:
  1. When $\alpha = 1$, $\mu_1 + \mu_2 = 1 - n$, and $p > 1$, this exponent is $0$, and the remaining factor $u^{-(1 + 1/p)}$ is integrable on $(c, \infty)$, so $R_1 f(\xi) < \infty$ for every $\xi$.
  2. When $0 < \alpha < 1$, $(\alpha - 1) p \le \mu_1 + \mu_2 + n - 1$ makes the exponent $\le 0$; in fact, whenever $0 < \alpha < 1$, $\mu_1 + \mu_2 \ge \alpha - n$, and $1 \le p < \infty$, the integral defining $R_\alpha f$ converges almost everywhere on all of $L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$.
- **Counterexamples**: In `Existence.lean`, `erratum_example4_3_alpha_one` ($n = 2, k = 1, \alpha = 1, \mu_1 = 0, \mu_2 = -1, p = 2$) and `erratum_example4_3_alpha_lt_one` ($n = 2, k = 1, \alpha = 1/2, \mu_1 = 0, \mu_2 = -3/2, p = 2$) prove $f \in L^2_{\mu_1, \mu_2}(\mathbb{H}^2)$ yet $R_\alpha(|f|)(\xi) < \infty$ for every $\xi \in \Xi_1(\mathbb{H}^2)$. Furthermore, `existence_of_alpha_lt_one` proves a.e. well-definedness of $R_\alpha$ on $L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$ for all $0 < \alpha < 1$, $\alpha - n \le \mu_1 + \mu_2$, and $1 \le p < \infty$.
- **Repaired theorems**: `counterexample_existence_2` establishes divergence of Example 4.3 whenever $\mu_1 + \mu_2 + n - 1 < (\alpha - 1) p$, and `counterexample_existence_sharp` (`existenceCounterexample2Sharp`, replacing $\ln^{1 + 1/p}$ with $\ln^1$) restores $f \in L^p_{\mu_1, \mu_2}(\mathbb{H}^n)$ with $R_\alpha f(\xi) = +\infty$ on the full boundary $1 < p$, $\mu_1 + \mu_2 + n - 1 \le (\alpha - 1) p$.

### 3. Theorem 5.3 (`\label{LPImprovingSufficient}`, Part (B), lines 651–745): Failure at the Critical `p = 1` Boundary

- **Printed statement**: Theorem 5.3(B) states that for $1 \le \alpha < 2$ and $1 \le p < (\mu_1 + \mu_2 + n - 1)/(\alpha - 1)$, $r \ge p$, radial $L^p_{\mu_1, \mu_2}(\mathbb{H}^n) \to L^r_{\nu_1, \nu_2}(\Xi_k(\mathbb{H}^n))$ boundedness holds if and only if Eq. `(5.3)` holds together with $\frac{1}{p} - \frac{1}{r} \le \frac{\alpha}{2}$.
- **Cause**: At the critical equality $\frac{1}{p} - \frac{1}{r} = \frac{\alpha}{2}$, the proof invokes the weighted boundedness of the Riemann–Liouville fractional integral $I_-^{\alpha/2}$ (Rubin Theorem 3.64 / one-dimensional Hardy–Littlewood–Sobolev inequality), which requires $p > 1$ and fails at $p = 1$, $r = \frac{2}{2 - \alpha}$.
- **Counterexamples**: In `RadialLpImproving.lean`, `not_radialLpImprovingBound_of_L1_critical` disproves radial $L^1 \to L^r$ boundedness for every $1 \le \alpha < 2$ with $1 - 1/r = \alpha/2$, and `erratum2_L1_critical_counterexample` exhibits the explicit parameter tuple $n = 3$ ($m = 2$), $k = 1$, $\alpha = 3/2$, $p = 1$, $r = 4$, $\mu_1 = 0$, $\mu_2 = 2$, $\nu_1 = 5$, $\nu_2 = 0$ satisfying every hypothesis of Theorem 5.3(B) while `RadialLpImprovingBound` fails.
- **Repaired theorem**: `Papers.arxiv_2610_39502.lpImprovingIff_alpha_lt_two` (`RadialLpImprovingSufficient.lean`) proves the sharp equivalence with condition `if p = 1 then 1 / p - 1 / r < α / 2 else 1 / p - 1 / r ≤ α / 2`.

### 4. Theorems 6.6 & 6.9 (`\label{EndPoint1Sufficient}` & `\label{EndPoint2Sufficient}`) and Example 6.7 (`\label{CounterExampleEndPoint1}`, lines 1068–1353): Reversed Concavity and Lower Bound on `p`

- **Printed statements**:
  1. Example 6.7 (line 1160) asserts $(b - a)^{\alpha - 1} \le b^{\alpha - 1} - a^{\alpha - 1}$ for $1 \le \alpha < 2$ and $1 < a < b < 2a$, concluding that radial $L^{p,1}_{\mu_1, \mu_2} \to L^\infty_{\nu_1, \nu_2}$ boundedness requires $p(\alpha - 1) \ge 1$. Theorems 6.6 and 6.9 state $p(\alpha - 1) \ge 1$ as part of their necessary and sufficient conditions.
  2. In the proof of Theorem 6.6 (line 1091), it is stated that $\alpha \ge 1$, $\mu_1 + \mu_2 > \alpha - n$, and $p = (\mu_1 + n)/\alpha \ge 1$ imply $p > 1 - \mu_2$.
- **Cause**:
  1. For $0 < \alpha - 1 < 1$, $t \mapsto t^{\alpha - 1}$ is strictly concave, so $b^{\alpha - 1} - a^{\alpha - 1} < (b - a)^{\alpha - 1}$ (the opposite inequality). The sharp scaling of the annulus integral is $(b - a)^{\alpha/2}$, giving the necessary and sufficient exponent condition $p \alpha \ge 2$ (equivalently $p \ge 2/\alpha$), which is strictly weaker than $p(\alpha - 1) \ge 1$ for $1 \le \alpha < 2$.
  2. Because $p(\alpha - 1) = \mu_1 + n - p$ can be larger than $\mu_1 + \mu_2 + n - 1$ when $\mu_2 < 1 - p$, the hypotheses $\mu_1 + \mu_2 > \alpha - n$ and $p = (\mu_1 + n)/\alpha \ge 1$ do not force $p \ge 1 - \mu_2$; when $p < 1 - \mu_2$, the Question 4 bound fails for every $\nu$.
- **Counterexamples**:
  - `example6_7_concavity_counterexample` (`RadialEndpoint1.lean`): explicit violation at $\alpha = 3/2, a = 2, b = 3$.
  - `erratum3_thm6_6_witness` (`RadialEndpoint1.lean`): valid Question 4 parameters ($n = 3, k = 1, \alpha = 3/2, \mu_1 = -3/5, \mu_2 = 0, p = 8/5, \nu = 3/4$) with $p(\alpha - 1) = 4/5 < 1$ where `Endpoint1Bound E` holds for every real normed space `E` (including `ℂ` and `ℝ`).
  - `erratum3_thm6_9_witness` (`RadialEndpointLorentz.lean`): valid Question 5 parameters ($n = 3, k = 1, \alpha = 3/2, \mu_1 = -6/5, \mu_2 = 0, p = 8/5, \nu_1 = 0, \nu_2 = 1/2$) with $p(\alpha - 1) = 4/5 < 1$ where `Endpoint2Bound E` holds for every real normed space `E` (including `ℂ` and `ℝ`).
  - `line1091_p_gt_one_sub_mu2_counterexample` (`RadialEndpoint1.lean`): valid parameters ($n = 3, k = 1, \alpha = 2, \mu_1 = 2, \mu_2 = -2, p = 5/2$) satisfying $p < 1 - \mu_2 = 3$ where `Endpoint1Bound E` fails for every $\nu \in \mathbb{R}$ and every nontrivial real Banach space `E`.
- **Repaired theorems**: `endpoint1Sufficient` (`RadialEndpoint1.lean`), `endpoint2Sufficient` (`RadialEndpointLorentz.lean`), and `example6_7_fail_of_mul_lt_two` (`RadialEndpoint1.lean`) establish the sharp equivalences for arbitrary nontrivial real Banach spaces `E` with $2 \le p\alpha$ (and $1 - \mu_2 \le p$ in Question 4).

### 5. Theorem 7.1 (`\label{XRayH2Formula}`, Eq. `(7.2)`, lines 1367–1377) & Theorem 7.2 (`\label{FormulaGeneralFunctions}`, Eqs. `(7.3)`–`(7.4)`, lines 1379–1419): Extraneous `1/2` in Geodesic Polar `artanh`

- **Printed statement**: Under the geodesic polar notation $f(\omega, t) = f(\exp_0(t \omega))$ established in Proposition 2.1, Eq. `(7.2)` writes $f\bigl(\omega, \frac{1}{2}\tanh^{-1}(\tanh h / \langle \omega, \bar\omega \rangle)\bigr)$, whereas Eqs. `(7.3)`–`(7.4)` omit the factor $\frac{1}{2}$.
- **Cause**: In the Poincaré disk, Euclidean radius is $\tanh(t/2)$ while hyperbolic distance is $t = \tanh^{-1}(\tanh h / \langle \omega, \bar\omega \rangle)$. Inserting $\frac{1}{2}$ into the geodesic distance argument halves the hyperbolic distance.
- **Counterexamples**: `erratum4_xrayH2_half_artanh_false` (`ℝ`-valued) and `erratum4_xrayH2_half_artanh_false_complex` (`ℂ`-valued) in `SphericalCapXRay.lean` show that for $f(x) = \cosh^{-4} d(0, x)$ on $\mathbb{H}^2$ at $h = 1$, $R f(\bar\omega, 1)$ is strictly smaller than the printed Eq. `(7.2)` integral.
- **Repaired theorems**: `xrayTransformH2_eq_cap` (geodesic polar form without `1/2`), `xrayTransformH2_poincare_eq_cap` (Poincaré ball form with radius $\tanh(\frac{1}{2} \mathrm{artanh}(\dots))$), `weightedKPlaneTransform_eq_subspace_cap`, and `weightedKPlaneTransform_orthAct_stdXiKAt_eq_cap` (`SphericalCapXRay.lean`). In Eq. `(7.3)`, $u \in \xi^\perp$ is the normal tangent vector `xiKNormalVec ξ` with $\|u\| = d(0, \xi)$ (matching Eq. `(7.4)`).

### 6. Theorem 7.3 (`\label{LPLPBoundednessTheorem}`, Part (A), Eq. `(7.5)`, lines 1425–1432 & 1479–1482): Denominator Gamma Sign Error

- **Printed statement**: Eq. `(7.5)` states the operator norm bound with denominator $\Gamma\bigl(\frac{\alpha + 1}{2} + \frac{\nu_2 + k + 1}{2p}\bigr)$, whereas the proof at line 1481 obtains a minus sign: $\Gamma\bigl(\frac{\alpha + 1}{2} - \frac{\nu_2 + k + 1}{2p}\bigr)$.
- **Cause**: The Beta-function evaluation of the hemisphere integral over $\mathbb{S}^k_+$ sums the two numerator Gamma arguments $\frac{\nu_1 + n - k}{2p}$ and $\frac{\alpha + 1}{2} - \frac{\nu_1 + \nu_2 + n + 1}{2p}$, giving $\frac{\alpha + 1}{2} - \frac{\nu_2 + k + 1}{2p}$. (Moreover, the substitution $u = \langle \omega, e_{k+1} \rangle^2$ on $\mathbb{S}^k_+$ introduces an additional factor $\frac{1}{2}$, yielding a sharper upper bound that a fortiori implies the repaired bound without $\frac{1}{2}$.)
- **Counterexamples** (`GeneralLpBoundednessErrata.lean`):
  1. `erratum5_printed_eq_7_5_neg_denom`: at $n = 3$ ($m = 2$), $k = 1$, $\alpha = 1$, $p = 1$, $\mu_1 = 2$, $\mu_2 = -1$, $\nu_1 = 5/2$, $\nu_2 = -24/5$, every hypothesis of Theorem 7.3(A) holds yet the printed constant `lpBoundedPrintedConstA` is strictly negative ($< 0$).
  2. `erratum5_printed_eq_7_5_exceeded`: at $n = 3$ ($m = 2$), $k = 1$, $\alpha = 9$, $p = 1$, $\mu_1 = 8$, $\mu_2 = 0$, $\nu_1 = 0$, $\nu_2 = 4$, every hypothesis of Theorem 7.3(A) holds and `lpBoundedPrintedConstA = 1 / 5040 > 0`, yet the explicit radial $L^1_{8,0}(\mathbb{H}^3)$ shell `radialHypOf 2 ((Ioo (9/8) (5/4)).indicator 1)` satisfies $\|R_9 f\|_{L^1_{0,4}} > \frac{1}{5040} \|f\|_{L^1_{8,0}}$.
- **Repaired theorems**: `lpLpBoundedness_partA_sharp` (with the sharp factor `1/2`), `lpLpBoundedness_partA` (repaired denominator sign), `weightedLpLpBounded_partA`, and `weightedLpLpBoundedComplex_partA` (`GeneralLpBoundedness.lean`).

### Minor Source Typographical Notes

The following non-substantive typographical slips in `arXiv:2610.39502v1` were resolved directly according to the surrounding proofs and statements:

- Line 114 (Section 2): the informal Poincaré ball volume display omits the ambient dimension exponent $n$ on $2 / (1 - \|u\|^2)$ (`poincareBall_volume_density` uses $(2 / (1 - \|u\|^2))^{m+1}$).
- Line 446 / 455 (Section 4): $\mu$ for $\mu_1$ and $-\mu_1$ for $+\mu_1$ in intermediate Hölder exponents.
- Lines 521–522 (Example 4.3): missing exponent $\alpha - 1$ on $\cosh d(0, \xi)$ and malformed fraction `\frac{1}{ - \mu_2 2p}` for $\frac{1 - \mu_2}{2p}$.
- Line 566 (Theorem 5.2): `\nu_1 + \nu_1` for $\nu_1 + \nu_2$ (matching lines 620–640).
- Line 621 / 635 / 648 / 719 (Section 5): missing exponent $1/r$ on $\ln \cosh \lambda$ (line 621), `\nu_2 + n - k` for $\nu_2 + k - 1$ (line 635), `\mu_2 \le -n` for $\mu_1 \le -n$ (line 648), and `1/2` for $\alpha/2$ (line 719).
- Line 820 (Theorem 5.6): the sentence `"Further, we assume that when p = (\mu_1 + n)/\alpha."` is truncated; lines 868 and 948 clarify the intended hypothesis $\nu_1 > 0$ when $p = (\mu_1 + n)/\alpha$, which is formalized in `lpLInfinitySufficient_alpha_ge_two` and `lpLInfinitySufficient_alpha_lt_two`.
- Line 1396 (Theorem 7.2, Eq. `(7.4)`): differential `\mathrm{d}h` for $\mathrm{d}\omega$.
