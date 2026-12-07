# Lean 4 Formalization of `arXiv:2604.14061v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `ISIT2026.tex`).

## Scope

All definitions, lemmas, theorems, counterexamples, and verifications in `Papers/arxiv-2604.14061/` are proved **with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** inside `namespace Papers.arxiv_2604_14061` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (no new axioms or external megatheorems).

- **Theorem 1 (eq. (16)) and Dudley Upper Bound (eq. (17))**: Proved unconditionally with explicit universal constants (`delta2LowerConst` via Fernique–Talagrand majorizing measures and `24` via Dudley metric entropy and dual Sudakov sub-Gaussianity), as well as in the paper's parametric form over constants $c, K > 0$.
- **Theorem 2, Tensorization, and Equivalence**: Proved under the sharp radius-indexed incremental functional `incrementalPhi` ($\phi(\mu, \alpha) = \inf_{\sigma > 0}\{i_\mu(\sigma) + \sigma^2 / \alpha^2\}$), together with exact $\ell^2$-product tensorization (`l2ProdMeasure`), the equivalence between Theorem 1 and Theorem 2 (`theorem1_iff_theorem2`), and three formal counterexamples in `Errata.lean` refuting the literal `i_\mu(\sigma^2)` formula printed at `ISIT2026.tex:320` (see [Formalization Notes](#formalization-notes)).
- **Gaussian Verification (Section III)**: Proved for $\mathcal{N}(0, 1)$, rescaled $\mathcal{N}(0, \sigma^2)$ ($\sigma > 0$), and arbitrary positive semidefinite multivariate $\mathcal{N}(0, \Sigma)$ via spectral diagonalization and Euclidean tensorization.

## Formalization Notes

- **Source paper**: Jingbo Liu, *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`)
- **Compiled source file**: `ISIT2026.tex`

### 1. Index Argument of $i_\mu$ Inside $\phi(\mu, \alpha)$ in Theorem 2 (`ISIT2026.tex:320`)

### Source Statement vs. Proof and Definition 2

In Theorem 2 (`ISIT2026.tex:318–327`), line 320 prints the incremental functional as
$$\phi(\mu, \alpha) := \inf_{\sigma > 0} \left\{ i_\mu(\sigma^2) + \frac{\sigma^2}{\alpha^2} \right\},$$
and line 337 states the tensorization identity $\phi(\mu_1 \times \mu_2, \alpha) = \phi(\mu_1, \alpha) + \phi(\mu_2, \alpha)$.

However, in Definition 2 (`ISIT2026.tex:254–272`), $R_\mu(\sigma^2)$ is parameterized by squared distortion $\sigma^2$, whereas $r_\mu(\sigma) := R_\mu(\sigma^2)$ and $i_\mu(\sigma) := \inf_{P_{Z\hat{Z}} \in \Pi_\sigma(\mu)} I(Z;\hat{Z})$ are parameterized by the unsquared distortion radius $\sigma$ ($\mathbb{E}[d^2(Z, \hat{Z})] \le \sigma^2$). In Section IV-B (`ISIT2026.tex:631–667`), the proof of Theorem 2 invokes Theorem 1 (eq. (16), `ISIT2026.tex:296`), eq. (17) (`ISIT2026.tex:305`), and Lemma 4 (`ISIT2026.tex:694–704`) with $y(\sigma) = \sqrt{R \wedge i_\mu(\sigma)}$ and $x = \sigma$, which produces the radius-indexed functional
$$\phi_{\mathrm{rep}}(\mu, \alpha) := \inf_{\sigma > 0} \left\{ i_\mu(\sigma) + \frac{\sigma^2}{\alpha^2} \right\}$$
rather than $i_\mu(\sigma^2) + \sigma^2 / \alpha^2$.

### Formal Counterexamples Under the Literal Formula

Both `literalIncrementalPhi` (the literal expression printed at `ISIT2026.tex:320` and repeated on lines 635 and 661) and `incrementalPhi` (the radius-indexed form matching Definition 2 and the proof structure of `ISIT2026.tex:634–666`) are defined in `Papers/arxiv-2604.14061/IncrementalPhi.lean`. In `Papers/arxiv-2604.14061/Errata.lean`, the following three public theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine probability measures with finite second moments in `E₁ = EuclideanSpace ℝ (Fin 1)` and `WithLp 2 (E₁ × E₁)` built from `symmTwoPointMeasure` (via `signCoupling` in counterexample 1, the universal coupling bound `infoRegularizedOT_stdGaussian_symmTwoPointMeasure_single_le` in counterexample 2, and `l2ProdMeasure` in counterexample 3):

1. **Failure of the literal Theorem 2 upper bound (`ISIT2026.tex:325`)**:
   `Papers.arxiv_2604_14061.not_infoRegularizedOT_le_literalIncrementalPhi_integral` proves that for every $K > 0$, there exist a probability measure $\mu$ on `E₁` with finite second moment and $\beta > 0$ such that
   $$K \int_{\beta / K}^\infty \phi_{\mathrm{lit}}(\mu, \alpha)\,d\alpha < {\sf f}(\gamma_1, \mu, \beta).$$
2. **Failure of the literal Theorem 2 lower bound (`ISIT2026.tex:323`)**:
   `Papers.arxiv_2604_14061.not_literalIncrementalPhi_integral_le_infoRegularizedOT` proves that for every $c > 0$, there exist a probability measure $\mu$ on `E₁` with finite second moment and $\beta > 0$ such that
   $${\sf f}(\gamma_1, \mu, \beta) < \frac{c}{4} \int_{4\beta / c}^\infty \phi_{\mathrm{lit}}(\mu, \alpha)\,d\alpha.$$
3. **Failure of literal Euclidean tensorization (`ISIT2026.tex:337`)**:
   `Papers.arxiv_2604_14061.literalIncrementalPhi_l2ProdMeasure_ne_add` proves that for $\mu = \mathrm{symmTwoPointMeasure}(\mathrm{single}\ 0\ 1)$ on `E₁`, its $\ell^2$-product measure `l2ProdMeasure μ μ` on `WithLp 2 (E₁ × E₁)`, and $\alpha = 10$,
   $$\phi_{\mathrm{lit}}(\mu \otimes_2 \mu, 10) \le \frac{1}{50} < \frac{3}{125} \le \phi_{\mathrm{lit}}(\mu, 10) + \phi_{\mathrm{lit}}(\mu, 10).$$

### Adjusted formulation

Replacing $i_\mu(\sigma^2)$ with $i_\mu(\sigma)$ (`incrementalPhi`) repairs all downstream claims:

- Exact Euclidean tensorization (`Papers.arxiv_2604_14061.incrementalPhi_l2ProdMeasure` in `Tensorization.lean`);
- Both two-sided bounds of Theorem 2 and their equivalence with Theorem 1 (`Papers.arxiv_2604_14061.twoSided_infoRegularizedOT_param`, `Papers.arxiv_2604_14061.twoSided_infoRegularizedOT`, `Papers.arxiv_2604_14061.theorem1_iff_theorem2` in `Theorem2.lean`);
- Standard, rescaled, and positive-semidefinite multivariate Gaussian verifications (`GaussianExample1D.lean` and `GaussianExample.lean`).

## Source & Attribution

- **Title**: *Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
- **Author(s)**: Jingbo Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.14061 (`arXiv:2604.14061v1`); arXiv cs.IT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root import target: `Papers/arxiv-2604.14061.lean` (`Papers.arxiv_2604_14061`).

| Module | Contents & Source Correspondence |
|:--- |:--- |
| `OptimalTransport.lean` | Section II-A (`ISIT2026.tex:141–159`): `infoConstrainedOT` (`{\sf w}`), `infoRegularizedOT` (`{\sf f}`), quadratic $W_2$ identity, nonnegativity, and antitonicity. |
| `MajorizingDefs.lean` | Section II-B (`ISIT2026.tex:188–209`): majorizing integral `ennrealMajorizingIntegral` ($I_\mu$), $\gamma_2$, $\delta_2$, min-integral exchange, and rescaling. |
| `MajorizingBridge.lean` | Section II-B (`ISIT2026.tex:194–209`): comparison $\delta_2 \le 2\sqrt{2\ln 2}\,\gamma_2$ and universal Gaussian-width lower bound `delta2LowerConst * majorizingDelta2 A ≤ gaussianWidthFinset A`. |
| `RateDistortion.lean` | Definition 2 (`ISIT2026.tex:246–287`): `distCouplings`, `selfCouplingsWithin` ($\Pi_\sigma$), $R_\mu$, $r_\mu$, $i_\mu$, and eq. (15) ($r_\mu(\sigma) \le i_\mu(\sigma) \le r_\mu(\sigma/2)$). |
| `MethodOfTypes.lean` | Section II-C (`ISIT2026.tex:213–220`): Definition 1, empirical counts/types, sequence type classes, discrete entropy, and mutual information. |
| `TypeClassBounds.lean` | Lemma 1 (`ISIT2026.tex:224–244`): conditional type-class cardinality bounds and polynomial bound on the number of empirical types. |
| `RationalMeasure.lean` | Section IV-A (`ISIT2026.tex:353–373`): integer-multiple / rational finite distributions, measure type classes, and `liftingSampleExpectation`. |
| `ChernoffBounds.lean` | Lemma 3 (`ISIT2026.tex:676–689`): multiplicative Chernoff bounds for binomial, i.i.d. Bernoulli, and `Measure.pi` hit counts. |
| `QuadraticEnvelope.lean` | Lemma 4 (`ISIT2026.tex:694–704`): quadratic infimum envelope integral equivalence $\int_0^\infty \inf_{x > 0}\{y(x)^2 + \alpha^{-2} x^2\}\,d\alpha \asymp \int_0^\infty y(x)\,dx$. |
| `CycleRounding.lean` | Lemma 5 (`ISIT2026.tex:722–728`): cycle-canceling rounding of marginal-integer couplings within $1/N$. |
| `WassersteinApprox.lean` | Section III & IV-A (`ISIT2026.tex:309–310`, `503–541`): rational $W_2$ approximation, $W_2$-Lipschitz continuity, and empirical coupling (`[Lemma 3]{liu2025simple}`). |
| `Lifting.lean` | Lemma 2 (eq. (23), `ISIT2026.tex:353–499`): lifting representation of `{\sf w}(\gamma, \mu, R)`. |
| `EmpiricalBallConcentration.lean` | Section IV-A (`ISIT2026.tex:558–628`): double-exponential Chernoff concentration of sampled empirical ball masses and asymptotic lower bound on $\mathbb{E}[\delta_2(\mathcal{A})/N]$. |
| `Theorem1.lean` | Theorem 1 (eq. (16), `ISIT2026.tex:290–300`, `502–628`): parametric and unconditional `delta2LowerConst` rate-distortion integral lower bounds. |
| `DudleyUpper.lean` | Eq. (17) (`[Theorem 2]{liu2025simple}`, `ISIT2026.tex:301–310`): finite Dudley bound (`12`) and information-constrained OT upper bound (`24`). |
| `IncrementalPhi.lean` | Section III (`ISIT2026.tex:320`, `332–337`): `literalIncrementalPhi`, `incrementalPhi`, `l2ProdMeasure`, and symmetric two-point measure estimates. |
| `Errata.lean` | `signCoupling` and three formal counterexamples to the literal `i_\mu(\sigma^2)` formula from `ISIT2026.tex:320, 323, 325, 337`. |
| `Tensorization.lean` | Section III (`ISIT2026.tex:332–337`): mutual information super-additivity and exact Euclidean tensorization of `infoRegularizedOT` and `incrementalPhi`. |
| `Theorem2.lean` | Theorem 2 (`ISIT2026.tex:318–331`, `631–667`): two-sided bounds on `{\sf f}(\gamma, \mu, \beta)`, $r_\mu$/$i_\mu$ equivalence, and `theorem1_iff_theorem2`. |
| `GaussianExample1D.lean` | Section III (`ISIT2026.tex:339–341`): $\mathcal{N}(0, 1)$ verification, $\beta \downarrow 0$ limits, $\Theta(\beta^{-1})$ asymptotics as $\beta \to \infty$, and universal bounds. |
| `GaussianExample.lean` | Section III (`ISIT2026.tex:342–344`): rescaling for $\mathcal{N}(0, \sigma^2)$ ($\sigma > 0$), linear isometry invariance, and general PSD $\mathcal{N}(0, \Sigma)$ via spectral diagonalization. |
