# Non-Stationary Covariance Functions for Spatial Data on Linear Networks (`arXiv:2602.15328v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alfredo Alegría, *"Non-Stationary Covariance Functions for Spatial Data on Linear Networks"* (`arXiv:2602.15328v2`, `main.tex`).

All definitions and theorems reside inside `namespace Papers.arxiv_2602_15328` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Formalization Errata for `arXiv:2602.15328v2`

This note documents three minor statement discrepancies encountered when formalizing Alfredo Alegría, *"Non-Stationary Covariance Functions for Spatial Data on Linear Networks"* (`arXiv:2602.15328v2`, `main.tex`). All counterexamples below are verified in [`ErrataCounterexamples.lean`](Papers/arxiv_2602_15328/ErrataCounterexamples.lean) under standard Lean axioms on genuine planar `LinearNetwork` carriers satisfying all standing assumptions of the paper.

### 1. Omitted $\mathrm{d}_R(s, t)$ factor inside the leading square root of Example 3.2

- **Compiled source location:** `main.tex`, lines 378–388.
- **Printed statement:** For $\mathrm{d}F(w) = (1/\eta)\exp(-w/\eta)\,\mathrm{d}w$ ($\eta > 0$) and $s \neq t$, the paper writes
  $$K(s,t) = \sqrt{\frac{\pi b(s)b(t)}{\eta}} \exp\!\left(\frac{\alpha(s,t)}{\eta\,\mathrm{d}_R(s,t)}\right) \operatorname{erfc}\!\left(\sqrt{\frac{\alpha(s,t)}{\eta\,\mathrm{d}_R(s,t)}}\right).$$
- **Discrepancy & counterexample:** Substituting $\psi(r) = \int_0^\infty (r + w)^{-1/2} \eta^{-1} e^{-w/\eta}\,\mathrm{d}w = \sqrt{\pi / \eta}\, e^{r/\eta} \operatorname{erfc}(\sqrt{r/\eta})$ (Erdélyi et al., Vol. 2, Eq. 14.4.10) into $K(s,t) = \sqrt{b(s)b(t)/\mathrm{d}_R(s,t)}\,\psi(\alpha(s,t)/\mathrm{d}_R(s,t))$ leaves $\mathrm{d}_R(s,t)$ inside the leading square root:
  $$K(s,t) = \sqrt{\frac{\pi b(s)b(t)}{\eta\,\mathrm{d}_R(s,t)}} \exp\!\left(\frac{\alpha(s,t)}{\eta\,\mathrm{d}_R(s,t)}\right) \operatorname{erfc}\!\left(\sqrt{\frac{\alpha(s,t)}{\eta\,\mathrm{d}_R(s,t)}}\right).$$
  On `fourSegmentNet` (segment of length $4$ joining $(0,0)$ and $(4,0)$ in $\mathbb{R}^2$, where $\mathrm{d}_R(s,t) = 4$) with $a \equiv 1$, $b \equiv 1$, and $\eta = 1$, `counterexample_example_erfc_missing_resistanceMetric` proves that the printed expression `printedExampleErfcOffDiag` equals twice the true positive kernel value `nonstationaryKernel`, so they disagree.
- **Formalization repair:** `nonstationaryKernel_expMixingMeasure_of_ne` in [`NonstationaryCovariance.lean`](Papers/arxiv_2602_15328/NonstationaryCovariance.lean) includes the factor $\mathrm{d}_R(s,t)$ inside $\sqrt{\pi b(s)b(t)/(\eta\,\mathrm{d}_R(s,t))}$.

### 2. Omitted $\mathrm{d}_R(s, t)$ factor and domain of the Gauss series in Example 3.3

- **Compiled source location:** `main.tex`, lines 392–402.
- **Printed statement:** For $\mathrm{d}F(w) = \sqrt{\eta}\,\pi^{-1} w^{-1/2}(\eta+w)^{-1}\,\mathrm{d}w$ ($\eta > 0$) and $s \neq t$, the paper writes
  $$K(s,t) = \frac{2}{\pi}\sqrt{\frac{b(s)b(t)}{\eta}}\, {}_2F_1\!\left(1, 1/2, 3/2; 1 - \frac{\alpha(s,t)}{\eta\,\mathrm{d}_R(s,t)}\right).$$
- **Discrepancy & counterexample:**
  1. As in Example 3.2, matching Erdélyi et al. Vol. 2, Eq. 14.4.9 in $\sqrt{b(s)b(t)/\mathrm{d}_R(s,t)}\,\psi(\alpha(s,t)/\mathrm{d}_R(s,t))$ requires $\mathrm{d}_R(s,t)$ inside the leading square root: $(2/\pi)\sqrt{b(s)b(t)/(\eta\,\mathrm{d}_R(s,t))}$. On `fourSegmentNet` ($\mathrm{d}_R(s,t) = 4$) with $a \equiv 4$, $b \equiv 1$, and $\eta = 1$ (so the hypergeometric argument is $z = 0 \in (-1, 1)$), `counterexample_example_hyperg_missing_resistanceMetric` proves $K(s,t) = 1/\pi \neq 2/\pi$.
  2. When $\alpha(s,t) \ge 2\eta\,\mathrm{d}_R(s,t)$, the argument $z = 1 - \alpha(s,t)/(\eta\,\mathrm{d}_R(s,t))$ satisfies $z \le -1$, outside the disk of convergence $|z| < 1$ of the hypergeometric power series; the kernel uses the analytic continuation (equivalently $(1-z)^{-1/2}\operatorname{artanh}\!\sqrt{z/(z-1)}$ or the Euler integral representation `hypergHalfAnalytic`). On `unitSegmentNet` with $a \equiv 3$, $b \equiv 1$, and $\eta = 1$, `counterexample_example_hyperg_outside_unit_disk` proves $z = -2$, $\neg |z| < 1$, divergence of the hypergeometric power series, and strict positivity of $K(s,t) = (2/\pi)\,\mathrm{hypergHalfAnalytic}(-2)$.
- **Formalization repair:** `nonstationaryKernel_betaPrimeMixingMeasure_of_ne` in [`NonstationaryCovariance.lean`](Papers/arxiv_2602_15328/NonstationaryCovariance.lean) includes $\mathrm{d}_R(s,t)$ under the square root and expresses the closed form via the everywhere-valid analytic extension `hypergHalfAnalytic` (which agrees with `ordinaryHypergeometric 1 (1/2) (3/2)` on $|z| < 1$).

### 3. Omitted full-support assumption ($g(z) > 0$ for Lebesgue-almost every $z \in \mathbb{R}$) in Proposition 4.1 (`\label{prop:stochastic}`, `\eqref{eq3}`)

- **Compiled source location:** `main.tex`, lines 472–480 and lines 728–734 (`\label{app2}`, `\eqref{eq3}`).
- **Printed statement:** Proposition 4.1 assumes that $Z$ has probability density $g$ on $\mathbb{R}$ and claims that $X(s)$ in `\eqref{stochastic}` has covariance $K(s,t)$ in `\eqref{cova}` without assuming $g(z) > 0$ almost everywhere on $\mathbb{R}$.
- **Discrepancy & counterexample:** In Appendix B (`\eqref{eq3}`), canceling $g(z)/g(z)$ inside $\int_{\mathbb{R}} (\cdots)/g(z)\cdot g(z)\,\mathrm{d}z$ requires integrating over all of $\mathbb{R}$, not merely $\{g > 0\}$: if $\{z \in \mathbb{R} : g(z) = 0\}$ has positive Lebesgue measure, then $\mathrm{E}[X(s)X(t)]$ integrates only over $\{g > 0\}$ even though $g(Z) > 0$ holds $P$-almost surely. On `unitSegmentNet` with $a \equiv 1$, $b \equiv 1$, $F = \delta_1$, and $g = \mathbf{1}_{(0,1)}$ ($Z \sim \mathrm{Uniform}(0,1)$), `counterexample_proposition_stochastic_omitted_support` proves that $g$ is a valid density, $g(Z) > 0$ holds $P$-almost surely, all independence and moment hypotheses hold, and yet $\operatorname{cov}[X(s), X(s)] < K(s, s) = 1$.
- **Formalization repair:** `covariance_stochasticField_eq_nonstationaryKernel`, `canonicalStochasticField_mean_and_covariance`, `covariance_monteCarloField_eq_nonstationaryKernel`, and `canonicalMonteCarloField_mean_and_covariance` in [`StochasticRepresentation.lean`](Papers/arxiv_2602_15328/StochasticRepresentation.lean) add the sharp hypothesis `∀ᵐ z : ℝ, 0 < g z` with respect to Lebesgue measure.

## Source & Attribution

- **Title**: *Non-Stationary Covariance Functions for Spatial Data on Linear Networks*
- **Author(s)**: Alfredo Alegría
- **Copyright**: Copyright © 2026 Alfredo Alegría (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15328 (`arXiv:2602.15328v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, theorem, proposition, example, and proof in Sections 1–5 and Appendices A–C of `arXiv:2602.15328v2`:

- **Linear network geometry & resistance metric (Sections 1–2):** Finite connected planar linear networks in $\mathbb{R}^2$, modified graph Laplacian $\Delta(v^*)$, the canonical auxiliary Gaussian random field $A(s) = A_0(s) + \sum_{i=1}^m A_i(s)$, $v^*$-invariance, subdivision invariance, metric-space structure of $\mathrm{d}_R$, tree coincidence with the geodesic distance, positive definiteness of completely monotone resistance kernels, strict positive definiteness for nonconstant completely monotone functions, and a 3-path geodesic exponential counterexample on the $\theta$-network.
- **Scalar non-stationary covariance functions (Section 3, Appendix A):** Theorem 3.1 proved via Gaussian convolution and Fubini's theorem under standard Lean axioms, local isotropy as $(s, t) \to s_0$, order-$1/2$ generalized Stieltjes representations, closed-form Dirac/Cauchy, Exponential/`erfc`, and scaled Beta-prime/`₂F₁` examples (with repairs documented in `## Formalization Notes`), and Section 3.3 exponential range/variance functions, local correlation curves, and LGCP random intensity.
- **Stochastic representation & vector-valued extensions (Section 4, Appendices B–C):** Proposition 4.1 (`\label{prop:stochastic}`, with the full-support assumption $g(z) > 0$ for Lebesgue-almost every $z \in \mathbb{R}$), canonical product probability space construction, $J$-term Monte Carlo rescaled average preserving zero mean and covariance, Theorem 4.1 for matrix-valued non-stationary kernels via Hadamard–Kronecker factorization, colocated cross-correlation formula, isotropic matrix specialization, and Section 5.1–5.2 weighted local likelihood with compactly supported and Gaussian resistance weights.
- **Non-theorem empirical content:** Sections 3.3 and 5.2 also report empirical R/spatstat synthetic simulations, execution timings, and illustration/simulation figures (`aa_example.pdf`, `bb_example.pdf`, `correlations.pdf`, `rf.pdf`, `pp.pdf`, `aa_sim_study.pdf`, `weights.pdf`, `boxplot.pdf`) on the `spiders` and `Chicago` networks; only their underlying mathematical definitions (covariance functions, intensities, log-likelihoods, and weighting schemes) are formalized here.

## Module Map

Root umbrella module: `Papers/arxiv_2602_15328.lean`.

| Module | Contents |
|:--- |:--- |
| `LinearNetwork.lean` | Resistor-network triangle inequality, `LinearNetwork`, orientation, barycentric interpolation, `modifiedLaplacian` |
| `NetworkWitnesses.lean` | Planar witnesses: `segmentNetwork`, `triangleNetwork`, `thetaNetwork` |
| `GaussianConvolution.lean` | Gaussian quadratic moments, normal PDF convolution, Fubini expectation bridge |
| `StieltjesIntegrals.lean` | Generalized Stieltjes integrals of order `1/2`, `erfc` and `hypergHalfAnalytic` closed forms |
| `AuxiliaryGRF.lean` | Canonical auxiliary GRF `(AuxSpace, auxMeasure)`, Gaussian-process laws, variogram `resistanceMetric` |
| `SubdivisionGraph.lean` | Edge subdivision graphs `subdivide` and tree preservation |
| `SubdivisionVariogram.lean` | Subdivided barycentric weights and Brownian-bridge variogram identity |
| `NetworkSubdivision.lean` | Continuum `resistanceMetric` equals discrete effective resistance on finite subdivisions |
| `ResistanceMetric.lean` | `MetricSpace L.Point`, `geodesicDist`, tree coincidence, conditional negative definiteness, CM kernels |
| `NonstationaryCovariance.lean` | Scalar Theorem 3.1 (`posSemidef_nonstationaryKernel`), local isotropy, Examples 3.1–3.3, Section 3.3 |
| `VectorValuedGRF.lean` | Vector-valued Theorem 4.1 (`posSemidef_matrixNonstationaryKernel`), colocated correlation, weighted local likelihood |
| `GeodesicCounterexample.lean` | Strict `PosDef` for nonconstant CM resistance kernels and `thetaNetwork` geodesic non-PSD witness |
| `StochasticRepresentation.lean` | Proposition 4.1 (`stochasticField`), canonical space, $J$-term Monte Carlo sum, joint `triangleNetwork` witness |
| `ErrataCounterexamples.lean` | Compiling genuine-carrier counterexamples for the three source statement discrepancies in `## Formalization Notes` |
