# Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain Adaptation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minkowski-Type Wasserstein Metrics and Barycenters for Location-Scale Mixtures with Application to Domain Adaptation*
- **Author(s)**: Songyan Luo, Yunxin Zhang
- **Copyright**: Copyright © 2026 Songyan Luo, Yunxin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26482 (`arXiv:2606.26482v1`, dated `2026-06-25`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, assumptions, lemmas, propositions,
theorems, remarks, algorithms, and estimation maps in Sections 2–6 of `ex_article_my.tex`
(`arXiv:2606.26482v1`, `2026-06-25`). All Lean 4 declarations are placed strictly inside
`namespace Papers.arxiv_2606_26482` (with paper-independent prerequisites placed in
`PaperLib/`) and are proved completely without `sorry` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

Section 6.4 (*Experiments*, VisDA-C empirical benchmark table and training-versus-testing accuracy
correlation figure) consists solely of empirical neural-network experimental measurements and lies
outside the scope of formal mathematical theorem proving.

Where the preprint text contains statement-level or proof-step overclaims, we formalize explicit
counterexamples on genuine mathematical carriers together with sharp repaired theorems; see
[Formalization Notes](#formalization-notes) for the full item-by-item account.

## Repository Layout

### Paper Modules (`Papers/arxiv-2606.26482`)

- [Papers/arxiv-2606.26482.lean](Papers/arxiv_2606_26482/): root export module re-exporting all 19 paper submodules.
- [Defs.lean](Papers/arxiv_2606_26482/Defs.lean): shared simplex predicates, $\varphi$-Wasserstein spaces, mixture families, discrete/admissible mixture metrics, affine location-scale families, weighted product distances, and piecewise quadratic-linear generators.
- [OptimalCouplings.lean](Papers/arxiv_2606_26482/OptimalCouplings.lean): Section 2 tightness, weak lower semicontinuity, optimal multi-coupling existence, Wasserstein barycenters, Gaussian $W_2$ formulas, empirical risk, and Gaussian display errata counterexamples.
- [MixtureMetrics.lean](Papers/arxiv_2606_26482/MixtureMetrics.lean): Section 3 generalized Minkowski inequalities, boundary-weight counterexample, integral Minkowski inequalities, $\varphi$-Wasserstein metric spaces, mixture metrics $W_{\mathcal{A},\varphi}$, and geodesics for $\varphi_p(x) = x^p$.
- [TwoMarginalDecomposition.lean](Papers/arxiv_2606_26482/TwoMarginalDecomposition.lean) & [TwoMarginalEquivalence.lean](Papers/arxiv_2606_26482/TwoMarginalEquivalence.lean): Section 4.1 coupling decomposition, equivalence $MW_{\mathcal{A},\varphi}^d = W_{\mathcal{A},\varphi}$, minimizer characterization, and `Fin 2` witness.
- [MultimarginalBarycenters.lean](Papers/arxiv_2606_26482/MultimarginalBarycenters.lean): Section 4.2 Borel barycenter maps (repaired under `ProperSpace`), uniqueness/continuity criteria, barycenter-multimarginal equivalence (with infimum inside the integral), and counterexamples.
- [MultimarginalDecomposition.lean](Papers/arxiv_2606_26482/MultimarginalDecomposition.lean), [MultimarginalEquivalence.lean](Papers/arxiv_2606_26482/MultimarginalEquivalence.lean), [MultimarginalBarycenterMixtures.lean](Papers/arxiv_2606_26482/MultimarginalBarycenterMixtures.lean), & [MultimarginalBarycenterErrata.lean](Papers/arxiv_2606_26482/MultimarginalBarycenterErrata.lean): Section 4.2 discrete multi-coupling polytope, multimarginal equivalence, existence of sparse minimizers, mixture-restricted barycenters, and counterexamples to universal sparsity and free-barycenter equivalence.
- [AffineTransportSufficiency.lean](Papers/arxiv_2606_26482/AffineTransportSufficiency.lean): Section 5.1 Dowson–Landau lower bound, positive-definite equality characterization, diagonal/commuting tightness, and singular/elliptical counterexamples.
- [AffineCostCharacterization.lean](Papers/arxiv_2606_26482/AffineCostCharacterization.lean) & [AffineCostRigidity.lean](Papers/arxiv_2606_26482/AffineCostRigidity.lean): Section 5.1 Theorem 5.3 and Remarks 5–8 (necessity of separable convex costs, $n \ge 2$ $C^2$-regularity, dense-translation relaxation, sufficiency and strict-convex uniqueness, cross-coupling quadratic rigidity, and Step 1 counterexample).
- [WeightedProductMetrics.lean](Papers/arxiv_2606_26482/WeightedProductMetrics.lean), [GaussianWeightedTransport.lean](Papers/arxiv_2606_26482/GaussianWeightedTransport.lean), [GaussianClosedForms.lean](Papers/arxiv_2606_26482/GaussianClosedForms.lean), [GaussianMixtureTransport.lean](Papers/arxiv_2606_26482/GaussianMixtureTransport.lean), & [GaussianMixtureErrata.lean](Papers/arxiv_2606_26482/GaussianMixtureErrata.lean): Section 5.2 radial density integrals, finite and countable weighted product metrics (Lemma 5.4), diagonal and quadratic Gaussian transport optimality (Theorem 5.5), Kummer ${}_1F_1$ and $\mathrm{erf}$ closed forms, mixture comparison bounds (Lemma 5.6 and Remark 12), and counterexamples for the density constant, non-diagonal optimality, and $p > 1$ Jensen direction.
- [DomainAdaptation.lean](Papers/arxiv_2606_26482/DomainAdaptation.lean): Section 6 EM and conditional EM algorithms (Algorithms 1 and 2), GMM-OT discrete equivalence, $h_{\mathrm{MAP}}$ classifier, conditional mean map $T_{\mathrm{mean}}$, stochastic transport Markov kernel $T_{\mathrm{rand}}$ recovering the target mixture, importance-weighted map $T_{\mathrm{weight}}$, and a non-vacuous `Fin 2` witness.

### Reusable Mathematical Prerequisites (`PaperLib/`)

- `PaperLib/MeasureTheory/OptimalTransport/MixtureWasserstein/GaussianIdentifiability.lean`: finite mixture identifiability (`IsIdentifiableMixtureFamily`), Yakowitz–Spragins linear-independence criterion, and multivariate Gaussian mixture identifiability for positive-semidefinite, positive-definite, and diagonal covariances.
- `PaperLib/MeasureTheory/OptimalTransport/MixtureWasserstein/MatkowskiMinkowski/Basic.lean`: Matkowski–Minkowski class `Real.IsMatkowskiMinkowski`, inverse API on $[0,\infty)$ and $[0,\infty]$, discrete generalized Minkowski inequality (forward and repaired converse), and Bochner/Lebesgue integral Minkowski inequalities.
- `PaperLib/MeasureTheory/OptimalTransport/MixtureWasserstein/MatkowskiMinkowski/Generators.lean`: second-order $C^2$ criterion (`φ' / φ''` superadditive), canonical generator families ($x^p$, $x^2/(x+1)$, $x\exp(-1/x)$, integral-exponential generators, piecewise quadratic-linear $\varphi_{2,x_0}$), and $\sqrt{x}$ sharpness witnesses.

## Formalization Notes

This document records mathematical statement discrepancies and proof-presentation notes observed
during the Lean 4 formalization of Songyan Luo and Yunxin Zhang, *"Minkowski-Type Wasserstein
Metrics and Barycenters for Location-Scale Mixtures with Application to Domain Adaptation"*
(`arXiv:2606.26482` / `arXiv:2606.26482v1`, `2026-06-25`; source file
`ex_article_my.tex`). Each statement-level mathematical
discrepancy below is accompanied by a compiling Lean 4 counterexample on genuine mathematical
carriers (together with a sharp repaired theorem where applicable), while proof-presentation notes
record omitted steps or typos inside source proofs under standard Lean axioms.

---

### 1. Section 2.2 (`ex_article_my.tex`, line 404): Multivariate Gaussian Density Display

- **Source text**: Displays the density of $\mathcal{N}(\mathbf{m}, \Sigma)$ for
  $\Sigma \in \mathbb{S}_{\ge 0}^n$ as
  $$g_{\mathbf{m},\Sigma}(\mathbf{x}) \coloneqq (2\pi)^{-n/2} |\Sigma|^{-n/2}
    e^{(\mathbf{x}-\mathbf{m})^{\mathrm{T}}\Sigma^{-1}(\mathbf{x}-\mathbf{m})}.$$
- **Discrepancy**: The exponent omits the factor $-\frac{1}{2}$, the determinant exponent is written
  $-n/2$ rather than $-1/2$, and positive definiteness ($\Sigma \in \mathbb{S}_{++}^n$) is required
  for $\mathcal{N}(\mathbf{m}, \Sigma)$ to have a density with respect to Lebesgue measure. Even for
  $n = 1$, $\mathbf{m} = 0$, $\Sigma = I_1$, the literal expression integrates to $+\infty \neq 1$.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/OptimalCouplings.lean`):
  - `erratum_literal_gaussian_density_lintegral_top`: proves on `EuclideanSpace ℝ (Fin 1)` that the
    literal density integrates to `⊤ ≠ 1`.
  - `multivariateGaussian_eq_withDensity_and_lintegral_eq_one`: proves the repaired density
    formula $(2\pi)^{-n/2} (\det \Sigma)^{-1/2} \exp(-\frac{1}{2}\langle \mathbf{x}-\mathbf{m},
    \Sigma^{-1}(\mathbf{x}-\mathbf{m})\rangle)$ with Lebesgue integral `1` for `S.PosDef`.

### 2. Section 2.2 (`ex_article_my.tex`, line 408): Missing Square on Mean Difference in $W_2^2$

- **Source text**: States
  $$W_2(\mu_0, \mu_1)^2 = \|\mathbf{m}_0 - \mathbf{m}_1\|_2 +
    \operatorname{Tr}(\Sigma_0 + \Sigma_1 - 2(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}).$$
- **Discrepancy**: The term $\|\mathbf{m}_0 - \mathbf{m}_1\|_2$ is missing its square exponent
  (which is written with exponent $2$ later in Lemma 5.2, line 882).
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/OptimalCouplings.lean`):
  - `erratum_literal_gaussian_w2_sq_counterexample`: proves on `EuclideanSpace ℝ (Fin 2)` with
    $\mu_0 = \mathcal{N}(0, I_2)$ and $\mu_1 = \mathcal{N}(2e_0, I_2)$ that
    $W_2(\mu_0, \mu_1)^2 = 4 \neq 2$.
  - `wassersteinEDist_two_multivariateGaussian_rpow_two_eq`: proves the repaired Bures–Wasserstein
    identity with `‖m₀ - m₁‖ ^ 2`.

### 3. Section 3 (Lemma 3.3, lines 465–472): Boundary Weight Converse

- **Source text**: States that for a fixed $\boldsymbol{\lambda} \in \Delta^J$ and increasing
  bijection $\varphi : [0, \infty) \to [0, \infty)$, $\varphi \in \mathrm{MI}$ if and only if the
  discrete generalized Minkowski inequality holds for weight vector $\boldsymbol{\lambda}$.
- **Discrepancy**: If $\boldsymbol{\lambda}$ is a boundary vertex of $\Delta^J$ supported at a
  single index (e.g., $\boldsymbol{\lambda} = (1, 0) \in \Delta^2$), the generalized Minkowski
  inequality degenerates to $x_1 + y_1 \le x_1 + y_1$ for every strictly increasing bijection
  $\varphi : [0, \infty) \to [0, \infty)$, including non-convex functions such as
  $\varphi(x) = \sqrt{x} \notin \mathrm{MI}$.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/MixtureMetrics.lean`):
  - `boundary_weight_sqrt_counterexample`: exhibits $\boldsymbol{\lambda} = (1, 0)$ and
    $\varphi(x) = \sqrt{x}$ satisfying the discrete generalized Minkowski inequality while
    `¬ Real.IsMatkowskiMinkowski Real.sqrt`.
  - `isMatkowskiMinkowski_iff_sum_add_le`: proves the equivalence assuming $\boldsymbol{\lambda}$
    has at least two strictly positive coordinates.

### 4. Section 4.1 (Theorem 4.1 Proof, lines 682 and 691): Proof Weight Factor

- **Source text**: In the proof of Theorem 4.1, line 682 writes
  $\gamma'_{j_0,j_1} \coloneqq \frac{1}{w'_{j_0,j_1}} \sum_{j \in \Lambda_{0,j_0} \cap
  \Lambda_{1,j_1}} \gamma_j$, and line 691 writes a single sum
  $\sum_{j=1}^J w'_j \varphi(W_\varphi^d(\mu_{0,j'_0}, \mu_{1,j'_1}))$.
- **Discrepancy**: The statement of Theorem 4.1 holds as stated, but the proof display at line 682
  omits the mixture weight $\lambda_j$ inside the sum (without which $\gamma'_{j_0,j_1}$ need not
  have total mass $1$ or sum with weights $w'_{j_0,j_1}$ to $\gamma'$), and line 691 writes a
  single sum over $j$ in place of the double sum over $(j_0, j_1)$.
- **Formalized proof** (`Papers/arxiv-2606.26482/TwoMarginalDecomposition.lean` and
  `Papers/arxiv-2606.26482/TwoMarginalEquivalence.lean`): proves Theorem 4.1 cleanly using the
  weighted conditional couplings $\frac{1}{w'_{j_0,j_1}} \sum_{j \in \Lambda_{j_0, j_1}}
  \lambda_j \gamma_j$ and the double sum over $(j_0, j_1)$.

### 5. Section 4.2 (Lemma 4.2, lines 702–743): Properness Requirement

- **Source text**: Assumes only that $(\mathcal{X}, d)$ is a locally compact Polish metric space
  and concludes existence of a Borel measurable selection minimizing
  $y \mapsto \sum_{k=0}^{K-1} \tau_k \varphi(d(y, x_k))$.
- **Discrepancy**: Local compactness and Polishness do not guarantee that closed bounded balls are
  compact (`ProperSpace`), so the objective need not attain its infimum in $\mathcal{X}$.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/MultimarginalBarycenters.lean`):
  - `erratum_barycenterMap_not_properSpace`: proves that on the locally compact Polish space
    $\mathcal{X} = \mathbb{R} \setminus \{0\}$ with $K = 2$, $\boldsymbol{\tau} = (1/2, 1/2)$,
    $\varphi(x) = x^2$, and $(-1, 1) \in \mathcal{X}^2$, no minimizer exists in $\mathcal{X}$.
  - `exists_borelBarycenterMap`: proves existence of a Borel measurable barycenter selection under
    `[ProperSpace X]`.

### 6. Section 4.2 (Theorem 4.3, lines 744–784): Infimum Placement

- **Source text**: Writes the multimarginal objective with $\inf_{x \in \mathcal{X}}$ outside the
  integral over $\mathcal{X}^K$:
  $$\inf_{\gamma \in \Pi(\mu_0, \dots, \mu_{K-1})} \inf_{x \in \mathcal{X}}
    \int_{\mathcal{X}^K} \sum_{k=0}^{K-1} \tau_k \varphi(d(x, x_k))\,d\gamma.$$
- **Discrepancy**: Placing $\inf_{x \in \mathcal{X}}$ outside the integral treats $x$ as a constant
  point rather than a Borel barycenter $T(x_0, \dots, x_{K-1})$ varying over $\mathcal{X}^K$. For
  $\mu_0 = \mu_1 = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ on $\mathbb{R}$ with
  $\boldsymbol{\tau} = (1/2, 1/2)$ and $\varphi(t) = t^2$, the literal objective takes its minimum
  value $1$ at both the diagonal coupling $\gamma_{\mathrm{diag}}$ (whose pushforward under
  $(x_0 + x_1)/2$ is $\mu_0$, not the $W_2$-barycenter) and the antidiagonal coupling
  $\gamma_{\mathrm{anti}}$ (whose pushforward is $\delta_0$).
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/MultimarginalBarycenters.lean`):
  - `erratum_thm43_iInf_outside_integral`: verifies the literal objective yields `1` on both
    $\gamma_{\mathrm{diag}}$ and $\gamma_{\mathrm{anti}}$, whereas the repaired integrand
    (`barycenterMultiCost`) yields `0` on $\gamma_{\mathrm{diag}}$ and `1` on $\gamma_{\mathrm{anti}}$.
  - `isPhiWassersteinBarycenter_map_borelBarycenter` and
    `exists_isMultiCoupling_isMinOn_map_eq_of_isPhiWassersteinBarycenter`: prove the equivalence
    using `barycenterMultiCost` with `⨅` inside the integral.

### 7. Section 4.2 (Theorem 4.6, line 847): Sparsity of All Minimizers

- **Source text**: States that *any* minimizer $\mathbf{w}^\ast$ of the discrete multimarginal
  problem has at most $\sum_{k=0}^{K-1} J_k - K + 1$ nonzero entries.
- **Discrepancy**: The feasible discrete multi-coupling polytope can have an entire positive-dimensional
  optimal face; convex combinations of distinct optimal extreme-point couplings remain optimal while
  exceeding the support bound.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/MultimarginalBarycenterMixtures.lean`):
  - `erratum_multimarginal_any_minimizer_sparsity`: on `EuclideanSpace ℝ (Fin 2)` with $K = 2$,
    $J_0 = J_1 = 2$, $\varphi(t) = t^2$, and uniform two-point Dirac mixtures supported on
    $\{(-1, 0), (1, 0)\}$ and $\{(0, -1), (0, 1)\}$, exhibits an optimal discrete coupling with
    $4 > 2 + 2 - 2 + 1 = 3$ nonzero entries.
  - `exists_sparse_isMinOn_discreteMultiObj` and `exists_sparse_admissibleMultiMixture_minimizer`:
    prove the *existence* of a sparse optimal discrete coupling and sparse admissible mixture
    minimizer with at most $\sum_k J_k - K + 1$ positive entries.

### 8. Section 4.2 (Theorem 4.6, lines 848–852): Free vs. Mixture-Restricted Barycenters

- **Source text**: Asserts that $\bar{\nu} = T_{\#} \bar{\gamma}$ is a barycenter of
  $(\nu_0, \dots, \nu_{K-1})$ in the full space $\mathcal{P}_\varphi^d(\mathcal{X})$.
- **Discrepancy**: The mixture-coupling infimum $\mathrm{MW}_{\mathcal{A},\varphi}^{d,T}$
  minimizes only over mixture-structured multi-couplings in $\mathrm{ADM}(\nu_0, \dots, \nu_{K-1})$,
  so its pushforward $\bar{\nu} \in \mathcal{M}(\mathcal{A})$ is optimal among measures admitting
  such a mixture-coupled transport (equivalently, among $T$-pushforwards of mixture couplings),
  and need not be a global Wasserstein barycenter over all of $\mathcal{P}_\varphi^d(\mathcal{X})$
  because $\mathcal{M}(\mathcal{A})$ is not closed under general Wasserstein barycenters.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/MultimarginalBarycenterMixtures.lean`
  and `Papers/arxiv-2606.26482/MultimarginalBarycenterErrata.lean`):
  - `erratum_multimarginal_free_vs_mixture_barycenter`: constructs 1D nondegenerate Gaussian
    mixtures $\nu_0 = \frac{1}{2}\mathcal{N}(-100, 1/100) + \frac{1}{2}\mathcal{N}(100, 1/100)$
    and $\nu_1 = \mathcal{N}(0, 1)$ whose mixture-restricted barycenter
    $\nu_B = \frac{1}{2}\mathcal{N}(-50, (11/20)^2) + \frac{1}{2}\mathcal{N}(50, (11/20)^2)$
    has strictly higher weighted $W_2^2$-cost than the non-mixture midpoint pushforward
    $\nu_{\mathrm{free}} = (T_{\mathrm{mid}})_{\#} \gamma_{\mathrm{free}}$ of the folded-Gaussian
    coupling $\gamma_{\mathrm{free}} = \frac{1}{2}(g_-)_{\#}\nu_1 + \frac{1}{2}(g_+)_{\#}\nu_1$
    with $g_\pm(w) = (\pm 100 + w/10, \pm |w|)$.
  - `isMixturePhiWassersteinBarycenter_map_borelBarycenter` and
    `exists_mixtureBarycenter_decomp_of_isMixturePhiWassersteinBarycenter`: prove the equivalence
    for mixture-restricted barycenters (`IsMixturePhiWassersteinBarycenter`).

### 9. Section 5.1 (Lemma 5.2, lines 871–890): Positive-Definite Covariance for Equality

- **Source text**: Assumes only $\Sigma \in \mathbb{S}_{\ge 0}^n$ (and arbitrary matrices $A_i$),
  and characterizes equality in the Dowson–Landau lower bound via the map
  $T(\mathbf{x}) = \Sigma_0^{-1/2}(\Sigma_0^{1/2}\Sigma_1\Sigma_0^{1/2})^{1/2}\Sigma_0^{-1/2}
  (\mathbf{x} - \mathbf{m}_0) + \mathbf{m}_1$ satisfying $T_\#\mu_0 = \mu_1$.
- **Discrepancy**: When $\Sigma_0$ is singular, $\Sigma_0^{-1/2}$ does not exist; moreover, even
  if $\Sigma_0^{-1/2}$ is replaced by any matrix $B$ (e.g., the Moore–Penrose pseudoinverse),
  equality can hold in the Dowson–Landau bound while the map fails to push $\mu_0$ onto $\mu_1$.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/AffineTransportSufficiency.lean`):
  - `erratum_dowsonLandau_singular_eq_witness`: for $\mu = \frac{1}{2}(\delta_{e_0} + \delta_{-e_0})$
    on $\mathbb{R}^2$, $A_0 = I_2$, and $A_1 = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0
    \end{smallmatrix}\bigr)$, shows $W_2(\mu_0, \mu_1)^2 = 2$ equals the Dowson–Landau bound `2`,
    while $\Sigma_0$ is singular and the map pushes $\mu_0$ to $\delta_0 \neq \mu_1$.
  - `dowsonLandau_eq_iff_map`: proves the equivalence for `(TauCeti.covMatrix μ).PosDef` and
    `A₀.det ≠ 0`.

### 10. Section 5.1 (Remark 4, lines 891–893): Tightness Converse vs. Elliptical Distributions

- **Source text**: States that if the Dowson–Landau inequality in Lemma 5.2 is tight for all
  $A_0, A_1 \in \mathbb{S}_{++}^n$, then $\mu$ is a shift of a spherically invariant distribution
  almost surely.
- **Discrepancy**: Any non-degenerate anisotropic elliptical distribution—such as an anisotropic
  Gaussian $\mathcal{N}(0, \mathrm{diag}(4, 1))$—achieves exact Dowson–Landau tightness for all
  $A_0, A_1 \in \mathbb{S}_{++}^n$ (since all its affine pushforwards remain Gaussian), yet is not
  a shift of any $O(n)$-invariant distribution. (In Cuesta-Albertos et al. [1993], spherical
  invariance requires an isotropic covariance / norm condition in addition to affine family tightness.)
- **Lean counterexample** (`Papers/arxiv-2606.26482/AffineTransportSufficiency.lean`):
  - `erratum_remark53_elliptical_not_spherical`: proves that $\mu = \mathcal{N}(0, \mathrm{diag}(4, 1))$
    on `EuclideanSpace ℝ (Fin 2)` satisfies exact Dowson–Landau tightness for all
    $A_0, A_1 \in \mathbb{S}_{++}^2$ and shifts $\mathbf{b}_0, \mathbf{b}_1$, yet is not a shift
    of any $O(2)$-invariant measure.

### 11. Section 5.1 (Theorem 5.3 Step 1 Proof, line 924): Local Lipschitz Step

- **Source text**: Step 1 of the proof asserts that because $\tilde{c} \in C(\mathbb{R}^n)$ is
  $C^2$ outside a finite set $\mathfrak{S}$, it is locally Lipschitz on $\mathbb{R}^n$.
- **Discrepancy**: Continuity everywhere and $C^2$-smoothness outside a finite set do not imply
  local Lipschitzness at the exceptional points. The statement of Theorem 5.3 itself holds.
- **Lean counterexample & proof repair** (`Papers/arxiv-2606.26482/AffineCostCharacterization.lean`):
  - `erratum_thm54_continuous_c2_compl_finite_not_locLipschitz`: proves on
    `EuclideanSpace ℝ (Fin 1)` that $\tilde{c}(z) = \sqrt{\|z\|}$ is continuous everywhere and
    $C^2$ outside $\{0\}$, yet fails to be locally Lipschitz near $0$.
  - `affine_optimal_cost_separable_convex`: proves Theorem 5.3(i) directly without this step via
    local Rockafellar potentials and two-sided first-order bounds.

### 12. Section 5.2 (1D Gaussian Marginal Display, line 1060): 1D Gaussian Normalization Constant

- **Source text**: Defines $\tilde{g}_i(t) \coloneqq \sqrt{2\pi} s_i^{-1} e^{-t^2 / (2 s_i^2)}$.
- **Discrepancy**: The factor $\sqrt{2\pi}$ appears in the numerator instead of the denominator
  $(\sqrt{2\pi} s_i)^{-1}$, so $\int_{\mathbb{R}} \tilde{g}_i(t)\,dt = 2\pi \neq 1$, scaling
  the 1D Gaussian marginal display by $2\pi$.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/GaussianWeightedTransport.lean`):
  - `erratum_thm56_gaussian_density_constant`: proves for every $s > 0$ that
    $\int g_{\mathrm{lit}} = 2\pi \neq 1$ and $\int t^2 g_{\mathrm{lit}}(t)\,dt = 2\pi s^2$,
    whereas the normalized density `gaussianPDFReal 0 s^2` integrates to $1$ with second moment $s^2$.

### 13. Section 5.2 (Lemma 5.4, lines 1063–1070): Countable Product ($n = +\infty$) Boundedness

- **Source text**: States that for $n \in \mathbb{N}_+ \cup \{+\infty\}$, Polish metric spaces
  $(\mathcal{X}_i, d_i)$, $\varphi \in \mathrm{MI}$, and $\boldsymbol{\lambda} \in \Delta_+^n$,
  the expression $d_{\mathbf{d}}^{\boldsymbol{\lambda}}(\mathbf{x}, \mathbf{y}) \coloneqq
  \varphi^{-1}\!\bigl(\sum_{i=1}^n \lambda_i \varphi(d_i(x_i, y_i))\bigr)$ defines a finite
  metric on $\prod_{i=1}^n \mathcal{X}_i$.
- **Discrepancy**: For finite $n \in \mathbb{N}_+$, this holds unconditionally. When $n = +\infty$
  and the coordinate metrics $d_i$ are unbounded, the infinite series
  $\sum_{i=1}^\infty \lambda_i \varphi(d_i(x_i, y_i))$ can diverge to $+\infty$, so
  $d_{\mathbf{d}}^{\boldsymbol{\lambda}}$ need not be finite-valued without a boundedness
  hypothesis.
- **Lean repair** (`Papers/arxiv-2606-26482/WeightedProductMetrics.lean`):
  - `weightedPhiProductMetricSpace`: constructs the finite `MetricSpace` unconditionally for
    finite products.
  - `countableProductPhiEMetric`: constructs an unconditional extended metric space
    (`EMetricSpace`) for countable products ($n = +\infty$) using $\mathbb{R}_{\ge 0}\cup\{+\infty\}$-valued sums.
  - `countableProductPhiMetric`: constructs a finite `MetricSpace` for countable products under
    a uniform coordinate diameter bound.

### 14. Section 5.2 (Theorem 5.5, line 1085): Non-Diagonal Optimality

- **Source text**: Claims that under $\lambda_j = 1/n$ and $\eta_j = 1$ for all $j$, the Gaussian
  $W_2$-map $T(\mathbf{x}) = A\mathbf{x} + \mathbf{b}$ remains optimal for
  $\varphi \circ d_{\boldsymbol{\eta}}^{\boldsymbol{\lambda}}$ even when $A \notin \mathbb{D}_{>0}^n$,
  for arbitrary $\varphi \in \mathrm{MI} \cap C^2([0, \infty))$.
- **Discrepancy**: Unless $\varphi(t) = \kappa t^2$ (so $\varphi \circ d_{\boldsymbol{\eta}}^{\boldsymbol{\lambda}}$
  is a multiple of $\|\cdot\|_2^2$, which is rotation-invariant), a non-diagonal $A$ violates the
  separability characterization of Theorem 5.3 and need not even have a cyclically monotone graph.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/GaussianWeightedTransport.lean`):
  - `erratum_thm56_nondiagonal_not_optimal`: on `EuclideanSpace ℝ (Fin 2)` with $\varphi(t) = t^4$,
    uniform weights $(1/2, 1/2)$, $\eta = (1, 1)$, $\Sigma_0 = I_2$, $\Sigma_1 =
    \bigl(\begin{smallmatrix} 10 & 6 \\ 6 & 10 \end{smallmatrix}\bigr)$, and $A =
    \bigl(\begin{smallmatrix} 3 & 1 \\ 1 & 3 \end{smallmatrix}\bigr) \notin \mathbb{D}_{>0}^2$,
    proves $T$ fails 3-point cyclical monotonicity and is not an optimal transport map.
  - `isBddBelowOptimalTransportMap_weightedPhi_of_diag` and
    `weightedPhiWasserstein_gaussian_diagonal_eq`: prove optimality and the convolution formula for
    every $\varphi \in \mathrm{MI}$ whenever $A \in \mathbb{D}_{>0}^n$.
  - `weightedPhiWasserstein_gaussian_sq_eq`: proves optimality and the closed form for arbitrary
    $\Sigma_0, \Sigma_1 \in \mathbb{S}_{++}^n$ when $\varphi(t) = \kappa t^2$ ($\kappa > 0$) with
    uniform weights and $\eta_i = 1$.

### 15. Section 5.2 (Remark 12, line 1174): Jensen Direction in the $p > 1$ Mixture Bound

- **Source text**: States the upper bound
  $$MW_p^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1) \le
    W_p^{\boldsymbol{\lambda}, \boldsymbol{\eta}}(\nu_0, \nu_1) +
    2^{3/2} \pi^{-1/(2p)} \Gamma\!\left(\tfrac{p+1}{2}\right)^{1/p}
    \sum_{i \in \{0, 1\}} \sum_{j_i=1}^{J_i} \lambda_{i, j_i}
      \left(\sum_{j=1}^n \lambda_j \eta_j^p s_{i, j_i, j}^p\right)^{1/p}.$$
- **Discrepancy**: Applying Lemma 5.6 yields
  $\sum_{i \in \{0,1\}} \bigl(\sum_{j_i} \lambda_{i,j_i} \sum_j \lambda_j \eta_j^p s_{i,j_i,j}^p\bigr)^{1/p}$
  with the $1/p$ exponent outside the $\lambda_{i,j_i}$-expectation. By concavity of $t \mapsto t^{1/p}$
  for $p > 1$, pulling $(\cdot)^{1/p}$ inside $\sum_{j_i} \lambda_{i,j_i}$ makes the bound *smaller*,
  reversing Jensen's inequality.
- **Lean counterexample & repair** (`Papers/arxiv-2606.26482/GaussianMixtureErrata.lean` and
  `Papers/arxiv-2606.26482/GaussianMixtureTransport.lean`):
  - `erratum_remark510_p_power_jensen`: exhibits 1-dimensional diagonal Gaussian mixtures at $p = 2$
    violating the literal inequality (`MW > W + rhs_lit`).
  - `remark510_rpow_bound_corrected`: proves the sharp bound with the $1/p$ exponent outside
    $\sum_{j_i} \lambda_{i,j_i}$ for all $p \ge 1$.

---

### Minor Typographical Note

- In Section 6.1 (Algorithm 1, `ex_article_my.tex`, line 1207), the M-step weight update prints
  $\lambda_j \leftarrow \pi_k / n_d$ where $k$ is an unbound index; the intended update is
  $\lambda_j \leftarrow \pi_j / n_d$, which is implemented in `emStep`
  (`Papers/arxiv-2606.26482/DomainAdaptation.lean`).
