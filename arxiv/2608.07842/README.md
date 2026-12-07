# Resolution of a Conjecture on Shifted Rényi Divergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anay Aggarwal, *Resolution of a Conjecture on Shifted Rényi Divergence*
(`arXiv:2608.07842v1`).

## Source & Attribution

- **Title**: Resolution of a Conjecture on Shifted Rényi Divergence
- **Author**: Anay Aggarwal (Stanford University)
- **Copyright**: Copyright © 2026 Anay Aggarwal (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.07842 (`arXiv:2608.07842v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind; see
  Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_07842/` (together
  with `Papers/arxiv_2608_07842.lean`, and `README.md`) constitute an AI-generated
  formalization adapted from the source preprint, translating its mathematical definitions,
  statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope

Every definition, lemma, corollary, and theorem of `arXiv:2608.07842v1` is formalized completely in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
imported megatheorems, and zero unproved hypotheses:

1. **Orlicz–Wasserstein transport and shifted Rényi divergence**:
   - Real-valued Orlicz functions $\psi : [0, \infty) \to [0, \infty)$ (`ProbabilityTheory.IsOrliczFunction`),
     their strict monotonicity, continuity, surjectivity, and concave inverse $\psi^{-1}$
     (`ProbabilityTheory.IsOrliczFunction.invFun`), and the sub-Gaussian profile
     $\psi_2(t) = e^{t^2} - 1$ (`ProbabilityTheory.psiOrlicz 2`) with $\psi_2^{-1}(1) = \sqrt{\log 2}$.
   - Extended Luxemburg–Orlicz norm $\|Z\|_\psi$ (`ProbabilityTheory.eOrliczNorm`), Orlicz–Wasserstein
     distance $W_\psi(\mu, \nu)$ (`MeasureTheory.orliczWassersteinEDist`) over measure couplings on
     `EuclideanSpace ℝ (Fin d)` (together with its equivalence to random-variable couplings), and
     shifted Rényi divergence $R^{(w)}_{q,\psi}(\mu \Vert \nu)$ (`InformationTheory.shiftedRenyiDiv`).
   - Closed-form univariate and equal-covariance multivariate Gaussian Rényi divergences of van Erven
     and Harremoës and product additivity across independent factors
     (`PaperLib.InformationTheory.Renyi.Gaussian`, `PaperLib.InformationTheory.Renyi.DataProcessing`).
2. **Positive resolution at $q = 1$ (Kullback–Leibler case)**:
   - Sharp Orlicz-ball mean displacement inequality $\mathbb{E}\|D\| \le w\,\psi^{-1}(1)$ whenever
     $\|D\|_\psi \le w$ (`ProbabilityTheory.IsOrliczFunction.integral_norm_le_of_eOrliczNorm_le`).
   - Exact closed form
     $$R^{(w)}_{1,\psi}\!\big(\mathcal{N}(x, \sigma^2 I_d)\,\big\Vert\,\mathcal{N}(0, \sigma^2 I_d)\big) = \frac{(\|x\| - w\,\psi^{-1}(1))_+^2}{2\sigma^2}$$
     for every Orlicz function $\psi$, attained by the deterministic radial mean shrinkage
     $\mathcal{N}(c^* x, \sigma^2 I_d)$ via the Donsker–Varadhan / Gibbs variational principle
     (`InformationTheory.shiftedRenyiDiv_one_isotropicGaussian`,
     `InformationTheory.shiftedRenyiDiv_one_isotropicGaussian_attained`), establishing Conjecture B.1
     at $q = 1$ (`InformationTheory.altschulerChewiConjectureAt_one`).
3. **Negative resolution for every $q > 1$**:
   - Exact quadratic exponential moment $\mathbb{E}[\exp(D^2 / w^2)]$ for scalar Gaussians
     $D \sim \mathcal{N}(a, \tau^2)$ with $2\tau^2 < w^2$ (`ProbabilityTheory.HasLaw.integral_exp_sq_div`),
     evenness and real-analyticity of $\mu_D(\beta)^2$ and $\mu_D(\beta)$ near $\beta = 0$ with
     $\mu_D'(0) = 0$ and $\mu_D(\beta) = s - O(\beta^2)$ (`InformationTheory.analyticAt_displacementMean`,
     `InformationTheory.isBigO_sub_displacementMean`).
   - Rank-1 Gaussian perturbation family $\mu'_\beta = \mathrm{law}(X - D_\beta(X))$ with exact
     sub-Gaussian transport budget $\|D_\beta\|_{\psi_2} = w$, radial marginal
     $\mathcal{N}(\|x\| - \mu_D(\beta), (1 - \beta)^2\sigma^2)$, untouched orthogonal marginals
     $\mathcal{N}(0, \sigma^2)$, and closed-form Rényi divergence $J(\beta) = R_q(\mu'_\beta \Vert \nu)$
     (`InformationTheory.renyiDiv_perturbedGaussian`).
   - Negative initial slope $J'(0) = -q(q - 1)(\|x\| - s)^2 / \sigma^2 < 0$ in the nondegenerate
     regime $0 < s < \|x\|$, proving $R^{(w)}_{q,\psi_2}(\mu \Vert \nu) \le J(\beta) < q(\|x\| - s)^2 / (2\sigma^2)$
     for all sufficiently small $\beta > 0$ (`InformationTheory.eventually_shiftedRenyiDiv_le_perturbedRenyiObjective_lt`),
     strictly refuting Conjecture B.1 for every $q > 1$
     (`InformationTheory.not_altschulerChewiConjectureAt_of_one_lt`,
     `InformationTheory.altschulerChewiConjectureAt_iff_eq_one`).

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 1 (`lines 74–98`), Section 2 (`lines 116–126`) | [`Papers/arxiv_2608_07842/OrliczWasserstein.lean`](Papers/arxiv_2608_07842/OrliczWasserstein.lean) | `IsOrliczFunction`, `eOrliczNorm`, `orliczWassersteinEDist`, `shiftedRenyiDiv`, `AltschulerChewiConjectureAt`, Orlicz–Jensen bound |
| Section 1 (`lines 101–110`) | [`PaperLib/InformationTheory/Renyi/Gaussian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Renyi/Gaussian.lean) | Univariate and equal-covariance multivariate Gaussian Rényi divergences, product additivity `renyiDiv_pi` |
| Section 1 (`line 97`), Section 2 (`lines 128–146`) | [`Papers/arxiv_2608_07842/KLCase.lean`](Papers/arxiv_2608_07842/KLCase.lean) | Deterministic-shift transport cost, general-$q$ upper bound, exact $q = 1$ identity and attainment |
| Section 3 (`lines 158–182, 201–230`) | [`Papers/arxiv_2608_07842/GaussianBudget.lean`](Papers/arxiv_2608_07842/GaussianBudget.lean) | Scalar Gaussian quadratic exponential moment, real-analyticity and evenness of $\mu_D(\beta)$, derivative $J'(0) < 0$ |
| Section 3 (`lines 150–230`) | [`Papers/arxiv_2608_07842/RenyiCounterexample.lean`](Papers/arxiv_2608_07842/RenyiCounterexample.lean) | Rank-1 perturbation $\mu'_\beta$, marginal laws, $R_q(\mu'_\beta \Vert \nu) = J(\beta)$, strict failure for $q > 1$, complete $q \ge 1$ characterization |
| Umbrella export | [`Papers/arxiv_2608_07842.lean`](Papers/arxiv_2608_07842/) | Re-exports all paper modules and Gaussian Rényi prerequisites |
