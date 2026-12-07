# Proximal R2 Priors for Structured Variance Allocation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Proximal R2 Priors for Structured Variance Allocation* (`arXiv:2610.38879v1`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Proximal R2 Priors for Structured Variance Allocation*
- **Authors**: Javier Enrique Aguilar, David Kohns, Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner
- **Copyright**: Copyright © 2026 Javier Enrique Aguilar, David Kohns, Eric Yanchenko, Shonosuke Sugasawa, Kaoru Irie, Aki Vehtari, and Paul-Christian Bürkner (retained under CC BY 4.0)
- **Source**: [arXiv:2610.38879](https://arxiv.org/abs/2610.38879) (formalized version: `arXiv:2610.38879v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties or conditions of any kind, either express or implied (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2610.38879v1`. Mathematical definitions, statements, and proofs have been translated and verified in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s and zero custom axioms.

- **Formalized in full**: Sections 2–4, Section 5.1 (data-generating processes `(H1)`/`(H2)` and evaluation metrics `rmse`, `relRmse`, `deltaElpd`), Appendix A (sampling gradients/MH ratios, Dykstra's algorithm with Boyle–Dykstra convergence, and projection vs. truncation separation), and Appendix C (all proofs for marginal asymptotics, triangular-array posterior consistency, posterior contraction, global-scale collapse, and held-out MSE/ELPD decomposition), supplemented by concrete non-degenerate interaction-model witnesses.
- **Outside deductive scope**: Empirical Monte Carlo simulation runs and benchmark dataset analyses (prostate cancer GAM, Boston Housing, Ozone, Blood Glucose) in Section 5 and Appendix B.

## Section-to-Module Map

| Source section(s) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sections 2.1–2.3 | [`ModelAndR2.lean`](Papers/arxiv_2610_38879/ModelAndR2.lean) | Scale-mixture normal kernel, law-of-total-variance $R^2$ decomposition, Beta--BetaPrime transformation, softmax and logistic-normal pushforward |
| Sections 2.4–2.5, 5.1 | [`ConstraintsAndPrior.lean`](Papers/arxiv_2610_38879/ConstraintsAndPrior.lean) | Domain ordering/ratio constraints, pairwise interaction strong heredity, GAM hierarchies, smoothed `Prox-R2` prior hierarchy, DGPs `(H1)`/`(H2)`, metrics |
| Section 3, Appendix A.1 | [`ProximalGeometry.lean`](Papers/arxiv_2610_38879/ProximalGeometry.lean) | Indicator Moreau–Yosida envelope and gradient, posterior propriety and total-variation limit ($\lambda \downarrow 0$), ball/box/half-space projections, QP equivalence, $p = 2$ closed forms, HMC/MH formulas, $R_{\max}$ and exchangeable $H_{\mathrm{int}}$ calibration |
| Appendices A.2–A.3 | [`DykstraAndProjection.lean`](Papers/arxiv_2610_38879/DykstraAndProjection.lean) | Algorithm 1 (Dykstra's algorithm), Boyle–Dykstra convergence on finite intersections of closed convex sets, projection vs. truncation separation on $[0, \infty)$ |
| Section 4.1, Appendix C.1 | [`NormalBetaPrimeMarginals.lean`](Papers/arxiv_2610_38879/NormalBetaPrimeMarginals.lean) | Normal--beta-prime marginal densities, polynomial tail asymptotic (`prop:tail`), global-scale origin rate and negative moments (`lem:global-origin`) |
| Section 4.1, Appendix C.1 | [`MarginalAsymptotics.lean`](Papers/arxiv_2610_38879/MarginalAsymptotics.lean) | Regularly varying boundary cases (`prop:origin`), logistic-normal negative moments (`lem:neg-moments`), conditional/marginal asymptotics (`prop:origin-ln`, `cor:marginal-ln`), absence of polynomial boundary behavior |
| Section 4.2, Appendix C.2 | [`PriorMassBound.lean`](Papers/arxiv_2610_38879/PriorMassBound.lean) | Triangular-array posterior setup, regularity assumptions, and uniform small-ball prior-mass lower bound (`lem:prior-mass`) |
| Section 4.2, Appendix C.2 | [`PriorMassAndConsistency.lean`](Papers/arxiv_2610_38879/PriorMassAndConsistency.lean) | Armagan--Dunson--Lee criterion (`lem:adl`) and strong posterior consistency (`thm:consistency`) |
| Section 4.2, Appendix C.3 | [`GaussianRegressionTests.lean`](Papers/arxiv_2610_38879/GaussianRegressionTests.lean) | Prediction semimetric, volumetric covering bound, likelihood-ratio testing, KL denominator bound, Gaussian regression contraction lemma |
| Section 4.2, Appendix C.3 | [`PosteriorContraction.lean`](Papers/arxiv_2610_38879/PosteriorContraction.lean) | Posterior contraction rates in Euclidean and prediction norms (`thm:contraction`) and growing-dimension interaction witness |
| Section 4.3, Appendix C.4–C.5 | [`GlobalCollapseAndElpd.lean`](Papers/arxiv_2610_38879/GlobalCollapseAndElpd.lean) | Conditional Gaussian posterior, global-scale collapse bounds (`prop:collapse`), held-out MSE / ELPD / block-diagonal decomposition, concrete witnesses |
