# Optimal $C^{1,\beta-1}$ Regularity for Minimizers of the Alt–Phillips Problem (`arXiv:2607.08685`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Short Proof of Optimal Regularity for minimizers of the Alt-Phillips Problem*
- **Author(s)**: Kunyi (Mark) Ma
- **Copyright**: Copyright © 2026 Kunyi (Mark) Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08685 (`arXiv:2607.08685v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, propositions, corollaries, and the main optimal regularity theorem in `main.tex` (`arXiv:2607.08685`) for arbitrary dimension $d \ge 1$ and Alt–Phillips exponent $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma} \in (1, 2)$.

All theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external postulates. General Sobolev rescaling, Campanato oscillation decay, and interior Poisson gradient Hölder regularity lemmas reside in reusable `PaperLib.Analysis.FreeBoundary.*` modules (`Rescaling`, `CampanatoPerturbation`, `PoissonGradientHolder`), while all Alt–Phillips definitions, variational arguments, dichotomy, stopping-time Harnack/$\beta$-growth bounds, positivity-set PDE estimates, and optimal $C^{1,\beta-1}_{\mathrm{loc}}(B_1)$ regularity live inside `namespace Papers.arxiv_2607_08685`.

## Canonical Mathematical Carriers

- Ambient domain and measure: `EuclideanSpace ℝ (Fin d)` ($d \ge 1$) with Lebesgue measure `volume` and open Euclidean balls `TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin d))` and `⟨Metric.ball x r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))`.
- Sobolev space and weak derivatives: `W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2`, value map `W1p.value`, weak gradient `W1p.gradient`, zero-trace submodule `w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2`, and domain restriction `W1p.restrictL`.
- Pointwise representative: Lebesgue-point representative `TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)`.
- Perturbed Dirichlet and Alt–Phillips energies: `PDE.perturbedDirichletEnergy`, `PDE.IsPerturbedDirichletMinimizer`, `altPhillipsExponent`, `altPhillipsPotential`, `altPhillipsEnergy`, and `IsAltPhillipsMinimizer`.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_08685`) | Module |
|:--- |:--- |:--- |
| Section 1 ($\beta$, $u_+^\gamma$, $\mathcal{J}^\gamma$) | `altPhillipsExponent`, `altPhillipsPotential`, `altPhillipsEnergy`, `IsAltPhillipsMinimizer` | `Defs.lean` |
| Lemma `lem:Hölder_lemma` | `holder_lemma` | `HolderRegularity.lean` |
| Proposition `prop:Hölder_proposition` | `holder_proposition`, `holder_proposition_norm` | `HolderRegularity.lean` |
| Corollary `cor:Hölder_cor` | `holder_cor_lambda`, `holder_cor`, `holder_cor_closedBall`, `holder_cor_norm` | `HolderRegularity.lean` |
| Proposition `prop:dichotomy_argument` | `dichotomy_argument_lambda`, `dichotomy_argument` | `Dichotomy.lean` |
| Lemma `lem:staying_away_from_zero` | `staying_away_from_zero` | `StayingAwayFromZero.lean` |
| Proposition `prop:Harnack_and_beta_growth` | `harnack_and_beta_growth_lambda`, `harnack_and_beta_growth` | `HarnackBetaGrowth.lean` |
| Positivity-set Euler–Lagrange & $C^{1,\beta-1}$ estimate | `weakPoisson_of_isPerturbedDirichletMinimizer_pos`, `norm_gradient_restrict_halfBall_le`, `gradient_holder_and_norm_on_pos_ball` | `PositiveSetPoisson.lean` |
| Theorem `thm:optimal_regularity` | `optimal_regularity_lambda`, `optimal_regularity`, `optimal_regularity_norm` | `OptimalRegularity.lean` |

## Shared Library Modules

- `PaperLib/Analysis/FreeBoundary/Rescaling.lean`: perturbed Dirichlet energies and minimizers, affine Sobolev rescaling `rescaledUnitBallW1p` on `TauCeti.unitBallOpens`, and rescaling invariance.
- `PaperLib/Analysis/FreeBoundary/CampanatoPerturbation.lean`: one-step Campanato decay, all-scales interior $C^{0,\alpha}$ regularity for perturbed Dirichlet minimizers, and an explicit non-constant minimizer benchmark.
- `PaperLib/Analysis/FreeBoundary/PoissonGradientHolder.lean`: single-coordinate divergence primitives, interior $C^{1,\alpha}$ gradient Hölder regularity for Poisson equations $-\Delta u = f$ on balls, weak-to-classical $C^1$ identification, and a quadratic Poisson benchmark.
