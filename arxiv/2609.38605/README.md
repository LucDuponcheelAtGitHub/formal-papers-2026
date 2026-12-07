# Quasi-Einstein Metrics from Hořava Gravity (`arXiv:2609.38605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge Bellorín, *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`, `quasiEinstein.tex`).

## Formalization Notes

This document records statement discrepancies found while formalizing Jorge Bellorín, *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`, `quasiEinstein.tex`).

### 1. Positivity Condition $\alpha / \beta < 1$ in the Forward Quasi-Einstein Claim (`quasiEinstein.tex:201-213`, Eqs. (2.14)–(2.15))

- **Compiled source statements**:
  - Section 1 (`quasiEinstein.tex:84-98`, Eqs. (1.3)–(1.4)) defines the $m$-Bakry–Émery Ricci tensor ${R_f^m}_{ij} = R_{ij} + \nabla_{ij} f - \frac{1}{m}\nabla_i f \nabla_j f$ explicitly for $0 < m \leq \infty$, noting that $m \to \infty$ gives the gradient Ricci soliton equation.
  - Section 2 (`quasiEinstein.tex:201-213`, Eqs. (2.14)–(2.15)) substitutes $N = e^{-f}$ into Eq. (2.13) and obtains
    $$R_{ij} + \nabla_{ij} f - \frac{1}{m}\nabla_i f \nabla_j f = \frac{\gamma}{m} g_{ij}, \qquad m = (1 - \alpha/\beta)^{-1},$$
    concluding unconditionally that any static-orthogonal solution of the large-distance Hořava effective action is a quasi-Einstein metric.
- **Note**: Because Eq. (1.3) requires $0 < m \leq \infty$, the identification $m = (1 - \alpha/\beta)^{-1}$ yields a positive finite parameter $0 < m < \infty$ only when $\beta \neq 0$ and $\alpha / \beta < 1$, and yields the $m = \infty$ gradient Ricci soliton boundary when $\alpha = \beta \neq 0$. When $\alpha / \beta > 1$ (including the region $1 < \alpha / \beta < 2$ where both $0 < \alpha, \beta$ and $2\beta - \alpha > 0$ hold), Eq. (2.15) gives $m < 0$.
- **Counterexample (standard Lean axioms)**: `Papers.arxiv_2609_38605.counterexample_staticHorava_not_quasiEinstein` (`Papers/arxiv-2609.38605/Witnesses.lean`) constructs an explicit static-orthogonal Hořava solution on the non-flat three-dimensional product $\mathbb{R} \times S^2$ with coupling constants $(\alpha, \beta, \Lambda) = (3, 2, -1/2)$ (so $0 < \alpha$, $0 < \beta$, $\alpha \neq \beta$, $2\beta - \alpha = 1 \neq 0$, and $0 < \alpha < 2\beta$) and smooth positive non-constant lapse $N(t, x) = e^{-\sqrt{2}\,t}$, for which `horavaDimParam 3 2 = -2 < 0` and $\mathrm{Ric}_{-\log N}^{m'} \neq k' g$ for every $m', k' \in \mathbb{R}$ with $m' > 0$.
- **Amended formalization**:
  - `Papers.arxiv_2609_38605.horava_to_bakryEmeryRicciDim_algebraic` isolates the unrestricted algebraic $m$-Bakry–Émery identity for any $\beta \neq 0$, $\alpha \neq \beta$, and $2\beta - \alpha \neq 0$.
  - `Papers.arxiv_2609_38605.horava_to_quasiEinstein` and `Papers.arxiv_2609_38605.staticOrthogonal_iff_quasiEinstein_and_potentialEq` incorporate the sharp positivity hypothesis $\alpha / \beta < 1$ (from which $2\beta - \alpha \neq 0$ and $0 < m$ follow).
  - `Papers.arxiv_2609_38605.horava_to_isGradientRicciSoliton_of_eq` and `Papers.arxiv_2609_38605.isGradientRicciSoliton_to_horava` formalize the $\alpha = \beta \neq 0$ ($m = \infty$) steady gradient Ricci soliton boundary separately.

## Source & Attribution

- **Title**: *Quasi-Einstein metrics from Horava gravity*
- **Author(s)**: Jorge Bellorin
- **Copyright**: Copyright © 2026 Jorge Bellorin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38605 (`arXiv:2609.38605v1`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, field-equation reductions, logarithmic lapse equivalences, forward and converse theorems, steady-soliton boundary specializations, and concrete Riemannian manifold witnesses/counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2609_38605` on canonical `Mathlib`, `TauCeti`, and `PaperLib` Riemannian geometry carriers (`ContMDiffRiemannianMetric`, `leviCivitaConnection`, `bakryEmeryRicciDim`, `IsGradientRicciSoliton`, `hessian`, `laplaceBeltrami`, `mgradient`, `lieDerivMetric`).

Formalization notes on parameters and domains:
- The three-dimensional equivalence between the static-orthogonal field equations (2.7)–(2.8) and the reduced system (2.10), (2.13) uses the spatial dimension assumption $\dim M = 3$ (from Eq. (2.1)) and non-degeneracy $2\beta - \alpha \neq 0$ (from Eq. (2.11)). The necessity of $\dim M = 3$ for generic couplings is proved in `dim_three_necessary_of_reduced_and_hamiltonian` and witnessed on $\mathbb{R} \times \mathbb{H}^3$ in `counterexample_fourDim_reduced_not_static`.
- As documented in `## Formalization Notes`, Section 1 (Eq. (1.3)) restricts the $m$-Bakry–Émery Ricci tensor to $0 < m \le \infty$, so the Section 2 forward claim with $m = (1 - \alpha/\beta)^{-1}$ requires $\beta \neq 0$ and $\alpha / \beta < 1$ (with $\alpha = \beta \neq 0$ giving the $m = \infty$ steady gradient Ricci soliton limit, and $1 < \alpha / \beta < 2$ disproved on $\mathbb{R} \times S^2$).

## Module Map

- `Papers/arxiv-2609.38605.lean`: Root export module for `Papers.arxiv_2609_38605`.
- `Papers/arxiv-2609.38605/Defs.lean`: Einstein and quasi-Einstein metric predicates (`IsEinsteinMetric`, `IsQuasiEinstein`), DeWitt supermetric (`supermetric`, `supermetricContract`), ADM extrinsic curvature (`extrinsicCurvature`), effective Lagrangian density (`horavaLagrangianDensity`), full time-dependent field equations (`IsTimeDependentHoravaSolution`), static-orthogonal equations (`IsStaticOrthogonalHoravaSolution`), and reduced equations (`LapseHelmholtzEq`, `ReducedHamiltonianEq`, `ReducedMetricEq`, `PotentialLaplaceEq`, `horavaGamma`, `horavaDimParam`).
- `Papers/arxiv-2609.38605/StaticEquations.lean`: Reduction of the time-dependent equations under staticity and vanishing shift (`extrinsicCurvature_eq_zero_of_static_orthogonal`, `isTimeDependentMomentumConstraint_of_static_orthogonal`, `isTimeDependentHoravaSolution_iff_staticOrthogonal`), trace equations in general dimension (`trace_staticMetricEom_eq`), 3D equivalence (`staticOrthogonal_iff_reduced`), and dimension-3 necessity (`dim_three_necessary_of_reduced_and_hamiltonian`).
- `Papers/arxiv-2609.38605/ChangeOfVariable.lean`: Smoothness and inversion for $N = e^{-f}$ and $f = -\log N$, first- and second-order Riemannian calculus (`mgradient_exp_neg`, `hessian_exp_neg`, `laplaceBeltrami_exp_neg`, `mgradient_neg_log`, `hessian_neg_log`, `laplaceBeltrami_neg_log`), and pointwise equivalences for Eqs. (2.10), (2.12), (2.13), (2.14), and (2.16).
- `Papers/arxiv-2609.38605/QuasiEinsteinEquiv.lean`: Main forward theorems (`horava_to_bakryEmeryRicciDim_algebraic`, `horava_to_quasiEinstein`, `horava_to_quasiEinstein_of_vanishing_cosmological`, `horava_to_isGradientRicciSoliton_of_eq`), converse theorems and parameter identification (`quasiEinstein_to_horava`, `quasiEinstein_exists_horava_params`, `isGradientRicciSoliton_to_horava`), sharp equivalences (`staticOrthogonal_iff_quasiEinstein_and_potentialEq`, `staticOrthogonal_iff_quasiEinstein_and_potentialEq_of_ne_zero`, `staticOrthogonal_iff_isGradientRicciSoliton_of_eq`), and time-dependent static-orthogonal liftings (`timeDependentHorava_iff_quasiEinstein_and_potentialEq`).
- `Papers/arxiv-2609.38605/Witnesses.lean`: Non-flat 3D finite-$m$ witness on $\mathbb{R} \times \mathbb{H}^2$ (`witness_quasiEinstein_upperHalfSpaceProd`), 3D $\alpha = \beta$ steady-soliton witness on $\mathbb{R}^3$ (`witness_steadySoliton_boundary`), $\mathbb{R} \times S^2$ counterexample for $\alpha / \beta > 1$ (`counterexample_staticHorava_not_quasiEinstein`), and 4D $\mathbb{R} \times \mathbb{H}^3$ dimension sharpness counterexample (`counterexample_fourDim_reduced_not_static`).
- `## Formalization Notes`: Formalization note and counterexample analysis for the $\alpha / \beta < 1$ coupling condition.
