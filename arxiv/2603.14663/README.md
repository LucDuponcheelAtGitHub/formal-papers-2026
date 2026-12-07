# Formalizing the Classical Isoperimetric Inequality in the Two-Dimensional Case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of the preprint *Formalizing the Classical Isoperimetric Inequality in the Two-Dimensional Case* (`arXiv:2603.14663`).

## Source & Attribution

- **Title**: *Formalizing the Classical Isoperimetric Inequality in the Two-Dimensional Case*
- **Author(s)**: Miraj Samarakkody
- **Copyright**: Copyright © 2026 Miraj Samarakkody (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.14663 (`arXiv:2603.14663v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional completion beyond the paper's code listings**: Every formalizable theorem, proposition, lemma, and corollary in `arXiv:2603.14663` is formalized, and the auxiliary Parseval and Wirtinger hypotheses deferred to future work in the preprint's `isoperimetric_inequality` listing are proved unconditionally for all unit-speed simple closed $C^1$ planar curves with continuous derivative. Both the analytic circle equality characterization (tracing equality back through AM–GM and Wirtinger's inequality) and the geometric enclosed-area theorem (`4π A ≤ L²` with equality iff the trace is a circle) are formally verified.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2603_14663`.

## Section-to-Module Mapping

| Source section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 1.2 (Classical Isoperimetric Inequality) | `Papers.arxiv_2603_14663.EnclosedAreaIsoperimetric` | `enclosedRegion`, `enclosedArea`, `planar_isoperimetric_inequality`, `planar_isoperimetric_eq_iff_circle`, `simpleClosedC1Curve_isoperimetric_inequality`, `simpleClosedC1Curve_isoperimetric_eq_iff_circle`, `enclosedArea_circleCurve` |
| Section 3 (Fourier Series: Foundations) | `Papers.arxiv_2603_14663.FourierSeries` | `fourierCosCoeff`, `fourierSinCoeff`, `fourierSum`, `fourierSeries`, `fourierPartialSum`, `fourierDeriv`, `integration_cos_cos`, `integration_sin_sin`, `integration_cos_sin_zero`, `fourierSeries_uniformlyConvergence`, `fourierSeries_continuous`, `fourierSeries_integrable`, `fourierSeries_hasDerivAt` |
| Sections 4–5 (Parseval & Wirtinger) | `Papers.arxiv_2603_14663.ParsevalWirtinger` | `fourierSeries_sq`, `expand_square`, `expand_cos_sq`, `integration_of_cos_sin`, `integral_fourierSum_sq`, `parsevals_thm`, `parseval_fourierCoeff`, `fourierSeries_fourierCoeff_eq`, `wirtingers_inequality_identity`, `wirtinger_inequality`, `wirtinger_eq_iff` |
| Section 6 & Section 7 Steps 1–3 (Curves & Area) | `Papers.arxiv_2603_14663.PlanarCurves` | `SimpleClosedC1Curve`, `arcLength`, `perimeter`, `IsArcLengthParametrized`, `fParm`, `gParm`, `fParm_deriv`, `gParm_deriv`, `fParm_gParm_deriv_eq_sum_const`, `area`, `area_parametrized`, `ibp_to_fParm_gParm`, `area_simplified`, `fParm_gParm_ineq`, `area_inequality`, `translateCurve`, `circleCurve` |
| Section 5 (`apply_wirtingers_ineq`), Section 7 Steps 4–5 & Main Theorem | `Papers.arxiv_2603_14663.HurwitzProof` | `fParm_parseval_wirtinger_identities`, `apply_wirtingers_ineq`, `apply_wirtingers_eq_iff`, `exists_zero_mean_translateCurve`, `addition_ineq`, `apply_fParm_gParm_deriv_sq_sum`, `isoperimetric_inequality`, `isoperimetric_inequality_abs`, `hurwitz_isoperimetric_eq_iff_circle`, `hurwitz_enclosedArea_eq_iff_circle`, `circleCurve_isoperimetric_eq`, `circleCurve_benchmark_witness` |
| Root umbrella | `Papers.arxiv_2603_14663` | Re-exports all five modules |

## Verification

All six modules compile cleanly in Lean 4 (`v4.36.0`) with zero `sorry`s and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
