# Convex Order Comparisons for Sub-Gamma Random Variables (`arXiv:2609.02398v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
*"Convex Order Comparisons for Sub-Gamma Random Variables"*, `arXiv:2609.02398v1` (2026-09-02).

## Source & Attribution

- **Title**: *Convex Order Comparisons for Sub-Gamma Random Variables*
- **Author(s)**: El Mahdi Khribch, Badr-Eddine Chérief-Abdellatif
- **Copyright**: Copyright © 2026 El Mahdi Khribch, Badr-Eddine Chérief-Abdellatif (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02398 (`arXiv:2609.02398v1`, 2026-09-02); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems,
  remarks, and proof arguments in the source archive (`main.tex` and
  `sections/{abstract,intro,results_sg,results_se,conclusion,app_se,app_sg}.tex`). Two scope notes:
  1. The numerical floating-point approximations reported in the four-row evaluation table of
     Section 2.2 (`rk:sgnumeval`, `c^{SΓ}(1, a)` at `a ∈ {1, 2, 5, 10}`) are not evaluated numerically
     in Lean, while the exact nested variational identity (`eqn:sgnestedbody`) and analytical bounds
     (`thm:sgbounds`, `prop:sgCbar`) are formalized completely.
  2. Items commented out in the upstream source `.tex` are outside the compiled
     document and omitted accordingly.

## Canonical Upstream Carriers

- **Sub-Gamma MGF**: `ProbabilityTheory.HasTwoSidedSubGammaMGF` (`PaperLib.Probability.Concentration.SubGamma`)
- **Convex order & stop-loss transform**: `ProbabilityTheory.IsConvexOrderLe`, `ProbabilityTheory.callPriceMeasure` (`PaperLib.Probability.ConvexOrder.{Basic,CallOption,IntegratedSurvival}`)
- **Classical Kearns–Saul & Schlemm unimodality**: `ProbabilityTheory.{bernoulliLogOdds, bernoulliCenteredCgf, kearnsSaulRatio, kearnsSaulConst}` (`PaperLib.Probability.Concentration.KearnsSaul`)
- **Benchmark measures**: `TauCeti.Probability.laplaceMeasure`, `ProbabilityTheory.gammaMeasure`, `TauCeti.Probability.chiSquaredMeasure`, `ProbabilityTheory.bernoulliMeasure`, `TauCeti.Probability.rademacherMeasure`

## Module-to-Section Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2609_02398`:

| Module | Paper sections / labels | Main mathematical content |
|:--- |:--- |:--- |
| `PaperLib/Probability/Concentration/KearnsSaul.lean` | `intro.tex` (`eq:intro-ks`), `app_se.tex` (`lem:psi`, `eqn:KSpeak`) | Classical Kearns–Saul inequality, Schlemm's strict unimodality, sign asymmetry, optimality, and concrete witnesses |
| `Papers/arxiv_2609_02398/Hinge.lean` | `results_sg.tex` (`eqn:cxdef`), `app_se.tex` (`eqn:layercake`, `eqn:hinge`, `prop:hinge`, `eqn:flip`) | Extended convex order equivalence, stop-loss characterization, sign-flip reflection, Stieltjes compensated hinge representation, strict integral gap from strict stop-loss gap |
| `Papers/arxiv_2609_02398/LaplaceTransport.lean` | `intro.tex` (`dfn:laplace`), `app_se.tex` (`lem:stoploss`, `eqn:explicit`, `eqn:lb`, `lem:transport`) | Extended exponential-moment transport, Laplace benchmark moments/MGF, explicit Laplace stop-loss transform and tangent lower bound |
| `Papers/arxiv_2609_02398/Defs.lean` | `intro.tex` (`dfn:SG`, `dfn:SE`, `eqn:set-bernstein`), `results_sg.tex` (`eqn:defcSG`, `eqn:defc`, `eqn:normalize`, `eqn:extremal`), `app_se.tex` (`eqn:Lambda`, `lem:center`, `lem:half`, `lem:Y`, `eqn:Ypnu`, `rk:sums`), `app_sg.tex` (`lem:sgcenter`, `lem:sgproj`) | `InSubExpClass`, centering, Bernstein tails, independent sum closure, optimal constants, rescaling, half-line reduction, two-point family `twoPointLaw`, conditional two-point projections |
| `Papers/arxiv_2609_02398/SeriesInequalities.lean` | `intro.tex:81`, `app_se.tex` (`eqn:lhopital`, `lem:numeric`, `lem:A`–`lem:D`, `lem:w`) | Log-gamma strict gap, Kearns–Saul l'Hôpital limit, exponential/log numerical bounds, Cauchy-product series bounds, endpoint weight ratio `> 2/5` |
| `Papers/arxiv_2609_02398/FiniteWindowKearnsSaul.lean` | `results_se.tex` (`prop:ks`, `cor:numax`), `app_se.tex` (`lem:sign`, `lem:nu`, `lem:mono-nu`) | Two-point sign asymmetry, spread bounds, finite-window Kearns–Saul constant `A_p(a)` with uniqueness of equality, two-branch maximal spread `ν_max(p, a)` and threshold weight |
| `Papers/arxiv_2609_02398/TwoPointEdge.lean` | `app_se.tex` (`eqn:emerge`, Laplace remark, `lem:single`, `prop:edge`) | Rademacher lower bound `σ ≤ c`, exact Laplace membership in `SE`, fixed two-point optimal Laplace scale, exact-window symmetric edge members on `ℤ` |
| `Papers/arxiv_2609_02398/SubExpComparison.lean` | `results_se.tex` (`thm:exact`, `cor:noextremal`, `eqn:avg`), `app_se.tex` (`prop:firstbound`, `prop:var`, `prop:Rbound`, `lem:limR`, `eqn:strict`) | `σ ∨ 2α` admissibility, variational identity for `c^{SE}`, `R(p, a) < a` and limit `a`, `c^{SE}(σ, α) = max σ α`, attainment characterization, empirical averages |
| `Papers/arxiv_2609_02398/SubGammaSpread.lean` | `results_sg.tex` (`eqn:sgnestedbody`), `app_sg.tex` (`lem:sgspread`, `prop:sgvar`, `prop:sgfixedp`, `lem:sgenlarge`, `lem:sgbinding`, `lem:sgMeval`) | Variance/interior/quadratic spread bounds, variational identity and fixed-weight formula for `c^{SΓ}`, interior dilation, binding dichotomy, closed-form `U(a)` |
| `Papers/arxiv_2609_02398/SubGammaStrictness.lean` | `app_sg.tex` (`prop:sgone`, `prop:sga`, `lem:sgcontinuity`) | Strict lower bounds `1 < c^{SΓ}(1, a)` and `a < c^{SΓ}(1, a)`, continuity of `ν_max^{SΓ}(·, a)` on `(0, 1/2)`, endpoint limits `1` and `a` |
| `Papers/arxiv_2609_02398/SubGammaComparison.lean` | `intro.tex:36`, `results_sg.tex` (`thm:sgexact`, `eqn:sgstrict`, `rk:chisq`, `thm:sgbounds`, `eqn:sgratio`, `eqn:avg`), `app_sg.tex` (`prop:sgCbar`) | Sub-Gamma domination, strictness `> max σ α`, extremal two-point hinge pair, Gamma and chi-squared comparisons, explicit bounds `(σ + 2α) ∧ σ U(α/σ)`, ratio limits, sharper computable bound `Cbar(a)`, empirical averages |
| `Papers/arxiv_2609_02398.lean` | Root umbrella | Re-exports all paper modules under `Papers.arxiv_2609_02398` |
