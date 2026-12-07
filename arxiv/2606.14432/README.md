# The Brezis-Ekeland-Nayroles Principle in Metric Spaces: Time-Continuous Setting (`arXiv:2606.14432`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre-Cyril Aubin-Frankowski, Giacomo Enrico Sodini, and Ulisse Stefanelli, *"The Brezis--Ekeland--Nayroles principle in metric spaces: time-continuous setting"* (`arXiv:2606.14432`).

## Source & Attribution

- **Title**: *The Brezis-Ekeland-Nayroles principle in metric spaces: time-continuous setting*
- **Author(s)**: Pierre-Cyril Aubin-Frankowski, Giacomo Enrico Sodini, Ulisse Stefanelli
- **Copyright**: Copyright © 2026 Pierre-Cyril Aubin-Frankowski, Giacomo Enrico Sodini, Ulisse Stefanelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14432v1 (`arXiv:2606.14432`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Equation `(6.7)` (`AFSS26.tex:1302`, `arXiv:2606.14432`)**: Equation `(6.7)` writes
  $$\tilde E(\alpha, u) = \sup_{\varepsilon \in \mathbb{Q}_+} \inf_{\mu_0 \geq \mu \in \mathbb{Q}_+} h\bigl(E_\mu(\alpha + \varepsilon, u)\bigr),$$
  where $\mathbb{Q}_+ = \mathbb{Q} \cap (0, \infty)$ and $\mu_0 \in [0, \infty]$ is the minimal parameter $\mu_0 \ge 0$ such that $|\partial\phi| = |\partial\phi|_{\mu_0}$. When $\mu_0 = 0$ (which occurs for geodesically convex driving energies such as $\phi(u) = u^2 / 2$ on $\mathbb{R}$, where $|\partial\phi| = |\partial\phi|_0 = \mathfrak{l}_\phi$), the index set $\{\mu \in \mathbb{Q}_+ : \mu \le \mu_0\} = \{\mu \in \mathbb{Q} : 0 < \mu \le 0\}$ is empty, so the infimum over the empty set in $[0, \infty]$ evaluates to $+\infty$ and falsifies Proposition 6.2 at $\mu_0 = 0$.
  - **Counterexample (`ExtendedVariationalSlope.lean`)**: `Papers.arxiv_2606_14432.tildeERaw_quadratic_zero_eq_top` instantiates $U = \mathbb{R}$, $\phi(u) = u^2/2$, $q = 2$, and the indicator gauge $h = I_{\{0\}}$ (satisfying `(2.1)`–`(2.3)` and `(6.1)`), proving `minimalSlopeMu 2 φ = 0`, `localSlope φ 0 = 0`, and `reducedE 2 0 φ 0 0 = 0`, while the literal formula `tildeERaw 2 φ indicatorZeroGauge 0 0` equals `⊤`.
  - **Repair (`ExtendedVariationalSlope.lean`)**: Dropping the redundant upper bound $\mu \le \mu_0$ gives `Papers.arxiv_2606_14432.tildeE`, which agrees identically with `tildeERaw` when $\mu_0 = \infty$ (`tildeE_eq_tildeERaw_of_minimalSlopeMu_eq_top`), shares the exact same zero set `{tildeE = 0}` (and coincides identically for `indicatorZeroGauge`) whenever $0 < \mu_0 \le \infty$ (`tildeERaw_eq_zero_iff_tildeE_eq_zero_of_minimalSlopeMu_pos`, `tildeERaw_indicatorZeroGauge_eq_tildeE_of_minimalSlopeMu_pos`), and validates Proposition 6.2 (`localSlope_le_iff_tildeE_eq_zero`), Proposition 6.3 (`brezisEkelandNayroles_beyond_equiv`), and Proposition 6.4 (`tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`) for all $\mu_0 \in [0, \infty]$.

## Overview & Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, and concrete benchmark examples in Sections 2–6 of `AFSS26.tex` (`arXiv:2606.14432`) are formalized inside `namespace Papers.arxiv_2606_14432` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib`.

- **Scope note**: Remark 5.5 (`Null-minimization`, lines 1106–1122 of `AFSS26.tex`) is a heuristic discussion of open discrete minimizing-movement interpolation schemes rather than a mathematical theorem or lemma; every mathematical statement and example across Sections 2–6 is formalized.
- **Discrepancy note**: In Section 6, equation `(6.7)` (line 1302 of `AFSS26.tex`), restricting the infimum to $\mu_0 \ge \mu \in \mathbb{Q}_+$ makes the index set empty when $\mu_0 = 0$. Both the literal expression (`tildeERaw`) and the repaired functional (`tildeE`) are formalized; see `## Formalization Notes` above.

## Module Map

- [`Papers/arxiv-2606.14432.lean`](Papers/arxiv_2606_14432/): top-level umbrella module re-exporting the formalization.
- [`Papers/arxiv-2606.14432/Slopes.lean`](Papers/arxiv_2606_14432/Slopes.lean): Section 2 driving energies (`IsDrivingEnergy`), $p$-absolutely continuous curves (`MemACp`), local/global/$\mu$-slopes (`localSlope`, `globalSlope`, `muSlope`), strong upper gradients (`isStrongUpperGradient_muSlope`), and $W^{1,1}(0,T)$ chain-rule regularity (`memW11_comp_of_isStrongUpperGradient`).
- [`Papers/arxiv-2606.14432/Dissipation.lean`](Papers/arxiv_2606_14432/Dissipation.lean): Section 2 dissipation potentials (`IsDissipationPotential`), Legendre–Fenchel conjugates (`fenchelConjReal`, `psiStar`), dual growth bounds (`psi_add_psiStar_le`), strict convexity/monotonicity of $\psi^*$, extended $[0,\infty]$ potentials (`extPsi`, `extPsiStar`), power dissipation `|t|^p / p`, and weak-$L^p(0,T)$ compactness/pairing helpers.
- [`Papers/arxiv-2606.14432/MaximalSlopeCurves.lean`](Papers/arxiv_2606_14432/MaximalSlopeCurves.lean): Section 2 function-level weak $L^r(0,T)$ convergence (`TendstoWeakLp`), $\psi$-curves of maximal slope (`IsCurveOfMaximalSlopePsi`, Definition 2.1), equivalence with $(p,p')$-curves of maximal slope (`isCurveOfMaximalSlopePsi_powerDissipation_iff`), and metric Ascoli–Arzelà and Aubin–Lions compactness tools (Lemma 2.2).
- [`Papers/arxiv-2606.14432/VariationalSlope.lean`](Papers/arxiv_2606_14432/VariationalSlope.lean): Section 3 unreduced and reduced variational functionals (`barE`, `reducedE`), attainment of the maximum (Lemma 3.1), lower semicontinuity and Kuratowski–Ryll-Nardzewski Borel selector (Proposition 3.2), variational slope characterizations (Proposition 3.3), and $\delta$-penalized minimization and convergence (Proposition 3.4).
- [`Papers/arxiv-2606.14432/BENPrinciple.lean`](Papers/arxiv_2606_14432/BENPrinciple.lean): Section 4 time-integrated action-error functional (`functionalEMeas`), admissible trajectories `K(u⁰)` (`admissibleTrajectories`), global-in-time functionals `𝓕`, `𝓖`, `𝓖_δ`, and `𝓗` (`functionalF`, `functionalG`, `functionalGDelta`, `functionalH`), nonnegativity, the metric Brezis–Ekeland–Nayroles null-minimization principle (Theorem 4.1), and the quadratic flow benchmark showing $\mathcal{G}_\delta$ can take negative values (Remark 4.2).
- [`Papers/arxiv-2606.14432/ActionErrorLSC.lean`](Papers/arxiv_2606_14432/ActionErrorLSC.lean): Section 5 lower semicontinuity of `functionalEMeas` (Proposition 5.1).
- [`Papers/arxiv-2606.14432/Minimization.lean`](Papers/arxiv_2606_14432/Minimization.lean): Section 5 lower semicontinuity of `functionalF`, `functionalG`, and `functionalH` along admissible sequences (Corollary 5.2) and existence of minimizers for `functionalG` and `functionalH` on `K(u⁰)` together with almost-everywhere identification $\alpha = |\partial\phi|(u)$ (Proposition 5.3).
- [`Papers/arxiv-2606.14432/PenalizationAndGamma.lean`](Papers/arxiv_2606_14432/PenalizationAndGamma.lean): Section 5 properness conditions and joint non-vacuity on quadratic flows (Remark 5.4), subsequential convergence of $\mathcal{G}_\delta$-minimizers (Proposition 5.6), and $\Gamma$-convergence $\mathcal{G}_\delta \to \mathcal{G}$ (Section 5 closing remark).
- [`Papers/arxiv-2606.14432/ExtendedVariationalSlope.lean`](Papers/arxiv_2606_14432/ExtendedVariationalSlope.lean): Section 6 minimal slope parameter $\mu_0 \in [0,\infty]$ (`minimalSlopeMu`), monotonicity and asymptotic limits of `muSlope` as $\mu \to \infty$ and $\mu \to 0^+$ (Proposition 6.1), admissible penalty gauges (`IsPenaltyGauge`), literal `tildeERaw` and repaired `tildeE`, and the variational characterization of `localSlope` without assuming $\mu_0 < \infty$ (Proposition 6.2).
- [`Papers/arxiv-2606.14432/ExtensionBeyondSlope.lean`](Papers/arxiv_2606_14432/ExtensionBeyondSlope.lean): Section 6 extended time-continuous functionals `tildeFunctionalE`, `tildeFunctionalG`, and `tildeFunctionalH`, null-minimization equivalence under the strong upper gradient assumption on `localSlope` (Proposition 6.3), coincidence with `reducedE` and `functionalG` when $\mu_0 < \infty$ (Proposition 6.4), and joint non-vacuity on the double-well potential $\phi(x) = (x^2 - 1)^2$ with $q = 3$ where $\mu_0 = \infty$.

## Summary of Formalized Results

| Paper Reference (`AFSS26.tex`) | Lean Declaration(s) in `Papers.arxiv_2606_14432` |
| :--- | :--- |
| Section 2, `(2.2)`–`(2.3)` | `IsDrivingEnergy`, `lowerSemicontinuous_of_isCompact_sublevel`, `exists_isMinOn_of_proper_isCompact_sublevel` |
| Section 2, `(2.4)` & `(2.5)` | `MemACp`, `localSlope`, `globalSlope`, `muSlope`, `lowerSemicontinuous_muSlope`, `isStrongUpperGradient_muSlope`, `memW11_comp_of_isStrongUpperGradient` |
| Section 2, `(2.6)`–`(2.8)` | `IsDissipationPotential`, `fenchelConjReal`, `psiStar`, `psi_add_psiStar_le`, `strictConvexOn_psiStar`, `strictMonoOn_psiStar_Ici`, `powerDissipation` |
| Definition 2.1 | `IsCurveOfMaximalSlopePsi`, `isCurveOfMaximalSlopePsi_powerDissipation_iff` |
| Lemma 2.2 | `exists_subseq_tendsto_everywhere_of_sup_le`, `exists_subseq_tendsto_ae_of_lintegral_le` |
| Lemma 3.1 | `barE`, `reducedE`, `exists_maximizer_barE` |
| Proposition 3.2 | `lowerSemicontinuous_reducedE`, `measurable_reducedE`, `exists_measurable_maximizer_barE` |
| Proposition 3.3 | `muSlope_le_iff_reducedE_eq_zero`, `reducedE_eq_zero_iff`, `mem_domLocalSlope_iff_slopeZeroSet_nonempty`, `isLeast_slopeZeroSet_localSlope`, `isMinOn_psiStar_slopeZeroSet_iff` |
| Proposition 3.4 | `exists_minimizer_penalized_psiStar`, `tendsto_penalized_minimizer_localSlope` |
| Theorem 4.1 | `brezisEkelandNayroles_equiv`, `ae_eq_localSlope_of_functionalG_eq_zero` |
| Remark 4.2 | `isCurveOfMaximalSlopePsi_exp_quadraticIci`, `functionalGDelta_exp_quadraticIci_eq_zero`, `functionalGDelta_exp_quadraticIci_lt_zero` |
| Proposition 5.1 | `functionalEMeas_le_liminf` |
| Corollary 5.2 | `functionalF_le_liminf_of_functionalEMeas_eq_zero`, `functionalG_le_liminf`, `functionalH_le_liminf` |
| Proposition 5.3 | `exists_isMinOn_functionalG`, `ae_eq_localSlope_of_isMinOn_functionalG`, `exists_isMinOn_functionalH` |
| Remark 5.4 | `functionalG_const_lt_top_of_mem_domLocalSlope`, `functionalH_const_lt_top_of_mem_domLocalSlope`, `functionalG_lt_top_of_memLp_localSlope`, `functionalH_lt_top_of_memLp_localSlope`, `exists_isMinOn_functionalG_quadraticIci`, `exists_isMinOn_functionalH_quadraticIci` |
| Proposition 5.6 | `tendsto_minimizer_functionalGDelta` |
| Section 5 closing remark ($\Gamma$-convergence) | `functionalG_le_liminf_functionalGDelta`, `tendsto_functionalGDelta_pointwise` |
| Proposition 6.1, Eq. `(6.2)`–`(6.5)` | `minimalSlopeMu`, `antitoneOn_muSlope`, `localSlope_le_muSlope`, `muSlope_le_globalSlope`, `tendsto_muSlope_atTop`, `tendsto_muSlope_nhdsWithin_zero`, `localSlope_eq_muSlope_of_minimalSlopeMu_le` |
| Proposition 6.2, Eq. `(6.8)` | `IsPenaltyGauge`, `tildeE`, `localSlope_le_iff_tildeE_eq_zero`, `tildeE_eq_zero_iff` |
| Proposition 6.3 | `tildeFunctionalE`, `tildeFunctionalG`, `tildeFunctionalH`, `brezisEkelandNayroles_beyond_equiv` |
| Proposition 6.4 (Case $\mu_0 < \infty$) | `tildeE_eq_zero_iff_reducedE_eq_zero_of_minimalSlopeMu_lt_top`, `tildeFunctionalG_eq_of_minimalSlopeMu_lt_top`, `brezisEkelandNayroles_beyond_doubleWell_nonvacuous` |

## Building

```bash
lake build
```
