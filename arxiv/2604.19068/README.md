# Taylor Tube Method for Validated IVP

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Taylor Tube Method for Validated IVP* (`arXiv:2604.19068`, `pap3-arxiv.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Taylor Tube Method for Validated IVP*
- **Author(s)**: Bingwei Zhang, Chee Yap
- **Copyright**: Copyright © 2026 Bingwei Zhang, Chee Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19068v1 (`arXiv:2604.19068v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, constructions, lemmas, theorems, and proofs of `arXiv:2604.19068` (`pap3-arxiv.tex`, Sections 1–5 and Appendix A):

- **Autonomous IVP reachability and $\varepsilon$-covers** (`Setting.lean`, `Boxes.lean`): solutions of $\mathbf{x}' = \mathbf{f}(\mathbf{x})$ on $[0, h]$, unique-existence validity, reachable end and image sets, end- and full-enclosures, finite box $\varepsilon$-covers, $2^n$-subbox bisection assembly, closed-interval autonomous Taylor remainder bounds, and local ball trapping.
- **Logarithmic norms and the Taylor Tube step-size bound** (`LogNormTube.lean`): induced $p$- and $2$-logarithmic norms, the Fundamental IVP Inequality, $\delta$-tubes, normalized Taylor differential coefficients $\mathbf{f}^{[i]}$, Taylor polynomials, sequences, piecewise Taylor curves, the step-size bound $h^{\mathrm{taylor}}_p(h, \bar{M}, \bar{\mu}, \delta)$, and the full three-case ($\bar{\mu} > 0$, $\bar{\mu} = 0$, $\bar{\mu} < 0$) error-tube theorem including non-integer ratios $h / \bar{h}$.
- **Multi-stage scaffolds, a priori step-image checks, and hybrid enclosures** (`Scaffold.lean`, `AprioriCheck.lean`, `Enclosures.lean`): multi-stage admissible scaffolds with extension, stage refinement, and subbox inheritance; the a priori step-image inclusion criterion in norm-box, interval-box, and exact set-valued forms; Taylor Tube end- and full-enclosure theorems; Nedialkov–Jackson–Corliss Direct Method enclosures; and hybrid intersection enclosures $E_1(h)$ and $E_1([0, h]) \cap F_1$.
- **Benchmark ODE systems and intended-domain witnesses** (`Examples.lean`): the five benchmark ODE vector fields and initial boxes (Volterra, Van der Pol, Asymptote, Lorenz, Rössler), enclosure volume ratio $\sigma \ge 1$ under refinement, and concrete verification of all hypotheses on a 2D dissipative coupled oscillator.

Empirical runtime timings and numerical float tables reported in Section 5 (`Table 2` and `Table 3`) are experimental benchmarks outside the mathematical formalization.

## Module Map

- `Papers/arxiv_2604_19068/Boxes.lean`: axis-aligned interval boxes `IntervalBox n` in `EuclideanSpace ℝ (Fin n)`, Minkowski operations, width, volume, intersection distributivity, and $2^n$-bisection.
- `Papers/arxiv_2604_19068/Setting.lean`: autonomous IVP solutions, well-posedness, reachable sets, enclosures, $\varepsilon$-covers, Taylor remainder inclusions on closed intervals, and local well-posedness/trapping.
- `Papers/arxiv_2604_19068/LogNormTube.lean`: logarithmic norms, Fundamental IVP Inequality, tubular regions, normalized Taylor coefficients, Taylor curves, `hTaylor`, error recurrence, and `taylorCurve_inTubeRegion`.
- `Papers/arxiv_2604_19068/Scaffold.lean`: `IsAdmissibleTriple`, `IsAdmissibleQuad`, `ScaffoldStage`, and `AdmissibleScaffold` with terminal end-enclosure, union full-enclosure, stage extension, stage refinement, and subbox inheritance.
- `Papers/arxiv_2604_19068/AprioriCheck.lean`: a priori step-image inclusion checks (`imageSet_subset_of_taylorApriori`, `imageSet_subset_of_taylorApriori_box`, `imageSet_subset_of_taylorApriori_exact`).
- `Papers/arxiv_2604_19068/Enclosures.lean`: Taylor Tube end/full enclosures, Direct Method enclosures, and combined hybrid enclosures (re-exporting `AprioriCheck` and `Scaffold`).
- `Papers/arxiv_2604_19068/Examples.lean`: benchmark ODE systems (Volterra, Van der Pol, Asymptote, Lorenz, Rössler), smoothness proofs, volume ratio bound, and concrete 2D dissipative oscillator witnesses.

## Formalization Notes

- **Combined End-Enclosure `p = k - 1` Branch (`inc/4-algo.tex`, eq:E1h1)**: For `p = k - 1`, Section 4 writes
  $$T^{k-1}_{\mathbf{m}(E_0)}(h) + \bigl(\mathrm{PE}(h, F_1) \cap \mathrm{Box}(\delta)\bigr) + \bigl(\mathrm{RE}(h, E_0) \cap \mathrm{Box}(r_0 e^{\bar{\mu} h})\bigr),$$
  which omits the single-step condition $h \le \bar{h}$ (so $T^{k-1}_{\mathbf{m}(E_0)}(h)$ need not match the multi-step piecewise Taylor curve when $h > \bar{h}$) and uses box-level intersection distributivity. In `Enclosures.lean`, `literalTermwiseEndEnclosure_not_isEndEnclosure_of_gt` gives an explicit counterexample (`f = id` on $\mathbb{R}^1$, $h = 1 > \bar{h} = 1/16$) showing the literal `p = k - 1` termwise formula fails when $h > \bar{h}$. In the single-step interval-box regime $0 < h \le \bar{h} \le h^{\mathrm{taylor}}_p$, `combinedTermwiseBoxEndEnclosure_isEndEnclosure` proves soundness of the literal termwise box formula `combinedTermwiseBoxEndEnclosure` using `IntervalBox.add_inter_add_eq` and `taylorCurve_eq_directPoint_of_le`. For arbitrary $h > 0$, `combinedEndEnclosure` intersects `directEnclosure f k E₀ F₁ h` with `{taylorCurve f p E₀.mid hbar h} + IntervalBox.centered 0 δ + IntervalBox.centered 0 (r₀ * Real.exp (μbar * h))`, which is sound for all $h > 0$ (`combinedEndEnclosure_isEndEnclosure`). In addition, the `p ≠ k - 1` branch of the same display omits the step-size subscript $\bar{h}$ on $T_{\mathbf{q}_0}(h)$; `combinedEndEnclosure` restores `taylorCurve f p E₀.mid hbar h`.
- **A Priori Step-Image Inclusion Check (`inc/4-algo.tex`, eq:image1)**: `AprioriCheck.lean` provides three complementary formalizations of $T_{\mathbf{q}_i, \bar{h}}([0, \bar{h}]) + [0, \bar{h}]^{p+1}\mathbf{f}^{[p+1]}(F_1) \subseteq F_1$: (1) `imageSet_subset_of_taylorApriori` for a symmetric norm box `IntervalBox.centered 0 (hbar ^ (p + 1) * Mbar)` with $0 < \bar{M}$ requiring only `ContDiff ℝ (p : ℕ∞ω) f` and closed `F₁`; (2) `imageSet_subset_of_taylorApriori_box` for an arbitrary enclosing `IntervalBox n` `R` without requiring $0 < \bar{M}$; and (3) `imageSet_subset_of_taylorApriori_exact`, matching the literal set-valued Minkowski sum for any nonempty compact convex `F₁` via a Volterra fixed-point and Grönwall uniqueness argument.
- **Error Recurrence at $\bar{\mu} = 0$ (`inc/6-appendix.tex`, eq:Gi2)**: Appendix A writes $G_i = \bar{M}\bar{h}^{p+1}$ at $\bar{\mu} = 0$, omitting the factor $i$; `LogNormTube.lean` (`taylorErrorRec_eq_of_eq_zero`) proves the exact formula `taylorErrorRec M hbar 0 p i = i * M * hbar ^ (p + 1)` and `taylorErrorRec_eq_of_eq_zero_counterexample` witnesses that the literal `M * hbar ^ (p + 1)` expression fails at $i = 2$.
- **Convexity and Well-Posedness Hypotheses (`inc/1-intro.tex`, `inc/2-tools.tex`, `inc/4-algo.tex`)**: Lemma 1 (`norm_sub_le_mul_exp_of_isIVPSolution`) makes explicit the convexity hypothesis `Convex ℝ F` on the trapping region `F` (witnessed necessary by `norm_sub_le_mul_exp_not_of_nonconvex`), and Lemma 2 (`taylorCurve_inTubeRegion`) and Theorem 1 (`taylorTube_endEnclosure`, `taylorTube_fullEnclosure`) make explicit Section 1's existence-and-uniqueness validity predicate `IsIVPWellPosed`.
