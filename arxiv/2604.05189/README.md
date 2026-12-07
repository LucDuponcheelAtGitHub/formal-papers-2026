# Voronoi limit measures for iterates of constant-coefficient differential operators on rational functions with simple poles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arXiv:2604.05189v1` (`Paper3BoscoArxiv.tex`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

## Formalization Notes

Reference source: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`,
Bosco Nyandwi, Christian Hägg, Celestin Kurujyibwami, and Leon Fidele Ruganzu Uwimbabazi,
*Voronoi limit measures for iterates of constant-coefficient differential operators on rational
functions with simple poles*).

No statement discrepancies were found in the compiled LaTeX source (`arXiv:2604.05189v1`). Every
definition, lemma, proposition, theorem, and corollary in the compiled source was formalized and
proved as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Voronoi limit measures for iterates of constant-coefficient differential operators on rational functions with simple poles*
- **Author(s)**: Bosco Nyandwi, Christian Hägg, Celestin Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi
- **Copyright**: Copyright © 2026 Bosco Nyandwi, Christian Hägg, Celestin Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05189 (`arXiv:2604.05189v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, and corollary in the compiled LaTeX source (`Paper3BoscoArxiv.tex`, `arXiv:2604.05189v1`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including self-contained proofs of the recalled background theorems of Bøgvad–Hägg (Theorem 6) and Hägg (Theorem 7), the potential-theoretic compactness step (Hartogs-type relative compactness in $L^1_{\mathrm{loc}}(\mathbb{C})$ for shifted logarithmic potentials), and the distributional Riesz measure characterization of the Bøgvad–Hägg potential $\Xi_S$.

All declarations live in `namespace Papers.arxiv_2604_05189` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Polynomial ℂ`, `descPochhammer`, `MeasureTheory.Measure ℂ`, `Polynomial.zeroCountingMeasure`, `MeasureTheory.TendstoVaguely`, `MeasureTheory.extLogPotentialℂ`, `Metric.voronoiCell`, `Metric.openVoronoiCell`, `Complex.IsPlurisubharmonicOn`, compactly supported test functions `𝓓(⊤, ℝ)`, and `Δ`).

## Module Structure

- [`Papers/arxiv_2604_05189.lean`](Papers/arxiv_2604_05189/): top-level umbrella re-exporting all modules.
- [`VoronoiDiagram.lean`](Papers/arxiv_2604_05189/VoronoiDiagram.lean): Subsection 2.1 (Equation (2)) — minimum pole distance $\psi_S$, closed/open Voronoi cells, Voronoi edges, Voronoi diagram $V_S$, Voronoi vertices, cocompact asymptotics, planar Lebesgue nullity of $V_S \cup S$, and smoothness off $V_S \cup S$.
- [`DerivativeNumerators.lean`](Papers/arxiv_2604_05189/DerivativeNumerators.lean): Subsection 2.2, Lemmas 8–10, Remark 16, and Lemma 17 — falling factorials via `descPochhammer`, differential operators $P(D) = q(D)$, derivative numerators $A_k$, iterate numerators $\widetilde{A}_n$, degree and leading-coefficient formulas, Euclidean polynomial-part reduction, exponential conjugation, and exponential-rational numerators.
- [`PotentialTheory.lean`](Papers/arxiv_2604_05189/PotentialTheory.lean): Definitions 1 and 3, Remark 2, Subsections 2.3–2.4 — companion API for `Polynomial.zeroCountingMeasure` and `MeasureTheory.TendstoVaguely`, extended-real (`MeasureTheory.extLogPotentialℂ`) and real logarithmic potentials, distributional Laplacians, and distributional Riesz measures.
- [`PotentialCompactness.lean`](Papers/arxiv_2604_05189/PotentialCompactness.lean): Steps 2–3 of Theorems 13 and 18 — local $L^1(\mathbb{C})$ convergence (`TendstoL1Loc`, `TendstoL1LocEReal`), distributional continuity of $(2\pi)^{-1}\Delta$, and local $L^1$ compactness for shifted logarithmic potentials.
- [`RieszMass.lean`](Papers/arxiv_2604_05189/RieszMass.lean): Remark 5 (Subsection 2.5) — asymptotic total-mass theorem `rieszMeasure_univ_of_sub_log_norm_isBigO_one` for continuous subharmonic functions with $u(z) - \alpha \log|z| = O(1)$ as $|z| \to \infty$ via radial logarithmic cutoffs.
- [`DefectCoefficients.lean`](Papers/arxiv_2604_05189/DefectCoefficients.lean): Appendix A, Lemma 21 — defect-coefficient expansion $p_{n, mn-\ell} = \binom{n}{\ell}c_{m-1}^\ell + O(n^{\ell-1})$, uniform factorial-scaled exponential majorant, and locally uniform convergence of principal-part polynomials.
- [`GrowthEstimate.lean`](Papers/arxiv_2604_05189/GrowthEstimate.lean): Section 4.3, Lemma 11 — uniform Cauchy bounds away from poles, residue-exponential limits on open Voronoi cells, and $n$-th root and logarithmic growth limits for $P(D)^n(h)$ and $((A/B)e^T)^{(n)}$.
- [`BogvadHaggPotential.lean`](Papers/arxiv_2604_05189/BogvadHaggPotential.lean): Subsection 2.5 (Equations (7) and (8), Proposition 4, Remark 5) — the Bøgvad–Hägg potential $\Xi_S$, continuity, subharmonicity, cell harmonicity, cocompact asymptotics, and the probability Riesz measure $\mu_S$ supported on $V_S$.
- [`RelatedResults.lean`](Papers/arxiv_2604_05189/RelatedResults.lean): Section 3, Theorems 6 and 7 — self-contained proofs of the Bøgvad–Hägg theorem for rational derivatives and Hägg's theorem for $(A/B)e^T$.
- [`LimitPotential.lean`](Papers/arxiv_2604_05189/LimitPotential.lean): Equation (1) and Remark 20 — `canonicalLimitMeasure`, `limitPotential`, `shiftedLogPotential`, `shiftedERealLogPotential`, subprobability and probability-measure characterizations, escaped-mass identity, and distributional Riesz identity.
- [`AsymptoticEngine.lean`](Papers/arxiv_2604_05189/AsymptoticEngine.lean): unified pointwise, local $L^1(\mathbb{C})$, and vague convergence engine for $\deg B \ge 1$ and $bm - r > 0$, factorial-shift divergence for $r < m$, numerator-transfer, and away-from-Voronoi lemmas.
- [`MainTheorems.lean`](Papers/arxiv_2604_05189/MainTheorems.lean): Sections 4.4 and 5.3 — Theorem 13 (`theorem_r_eq_zero`), Corollary 15 (`corollary_away_from_voronoi_r_eq_zero`), Theorem 18 (`theorem_r_pos`, `theorem_r_pos_general`, `theorem_pure_deriv_iterate`), and Corollary 19 (`corollary_away_from_voronoi_r_pos`, `corollary_away_from_voronoi_r_pos_general`).
- [`OnePoleCase.lean`](Papers/arxiv_2604_05189/OnePoleCase.lean): Appendix B, Proposition 22 (`proposition_one_pole`, `proposition_one_pole_general`) and concrete unconditional intended-domain benchmarks (`benchmark_theorem_r_eq_zero_two_poles`, `benchmark_theorem_r_pos_two_poles`, `benchmark_pure_deriv_iterate_two_poles`, `benchmark_proposition_one_pole`).

## Source-to-Lean Correspondence

| Source item (`Paper3BoscoArxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2604_05189` (and upstream carriers) |
|:--- |:--- |
| Subsection 2.1 (Equation (2)) | `poleDist`, `voronoiEdge`, `voronoiDiagram`, `voronoiVertices`, `interior_voronoiCell_eq_openVoronoiCell`, `volume_voronoiDiagram_union_poles_eq_zero` |
| Definition 1 & Remark 2 | `Polynomial.zeroCountingMeasure`, `Polynomial.isProbabilityMeasure_zeroCountingMeasure`, `erealLogPotential_zeroCountingMeasure`, `logPotential_zeroCountingMeasure_of_eval_ne_zero` |
| Definition 3 | `MeasureTheory.TendstoVaguely`, `tendstoVaguely_of_tendsto_testFunction` |
| Subsection 2.2 (falling factorial) | `(descPochhammer ℂ k).eval`, `descPochhammer_eval_neg_nat` |
| Subsections 2.3–2.4 | `erealLogPotential` (`-MeasureTheory.extLogPotentialℂ`), `logPotential`, `integral_logPotential_sub_const_mul_laplacian`, `IsDistributionalRieszMeasure`, `rieszMeasure` |
| Subsection 2.5, Proposition 4 & Remark 5 | `bogvadHaggPotential`, `bogvadHaggMeasure`, `proposition_bogvadHagg`, `isBigO_bogvadHaggPotential_sub_log_norm_one`, `rieszMeasure_univ_of_sub_log_norm_isBigO_one` |
| Section 3.1, Theorem 6 (Bøgvad–Hägg) | `theorem_bogvad_hagg` |
| Section 3.1, Theorem 7 (Hägg) | `haggCanonicalMeasure`, `haggLimitPotential`, `haggShiftedLogPotential`, `theorem_hagg` |
| Section 4.1, Lemma 8 | `derivNum`, `iteratedDeriv_ratEval`, `derivNum_eval_of_eval_eq_zero`, `derivNum_eval_ne_zero_of_root` |
| Section 4.2, Lemma 9 | `natDegree_derivNum_of_lt`, `leadingCoeff_derivNum_of_lt` |
| Section 4.2, Lemma 10 | `iterNum`, `diffOp_iterate_ratEval`, `isCoprime_iterNum`, `natDegree_iterNum`, `leadingCoeff_iterNum` |
| Section 4.3, Lemma 11 | `limsup_norm_diffOp_iterate_ratEval_rpow_le`, `tendsto_signed_pow_mul_diffOp_iterate_ratEval`, `tendsto_norm_diffOp_iterate_ratEval_rpow` |
| Section 4.4, Theorem 13 | `theorem_r_eq_zero`, `tendstoL1Loc_r_eq_zero`, `tendsto_logPotential_atTop_r_eq_zero`, `tendstoVaguely_r_eq_zero` |
| Section 4.4, Corollary 15 | `corollary_away_from_voronoi_r_eq_zero` |
| Section 4.4, Remark 16 | `diffOp_X_add_C_iterate`, `iterNum_X_add_C_eq_expDerivNum` |
| Section 5.1, Lemma 17 | `diffOpPoly_iterate_eq_zero_of_natDegree_lt`, `diffOp_iterate_ratEval_eq_modByMonic`, `iterNum_eq_modByMonic` |
| Section 5.3, Theorem 18 | `theorem_r_pos`, `theorem_r_pos_general`, `theorem_pure_deriv_iterate` |
| Section 5.3, Corollary 19 | `corollary_away_from_voronoi_r_pos`, `corollary_away_from_voronoi_r_pos_general` |
| Section 5.3, Remark 20 | `canonicalLimitMeasure_univ_le_one`, `isProbabilityMeasure_canonicalLimitMeasure_iff`, `escaped_mass_canonicalLimitMeasure`, `monic_natTrailingDegree_eq_natDegree_iff` |
| Appendix A, Lemma 21 | `pow_coeff_top`, `pow_coeff_defect_isBigO`, `norm_pow_coeff_defect_mul_factorial_div_le`, `sum_norm_pow_coeff_defect_le_defectMajorantFun` |
| Appendix B, Proposition 22 | `proposition_one_pole`, `proposition_one_pole_general` |

## Verification

Build and check all modules under Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_05189
lake exe axioms --module Papers.arxiv_2604_05189
```
