# The Maxwell Conjecture is False (`arXiv:2607.27197v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Arathoon, Gavin Ball, and Matthew D. Kvalheim, *The Maxwell Conjecture is False* (`arXiv:2607.27197v1`, July 2026).

All definitions, intermediate lemmas, remarks, theorems, and propositions in the paper are formalized inside `namespace Papers.arxiv_2607_27197` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *The Maxwell Conjecture is False*
- **Author(s)**: Philip Arathoon, Gavin Ball, Matthew D. Kvalheim
- **Copyright**: Copyright © 2026 Philip Arathoon, Gavin Ball, Matthew D. Kvalheim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27197 (`arXiv:2607.27197v1`); arXiv physics.class-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source version**: `arXiv:2607.27197v1` (`counterexample.tex`).
- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: `EuclideanSpace ℝ (Fin 3)` (`Mathlib`), `TauCeti.IsNondegenerateCriticalPoint`, `TauCeti.HasNondegenerateCriticalPointsOn`, `TauCeti.morseIndex`, `TauCeti.IsNondegenerateCriticalPoint.exists_contDiffAt_criticalPoint_continuation`, `TauCeti.ae_isRegularParameterOn` / `TauCeti.dense_setOf_isRegularParameterOn`, and `IsCompact.convexHull` (`TauCeti`).
- **Figures**: Figure 1(a)–(d) provides illustrative visualizations and numerical plots at `ε = 1/6`; all mathematical claims proved in the paper are formalized analytically.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_27197.lean` | Public umbrella importing all paper modules |
| `Papers/arxiv_2607_27197/Defs.lean` | Vertices `a₁,…,a₅`, harmonic polynomials `H₂, H₃, H₄`, Coulomb potentials `V_△, V_±^ε, V_ε`, deformed potential `Φ_ε`, limiting polynomial `Φ₀`, and `D₃ × ℤ₂` isometries |
| `Papers/arxiv_2607_27197/CoulombCalculus.lean` | Real-analyticity and order-4/5 Taylor factorizations of `1 / √(1 + u)`, analyticity/smoothness/gradient/electric field of `coulombPotential`, multivariate Hadamard factorization, and uniform `C^k(K)` bounds |
| `Papers/arxiv_2607_27197/AnalyticTaylor.lean` | Analytic Taylor factorization and `O(‖x‖⁵)` expansion of `V_△` around `0` |
| `Papers/arxiv_2607_27197/DeformedExpansion.lean` | Axial pair expansion, Lemma 1 (`Φ_ε = Φ₀ + ε² Ψ(ε², ·)` and uniform `C^k(K)` convergence), Remark 1 `c₅`-family expansion, and Remark 3 rescaled pair convergence + off-zero `C^k(K)` decay |
| `Papers/arxiv_2607_27197/Phi0Calculus.lean` | `D₃ × ℤ₂` invariance, partial derivatives, Hessian formulas, and Morse-index reductions for `Φ₀` and `phi0WithC5` |
| `Papers/arxiv_2607_27197/Phi0CriticalPoints.lean` | Lemma 2 classification of all 21 nondegenerate critical points of `Φ₀` (10 of Morse index 1, 11 of Morse index 2), Remark 1 family `c₅ ∈ (-45/256, 0)`, and Remark 3 rescaled limit `rescaledPhi0` |
| `Papers/arxiv_2607_27197/TriangleEquilibria.lean` | Complete classification of the 4 nondegenerate critical points of `V_△` (origin of Morse index 1, 3 edge equilibria of Morse index 2) |
| `Papers/arxiv_2607_27197/Transversality.lean` | Electric-field submersion for 4 non-coplanar charges, parametric transversality (a.e. and dense Morse charge vectors), convex-hull confinement, pole exclusion, finiteness for positive charges, and unified Morse charge perturbation |
| `Papers/arxiv_2607_27197/MainTheorem.lean` | Theorem 1, counterexample to Maxwell's conjecture, Remark 1 (general `c₅` and charge-order necessity), and Remark 2 (Morse-index counts and Euler characteristic consistency) |
| `Papers/arxiv_2607_27197/IterationProposition.lean` | Remark 3 (iterative axial-pair addition for potentials satisfying Equation (2)), Proposition 1 (`3 + 2m` positive charges with finite `k ≥ 4 + 20m` nondegenerate critical points), and asymptotic ratio `10` |

## Correspondence to Paper Results

| Paper Item | Source Location | Formalized Declaration (`namespace Papers.arxiv_2607_27197`) |
|:--- |:--- |:--- |
| `V_△` Taylor expansion | `counterexample.tex:149` | `exists_analyticOnNhd_trianglePotential_expansion`, `trianglePotential_order4_isBigO` |
| `V_±^ε` Taylor expansion | `counterexample.tex:168` | `exists_analyticOnNhd_axialF_expansion`, `axialPotential_order4_isBigO` |
| Theorem 1 | `counterexample.tex:172–178` | `theorem_one_part1`, `theorem_one`, `maxwell_conjecture_counterexample` |
| Lemma 1 | `counterexample.tex:186–196` | `exists_analyticOnNhd_deformedPotential_eq`, `deformedPotential_cK_bound` |
| Remark 1 | `counterexample.tex:269–271` | `remark_one_general_c5`, `remark_one_charge_necessity`, `phi0WithC5_criticalPoints_ncard`, `phi0WithC5_hasNondegenerateCriticalPoints` |
| Lemma 2 | `counterexample.tex:273–293` | `phi0_criticalPoints_eq`, `phi0_criticalPoints_ncard`, `phi0_hasNondegenerateCriticalPoints` |
| Remark 2 | `counterexample.tex:296–302` | `remark_two_triangle_morse_indices`, `remark_two_fiveCharge_morse_indices`, `phi0_morseIndex_one_ncard`, `phi0_morseIndex_two_ncard` |
| Parametric transversality & convex-hull finiteness | `counterexample.tex:312–325` | `surjective_fderiv_electricField_prod`, `ae_hasNondegenerateCriticalPointsOn_coulombPotential`, `coulombPotential_crit_mem_convexHull`, `coulombPotential_crit_finite_of_morse`, `exists_morse_charge_perturbation` |
| Remark 3 (and Equation (2)) | `counterexample.tex:327–341` | `exists_analyticOnNhd_rescaled_pair_expansion`, `axialPotentialWith_cK_tendsto_zero_off_zero`, `remark_three_iteration_step`, `exists_iterated_configuration` |
| Proposition 1 | `counterexample.tex:343–347` | `proposition_one`, `proposition_one_asymptotic_ratio` |

## Related formalizations

- [https://github.com/yooeonwoo/maxwell-conjecture-lean](https://github.com/yooeonwoo/maxwell-conjecture-lean) — Independent Lean 4 formalization referencing arXiv:2607.27197.
