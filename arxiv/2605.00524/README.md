# Optimization and Complexity of Inertia-Type Bounds on Graph Powers (`arXiv:2605.00524v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Mixed-Integer Linear Programming (MILP)
reformulations, structural results, and polynomial-time optimization algorithms of Aida Abiad,
Stan van Hoesel, and Valentin Michaux, *Optimization and complexity of inertia-type bounds on the
independence and chromatic numbers of graph powers* (`arXiv:2605.00524v3`).

## Formalization Notes

All 13 substantive theorems, lemmas, corollaries, and propositions of `arXiv:2605.00524v3`
(`FinalPaper.tex`) are formalized faithfully under standard Lean axioms:

1. **Validation of the minimization and big-$M$ normalization formulations (Lemma 3.1 & Theorem 3.2)**:
   In `arXiv:2605.00524v3`, Lemma 3.1 explicitly defines $\widehat{a}_i = a_i / M$ and
   $\widehat{\varepsilon} = \varepsilon / M$, and Theorem 3.2 proves
   $z_2 = \min_{u \in V(G)} z_{1,u}$. To illustrate why both the $\min_{u \in V(G)}$ aggregation
   and the $\varepsilon / M$ rescaling are necessary, `MilpImprovements.lean` includes two explicit
   witnesses:
   - On $P_3$ (`SimpleGraph.pathGraph 3`) with $k = 2$, $M = 1$, and $\varepsilon = 1/10$,
     `milp2Opt_pathGraph_three_two` proves $\mathrm{MILP}_2^\ast = 1$ (attained at the degree-$1$
     endpoints) while `milp1Opt_pathGraph_three_two_one` proves $\mathrm{MILP}_{1,1}^\ast = 2$ at
     the middle vertex (`not_milp2Opt_eq_sup_milp1Opt_pathGraph_three`), validating the
     minimization over $u \in V(G)$.
   - On $K_3$ (`completeGraph (Fin 3)`) with $k = 1$, $M = 2$, and $\varepsilon = 1/2$,
     `milp1Opt_completeGraph_fin_three_one_scaled` gives $\mathrm{MILP}_{1,u}^\ast(2, 1/2) = 1$,
     unrescaled `milp2Opt_completeGraph_fin_three_one_unnormalized` gives $2$
     (`not_milp2Opt_eq_inf_milp1Opt_unnormalized_completeGraph_fin_three`), and rescaled
     `milp2Opt_completeGraph_fin_three_one_normalized` recovers $\mathrm{MILP}_2^\ast((1/2)/2) = 1$,
     validating Lemma 3.1's $\varepsilon / M$ scaling. Both `milp2Opt_eq_inf_milp1Opt` and
     `milpChi2Opt_eq_sup_milpChi1Opt` incorporate the exact $\varepsilon / M$ normalization.

2. **Edge case $|V| \le 1$ in Theorem 3.4**:
   Indexing $\ell \in \{1, \dots, |V| - 1\}$ via `Fin (Fintype.card V - 1)` ensures that when
   $|V| \le 1$, both `milpChi2Opt` and the supremum over `milpChi1Opt` cleanly evaluate to `⊥`
   in `WithBot ℝ`.

## Source & Attribution

- **Title**: *Optimization and complexity of inertia-type bounds on the independence and chromatic numbers of graph powers*
- **Author(s)**: Aida Abiad, Stan van Hoesel, Valentin Michaux
- **Copyright**: Copyright © 2026 Aida Abiad, Stan van Hoesel, Valentin Michaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00524 (`arXiv:2605.00524v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv-2605.00524/` and its supporting `PaperLib/` modules are
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses:

- **Sections 1–2 (Spectral inertia-type bounds & baseline MILPs)**: Formalizes the distance-$k$
  independence and chromatic numbers $\alpha_k(G)$ and $\chi_k(G)$ on `SimpleGraph V`,
  $k$-partially walk-regular graphs (`SimpleGraph.IsPartiallyWalkRegular`), the packing bound
  $\chi_k(G) \ge |V|/\alpha_k(G)$ (`alpha_chi_relation`), the Abiad–Coutinho–Fiol (2019)
  inertia-type bound on $\alpha_k(G)$ (`inertia_bound_alpha`), the first and second
  Abiad–Coutinho–Fiol–Nogueira–Zeijlemaker (2022) inertia-type lower bounds on $\chi_k(G)$
  (`first_inertia_bound_chi`, `second_inertia_bound_chi`, proved from scratch via Complex
  root-of-unity Hermitian matrix pinching in `PaperLib.Combinatorics.SpectralGraph.HermitianPinching`),
  the baseline MILP families (`milp1Opt`, `milpChi1Opt`), and the exact polynomial optimization
  problems $\mu_k(G)$ (`alphaInertiaPolyOpt`) and $\nu_k(G)$ (`chiInertiaPolyOpt`).
- **Section 3 (MILP improvements, redundant quadratic constraints & cubic non-redundancy)**:
  Formalizes big-$M$ normalization (Lemma 3.1), the vertex-independent MILP $\mathrm{MILP}\,2$
  (`milp2Opt`) and its equivalence $\mathrm{MILP}_2^\ast(\varepsilon / M) = \min_{u \in V}
  \mathrm{MILP}_{1,u}^\ast(M, \varepsilon)$ (Theorem 3.2, `milp2Opt_eq_inf_milp1Opt`), the reduction
  of all $n$ quadratic closed-walk constraints to minimum and maximum degrees (Theorem 3.3,
  `redundant_linear_ineq_of_extremal`, `quadratic_diag_iff_min_max_degree`), a $7$-vertex
  convex-hexagon graph illustrating the Section 3.3 remark that for $k = 3$ all $n - 1 = 6$
  distinct cubic closed-walk constraints can be simultaneously nonredundant
  (`nonredundantK3Graph_constraints_nonredundant`), and the unified selector MILP for $\chi_k(G)$
  (Theorem 3.4, `milpChi2Opt`, `milpChi2Opt_eq_sup_milpChi1Opt`, `milpChi2_without_bounds_opt_eq`).
- **Section 4 & Appendix B (Fixed-$k$ and low-degree complexity & algorithms)**: Formalizes
  post-spectrum $\mathcal{O}(n \log n)$ eigenvalue sorting and multiplicity grouping
  (`sortAndGroupSpectrumCost`), $\mathcal{O}(k n^3)$ iterative matrix-power diagonal extraction
  (`diagPowersCost`, `graphDiagPowersCost`), Buck's face/region bounds and constructive
  fixed-dimension hyperplane arrangement face-sampling algorithms (Proposition 4.1) solving
  $\mu_k(G)$ (Corollary 4.2, `alphaSolveFixedK_eq`, `alphaSolveFixedKOps_le`) and $\nu_k(G)$
  (Corollary 4.3, `chiSolveFixedK_eq`, `chiSolveFixedKOps_le`) in polynomial time for every fixed
  $k \ge 0$, closed-form $\mathcal{O}(d + 1)$ formulas for $k = 1$ (Theorems 4.4 & 4.6,
  `alphaInertiaPolyOpt_one`, `alphaSolveOne_eq`, `chiInertiaPolyOpt_one`, `chiSolveOne_eq`), the
  $\mathcal{O}(n + |E(G)|)$ monotone two-pointer quadratic algorithms for $\mu_2(G)$ (Theorem 4.5
  & Appendix B.1.2, `maxInteriorWeightCost`, `minInteriorWeightCost`, `alphaSolveTwo_eq`,
  `alphaSolveTwoOps_le`), and the $\mathcal{O}(n + |E(G)| + (d + 1)\log(d + 1))$
  breakpoint-sorting sweep for $\nu_2(G)$ (Theorem 4.7 & Appendix B.2.2 Algorithm 1,
  `chiSolveTwo_eq`, `chiSolveTwoOps_le`).
- **Exact spectral input & empirical tables**: Following Section 4's computational assumption, all
  complexity theorems take the real adjacency eigenvalues from spectral preprocessing
  (`G.adjEigenvalues` / `G.distinctEig`) and track exact comparison and field-operation counts
  thereafter. Section 3.5 and Appendix A report empirical SageMath/Gurobi benchmark timings on 56
  named graphs and contain no mathematical theorems.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_00524/Preliminaries.lean` | Sec. 1, Sec. 2.1–2.3, Sec. 4.1 defs | `distinctEig`, `distinctEigMult`, `coeffPoly`, `alpha_chi_relation`, `inertia_bound_alpha`, `first_inertia_bound_chi`, `second_inertia_bound_chi`, `milp1Opt`, `milpChi1Opt`, `alphaInertiaPolyOpt`, `chiInertiaPolyOpt` |
| `Papers/arxiv_2605_00524/MilpImprovements.lean` | Sec. 3.1–3.4 | `IsFeasibleMilp2`, `milp2Opt`, `milp2Opt_eq_inf_milp1Opt`, `not_milp2Opt_eq_sup_milp1Opt_pathGraph_three`, `redundant_linear_ineq_of_extremal`, `quadratic_diag_iff_min_max_degree`, `IsFeasibleMilpChi2`, `milpChi2Opt`, `milpChi2Opt_eq_sup_milpChi1Opt`, `milpChi2_without_bounds_opt_eq` |
| `Papers/arxiv_2605_00524/NonredundantK3Example.lean` | Sec. 3.3 ($k = 3$ remark) | `nonredundantK3Graph`, `nonredundantK3Graph_adjMatrix_sq_cube_apply_self`, `nonredundantK3Graph_constraints_nonredundant`, `nonredundantK3Points_subset_extremePoints_convexHull` |
| `Papers/arxiv_2605_00524/AlphaComplexity.lean` | Sec. 4.1–4.3, App. B.1.1 (Cor. 4.2 & Thm. 4.4) | `diagPowersCost`, `graphDiagPowersCost`, `alphaPreprocessingCost`, `alphaArrangement`, `card_faceOfDim_alphaArrangement_le`, `alphaSolveFixedK`, `alphaSolveFixedK_eq`, `alphaSolveFixedKOps_le`, `alphaInertiaPolyOpt_one`, `alphaSolveOne_eq` |
| `Papers/arxiv_2605_00524/AlphaQuadratic.lean` | Sec. 4.3, App. B.1.2 (Thm. 4.5) | `prefixSumsCost`, `quadratic_pos_a2_diag_iff`, `quadratic_neg_a2_diag_iff`, `maxInteriorWeightCost`, `minInteriorWeightCost`, `alphaSolveTwo`, `alphaSolveTwo_eq`, `alphaSolveTwoOps_le` |
| `Papers/arxiv_2605_00524/ChiComplexity.lean` | Sec. 4.1–4.3, App. B.2.1 (Cor. 4.3 & Thm. 4.6) | `sortAndGroupSpectrumCost`, `traceZeroSubspace`, `chiInducedArrangement`, `card_faceOfDim_chiInducedArrangement_le`, `chiSolveFixedK`, `chiSolveFixedK_eq`, `chiSolveFixedKOps_le`, `chiInertiaPolyOpt_one`, `chiSolveOne_eq` |
| `Papers/arxiv_2605_00524/ChiQuadratic.lean` | Sec. 4.3, App. B.2.2 (Thm. 4.7, Alg. 1) | `sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset`, `coeff_zero_eq_neg_two_mul_card_edges_div_card_mul_coeff_two`, `chiBreakpoints`, `chiSolveTwo`, `chiSolveTwo_eq`, `chiSolveTwoOps_le` |
| `Papers/arxiv_2605_00524.lean` | Umbrella | Re-exports all seven modules |

### Reusable `PaperLib/` Foundations Added

- `PaperLib/Combinatorics/SpectralGraph/PowerInertia.lean`: distance chromatic numbers
  `SimpleGraph.distChromaticNum`, local triangles `SimpleGraph.trianglesAt`, $k$-partial
  walk-regularity `SimpleGraph.IsPartiallyWalkRegular`, polynomial diagonal extrema, and the
  Abiad–Coutinho–Fiol (2019) polynomial inertia-type bounds.
- `PaperLib/Combinatorics/SpectralGraph/HermitianPinching.lean`: Elphick–Wocjan (2019) Hermitian
  matrix pinching inequality and the Abiad–Coutinho–Fiol–Nogueira–Zeijlemaker (2022) second
  inertia-type chromatic lower bound for graph distance powers.
- `PaperLib/Geometry/HyperplaneArrangement/OrderedGaussian.lean`: comparison-counted MergeSort,
  operation-counted Gauss–Jordan linear system solver, and pointed orthant-face vertex-or-ray
  dichotomy over linearly ordered fields.
- `PaperLib/Geometry/HyperplaneArrangement/FaceSampling.lean`: constructive polynomial-time
  dimension-recursive hyperplane arrangement face sampling over linearly ordered fields.
