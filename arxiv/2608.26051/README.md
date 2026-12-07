# The Value of Human Expertise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bradley Sturt, *The Value of Human Expertise* (`arXiv:2608.26051`).

## Formalization Notes

All mathematical definitions, propositions, lemmas, theorems, corollaries, algorithmic soundness guarantees, and analytical examples in the paper are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no substantive divergences from the source paper.

- **Compact finite-intersection property (Appendix A)**: The Lean statements (`compact_iInter_subtype_eq_empty_imp_exists_finset`, `compact_iInter_eq_empty_imp_exists_finset`, `compact_biInter_subtype_eq_empty_imp_exists_finset`) explicitly assume nonemptiness of the index set / ambient set so that the extracted finite subcollection is nonempty.
- **Numerical illustrations**: Graphical plot rendering in §4.3 (Figure 1) and empirical shortest-path grid simulations in §5.3 (Figure 2) are numerical illustrations rather than mathematical theorems; the underlying closed-form analytical curves for Figure 1 (`Assortment.lean`) and the MILP reformulation used in Figure 2 (`Reformulations.lean`) are formally proved.

## Source & Attribution

- **Title**: *The Value of Human Expertise*
- **Author(s)**: Bradley Sturt
- **Copyright**: Copyright © 2026 Bradley Sturt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26051 (`arXiv:2608.26051v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, lemmas, theorems, corollaries, algorithmic soundness
guarantees, and analytical examples in `Papers.arxiv_2608_26051` are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
unproved conjecture hypotheses.

- **Formalized scope**: §2 (problem setup, reduced uncertainty sets $\mathcal{U}_\eta$, nominal
  curves, the value of human expertise $\Delta$, Proposition 1 on monotonicity/convexity/continuity
  of nominal curves, and Proposition 2 characterizing $\underline{\eta} = \min_{\theta \in \mathcal{U}} \max_{x \in \mathcal{X}} f(x,\theta)$);
  §3 (Proposition 3 upper bound, Corollary 1 necessary condition, Theorem 1 minimax equivalence on
  $\mathcal{U}_{\underline{\eta}}$ proved via compact finite intersections and convexity without
  assuming convexity of $\mathcal{X}$ or Sion's minimax theorem, Corollary 2
  $\Delta = \text{min-max} - \text{max-min}$ under convexity, and Examples 1–2 including
  mixed-strategy probability measures); §4 and Appendix D (nonparametric random utility
  maximization assortment optimization over
  `Convexity.StdSimplex ℝ (Equiv.Perm (Fin (n + 1)))` and the four-product retail case study,
  impossibility of identification, exact nominal curves, $\underline{\eta} = 191/8$,
  $\Delta = 23/8$, and the optimality phase transition at $\eta = 304/9$); §5 and Appendix C
  (combinatorial minimization under Bertsimas--Sim budget uncertainty sets via
  `Optimization.budgetPolytope` and `Optimization.budgetedUncertaintySet`, Lemma 1 non-robust lower
  bound and equality when $\eta \le \min_{I \in \mathcal{I}} \sum_{j \in I} \hat{c}_j$, Theorem 2
  support-disjointness iff characterization, Corollary 3 and Proposition 4 disjointness/uniqueness
  sufficient conditions and worst-case nominal attainment, Lemma 2 near-optimal constraint
  reduction, Claim 1 and Proposition 5 hitting-set sufficient condition via integer-budget extreme
  points `Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int`, and concrete
  disjoint-path and intersecting-hypergraph instances); §6.1.1 and Appendix E (Lemma 3 extended
  formulation of $\mathcal{U}_\eta$, Propositions 6–7 MILP reformulations via affine Farkas
  duality and McCormick envelopes, totally unimodular combinatorial optimization Example 3,
  multinomial logit assortment Example 4, and the two-product nonconvex MNL instance with
  $\Delta = 1/10$); §6.1.2 (Algorithm 1 two-level cutting plane step-by-step soundness and
  finite-$\mathcal{X}$ inner-loop termination); §6.2 (augmented/globalized robust optimization
  monotonicity, $\lambda \to \infty$ convergence, performance-guarantee proposition, inner
  objective convexity, and nominal-curve-constrained policy selection); and Appendices A–B
  (topological compactness, semicontinuity, compact finite-intersection details for Theorem 1, and
  nominal-curve continuity).
- **Numerical illustrations**: Graphical plot rendering in §4.3 (Figure 1, whose closed-form
  analytical curves are proved in `Assortment.lean`) and empirical shortest-path grid simulation
  plots in §5.3 (Figure 2, which solves numerical MILP instances using the reformulation proved in
  `Reformulations.lean`) are numerical illustrations rather than additional mathematical theorems.

## Module Structure

- `Papers/arxiv_2608_26051.lean` — Umbrella module exporting the entire formalization.
- `Papers/arxiv_2608_26051/Defs.lean` — Topological compactness/semicontinuity preliminaries
  (Appendix A.1), core optimization definitions (§2.1–§2.5), attainment, and Proposition 2
  (`etaLower_eq_minmaxVal`, `valueOfHumanExpertise_eq`).
- `Papers/arxiv_2608_26051/Theory.lean` — Propositions 1 and 3, Corollaries 1 and 2, Theorem 1
  (via compact finite intersections and convexity in Appendix A.2, without assuming convexity of
  $\mathcal{X}$ or Sion's minimax theorem), nominal-curve convexity and continuity (Appendix B),
  and Examples 1–2 (§3).
- `Papers/arxiv_2608_26051/Assortment.lean` — Nonparametric RUM choice models over
  `Convexity.StdSimplex ℝ (Equiv.Perm (Fin (n + 1)))` and complete analysis of the four-product
  retail case study (§4, Appendix D).
- `Papers/arxiv_2608_26051/BudgetUncertainty.lean` — Combinatorial minimization under
  Bertsimas--Sim budget uncertainty sets (`Optimization.budgetPolytope`,
  `Optimization.budgetedUncertaintySet`), Lemma 1 non-robust lower bound and equality when
  `η ≤ nonRobustMin`, Theorem 2 support-disjointness iff characterization, Corollary 3
  and Proposition 4 disjointness/uniqueness sufficient conditions and worst-case nominal
  attainment, Lemma 2 near-optimal constraint reduction, Claim 1 and Proposition 5 hitting-set
  sufficient condition via `Set.IsHittingSet` and integer-budget extreme points
  (`Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int`), and concrete disjoint-path /
  intersecting-hypergraph witnesses (§5, Appendix C).
- `Papers/arxiv_2608_26051/Reformulations.lean` — Polyhedral extended formulations and strong-duality
  MILP reformulations for binary linear and linear-fractional objectives, totally unimodular
  polytopes (`Matrix.IsTotallyUnimodular`), MNL McCormick linearizations
  (`Optimization.IsBilinearMcCormick`), and the two-product MNL nonconvex positive-$\Delta$
  instance (§6.1.1, Appendix E).
- `Papers/arxiv_2608_26051/Disappointment.lean` — Soundness and finite inner-loop termination of
  Algorithm 1 (§6.1.2), globalized robust optimization convergence, performance bounds, and inner
  convexity, and constrained nominal-curve optimization (§6.2).
