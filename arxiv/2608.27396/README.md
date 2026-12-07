# Formalization of `arXiv:2608.27396`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sharp quadratic $\chi$-binding functions for powers of bipartite graphs*
- **Author(s)**: Arpan Sadhukhan, Suraj Kumar Sahoo
- **Copyright**: Arpan Sadhukhan (2026)
- **Source**: https://arxiv.org/abs/2608.27396 (`arXiv:2608.27396v1`, submitted 2026-08-27); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the definitions, lemmas, theorems, and self-contained remark inequalities** in `{main.tex,introduction.tex,Results.tex}` with **zero `sorry`s** and **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). On the remark following Theorem 4.3 (`Results.tex:246-251`), the self-contained inequalities ($\chi(\Gamma_q^2) \ge \frac{1}{208}\omega(\Gamma_q^2)^2$, $\deg(p) = q+1$, $\omega(\Gamma_q^2) \ge q+2$) are formalized, while its final girth-$6$ corollary cites an external theorem of Chakraborty et al. (2026) not used elsewhere in the paper.

All graph-theoretic statements use canonical `Mathlib` and `PaperLib` carriers: `SimpleGraph`, `SimpleGraph.graphPower` (`PaperLib.Combinatorics.SimpleGraph.DistancePower`), `SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.chromaticNumber`, `SimpleGraph.cliqueNum`, `SimpleGraph.indepNum`, `SimpleGraph.maxDegree`, `(SimpleGraph.cycleGraph 4).Free`, `Configuration.ProjectivePlane`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.bernoulliMeasure`, `Nat.exists_prime_lt_and_le_two_mul`, and `Asymptotics.IsTheta`.

## Module Structure

- `Papers/arxiv_2608_27396.lean` — Root module re-exporting the complete formalization.
- `Papers/arxiv_2608_27396/ProjectivePlane.lean` — Definition of $\mathrm{PG}(2, q)$ as 1D/2D subspaces of $\mathbb{F}_q^3$, vector-space duality, `Configuration.ProjectivePlane` instance (`instProjectivePlanePG`), Lemma 2.1 (`lem:pgfacts`), arcs, and finite-field existence for prime powers.
- `Papers/arxiv_2608_27396/UpperBound.lean` — Closed distance balls, greedy vertex coloring, bipartite walk parity, Lemma 3.1 (`lem:upper-even`), Lemma 3.2 (`lem:upper-odd`), and the combined upper bound $f_r(t) \le 2 t^2$ ($r \in \mathbb{N}$) and $f_1(t) \le 2$.
- `Papers/arxiv_2608_27396/SplitProjectivePlane.lean` — Split projective-plane graph $\Gamma_q(\xi)$, Lemma 4.1 (`lem:basic-split`), exact adjacency characterizations in $\Gamma_q^2$, and deterministic reductions for $\chi(\Gamma_q^2)$ and $\omega(\Gamma_q^2)$.
- `Papers/arxiv_2608_27396/ProbabilisticBound.lean` — Product $\mathrm{Bernoulli}(q^{-1/3})$ measure on incidences, Lemma 4.2 (`lem:prob-estimates`), and Theorem 4.3 (`thm:r=2 lower bound`).
- `Papers/arxiv_2608_27396/Subdivision.lean` — Uniform $L$-subdivision $S_L(H)$, bipartiteness, exact distance scaling $\mathrm{dist}_{S_L(H)}(u, v) = L \cdot \mathrm{dist}_H(u, v)$, $C_4$-free edge-family bound, and Lemma 5.1 (`lem:subdivision-transfer`).
- `Papers/arxiv_2608_27396/MainTheorem.lean` — Theorem 5.2 (`thm:lower-higher`), pointwise $\chi$-binding function $f_r(t)$ (universal over all finite vertex types), Bertrand's-postulate lower bound, and Theorem 1.1 (`thm:main`).

## Fidelity Table

| Source Item | Source Location | Lean Declaration (`Papers.arxiv_2608_27396`) | Module | Carriers | Hypotheses & Quantifiers | Status |
|---|---|---|---|---|---|---|
| Def (Graph power $G^r$) | `Results.tex:7-10` (`def:gpow`) | `SimpleGraph.graphPower` | `PaperLib.Combinatorics.SimpleGraph.DistancePower` | Canonical `SimpleGraph`, `SimpleGraph.edist` | Exact match: $u \ne v \land \mathrm{edist}_G(u,v) \le r$ | Reused upstream |
| Def ($\mathrm{PG}(2, q)$) | `Results.tex:18-26` | `PGPoint`, `PGLine`, `PGIncidence`, `instProjectivePlanePG` | `ProjectivePlane.lean` | 1D/2D `Submodule K (Fin 3 → K)`, `Configuration.ProjectivePlane` | Generalizes to any field $K$ | Faithful (generalizes) |
| Lemma 2.1 | `Results.tex:30-50` (`lem:pgfacts`) | `card_pgPoint`, `card_pgLine`, `card_points_on_line`, `card_lines_through_point`, `existsUnique_line_of_ne`, `existsUnique_point_of_ne` | `ProjectivePlane.lean` | `PGPoint`, `PGLine`, `Fintype.card` | All 5 parts (i)–(v) for any finite field $K$ of order $q$ | Faithful (generalizes) |
| Lemma 3.1 | `Results.tex:58-71` (`lem:upper-even`) | `chromaticNumber_graphPower_even_le` | `UpperBound.lean` | `SimpleGraph`, `graphPower`, `chromaticNumber`, `cliqueNum` | Finite graph $G$, $r = 2s$ ($s \in \mathbb{N}$) | Faithful (generalizes) |
| Lemma 3.2 | `Results.tex:73-82` (`lem:upper-odd`) | `chromaticNumber_graphPower_odd_le` | `UpperBound.lean` | `SimpleGraph`, `IsBipartite`, `graphPower`, `chromaticNumber`, `cliqueNum` | Finite bipartite $G$, $r = 2s+1$ ($s \in \mathbb{N}$) | Faithful (generalizes) |
| Construction ($\Gamma_q$) | `Results.tex:96-108` (`def:sppg`) | `splitPG`, `pointPart`, `linePart`, `splitPGMeasure` | `SplitProjectivePlane.lean`, `ProbabilisticBound.lean` | `SimpleGraph (PGPoint K ⊕ (PGLine K × Bool))`, `Measure.pi`, `bernoulliMeasure` | Exact bipartition, signed line-vertices, $\rho = q^{-1/3}$ | Faithful |
| Lemma 4.1 | `Results.tex:110-119` (`lem:basic-split`) | `splitPG_isBipartite`, `splitPG_c4Free`, `splitPG_maxDegree_le` | `SplitProjectivePlane.lean` | `IsBipartite`, `(cycleGraph 4).Free`, `maxDegree` | Holds for every sign assignment $\xi$ | Faithful |
| Lemma 4.2 | `Results.tex:123-213` (`lem:prob-estimates`) | `prob_indepNum_point_gt_13_le`, `prob_cliqueNum_point_ge_4q_le`, `prob_cliqueNum_line_ge_4q_le`, `prob_splitPG_good_tendsto_one`, `exists_good_splitPG_outcome` | `ProbabilisticBound.lean` | `splitPGMeasure`, `indepNum`, `cliqueNum` | Probability tends to $1$ as $|K| \to \infty$ (universe-polymorphic $K$); simultaneous outcome exists for large $|K|$ | Faithful |
| Theorem 4.3 | `Results.tex:217-243` (`thm:r=2 lower bound`) | `exists_bipartite_c4Free_square_lower_bound` | `ProbabilisticBound.lean` | `SimpleGraph`, `IsBipartite`, `(cycleGraph 4).Free`, `maxDegree`, `graphPower`, `chromaticNumber`, `cliqueNum` | All sufficiently large prime powers $q$ | Faithful |
| Remark (after Thm 4.3) | `Results.tex:246-251` | `exists_bipartite_square_ratio_lower_bound`, `splitPG_degree_point`, `splitPG_cliqueNum_ge` | `MainTheorem.lean`, `SplitProjectivePlane.lean` | `graphPower`, `chromaticNumber`, `cliqueNum`, `degree` | Self-contained inequalities $\chi(\Gamma_q^2) \ge \frac{1}{208}\omega(\Gamma_q^2)^2$, $\deg(p) = q+1$, $\omega(\Gamma_q^2) \ge q+2$ (girth-$6$ corollary cites Chakraborty et al. 2026) | Faithful |
| Def ($L$-subdivision $S_L(H)$) | `Results.tex:273-275` | `uniformSubdivision`, `uniformSubdivision_one_iso` | `Subdivision.lean` | `SimpleGraph (SubdivVert H L)` | Exact $L$-edge replacement for $L \ge 1$; $S_1(H) \simeq_g H$ | Faithful |
| Lemma 5.1 | `Results.tex:278-311` (`lem:subdivision-transfer`) | `subdivision_transfer`, `uniformSubdivision_graphPower_induce_iso` | `Subdivision.lean` | `IsBipartite`, `(cycleGraph 4).Free`, `graphPower`, `cliqueNum`, `maxDegree` | Finite $C_4$-free bipartite $H$, $L \ge 2$, $r \in \{2L, 2L+1\}$ | Faithful |
| Theorem 5.2 | `Results.tex:315-345` (`thm:lower-higher`) | `exists_bipartite_higher_power_lower_bound` | `MainTheorem.lean` | `SimpleGraph`, `IsBipartite`, `graphPower`, `chromaticNumber`, `cliqueNum` | Every $r \ge 3$ and all sufficiently large prime powers $q$ | Faithful |
| Theorem 1.1 | `introduction.tex:15-24`, `Results.tex:348-361` (`thm:main`) | `chiBindingFun`, `chromaticNumber_graphPower_le_chiBindingFun`, `chiBindingFun_isTheta_sq`, `chiBindingFun_theta_bounds`, `chiBindingFun_one_le_two` | `MainTheorem.lean` | `SimpleGraph`, `IsBipartite`, `graphPower`, `chromaticNumber`, `cliqueNum`, `Asymptotics.IsTheta` | Every $r \ge 2$: $f_r(t) = \Theta_r(t^2)$ (and $f_1(t) \le 2$) | Faithful |

## Formalization Notes

No mathematical errata or discrepancies were found in the compiled LaTeX source (`{main.tex,introduction.tex,Results.tex}`). Every compiled definition, lemma, theorem, and proof argument formalized verbatim without requiring statement repairs.
