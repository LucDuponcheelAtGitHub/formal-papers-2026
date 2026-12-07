# Distance-$k$ Domination Number in Triangular Matchstick Graphs (`arXiv:2605.30655`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Distance-$k$ Domination Number in Triangular Matchstick Graphs* by Juan Gabriel Gutierrez Alva and Jorge Luis Neira Riveros (`arXiv:2605.30655`).

All compiled definitions, intermediate lemmas, theorems, corollaries, and refutations of the cited Harris et al. bounds in the paper are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with a local repair to a coefficient typo in the printed definition of $P_{k+1,1}$ (`sections/1_correction/reason.tex:12`; see `## Formalization Notes`).

## Formalization Notes

Formalization of *Distance-$k$ Domination Number in Triangular Matchstick Graphs* by Juan Gabriel Gutierrez Alva and Jorge Luis Neira Riveros (`arXiv:2605.30655`).

### 1. Formula Discrepancy in $P_{k+1,1}$ (`sections/1_correction/reason.tex:10-14`, `arXiv:2605.30655`)

- **Printed statement**: In `sections/1_correction/reason.tex:10-14`, the periodic pattern $P_{k+1,1}$ on $T_\infty$ is written as
  $$\bigl\{((2k+1)x + ky)\alpha_1 + (kx + (2k+1)y)\alpha_2 : x, y \in \mathbb{Z}\bigr\},$$
  with $\alpha_1 = (1, 0)$ and $\alpha_2 = (-1/2, \sqrt{3}/2)$.
- **Note**: The generator matrix $\begin{pmatrix} 2k+1 & k \\ k & 2k+1 \end{pmatrix}$ has determinant $(2k+1)^2 - k^2 = 3k^2 + 4k + 1 \neq D_k = 3k^2 + 3k + 1$ (e.g. index $8$ rather than $7$ when $k = 1$). Consequently, the literal set fails to contain boundary corners such as $(7, 0)$ in $T_7$ and fails to distance-$k$ dominate $T_\infty$ for every $k \ge 1$ (every point $(a, b)$ of this set satisfies $(3k+1) \mid (a + b)$, so the lattice point $(k+1, k+1)$ lies at distance at least $k + 1$ from the literal set).
- **Lean 4 counterexample and formalization**:
  - `Papers.arxiv_2605_30655.literalPattern` records the literal printed set formula.
  - `Papers.arxiv_2605_30655.seven_zero_not_mem_literalPattern_one` and `Papers.arxiv_2605_30655.not_isDistDominatingSet_literalPattern` formally prove under standard Lean axioms that $(7, 0) \notin P_{2,1}^{\mathrm{lit}}$ and that `literalPattern k` is not a distance-$k$ dominating set of `SimpleGraph.triangularLatticeGraph` for any $k \ge 1$.
  - Replacing the coefficient $ky$ in the $\alpha_1$-coordinate by $(k+1)y$ yields the repaired lattice `Papers.arxiv_2605_30655.domPattern k`, with generator matrix $\begin{pmatrix} 2k+1 & k+1 \\ k & 2k+1 \end{pmatrix}$ of determinant $D_k = 3k^2 + 3k + 1$ (equivalently $D_k \mid ka - (2k+1)b$), which matches the paper's subsequent descriptions (`(7, 0) ∈ P_{2,1}`, `V_k^{\mathrm{in}}`, `V_k^{\mathrm{ex}}`, `B_k`, $T_{21}$ cover of size $46$, and the three-phase improvement for $k = 1$).
  - `Papers.arxiv_2605_30655.isDistDominatingSet_triangularLatticeGraph_domPattern` verifies that `domPattern k` is distance-$k$ dominating in $T_\infty$ for every $k \in \mathbb{N}$, and all downstream lemmas and theorems in Sections 2–4 hold in full on `domPattern`.

*(Note: Harris et al. Theorems 4.2 and 4.3, quoted in `sections/intro.tex:52-72`, are cited external claims that `arXiv:2605.30655` itself refutes in Section 2; their concrete and asymptotic refutations are formalized in `Papers/arxiv_2605_30655/Correction.lean`.)*

## Source & Attribution

- **Title**: *Distance-$k$ Domination Number in Triangular Matchstick Graphs*
- **Author(s)**: Juan Gabriel Gutierrez Alva, Jorge Luis Neira Riveros
- **Copyright**: Copyright © 2026 Juan Gabriel Gutierrez Alva, Jorge Luis Neira Riveros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30655 (`arXiv:2605.30655v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Scope & Main Results |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2605_30655/Defs.lean) | Centered hexagonal numbers $D_k = 3k^2 + 3k + 1$, embedding of $T_d$ into $T_\infty$ and Euclidean realization, shortest-path graph distance, 1-Lipschitz retraction `projToTriangularVertex`, hexagonal ball cardinality $|B^{\mathrm{tri}}_k(c)| = D_k$, literal and repaired periodic pattern `domPattern k`. |
| [Correction.lean](Papers/arxiv_2605_30655/Correction.lean) | Disproof of the literal `literalPattern` formula, ball-packing lower bound (`harris_lemma_3_1_*`), concrete ($T_{63}$, $T_{285}$) and asymptotic ($q \ge 9$, $q \ge 15$) refutations of Harris et al. Theorems 4.2 and 4.3, explicit $T_7$ ($9$-vertex) and $T_{21}$ ($46$-vertex) covers, and degree-$6$ junction witnesses. |
| [Generalization.lean](Papers/arxiv_2605_30655/Generalization.lean) | Internal pattern vertex count $V_k^{\mathrm{in}} = (D_k + 5)/2$, exterior count $V_k^{\mathrm{ex}} = 3k$ and shared-side overlap $B_k = 2k + 2$, six-copy intersection count $I_q = (q - 1)(q - 2)/2$, algebraic inclusion-exclusion identity, and generalized upper bound on $\gamma_k(T_{D_k q + \beta})$. |
| [Improvement.lean](Papers/arxiv_2605_30655/Improvement.lean) | Three-phase $k = 1$ upper-bound construction for $T_{7q + \beta}$: Phase I extension (`phaseOneDomFinset`), Phase II $(4, 4)$-translation parallel to $\ell_z$ (`phaseTwoShiftedFinset`), Phase III corner optimizations in $T_{7+\beta}^L$ and $T_{7+\beta}^U$ (`phaseThreeShiftedFinset`), and `dominationNumber_triangularGridGraph_improved_bound`. |
| [Radius.lean](Papers/arxiv_2605_30655/Radius.lean) | Three-coordinate shortest-path distance formula, corner attainment of eccentricity, inductive strip shift from $T_d$ to $T_{d+3}$, exact graph radius $\lceil 2d/3 \rceil$, and the sharp characterization $\gamma_k(T_d) = 1 \iff \lceil 2d/3 \rceil \le k$. |
| [`Papers/arxiv_2605_30655.lean`](Papers/arxiv_2605_30655/) | Root umbrella module re-exporting all formalization leaves. |

## Source Correspondence

| Compiled Source Item | Formalized Declaration(s) |
|:--- |:--- |
| `sections/intro.tex:52-61` (Cited Harris et al. Thm 4.2) & `reason.tex:100-115` | `Papers.arxiv_2605_30655.harris_thm_4_2_counterexample_63`, `not_harris_thm_4_2`, `harris_thm_4_2_lt_of_nine_le`, `exists_harris_thm_4_2_asymptotic_contradiction` |
| `sections/intro.tex:63-72` (Cited Harris et al. Thm 4.3) & `reason.tex:117-132` | `Papers.arxiv_2605_30655.harris_thm_4_3_counterexample_285`, `not_harris_thm_4_3`, `harris_thm_4_3_lt_of_fifteen_le`, `exists_harris_thm_4_3_asymptotic_contradiction` |
| `sections/1_correction/reason.tex:10-14` ($P_{k+1,1}$ formula & repair) | `Papers.arxiv_2605_30655.not_isDistDominatingSet_literalPattern`, `seven_zero_not_mem_literalPattern_one`, `domPattern`, `isDistDominatingSet_triangularLatticeGraph_domPattern` |
| `sections/1_correction/reason.tex:85, 98` ($T_7$, $T_{21}$, degree-$6$ junctions) | `Papers.arxiv_2605_30655.dominationNumber_triangularGridGraph_seven_le`, `dominationNumber_triangularGridGraph_twentyOne_le`, `fourteen_seven_interior_twentyOne`, `thirtyEight_nineteen_interior_fiftySeven` |
| `sections/2_generalization/lem_internal_pattern_count.tex:3-9` | `Papers.arxiv_2605_30655.card_standardInternalPattern`, `two_mul_card_standardInternalPattern` |
| `sections/2_generalization/lem_external_pattern_count.tex:3-12` | `Papers.arxiv_2605_30655.card_standardExternalPattern`, `card_sharedSidePattern` |
| `sections/2_generalization/lem_six_copy_intersections.tex:4-11` | `Papers.arxiv_2605_30655.card_sixCopyIntersections` |
| `sections/intro.tex:84-94` & `thm_general_upper_bound.tex:4-98` | `Papers.arxiv_2605_30655.general_inclusion_exclusion_eq`, `card_tilingDomFinset`, `distDomNum_triangularGridGraph_general_upper_bound_zero`, `distDomNum_triangularGridGraph_general_upper_bound` |
| `sections/intro.tex:98-103` & `improvement.tex:8-181` | `Papers.arxiv_2605_30655.dominationNumber_le_phaseOne`, `dominationNumber_le_phaseTwo`, `dominationNumber_triangularGridGraph_improved_bound`, `dominationNumber_triangularGridGraph_improved_bound_real` |
| `sections/4_radius/radius.tex:48-53` | `Papers.arxiv_2605_30655.triangularGridGraph_two_mul_dist`, `triangularGridGraph_dist_eq_half_sum` |
| `sections/4_radius/radius.tex:77-80` | `Papers.arxiv_2605_30655.triangularGridGraph_eccent_eq_max_corners`, `exists_corner_edist_eq_eccent` |
| `sections/intro.tex:107-112` & `radius.tex:8-138` | `Papers.arxiv_2605_30655.radius_triangularGridGraph`, `radius_triangularGridGraph_eq_ceil`, `radius_toNat_triangularGridGraph` |
| `sections/4_radius/radius_coro.tex:8-12` | `Papers.arxiv_2605_30655.distDomNum_triangularGridGraph_eq_one_of_le`, `distDomNum_triangularGridGraph_eq_one_of_ceil_le`, `distDomNum_triangularGridGraph_eq_one_of_le_floor`, `distDomNum_triangularGridGraph_eq_one_iff` |

## Canonical Carriers Reused

- `Combinatorics.Grid.TriangularVertex`, `Combinatorics.Grid.triangularGridGraph` ($T_d$)
- `SimpleGraph.triangularLatticeGraph`, `Combinatorics.Grid.triangularDist`, `Combinatorics.Grid.triangularBall` ($T_\infty$)
- `SimpleGraph.IsDistDominatingSet`, `SimpleGraph.distDomNum`, `SimpleGraph.dominationNumber` ($\gamma_k$, $\gamma$)
- `SimpleGraph.eccent`, `SimpleGraph.radius` ($\mathrm{ecc}$, $r_d$)
