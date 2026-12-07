# Domination and Packing in Graphs (`arXiv:2602.18402`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs* (`arXiv:2602.18402`, 2026-03-16), verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

The notes below record the mathematical discrepancies encountered when formalizing Ákos Dúcz and Anna Gujgiczer, *Domination and packing in graphs* (`main.tex`, `arXiv:2602.18402`, 2026-03-16), together with compiling counterexamples on canonical `SimpleGraph` carriers and the sharp amended statements proved in Lean.

### 1. Unshifted Logarithm in the Quoted Lovász Bound (`main.tex:102-104`)

- **Compiled statement**: In Section 1 (`main.tex:102-104`), Lovász's bound between integral and fractional domination numbers is quoted as
  $$\frac{\gamma(G)}{\gamma_f(G)} \le \log(\Delta(G)),$$
  omitting the additive $+1$ terms from Lovász (1975) ($1 + \ln(1 + \Delta(G))$, or $1 + \ln \Delta(G)$ for $\Delta(G) \ge 1$).
- **Counterexample**: On the connected $2$-regular $5$-cycle `cycleGraph 5` (`Papers/arxiv_2602_18402/Intro.lean`), we have $\Delta(C_5) = 2$, $\gamma(C_5) = 2$, and $\gamma_f(C_5) = 5/3$, giving
  $$\frac{\gamma(C_5)}{\gamma_f(C_5)} = \frac{6}{5} > 1 = \log_2 2 > \ln 2.$$
  Verified in Lean under both natural and base-$2$ logarithms:
  - `Papers.arxiv_2602_18402.lovasz_unshifted_log_counterexample_cycleGraph_five`
  - `Papers.arxiv_2602_18402.lovasz_unshifted_logb_two_counterexample_cycleGraph_five`
- **Amended statement proved**: `Papers.arxiv_2602_18402.dominationNumber_div_fracDominationNumber_le` establishes
  $$\frac{\gamma(G)}{\gamma_f(G)} \le 1 + \ln(1 + \Delta(G))$$
  for every finite nonempty simple graph $G$.

### 2. Omitted Properness Condition for Homogeneously Orderable Graphs (`main.tex:359-361, 365-367, 375-379`)

- **Compiled statement**: Section 3 (`main.tex:359-361`) defines a homogeneous set as any nonempty $A \subseteq V(G)$ whose vertices share the same neighborhood in $V(G) \setminus A$, and calls $v$ h-extremal if there exists a homogeneous set $D \subseteq N^2[v]$ dominating $N^2[v]$, without requiring $D$ to be proper ($D \neq V(G)$, or $D \subsetneq N^2[v]$ whenever $|N^2[v]| > 1$, matching Brandstädt–Dragan–Nicolai, *Theoretical Computer Science* 172 (1997), 209–232). Without properness, $D = N^2[v] = V(G)$ is vacuously homogeneous whenever $v$ has eccentricity at most $2$, yielding two literal counterexamples (`Papers/arxiv_2602_18402/HomogeneousOrderable.lean`):
  1. **Literal Lemma 3.1 (`lem:hom_ord_n`, `main.tex:365-367`)**: In the connected $5$-cycle `cycleGraph 5`, vertex $0$ has $N^2[0] = V(C_5)$ and is literally h-extremal via $D = V(C_5)$ (`isLiteralHExtremal_cycleGraph_five_zero`), whereas no subset $D' \subseteq N[0]$ is a homogeneous dominating set of $N^2[0]$ (`not_exists_literalHomogeneousN2DomSet_subset_closedNeighbor_cycleGraph_five`).
  2. **Literal Theorem 3.2 (`main.tex:377-379`)**: On the connected $9$-vertex Rook's graph $K_3 \square K_3$ (`(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`), every suffix subgraph along row-major deletion has radius at most $2$ from its leading vertex, so $D = V(G^{\ge k})$ witnesses literal homogeneous orderability (`isLiteralHomogeneouslyOrderable_rooksGraphThree`), yet $\rho(K_3 \square K_3) = 1$ and $\gamma(K_3 \square K_3) = 3 > 2 \cdot 1$ (`two_mul_packingNumber_lt_dominationNumber_rooksGraphThree`).
- **Amended statements and proof note**:
  - Requiring properness inside $N^2[v]$ (`N²_G[v] ⊆ {v} ∨ D ⊂ N²_G[v]`, proved equivalent to component-properness `isHomogeneousN2DomSet_iff_ne_connectedComponentSupp` and `D ≠ Set.univ` on nontrivial connected graphs in `isHomogeneousN2DomSet_iff_ne_univ_of_connected`) restores both `exists_homogeneousN2DomSet_subset_closedNeighborSet` (Lemma 3.1) and `dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable` (Theorem 3.2).
  - In addition, the proof of Theorem 3.2 (`main.tex:381-389`) assumes that distance-$2$ pairs in $G$ remain at distance at most $2$ in suffix subgraphs $G^{\ge k}$, which can fail on arbitrary proper homogeneous orderings; we prove `exists_twoIsometric_homogeneousOrdering` showing that every finite properly homogeneously orderable graph admits a $2$-isometric homogeneous ordering, completing the proof of $\gamma(G) \le 2\rho(G)$ (`dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable`).

## Source & Attribution

- **Title**: *Domination and packing in graphs*
- **Author(s)**: Ákos Dúcz, Anna Gujgiczer
- **Copyright**: Copyright © 2026 Ákos Dúcz, Anna Gujgiczer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18402 (`arXiv:2602.18402v2`, 2026-03-16); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

Every definition, lemma, proposition, and theorem in Sections 1–5 of `main.tex` — together with the supporting planar combinatorial-map triangulation, discharging, Lubiw doubly lexical bipartite ordering, and Farber strongly chordal duality theorems — is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Statement discrepancies resolved with counterexamples**: Two literal statements in the preprint (the quoted unshifted $\log \Delta$ Lovász bound in Section 1, and the omitted properness condition $D \subsetneq V(G)$ in the definition of homogeneous dominating sets in Section 3) fail without their classical conditions; genuine-carrier Lean counterexamples and sharp amended theorems are proved and documented in `## Formalization Notes`.
- **Standard graph-theoretic conventions**: The general degree bound $\gamma(G) \le \Delta(G)\rho(G)$ in Section 1 uses the standard non-isolated-vertex condition (`∀ v, 1 ≤ G.degree v`, alongside an unconditional `max 1 G.maxDegree` version), Lemma 2.2 handles isolated vertices `G.degree v = 0` explicitly, and planar face triangulation assumes `3 ≤ Fintype.card V` as required by Euler's formula.
- **Unproved discussion in Section 6 (Summary)**: The closing open conjecture $\gamma(G) \le 3\rho(G)$ for planar graphs, open problems on rectangle/box intersection graphs, and the missing image file `planar_counterexample.png` (cited from Goddard–Henning 2002, absent from the staged arXiv source) lie outside the proved theorems of the paper.

## Module Architecture

### Paper Modules (`Papers/arxiv-2602.18402`)

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_18402.lean`](Papers/arxiv_2602_18402/) | Umbrella | Re-exports all paper modules under `Papers.arxiv_2602_18402` |
| [`Intro.lean`](Papers/arxiv_2602_18402/Intro.lean) | Section 1 | IP/LP chain `ρ ≤ ρ_f = γ_f ≤ γ`, repaired Lovász bound `γ / γ_f ≤ 1 + ln(1 + Δ)` + `C_5` counterexample, `γ ≤ Δ ρ` + unconditional `max 1 Δ * ρ`, second neighborhoods |
| [`Planar.lean`](Papers/arxiv_2602_18402/Planar.lean) | Section 2 | `X`-domination/packing, minimal counterexample lemmas (`lem:x_independent`, `lem:x_deg_7`, `lem:x_deg_2`, `lem:good_nbr_2`, `lem:good_nbr_3`), `lem:triangulate`, `lem:discharge`, minor-contraction graph `H`, Eq. (1) `γ_X ≤ 7 ρ_X`, and `γ(G) ≤ 7 ρ(G)` |
| [`HomogeneousOrderable.lean`](Papers/arxiv_2602_18402/HomogeneousOrderable.lean) | Section 3 | `IsHomogeneousSet`, literal properness counterexamples (`cycleGraph 5`, `K_3 □ K_3`), repaired `lem:hom_ord_n`, `2`-isometric ordering existence, `γ(G) ≤ 2 ρ(G)`, and `cycleGraph 4` sharpness |
| [`ChordalBipartite.lean`](Papers/arxiv_2602_18402/ChordalBipartite.lean) | Section 4 | `lem:split_lemma` (`split_A(G)` strongly chordal ↔ `G` chordal bipartite), `γ(G) ≤ 2 ρ(G)` for chordal bipartite graphs, and `cycleGraph 4` sharpness |
| [`Trees.lean`](Papers/arxiv_2602_18402/Trees.lean) | Section 5 | Direct rooted-`treeParent` proof of `γ(T) = ρ(T)` for every finite tree `T` |

### Reusable Background Modules (`PaperLib/`)

| Module | Reusable Theory Verified Under Standard Lean Axioms |
|:--- |:--- |
| `PaperLib/Combinatorics/PlanarExtremal/IndependentTriangulation.lean` | Genus-0 topological-planarity to planar `CombMap` bridge, independent-set-preserving face-splitting triangulation, and minimum-degree-`4` planar light-edge discharging (`∃ u v, H.Adj u v ∧ H.degree u ≤ 7 ∧ H.degree v ≤ 7`) |
| `PaperLib/Combinatorics/SimpleGraph/Chordal/DoublyLexical.lean` | Chordal bipartite graphs (`IsChordalBipartite`), doubly lexical binary matrix ordering (`exists_isDoublyLexical_reindex`), and Lubiw's Γ-free staircase characterization |
| `PaperLib/Combinatorics/SimpleGraph/Chordal/StronglyChordal.lean` | Strongly chordal graphs (`IsStronglyChordal`), simple vertices (`IsSimpleVertex`), strong elimination orderings (`IsStrongElimination`), Farber's theorem `γ(G) = ρ(G)` (and `subsetDominationNumber = subsetPackingNumber`), and `bipartiteSplit` |

## Main Source-to-Lean Correspondence

- **LP Relaxation Chain (Section 1, Eq. `eq:LP-relax`)**: `domination_packing_lp_chain`
- **Lovász Bound (Section 1, repaired + `C_5` counterexample)**: `dominationNumber_div_fracDominationNumber_le`, `lovasz_unshifted_log_counterexample_cycleGraph_five`, `lovasz_unshifted_logb_two_counterexample_cycleGraph_five`
- **Degree Bound (Section 1)**: `dominationNumber_le_maxDegree_mul_packingNumber`, `dominationNumber_le_max_one_maxDegree_mul_packingNumber`
- **Planar Bound (Section 2, Eq. (1) and Main Theorem)**: `xDominationNumber_le_seven_mul_xPackingNumber_of_isTopologicallyPlanar`, `dominationNumber_le_seven_mul_packingNumber_of_isTopologicallyPlanar`
- **Homogeneously Orderable Graphs (Section 3, amended Lemma 3.1, Theorem 3.2, `C_4` sharpness, and `C_5` / `K_3 □ K_3` counterexamples)**: `exists_homogeneousN2DomSet_subset_closedNeighborSet`, `exists_twoIsometric_homogeneousOrdering`, `dominationNumber_le_two_mul_packingNumber_of_isHomogeneouslyOrderable`, `dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`, `not_exists_literalHomogeneousN2DomSet_subset_closedNeighbor_cycleGraph_five`, `two_mul_packingNumber_lt_dominationNumber_rooksGraphThree`
- **Chordal Bipartite Graphs (Section 4, `lem:split_lemma`, Theorem 4.2, and `C_4` sharpness)**: `isStronglyChordal_bipartiteSplit_iff`, `dominationNumber_le_two_mul_packingNumber_of_isChordalBipartite`, `isChordalBipartite_and_dominationNumber_eq_two_mul_packingNumber_cycleGraph_four`
- **Trees (Section 5, Theorem 5.1)**: `dominationNumber_eq_packingNumber_of_isTree`
