# Linear Turán Number of the 3-Graph $P_5$ (`arXiv:2601.19068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chaoliang Tang, Hehui Wu, and Junchi Zhang, *"The linear Turán number of the 3-graph $P_5$"* (`arXiv:2601.19068v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical hypergraph carriers from `TauCeti.UniformHypergraph`, `PaperLib.Combinatorics.Hypergraph.LinearTuran`, `PaperLib.Combinatorics.Hypergraph.Saturation`, and `PaperLib.Combinatorics.Hypergraph.LinearPathTuran`.

## Formalization Notes

This section records mathematical statement and formula discrepancies identified in the compiled
source `main.tex` (`arXiv:2601.19068v1`) during Lean 4 formalization,
together with compiling counterexample witnesses and the corresponding amended statements.

1. **Example 3.3 (`main.tex:472`) — number of center pairs in $C_4$**:
   - **Source statement**: "$C_4$ is a graph with one center pair and no 2-centers".
   - **Note**: Under Definition 3.2(2) (`main.tex:465`), the `4`-edge linear cycle $C_4$
     (`TauCeti.UniformHypergraph.looseCycle 3 4` with hyperedges $\{0,1,2\}, \{2,3,4\}, \{4,5,6\},
     \{6,7,0\}$) has **two** disjoint center pairs ($\{0, 4\}$ and $\{2, 6\}$), not one (as also
     drawn in red in Figures 3 and 4).
   - **Counterexample & repair** (`Papers/arxiv_2601_19068/CenterClassification.lean`):
     `card_centerPairs_looseCycle_four_ne_one` proves `#(centerPairs (looseCycle 3 4)) ≠ 1`, while
     `centerPairs_looseCycle_four_eq` and `card_centerPairs_looseCycle_four` establish
     `centerPairs (looseCycle 3 4) = {{0, 4}, {2, 6}}` and `#(centerPairs (looseCycle 3 4)) = 2`.

2. **Proposition 3.4 (`main.tex:532–534`, Figure 4) — connected
   `3`-graphs with $\gamma(U) = 2$**:
   - **Source statement**: "There are two connected subgraphs for which $\gamma(U)=3$ and three
     subgraphs with $\gamma(U)=2$."
   - **Note**: Alongside `P_2` (`loosePath 3 2`), `L_{14}` (`graphL14`), and `C_4`
     (`looseCycle 3 4`), the `3`-edge linear path `P_3` (`loosePath 3 3`, on `7` vertices)
     is also connected and satisfies $\gamma(P_3) = 2$ (via its two disjoint center pairs $\{0, 4\}$
     and $\{2, 6\}$). Hence there are **four** pairwise non-isomorphic connected linear `3`-uniform
     hypergraphs with $\gamma(U) = 2$, not three.
   - **Counterexample & sharp classification** (`Papers/arxiv_2601_19068/CenterClassification.lean`):
     `four_nonIso_connected_gamma_eq_two` exhibits `P_2`, `P_3`, `L_{14}`, and `C_4` as four
     pairwise non-isomorphic connected linear `3`-uniform hypergraphs each satisfying
     `maxDisjointCenterPairs = 2`. The complete sharp classification is proved in
     `maxDisjointCenterPairs_eq_two_iff` (`maxDisjointCenterPairs U = 2 ↔ U.IsIso (loosePath 3 2) ∨
     U.IsIso (loosePath 3 3) ∨ U.IsIso graphL14 ∨ U.IsIso (looseCycle 3 4)`).

3. **Proof of Lemma 3.8 (`main.tex:697`) — $\gamma(S_k)$ indexing**:
   - **Source statement**: "Suppose $V$ is a $k$-star with $2k$ leaves, $k\ge 2$. Note that
     $\gamma(S_4)=2$ and $\gamma(S_{2k})=0$ for $k\ge 3$."
   - **Note**: By the standing definition at `main.tex:303`, $S_k$ denotes the $k$-edge linear
     star (`TauCeti.UniformHypergraph.looseStarUniform 3 k`, with $2k$ leaves and $2k + 1$
     vertices). Under this definition, $\gamma(S_4) = 0 \ne 2$ (in fact $\gamma(S_k) = 0$ for every
     $k \ge 3$, while $\gamma(S_2) = \gamma(P_2) = 2$).
   - **Counterexample & repair** (`Papers/arxiv_2601_19068/FourEdgeAvoidance.lean` and
     `CenterClassification.lean`): `maxDisjointCenterPairs_looseStarUniform_four_ne_two` proves
     `maxDisjointCenterPairs (looseStarUniform 3 4) = 0 ∧ maxDisjointCenterPairs (looseStarUniform 3
     4) ≠ 2`, and `maxDisjointCenterPairs_looseStarUniform_of_three_le` proves
     `maxDisjointCenterPairs (looseStarUniform 3 k) = 0` for all $k \ge 3$. The intended bound
     $\gamma(V) \le 2$ (`main.tex:698`) holds regardless.

4. **Proof of Lemma 3.8 (`main.tex:701`) — vertex-order threshold**:
   - **Source statement**: "$|E(V)|\le |V|+2<\frac{15}{11}|V|$ since $|V|\ge 5$."
   - **Note**: The strict inequality $n + 2 < \frac{15}{11} n$ fails at $n = 5$ ($15 \cdot 5 =
     75 < 77 = 11 \cdot (5 + 2)$) and holds for $n \ge 6$. Because $V$ is a connected linear non-star
     `3`-uniform hypergraph, it contains $P_3$ or $C_3$, so $|V| \ge 6$ actually holds.
   - **Counterexample & repair** (`Papers/arxiv_2601_19068/FourEdgeAvoidance.lean` and
     `CenterClassification.lean`): `fourEdgeAvoidance_nonStar_threshold_witness` proves
     `15 * 5 < 11 * (5 + 2) ∧ ∀ n : ℕ, 6 ≤ n → 11 * (n + 2) < 15 * n`, and
     `six_le_card_of_not_isStarSubgraph` proves `6 ≤ Fintype.card V` for every connected linear
     non-star `3`-graph.

5. **Lemma 3.10 (`main.tex:1053–1055`) — missing connectedness hypotheses on $U$ and $V$**:
   - **Source statement**: "Let $U$ and $V$ be two disjoint non-star subgraphs in $G$, then
     $|E(U\cup V)|\leq |E_3(U)|+|E_3(V)|+a(U)+a(V)$, where $a(X)$ is the number of center pairs in
     $X$, $X=U,V$."
   - **Note**: Without assuming that $U$ and $V$ are connected (which the proof invokes via
     Lemma 3.6 and $|E(U)|\ge 3$ at `main.tex:1059–1061`), the stated inequality fails on
     disjoint disconnected non-star induced subhypergraphs inside an extremal candidate `G`. In the
     extremal graph $G_0$ (`extremalG0`, satisfying `IsExtremalCandidate extremalG0`), the
     disjoint `4`-vertex subsets `U_set = {0, 1, 5, 6}` and `V_set = {2, 3, 9, 10}` induce
     non-star subhypergraphs (`|V| = 4 ≠ 1 + 2k`) with $|E_3(U)| = |E_3(V)| = 1$ and $a(U), a(V)
     \le \binom{4}{2} = 6$ (in fact $a(U) = a(V) = 3$), giving right-hand side $\le 14$ (actually
     $8$), whereas $|E(U \cup V)| = 15$.
   - **Counterexample & repair** (`Papers/arxiv_2601_19068/StarComponents.lean`):
     `card_incEdgesSet_union_not_le_without_isConnected` provides the compiling counterexample on
     `extremalG0`, and `IsExtremalCandidate.card_incEdgesSet_union_le_of_not_isStarSubgraph` proves
     the amended inequality with explicit connectedness hypotheses `hconnU` and `hconnV`.

## Source & Attribution

- **Title**: *The linear Turán number of the 3-graph $P_5$*
- **Author(s)**: Chaoliang Tang, Hehui Wu, Junchi Zhang
- **Copyright**: Copyright © 2026 Chaoliang Tang, Hehui Wu, Junchi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19068 (`arXiv:2601.19068v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness scope**: Every formalizable mathematical definition, lemma, proposition, claim, corollary, and theorem in `main.tex` (`arXiv:2601.19068v1`, Sections 1–4) is formalized and proved in full.
- **Győri–Salia Conjecture**: The open conjecture for general path length `k ≥ 5` (`TauCeti.UniformHypergraph.LinearPathTuranConjecture` in `PaperLib/Combinatorics/Hypergraph/LinearPathTuran.lean`) is recorded as a canonical `Prop` definition, and its `k = 5` bound is proved unconditionally in `linearExtremalNumber_loosePath_five_conj_bound`.
- **Statement discrepancies**: Five statement and proof-inequality discrepancies in `arXiv:2601.19068v1` are documented with compiling counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Main Results (`Papers.arxiv_2601_19068`)

- **Linear Turán upper bound (Theorem 1.2)**: `eleven_mul_card_edges_le_fifteen_mul_card` (`11 * #H.edges ≤ 15 * Fintype.card V`) and `card_edges_le_fifteen_div_eleven_mul_card` (`(#H.edges : ℝ) ≤ (15 / 11 : ℝ) * (Fintype.card V : ℝ)`).
- **Extremal characterization (Theorem 1.2)**: `eleven_mul_card_edges_eq_fifteen_mul_card_iff` and `eleven_mul_card_edges_eq_fifteen_mul_card_iff_isIso_components` establish equality iff `H` is isomorphic to a vertex-disjoint union `disjointCopies m extremalG0` of the `11`-vertex, `15`-edge hypergraph `G₀` (`extremalG0`), packaged with the bound in `turan_loosePath_five_bound_and_extremal_iff`.
- **Extremal number `ex_L(n, P_5)`**: `linearExtremalNumber_loosePath_five_le_real`, `linearExtremalNumber_loosePath_five_mul_eleven`, and `linearExtremalNumber_loosePath_five_eq_iff_real` prove `ex_L(n, P_5) ≤ (15 / 11) * n` with equality iff `11 ∣ n`.

## Module Map

- **`PaperLib/Combinatorics/Hypergraph/LinearPathTuran.lean`**: Canonical `r`-uniform loose stars `TauCeti.UniformHypergraph.looseStarUniform`, connectedness of canonical loose cycles `TauCeti.UniformHypergraph.isConnected_looseCycle`, `linearExtremalNumber` base witnesses, and `TauCeti.UniformHypergraph.LinearPathTuranConjecture`.
- **`Papers/arxiv_2601_19068.lean`**: Root umbrella module re-exporting all modules below.
- **`Papers/arxiv_2601_19068/Defs.lean`**: Incidence families `incEdgesAt` / `incEdgesSet`, Colbourn–Dinitz `4`-edge hypergraphs `graphL8`–`graphL16`, `extremalG0`, `IsExtremalCandidate`, Section 3 center/path predicates, and Section 4 edge-labeled link graphs.
- **`Papers/arxiv_2601_19068/ExtremalGraph.lean`**: Verification of linearity, connectedness, `P_5`-freeness, and `IsExtremalCandidate extremalG0`, plus the lower bound for `disjointCopies m extremalG0`.
- **`Papers/arxiv_2601_19068/ComponentReduction.lean`**: Connected-component vertex/edge sum identities, minimal counterexample and equality-component candidate extraction, and disjoint-copy isomorphism assembly.
- **`Papers/arxiv_2601_19068/CenterClassification.lean`**: Isomorphism transfer, loose star characterizations, and exact `maxDisjointCenterPairs` classification (with `C_4` and `P_3` discrepancy witnesses).
- **`Papers/arxiv_2601_19068/ConnectingPaths.lean`**: Induced/restricted center-pair bridges and connecting-path incidence bounds.
- **`Papers/arxiv_2601_19068/TwoConnected.lean`**: `2`-connectivity of extremal candidates (`twoConnected`).
- **`Papers/arxiv_2601_19068/SubgraphExtensions.lean`**: `4`-edge connected linear extensions of `P_3` and `C_3`.
- **`Papers/arxiv_2601_19068/FourEdgeAvoidance.lean`**: Avoidance of disjoint `(P_4, P_2)` and `(C_4, P_2)` (with `γ(S_4)` and `|V| ≥ 6` witnesses).
- **`Papers/arxiv_2601_19068/SmallGraphCenters.lean`**, **`InducedP3L14.lean`**, **`InducedP3L11.lean`**, **`InducedP3L12.lean`**, **`InducedP3.lean`**: Small-graph center counts and exclusion of induced `P_3` outside a `P_2` (case analyses for `L_{14}`, `L_{11}`, `L_{12}`, `L_8`, `L_{13}`).
- **`Papers/arxiv_2601_19068/StarComponents.lean`**: Incidence upper bound for disjoint connected non-star subgraphs (with `extremalG0` counterexample without connectedness), exclusion of disjoint `P_3`/`C_3` pairs, and proof that every component outside `P_2` is a loose star.
- **`Papers/arxiv_2601_19068/DisjointS3P2.lean`**, **`DisjointP2.lean`**: Exclusion of disjoint `(S_3, P_2)` and `(P_2, P_2)` in any extremal candidate, plus `disjointP2OutsideSet` and Claim 3.14 (`card_disjointP2OutsideSet_le_one`).
- **`Papers/arxiv_2601_19068/LinkDegreeBound.lean`**: Link-graph vertex degree bounds and exclusion of `(5, 5, 4)`-edges.
- **`Papers/arxiv_2601_19068/FourEdgeClassification.lean`**, **`ExtremalUniqueness.lean`**: `(11, 15)` vertex/edge determination, `8`-vertex `4`-edge link classification, and uniqueness `IsExtremalCandidate.isIso_extremalG0`.
- **`Papers/arxiv_2601_19068/MainTheorem.lean`**: Main Turán bound, disjoint-`G₀` uniqueness, `ex_L(n, P_5)` characterization, and `k = 5` Győri–Salia bound.
- **`## Formalization Notes`**: Compiling counterexamples and adjusted formulations for discrepancies in `arXiv:2601.19068v1`.
