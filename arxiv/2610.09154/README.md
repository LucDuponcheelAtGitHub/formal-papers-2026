# Double-Partition Coloring Problem (`arXiv:2610.09154v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, reductions, preprocessing rules, greedy
heuristics, integer and linear programming formulations, pricing NP-completeness, branching scheme,
and extended-formulation equivalences of Mauro Lucci, Graciela Nasini, Paola Tolomei, and Luis
Miguel Torres, *"Double-Partition Coloring problem: a unified approach for conflict-free coloring
of hypergraphs and other coloring problems in graphs"* (`arXiv:2610.09154v1`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing the compiled
LaTeX source `main.tex` of Mauro Lucci, Graciela Nasini, Paola
Tolomei, and Luis Miguel Torres, *"Double-Partition Coloring problem: a unified approach for
conflict-free coloring of hypergraphs and other coloring problems in graphs"* (`arXiv:2610.09154v1`),
together with their sharp amended statements and self-contained Lean 4 counterexamples under
standard Lean axioms.

---

### 1. Forward Color-Count Bound in Proposition 3.2 (`main.tex` lines 558–572)

- **Compiled source statement (`arXiv:2610.09154v1`, `main.tex`, Proposition 3.2, lines 558–562)**:
  > *"Each conflict-free coloring of $\mathcal{H}$ induces a double-partition coloring of
  > $(G(\mathcal{H}), \mathcal{P}, \mathcal{Q})$ with the same number of colors, and conversely.
  > Therefore, $\chi_{CF}(\mathcal{H}) = \chi_{DP}(G(\mathcal{H}), \mathcal{P}, \mathcal{Q})$."*

- **Mathematical note**:
  In the proof's forward construction (`main.tex` lines 567–572), given a partial conflict-free
  coloring $c : \mathcal{V}' \to C$ of $\mathcal{H} = (\mathcal{V}, \mathcal{E})$, one chooses a
  uniquely colored witness $v_E \in E$ for each $E \in \mathcal{E}$ and defines
  $\tilde{c}(E, v_E) = c(v_E)$ on $V' = \{(E, v_E) : E \in \mathcal{E}\}$. As noted in the proof
  itself on line 572 (*"Clearly, $\tilde{c}$ uses no more colors than $c$"*), a non-minimal
  conflict-free coloring $c$ may assign additional colors to vertices in $\mathcal{V}'$ that are not
  selected as $v_E$ for any hyperedge $E \in \mathcal{E}$. In particular, if $c$ uses strictly more
  than $|\mathcal{E}| = |\mathcal{P}|$ colors, no double-partition coloring of
  $(G(\mathcal{H}), \mathcal{P}, \mathcal{Q})$ can match the color count of $c$, because constraint
  `(C1)` colors exactly $|\mathcal{P}|$ flags in total. The converse direction preserves the number
  of colors with equality (`main.tex` line 589), so the chromatic identity
  $\chi_{CF}(\mathcal{H}) = \chi_{DP}(G(\mathcal{H}), \mathcal{P}, \mathcal{Q})$ holds
  unconditionally, and equality of color counts in the forward direction holds whenever $c$ is
  optimal.

- **Lean 4 counterexample (`Papers/arxiv_2610_09154/ConflictFree.lean`)**:
  On the finite edge-covering $2$-uniform hypergraph
  `Papers.arxiv_2610_09154.cfcpColorCountCounterexample` on `Fin 4` with nonempty hyperedges
  $\mathcal{E} = \{\{0, 1\}, \{2, 3\}\}$ (`hasNonemptyEdges_cfcpColorCountCounterexample`,
  `isEdgeCovering_cfcpColorCountCounterexample`, `finite_vertexSet_cfcpColorCountCounterexample`),
  the partial conflict-free coloring
  `cfcpRedundantThreeColoring = ![some 0, some 1, some 2, none]` satisfies
  `isPartialCFColoring_cfcpRedundantThreeColoring` and uses $3$ colors
  (`ncard_partialUsedColors_cfcpRedundantThreeColoring`), whereas every double-partition coloring of
  its conflict graph uses at most $2$ colors (`ncard_usedColors_le_two_of_cfcpColorCountCounterexample`,
  `ncard_usedColors_ne_three_of_cfcpColorCountCounterexample`).

- **Sharp formalized statements (`Papers/arxiv_2610_09154/ConflictFree.lean`)**:
  - Forward inequality: `isDoublePartitionColoring_cfToDPCPColoring`,
    `usedColors_cfToDPCPColoring_subset`, `ncard_usedColors_cfToDPCPColoring_le`.
  - Optimal forward equality: `ncard_usedColors_cfToDPCPColoring_eq_of_optimal`.
  - Converse equality: `isPartialCFColoring_dpcpToCFColoring`,
    `partialUsedColors_dpcpToCFColoring`, `usedColors_dpcpToCFColoring`.
  - Chromatic identity: `isPartialCFColorable_iff_isDoublePartitionColorable`,
    `cfChromaticNumber_eq_doublePartitionChromaticNumber`.

---

### 2. Normal-Form Observation After Lemma 4.1 (`main.tex` line 689)

- **Compiled source observation (`arXiv:2610.09154v1`, `main.tex`, Section 4, line 689)**:
  > *"Observe that, by iteratively applying this last result, we arrive at either an infeasible
  > instance or an instance where, for every vertex $v$ such that $|P_{i(v)}| = 1$, $Q_{j(v)}$ is a
  > stable set."*

- **Mathematical note**:
  For a singleton part $P = \{u\} \in \mathcal{P}$ and another vertex
  $v \in Q_{j(u)} \setminus \{u\}$, the three cases of Lemma 4.1 (`main.tex` lines 654–673) apply
  when $v \in N(u)$ (with $|P_{i(v)}| = 1$ or $|P_{i(v)}| \ge 2$) or when $v \notin N(u)$ and
  $|P_{i(v)}| = 1$. They do not eliminate edges between two distinct non-neighbors
  $w_1, w_2 \in Q_{j(u)} \setminus \{u\}$ of $u$ whose $\mathcal{P}$-parts both have cardinality at
  least $2$. Consequently, an irreducible feasible instance satisfies
  $N(u) \cap Q_{j(u)} = \emptyset$ and contains no other $\mathcal{P}$-singleton in $Q_{j(u)}$,
  while $Q_{j(u)}$ itself may still contain edges among non-singleton vertices in
  $Q_{j(u)} \setminus \{u\}$.

- **Lean 4 counterexample (`Papers/arxiv_2610_09154/Preprocessing.lean`)**:
  On `Fin 5` (`n = |\mathcal{P}| = 3 \ge 2`, `m = |\mathcal{Q}| = 3 \ge 2`), let
  `singletonCounterexampleP = {{0}, {1, 2}, {3, 4}}` (`isPartition_singletonCounterexampleP`),
  `singletonCounterexampleQ = {{0, 1, 3}, {2}, {4}}` (`isPartition_singletonCounterexampleQ`), and
  `singletonCounterexampleGraph` have edges `{1, 2}`, `{3, 4}`, and `{1, 3}`. Every part of
  $\mathcal{P}$ induces a clique (`isClique_singletonCounterexampleP`), the instance is feasible via
  the independent representative set `{0, 2, 4}` (`isDPCPFeasible_singletonCounterexample`), and
  none of the three cases of Lemma 4.1 applies (`singletonCounterexample_irreducible`), yet
  $Q_{j(0)} = \{0, 1, 3\}$ is not a stable set because vertices `1` and `3` are adjacent
  (`not_isIndepSet_partOf_zero_singletonCounterexample`).

- **Sharp formalized statement (`Papers/arxiv_2610_09154/Preprocessing.lean`)**:
  `neighborSet_inter_partOf_eq_empty_and_notMem_of_irreducible` proves that in any feasible instance
  to which neither reduction of Lemma 4.1 applies, every singleton `{u} ∈ P` has no neighbors in
  `partOf hQ u` (`G.neighborSet u ∩ partOf hQ u = ∅`) and `partOf hQ u \ {u}` contains no other
  singleton part of `P`.

## Source & Attribution

- **Title**: *Double-Partition Coloring problem: a unified approach for conflict-free coloring of hypergraphs and other coloring problems in graphs*
- **Author(s)**: Mauro Lucci, Graciela Nasini, Paola Tolomei, Luis Miguel Torres
- **Copyright**: Copyright © 2026 Mauro Lucci, Graciela Nasini, Paola Tolomei, Luis Miguel Torres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.09154 (`arXiv:2610.09154v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, remark, lemma, proposition, example, algorithm invariant, integer
and linear programming equivalence, complexity reduction, and appendix result in
`main.tex` (`arXiv:2610.09154v1`, Sections 1–6 and Appendix A) is
proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no additional axioms or unproved hypotheses. All paper-specific declarations reside inside
`namespace Papers.arxiv_2610_09154` and are exported by `Papers/arxiv_2610_09154.lean`.

Sections 7 and 8 of the preprint (`Experimental setup and Branch-and-Price configuration` and
`Computational evaluation of DPCP solvers`) report empirical C++ and Gurobi v12.0.3 runtime and
optimality-gap benchmarks on Erdős–Rényi, random disk-arrangement, and DIMACS datasets, and contain
no mathematical theorems or propositions.

## Reusable Upstream Modules

Two general, paper-independent foundations were added to `PaperLib/` under standard Lean axioms:

- `PaperLib/Combinatorics/Hypergraph/ConflictFreeColoring.lean`: Partial and total conflict-free
  hypergraph colorings, conflict-free chromatic numbers $\chi_{CF}(\mathcal{H})$ and
  $\chi_{CF}^T(\mathcal{H})$, the universal bounds
  $\chi_{CF}(\mathcal{H}) \le \chi_{CF}^T(\mathcal{H}) \le \chi_{CF}(\mathcal{H}) + 1$, the exact
  identity $\chi_{CF}^T(G) = \chi(G)$ on $2$-uniform edge hypergraphs of simple graphs, open and
  closed neighborhood hypergraphs, and Smorodinsky's three-antenna hypergraph.
- `PaperLib/Computability/Complexity/WeightedIndependentSet.lean`: Maximum independent-set
  weight on `SimpleGraph V`, canonical binary-encoded `Computability.WeightedIndependentSetInstance`
  and `Computability.weightedIndependentSetLanguage`, `InNP` verification, polynomial-time many-one
  reduction from `Computability.independentSetLanguage` and `Computability.threeSATLanguage`, and
  `Computability.IsNPComplete`.

## Paper Module Map (`Papers/arxiv_2610_09154/`)

| Module | Contents (`arXiv:2610.09154v1`) |
|:--- |:--- |
| `Defs.lean` | Partition lookup (`partOf`, `singletonPartition`, `restrictPartition`), partial proper colorings, `IsDoublePartitionColoring`, `doublePartitionChromaticNumber`, `IsDPCPFeasible`, VCP and PCP specializations, and intra-part adjacency invariance (`cliquifyParts`, `stabilizeParts`, Remark 3.1). |
| `RepresentativeSet.lean` | Single-part boundary cases `P = {V}` and `Q = {V}` (Remark 4.1), smallest infeasible `K₂` instance, sets of representatives and feasible sets of representatives (Remark 4.2), contracted quotient graph `G[W]/Q` chromatic formula (Proposition 4.1), and auxiliary graph $\tilde{G}$ stability-number criterion (Proposition 4.2). |
| `Reductions.lean` | List Coloring Problem (`IsListColoring`, `lcpChromaticNumber`), VCP specialization, and bidirectional color-count-preserving reduction from LCP to DPCP (Proposition 3.1). |
| `ConflictFree.lean` | Hypergraph incidence conflict graph `G(H)` and flag partitions (Definition 3.1), CFCP-to-DPCP reduction and chromatic equality $\chi_{CF}(\mathcal{H}) = \chi_{DP}(G(\mathcal{H}), \mathcal{P}, \mathcal{Q})$ (Proposition 3.2), four-vertex forward color-count counterexample, and three-antenna hypergraph specialization (Figure 1). |
| `Components.lean` | Connected-component restriction lower bound, six-vertex disconnected non-decomposability example (Example 4.1, Figure 4), connected-component decomposition formula when each `q ∈ Q` lies in one component (Lemma 4.2), and isolated-vertex removal (Lemma 4.3). |
| `Preprocessing.lean` | Singleton-part infeasibility, vertex-deletion, and non-adjacent singleton contraction rules (Lemma 4.1), irreducible normal-form characterization, five-vertex counterexample to the post-lemma stability remark, and seven-vertex feasibility example (Figure 5). |
| `Heuristics.lean` | Constructive two-step greedy vertex-selection heuristic (Algorithm 1), soundness, universal success when all `q ∈ Q` are independent sets and on VCP, PCP, and CFCP instances (Remark 5.1), `Deg`/`QDeg`/`SQDeg` selection criteria, LCP failure witness, and one-step conflict-removal invariants. |
| `Pricing.lean` | Master-column active-part equivalence, reduced cost $\bar{c}_S$, algebraic WSSP-to-pricing reduction, binary pricing ILP `DPCP-PRI` (Section 6) and clique-cover characterization, and fixed-weight WSSP bounds $w_{\mathcal{P}\mathcal{Q}}(S) \le w(S) \le w_{\mathcal{P}}(S)$ with column-generation stopping criterion. |
| `PricingComplexity.lean` | Binary-encoded `DPCPPricingInstance` and `dpcpPricingLanguage`, bridge to `reducedCost` and `HasImprovingColumn`, polynomial-time certificate verification (`InNP`), polynomial-time reduction from Weighted Independent Set, and `IsNPComplete` (Proposition 6.1). |
| `SetCovering.lean` | Set-covering ILP `DPCP-SCF` and singleton-reduced `(3b')` equivalence with $\chi_{DP}(G, \mathcal{P}, \mathcal{Q})$, LP relaxation `LR` trimming bound $\le \min(n, m)$, Big-$M$ auxiliary LP `LR^M_ext` (Remark 6.1), threshold $M_0$, Phase-I LP `LR_ext`, and Appendix A equivalences with `ILP^E` for PCP and `WLCP-SC` for LCP (Proposition A.1). |
| `Branching.lean` | Leaf VCP transformation when $|P| = 1$ for all $P \in \mathcal{P}$, fractional branching selection quantities, colored and uncolored child subinstances `(G¹, P¹, Q¹)` and `(G², P², Q²)`, exact chromatic minimum, finite termination, child feasibility on PCP and CFCP instances, and the `P₃` infeasible-child example (Example 6.1). |
