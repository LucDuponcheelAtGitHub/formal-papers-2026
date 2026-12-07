# Formalization of *Branch-and-price strikes back for the $k$-vertex cut problem* (`arXiv:2602.04984v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, integer and linear programming formulations,
polyhedral relaxations, pricing and branching algorithms, symmetry-breaking results, valid
inequalities, primal heuristic, and complexity reductions of `arXiv:2602.04984v2` (`PREPRINT_V2.tex`),
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in compiled
`arXiv:2602.04984v2` (`PREPRINT_V2.tex`) during formalization in
Lean 4, together with explicit compiling counterexamples on finite `SimpleGraph` instances (under
the paper's standing assumptions) in `Counterexamples.lean` and sharp amended theorems proved
under standard Lean axioms.

---

### 1. Proposition 3 (`\label{prop:zigbases}`, Section 3.1, lines 1134–1199)

#### Source Statement
Proposition 3 states that the relaxed inequality formulation `(ILP_E2*)` (`\zigbases`), obtained from Theorem 1's `(ILP_E2)` (`\eqref{eq:zig-basecont}`) by
simultaneously:
1. replacing $\sum_{S \in \mathscr{S}} \lambda_S = k$ with $\sum_{S \in \mathscr{S}} \lambda_S \ge k$,
2. replacing $\sum_{S \in \mathscr{S}(v)} \lambda_S + x_v = 1$ with
   $\sum_{S \in \mathscr{S}(v)} \lambda_S + x_v \ge 1$ for all $v \in \mathcal{V}$, and
3. replacing the family $\mathscr{C}$ of all cliques with an edge-covering subfamily
   $\mathscr{C}' \subseteq \mathscr{C}$,

while keeping $\boldsymbol{x} \in \{0, 1\}^{\mathcal{V}}$ binary and
$\boldsymbol{\lambda} \in \mathbb{R}_+^{\mathscr{S}}$ continuous, is a valid exact formulation of
the $k$-VCP.

#### Discrepancy Analysis & Compiling Counterexamples
In the proof (lines 1191–1197), given an optimal solution $(\boldsymbol{x}^*, \boldsymbol{\lambda}^*)$
of `(ILP_E2*)`, the argument invokes the clique inequality on a clique containing $v$ to deduce
$\sum_{S \in \mathscr{S}(v)} \lambda^*_S \le 1$, and concludes that if
$\sum_{S \in \mathscr{S}(v)} \lambda^*_S + x^*_v > 1$ one may decrease $x^*_v$ to restore equality
without increasing objective cost. Two subtleties arise in this step (in addition to non-positive
costs, excluded by the standing $c_v \ge 0$ assumption of Section 1, line 352):

- **Fractional $\boldsymbol{\lambda}^* \in (0, 1)$ with binary $\boldsymbol{x}^* \in \{0, 1\}^{\mathcal{V}}$**:
  When $\sum_{S \in \mathscr{S}(v)} \lambda^*_S \in (0, 1)$ and $x^*_v = 1$, the sum
  $\sum_{S \in \mathscr{S}(v)} \lambda^*_S + x^*_v = 1 + \sum_{S \in \mathscr{S}(v)} \lambda^*_S > 1$,
  yet $x^*_v$ is constrained to $\{0, 1\}$ and cannot be decreased to $0$ without violating
  $\sum_{S \in \mathscr{S}(v)} \lambda_S + x_v \ge 1$. Consequently, fractional singleton weights
  on odd cycles can contribute to $\sum_{S \in \mathscr{S}} \lambda_S \ge k$ even on vertices
  deleted by $x^*_v = 1$:
  - `zigStarCe_counterexample` (`Counterexamples.lean`): on a connected 15-vertex graph
    `zigStarCeGraph` with strictly positive costs $c > 0$ (`1` on `0..11`, `100` on `12..14`),
    $k = 6$, and $\mathscr{C}' = \mathscr{C}$ (`allCliques`), the $6$-VCP is feasible and every
    $6$-vertex cut has cost at least `100`, whereas `IsZigBaseStarSol` admits a feasible pair
    `(zigStarCeX, zigStarCeLam)` (assigning $\lambda_{\{i\}} = 1/2$ on two $5$-cycles with
    $x_i = 1$) of objective `12 < 100` whose binary vector `zigStarCeX` is not a $6$-vertex cut.
  - `c5DisjointUnion_infeasible_yet_zigBaseStar_feasible` (`Counterexamples.lean`): on $C_5 \sqcup C_5$
    (`Fin 10`) with unit costs $c \equiv 1$, $k = 5$, and $\mathscr{C}' = \mathscr{C}$, no
    $5$-vertex cut exists ($\alpha(C_5 \sqcup C_5) = 4 < 5$), yet `IsZigBaseStarSol` is feasible
    at $\boldsymbol{x} \equiv 1$ and singleton weights $\lambda_{\{v\}} = 1/2$.
- **Isolated vertices under edge-only clique covers**:
  An edge-covering clique family $\mathscr{C}'$ (defined in Section 1.1.2, lines 569–574, as
  covering every edge of $\mathcal{G}$) need not contain any clique covering an isolated vertex
  $v$, leaving $\sum_{S \in \mathscr{S}(v)} \lambda_S$ unbounded above:
  - `p3PlusK1_counterexample` (`Counterexamples.lean`): on $P_3 \sqcup K_1$ (`Fin 4`) with unit
    costs $c \equiv 1$, $k = 3$, and edge-covering cliques $\mathscr{C}' = \{\{0,1\}, \{1,2\}\}$,
    the optimal $3$-vertex cut is $\{1\}$ of cost `1`, whereas `IsZigBaseStarSol` admits
    $\boldsymbol{x} \equiv 0$, $\lambda_{\{0,1,2\}} = 1$, $\lambda_{\{3\}} = 2$ of cost `0 < 1`.

#### Adjusted formulations (`MasterProblem.lean`)
Both natural interpretations of `(ILP_E2*)` are formalized and proved exact:
1. **Continuous $\boldsymbol{\lambda} \ge 0$ with vertex equalities** (`IsZigBaseStarEqVertexSol`,
   `zigBaseStarEqVertex_iff_isKVertexCut`, `zigBaseStarEqVertex_equiv_kVCP`): keeping
   $\sum_{S \in \mathscr{S}(v)} \lambda_S + x_v = 1$ while relaxing $\sum_{S \in \mathscr{S}} \lambda_S \ge k$
   and $\mathscr{C}$ to any edge-covering clique family $\mathscr{C}'$ is exact for arbitrary real
   costs $c : V \to \mathbb{R}$ and $k \ge 1$.
2. **All-inequality formulation with binary $\boldsymbol{\lambda} \in \{0, 1\}^{\mathscr{S}}$ and
   vertex-and-edge-covering cliques** (`IsZigBaseStarBinarySol`, `zigBaseStarBinary_equiv_kVCP`,
   `zigBaseStarBinary_opt_exists_of_nonneg`): keeping all inequalities in `\zigbases` with binary
   $\boldsymbol{\lambda}$ and vertex-and-edge-covering $\mathscr{C}'$ (`IsVertexAndEdgeCoveringCliques`)
   is exact for $c > 0$ and admits an optimal cut-inducing solution whenever $c \ge 0$ and $k$-VCP
   is feasible.

---

### 2. Proposition 5 (`\label{prop:symmetries}`, Section 3.2, lines 1656–1661 & Appendix A, lines 3200–3237)

#### Source Statement
Proposition 5 states that if $\gamma$ is a graph automorphism preserving vertex costs
($c_{\gamma(v)} = c_v$), then for every feasible solution $(\boldsymbol{x}, \boldsymbol{\lambda})$
of `(ILP_E2*)` defined on an edge-covering clique family $\mathscr{C}'$, the permuted pair
$(\gamma(\boldsymbol{x}), \gamma(\boldsymbol{\lambda}))$ (with $\gamma(\boldsymbol{x})_v = x_{\gamma^{-1}(v)}$
and $\gamma(\boldsymbol{\lambda})_S = \lambda_{\gamma^{-1}(S)}$) is again a feasible solution of
`(ILP_E2*)` with the same objective value.

#### Discrepancy Analysis & Compiling Counterexamples
In the Appendix A proof (lines 3229–3235), verifying the clique-partitioning constraint
$\sum_{S \in \mathscr{S}(C)} \gamma(\boldsymbol{\lambda})_S = \sum_{S \in \mathscr{S}(\gamma^{-1}(C))} \lambda_S \le 1$
for $C \in \mathscr{C}'$ implicitly assumes $\gamma^{-1}(C) \in \mathscr{C}'$. When $\mathscr{C}'$
is a proper edge-covering subfamily (such as one produced by the greedy heuristic of Section 3.1.1)
that is not closed under $\gamma$, $\gamma^{-1}(C)$ need not belong to $\mathscr{C}'$:
- `k222_symmetry_counterexample` (`Counterexamples.lean`): on the connected complete tripartite
  graph $K_{2,2,2}$ (`Fin 6`) with unit costs $c \equiv 1$, $k = 2$, cost-preserving automorphism
  $\gamma = (0\,1)(2\,3)$, and vertex-and-edge-covering clique family $\mathscr{C}'$ consisting of
  $\{0, 2, 4\}$ together with all 12 edge pairs, $(\boldsymbol{1}, \boldsymbol{\lambda})$ with
  $\lambda_{\{1\}} = \lambda_{\{3\}} = \lambda_{\{4\}} = \lambda_{\{5\}} = 1/2$ satisfies
  `IsZigBaseStarSol`, whereas $(\gamma(\boldsymbol{1}), \gamma(\boldsymbol{\lambda}))$ assigns
  total weight $3/2 > 1$ to the clique $\{0, 2, 4\} \in \mathscr{C}'$.
- `threeK1_binary_symmetry_ce` (`Counterexamples.lean`): on $\overline{K_3}$ (`Fin 3`) with unit
  costs $c \equiv 1$, $k = 2$, $\mathscr{C}' = \{\{0\}\}$, and $\gamma = (0\,1)$, a binary pair
  satisfying both `IsZigBaseStarBinarySol` and `IsZigBaseStarSol` maps under $\gamma$ to an
  infeasible pair violating the clique constraint at $\{0\}$.

#### Adjusted formulations (`SymmetryBreaking.lean`)
1. **$\gamma$-invariant clique families** (`zigBaseStar_perm_invariant_of_cliqueInv`, specialized
   to `allCliques G` via `allCliques_perm_invariant`): when $\mathscr{C}'$ is closed under $\gamma$,
   $(\gamma(\boldsymbol{x}), \gamma(\boldsymbol{\lambda}))$ preserves objective and full feasibility
   across `IsZigBaseStarSol`, `IsZigBaseStarEqVertexSol`, `IsZigBaseStarBinarySol`,
   `IsZigBaseContSol`, and `IsZigBaseSol`.
2. **Unconditional projected $\boldsymbol{x}$-invariance** (`zigBaseStar_x_perm_invariant`): for
   *any* edge-covering clique family $\mathscr{C}'$ (without assuming $\gamma$-invariance), every
   cost automorphism $\gamma$ preserves $k$-vertex cuts, cut costs, and projected $\boldsymbol{x}$-feasibility
   of `IsZigBaseStarEqVertexSol` (re-choosing a valid cluster witness $\boldsymbol{\lambda}'$).
   Because the lexicographic symmetry-breaking inequalities of Section 3.2 constrain only
   $\boldsymbol{x}$, both global lexicographic symmetry breaking
   (`exists_opt_zigBaseStarEqVertex_lexGeq`) and dynamic partial lexicographic symmetry breaking
   along a branch-and-bound tree (`exists_branchTree_leaf_partialLexGeq`) hold unconditionally for
   arbitrary edge-covering $\mathscr{C}'$.

---

### 3. Connectivity Cut (`\eqref{eq:connectivity_cut}`, Section 3.3, lines 1690–1698)

#### Source Statement
Section 3.3 defines $\Xi(\mathcal{G}, \boldsymbol{c})$ as the minimum weight of a vertex subset
disconnecting at least one connected component of $\mathcal{G}$, and states that
$\sum_{v \in \mathcal{V}} c_v x_v \ge \Xi(\mathcal{G}, \boldsymbol{c})$ is a valid inequality for
`(ILP_E2*)` because any feasible solution must disconnect at least one connected component of
$\mathcal{G}$.

#### Discrepancy Analysis & Compiling Counterexamples
1. **Graphs initially having at least $k$ connected components ($c(\mathcal{G}) \ge k$)**:
   If $\mathcal{G}$ already has $c(\mathcal{G}) \ge k$ connected components (resolved in the
   computational implementation by preprocessing, Appendix E, line 3348), $\mathcal{V}_0 = \emptyset$
   ($\boldsymbol{x} = \boldsymbol{0}$) is an optimal $k$-vertex cut of cost $0$ that disconnects no
   component of $\mathcal{G}$, while $\Xi(\mathcal{G}, \boldsymbol{c}) > 0$ whenever some component
   is not a clique and $c > 0$:
   - `c4DisjointUnion_connectivity_cut_ce` (`Counterexamples.lean`): on $C_4 \sqcup C_4$ (`Fin 8`)
     with $k = 2$ and unit costs $c \equiv 1$, $\emptyset$ is an optimal $2$-vertex cut (and
     $\boldsymbol{x} = \boldsymbol{0}$ is optimal for `IsZigBaseStarEqVertexSol`) of cost $0$,
     whereas every component-disconnecting set has cardinality at least $2$ and
     $\Xi(C_4 \sqcup C_4, \boldsymbol{1}) = 2 > 0$.
2. **Un-repaired `(ILP_E2*)` even when $c(\mathcal{G}) < k$**:
   - `c4PlusK1_connectivity_cut_ce` (`Counterexamples.lean`): on $C_4 \sqcup K_1$ (`Fin 5`) with
     $k = 3$, unit costs $c \equiv 1$, and edge-covering cliques of $C_4$, we have
     $c(\mathcal{G}) = 2 < 3 = k$ and $\Xi = 2$, yet `IsZigBaseStarSol` admits $\boldsymbol{x} = \boldsymbol{0}$
     of cost $0 < 2$ due to the isolated vertex discrepancy of Proposition 3.

#### Adjusted formulations (`ConnectivityHeuristic.lean`)
Under $c(\mathcal{G}) < k$ (`remainingComponents G ∅ < k`) and $c \ge 0$, every $k$-vertex cut is
component-disconnecting and satisfies $\Xi(\mathcal{G}, \boldsymbol{c}) \le \mathrm{cutCost}(\boldsymbol{c}, \mathcal{V}_0)$
(`connectivity_cut_valid_of_lt`), yielding valid inequalities
$\Xi(\mathcal{G}, \boldsymbol{c}) \le \sum_{v \in \mathcal{V}} c_v x_v$ for both repaired extended
formulations (`zigBaseStarEqVertex_connectivity_cut` and `zigBaseStarBinary_connectivity_cut`).

## Source & Attribution

- **Title**: *Branch-and-price strikes back for the $k$-vertex cut problem*
- **Author(s)**: Fabio Ciccarelli, Fabio Furini, Christopher Hojny, Marco Lübbecke
- **Copyright**: Copyright © 2026 Fabio Ciccarelli, Fabio Furini, Christopher Hojny, Marco Lübbecke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04984 (`arXiv:2602.04984v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2602.04984v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical upstream representations**: Graphs, cliques, independent sets, connected components, and automorphisms use `Mathlib.Combinatorics.SimpleGraph`; graphic matroids, base polytopes, LP strong duality, total unimodularity of difference-box polyhedra, and polynomial-time Karp reductions from 3-SAT use `PaperLib`; capacitated network flows and vertex-capacitated separators use `TauCeti.Combinatorics.Network`.
- **Empirical sections**: All mathematical results in Sections 1–3 and Appendices A–D (including Figures 1 and 2) are formalized. Sections 4–5 and Appendices E–F report computational experiments, solver implementation settings, instance tables, and empirical survival plots without mathematical theorem statements. For Figure 1 and Appendix B, `karateGraph` formalizes the exact 34-vertex, 76-edge network drawn in `FIGURES/karatek{3,5,10}.tex`.
- **Statement discrepancies**: Three statement discrepancies identified during formalization (Proposition 3 on the simultaneous inequality/continuous relaxation `\zigbases`, Proposition 5 on automorphism invariance when the edge-covering clique family is not automorphism-invariant, and the connectivity cut when the input graph already has at least $k$ connected components) are documented with finite-graph counterexamples and sharp amended formulations in `## Formalization Notes`.

## Module Map

All leaf modules are re-exported by `Papers/arxiv_2602_04984.lean`:

| Module | Source Sections & Labels (`arXiv:2602.04984v2`) | Main Formalized Content |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1, Sec. 1.1.2, Lemma 3 (`lem:stableset`) | Subset families (`nonemptySubsets`, `intersectingSubsets`, `vertexSubsets`, `edgeSubsets`, `edgeSupersetSubsets`), clique covers (`allCliques`, `IsEdgeCoveringCliques`, `IsVertexAndEdgeCoveringCliques`), `IsKVertexCut`, `IsOptKVertexCut`, disconnected cluster characterization `isKVertexCut_iff_exists_clusterFamily`, and stability-number equivalence `exists_isKVertexCut_iff_exists_isNIndepSet`. |
| `Formulations.lean` | Sec. 1.1.1 (`VKSP_CF_*`), Sec. 1.1.2 (`eq:oldbp`) | Compact ILP formulation (`IsCompactSol`, `compactSol_equiv_kVCP`) and extended cluster ILP formulation (`IsExtendedE1Sol`, `extendedE1_equiv_kVCP`). |
| `NaturalFormulation.lean` | Sec. 1.1.3 (`BILEVEL`), Sec. 2 (`eq:zig-base`, `eq:zig-basecont`), Sec. 3.1 (`eq:zig-bases`) | Spanning-forest degree ILP (`spanningForests`, `forestDeg`, `IsNaturalSol`, `naturalSol_equiv_kVCP`) and unified extended models (`IsZigBaseSol`, `IsZigBaseContSol`, `IsZigBaseStarSol`, `zigBase_binary_equiv_kVCP`). |
| `ForestPolytope.lean` | Sec. 2.1.1 (`eq:bilevel`), Lemma 1 (`lem:treeLP`), Appendix A | Graphic-matroid forest rank `phi`, bilevel formulation (`IsBilevelFeasible`, `bilevel_equiv_kVCP`), and spanning-forest LP (`IsTreeLPFeasible`, `lem_treeLP`). |
| `ForestDualLP.lean` | Sec. 2.1.1 (`eq:dualLP`) | Dual spanning-forest LP (`IsDualLPFeasible`, `dualLPObj`), weak duality `treeLP_weak_duality`, binary attainment `dualLP_sInf_eq_phi`, and LP strong duality `dualLP_sInf_eq_treeLP_sSup_of_le_one`. |
| `ExtendedFormulation.lean` | Sec. 2.1.1–2.1.3 (`eq:singlelevelNonlin`, `eq:singlelevel`), Theorem 1 (`thm:zig-basecont`), Theorem 2 (`thm:propertiesSolEF`), Corollary 1 (`cor:strengtheningZIG`), Appendix A | Single-level nonlinear and linearized reformulations, binary component-indicator optimality `thm_propertiesSolEF`, constraint strengthening `cor_strengtheningZIG_feasible` / `strengtheningZIG_equiv`, constraint redundancy, and continuous-cluster exactness `zigBaseCont_equiv_kVCP`. |
| `LPRelaxations.lean` | Sec. 2.2 (`sec:strength`), Lemma 2 (`lem:auxstrength`), Propositions 1–2, Theorem 3 (`thm:strength`) | LP relaxations (`lpValNat`, `lpValE1Min`, `lpValE2`), forest-edge bound `lem_auxstrength`, relaxation dominance `lpValNat_le_lpValE2` and `lpValE1Min_le_lpValE2`, all-clique equality `lpValE1Min_allCliques_eq_lpValE2`, and `thm_strength`. |
| `MasterProblem.lean` | Sec. 3.1 (`prop:zigbases`), Sec. 3.1.1 (`sec:initRMP`), Proposition 4 | Amended inequality models (`zigBaseStarEqVertex_equiv_kVCP`, `zigBaseStarBinary_equiv_kVCP`, `zigBaseStarBinary_opt_exists_of_nonneg`), initial RMP feasibility `initRMP_feasible_of_feasible`, automatic upper bound `rmp_opt_x_le_one`, and greedy maximal clique cover `greedyCliqueCover_spec`. |
| `PricingPolyhedron.lean` | Sec. 3.1.2 (`eq:pricing`, `PP_ILP`) | Pricing objective `pricingObj`, pricing ILP equivalence `ppILP_equiv_pricing`, total unimodularity `isTotallyUnimodular_ppConstraintMatrix`, and integral extreme-point attainment on `ppRelaxedPolyhedron` and `ppFixedPolyhedron` (`pricing_equiv_max_ppFixedPolyhedron`). |
| `PricingNetwork.lean` | Sec. 3.1.2, Figure 2 (`fig:pricingNetwork`), Sec. 3.1.3 (`sec:branchRMP`) | RMP weak duality, Barahona–Jensen auxiliary network `PricingNode` / `PricingArrow`, max-flow/min-cut pricing `pricingNetwork_maxFlow_minCut`, two-stage pricing `stage2_pricing_thm` & `exists_violated_pricing_iff_twoStage`, Figure 2 verification (`fig2_stage1_minCut`, `fig2_stage2_minCut`), and branching network pricing (`branchPricing_minCut_equiv`, `stage2_branchPricing_thm`). |
| `SymmetryBreaking.lean` | Sec. 3.2 (`sec:symmetry`), Proposition 5 (`prop:symmetries`), Appendix A | Cost-preserving automorphisms (`IsCostAutomorphism`), clique-invariant full symmetry `zigBaseStar_perm_invariant_of_cliqueInv`, unconditional projected symmetry `zigBaseStar_x_perm_invariant`, global lexicographic symmetry breaking `exists_opt_zigBaseStarEqVertex_lexGeq`, and dynamic partial lexicographic symmetry breaking `exists_branchTree_leaf_partialLexGeq`. |
| `ConnectivityHeuristic.lean` | Sec. 3.3 (`eq:connectivity_cut`), Appendix C, Algorithm 1 (`alg:heur`) | Minimum component-disconnecting weight `xi`, vertex-capacitated max-flow characterization `vertexSepWeight_eq_maxFlow` and `xi_eq_min_vertexSep`, connectivity cut validity `connectivity_cut_valid_of_lt`, and Iterative Disconnection Heuristic (`idh`, `idh_sound`, `idh_none_spec`). |
| `CliqueSeparation.lean` | Appendix D (`sec:sep`), Proposition 6 (`prop:sep-np-hard`), `(SEP)` (`eq:separation_ilp`) | Karp reductions from 3-SAT to Maximum Clique (`cliqueLanguage_isNPHard`) and Clique-Partitioning Separation (`cliqueSepLanguage_isNPHard`), Separation ILP equivalence `sepILP_equiv_violated_clique`, and continuous-$\gamma$ rounding `sepRelaxed_equiv_sepILP`. |
| `KarateClub.lean` | Sec. 1, Figure 1 (`fig:karate_example`), Appendix B (`sec:karate`) | Bitmask graph and component-counting helpers (`maskGraph`, `compRootsList`) and exact unit-cost optimal $k$-vertex cuts on the 34-vertex Zachary's karate club network for $k \in \{3, 5, 10\}$ (`karateGraph_opt_cut_k3`, `karateGraph_opt_cut_k5`, `karateGraph_opt_cut_k10`). |
| `Counterexamples.lean` | Sec. 3.1 (`prop:zigbases`), Sec. 3.2 (`prop:symmetries`), Sec. 3.3 (`eq:connectivity_cut`) | Finite-graph counterexamples accompanying `## Formalization Notes` (`zigStarCe_counterexample`, `c5DisjointUnion_infeasible_yet_zigBaseStar_feasible`, `p3PlusK1_counterexample`, `k222_symmetry_counterexample`, `threeK1_binary_symmetry_ce`, `c4DisjointUnion_connectivity_cut_ce`, `c4PlusK1_connectivity_cut_ce`). |
