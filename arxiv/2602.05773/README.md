# A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree Problem (`arXiv:2602.05773v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Yılmaz Arslanoğlu, *"A Structural Equivalence of
Symmetric TSP to a Constrained Group Steiner Tree Problem"* (`arXiv:2602.05773v1`).

## Source & Attribution

- **Title**: *A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree Problem*
- **Author**: Yılmaz Arslanoğlu
- **Copyright**: Copyright © 2026 Yılmaz Arslanoğlu (retained under the Creative Commons
  Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2602.05773 (formalized version: `arXiv:2602.05773v1`, submitted
  2026-02-05, revised 2026-02-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed "as-is" without representations or
  warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0
  International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2602_05773.lean` and
  `Papers/arxiv_2602_05773/*.lean`, together with this `README.md`, constitute an
  AI-generated formalization adapted from the `arXiv:2602.05773v1` preprint by translating its
  mathematical definitions, constraints, lemmas, and theorems into machine-checked Lean 4 code. No
  endorsement by or affiliation with the original author is implied.

## Mathematical Scope

All formalizable definitions, constraints, lemmas, theorems, figure anomaly benchmarks, and
discussion properties from `arXiv:2602.05773v1` are formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external
megatheorems:

1. **Simplicial Incidence Graph & Admissibility Constraints (Sections 1–2)**:
   Given a finite set $V$ of $n \ge 3$ cities and symmetric edge lengths $L_e > 0$ on
   $E = \binom{V}{2}$, the bipartite incidence graph $B = (U \cup W, A)$ has triangle nodes
   $U = \binom{V}{3}$, primal edge nodes $W = E = \binom{V}{2}$, incidence arcs $(t, e) \in A$
   for $e \subset t$, and vertex terminal groups $U(v) = \{t \in U : v \in t\}$. Edge nodes carry
   cost $c(e) = 2 L_e$ and incidence arcs carry profit $p(t, e) = L_e$. Binary selection variables
   $x_t, y_e, z_{t,e} \in \{0, 1\}$ define an active subgraph $B'$ (with canonical homomorphism into
   $B$, becoming an induced subgraph embedding under (C1)) and net weight
   $$W(B') := \sum_{(t, e) \in A} z_{t,e} L_e - \sum_{e \in W} y_e (2 L_e),$$
   subject to:
   - **(C1) Incidence linking**: $z_{t,e} \le y_e$, $z_{t,e} \le x_t$, and
     $\sum_{e \subset t} z_{t,e} = 3 x_t$.
   - **(C2) Manifold regularity**: $y_e \le \sum_{t \supset e} z_{t,e} \le 2 y_e$.
   - **(C3) Global Euler counts**: $\sum_{t \in U} x_t = n - 2$ and $\sum_{e \in W} y_e = 2n - 3$.
   - **(C4) Global connectivity**: the active subgraph $B'$ is a tree.
   - **(C5) Local connectivity**: for every city $v \in V$, the local incidence subgraph $H_v$
     induced by selected triangles and selected edges incident to $v$ has Euler characteristic
     $\chi(H_v) = |V(H_v)| - |E(H_v)| = 1$.

   Concrete finite witnesses formalize all three forbidden anomaly configurations discussed in
   Figures 2 and 3: non-manifold edges (Figure 3A, violating (C2)), bowtie singularities
   (Figure 3B, $\chi(H_v) = 2$, violating (C5)), and closed cyclic fans (Figure 2, $\chi(H_v) = 0$,
   violating (C5)).

2. **Combinatorial Boundary Identity (Section 3, Lemma 1)**:
   For any selection satisfying (C2) (and hence any admissible selection satisfying (C1)–(C5)), the
   internal edges ($\sum_{t \supset e} z_{t,e} = 2$) cancel in $W(B')$ and the boundary edges
   $\partial K = \{e \in E : \sum_{t \supset e} z_{t,e} = 1\}$ satisfy
   $$-W(B') = \sum_{e \in \partial K} L_e.$$

3. **Soundness (Section 3, Lemma 2)**:
   Any admissible selection satisfying (C1)–(C5) has $|K| = n - 2$ selected triangles,
   $|Y| = 2n - 3$ selected edges, $n - 3$ internal edges, $|\partial K| = n$ boundary edges, a
   connected tree as each local vertex-star incidence graph $H_v$, at least one selected triangle
   in every terminal group $U(v)$, and degree $2$ at every city $v \in V$ in $\partial K$. Lifting
   the selected triangles to Mathlib's canonical `AbstractSimplicialComplex V` and applying
   ear-peeling induction paired with a two-move stellar equivalence for ear gluing proves that the
   induced complex is a combinatorial $2$-ball (and combinatorial $2$-manifold) whose geometric
   realization is homeomorphic to the closed Euclidean $2$-disk, with canonical simplicial Euler
   characteristic $\chi = 1$, combinatorial $1$-sphere pseudomanifold boundary agreeing with
   $\partial K$, and combinatorial $1$-ball vertex links; and its boundary graph $\partial K$ is a
   single simple Hamiltonian cycle on $V$ (isomorphic to Mathlib's `SimpleGraph.cycleGraph |V|` and
   carrying a `SimpleGraph.Walk.IsHamiltonianCycle`).

4. **Completeness and Equivalence of Optima (Section 3, Theorem 3 & Section 4)**:
   Every Hamiltonian cycle $C = (v_1, v_2, \dots, v_n)$ on $V$ induces via the fan triangulation
   $K = \{\{v_1, v_i, v_{i+1}\} : i = 2, \dots, n - 1\}$ an admissible selection satisfying
   (C1)–(C5) with $\partial K = C$ and $W(B') = -L(C)$. Consequently, the boundary map surjects the
   set of admissible cGSTP selections onto the set of Hamiltonian cycles on $V$, and
   $$\mathrm{OPT}_{\mathrm{TSP}} = -\mathrm{OPT}_{\mathrm{cGSTP}}.$$
   Restricting the search space to a prescribed candidate triangle complex $\mathcal{T} \subseteq U$
   yields a valid upper bound $-\mathrm{OPT}_{\mathrm{cGSTP}}(\mathcal{T}) \ge
   \mathrm{OPT}_{\mathrm{TSP}}$ that is exact whenever an optimal tour admits an admissible
   triangulation contained in $\mathcal{T}$. Concrete intended-domain witnesses on `Fin 3` and
   `Fin 4` (including non-constant strictly positive edge lengths with heavy internal-edge
   cancellation and strict suboptimality separation) verify joint satisfiability of all hypotheses.

## Module Structure

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Papers/arxiv_2602_05773/Defs.lean` | Simplicial nodes $U = \binom{V}{3}$ and $W = \binom{V}{2}$, incidence graph $B$, terminal groups $U(v)$, costs/profits, binary selections $(x, y, z)$, active subgraph $B'$, local subgraphs $H_v$, constraints (C1)–(C5), `selectionOfTriangles`, primal boundary graph, Hamiltonian cycles, and tour length | Sections 1–2 |
| `Papers/arxiv_2602_05773/IncidenceGraph.lean` | Consequences of (C1)–(C2), canonical homomorphism and embedding $B' \hookrightarrow B$, active/local graph cardinalities, $\chi(H_v) = |Y_v| - |K_v|$, Lemma 1 boundary identity, Figure 2/3A/3B anomaly benchmarks with concrete witnesses, and `SimpleGraph.cycleGraph` / `Walk.IsHamiltonianCycle` bridge | Section 2, Figs. 2–3, Section 3 (Lemma 1) |
| `Papers/arxiv_2602_05773/CycleSubdivision.lean` | Single-triangle 3-cycle and ear-triangle cycle-subdivision lemmas used in ear-peeling induction | Section 3 (Lemma 2) |
| `Papers/arxiv_2602_05773/SimplicialDisk.lean` | Canonical `AbstractSimplicialComplex V` lifting, face counts, `PaperLib` Euler characteristic, combinatorial 2-pseudomanifold boundary ridge identification, two-move stellar equivalence for ear gluing (`IsCombinatorialBall · 2`), and homeomorphism to the closed Euclidean 2-disk | Section 3 (Lemma 2) |
| `Papers/arxiv_2602_05773/Soundness.lean` | Global simplex/boundary cardinalities, local incidence trees $H_v$, group terminal coverage, 2-regularity of $\partial K$, ear-peeling induction, and Lemma 2 (Soundness: combinatorial 2-ball / topological 2-disk + Hamiltonian boundary cycle) | Section 2 (C3)–(C5), Section 3 (Lemma 2) |
| `Papers/arxiv_2602_05773/Completeness.lean` | Fan triangulation $K = \{\{v_1, v_i, v_{i+1}\}\}$ of a Hamiltonian cycle, spoke/rim edge decomposition, verification of constraints (C1)–(C5), $\partial K = C$, and $W(B') = -L(C)$ | Section 3 (Theorem 3 completeness proof) |
| `Papers/arxiv_2602_05773/Equivalence.lean` | Surjection of admissible selections onto Hamiltonian cycles, Theorem 3 ($\mathrm{OPT}_{\mathrm{TSP}} = -\mathrm{OPT}_{\mathrm{cGSTP}}$), optimal solution correspondence, candidate-complex restriction bounds, and `Fin 3` / non-constant `Fin 4` witnesses | Section 3 (Theorem 3), Section 4 |
| `Papers/arxiv_2602_05773.lean` | Top-level umbrella re-exporting all modules | Full paper |
