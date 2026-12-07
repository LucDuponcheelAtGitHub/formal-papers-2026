# Formalization of *Quasi-kernels in Hereditary Classes and Applications to Break Digraphs* (`arXiv:2606.16571`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Paper**: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, and Zongqun Xu,
*"Quasi-kernels in Hereditary Classes and Applications to Break Digraphs"*, `arXiv:2606.16571v2`
(`main-3.tex`).

All proved lemmas, propositions, theorems, and corollaries in Sections 1–6 hold mathematically as
stated (in Section 5, Theorem 5.3 even holds without the stated source-freeness hypothesis). Two
statement discrepancies appear in open conjectures stated in Section 1 and Section 7 regarding the
source-freeness condition under the paper's outgoing reachability convention.

---

### 1. Conjecture 1.1 (`main-3.tex`, lines 69–71): `sink-free` vs. `source-free` under outgoing reachability

- **Source location**: `arXiv:2606.16571v2`, `main-3.tex`, Section 1, Conjecture 1.1
  (lines 69–71), alongside the definition of quasi-kernel in Section 1
  (lines 59–61) and Section 2 (lines 183–185).
- **Note**: Lines 59–61 and 183–185 define a quasi-kernel $Q \subseteq V(D)$ using
  *outgoing* reachability from $Q$ (*"every vertex of $D$ is reachable from some vertex of $Q$ by a
  directed path of length at most $2$"*). Under this convention, every source of $D$ (in-degree
  $0$) must belong to every quasi-kernel, whereas sinks need not belong to $Q$. Conjecture 1.1
  writes *"If $D$ is a sink-free digraph, then $D$ has a quasi-kernel $Q$ with
  $|Q| \le \frac{1}{2}|V(D)|$"*, carrying over the `sink-free` hypothesis from Erdős and Székely's
  dual incoming-reachability convention rather than translating it to `source-free` (as the paper
  itself uses in Theorem 1.2, Corollary 1.3, Theorem 4.1, Corollary 4.2, and Theorem 5.2).
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2606_16571.sinkFreeOutCounterexampleFinSeven` and
  `Papers.arxiv_2606_16571.not_outgoing_smallQuasiKernel_of_isSinkFree`
  (`Papers/arxiv_2606_16571/Preliminaries.lean`). On `Fin 7`, the oriented, finite, loopless,
  weakly connected digraph with arcs $0, 1, 2, 3 \to 4$ and directed $3$-cycle
  $4 \to 5 \to 6 \to 4$ is sink-free (`isSinkFree_sinkFreeOutCounterexampleFinSeven`), yet every
  outgoing quasi-kernel $Q$ (`IsStepKernel 2 Q`) must contain all four sources $\{0, 1, 2, 3\}$, so
  $|Q| \ge 4 > 7/2$ (`four_le_ncard_of_isStepKernel_two_sinkFreeOutCounterexampleFinSeven`).
- **Amended formulation and duality bridge**: Under outgoing reachability, the Small Quasi-Kernel
  Conjecture requires `D.IsSourceFree` (`Digraph.SmallQuasiKernelConjecture`, bridged in
  `Papers.arxiv_2606_16571.smallQuasiKernelConjecture_iff_isSourceFree`), which is proved
  equivalent via arc reversal $D \mapsto D^{\mathrm{rev}}$ to Erdős and Székely's `sink-free`
  formulation under incoming reachability
  (`Papers.arxiv_2606_16571.smallQuasiKernelConjecture_iff_incoming_isSinkFree`).

---

### 2. Conjecture 7.1 (`main-3.tex`, lines 986–989): omitted `source-free` hypothesis

- **Source location**: `arXiv:2606.16571v2`, `main-3.tex`, Section 7, Conjecture 7.1
  (lines 986–989).
- **Note**: Conjecture 7.1 states *"Every break digraph on $n$ vertices has a
  quasi-kernel of size at most $\frac{n}{2}$"*, omitting the `source-free` hypothesis present in the
  paper's unconditional break-digraph theorems (Corollary 1.3, Corollary 4.2, and Theorem 5.2). An
  acyclic part $S$ with $n - 1$ independent sources sending arcs into a $1$-vertex tournament $T$
  forms a connected break digraph in which every outgoing quasi-kernel must contain all $n - 1$
  sources.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2606_16571.inStarBreakFinThree_properties`,
  `Papers.arxiv_2606_16571.not_unrestricted_breakSmallQuasiKernel`, and
  `Papers.arxiv_2606_16571.not_unrestricted_connected_breakSmallQuasiKernel`
  (`Papers/arxiv_2606_16571/Preliminaries.lean`). On `Fin 3`, the inward star
  `Digraph.inStarBreakFinThree` with arcs $0 \to 2$ and $1 \to 2$ is a finite, loopless, oriented,
  weakly connected break digraph ($S = \{0, 1\}$ acyclic and $T = \{2\}$ a tournament), yet every
  outgoing quasi-kernel $Q$ contains both sources $0$ and $1$, forcing $|Q| \ge 2 > 3/2$.
- **Formalized statement**: Imposing `D.IsSourceFree` yields the intended open conjecture for break
  digraphs, `Digraph.BreakSmallQuasiKernelConjecture` (bridged in
  `Papers.arxiv_2606_16571.breakSmallQuasiKernelConjecture_iff` and
  `Papers.arxiv_2606_16571.smallQuasiKernel_implies_breakSmallQuasiKernel`).

## Source & Attribution

- **Title**: *Quasi-kernels in Hereditary Classes and Applications to Break Digraphs*
- **Author(s)**: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, Zongqun Xu
- **Copyright**: Copyright © 2026 Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, Zongqun Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16571 (`arXiv:2606.16571v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview and Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2606.16571v2`
(`main-3.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems:

1. **Weighted half-neighborhoods, sinks reduction, and blow-up invariance (Section 3)**:
   - For any hereditary class $\mathcal{G}$ of digraphs satisfying the weighted half-neighborhood
     property (`HasClassWeightedHalfNeighborhood`), every finite digraph $D \in \mathcal{G}$ with
     $z = |\{v \in V(D) : v \text{ is a sink and not a source}\}|$ admits a quasi-kernel $K$ of
     size at most $|V(D)| - \lceil z/2 \rceil$ (`exists_quasiKernel_ncard_le_card_sub_ceil_sinks`).
   - **Nguyen–Scott–Seymour theorem** (`Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood`,
     `nguyen_scott_seymour_break`): proved unconditionally under standard Lean axioms, showing
     that every finite break digraph $G$ ($V(G) = S \dot\cup T$ with $G[S]$ acyclic and $G[T]$ a
     tournament) and weight $f : V(G) \to \mathbb{N}$ admits a quasi-kernel $K$ with
     $f(N_G^+[K]) \ge f(V(G)) / 2$, so break digraphs form a hereditary class satisfying the
     weighted half-neighborhood property (`hasClassWeightedHalfNeighborhood_isBreakDigraph`).
   - **Blow-up preservation** (`Digraph.HasWeightedHalfNeighborhood.of_isBlowupOf`,
     `hasWeightedHalfNeighborhood_of_blowup`): nonempty independent-set blow-ups preserve the
     weighted half-neighborhood property.
2. **The $2n/3$ quasi-kernel bound for hereditary classes and break digraphs (Sections 1 & 4)**:
   - Combining an inclusion-minimal quasi-kernel, a maximum bipartite matching between $K$ and
     $N_D^+(K)$, and the sinks reduction, every finite source-free digraph $D \in \mathcal{G}$ on
     $n$ vertices in a hereditary class with the weighted half-neighborhood property admits a
     quasi-kernel of size at most $2n/3$ (`exists_quasiKernel_le_two_thirds`), yielding the
     $2n/3$ bound for all finite source-free break digraphs
     (`exists_quasiKernel_le_two_thirds_of_isBreakDigraph`).
3. **Stronger $n/2$ bounds for structured break digraphs (Section 5)**:
   - Every finite source-free one-way break digraph ($D[S]$ acyclic, $D[T]$ a tournament, and all
     cross-arcs directed from $T$ to $S$) on $n$ vertices admits a quasi-kernel of size at most
     $n/2$ (`exists_quasiKernel_le_half_of_isOneWayBreakDigraph`), including a self-contained proof
     of the cited one-way split digraph base case of Ai, Gerke, Gutin, Yeo, and Zhou.
   - Every finite break digraph $D = S \dot\cup T$ on $n$ vertices whose acyclic side $D[S]$ has an
     out-kernel $K$ with $|K| + 1 \le n/2$ (or $T \subseteq N_D^+[K]$ and $|K| \le n/2$) admits a
     quasi-kernel of size at most $n/2$ (`exists_quasiKernel_le_half_of_outKernel_side`).
4. **Exponent amplification and the $\sqrt{n}$ large quasi-kernel bound (Sections 1 & 6)**:
   - If $\mathcal{G}$ is a hereditary class of digraphs, $c \in [0, 1]$, and every nonempty finite
     $H \in \mathcal{G}$ on $n$ vertices has a quasi-kernel $Q$ with $|Q| \ge n^c$, then every
     finite $D \in \mathcal{G}$ on $n$ vertices has a quasi-kernel $Q$ with
     $|N_D^+[Q]| \ge n^{(1+c)/2}$ (`exists_quasiKernel_closedOutImage_ge_rpow`).
   - Applying this at $c = 0$ via the Chvátal–Lovász theorem proves that every finite loopless
     digraph on $n$ vertices has a quasi-kernel $Q$ satisfying $|N_D^+[Q]| \ge \sqrt{n}$
     (`exists_quasiKernel_closedOutImage_ge_sqrt`), improving Spiro's $n^{1/3}$ bound.
5. **Open conjectures and statement notes (Sections 1 & 7, `## Formalization Notes`)**:
   - Open conjectures (Conjecture 1.1 and Conjecture 7.1) are represented as `Prop` predicates
     (`Digraph.SmallQuasiKernelConjecture` and `Digraph.BreakSmallQuasiKernelConjecture`), with
     duality bridges and counterexamples clarifying the `source-free` hypothesis under outgoing
     $2$-step reachability documented in `## Formalization Notes`.

---

## Module Architecture and Source-to-Lean Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2606_16571` and are exported by
`Papers/arxiv_2606_16571.lean`, building on reusable break-digraph and blow-up foundations in
`PaperLib/Combinatorics/Digraph/Break.lean`:

| Paper Section & Item (`main-3.tex`) | Module | Primary Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Conjecture 1.1 | `Preliminaries.lean` | `Digraph.SmallQuasiKernelConjecture`, `smallQuasiKernelConjecture_iff_isSourceFree`, `smallQuasiKernelConjecture_iff_incoming_isSinkFree`, `not_outgoing_smallQuasiKernel_of_isSinkFree` |
| Sec. 1, Theorem 1.2 | `SinksAndTwoThirds.lean` | `exists_quasiKernel_le_two_thirds`, `exists_quasiKernel_le_two_thirds_fin` |
| Sec. 1, Corollary 1.3 | `SinksAndTwoThirds.lean` | `exists_quasiKernel_le_two_thirds_of_isBreakDigraph`, `exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin` |
| Sec. 1, Theorem 1.4 | `Amplification.lean` | `exists_quasiKernel_closedOutImage_ge_sqrt`, `exists_quasiKernel_closedOutImage_ge_sqrt_fin` |
| Sec. 2, Neighborhoods, out-kernels & quasi-kernels | `Preliminaries.lean` | `closedOutImage_eq_union_openOutNeighborSet`, `isStepKernel_two_iff_indep_and_path_le_two`, `isStepKernel_one_iff_outKernel` |
| Sec. 2, Lemma 2.1 | `Preliminaries.lean` | `tournament_exists_isKing` (`Digraph.IsTournament.exists_isKing`) |
| Sec. 2, Theorem 2.2 | `Preliminaries.lean` | `chvatal_lovasz_exists_quasiKernel` (`Digraph.IsLoopless.exists_isStepKernel_two`) |
| Sec. 2, Definition 2.3 & Lemma 2.4 | `Break.lean`, `Preliminaries.lean` | `Digraph.IsBreak`, `Digraph.IsBreakDigraph`, `isBreakDigraph_induce` (`Digraph.IsBreakDigraph.induce`) |
| Sec. 2, Definition 2.5 (Blow-up) | `Break.lean`, `Preliminaries.lean` | `Digraph.indepBlowup`, `Digraph.IsBlowupOf`, `isBlowupOf_iff_indepSet_partition` |
| Sec. 3, Definition 3.1 | `Break.lean`, `SinksAndTwoThirds.lean` | `Digraph.HasWeightedHalfNeighborhood`, `HasClassWeightedHalfNeighborhood` |
| Sec. 3, Proposition 3.2 | `SinksAndTwoThirds.lean` | `nonSourceSinkSet`, `exists_quasiKernel_ncard_le_card_sub_ceil_sinks`, `exists_quasiKernel_ncard_add_natCeil_le` |
| Sec. 3, Theorem 3.3 | `Break.lean`, `SinksAndTwoThirds.lean` | `Digraph.IsBreakDigraph.hasWeightedHalfNeighborhood`, `nguyen_scott_seymour_break` |
| Sec. 3, Corollary 3.5 | `SinksAndTwoThirds.lean` | `hasClassWeightedHalfNeighborhood_isBreakDigraph`, `exists_quasiKernel_break_sinks` |
| Sec. 3, Theorem 3.6 | `Break.lean`, `SinksAndTwoThirds.lean` | `Digraph.HasWeightedHalfNeighborhood.of_isBlowupOf`, `hasWeightedHalfNeighborhood_of_blowup`, `hasWeightedHalfNeighborhood_of_blowup_break` |
| Sec. 4, Theorem 4.1 | `SinksAndTwoThirds.lean` | `exists_quasiKernel_le_two_thirds`, `exists_quasiKernel_le_two_thirds_fin` |
| Sec. 4, Corollary 4.2 | `SinksAndTwoThirds.lean` | `exists_quasiKernel_le_two_thirds_of_isBreakDigraph`, `exists_quasiKernel_le_two_thirds_of_isBreakDigraph_fin` |
| Sec. 5, Definition 5.1 | `SpecialBreak.lean` | `IsOneWayBreak`, `IsOneWayBreakDigraph`, `isHereditaryDigraphClass_isOneWayBreakDigraph` |
| Sec. 5, Theorem 5.2 | `SpecialBreak.lean` | `exists_quasiKernel_le_half_of_isOneWayBreak`, `exists_quasiKernel_le_half_of_isOneWayBreakDigraph` |
| Sec. 5, Theorem 5.3 | `SpecialBreak.lean` | `exists_quasiKernel_le_half_of_outKernel_side`, `exists_quasiKernel_le_half_of_outKernel_add_one` |
| Sec. 6, Theorem 6.1 | `Amplification.lean` | `exists_quasiKernel_closedOutImage_ge_rpow`, `exists_quasiKernel_closedOutImage_ge_rpow_fin` |
| Sec. 6, Corollary 6.2 | `Amplification.lean` | `exists_quasiKernel_closedOutImage_ge_sqrt`, `exists_quasiKernel_closedOutImage_ge_sqrt_fin` |
| Sec. 7, Conjecture 7.1 | `Break.lean`, `Preliminaries.lean` | `Digraph.BreakSmallQuasiKernelConjecture`, `breakSmallQuasiKernelConjecture_iff`, `not_unrestricted_breakSmallQuasiKernel` |
