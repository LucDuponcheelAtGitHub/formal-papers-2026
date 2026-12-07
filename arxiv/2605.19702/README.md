# A Hierarchy of Tinhofer Graphs: Separations and Membership Testing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sutanay Bhattacharjee, Ameya Panse, and Jayalal Sarma,
*"A Hierarchy of Tinhofer Graphs: Separations and Membership Testing"* (`arXiv:2605.19702v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, foundational characterizations (`Lemma 3.1`, `Theorem 1.1`, `Corollary 3.2`),
strict hierarchy separations (`Lemma 4.1`, the symmetric repair of `Lemma 4.2`, and `Theorem 1.3`),
and the fixed-parameter tractable Graph Isomorphism algorithm parameterized by Tinhofer deficiency
(`Proposition 1.5` together with its constant-deficiency `PromiseP` slice) are formalized and proved
under standard Lean axioms. Five compiled statements in `k-tinhofer.tex` (`Lemma 3.3`,
`Theorem 1.2`, `Lemma 5.1`, `Claim 5.2`, and `Claim 5.3`) admit concrete finite counterexamples
under all standing and local hypotheses and are refuted by public `0`-`sorry` theorems under
standard Lean axioms; the two downstream Section 5 hardness statements (`Lemma 5.4` and
`Theorem 1.4`) that depend strictly on `Claim 5.2` and `Claim 5.3` are omitted without conditional
wrappers and documented below.

## Source & Attribution

- **Title**: *A Hierarchy of Tinhofer Graphs: Separations and Membership Testing*
- **Author(s)**: Sutanay Bhattacharjee, Ameya Panse, Jayalal Sarma
- **Copyright**: Copyright © 2026 Sutanay Bhattacharjee, Ameya Panse, Jayalal Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19702 (`arXiv:2605.19702v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`PaperLib/Combinatorics/SimpleGraph/EquitableOrbit.lean`** (`namespace PaperLib`):
  Reusable textbook theory of color-preserving graph isomorphisms and automorphisms, orbit
  partitions of automorphism subgroups, pointwise vertex stabilizers, vertex/set individualization,
  equitability of orbit partitions (`orbitSetoid_le_ker_stableColoring`), discrete histogram
  isomorphism (`nonempty_vertexColoredIso_of_colorHistogram_eq_of_ker_eq_bot`), and refinable
  graphs (`PaperLib.SimpleGraph.IsRefinable`), building on
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement`.
- **`Papers/arxiv_2605_19702/Defs.lean`** (`namespace Papers.arxiv_2605_19702`):
  Core definitions of vertex-colored graphs (`VertexColoredGraph`), stabilizer orbit partitions
  (`stabilizerOrbitSetoid`), individualized stable partitions (`stablePartitionAfter`), Tinhofer's
  individualization-refinement steps and traces (`TinhoferColorStep`, `TinhoferColorReach`), the
  $k$-Tinhofer hierarchy (`IsKTinhofer`, `IsTinhofer`), Tinhofer deficiency (`tinhoferDeficiency`),
  directed quotient graphs $Q(G, \pi)$ (`quotientGraph`), and isomorphism-invariant IR-trees
  $\Gamma_{\mathrm{Sel}}(G)$ (`CellSelector`, `IsIRTreePath`).
- **`Papers/arxiv_2605_19702/Characterization.lean`**:
  Proves `Lemma 3.1`, `Theorem 1.1` (`introthmcharacterization`), and `Corollary 3.2`
  (`coroll_one_tinhofer_iff_isRefinable`), proves the valid forward and discrete-leaf directions of
  `Lemma 3.3` alongside the general counterexample `not_lemma_quot_graph`, and proves universal
  IR-tree quotient matching (`forall_irtree_quotientGraph_match`) alongside the $k = 0$ refutation
  of `Theorem 1.2`.
- **`Papers/arxiv_2605_19702/SeparationGadget.lean`**:
  Constructs the two-gadget vertex-colored CFI family `twoCFIGraph a b` (instantiating both
  `sec4Graph k := twoCFIGraph 1 k` and `symSec4Graph k := twoCFIGraph k k`), proves `Lemma 4.1`
  (`lemma_k_flip_parity`), and establishes the $(a + 1)$-Tinhofer upper bound
  (`not_isKTinhofer_succ_twoCFIGraph`), including the $k \ge 2$ counterexample to literal
  `Lemma 4.2` (`not_isKTinhofer_sec4Graph_of_two_le`).
- **`Papers/arxiv_2605_19702/Separation.lean`**:
  Proves the symmetric `Lemma 4.2` repair (`isKTinhofer_symSec4Graph`), deduces `Theorem 1.3`
  (`introthmseparation`) for every $k \ge 0$, and proves the all-$k$ refutation of `Theorem 1.2`
  (`not_introthmcharacterizationirtree`).
- **`Papers/arxiv_2605_19702/HardnessRefutation.lean`**:
  Defines the promise problem $k$-\textsc{Tinhofer-Testing} (`kTinhoferTestingPromise`), faithfully
  constructs the Section 5 monotone-circuit graph $N_k(C)$ (`sec5Graph k inst`), and proves public
  disproofs of `Lemma 5.1` (`not_lemma_comp_k_not_succ_tin`), `Claim 5.2` (`not_claim_c_1`), and
  `Claim 5.3` (`not_claim_c_0`) under standard Lean axioms.
- **`Papers/arxiv_2605_19702/FPTEngine.lean`** and **`Papers/arxiv_2605_19702/FPT.lean`**:
  Prove the power-exponential-to-`FPT` bridge (`decidableInPowerExpTime_mem_FPT`), the $(2k)!$
  bounded-remainder theorems (`card_nonSingleton_le_two_mul_of_tinhoferReach`,
  `card_colorPreservingEquivs_le_factorial`), polynomial-time compressed color refinement and
  exhaustive remainder search, `Proposition 1.5` (`prop_introfptalgoforktin`), and constant-$k$
  `PromiseP` membership (`tinhoferDeficiencySlice_mem_PromiseP`).
- **`Papers/arxiv_2605_19702.lean`**:
  Umbrella module publicly exporting all declarations of `Papers.arxiv_2605_19702`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1.1 (`k-tinhofer.tex:141`) | `Papers.arxiv_2605_19702.introthmcharacterization` | Source assumes a finite graph $G$ on $n \ge k + 1$ vertices; Lean quantifies over any finite vertex-colored simple graph `G : VertexColoredGraph V α` (`[Fintype V] [DecidableEq V] [G.graph.LocallyFinite]`) and any `k : ℕ` without needing $k + 1 \le \lvert V \rvert$. | Source and Lean both conclude $G$ is $(k + 1)$-Tinhofer iff $\mathrm{Orb}(\mathrm{Aut}_S(G)) = P_S(G)$ for every $S \subseteq V(G)$ with $\lvert S \rvert \le k$. | `VertexColoredGraph.IsKTinhofer`, `VertexColoredGraph.stabilizerOrbitSetoid`, `VertexColoredGraph.stablePartitionAfter`, `PaperLib.SimpleGraph.orbitSetoid_le_ker_stableColoring`. | Instantiated on non-refinable $C_6 \sqcup (C_3 \sqcup C_3)$ and all `symSec4Graph k`; all explicit binders match the compiled statement without extra assumptions. | `GENERALIZES` |
| Theorem 1.2 (`k-tinhofer.tex:162`) | `Papers.arxiv_2605_19702.not_introthmcharacterizationirtree`, `Papers.arxiv_2605_19702.forall_irtree_quotientGraph_match` | Standing finite vertex-colored graph hypotheses with $k + 1 \le \lvert V \rvert$ (`card_separatorVertex_ge_succ k`) and isomorphism-invariant `CellSelector` (`canonicalCellSelector`). | Disproves the literal biconditional for every $k \ge 0$: the IR-tree quotient condition holds universally for all isomorphic pairs (`forall_irtree_quotientGraph_match`), whereas `hierarchySeparator k` is not $(k + 1)$-Tinhofer. | `VertexColoredGraph.IsKTinhofer`, `CellSelector`, `IsIRTreePath`, `quotientGraph`, `hierarchySeparator`. | Public `0`-`sorry` disproof under standard Lean axioms paired with standing-hypothesis witness `nonvacuity_not_introthmcharacterizationirtree`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2605_19702.not_introthmcharacterizationirtree; logged in README.md ## Formalization Notes)` |
| Theorem 1.3 (`k-tinhofer.tex:172`) | `Papers.arxiv_2605_19702.introthmseparation`, `Papers.arxiv_2605_19702.isKTinhofer_and_not_succ_hierarchySeparator` | Source and Lean both quantify universally over every integer $k \ge 0$ (`k : ℕ`) with zero extra hypotheses. | Source and Lean both establish existence of a finite vertex-colored graph that is $k$-Tinhofer and not $(k + 1)$-Tinhofer. | `VertexColoredGraph.IsKTinhofer`, `hierarchySeparator`, `nonRefinableTwelveGraph`, `symSec4Graph`. | Witnessed explicitly for every $k \in \mathbb{N}$ by `hierarchySeparator k` on $\ge k + 1$ vertices (`12` vertices at $k = 0$; $4k + 4 + 2^{k+2}$ vertices for $k \ge 1$). | `FAITHFUL` |
| Theorem 1.4 (`k-tinhofer.tex:180`) | `(omitted downstream dependent)` | Depends directly on `Lemma 5.4`, which in turn depends strictly on refuted `Claim 5.2` and `Claim 5.3`. | Omitted as a downstream dependent of refuted `Claim 5.2` and `Claim 5.3` (without conditional wrapper); promise carrier `kTinhoferTestingPromise` is formalized in `HardnessRefutation.lean`. | `kTinhoferTestingPromise`, `Cslib.Complexity.PromiseProblem`, `Cslib.Complexity.MonotoneCircuitValue`. | Verified strict logical dependence on `Claim 5.2` and `Claim 5.3` (`k-tinhofer.tex:185, 722-724`). | `DOWNSTREAM_OF_REFUTED (Claim 5.2 -> Papers.arxiv_2605_19702.not_claim_c_1; omitted per README.md)` |
| Proposition 1.5 (`k-tinhofer.tex:190`) | `Papers.arxiv_2605_19702.prop_introfptalgoforktin`, `Papers.arxiv_2605_19702.tinhoferDeficiencySlice_mem_PromiseP`, `Papers.arxiv_2605_19702.card_colorPreservingEquivs_le_factorial` | Input graphs $(G, H)$ with promised Tinhofer deficiency $\le k$ on $G$ (`TinhoferDeficiencyGIPromise` for uniform `FPT`, `TinhoferDeficiencySlicePromise k` for fixed-$k$ `PromiseP`). | Deciding $G \cong H$ belongs to `promiseClass (FPT encTinhoferDeficiencyGI TinhoferDeficiencyGIInstance.deficiencyBound)` (and `PromiseP encGraphIsomorphism` for each fixed $k$), backed by the combinatorial $(2k)!$ bijection bound. | `VertexColoredGraph.tinhoferDeficiency`, `Cslib.Complexity.FPT`, `Cslib.Complexity.PromiseP`, `Cslib.Complexity.GraphIsomorphism`, `Cslib.Complexity.DecidableInPowerExpTime`. | Joint 4-vertex yes/no witness proved in `nonvacuity_prop_introfptalgoforktin`; `k = 0` and `k ≥ 1` edge cases handled cleanly via `tinhoferTargetSteps`. | `FAITHFUL` |
| Lemma 3.1 (`k-tinhofer.tex:327`) | `Papers.arxiv_2605_19702.lemma_obs_k_tin_of_card`, `Papers.arxiv_2605_19702.isKTinhofer_card_iff_isTinhofer`, `Papers.arxiv_2605_19702.isKTinhofer_of_succ`, `Papers.arxiv_2605_19702.isKTinhofer_card_sub_one_iff_card`, `Papers.arxiv_2605_19702.isKTinhofer_zero` | Finite vertex-colored graph `G : VertexColoredGraph V α` (`[Fintype V] [DecidableEq V] [G.graph.LocallyFinite]`) matching Section 3 standing conventions. | All five bullet items proved: $n$-Tinhofer $\implies k$-Tinhofer ($k \le n$), $n$-Tinhofer $\iff$ Tinhofer, $(k+1)$-Tinhofer $\implies k$-Tinhofer, $(n-1)$-Tinhofer $\iff n$-Tinhofer, and universal $0$-Tinhoferness. | `VertexColoredGraph.IsKTinhofer`, `VertexColoredGraph.IsTinhofer`, `Cslib.SetPartition.blocks`. | Checked boundary cases $\lvert V \rvert = 0$, $\lvert V \rvert = 1$, and $k = 0$ (`0 - 1 = 0` in `ℕ` remains sound because $0$-vertex and $1$-vertex graphs are always Tinhofer). | `FAITHFUL` |
| Corollary 3.2 (`k-tinhofer.tex:359`) | `Papers.arxiv_2605_19702.coroll_one_tinhofer_iff_isRefinable` | Finite vertex-colored graph `G : VertexColoredGraph V α` (`[Fintype V] [DecidableEq V] [G.graph.LocallyFinite]`). | $G$ is $1$-Tinhofer iff $G$ is refinable ($\mathrm{Orb}(\mathrm{Aut}(G)) = P_\emptyset(G)$). | `VertexColoredGraph.IsKTinhofer`, `VertexColoredGraph.IsRefinable`, `PaperLib.SimpleGraph.IsRefinable`. | Derived directly from `Theorem 1.1` at $k = 0$ and exercised negatively on $C_6 \sqcup (C_3 \sqcup C_3)$ and positively on `twoCFIGraph a b`. | `FAITHFUL` |
| Lemma 3.3 (`k-tinhofer.tex:366`) | `Papers.arxiv_2605_19702.not_lemma_quot_graph`, `Papers.arxiv_2605_19702.quotientGraph_eq_of_coloredIso`, `Papers.arxiv_2605_19702.nonempty_coloredIso_of_quotientGraph_eq_of_isDiscrete` | Uncolored finite simple graphs $G, H$ with length-$k$ individualization sequences $\gamma, \mu$ (`k : ℕ`). | Proves forward implication and discrete-leaf converse, and refutes the general reverse direction for every $k \ge 0$ on $\overline{K_k} \sqcup C_6$ vs. $\overline{K_k} \sqcup (C_3 \sqcup C_3)$. | `VertexColoredGraph.afterSequence`, `quotientGraph`, `ColoredIso`, `SimpleGraph.cycleGraph`. | Public `0`-`sorry` disproof under standard Lean axioms paired with `nonvacuity_not_lemma_quot_graph`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2605_19702.not_lemma_quot_graph; logged in README.md ## Formalization Notes)` |
| Lemma 4.1 (`k-tinhofer.tex:452`) | `Papers.arxiv_2605_19702.lemma_k_flip_parity` | Any `k : ℕ` and any color-preserving automorphism `φ : ColoredAut (sec4Graph k)` of the exact Section 4 graph $H$. | $\varphi$ flips $P_0$ iff $\varphi$ flips an odd number of the pairs $P_3, \dots, P_{k+2}$. | `sec4Graph`, `ColoredAut`, `FlipsPair`, `pairFlipBit`. | Automorphism group of `sec4Graph k` explicitly inhabited via `autOfFlip` for arbitrary even-sum flip vectors over `ZMod 2`. | `FAITHFUL` |
| Lemma 4.2 (`k-tinhofer.tex:460`) | `Papers.arxiv_2605_19702.isKTinhofer_symSec4Graph`, `Papers.arxiv_2605_19702.not_isKTinhofer_succ_symSec4Graph`, `Papers.arxiv_2605_19702.not_isKTinhofer_sec4Graph_of_two_le` | Integer $k \ge 1$ (`hk : 1 ≤ k`), matching Section 4 verbatim. | Literal `sec4Graph k` holds at $k = 1$ (`isKTinhofer_one_sec4Graph_one`, `not_isKTinhofer_two_sec4Graph_one`) and fails $2$-Tinhoferness for $k \ge 2$ (`not_isKTinhofer_sec4Graph_of_two_le`); symmetrizing the left gadget to $X_{k+2}$ (`symSec4Graph k`) is $k$-Tinhofer and not $(k + 1)$-Tinhofer for all $k \ge 1$. | `sec4Graph`, `symSec4Graph`, `twoCFIGraph`, `VertexColoredGraph.IsKTinhofer`. | Counterexample to literal $H$ at $k \ge 2$ and sharp symmetric repair both proved under standard Lean axioms and wired into `Theorem 1.3`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 5.1 (`k-tinhofer.tex:693`) | `Papers.arxiv_2605_19702.not_lemma_comp_k_not_succ_tin`, `Papers.arxiv_2605_19702.even_flips_topPairs_sec5Graph` | Integer $k \ge 1$ (`hk : 1 ≤ k`) and monotone circuit instance `cZeroAndZero` ($0 \land 0$). | Every automorphism of `sec5Graph k inst` flips an even number of pairs among $P_1, \dots, P_{k+4}$, whereas `flipPMAut hk` flips $P_m$ on `sec5Graph k cZeroAndZero`, refuting the odd-parity biconditional. | `sec5Graph`, `FlipsPM`, `sec5TopPairFlip`, `flipPMAut`, `cZeroAndZero`. | Public `0`-`sorry` disproof under standard Lean axioms paired with `nonvacuity_sec5_circuits`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2605_19702.not_lemma_comp_k_not_succ_tin; logged in README.md ## Formalization Notes)` |
| Claim 5.2 (`k-tinhofer.tex:701`) | `Papers.arxiv_2605_19702.not_claim_c_1`, `Papers.arxiv_2605_19702.not_isDiscrete_sec5Graph` | Any `k : ℕ` and circuit `cOneAndOne` ($1 \land 1 \in \text{MCVP}$, evaluating to $1$). | `swapLastTwoTopPairsAut k inst` swaps $P_{k+3}$ and $P_{k+4}$ on `sec5Graph k inst` for every circuit, so `sec5Graph k cOneAndOne` is never discrete. | `sec5Graph`, `VertexColoredGraph.IsDiscrete`, `swapLastTwoTopPairsAut`, `cOneAndOne`, `Cslib.Complexity.MonotoneCircuitValue`. | Public `0`-`sorry` disproof under standard Lean axioms paired with `nonvacuity_sec5_circuits`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2605_19702.not_claim_c_1; logged in README.md ## Formalization Notes)` |
| Claim 5.3 (`k-tinhofer.tex:708`) | `Papers.arxiv_2605_19702.not_claim_c_0`, `Papers.arxiv_2605_19702.not_isKTinhofer_one_sec5Graph_cZeroAndZero` | Integer $k \ge 1$ (`hk : 1 ≤ k`) and circuit `cZeroAndZero` ($0 \land 0 \notin \text{MCVP}$, evaluating to $0$). | Initial coloring of `sec5Graph k cZeroAndZero` is already equitable (`isEquitable_sec5Color_cZeroAndZero`), while parallel edges from $P_0$ to $P_1, P_2$ restrict $\mathrm{Aut}(N)$ on `topMid`, so $N$ is not even $1$-Tinhofer. | `sec5Graph`, `VertexColoredGraph.IsKTinhofer`, `cZeroAndZero`, `Cslib.Complexity.MonotoneCircuitValue`. | Public `0`-`sorry` disproof under standard Lean axioms paired with `nonvacuity_sec5_circuits`. | `SOURCE_REFUTED (disproved by Papers.arxiv_2605_19702.not_claim_c_0; logged in README.md ## Formalization Notes)` |
| Lemma 5.4 (`k-tinhofer.tex:718`) | `(omitted downstream dependent)` | Depends strictly on refuted `Claim 5.2` (yes-instances mapped to discrete graphs) and `Claim 5.3` (no-instances mapped to $k$-Tinhofer non-$(k+1)$-Tinhofer graphs). | Omitted as a downstream dependent of refuted `Claim 5.2` and `Claim 5.3` (without conditional wrapper). | `sec5Graph`, `kTinhoferTestingPromise`, `Cslib.Complexity.MonotoneCircuitValue`. | Verified strict logical dependence in `k-tinhofer.tex:722-724`. | `DOWNSTREAM_OF_REFUTED (Claim 5.2 -> Papers.arxiv_2605_19702.not_claim_c_1; omitted per README.md)` |

## Formalization Notes

1. **Quotient-graph isomorphism (`Lemma 3.3`, `k-tinhofer.tex:366-369`, `arXiv:2605.19702v1`)**:
   `Lemma 3.3` states that $(G, \pi_\gamma) \cong (H, \rho_\mu)$ if and only if the quotient graphs
   $Q(G, \pi_\gamma)$ and $Q(H, \rho_\mu)$ are isomorphic. The forward implication holds in full
   generality (`Papers.arxiv_2605_19702.quotientGraph_eq_of_coloredIso`), and the converse holds
   whenever $(G, \pi_\gamma)$ is discrete, i.e., at leaves of an IR-tree
   (`Papers.arxiv_2605_19702.nonempty_coloredIso_of_quotientGraph_eq_of_isDiscrete`). At
   non-discrete depth $k$, however, two non-isomorphic graphs with identical equitable quotient
   parameters have identical quotient graphs: taking $G = \overline{K_k} \sqcup C_6$ and
   $H = \overline{K_k} \sqcup (C_3 \sqcup C_3)$ and individualizing the $k$ isolated vertices gives
   $Q(G, \pi_\gamma) = Q(H, \rho_\mu)$ while $G \not\cong H$
   (`Papers.arxiv_2605_19702.not_lemma_quot_graph`,
   `Papers.arxiv_2605_19702.nonvacuity_not_lemma_quot_graph`).
2. **IR-tree level-$k$ quotient matching (`Theorem 1.2`, `k-tinhofer.tex:162-165, 375`, `arXiv:2605.19702v1`)**:
   `Theorem 1.2` proposes characterizing $(k + 1)$-Tinhofer graphs by requiring that for every
   isomorphic graph $H \cong G$, every isomorphism-invariant cell selector $\mathrm{Sel}$, and every
   root-to-level-$k$ path $\gamma$ in $\Gamma_{\mathrm{Sel}}(G)$, there exists a root-to-level-$k$
   path $\mu$ in $\Gamma_{\mathrm{Sel}}(H)$ with $Q(G, \pi_\gamma) \cong Q(H, \rho_\mu)$. Because
   any isomorphism $\varphi : G \xrightarrow{\sim} H$ pushes $\gamma$ forward to
   $\mu = \varphi \circ \gamma \in \Gamma_{\mathrm{Sel}}(H)$ with
   $(G, \pi_\gamma) \cong (H, \rho_\mu)$ and hence $Q(G, \pi_\gamma) = Q(H, \rho_\mu)$
   (`Papers.arxiv_2605_19702.forall_irtree_quotientGraph_match`), this existential condition holds
   for every finite graph regardless of $(k + 1)$-Tinhoferness. In particular, `hierarchySeparator k`
   satisfies all hypotheses of `Theorem 1.2` for every $k \ge 0$ yet is not $(k + 1)$-Tinhofer
   (`Papers.arxiv_2605_19702.not_introthmcharacterizationirtree`, with $k = 0$ base case
   `Papers.arxiv_2605_19702.not_introthmcharacterizationirtree_zero`, and standing-hypothesis
   witness `Papers.arxiv_2605_19702.nonvacuity_not_introthmcharacterizationirtree`).
3. **Symmetric left gadget in Section 4 (`Lemma 4.2`, `k-tinhofer.tex:460-463`, `arXiv:2605.19702v1`)**:
   In Section 4, `sec4Graph k` combines $X_3(P_1, P_2, P_0)$ on the left with
   $X_{k+2}(P_1, P_2, P_3, \dots, P_{k+2})$ on the right. For $k = 1$ this graph is $1$-Tinhofer and
   not $2$-Tinhofer (`Papers.arxiv_2605_19702.isKTinhofer_one_sec4Graph_one`,
   `Papers.arxiv_2605_19702.not_isKTinhofer_two_sec4Graph_one`). For $k \ge 2$, however,
   individualizing the single vertex $a_0 \in P_0$ (`|S| = 1`) refines $P_0$ while leaving all
   $2^{k+1}$ right-hand intermediate vertices in one stable color class of $P_{\{a_0\}}(H)$ and
   forcing $\delta(P_1) + \delta(P_2) = \delta(P_0) = 0$ in $\mathrm{Aut}_{\{a_0\}}(H)$, so
   `sec4Graph k` is already not $2$-Tinhofer (`Papers.arxiv_2605_19702.not_isKTinhofer_two_sec4Graph`,
   `Papers.arxiv_2605_19702.not_isKTinhofer_sec4Graph_of_two_le`). Symmetrizing the left gadget
   from $X_3$ to $X_{k+2}$ (`symSec4Graph k = twoCFIGraph k k`, which agrees definitionally with
   `sec4Graph 1` at $k = 1$) gives a vertex-colored graph that is $k$-Tinhofer
   (`Papers.arxiv_2605_19702.isKTinhofer_symSec4Graph`) and not $(k + 1)$-Tinhofer
   (`Papers.arxiv_2605_19702.not_isKTinhofer_succ_symSec4Graph`) for every $k \ge 1$, establishing
   `Theorem 1.3` (`Papers.arxiv_2605_19702.introthmseparation`) in full.
4. **Section 5 gadget automorphisms and equitability (`Lemma 5.1`, `Claim 5.2`, `Claim 5.3`, `k-tinhofer.tex:693-716`, `arXiv:2605.19702v1`)**:
   In the Section 5 graph $N_k(C)$ (`sec5Graph k inst`), the pairs $P_1, \dots, P_{k+4}$ are the
   external pairs of the CFI gadget $X_{k+4}$, so every color-preserving automorphism flips an even
   number of them (`Papers.arxiv_2605_19702.even_flips_topPairs_sec5Graph`). On $C_0 = (0 \land 0)$
   for $k \ge 1$, simultaneously flipping both constant-$0$ input pairs, $P_3$, $P_{k+3}$, and $P_m$
   yields a valid color-preserving automorphism (`flipPMAut hk`) that flips $P_m$ while flipping an
   even number ($2$) of pairs among $P_1, \dots, P_{k+4}$
   (`Papers.arxiv_2605_19702.not_lemma_comp_k_not_succ_tin`). Moreover, for every $k \ge 0$ and
   every monotone circuit $C$ (in particular $C_1 = (1 \land 1)$ evaluating to $1$), simultaneously
   flipping $P_{k+3}$ and $P_{k+4}$ while fixing $P_m$ and all circuit wires is a nontrivial
   color-preserving automorphism (`swapLastTwoTopPairsAut k inst`), so $N_k(C)$ is never discrete
   (`Papers.arxiv_2605_19702.not_claim_c_1`). Finally, on $C_0 = (0 \land 0)$ for $k \ge 1$, the
   initial coloring of $N_k(C_0)$ is already equitable (`isEquitable_sec5Color_cZeroAndZero`) while
   the parallel edges from $P_0$ to $P_1, P_2$ constrain $\delta(P_1) = \delta(P_2)$ in
   $\mathrm{Aut}(N_k(C_0))$, so $N_k(C_0)$ is not even $1$-Tinhofer
   (`Papers.arxiv_2605_19702.not_claim_c_0`; non-vacuity witness:
   `Papers.arxiv_2605_19702.nonvacuity_sec5_circuits`). Because `Lemma 5.4`
   (`k-tinhofer.tex:718-721`) and `Theorem 1.4` (`k-tinhofer.tex:180-183`) rely directly on
   `Claim 5.2` and `Claim 5.3`, they are omitted as downstream dependents.
5. **Step count for Tinhofer deficiency in Section 6 (`Proposition 1.5`, `k-tinhofer.tex:146-147, 728-733`, `arXiv:2605.19702v1`)**:
   By the paper's definition (`k-tinhofer.tex:146-147`), Tinhofer deficiency $d \le k$ ($k \ge 1$)
   is the largest $\ell$ such that $G$ is not $(n - \ell)$-Tinhofer, which guarantees that $G$ is
   $(n - (k + 1))$-Tinhofer (`isKTinhofer_card_sub_succ_tinhoferDeficiency`). Running Tinhofer's
   algorithm for `tinhoferTargetSteps n k` steps (`n` steps when $k = 0$, and $n - (k + 1)$ steps
   when $k \ge 1$) already produces at least $1 + (n - (k + 1)) = n - k$ stable color classes (or a
   discrete coloring), leaving at most $2(n - (n - k)) = 2k$ vertices in non-singleton classes
   (`card_nonSingleton_le_two_mul_of_tinhoferReach`) and at most $(2k)!$ candidate bijections
   (`card_colorPreservingEquivs_le_factorial`), establishing `Proposition 1.5`
   (`Papers.arxiv_2605_19702.prop_introfptalgoforktin`) without extra hypotheses.
