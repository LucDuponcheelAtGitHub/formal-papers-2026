# Well-order a flame (`arXiv:2602.01184v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zsuzsanna Jankó and Attila Joó**, *Well-order a flame* (`arXiv:2602.01184v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Zsuzsanna Jankó and Attila Joó, *Well-order a flame*, `arXiv:2602.01184v1` (`Well-order_a_flame.tex`).

1. **Requirement $v \in T$ in the definition of a $v$-tight set (`Well-order_a_flame.tex`, Section 3, lines 330–332 and Lemma 3.4, lines 343–358).**
   - *Source statement*: Lines 331–332 state that for $v \in V \setminus \{r\}$ with $\delta_D(v) \in \mathcal{G}_D(v)$, a set $T \subseteq V \setminus \{r\}$ is $v$-tight in $D$ if $\delta_D(T)$ is a transversal of every path system witnessing $\delta_D(v) \in \mathcal{G}_D(v)$, without explicitly requiring $v \in T$. Lemma 3.4 (lines 343–345) then states that for any nonempty family $\mathcal{F}$ of $v$-tight sets, both $\bigcup \mathcal{F}$ and $\bigcap \mathcal{F}$ are $v$-tight, and line 356 of its proof invokes $v \in \bigcap \mathcal{F}$ (likewise Corollary 3.9, lines 459–460, and Corollary 3.11, line 600, use $v \in T$).
   - *Counterexample without $v \in T$*: On the 4-vertex loopless $0$-rooted flame $0 \to 1 \to 2 \to 3$ (`Papers.arxiv_2602_01184.chain4Graph` in `Tight.lean`, with $r = 0$ and $v = 3$, where $\delta_D(3) \in \mathcal{G}_D(3)$ holds), both $T_1 = \{1\}$ and $T_2 = \{3\}$ are subsets of $V \setminus \{0\}$ whose in-cuts $\{0 \to 1\}$ and $\{2 \to 3\}$ are transversals of the unique $0$–$3$ path $0 \to 1 \to 2 \to 3$. However, $\delta_D(T_1 \cup T_2) = \{0 \to 1, 2 \to 3\}$ contains two edges of that path and $\delta_D(T_1 \cap T_2) = \delta_D(\emptyset) = \emptyset$ contains none, so neither $T_1 \cup T_2$ nor $T_1 \cap T_2$ is a transversal (`Papers.arxiv_2602_01184.not_unanchored_tight_union_inter_fin4` in `Tight.lean`).
   - *Formalized statement*: `Papers.arxiv_2602_01184.IsTight` includes `v ∈ T` explicitly alongside `r ∉ T` and the transversal condition, under which Lemma 3.4 (`isTight_sUnion`, `isTight_sInter`) and all subsequent results hold in full generality.

2. **Hypothesis $\delta_D(v) \in \mathcal{G}_D(v)$ in Corollary 3.8 (`Well-order_a_flame.tex`, Section 3, lines 436–448, and Corollary 3.9, lines 450–462).**
   - *Source statement*: Under the standing assumption of Section 3 that $D = (V, E)$ is an $r$-rooted digraph (line 216), Corollary 3.7 (line 407) explicitly assumes $\delta_D(v) \in \mathcal{G}_D(v)$. Corollary 3.8 (lines 436–442) omits $\delta_D(v) \in \mathcal{G}_D(v)$ from its hypotheses — assuming only that $U$ is fillable with $v \in U \subseteq V \setminus \{r\}$ and that $\mathcal{P}$ covers all but $n \in \mathbb{N}$ edges of $\delta_D(v)$ — while concluding that there exists a system $\mathcal{Q}$ witnessing $\delta_D(v) \in \mathcal{G}_D(v)$ (and applying Corollary 3.7 in the contracted digraph $D'$ on line 446).
   - *Counterexample without $\delta_D(v) \in \mathcal{G}_D(v)$*: On the 4-vertex loopless $0$-rooted digraph `Papers.arxiv_2602_01184.fillableErratumGraph` ($0 \to 1$, $1 \to 2$, $1 \to 3$, $2 \to 3$) with $r = 0$ and $v = 3$, the set $U = \{1, 2, 3\}$ is $0$-fillable ($\delta_D(U) = \{0 \to 1\}$) and $\mathcal{P} = \{0 \to 1 \to 3\}$ covers all but $n = 1$ edge of $\delta_D(3) = \{1 \to 3, 2 \to 3\}$, yet $\delta_D(3) \notin \mathcal{G}_D(3)$ because every $0$–$3$ path traverses $0 \to 1$ (`Papers.arxiv_2602_01184.not_fillable_cut_cover_without_isCoverable` in `CutCoverBound.lean`).
   - *Formalized statement*: `Papers.arxiv_2602_01184.exists_cover_inEdgesAt_cut_at_most_n_more` and `Papers.arxiv_2602_01184.ncard_inCut_sdiff_lastInCutEdges_le` include `IsCoverable G r v (inEdgesAt G Set.univ v)` explicitly (matching the standing assumption of line 330 for $v$-tight sets and satisfied automatically when Corollary 3.9 is applied to the flame $F$ in Lemma 4.2, line 705).

## Source & Attribution

- **Title**: *Well-order a flame*
- **Author(s)**: Zsuzsanna Jankó, Attila Joó
- **Copyright**: Copyright © 2026 Zsuzsanna Jankó, Attila Joó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01184 (`arXiv:2602.01184v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, observations, corollaries, and theorems of `arXiv:2602.01184v1` are formalized inside `namespace Papers.arxiv_2602_01184` on `DirectedMultigraph V E` and `TauCeti.ArrowWalk` at full universe-polymorphic generality (`V : Type u`, `E : Type v`, allowing parallel edges and arbitrary finite, countable, or uncountable cardinalities), under standard Lean axioms with no external axioms or conditional hypotheses.

Two minor statement omissions in Section 3 of `arXiv:2602.01184v1` (anchoring $v \in T$ in the definition of a $v$-tight set and carrying over $\delta_D(v) \in \mathcal{G}_D(v)$ in Corollary 3.8) are documented with concrete finite counterexamples in `## Formalization Notes`.

## Foundational Library Modules (`PaperLib`)

- `PaperLib/Combinatorics/Network/PymLinking.lean`: Pym's (1969) vertex-disjoint linking theorem on `TauCeti.ArrowWalk` via Knaster–Tarski fixed points (`Combinatorics.Network.exists_pym_linking`) and rooted edge-disjoint linking on `DirectedMultigraph` (`DirectedMultigraph.exists_edgeDisjoint_pym_linking`).
- `PaperLib/Combinatorics/Network/FlameDecomposition.lean`: Szeszlér's (2025) finite flame branching decomposition theorem on `TauCeti.ArrowSubgraph` (`Combinatorics.Network.exists_isBranching_sdiff_isFlame`, `Combinatorics.Network.exists_chain_isFlame_isBranching_sdiff`).

## Paper Module Map (`Papers/arxiv_2602_01184/`)

- `Basic.lean`: Spanning subdigraph restriction `restrict`, in-cuts `inCut` and `inEdgesAt`, vertex-set contraction `contractSet` and root contraction `contractToRoot`, walk `edgeSet`/`edgeFinset`/`lastEdge`, and subdigraph walk transfers `mapRestrict`/`liftRestrict`.
- `WalkSegments.lean`: Initial and terminal walk segments (`initialSegment`, `terminalSegment`) and first/last in-cut edge extraction (`exists_last_inCut_edge`, `isPath_exists_first_inCut_edge`).
- `Flames.lean`: Set-paths `IsSetPath`, in-edge coverability `IsCoverable`, flames `IsFlame` and `IsFlameIn`, transversals `IsTransversal`, finite equivalence bridge `isFlameIn_iff_arrowSubgraph_isFlame` to `TauCeti.ArrowSubgraph.IsFlame`, and finite parallel-edge witness `fin3Parallel_flame_witness`.
- `Fillable.lean`: Simple path-splitting helpers, fillable vertex sets (`IsFillable`, `IsFillableIn`), fillability of `{r}ᶜ`, and singleton-fillability characterization of flames (`isFlame_iff_forall_singleton_isFillable`).
- `FillableClosure.lean`: Lemma 3.1 (`isFillable_sInter`, `isFillable_iInter`) via transfinite recursion over ordinals, and Corollary 3.2 (`fillableClosure`, `isLeast_fillableClosure`).
- `Tight.lean`: $v$-tight vertex sets (`IsTight`, `IsTightIn`), Observation 3.3 (`IsTight.isFillable`), Lemma 3.4 (`isTight_sUnion`, `isTight_sInter`), Corollary 3.5 (`maxTight`, `maxTightIn`, `isGreatest_maxTight`), and unanchored tightness counterexample `not_unanchored_tight_union_inter_fin4`.
- `ContractToRoot.lean`: Walk lifting, dropping, terminal-segment transfer, backward path extension, and preimage fillability across `contractToRoot`.
- `ContractSet.lean`: Walk lifting, initial-segment transfer, walk dropping, and fillability across `contractSet` (`isFillable_of_isCoverable_contractSet`).
- `BalancedDecomposition.lean`: Endpoint-edge cardinality accounting and Eulerian-balanced finite edge-set decomposition into pairwise edge-disjoint simple $rv$-paths (`exists_paths_of_balanced_finset`).
- `AugmentingPath.lean`: Lemma 3.6 (`OptionI`, `OptionII`, `augmenting_path_dichotomy`, `augmenting_path_dichotomy_or`, `isCoverable_of_optionI_sdiff_singleton`).
- `BoundedCover.lean`: Corollary 3.7 (`exists_cover_inEdgesAt_at_most_n_more_le`, `exists_cover_inEdgesAt_at_most_n_more`).
- `TightCharacterization.lean`: Last in-cut edges `lastInCutEdges` and Lemma 3.10 (`isCoverable_inEdgesAt_sdiff_singleton_iff`, `not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn`).
- `CutCoverBound.lean`: Corollary 3.8 (`exists_cover_inEdgesAt_cut_at_most_n_more`), omitted-coverability counterexample `not_fillable_cut_cover_without_isCoverable`, and Corollary 3.9 (`ncard_inCut_sdiff_lastInCutEdges_le`).
- `FlameExtension.lean`: Corollary 3.11 (`isFillable_maxTightIn_sdiff_singleton`) and Corollary 3.12 (`maxTightIn_restrict_insert_sdiff`, `IsFlameIn.insert_of_mem_inCut_maxTightIn`).
- `RespectingFlames.lean`: Section 4 flame path systems (`IsFlamePathSystem`, `IsFlame.exists_isFlamePathSystem`), $\mathcal{P}$-respecting sets (`IsPRespecting`, `IsPRespecting.isFlameIn`), union Observation 4.1 (`isFlameIn_sUnion_of_isPRespecting`), almost $\mathcal{P}$-respecting sets (`IsAlmostPRespecting`, `almostPRespecting_not_flame_witness`), and initial-ordinal helper `ordinal_type_eq_ord_of_card_lt`.
- `FiniteFlameExtension.lean`: Lemma 4.2 (`exists_finite_chain_isFlameIn_of_isAlmostPRespecting`).
- `CountableExtension.lean`: Countable case of Theorem 1.2 (`exists_wellOrder_isFlameIn_of_countable`) and Lemma 4.3 (`exists_nat_chain_isFlameIn_of_isPRespecting`).
- `MainTheorem.lean`: Theorem 1.1 (`exists_chain_isFlameIn_szeszler`), Theorem 1.2 (`exists_wellOrder_isFlameIn`), and finite/infinite non-star flame witnesses (`fin3Parallel_wellOrder_witness`, `natLadderGraph_wellOrder_witness`).
