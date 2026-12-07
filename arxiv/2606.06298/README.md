# On the Maximum Number of Edges of $k$-Cacti (`arXiv:2606.06298v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, theorems, and corollaries of Yuanqiu Huang and Licheng Zhang, *On the maximum number of edges of $k$-cacti* (`arXiv:2606.06298v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Yuanqiu Huang and Licheng Zhang, *On the maximum number of edges of $k$-cacti* (`arXiv:2606.06298v2`, 2026)

### 1. Explicit $r \ge 3$ Hypothesis in Lemma 3.3 and Lemma 3.4

- **Source location**: `The_density_of_k-cacti_hz.tex:875-881` (Lemma 3.3) and `The_density_of_k-cacti_hz.tex:895-901` (Lemma 3.4), Section 3.2 (`arXiv:2606.06298v2`).
- **Note**:
  - Lemma 3.3 (`The_density_of_k-cacti_hz.tex:875-881`) states without a lower bound on $r$: *"If a graph $G$ contains $K_r$ as a minor, then some edge of $G$ is contained in at least $\lfloor e(r - 2)!\rfloor - 1$ cycles."* Its proof immediately invokes Lemma 1.5 (`The_density_of_k-cacti_hz.tex:338-343`), which explicitly assumes $r \ge 3$.
  - Lemma 3.4 (`The_density_of_k-cacti_hz.tex:895-901`) similarly states without $r \ge 3$: *"Let $G$ be a $k$-cactus. If $\lfloor e(r - 2)!\rfloor - 1 > k$, then $G$ contains no $K_r$-minor."*
  - At $r = 2$ and $k = 0$, the complete graph $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) is a finite simple $0$-cactus (since it is acyclic, every edge lies in $0$ cycles) and contains $K_2$ as a minor, while
    $$\lfloor e(2 - 2)!\rfloor - 1 = \lfloor e \rfloor - 1 = 2 - 1 = 1 > 0.$$
    Thus no edge of $K_2$ lies in at least $\lfloor e(2 - 2)!\rfloor - 1 = 1$ cycles, and $K_2$ does contain a $K_2$-minor despite $\lfloor e(2 - 2)!\rfloor - 1 > 0$. (For $r \in \{0, 1\}$, the factorial $(r - 2)!$ is not defined on natural numbers.)
  - Theorem 1.1 (`The_density_of_k-cacti_hz.tex:144-154`) and all subsequent results in the paper are unaffected because $R(k) = \min\{r \ge 3 : \lfloor e(r - 2)!\rfloor - 1 > k\}$ explicitly restricts to $r \ge 3$.
- **Counterexample (`r = 2`, `k = 0`)**:
  `Papers.arxiv_2606_06298.counterexample_lem_minor_cycle_r_two` in `Papers/arxiv_2606_06298/MainBounds.lean` verifies on `⊤ : SimpleGraph (Fin 2)` that:
  1. `(⊤ : SimpleGraph (Fin 2)).HasCliqueMinor 2`,
  2. `IsKCactus (⊤ : SimpleGraph (Fin 2)) 0`,
  3. `(0 : ℤ) < ⌊Real.exp 1 * ((2 - 2).factorial : ℝ)⌋ - 1`, and
  4. `¬ ∃ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet, ⌊Real.exp 1 * ((2 - 2).factorial : ℝ)⌋ - 1 ≤ (SimpleGraph.edgeCycleCount (⊤ : SimpleGraph (Fin 2)) e : ℤ)`.
- **Amended statements formalized**:
  `Papers.arxiv_2606_06298.exists_edge_floor_exp_factorial_le_edgeCycleCount` and `Papers.arxiv_2606_06298.not_hasCliqueMinor_of_isKCactus` in `Papers/arxiv_2606_06298/MainBounds.lean` include the explicit hypothesis `hr : 3 ≤ r`.

### 2. Explicit Nonempty-Graph Convention in Proposition 2.2

- **Source location**: `The_density_of_k-cacti_hz.tex:561-568` (Section 2, Proposition 2.2) and `The_density_of_k-cacti_hz.tex:101-104` (`arXiv:2606.06298v2`).
- **Note**:
  - Proposition 2.2 states that every $n$-vertex $k$-cactus $G$ satisfies $|E(G)| \le \frac{3 + \sqrt{1 + 8k}}{4}(n - 1)$, following the standard graph-theoretic convention (matching the $n - 1$ and $\lfloor 3(n - 1)/2 \rfloor$ bounds for forests and cacti cited at `The_density_of_k-cacti_hz.tex:101-104`) that graphs are nonempty ($n \ge 1$). For the empty graph ($n = 0$), $|E(G)| = 0$ whereas the right-hand side is $-\frac{3 + \sqrt{1 + 8k}}{4} < 0$.
- **Clarified statements formalized**:
  `Papers.arxiv_2606_06298.ncard_edgeSet_le_sqrt_bound` and `Papers.arxiv_2606_06298.card_edgeFinset_le_sqrt_bound` in `Papers/arxiv_2606_06298/BlockBound.lean` include the explicit `[Nonempty V]` typeclass hypothesis.

## Source & Attribution

- **Title**: *On the maximum number of edges of $k$-cacti*
- **Author(s)**: Yuanqiu Huang, Licheng Zhang
- **Copyright**: Copyright © 2026 Yuanqiu Huang, Licheng Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2606.06298 (`arXiv:2606.06298v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

- **Axiomatic foundation**: Every declaration in `Papers.arxiv_2606_06298` and its supporting `PaperLib` modules (`PaperLib.Combinatorics.SimpleGraph.BiconnectedCycles` and `PaperLib.Combinatorics.ExtremalGraphTheory.KostochkaThomason`) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero unproved conjecture hypotheses.
- **Cited background results proved from scratch**:
  - **Kostochka–Thomason clique-minor density theorem** (Lemma 1.4): proved under standard Lean axioms in `PaperLib/Combinatorics/ExtremalGraphTheory/KostochkaThomason.lean` (`SimpleGraph.kostochka_thomason`, `SimpleGraph.kostochka_thomason_all`, `SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt`).
  - **Open-ear cycle bound for $2$-connected $k$-cacti** (Lemma 2.1): proved under standard Lean axioms via open ear decompositions in `PaperLib/Combinatorics/SimpleGraph/BiconnectedCycles.lean` (`SimpleGraph.IsBiconnected.card_edgeFinset_le_of_forall_edgeCycleCount_le`).
  - **Minor-model equivalence** (Lemma 1.3): bridged directly to `SimpleGraph.isMinor_iff_isStepMinor` from `PaperLib/Combinatorics/GraphMinor/Contraction.lean`.
- **Open problem in Section 4**: Problem 4.3 (`The_density_of_k-cacti_hz.tex:1313-1322`, whether every $n$-vertex $k$-cactus satisfies $|E(G)| = O((\log k / \log \log k)\, n)$) is a concluding open question posed by the authors and is not assumed anywhere.
- **Formalization notes**: In Section 3.2, Lemma 3.3 and Lemma 3.4 invoke Lemma 1.5 ($r \ge 3$) without repeating the hypothesis $r \ge 3$; both are formalized with `3 ≤ r` alongside a verified counterexample at $r = 2$, $k = 0$ on $K_2$ (`counterexample_lem_minor_cycle_r_two`). In Section 2, Proposition 2.2 is formalized with an explicit `[Nonempty V]` hypothesis making standard $n \ge 1$ nonemptiness explicit. See `## Formalization Notes` for details.

## Section-to-Module Mapping

| Paper Section & Results | Module | Key Declarations (`namespace Papers.arxiv_2606_06298`) |
|:--- |:--- |:--- |
| §1 Introduction (`IsKCactus`, $k = 0, 1$, $R(k)$) & §1.1 Preliminaries (Lemma 1.3) | `Papers/arxiv_2606_06298/Defs.lean` | `IsKCactus`, `isKCactus_zero_iff_isAcyclic`, `isKCactus_one_iff_isCactus`, `minorThreshold`, `three_le_minorThreshold`, `lt_floor_exp_mul_factorial_sub_one`, `isStepMinor_iff_isMinor` |
| §1.1 Preliminaries (Lemma 1.5, Observation 1.6, Lemma 1.7) | `Papers/arxiv_2606_06298/CyclesAndCalculus.lean` | `edgeCycleCount_completeGraph`, `isKCactus_completeGraph_iff`, `log_factorial_ge`, `minorThreshold_le_ceil_three_log_div_log_log`, `minorThreshold_isBigO` |
| §2 Block-decomposition bound (Lemma 2.1, Proposition 2.2, Claims 2.3–2.4) | `Papers/arxiv_2606_06298/BlockBound.lean` | `card_edgeFinset_le_of_isBiconnected`, `card_edgeFinset_induce_block_le_min`, `blockThresholdRoot`, `card_edgeFinset_induce_block_le_secant`, `ncard_edgeSet_eq_sum_blocks`, `sum_ncard_blocks_sub_one_eq`, `card_edgeFinset_le_sqrt_bound` |
| §3.1 Minor-closedness of $k$-cacti (Proposition 3.1, Figure 1, Theorem 3.2) | `Papers/arxiv_2606_06298/MinorClosed.lean` | `repEdge`, `liftCycle`, `repEdge_mem_edges_liftCycle_iff`, `liftCycle_injective`, `exists_edge_edgeCycleCount_le_of_isMinorModel`, `exists_edge_edgeCycleCount_le_of_isMinor`, `IsKCactus.of_isMinor`, `isMinorClosedPred_isKCactus`, `isMinorClosed_isKCactus` |
| §1, §1.1 & §3.2 Main upper bounds (Lemma 1.4, Lemma 3.3, Lemma 3.4, Theorem 1.1, Corollary 1.2) & §4 Windmill lower bounds (Lemma 4.1, Proposition 4.2) | `Papers/arxiv_2606_06298/MainBounds.lean` | `exists_kostochka_thomason_const`, `exists_edge_floor_exp_factorial_le_edgeCycleCount`, `counterexample_lem_minor_cycle_r_two`, `not_hasCliqueMinor_of_isKCactus`, `not_hasCliqueMinor_minorThreshold`, `card_edgeFinset_le_kostochkaThomasonConst_mul_minorThreshold`, `exists_const_card_edgeFinset_le_minorThreshold`, `exists_const_card_edgeFinset_le_log_div_sqrt_log_log`, `card_edgeFinset_isBigO_of_isKCactus`, `windmillGraph`, `isKCactus_windmillGraph`, `infinitely_many_exists_isKCactus_card_edges_eq`, `infinitely_many_isKCactus_card_edges_ge_one_sixteenth`, `exists_const_infinitely_many_isKCactus_card_edges_ge` |
