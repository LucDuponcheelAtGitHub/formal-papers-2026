# Sparse Relaxed Broadcast Graphs (`arXiv:2607.07260`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre Fraigniaud and Hovhannes Harutyunyan, *Sparse Relaxed Broadcast
Graphs* (`arXiv:2607.07260`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero megatheorem or conjecture axioms.

**Scope summary:** All sound definitions and independent results of the paper — Definition 1.1,
Fact 1.3, the valid maximizer-ratio assertion of Lemma 2.1, Lemma 3.1, Theorem 1.4, Theorem 1.5,
the Section 2 core-plus-truncated-trees construction, and the Section 5 open-conjecture
definitions — are formalized in full. Because the first asymptotic assertion of **Lemma 2.1**
(`F(s) = (1 ± o(1)) φ^s`) is mathematically false (`F(s) = Θ(φ^s / √s)`, so `F(s) / φ^s → 0`),
this formalization commits an explicit disproof of that claim under standard Lean axioms, omits
the literal statements of **Theorem 1.2** and **Corollary 2.2** (which strictly depend on it),
and proves the sharp repaired Section 2 bounds yielded by the paper's construction under the true
asymptotics of `F(s)`.

## Source & Attribution

- **Title**: *Sparse Relaxed Broadcast Graphs*
- **Author(s)**: Pierre Fraigniaud, Hovhannes Harutyunyan
- **Copyright**: Copyright © 2026 Pierre Fraigniaud, Hovhannes Harutyunyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07260 (`arXiv:2607.07260v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2607_07260.Defs` | Telephone broadcast model (`BroadcastProtocol`, `informed`, `broadcastTime`), `B(n, τ)`, `h(n, τ)`, `cost(n)`, `α`, `β`, `f(s, m)`, `F(s)`, and Section 5 conjectures (`ConjectureOne`, `ConjectureTwo`). |
| `Papers.arxiv_2607_07260.BinomialTree` | Binomial trees `B_k`, truncated Binomial trees `B_k^{\le m}`, **Fact 1.3** (`fact_binomial_tree_properties`), converse broadcast-tree embedding, involution symmetry, and exact degree distribution. |
| `Papers.arxiv_2607_07260.Asymptotics` | Elementary Fibonacci upper bound `F(s) ≤ F_{s+1}`, disproof of `F(s) / φ^s → 1`, Stirling-based `Θ(φ^s / √s)` upper and lower bounds, `F(s) / φ^s → 0`, and maximizer ratio `m_s / s → β`. |
| `Papers.arxiv_2607_07260.LowerBound` | **Lemma 3.1** (`lemma_subtree_binomialTree_rootedLeaves`, `lemma_subtree_binomialTree_degOne_leaves`), degree-1 neighbor constraint (`degree_ge_of_adj_degOne_canBroadcast`), and **Theorem 1.4** (`lower_bound_one_relaxed_edges_explicit`, `lower_bound_one_relaxed_edges`, `lower_bound_one_relaxed_overhead`). |
| `Papers.arxiv_2607_07260.OneRelaxed` | Bottom-up layer pruning (`exists_pruned_binomialTree_set`), Grigni–Peleg baseline (`exists_grigni_peleg_graph`), 4-way `B_{k-2}` cross-wired construction (`exists_one_relaxed_sparse_large`), and **Theorem 1.5** (`exists_one_relaxed_sparse_graph`, `minBroadcastEdges_one_le`, `broadcastOverhead_one_le`). |
| `Papers.arxiv_2607_07260.GeneralConstruction` | Section 2 core graph `coreGraph` and parameterized construction `exists_core_truncated_graph`, repaired Section 2 bounds (`exists_sparse_relaxed_graph_repaired`, `minBroadcastCost_repaired_upper_bound`, `minBroadcastCost_le_n_log_add_O_n_log_log`), small-`n` counterexample (`not_exists_graph_three_broadcastTime_le`), and non-vacuity / sharpness witnesses (`exists_nondegenerate_subtree_B4_two_leaves`, `exists_nondegenerate_one_relaxed_witness`). |

## Source-to-Lean Map

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1.1 (`main.tex:157-159`) | `minBroadcastEdges`, `IsRelaxedMBG`, `broadcastOverhead`, `minBroadcastCost` | Formalized |
| Theorem 1.2 (`thm:upper-bound-general`, `main.tex:233-236`) | Omitted (repaired: `exists_sparse_relaxed_graph_repaired`; small-`n` note: `not_exists_graph_three_broadcastTime_le`) | Downstream of refuted Lemma 2.1 |
| Fact 1.3 (`basic-fact`, `main.tex:249-251`) | `fact_binomial_tree_properties` (+ `exists_rooted_embedding_binomialTree_of_canBroadcastFromIn`) | Formalized |
| Theorem 1.4 (`thm:lower-bound`, `main.tex:290-293`) | `lower_bound_one_relaxed_edges_explicit`, `lower_bound_one_relaxed_edges`, `lower_bound_one_relaxed_overhead` | Formalized |
| Theorem 1.5 (`thm:upper-bound-tau-1`, `main.tex:301-304`) | `exists_one_relaxed_sparse_graph`, `minBroadcastEdges_one_le`, `broadcastOverhead_one_le` | Formalized |
| Lemma 2.1 (`lem:technical-asymp-1`, `main.tex:383-395`) | Refuted part 1: `not_tendsto_maxTruncBinom_div_goldenRatio_pow_one`, `tendsto_maxTruncBinom_div_goldenRatio_pow_zero`; sharp rate: `maxTruncBinom_lower_bound`, `maxTruncBinom_upper_bound`; valid part 2: `tendsto_maxTruncBinom_argmax` | Part 1 refuted; Part 2 formalized |
| Corollary 2.2 (`cor:min-cost`, `main.tex:464-466`) | Omitted (repaired: `minBroadcastCost_repaired_upper_bound`, `minBroadcastCost_le_n_log_add_O_n_log_log`) | Downstream of refuted Lemma 2.1 |
| Lemma 3.1 (`lem-number-leaves-subtree-BT`, `main.tex:508-511`) | `lemma_subtree_binomialTree_rootedLeaves` (`k ≥ 1`), `lemma_subtree_binomialTree_degOne_leaves` (`k ≥ 2`) | Formalized |
| Conjecture 1 (`main.tex:682-684`) | `ConjectureOne` | Defined (`Prop`) |
| Conjecture 2 (`main.tex:688-690`) | `ConjectureTwo` | Defined (`Prop`) |

## Formalization Notes

1. **Lemma 2.1 (`lem:technical-asymp-1`, `main.tex:383-395`, `arXiv:2607.07260`) — asymptotic rate of `F(s)`:**
   The first assertion of Lemma 2.1 states that `F(s) = max_{0 ≤ m ≤ s} ∑_{i=0}^m C(s - m, i)` satisfies `F(s) = (1 ± o(1)) φ^s` as `s → +∞`. However, every term satisfies `f(s, m) ≤ ∑_{i=0}^s C(s - i, i) = F_{s+1}` (`Papers.arxiv_2607_07260.truncBinomCount_le_fib`, `Papers.arxiv_2607_07260.maxTruncBinom_le_fib`), which already bounds `F(s) / φ^s ≤ φ / √5 + o(1) ≈ 0.7236 < 1` (`Papers.arxiv_2607_07260.not_tendsto_maxTruncBinom_div_goldenRatio_pow_one`). More sharply, Stirling's formula around `m ≈ β s` gives `F(s) = Θ(φ^s / √s)` (`Papers.arxiv_2607_07260.maxTruncBinom_lower_bound`, `Papers.arxiv_2607_07260.maxTruncBinom_upper_bound`), so `F(s) / φ^s → 0` (`Papers.arxiv_2607_07260.tendsto_maxTruncBinom_div_goldenRatio_pow_zero`), while `F(s) ≥ 1` holds for all `s` (`Papers.arxiv_2607_07260.one_le_maxTruncBinom`). The second assertion of Lemma 2.1 — that every maximizer sequence satisfies `m_s / s → β = (√5 - 1) / (2 √5)` — is valid and proved in `Papers.arxiv_2607_07260.tendsto_maxTruncBinom_argmax`.

2. **Downstream impact on Theorem 1.2 (`thm:upper-bound-general`, `main.tex:233-236`) and Corollary 2.2 (`cor:min-cost`, `main.tex:464-466`, `arXiv:2607.07260`):**
   Substituting the true rate `F(s) = Θ(φ^s / √s)` into the Section 2 capacity inequality `2^{d-1} F(t - d) ≥ n` (`main.tex:407`) introduces an extra `1 / (2 (1 - log₂ φ)) · log₂ log₂ n` summand in `d`, yielding `n + O(n^{1 - ε / α} (log₂ n)^{1 / (2 (1 - log₂ φ))})` edges (`Papers.arxiv_2607_07260.exists_sparse_relaxed_graph_repaired`) rather than `n + O(n^{1 - ε / α})`. Likewise, optimizing the Section 2 parameters for `cost(n)` yields `cost(n) ≤ n log₂ n + α n log₂ log₂ n + ((1 + α) / 2) n log₂ log₂ log₂ n + O(n)` (`Papers.arxiv_2607_07260.minBroadcastCost_repaired_upper_bound`), which still establishes the `n log₂ n + O(n log log n)` upper bound stated in the Introduction (`main.tex:282`, formalized in `Papers.arxiv_2607_07260.minBroadcastCost_le_n_log_add_O_n_log_log`). Note also that Corollary 2.2 is phrased with `=` in `main.tex:465` even though `main.tex:486-490` remarks that the matching lower bound remains open. Because the literal statements of Theorem 1.2 and Corollary 2.2 depend strictly on the refuted first assertion of Lemma 2.1, they are omitted here.

3. **Small-`n` range in Theorem 1.2 (`main.tex:234`, `arXiv:2607.07260`):**
   Theorem 1.2 is stated for all `n ≥ 1`, whereas the broadcast time lower bound `⌈log₂ n⌉` can exceed `(1 + ε) log₂ n` for small `n` and small `ε ∈ (0, α)`. For instance, at `n = 3` and `ε = 1 / 10 ∈ (0, α)`, we have `(1 + 1 / 10) log₂ 3 < 2 = ⌈log₂ 3⌉`, so no 3-node graph achieves broadcast time at most `(1 + 1 / 10) log₂ 3` (`Papers.arxiv_2607_07260.not_exists_graph_three_broadcastTime_le`). The repaired bound `Papers.arxiv_2607_07260.exists_sparse_relaxed_graph_repaired` therefore quantifies over `n ≥ N` for an explicit threshold `N` depending on `ε` (matching `n ≥ n_ε` in `main.tex:420`).

## Proof and Implementation Notes

- **Lemma 3.1 (`lem-number-leaves-subtree-BT`, `main.tex:508-511`):**
  We formalize Lemma 3.1 both in terms of rooted (0-child) leaves for all `k ≥ 1` (`lemma_subtree_binomialTree_rootedLeaves`) and in terms of degree-1 vertices for all `k ≥ 2` (`lemma_subtree_binomialTree_degOne_leaves`), together with the tightness witness on `B_4` (`exists_nondegenerate_subtree_B4_two_leaves`, matching `main.tex:504, 536`).
- **Theorem 1.4 (`thm:lower-bound`, `main.tex:540-609`):**
  In Case 2 (`δ(G) = 1`), `lower_bound_one_relaxed_edges_explicit` counts the `2^{k - 1} - 1` remaining `B_k`-leaves `L' = L_0 \ {z}`, uses `deg_G(w) ≥ k` (`degree_ge_of_adj_degOne_canBroadcast`), and bounds `deg_{T_u}(w) ≤ deg_{B_k}(w)` for `w ≠ ∅` to obtain `9 · 2^k ≤ 8 |E(G)| + 8` for all `k ≥ 5` and `(9 / 8) 2^k - 3 ≤ |E(G)|` for all `k ≥ 1` (`lower_bound_one_relaxed_edges`).
- **Theorem 1.5 (`thm:upper-bound-tau-1`, `main.tex:638-655`):**
  In `exists_one_relaxed_sparse_large`, retaining the two cross-edges on the `B_k`-leaves `{0, k - 2}` and `{0, k - 2, k - 1}` yields at most `2 n - 4 k + 5` edges for `k ≥ 9` (`n > 256`), and combining with the Grigni–Peleg baseline (`exists_grigni_peleg_graph`) for `1 ≤ n ≤ 256` yields `|E(G)| ≤ 2 n - 4 log₂ n + 30` for all `n ≥ 1` (`exists_one_relaxed_sparse_graph`).
- **Source figures:**
  The five `\includegraphics` figure files referenced in `main.tex` are not present in the staged source archive; all mathematical definitions, constructions, and claims are self-contained in the TeX source.
