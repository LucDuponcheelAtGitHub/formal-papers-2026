# Vizing's Theorem for Signed Multigraphs (`arXiv:2609.33108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Vizing's theorem for signed multigraphs*
- **Author(s)**: You Lu, Jingru Zhao, Li Zhang
- **Copyright**: Copyright © 2026 You Lu, Jingru Zhao, Li Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.33108v1 (`arXiv:2609.33108`, version `v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory (`Papers/arxiv_2609_33108/`) contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of `20260927-ec-multigraphs.tex` (`arXiv:2609.33108v1`), isolated inside `namespace Papers.arxiv_2609_33108` and verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

All graph, walk, matching, line-graph, and signed-graph carriers reuse canonical upstream types:
- `Graph α β`, `Graph.IsLink`, `Graph.Inc`, `Graph.Loopless`, `Graph.Simple`, `Graph.deleteEdges`, `Graph.induce`, `Graph.incidenceCount` (`Mathlib.Combinatorics.Graph.*`)
- `Graph.Walk`, `Graph.Walk.IsTrail` (`TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic`)
- `Graph.IsMatching` (`TauCeti.Combinatorics.Graph.Matching.Basic`) and `Graph.EdgeColoring` (`TauCeti.Combinatorics.Graph.LineGraph`)
- `SignedGraph α β`, `Graph.Sign` (`PaperLib.Combinatorics.SignedGraph.Basic`)
- `Graph.maxIncidenceCount`, `Graph.maxMultiplicity`, `Graph.edgeMultiplicity` (`PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable`)

## Module Architecture & Source Correspondence

| Module | Source Section / Results | Formalized Content |
|:--- |:--- |:--- |
| `Basic.lean` | §1, §2, §4 | Symmetric color palette `colorSet k` ($M_k$), `IsSignedEdgeColoring`, `IsZeroFreeSignedEdgeColoring`, single-edge and zero-colored matching extensions, `chromaticIndex`, `maxIncidenceCount_le_chromaticIndex`, `presentColors`, `missingColors`, `maxDegreeVertices`, `IsIndependentVertexSet`, and `ceilEvenBound` ($q(G)$). |
| `KempeChain.lean` | §2.1 (Eq. (1), Definition 2.1, Lemma 2.2) | Signed Kempe color permutation `kempePerm`, alternating walks `IsKempeWalk`, maximal $(a,b)$-Kempe chains `IsMaximalKempeChain`, existence and trail uniqueness (`exists_kempeChain`, `kempeChain_unique`), `swapOnWalk`, zero-free preservation, and present/missing color updates at endpoints and interior vertices. |
| `SignedFan.lean` | §2.2 (Eq. (2), Definition 2.3, Lemma 2.4) | Neighborhood missing-color condition `AssignmentCondition` (Eq. (2)), parallel-edge color assignments `IsFanColorAssignment`, `fanReturnColor` ($r_c(e) = -\sigma(e)c(e)$), maximal signed fans `SignedFan`, shifted colorings `fanShift` ($\gamma_t$), pairwise distinctness of $r_c(e_0), \dots, r_c(e_{s-1})$, unique index $0 \le \ell < s$ with $r_c(e_\ell) = r_c(e_s)$, and missing-color formulas at $u$ and $v_i$. |
| `WalkTransfer.lean` | §2.1–§3 | Walk segment transfer across subgraphs (`transferWalk`, `transferWalkDeleteEdges`), prefix/middle Kempe walk decomposition, `isMaximalKempeChain_of_next_missing`, and `signedFan_kempeChain_at_hinge`. |
| `ExtensionLemmaOneClaims.lean` | §3 (Claims 1–3) | Helper claims for Lemma 3.1: distinct magnitudes $|a| \neq |b|$ and $\ell \in [1, s-1]$ (`le1_distinct_magnitudes`, Claim 1), existence of a later fan edge $e_j$ with $\ell < j < s$ on $T$ (`le1_exists_later_edge`, Claim 2), and refutation of traversal order `(a)` (`le1_not_form_a`, Claim 3). |
| `ExtensionLemmaOne.lean` | §3 (Lemma 3.1) | Refutation of traversal order `(b)` by swapping the prefix segment $P$ in $\gamma_j$ and $\gamma_0$ to obtain $\gamma_j'$ and $\eta$ and analyzing the secondary Kempe chain $S$ (Eqs. (3)–(4), `le1_form_b_contradiction`), and `extension_lemma_one` (Lemma 3.1: extending when missing colors $a$ at $u$ and $d$ at $v_0$ share an absolute value $|a| = |d|$). |
| `ExtensionLemmaTwo.lean` | §3 (Claim 4, Lemma 3.2, Corollary 3.3) | Direction and half-edge color of the first fan edge $e_j$ on $T$ (`le2_first_edge_direction`, Claim 4), `extension_lemma_two` (Lemma 3.2: producing a configuration with $|a'| = |d'|$ via the segment $Q$ at $t = \min\{j, \ell\}$), and `extension_corollary` (Corollary 3.3 under local degree bounds Eq. (5)). |
| `MainTheorem.lean` | §1, §4 (Theorem 1.1, Theorem 1.2, Lemmas 4.1–4.2) | `maxMultiplicity_eq_sSup_ne`, `even_bound_coloring` (Lemma 4.1), `independent_maxDegree_coloring` (Lemma 4.2), `vizing_signed_multigraph` (Theorem 1.2: $\chi'(\Sigma) \le \Delta(G) + \mu(G)$), `behr_signed_simple_graph` ($\chi'(\Sigma) \le \Delta(G) + 1$ for simple signed graphs), `exists_isSignedEdgeColoring_iff_nonempty_edgeColoring_of_all_neg`, and `all_neg_vizing_multigraph` (Theorem 1.1). |
| `Sharpness.lean` | §1 (Theorem 1.1, Theorem 1.2) | `chromaticIndex_allNeg_eq_chromaticNumber_lineGraph`, the mixed-sign $K_5^{(m)}$ sharpness family `k5MultiSigned m` ($m \ge 1$, 1 positive and $10m-1$ negative edges, $\Delta = 4m$, $\mu = m$) with exact equality `chromaticIndex_k5MultiSigned` ($\chi' = 5m$) and `k5MultiSigned_pos_and_neg`, and concrete parallel-edge non-vacuity witnesses `witness_independent_maxDegree_coloring` and `witness_extension_lemmas`. |
