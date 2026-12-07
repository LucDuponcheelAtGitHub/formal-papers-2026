# Formalization of arXiv:2606.16956

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Radford Green, Cornell Holmes, and Mee Seong Im, *Multisymmetric polynomials on set-theoretic quiver representations* (`arXiv:2606.16956`).

## Formalization Notes

- **Formalized source**: Radford Green, Cornell Holmes, and Mee Seong Im, *Multisymmetric polynomials on set-theoretic quiver representations*, `arXiv:2606.16956` (submitted 2026-06-15; compiled source `main.tex` and companion TikZ figures `fig_00015.tex`, `fig_00016.tex`, `fig_00018.tex`, `fig_00019.tex`, `fig_00020.tex`, `fig_00021.tex`).

### Discrepancies

No mathematical discrepancies were found in the compiled source. Every definition, lemma, proposition, theorem, corollary, remark, worked example, and diagram witness in `arXiv:2606.16956` formalized faithfully as stated under standard Lean axioms.

## Source & Attribution

- **Title**: *Multisymmetric polynomials on set-theoretic quiver representations*
- **Author(s)**: Radford Green, Cornell Holmes, Mee Seong Im
- **Copyright**: Copyright © 2026 Radford Green, Cornell Holmes, Mee Seong Im (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16956 (`arXiv:2606.16956v1`); arXiv math.RT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2606.16956` (submitted 2026-06-15, `main.tex` and accompanying TikZ figures `fig_00015.tex`, `fig_00016.tex`, `fig_00018.tex`, `fig_00019.tex`, `fig_00020.tex`, `fig_00021.tex`).
- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, worked examples, and diagram witnesses across the Introduction and Sections 2–6.
- **Namespace**: All declarations live inside `Papers.arxiv_2606_16956` and are re-exported by `Papers/arxiv_2606_16956.lean`.

## Module Structure

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_16956/Graphs.lean` | Sections 2.1, 2.3; Fig. `fig_00018` | Directed multigraph subgraphs, edge-disjoint union, walks, acyclicity, successor closure, edge/vertex polynomial weights, target specialization, and poset chain API. |
| `Papers/arxiv_2606_16956/SourceFactorizable.lean` | Sections 2.2, 3; Figs. `fig_00016`, `fig_00019` | DAG assignments, source-factorizability, attaching weight matrix $M$, strictly upper-triangular matrix inversion/chains, Lemma `Expressing w(DUS) by w(BSTU)-Prop`, Theorem `thm_source_factorizable_matrix_enumerator`, Corollary `Hyperforest enumerator chain formulation-Prop`, in-forest example, and walk-length-2 counterexample. |
| `Papers/arxiv_2606_16956/QuiverReps.lean` | Section 2.4 | Quiver nonterminal assumptions (`IsSinkless`, `HasLongPaths`, cyclic-ancestor TFAE), adjacency matrix, set-valued representations, stabilization, $|U| - |S|$ length bound, transversals, and eventual constancy. |
| `Papers/arxiv_2606_16956/GraphEncoding.lean` | Section 2.5; Fig. `fig_00021` | Ambient graph $G(Q)$, subgraph encoding $G(W)$, representable sets $\mathcal{R}_U(T \to S)$, walk-path correspondence, and edge-/target-variable generating functions $P(\mathbf{x})$ and $P_U(\mathbf{x})$. |
| `Papers/arxiv_2606_16956/CardVectors.lean` | Sections 2.4–2.6; Fig. `fig_00020` | Cardinality vectors, multinomials, interval poset $[\mathbf{0}, \mathbf{\overline{V}}]$, elementary symmetric vector $\mathbf{e}_1(U)$, attaching cardinality matrix $N$, and 3-cycle examples. |
| `Papers/arxiv_2606_16956/RepresentableDAGs.lean` | Section 4.1 | Representable DAG assignment $\mathcal{D}$, Lemma `lem:representations_decompose`, Lemma `EC_is_source_factorizable`, source-factorizability of $\mathcal{D}$, and arrow-by-arrow weight factorization. |
| `Papers/arxiv_2606_16956/GeneratingFunctions.lean` | Sections 4.2, 4.3 | Edge- and target-variable matrix/chain enumerators for $w(\mathrm{EC}_S(U))$ and $P(\mathbf{x})$, product symmetric group $\mathfrak{S} = \prod_a \mathfrak{S}_a$ equivariance/invariance and orbit sums, recurrences, and factorization across successor-closed quiver partitions. |
| `Papers/arxiv_2606_16956/Cardinality.lean` | Intro Theorem; Section 4.4 | Evaluation at $1$, subset-chain to cardinality-vector-chain compression, Theorem `thm_cardinality_quiver`, Theorem `thm:EC_cardinality_matrix_enumerator` (and Introduction Theorem), and Remark `remark:card_recurrence`. |
| `Papers/arxiv_2606_16956/JordanQuiver.lean` | Section 5.1; Fig. `fig_00015` | $j$-loop Jordan quiver specializations, symmetric polynomial invariance, worked examples ($j = 2, V = [3]/[100]$; $j = 3, V = [5]$ with $|\mathrm{EC}| = 992{,}905$), and recovery of Liskovets' recurrence. |
| `Papers/arxiv_2606_16956/CyclicQuiver.lean` | Section 5.2 | $k$-cyclic quiver specialization, return-map equivalence for eventual constancy, target-variable recursion, and Section 5.2 Proposition giving the closed form of $P(\mathbf{x})$ in $\mathrm{Frac}(R_{\overline{V}})$. |
| `Papers/arxiv_2606_16956/PartitionAlgorithm.lean` | Section 6 | Transition-state partition algorithm on the $j$-loop Jordan quiver, successor states, bijection $\mathcal{M}(c) \simeq \mathcal{S}_I(c)$, recursive state weights $\mu_m$, and generating function identity. |

## Key Declarations

- **Weighted DAG enumeration (Section 3)**: `setWeight_sinkNonSinkSourceSet` (Lemma `Expressing w(DUS) by w(BSTU)-Prop`), `setWeight_sinkSet_eq_inv_one_sub` (Theorem `thm_source_factorizable_matrix_enumerator`), `setWeight_sinkSet_eq_sum_neg_one_pow_chainProd` (Corollary `Hyperforest enumerator chain formulation-Prop`).
- **Representable DAGs & generating functions (Sections 4.1–4.3)**: `stabilizingRepGraphsDecomposeEquiv` / `setWeight_stabilizingReps_eq_mul` (Lemma `lem:representations_decompose`), `attachingSetAt_repDAGAssignment_eq` / `isSourceFactorizable_repDAGAssignment` (Lemma `EC_is_source_factorizable`), `edgeGenFun_eq_sum_transversals_inv`, `targetGenFun_eq_inv`, `targetGenFun_eq_sum_chainProd`, `edgePermHom_edgeGenFun`, `vertexPermHom_targetGenFun`, `edgeGenFun_prod_of_finpartition`, `edgeGenFunOn_rec`, `targetGenFunOn_rec`.
- **Cardinality enumerators (Introduction & Section 4.4)**: `card_sinkSet_repDAGAssignment_eq_inv` / `card_sinkSet_repDAGAssignment_eq_sum_chain` (Theorem `thm_cardinality_quiver`), `card_eventuallyConstantReps_eq_inv` / `card_eventuallyConstantReps_eq_sum_chain` (Introduction Theorem and Theorem `thm:EC_cardinality_matrix_enumerator`), `ecCard_rec` / `card_eventuallyConstantReps_rec` (Remark `remark:card_recurrence`).
- **Jordan & cyclic quivers (Section 5)**: `isSymmetric_targetGenFun_jordan`, `targetGenFun_jordan_two_fin3`, `targetSpec_stabilizingReps_jordan_fin100`, `card_eventuallyConstantReps_jordan_eq_inv`, `card_eventuallyConstantReps_jordan_three_fin5`, `liskovets_recurrence_eq`, `CyclicQuiver.isEventuallyConstant_cyclic_iff`, `CyclicQuiver.targetGenFun_cyclic_eq` (Section 5.2 Proposition).
- **Partition algorithm (Section 6)**: `seqTransition_terminal_iff_isEventuallyConstant`, `fixingRepsEquivInitialTransitions`, `stateWeight_eq_sum_seqTransition`, `sum_terminal_stateWeight`, `targetGenFun_jordan_eq_sum_stateWeight`.

## Building

```bash
lake build
```
