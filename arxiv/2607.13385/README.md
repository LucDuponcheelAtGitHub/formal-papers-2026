# Further Thoughts on Dimensions of Posets (`arXiv:2607.13385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George M. Bergman's paper *"Further thoughts on dimensions of posets"* (`arXiv:2607.13385v1`, 2026-07-15).

## Formalization Notes

Paper: George M. Bergman, *"Further thoughts on dimensions of posets"*, `arXiv:2607.13385v1` (`re_poset_dim.tex`, dated 2026-07-15).

### 1. Typographical Slip in Inline Dimension Equality (Section 3, `re_poset_dim.tex` line 302)

- **Source location (`arXiv:2607.13385v1`)**: Section 3, `re_poset_dim.tex` lines 300–305, citing `(1.6)` of G. M. Bergman, *"Some frustrating questions on dimensions of products of posets"*, Discrete Mathematics **349** (2026), no. 6, 115002 (`arXiv:2312.12615`).
- **Note**: Setting $P = \mathbf{2} \times \mathbf{2}$ and $Q = S_n$ ($n > 2$), line 302 writes
  $$\dim(P \times Q) = \dim(P) = n.$$
  Here the middle expression $\dim(P)$ is a typographical slip for $\dim(Q)$: for the finite nonempty posets $P = \mathbf{2} \times \mathbf{2}$ and $Q = S_n$ with $n > 2$, one has $\dim(P) = 2 \neq n$, whereas $\dim(Q) = \dim(S_n) = n$ and $\dim(P \times Q) = \dim(Q) = n$ (matching `(1.6)` of `arXiv:2312.12615`). Two lines later (`re_poset_dim.tex` line 305), the text uses the intended values $\dim(P) = 2$ and $\dim(Q) = n$ to compute $\dim(P \times Q_+^+) = \dim(P) + \dim(Q) = n + 2 \not\le n + 1$, so the refutation of $\dim(P \times Q_+^+) \le \dim(P \times Q) + 1$ and all conclusions of the paper are unaffected.
- **Lean counterexample on the paper's carriers**: `Order.posetDim_fin_two_sq_ne_of_three_le` in `Papers/arxiv_2607_13385/TopBottomProducts.lean` proves that for every integer $n \ge 3$, the finite nonempty poset $P = \mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ satisfies `posetDim (Fin 2 × Fin 2) ≠ n` (since `posetDim (Fin 2 × Fin 2) = 2`).
- **Formalized statement**: `Order.posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right` in `Papers/arxiv_2607_13385/TopBottomProducts.lean` proves that for every $n \ge 3$,
  $$\dim\bigl((\mathbf{2} \times \mathbf{2}) \times S_n\bigr) = \dim(S_n) = n,$$
  from which `Order.not_posetDim_fin_two_sq_prod_withBot_withTop_standardExample_le` and `Order.not_forall_posetDim_prod_withBot_withTop_le_succ` establish $\dim(P \times Q_+^+) \not\le \dim(P \times Q) + 1$.

### Notation Note on Open Question (4.4)

In Section 4, display `(4.4)` (`\eqref{q.P0xP1=Q0xQ1?}`, `re_poset_dim.tex` lines 537–544) introduces connected posets $P_0, P_1, P'_0, P'_1$ satisfying $P_0 \sqcup P_1 \approx P'_0 \sqcup P'_1$ in the hypothesis and writes $Q_0, Q_1$ in place of $P'_0, P'_1$ in the conclusion (`Must we have either $P_0 \approx Q_0$ and $P_1 \approx Q_1$, or $P_0 \approx Q_1$ and $P_1 \approx Q_0$?`). Because this display is an open question rather than a theorem claim, `Order.TwoPieceDecompositionUniqueQuestion` in `Papers/arxiv_2607_13385/DimensionBehavior.lean` binds the four connected posets consistently as `P₀`, `P₁`, `P'₀`, `P'₁`.

## Source & Attribution

- **Title**: Further thoughts on dimensions of posets
- **Author**: George M. Bergman (Department of Mathematics, University of California, Berkeley)
- **Copyright**: Copyright © 2026 George M. Bergman, retained under Creative Commons Attribution 4.0 International (`CC BY 4.0`).
- **Source**: [https://arxiv.org/abs/2607.13385](https://arxiv.org/abs/2607.13385), formalized from `arXiv:2607.13385v1` (`math.CO`, 2026-07-15; `re_poset_dim.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical license deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_13385.lean` and `Papers/arxiv_2607_13385/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2607.13385v1`, translating the mathematical definitions, open questions, propositions, lemmas, corollaries, examples, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, George M. Bergman is implied.

## Mathematical Scope

Every definition, foundational prerequisite cited from the order-dimension literature, proved proposition, lemma, corollary, and counterexample in `arXiv:2607.13385v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Open conjectures and questions as `Prop` predicates**: Unresolved questions from the paper and from Bergman's earlier paper (`arXiv:2312.12615`, *Discrete Mathematics* **349** (2026), no. 6, 115002) are formalized strictly as `Prop` definitions. Every theorem establishing an implication among open questions (such as Proposition 2.2) takes the relevant open question explicitly as an antecedent hypothesis and is proved under standard Lean axioms.
- **Formalization notes**: One minor typographical slip in an inline calculation in Section 3 (`re_poset_dim.tex` line 302) is recorded with a compiling counterexample and amended statement in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`re_poset_dim.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1 Background | `PaperLib/Order/Dimension/Basic.lean`, `PaperLib/Order/Dimension/LexSum.lean`, `Papers/arxiv_2607_13385/TopBottomProducts.lean` | `Order.HasChainProductEmbedding`, `Order.IsRealizer`, `Order.posetDim`, `Order.orderDim`, `Order.orderDim_eq_iSup_finset`, `Order.IsConnectedPoset`, `Order.posetDim_pos_iff_one_lt_natCard` |
| §2 Products of posets with added tops and bottoms | `PaperLib/Order/Dimension/LexSum.lean`, `PaperLib/Order/Dimension/Product.lean`, `PaperLib/Order/Dimension/Conjectures.lean`, `Papers/arxiv_2607_13385/TopBottomProducts.lean` | `OrderIso.withBotWithTop`, `Order.posetDim_withTop_of_nontrivial`, `Order.posetDim_withBot_of_nontrivial`, `Order.posetDim_prod_of_boundedOrder`, `Order.PosetProductDimConjecture`, `Order.SameBoundProductDimConjecture`, `Order.OppositeBoundProductDimConjecture`, `Order.TopTopProductDimQuestion`, `Order.BotTopProductDimQuestion`, `Order.posetProductDimConjecture_of_topTop_or_botTop`, `Order.sameBoundProductDimConjecture_of_topTop`, `Order.oppositeBoundProductDimConjecture_of_botTop` |
| §3 Some observations on the above result | `PaperLib/Order/Dimension/Product.lean`, `Papers/arxiv_2607_13385/TopBottomProducts.lean` | `Order.StandardExample`, `Order.posetDim_fin_two_sq_prod_standardExample_eq_posetDim_right`, `Order.not_forall_posetDim_prod_withBot_withTop_le_succ`, `Order.withTopProdUpper`, `Order.exists_incomparable_withTopProdUpper_interior`, `Order.max_posetDim_standardExampleLower_upper_lt`, `Order.SingleTopProductDimQuestion`, `Order.posetDim_add_sub_four_mul_le_of_singleTop`, `Order.posetProductDimConjecture_of_connectedTopTop`, `Order.posetProductDimConjecture_of_connectedBotTop` |
| §4 Classifying posets by dimension behavior | `PaperLib/Order/Dimension/Product.lean`, `PaperLib/Order/Dimension/Conjectures.lean`, `Papers/arxiv_2607_13385/DimensionBehavior.lean` | `Order.posetAbsorbency`, `Order.DimBehaviorLE`, `Order.DimBehaviorEquiv`, `Order.IsIncomparablePartition`, `Order.posetDim_sigma_prod_of_two_le`, `Order.posetDim_prod_of_incomparablePartition`, `Order.IsDimBehaviorMaximal`, `Order.dimBehaviorEquiv_sigma_of_maximal`, `Order.dimBehaviorLE_sigma_of_maximal`, `Order.PaddedPoset`, `Order.sharpness_two_le_posetDim_sigma_of_maximal`, `Order.EqualDimAbsorbencyEquivQuestion`, `Order.ConnectedDimBehaviorEquivIsoQuestion`, `Order.not_equalDimAbsorbency_and_connectedIso`, `Order.TwoPieceDecompositionUniqueQuestion`, `Order.ConnectedEquivTwoPieceQuestion` |
| Paper umbrella | `Papers/arxiv_2607_13385.lean` | Re-exports `PaperLib.Order.Dimension`, `Papers.arxiv_2607_13385.TopBottomProducts`, and `Papers.arxiv_2607_13385.DimensionBehavior` |

## Verification

From the repository root:

```bash
lake build --no-ansi -q PaperLib.Order.Dimension 'Papers.arxiv_2607_13385'
lake exe runLinter --no-build PaperLib.Order.Dimension 'Papers.arxiv_2607_13385'
lake exe axioms --module 'Papers.arxiv_2607_13385'
```
