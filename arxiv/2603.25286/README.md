# Formalization of *Negative Avoiding Sequences* (`arXiv:2603.25286v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the combinatorics paper *Negative Avoiding Sequences* by Chris J Mitchell and Peter R Wild (`arXiv:2603.25286v2`), exported via `Papers/arxiv-2603.25286.lean` inside `namespace Papers.arxiv_2603_25286`.

## Formalization Notes

Source formalized: Chris J Mitchell and Peter R Wild, *Negative Avoiding Sequences*, `arXiv:2603.25286v2` (`NAS_combined_260423_w_bbl.tex`, dated 23 April 2026).

All main theorems of the paper hold as stated under standard Lean axioms. Below we record three mathematical statement discrepancies and residual prose typos encountered during formalization, together with their verified counterexamples and the statements proved in `namespace Papers.arxiv_2603_25286`.

---

### 1. Section 7, Lifted Self-Negative Circuits $\mathbf{b}_x$ ($\mathbf{a}_x$) for Even $k$ (`NAS_combined_260423_w_bbl.tex`, Section 7)

- **Compiled statement**: Let $\mathbf{a} = [a_0, a_1, \dots, a_m]$ be an Eulerian circuit in $T_k(n - 1)$, where $m = 2^n - 1$ when $k$ is even (and $m = n - 1$, $a_i = 0$ for odd $k$, with $i = 0, 1, \dots, k - 1$ printed as a typo for the single-symbol period $1$). In `arXiv:2603.25286v2` (`NAS_combined_260423_w_bbl.tex`), the lifted circuits partitioning $D^{-1}(\mathbf{a})$ in $B_k(n)$ for even $k$ are written using cumulative sums
  $$\mathbf{b}_x = [x + b_0, x + b_1, \dots, x + b_{2^n - 2}, x] \quad \Bigl(b_i = \sum_{j=0}^i a_j,\; x \in \mathbb{Z}_k\Bigr),$$
  correcting the v1 pointwise-shift formula $\mathbf{a}_x = [x + a_0, \dots, x + a_{2^n - 1}]$. However, the surrounding Section 7 prose in `v2` still retains three residual typos:
  1. It refers to the lifted circuits as $\mathbf{a}_x$ (rather than $\mathbf{b}_x$) when defining $Z_k(n)$ and in the proof of Theorem 7.2.
  2. It writes $D^{-1}(W_k(n))$ twice in place of $D^{-1}(W_k(n - 1))$.
  3. At the end of the proof of Theorem 7.2, it writes $\frac{k^{n+1} - \delta^n}{2}$ once in prose for $\frac{k^{n+1} - \delta^{n+1}}{2}$ (the exact value derived earlier in the same proof).
- **V1 pointwise-shift counterexample**: Because the Lempel homomorphism $D : \mathbb{Z}_k^{n+1} \to \mathbb{Z}_k^n$ maps $(b_0, \dots, b_n)$ to $(b_1 - b_0, \dots, b_n - b_{n-1})$, a sequence $\mathbf{b}$ whose $(n + 1)$-windows map under $D$ to the $n$-windows of $\mathbf{a}$ must satisfy $b_{i+1} - b_i = a_i$ rather than $b_i = x + a_i$. For completeness, the formalization retains the verified counterexample for the v1 pointwise shift $s_i = x + a_i$ (`literalShiftedSeq a x`) at $k = 4, n = 3$, showing that for *every* Eulerian $3$-window sequence $\mathbf{a}$ of period $2^3 = 8$ in $T_4(2)$:
  1. $(1, 1, 1, 1) \in D^{-1}(\mathrm{selfNegativeSet}(4, 3))$ does not occur in $[x + a_0, \dots, x + a_7]$ for any $x \in \mathbb{Z}_4$ (`Papers.arxiv_2603_25286.literalShiftedEdges_four_three_not_partition`).
  2. The $x = 1$ shift ($0 < 1 < 4/2$) contains both $(1, 1, 1, 3)$ and $(3, 3, 3, 1) = -(1, 1, 1, 3)$ (`Papers.arxiv_2603_25286.literalShiftedEdges_four_three_contains_neg_pair`), so the literal v1 subgraph $Z_4(3)$ is not antinegative (`Papers.arxiv_2603_25286.literal_evenOrderSubgraph_four_three_not_isAntinegative` and unconditional `Papers.arxiv_2603_25286.literal_evenOrderSubgraph_four_three_canonical_not_isAntinegative` in `Papers/arxiv-2603.25286/EvenOrder.lean`).
- **Formalization**: The formalization defines the lifted sequences by cumulative sums $b_i = x + \sum_{j < i} a_j$ (`Papers.arxiv_2603_25286.liftedSelfNegSeq` in `Papers/arxiv-2603.25286/EvenOrderSubgraph.lean`), matching the corrected `v2` formula $\mathbf{b}_x$ up to indexing convention. Since the sum of $\mathbf{a}$ over one period $2^n$ vanishes in $\mathbb{Z}_k$ (`Papers.arxiv_2603_25286.sum_selfNegCircuitSeq_eq_zero`), `liftedSelfNegSeq k n x` is periodic of period $\delta^n$, satisfies $D(\mathbf{b}_{n+1}(i)) = \mathbf{a}_n(i)$, partitions $D^{-1}(\mathrm{selfNegativeSet}(k, n))$ across $x \in \mathbb{Z}_k$ (`Papers.arxiv_2603_25286.preimage_selfNegativeSet_eq_iUnion_liftedSelfNegEdges`), satisfies $-E(\mathbf{b}_x) = E(\mathbf{b}_{-x})$ (`Papers.arxiv_2603_25286.neg_image_liftedSelfNegEdges`), and makes $Z_k(n)$ (`Papers.arxiv_2603_25286.evenOrderSubgraph`, adjoining $E(\mathbf{b}_x)$ for $0 < x < k/2$ to $D^{-1}(W_k(n - 1))$) an antinegative Eulerian subgraph of $B_k(n)$ of edge count $\mathrm{nasBound}(k, n + 1) = (k^{n+1} - \delta^{n+1})/2$, proving Theorem 7.2 (`Papers.arxiv_2603_25286.exists_maximal_NAS_succ_of_odd`).

---

### 2. Section 5.3, Count of Pseudoweight-$6$ Ternary $4$-Tuples in Example 5.3 (`NAS_combined_260423_w_bbl.tex`, Section 5.3)

- **Compiled statement**: In the proof of Example 5.3 ($k = 3, n = 4$), line 593 states that a maximal $\mathcal{NAS}_3(4)$ of period $40$ containing only $4$-tuples of pseudoweight at most $6$ *"must contain all 31 4-tuples of pseudoweight less than 6, and half the 18 4-tuples with pseudoweight exactly 6."*
- **Discrepancy and counterexample**: Because $3^4 = 81$ and complementary symmetry pairs the $31$ tuples of pseudoweight $< 6$ with $31$ tuples of pseudoweight $> 6$, there are $81 - 62 = 19$ ternary $4$-tuples of pseudoweight equal to $6$, verified by `Papers.arxiv_2603_25286.ncard_halfPseudoWeightSet_three_four : (halfPseudoWeightSet 3 4).ncard = 19` in `Papers/arxiv-2603.25286/OddOrder.lean`.
- **Formalization**: Excluding the self-negative tuple $(0, 0, 0, 0)$ (which has pseudoweight $4 \cdot (3/2) = 6$ and cannot appear in any $\mathcal{NAS}_3(4)$) leaves $18$ *non-self-negative* ternary $4$-tuples of pseudoweight $6$ (`Papers.arxiv_2603_25286.ncard_halfPseudoWeightSet_sdiff_selfNegative_three_four : (halfPseudoWeightSet 3 4 \ selfNegativeSet 3 4).ncard = 18`), half of which ($9$, added to $31$) gives $40$. The impossibility result of Example 5.3 itself holds unconditionally (`Papers.arxiv_2603_25286.not_exists_maximal_NAS_three_four_pseudoWeight_le_six`).

---

### 3. Section 8, Fixed-Point Period Bound for General Pair-Selecting Permutations (`NAS_combined_260423_w_bbl.tex`, Section 8)

- **Compiled statement**: For a self-inverse permutation $p$ on the set of $k$-ary $n$-tuples $\mathbb{Z}_k^n$ (printed on line 800 as $\mathbb{Z}_k$), lines 820–822 state that *"the upper bound on the period of such a sequence will always be $\frac{k^n - f^n}{2}$, where $f$ is the number of fixed points of the permutation $p$."*
- **Discrepancy and counterexample**: When $p$ is an involution on $\mathbb{Z}_k^n$ and $f = |\mathrm{Fix}(p)|$ denotes the number of fixed $n$-tuples of $p$, the exponentiated term $f^n$ can exceed $f$ and make $\frac{k^n - f^n}{2}$ strictly smaller than an achievable period. Specifically, for $k = 3, n = 2$ and tuple reversal $p(\mathbf{a}) = \mathbf{a}^R$ (`tupleReverseEquiv 3 2`, corresponding to orientable sequences), $p$ fixes the $f = 3$ palindromic pairs $(0, 0), (1, 1), (2, 2)$, giving $\frac{3^2 - 3^2}{2} = 0$, whereas $[0, 1, 2]$ is an orientable sequence of span $2$ and period $3 > 0$ (`Papers.arxiv_2603_25286.orientable_counterexample_3_2` in `Papers/arxiv-2603.25286/Conclusions.lean`).
- **Formalization**: Both natural formulations are proved:
  1. For an arbitrary involutive permutation $p$ of $\mathbb{Z}_k^n$, the sharp general upper bound is $\frac{k^n - |\mathrm{Fix}(p)|}{2}$ (`Papers.arxiv_2603_25286.period_le_pairSelectingBound` in `Papers/arxiv-2603.25286/LempelAndBound.lean`).
  2. When $p = \sigma^{\times n}$ (`coordPerm σ`) is induced coordinatewise by an involutive permutation $\sigma$ of the symbol alphabet $\mathbb{Z}_k$ with $f = |\mathrm{Fix}(\sigma)|$ fixed symbols (the setting discussed on lines 826–833), $|\mathrm{Fix}(\sigma^{\times n})| = f^n$ and the bound $\frac{k^n - f^n}{2}$ holds verbatim (`Papers.arxiv_2603_25286.ncard_fixedPoints_coordPerm` and `Papers.arxiv_2603_25286.period_le_pairSelectingBound_coordPerm` in `Papers/arxiv-2603.25286/Conclusions.lean`). Note also that in the $k = 2, n = 4$ uniqueness remark on lines 838–839, sequences written in cycle notation `[11110010]` are implicitly identified up to cyclic shift alongside reversal and bit complementation (`Papers.arxiv_2603_25286.unique_binaryComplement_four`).

## Source & Attribution

- **Title**: *Negative Avoiding Sequences*
- **Author(s)**: Chris J Mitchell, Peter R Wild
- **Copyright**: Copyright © 2026 Chris J Mitchell, Peter R Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25286 (`arXiv:2603.25286v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, theorem, example, and concluding sequence result in the compiled source (`NAS_combined_260423_w_bbl.tex`) is formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture hypotheses.

Minor statement discrepancies and residual typos in intermediate formulas (specifically the residual $\mathbf{a}_x$, $D^{-1}(W_k(n))$, and $\delta^n$ typos alongside the cumulative-sum Lempel lifts $\mathbf{b}_x$ in Section 7, the count of pseudoweight-$6$ ternary $4$-tuples in Example 5.3, and the distinction between tuple fixed points $|\mathrm{Fix}(p)|$ and symbol fixed-point powers $|\mathrm{Fix}(\sigma)|^n$ in Section 8) are documented with compiling counterexamples and proved statements in `## Formalization Notes`.

## Mathematical Overview & Module Map

A $k$-ary *Negative Avoiding Sequence* of span $n$ ($\mathcal{NAS}_k(n)$) is a periodic sequence over $\mathbb{Z}_k$ (`ZMod k`) in which every $n$-tuple occurs at most once per period and no occurring $n$-tuple has its pointwise negative also occurring. Excluding self-negative $n$-tuples ($\mathbf{a} = -\mathbf{a}$) yields the period upper bound
$$m \le \mathrm{nasBound}(k, n) = \begin{cases} \dfrac{k^n - 1}{2} & \text{if } k \text{ is odd}, \\[6pt] \dfrac{k^n - 2^n}{2} & \text{if } k \text{ is even}, \end{cases}$$
and sequences achieving equality are called *maximal*. The main theorem (`Papers.arxiv_2603_25286.exists_maximal_NAS`) establishes that a maximal $\mathcal{NAS}_k(n)$ exists for every $k \ge 3$ and every $n \ge 2$.

All declarations live in `namespace Papers.arxiv_2603_25286` and build on shared `Mathlib` (`ZMod k`, `Function.Periodic`, `Equiv.Perm`, `hammingNorm`) and `PaperLib` directed-graph and de Bruijn carriers (`Digraph`, `Digraph.IsBalanced`, `Digraph.IsEulerianTrail`, `deBruijnDigraph`):

| Module | Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.25286/Defs.lean` | §1, §3.1–3.2, §4 | `window`, `IsWindowSeq`, `IsSelfNegative`, `IsNAS`, `nasBound`, `IsMaximalNAS`, `ExistsMaximalNAS`, `deBruijnDigraphZMod` (isomorphic to `deBruijnDigraph (ZMod k) m`), `subgraphOfEdges`, `IsAntinegative`, `IsEulerianSubgraph` |
| `Papers/arxiv-2603.25286/Correspondence.lean` | §3.2 | Edge-graph $E_n(S)$ (`edgeGraph`), Lemma 3.1 (`isNAS_iff_isAntinegative_edgeGraph`), and Theorem 3.2 (`eulerianSubgraph_edgeGraph_of_isNAS`, `exists_isNAS_of_eulerianSubgraph`) |
| `Papers/arxiv-2603.25286/LempelAndBound.lean` | §3.4, §4, §8 | Lempel homomorphism $D$ (`lempelMap`, `lempelLift`, `lempelPreimage`), Lemma 3.3 (`ncard_lempelMap_preimage`), Lemma 3.4 (degree and antinegativity preservation), self-negative counts (`ncard_selfNegativeSet`), Theorem 4.1 (`period_le_nasBound`), Example 4.1, and `IsPairSelectingSeq` (`period_le_pairSelectingBound`) |
| `Papers/arxiv-2603.25286/PseudoWeight.lean` | §5.1 | Symbol and tuple pseudoweight (`symbolPseudoWeight`, `pseudoWeight`), $U_k(n - 1)$ (`belowHalfSubgraph`), Theorem 5.1 (`isEulerianSubgraph_belowHalfSubgraph`), Lemma 5.2 (`isAntinegative_belowHalfSubgraph`), connectedness of $D^{-1}(U_k(n - 1))$, and Example 5.1 |
| `Papers/arxiv-2603.25286/OddOrderCircuits.lean` | §5.1–5.2 | Half-pseudoweight subgraph $H_k(n - 1)$, Lemma 5.3 cyclic shift circuits and edge-disjoint partition $\mathcal{C}_k(n - 1)$ (`cycShift`, `circuitEdges`, `circuitPeriod_dvd`, `isEulerianSubgraph_circuitSubgraph`, `halfPseudoWeightCircuitSet`, `pairwiseDisjoint_halfPseudoWeightCircuitSet`, `sUnion_halfPseudoWeightCircuitSet`), and Lemmas 5.4–5.5 on $\mathcal{C}^*_k(n - 1)$ pairing for odd $n$ (`disjoint_negCircuit_of_odd`) |
| `Papers/arxiv-2603.25286/OddOrder.lean` | §5.2–5.3 | Construction 5.1 ($W_k(n - 1)$, `oddOrderSubgraph`), Lemma 5.6, Theorem 5.7 (`exists_maximal_NAS_of_odd`), Example 5.2 ($k = n = 3$), and Example 5.3 (`not_exists_maximal_NAS_three_four_pseudoWeight_le_six`) |
| `Papers/arxiv-2603.25286/OrderTwo.lean` | §6.1–6.2 | Span-$2$ subgraphs $Y_k$ (odd $k \ge 3$, `oddOrderTwoSubgraph`) and $U_k'(1)$ (even $k \ge 4$, `evenOrderTwoSubgraph`), Lemmas 6.1 and 6.3, Theorems 6.2 and 6.4 (`exists_maximal_NAS_two`), and $k = 3, 4$ examples |
| `Papers/arxiv-2603.25286/EvenOrderSubgraph.lean` | §7 | Lemma 7.1 on $D^{-1}(W_k(n - 1))$, Eulerian self-negative subgraph $T_k(n - 1)$ (`selfNegSubgraph`), zero-period-sum identity (`sum_selfNegCircuitSeq_eq_zero`), and cumulative-sum lifted circuits (`liftedSelfNegSeq`, `liftedSelfNegEdges`) |
| `Papers/arxiv-2603.25286/EvenOrder.lean` | §4, §7 | Even-order subgraph $Z_k(n)$ (`evenOrderSubgraph`), Theorem 7.2 (`exists_maximal_NAS_succ_of_odd`), main theorem `exists_maximal_NAS` ($\forall k \ge 3, n \ge 2$), de Bruijn merge (`maximalNAS_partition_univ`, `exists_deBruijnWindowSeq`), Example 7.1 ($k = n = 3$), and pointwise-shift counterexample |
| `Papers/arxiv-2603.25286/Conclusions.lean` | §8 | Orientable and negative orientable specializations, coordinatewise permutation bound (`period_le_pairSelectingBound_coordPerm`), orientable counterexample to $f^n$, and binary bit-complement sequences via `hammingNorm` (odd $n$ existence, $n = 2$ non-existence, and $n = 4$ uniqueness `unique_binaryComplement_four`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_25286'
lake exe axioms --module 'Papers.arxiv_2603_25286'
```
