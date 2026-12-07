# Formalization of `arXiv:2603.18646`: *Constructing orientable and negative orientable sequences with asymptotically optimal period*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: Chris J. Mitchell and Peter R. Wild, *"Constructing orientable and negative orientable sequences with asymptotically optimal period"* (`arXiv:2603.18646`, `arXiv:2603.18646v2`; `Adding_tuples_260814_w_bbl.tex`, dated 14 August 2026). All section and theorem numbers below follow the compiled LaTeX numbering of `Adding_tuples_260814_w_bbl.tex`.

### 1. Theorem 4.9: Sign typo in odd-$n$ closed form and index bound

- **Source text** (`Adding_tuples_260814_w_bbl.tex:1171–1186`):
  - The theorem statement says: *"Let $n = 2^t m$ where $t > 0$ and $m$ is odd."* (Although $t = 0$ corresponds to the odd-$n$ branch treated immediately afterward.)
  - The displayed odd-$n$ closed form of $s_k(n-1)$ (`Adding_tuples_260814_w_bbl.tex:1182`) is printed as
    $$\frac{k^n - \delta\bigl(n(k^{(n-1)/2} - 1) - 1\bigr)}{2}.$$
  - The same `- 1` inner sign appears in the odd-$n$ display lines of the proofs of Theorem 5.2 (`Adding_tuples_260814_w_bbl.tex:1309–1311`) and Theorem 5.8 (`Adding_tuples_260814_w_bbl.tex:1470–1472`).
- **Note**:
  - Evaluating the general formula for $s_k(n-1)$ in Theorem 4.9 with $m = n$, $|N_0(n, k)| = |N_2(n, k)| = 0$, and $|N_1(n, k)| = \delta k^{(n-1)/2}$ gives
    $$s_k(n-1) = \frac{k^n - n\cdot 0 - n(\delta k^{(n-1)/2} - \delta) - \delta}{2} = \frac{k^n - \delta\bigl(n(k^{(n-1)/2} - 1) + 1\bigr)}{2}.$$
  - With the printed `- 1` sign, for any odd $n$ and odd $k$ ($\delta = 1$), the formula evaluates to $\frac{k^n - n(k^{(n-1)/2}-1) + 1}{2}$, which differs by $+1$ (or $+\delta$) from the true value and exceeds $|X_k(n-1)|$ whenever $n$ is an odd prime.
  - Note that the tables of Sections 4 and 5 of the paper (for instance $s_3(2) = 10$ in Table 2, `Adding_tuples_260814_w_bbl.tex:1228`, and $3 \cdot s_3(2) = 30$ in Table 3, `Adding_tuples_260814_w_bbl.tex:1411`) match the repaired $+1$ formula rather than the `- 1` typo; the asymptotic estimates in the proofs of Theorems 5.2 and 5.8 likewise remain valid with the repaired `+ 1` sign.
- **Lean resolution & witness**:
  - `sBound_of_odd` (`Papers/arxiv_2603_18646/CircuitEnumeration.lean`) proves the repaired $+1$ closed form for all `2 ≤ k` and odd `n`.
  - `sBound_le_ncard_of_isEnlargedEdgeSet` proves the cardinality lower bound for all `t ≥ 0` and odd `m` (generalizing the literal `t > 0` phrasing in the statement of Theorem 4.9).
  - `erratum_sBound_odd_sign_typo` (`Papers/arxiv_2603_18646/CircuitEnumeration.lean`) exhibits the counterexample at $n = 3, k = 3$ (where $n$ is prime, so $|X_3(2)| = s_3(2)$): `sBound 3 3 = 10` and `(enlargedEdgeSet 3 3).ncard = 10`, whereas the literal printed expression `(((3 : ℤ) ^ 3 - 1 * (3 * (3 ^ ((3 - 1) / 2) - 1) - 1)) / 2)` equals `11`.

### 2. Theorem 5.6: Omitted "at least" in the period claim

- **Source text** (`Adding_tuples_260814_w_bbl.tex:1395–1398`):
  - The theorem statement says: *"If $n \geq 3$ and $k \geq 3$ then there exists an $\mathcal{OS}_k(n+1)$ of period $k s_k(n-1)$, where $s_k(n-1)$ is as specified in Theorem 4.9."*
- **Note**:
  - The immediately following discussion in Section 5.2 (`Adding_tuples_260814_w_bbl.tex:1426–1431`) clarifies that the paper's construction $D^{-1}(X_k(n-1))$ actually produces an $\mathcal{OS}_k(n+1)$ of period $k |X_k(n-1)| \ge k s_k(n-1)$, which is strictly larger than $k s_k(n-1)$ in general unless $n$ is prime. Moreover, reading Theorem 5.6 literally with the printed odd-$n$ expression from Theorem 4.9 yields an impossible period at $(n, k) = (3, 3)$ ($3 \cdot 11 = 33 > 30 = \lambda(4, 3)$).
  - Even with the amended definition of $s_k(n-1)$, exact existence of an $\mathcal{OS}_k(n+1)$ of period equal to $k s_k(n-1)$ for composite $n$ does not follow from the Lempel lift of $X_k(n-1)$, which realizes period $k |X_k(n-1)|$.
- **Lean resolution & witness**:
  - `exists_os_of_isEnlargedEdgeSet` and `exists_os_enlargedEdgeSet` (`Papers/arxiv_2603_18646/AsymptoticOptimality.lean`) formalize the theorem faithfully with period `k * X.ncard ≥ k * sBound k n`, and `exists_os_prime_tightness` proves exact equality `(Dynamics.seqMinimalPeriod S : ℤ) = k * sBound k n` whenever `n.Prime`.
  - `erratum_theorem_new_OS_lower_bounds_literal_and_strictness` (`Papers/arxiv_2603_18646/AsymptoticOptimality.lean`) proves jointly that:
    1. `maxOSPeriod 4 3 = 30` (`maxOSPeriod_four_three`) and `¬ ∃ S : ℕ → ZMod 3, IsOrientableSequence 3 4 S ∧ Dynamics.seqMinimalPeriod S = 33`, providing a counterexample to the literal printed period $3 \cdot 11 = 33$ at $(n, k) = (3, 3)$;
    2. under the repaired `sBound`, the constructed sequences at composite orders $(4, 3)$, $(6, 3)$, and $(4, 4)$ achieve strictly larger periods $93 > 90$, $954 > 948$, and $404 > 396$ (matching the tabulated values in Table 3 and Table 4, `Adding_tuples_260814_w_bbl.tex:1405–1424, 1508–1530`).

## Source & Attribution

- **Title**: *Constructing orientable and negative orientable sequences with asymptotically optimal period*
- **Author(s)**: Chris J Mitchell, Peter R Wild
- **Copyright**: Copyright © 2026 Chris J Mitchell, Peter R Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18646 (`arXiv:2603.18646`, `arXiv:2603.18646v2`; compiled source `Adding_tuples_260814_w_bbl.tex`, dated 14 August 2026); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, concrete circuit-decomposition examples, and extremal period optimality claims of the paper (Sections 1–6 of `Adding_tuples_260814_w_bbl.tex`), proved **completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**, with zero `sorry`s and zero non-standard axioms or megatheorems. All results in `Papers/arxiv_2603_18646/` live strictly inside `namespace Papers.arxiv_2603_18646`.

- **Canonical shared carriers reused**:
  - Alphabet $\mathbb{Z}_k$: `ZMod k` (`Mathlib.Data.ZMod.Basic`)
  - De Bruijn vertices and digraph $B_k(m)$: `DeBruijnVertex (ZMod k) m`, `DeBruijnAdj`, `deBruijnDigraph (ZMod k) m` (`PaperLib.Combinatorics.Words.DeBruijn`)
  - Digraph subgraphs, degrees, balance, connectivity, and Eulerian trails: `Digraph`, `Digraph.outDegree`, `Digraph.inDegree`, `Digraph.arcCount`, `Digraph.IsActive`, `Digraph.IsBalanced`, `Digraph.IsEulerianTrail`, `TauCeti.ArrowWalk` (`PaperLib.Combinatorics.Digraph.{Basic,Connectivity,Eulerian}`)
  - Cyclic-shift equivalence classes $[a_0,\dots,a_{n-1}]$: `Necklace (ZMod k) n`, `wordRotate`, `TauCeti.cyclicShiftPerm` (`PaperLib.Combinatorics.Words.Necklace`)
  - Periodic sequences and minimal positive periods: `Function.Periodic`, `Dynamics.HasLeastPeriod`, `Dynamics.seqMinimalPeriod` (`PaperLib.Dynamics.Topological.Embedding`)
- **Statement discrepancies**: Two source-text discrepancies (an odd-$n$ sign typo in Theorem 4.9 and an omitted "at least" in Theorem 5.6) are documented with Lean counterexample theorems in `## Formalization Notes`.
- **Exact small extremal value**: $\lambda(4, 3) = 30$ (Section 6) is proved unconditionally in `maxOSPeriod_four_three` via an explicit dual linear-programming potential certificate.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2603_18646/Defs.lean) | `IsWindowSequence`, `IsOrientableSequence`, `IsNegativeOrientableSequence`, `maxNOSPeriod` ($\ell$), `maxOSPeriod` ($\lambda$), pseudoweight $w^*$, `pseudoweightCount` ($r_{k,n,s}$), `IsNegasymmetricTuple`, `card_negasymmetricTuples`, cyclic shifts, half-shift lemmas |
| [Subgraphs.lean](Papers/arxiv_2603_18646/Subgraphs.lean) | Cyclic-shift circuits on `Necklace`, `subdigraphOfEdges`, $E_k(n-1)$, $H_k(n-1)$, $\mathcal{C}_k(n-1)$, $X_k(n-1)$, strata `negaCircuitSet` ($N_i$), `oddPart`, `sBound` ($s_k(n-1)$), Alhakim–Akinwande Lempel map `lempelMap` ($D_\beta$) / `lempelD` ($D$) |
| [CircuitPartition.lean](Papers/arxiv_2603_18646/CircuitPartition.lean) | Eulerianness & antinegasymmetry of $E_k(n-1)$, vertex degrees of $H_k(n-1)$, partition $\mathcal{C}_k(n-1)$ and odd-$k$ uniqueness, periodicity & negasymmetric tuple structure, reverse-complementary pairs, and Eulerian/antinegasymmetric $X_k(n-1)$ (Theorem 3.1) |
| [LempelLift.lean](Papers/arxiv_2603_18646/LempelLift.lean) | Closed Eulerian trail to sequence bridge, simple upper bounds on $\ell(n,k)$ and $\lambda(n,k)$, Lempel preimage degree/antisymmetry preservation, and path/connectivity lifting of $D^{-1}(X)$ |
| [CircuitEnumeration.lean](Papers/arxiv_2603_18646/CircuitEnumeration.lean) | Bounds on $|N_i(n,k)|$, edge lower bounds on non-negasymmetric circuits, even-$n$ converse and $(n-1)$-tuple characterization, exact formulas for $|N_0|,|N_1|,|N_2|$, and Theorem 4.9 (`|X_k(n-1)| ≥ s_k(n-1)`, closed forms, prime tightness, odd-$n$ sign typo refutation) |
| [Examples.lean](Papers/arxiv_2603_18646/Examples.lean) | Explicit circuit partitions and periods for `(3,3)`, `(3,5)`, `(4,3)`, `(5,3)`, `(6,3)`, `(3,4)`, `(4,4)`, reverse-complementary pairs, even-period counterexample, and unconditional proof `maxOSPeriod 4 3 = 30` |
| [AsymptoticOptimality.lean](Papers/arxiv_2603_18646/AsymptoticOptimality.lean) | Quantitative lower bound `k^n / 4 ≤ s_k(n-1)`, Section 5.1 NOS construction and asymptotic limits (Theorem 5.2), Section 5.2 $D^{-1}(X_k(n-1))$ properties and OS construction (Corollary 5.4, Lemma 5.5, Theorem 5.6, Theorem 5.8), prime tightness, and literal-statement counterexamples |

## Statement Correspondence

| Paper Reference (`Adding_tuples_260814_w_bbl.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 | `IsWindowSequence` |
| Definition 1.2 | `IsOrientableSequence` |
| Definition 1.3 | `IsNegativeOrientableSequence` |
| Section 1.3 (pseudoweight $w^*$, $r_{k,n,s}$, $E_k(n-1)$, $H_k(n-1)$) | `symbolPseudoweight`, `pseudoweight`, `pseudoweightCount`, `lowerPseudoweightEdges`, `middlePseudoweightEdges` |
| Lemma 1.1 | `card_negasymmetricTuples` |
| Lemma 1.2 | `isNegasymmetricTuple_halfShift_even`, `isNegasymmetricTuple_halfShift_odd` |
| Definition 2.1 (Necklace) | `Necklace`, `tuplePeriod`, `circuitEdges`, `circuitPeriod` |
| Lemma 2.1 | `inDegree_middleDigraph_odd`, `outDegree_middleDigraph_odd`, `inDegree_middleDigraph_even`, `outDegree_middleDigraph_even`, `isBalanced_middleDigraph` |
| Lemma 2.2 | `circuitEdges_subset_middlePseudoweightEdges`, `disjoint_circuitEdges_of_ne`, `biUnion_circuitEdges_middleCircuits` |
| Corollary 2.3 | `disjoint_circuitVertices_of_ne_odd`, `eq_image_circuitEdges_middleCircuits_of_partition` |
| Definition 2.2 (Negasymmetric necklace) | `IsNegasymmetricCircuit` |
| Lemma 2.4 | `isNegasymmetricTuple_iff_prefix_of_add_eq`, `isHalfSymbol_mid_of_add_eq_odd`, `mem_middleCircuits_and_isNegasymmetricCircuit_mk_iff_prefix` |
| Lemma 2.5 | `tuplePeriod_dvd_two_mul_of_isNegasymmetricTuple` |
| Corollary 2.6 | `even_circuitPeriod_and_eq_halfShift_of_ne`, `ncard_isNegasymmetricTuple_circuitEdges_le_two` |
| Examples 2.1–2.7 | `example_n3_k3`, `example_n3_k5`, `example_n4_k3`, `example_n5_k3`, `example_n6_k3`, `example_n3_k4`, `example_n4_k4` |
| Lemma 2.7 | `exists_subset_middleCircuits_diff_of_isEulerianDigraph` |
| Lemma 2.8 | `necklace_mk_neg_mem_middleCircuits`, `circuitNegReverse_mem_middleCircuits`, `disjoint_circuitEdges_circuitNegReverse` |
| Example 2.8 | `example_revisit_pairs` |
| Lemma 2.9 | `existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod`, `ncard_isNegasymmetricTuple_of_odd_circuitPeriod` |
| Remark 2.4 | `remark_even_period_no_nega_tuple` |
| Theorem 3.1 | `isEulerianDigraph_of_isEnlargedEdgeSet`, `isAntinegasymmetricSet_of_isEnlargedEdgeSet`, `isEulerianDigraph_enlargedDigraph`, `isAntinegasymmetricSet_enlargedEdgeSet` |
| Example 3.1 | `example_n6_k3_sequences` |
| Definition 4.1 & Remark 4.1 | `negaCircuitSet`, `negaCircuitSet_eq_empty_of_odd_of_ne_one`, `negaCircuitSet_eq_empty_of_two_lt` |
| Lemma 4.1 | `lower_bound_ncard_nonNegasymmetricMiddleEdges`, `ncard_nonNegasymmetricMiddleEdges_eq_of_prime` |
| Corollary 4.2 | `lower_bound_ncard_nonNegasymmetricMiddleEdges_of_odd` |
| Lemma 4.3 | `ncard_negaCircuitSet_one_of_odd` |
| Lemma 4.4 | `ncard_isNegasymmetricTuple_eq_two_of_even_circuitPeriod` |
| Lemma 4.5 | `negaCircuitSet_zero_structure`, `ncard_isNegasymmetricTuple_circuitVertices_of_mem_negaCircuitSet_zero` |
| Lemma 4.6 | `existsUnique_isNegasymmetricTuple_circuitVertices_of_odd` |
| Lemma 4.7 | `snocTuple_mem_middleCircuits_and_isNegasymmetricCircuit`, `snocTuple_circuit_props_of_exists_negasymmetric` |
| Example 4.1 | `example_negasymmetric_extension_n6_k3` |
| Lemma 4.8 | `ncard_negaCircuitSet_zero_of_even`, `ncard_negaCircuitSet_one_of_even`, `ncard_negaCircuitSet_two_of_even` |
| Theorem 4.9 | `sBound_le_ncard_of_isEnlargedEdgeSet`, `ncard_eq_sBound_of_prime`, `sBound_of_odd`, `sBound_of_even`, `erratum_sBound_odd_sign_typo` |
| Section 5.1 (NOS construction) | `exists_nos_of_isEnlargedEdgeSet`, `exists_nos_enlargedEdgeSet` |
| Lemma 5.1 | `maxNOSPeriod_le_simple_bound` |
| Theorem 5.2 | `tendsto_sBound_div_maxNOSPeriod_nhds_one_n`, `tendsto_sBound_div_maxNOSPeriod_nhds_one_k`, `tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_n`, `tendsto_enlargedEdgeSet_div_maxNOSPeriod_nhds_one_k` |
| Definition 5.1 | `lempelMap`, `lempelD` |
| Lemma 5.3 | `lempelPreimage_antisymmetric_and_degrees` |
| Corollary 5.4 | `lempelPreimage_enlargedEdgeSet_props` |
| Lemma 5.5 | `isEulerianDigraph_lempelPreimage_enlargedEdgeSet` |
| Theorem 5.6 | `exists_os_of_isEnlargedEdgeSet`, `exists_os_enlargedEdgeSet`, `exists_os_prime_tightness`, `erratum_theorem_new_OS_lower_bounds_literal_and_strictness` |
| Lemma 5.7 | `maxOSPeriod_le_simple_bound` |
| Theorem 5.8 | `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_n`, `tendsto_mul_sBound_div_maxOSPeriod_nhds_one_k`, `tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_n`, `tendsto_mul_enlargedEdgeSet_div_maxOSPeriod_nhds_one_k` |
| Section 6 ($\lambda(4, 3) = 30$) | `maxOSPeriod_four_three` |

## Verification

Under Lean `v4.36.0` (`module` system), every target in `Papers.arxiv_2603_18646` passes `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
