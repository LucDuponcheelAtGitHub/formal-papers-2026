# Parallel $\mathcal{O}(\sqrt{n})$ Overhead LSD Radix Sort

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort* by
Robert Clausecker and Florian Schintke (`arXiv:2607.05302`).

## Source & Attribution

- **Title**: *Parallel $\mathcal O(\sqrt n)$ Overhead LSD Radix Sort*
- **Author(s)**: Robert Clausecker, Florian Schintke
- **Copyright**: © Robert Clausecker and Florian Schintke
- **Source**: https://arxiv.org/abs/2607.05302 (`arXiv:2607.05302v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all algorithms, data invariants, correctness proofs, complexity bounds,
and implementation extensions from `arXiv:2607.05302` under standard Lean axioms with zero
`sorry`s:

- **Baseline LSD Radix Sort** (`Papers/arxiv_2607_05302/CountingSort.lean`): Algorithm 1
  (counting-sort radix step, verified against `Cslib.Algorithms.CountingSort.position` from
  `CslibFrontier.Algorithms.Sorting.Counting`) and multi-round `lsdRadixSort` with permutation,
  lexicographical order (`Pi.Lex`), and stability theorems.
- **Data Structures & Setup** (`Papers/arxiv_2607_05302/Defs.lean`): Block memory layout
  (Equation (1)), `RadsortState`, Algorithm 3 (`sizeOfNextBlock`), all five Data Invariants
  (`DataInvariant`), and Algorithm 4 (`setup`).
- **Sort Phase** (`Papers/arxiv_2607_05302/SortPhase.lean`): Algorithm 5 (`sortPhase`),
  Lemma 1 (Equation (2); sharp non-overwrite bound plus counterexample to the literal strict
  inequality at block end), Lemma 2 (Equation (3); at least $\sigma$ unallocated blocks), and
  full live-memory safety and bucket-correctness (`sortPhase_spec`).
- **Fixup Phase** (`Papers/arxiv_2607_05302/FixupPhase.lean`): Algorithm 6 (`fixupPhase`),
  invariant restoration (`fixupPhase_dataInvariant`), and single-round equivalence
  `radsortRound_eq_radixSortStep`.
- **Finalisation & Full Radsort** (`Papers/arxiv_2607_05302/Finalize.lean`): Algorithm 7
  (`finalize`, Equation (4), block-copy upper bound `finalize_blockCopies_le`), full
  Algorithm 2 (`radSort`), end-to-end equivalence `radSort_eq_lsdRadixSort` (yielding
  `radSort_perm`, `radSort_sorted`, `radSort_stable`), and non-degenerate witness
  `radSort_nonvacuous_witness`.
- **Complexity & Extensions** (`Papers/arxiv_2607_05302/ComplexityAndExtensions.lean`):
  Section 3 asymptotic time ($\mathcal{O}(n_t n)$) and space ($\mathcal{O}(b + n/b)$, AM-GM
  optimality, $\mathcal{O}(\sqrt{n})$ for $b \in \Theta(\sqrt{n})$), Section 4.1 Algorithm 8
  (`truncate`), Section 4.2 fast end-of-block alignment (Equations (5)–(7), bitmask
  equivalence, repaired $2^{q+r}$ alignment), and Section 4.3 parallel chunk sorting,
  interleaving, and MSD-first bucket partitioning.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2607_05302.*`) |
| :--- | :--- |
| Algorithm 1 (`ooplsd`, lines 92–112) | `histogram`, `prefixSums`, `radixSortStep`, `radixSortStep_scatter`, `radixSortStep_eq_stableBucketSort` |
| Multi-round LSD radix sort (§1, lines 78–89) | `lsdRadixSort`, `lsdRadixSort_perm`, `lsdRadixSort_sorted`, `lsdRadixSort_stable` |
| Equation (1) (`blockAt`, §2.1, lines 192–199) | `numBlocks`, `Memory`, `readBlockAt`, `writeBlockAt`, `copyBlock`, `readBlockPrefix` |
| Algorithm 3 (`sizeOfNextBlock`, §2.1, lines 208–220) | `sizeOfNextBlock`, `PartialTableValidAt.sizeOfNextBlock_step` (see Formalization Notes) |
| Data Invariants (1)–(5) (§2.2, lines 412–419) | `PartialTableValidAt`, `DataInvariant`, `DataInvariant.fill_ge_min` |
| Algorithm 4 (`setup`, §2.2, lines 421–444) | `setupPerm`, `setupPerm_bijective`, `setup`, `setup_dataInvariant` |
| Lemma 1 & Equation (2) (§2.3.1, lines 480–498) | `lemma1_literal_counterexample`, `lemma1_iOut_bound_from_processed`, `lemma1_repaired_mid_block`, `lemma1_repaired_le` (see Formalization Notes) |
| Algorithm 5 (`sortPhase`, §2.3.1, lines 500–530) | `newBucketBlock`, `sortPhase`, `SortPhasePost`, `sortPhase_spec` |
| Lemma 2 & Equation (3) (§2.3.2, lines 539–551) | `lemma2_unallocated_blocks`, `sortPhase_unallocated_ge_sigma` |
| Algorithm 6 (`fixupPhase`, §2.3.2, lines 555–582) | `fixupStarts`, `fixupPhase`, `fixupPhase_dataInvariant`, `radsortRound_dataInvariant`, `radsortRound_eq_radixSortStep` |
| Algorithm 7 & Equation (4) (`finalize`, §2.4, lines 584–666) | `swapPerm`, `swapPerm_inv_left`, `swapPerm_inv_right`, `finalize`, `finalize_remaining_in_T`, `finalize_spec`, `finalize_correct`, `finalize_blockCopies_le` (see Formalization Notes) |
| Algorithm 2 (`radSort`, lines 124–136) | `radSort`, `radSort_eq_lsdRadixSort`, `radSort_perm`, `radSort_sorted`, `radSort_stable`, `radSort_nonvacuous_witness` |
| §3 Runtime analysis (lines 683–699) | `setupOps_isBigO_sum`, `setupOps_isBigO_linear`, `sortPhaseOps_isBigO_linear`, `fixupPhaseOps_isBigO_div`, `finalize_actual_cost_le`, `finalizeOps_isBigO_blocks`, `finalizeOps_isBigO_linear`, `radSortOps_isBigO` |
| §3 Space analysis (lines 701–707) | `extraSpace_isBigO_sum`, `space_overhead_amgm`, `space_overhead_amgm_eq`, `extraSpace_isBigO_sqrt_of_isTheta`, `natSqrt_isTheta_realSqrt`, `extraSpace_natSqrt_isBigO` |
| §4.1 Algorithm 8 (`truncate`, lines 779–793) | `truncate`, `truncate_partialTableValid_of_lt`, `truncate_blockLenAt`, `truncate_logicalElements` (see Formalization Notes) |
| §4.2 Equations (5)–(7) & Footnote 4 (lines 821–863) | `isAlignedAddr`, `isAlignedAddr_iff_bitmask_zero`, `alignOffset`, `alignOffset_lt`, `aligned_iff_mod_eq_alignOffset`, `alignOffset_aligned`, `alignment_pow_mul_counterexample`, `alignment_pow_add_sufficient`, `shunted_elements_le`, `aligned_partition_eq` (see Formalization Notes) |
| §4.3 Parallel operation (lines 869–894) | `numBlocksParallel`, `parallel_unallocated_ge`, `parallelBucketSort`, `parallelBucketSort_eq_stableBucketSort`, `msdThenLsdSort`, `msdThenLsdSort_eq_lsdRadixSort` |

## Formalization Notes

During formalization of `arXiv:2607.05302`, four minor presentation discrepancies in the compiled
LaTeX pseudocode and text (verified by concrete counterexamples under standard Lean axioms) and
one boundary precondition on Algorithm 8 were identified and handled so that all downstream
correctness proofs go through cleanly:

1. **Algorithm 3 (`sizeOfNextBlock`, `main.tex:213`, `arXiv:2607.05302`)**:
   Line 213 tests $\pi[i] = i_{i_P}$, comparing the physical block index $\pi[i]$ against the
   logical block index $i_{i_P}$ stored in $P$ (whereas §2.1 line 202, Algorithm 4 line 431,
   Algorithm 6 line 573, §4 line 724, and Algorithm 8 line 786 all index $P$ by logical block
   indices $i$). The counterexamples
   `Papers.arxiv_2607_05302.sizeOfNextBlockLiteral_counterexample` ($n = 5, \sigma = 2, b = 4$:
   misses the partial tail block at $f - 1 = 3$ because $\pi[3] = 2 \ne 3$) and
   `Papers.arxiv_2607_05302.sizeOfNextBlockLiteral_false_positive_counterexample`
   ($n = 9, \sigma = 2, b = 4$: misidentifies full block $i = 2$ as partial because
   $\pi[2] = 4 = f - 1$) show that the literal test can both miss partial blocks and misreport
   full blocks. Replacing the test with $i = i_{i_P}$ (`Papers.arxiv_2607_05302.sizeOfNextBlock`)
   restores exact block-size traversal (`PartialTableValidAt.sizeOfNextBlock_step`).

2. **Lemma 1 (`main.tex:480-498`, `arXiv:2607.05302`)**:
   Lemma 1 states that whenever `newBucketBlock` is invoked during `sortPhase`,
   $i_{\mathrm{out}} < i_{\mathrm{in}}$, arguing $\sigma + \lfloor j / b \rfloor \le i_{\mathrm{in}}$.
   When the final element ($j_{\mathrm{loop}} = b - 1$) of a full input block is processed,
   $j$ has reached a multiple of $b$ while the loop variable $i_{\mathrm{in}}$ has not yet
   advanced to the next block, so $i_{\mathrm{out}} = i_{\mathrm{in}}$ can occur.
   `Papers.arxiv_2607_05302.lemma1_literal_counterexample` exhibits this at
   $n = 4, \sigma = 2, b = 4$ with all keys equal to $0$ (at $i_{\mathrm{in}} = 2, j = 3$,
   `newBucketBlock(0)` executes with $i_{\mathrm{out}} = 2 = i_{\mathrm{in}}$).
   The sharp inequalities `Papers.arxiv_2607_05302.lemma1_repaired_mid_block`
   ($i_{\mathrm{out}} < i_{\mathrm{in}}$ whenever unread elements remain in block $i_{\mathrm{in}}$)
   and `Papers.arxiv_2607_05302.lemma1_repaired_le` ($i_{\mathrm{out}} \le i_{\mathrm{in}}$ at
   every allocation) still guarantee that no unread input element is ever overwritten, yielding the
   full live-memory safety proof `Papers.arxiv_2607_05302.sortPhase_spec`.

3. **Algorithm 7 (`finalize`, `main.tex:598` and `swap`, `main.tex:587-591`, `arXiv:2607.05302`)**:
   Line 598 sets $j_{\mathrm{out}}, i_{\mathrm{out}} \gets i_{\mathrm{in}} - \sigma, \pi^{-1}[i_{\mathrm{in}} - \sigma]$,
   which targets physical scratch blocks $0 \ldots \lfloor n / b \rfloor - 1$ in $T$ rather than
   the destination physical blocks $2\sigma \ldots n_\pi - 1$ overlaying $A$ (contradicting the
   prose in §2.4 lines 627, 632, and 665).
   `Papers.arxiv_2607_05302.finalizeLiteral_jOut_counterexample` ($n = 4, \sigma = 2, b = 2$)
   shows that using $j_{\mathrm{out}} = i_{\mathrm{in}} - \sigma$ fails to evacuate an allocated
   block occupying $A[0..1]$ before pulling logical block $2$ into $A[0..1]$, overwriting live
   data (`20` becomes `10`). Furthermore, `swap` on line 606 mutates its `i_in` argument by
   reference before line 608 assigns `i_free`; in functional code, the loop counter
   $i_{\mathrm{in}} = \sigma + m$ is kept separate from the post-swap free logical index
   `i_out`. Using $j_{\mathrm{out}} = i_{\mathrm{in}} + \sigma = 2\sigma + m$ yields the full
   in-place correctness and block-copy proofs (`finalize_spec`, `finalize_correct`,
   `finalize_blockCopies_le`, `radSort_eq_lsdRadixSort`).

4. **Section 4.2 alignment power and Equation (7) (`main.tex:843, 850`, `arXiv:2607.05302`)**:
   Line 843 requires $T$ to be aligned to a multiple of $2^{qr}$ to satisfy Equation (5)
   $(p_0 \gg r) \equiv 0 \pmod{2^q}$.
   `Papers.arxiv_2607_05302.alignment_pow_mul_counterexample` ($q = 2, r = 1, T = 4$) shows
   that $2^{qr} \mid T$ does not imply Equation (5) since $(4 \gg 1) \bmod 4 = 2 \ne 0$.
   Aligning $T$ to a multiple of $2^{q+r}$ is sufficient for $T$ and every block start
   $T[i \cdot b]$ (`Papers.arxiv_2607_05302.alignment_pow_add_sufficient`). Likewise, Equation (7)
   on line 850 writes $T[i]$ where block stride $T[ib]$ (matching Equation (1) on line 197 and
   line 851) is intended.

5. **Algorithm 8 (`truncate`, `main.tex:779-793`, `arXiv:2607.05302`)**:
   Algorithm 8 writes the pair $(i, j + 1)$ into the partial-block table $P$ so that logical
   block $i$ ends at element $j$. Because §2.1 specifies that every partial block $(i, l)$ in $P$
   has length $0 \le l < b$, this update preserves the partial-block table invariant
   `PartialTableValidAt` only under the strict-partial precondition $j + 1 < b$ (at $j = b - 1$,
   writing length $b$ into $P$ violates $0 \le l < b$). The formalization proves invariant
   preservation (`Papers.arxiv_2607_05302.truncate_partialTableValid_of_lt`) and exact logical
   prefix semantics (`Papers.arxiv_2607_05302.truncate_logicalElements`) under the explicit
   hypothesis `j + 1 < b`.
