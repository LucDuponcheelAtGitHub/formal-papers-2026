# Covering Sequences and Covering-Sequences Codes (`arXiv:2607.14840v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tuvi Etzion, *"Covering Sequences and Covering-Sequences Codes"*
(`arXiv:2607.14840v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2607_14840`.

## Formalization Notes

1. **Repunit-Prime Construction MC Length Inequality (`CoverCyclic.tex`, Section 4, lines 561–564)**
   - **Original statement**: For a repunit prime $n = (q^r - 1)/(q - 1)$, with $M = (q^{n - r} - q)/(n(q - 1)) = q(q^{n - r - 1} - 1)/(q^r - 1)$ full-period orbits of extended length $q^r - 1 + n - 1$, one all-zero orbit of extended length $n$, and one orbit of $q - 1$ codewords of extended length $q - 1 + n - 1$, the paper writes:
     $$q \frac{q^{n - r - 1} - 1}{q^r - 1}(q^r - 1 + n - 1) + q + 2(n - 1) \le q^{n - r} - q + (q^{n - r - 1} - 1)\frac{q}{q - 1} \le q^{n - r}\frac{q}{q - 1}.$$
   - **Note**: Expanding $M(q^r - 1 + n - 1) = q \frac{q^{n - r - 1} - 1}{q^r - 1}(q^r - 1 + n - 1) = q^{n - r} - q + (q^{n - r - 1} - 1)\frac{q}{q - 1} - M$ shows that the intermediate inequality holds if and only if $q + 2(n - 1) \le M$ (whereas the paper's expansion omits the $- M$ term). Moreover, the overall inequality $\mathrm{LHS} \le q^{n - r}\frac{q}{q - 1}$ fails for the three smallest repunit-prime parameter pairs $(q, r) \in \{(2, 2), (2, 3), (4, 2)\}$:
     - $(q, r) = (2, 2)$ ($n = 3$): $\mathrm{LHS} = 0 \cdot 5 + 2 + 4 = 6 > 4 = 2^{3 - 2} \cdot \frac{2}{2 - 1}$.
     - $(q, r) = (2, 3)$ ($n = 7$): $\mathrm{LHS} = 2 \cdot 1 \cdot 13 + 2 + 12 = 40 > 32 = 2^{7 - 3} \cdot \frac{2}{2 - 1}$.
     - $(q, r) = (4, 2)$ ($n = 5$): $\mathrm{LHS} = 4 \cdot 1 \cdot 19 + 4 + 8 = 88 > \frac{256}{3} = 4^{5 - 2} \cdot \frac{4}{4 - 1}$.
   - **Counterexample and formalization**: Verified on `nonBinaryHammingCode (ZMod 2) 2 α` over `GaloisField 2 2` (`repunitPrime_length_bound_counterexample_q_two_r_two` and `repunitPrime_length_bound_counterexample_small_cases` in `Papers/arxiv_2607_14840/ErrataCounterexamples.lean`). The adjusted formulation (`repunitPrime_coveringSequence_length_le` in `Papers/arxiv_2607_14840/NonBinaryHamming.lean` and `exists_repunitPrime_cycleMergeChain_isCoveringSequence` in `Papers/arxiv_2607_14840/RepunitPrimeCovering.lean`) includes the threshold condition $q + 2(n - 1) \le M$, which holds for every repunit prime $(q, r) \notin \{(2, 2), (2, 3), (4, 2)\}$.

2. **Tuple Length Label in Double Binary Hamming Example (`CoverCyclic.tex`, Section 5, Example 1, lines 668–674)**
   - **Original statement**: After correctly establishing in line 663 that $2$-fold interleaving of $\mathcal{H}_2(r)$ yields a $[2^{r+1} - 2, 2^{r+1} - 2r - 2]_2$ linear $(2^{r+1} - 2, 2)_2$-covering code, lines 668–674 state that Construction MC produces a $(2^{r+2} - 2, 2)_2$-covering sequence of length $\bigl(\frac{2^{2^{r+1}-2r-2}}{2^{r+1}-2} + 2^{2^r-2r-1} + 2^{2^{r-1}}\bigr)(2^{r+2} - 5)$ and compare against a lower bound $2^{2^{r+1} - 2r - 3}$ for $(2^{r+2} - 2, 2)$-covering codes.
   - **Note**: The tuple length of the $2$-fold interleaved Hamming code is $2(2^r - 1) = 2^{r+1} - 2$ (with extended word length $(2^{r+1} - 2) + (2^{r+1} - 2) - 1 = 2^{r+2} - 5$), not $2^{r+2} - 2$. At $r = 2$, Construction MC yields a $(6, 2)_2$-covering sequence of length at most $44$, whereas any $(14, 2)_2$-covering sequence requires length at least $\lceil 2^{14} / V_2(14, 2) \rceil = 155$.
   - **Counterexample and formalization**: Verified on a Construction MC `CycleMergeChain` realizing `doubleBinaryHammingCode 2 α` over `GaloisField 2 2` together with the universal lower bound `155 ≤ S'.length` for every `(14, 2)_2`-covering sequence `S'` (`doubleBinaryHamming_tuple_length_counterexample_r_two` in `Papers/arxiv_2607_14840/ErrataCounterexamples.lean`). The adjusted formulation (`mergedSequence_doubleBinaryHammingCode_isCoveringSequence` and `doubleBinaryHammingCode_extended_length_le` in `Papers/arxiv_2607_14840/InterleavingExamples.lean`) states the $(2^{r+1} - 2, 2)_2$ tuple length and $(2^{r+2} - 5)$ extended-word length factor.

3. **Degenerated-Orbit Bound in Double Binary Hamming Example (`CoverCyclic.tex`, Section 5, Example 1, lines 664–670)**
   - **Original statement**: Lines 664–667 state that Construction MC on $\mathcal{H}_2(r)^{(2)}$ has the same number of degenerated words (orbits) as the number of codewords in the CSC obtained from $\mathcal{H}_2(r)$, assert this count is less than $2^{2^r - 2r - 1} + 2^{2^{r-1}}$, and write the total orbit bound $\frac{2^{2^{r+1}-2r-2}}{2^{r+1}-2} + 2^{2^r - 2r - 1} + 2^{2^{r-1}}$.
   - **Note**: First, $\mathcal{H}_2(r)^{(2)}$ also contains even-period degenerated orbits of minimal period $2d$ ($d \mid 2^r - 1$, $d < 2^r - 1$): at $r = 2$, $\mathcal{H}_2(2)$ has $2$ cyclic orbits ($000$ and $111$) whereas $\mathcal{H}_2(2)^{(2)}$ has $3$ degenerated cyclic orbits ($0^6$, $1^6$, and $(01)^3$). Second, even the odd-period degenerated orbits (which inject from cyclic orbits of $\mathcal{H}_2(r)$) already exceed $2^{2^r - 2r - 1} + 2^{2^{r-1}}$ for all $r \ge 5$ because $\frac{2^{2^r - 1 - r}}{2^r - 1} > 2^{2^r - 2r - 1}$: at $r = 5$, $\mathcal{H}_2(5)$ has $2^{26}$ codewords in cyclic orbits of size at most $31$, giving at least $\lceil 2^{26}/31 \rceil = 2164803 > 2162688 = 2^{2^5 - 2\cdot 5 - 1} + 2^{2^{5-1}}$ degenerated orbits in $\mathcal{H}_2(5)^{(2)}$. (While the total orbit count with $2^{2^r - 2r - 1}$ still holds because degenerated codewords are subtracted from the full-period count, the intermediate degenerated-orbit bound itself fails for $r \ge 5$.)
   - **Counterexample and formalization**: Verified on `doubleBinaryHammingCode 2 α` and `doubleBinaryHammingCode 5 α` (`doubleBinaryHamming_degenerated_orbits_ne_single_r_two` and `doubleBinaryHamming_degenerated_bound_counterexample_r_five` in `Papers/arxiv_2607_14840/ErrataCounterexamples.lean`). The adjusted bound (`card_degenerated_orbits_doubleBinaryHammingCode_le` in `Papers/arxiv_2607_14840/DoubleBinaryHamming.lean`, and `doubleBinaryHammingCode_orbit_count_le` / `doubleBinaryHammingCode_extended_length_le` in `Papers/arxiv_2607_14840/InterleavingExamples.lean`) proves the valid upper bound $2^{2^r - 2r + 3} + 2^{2^{r-1}}$ for all $r \ge 2$, preserving the lower-order exponential scale and asymptotic optimality against the leading full-period term $\frac{2^{2^{r+1}-2r-2}}{2^{r+1}-2}$.

## Source & Attribution

- **Title**: *Covering Sequences and Covering-Sequences Codes*
- **Author(s)**: Tuvi Etzion
- **Copyright**: Copyright © 2026 Tuvi Etzion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14840 (`arXiv:2607.14840v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, lemmas, theorems, corollaries, and concrete examples in Sections 1–5
of `CoverCyclic.tex` (`arXiv:2607.14840v2`) are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Papers/arxiv_2607_14840/MergingCycles.lean`** (Sections 1–2):
  - Covering codes (`IsCoveringCode`), $(n, R)_q$-covering sequences (`IsCoveringSequence`),
    $(n, m, R)_q$-covering-sequences codes (`IsCoveringSequenceCode`), the sphere-covering lower
    bound (`sphere_covering_bound_of_isCoveringCode`), and cyclic-orbit CSC bridges.
  - Construction MC (`CycleMergeChain`) merging extended codewords $c'_i = Y_i X_i = X_{i-1} Z_i$
    into $S = [Y_0, \ldots, Y_{M-1}]$ and $S' = [Z_0, \ldots, Z_{M-1}]$, cyclic equivalence
    $S \simeq S'$ (`mergedSequence_isRotated_omittedLeftSequence`), covering-sequence soundness
    (`mergedSequence_isCoveringSequence`), and length bounds (`length_mergedSequence_le`).
- **`Papers/arxiv_2607_14840/BinaryConstructions.lean`** (Section 3):
  - Binary cyclic Hamming codes $\mathcal{H}_2(r)$ of length $n = 2^r - 1$, dimension
    $2^r - 1 - r$, $1$-perfection, and covering radius $1$ (`binaryCyclicHammingCode`),
    containment of all degenerated binary words of length $2^r - 1$
    (`mem_binaryCyclicHammingCode_of_isDegenerated`), orbit-transversal CSCs, and extended-word
    length bounds.
  - Self-dual binary sequences (`IsSelfDualSequence`), structural decomposition
    $S = X \mathbin{++} \overline{X}$ (`isSelfDualSequence_iff_exists_half_complement`), and the
    $1.25$ optimality ratio bound (`selfDual_csc_extended_length_lt`).
- **`Papers/arxiv_2607_14840/DoubleBinaryHamming.lean`** (Section 5, Example 1):
  - Repaired degenerated-orbit count bound for two-fold interleaved binary cyclic Hamming codes
    (`card_degenerated_orbits_doubleBinaryHammingCode_le`).
- **`Papers/arxiv_2607_14840/NonBinaryHamming.lean`** (Section 4):
  - Left-shift negacyclic (`IsNegacyclicCode`) and constacyclic (`IsLeftConstacyclicCode`) codes
    and equivalence with right-shift constacyclicity (`TauCeti.IsConstacyclicCode`).
  - Cyclic and $\gamma$-constacyclic representations of $q$-ary Hamming codes $\mathcal{H}_q(r)$,
    cycle period divisibility by $(q - 1)n = q^r - 1$ (`minimalPeriod_constacyclicCycle_dvd`),
    $(n, q^r - 1, 1)_q$-CSCs (`nonBinaryHammingCode_isCoveringSequenceCode`), and repunit-prime
    orbit classification (`repunitPrime_orbit_count_eq`) and Construction MC length bounds
    (`repunitPrime_coveringSequence_length_le`).
- **`Papers/arxiv_2607_14840/RepunitPrimeCovering.lean`** (Section 4):
  - Direct coding-theoretic bridge from `repunitPrime_nontrivial_stabilizer_iff` to exact
    minimal periods (`minimalPeriod_constacyclicCycle_repunitPrime_eq`), exact constacyclic-orbit
    transversal cardinalities and extended-word length sums (`repunitPrime_constacyclicOrbit_card_eq`,
    `exists_repunitPrime_constacyclicOrbit_transversal`), `CycleMergeChain` covering-sequence
    instantiation on `nonBinaryHammingCode F r α` (`repunitPrime_mergedSequence_isCoveringSequence`,
    `exists_repunitPrime_cycleMergeChain_isCoveringSequence`), and the concrete `(13, 1)_3` witness
    (`repunitPrime_zmod_three_r_three_cycleMergeChain_witness`).
- **`Papers/arxiv_2607_14840/InterleavingExamples.lean`** (Section 5):
  - $2$-fold and $p$-fold parity-check matrix interleaving (`doubleParityCheck`,
    `doubleInterleaveCode`), preserving dimension (`2k`), covering radius (`2R`), cyclicity,
    constacyclicity, and negacyclicity.
  - Concrete CSC and CS families from $2$-fold and $R$-fold interleaved binary and $q$-ary
    Hamming codes, the $[23, 12, 7]_2$ cyclic binary Golay code (`180` cyclic orbits, covering
    radius $3$), the $[11, 6, 5]_3$ cyclic ternary Golay code (`69` cyclic orbits, covering
    radius $2$), and ternary constacyclic quasi-perfect codes of covering radius $3$.
- **`Papers/arxiv_2607_14840/ErrataCounterexamples.lean`**:
  - Compiling counterexamples and adjusted formulations for the statement discrepancies in
    `arXiv:2607.14840v2` documented in `## Formalization Notes`.

Section 6 of the paper consists solely of concluding remarks and open research problems.
