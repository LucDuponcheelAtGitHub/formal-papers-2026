# Optimal Non-Binary Single-Track Gray Code (`arXiv:2607.13588v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem`s,
and zero conjecture axioms.

## Source & Attribution

- **Title**: *Optimal Non-Binary Single-Track Gray Code*
- **Author(s)**: Tuvi Etzion
- **Copyright**: Copyright © 2026 Tuvi Etzion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13588 (`arXiv:2607.13588v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results Formalized

Every definition, construction, lemma, theorem, and concrete example in `STGC_NoBin.tex`
(`arXiv:2607.13588v1`) is formalized in `Papers.arxiv_2607_13588` on shared coding-theory
carriers in `PaperLib.InformationTheory.Coding.SingleTrackGray` and
`PaperLib.InformationTheory.Coding.SelfDualSequence`:

- **Section 1 & Section 3.1 (Necklace & Self-Dual STGC Table Theorems)**:
  - Binary/general necklace-shift STGCs (`single_necklaces_stgc`, `single_necklaces_stgc_int`,
    `single_necklaces_stgc_binary`).
  - Binary self-dual block-table STGCs (`self_dual_stgc_binary`, `self_dual_stgc_binary_int`).
  - Uniform-step `m`-ary self-dual block-table STGCs and full-period criterion
    (`self_dual_stgc_nonbinary`, `self_dual_stgc_nonbinary_int`,
    `self_dual_stgc_nonbinary_canonical`, `self_dual_stgc_nonbinary_fullPeriod`).
- **Section 2 (Non-Binary Self-Dual Sequences & Recursive Bijections)**:
  - Characterization of `IsSelfDualSequence` (`isSelfDualSequence_iff_leftCyclicShift`),
    prime-power minimal periodicity (`period_sdsExtend_prime_pow`, `period_sds_prime`,
    `period_sds_prime_pow`), canonical enumeration (`card_canonical_sds_prime_pow`), and
    ternary/general-prime polynomial-difference lifting bijections (`simple_recursive_sds_three`,
    `sds_recursive_three_bijection`, `sds_recursive_prime_bijection`, `sds_recursive_prime`).
- **Section 3.1–3.2 (Examples, Difference Sequences & General `m ≥ 2` Enumeration)**:
  - Concrete `(m, n) = (3, 3)` full-period STGC (`exm_three_three_initial`, `exm_stgc_three_three`).
  - Bijection between zero-starting seed words and unit-sum difference sequences, enumeration,
    and cyclic-equivalence criterion (`zeroInitWordEquivDiffSeq`, `card_diffSeq`,
    `necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord`).
  - General `m ≥ 2` minimal periodicity of unit-sum difference sequences and period-`m ^ 2`
    canonical SDSs, zero-initial zero-sum canonical representative bijection, and `m ^ (m - 2)`
    necklace counts (`hasMinimalPeriod_of_sum_eq_one`, `hasMinimalPeriod_sdsExtend_sq`,
    `zeroInitZeroSum_bijective_canonicalSDS_sq`, `card_canonical_sds_sq`,
    `card_diffSeq_necklaces`).
  - Concrete `(m, n) = (4, 4)` difference-sequence consecutive cyclic overlap, initial
    arrangement, and period-`256` full-period STGC (`exFourFourDiffs_consecutive_common_subseq`,
    `ex_four_four_initial`, `ex_stgc_four_four`).
- **Section 3.3–3.4 (Properties `(P1)`/`(P2)` & Recursive Lifting Construction)**:
  - Canonical `p ^ t`-length SDS words (`sdsOfWord`), `IsInitialSDSArrangement`,
    `SatisfiesPropertyP1`, `SatisfiesPropertyP2`, and `IsRecursiveSeedArrangement`.
  - Equal-weight ternary nonzero word pair partition
    (`exists_nonzero_ternary_weight_pair_partition`).
  - General odd-prime recursive seed-lifting step (`exists_recursiveSeedArrangement_succ`) via
    `(p + 1)`-level cyclic `(Z, Y)` slice assembly and parity-alternated cycle splicing.
- **Main Infinite & Conditional STGC Families**:
  - Ternary infinite family (`exists_fullPeriod_stgc_three`): unconditional full-period STGCs of
    codeword length `3 ^ k` and period `3 ^ (3 ^ k)` over `ZMod 3` for all `k ≥ 1`.
  - Quinary infinite family (`exists_fullPeriod_stgc_five`): unconditional full-period STGCs of
    codeword length `5 ^ k` and period `5 ^ (5 ^ k)` over `ZMod 5` for all `k ≥ 1`.
  - Odd-prime conditional families (`exists_fullPeriod_stgc_prime_ge_five_of_seed`,
    `exists_fullPeriod_stgc_prime_of_seed`): full-period STGCs of length `p ^ k` and period
    `p ^ (p ^ k)` for any prime `p ≥ 5` given a base `t = 2` recursive seed arrangement (and more
    generally for any prime `p ≥ 3` given a seed at `t₀` with `4 ≤ p ^ (t₀ - 1)`).
- **Appendices A & B (Concrete Seed Bases)**:
  - Impossibility of arranging the `3` period-`9` ternary SDSs to satisfy `(P1)`
    (`not_exists_ternary_period9_P1`, `not_exists_recursiveSeedArrangement_three_two`), and
    three-way interleaving construction of the `729`-word ternary period-`27` seed
    (`exists_recursiveSeedArrangement_three_three`, `exists_ternary_period27_seed_P1_P2`,
    `exists_stgc_three_nine`).
  - Verification of the `125`-word quinary period-`25` seed (`seedP5_initial`, `seedP5_P1`,
    `seedP5_P2`, `ex_stgc_five_five`, `exists_recursiveSeedArrangement_five_two`).

Items 1–6 in Section 4 (*Conclusions and Directions for Future Research*) are stated in the paper
as open problems for future investigation rather than proved theorems, and no unproved claim from
Section 4 is asserted or assumed.

## Formalization Notes

Six statement-level hypotheses, an appendix table transcription typo, and a splicing return-jump
discrepancy in `STGC_NoBin.tex` (`arXiv:2607.13588v1`) are clarified below; each is accompanied by
a formal counterexample theorem and sharp resolution proved under standard Lean axioms in
`Papers.arxiv_2607_13588`. Every headline theorem and both unconditional infinite STGC families
(`p = 3` and `p = 5`) hold and are formalized in full.

1. **Uniform `n`-step shift multiplier in Theorem `\label{thm:self_dualST_NB}` (`STGC_NoBin.tex:586–608`, `arXiv:2607.13588v1`)**:
   Line 588 refers to $S_0, \ldots, S_{r-1}$ as "binary self-dual ... full-order SDSs" of period
   $mn$ over $\mathbb{Z}_m$ (a carryover from `\label{thm:self_dualST}`), while `\label{def:SDSZm}`
   (`STGC_NoBin.tex:407–410`) requires only $S + \mathbf{1} \sim S$ rather than a uniform $n$-step
   additive increment $S_i(j + n) = S_i(j) + c$. When sequences in the table use different step
   multipliers $c_i$, distinct rows in `selfDualBlockTable` can collide.
   - *Counterexample*: `Papers.arxiv_2607_13588.not_self_dual_stgc_nonbinary_mixed_step`
     (`Defs.lean`) exhibits `m = 4, n = 2, r = 3, ℓ = 1` with three pairwise necklace-inequivalent
     self-dual sequences of minimal period `8`, consecutive and wraparound Hamming distance `4`,
     and `Nat.Coprime 1 8` whose `selfDualBlockTable S 1` fails `IsGrayCode`.
   - *Resolution*: `self_dual_stgc_nonbinary`, `self_dual_stgc_nonbinary_int`, and
     `self_dual_stgc_nonbinary_canonical` make the uniform `n`-step shift `S i (j + n) = S i j + c`
     explicit (automatically satisfied by `sdsExtend m X` with `c = 1`).

2. **Subperiod hypothesis in Lemma `\label{lem:periodSDS}` (`STGC_NoBin.tex:416–424`, `arXiv:2607.13588v1`)**:
   The statement asserts that every SDS of length $p^n$ over $\mathbb{F}_p$ ($p$ prime) has
   minimal period $p^n$, while the proof assumes the canonical form
   $[X, X + \mathbf{1}, \ldots, X + (p-1)\mathbf{1}]$. For $n \ge 2$, repeating a length-$p$ SDS
   satisfies `IsSelfDualSequence p S` with minimal period $p < p^n$.
   - *Counterexample*: `Papers.arxiv_2607_13588.exists_sds_prime_pow_subperiod` (`Defs.lean`)
     constructs `S : Fin 9 → ZMod 3` (`j ↦ (j : ZMod 3)`), which is self-dual with minimal period
     `3 < 9`.
   - *Resolution*: `period_sdsExtend_prime_pow` proves minimal period `p ^ n` unconditionally for
     canonical extensions `sdsExtend p X`, and `period_sds_prime_pow` /
     `period_sds_prime_pow_of_leftCyclicShift_ne` prove minimal period `p ^ n` for general
     `IsSelfDualSequence p S` whenever `S` is not invariant under shift by `p ^ (n - 1)`.

3. **Canonical step-multiplier restriction in Lemma `\label{lem:enumerateSDS}` (`STGC_NoBin.tex:426–435`, `arXiv:2607.13588v1`)**:
   The count $p^{p^{n-1} - n}$ enumerates canonical self-dual necklaces satisfying
   $S(j + p^{n-1}) = S(j) + 1$. Including arbitrary nonzero multipliers $c \in \mathbb{F}_p^\times$
   for $p \ge 3$ yields additional necklaces.
   - *Counterexample*: `Papers.arxiv_2607_13588.card_all_sds_necklaces_three_one_eq_two`
     (`Defs.lean`) proves that at `p = 3, n = 1` there are `2` minimal-period self-dual necklaces
     (`![0, 1, 2]` and `![0, 2, 1]`), whereas `3 ^ (3 ^ 0 - 1) = 1`.
   - *Resolution*: `card_canonical_sds_prime_pow` and `card_canonical_sdsOfWord_prime_pow` prove
     the exact count `p ^ (p ^ (n - 1) - n)` for canonical `sdsExtend` / `sdsOfWord` necklaces.

4. **Single necklace representative per period-`3 ^ n` SDS in Lemma `\label{lem:SDS_Z3}` (`STGC_NoBin.tex:452–515`, `arXiv:2607.13588v1`)**:
   The statement does not explicitly restrict to one representative word `X` per period-$3^n$ SDS
   necklace (though the proof at `STGC_NoBin.tex:474–475` notes this requirement). Using two
   distinct representatives `X₁ ≠ X₂` of the same necklace allows distinct `Y₁ ≠ Y₂` (with
   `Z 0 = 0`) to yield the same period-$3^{n+1}$ necklace.
   - *Counterexample*: `Papers.arxiv_2607_13588.exists_sds_three_lift_same_necklace_ne_Y`
     (`Defs.lean`) witnesses this collision at `p = 3, n = 1`.
   - *Resolution*: `sds_recursive_three_bijection` and `sds_recursive_prime_bijection` fix a
     section `σ` picking one representative per canonical necklace, yielding an exact bijection.

5. **Appendix B quinary seed table row `1` prefix typo (`STGC_NoBin.tex:1344–1347`, `arXiv:2607.13588v1`)**:
   The printed second row (index `1`) of the 125-row quinary table reads `020001211123222`: its
   first 5-digit block `02000` duplicates row `2` (`020001311124222`) and disagrees with its own
   `+1` and `+2` mod `5` shifted blocks `12111` and `23222`, which uniquely identify the prefix
   `01000`.
   - *Counterexample*: `Papers.arxiv_2607_13588.seedP5Raw_row1_errata` (`ExamplesAndDiff.lean`)
     proves the arithmetic mismatch in the verbatim 15-digit row `seedP5RawRow1` and the collision
     between rows `1` and `2` if `02000` is used verbatim.
   - *Resolution*: `seedP5PaperWords` uses the consistent prefix `01000`, from which
     `seedP5_initial`, `seedP5_P1`, `seedP5_P2`, `ex_stgc_five_five`, and
     `isRecursiveSeedArrangement_seedP5RecursiveWords` all verify in full.

6. **Return-jump distance of the naive 2-way ternary `Z`-splice (`STGC_NoBin.tex:990–1020`, `arXiv:2607.13588v1`)**:
   The sketched 2-way `Z`-splice equations `Y₂ - Y₁ = Z₁ - Z₂` and `X₂ - X₁ = Y₁ - Y₂` give
   Hamming distance `3` on the forward jump `(Z₁, Y₁, X₁) → (Z₂, Y₂, X₂)`, but yield Hamming
   distance `6 ≠ 3` on the reverse return jump `(Z₂, Y₂, X₁) → (Z₁, Y₁, X₂)`.
   - *Counterexample*: `Papers.arxiv_2607_13588.hammingDist_naive_two_way_z_splice_return_eq_six`
     and `Papers.arxiv_2607_13588.naive_two_way_z_splice_counterexample` (`RecursiveLift.lean`)
     prove that every triple obeying those naive equations with `hammingDist Z₁ Z₂ = 1` has return
     Hamming distance `6`.
   - *Resolution*: `RecursiveSlice.lean` and `RecursiveConstruction.lean` formalize a sound
     `(p + 1)`-level cyclic `(Z, Y)` slice-assembly and parity-alternated 2-way cycle-splicing
     step (`exists_recursiveSeedArrangement_succ`) for all odd primes `p ≥ 3`. To preserve this
     splicing invariant across all odd primes, `IsRecursiveSeedArrangement` augments `(P1)` and
     `(P2)` with the boundary normalization (`X 0 = 0`, `X (r - 1) = (0, …, 0, p - 1)`) and an
     interior 2-step constant-increment run `(a, a + 1, a + 2)` at coordinate `p ^ (t - 1) - 1`;
     both concrete seeds (`p = 3` at `t = 3` and `p = 5` at `t = 2`) satisfy this invariant, so the
     main infinite families `exists_fullPeriod_stgc_three` and `exists_fullPeriod_stgc_five` are
     completely unconditional.

## Module Map

### Shared Mathematical Foundations (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib/InformationTheory/Coding/SingleTrackGray.lean` | Left cyclic shifts, block extraction, minimal periods, cyclic/single-track/full-period Gray codes, `necklaceTable`, `selfDualBlockTable` |
| `PaperLib/InformationTheory/Coding/SelfDualSequence.lean` | Non-binary `IsSelfDualSequence`, `sdsExtend`, prime-power periodicity, canonical enumeration, and `polyDiffLift` lifting bijections |

### Paper Formalization (`Papers/arxiv_2607_13588/`)

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2607_13588.lean` | Root export module re-exporting all paper submodules |
| `Papers/arxiv_2607_13588/Defs.lean` | Section 1–2 & 3.1/3.3 theorems, `(P1)`/`(P2)`/`IsRecursiveSeedArrangement` interface, sharpness counterexamples 1–4 |
| `Papers/arxiv_2607_13588/ExamplesAndDiff.lean` | `(3, 3)` and `(4, 4)` examples, period-`9` `(P1)` impossibility, difference sequences, quinary seed verification and row-`1` prefix check |
| `Papers/arxiv_2607_13588/DiffEnumeration.lean` | General `m ≥ 2` minimal periodicity of unit-sum difference sequences and period-`m ^ 2` SDSs, zero-initial zero-sum bijection, `m ^ (m - 2)` necklace counts, and `(4, 4)` consecutive cyclic overlap |
| `Papers/arxiv_2607_13588/SeedTernary.lean` | Three-way interleaving and the `729`-word ternary period-`27` recursive seed arrangement giving a length-`9`, period-`3 ^ 9` full-period STGC |
| `Papers/arxiv_2607_13588/CycleSplice.lean` | `p`-way and 2-way list cycle-merging combinators |
| `Papers/arxiv_2607_13588/RecursiveLift.lean` | Nonzero ternary weight pair partitions, Newton difference basis vectors, necklace projection injectivity, and naive 2-way `Z`-splice analysis |
| `Papers/arxiv_2607_13588/RecursiveGrid.lean` | Newton parameter grid, lifted state adjacency, span invariants, and base-cycle coverage |
| `Papers/arxiv_2607_13588/RecursiveSlice.lean` | Codimension-two zero-slice Hamiltonian cycle assembly |
| `Papers/arxiv_2607_13588/RecursiveConstruction.lean` | Inductive seed-lifting theorem `exists_recursiveSeedArrangement_succ` |
| `Papers/arxiv_2607_13588/OptimalFamilies.lean` | Infinite `p = 3`, `p = 5`, and general seed-conditional full-period STGC families |
