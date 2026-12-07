# Linear-Time Verification of Rings and Fields (`arXiv:2608.07272`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Youlong Ding, *"Linear-Time Verification of Rings
and Fields"* (`arXiv:2608.07272`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Linear-Time Verification of Rings and Fields*
- **Author(s)**: Youlong Ding
- **Copyright**: Copyright © 2026 Youlong Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07272 (`arXiv:2608.07272v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Word-RAM Model

All algorithmic results (Lemma 3.4, Algorithms 1–4, Theorems 1.1, 4.1, 5.1, 5.2, 6.1, and
Corollary 1.2) are compiled to genuine deterministic, width-blind (`¬prog.ReadsWidth`),
randomness-free (`prog.IsRandFree`) standard-basis Word-RAM machine programs
`Program .standard r` from `Cslib.WordRAM` / `CslibFrontier` (`Realizes .exact`, `stripRand`,
and `UniformLinearTime .standard`).

- Input tables `A : Fin n → Fin n → Fin n` (for abelian-group verification) are encoded as
  `n :: encodeTable A` of length `1 + n²`; ring and field pairs `(A, M)` are encoded as
  `n :: (encodeTable A ++ encodeTable M)` of length `1 + 2n²`.
- Every deterministic verifier executes in `O(n²)` machine instructions (linear in input size
  `Θ(n²)`), and Lemma 3.4's cyclic-decomposition algorithm executes in `O(n log² n)` instructions.
- Every table predicate (`IsAbelianGroupTable`, `IsRingTable`, `IsFieldTable`) is proved
  equivalent to the existence of the corresponding Mathlib algebraic structure (`AddCommGroup`,
  `NonUnitalRing`, `Field`) on `Fin n`, with non-degenerate concrete witnesses
  `witness_zmod6_ring_not_field` (`ℤ/6ℤ`) and `witness_zmod5_field` (`𝔽₅`).

## Mapping of Compiled Source Results

Every compiled definition, lemma, algorithm, theorem, and corollary in
`main.tex` (excluding the commented-out `% \section{Open problems}`
draft block) is formalized 1-to-1 inside `namespace Papers.arxiv_2608_07272`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:intro-main`, lines 117–119) | `thm_intro_main`, `uniformLinearTime_ring` | `VerifyRing.lean` |
| Corollary 1.2 (`cor:intro-field`, lines 124–126) | `cor_intro_field`, `uniformLinearTime_field` | `VerifyField.lean` |
| Definition 3.1 (lines 330–335) | `IsAbelianGroupTable`, `isAbelianGroupTable_iff_nonempty_addCommGroup` | `Defs.lean` |
| Definition 3.2 (lines 338–341) | `IsRingTable`, `isRingTable_iff_nonempty_nonUnitalRing` | `Defs.lean` |
| Definition 3.3 (lines 343–348) | `IsFieldTable`, `isFieldTable_iff_nonempty_field` | `Defs.lean` |
| Lemma 3.4 (`lem:abelian-decomposition`, lines 351–370) | `lem_abelian_decomposition`, `cyclicDecompCore`, `cyclicDecompProg` | `CyclicDecomp.lean`, `CyclicDecompCore.lean` |
| Lemma 3.5 (`lem:odometer`, lines 385–404) | `lem_odometer_bijective`, `lem_odometer_step`, `lem_odometer_total_increments_le` | `Odometer.lean` |
| Algorithm 1 (`alg:verifyabelian`, lines 414–437) | `verifyAbelianCore`, `verifyAbelianProg` | `VerifyAbelian.lean` |
| Theorem 4.1 (`thm:abelian`, lines 439–458) | `thm_abelian`, `verifyAbelianCore_spec`, `uniformLinearTime_abelian` | `VerifyAbelian.lean` |
| Algorithm 2 (`alg:bilinear`, lines 521–548) | `verifyDistributiveProg`, `verifyDistributiveFullProg` | `VerifyRingRowsProg.lean`, `VerifyRing.lean` |
| Theorem 5.1 (`thm:bilinear`, lines 550–555) | `thm_bilinear`, `verifyDistributiveProg_spec` | `VerifyRing.lean`, `VerifyRingSpec.lean` |
| Algorithm 3 (`alg:main`, lines 627–641) | `verifyRingCore`, `verifyRingProg` | `VerifyRing.lean` |
| Theorem 5.2 (`thm:main`, lines 674–677) | `thm_main`, `verifyRingCore_spec`, `uniformLinearTime_ring` | `VerifyRing.lean` |
| Algorithm 4 (`alg:field`, lines 771–786) | `verifyFieldCore`, `verifyFieldProg` | `VerifyField.lean` |
| Theorem 6.1 (`thm:field`, lines 748–751) | `thm_field`, `verifyFieldCore_spec`, `uniformLinearTime_field` | `VerifyField.lean` |

## Module Structure

- `Papers/arxiv_2608_07272/Defs.lean`: Table definitions (Definitions 3.1–3.3), Mathlib
  correspondences, mixed-radix tuple groups, Word-RAM encodings, and concrete witnesses.
- `Papers/arxiv_2608_07272/Odometer.lean`: Odometer Lemma (Lemma 3.5), `≤ 2n` carry-increment
  amortization, rebuilt multiplication `M̃`, biadditivity characterization, and generator-triple
  associativity reduction.
- `Papers/arxiv_2608_07272/AbelianMath.lean`: Finite abelian group decomposition mathematics
  (Lagrange, Bézout, Cauchy, `p`-group cyclic lifting) and logarithmic bounds.
- `Papers/arxiv_2608_07272/MemoryLayout.lean`: Scratch memory layout, `TableLoaded` /
  `RingTablesLoaded`, `fillRange`, `copyRange`, and `O(log m)` repeated-doubling `nsmulAProg`.
- `Papers/arxiv_2608_07272/CyclicDecompProg.lean`, `ExtendCosetsProg.lean`,
  `CyclicDecompCore.lean`, `CyclicDecompSpec.lean`, `ExtendCosetsSpec.lean`,
  `CyclicDecomp.lean`: `O(n log² n)` Word-RAM cyclic decomposition (Lemma 3.4).
- `Papers/arxiv_2608_07272/OdometerProg.lean`, `VerifyAbelianProg.lean`,
  `VerifyAbelianSpec.lean`, `VerifyAbelian.lean`: Word-RAM odometer subroutines, Algorithm 1,
  Theorem 4.1, and `uniformLinearTime_abelian`.
- `Papers/arxiv_2608_07272/VerifyRingProg.lean`, `VerifyRingRowsProg.lean`,
  `VerifyRingSpec.lean`, `VerifyRing.lean`: Algorithms 2 and 3, Theorems 1.1, 5.1, and 5.2, and
  `uniformLinearTime_ring`.
- `Papers/arxiv_2608_07272/VerifyField.lean`: Algorithm 4, Corollary 1.2, Theorem 6.1, and
  `uniformLinearTime_field`.
- `Papers/arxiv_2608_07272.lean`: Root re-export module.
