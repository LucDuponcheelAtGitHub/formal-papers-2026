# Proliferating Series by Jean Barraqué (`arXiv:2601.22176v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Isabel Tardón and Pablo
Martín-Santamaría, *Proliferating series by Jean Barraqué: a study and classification in
mathematical terms* (`arXiv:2601.22176v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope and Results

All mathematical definitions, structural characterizations, inductive constructions, equivalence
classifications, and concrete examples in Sections 3–5 and Figures 1–3, 7, and 8 of
`SeriesProliferantes2.tex` are formalized without `sorry` on canonical `Fin n`, `ZMod n`,
`Equiv.Perm`, and `Equiv.Perm.fullCycleType` carriers:

- **`Papers/arxiv-2601.22176/Defs.lean`** (Sections 3, 3.1, 3.2, 4.3 intro):
  `Series n` (`Fin n ≃ ZMod n`), normalized series (`s 0 = 0`), proliferating permutations
  `proliferatingPerm`, iterated proliferations `iterateProliferation`, order-as-lcm formulas, the
  classical serialism transformations `P`, `I`, `R`, `RI`, `IR`, commutativity of transposition
  with inversion and retrogradation, non-commutativity of inversion and retrogradation, the exact
  duality `riToIREquiv` between `RI_t` and `IR_{-t}`, and the cycle-structure predicates.
- **`Papers/arxiv-2601.22176/PrimesInversion.lean`** (Sections 4.1, 4.2, 4.4 intro, 4.4.1, 4.4.2):
  Complete order and cycle-structure analysis for inversion `I` (`orderOf ≤ 2`, with order `1` iff
  `n = 1 ∨ (n = 2 ∧ t = 0)`) and primes `P` (`gcd(n, t)` cycles of length `n / gcd(n, t)`),
  `gcd(n, t)`-invariance and shift-invariance for retrogradation `R`, the `t = 0` involution case,
  and the multiplicity-preserving bijection between `R` at `t = n / 2` (even `n`) and `RI` at odd
  transpositions.
- **`Papers/arxiv-2601.22176/RetrogradeInversion.lean`** (Sections 4.3.1–4.3.4):
  Self-inverse and center-position fixed-point counts, dihedral orbit theory for products of two
  involutions `ι * ρ`, and complete if-and-only-if cycle-structure characterizations for all four
  `RI` regimes: (`n` even, `t` odd), (`n` even, `t` even), (`n` odd, `t = 0`), and (`n` odd,
  `t ≠ 0`).
- **`Papers/arxiv-2601.22176/GeneralizedTransposition.lean`** (Section 4.4.4):
  Generalized transpositions (`Perm (Fin n)`), single-element deletion/insertion and swap
  factorization, general cycle merge/split formulas, and the exact even-to-odd and odd-to-even
  inductive transitions for generalized proliferating permutations.
- **`Papers/arxiv-2601.22176/RetrogradeCoprime.lean`** (Section 4.4.3):
  Complete if-and-only-if characterization of obtainable cycle structures for `R` when
  `gcd(n, t) = 1` via Condition 1 (`μ.card ≤ n / 2 + 1`) and Condition 2 (parity of even-length
  cycles according to `n mod 4`), proved by induction with the strengthened central-cycle theorem
  for odd `n ≥ 3`.
- **`Papers/arxiv-2601.22176/Classification.lean`** (Section 5):
  Elementary classification operations (i)–(iv) and equivalence relations `RIEquiv`,
  `RIEquivNormalized`, and `REquiv`, centralizer generation, soundness and completeness proving
  that `RI` equivalence classes coincide with obtainable cycle structures (both on all series and
  on normalized series at `t = 0`), and the `n = 8, t = 1` counterexample
  `[0, 1, 2, 3, 5, 4, 7, 6]` vs. `[0, 1, 2, 3, 5, 7, 4, 6]` showing failure of the reciprocal for
  `R`.
- **`Papers/arxiv-2601.22176/Examples.lean`** (Figures 1, 2, 3, 7, 8, Section 4.3 examples,
  Section 4.4.2 corollary, and formalization notes):
  Explicit verifications of Webern Op. 21/Op. 28, Barraqué's *...Au Delà du Hasard*, the `n = 7`
  `RI`/`IR` comparison, all Section 4.3 illustrative examples, the exact enumeration of all 16
  dodecaphonic (`n = 12, t = 0`) `RI` cycle structures of order `> 2` in Figure 7, the *"Accent in
  Pink"* series in Figure 8, and Lean 4 counterexamples and amended statements for two minor typographical formalization notes
  documented in `## Formalization Notes`.

Appendix A of the source paper consists of utility Python scripts for enumerating and printing
proliferating series and carries no additional mathematical theorems.

## Formalization Notes

This note records two minor discrepancies identified in the compiled source of Isabel Tardón and
Pablo Martín-Santamaría, *Proliferating series by Jean Barraqué: a study and classification in
mathematical terms* (`arXiv:2601.22176v1`, `SeriesProliferantes2.tex`
and accompanying figures). Both are local typographical slips that do not affect any main theorem
of the paper; each has a counterexample formalized in its literal printed form and paired with a sharp
verified repair in `Papers/arxiv-2601.22176/Examples.lean`.

1. **Figure 7 (`fig:Classification`, `classification_fix_fix.pdf`, referenced at `SeriesProliferantes2.tex:637–643`), Row 5 (`[{4}, {4}, {4}]`)**:
   - **Printed discrepancy**: The fifth entry in the left column of Figure 7 prints the series
     `[0, 1, 2, 3, 4, 5, 8, 7, 10, 9, 6, 11]` labeled with cycle structure `[{4}, {4}, {4}]` under
     `RI` with `n = 12, t = 0`. This series is a duplicate of Row 4 (`[{2}, {2}, {2}, {2}, {4}]`)
     and actually produces cycle structure `[{2}, {2}, {2}, {2}, {4}] ≠ [{4}, {4}, {4}]`.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2601_22176.erratum_fig7_row5_disproof` proves
     `(ppRI 0 classRow5Printed).fullCycleType = {2, 2, 2, 2, 4}` and
     `(ppRI 0 classRow5Printed).fullCycleType ≠ {4, 4, 4}`.
   - **Formalization**: `Papers.arxiv_2601_22176.erratum_fig7_row5_repair` verifies that the
     normalized series `classRow5Repaired = [0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6, 11]` realizes
     `(ppRI 0 classRow5Repaired).fullCycleType = {4, 4, 4}`. All other 15 rows of Figure 7 are
     verified verbatim in `Papers.arxiv_2601_22176.fig7_accurate_rows`.

2. **Section 4.3.1 (`SeriesProliferantes2.tex:326`), prose parity slip for `t`**:
   - **Printed discrepancy**: Within Subsection 4.3.1 (*"When $n$ is even and $t$ is odd"*,
     `SeriesProliferantes2.tex:322`), line 326 writes: *"the PP that we obtain after applying IR and
     an even number of transpositions to a series with an even number of notes cannot have two
     inverses in the same cycle."* Taken literally for even `t` (and even `n`), this is false: when
     `n` and `t` are both even, the unique inversion-invariant cycle contains both self-inverses and
     pairs every other note in that cycle with its inverse.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2601_22176.erratum_sec431_even_t_disproof` exhibits a
     normalized series at `n = 4, t = 0` (`[0, 1, 2, 3]`) and the non-self-inverse note `1` whose
     inverse `3 = -1` lies in the same cycle of `ppRI 0`.
   - **Formalization**: Replacing *"even number of transpositions"* with *"odd number of
     transpositions"* (matching the subsection title, line 325, and the proof at lines 328–340) is
     proved in `Papers.arxiv_2601_22176.not_sameCycle_invTransPerm_of_even_odd`.

## Source & Attribution

- **Title**: *Proliferating series by Jean Barraqué: a study and classification in mathematical terms*
- **Author(s)**: Isabel Tardón, Pablo Martín-Santamaría
- **Copyright**: Copyright © 2026 Isabel Tardón, Pablo Martín-Santamaría (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22176 (`arXiv:2601.22176v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
