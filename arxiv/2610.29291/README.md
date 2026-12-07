# Counting and Constructing Latin Tableaux (`arXiv:2610.29291`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting and constructing Latin tableaux* by Spencer Daugherty, Michaela
Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, and Storey Peacock
(`arXiv:2610.29291v1`, https://arxiv.org/abs/2610.29291v1).

## Source & Attribution

- **Title**: *Counting and constructing Latin tableaux*
- **Author(s)**: Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock
- **Copyright**: Copyright © 2026 Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29291v1 (`arXiv:2610.29291v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: the arXiv metadata record spells the second author's surname `Fahnesock`, whereas the
source preprint text spells it `Fahnestock`; `Fahnestock` is used consistently across this
formalization.)*

## Mathematical Scope

- **Canonical carriers & open conjectures**: Foundational definitions (`YoungDiagram.IsSubpartition`,
  `YoungDiagram.IsLowerSubpartition`, `YoungDiagram.IsWide`, `YoungDiagram.LatinTableauOfType`,
  `YoungDiagram.LatinTableau`, `YoungDiagram.IsLatin`, `YoungDiagram.ltCount`,
  `Nat.Partition.IsWide`, `Nat.Partition.IsLatin`), Reiner's theorem (`YoungDiagram.IsLatin.isWide`),
  and the Chow–Fan–Goemans–Vondrák conjecture (`YoungDiagram.WPCFreeMatroidsConjecture`) live in
  `PaperLib.Combinatorics.Young.WidePartition`, alongside `Matroid.RotaBasisConjecture` and
  `Module.RotaBasisConjecture` from `PaperLib`. Paper-specific Section 6 conjectures
  (`BoxMonotonicityConjecture`, `SingleColAddConjecture`, `NearStaircase33CountConjecture`) and
  `DisjointBasesMatroidRota` are defined in `Papers/arxiv_2610_29291/OpenProblems.lean`, with
  conditional implications (`isLatin_diagram655331_of_boxMonotonicity`,
  `isLatin_nearStaircase33_of_countConjecture`) taking the corresponding conjecture explicitly as a
  hypothesis binder. Concrete list-specified shapes use `YoungDiagram.ofRowLens`, and row insertion
  uses `YoungDiagram.insertRow`.
- **Empirical census table**: Table 1 (`tab:vals`, Section 1), which reports computer-generated
  comparison counts of wide partitions of sizes `21 ≤ n ≤ 28` covered by various combinations of
  literature theorems, is a non-theorem census summary; Table 2's concrete smallest-shape witnesses
  (`(5, 4, 4, 2, 1)`, `(7, 5, 4, 3, 3)`, `(8, 8, 6, 4, 4, 2, 2)`, `(9, 9, 8, 7, 6, 6)`) are all
  formally proved Latin in `Monotonicity.lean` and `CountsAndCounterexamples.lean`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2610_29291` and are exported by
`Papers/arxiv_2610_29291.lean`:

| Module | Contents |
|:--- |:--- |
| `Basic.lean` | Paper-specific Section 2 helpers built on `PaperLib.Combinatorics.Young.WidePartition`: partwise addition (`partAdd`), decomposability (`IsDecomposable`), square corners (`HasSquareCorner`), and single-column diagrams (`singleCol`). |
| `WideStructure.lean` | Lower-subpartition criterion (`isWide_iff_forall_isLowerSubpartition`), Chow–Fan–Goemans–Vondrák wide-partition properties (1)–(4) (Proposition 2.4), tight part/length bounds (Propositions 2.7 and 2.8), Latin fillings on strict and top-repeated diagrams (Lemma 2.9), decomposability obstructions (Propositions 2.10 and 2.11), and staircase characterization. |
| `Families.lean` | Squarish partitions via Borodin–Kostochka–Woodall bipartite edge list coloring (Theorem 3.1), nearly-strict partitions with one repeated part and an avoided gap (Theorem 3.2), gcd-multiplicity partitions and scaled diagrams (Theorem 3.4, Corollary 3.6), and the Durfee-size bound on odd parts for symmetric Latin tableaux (Proposition 3.7). |
| `Examples.lean` | `rowLen_ofRowLens_eq_getD`, `listIsWideBool`, and concrete Section 2–3 examples on `YoungDiagram.ofRowLens` (`(4, 2, 2) ⊴ (3, 3, 1)`, subpartitions, `(4, 1, 1)` non-wide, wide partitions of `6`, `LT((3, 2)) = 6`, `(7, 5, 5, 4, 2)`, `(6, 4, 4, 2, 2)`), plus proof that self-conjugate `(7, 7, 5, 5, 4, 2, 2)` admits no symmetric Latin tableau. |
| `Enumeration.lean` | Sub-permutation matrix sequence bijection (Lemma 4.1), main inclusion–exclusion row-permanent enumeration formula (Theorem 4.2), and Shao–Wei rectangular and square permanent specializations (Corollary 4.3). |
| `EnumerationSpecial.lean` | Two-row derangement-type sum (Proposition 4.4), staircase uniqueness `LT(λ) = 1 ↔ λ = staircase k` (Proposition 4.5), and extended staircase count `t! (t + 1)^k` (Proposition 4.6). |
| `ReducedTableaux.lean` | Equivalence between `LatinTableau (rectDiagram n n)` and `LatinSquare (Fin n)`, Example 1.1 (`LT((3)^3) = 12`), total counts `totalLtCount`, column-reduced and row-reduced Latin tableaux (Definition 4.7), and multiplicity-factorial formulas (Proposition 4.8). |
| `Monotonicity.lean` | Single-box bottom-row deletion via `YoungDiagram.insertRow` (`ltCount_insertRow_one_le`, Proposition 5.1), Hall's-theorem top-row extension (Proposition 5.2, Corollary 5.3) and the `(k, 5, 4, 3, 3)` Latin family (`k ≥ 7`), row-erasure availability-matrix permanent expansion (Lemma 5.4), and top-row single-box addition (Proposition 5.5). |
| `CountsAndCounterexamples.lean` | Verified column-mask dynamic programming evaluator (`ltCount_ofRowLens_eq_evalLtCount`), Table 2 witnesses, `LT(2) = 2` and `LT(3) = 7`, exact counts `LT((5, 4, 3, 3)) = 144` and `LT((6, 5, 4, 3, 3)) = 576`, and all four Section 5 wide-partition non-monotonicity counterexamples (including `(6, 5, 3, 2, 1)` vs `(7, 4, 3, 2, 1)` at `n = 17`). |
| `TotalCounts.lean` | Verified evaluations `LT(4) = 30`, `LT(5) = 144`, `LT(6) = 857`, `LT(7) = 5874`, `LT(8) = 46342`, and `LT(9) = 410216` (`totalLtCount_four` through `totalLtCount_nine`, Section 4). |
| `OpenProblems.lean` | Conjecture 1.3 (`DisjointBasesMatroidRota`, equivalence with `Matroid.RotaBasisConjecture`, vector-space specialization) and Conjectures 6.1–6.3; explicit filling, non-wide single-box predecessors, and forced `{4, 5, 6}` / `{1, 2, 3}` top-row split for `(6, 5, 4, 3, 3)`; wideness of all six Section 6 test shapes. |
