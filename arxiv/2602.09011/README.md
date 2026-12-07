# Counting Barcodes with the same Betti Curve (`arXiv:2602.09011v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counting Barcodes with the same Betti Curve*
- **Author(s)**: Henry Ashley, Håvard Bakke Bjerkevik, Justin Curry, Riley Decker, Robert Green
- **Copyright**: Copyright © 2026 Henry Ashley, Håvard Bakke Bjerkevik, Justin Curry, Riley Decker, Robert Green (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09011 (`arXiv:2602.09011v1`); arXiv math.AT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All definitions, propositions, lemmas, theorems, corollaries, and concrete fiber counts from `arXiv:2602.09011v1` are formalized in the namespace `Papers.arxiv_2602_09011` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Barcodes and Betti curve fibers** (`Papers/arxiv_2602_09011/Barcodes.lean`):
  - `BettiCurve n` (`Fin n → ℕ`), `Interval n` (`{p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}`), `Barcode n` (`Multiset (Interval n)`), and `bettiCurve : Barcode n → BettiCurve n`.
  - Surjectivity of the Betti curve map via unit-length bars (`unitBarcode`, `bettiCurve_surjective`), finiteness of every fiber (`BarcFiber β`, `instFintypeBarcFiber`), and equivalence with interval-indicator multiplicity sums (`bettiCurve_eq_sum_count`, `barcFiberEquivIndicatorSum`).
- **Representation theory of type-$A_n$ quivers** (`Papers/arxiv_2602_09011/TypeAQuivers.lean`, `Papers/arxiv_2602_09011/BarcodeQuiverEquiv.lean`):
  - Equivalence between `QuiverRep k (LineQuiver n)` and functors `Fin n ⥤ ModuleCat k` (`pathsLineQuiverEquivFin`, `quiverRepLineQuiverEquivFunctorFin`).
  - **Theorem 2.1** (Azumaya–Krull–Remak–Schmidt for pointwise finite-dimensional quiver representations over a field): `isKrullSchmidt_finDimQuiverRep`, `exists_indecomposable_iso_biproduct_finDim`, and `exists_equiv_iso_of_iso_biproduct_finDim`.
  - **Theorem 2.2** (Gabriel's theorem for equioriented type $A_n$ quivers `TauCeti.LineQuiver n`): classification of indecomposable finite-dimensional representations as interval representations (`exists_iso_intervalRep_of_indecomposable`, `existsUnique_iso_intervalRep_of_indecomposable`) and explicit bijections with intervals (`indecomposableLineQuiverEquivInterval`) and positive roots of type $A_n$ (`indecomposableLineQuiverEquivPosRootsTypeA`).
  - Barcode decomposition of finite-dimensional representations and dimension-fiber equivalences (`repOfBarcode`, `existsUnique_barcode_iso_of_isFinDim`, `skeletonFinDimLineQuiverEquivBarcode`, `skeletonFinDimLineQuiverFiberEquivBarcFiber`, `functorFinFiberEquivBarcFiber`, `card_functorFinFiber_eq`).
- **Type-$A_n$ root systems, Theorem A, and Example 2.6** (`Papers/arxiv_2602_09011/KostantAndQuivers.lean`):
  - **Theorem A** (`card_barcFiber_eq_kostantPartition` via `barcFiberEquivKostantPartition`): $|\mathbf{Barc}(\beta)| = K\bigl(\sum_{i=1}^n \beta_i \alpha_i\bigr)$, together with **Example 2.6** (`kostantPartition_example_2_6`, $K(\alpha_1 + 2\alpha_2 + \alpha_3) = 5$).
- **Schmidt–Bincer recursive formula and concrete counts** (`Papers/arxiv_2602_09011/Recursive.lean`):
  - Young-diagram containment `FitsUnder Y β` ($Y \sqsubset \beta$, `fitsUnder_iff_ne_zero`) and unique initial-interval decomposition (`initialIntervalsBarcode`, `eq_initialIntervalsBarcode_of_startsAtZero`, `existsUnique_barcode_startsAtZero`).
  - **Theorem 2.7** (`barcFiberEquivSigma`, `schmidt_bincer_recursion`, `schmidt_bincer_recursion_tail`): $|\mathbf{Barc}(\beta)| = \sum_{Y \sqsubset \beta} |\mathbf{Barc}(\beta - Y)|$ and length reduction via `tailBetti`.
  - Concrete evaluations: `card_barcFiber_121` ($5$), `card_barcFiber_232` ($13$, Figure 1), and `card_barcFiber_23111` ($32$, Section 4).
- **Magic juggling sequences, Theorem B, and Corollary 3.5** (`Papers/arxiv_2602_09011/JugglingSequences.lean`, `Papers/arxiv_2602_09011/JugglingBijection.lean`):
  - Zero-padded integer juggling states (`JugglingState := ℕ →₀ ℤ`), valid transitions (`IsValidTransition`, `isValidTransition_iff`), magic juggling sequences (`IsMagicJugglingSeq`), entrywise characterization (**Observation 2.9**, `isMagicJugglingSeq_iff`, `isMagicJugglingSeq_iff_of_isJugglingState`), and finiteness of endpoint-constrained fibers (`instFintypeMagicJugglingSeq`).
  - Differential $\delta(\beta)$ (`bettiDiff`, `bettiDiffState`), $i$-truncation $\tau_i(B)$ (`truncateBarcode`), juggling map $\sigma$ (`jugglingSeqOfBarcode`), and **Lemma 3.4** (`jugglingSeqOfBarcode_zero`, `jugglingSeqOfBarcode_last`, `jugglingSeqOfBarcode_succ_sub`, `jugglingSeqOfBarcode_sub_of_pos`; see `## Formalization Notes` for the $j = 0$ index bound).
  - **Theorem B** (`barcodeEquivMagicJugglingSeqLe`, `barcFiberEquivMagicJugglingSeq`, `barcFiberEquivMagicJugglingSeq_coe_eq`): bijections $\mathbf{Barc}(n) \simeq \mathrm{JS}(\le n+1, \langle 0 \rangle, n)$ and $\mathbf{Barc}(\beta) \simeq \mathrm{JS}(\langle \delta(\beta) \rangle, \langle 0 \rangle, n)$.
  - **Theorem 2.11** (`kostantPartition_eq_card_magicJugglingSeq`, with standard-basis identification `weightToStdBasis_eq_sum_simple`, `weightToStdBasis_pairing_coroot`) and **Corollary 3.5** (`magicJugglingSeqFullEquivTruncated`, `card_barcFiber_eq_kostantPartition_via_juggling`): recovery of $|\mathbf{Barc}(\beta)| = K(\mu)$ via magic juggling sequences.

## Formalization Notes

1. **Lower index bound in Lemma 3.4(iii) (`arxiv-version-v1.tex:701`, `arXiv:2602.09011v1`)**:
   - Lemma 3.4(iii) states that for a barcode $B$ with multiplicity $b_{i,j}$ for $[i, j)$ and $\delta(B^i) = \langle s^i_1, s^i_2, \dots, s^i_{n+1} \rangle$ (with $s^i_k = 0$ for $k < 1$ and $k > n+1$), one has $s^i_j - s^{i-1}_{j+1} = b_{i, i+j}$ for all $i \in \{1, \dots, n\}$ and all $j \ge 0$. At $j = 0$, the convention $s^i_0 = 0$ gives $s^i_0 - s^{i-1}_1 = -s^{i-1}_1 = -\delta(B^{i-1})_1$, which equals minus the number of bars in $B$ starting at $i$ (`Papers.arxiv_2602_09011.jugglingSeqOfBarcode_j_zero_eq`), whereas $b_{i,i} = 0$ because intervals $[a, b)$ satisfy $a < b$.
   - For $n = 1$ and $B = \{[1, 2)\}$ (`Interval.unit ⟨0, Nat.zero_lt_one⟩`), at $i = 1$ and $j = 0$ we have $s^1_0 - s^0_1 = -1 \neq 0 = b_{1,1}$, witnessed by `Papers.arxiv_2602_09011.lemma_bijection_j_zero_counterexample` (`Papers/arxiv_2602_09011/JugglingSequences.lean`).
   - Restricting to $j \ge 1$ (equivalently indexing by $k = j - 1 \ge 0$ in 0-based coordinates), the identity $s^i_{k+1} - s^{i-1}_{k+2} = b_{i, i+k+1}$ holds for all $1 \le i \le n$ and $k \ge 0$, which is the exact range needed for nonempty intervals $[i, i+j)$ and in the proof of Theorem B (`\label{thm:bijection}`; the matching $j \ge 0$ index slip appears at `arxiv-version-v1.tex:749`, where Observation 2.9(ii) gives $t^i_j - t^{i-1}_{j+1} \ge 0$ for $j \ge 1$). This repaired identity is proved in `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_succ_sub` and `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_sub_of_pos`, and `barcodeOfSeq` reconstructs multiplicities over nonempty intervals ($j \ge 1$).

## Section-to-Module Map

| Paper Section | Source Labels | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1.2 (Problem Statement) | `\label{sec:problem_statement}`, Defs. 1.1–1.2, Fig. 1 | `Barcodes.lean`, `TypeAQuivers.lean`, `BarcodeQuiverEquiv.lean`, `Recursive.lean` | `BettiCurve`, `Interval`, `Barcode`, `bettiCurve`, `bettiCurve_surjective`, `BarcFiber`, `quiverRepLineQuiverEquivFunctorFin`, `functorFinFiberEquivBarcFiber`, `card_barcFiber_232` |
| Section 2.1 (Representation Theory) | `\label{sec_rep_theory}`, Thms. 2.1–2.2 | `TypeAQuivers.lean`, `BarcodeQuiverEquiv.lean` | `isKrullSchmidt_finDimQuiverRep`, `exists_indecomposable_iso_biproduct_finDim`, `exists_equiv_iso_of_iso_biproduct_finDim`, `exists_iso_intervalRep_of_indecomposable`, `indecomposableLineQuiverEquivPosRootsTypeA`, `skeletonFinDimLineQuiverEquivBarcode` |
| Section 1.3 & Section 2.2 (Kostant Partition Function) | `\label{thm:barc_counting_is_kostant}`, Defs. 2.3–2.5, Ex. 2.6 | `KostantAndQuivers.lean` | `bettiWeight`, `barcFiberEquivKostantPartition`, `card_barcFiber_eq_kostantPartition`, `kostantPartition_example_2_6` |
| Section 2.3 (A Recursive Formulation) | `\label{sec_recursive}`, Thm. 2.7 | `Recursive.lean` | `FitsUnder`, `fitsUnder_iff_ne_zero`, `barcFiberEquivSigma`, `schmidt_bincer_recursion`, `schmidt_bincer_recursion_tail`, `card_barcFiber_121` |
| Section 2.4 & Section 3 (Juggling Sequences & Bijection) | `\label{sec_juggling}`, Defs. 2.8, 2.10, 3.1–3.3, Obs. 2.9, Thm. 2.11, Lem. 3.4, Thm. B, Cor. 3.5 | `JugglingSequences.lean`, `JugglingBijection.lean` | `IsMagicJugglingSeq`, `isMagicJugglingSeq_iff`, `jugglingSeqOfBarcode`, `jugglingSeqOfBarcode_succ_sub`, `lemma_bijection_j_zero_counterexample`, `barcodeEquivMagicJugglingSeqLe`, `barcFiberEquivMagicJugglingSeq`, `kostantPartition_eq_card_magicJugglingSeq`, `card_barcFiber_eq_kostantPartition_via_juggling` |
| Section 4 (Discussion) | `|\mathbf{Barc}(2,3,1,1,1)| = 32` | `Recursive.lean` | `card_barcFiber_23111` |
