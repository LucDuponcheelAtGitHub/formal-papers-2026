# Formalization of *A counterexample to the Etzion--Silberstein conjecture* (`arXiv:2608.08478v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

- **Paper**: Jitendra Prajapati, *A counterexample to the Etzion--Silberstein conjecture*, `arXiv:2608.08478v2` (2026).

## Source & Attribution

- **Title**: *A counterexample to the Etzion-Silberstein conjecture*
- **Author(s)**: Jitendra Prajapati
- **Copyright**: Copyright © 2026 Jitendra Prajapati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08478 (`arXiv:2608.08478v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization establishes every compiled definition, lemma, proposition, theorem, corollary, and remark in Jitendra Prajapati's *A counterexample to the Etzion--Silberstein conjecture* (`arXiv:2608.08478v2`), culminating in a direct refutation of the canonical conjecture statement `RankMetric.EtzionSilbersteinConjecture` (`Papers.arxiv_2608_08478.not_etzionSilbersteinConjecture`).

All declarations live strictly in `namespace Papers.arxiv_2608_08478` and are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems, zero `sorry`, and zero external SAT-oracle trust assumptions:
- The classification of binary `[4 × 4, 4, 4]` spread codes into three left--right equivalence classes (cited in Section 4 from de la Cruz--Kiermaier--Wassermann--Willems 2016, Example 1(b)) is proved unconditionally from first principles in Lean (`SpreadData.lean`, `SpreadClassification.lean`).
- The exact computational exhaustion of Proposition 5 (Section 5) is verified inside the Lean 4 kernel via a pure binary-trie LRAT checker (`RefutationChecker.lean`, `RefutationData0.lean`, `RefutationData1.lean`, `Refutation.lean`) together with dual-coset rank-`≥ 3` filtering and `Aut_LR(spreadField)` orbit-reduction certificates (`KernelFilterNonField.lean`, `KernelFilterField.lean`).

## Scope Notes

- **Canonical carriers**: Built directly on `RankMetric.FerrersDiagram`, `RankMetric.IsFerrersCode`, `RankMetric.IsMFDCode`, `RankMetric.EtzionSilbersteinConjectureFor`, `RankMetric.EtzionSilbersteinConjecture` (from `PaperLib.InformationTheory.Coding.FerrersDiagram`), and `RankMetric.traceInner`, `RankMetric.delsarteDual` (from `PaperLib.InformationTheory.Coding.Gabidulin`). Rectangular Ferrers diagrams `RectFerrersDiagram m n` (top-left justified, matching the paper's column-height convention `(c₁, ..., cₙ)`) are bridged explicitly to `RankMetric.FerrersDiagram (max m n)` via `toSquare` and `embedToSquare`, preserving `nuMin` and existence of MFD codes (`etzionSilbersteinConjectureFor_toSquare_iff`).
- **References to unrefereed preprint `[CN26]` (`arXiv:2604.27868`)**:
  - In **Corollary 11 (`cor:every-distance`)**, the primary statement (existence of a counterexample over $\mathbb{F}_2$ at every minimum rank distance $d \ge 3$) is proved unconditionally for both rectangular (`exists_counterexample_every_distance`) and canonical square `RankMetric.FerrersDiagram` (`exists_square_counterexample_every_distance`) carriers, alongside unconditional existence of a cell-count-minimal failing diagram (`exists_minimal_counterexample_every_distance`). Because the specific reducibility preorder of the unrefereed preprint `[CN26]` (`arXiv:2604.27868`) is not defined in `main.tex`, the second sentence ("Moreover, one can choose an irreducible Ferrers-diagram pair") is formalized faithfully via the exact reachability + forward MFD-transport reduction theorem (`exists_irreducible_counterexample_of_mfdTransport`) capturing the proof's use of `[CN26, Prop. 3.1 & Cor. 3.13]`, with a concrete non-vacuous instantiation (`exists_subdiagram_irreducible_counterexample_every_distance`).
  - The brief unnumbered citation remark after Corollary 6 (`main.tex` lines 394--396) pointing to the puncturing--inclusion MRD conjecture in `[CN26, Conjecture 7.4]` is an external cross-reference to that unrefereed preprint and is not defined in `main.tex`.
- **Spread-code classification**: `exists_lrEquiv_three_spreads` establishes the exhaustive classification of all binary `[4 × 4, 4, 4]` spread codes into the three left--right equivalence classes `spreadField`, `spreadII`, and `spreadIII` (all that enters the proof of Theorem 1); pairwise distinctness of the three classes and the auxiliary normalized orbit counts (`336`, `2800`, `16800`) mentioned in prose are not formalized.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2608_08478.lean` | Top-level re-export umbrella |
| `Papers/arxiv_2608_08478/Defs.lean` | `RectFerrersDiagram`, bridge to `RankMetric.FerrersDiagram`, `kappa`, `diagramE`, `diagramF6`, `diagramE4`, `diagramE5`, `IsBinaryMRD12`, `IsKernelLiftTriple`, `HasKernelLift`, `LREquiv`, `IsSpreadCode4`, `matOfUInt16`, `spreadField`/`II`/`III`, `mrdField`/`II`/`III` |
| `Papers/arxiv_2608_08478/LowerBound.lean` | Section 6 dimension-`11` binary code `codeE11` (`0^1 3^605 4^1098 5^344`), plus Remark 8 (`codeE4`, `codeE5`) |
| `Papers/arxiv_2608_08478/RowCone.lean` | Proposition 9 (`rowCone`, `nuMin_rowCone`, `kappa_rowCone`, `proposition_rowCone` over any field) and `diagramEt` / `codeEt` family with exact rank distributions |
| `Papers/arxiv_2608_08478/Reduction.lean` | Lemma 2 (`exists_code_diagramE_12_3_iff_kernelLift`), left--right invariance, Lemma 3 (`isSpreadCode4_delsarteDual`), Lemma 4 (`finrank_inter_killSubspace_eq_two`, `rankTwoCount_eq_105`), and the dual rank-`≥ 3` criterion (`rank_ge_three_of_mem_delsarteDual_of_kernelLift`) |
| `Papers/arxiv_2608_08478/SpreadData.lean` | Bit-level matrix certificates for the 3-class spread classification |
| `Papers/arxiv_2608_08478/SpreadClassification.lean` | Unconditional proof of `isSpreadCode4_spread{Field,II,III}` and `exists_lrEquiv_three_spreads` |
| `Papers/arxiv_2608_08478/KernelFilterNonFieldData.lean` | Packed 4,096-coset rank-`≤ 2` certificates for classes II and III |
| `Papers/arxiv_2608_08478/KernelFilterNonField.lean` | Dual-coset filtering framework and proofs of `not_hasKernelLift_mrdII` and `not_hasKernelLift_mrdIII` |
| `Papers/arxiv_2608_08478/RefutationChecker.lean` | Pure-kernel binary-trie LRAT, bit-matrix, `2×2` minor, and `GL(2,2)` stabilizer checker |
| `Papers/arxiv_2608_08478/RefutationData0.lean` | Trimmed LRAT + stabilizer certificate for field orbit 0 (`(0x013f, 0x026d)`, size 30) |
| `Papers/arxiv_2608_08478/RefutationData1.lean` | Trimmed LRAT + stabilizer certificates for field orbits 1--3 (`(0x013f, 0x06a4)`, `(0x014c, 0x028b)`, `(0x014c, 0x06be)`, sizes 5, 30, 5) |
| `Papers/arxiv_2608_08478/Refutation.lean` | Soundness of `checkOrbitCert` and Proposition 5 (`no_lift_fieldOrbitRep`) |
| `Papers/arxiv_2608_08478/KernelFilterFieldData.lean` | Packed 4,096-coset certificate and 70 `Aut_LR(spreadField)` orbit-reduction certificates for the field class |
| `Papers/arxiv_2608_08478/KernelFilterField.lean` | Proof of `not_hasKernelLift_mrdField` |
| `Papers/arxiv_2608_08478/Main.lean` | Theorem 1, Corollary 6 (`not_etzionSilbersteinConjecture`), Remark 7, Corollary 10, Corollary 11 |

## Theorem Correspondence (`main.tex`, `arXiv:2608.08478v2`)

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2608_08478.*`) |
|---|---|---|
| Theorem 1 (`thm:main`) | `main.tex:76` | `theorem_main`, `finrank_le_eleven_of_diagramE`, `exists_code_diagramE_eleven` |
| Lemma 2 (`lem:reduction`) | `main.tex:136` | `exists_code_diagramE_12_3_iff_kernelLift` |
| Lemma 3 (`lem:dual`) | `main.tex:188` | `isSpreadCode4_delsarteDual` |
| Spread Classification (`[dCKWW16]`) | `main.tex:207` | `exists_lrEquiv_three_spreads`, `isSpreadCode4_spread{Field,II,III}` |
| Lemma 4 (`lem:filter`) | `main.tex:261` | `finrank_inter_killSubspace_eq_two`, `rankTwoCount_eq_105` |
| Proposition 5 (`prop:exhaust`) | `main.tex:332` | `no_lift_fieldOrbitRep`, `not_hasKernelLift_mrd{II,III,Field}` |
| Section 6 explicit code | `main.tex:359` | `codeE11`, `card_rank_codeE11_eq`, `isRectFerrersCode_codeE11` |
| Corollary 6 | `main.tex:388` | `kappa_diagramE_eq_eleven`, `not_hasMFDCode_diagramE`, `not_etzionSilbersteinConjecture` |
| Remark 7 (`rem:transpose`) | `main.tex:398` | `nuMin_diagramF6_eq_twelve`, `kappa_diagramF6_eq_eleven`, `not_hasMFDCode_diagramF6` |
| Remark 8 (`rem:minimality`) | `main.tex:407` | `kappa_diagramE4_eq_two`, `etzionSilbersteinConjectureFor_diagramE4`, `kappa_diagramE5_eq_six`, `etzionSilbersteinConjectureFor_diagramE5`, `card_rank_codeE5_eq` |
| Proposition 9 (`prop:row-cone`) | `main.tex:432` | `nuMin_rowCone`, `kappa_rowCone`, `proposition_rowCone` |
| Corollary 10 (`cor:infinite-family`) | `main.tex:496` | `corollary_infinite_family`, `isRectFerrersCode_codeEt`, `card_rank_codeEt_eq` |
| Corollary 11 (`cor:every-distance`) | `main.tex:538` | `exists_counterexample_every_distance`, `exists_square_counterexample_every_distance`, `exists_minimal_counterexample_every_distance`, `exists_irreducible_counterexample_of_mfdTransport` |

## Related formalizations

- [https://github.com/innov8ion/counterexample-etzion](https://github.com/innov8ion/counterexample-etzion) — Independent Lean 4 formalization referencing arXiv:2608.08478.
