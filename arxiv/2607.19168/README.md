# On the Slice Rank of Tensors in $P$-Echelon Form (`arXiv:2607.19168`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled definitions, lemmas, and theorems in Omran Ahmadi and Hassan
Norouzi, *On the Slice Rank of Tensors in $P$-Echelon Form* (`arXiv:2607.19168`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled
LaTeX source (`main.tex`) of:

- Omran Ahmadi and Hassan Norouzi, *On the Slice Rank of Tensors in $P$-Echelon Form*,
  `arXiv:2607.19168`.

Only compiled environments preceding `\end{document}` (excluding `\begin{comment}` blocks) are
considered.

---

### 1. Missing $d \ge 2$ Hypothesis in the Diagonal Tensor Slice-Rank Lemma

- **Source location**: `main.tex`, Section 1 (*Introduction*),
  Lemma 1.2 ( / , lines 92–95) of `arXiv:2607.19168`.
- **Note**:
  In Section 1, a $d$-tensor is introduced over $d$ finite index sets $A_1, \dots, A_d$ (with $d \ge 1$;
  indeed, line 79 explicitly refers to $1$-tensors $A_j \to \mathbb{F}$). While Theorem 1.3, the $P$-echelon definition (Definition 2.2), Lemma 2.4, and Theorem 2.5 all explicitly state $d \ge 2$,
  Lemma 1.2 omits this hypothesis:
  > *Let $A$ be a finite set and $\mathbb{F}$ be a field. If $T\colon A^d \rightarrow \mathbb{F}$ is a
  > diagonal $d$-tensor with nonzero diagonal entries, then $\operatorname{sr}(T)=|A|$.*

  When $d = 1$ and $|A| \ge 2$, the diagonal condition
  ($T(a_1) \neq 0 \implies a_1 = a_1$) holds vacuously for every $1$-tensor $T \colon A^1 \to \mathbb{F}$.
  Taking any nowhere-zero function on $A^1$ (for instance, the constant tensor $T(a_1) = 1$)
  gives a diagonal $1$-tensor with nonzero diagonal entries, yet $T$ is already a single coordinate
  slice and therefore satisfies $\operatorname{sr}(T) = 1 < |A|$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2607_19168.diagonalTensor_finOne_counterexample` in
    `Papers/arxiv_2607_19168/Main.lean` exhibits `T : (Fin 1 → Fin 2) → ℚ := fun _ ↦ 1`, proving
    `IsDiagonalTensor T`, `∀ a : Fin 2, T (diagTuple 1 a) ≠ 0`, and
    `tensorSliceRank T ≠ Fintype.card (Fin 2)` (specifically `tensorSliceRank T = 1` while
    `Fintype.card (Fin 2) = 2`).
  - `Papers.arxiv_2607_19168.exists_diagonalTensor_finOne_sliceRank_ne_card` establishes the same
    counterexample over every field `F` and every finite type `A` with `2 ≤ Fintype.card A`.
- **Amended Lean statement**:
  - `Papers.arxiv_2607_19168.diagonalTensor_sliceRank` in `Papers/arxiv_2607_19168/Main.lean` adds
    the explicit order hypothesis `(hd : 2 ≤ d)` and proves `tensorSliceRank T = Fintype.card A`.

## Source & Attribution

- **Title**: *On the Slice Rank of Tensors in P-Echelon Form*
- **Author(s)**: Omran Ahmadi, Hassan Norouzi
- **Copyright**: Copyright © 2026 Omran Ahmadi, Hassan Norouzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19168 (`arXiv:2607.19168v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Formalizes every compiled definition, lemma, and theorem in
  `main.tex` strictly preceding `\end{document}` (excluding
  uncompiled `\begin{comment}` draft blocks).
- **Statement repair**: Section 1, Lemma 1.2 omits the hypothesis
  `2 ≤ d`, which is required when `2 ≤ |A|` because every nowhere-zero `1`-tensor is vacuously
  diagonal with slice rank `1`. Both the `d = 1` counterexample and the repaired `2 ≤ d` lemma are
  formalized and documented in `## Formalization Notes`.

## Module Map

| File | Mathematical Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_19168.lean` | Umbrella export module | Re-exports `Defs` and `Main` |
| `Papers/arxiv_2607_19168/Defs.lean` | Hasse diagrams, diagonal tuples/tensors, `P`-echelon tuples/tensors, coordinate order orientations | `hasseDiagram`, `diagTuple`, `diagTuple_injective`, `diagSet`, `IsDiagonalTensor`, `IsPEchelon`, `IsTensorPEchelon`, `orientedRel`, `OrientedCoord`, `orientedCoordEquiv`, `orientedCoordEquiv_false`, `orientedCoordEquiv_true` |
| `Papers/arxiv_2607_19168/Main.lean` | Diagonal tensor lemma + `d = 1` counterexample, Sawin–Tao cover lemma, coordinate order assignment, main `P`-echelon slice-rank theorems, non-vacuity witnesses | `diagonalTensor_finOne_counterexample`, `diagonalTensor_sliceRank`, `sawinTao_cover_lemma`, `exists_coordOrder_of_not_isIsolated`, `sliceRank_eq_card_of_isTensorPEchelon`, `main_theorem_intro`, `sliceRank_pechelon_even`, `sliceRank_pechelon_odd`, `witness_oddOrder_nonDiagonal_pechelon`, `witness_disconnectedHasse_nonDiagonal_pechelon` |
| `## Formalization Notes` | Statement discrepancy and `d = 1` counterexample for Lemma 1.2 | Documents `diagonalTensor_finOne_counterexample` and `diagonalTensor_sliceRank` |

## Section-to-Declaration Correspondence

- **Section 1 (Introduction)**:
  - Definition 1.1 (Slice and slice rank): `IsTensorSliceAt`, `IsTensorSlice`,
    `HasTensorSliceRankLe`, `tensorSliceRank` (from
    `PaperLib.Combinatorics.PolynomialMethod.TensorSliceRank`).
  - Lemma 1.2: `diagonalTensor_sliceRank` (repaired with `2 ≤ d`) and
    `diagonalTensor_finOne_counterexample` / `exists_diagonalTensor_finOne_sliceRank_ne_card`.
  - Theorem 1.3: `main_theorem_intro`, `sliceRank_pechelon_even`,
    `sliceRank_pechelon_odd`.
- **Section 2 (Proof of Theorem 1.3)**:
  - Lemma 2.1: `sawinTao_cover_lemma`.
  - Definition 2.2 & Notation 2.3: `IsPEchelon`, `IsTensorPEchelon`, `diagTuple`, `diagSet`.
  - Lemma 2.4: `exists_coordOrder_of_not_isIsolated`.
  - Theorem 2.5: `sliceRank_eq_card_of_isTensorPEchelon`.
