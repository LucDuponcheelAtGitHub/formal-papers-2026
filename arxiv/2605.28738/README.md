# The Singer--Zauner Gap for Equiangular Tight Frames

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew Fickus, John Jasper, and Dustin G. Mixon,
*The Singer--Zauner gap for equiangular tight frames* (`arXiv:2605.28738v1`,
`singer_zauner_arxiv.tex`).

## Source & Attribution

- **Title**: The Singer--Zauner gap for equiangular tight frames
- **Authors**: Matthew Fickus, John Jasper, Dustin G. Mixon
- **Copyright**: Copyright © 2026 Matthew Fickus, John Jasper, Dustin G. Mixon
- **Source**: <https://arxiv.org/abs/2605.28738> (`arXiv:2605.28738v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see Section 5 of
  the CC BY 4.0 license at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2605_28738.lean`,
  `Papers/arxiv_2605_28738/*.lean`, and `README.md`) is an AI-generated adapted work
  translating and formalizing the mathematical definitions, statements, and proofs from the source
  preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Overview and Scope

This formalization proves the main impossibility theorem of `arXiv:2605.28738v1` together with all
supporting lemmas from Sections 1–2 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations in the paper
modules live inside `namespace Papers.arxiv_2605_28738`:

- **Equiangular and unit norm tight frames** (`Papers/arxiv_2605_28738/EquiangularTightFrame.lean`):
  defines `IsComplexETF` and `IsComplexUNTF`, bridges to
  `PaperLib.Analysis.EquiangularTightFrame.Basic` and `.Switching`, establishes switching
  invariance, derives the Welch trace-cycling identities `β = n / d` and
  `α ^ 2 = (n - d) / (d * (n - 1))`, proves every complex ETF (`0 < d`) is a UNTF, and recovers
  Gerzon's bound `n ≤ d ^ 2` and the Naimark-complement bound `n ≤ (n - d) ^ 2`.
- **Block-form reduction** (`Papers/arxiv_2605_28738/BlockForm.lean`): defines `blockFormMatrix`
  for `\eqref{eq.block form}`, computes `(X')ᴴ * X'` and `X' * (X')ᴴ` in block form, shows that
  the lower-right block `Y` is a `(d - 1) × (n - 1)` complex UNTF with `Y *ᵥ 1 = 0`, and constructs
  the unitary-and-phase switching transformation `exists_blockForm`.
- **Gram algebra, simultaneous diagonalization, and rank bounds**
  (`Papers/arxiv_2605_28738/GramAlgebra.lean`): establishes the off-diagonal quadratic equation on
  `H := Yᴴ * Y`, the matrix identity `K + 2γ R - γ J = (γ + 1) I` for `K := H ⊙ H.map star` and
  `R := (H + H.map star) / 2`, commutativity and simultaneous orthonormal diagonalizability of `K`
  and `R`, the kernel equality `ker K = ker (R - μ I)`, and the rank bounds `rank K ≤ (d - 1) ^ 2`
  and `rank R ≤ 2 * (d - 1)`.
- **Complex idempotent eigenspace pairing**
  (`PaperLib/LinearAlgebra/Matrix/ComplexIdempotent.lean`): proves the Section 2 lemma that for
  any complex idempotent `P = A + i B` and `μ ∈ (0, 1)`, left multiplication by `B` gives an
  explicit `ℝ`-linear isomorphism `ker (A - μ I) ≃ₗ[ℝ] ker (A - (1 - μ) I)`, and when `P` is
  Hermitian and `μ ≠ 1 / 2`, both eigenspaces are mutually orthogonal subspaces of `range A`.
- **Main gap theorem and boundary witnesses** (`Papers/arxiv_2605_28738/SingerZaunerGap.lean`):
  proves that `P := ((d - 1) / (n - 1)) • (Yᴴ * Y)` is a Hermitian orthogonal projection, verifies
  `λ = d * (d - 1) / (2 * (n - d)) ∈ (1 / 2, 1)` when `d * (d + 1) / 2 < n < d ^ 2`, deduces
  `n ≤ d ^ 2 - d + 1` whenever `n < d ^ 2`, concludes `not_exists_complexETF_singerZaunerGap` for
  `d ^ 2 - d + 1 < n < d ^ 2` and `not_exists_complexETF_three_eight` for `(d, n) = (3, 8)`, and
  exhibits explicit pure-Lean ETF witnesses at the Singer boundary `(3, 7)` and the Zauner
  SIC-POVM boundary `(2, 4)`.

The informal Section 1 prose remarks comparing real ETFs to strongly regular graphs (lines 74–83)
are expository motivation outside formal proof scope.

## Module Map

| Source section | Lean module | Main declarations (in `Papers.arxiv_2605_28738` unless noted) |
|:--- |:--- |:--- |
| Sec. 1 (defs, bounds) | `Papers/arxiv_2605_28738/EquiangularTightFrame.lean` | `IsComplexETF`, `IsComplexUNTF`, `isComplexETF_coherence_sq_eq`, `IsComplexETF.card_le_sq`, `IsComplexETF.card_le_naimark_sq` |
| Sec. 1–2 (`\eqref{eq.block form}`) | `Papers/arxiv_2605_28738/BlockForm.lean` | `blockFormMatrix`, `isComplexUNTF_of_blockForm`, `exists_blockForm` |
| Sec. 2 (Gram algebra) | `Papers/arxiv_2605_28738/GramAlgebra.lean` | `map_normSq_add_two_smul_map_re_sub_smul_allOnesMatrix`, `exists_orthonormalBasis_eigenvectors_map_normSq_map_re`, `ker_map_normSq_eq_ker_map_re_sub`, `rank_map_normSq_le`, `rank_map_re_le` |
| Sec. 2 (idempotent lemma) | `PaperLib/LinearAlgebra/Matrix/ComplexIdempotent.lean` | `Matrix.isIdempotentElem_complex_iff`, `Matrix.imPartKerEquiv`, `Matrix.finrank_ker_map_re_sub_smul_eq`, `Matrix.IsHermitian.dotProduct_eq_zero_of_mem_ker_sub_smul` |
| Sec. 1–2 (main theorem & witnesses) | `Papers/arxiv_2605_28738/SingerZaunerGap.lean` | `le_of_isComplexETF_of_lt_sq`, `not_isComplexETF_singerZaunerGap`, `not_exists_complexETF_singerZaunerGap`, `not_exists_complexETF_three_eight`, `exists_complexETF_three_seven`, `exists_complexETF_two_four` |
| Umbrella re-export | `Papers/arxiv_2605_28738.lean` | Re-exports all four paper submodules |

## Verification

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix.ComplexIdempotent 'Papers.arxiv_2605_28738'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.ComplexIdempotent 'Papers.arxiv_2605_28738'
lake exe axioms --module PaperLib.LinearAlgebra.Matrix.ComplexIdempotent --module 'Papers.arxiv_2605_28738'
```
