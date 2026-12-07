# Formalization of *A Hadamard Cube of Order 22* (`arXiv:2610.01065`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source formalized: `hadamard_cube_order22_note_compact_class.tex` (`arXiv:2610.01065`, October 1, 2026).

None.

All definitions, the twenty-two $22 \times 22$ slice arrays $H_1, \dots, H_{22}$, the defining three-axis orthogonality equations, and the class-2 remark compile and verify as stated in the source preprint.

## Source & Attribution

- **Title**: *A Hadamard Cube of Order 22*
- **Author(s)**: Amin Bahmanian, Sho Suda
- **Copyright**: Copyright © 2026 Amin Bahmanian, Sho Suda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01065 (`arXiv:2610.01065v1`); arXiv math.CO (2026, October 1, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, explicit slice data, orthogonality verifications, and
the class-2 remark in the compiled LaTeX source (`hadamard_cube_order22_note_compact_class.tex`, `arXiv:2610.01065`, October 1, 2026). Every theorem is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or external postulates.

## Mathematical Summary & Modules

1. **General Hadamard cube & hypercube framework** (`PaperLib.LinearAlgebra.HadamardMatrix.Cube`):
   - Defines `Matrix.IsHadamardCube` for three-dimensional unitary arrays whose parallel `2`-layers along each of the three coordinate directions satisfy $\sum H(\dots, a, \dots) H(\dots, b, \dots)^* = |ι|^2 \delta_{ab}$, building on `Matrix.IsHadamard` and `Matrix.ExistsHadamard`.
   - Defines both `Matrix.IsProperHadamardCube` (every `2`-slice is an ordinary Hadamard matrix) and `Matrix.IsHadamardHypercube3` (for class $\ell \in \{1, 2\}$), proves `IsHadamardHypercube3 2 H ↔ IsHadamardCube H` and `IsHadamardHypercube3 1 H → IsProperHadamardCube H`, and links proper cubes to `Matrix.ExistsHadamard`.
2. **Explicit slices $H_1, \dots, H_{22}$** (`Papers/arxiv_2610_01065/SlicesFirst.lean`, `Papers/arxiv_2610_01065/SlicesSecond.lean`):
   - Encodes all twenty-two $22 \times 22$ $\{\pm 1\}$-matrices `slice1` through `slice22` verbatim from Section 2 and verifies the cyclic-shift relations `slice_m j k = slice1 (j - (m - 1)) (k - (m - 1))`.
3. **Order-22 verification and class-2 remark** (`Papers/arxiv_2610_01065/HadamardCube22.lean`):
   - `hadamardSlice22`, `hadamardCube22`, `hadamardCube22Real`: assembles the `22 × 22 × 22` array $H$ from the twenty-two slices.
   - `hadamardCube22_ortho₁`, `hadamardCube22_ortho₂`, `hadamardCube22_ortho₃`: verifies all three coordinate-direction orthogonality equations.
   - `isHadamardCube_hadamardCube22`, `isHadamardCube_hadamardCube22Real`, `existsHadamardCube_22`: proves $H$ is a Hadamard cube of order `22`.
   - `not_existsHadamard_22`, `not_isProperHadamardCube_hadamardCube22`, `not_isHadamardHypercube3_one_hadamardCube22`, `isHadamardHypercube3_two_hadamardCube22`: deduces from `22 ≡ 2 (mod 4)` that no ordinary Hadamard matrix of order `22` exists, so $H$ cannot be a `(22, 3, 1)`-Hadamard hypercube (under either the slicewise-Hadamard or all-parallel-`1`-layer convention) and is genuinely of class `2`.
