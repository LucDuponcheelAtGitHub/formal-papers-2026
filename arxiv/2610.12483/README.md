# Complex Slices, Inverses, and Deformations of a Three-Dimensional Real Algebra

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Complex slices, inverses, and deformations of a three-dimensional real algebra* (`arXiv:2610.12483`).

## Source & Attribution

- **Title**: *Complex slices, inverses, and deformations of a three-dimensional real algebra*
- **Author(s)**: Alejandro Jesús Bermejo Valdés
- **Copyright**: Copyright © 2026 Alejandro Jesús Bermejo Valdés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.12483 (`arXiv:2610.12483v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and explicit computational examples in Sections 2–9 of `arXiv:2610.12483` are formalized unconditionally in Lean 4.

## Module Map

All declarations live in `namespace Papers.arxiv_2610_12483` and are re-exported by [`Papers/arxiv_2610_12483.lean`](Papers/arxiv_2610_12483/):

- [`Defs.lean`](Papers/arxiv_2610_12483/Defs.lean) (Section 2): Defines the three-dimensional unital nonassociative algebra `AlgA R` (`i^2 = j^2 = -1`, `i * j = 0`, `j * i = i + j`), the deformed family `AlgAt R t`, the scalar extension equivalence `F ⊗[ℝ] AlgA ℝ ≃ₗ[F] AlgA F`, the closed associator formulas (`associator_formula`, `associator_self_self_self`), failures of commutativity, associativity, left/right alternativity, flexibility, and power-associativity, and the equality of all three nuclei, the total nucleus, and the center with `R • 1`.
- [`Multiplication.lean`](Papers/arxiv_2610_12483/Multiplication.lean) (Section 3): Defines the left and right multiplication operators `leftMulOp` and `rightMulOp`, establishes the $9 \times 9$ vectorization determinant `-1`, proves that the multiplication algebra is `End_F(𝒜_F)` over every field `F` (and under scalar extension `F ⊗[ℝ] AlgA ℝ`), deduces simplicity and scalar centroids (`Cent(𝒜_F) = F · id`), and verifies non-multiplicativity of `x ↦ L_x` and the complexification idempotent `(1 + I · i) / 2`.
- [`Slices.lean`](Papers/arxiv_2610_12483/Slices.lean) (Section 4): Establishes $\mathbb{R}$-algebra isomorphisms from the three planes `ℂ_i`, `ℂ_j`, `ℂ_k` onto `ℂ`, proves that they are the unique two-dimensional unital subalgebras, establishes the six-way equivalence characterizing the power-associative and quadratic locus `bc(b - c) = 0`, classifies all real subalgebras (`{0}`, `ℝ · 1`, `ℂ_i`, `ℂ_j`, `ℂ_k`, `𝒜`), proves the single-generator criterion outside the three planes, derives the explicit exponential formulas on each slice, and proves the $\ell^1$ product and binary-tree power bounds together with the cubic associator separation between left and right matrix exponentials.
- [`InversesAndQuadratics.lean`](Papers/arxiv_2610_12483/InversesAndQuadratics.lean) (Sections 5–6): Proves that nonzero elements have a two-sided inverse if and only if `bc(b - c) = 0`, establishes uniqueness and the three closed inverse formulas, characterizes left and right zero divisors via the cubics `Δ_L` and `Δ_R`, proves the complete one-sided inverse criteria, explicit singular affine lines, and left/right cancellation criteria, classifies idempotents (`0` and `1`) and square-zero elements (`0`), and determines all six real square roots of `-1`.
- [`SymmetriesAndLie.lean`](Papers/arxiv_2610_12483/SymmetriesAndLie.lean) (Sections 7–8): Proves `Der_F(𝒜_F) = 0` and `Aut_F(𝒜_F) = {id}` for every field extension `F / ℝ`, proves uniqueness and involutivity of the coordinate-swap antiautomorphism `(a, b, c)* = (a, c, b)`, identifies its fixed and skew subspaces, proves that `𝒜_F` admits no `F`-linear structurable involution for any `F / ℝ`, verifies the failure of multiplicativity for the Euclidean norm, proves automatic Lie-admissibility for every three-dimensional real unital algebra, identifies the commutator Lie algebra `𝒜^-` with `ℝ ⊕ aff(1)` (solvable of derived length `2` and non-nilpotent), and proves failure of left-symmetry, right-symmetry, and Jordan-admissibility.
- [`Deformations.lean`](Papers/arxiv_2610_12483/Deformations.lean) (Section 9, Theorem 9.1): Proves Lie-admissibility and absolute central simplicity of `𝒜_t` for all `t ∈ ℝ`, classifies square roots of `-1` across parameter regimes, establishes the isomorphism classification `𝒜_s ≃ 𝒜_t ↔ s^2 = t^2`, proves `Der(𝒜_t) = 0` and `Aut(𝒜_t) = {id}` for `t ≠ 0`, establishes group and Lie algebra isomorphisms `Aut(𝒜_0) ≃* O(2)` and `Der(𝒜_0) ≃ₗ⁅ℝ⁆ so(2)` at `t = 0`, verifies the line of two-sided inverses `-i + λ j` for `i` in `𝒜_0`, and proves failure of local rigidity in `ℝ^{12}`.
- [`DeformationRegimes.lean`](Papers/arxiv_2610_12483/DeformationRegimes.lean) (Section 9, Proposition 9.2 & Table 2): Classifies the two-dimensional unital subalgebras and quadratic sections (`ℂ`, dual numbers `DualNumber ℝ`, `ℝ × ℝ`) and one-dimensional subalgebras across the regimes `t^2 < 8`, `t^2 = 8`, and `t^2 > 8`, identifies `𝒜_0` with the spin factor Jordan algebra of `-⟨·, ·⟩` on `ℝ^2`, and establishes commutator Lie algebra isomorphism across all `t ≠ 0`.
