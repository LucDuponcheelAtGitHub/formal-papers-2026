# On Solvability of Irregular Infinite-Dimensional Differential-Algebraic Equations (`arXiv:2611.12721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Ala' Alalabi, Lorena Bociu, Birgit Jacob and Kirsten Morris, *On Solvability of Irregular Infinite-Dimensional Differential-Algebraic Equations*, `arXiv:2611.12721v1` (`Manuscript.tex`).

1. **Corollary 1 (`\label{comparison-zwart}`, `Manuscript.tex`, lines 420--443)**:
   - **Note**: In the block-operator setting `\eqref{block-operators}` on `X = X₁ ⊕ X₂` with `E = diag(E₁, 0)` and `Q = diag(Q₁, Q₂)` (`E₁, Q₁, Q₂` boundedly invertible and `E₁* Q₁` coercive), Corollary 1 assumes only that `(1)` `A` is dissipative on `D(A)`, `(2)` `X₂ ∩ D = {0}`, and `(3)` the pair `(E, A Q)` is regular (`ρ(E, A Q) ≠ ∅`), and invokes `[zwart2024abstract, Theorem 13]` to deduce `ℂ₊ ⊆ ρ(E, A Q)` and `ran E ⊆ ran(E - A Q)`. Without additionally assuming that `ρ(E, A Q)` meets the open right half-plane `ℂ₊`, those conclusions do not hold: a pair can be regular via a point in the closed left half-plane while `E - A Q` fails to cover `ran E`.
   - **Counterexample**: Formalized in `Papers.arxiv_2611_12721.comparison_zwart_counterexample` (`Papers/arxiv_2611_12721/IrregularWellposedness.lean`) on `X = ℓ² ⊕ ℂ` with `E = diag(I, 0)`, `Q = I`, `T₋ = I - S`, `T₊ = I + S` (where `S` is the unilateral right shift on `ℓ²`), `D(A) = ran T₋ × ℂ`, and `A(T₋ y, c) = (T₊ y, -c)`. All standing hypotheses and all three stated hypotheses of Corollary 1 hold (`A` is closed, densely defined, and dissipative on `D(A)`, `X₂ ∩ D = {0}`, and `-1 ∈ ρ(E, A)` so `(E, A)` is regular), yet `(e₀, 0) ∉ ran(E - A)` and hence `ran E ⊈ ran(E - A)`.
   - **Formalization**: Formalized in `Papers.arxiv_2611_12721.comparison_zwart_repaired` (`Papers/arxiv_2611_12721/IrregularWellposedness.lean`), which adds the assumption `∃ s₀ : ℂ, 0 < s₀.re ∧ s₀ ∈ ρ(E, A Q)` and proves both `ℂ₊ ⊆ ρ(E, A Q)` and contraction-semigroup generation by `A_r`.

## Source & Attribution

- **Title**: *On Solvability of Irregular Infinite-Dimensional Differential-Algebraic Equations*
- **Author(s)**: Ala' Alalabi, Lorena Bociu, Birgit Jacob and Kirsten Morris
- **Copyright**: Copyright © 2026 Ala' Alalabi, Lorena Bociu, Birgit Jacob and Kirsten Morris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12721 (`arXiv:2611.12721v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, remarks, and examples in the compiled source (`arXiv:2611.12721v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Corollary 1 requires an extra right-half-plane regularity hypothesis (`∃ s₀ ∈ ρ(E, A Q), Re s₀ > 0`); see `## Formalization Notes` for the counterexample and amended statement.

## Module Map

| Module | Contents | Source Reference |
| --- | --- | --- |
| `Papers.arxiv_2611_12721.Defs` | Contraction-semigroup generation, Proposition 1 (Hilbert Lumer--Phillips), operator-pencil resolvent `ρ(E, A)` and `E`-radiality, weighted `EnergySpace`, dissipative-Hamiltonian splitting, `constrainedDom`, and `reducedOp` | Sections 1--2 (`prop2b`, `def-E-rad`, `orthogonal-decomposition`) |
| `Papers.arxiv_2611_12721.IrregularWellposedness` | Theorem 1 (`reducedOp_generatesContractionSemigroup`), Lemma 1 (`showalter_kernel_iff`), Remark 1 (`showalter_range_iff`), block operators, formalization note counterexample + amended Corollary 1, and `ℓ²` irregular example | Section 2 (`thm1b`, `showalter-equivalence`, `block-operators`, `comparison-zwart`) |
| `Papers.arxiv_2611_12721.SesquilinearForms` | Complex Lax--Milgram, sesquilinear form dual operators, Proposition 2 (`variational_*`), and Corollary 2 (`cor_sesquilinear`) | Section 2.1 (`prop:Showalter-structure`, `cor-sesquilinear`) |
| `Papers.arxiv_2611_12721.Radiality` | Invariant subspaces `X⁰, X¹, Z⁰, Z¹`, Theorem 2 (`sviridyuk_radiality_decomposition`), and Theorem 3 (`jacob_semigroup_of_shifted_eRadial`) | Section 3 (`spaces`, `radiality`, Jacob--Morris `Theorem 1`) |
| `Papers.arxiv_2611_12721.GraphRadiality` | Conjugate `E`-radiality transfer and Theorem 4 (`constrained_graph_eRadial`) on closed graph subspaces `X_c, Z_c` | Section 3 (`main-Th`) |
| `Papers.arxiv_2611_12721.CoupledSystems` | Proposition 3 (`coupled_system_wellposed_and_eRadial`), decoupled remark (`coupled_decoupled_sufficient`), and non-surjective right-shift example (`coupled_noninvertible_example`) | Section 3 (`prop:coupled`) |
| `Papers.arxiv_2611_12721.ConstrainedSubspace` | Theorem 5 (`constrained_subspace_semigroup`) on `X₀ = cl(W₀)` and Theorem 6 (`constrained_subspace_eRadial`) | Section 4 (`thm-constrained`, `thm-constrained-radial`) |
| `Papers.arxiv_2611_12721.DirichletLaplacian` | Closed dissipative realization of the 1D Dirichlet Laplacian `dirichletLaplacian` on `L²(0, 1)` and explicit Green's-function inverse for `s I - 2 A_d` (`s > 0`) | Section 3 (`example-no-rad` operator) |
| `Papers.arxiv_2611_12721.DirichletCounterexample` | Normalized Dirichlet eigenfunctions and Example 2 (`example_no_rad`) satisfying Theorem 1 while failing `E`-radiality (`1/2 ≤ ‖(s E - A)⁻¹ E‖` for `s > 0`) | Section 3 (`example-no-rad`) |
| `Papers.arxiv_2611_12721` | Root umbrella importing all paper modules | — |
