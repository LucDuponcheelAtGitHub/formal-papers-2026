# `arxiv-2607.20597` — *On mappings with Jacobian one*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Zbigniew Jelonek, *On mappings with Jacobian one* (`arXiv:2607.20597v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Conditional Hypotheses

- **Unconditional results (standard Lean axioms)**: Lemma 2.1 (Zariski closedness of
  $A(n, d)$ inside $\Omega(n, d)$, `Papers.arxiv_2607_20597.isClosed_affineZariski_AVar`) and
  Theorem 2.2 (irreducible-component dichotomy for $X(n, d)$ and dimension lower bound
  $\dim Y \ge n^2 - 1$ for every irreducible component $Y$ of $X(n, d)$,
  `Papers.arxiv_2607_20597.component_dichotomy_and_dim`) are proved unconditionally under standard
  Lean axioms.
- **Conditional Corollary 2.3**: Corollary 2.3 (`n ≥ 3, d ≥ 7`) cites an unrefereed communication
  (Alpöge, X post, July 20, 2026) asserting a counterexample to the Jacobian Conjecture. In this
  formalization, that unrefereed external claim is **not** axiomatized; instead, it is passed
  explicitly as the `Prop` hypothesis `(h_cjc : ¬ MvPolynomial.JacobianConjectureBound ℂ 3 7)` to
  `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_three_seven` (and more
  generally `(h_not : ¬ MvPolynomial.JacobianConjectureBound ℂ n d)` in
  `Papers.arxiv_2607_20597.generic_counterexample_of_isIrreducible_XVar_of_not_bound`), so every
  theorem remains valid under standard Lean axioms.

## Formalization Notes

Source: Zbigniew Jelonek, *On mappings with Jacobian one* (`arXiv:2607.20597v2`,
`jacobian-copy.tex`).

- **Parameter range in Corollary 2.3 (`arXiv:2607.20597v2`)**: In `arXiv:2607.20597v2`
  (`jacobian-copy.tex:62, 78, 127-129`), Corollary 2.3 is stated for `n ≥ 3, d ≥ 7`. The
  specialized Lean corollary (`generic_counterexample_of_isIrreducible_XVar_three_seven`),
  stabilization bridge (`not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven`), and
  joint non-vacuity witness (`joint_nonvacuity_component_three_seven`) use `(n, d) = (3, 7)` and the
  explicit hypothesis `¬ MvPolynomial.JacobianConjectureBound ℂ 3 7` accordingly; the auxiliary
  `(3, 6)` specializations (`generic_counterexample_of_isIrreducible_XVar_three_six`,
  `not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_six`,
  `joint_nonvacuity_component_three_six`) are also preserved.
- **Index typo in the proof of Lemma 2.1**: In `jacobian-copy.tex:102`, the manuscript writes
  $f_n(0) = 0$ where $f_k(0) = 0$ is meant; `isClosed_AVar` normalizes $f_k(0) = 0$ for every
  index $k$ via translation invariance (`sub_constOmega_mem_AVar_iff`).
- **Dimension lower bound at `n = 0`**: At $n = 0$, Lean natural-number subtraction gives
  `0 ^ 2 - 1 = 0`, matching `topologicalKrullDim Y = 0` for the unique singleton irreducible
  component $Y$ of $X(0, d)$.

## Source & Attribution

- **Title**: *On mappings with Jacobian one*
- **Author(s)**: Zbigniew Jelonek
- **Copyright**: Copyright © 2026 Zbigniew Jelonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20597 (`arXiv:2607.20597v2`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2607_20597/Space.lean` (`Papers.arxiv_2607_20597.Space`): bounded-degree polynomial
  space `OmegaSpace n d` (`Ω(n, d)`), `polyOf`/`ofPoly` equivalence with
  `MvPolynomial.restrictTotalDegree`, universal Jacobian and composition coordinate polynomials,
  `XVar n d` (`X(n, d)`), `AVar n d` (`A(n, d)`), `IsJacobianCounterexample`, translation
  invariance, and right `SL_n(ℂ)` action `compLinearOmega`.
- `Papers/arxiv_2607_20597/Closedness.lean` (`Papers.arxiv_2607_20597.Closedness`): Jelonek's
  Lemma 2.1 (`isClosed_affineZariski_AVar`), via Zariski constructibility
  (`AVar_eq_proj_rightInvPairSet_inter_XVar`, `isConstructible_affineZariski_AVar`) and Euclidean
  sequential closedness (`isClosed_AVar`).
- `Papers/arxiv_2607_20597/LinearOrbit.lean` (`Papers.arxiv_2607_20597.LinearOrbit`): right
  `SL_n(ℂ)`-orbit Zariski homeomorphism (`slOrbitHomeomorph`), orbit irreducibility
  (`isIrreducible_affineZariski_slOrbit`) and Krull dimension `n ^ 2 - 1`
  (`topologicalKrullDim_slOrbit`), component point selection avoiding other components
  (`exists_mem_not_mem_other_component`), orbit containment
  (`slOrbit_subset_component_of_not_mem_other`), component dimension lower bound
  (`le_topologicalKrullDim_of_mem_irreducibleComponents_XVar`), bounded-degree stabilization from
  `(3, 7)` to `(n, d)` (`not_XVar_subset_AVar_of_not_jacobianConjectureBound_three_seven`, plus the
  preserved `(3, 6)` specialization), and witnesses (`XVar_one_eq_AVar_one`,
  `isIrreducible_affineZariski_XVar_one`, `exists_quadratic_shear_mem_AVar`).
- `Papers/arxiv_2607_20597/Components.lean` (`Papers.arxiv_2607_20597.Components`): Jelonek's
  Theorem 2.2 (`component_dichotomy_and_dim`) and Corollary 2.3
  (`generic_counterexample_of_isIrreducible_XVar_three_seven`, conditional on
  `¬ MvPolynomial.JacobianConjectureBound ℂ 3 7`, plus the preserved `(3, 6)` specialization), and
  joint non-vacuity checks at `(2, 1)`, `(3, 7)`, and `(3, 6)`.

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib/AlgebraicGeometry/AffineSpace/InverseDegree.lean`: Gabber / Bass–Connell–Wright
  degree bound `MvPolynomial.totalDegree_symm_le_pow` (`deg(F⁻¹) ≤ d ^ (n - 1)` over arbitrary
  fields).
- `PaperLib/AlgebraicGeometry/Variety/ComplexAnalyticClosure.lean`: Euclidean closure equals
  Zariski closure on Zariski-constructible subsets of `σ → ℂ`
  (`AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed`).
- `PaperLib/AlgebraicGeometry/Variety/SpecialLinearZariski.lean`: Zariski closedness,
  irreducibility, and exact Krull dimension `n ^ 2 - 1` of `AlgebraicGeometry.specialLinearSet ℂ n`.
- `PaperLib/RingTheory/Jacobian/BoundedDegree.lean`: characteristic-zero Jacobian criterion for
  algebraic independence (`MvPolynomial.algebraicIndependent_of_det_jacobianMatrix_ne_zero`),
  `MvPolynomial.JacobianConjectureBound`, and degree/dimension stabilization.

## Verification

- `lake build`
- `lake exe runLinter --no-build Papers.arxiv_2607_20597.Space Papers.arxiv_2607_20597.Closedness Papers.arxiv_2607_20597.LinearOrbit Papers.arxiv_2607_20597.Components`
- `lake exe module-system Papers.arxiv_2607_20597.Space Papers.arxiv_2607_20597.Closedness Papers.arxiv_2607_20597.LinearOrbit Papers.arxiv_2607_20597.Components`
- `lake exe axioms --module Papers.arxiv_2607_20597.Space --module Papers.arxiv_2607_20597.Closedness --module Papers.arxiv_2607_20597.LinearOrbit --module Papers.arxiv_2607_20597.Components`
