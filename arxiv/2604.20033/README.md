# Direct U(2) Approximation via Repeat-Until-Success Circuits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Direct U(2) approximation via repeat-until-success circuits* by Vadym
Kliuchnikov, Jendrik Brachter, and Marcus P. da Silva (`arXiv:2604.20033`).

## Source & Attribution

- **Title**: *Direct U(2) approximation via repeat-until-success circuits*
- **Author(s)**: Vadym Kliuchnikov, Jendrik Brachter, Marcus P. da Silva
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.20033 (`arXiv:2604.20033v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2604_20033` and are re-exported by
`Papers/arxiv_2604_20033.lean`:

- **`Papers/arxiv_2604_20033/Defs.lean`** — Pauli matrices (`TauCeti.pauli`), single- and
  multi-qubit quantum gates (`S`, `T`, `√T`, `S_y`, `T_y`, `H`, `G`, `CS`, `CZ`, `CNOT`, `SWAP`,
  `CT`, `CH`, `CT_y`, `CS_y`, `CCZ`, `CCS`, `CCS_y`), the 2-qubit Clifford + `CS` subgroup
  `cliffordCSGroup`, the Pauli-vector-to-matrix linear map `pauliVecToMatrix` (aligned with
  `Quaternion.toComplexMatrix`), Frobenius norm (`TauCeti.Analysis.Matrix.Frobenius`), matrix
  isometries, repeat-until-success (RUS) circuit predicates, and Table 2.1 rings
  (`gaussianDyadicSubring`, `sqrtTwoDyadicSubring`, `zetaEightSubring`, `zetaSixteenSubring`,
  `cosPiEightSubring`).
- **`Papers/arxiv_2604_20033/PauliAndRUS.lean`** — Section 2 background results: bridges to
  `Cslib.Quantum.{pauliX, pauliZ}`, unitarity/orthogonality and Clifford membership of gates,
  Table 2.1 ring memberships, Section 2.2 vector-matrix identities (`U U† = ⟨u, u⟩ I`,
  `Tr(U V†) = 2⟨u, v⟩`, `det U = ⟨u, u⟩`, `‖U‖₂ = √2 ‖u‖`, `pauliVecEquivSU2 : S³ ≃ SU(2)` via
  `Quaternion.unitaryEquivSpecialUnitaryGroup`, and range characterization
  `mem_range_pauliVecToMatrix_iff`), Section 2.3 isometry characterizations, and Section 2.4 RUS
  measurement, post-measurement state/density update, recovery restoration (`R_j†`), and
  geometric multi-round convergence (`rus_multiround_failure_prob_tendsto_zero`) built directly on
  `Cslib.Quantum.{prodState, ket, condState, postMeasure, measure, densityConj, pureState}`.
- **`Papers/arxiv_2604_20033/ConvexReduction.lean`** — Section 3.1.1 (Problem 3.1): exact
  equivalence `matFrobNorm_rescaled_sub_le_iff` (`‖U₀/‖u₀‖ - U‖₂ ≤ ε ↔ ⟨u₀/‖u₀‖, u⟩ ≥ 1-(ε/2)²`),
  analysis of the literal quadratic cone and symmetric region (see Formalization Notes below),
  sharp single-branch convex repair (`convex_hyperbolicCone`, `convex_pointEnumRegion`,
  `isPointEnumSolution_of_mem_pointEnumRegion`, `literalPointEnumRegion_eq_union_neg`), and
  unconditional integer point existence (`exists_mem_pointEnumRegion`, `exists_pointEnumSolution`).
- **`Papers/arxiv_2604_20033/ExactSynthesis.lean`** — Section 2.5 & Section 3.1.3 constructive
  exact synthesis (`exact_synthesis_isometry_cliffordCS`): every `4 × 2` complex isometry over
  `ℤ[i, 1/(1+i)]` extends to a `4 × 4` unitary `W ∈ cliffordCSGroup` whose first two columns equal
  the isometry. Rather than axiomatizing an external synthesis theorem, this is proved from scratch
  under standard Lean axioms using explicit 2-qubit Clifford + `CS` generators (permutations,
  single-state `i^k` phase gates, and the explicit word
  `(S† ⊗ I) · CS · (I ⊗ G) · CS · (I ⊗ G)† · CS³ · CZ` for two-level `G`) and Gaussian-integer
  denominator-exponent reduction.
- **`Papers/arxiv_2604_20033/MainApproximation.lean`** — Section 3.1.2–3.1.3: Lipschitz quaternion
  order embedding (`intVecToLipschitz`, `normForm_intVecToLipschitz` via
  `QuaternionAlgebra.normForm`), Step 2 four-squares norm equation
  (`exists_norm_equation_solution` via `Nat.sum_four_squares`), the `4 × 2` Gaussian-dyadic RUS
  isometry `rusTargetIsometry`, end-to-end correctness (`algorithm_produces_approxRUSCircuit`) and
  existence (`exists_cliffordCS_approxRUSCircuit`) of `(p, ε)`-approximation RUS circuits over
  Clifford + `CS` for every `U ∈ SU(2)`, `0 < ε < 2`, `0 < p < 1`, plus the concrete non-Clifford
  witness `nonvacuity_cliffordCS_approxRUSCircuit`.
- **`Papers/arxiv_2604_20033/Generalizations.lean`** — Section 3.2.2 and Section 3.2.3:
  - Real/orthogonal approximations (`realPauliVecToMatrix`, `realPauliVecEquivSO2 : S¹ ≃ SO(2)`),
    1-ancilla two-squares obstruction (`not_always_solvable_two_squares`: `a² + b² = 2^N - 1` has
    no integer solution for `N ≥ 2`), 1-ancilla `4 × 4` orthogonal completion
    (`realRUSOneAncillaCompletion_mem_orthogonalGroup`), 2-ancilla six-squares solvability
    (`exists_sum_six_squares`) with an explicit `8 × 8` Cayley–Dickson octonion orthogonal
    completion (`octonionCompletionMatrix_transpose_mul`,
    `realRUSTwoAncillaCompletion_mem_orthogonalGroup`) over `ℤ[√2, 1/√2]`, and end-to-end 2-ancilla
    real orthogonal approximation (`exists_real_twoAncilla_approxRUS`).
  - Higher-degree totally real number fields (`NumberField.IsTotallyReal`,
    `NumberField.RingOfIntegers.basis`, `Zsqrtd 2` worked Clifford + `T` example with
    `norm_one_add_zeta_eight_sq : ‖1 + ζ₈‖² = 2 + √2`), convexity of the `4d`-dimensional point
    enumeration region (`convex_higherDegreePointEnumRegion`), soundness and necessity of embedding
    nonnegativity (`higherDegree_pointEnum_sound`, `higherDegree_normEq_necessary`), generalized
    `4 × 2` isometry (`higherDegreeTargetIsometry_isMatrixIsometry`), relative norm equation
    reduction (`relative_norm_eq_reduces_four_squares`, `relative_norm_eq_necessary`), totally real
    `E` 2-ancilla orthogonal completion (`totallyReal_twoAncilla_orthogonal`), quaternion algebra
    order correspondence (`quatAlgToComplexMatrix_det`, `quatAlgToComplexMatrix_injective`,
    `range_quatAlgToComplexMatrix`), and concrete witnesses `nonvacuity_real_twoAncilla_RUS` and
    `nonvacuity_zsqrtdTwo_higherDegree`.

## Formalization Notes

During formalization of `arXiv:2604.20033`, two places in the preprint required a slight sharpening
of the stated conditions so that the claims hold verbatim in Lean; both are documented with
compiling counterexamples (under standard Lean axioms) and sharp repairs:

1. **Sign and convexity of the Section 3.1.1 point-enumeration region (`main.tex` lines 535–548,
   equations `eq:epsilon-constraint` and `eq:probability-constraint`):**
   Squaring `⟨u₀/‖u₀‖, u⟩ ≥ 1 - (ε/2)²` into `⟨u, u₀⟩² ≥ (1 - (ε/2)²)² ⟨u₀, u₀⟩` admits vectors
   with `⟨u, u₀⟩ < 0`, turning the single-branch hyperbolic cone into a non-convex double cone.
   Specifically, `-u` satisfies the squared inequality while giving Frobenius distance `2√2 > ε`
   (`Papers.arxiv_2604_20033.not_equiv_literalSqCone`, `not_convex_literalSqCone`). Likewise,
   combining the squared cone with `|⟨u₀, u⟩| ≥ √((1 - p) 2^N)` and `⟨u₀, u₀⟩ ≤ 2^N` produces a
   symmetric region containing both `±√(2^N) u` whose midpoint `0` lies outside the region
   (`not_convex_literalPointEnumRegion`), and whose negative branch fails Problem 3.1's
   phase-sensitive Frobenius bound (`neg_mem_literalPointEnumRegion_fails_frobNorm`). Retaining
   the positive half-space `⟨u₀, u⟩ ≥ √((1 - p) 2^N)` (equivalently `0 ≤ ⟨u, u₀⟩`, defined as
   `hyperbolicCone` and `pointEnumRegion`) restores convexity (`convex_hyperbolicCone`,
   `convex_pointEnumRegion`) and exact soundness for Problem 3.1
   (`isPointEnumSolution_of_mem_pointEnumRegion`), while the literal symmetric region decomposes as
   `pointEnumRegion ∪ (-pointEnumRegion)` (`literalPointEnumRegion_eq_union_neg`, corresponding to
   the global phase `-1`). Notably, Section 3.2.3 (`main.tex` lines 640–650) retains the unsquared
   inequality in (641), which together with (644) automatically enforces `⟨σ₁(u₀), u⟩ > 0`, so the
   `4d`-dimensional region `higherDegreePointEnumRegion` is convex as stated
   (`convex_higherDegreePointEnumRegion`).

2. **Range of the vector-matrix correspondence (`main.tex` line 273):**
   The text states that any `2 × 2` complex matrix with real determinant can be represented as
   `u_I I + u_X iX + u_Y iY + u_Z iZ` with `u ∈ ℝ⁴`. Even among matrices with real determinant
   (including unitaries), matrices outside `ℝ≥0 · SU(2)` cannot be represented in this form — for
   example, Pauli `Z` has `det(Z) = -1 ∈ ℝ` (`pauliZ_not_mem_range_pauliVecToMatrix`) and
   `diag(1, 2)` has `det = 2 > 0` (`diag_one_two_not_mem_range_pauliVecToMatrix`). The exact
   image is characterized in `mem_range_pauliVecToMatrix_iff` as
   `{M | M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)}` (nonnegative scalar multiples of `SU(2)`),
   which restricts to the bijection `pauliVecEquivSU2 : S³ ≃ SU(2)` used throughout the paper.

Two minor expository conventions are also aligned cleanly in the formalization: the Figure 2.1
circuit diagram (`main.tex` line 337) applies the inverse recovery unitary `R_j†` to restore the
input state (whereas the caption at line 410 writes `R_j`; formalized with `R_j†` in
`rus_recovery_restores_density`), and in Section 3.2.3 (`main.tex` line 655) the non-strict
embedding constraint (647) guarantees a nonnegative right-hand side `σ_k(δ^N - ⟨u₀, u₀⟩) ≥ 0`
(`higherDegree_normEq_necessary`, which also accommodates the exact-hit case `u₁ = 0`).

## Upstream Libraries Reused

- **`Mathlib`**: `EuclideanSpace`, `Matrix.unitaryGroup`, `Matrix.specialUnitaryGroup`,
  `Matrix.orthogonalGroup`, `Matrix.specialOrthogonalGroup`, `Quaternion`, `QuaternionAlgebra`,
  `GaussianInt`, `Zsqrtd`, `NumberField`, `NumberField.IsTotallyReal`,
  `NumberField.RingOfIntegers`, `NumberField.RingOfIntegers.basis`, `Nat.sum_four_squares`,
  `Convex`.
- **`TauCeti`**: `TauCeti.pauli` (`TauCeti.LinearAlgebra.Matrix.Pauli`),
  `Quaternion.toComplexMatrix` and `Quaternion.unitaryEquivSpecialUnitaryGroup`
  (`TauCeti.Algebra.Quaternion.ComplexMatrix`), `QuaternionAlgebra.normForm`
  (`TauCeti.Algebra.Quaternion.NormForm`), and Frobenius norm
  (`TauCeti.Analysis.Matrix.Frobenius`).
- **`Cslib` / `CslibFrontier`**: `Cslib.Quantum.{pauliX, pauliZ, prodState, ket, condState,
  postMeasure, measure, densityConj, pureState}`
  (`CslibFrontier.Foundations.Quantum.{Pauli, Measurement, Bipartite}`).
