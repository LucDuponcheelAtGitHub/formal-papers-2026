# Piñeiro Mixed Orthogonal Polynomials and Bidiagonal Factorization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of `arXiv:2609.07678`, exported by
`Papers.arxiv_2609_07678` (`Papers/arxiv_2609_07678.lean`) with all declarations in
`namespace Papers.arxiv_2609_07678`.

## Source & Attribution

- **Title**: *Piñeiro mixed orthogonal polynomials and bidiagonal factorization*
- **Author(s)**: Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, Manuel Mañas
- **Copyright**: Copyright © 2026 Amílcar Branquinho, Juan E. F. Díaz, Ana Foulquié-Moreno, Manuel Mañas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07678 (`arXiv:2609.07678v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, remark, proposition, theorem, and corollary in the compiled TeX
source (`Pineiro_mixed_type_2026-09-03.tex`, Sections 1–5) is
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero custom axioms, zero megatheorems, and zero assumed open conjectures. Generalized
hypergeometric series and rising Pochhammer identities reuse
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced`, signed Christoffel perturbations on
general measurable `Δ ⊆ ℝ` reuse `SignedMeasure ℝ` (`Measure.withDensityᵥ`), and clockwise closed
piecewise-`C¹` (as well as circular) contour integrals are evaluated via Cauchy's residue theorem
from `TauCeti.Analysis.Contour`.

## Module Structure & Theorem Inventory

1. **`Papers/arxiv_2609_07678/MixedHypergeometric.lean`** (Sections 1.1–1.2):
   - Integer-indexed Pochhammer symbol `intPochhammer`, Euler Gamma quotient
     `gamma_div_gamma_eq_ascPochhammer`, negative-integer Pochhammer identities, and Remark 1.1
     termination/unit-evaluation (`generalized_terminates_of_upper_neg_natCast`,
     `generalized_eq_one_of_exists_upper_zero`).
   - Multi-index modulus `multiIndexModulus`, standard unit vectors `stdMultiIndex`, component
     degree-bound spaces `HasMixedDegreeBound` / `mixedDegreeSubmodule`, general Borel measure
     matrix mixed orthogonality (`IsMixedTypeIPoly`, `IsMixedTypeIIPoly`), and homogeneous
     linear-algebraic existence (`exists_nontrivial_isMixedTypeIPoly`,
     `exists_nontrivial_isMixedTypeIIPoly`).
2. **`Papers/arxiv_2609_07678/MixedOrthogonality.lean`** (Section 1.3 & Proposition 1.2):
   - Rank-one weight systems `RankOneWeightSystem`, linear forms `typeILinearForm` and
     `typeIILinearForm`, Algebraic Chebyshev (AT) systems `IsATSystemOn`, Andréief's integral
     identity `andreief_identity`, AT perfectness and normality under `AdmissibleATMeasure` (for any
     positive Borel measure with infinite support on measurable `S ⊆ Δ`), and mixed
     biorthogonality with adjacent nonvanishing (`mixed_biorthogonality_eq_zero`,
     `mixed_biorthogonality_pivot_right`, `mixed_biorthogonality_pivot_left`,
     `mixed_biorthogonality_adjacent_ne_zero`).
3. **`Papers/arxiv_2609_07678/GaussBorelBidiagonal.lean`** (Subsections 3.1–3.3):
   - Semi-infinite matrix multiplication `semiMul`, associativity, triangular inverses
     `semiLowerInv` and `semiUpperInv`, ordered products `semiAscProd` and `semiDescProd`, leading
     principal submatrices `leadingSubmatrix`, Gauss–Borel LU characterization
     `gaussBorel_exists_unique_iff_leadingSubmatrix_isUnit_det`, moment matrix `momentMatrix`, and
     step-line polynomial matrices `stepPolyB` and `stepPolyA` with biorthogonality and mixed
     orthogonality.
4. **`Papers/arxiv_2609_07678/BidiagonalFactorization.lean`** (Subsections 3.4–3.5 & Section 4):
   - Shift matrices, Hankel block-shift symmetry `momentMatrix_hankel_symm`, `(p, q)`-banded
     recurrence matrix `recurrenceMatrix`, elementary Christoffel polynomial matrix
     `christoffelMatrix` and signed Christoffel-perturbed measures (`leftChristoffelSignedMeasure`,
     `rightChristoffelSignedMeasure`, `signedMomentMatrix`) on arbitrary measurable `Δ ⊆ ℝ`,
     Proposition 4.1 (`leftChristoffel_factorization`, `rightChristoffel_factorization`),
     Theorem 4.2 (`recurrenceMatrix_bidiagonal_factorization`), Corollary 4.3, Corollary 4.4
     (`leftBidiagFactor_subdiag_eq_leadingCoeff_div`,
     `rightBidiagFactor_diag_eq_leadingCoeff_div`), and Proposition 4.5 Darboux transformations
     (`leftPerturbedRecurrence_darboux`, `rightPerturbedRecurrence_darboux`).
5. **`Papers/arxiv_2609_07678/RecurrenceStepLine.lean`** (Section 2, Proposition 2.1):
   - Permutation-guided multi-index chains `chainStepVec`, general `(p + q + 1)`-term Type-II and
     Type-I mixed recurrence existence/uniqueness (`existsUnique_typeIIRecurrence`,
     `existsUnique_typeIRecurrence`), explicit biorthogonal integral-quotient coefficient formulas
     (`typeIIRecurrence_coeff_formulas`, `typeIRecurrence_coeff_formulas`), Type-I/Type-II
     coefficient duality `typeIRecurrence_coeff_duality`, and moment-sum expansions
     (`recurrence_forward_eq_sum_moments`, `recurrence_diag_eq_sum_moments_typeII`,
     `recurrence_diag_eq_sum_moments_typeI`, `recurrence_backward_eq_sum_moments`).
6. **`Papers/arxiv_2609_07678/StepLineOperator.lean`** (Section 3 opening & Gauss–Borel bridge):
   - Step-line multi-index `stepLineVec`, monic Type-II and moment-normalized Type-I step-line
     polynomials (`stepLineTypeIIPoly`, `stepLineTypeIPoly`), biorthogonality
     `stepLine_biorthogonality`, step-line permutations (`stepPermFS`, `stepPermS`, `stepPermT`,
     `stepPermFT`), `(p, q)`-banded operator `stepLineRecurrenceMatrix` (`b^q_n = 1`, power
     integral identity, finite truncations), affine cyclic parameter extension `cyclicParamExt` and
     shift `affineCyclicShift`, and exact identification with the Gauss–Borel objects under
     `AdmissibleATMeasure`.
7. **`Papers/arxiv_2609_07678/PineiroContour.lean`** (Section 5, Propositions 5.1, 5.3, 5.4, 5.6 &
   Corollaries 5.2, 5.5):
   - Mixed Piñeiro parameter structure `PineiroParams` on `Δ = [0, 1]`, AT property
     `isATSystemOn_rpow_Ioo` on `(0, 1)` via Rolle's theorem, `PineiroParams.admissibleATMeasure`,
     general clockwise closed piecewise-`C¹` contour integrals (`contourIntegral_typeIContourIntegrand`,
     `contourIntegral_typeIIContourIntegrand`) and circle specializations, explicit
     Pochhammer-factorial polynomial coefficients, `${}_{p+q}F_{p+q-1}$` hypergeometric evaluations,
     leading coefficients, Mellin moments, and mixed multiple orthogonality with scalar uniqueness.
8. **`Papers/arxiv_2609_07678/PineiroStepLine.lean`** (Subsection 5.1, Propositions 5.7, 5.12 &
   Corollaries 5.8–5.11, 5.13–5.15):
   - Step-line ceiling formulas (`stepLineVec_coe_eq_ceil`), normalized Type-I tuple
     `PineiroParams.stepTypeIPoly` and monic Type-II tuple `PineiroParams.stepTypeIIPoly`, exact
     identification with `stepLineTypeIPoly` and `stepLineTypeIIPoly`, general clockwise closed
     piecewise-`C¹` (and circle) contour integrals (`typeILinearForm_stepTypeIPoly_eq_contourIntegral`,
     `typeIILinearForm_stepTypeIIPoly_eq_contourIntegral`), `${}_{p+q}F_{p+q-1}$` representations,
     scalar coefficients, leading coefficients, and Mellin moments.
9. **`Papers/arxiv_2609_07678/PineiroBidiagonal.lean`** (Subsection 5.1, Corollaries 5.16–5.19 &
   Piñeiro bidiagonal/Darboux factorizations):
   - Left and right Christoffel parameter shifts `PineiroParams.leftShift` and
     `PineiroParams.rightShift`, signed and positive measure/moment-matrix shift identities, shifted
     Type-I hypergeometric and leading-coefficient corollaries, unconditional mixed Piñeiro
     bidiagonal factorization `PineiroParams.stepLineRecurrenceMatrix_bidiagonal`, explicit
     bidiagonal entry ratios, and left/right Darboux transformations.
10. **`Papers/arxiv_2609_07678/PineiroRecurrence.lean`** (Subsection 5.1, Theorem 5.20):
    - Explicit general contour-normalized recurrence coefficients
      `PineiroParams.rawRecurrenceFwdCoeff`, `PineiroParams.rawRecurrenceDiagCoeff`, and
      `PineiroParams.rawRecurrenceBwdCoeff`, unconditional biorthogonal integral-quotient
      identifications, and the general `(p + q + 1)`-term mixed Piñeiro recurrence
      `PineiroParams.rawTypeIIPoly_recurrence`.
11. **`Papers/arxiv_2609_07678/PineiroStepLineRecurrence.lean`** (Subsection 5.1, Corollary 5.21):
    - Step-line pivot constants `PineiroParams.stepPivotConst` (`\widehat\kappa_N`), explicit
      step-line recurrence coefficients `PineiroParams.stepRecurrenceFwdCoeff`,
      `PineiroParams.stepRecurrenceDiagCoeff`, and `PineiroParams.stepRecurrenceBwdCoeff` for all
      `n : ℕ` (with `b^{-i}_n = 0` for `i > n` and `b^q_n = 1`), exact agreement with
      `stepLineRecurrenceMatrix`, Type-II and dual Type-I step-line recurrences
      (`PineiroParams.stepTypeIIPoly_recurrence`, `PineiroParams.stepTypeIPoly_recurrence`), and
      the concrete non-degenerate `(2, 2)` witness `witnessPineiroParams`
      (`witnessPineiroParams_joint_spec`).
