# Quadratic Lower and Upper Bounds on the Border Determinantal Complexity of Power Sums (`arXiv:2606.11090v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Karthik Sheshadri's paper *"A short proof of a quadratic lower bound on
the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human
exposition"* (`arXiv:2606.11090v2`) in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2606_11090`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), backed by
our unconditional Lean 4 proof of the Multihomogeneous Bézout Theorem
`PaperLib.AlgebraicGeometry.multihomogeneous_bezout_card_isolatedZeros_le`.

## Source & Attribution

- **Title**: *A short proof of a quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition*
- **Author(s)**: Karthik Sheshadri
- **Copyright**: Copyright © 2026 Karthik Sheshadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11090 (`arXiv:2606.11090v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure and Main Results

All declarations live in `namespace Papers.arxiv_2606_11090` and are exported via
`Papers/arxiv-2606.11090.lean`:

- **`Papers/arxiv-2606.11090/Defs.lean`** (Sections 1 & 3):
  - `affinePencil` and `affinePencilEval` (Equation (1)), canonical upstream aliases `HasDetRep` and
    `detComplexity` (`Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation` and
    `Cslib.Circuits.Arithmetic.determinantalComplexity`), transpose-symmetric models
    `HasSymmDetRep` and `symmDetComplexity`, and coefficientwise border models `HasBorderDetRep`,
    `borderDetComplexity`, `HasBorderSymmDetRep`, and `borderSymmDetComplexity`, together with
    `totalDegree_le_of_hasBorderDetRep`.
  - Diagonal and Fermat power sums `diagonalPowerSum` ($F_{N,d} = \sum_{i=1}^N x_i^d$) and
    `fermatPowerSum` ($F_n = \sum_{i=1}^n x_i^n$), scaling constant `fermatAlpha`
    ($\alpha = 2^{-(n-1)}$), derivative-slice system `sliceSystemPoly` / `sliceSystemMap`
    (Equation (3)), `sliceJacobiMatrix`, `IsSimpleSliceSolution`, and `IsSmoothZero`.
- **`Papers/arxiv-2606.11090/PowerSumPoints.lean`** (Sections 3 & 6.1):
  - **Lemma 3.1** (`lemma_3_1_powerPoints`): exact count $N = n(n - 1)^{n - 2}$ of complex
    solutions to system (3) for $F_n$ ($n \ge 3$), all simple and all smooth zeros of $F_n$.
  - **Example 3.2** (`example_3_2_cubic`): explicit $6$ simple solutions for $F_3$ at
    $\alpha = 1/4$, contrasted with the coalescing non-simple root $(-1, 1, 0)$ at $\alpha = 1$.
  - `IsSimpleSliceSolution.isIsolatedZero` and **Lemma 6.1** (`lemma_6_1_persistence`): Euclidean
    isolation of simple solutions and persistence of at least $n(n - 1)^{n - 2}$ distinct simple
    smooth solutions across an open neighborhood of $F_n$ in the coefficient space
    `BoundedDegCoeffs n d` via the Banach Implicit Function Theorem.
- **`Papers/arxiv-2606.11090/KernelIncidence.lean`** (Sections 4 & 5):
  - Jacobi's formula (`pderiv_det_affinePencil`, `eval_pderiv_det_affinePencil`, Equation (5)) and
    **Lemma 4.1** (`lemma_4_1_adjugate`, `lemma_4_1_adjugate_of_isSmoothZero`).
  - Hyperplane avoidance (`exists_forall_dotProduct_ne_zero`), codimension-$1$ kernel reduction
    (`exists_matrix_ker_eq_span_singleton`, `rightKernel_of_reduced_and_leftKernel`), the
    $(N + 2m)$-equation incidence system `ordinaryIncidenceSystem` (Equation (7)), and
    **Lemma 4.2** (`lemma_4_2_isolatedLift`).
  - **Theorem 5.1** (`theorem_5_1_multihomogeneousBezout`), Chow Bézout evaluation
    `multihomogBezoutBound_ordinaryIncidence_eq` (Equations (9)–(10)), and **Proposition 5.2**
    (`proposition_5_2_detCount`: $|S| \le B(m, N)$).
- **`Papers/arxiv-2606.11090/SymmetricIncidence.lean`** (Section 7):
  - Symmetric $(N + m)$-equation incidence system `symmetricIncidenceSystem` (Equation (12)),
    `symmetric_isolatedLift`, `multihomogBezoutBound_symmetricIncidence_eq`, and
    `symmetric_detCount` ($|S| \le 2^{N - 2}\binom{m}{N - 1}$).
- **`Papers/arxiv-2606.11090/UpperBounds.lean`** (Section 8):
  - Nilpotent shift blocks $T(t) = I - t J$ and $T(t)^{-1}$ (`upperShiftUnit`, `upperShiftInv`),
    explicit ordinary representations of size $1 + N(d - 1)$ (`hasDetRep_diagonalPowerSum`,
    `detComplexity_fermatPowerSum_le`), and explicit symmetric representations of size
    $1 + 2N(d - 1)$ (`hasSymmDetRep_diagonalPowerSum`, `symmDetComplexity_fermatPowerSum_le`) under
    standard Lean axioms.
- **`Papers/arxiv-2606.11090/MainResults.lean`** (Sections 5.3, 6.2, 7, 8):
  - Vandermonde and exponential binomial bounds (`ordinaryBezoutCoeff_le_two_pow_mul_choose`,
    `choose_le_exp_mul_div_pow`, `ordinaryBezoutCoeff_le_four_exp_pow`, Equation (11),
    `symmBezoutCoeff_le_two_exp_pow`).
  - **Theorem 1.1** (`theorem_1_1_main`): for every $n \ge 3$ over $\mathbb{C}$,
    $\frac{(n - 1)^2}{4 e} \le \mathrm{bdc}(F_n) \le \mathrm{dc}(F_n) \le 1 + n(n - 1)$ and
    $\frac{(n - 1)^2}{2 e} \le \mathrm{bsdc}(F_n) \le \mathrm{sdc}(F_n) \le 1 + 2n(n - 1)$, with
    explicit $\Theta(n^2)$ bounds.
  - **Corollary 8.1** (`corollary_8_1_anyDegree`): for all $N \ge 3$ and $d \ge 2$ over
    $\mathbb{C}$,
    $\frac{(N - 1)(d - 1)}{4 e} \le \mathrm{bdc}(F_{N,d}) \le \mathrm{dc}(F_{N,d}) \le 1 + N(d - 1)$
    and
    $\frac{(N - 1)(d - 1)}{2 e} \le \mathrm{bsdc}(F_{N,d}) \le \mathrm{sdc}(F_{N,d}) \le 1 + 2N(d - 1)$,
    with explicit $\Theta(N d)$ bounds.
  - `nonvacuity_fermat_cubic_witness`: concrete $n = 3$ non-vacuity witness on $F_3$.
