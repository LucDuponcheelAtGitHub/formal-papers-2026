# Refined Upper Bounds for the Numerical Radius via Weighted Operator Means (`arXiv:2602.04134v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shankhadeep Mondal, Ram Narayan Mohapatra, and Kasun Tharuka Dewage, *Refined upper bounds for the numerical radius via weighted operator means* (`arXiv:2602.04134v2`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source verified: Shankhadeep Mondal, Ram Narayan Mohapatra, and Kasun Tharuka Dewage, *Refined upper bounds for the numerical radius via weighted operator means*, `arXiv:2602.04134v2`.

None.

## Source & Attribution

- **Title**: *Refined upper bounds for the numerical radius via weighted operator means*
- **Author(s)**: Shankhadeep Mondal, Ram Narayan Mohapatra, Kasun Tharuka Dewage
- **Copyright**: Copyright © 2026 Shankhadeep Mondal, Ram Narayan Mohapatra, Kasun Tharuka Dewage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04134 (`arXiv:2602.04134v2`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2602_04134` over an arbitrary complex Hilbert space `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`, bounded operators `H →L[ℂ] H`, and `2 × 2` block operators on `WithLp 2 (H × H)`, using the canonical operator modulus `ContinuousLinearMap.modulus`, continuous functional calculus real powers `P ^ t`, numerical radius `ContinuousLinearMap.numericalRadius`, and `ContinuousLinearMap.blockOp`:

- [`Papers/arxiv_2602_04134.lean`](Papers/arxiv_2602_04134/): root module re-exporting all submodules.
- [`Papers/arxiv_2602_04134/Basic.lean`](Papers/arxiv_2602_04134/Basic.lean): normal operator identities (`w(T) = ‖T‖`, `r(T) = w(T)`, `|T*| = |T|`), `1`-Lipschitz continuity of `w`, norm continuity of `t ↦ P ^ t` for strictly positive operators `P`, and algebraic, norm, numerical-radius, modulus, and functional-calculus power identities for `2 × 2` diagonal and off-diagonal block operators (`diagBlockOp`, `offDiagBlockOp`).
- [`Papers/arxiv_2602_04134/WeightedBound.lean`](Papers/arxiv_2602_04134/WeightedBound.lean): parameterized upper-bound objective `Φ_{A,r}(θ)` (`weightedBound`), Theorem 2.1, Corollaries 2.2 and 2.4, Proposition 2.5, Proposition 3.1, and Corollaries 3.2 and 3.5.
- [`Papers/arxiv_2602_04134/BlockMatrix.lean`](Papers/arxiv_2602_04134/BlockMatrix.lean): off-diagonal `2 × 2` block operator matrix estimates (Theorem 4.1, Corollary 4.2, Proposition 4.3, Remark 4.4, Corollary 4.5).
- [`Papers/arxiv_2602_04134/Sharpness.lean`](Papers/arxiv_2602_04134/Sharpness.lean): equality characterizations for normal operators and symmetric off-diagonal block operators (Theorem 5.1, Propositions 5.2, 5.3, and 5.4), including the unitary reflection `w([[0, A], [A, 0]]) = w(A)`.
- [`Papers/arxiv_2602_04134/Examples.lean`](Papers/arxiv_2602_04134/Examples.lean): explicit `2 × 2` complex Hilbert space examples on `WithLp 2 (ℂ × ℂ)` illustrating equality and strict inequality (Examples 6.1–6.4).

## Paper-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration (`Papers.arxiv_2602_04134`) |
| --- | --- | --- |
| Theorem 2.1 | Weighted upper bound `w(A) ^ (2 * r) ≤ Φ_{A,r}(θ)` for `r ≥ 1`, `θ ∈ [0, 1]` | `numericalRadius_rpow_le_weightedBound` |
| Corollary 2.2 | Symmetric case `θ = 1 / 2` | `numericalRadius_rpow_le_symmetric` |
| Corollary 2.4 | Operator-norm upper bound via `w(T) ≤ ‖T‖` | `numericalRadius_rpow_le_opNorm_bound` |
| Proposition 2.5 | Continuity, attainment of minimum on `[0, 1]` for invertible `A`, and strict improvement | `continuous_weightedBound`, `exists_isMinOn_weightedBound`, `numericalRadius_rpow_le_inf_weightedBound` |
| Proposition 3.1 | Spectral-radius bound when `|A|^{2rθ} |A*|^{2r(1-θ)}` is normal | `numericalRadius_rpow_le_spectral` |
| Corollary 3.2 | Symmetric spectral-radius bound (`θ = 1 / 2`) | `numericalRadius_rpow_le_spectral_symmetric` |
| Corollary 3.5 | Symmetric operator-norm bound under normality of `|A|^r |A*|^r` | `numericalRadius_rpow_le_opNorm_symmetric_of_normal` |
| Theorem 4.1 | Parameterized bound for `T = [[0, A], [B, 0]]` on `WithLp 2 (H × H)` | `numericalRadius_offDiagBlockOp_rpow_le` |
| Corollary 4.2 | Symmetric off-diagonal block specialization (`B = A`, `θ = 1 / 2`) | `numericalRadius_symmOffDiagBlockOp_rpow_le` |
| Proposition 4.3 | Spectral-radius formulation for `T = [[0, A], [B, 0]]` | `numericalRadius_offDiagBlockOp_rpow_le_spectral` |
| Remark 4.4 | Coincidence `r(S_j) = w(S_j) = ‖S_j‖` for normal auxiliary products | `block_aux_normal_eq` |
| Corollary 4.5 | Classical bound `w([[0, A], [B, 0]]) ≤ (1 / 2) (‖A‖ + ‖B‖)` | `numericalRadius_offDiagBlockOp_le_half_add_opNorm` |
| Theorem 5.1 | Equality in Theorem 2.1 at `θ = 1 / 2` for normal `A` | `numericalRadius_rpow_eq_symmetric_of_isStarNormal`, `weightedBound_half_eq_of_isStarNormal` |
| Proposition 5.2 | Continuity and minimum comparison chain on `[0, 1]` for invertible `A` | `weightedBound_continuousOn_and_min_chain` |
| Proposition 5.3 | Equality in Proposition 3.1 at `θ = 1 / 2` for normal `A` | `numericalRadius_rpow_eq_spectral_symmetric_of_isStarNormal` |
| Proposition 5.4 | Equality in Theorem 4.1 for `T = [[0, A], [A, 0]]` with normal `A` | `numericalRadius_offDiagBlockOp_self`, `numericalRadius_symmOffDiagBlockOp_rpow_eq_of_isStarNormal` |
| Example 6.1 | Nilpotent `2 × 2` operator `A = [[0, 2], [0, 0]]` attaining equality at `r = 1, θ = 1 / 2` | `example_6_1` |
| Example 6.2 | Positive normal `A = [[2, 0], [0, 1]]` attaining equality `w(A) ^ (2 * r) = 2 ^ (2 * r)` | `example_6_2` |
| Example 6.3 | Invertible non-normal `A = [[1, 2], [0, 1]]` and minimization over `[0, 1]` | `example_6_3` |
| Example 6.4 | Non-normal `T = [[0, A], [A, 0]]` (`A = [[1, 1], [0, 1]]`) with `w(T) ^ 2 = 9 / 4 < 49 / 20` | `example_6_4` |
