# Counterexamples to the Fractional Coloring Conjecture for Triply Efficient Shadow Tomography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jędrzej Stempin, Santiago Llorens, and Felix Huber,
*"Counterexamples to the fractional coloring conjecture for triply efficient shadow tomography"*
(`arXiv:2608.20113v1`). Every theorem, lemma, corollary, and Appendix A ground-state verification is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *Counterexamples to the fractional coloring conjecture for triply efficient shadow tomography*
- **Author(s)**: Jędrzej Stempin, Santiago Llorens, Felix Huber
- **Copyright**: Copyright © 2026 Jędrzej Stempin, Santiago Llorens, Felix Huber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.20113 (`arXiv:2608.20113v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2608_20113` and are exported through
`Papers/arxiv_2608_20113.lean`.

| Module | Contents |
| :--- | :--- |
| `GraphInvariants.lean` | Lexicographic products `lexProd` and powers `lexPow` (Eq. (16)), independence number monotonicity and multiplicativity, fractional chromatic number `fractionalChromaticNumber` (Eq. (11)), compactness attainment, and Facts (a), (b), (c). |
| `PauliStrings.lean` | `n`-qubit Pauli strings (`SinglePauli`, `PauliLabel`, `pauliMatrix`), anticommutation graphs `pauliAnticommGraph` / `anticommGraph`, `bigExpectationPaulis` (`B_ε(ρ)`, Eq. (3)), `IsShadowEstimate` (Definition 1), `FractionalColoringConjecture` (Conjecture 2 / KGKB25 Conjecture 13), `PolyFractionalColoringQuestion` (Question 8), Gastineau-Hills canonical realizations, lexicographic realizations `lexRealization` / `lexPowRealization` (Eq. (18)), product states `lexPowState`, and Example 3 (`L_3 [C_3]`) on 5 qubits. |
| `AnticommRealization.lean` | General finite-dimensional Hermitian-involution anticommutation realizations (`IsAnticommRealization`), `betaOfRealization`, `betaNumber` (Eqs. (12) and (29)), compactness attainment, alternating `𝔽₂`-form `graphForm`, Darboux basis `exists_darboux_basis`, and universal ordered-product algebra `hermWord`. |
| `RealizationIndependence.lean` | Unconditional realization independence of `β(G)` (`betaOfRealization_eq_betaNumber`, Xu–Schmitz–Wang 2024 Sec. IV Thm. 3) proved via `Cslib.Quantum.PauliRep.exists_unitary_eq_pauli` (Stone–von Neumann) and `Cslib.Quantum.sum_pauliTwirl_kronecker_one`. |
| `BetaNumber.lean` | Structural properties of `β(G)`: Fact (a) monotonicity, Fact (d) `α(G) ≤ β(G)`, Fact (b) exact multiplicativity `β(G [H]) = β(G) · β(H)` and `β(G^{lex m}) = β(G)^m`, and the Lovász orthonormal-representation upper bound `betaNumber_le_of_isOrthonormalRepresentation`. |
| `AntiHeptagon.lean` | Anti-heptagon `antiHeptagon = (cycleGraph 7)ᶜ` (`α = 2`, vertex-transitive, `χ_f = 7/2`), 3-qubit Pauli realization `𝒜` (Eq. (19)), Appendix A seed ground state `seedVec` / `seedState` with exact smallest eigenvalue `-(1 + 2√2)` and uniform expectations `-a = -(1 + 2√2)/7` (Eq. (20)), `α(C̄_7) < β(C̄_7)`, amplified family `(ampRealization m, ampState m)`, Theorem 4, Corollary 5 (`Ω(ε_m^{-2.07598})`), and Theorem A. |
| `BetaAmplification.lean` | Harmonic partial sums `harmonicSum`, integral bound `harmonicSum_le_one_add_log`, Threshold Lemma `threshold_selection` (Lemma 7), general `β`-amplification `theorem_general_amplification` (Theorem 6), Theorem B (`theorem_B`), and concrete anti-heptagon witness `theorem_B_witness_antiHeptagon`. |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_20113.*`) |
| :--- | :--- |
| Definition 1 (Shadow tomography) | `IsShadowEstimate` |
| Set `B_ε(ρ)` (Eq. (3)) | `bigExpectationPaulis`, `chifBigExpectation` |
| Conjecture 2 (KGKB25 Conjecture 13, Eq. (4)) | `FractionalColoringConjecture`, `fractionalColoringConjecture_iff` |
| Theorem A | `theorem_A` |
| Theorem B | `theorem_B`, `theorem_B_witness_antiHeptagon` |
| Facts (a)–(d) (Eqs. (13)–(15)) | `indepNum_le_of_embedding`, `fractionalChromaticNumber_le_of_embedding`, `betaNumber_le_of_embedding`, `indepNum_lexProd`, `fractionalChromaticNumber_lexProd`, `betaNumber_lexProd`, `card_div_indepNum_le_fractionalChromaticNumber`, `fractionalChromaticNumber_eq_card_div_indepNum_of_isVertexTransitive`, `indepNum_le_betaNumber` |
| Example 3 (`L_3 [C_3]`, Eq. (17)) | `lineGraphThree`, `exampleTRealization`, `exampleRRealization`, `exampleL3C3Realization` |
| Lexicographic Pauli realization (Eq. (18)) | `lexRealization`, `lexPowRealization`, `lexPowState`, `pauliExpect_lexPowRealization` |
| Anti-heptagon & realization `𝒜` (Eqs. (19)–(20)) | `antiHeptagon`, `antiHeptagon_indepNum`, `antiHeptagon_fractionalChromaticNumber`, `antiHeptagonRealization`, `pauliExpect_seedState`, `antiHeptagon_alpha_lt_beta` |
| Theorem 4 (Eq. (25)) | `theorem_A_details`, `not_fractionalColoringConjecture_of_antiHeptagon` |
| Corollary 5 | `scaling_exponent_gt_two_point_zero_seven_five_nine_eight`, `corollary_scaling` |
| Theorem 6 (Amplification of `β`, Eq. (31)) | `theorem_general_amplification` |
| Lemma 7 (Threshold Lemma, Eq. (34)) | `threshold_selection`, `threshold_selection_fintype` |
| Question 8 (Open polynomial-scaling question) | `PolyFractionalColoringQuestion`, `polyFractionalColoringQuestion_iff` |
| Appendix A (seed eigenvector) | `seedVec`, `norm_seedVec`, `antiHeptagonHamiltonian_mulVec_seedVec`, `antiHeptagonHamiltonian_minPoly`, `antiHeptagonHamiltonian_eigenvalue_ge`, `antiHeptagonHamiltonian_expect_ge` |

## Upstream Dependencies Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.cycleGraph`, `Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvectorUnitary` / `eigenvectorBasis` / `eigenvalues`, `EuclideanSpace`, `Real.log`, `monotoneOn_of_deriv_nonneg`.
- **TauCeti**: `TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj`.
- **CslibFrontier**: `Cslib.BitString` (`signVal`, `signVal_xor`, `sum_signVal_dotProduct_mul_signVal_dotProduct`), `Cslib.Quantum` (`IsDensityMatrix`, `pureState`, `isDensityMatrix_pureState`, `pauliString`, `pauliXPow`, `pauliZPow`, `PauliRep.exists_unitary_eq_pauli`, `sum_pauliTwirl_kronecker_one`, `trace_kronecker_one_mul`, `partialTraceLeft`), `SimpleGraph.indepNum`, `SimpleGraph.one_le_indepNum`, `SimpleGraph.IsOrthonormalRepresentation`.
