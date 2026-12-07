# Quantum Algorithm for Valiant-Vazirani Reduction (`arXiv:2606.18428`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Patrick Kelly, Victoria S. Ordonez, Michael R. Geller, and
Yohannes Abate, *Quantum algorithm for Valiant-Vazirani reduction* (`arXiv:2606.18428v1`).

All definitions, circuit constructions, probability bounds, and main theorems in Sections 2 and 3
(including the Figure 2 Abrams-Lloyd postselection bound) are formalized and proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical
`CslibFrontier` carriers (`Cslib.Logic.PL.CNF`, `Cslib.BitString.LinearHash.affineHash`,
`Cslib.Probability.IsPairwiseIndependentHash`,
`Fintype.sq_one_sub_mul_expect_le_dens_mul_expect_sq`, and
`Cslib.Quantum.{Qubits, Circuit, GateCode, ket, measureProb}`). Section 1 reviews prior
torsion-Hamiltonian state discrimination literature without proving new theorems and is outside
the theorem scope.

## Source & Attribution

- **Title**: *Quantum algorithm for Valiant-Vazirani reduction*
- **Author(s)**: Patrick Kelly, Victoria S. Ordonez, Michael R. Geller, Yohannes Abate
- **Copyright**: Copyright © 2026 Patrick Kelly, Victoria S. Ordonez, Michael R. Geller, Yohannes Abate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18428 (`arXiv:2606.18428v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2606_18428` and are re-exported by
`Papers/arxiv_2606_18428.lean`.

| Module | Paper Scope (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1, §3 intro (`L175–235, 326–334, 430–433`) | `ThreeClause`, `ThreeCNF`, `card_threeClause`, `HashSeed`, `hashEval`, `filteredEval`, `filteredCount`, `packOracleState`, `ImplementsOracle`, `ccnotCount` |
| `IsolationProbability.lean` | §2.2, §3.2 (`L217–309, 448–450`) | `exists_optimal_k`, `expect_filteredCount`, `expect_filteredCount_sq`, `dens_filteredCount_pos_ge_secondMoment`, `secondMomentRatio_gt_lambda_div`, `dens_filteredCount_pos_gt_one_div_seventeen`, `dens_filteredCount_ge_two_le_one_div_128`, `valiantVazirani_unique_prob_gt_one_div_32`, `exists_k_unique_prob_gt_one_div_32`, `dens_all_fail_independent_trials_lt` |
| `HashCNF.lean` | §3.1 (`L336–409`) | `rowSupport`, `hashEval_eq_zero_iff_rowSupport`, `xorClauses`, `eval_xorClauses_iff`, `hashThreeCNF`, `filteredThreeCNF`, `canonicalAux`, `eval_filteredThreeCNF_iff`, `numSolutions_filteredThreeCNF_eq`, `hashThreeCNF_length_le_of_nonzero`, `hashThreeCNF_length_le`, `hashThreeCNF_length_le_quad` |
| `ModularCircuit.lean` | §3.2 (`L374–380, 410–461`) | `threeAndCodes`, `threeAndCleanCodes`, `clauseSignatureCodes`, `readBit_classicalRun_clauseSignatureCodes`, `conjunctionLadderCodes`, `classicalRun_conjunctionLadderCodes`, `classicalRun_uncompute_sandwich`, `threeCNFOracleCodes`, `implementsOracle_threeCNFOracleCodes`, `threeCNFOracle_resources`, `auxComputeCodes`, `filteredOracleCodes`, `implementsOracle_filteredOracleCodes`, `filteredOracle_resources_cubic` |
| `AbramsLloydEncoder.lean` | Fig. 2, §3–§4 (`L314–335, 447–469`) | `hadamardLayer`, `hadamardLayer_eval_ket_apply`, `abramsLloydCodes`, `abramsLloyd_postselect_amplitudes`, `abramsLloyd_postselect_prob_eq`, `abramsLloyd_postselect_prob_ge_half`, `quantumValiantVazirani_reduction`, `quantumValiantVazirani_nonvacuity_witness` |

## Upstream Libraries Reused

- `CslibFrontier.Logics.Propositional.CNF`: `Cslib.Logic.PL.{Literal, Clause, CNF, eval, Satisfiable}`
- `CslibFrontier.Probability.BitString.AffineHash` & `PairwiseIndependentHash`: `Cslib.BitString.LinearHash.{affineHash, isPairwiseIndependentHash_affineHash}`, `Cslib.Probability.IsPairwiseIndependentHash.{dens_filter_apply_eq, dens_filter_apply_eq_and_apply_eq, expect_card_filter_apply_eq, expect_card_filter_mul_card_filter_sub_one}`
- `CslibFrontier.Foundations.Data.Finset.PaleyZygmund`: `Fintype.sq_one_sub_mul_expect_le_dens_mul_expect_sq`
- `CslibFrontier.Computability.Circuit.Quantum.{Basic, Code, Classical}` & `Foundations.Quantum.Measurement`: `Cslib.Quantum.{Qubits, Circuit, Gate, GateCode, ket, measureProb}`

## Formalization Notes

1. **Second-moment ratio inequality (`main.tex:271-272`, `arXiv:2606.18428`)**: In Section 2.2,
   the display chain applies the second-moment inequality and substitutes `𝔼(X^2) ≤ λ + λ^2`
   into the denominator, writing `Pr(X > 0) ≥ 𝔼(X)^2 / 𝔼(X^2) = λ / (1 + λ)`. Because
   `𝔼(X^2) = s / 2^k + s(s - 1) / 2^{2k} = λ + λ^2 - s / 2^{2k} < λ + λ^2` whenever `s > 0`,
   the step is a strict inequality `>` rather than `=`. The witness
   `Papers.arxiv_2606_18428.secondMomentRatio_ne_lambda_div_witness` exhibits `n = 1`, `s = 1`,
   `k = 3` (satisfying `8s ≤ 2^k < 16s`), where `𝔼(X)^2 / 𝔼(X^2) = 1 / 8 ≠ 1 / 9 = λ / (1 + λ)`.
   The repaired strict inequality `Papers.arxiv_2606_18428.secondMomentRatio_gt_lambda_div`
   preserves all downstream bounds (`Pr(X > 0) > 1 / 17` and `Pr(X = 1) > 1 / 32`).
2. **All-zero hash row edge case (`main.tex:353-372, 400-401`, `arXiv:2606.18428`)**: Section 3.1
   unravels each row of `A` with `t_i - 1` auxiliary variables and reports `m' = 4 ∑_{i=1}^k t_i`
   clauses. For an all-zero row (`t_i = 0`) with `b_i = 1`, `4 ∑ t_i = 0` yields an empty CNF,
   which is identically satisfied and cannot encode the unsatisfiable equation `0 = 1` (witnessed
   by `Papers.arxiv_2606_18428.zeroRow_unsat_no_empty_cnf`). In `HashCNF.lean`, all row weights
   (`t_i = 0`, `t_i = 1`, `t_i ≥ 2`) are encoded in exact 3-CNF by emitting a two-clause
   contradiction on one auxiliary variable when `(t_i = 0, b_i = 1)` and a single padded
   3-literal clause for the row-target condition. This preserves exact solution counts for all
   `(A, b)` (`numSolutions_filteredThreeCNF_eq`), achieves `m' ≤ 4 ∑ t_i ≤ 4 k n` whenever every
   `b_i = 1` row is nonzero (`hashThreeCNF_length_le_of_nonzero`), and gives the unconditional
   quadratic bound `m' ≤ 4 ∑ t_i + 2 k ≤ (4n + 2)(n + 3)` (`hashThreeCNF_length_le_quad`).
   In `ModularCircuit.lean`, `filteredOracleCodes` reversibly computes and uncomputes the
   uniquely determined auxiliary variables `canonicalAux seed x` via CNOTs on clean ancillas,
   yielding the exact `n`-qubit oracle action `U |x⟩|0⟩^{⊗ r}|y⟩ = |x⟩|0⟩^{⊗ r}|y ⊕ φ(x)⟩`
   (`implementsOracle_filteredOracleCodes`).
