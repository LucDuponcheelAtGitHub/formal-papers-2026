module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.AlgorithmBounds
public import Papers.arxiv_2609_30817.CachedCodeData
public import Papers.arxiv_2609_30817.CachedDescent
public import Papers.arxiv_2609_30817.CachedLinearAlgebra
public import Papers.arxiv_2609_30817.CodeAutomaton
public import Papers.arxiv_2609_30817.CodeDeficiency
public import Papers.arxiv_2609_30817.Concrete
public import Papers.arxiv_2609_30817.ConcreteCycle
public import Papers.arxiv_2609_30817.CostCodeData
public import Papers.arxiv_2609_30817.CostCompression
public import Papers.arxiv_2609_30817.CostCycleSolver
public import Papers.arxiv_2609_30817.CostDescent
public import Papers.arxiv_2609_30817.CostDescentMatrix
public import Papers.arxiv_2609_30817.CostExamples
public import Papers.arxiv_2609_30817.CostFinal
public import Papers.arxiv_2609_30817.CostInitial
public import Papers.arxiv_2609_30817.CostMatrix
public import Papers.arxiv_2609_30817.CostModel
public import Papers.arxiv_2609_30817.CostOutput
public import Papers.arxiv_2609_30817.CostPrefix
public import Papers.arxiv_2609_30817.CostPrefixBounds
public import Papers.arxiv_2609_30817.CostPrefixMatrix
public import Papers.arxiv_2609_30817.CostPrefixPolynomial
public import Papers.arxiv_2609_30817.CostPreprocess
public import Papers.arxiv_2609_30817.CostTotalBounds
public import Papers.arxiv_2609_30817.CycleCertificate
public import Papers.arxiv_2609_30817.CycleCompression
public import Papers.arxiv_2609_30817.ExecutableExamples
public import Papers.arxiv_2609_30817.ExecutableSolver
public import Papers.arxiv_2609_30817.ExtractionDescent
public import Papers.arxiv_2609_30817.FiniteCache
public import Papers.arxiv_2609_30817.FlowerAutomaton
public import Papers.arxiv_2609_30817.FlowerCompression
public import Papers.arxiv_2609_30817.FlowerPaths
public import Papers.arxiv_2609_30817.FlowerRefinement
public import Papers.arxiv_2609_30817.FlowerRenewal
public import Papers.arxiv_2609_30817.FlowerSolver
public import Papers.arxiv_2609_30817.GlobalNumericBounds
public import Papers.arxiv_2609_30817.HubAssembly
public import Papers.arxiv_2609_30817.HubCode
public import Papers.arxiv_2609_30817.HubGraph
public import Papers.arxiv_2609_30817.HubLowerCode
public import Papers.arxiv_2609_30817.HubLowerMachine
public import Papers.arxiv_2609_30817.HubLowerMatrices
public import Papers.arxiv_2609_30817.HubLowerPacking
public import Papers.arxiv_2609_30817.HubLowerWitness
public import Papers.arxiv_2609_30817.HubPaddingStates
public import Papers.arxiv_2609_30817.HubPaths
public import Papers.arxiv_2609_30817.HubRefined
public import Papers.arxiv_2609_30817.HubSpectral
public import Papers.arxiv_2609_30817.InputBounds
public import Papers.arxiv_2609_30817.KraftCompleteness
public import Papers.arxiv_2609_30817.KraftDeficiency
public import Papers.arxiv_2609_30817.MatrixCore
public import Papers.arxiv_2609_30817.MatrixGrowth
public import Papers.arxiv_2609_30817.Mortality
public import Papers.arxiv_2609_30817.MortalityBridge
public import Papers.arxiv_2609_30817.PurePowers
public import Papers.arxiv_2609_30817.QuadraticBound
public import Papers.arxiv_2609_30817.Statement
public import Papers.arxiv_2609_30817.StoredCodeBridge

/-!
# Quadratic Bounds for Uncompletable Words and Matrix Mortality (`arXiv:2609.30817v2`)

Complete formalization in Lean 4 of the mathematical results of Rahul Chandelkar and
Samrath Singh Chadha, *"Quadratic bounds for uncompletable words and matrix mortality"*
(`arXiv:2609.30817v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Summary of formalized results

* **Uncompletable words (`Target.quadraticBoundForGeneralCodes`,
  `Target.uncompletableMinLen_le_quadratic`)**: Every finite nonempty incomplete uniquely
  decipherable code `C` of nonempty words of length at most `k ≥ 1` over any finite alphabet has
  an uncompletable word of length at most `4 * k ^ 2 - 3 * k`. Proved both via the finite-state
  suffix quotient (`CodeAutomaton`) and the literal flower automaton (`FlowerAutomaton`), including
  the petal-deletion bijection and renewal identity (`FlowerPaths.deletionInsertionEquiv`,
  `FlowerAutomaton.adjacency_renewal`) and the finite Kraft completeness criterion
  (`CodeAutomaton.kraft_eq_one_complete`).
* **Polynomial-time constructive solver (`CostFinal.solveW`,
  `CostFinal.fully_verified_construction`, `FlowerAutomaton.solve_word_eq_suffix`)**: An executable
  decision-and-search algorithm over an explicit codeword list that either certifies completeness or
  returns an uncompletable word of length at most `4 * k ^ 2 - 3 * k` killing the literal flower
  transition matrix, within a proved register-work bound `4174 * (L + d + 1) ^ 14`.
* **Matrix mortality (`Hub.mortality_quadratic_jsr`, `Hub.spectral_componentwise_jsr`,
  `HubLower.mortality_upper_and_lower`)**: Connected to canonical `Matrix.jointSpectralRadius` and
  `Digraph` / `Digraph.SCC` / `Digraph.IsAcyclic` carriers: every nonempty finite family of
  nonnegative integer `n × n` matrices with `Matrix.jointSpectralRadius ≤ 1` whose
  `Hub.supportDigraph` SCCs each admit a cycle hub has a zero product of length at most
  `4 * n ^ 2 - 3 * n`, alongside componentwise and finite-monoid refinements.
* **Matching quadratic lower bounds (`HubLower.exact_omitted_code`,
  `HubLower.all_dimensions_quadratic_lower`)**: Explicit uniform omitted codes `omittedUniform k`
  and `(2 * k - 1)`-state partial deterministic automata establishing `U(X_k) = k ^ 2 + k - 1` and
  dimension-padded zero-product lower bounds `n ^ 2 / 4` for all `n ≥ 3`.
* **Repeated-product contraction (`CodeAutomaton.uncompletable_of_mass_power`,
  `killing_rotations_product_of_power`)**: Quantitative power-criterion contraction
  `s ^ (n + 1) < h ^ n` and worked thresholds.

All empirical pilot benchmarking (, Table 1) is outside the mathematical theorem
scope and not formalized.

## Source correspondence

* `code-bounds-proof.tex` (`arXiv:2609.30817v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

end Papers.arxiv_2609_30817
