# Analysis of the Sample Complexity for PAC-Learning Functions Defined Over Quantum States

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Jordi Pérez-Guijarro, *"Analysis of the sample complexity for PAC-learning functions defined over quantum states"* (`arXiv:2607.07572v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Analysis of the sample complexity for PAC-learning functions defined over quantum states*
- **Author(s)**: Jordi Pérez-Guijarro
- **Copyright**: Copyright © 2026 Jordi Pérez-Guijarro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07572v1 (`arXiv:2607.07572v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All results — including Hanneke's (2016) optimal classical PAC upper bound, the Audenaert–Nussbaum–Szkoła quantum Chernoff trace-distance inequality, Blumer–Ehrenfeucht–Haussler–Warmuth classical lower bounds, optimal unambiguous state discrimination, and Gershgorin eigenvalue bounds — are proved from first principles on top of `Mathlib`, `Cslib`, `CslibFrontier`, and `PaperLib`.

## Formalized Results (1:1 Correspondence with `main.tex`)

All declarations reside in `namespace Papers.arxiv_2607_07572` and are re-exported by `Papers/arxiv_2607_07572.lean`.

| Paper item (`arXiv:2607.07572`) | Source location | Lean declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Quantum example states, learners, sample complexity | `main.tex:78-126` | `FinDist`, `exampleState`, `QuantumLearner`, `IsQuantumPACLearnerFor`, `IsQuantumPACLearnable`, `quantumSampleComplexity` | `Defs.lean` |
| Classical PAC lower bound Eq. (122) | `main.tex:122` | `nontrivial_log_lower_bound_of_isQuantumPACLearnerFor`, `classical_sample_complexity_lower_bound` | `ClassicalBounds.lean` |
| Definition 1 (Opposite pair of states) & $F$ | `main.tex:132-136` | `IsOppositePair`, `maxOppositeFidelity` | `Defs.lean` |
| Proposition 1 (`first_lower_bound`, App. A) | `main.tex:138-146`, `510-561` | `opposite_pair_sample_complexity_lower_bound`, `proposition_first_lower_bound`, `proposition_first_lower_bound_of_two_le_evcDim`, `not_isQuantumPACLearnable_of_maxOppositeFidelity_eq_one` | `LowerBounds.lean` |
| Proposition 2 (Two-state sample complexity) | `main.tex:157-191` | `proposition_two_state_sample_complexity` | `LowerBounds.lean` |
| Proposition 3 (`unlernability_PAC`, BB84 states) | `main.tex:195-210` | `bb84Domain`, `proposition_unlearnability_PAC` | `TheoremLowerBound.lean` |
| Quantum Chernoff distance $C_Q$ & $\Lambda_{\mathcal{C}}(\alpha)$ | `main.tex:244-252` | `posPow`, `quantumChernoffOverlap`, `quantumChernoffDist`, `lambdaFunc` | `Defs.lean`, `QuantumChernoff.lean` |
| Theorem 1 (`theorem_lower_bound`, App. B) | `main.tex:234-258`, `568-658` | `lambda_sample_complexity_lower_bound`, `theorem_lower_bound`, `theorem_lower_bound_of_two_le_evcDim`, `not_isQuantumPACLearnable_of_exampleState_eq` | `TheoremLowerBound.lean` |
| Proposition 4 (`proposition_example`, App. C) | `main.tex:265-276`, `667-760` | `proposition_lambda_two_state` | `LambdaBounds.lean` |
| Proposition 5 (`upper_bound_proposition`) | `main.tex:280-320` | `proposition_lambda_upper_bound` | `LambdaBounds.lean` |
| Definition 2 (Opposite density-matrix pair) & $B_{\mathcal{C}}$ | `main.tex:331-354` | `IsOppositeDensityPair`, `mixedOppositeBound` | `Defs.lean` |
| Proposition 6 ($\Lambda_{\mathcal{C}}(\alpha) \le B_{\mathcal{C}}$) | `main.tex:350-359` | `proposition_lambda_le_mixedOppositeBound` | `LambdaBounds.lean` |
| Proposition 7 (`Proposition_7`, App. D, $\Lambda_{\mathcal{C}}(\alpha) \le \alpha^2$) | `main.tex:365-375`, `767-913` | `prop7Domain`, `prop7Class`, `proposition_quadratic_lambda` | `QuadraticLambda.lean` |
| Lemma 1 (`lemma_unambiguous_discrimination`) | `main.tex:923-954` | `lemma_unambiguous_discrimination` | `UnambiguousDiscrimination.lean` |
| Lemma 2 (`auxiliary_result_lemma`) | `main.tex:1014-1026` | `auxiliary_result_lemma` | `UnambiguousDiscrimination.lean` |
| Gram overlap chain Eq. (407) (App. F) | `main.tex:406-410`, `1010-1046` | `minEigenvalue_le_one_sub_norm_inner`, `minEigenvalue_gram_chain` | `UnambiguousDiscrimination.lean` |
| Hanneke (2016) classical optimal PAC upper bound | `main.tex:992-999` | `hannekeLearner`, `hanneke_pac_upper_bound` | `Hanneke.lean` |
| Theorem 2 (`proposition_sufficient`, App. E) & Eq. (404) | `main.tex:390-405`, `958-1007` | `proposition_sufficient`, `lambda_ge_eps_mul_minEigenvalue` | `UpperBounds.lean` |
| Multi-copy Gershgorin bound Eq. (460) | `main.tex:458-464` | `minEigenvalue_tensorPower_gram_ge` | `MultiCopy.lean` |
| Proposition 8 (Finite-domain $k$-copy learnability; pairwise distinct rays) | `main.tex:433-470` | `proposition_multicopy_finite_domain` | `MultiCopy.lean` |
| Proposition 9 & Eq. (484) (Multi-copy unlearnability) | `main.tex:476-488` | `unitSphereQubit`, `spherePointClass`, `opposite_pair_kCopy_lower_bound`, `proposition_multicopy_unlearnable` | `MultiCopy.lean` |
| Non-degenerate joint non-vacuity witness | — | `qubitWitnessStates`, `qubit_two_state_joint_witness` | `MultiCopy.lean` |

## Formalization Notes

1. **Nontriviality hypothesis in Eq. (122), Proposition 1, and Theorem 1 (`arXiv:2607.07572`, `main.tex:122`, `main.tex:138-146`, `main.tex:234-254`, `main.tex:510-561`, `main.tex:568-658`)**:
   - The classical PAC sample-complexity lower bound $\Omega(\frac{d + \ln(1/\delta)}{\epsilon})$ invoked at `main.tex:122`, and consequently the combined $\frac{1}{\epsilon}\ln(1/\delta)$ term in Proposition 1 (`main.tex:138-146`) and Theorem 1 (`main.tex:234-254`), requires the standard Blumer–Ehrenfeucht–Haussler–Warmuth nontriviality condition (`IsNontrivial C`: there exist two concepts $c_1, c_2 \in \mathcal{C}$ that agree on at least one point and disagree on at least one point).
   - Without `IsNontrivial C`, the 2-concept complementary class $\mathcal{C} = \{c, \neg c\}$ on two orthogonal states $\{|0\rangle, |1\rangle\}$ has VC-dimension $d = 1$ and an opposite pair with $F = 0$, yet can be $(\epsilon, \delta)$-PAC learned with $t = 1$ single quantum example for every $\epsilon, \delta \in (0, 1)$, because any single labeled state $(|b\rangle, c(|b\rangle))$ uniquely identifies $c$ with zero error.
   - We commit explicit counterexamples proved under standard Lean axioms in `Papers.arxiv_2607_07572.proposition_first_lower_bound_counterexample_trivial` (`LowerBounds.lean`) and `Papers.arxiv_2607_07572.theorem_lower_bound_counterexample_trivial` (`TheoremLowerBound.lean`).
   - Sharp repair: adding `IsNontrivial C` restores both Proposition 1 (`proposition_first_lower_bound`) and Theorem 1 (`theorem_lower_bound`), and holds automatically whenever `2 ≤ evcDim C` (`proposition_first_lower_bound_of_two_le_evcDim`, `theorem_lower_bound_of_two_le_evcDim`). Moreover, the purely quantum lower bounds `opposite_pair_sample_complexity_lower_bound` and `lambda_sample_complexity_lower_bound` hold unconditionally for every concept class without `IsNontrivial C`.

## Upstream Library Reuse

- **`Cslib`**: `Cslib.MachineLearning.PACLearning.{Defs,VCDimension}` (`ConceptClass`, `SetShatters`, `evcDim`, `HasFiniteVCDim`, `Learner`, `LabeledSample`, `error`, `optimalError`, `IsRealizableBy`).
- **`CslibFrontier`**: `CslibFrontier.MachineLearning.PACLearning.{VCDimension,Realizable,VCLowerBound,EpsilonNet,VCUpperBound}` (`IsRPACLearnerFor`, `card_le_of_isRPACLearnerFor`, `vcSampleSize`, `measure_pi_not_isEpsNet_le_of_vcSampleSize_le`), `CslibFrontier.Foundations.Quantum.{DensityMatrix,DensityMatrix.Pure,DensityMatrix.FidelityTraceDistance,DensityMatrix.TraceDistanceDataProcessing,POVM.Density,Pauli,Clifford}` (`IsDensityMatrix`, `pureState`, `POVM`, `POVM.densityProb`, `traceDistance`, `traceDistance_pureState`, `helstrom_success_le`, `helstromPOVM`, `helstromPOVM_success`, `pauliX`, `pauliY`, `pauliZ`), `CslibFrontier.Foundations.LinearAlgebra.Matrix.{PolarDecomposition,PosSemidefTrace}`, `CslibFrontier.Probability.{Product,Chernoff,Concentration}` (`Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`).
- **`PaperLib`**: `PaperLib.LinearAlgebra.Matrix.GershgorinDisc` (`Matrix.exists_mem_gershgorinDisc_of_hasEigenvalue`, `Matrix.mem_gershgorinDisc_iff`, `Matrix.offDiagRowSum_def`).
