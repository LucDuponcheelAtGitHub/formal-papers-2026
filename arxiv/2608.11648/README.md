# A Quantum/Classical Example Oracle Separation for Making Things Up

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Kenny Chen, *"A Quantum/Classical Example Oracle Separation for Making Things Up"* (`arXiv:2608.11648`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero megatheorems, and zero conjecture axioms.

## Source & Attribution

- **Title**: *A Quantum/Classical Example Oracle Separation for Making Things Up*
- **Author(s)**: Kenny Chen
- **Copyright**: Copyright © 2026 Kenny Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11648 (`arXiv:2608.11648`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2608_11648` and are exported through the umbrella module `Papers/arxiv_2608_11648.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2608_11648.lean` | Root umbrella re-exporting all seven submodules. |
| `Papers/arxiv_2608_11648/Preliminaries.lean` | PAC function learning, approximate generators, PAC-GEN learning, induced distributions and distribution classes, total variation distance (Lemma 2.1), `SAMPLE`/`QSAMPLE`/`PEX` oracles, Sweke et al.'s Theorem 3.1 and Conjecture 3.1, and one-way functions/permutations, hardcore predicates, and Goldreich–Levin (Theorems 2.1 and 2.2). |
| `Papers/arxiv_2608_11648/LinearSolveBool.lean` | Multi-tape Turing machine polynomial-time `GF(2)` linear-system solvers (`solveInnerProductBool`, `simonSolveBool`), exact algebraic correctness, and uniform random spanning bounds for the `b = 0` recovery phase. |
| `Papers/arxiv_2608_11648/OneWaySeparation.lean` | Proof of Theorem 3.2: exact PPT PAC-GEN generator using one forward query to a one-way permutation `g`, paired with uniform PAC learning impossibility (`≤ 3/4 + negl(n)` agreement) for both plain PPT and oracle-access PPT learners/hypotheses, plus non-vacuity witness. |
| `Papers/arxiv_2608_11648/Pseudoperiod.lean` | Probably Approximate Simon's (PAS) functions `f_a(x) = g(x) + g(x + a)`, pseudoperiod factor `ε(f, a)`, quadrilateral face partition and differential cardinality `N(g, a, t)`, exact binomial law `Bin(2^(n-2), 2^-n)` (Lemma 4.2), and high-probability concentration bound `ε(f_a, a) = O(n / (2^n log n))` (Lemma 4.1), plus non-vacuity witness. |
| `Papers/arxiv_2608_11648/ApproxSimon.lean` | Quantum `QSAMPLE` + Hadamard Fourier sampling distribution, unconditional proof of Theorem 4.1 (Kaplan et al.'s Approximate Promise Simon's theorem), and efficient `QSAMPLE` PAC-GEN upper bound (`3 * (n + s)` copies, TV distance `0`, failure `≤ 2⁻ˢ`). |
| `Papers/arxiv_2608_11648/IdealWorldCoupling.lean` | Adaptive dual-oracle query trees (`DualQueryTree`), Lemma 2.1 known-set TV lower bound, Real-vs-Ideal compatibility coupling on `a`-pair-free runs, average fresh-guess probability bound, and Cleve's `Ω(2^(n/2))` classical period-finding lower bound. |
| `Papers/arxiv_2608_11648/ClassicalLowerBound.lean` | Classical-example PAC-GEN learners (`GenTree`, `ClassicalOracleGenLearner`, `ofSampleOracle`, `PolyQueryClassicalGenLearner`), quantitative TV lower bound `1 - (q_s + 1) / 2^n - C(q_s + q_g + q_gen + 1, 2) / (2^n - 1)`, and Theorem 4.2 (both finite-`n` and single-fixed-oracle separations), plus non-vacuity witness. |

## Source-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_2608_11648`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (informal, `main.tex:129-131`, see Thm. 3.1) | `function_learnability_implies_distribution_generation` | `Preliminaries.lean` |
| Conjecture 1.1 (informal, `main.tex:133-136`, see Conj. 3.1) | `SwekeFunctionHardnessImpliesDistHardness` | `Preliminaries.lean` |
| Theorem 1.2 (informal, `main.tex:169-171`, see Thm. 3.2) | `function_hardness_does_not_imply_distribution_hardness` | `OneWaySeparation.lean` |
| Theorem 1.3 (informal, `main.tex:173-176`, see Thm. 4.2) | `qsample_gennable_sample_not_learnable` | `ClassicalLowerBound.lean` |
| Definition 2.1 (`def:pac_learning_functions`, `main.tex:238-244`) | `IsUniformRPACLearner`, `uniformLearning_learns_to_isUniformRPACLearner` | `Preliminaries.lean` |
| Definition 2.2 (Approximate generator, `main.tex:246-248`) | `IsApproxGenerator` | `Preliminaries.lean` |
| Definition 2.3 (`def:pac_gen_learning`, `main.tex:249-252`) | `IsPACGenLearner`, `ClassicalOracleGenLearner` | `Preliminaries.lean`, `ClassicalLowerBound.lean` |
| Definition 2.4 (`def:distribution_class`, `main.tex:258-263`) | `inducedDist`, `inducedDistWord`, `distributionClass` | `Preliminaries.lean` |
| Definition 2.5 (TV Distance, `main.tex:266-273`) | `tvDistPMF`, `tvDistPMF_eq_half_sum`, `tvDistPMF_eq_sSup_event`, `tvDistPMF_mem_Icc` | `Preliminaries.lean` |
| Lemma 2.1 (TV overlap identity, `main.tex:276-280`) | `tvDistPMF_eq_one_sub_sum_min` | `Preliminaries.lean` |
| Definition 2.6 (`def:oracles`, `main.tex:284-292`, Footnote 2) | `sampleOracle`, `qsampleState`, `norm_qsampleState`, `measure_qsampleState`, `pexOracle`, `pexOracle_uniform_eq_inducedDist` | `Preliminaries.lean` |
| Definition 2.7 (`def:one_way_function`, `main.tex:296-307`) | `OneWayFunction`, `OneWayPermutation` | `Preliminaries.lean` |
| Definition 2.8 (`def:hardcore_predicate`, `main.tex:308-313`) | `HardcorePredicate` | `Preliminaries.lean` |
| Theorem 2.1 (`thm:goldreich_hardcore_predicate`, `main.tex:315-317`) | `goldreich_hardcore_predicate` | `Preliminaries.lean` |
| Theorem 2.2 (`thm:hardness_of_inverting`, `main.tex:319-321`) | `goldreich_levin_reduction`, `goldreich_levin_negligible` | `Preliminaries.lean` |
| Theorem 3.1 (`thm:function_learnability_implies_distribution_learnability`, `main.tex:327-329`) | `function_learnability_implies_distribution_generation` | `Preliminaries.lean` |
| Conjecture 3.1 (`conj:function_hardness_implies_distribution_hardness`, `main.tex:331-333`) | `SwekeFunctionHardnessImpliesDistHardness` | `Preliminaries.lean` |
| Theorem 3.2 (`thm:function_hardness_does_not_imply_distribution_hardness`, `main.tex:345-368`) | `owpConceptBits`, `owpConceptClass`, `owpSampleWord`, `isPPT_owpSampleWord`, `owpTypedGenerator`, `owpRecoverR`, `polyTime_owpRecoverR`, `owpGenLearner_succeeds`, `avg_agreement_le_three_quarters_add_negligible`, `not_ppt_uniform_pac_learnable_owpConceptClass`, `not_oracle_ppt_uniform_pac_learnable_owpConceptClass`, `function_hardness_does_not_imply_distribution_hardness` | `OneWaySeparation.lean`, `LinearSolveBool.lean` |
| Definition 4.1 (`def:PAS`, `main.tex:375-377`) | `pasFun`, `pasFun_periodic` | `Pseudoperiod.lean` |
| Definition 4.2 (`def:pseudoperiod_factor`, `main.tex:379-385`) | `pseudoperiodProb`, `pseudoperiodFactor` | `Pseudoperiod.lean` |
| Lemma 4.1 (`lemma:pseudoperiod_bound`, `main.tex:387-389`, `433-453`) | `goodPASBase`, `prob_goodPASBase_ge`, `pseudoperiod_bound`, `exists_goodPASBase`, `pseudoperiodFactor_le_half_of_goodPASBase` | `Pseudoperiod.lean` |
| Definition 4.3 (`def:cardinality_of_the_differential`, `main.tex:415-420`) | `quadSum`, `quadFace`, `quadFaces`, `faceSum`, `diffCardinality`, `card_quadFaces`, `card_pseudoperiod_eq_four_mul_diffCardinality` | `Pseudoperiod.lean` |
| Lemma 4.2 (`lemma:cardinality_is_stochastic`, `main.tex:422-431`) | `diffCardinality_prob_eq`, `diffCardinality_law_eq_binomial` | `Pseudoperiod.lean` |
| Theorem 4.1 (`thm:approximate_promise_simons`, `main.tex:456-458`) | `simonQSampleState`, `simonSampleDist`, `simonSampleDist_ortho_prob_eq`, `simonMultiSampleDist`, `approximate_promise_simons_general`, `approximate_promise_simons`, `approximate_promise_simons_polyTime` | `ApproxSimon.lean`, `LinearSolveBool.lean` |
| Theorem 4.2 (`thm:qsample_gennable_sample_not_learnable`, `main.tex:466-487`, Footnote 6) | `pasConceptClass`, `pasGenerator`, `pasGeneratorWord`, `qsample_pac_gen_upper_bound`, `qsample_pac_gen_linear_samples`, `DualQueryTree`, `tvDistPMF_inducedDist_ge_of_knownSet`, `PairFree`, `prob_freshGuess_avg_le`, `cleve_period_finding_lower_bound`, `GenTree`, `ClassicalOracleGenLearner`, `ofSampleOracle`, `classical_sample_expected_tvDist_ge`, `classical_sample_exists_good_failure`, `PolyQueryClassicalGenLearner`, `qsample_gennable_sample_not_learnable_single`, `qsample_gennable_sample_not_learnable` | `ApproxSimon.lean`, `IdealWorldCoupling.lean`, `ClassicalLowerBound.lean` |

### Non-Vacuity Witnesses

* `owp_construction_nonvacuous_witness` (`OneWaySeparation.lean`): witnesses the concrete bit-flip permutation `g(w) = w.map (!·)` at `n = 3` and nonzero key `r = ![true, false, true]` with exact generator TV distance `0` and exact `b = 0` recovery via `owpRecoverR`.
* `pseudoperiod_nonvacuous_witness` (`Pseudoperiod.lean`): witnesses `n = 2`, `a = ![true, false]`, `t = ![false, true]` with `(quadFaces a t).card = 1` and `diffCardinality id a t = 1`.
* `pas_separation_nonvacuous_witness` (`ClassicalLowerBound.lean`): inhabits `ClassicalOracleGenLearner` (via `ofSampleOracle`), `PolyQueryClassicalGenLearner`, and a concrete `g ∈ goodPASBase 10` satisfying `ε(f_a, a) ≤ 1/2` for every nonzero `a`.

## Reused Upstream Infrastructure

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

* **Cryptography (`CslibFrontier`)**: `Cslib.Crypto.OneWay`, `Cslib.Crypto.OneWayPermutation`, `Cslib.Crypto.HardCore`, `Cslib.Crypto.GoldreichLevin` (`padded_hardCore`, `exists_word_reduction`, `negligible_parityPrediction`), `Cslib.Crypto.Distinguisher`, `IsPPT`, `IsPPTOn`, `IsOraclePPTOn`, and `WordOracleComp`.
* **Learning Theory (`Cslib` & `CslibFrontier`)**: `PACLearning.Learner`, `PACLearning.ConceptClass`, and `UniformLearning` (`Learns`, `uniformError`, `uniformExamples_eq_pi`).
* **Quantum & BitStrings (`CslibFrontier`)**: `Cslib.BitString`, `Cslib.Quantum.measure`, `Cslib.Quantum.hadamardTransform`, and `Cslib.Quantum.simonSolve`.
* **Probability & Complexity (`Cslib`, `CslibFrontier` & `Mathlib`)**: `Cslib.Probability.PMF` (`dist`, `sum_min_toReal`, `pi`, `toOuterMeasure_uniformOfFintype_toReal`), `Turing.MultiTapeTM.ComputableInPolyTime`, and `ProbabilityTheory.binomial`.
