# Quantum Speedups Require Structure or Depth (`arXiv:2608.19158v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Guy Blanc, Jordan Docter, Carmen Strassle, and Li-Yang Tan**,
*"Quantum Speedups Require Structure or Depth"* (`arXiv:2608.19158v1`).

All 61 compiled definitions, conjectures, facts, lemmas, propositions, claims, corollaries, and
theorems in the paper are formalized across 50 modules under `namespace Papers.arxiv_2608_19158`
and exported via `Papers/arxiv_2608_19158.lean`. Every proof compiles with zero `sorry`s strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem or
conjecture kernel axioms. Open conjectures from the paper (`HeavyVariableConjecture`,
`StrongHeavyVariableConjecture`, `AaronsonAmbainisConjecture`, `SimulationConjecture`,
`StrongSimulationConjecture`) are defined as explicit `Prop` predicates and passed as explicit
hypotheses to the conditional theorems that assume them, whereas the parallel quantum query
concentration/simulation bounds (`thm:d squared intro`, `thm:rsquared with eps`,
`lem:regularity lemma`, `thm:DFKO`) and the random-oracle equivalence for `PromiseQNC`
(`thm:QNC equivalence`) are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Speedups Require Structure or Depth*
- **Author(s)**: Guy Blanc, Jordan Docter, Carmen Strassle, Li-Yang Tan
- **Copyright**: Copyright © 2026 Guy Blanc, Jordan Docter, Carmen Strassle, Li-Yang Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19158v1 (`arXiv:2608.19158v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2608_19158.HeavyVariableConjecture` (`Conjectures.lean`, `conj:our conjecture`, `intro.tex:148-154`) — passed as an explicit `Prop` hypothesis to `eps_dependent_conjecture`, `heavyVariable_implies_simulation`, and `implication_weak_conjecture`, and derived from `AaronsonAmbainisConjecture` in `aaronsonAmbainis_implies_heavyVariable`.
  - `Papers.arxiv_2608_19158.StrongHeavyVariableConjecture` (`Conjectures.lean`, `conj:our conjecture strong`, `query-weight-conj.tex:27-33`) — passed as an explicit `Prop` hypothesis to `strong_eps_dependent_conjecture`, `strongHeavyVariable_implies_strongSimulation`, `random_oracle_unrelativized_equivalence`, and `random_oracle_unrelativized_eq_equivalence`.
  - `Papers.arxiv_2608_19158.AaronsonAmbainisConjecture` (`Conjectures.lean`, `intro.tex:113-118`) — passed as an explicit `Prop` hypothesis to `aaronsonAmbainis_implies_heavyVariable`.
  - `Papers.arxiv_2608_19158.SimulationConjecture` and `Papers.arxiv_2608_19158.StrongSimulationConjecture` (`Conjectures.lean`, `intro.tex:101-103`, `query-weight-conj.tex:36`) — targets proved conditionally in `heavyVariable_implies_simulation` and `strongHeavyVariable_implies_strongSimulation`.

## Architecture & Module Map

The formalization is organized into four logical layers inside `Papers/arxiv_2608_19158/`:

1. **Concentration, Parallel Quantum Query Model & Heavy-Variable Bounds**
   - `Talagrand.lean`: Boolean-cube uniform probabilities, weighted Hamming and subset-distribution distances, Talagrand's convex-distance inequality (`thm:Talagrand`), and its `ℓ_∞` corollary (`cor:talagrand-linf`, `cor:Talagrand-overview`).
   - `HittingSpread.lean`: `(m, γ)`-hit/spread distributions (`def:hit-spread`), greedy heavy-element lemma (`claim:dist-to-heavy-element`), large-distance-implies-hitting concentration (`lem:dist-to-hit`, `lem:dist-to-hit-overview`), and independent-union identities (`prop:exponential-sum`, `prop:ind-sum`).
   - `QuantumQuery.lean`: `d`-round `t`-parallel quantum query algorithms (`def:RroundTparallelQalg`), index and set query weights (`def:query_weight_t_parallel`, `def:subset_query_weight`), `η`-regularity (`def:regular`), the parallel BBBV hybrid method (`prop:hybrid_method`, `cor:quantum-model`), the `2 d t` polynomial degree bound, and the nonadaptive (`d = 1`) bound (`lem:nonadaptive-overview`).
   - `Warmup.lean`: warm-up doubly exponential bound (`lem:good inputs are biased`, `lem:query-weights-tail-overview`, `claim:induction`, `lem:regularity implies few bad inputs`, `lem:regular implies biased`).
   - `ImprovedBound.lean`: improved `2^{-O(d^2)}` bound with `N`-dependence via quadratic product distributions (`claim:combine-dist-exp`, `prop:combine-dist-hit`, `lem:most-inputs-good`, `lem:bound-var`, `thm:rsquared-bound`).
   - `BooleanPolyBounds.lean`, `DFKO.lean`: first-principles proof of the Dinur–Friedgut–Kindler–O'Donnell (DFKO) bounded low-degree polynomial junta theorem (`thm:DFKO`).
   - `QuantumRestrictions.lean`, `QuantumAmplify.lean`, `Cleanup.lean`: quantum query restrictions, coherent majority amplification, `ε`-dependence (`prop:interval-to-mean`, `claim:eps-dependence`, `cor:rsquared with eps dependence`), and removal of `N`-dependence (`claim:remove dependence on N`, `thm:rsquared with eps`, `thm:rsquared-overview`, `lem:warmup-overview`).

2. **Regularity Lemma & Conjecture Implications**
   - `Regularity.lean`: Azuma–Hoeffding inequality (`thm:azuma`), greedy decision-tree regularity lemma and robust variant (`prop:regularity-progress`, `lem:regularity lemma`, `remark:robust-regularity`), and **Theorem 1** (`parallel_quantum_simulation`, `thm:d squared intro`).
   - `Conjectures.lean`: flattening of parallel algorithms to sequential algorithms, open conjecture definitions (`SimulationConjecture`, `StrongSimulationConjecture`, `AaronsonAmbainisConjecture`, `HeavyVariableConjecture`, `StrongHeavyVariableConjecture`), and their implications (`claim:eps-dependent-conjecture`, `claim:our conjecture implies simulation conjecture`, `prop:query-weight-to-inf`, `claim:AA-to-us`).

3. **Quantum Oracle Circuit Model, Reversible Primitives & Algorithmic Regularity**
   - `HeavyHitters.lean`: explicit `t`-wise independent hash families over trinomial fields (`cor:twise_hash`) and branch-and-prune heavy-hitter binary search (`prop:heavy_hitters`).
   - `OracleModel.lean`, `SlotRegularity.lean`, `ComplexityClasses.lean`: layered quantum circuits and layered quantum oracle circuits, slot-regularity bridge, promise-problem complexity classes (`PromiseBPP`, `PromiseBQP`, `PromiseQNC`, `PromiseQuasi`, `PromiseHeurBPP` and relativized counterparts), random-oracle product measure, and Kolmogorov 0–1 law.
   - `UniversalQuantum.lean`, `UniversalSimulator.lean`, `UniversalSimWellFormed.lean`, `UniversalSimRouting.lean`, `UniversalSimSoundness.lean`, `UniversalPromiseProblems.lean`: universal `PromiseBQP`-complete and `PromiseQNC`-complete circuit-acceptance promise problems.
   - `QNCAmplifyCore.lean`, `QNCAmplify.lean`, `OracleCircuitPrims.lean`, `OracleComparator.lean`, `OraclePrefix.lean`, `OracleRestrictCore.lean`, `OracleRestrictPoly.lean`, `OracleRestrictEval.lean`, `OracleRestrict.lean`, `OracleGFMul.lean`, `OracleGFMulEval.lean`, `OracleHashCore.lean`, `OracleHashEstrin.lean`, `OracleHashPoly.lean`, `OracleHashSubst.lean`: polynomial-time uniform, polylogarithmic-depth reversible circuit compilers for threshold amplification, restriction patching, prefix-interval query-weight extraction, and `2 d t`-wise independent trinomial hash substitution.
   - `ClassicalEstimation.lean`, `ApproxExpectation.lean`, `HeavyHitterPPT.lean`, `AlgorithmicRegularity.lean`, `QNCRegularity.lean`: strict PPT and quasipolynomial classical estimators (`claim:classical_estimation`, `claim:approx_expectation`, `claim:approx_set_sum`, `claim:find_heavy`, `cor:algorithmic_regularity_lemma`, `lem:algorithmic regularity lemma overview`, `claim:QNC-regularity`).

4. **Random-Oracle Equivalences & Witnesses**
   - `OraclePTMReplay.lean`, `OracleBPPSubsetBQP.lean`: exact oracle-PTM simulation establishing `PromiseBPP^O ⊆ PromiseBQP^O` for every oracle `O`.
   - `BennettGill.lean`: relativized Bennett–Gill zero-measure lemmas (`not_mem_PromiseBPPOracle_ae`, `not_mem_PromiseQuasiOracle_ae`).
   - `OracleImplicationsMeasure.lean`, `OracleImplicationsSim.lean`, `OracleImplicationsBQP.lean`, `OracleImplications.lean`: measurability, cylinder-density 0–1 boosting, simulation failure-probability analysis, conditional `PromiseBPP` vs. `PromiseBQP` equivalences (`thm:random oracle unrelativized equivalence`, `thm:implication-weak-conjecture`), and the unconditional `PromiseQNC` random-oracle equivalence (`thm:QNC equivalence`).
   - `Witnesses.lean`: intended-domain non-vacuity witnesses (`witness_parallelQuantumAlg_nondegenerate`, `witness_uniformQNCOracleFamily_nondegenerate`, `witness_promise_classes_nonempty`) and compiling disproof/repair certificates for the two formalization notes below.

## Statement-by-Statement Mapping (`arXiv:2608.19158v1`)

All declarations below reside in `namespace Papers.arxiv_2608_19158`.

| Source Item (`arXiv:2608.19158v1`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Conjecture (Simulation conjecture, `intro.tex:101-103`) | `Conjectures.lean` | `SimulationConjecture`, `StrongSimulationConjecture` |
| Conjecture (Aaronson–Ambainis, `intro.tex:113-118`) | `Conjectures.lean` | `AaronsonAmbainisConjecture` |
| Conjecture `conj:our conjecture` (`intro.tex:148-154`) | `Conjectures.lean` | `HeavyVariableConjecture` |
| Theorem `thm:d squared intro` (`intro.tex:229-234`) | `Regularity.lean` | `parallel_quantum_simulation` |
| Theorem `thm:random oracle unrelativized equivalence` (`intro.tex:266-269`, `oracle-implications.tex:159-161`) | `OracleImplicationsBQP.lean` | `random_oracle_unrelativized_equivalence`, `random_oracle_unrelativized_eq_equivalence` |
| Theorem `thm:QNC equivalence` (`intro.tex:288-291`, `oracle-implications.tex:194`) | `OracleImplications.lean` | `qnc_random_oracle_equivalence`, `qnc_random_oracle_subset_equivalence` |
| Definition `def:regular` (`technical-overview.tex:8-14`) | `QuantumQuery.lean` | `ParallelQuantumAlg.IsRegular` |
| Lemma `lem:nonadaptive-overview` (`technical-overview.tex:36-42`) | `QuantumQuery.lean` | `ParallelQuantumAlg.nonadaptive_heavy_variable` |
| Lemma `lem:warmup-overview` (`technical-overview.tex:74-81`) | `Cleanup.lean` | `warmup_overview` |
| Corollary `cor:Talagrand-overview` (`technical-overview.tex:91-97`) | `Talagrand.lean` | `talagrand_linf_min` |
| Lemma `lem:query-weights-tail-overview` (`technical-overview.tex:118-123`) | `Warmup.lean` | `ParallelQuantumAlg.warmup_query_weight_tail` |
| Theorem `thm:rsquared-overview` (`technical-overview.tex:145-152`) | `Cleanup.lean` | `rsquared_overview` |
| Lemma `lem:dist-to-hit-overview` (`technical-overview.tex:201-207`) | `HittingSpread.lean` | `dist_to_hit_min` |
| Lemma `lem:regularity lemma` (`technical-overview.tex:233-239`, `regularity.tex`) | `Regularity.lean` | `regularity_lemma`, `robust_regularity_lemma` |
| Lemma `lem:algorithmic regularity lemma overview` (`technical-overview.tex:248-252`) | `AlgorithmicRegularity.lean` | `cor_algorithmic_regularity_lemma` |
| Theorem `thm:Talagrand` (`preliminaries.tex:39-49`) | `Talagrand.lean` | `talagrand_convex_distance_inequality`, `talagrand_exp_moment` |
| Theorem `thm:azuma` (`preliminaries.tex:52-58`) | `Regularity.lean` | `azuma_hoeffding_upper` |
| Definition (Promise problems, `preliminaries.tex:83-85`) | `ComplexityClasses.lean` | `Cslib.Complexity.PromiseProblem` |
| Definition (Complexity classes, `preliminaries.tex:86-107`) | `ComplexityClasses.lean` | `PromiseBPP`, `PromiseBQP`, `PromiseQNC`, `PromiseQuasi`, `PromiseHeurBPP`, `*Oracle` |
| Definition `def:RroundTparallelQalg` (`preliminaries.tex:131-141`) | `QuantumQuery.lean` | `ParallelQuantumAlg` |
| Definition `def:query_weight_t_parallel` (`quantum-models.tex:5-14`) | `QuantumQuery.lean` | `ParallelQuantumAlg.roundIndexWeight`, `ParallelQuantumAlg.totalIndexWeight` |
| Definition `def:subset_query_weight` (`quantum-models.tex:23-32`) | `QuantumQuery.lean` | `ParallelQuantumAlg.roundSetWeight`, `ParallelQuantumAlg.roundSetDist` |
| Corollary `cor:quantum-model` (`quantum-models.tex:84-104`) | `QuantumQuery.lean` | `quantum_model_initial_index`, `quantum_model_initial_set`, `quantum_model_progress_test`, `quantum_model_progress_index`, `quantum_model_distinguish` |
| Lemma `lem:regular implies biased` (`firstproof.tex:13-18`) | `Warmup.lean` | `ParallelQuantumAlg.warmup_regular_implies_biased` |
| Lemma `lem:good inputs are biased` (`firstproof.tex:50-53`) | `Warmup.lean` | `ParallelQuantumAlg.warmup_good_inputs_biased` |
| Lemma `lem:regularity implies few bad inputs` (`firstproof.tex:55-58`) | `Warmup.lean` | `ParallelQuantumAlg.warmup_regularity_few_bad` |
| Corollary `cor:talagrand-linf` (`firstproof.tex:70-80`) | `Talagrand.lean` | `talagrand_linf` |
| Claim `claim:induction` (`firstproof.tex:217-229`) | `Warmup.lean`, `Witnesses.lean` | `ParallelQuantumAlg.warmup_inductive_step` (see Formalization Notes) |
| Theorem `thm:rsquared-bound` (`rsquared.tex:7-12`) | `ImprovedBound.lean` | `ParallelQuantumAlg.rsquared_bound` |
| Definition `def:hit-spread` (`rsquared.tex:68-75`) | `HittingSpread.lean` | `IsHit`, `IsSpread` |
| Lemma `lem:dist-to-hit` (`rsquared.tex:82-91`) | `HittingSpread.lean` | `dist_to_hit` |
| Lemma `lem:most-inputs-good` (`rsquared.tex:104-115`) | `ImprovedBound.lean` | `ParallelQuantumAlg.most_inputs_good` |
| Lemma `lem:bound-var` (`rsquared.tex:119-130`) | `ImprovedBound.lean` | `ParallelQuantumAlg.bound_var` |
| Claim `claim:dist-to-heavy-element` (`rsquared.tex:145-151`) | `HittingSpread.lean` | `exists_heavy_element_of_dist` |
| Claim `claim:combine-dist-exp` (`rsquared.tex:244-256`) | `ImprovedBound.lean` | `combine_dist_exp` |
| Proposition `prop:combine-dist-hit` (`rsquared.tex:258-264`) | `ImprovedBound.lean` | `ParallelQuantumAlg.combine_dist_hit` |
| Proposition `prop:exponential-sum` (`rsquared.tex:325-331`) | `HittingSpread.lean` | `quadratic_weighted_sum_ge` |
| Proposition `prop:ind-sum` (`rsquared.tex:341-347`) | `HittingSpread.lean` | `one_sub_prod_one_sub_ge` |
| Claim `claim:eps-dependence` (`get-rid-of-n.tex:20-35`) | `Cleanup.lean` | `eps_dependence_heavy_variable`, `eps_dependence_regular` |
| Proposition `prop:interval-to-mean` (`get-rid-of-n.tex:37-47`) | `Cleanup.lean` | `interval_to_mean` |
| Claim `claim:eps-dependent-conjecture` (`get-rid-of-n.tex:87-92`) | `Conjectures.lean` | `eps_dependent_conjecture`, `strong_eps_dependent_conjecture` |
| Corollary `cor:rsquared with eps dependence` (`get-rid-of-n.tex:96-101`) | `Cleanup.lean` | `rsquared_with_eps_N` |
| Theorem `thm:DFKO` (`get-rid-of-n.tex:115-120`) | `DFKO.lean` | `dfko_junta` |
| Claim `claim:remove dependence on N` (`get-rid-of-n.tex:123-127`) | `Cleanup.lean` | `remove_dependence_on_N` |
| Theorem `thm:rsquared with eps` (`get-rid-of-n.tex:171-176`) | `Cleanup.lean` | `rsquared_with_eps` |
| Proposition `prop:regularity-progress` (`regularity.tex:85-87`) | `Regularity.lean` | `regularity_progress` |
| Claim `claim:our conjecture implies simulation conjecture` (`query-weight-conj.tex:15-18`) | `Conjectures.lean` | `heavyVariable_implies_simulation`, `strongHeavyVariable_implies_strongSimulation` |
| Conjecture `conj:our conjecture strong` (`query-weight-conj.tex:27-33`) | `Conjectures.lean` | `StrongHeavyVariableConjecture` |
| Lemma `cor:algorithmic_regularity_lemma` (`oracle-implications.tex:17-19`) | `AlgorithmicRegularity.lean` | `cor_algorithmic_regularity_lemma` |
| Claim `claim:classical_estimation` (`oracle-implications.tex:26-32`) | `ClassicalEstimation.lean` | `claim_classical_estimation` |
| Fact `cor:twise_hash` (`oracle-implications.tex:45-47`) | `HeavyHitters.lean` | `isKWiseIndependentHash_twiseFinHash`, `isKWiseIndependentHash_twiseBoolHash`, `twiseHashSeedBits_le` |
| Claim `claim:approx_expectation` (`oracle-implications.tex:54-60`) | `ApproxExpectation.lean` | `claim_approx_expectation` |
| Claim `claim:approx_set_sum` (`oracle-implications.tex:87-93`) | `ApproxExpectation.lean` | `claim_approx_set_sum` |
| Proposition `prop:heavy_hitters` (`oracle-implications.tex:109-119`, `deferred_proofs.tex:75-100`) | `HeavyHitters.lean` | `heavy_hitters` |
| Corollary `claim:find_heavy` (`oracle-implications.tex:121-128`) | `HeavyHitterPPT.lean` | `claim_find_heavy` |
| Claim `claim:QNC-regularity` (`oracle-implications.tex:147-150`) | `QNCRegularity.lean` | `claim_QNC_regularity` |
| Theorem `thm:implication-weak-conjecture` (`oracle-implications.tex:186-189`) | `OracleImplicationsBQP.lean` | `implication_weak_conjecture` |
| Claim `claim:AA-to-us` (`AA-implies-us.tex:5-8`) | `Conjectures.lean` | `aaronsonAmbainis_implies_heavyVariable` |
| Proposition `prop:query-weight-to-inf` (`AA-implies-us.tex:11-17`) | `Conjectures.lean` | `query_weight_ge_influence_div` |
| Proposition `prop:hybrid_method` (`deferred_proofs.tex:8-23`) | `QuantumQuery.lean` | `hybrid_method_initial`, `hybrid_method_progress_left`, `hybrid_method_progress_right`, `hybrid_method_distinguish` |

## Formalization Notes

During formalization of `arXiv:2608.19158v1`, two minor statement/constant slips in intermediate steps
were identified and repaired without affecting any downstream or headline theorem:

1. **Quantification over coordinates in `claim:induction` (`firstproof.tex:217-229`)**:
   The statement of `claim:induction` fixes a single coordinate $i \in [N]$ and assumes
   $\mathbb{E}_{\mathbf{x}}[w^{(r)}_i(\mathbf{x})] \le \gamma_r$, while concluding an upper bound on
   $\Pr[\mathsf{Bad}^{(\le r)}(4\gamma_r) \cap \mathsf{Good}^{(\le r-1)}(\gamma_{r-1})]$, whose bad
   event quantifies over *all* coordinates $j \in [N]$. As the proof (`firstproof.tex:283`) applies
   a union bound over all $i \in [N]$, the hypothesis is intended to hold universally over all
   $i \in [N]$ (together with $\gamma_{r-1} \le 4\gamma_r$).
   - **Disproof of the single-coordinate statement**:
     `Papers.arxiv_2608_19158.claim_induction_single_coord_counterexample` (`Witnesses.lean`)
     constructs a $2$-round, $1$-parallel algorithm on $N = 2$ satisfying
     $\mathbb{E}[w^{(1)}_0] = 0 \le 1/8$ while
     $\Pr[\mathsf{Bad}^{(\le 2)}(4 \cdot \tfrac{1}{8}) \cap \mathsf{Good}^{(\le 1)}(\tfrac{1}{16})] = 1 > 1/2$.
   - **Repaired theorem**:
     `Papers.arxiv_2608_19158.ParallelQuantumAlg.warmup_inductive_step` (`Warmup.lean`) includes
     the universal hypothesis `∀ i, 𝔼 x, A.roundIndexWeight x r i ≤ γ_r` and `γ_prev ≤ 4 * γ_r`,
     from which `warmup_regularity_few_bad` and `warmup_regular_implies_biased` follow cleanly.

2. **Union-bound index shift in `thm:random oracle unrelativized equivalence` (`oracle-implications.tex:176`)**:
   In the union bound over all binary inputs $x \in \{0, 1\}^*$, the proof sets per-input failure
   probability $\le 5^{-n}$ and writes $\sum_{n \in \mathbb{N}} 2^n \cdot 5^{-n} \le 2/3 < 1$.
   Summing over $n \ge 0$ actually gives $\sum_{n=0}^{\infty} 2^n \cdot 5^{-n} = 5/3 > 1$ (the
   empty-string term $n = 0$ alone contributes $1$). Tightening the per-input failure bound by one
   factor of $5$ to $5^{-(n+1)}$ (setting confidence $3n + 8$ and $\delta_2 = \tfrac{1}{9} 5^{-(n+1)}$)
   gives $\sum_{n=0}^{\infty} 2^n \cdot 5^{-(n+1)} = 1/3 < 1$, recovering overall success probability
   $\ge 2/3$.
   - **Disproof & repair certificates**:
     `Papers.arxiv_2608_19158.union_bound_five_neg_n_disproof` and
     `Papers.arxiv_2608_19158.union_bound_five_neg_succ_n_repaired` (`Witnesses.lean`), with the
     repaired bound used in `tsum_two_pow_mul_five_pow_neg_succ` (`OracleImplicationsBQP.lean`) to
     complete both `random_oracle_unrelativized_equivalence` and `qnc_random_oracle_equivalence`.
