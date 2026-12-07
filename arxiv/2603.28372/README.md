# Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, coded caching construction, fairness optimization theory, dynamic Drift-Plus-Penalty (DPP) scheduling algorithms, and worked examples from Kagan Akcay, MohammadJavad Salehi, and Giuseppe Caire, *Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks* (`arXiv:2603.28372v1`).

## Source & Attribution

- **Title**: *Fairness Scheduling for Coded Caching in Multi-AP Wireless Local Area Networks*
- **Author(s)**: Kagan Akcay, MohammadJavad Salehi, Giuseppe Caire
- **Copyright**: Copyright © 2026 Kagan Akcay, MohammadJavad Salehi, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28372 (`arXiv:2603.28372v1`); arXiv cs.IT / math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2603_28372` and are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace ℝ (Fin 2)` for planar coordinates, `InformationTheory.{mnFileWord, mnCacheType, mnPlace, mnXorPacket, mnDecode_missing_subfile, mnCacheType_log_card}` for decentralized coded caching, and `IsCompact.convexHull` / `StrictConcaveOn` for convex optimization).

Formalized scope covers all analytical definitions, constructions, properties, and worked examples across Sections II–V of `main.tex` (`arXiv:2603.28372v1`):
- Collision-model multi-AP geometry, feasible multicast subsets, phantom-user XOR codeword formation, zero-error decodability, exact slot counts, and rate monotonicity/plateau properties (Sections II–III).
- Achievable goodput polytope $\mathcal{R}$, stationary policy equivalence, scheduling decision complexity, Remark 4 dominance properties, PF/HF utility concavity, existence, PF uniqueness, and equivalent-user quotient reduction (Section IV).
- Closed-form PF/HF virtual arrival solutions, deterministic Lyapunov DPP $O(1/V)$ Cesàro convergence with queue stability bounds, exact reduced-complexity dynamic WSRM equivalence and candidate-count scaling, and the Virtual Queue Heuristic (`Algorithm 1`) schedule feasibility invariants (Section V).
- Exact rational and Euclidean-plane instantiations of Figure 1 (`model_new.pdf`), Examples 1–6, Tables I–II, complexity scaling counts, a joint non-vacuity witness, and a formal counterexample + sharp repair for the equal-probability statement in Section IV-B (`main.tex:883`; see [Formalization Notes](#formalization-notes)).

Note on empirical sections: Section VI (`main.tex:1581-2062`) presents Monte Carlo Poisson-point-process simulation plots, CDF curves (`Figs/New_*.tex`), and empirical averages (`Table III`) for baselines and time-varying topologies, which are empirical/numerical simulation reports rather than deductive mathematical theorems (while the analytical geometry and exact optimization results of `Fig. 1` and `Tables I–II` are formalized). Section VII (`main.tex:2063-2090`) summarizes the results informally.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2603_28372/Defs.lean) | Sec. II, Sec. III-C/D | `MultiAPNetwork`, `ActivationPattern`, `card_activationPattern`, `MultiAPNetwork.canServe`, `servableUsers`, `servableUsersByProfile`, `IsFeasibleSubset`, `PatternSchedule`, `transmissionSlots`, `instantRate`, `scheduleRateVector` |
| [`CodedCaching.lean`](Papers/arxiv_2603_28372/CodedCaching.lean) | Sec. III-A/C/D, Rem. 1–2, Eq. (1)–(6) | `cache_fraction_eq`, `cache_subpackets_bits_eq`, `profile_cache_log_card`, `uncoded_caching_card_eq_one`, `card_feasibleSubsets`, `preliminaryCodeword`, `transmittedCodeword_eq_preliminary`, `transmittedCodewords_card`, `codeword_decode_correct`, `instantRate_strictAntiOn`, `instantRate_const_eq_div`, `instantRate_le_choose` |
| [`FairnessScheduling.lean`](Papers/arxiv_2603_28372/FairnessScheduling.lean) | Sec. IV, Rem. 3–4, Sec. IV-B | `allInstantRateVectors`, `goodputRegion`, `convex_goodputRegion`, `isCompact_goodputRegion`, `StationaryPolicy`, `mem_goodputRegion_iff_stationary`, `totalSchedulingDecisions_eq`, `totalSchedulingDecisions_le`, `rem_complexity_subset_dominates`, `rem_complexity_noninterfering_dominates`, `pfUtility`, `pfUtility_eq_mul_log_geomMean`, `hfUtility`, `exists_isMaxOn_hf`, `exists_isMaxOn_pf`, `unique_isMaxOn_pf`, `MultiAPNetwork.EquivalentUsers`, `pf_optimal_eq_on_equivalent`, `exists_equivInvariant_stationaryPolicy`, `reducedNetwork`, `reduced_hf_sup_eq`, `reduced_pf_sup_eq` |
| [`DynamicScheduling.lean`](Papers/arxiv_2603_28372/DynamicScheduling.lean) | Sec. V, Sec. V-A, Eq. (15)–(21) | `pfArrivalScalar`, `isMaxOn_pfArrival`, `hfArrivalVec`, `isMaxOn_hfArrival`, `dppQueueUpdate`, `lyapunov_one_step_drift`, `DPPTrajectory`, `pfDPPTrajectory`, `hfDPPTrajectory`, `pf_queue_bound`, `hf_queue_bound`, `dpp_pf_asymptotic_bound`, `dpp_hf_asymptotic_bound`, `bestUserInProfile`, `repSet_card`, `prefixSubset_feasible`, `wsrm_per_ap_exact`, `wsrm_pattern_exact`, `wsrm_global_exact`, `reduced_wsrm_candidate_count` |
| [`VirtualQueueHeuristic.lean`](Papers/arxiv_2603_28372/VirtualQueueHeuristic.lean) | Sec. V-B (`Alg. 1`) | `VQHState`, `vqhStep`, `vqhRun`, `vqhRateVector`, `VQHInvariant`, `vqhRun_invariant`, `vqhRun_active_nonempty`, `vqhSchedule`, `vqhRateVector_eq_scheduleRateVector` |
| [`WorkedExamples.lean`](Papers/arxiv_2603_28372/WorkedExamples.lean) | Fig. 1, Ex. 1–5, Table I | `figNet`, `figNet_ex2_decode`, `figNet_ex3_ex4`, `figNet_equiv_4_5`, `figNet_pf_optimal`, `figNet_hf_optimal`, `figNet_joint_nonvacuity` |
| [`ScalingAndErrata.lean`](Papers/arxiv_2603_28372/ScalingAndErrata.lean) | Ex. 6, Table II, Sec. IV-B erratum | `ex6Net`, `ex6_rates_and_wsrm`, `exComplexNet`, `exComplexNet_scaling`, `hfCounterexampleNet`, `equiv_equal_prob_counterexample_hf` |
| [`../arxiv-2603.28372.lean`](Papers/arxiv_2603_28372/) | Root export | Re-exports all seven modules above |

## Formalization Notes

All items below refer to compiled LaTeX in `main.tex` (`arXiv:2603.28372v1`).

### 1. Equal-Probability Claim for Equivalent Users under Hard Fairness (`main.tex:883`)

- **Source statement** (`Section IV-B`, `main.tex:883`):
  > "Furthermore, it can be easily verified that the solution of the optimal fairness point problem (13) assigns equal probability to the rate vectors $\mathbf{r}$ and $\tilde{\mathbf{r}}$."
- **Discrepancy**: Literally stated as a property of an arbitrary optimal solution of problem (13), this does not hold unconditionally for **hard fairness** (`hfUtility`, `main.tex:770`). Whenever two equivalent users do not belong to the global bottleneck equivalence class, the optimal policy set is non-singleton and contains optimal stationary policies assigning unequal probabilities (and even unequal long-term user goodputs) to swapped rate vectors $\mathbf{r}$ and $\tilde{\mathbf{r}}$.
- **Formalized counterexample**: `Papers.arxiv_2603_28372.equiv_equal_prob_counterexample_hf` (`ScalingAndErrata.lean`), proved under standard Lean axioms on `hfCounterexampleNet` (`H = 1`, `K = 5`, `L = 2`, `t = 1`, `cacheAssign = ![0, 0, 1, 1, 1]`). Users `0` and `1` are equivalent (`EquivalentUsers 0 1`), `sched₁` (`{0, 2}`) and `swapSchedule hEq sched₁` (`{1, 2}`) have distinct rate vectors `(2, 0, 2, 0, 0)` and `(0, 2, 2, 0, 0)`, and the asymmetric policy assigning probability `1 / 3` each to `{0, 2}`, `{0, 3}`, and `{1, 4}` achieves the global HF maximum `2 / 3` (verified via `r 2 + r 3 + r 4 ≤ 2`) while assigning unequal weights `1 / 3 ≠ 0` and unequal goodputs `4 / 3 ≠ 2 / 3`.
- **Sharp repair**: Because `goodputRegion` is permutation-invariant and both `pfUtility` and `hfUtility` are concave and permutation-invariant, **there exists** a symmetric maximizer and a swap-invariant optimal stationary policy assigning equal probabilities to $\mathbf{r}$ and $\tilde{\mathbf{r}}$, and the reduced quotient problem attains the exact same optimal objective (`exists_symmetric_isMaxOn_hf`, `exists_equivInvariant_stationaryPolicy`, `reduced_hf_sup_eq`, `reduced_pf_sup_eq` in `FairnessScheduling.lean`). For proportional fairness with strictly positive goodputs, the optimal goodput vector itself is unique and symmetric (`pf_optimal_eq_on_equivalent`).

### 2. Minor Typographical & Indexing Discrepancies in Compiled TeX

- **6-user vs. 5-tuple vector notation in Examples 2 & 4** (`main.tex:610, 720, 725`): In the running `Fig. 1` example (`K = 6`), `main.tex:610` omits mentioning user $u_6$ and writes a 5-tuple `(0,0,1,1,1)` instead of the 6-tuple `(0,0,1,1,1,0)`; likewise `main.tex:720` and `725` write `(1,1,0,0,0)` and `(3/2,0,0,0,0)` instead of `(1,1,0,0,0,0)` and `(3/2,0,0,0,0,0)` (cf. `Table I`, `main.tex:968`, which writes 6-tuples). Exact 6-user rate vectors for Example 2 are verified in `figNet_ex2_decode` (`WorkedExamples.lean`), and Example 3–4 subset counts and scalar rates in `figNet_ex3_ex4`.
- **Activation pattern index upper bound** (`main.tex:745`): The definition of $\mathcal{R}$ writes $j \in [2^H]$ instead of $j \in [2^H - 1]$ for nonzero activation patterns (cf. `main.tex:613, 808, 822`; `card_activationPattern` proves there are `2^H - 1` nonzero activation patterns).
- **Decimal typo in Table I** (`main.tex:1014`): The reduced-expansion row for $\tilde{\mathbf{r}}(3,3)$ prints `(1.5, 0, 0, 0, 75, 0.75)` instead of `(1.5, 0, 0, 0, 0.75, 0.75)`.
- **Temporary WSR refresh in `Algorithm 1`** (`main.tex:1533-1541` vs. `1468, 1499, 1549`): Under `[noend]` pseudocode numbering, in the `|I_k| == 1` branch (`lines 9-14`), the `else` block (`lines 11-14`) omits explicitly updating $w_i^{\mathrm{temp}} \gets \textsc{Wsr}(\mathbf{m}_i)$ (unlike `line 20`, `main.tex:1549`), whereas `main.tex:1468` and `1499` specify comparing against AP $h_i$'s current temporary weighted sum-rate. `vqhStep` (`VirtualQueueHeuristic.lean`) updates `wTemp` upon acceptance; schedule feasibility (`vqhRun_invariant`) holds regardless of the threshold check.
