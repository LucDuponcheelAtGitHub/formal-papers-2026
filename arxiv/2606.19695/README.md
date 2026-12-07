# A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection (`arXiv:2606.19695v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Jayanth Bhargav, Mahsa Ghasemi, and Shreyas Sundaram
* **Title**: *A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection*
* **Source**: [`arXiv:2606.19695v1`](https://arxiv.org/abs/2606.19695) (submitted 18 June 2026, v1 updated 19 June 2026)
* **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/))

---

## Overview and Scope

This directory contains a Lean 4 (`v4.36.0`) formalization of `arXiv:2606.19695v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. All
paper-specific declarations reside inside `namespace Papers.arxiv_2606_19695` across the five
modules under `Papers/arxiv_2606_19695/`.

The formalization covers all mathematical definitions, problem formulations, algorithms, lemmas,
theorems, corollaries, and appendices of the paper:

1. **Section 2 (`background.tex:1-19`)**: Graph walk coverage counts, independent Bernoulli sensor
   detection model, joint missed-detection probability (Eq. (1)), logarithmic transformation to an
   additive zero-sum game (Eq. (2), Eq. (4)), and additive payoff decomposition across per-sensor
   sub-game matrices (Eq. (17), Appendix A).
2. **Section 3.1 (`orientationScheduling.tex:5-43`)**: Two-player zero-sum matrix game formulation,
   mixed strategies on standard simplices, Definition 1 (Nash Equilibrium), minimax game value
   existence and characterization, and Problem 1 (*Orientation Scheduling Game*, `ORIENT`).
3. **Section 3.2 & Appendices A–B (`orientationScheduling.tex:44-120`, `algorithm1.tex:1-26`,
   `appendix.tex:3-91`)**: Product mixed strategies, marginal sensor distributions, **Theorem 1**
   (distributed per-sensor best response optimality), **Algorithm 1** (*Distributed
   Equilibrium-Seeking*, `DES`) using Multiplicative Weights / Weighted Majority updates, and
   **Theorem 2** (Freund–Schapire regret bound and $\mathcal{O}(1/\sqrt{T})$ saddle-point
   convergence gap; see `## Formalization Notes` below regarding the weight-update sign and payoff
   normalization).
4. **Section 3.3 (`orientationScheduling.tex:121-134`)**: Runtime scaling comparison between
   centralized interior-point linear programming
   ($\mathcal{O}((|\Theta|^{|\mathcal{S}|} + |J|)^3 \log(1/\epsilon))$) and the distributed DES
   algorithm ($\mathcal{O}(|\mathcal{S}| |\Theta|^3 / \epsilon^2)$).
5. **Section 4.1 (`sensorPlacement.tex:5-30`)**: Partition-matroid placement feasibility on
   $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ (each sensor $s \in \mathcal{V}$ is assigned to
   at most one location $\ell \in \mathcal{L}$, intersected with the rank-$B$ uniform budget matroid
   $|\mathcal{S}| \le B$, Eq. (10)) and Problem 2 (*Sensor Placement Under Worst-Case Intrusion*,
   `SENSE`).
6. **Section 4.2 & Appendices C–E (`sensorPlacement.tex:31-124`, `algorithm2.tex:1-16`,
   `appendix.tex:93-554`)**: Appendix C projected payoff matrix identities (Identities 1–4 and the
   explicit $2$-sensor $2$-orientation projection example), monotonicity, superadditivity on
   disjoint sensor sets (`schedulingGameValue_superadditive`), additive weak-submodularity
   (Eq. (11)), **Lemma 1** (monotonicity and additive weak submodularity of the scheduling game
   value $v(\mathcal{S})$ with top-$B$ sensor contribution bound, Eq. (13)), **Algorithm 2**
   (*Greedy Algorithm for SENSE*; see `## Formalization Notes` below regarding the loop bound and
   partition-matroid candidate filter), **Theorem 3** (Eq. (15),
   $\frac{1}{2}(v(\mathcal{S}^{\mathrm{OPT}}) - (B - 1)\epsilon_{v, B})$ partition-matroid greedy
   approximation guarantee proved with the literal cardinality-$B$ constant $\epsilon_{v, B}$ as
   well as $\epsilon^{\Delta}_{v, B}$ and the top-$B$ bound), and **Corollary 1**
   ($(1 - 1/e)(v(\mathcal{S}^{\mathrm{OPT}}) - (B - 1)\epsilon_{v, B})$
   greedy guarantee for homogeneous sensors proved both directly on $\mathcal{V} \times \mathcal{L}$
   under `IsHomogeneousSensingModel` and in the reduced uniform-matroid form with literal
   $\epsilon_{v, B}$).
7. **Section 5.3–5.4 (`experiments.tex:70-110`)**: Placement performance ratio
   $\rho = v(\mathcal{S}^g) / v(\mathcal{S}^{\mathrm{OPT}})$, uniform orientation scheduling
   baseline $v_{\mathrm{uniform}}(\mathcal{S}) \le v(\mathcal{S})$, and a joint intended-domain
   non-vacuity theorem (`joint_framework_nonvacuity`) witnessing all main results simultaneously on
   a concrete $[0, 1]$-normalized homogeneous product `SensingModel` on
   $\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ with a strictly mixed Nash equilibrium and budget
   $B = 2$. Empirical simulation plots and solver-runtime benchmarks in Section 5 (`experiments.tex`)
   are outside formal theorem proving and are not reproduced numerically.

---

## Formalization Notes

Four minor source discrepancies in `arXiv:2606.19695v1` were identified during formalization; the
three requiring repairs in the formal statements are backed by compiling standard-Lean-axioms
counterexamples on concrete `SensingModel` instances alongside the repaired theorems:

1. **Sign in the Multiplicative Weights Update Exponent** (`orientationScheduling.tex:50` and
   Algorithm 1, Line 7, Eq. (6), `algorithm1.tex:19`, `arXiv:2606.19695v1`):
   - **Compiled source statement**: The weight update for the minimizing intruder is written as
     $w_{t+1}(j) = w_t(j)\,\beta^{-\ell_t(j)}$ with penalty parameter $\beta \in (0, 1)$
     (Eq. (8), `orientationScheduling.tex:101`) and loss vector
     $\ell_t = x_t^\top A^{\mathcal{S}} \in [0, 1]^{|J|}$.
   - **Mathematical note**: In the Weighted Majority / Multiplicative Weights framework of Freund
     and Schapire (1996, 1999) cited at `orientationScheduling.tex:46,50`, a loss-minimizing player
     with $\beta \in (0, 1)$ updates weights via $w_{t+1}(j) = w_t(j)\,\beta^{\ell_t(j)}$. With a
     negative exponent and $\beta \in (0, 1)$, $\beta^{-\ell_t(j)} = (1/\beta)^{\ell_t(j)} > 1$
     whenever $\ell_t(j) > 0$, amplifying high-loss intruder paths instead of downweighting them.
   - **Counterexample & repair**:
     `Papers.arxiv_2606_19695.literalNegExpUpdate_counterexample`
     (`Papers/arxiv_2606_19695/EquilibriumSeeking.lean`) constructs a $[0, 1]$-normalized sensing
     model `diagonalUnitSensingModel : SensingModel Unit (Fin 2) (Fin 2)` ($A = I_2$) and proves
     that for every $\beta \in (0, 1)$, `literalNegExpWeightSeq` assigns strictly larger weight
     $w_1(0) = \frac{1}{2}\beta^{-1} > \frac{1}{2} = w_1(1)$ to the loss-$1$ path than to the
     loss-$0$ path, whereas the repaired update `wmaWeightSeq`
     ($w_{t+1}(j) = w_t(j)\,\beta^{\ell_t(j)}$) yields $w_1(0) = \frac{1}{2}\beta < \frac{1}{2} =
     w_1(1)$ and satisfies all convergence guarantees of Theorem 2.
2. **Payoff Normalization Condition $A^{\mathcal{S}}_{i, j} \le 1$ in Theorem 2**
   (`orientationScheduling.tex:96-114`, Footnote 2 at `experiments.tex:39`, and Appendix B at
   `appendix.tex:88-91`, `arXiv:2606.19695v1`):
   - **Compiled source statement**: Footnote 2 (`experiments.tex:39`) notes that the payoff matrix
     entries are normalized to $(0, 1)$ as required by Freund and Schapire (1996), whereas the
     formal statement of Theorem 2 (`orientationScheduling.tex:96-114`) does not list
     $A^{\mathcal{S}}_{i, j} \le 1$ explicitly while Eq. (4) (`orientationScheduling.tex:57-61`)
     defines
     $A^q_{k, j} = -V^q_{k, j} \log(1 - p_{\mathrm{detect}, q})$, which can exceed $1$ prior to
     normalization.
   - **Counterexample & repair**:
     `Papers.arxiv_2606_19695.unnormalizedPayoff_counterexample`
     (`Papers/arxiv_2606_19695/EquilibriumSeeking.lean`) constructs a sensing model
     `unnormalizedSensingModel : SensingModel Unit (Fin 2) (Fin 2)` satisfying all standing
     assumptions of Section 2 ($A^{\{()\}} = \mathrm{diag}(1200, 2400)$, $v(\{()\}) = 800$) on
     which the canonical Algorithm 1 trajectory at $T = 2$ with $\tilde{L} = 1200$ yields
     $v(\{()\}) - \bar{v} > 47 > 26 > \epsilon_2$. The formalized Theorem 2 declarations
     (`desEmpirical_saddleGap_le`, `schedulingGameValue_sub_desEmpiricalValue_le`,
     `abs_schedulingGameValue_sub_desEmpiricalValue_le`, `desEmpirical_isApproxNashEquilibrium`)
     include the explicit normalization hypothesis `hnorm : ∀ i j, defenderPayoffMatrix M S i j ≤ 1`
     matching Footnote 2, together with $T \ge 1$ and $\tilde{L} > 0$.
3. **Algorithm 2 Loop Termination and Partition-Matroid Candidate Filter**
   (`algorithm2.tex:5,7,10`, `sensorPlacement.tex:17,25,96`, and Appendix D at `appendix.tex:542`,
   `arXiv:2606.19695v1`):
   - **Compiled source statement**: Line 4 of Algorithm 2 (`algorithm2.tex:7`) writes
     `While |\mathcal{S}^g| \le B` whereas Line 2 (`algorithm2.tex:5`) requires
     $|\mathcal{S}^g| \le B$ and `sensorPlacement.tex:96` states that the procedure terminates once
     $|\mathcal{S}^g| = B$. Likewise, Line 5 (`algorithm2.tex:10`, Eq. (14)) takes
     $\argmax_{i \in \mathcal{Q} \setminus \mathcal{S}^g}$ without explicitly filtering out
     candidates that violate the partition-matroid constraint $\mathcal{I}_{\mathrm{loc}}$
     (Eq. (10), Problem 2, and Appendix D).
   - **Counterexample & repair**:
     `Papers.arxiv_2606_19695.literalAlgorithm2_counterexample`
     (`Papers/arxiv_2606_19695/SensorPlacement.lean`) constructs a concrete $[0, 1]$-normalized
     product model `greedyViolationSensingModel` on $\mathrm{Fin}\ 2 \times \mathrm{Fin}\ 2$ with
     budget $B = 2$ and proves that maximizing over all $\mathcal{Q} \setminus \mathcal{S}^g$
     selects $\{(0, 0), (0, 1)\}$ (assigning sensor $0$ to two locations and violating
     `IsUniqueSensorAssignment Prod.fst`), while continuing the `While |\mathcal{S}^g| \le 2` loop
     one extra step produces cardinality $3 > 2$ (violating $|\mathcal{S}^g| \le 2$). The
     formalized `IsGreedyPlacementTrajectory` and `greedySensorPlacement` run exactly $B$ greedy
     steps ($r < B$) and restrict candidate selection to `feasibleCandidatePool` (preserving
     `IsUniqueSensorAssignment`), yielding the feasible placement $\{(0, 0), (1, 0)\}$ and all
     Theorem 3 and Corollary 1 guarantees.
4. **Optimization Direction in Theorem 1 vs. Algorithm 1**
   (`orientationScheduling.tex:67,78-87`, `algorithm1.tex:10`, and `appendix.tex:26,85`,
   `arXiv:2606.19695v1`):
   - **Compiled source statement**: Since $A^{\mathcal{S}}_{ij} = -\log p_{\mathrm{miss}}(i, j)$,
     Problem 1 (`orientationScheduling.tex:36`), `orientationScheduling.tex:67`, and Algorithm 1
     Line 4 (`algorithm1.tex:10`) have the defender maximize ($\argmax$), whereas Theorem 1
     (`orientationScheduling.tex:80,85`) and Appendix A write $\argmin$.
   - **Formalization**: `Papers/arxiv_2606_19695/OrientationScheduling.lean` formalizes both the
     literal $\argmin$ statement (`productMixedStrategy_isMin_of_subGame_isMin`) and the dual
     $\argmax$ statement used in Algorithm 1 and Theorem 2
     (`productMixedStrategy_isMax_of_subGame_isMax`, `distributedBestResponse_isMax`).

---

## Module Architecture and Section Mapping

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2606_19695/OrientationScheduling.lean` | Sections 2, 3.1, 3.2 (Thm. 1), Appendix A | `SensingModel`, `SensingModel.ofGraph`, `missedDetectionProb`, `subGameMatrix`, `defenderPayoffMatrix`, `defenderPayoffMatrix_eq_sum_subGameMatrix`, `IsZeroSumNashEquilibrium` (Def. 1), `schedulingGameValue` (Problem 1), `matrixGameValue_eq_minimaxValue`, `productMixedStrategy`, `marginalStrategy`, and **Theorem 1** (`productMixedStrategy_isMin_of_subGame_isMin`, `productMixedStrategy_isMax_of_subGame_isMax`, `distributedBestResponse_isMax`) |
| `Papers/arxiv_2606_19695/EquilibriumSeeking.lean` | Sections 3.2 (Alg. 1, Thm. 2), 3.3, Appendix B | `intruderLoss`, `desBeta`, `desEpsilon`, `wmaWeightSeq`, `wmaStrategy`, `wma_cumulative_loss_le` (via `PaperLib.Optimization.GameTheory.WeightedMajority`), `IsDesTrajectory` (Algorithm 1), `canonicalDesState`, **Theorem 2** (`desEmpirical_saddleGap_le`, `schedulingGameValue_sub_desEmpiricalValue_le`, `abs_schedulingGameValue_sub_desEmpiricalValue_le`, `desEmpirical_isApproxNashEquilibrium`), runtime scaling `lpRuntimeScale` / `desRuntimeScale`, and counterexamples (`literalNegExpUpdate_counterexample`, `unnormalizedPayoff_counterexample`) |
| `Papers/arxiv_2606_19695/WeakSubmodularity.lean` | Section 4.2 (Lemma 1), Appendix C | `restrictOrientation`, `equivSplitOrientation`, `perSensorProjectedMatrix`, `projectedPayoffMatrix`, `projectStrategy`, `liftStrategy`, Appendix C Identities 1–4 (`matrixGameValue_projectedPayoffMatrix_eq_schedulingGameValue`, `schedulingGameValue_eq_of_subGameMatrix_equiv`, and matrix perturbation bounds via `PaperLib.Optimization.GameTheory.WeightedMajority`), `schedulingGameValue_superadditive`, `IsMonotoneSetFn`, `IsAdditiveWeakSubmodular`, `boundedWeakSubmodularityConst`, `sdiffWeakSubmodularityConst` (via `PaperLib.Optimization.SubmodularityRatio.AdditiveWeakSubmodularity`), `sensorMaxContribution`, `topBSensorContributionSumBound`, `exists_topB_subset_eq`, and **Lemma 1** (`isMonotoneSetFn_schedulingGameValue`, `marginalReturn_schedulingGameValue_sub_le_sdiff`, `boundedWeakSubmodularityConst_schedulingGameValue_le_topB`, `sdiffWeakSubmodularityConst_schedulingGameValue_le_topB`) |
| `Papers/arxiv_2606_19695/SensorPlacement.lean` | Sections 4.1, 4.2 (Alg. 2, Thm. 3), Appendix D | `sensorPartitionMatroid`, `IsUniqueSensorAssignment`, `isUniqueSensorAssignment_iff_partitionMatroid_indep`, `IsFeasiblePlacement`, `isFeasiblePlacement_iff_matroid_intersection`, `IsProductFeasiblePlacement`, `IsOptimalSensorPlacement` (Problem 2), `feasibleCandidatePool`, `IsGreedyPlacementTrajectory` & `greedySensorPlacement` (Algorithm 2, via `PaperLib.Optimization.SubmodularityRatio.AdditiveWeakSubmodularity`), **Theorem 3** (`greedy_partitionMatroid_schedulingGameValue_boundedConst_bound`, `greedySensorPlacement_boundedConst_bound`, `greedy_partitionMatroid_schedulingGameValue_sdiffConst_bound`, `greedy_partitionMatroid_schedulingGameValue_topB_bound`), and `literalAlgorithm2_counterexample` |
| `Papers/arxiv_2606_19695/HomogeneousPlacement.lean` | Sections 4.2 (Cor. 1), 5.3–5.4, Appendix E | `IsHomogeneousSensingModel`, **Corollary 1** directly on $\mathcal{Q} = \mathcal{V} \times \mathcal{L}$ (`greedy_homogeneous_schedulingGameValue_boundedConst_bound`, `greedy_homogeneous_schedulingGameValue_sdiffConst_bound`, `greedy_homogeneous_schedulingGameValue_sdiffConst_B_bound`, `greedy_homogeneous_schedulingGameValue_topB_bound`) and in reduced uniform-matroid form (`greedy_uniformMatroid_schedulingGameValue_boundedConst_bound`, `greedy_uniformMatroid_approx_sdiff`, `greedy_uniformMatroid_schedulingGameValue_topB_bound`), `placementPerformanceRatio`, `uniformSchedulingValue_le_schedulingGameValue`, and `joint_framework_nonvacuity` |

---

## Source & Attribution

* **Title**: *A Unified Framework for Joint Sensor Placement and Scheduling for Intrusion Detection*
* **Authors / Creators**: Jayanth Bhargav, Mahsa Ghasemi, and Shreyas Sundaram
* **Copyright Notice**: Copyright © 2026 Jayanth Bhargav, Mahsa Ghasemi, and Shreyas Sundaram (retained under the Creative Commons Attribution 4.0 International license)
* **Source Hyperlink**: [https://arxiv.org/abs/2606.19695](https://arxiv.org/abs/2606.19695) (`arXiv:2606.19695v1`)
* **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work and this adaptation are provided "as-is" and "as-available" without warranties or representations of any kind; see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
* **Modification / Adaptation Notice**: The Lean 4 formalization modules (`Papers/arxiv_2606_19695/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2606.19695v1`.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to assert or imply that the original authors, creators, or attribution parties endorse this adaptation or its use.
