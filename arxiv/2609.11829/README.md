# WFDroneBench: Sensor Placement and Drone Routing for Wildfire Detection (`arXiv:2609.11829v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the mathematical models, operational-zone decomposition algorithm, discrete
convolution accessibility kernels, sensor and charging-station placement optimization models,
rolling-horizon drone routing models, evaluation metrics, and reported benchmark leaderboards of
Romain Puech, Joseph Ye, Danique de Moor, Ana Trišović, and Dimitris Bertsimas, *WFDroneBench: A
Benchmark for Sensor Placement and Drone Routing for Wildfire Detection* (`arXiv:2609.11829v3`).

## Formalization Notes

The notes below record four statement and subscript discrepancies observed while formalizing the
compiled LaTeX source of Romain Puech, Joseph Ye, Danique de Moor, Ana Trišović, and Dimitris
Bertsimas, *WFDroneBench: A Benchmark for Sensor Placement and Drone Routing for Wildfire
Detection* (`arXiv:2609.11829v3`, `neurips_2026.tex`). Each item
below cites the compiled source location in `arXiv:2609.11829v3`, explains the discrepancy, points
to a compiling Lean 4 counterexample on concrete grid carriers satisfying the experimental benchmark
parameters of Appendix D Table 6, and identifies the corresponding
amended statement proved in the formalization.

---

### 1. Subscript Typo in Simple Placement Spatial Exclusion Constraints (Appendix E.1, Eq. (1e)–(1f))

- **Source location (`arXiv:2609.11829v3`)**: Appendix E.1 (`neurips_2026.tex`, lines 1377–1382),
  constraints (1e) and (1f).
- **Note**: Line 1382 states that Eq. (1e)–(1g)
  enforce spatial exclusion between two ground sensors ($\mathcal{N}_g$), two charging stations
  ($\mathcal{N}_c$), and a charging station and ground sensor ($\mathcal{N}_{cg}$), respectively. However, the
  displayed inequalities write:
  - Eq. (1e): $x_i^g + x_i^c \le 1$ for $(i, j) \in \mathcal{N}_g$ (omitting
    $j$ and mixing $x^g$ with $x^c$ instead of $x_i^g + x_j^g \le 1$), and
  - Eq. (1f): $x_i^g + x_j^c \le 1$ for $(i, j) \in \mathcal{N}_c$ (writing
    $x_i^g$ instead of $x_i^c$).
  Under the literal equations (1b)–(1g), two
  ground sensors can be placed on adjacent cells $(i, j) \in \mathcal{N}_g$ (whenever $x^c \equiv 0$),
  and two charging stations can be placed on adjacent cells $(i, j) \in \mathcal{N}_c$ (whenever
  $x^g \equiv 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_11829.exists_literalSimplePlacement_adjacent_sensors_table5`
    (`Papers/arxiv_2609_11829/SensorPlacement.lean`): on the $30 \times 30$ benchmark layout
    `table5Layout` implementing Appendix D Table 6 ($n_g = 8, n_c = 2, \rho_g = 1, \rho_c = 10,
    \rho_{cg} = 10$), placing ground sensors at $(0, 0)$ and $(1, 0)$ satisfies
    `IsLiteralSimplePlacement table5Layout` while $((0, 0), (1, 0)) \in \mathcal{N}_g$.
  - `Papers.arxiv_2609_11829.exists_literalSimplePlacement_adjacent_chargers_table5`
    (`Papers/arxiv_2609_11829/SensorPlacement.lean`): on `table5Layout`, placing charging stations
    at $(0, 0)$ and $(1, 0)$ satisfies `IsLiteralSimplePlacement table5Layout` while
    $((0, 0), (1, 0)) \in \mathcal{N}_c$.
- **Formalized statement**: `Papers.arxiv_2609_11829.IsRepairedSimplePlacement` replaces (1e) with
  $x_i^g + x_j^g \le 1$ for $(i, j) \in \mathcal{N}_g$ and (1f) with $x_i^c + x_j^c \le 1$ for
  $(i, j) \in \mathcal{N}_c$; `Papers.arxiv_2609_11829.repairedSimplePlacement_pairwise_sep` and
  `Papers.arxiv_2609_11829.isRepairedSimplePlacement_table5_full_witness` verify strict pairwise
  separation and full-capacity feasibility on `table5Layout`.

---

### 2. Comma vs. Sum in Section 5.1 Gaussian-Coverage Objective (`min(1, K_i, x_i^g)`)

- **Source location (`arXiv:2609.11829v3`)**: Section 5.1 (`neurips_2026.tex`, line 604) vs.
  Appendix E.1 (`neurips_2026.tex`, lines 1386–1406).
- **Note**: Section 5.1 writes the `GaussianCov` objective summand as
  $r_{it}^d \cdot \min(1, K_i(x_i^c), x_i^g)$, whereas the accompanying prose states that
  overlapping coverage from stations and ground sensors is summed and capped at $1$, and Appendix E.1
  (lines 1401–1406) states that Section 5.1's Gaussian coverage model is the special case
  $\gamma_{ik}^g = \mathbf{1}_{i=k}$ of the linear program $\max \sum_i \phi_i$ subject to
  $\phi_i \le \sum_k \gamma_{ik}^g x_k^g + \sum_k \gamma_{ik}^c x_k^c$ and $0 \le \phi_i \le 1$.
  Literally taking the three-argument minimum $\min(1, K_i(\bm{x}^c), x_i^g)$ yields $0$ at every
  grid point with $x_i^g = 0$, preventing charging stations from contributing coverage to any
  surrounding sensor-free cell. In addition, line 1389 of Appendix E.1 writes the partial-coverage
  LP summation domains as $k \in \mathcal{I}_g \cap \mathcal{A}_d(k)$ and
  $k \in \mathcal{I}_c \cap \mathcal{A}_{d'}(k)$ with ball center $k$ rather than $i$;
  `Papers.arxiv_2609_11829.partialCoverageRaw` centers the $\ell_\infty$ balls at $i$ (with ball
  membership symmetric in $(i, k)$ by `Papers.arxiv_2609_11829.mem_intLInfBall_comm`).
- **Lean counterexample**: `Papers.arxiv_2609_11829.discrepancy2_table5_gaussianCov_counterexample`
  (together with `Papers.arxiv_2609_11829.literalSec51GaussianObj_integrand_eq_zero_of_sensor_zero` and
  `Papers.arxiv_2609_11829.literalSec51GaussianObj_eq_zero_of_le_crossExclRadius` in
  `Papers/arxiv_2609_11829/SensorPlacement.lean`) exhibits a full-capacity feasible placement on
  `table5Layout` under uniform positive risk where `literalSec51GaussianObj` is strictly smaller
  than the Appendix E.1 LP optimum.
- **Formalized statement**: `Papers.arxiv_2609_11829.repairedGaussianCovObj` uses the capped sum
  $\min(1, K_i(\bm{x}^c) + x_i^g)$, and `Papers.arxiv_2609_11829.repairedGaussianCovObj_eq_lp_opt` proves
  that it coincides with the risk-weighted optimal value of the Appendix E.1 linear program.

---

### 3. Initial Coverage Subscript & Charger-Departure Constraints in Max-Coverage Routing (Appendix E.2, Eq. (2))

- **Source location (`arXiv:2609.11829v3`)**: Appendix E.2 (`neurips_2026.tex`, lines 1415–1430
  and 1466–1470), constraints (2b), (2e), (2i), and (2j)–(2l) (compiled subequations where two
  commented-out lines on lines 1424–1425 shift the subequation numbering), and initialization (3).
- **Note**: Two subscript and domain discrepancies arise in the literal compiled system
  (2b)–(2n) with initialization (3)–(5):
  1. Constraint (2l) writes
     $\theta_{1t} \le \sum_{s \in \mathcal{S}} a_{1ts}$ for $t \in \mathcal{H}$ instead of
     $\theta_{i1} \le \sum_{s \in \mathcal{S}} a_{i1s}$ for $i \in \mathcal{I}_d$. For every cell
     $i \in \mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C} \cup \{i_{\mathrm{ref}}\})$,
     $\theta_{i1}$ has no upper bound at $t = 1$, allowing $\theta_{it} = 1$ for all
     $t \in \mathcal{H}$ while all drones remain idle at charging stations ($a \equiv 0$).
  2. When $\mathcal{C} \subseteq \mathcal{I}_d$, constraint (2j)
     ($\theta_{it} = 0$ on $\mathcal{I}_d \cap (\mathcal{G} \cup \mathcal{C})$) combined with
     unrestricted constraint (2k) ($\theta_{it} \ge a_{its}$ for all
     $i \in \mathcal{I}_d$) forces $a_{its} = 0$ at every charging station $i \in \mathcal{C}$,
     while constraint (2e) (
     $a_{j,t+1,s} \le \sum_{i \in \mathcal{I}_d \cap \mathcal{A}_1(j)} a_{its}$ for
     $j \in \mathcal{I}_d \setminus \mathcal{C}$) omits departures from charging states $c_{its}$;
     hence any schedule initialized at $\mathcal{C}$ at $t = 1$ ($a_{j,1,s} = 0$ for
     $j \notin \mathcal{C}$) satisfies $a_{its} = 0$ for all $i \in \mathcal{I}_d$ and
     $t \in \mathcal{H}$. (In addition, constraint (2i) writes horizon subscript $T$ on
     $b_{ts}$, which is indexed over $t \in \mathcal{H} = \{1, \dots, H\}$.)
- **Lean counterexamples**:
  - `Papers.arxiv_2609_11829.discrepancy3a_literal_unvisited_full_coverage`
    (`Papers/arxiv_2609_11829/DroneRouting.lean`): on `table5Layout` ($S = 2, n_d = 2, H = 10,
    B_{\max} = 1$, with $8$ sensors and $2$ chargers), an all-charging schedule ($a \equiv 0$) with
    $\theta_{it} = 1$ off $\mathcal{G} \cup \mathcal{C} \cup \{i_{\mathrm{ref}}\}$ satisfies
    `IsLiteralEq2Routing` and collects positive coverage reward without flying.
  - `Papers.arxiv_2609_11829.discrepancy3b_literal_station_departure_blocked`
    (`Papers/arxiv_2609_11829/DroneRouting.lean`): proves that every schedule satisfying
    `IsLiteralEq2Routing` with $\mathcal{C} \subseteq \mathcal{I}_d$ and no non-station flights at
    $t = 1$ has $a_{its} = 0$ across the entire planning horizon $\mathcal{H}$.
- **Formalized statement**: `Papers.arxiv_2609_11829.IsRepairedMaxCovRouting` enforces single-mode
  occupancy across all $t \in \mathcal{H}$, adds charger-departure terms
  $\sum_{i \in \mathcal{C} \cap \mathcal{A}_1(j)} c_{its}$ to constraint (2e),
  evaluates terminal return battery at $t = H$, scopes constraint (2k) to
  $\mathcal{I}_d \setminus (\mathcal{G} \cup \mathcal{C})$, and enforces
  $\theta_{i1} \le \sum_{s \in \mathcal{S}} a_{i1s}$ for all $i \in \mathcal{I}_d$ in
  constraint (2l). Under this repaired system,
  `Papers.arxiv_2609_11829.covered_eq_cumulDroneVisited_of_repaired` proves that continuous
  $\theta_{it} \in [0, 1]$ equals the exact binary cumulative-visit indicator, and
  `Papers.arxiv_2609_11829.exists_nontrivial_repairedMaxCovRouting_table5` constructs a nontrivial
  feasible multi-drone schedule on `table5Layout`.

---

### 4. Intra-Zone Pairwise Distance Bound in Operational-Zone Decomposition (Appendix C, Algorithm 1)

- **Source location (`arXiv:2609.11829v3`)**: Appendix C (Algorithm 1, `neurips_2026.tex`,
  lines 1315–1335).
- **Note**: Line 1315 states that two charging stations are placed in the same operational
  zone if the Euclidean distance between them is at most the battery range $\lambda$, ensuring
  direct inter-station travel within $\lambda$ (and line 1319 writes
  $\bigcap_{k \in [m]} \mathcal{K}_k = \emptyset$ rather than pairwise disjointness
  $\mathcal{K}_k \cap \mathcal{K}_{k'} = \emptyset$ for $k \ne k'$). Because Algorithm 1 forms each
  zone $\mathcal{K}_k$ as the closed Euclidean $\lambda$-ball around a single selected anchor
  $i_k \in \mathcal{C}$, two non-anchor stations $j_1, j_2 \in \mathcal{K}_k$ on opposite sides of
  $i_k$ can lie at Euclidean distance up to $2\lambda$ (and when $m = 1$ on $\mathcal{C} \ne
  \emptyset$, the single-set intersection $\bigcap_{k \in [1]} \mathcal{K}_k = \mathcal{K}_1$ is
  nonempty).
- **Lean counterexamples**:
  - `Papers.arxiv_2609_11829.operationalZones_decompWitnessStations_counterexample` (with spacing check
    `Papers.arxiv_2609_11829.decompWitnessStations_nodup_and_spaced` in
    `Papers/arxiv_2609_11829/Decomposition.lean`): for three stations
    $[(10, 0), (0, 0), (20, 0)]$ in $[0, 29]^2$ satisfying $\rho_c = 10$ spacing and $\lambda = 10$,
    Algorithm 1 outputs the single zone $\{(10, 0), (0, 0), (20, 0)\}$ ($m = 1$), in which
    $\|(0, 0) - (20, 0)\|_2 = 20 > 10 = \lambda$.
  - `Papers.arxiv_2609_11829.operationalZones_chain_adjacent_zones_within_lambda`
    (`Papers/arxiv_2609_11829/Decomposition.lean`): for $[(0, 0), (10, 0), (20, 0)]$ with
    $\lambda = 10$, stations $(10, 0)$ and $(20, 0)$ lie at Euclidean distance $10 \le \lambda$ yet
    are assigned to distinct operational zones.
- **Amended statements**: `Papers.arxiv_2609_11829.pairwise_disjoint_operationalZones` and
  `Papers.arxiv_2609_11829.biUnion_operationalZones_eq` establish pairwise disjointness and exact
  partitioning of $\mathcal{C}$ (with `Papers.arxiv_2609_11829.iInter_operationalZones_eq_empty_of_two_le`
  when $m \ge 2$); `Papers.arxiv_2609_11829.euclDistZ2_le_two_mul_of_mem_operationalZones` proves the
  sharp $2\lambda$ intra-zone diameter bound and two-hop reachability via the zone anchor (yielding
  direct one-hop reachability whenever $2\lambda \le B_{\mathrm{range}}$ via
  `Papers.arxiv_2609_11829.euclDistZ2_le_range_of_two_mul_le`, and unconditionally for $|\mathcal{C}| \le
  2$ as in Appendix D Table 6's $n_c = 2$ configuration via
  `Papers.arxiv_2609_11829.euclDistZ2_le_of_card_le_two`).

## Source & Attribution

- **Title**: *WFDroneBench: A Benchmark for Sensor Placement and Drone Routing for Wildfire Detection*
- **Authors**: Romain Puech, Joseph Ye, Danique de Moor, Ana Trišović, and Dimitris Bertsimas
  (Massachusetts Institute of Technology)
- **Copyright**: Copyright © 2026 Romain Puech, Joseph Ye, Danique de Moor, Ana Trišović, and
  Dimitris Bertsimas, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2609.11829v3 (formalized version: `arXiv:2609.11829v3`, 2026-09-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_11829.lean`
  and `Papers/arxiv_2609_11829/`, together with `README.md`, constitute an
  AI-generated formal mathematical adaptation and translation of the mathematical formulations,
  algorithms, evaluation metrics, and empirical tables of `arXiv:2609.11829v3` into Lean 4. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All Lean declarations in this directory are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized in full**: the 2D integer-lattice spatiotemporal domain (`Fin 2 → ℤ`) with $L^\infty$
  and Euclidean metrics and single-hop $L^\infty$ geodesics; exclusion-pair sets and experimental
  hardware/resolution parameters (Table 1, Appendix A Table 4, Appendix D Table 6); empirical mock
  ground-truth burn-risk maps and runtime surveillance risk decay; the greedy Euclidean
  operational-zone decomposition algorithm (Appendix C, Algorithm 1); iterative $3 \times 3$
  discrete ones and uniform random-walk convolution kernels; the simple and partial-coverage LP
  sensor/charger placement models (`GaussianCov` and `Random`); the rolling-horizon `MaxCov` drone
  routing MILP, unconditional LP integrality of cumulative coverage $\theta_{it}$, battery endurance
  and terminal return-to-charger paths, Big-$M$ linearization of pairwise $L^\infty$ dispersion, and
  `UniCov`/`Brownian` routing baselines; all eight standardized evaluation metrics (Appendix B
  Table 5); and all reported benchmark summary tables (Tables 2–3
  in Section 6 and Tables 7–8 in Appendix F).
- **External software & raster data boundary**: execution of the external Python/Julia/`JuMP.jl`/
  Gurobi software pipeline and external geospatial raster files (`Sim2Real-Fire`, `FPA FOD`, and
  USDA Forest Service Burn Probability rasters) lies outside formal proof scope; their mathematical
  data structures, empirical burn-probability estimator, dataset counts, and reported leaderboard
  outcomes are formalized directly.
- **Formalization note on Appendix B Table 5 (`MSD`)**: in Appendix B Table 5,
  the single-scenario fire-size formula writes
  $t = t_{\mathrm{exe}}^w$ (where $t_{\mathrm{exe}}$ denotes algorithm execution runtime in
  Appendix A Table 4) for the detection-time subscript
  $t = t_{\mathrm{det}}^w$ described in Section 4.2; `EvaluationMetrics.lean` defines
  `scenarioBurnFraction` at an arbitrary step $t$ and evaluates `meanFireSizeAtDetection` at each
  detected scenario's detection step `tDet`. Statement and subscript discrepancies affecting
  mathematical constraints and invariants are documented with compiling counterexamples in
  `## Formalization Notes`.

## Module Mapping

| Source Section / Appendix (`arXiv:2609.11829v3`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| §3, §4, §5.2–5.4, Table 1 (`notation.tex`), App. A Table 4, App. D Table 6, App. J | `Papers/arxiv_2609_11829/GridEnvironment.lean` | `GridPoint`, $L^\infty$ vs. Euclidean bounds, $(2d+1)^2$ ball cardinality, exclusion-pair sets, `nearestChargerLInfDist`, `lInfPathToward`, `WildfireScenario`, `empiricalBurnRisk`, `surveillanceRiskDecay`, `table5Layout`, Mugin EV350 envelope |
| App. C (Algorithm 1) | `Papers/arxiv_2609_11829/Decomposition.lean` | `operationalZoneAnchors`, `operationalZones`, pairwise disjoint partition, $\lambda$-packing of anchors, $2\lambda$ two-hop and $n_c \le 2$ one-hop reachability, 3-station counterexample |
| §5.1, App. E.1 | `Papers/arxiv_2609_11829/DiffusionKernel.lean` | `conv3x3OnesStep`, `iterConv3x3Ones`, `iterConv3x3Prob`, $L^\infty$-ball support, $9^m$ and unit mass conservation, symmetry, `appendixConvCoeff`, `uniformWalkKernel`, `aggregatedChargerKernel` |
| §5.1, App. E.1 (Eq. (1)) | `Papers/arxiv_2609_11829/SensorPlacement.lean` | Literal vs. repaired Eq. (1), pairwise separation, finite optimal attainment, fixed-sensor reduction, partial-coverage LP exactness (`cappedPartialCoverage`), `repairedGaussianCovObj` vs. `Random` |
| §5.1, App. E.2 (Eq. (2)–(6)) | `Papers/arxiv_2609_11829/DroneRouting.lean` | Literal vs. repaired Eq. (2) + init (3)–(5), unconditional LP integrality `covered_eq_cumulDroneVisited_of_repaired`, summation by parts, `UniCov`, battery bounds & `exists_noSuicide_return_path`, `spliceRollingWindow`, 4-branch Big-$M$ $L^\infty$ dispersion, `batterySafeNeighbors` |
| §4.2, §6, Tables 2–3 (`leaderboardBP.tex`, `leaderboardBM.tex`), App. B Table 5, App. F Tables 7–8 (`additional_metric_bm.tex`) | `Papers/arxiv_2609_11829/EvaluationMetrics.lean` | All 8 evaluation metrics (`MDT`, `MSD`, `FDR`, `DS-D`, `MCE`, `MDist`, `DCSD`, `RTE`), faster-detection smaller-fire monotonicity, device partition of unity, verbatim rational benchmark tables & Section 6 comparison theorems |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_11829
```
