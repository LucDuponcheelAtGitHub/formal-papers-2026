# Efficient Graph Partitioning under Resource Constraints: A Cutting-Plane Framework for Distribution Grids

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, structural equivalences, valid cutting-plane inequalities, and finite convergence guarantees from **Sections 2–5** of `arXiv:2604.27180v2`.

## Formalization Notes

Source: Duong Thuy Anh Nguyen, Harsha Nagarajan, Robert Ferrando, Russell Bent, David Fobes, *Efficient Graph Partitioning under Resource Constraints: A Cutting-Plane Framework for Distribution Grids*, `arXiv:2604.27180v2` (`main_r1.tex`).

All sharpness witnesses, counterexamples, and repaired formulations below are formalized and verified in [`Errata.lean`](Papers/arxiv_2604_27180/Errata.lean) (and [`CuttingPlane.lean`](Papers/arxiv_2604_27180/CuttingPlane.lean)) on genuine switching networks satisfying `IsSwitchNetwork`.

---

### 1. Sharpness of the Candidate-Leader Lower Bound in Lemma 1

- **Location**: Section 5.4, Lemma 1 (`main_r1.tex`), equations `(26a)`–`(26b)` and `(27a)`–`(27b)`.
- **Note**: In `arXiv:2604.27180v2`, Lemma 1 explicitly assumes $|\mathcal{L}_{\mathcal{C}}| \ge \kappa$ when establishing exact equivalence between the linear cuts `(27a)`–`(27b)` and the nonlinear cuts `(26a)`–`(26b)`. While the lower-bound inequality `(27a)` is unconditionally equivalent to `(26a)` for binary assignments (`linear_lb_cut_iff_nonlinear`), the upper-bound inequality `(27b)` genuinely requires $|\mathcal{L}_{\mathcal{C}}| \ge \kappa$ (`linear_ub_cut_iff_nonlinear`). When $|\mathcal{L}_{\mathcal{C}}| < \kappa$ and $\Phi(\mathcal{C}) = 0$ with violation sum $V \ge 1$, the factor $|\mathcal{L}_{\mathcal{C}}| - \kappa$ is negative, making the right-hand side of `(27b)` strictly smaller than $\kappa$ (and potentially negative) even though `(26b)` holds trivially. As noted in the proof of Lemma 1, in Algorithm 1 the upper-bound cut `(27b)` is only separated when an integer-feasible incumbent violates the upper leader bound, which automatically ensures $|\mathcal{L}_{\mathcal{C}}| > \kappa$ (`exact_linearization_of_ub_violated`).
- **Sharpness witness (`erratumOne_counterexample` in `Errata.lean`)**: On the 3-node, 3-block switching network `erratumOneGrid` ($1$–$0$–$2$ with intermediary node $0$, provider $1$, consumer $2$, switches $\{s(0, 1), s(0, 2)\}$, and $\kappa = 1$), the decision vector `erratumOneDecision` (both switches closed, all blocks active, leader at $1$, generation $1$ serving demand $1$) satisfies `IsMonolithicFeasible`. Yet for the singleton vertex subset $C = \{0\}$ (with $S_{\text{in}} = \varnothing$ and $|\mathcal{L}_C| = 0 < 1 = \kappa$), `IsNonlinearLeaderCutFeasible` holds while `IsLinearLeaderUbCutFeasible` evaluates to $0 \le 1 + (0 - 1) \cdot 2 = -1$ and fails, demonstrating that the hypothesis $|\mathcal{L}_{\mathcal{C}}| \ge \kappa$ in Lemma 1 is sharp. (See also `exists_linear_ub_cut_gap_of_card_lt_kappa` in `CuttingPlane.lean`.)
- **Formalized statement (`exact_linearization` in `CuttingPlane.lean`, `erratumOne_sharp_repair` in `Errata.lean`)**: Under the explicit hypothesis $\kappa \le |\mathcal{L}_{\mathcal{C}}|$ (and $S_{\mathcal{C}}^{\mathrm{sw,in}} \subseteq \mathcal{E}^{\mathrm{sw}}$), `IsLinearLeaderCutFeasible N C S_in x ↔ IsNonlinearLeaderCutFeasible N C S_in x` holds for all binary assignments.

---

### 2. Global Switch Quantification and Component Scope in the Coloring-Based Leader MIP (Section 4.4)

- **Location**: Section 4.4, equations `(17)`, `(18)`, `(20)`–`(22)`, and `(23)` of `main_r1.tex`.
- **Note**:
  1. Equation `(17)` quantifies over all $\ell \in \mathcal{B}$ and all $(i, j) \in \mathcal{E}^{\mathrm{sw}}$, and equation `(18)` quantifies over all $\ell' \in \mathcal{B}$ and all pairs of distinct switches $(a, b) \neq (d, c) \in \mathcal{E}^{\mathrm{sw}}$, rather than restricting participation and synchronization to switches lying within the same connected component as $\ell'$. Whenever two closed switches lie in distinct connected components, `(17)` and `(18)` force a block $\ell$ in the first component to color a closed switch $(a, b)$ in the second component ($y^{\ell}_{ab} = 1$). By `(23)`, virtual flow into each endpoint block $\ell'$ of $(a, b)$ must satisfy $\xi^{\ell}_{\ell\ell'} = 0$; summing `(22)` over all blocks in that remote connected component yields a contradiction, since no switch flow $\eta^{\ell}$ can cross from $\ell$'s connected component into the remote component (and internal switch flows within the remote component cancel).
  2. Additionally, equations `(21)`–`(22)` index $\eta^{\ell}$ over $\mathcal{E}^{\mathrm{sw}}_{\ell}$ (switches incident to block $\ell$ alone) rather than $\mathcal{E}^{\mathrm{sw}}_{\mathcal{C}(\ell)}$ (all switches in block $\ell$'s connected component). Note that equation `(15)` does enforce color uniqueness ($\sum_{\ell \in \mathcal{B}} y^{\ell}_{ij} \le z^{\mathrm{sw}}_{ij}$), whereas the global quantification in `(17)`–`(18)` and local switch indexing in `(21)`–`(22)` are what cause multi-microgrid infeasibility.
- **Counterexample (`erratumTwo_counterexample` in `Errata.lean`)**: On the 4-node, 4-block network `multiMicrogrid` consisting of two disconnected microgrids $0$–$1$ (provider $0$, consumer $1$) and $2$–$3$ (provider $2$, consumer $3$) with switches $\{s(0, 1), s(2, 3)\}$ and $\kappa = 1$, the configuration `xMulti` (both switches closed, all blocks active, one leader per microgrid) satisfies `IsMonolithicFeasible` (both microgrids are radial, resource-balanced, and leader-feasible). Yet assuming `IsColoringLeaderMIP` forces $y^{0}_{2,3} = 1$, hence $\xi^{0}_{0,2} = \xi^{0}_{0,3} = 0$, contradicting the summed balance equation `(22)` over blocks $\{2, 3\}$ ($\xi^{0}_{0,2} + \xi^{0}_{0,3} = 2$ regardless of switch flows on $\{s(0,1), s(2,3)\}$). Thus `¬ ∃ y xi eta, IsColoringLeaderMIP multiMicrogrid xMulti y xi eta`.
- **Adjusted formulation (`IsComponentColoringLeaderMIP`, `erratumTwo_componentColoring_feasible`, `erratumTwo_ccLowerBound_of_componentColoring`, `erratumTwo_repair_via_cc_bounds` in `Errata.lean`)**: Restricting switch coloring synchronization and virtual flow balance to the blocks and switches within each connected component (`ccBlocksOf` and `ccSwitchesOf` in `IsComponentColoringLeaderMIP`) restores feasibility for multi-microgrid partitions (`erratumTwo_componentColoring_feasible`) and enforces the connected-component leader lower bound (`erratumTwo_ccLowerBound_of_componentColoring`); Section 5's component-wise leader cutting planes (`erratumTwo_repair_via_cc_bounds`) enforce both the lower and upper connected-component leader bounds without auxiliary coloring variables.

## Source & Attribution

- **Title**: *Efficient Graph Partitioning under Resource Constraints: A Cutting-Plane Framework for Distribution Grids*
- **Author(s)**: Duong Thuy Anh Nguyen, Harsha Nagarajan, Robert Ferrando, Russell Bent, David Fobes
- **Copyright**: Copyright © 2026 Duong Thuy Anh Nguyen, Harsha Nagarajan, Robert Ferrando, Russell Bent, David Fobes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27180 (`arXiv:2604.27180v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, constraints, equivalences, cutting-plane validity theorems, exactness characterizations, convergence theorems, concrete witnesses, and formalization notes counterexamples from **Sections 2–5** are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full**:
  - **Section 2 (Network Model)**: switching graphs with fixed intra-block edges, controllable switches, node roles (providers, consumers, intermediaries), active topology, block quotient switch graph, and connected-component bijection between vertices and base blocks.
  - **Section 3 (Optimal Network Partitioning Problem)**: binary and continuous variable domains, relaxed feasible region $\Xi_{\mathrm{relax}}$, monolithic feasible region $\Xi$, and topological compactness / Weierstrass attainment of global optima on closed subregions.
  - **Section 4 (Feasibility Constraints)**: multi-commodity flow radiality and its exact equivalence with tree components / acyclicity, block-level resource balance, generation and line-flow limits, block consistency, connected-component and block leader bounds, and the coloring-based leader MIP equations.
  - **Section 5 (Cutting-Plane Framework)**: cycle-elimination cuts and cyclomatic cycle-basis bounds, nonlinear and linearized leader allocation cuts, exact linearization conditions, and Algorithm 1's finite convergence to a global optimum of $\Omega$.
- **Outside formal scope**:
  - **Section 6 (Numerical Results)**: empirical MIP runtime benchmarks on the modified Iowa 240-bus three-phase distribution feeder using *LinDist3Flow* simulations are experimental rather than theoretical statements and are not formalized.

## Module & Section Correspondence

| Source Section | Module | Key Declarations |
| --- | --- | --- |
| Umbrella export | [`Papers/arxiv-2604.27180.lean`](Papers/arxiv_2604_27180/) | Re-exports all five submodules |
| Section 2 & §4.2 flow | [`Network.lean`](Papers/arxiv_2604_27180/Network.lean) | `SwitchNetwork`, `IsSwitchNetwork`, `GridDecision`, `activeGraph`, `blockSwitchGraph`, `connectedComponentEquivBlockSwitchGraph`, `blockNetOutflow`, `sum_blockNetOutflow_eq_zero` |
| Sections 3 & 4 | [`Constraints.lean`](Papers/arxiv_2604_27180/Constraints.lean) | `IsMcfRadialOnCC`, `IsMcfRadial`, `isMcfRadialOnCC_iff_isTree`, `isMcfRadial_iff_isAcyclic`, `IsResourceBalanced`, `IsGenCapacityFeasible`, `IsFlowLimitFeasible`, `IsBlockConsistent`, `IsCCLeaderBounded`, `IsBlockLeaderLimit`, `IsColoringLeaderMIP`, `IsRelaxedFeasible`, `IsMonolithicFeasible`, `isCompact_setOf_isRelaxedFeasible`, `exists_isMinOn_of_subset_relaxedFeasible` |
| Section 5 (Alg. 1, Thms. 1–3, Lem. 1) | [`CuttingPlane.lean`](Papers/arxiv_2604_27180/CuttingPlane.lean) | `IsCycleCutFeasible`, `cycle_cut_validity`, `cyclomaticNumber_activeGraph_le`, `leaderPhi`, `IsNonlinearLeaderCutFeasible`, `IsLinearLeaderCutFeasible`, `leader_cut_validity`, `exact_linearization`, `cuttingPlaneSeq`, `finite_convergence_and_global_optimality` |
| Concrete grid witnesses | [`Witnesses.lean`](Papers/arxiv_2604_27180/Witnesses.lean) | `sampleGrid`, `isMonolithicFeasible_xOpt`, `isMinOn_sampleObj_xOpt`, `cuttingPlaneSeq_converges_sampleGrid`, `cycle_cut_separation_witness`, `leader_lb_cut_separation_witness`, `leader_ub_cut_separation_witness` |
| Source discrepancies & repairs | `## Formalization Notes` & [`Errata.lean`](Papers/arxiv_2604_27180/Errata.lean) | `erratumOne_counterexample`, `erratumOne_sharp_repair`, `erratumTwo_counterexample`, `IsComponentColoringLeaderMIP`, `erratumTwo_repair_via_cc_bounds` |
