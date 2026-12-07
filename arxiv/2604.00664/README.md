# Formalization of `arXiv:2604.00664v2`: Jabr-Type Convex Relaxations for AC Optimal Power Flow

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical theory in
Gabor Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on
Jabr-Type Convex Relaxations for AC Optimal Power Flow* (`arXiv:2604.00664v2`), built on
`Mathlib`, `TauCeti`, and reusable `PaperLib` foundations, and verified purely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records verified mathematical statement discrepancies identified while formalizing
Gabor Riccardi, Ambrogio Maria Bernardelli, and Stefano Gualandi, *Theoretical Perspectives on
Jabr-Type Convex Relaxations for AC Optimal Power Flow* (`arXiv:2604.00664v2`,
`main.tex`). All counterexamples and amended theorems compile
purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

No items here reference `%`-commented draft material outside the compiled manuscript (such as the
commented-out appendix in lines 1175–1434 or commented-out remarks in lines 839–871 and
1148–1156 of `main.tex`).

---

### 1. Observation 3: Lower Summation Index `k = 1` vs. `k = 0`

- **Source location**: `arXiv:2604.00664v2`, Section 3.1, Observation 3, Equation
  (8) (`main.tex`, lines 470–475).
- **Note**: Equation (8) writes the outer summation starting at
  `k = 1` (with minor typographic exponent/subscript mismatches `(-1)^k` vs. `(-1)^\ell` and
  `c_{k_i,k_i}`):
  $$\sum_{k = 1}^{\lfloor n/2 \rfloor} \sum_{\substack{A \subset [n] \\ |A| = 2k}} (-1)^k \prod_{h \in A} s_{k_h k_{h+1}} \prod_{h \in A^c} c_{k_h k_{h+1}} = \prod_{i=1}^n c_{k_i k_i}.$$
  Starting at `k = 1` omits the `k = 0` (`A = \emptyset`) term
  $\prod_{h=1}^n c_{k_h k_{h+1}}$, which is present in the cosine identity (7) on
  line 451 and in the explicit 3- and 4-cycle specializations (9) and
  (10) (lines 506 and 512–514).
- **Counterexamples in Lean** (`Papers/arxiv_2604_00664/CycleConstraints.lean`):
  - `Papers.arxiv_2604_00664.literalCycleCosPoly_three_zero_angles_ne`: on a 3-cycle with unit
    bus voltages $v = (1, 1, 1)$ and zero phase-angle differences $\theta = (0, 0, 0)$ (so
    $c_h = 1 > 0$, $s_h = 0$, and $\sum_{h=1}^3 \theta_h = 0 \pmod{2\pi}$), the literal `k = 1`
    polynomial evaluates to `0` whereas $\prod_{i=1}^3 v_i^2 = 1$.
  - `Papers.arxiv_2604_00664.exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi`: taking
    $v = (1, 1, 1)$ and uniform angle $\varphi = \arccos(x)$ where $x \in [-1/2, 0]$ solves
    $3x^3 - 3x = 1$ yields a 3-cycle satisfying the literal `k = 1` equation (`= 1`) whose angle
    sum $\sum_{h=1}^3 \theta_h = 3\varphi$ is nonzero modulo $2\pi$ (and likewise for $-\theta$).
- **Formalization**: Defining `cycleCosPoly` with outer sum over `ℓ ∈ Finset.Iic (n / 2)` (starting
  at `ℓ = 0`) restores the exact biconditional `cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero` for
  all nonzero bus voltages (and `cycleCosPoly_three_eq_prod_sq_iff_sum_eq_zero` /
  `cycleCosPoly_four_eq_prod_sq_iff_sum_eq_zero` under $|\theta_h| < \pi/2$).

---

### 2. Proposition 4: Hypercube Generalization vs. Simplices

- **Source location**: `arXiv:2604.00664v2`, Section 3.4, Footnote 1, Proposition 4, and
  its proof (`main.tex`, lines 908–915 and 931–941).
- **Note**: Proposition 4 states that for a multilinear sum $f = \sum_{i=1}^n \omega_i$
  over $P = \prod_{i=0}^n P_i$ with each $\omega_i : P_0 \times P_i \to \mathbb{R}$ linear over
  $P_0$, the convex hull $\operatorname{conv}(\Gamma_f)$ equals the coordinatewise Minkowski-type
  sum of the graphs $\operatorname{conv}(\Gamma_{\omega_i})$. Footnote 1 (line 908) and the proof
  (lines 939–940) claim this generalizes from a simplex $P_0$ (Meyer 2005 / Rikun 1997) to an
  arbitrary hypercube $P_0 \subset \mathbb{R}^{n_0}$, asserting on line 939 that *"exactly one
  variable from $P_0$ appears in each $\omega_j$"*. Linearity of $u \mapsto \omega_i(u, y_i)$ on
  a multi-dimensional hypercube $P_0 \subset \mathbb{R}^{n_0}$ ($n_0 \ge 2$) does not restrict
  $\omega_i$ to depend on a single coordinate of $P_0$, and additivity fails when summands share a
  multi-dimensional hypercube $P_0$.
- **Counterexample in Lean** (`Papers/arxiv_2604_00664/MultilinearDual.lean`,
  `Papers.arxiv_2604_00664.exists_hypercube_prop4_counterexample`, and
  `PaperLib/Analysis/Convex/RikunEnvelope.lean`,
  `Convex.exists_square_not_convexEnvelopeOf_sum_eq`): on the 2-dimensional unit square
  $P_0 = [0, 1]^2$ with $P_1 = P_2 = [0, 1]$, the multilinear summands
  $\omega_0((u_0, u_1), y_0) = (u_0 + u_1) y_0$ and $\omega_1((u_0, u_1), y_1) = (u_0 - u_1) y_1$
  are linear in $u \in P_0$ for every fixed $y_i$. At $x_0 = (1/2, 1/2)$ and $y = (1/2, 1/2)$,
  the individual graph hulls achieve values $w_0 = 0$ and $w_1 = -1/2$ (matching the individual
  convex envelopes $0$ and $-1/2$), giving sum $-1/2$, whereas the valid affine minorant
  $u_0 + y_0 - 1 \le \omega_0 + \omega_1$ on $[0, 1]^4$ yields $0 > -1/2$ at $(x_0, y)$, so
  $((x_0, y), -1/2) \notin \operatorname{conv}(\Gamma_{\omega_0 + \omega_1})$ and
  $\operatorname{vex}[\omega_0 + \omega_1](x_0, y) = 0 \neq -1/2$.
- **Adjusted formulations**: Exact additivity for both `convexEnvelopeOf` and `convexHull (boundedGraph ...)`
  holds under any of the following sharp domain conditions:
  1. $P_0$ is a simplex (`rikun_simplex_convexEnvelope_sum`, `rikun_simplex_polytope_boundedGraph_hull`,
     `mem_convexHull_boundedGraph_sum_simplex_iff_exists_vertexWeights`);
  2. $n_0 = 0$ (disjoint variable blocks: `hyperbox_disjoint_convexHull_boundedGraph_sum_eq`);
  3. $n_0 = 1$ (a single shared scalar interval $P_0 = [l_0, u_0] \subseteq \mathbb{R}$:
     `hyperbox_singleShared_convexHull_boundedGraph_sum_eq`);
  4. **Coordinate-disjoint hypercubes**, where $P_0 = \prod_j [l_{0,j}, u_{0,j}]$ and each
     $\omega_j$ depends only on its private block $P_j$ and its designated scalar coordinate
     $x_{0,j} \in [l_{0,j}, u_{0,j}]$ (`hyperbox_coordDisjoint_convexEnvelopeOf_sum_eq`,
     `hyperbox_coordDisjoint_convexHull_boundedGraph_sum_eq`).

---

### 3. Section 3.4 (`main.tex` line 956): Monomial Additivity of `p₃` and `p₄`

- **Source location**: `arXiv:2604.00664v2`, Section 3.4, concluding paragraph following
  Proposition 4 (`main.tex`, lines 955–957).
- **Note**: Line 956 states that *"constraints (9),
  (13), (10), and
  (12) all satisfy the conditions of Proposition 4"* and concludes that
  the convex hull of each multilinear function decomposes into the monomial convex hulls. While
  this holds for each individual bilinear split equation $q^1_3, q^2_3$
  (Eq. (13)) and $q^4_1, q^4_2$ (Eq. (12)) because
  their monomials are pairwise variable-disjoint (`threeCycleSplitSin_*`, `threeCycleSplitCos_*`,
  `fourCycleSplitSin_*`, `fourCycleSplitCos_*`), the degree-3 and degree-4 cycle polynomials
  $p_3$ (Eq. (9), 5 trilinear monomials in 9 variables) and $p_4$
  (Eq. (10), 9 quadrilinear monomials in 12 variables) share variables
  across multiple subsets of monomials and fail Proposition 4 on $[0, 1]^9$ and $[0, 1]^{12}$.
- **Counterexamples in Lean** (`Papers/arxiv_2604_00664/MultilinearDual.lean`):
  - `threeCyclePoly_convexEnvelope_ne_sum_monomials` and
    `threeCyclePoly_boundedGraph_not_sum_monomials`: on $[0, 1]^9$ at
    $c_{11}=c_{22}=c_{33}=0$, $c_{12}=s_{12}=1$, $c_{23}=c_{31}=s_{23}=s_{31}=1/2$, the
    individual monomial convex hulls attain $(0, -1/2, -1/2, -1/2, 0)$ with sum $-3/2$, whereas
    $-(s_{23} + s_{31} + c_{11}) \le p_3$ holds on all of $[0, 1]^9$ and gives $-1 > -3/2$ at the
    test point.
  - `fourCyclePoly_convexEnvelope_ne_sum_monomials` and
    `fourCyclePoly_boundedGraph_not_sum_monomials`: on $[0, 1]^{12}$ at
    $c_{11}=c_{22}=c_{33}=c_{44}=s_{34}=0$, $c_{12}=c_{34}=s_{12}=1$,
    $c_{23}=c_{41}=s_{23}=s_{41}=1/2$, the individual monomial convex hulls attain
    $(0, -1/2, 0, 0, -1/2, -1/2, 0, 0, 0)$ with sum $-3/2$, whereas
    $-(s_{23} + s_{41} + 2 s_{34} + c_{11}) \le p_4$ holds on all of $[0, 1]^{12}$ and evaluates
    to $-1 > -3/2$.

---

### 4. Section 3.5 (`main.tex` line 1145): Joint 3-Cycle Split Interaction Graph Is Not a Tree

- **Source location**: `arXiv:2604.00664v2`, Section 3.5, paragraph following
  Proposition 6 (`main.tex`, line 1145).
- **Note**: Line 1145 states that *"the graph associated with the bilinear terms of the
  cycle constraint formulation (13) is indeed a tree, and therefore
  Proposition 6 applies."* Each *single* split equation $q^1_3 = 0$ or $q^2_3 = 0$ (and likewise
  $q^4_1 = 0$ or $q^4_2 = 0$) induces a vertex-disjoint matching (`threeCycleSplitSinGraph`,
  `threeCycleSplitCosGraph`, `fourCycleSplitSinGraph`, `fourCycleSplitCosGraph`), which is an
  acyclic forest (so Proposition 6 extends via `forest_bilinearHull_eq_mccormick`). However, the
  *joint* bilinear interaction graph of the two-equation system (13)
  over $(s_{12}, c_{12}, c_{33}, c_{23}, c_{31}, s_{23}, s_{31})$ is the disjoint union of a path
  $P_3$ ($s_{12}\text{–}c_{33}\text{–}c_{12}$) and a 4-cycle $C_4$
  ($c_{23}\text{–}c_{31}\text{–}s_{23}\text{–}s_{31}\text{–}c_{23}$), which is neither
  connected nor acyclic and incurs a strict McCormick relaxation gap.
- **Counterexamples in Lean** (`Papers/arxiv_2604_00664/BilinearTightening.lean`):
  - `not_connected_threeCycleJointGraph`, `not_isAcyclic_threeCycleJointGraph`, and
    `not_isTree_threeCycleJointGraph` show that `threeCycleJointGraph` is disconnected, contains
    a 4-cycle, and is not a tree (and similarly for `fourCycleJointGraph` on two disjoint 4-cycles).
  - `convexHull_threeCycleJointGraph_ssubset_mccormick` (and
    `convexHull_fourCycleJointGraph_ssubset_mccormick`) proves that on every strict hyperbox
    $l < u$, the pairwise McCormick relaxation strictly contains the convex hull of the joint
    bilinear multigraph (`convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u) ⊂
    mccormickGraphSet threeCycleJointGraph l u`).
  - `threeCycleSplitMcCormickRelaxation_gap` strengthens this to the constrained ACOPF relaxation:
    on the strict box $s \in [-1, 1]$, $c_{ij} \in [0, 1]$, $c_{33} \in [1/2, 3/2]$, there is an
    explicit McCormick-feasible point satisfying both $q^1_3 = 0$ and $q^2_3 = 0$ that lies strictly
    outside `convexHull ℝ (bilinearMultigraph threeCycleJointGraph l u)`, and hence strictly
    outside the convex hull of the joint $q^1_3 = 0 \wedge q^2_3 = 0$ bilinear slice.

## Source & Attribution

- **Title**: *Theoretical Perspectives on Jabr-Type Convex Relaxations for AC Optimal Power Flow*
- **Author(s)**: Gabor Riccardi, Ambrogio Maria Bernardelli, Stefano Gualandi
- **Copyright**: Copyright © 2026 Gabor Riccardi, Ambrogio Maria Bernardelli, Stefano Gualandi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.00664 (`arXiv:2604.00664`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `main.tex` (`arXiv:2604.00664v2`, lines 1–1435,
  stopping at `\end{document}`). All compiled mathematical formulations, constructions, lemmas,
  propositions, observations, theorems, and figure decompositions in Sections 2–3 are formalized
  under standard Lean axioms, with zero additional axioms or `sorry`s.
- **Excluded non-compiled / survey / benchmark material**: `%`-commented draft sections in
  `main.tex` (including commented-out Appendix lines 1175–1434 and commented remarks/plots in lines
  839–871 and 1148–1156) are excluded from the compiled document, and Tables 1–2
  are literature/benchmark
  summaries rather than mathematical claims.
- **Angle-difference bounds (`(1h)` vs. `(3j)–(3k)`)**: `ACOPFNetwork` carries independent lower
  and upper line phase-angle difference bounds `thetaMin`, `thetaMax` for Polar ACOPF Eq. `(1h)`
  alongside the symmetric Jabr tangent-wedge angle bound `eta` (`0 ≤ eta < π / 2`) in
  `(3j)–(3k)`. Relaxation lifting (`IsPolarACOPFFeasible*.isJabrEqFeasible`,
  `IsPolarACOPFFeasible.isJabrSOCPFeasible`, `IsPolarACOPFFeasible*.isJabrCycleEqFeasible`)
  assumes `[-eta, eta] ⊇ [thetaMin, thetaMax]`, polar feasibility recovery
  (`isAcyclic_jabrEq_exact`, `isTree_jabrEq_exact`, `exists_polar*`,
  `isJabrCycleBasisEqFeasible_exact`) assumes `[thetaMin, thetaMax] ⊇ [-eta, eta]`, and
  bidirectional global optimality exactness (`*_isMinOn_exact`) assumes symmetric bounds
  `thetaMin = -eta` and `thetaMax = eta`.
- **Statement discrepancies and repairs**: Four compiled statement discrepancies in
  `arXiv:2604.00664v2` (Observation 3's lower summation index `k = 1`, Proposition 4's multi-dimensional
  hypercube generalization, Section 3.4's claim on `p₃`/`p₄`, and Section 3.5's claim on the joint
  3-cycle split interaction graph) are shown not to hold as stated via counterexample on genuine carriers and
  paired with sharp amended theorems; see `## Formalization Notes`.

## Module Map

Root re-export umbrella: `Papers.arxiv_2604_00664` (`Papers/arxiv_2604_00664.lean`).
All paper-specific declarations live inside `namespace Papers.arxiv_2604_00664`:

1. `Papers.arxiv_2604_00664.JabrRelaxation` (`Papers/arxiv_2604_00664/JabrRelaxation.lean`):
   `ACOPFNetwork` (over `SimpleGraph B` with Eq. `(1h)` `thetaMin`/`thetaMax` and `(3j)–(3k)`
   `eta`), nodal admittance diagonals (`nodalConductance`, `nodalSusceptance`), polar ACOPF
   formulation (`IsPolarACOPFFeasible`, `IsPolarACOPFFeasibleModTwoPi`), Jabr equality relaxation
   (`JabrState`, `IsJabrEqFeasible`), and exact relaxation lifting
   (`IsPolarACOPFFeasible.isJabrEqFeasible`, `IsPolarACOPFFeasibleModTwoPi.isJabrEqFeasible`).
2. `Papers.arxiv_2604_00664.JabrExactness` (`Papers/arxiv_2604_00664/JabrExactness.lean`):
   Walk angle sums (`walkAngleSum`), multisource radial exactness on forests and trees
   (Proposition 1: `isAcyclic_jabrEq_exact`, `isTree_jabrEq_exact`, `isAcyclic_jabrEq_isMinOn_exact`,
   `isTree_jabrEq_isMinOn_exact`), meshed cycle-consistency characterization
   (`exists_polarModTwoPi_iff_forall_isCycle_walkAngleSum_eq_zero`), and spanning-tree fundamental
   cycle-basis sufficiency (`exists_polarModTwoPi_iff_forall_fundamentalCycle_walkAngleSum_eq_zero`,
   using `SimpleGraph.fundamentalCycle`), with explicit `[thetaMin, thetaMax]` vs. `[-eta, eta]`
   angle-bound hypotheses.
3. `Papers.arxiv_2604_00664.JabrConic` (`Papers/arxiv_2604_00664/JabrConic.lean`):
   Jabr–SOCP relaxation (`IsJabrSOCPFeasible`), equivalence with `ProperCone.rotatedSecondOrderCone`
   and `ProperCone.secondOrderCone` (`mem_rotatedSecondOrderCone_jabrBranchRotatedVec_iff`,
   `mem_secondOrderCone_jabrBranchLorentzVec_iff`, `thermal_limit_iff_mem_secondOrderCone`),
   convexity (`convex_jabrSOCPFeasible`, `convexOn_jabrObjective`), concrete 2-bus radial polar and
   strict SOCP witnesses, and a 3-bus meshed `K₃` witness showing non-exactness of Jabr equality
   (`not_exists_polar_for_threeCycleJabrWitness`).
4. `Papers.arxiv_2604_00664.CycleConstraints` (`Papers/arxiv_2604_00664/CycleConstraints.lean`):
   Generalized sum-to-product identities (Proposition 2: `sin_sum_eq_sum_powersetCard`,
   `cos_sum_eq_sum_powersetCard`), repaired general cycle polynomial `cycleCosPoly` (`k = 0`),
   exact modulo-`2π` and bounded-angle cycle characterizations
   (`cycleCosPoly_eq_prod_sq_iff_sum_coe_eq_zero`,
   `cycleCosPoly_three_eq_prod_sq_iff_sum_eq_zero`, `cycleCosPoly_four_eq_prod_sq_iff_sum_eq_zero`),
   and counterexamples to the literal `k = 1` equation (`literalCycleCosPoly_three_zero_angles_ne`,
   `exists_threeCycle_literalCycleCosPoly_not_zero_mod_twoPi`).
5. `Papers.arxiv_2604_00664.CycleDecomposition` (`Papers/arxiv_2604_00664/CycleDecomposition.lean`):
   Chordal decomposition of arbitrary simple cycles into 3- and 4-cycles using 1-arc/2-path
   partitions (`IsSimpleCyclePartition`, `exists_isSimpleCyclePartition_fin`,
   `cycleAngleSum_eq_zero_iff_exists_antisymm_chords`, Figure 1 12-cycle `fig1Partition`),
   explicit `threeCyclePoly` and `fourCyclePoly`, split trigonometric systems, and sum-of-squares
   equivalences (`threeCycleSplit_eq_zero_iff_threeCyclePoly_eq_zero`,
   `fourCycleSplit_eq_zero_iff_fourCyclePoly_eq_zero`).
6. `Papers.arxiv_2604_00664.MultilinearDual` (`Papers/arxiv_2604_00664/MultilinearDual.lean`):
   Dual corner-weight representations (`mem_convexHull_boundedGraph_multilinEval_iff_hasMultilinCornerWeights`),
   strict zero-slice vs. graph-hull inclusion (`exists_zeroSlice_ssubset_convexHull_boundedGraph`),
   Rikun's theorem (`rikun_simplex_convexEnvelope_sum`, `rikun_simplex_polytope_boundedGraph_hull`),
   Proposition 4 repairs (simplex, `n₀ = 0`, `n₀ = 1`, coordinate-disjoint hypercubes) alongside
   `exists_hypercube_prop4_counterexample`, positive decompositions of `q¹₃, q²₃, q⁴₁, q⁴₂`, and
   counterexamples for `threeCyclePoly` and `fourCyclePoly`.
7. `Papers.arxiv_2604_00664.BilinearTightening` (`Papers/arxiv_2604_00664/BilinearTightening.lean`):
   Proposition 6 tree and forest bilinear convex-hull exactness (`tree_bilinearHull_eq_mccormick`,
   `forest_bilinearHull_eq_mccormick`, `tree_mccormick_iff_hasVertexWeights`), single-equation
   acyclic matching graphs vs. joint 3- and 4-cycle interaction graphs (`threeCycleJointGraph`,
   `fourCycleJointGraph`, `convexHull_threeCycleJointGraph_ssubset_mccormick`,
   `threeCycleSplitMcCormickRelaxation_gap`), and the end-to-end cycle-basis tightened ACOPF
   hierarchy (`IsJabrCycleBasisEqFeasible`, `isJabrCycleBasisEqFeasible_exact`,
   `isJabrCycleBasisEqFeasible_isMinOn_exact`, `threeCycleJabrWitness_violates_cyclePoly`).

### Reusable `PaperLib` Foundations

Paper-independent convex-envelope, McCormick, conic, and graph cycle-basis theorems reside in
`PaperLib/`:

- `PaperLib.Analysis.Convex.RikunEnvelope` (`PaperLib/Analysis/Convex/RikunEnvelope.lean`):
  concave envelopes, bounded-graph vertical fiber characterizations, simplex barycentric
  uniqueness, Rikun's theorem, interval/product specializations, and unit-square sharpness.
- `PaperLib.Optimization.NonlinearProgramming.McCormickEnvelope`
  (`PaperLib/Optimization/NonlinearProgramming/McCormickEnvelope.lean`): single-product
  McCormick convex hull TFAE and graphical bilinear multigraph extremal representations.
- `PaperLib.Optimization.NonlinearProgramming.BilinearTree`
  (`PaperLib/Optimization/NonlinearProgramming/BilinearTree.lean`): forest and tree McCormick
  exactness, induced-subgraph inheritance, and explicit four-cycle strict separation on every
  strict hyperbox.
- `PaperLib.Optimization.Conic.SecondOrderCone` and
  `PaperLib.Combinatorics.SimpleGraph.CoTreeBridge` (existing `PaperLib` modules).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2604_00664`
- `lake exe axioms --module Papers.arxiv_2604_00664`
