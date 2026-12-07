# Tighter Relaxations for MAP-MRF Optimization via Singleton Arc Consistency

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *Tighter relaxations for MAP-MRF optimization
via Singleton Arc Consistency* (`arXiv:2605.13392v1`) by Asaf Lev-Ran, Pavel Arkhipov, and Vladimir
Kolmogorov.

All definitions, propositions, theorems, corollaries, and the abstract `FindTriplets` algorithm in
Sections 1–5 and Appendices A–B are formalized and proved under standard Lean axioms with zero
`sorry`s. One clarified hypothesis for Theorem 4 (together with a compiling 5-vertex counterexample
to the unguarded statement and two sharp repairs) is documented in `## Formalization Notes` below.
Section 6 and Appendix C report empirical C++ benchmark plots and tables rather than mathematical
theorems and are outside the scope of formalization.

## Source & Attribution

- **Title**: *Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency*
- **Author(s)**: Asaf Lev-Ran, Pavel Arkhipov, Vladimir Kolmogorov
- **Copyright**: Copyright © 2026 Asaf Lev-Ran, Pavel Arkhipov, Vladimir Kolmogorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13392 (`arXiv:2605.13392v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2605_13392` across the modules in
`Papers/arxiv_2605_13392/`:

- `Papers/arxiv_2605_13392/Defs.lean`: MAP-MRF objectives (`objective`), Hasse factor DAGs
  (`FactorDAG`, `hasseDAG`, `graphDAG`), local polytope (`LocalPolytope`, `lpObjective`),
  reparameterizations (`reparam`, `reparamDelta`, `elemMessage`), dual bound (`dualBound`),
  CSP instances (`CSPInstance`), `J`-arc consistency and `J`-consistency (`IsJArcConsistent`,
  `IsJConsistent`), `CSP_ε(θ)` (`cspEps`, `cspEpsLeTwo`), arc consistency (`IsArcConsistent`),
  and singleton arc consistency (`IsSingletonArcConsistent`).
- `Papers/arxiv_2605_13392/Consistency.lean`: Proposition 2(a) (`prop_cspZero_satisfiable`,
  `prop_cspZero_dualBound_eq_min`), Proposition 2(b) (`prop_cspZero_jConsistent_iff_localMax`,
  `prop_cspZero_jConsistent_iff_edgeLocalMax`), maximal `J`-arc-consistent and AC closures
  (`jacClosure`, `acClosure`), and `ε`-preserving reparameterization lemmas.
- `Papers/arxiv_2605_13392/Tightening.lean`: triplet closure (`tripletClosure`), zero-extended
  costs (`extendCost`), triplet reparameterization moves (`tripletMove`), AC deletion sequences
  (`ACDeletionSeq`, `sacTriplets`, `extendedDAG`), and Theorem 3 (`th_strict_tightening_exact`,
  `th_strict_tightening`).
- `Papers/arxiv_2605_13392/BranchingGraph.lean`: deletion digraph (`deletionDigraph`), node
  contractions (`ContractionStep`, `ValidContractionSeq`, `ContractionGraph`), and recursive
  branching factor (`branchingFactor`, `maxBranchingFactor`).
- `Papers/arxiv_2605_13392/Branching.lean`: Theorem 4 under initial arc consistency
  (`th_tightening_group_branching`) and under unary activity
  (`th_tightening_group_branching_of_unary_active`), and unconditional Corollary 5 (`cor_cycle`).
- `Papers/arxiv_2605_13392/Algorithm.lean`: equivalence between AC inconsistency and AC deletion
  sequences (`nonempty_acDeletionSeq_iff`), convex combination of per-label tightenings
  (`sac_node_tightening`, `sac_strict_bound_increase`), and Algorithm 1 (`findTriplets`,
  `IsValidSACOrder`, `exists_isValidSACOrder`).
- `Papers/arxiv_2605_13392/FrustratedCycles.lean`: label bipartitions (`LabelBipartition`,
  `singletonBipartition`), signed weights (`signedWeight`), signed graph (`signedGraph`),
  frustrated cycles (`FrustratedCycle`), labeling obstruction
  (`frustratedCycle_labeling_obstruction`), and Theorem 6 (`th_frustrated_cycle_sac`,
  `th_frustrated_cycle_sac_with_ac`).
- `Papers/arxiv_2605_13392/Witnesses.lean`: counterexample for unguarded Theorem 4
  (`th_tightening_group_branching_counterexample`), converse-failure witness for Theorem 6
  (`th_frustrated_cycle_converse_counterexample`), and non-vacuity witnesses (`witness_prop2`,
  `witness_th3_cor5_th6`, `witness_th4_branching2`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2605_13392` | Notes |
| :--- | :--- | :--- |
| MAP-MRF objective, LP relaxation, reparameterizations, dual bound (Sec. 2.1, `main.tex:206-281`) | `objective`, `FactorDAG`, `hasseDAG`, `LocalPolytope`, `lpObjective`, `reparam`, `dualBound`, `objective_reparam`, `lpObjective_reparam`, `dualBound_reparam_le_lpObjective` | Exact factor-DAG formulation |
| Frustrated cycles & labeling obstruction (Sec. 2.2, `main.tex:295-315`) | `LabelBipartition`, `signedWeight`, `signedGraph`, `FrustratedCycle`, `frustratedCycle_labeling_obstruction` | Arbitrary nonempty bipartitions |
| Definition 1: `J`-arc-consistent & `J`-consistent CSP (Sec. 2.3, `main.tex:333-338`) | `CSPInstance`, `IsJArcConsistent`, `IsJConsistent`, `cspEps` | Exact match |
| Proposition 2(a): satisfiable `CSP_0(θ)` implies `Φ(θ) = min f[θ]` (Sec. 2.3, `main.tex:344-346`) | `prop_cspZero_satisfiable`, `prop_cspZero_dualBound_eq_min` | Exact match |
| Proposition 2(b): `J`-consistent `CSP_0(θ)` iff local max of block-coordinate ascent (Sec. 2.3, `main.tex:347-349`) | `BlockAscentStep`, `EdgeAscentStep`, `prop_cspZero_jConsistent_iff_localMax`, `prop_cspZero_jConsistent_iff_edgeLocalMax` | Both star-block and single-edge ascent |
| 2-CSPs, AC closure, and SAC (Sec. 2.4, `main.tex:351-381`) | `IsKCSP`, `cspEpsLeTwo`, `IsArcConsistent`, `acClosure`, `fixLabel`, `IsSingletonArcConsistent`, `nonempty_acDeletionSeq_iff` | Exact match |
| Theorem 3: strict tightening via SAC triplets (Sec. 3 & App. A, `main.tex:394-397`) | `ACDeletionSeq`, `sacTriplets`, `extendedDAG`, `th_strict_tightening_exact`, `th_strict_tightening` | Unconditional (exact `2^{-(K-1)} ε` bound + strict form) |
| Deletion digraph `𝒢`, contraction DAG `𝒢'`, branching factor `B` (Sec. 3, `main.tex:406-412`) | `deletionDigraph`, `ContractionStep`, `ValidContractionSeq`, `ContractionGraph`, `branchingFactor`, `maxBranchingFactor` | Exact recursive definition on acyclic contractions |
| Theorem 4: competitive bound `ε / max_A B(A)` (Sec. 3 & App. A, `main.tex:413-416`) | `th_tightening_group_branching`, `th_tightening_group_branching_of_unary_active`, `th_tightening_group_branching_counterexample` | Clarified hypothesis; see Formalization Notes |
| Corollary 5: cycle deletion bound `ε` (Sec. 3 & App. A, `main.tex:419-422`) | `cor_cycle` | Proved unconditionally |
| Algorithm 1 (`FindTriplets`), Footnote 1, & per-node tightening (Sec. 4, `main.tex:430-465`) | `sacActiveLabels`, `sacAllActive`, `sacNodeTriplets`, `sacNodeTouchedPairs`, `IsValidSACOrder`, `exists_isValidSACOrder`, `findTriplets`, `sac_node_tightening`, `sac_strict_bound_increase` | Filters to 3-element triplets + Footnote 1 edge pruning |
| Theorem 6: frustrated cycle implies SAC strict bound increase (Sec. 5 & App. B, `main.tex:506-508`) | `frustratedCycle_acClosure_empty`, `th_frustrated_cycle_sac`, `th_frustrated_cycle_sac_with_ac` | Both raw `CSP_ε^{≤ 2}(θ)` and after Line-2 AC preprocessing |
| Remark: converse of Theorem 6 fails (Sec. 5, `main.tex:509-510`) | `th_frustrated_cycle_converse_counterexample` | Concrete 3-vertex binary witness |

## Formalization Notes

### Clarified hypothesis for Theorem 4 (`main.tex:413-416`, `arXiv:2605.13392v1`)

As stated in Section 3 (`main.tex:387-416`), Theorem 4 asserts that for any AC deletion sequence
`{a_i}_{i=1}^K` triggered by fixing `(r, s)` in `CSP_ε^{≤ 2}(θ)` and any valid contraction DAG
`𝒢' = (𝒱', ℰ')`, there exists a reparameterization `θ̄` on the triplet-extended relaxation `ℱ'`
satisfying `min_{x_α} θ̄_α(x_α) ≥ min_{x_α} θ_α(x_α)` for all `α ∈ ℱ'` and
`θ̄_r(s) ≥ θ_r(s) + ε / max_{A ∈ 𝒱'} B(A)`.

In the Appendix A proof (`main.tex:734-784`), when a label `c ∈ C ⊆ 𝒳_v` is deleted by a vertex
`u` along an incoming edge `(A, C) ∈ ℰ'`, every label `a ∈ 𝒳_u \ A` is assumed to form an
*inactive* pair `(a, c)` (so `θ_{uv}(a, c) > min θ_{uv} + ε`). However, if `CSP_ε^{≤ 2}(θ)` is
not initially arc-consistent, a label `a ∈ 𝒳_u` can already be excluded from `𝒴_u` due to a large
unary cost `θ_u(a) > min θ_u + ε` while still forming an *active* pair `(a, c)` with `θ_{uv}(a, c)
= min θ_{uv}`. In that situation `a` is never deleted during AC (hence `a ∉ A`), yet subtracting
`f_C` from `θ_{uv}(a, c)` is not available, and pushing from `θ_u(a)` can be split across multiple
outgoing branches of `u`.

- **Counterexample (`Papers.arxiv_2605_13392.th_tightening_group_branching_counterexample`)**:
  On a 5-vertex binary instance (`V = Fin 5`, `𝒳_v = Bool`, `ε = 1`) with edges
  `{1, 2}, {1, 3}, {2, 4}, {3, 4}`, unary cost `θ_1(false) = 3/2`, and pairwise costs `3/2` on
  `(true, false)` for `{1, 2}`, `{1, 3}`, `{2, 4}` and on `(true, true)` for `{3, 4}` (all other
  costs `0`), fixing `(r, s) = (0, false)` admits a valid 5-step AC deletion sequence whose
  uncontracted DAG `𝒢' = initNodes 5` satisfies `max_{A ∈ 𝒱'} B(A) = 1`. Nevertheless, a concrete
  fractional point in `LocalPolytope D'` achieves LP objective `3/4`, so weak LP duality implies
  that *every* factor-minimum-preserving reparameterization `θ̄` on `extendedDAG` satisfies
  `θ̄_0(false) ≤ θ_0(false) + 3/4 < θ_0(false) + 1`.
- **Repairs**:
  1. `Papers.arxiv_2605_13392.th_tightening_group_branching`: adds the initial arc consistency
     hypothesis `IsArcConsistent G (cspEps (graphFactors G) θ ε)` (which matches Line 2 of
     Algorithm 1, `main.tex:436`, where AC is run on `CSP_ε^{≤ 2}(θ)` before SAC probing). Under
     initial arc consistency, every pair `(a, c)` with `a ∉ 𝒴_u` can be handled cleanly without
     splitting unary cost across outgoing branches, and the exact bound
     `θ̄_r(s) ≥ θ_r(s) + ε / max_{A ∈ 𝒱'} B(A)` holds.
  2. `Papers.arxiv_2605_13392.th_tightening_group_branching_of_unary_active`: proves the same
     exact bound under an alternative hypothesis (incomparable to initial arc consistency),
     namely that all labels are initially unary-active
     (`∀ v a, a ∈ unaryDomain (cspEps (graphFactors G) θ ε) v`).
- **Unaffected results**: Theorem 3 (`th_strict_tightening_exact`, `th_strict_tightening`) and
  Corollary 5 (`cor_cycle`) hold unconditionally without assuming initial arc consistency or unary
  activity (proved directly by routing unary-inactive slack with zero branching along a single
  cycle in Corollary 5, and with exponential decay in Theorem 3). Theorem 6
  (`th_frustrated_cycle_sac`, `th_frustrated_cycle_sac_with_ac`) depends only on Theorem 3 and
  therefore also holds unconditionally.

### Converse of Theorem 6 (`main.tex:509-510`)

The remark following Theorem 6 observes that SAC can find useful tightening triplets even when the
signed graph `𝒢` contains no frustrated cycles. This is formalized in
`Papers.arxiv_2605_13392.th_frustrated_cycle_converse_counterexample` on a 3-vertex binary
instance where the all-`true` labeling has zero cost on every edge (ruling out any frustrated cycle
for any choice of bipartitions), while SAC produces the triplet `{0, 1, 2}` and strictly increases
`θ_0(false)`.
