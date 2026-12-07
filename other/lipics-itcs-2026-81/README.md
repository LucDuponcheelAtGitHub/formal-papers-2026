# Supercritical Tradeoff Between Size and Depth for Resolution over Parities

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2026.81`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `lipics-itcs-2026-81` (*Supercritical Tradeoff Between Size and Depth for Resolution over Parities* by Dmitry Itsykson and Alexander Knop, ITCS 2026), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.lipics_itcs_2026_81`.

## Source & Attribution

- **Title**: *Supercritical Tradeoff Between Size and Depth for Resolution over Parities*
- **Author(s)**: Dmitry Itsykson, Alexander Knop
- **Copyright**: Copyright © Dmitry Itsykson, Alexander Knop (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-81`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All modules live under [`Papers/lipics_itcs_2026_81/`](Papers/lipics_itcs_2026_81/):

- [`ResXor.lean`](Papers/lipics_itcs_2026_81/ResXor.lean): DAG Resolution proofs (`ResProof`) bridged to `Cslib.Logic.PL.CNF.IsProof` (`CslibFrontier.Logics.Propositional.Resolution.Proof`), $\mathbb{F}_2$-linear forms and linear clauses, DAG `Res(⊕)` refutations (`ResXorProof`), Remark 5 embedding (`ResProof.toResXor_isRefutation`, `ResProof.toResXor_depth`), and `DepthResXorRefutable`.
- [`LiftedCNF.lean`](Papers/lipics_itcs_2026_81/LiftedCNF.lean): Lifted CNFs `cnfLift` (`allBoolTuples`, `clauseLift`, `cnfLift`, `liftAssign`) and Lemma 6 (`lemma6_lifted_resolution`).
- [`SubspaceTransversal.lean`](Papers/lipics_itcs_2026_81/SubspaceTransversal.lean): Rado's transversal theorem (`isSubspaceCoverable_iff_rado`) and matroid augmentation property (`IsSubspaceCoverable.augment`) for finite-dimensional subspaces over a division ring.
- [`Closure.lean`](Papers/lipics_itcs_2026_81/Closure.lean): Safe block coordinates (`IsSafe`), union property (`lemma7_isSafe_union`), minimal closure (`lemma7_closure_unique`), monotonicity (`lemma8_closure_mono`), and span rank characterization (`lemma8_closure_span`).
- [`AmortizedClosure.lean`](Papers/lipics_itcs_2026_81/AmortizedClosure.lean): Block coverability (`IsCoverable`), Rado/augmentation bridges (`isCoverable_iff_rado`, `IsCoverable.augment`), amortized closure (`amortizedClosure`), cardinality/containment bounds (`lemma9_amortizedClosure_card_le`, `lemma10_closure_subset_amortized`, `lemma8_closure_card_le`), and amortized step bound (`lemma11_amortizedClosure_card_le`).
- [`Stifling.lean`](Papers/lipics_itcs_2026_81/Stifling.lean): Affine solution probability (`lemma12_solution_prob_le`), extension of non-pivot coordinates (`exists_solution_extending_nonpivots`), $k$-stifling gadgets (`IsKStifling`), `maj5_is_two_stifling`, and satisfiability lifting (`lemma13_satisfiable_lift`).
- [`BussThapen.lean`](Papers/lipics_itcs_2026_81/BussThapen.lean): Relativized Buss–Thapen formulas (`bussThapenFormula`), width/size bounds, and explicit low-width polynomial-size Resolution refutations (Theorem 14).
- [`BussThapenLower.lean`](Papers/lipics_itcs_2026_81/BussThapenLower.lean): Width–depth tradeoff lower bound for Buss–Thapen formulas (`bussThapen_depth_ge_of_width_lt`) and the scaled parameter family (`corollary15_family`).
- [`Games.lean`](Papers/lipics_itcs_2026_81/Games.lean): Proper sets (`ProperSet`), Prover–Adversary width game (`remark16_adversary_of_not_refutableInWidth`, `remark16_not_refutableInWidth_of_adversary`), Delayer advantage tree-size bound (`remark17_tree_size_ge_of_delayer_advantage`), parity-lifted proper sets (`proposition18_parityLiftProper`), and parity-lifted Delayer replay (`lemma19_parity_lift_delayer`).
- [`WidthDepthGames.lean`](Papers/lipics_itcs_2026_81/WidthDepthGames.lean): Width–depth proper sets (`IsWinningStrategy`), completeness (`theorem20_winning_strategy_of_not_refutable`), adversary construction (`proposition21_adversary_of_winning_strategy`), game distance (`gameDistance`), and Proposition 23 (`proposition23_part1`, `proposition23_part2`).
- [`AffineStifling.lean`](Papers/lipics_itcs_2026_81/AffineStifling.lean): Linear play state invariants (`linearPlayState_*`, `gameDistance_le_of_linearPlayState`) and affine stifling coin-counting bounds (`affine_blackCoins_count`).
- [`WalkStepBound.lean`](Papers/lipics_itcs_2026_81/WalkStepBound.lean): Weighted paths and root-to-node walk correctness (`walkResult_eval_false`, `walkResult_not_axiom_of_proper`) together with the solution-fiber step bound (`solFiber_step_bound`).
- [`RandomWalk.lean`](Papers/lipics_itcs_2026_81/RandomWalk.lean): Main random-walk theorem (`theorem24_random_walk_nat`, `theorem24_random_walk`) proving exponential probability bounds on game distance vs. walk steps.
- [`Tradeoff.lean`](Papers/lipics_itcs_2026_81/Tradeoff.lean):
  - `claim26_clause_count`: Large-clause counting bound in a `Res(⊕)` refutation.
  - `theorem25_tradeoff` (Theorem 1): Size `≥ 2^w` or depth `≥ w s^2 / (4ℓ)` tradeoff for `(ψ ∘ ⊕_s) ∘ g`.
  - `theorem27_bussThapen_lifted` (Theorem 2 / Theorem 27): Explicit `(20 K L^2)`-CNF formula over `5 K n log n` variables lifted by `⊕_{K log n} ∘ Maj₅` (`L = Nat.log 2 n + 1`) with Resolution size `n^{98 K log n}`, Resolution width `35 K L^2`, and `Res(⊕)` size–depth lower bound.
  - `corollary28_depth_supercritical_separation` (Corollary 3): For every `δ > 0`, `Depth-(m^{4/3} / log^{4/3 + δ} m) Res(⊕)` does not p-simulate Resolution.
  - `theorem29_general_width_tradeoff` (Theorem 4): General width-to-size/depth tradeoff lifting any `c₀`-CNF of Resolution width `> w` via `⊕_K ∘ Maj₅`.
  - `theorem27_nonvacuity_witness`: Concrete joint non-vacuity witness for `theorem27_bussThapen_lifted` at `K = 2, n = 2^20`.

## Upstream Reuse & Staged CslibFrontier Candidates

- **Upstream reuse**:
  - `CslibFrontier.Logics.Propositional.Resolution.Proof` and `CslibFrontier.Logics.Propositional.CNF.Eval` (`Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `CNF.eval`, `CNF.IsProof`).
  - Mathlib linear algebra, rank/finrank, finite sets, and real logarithm/power APIs.
- **Staged upstream `CslibFrontier` candidate**:
  - Staged standalone module `CslibFrontier/Foundations/LinearAlgebra/SubspaceTransversal.lean` (exported declarations: `CslibFrontier.IsSubspaceCoverable`, `CslibFrontier.IsSubspaceCoverable.mono`, `CslibFrontier.IsSubspaceCoverable.rado_necessary`, `CslibFrontier.isSubspaceCoverable_iff_rado`, `CslibFrontier.IsSubspaceCoverable.augment`), providing Rado's transversal condition and matroid augmentation for finite-dimensional subspaces over any division ring.

## Formalization Notes

1. **Theorem 14 clause count and refutation width (`BussThapen.lean`)**: In Theorem 14 of `lipics-itcs-2026-81`, the paper writes the clause-count bound as $c + (d^c - 1) b c^2 + b \le d^c b^2 c$, refutation size $O(d^c b^2 c)$, and refutation width $c + \log b + 1$. Because the Buss–Thapen transition clauses enumerate all pairs $(r, r') \in [b]^2$ and $c$ counter coordinates, the exact clause count is $c + (d^c - 1) b^2 c + b \le d^c b^2 c$ (`bussThapenFormula_length_eq`, `bussThapenFormula_length_le`), with refutation size at most $3 d^c b^2 c$ and intermediate refutation width at most $2c + k - 1$ (`bussThapen_refutable`, where $b = 2^k$, still $O(c + \log b)$ and sufficient for Corollary 15). The helper `Papers.lipics_itcs_2026_81.theorem14_literal_ineq_counterexample` checks the exact clause-count discrepancy at `k = 4, b = 16, c = 2, d = 2` (`1554 > d^c * b * c^2`, while `1554 ≤ d^c * b^2 * c`) and for the width bound simply checks the arithmetic comparison `3 + 4 + 1 < 2 * 3 + 4 - 1` (`8 < 9`). All downstream applications hold unconditionally with these bounds.
2. **Exact logarithm rounding parameter `L = Nat.log 2 n + 1` (`BussThapenLower.lean`, `Tradeoff.lean`)**: Defining `L := Nat.log 2 n + 1` ensures $2^{L-1} \le n < 2^L$ uniformly for all $n \ge 2$ without needing `n` to be a power of `2` or `Nat.log 2 n > 0` edge exclusions in `corollary15_family` and `theorem27_bussThapen_lifted`.
3. **Game distance formulation in Claim 26 / Theorem 25 (`Tradeoff.lean`)**: In `claim26_clause_count`, the distance condition for $S_{t-r}(C_0)$ is relaxed from the paper's $\Delta(\rho_0, \rho) \le t - r$ to $\Delta(\rho_0, \rho) \le t$. This matches `theorem24_random_walk_nat`, which when run for $t - r$ steps establishes `gameDistance ≤ t - assignCard ρ₀ ≤ t`, whereas `proposition23_part2` takes `gameDistance ≤ h - w` as a hypothesis to conclude `IsWinningFrom`.
4. **General width-tradeoff lifting size factor `2^{6 K c₀}` (`Tradeoff.lean`)**: Because each base clause in `ψ.map List.dedup` has at most `c₀` distinct literals, lifting by `⊕_K` produces clauses of length `≤ c₀ * K`, and lifting again by `maj5` produces `(5 K c₀)`-clauses of total formula count `≤ ψ.length * 2^{6 K c₀}` while preserving Resolution size/width upper bounds `(S, u)` up to `(S * 2^{6(u+1)K + 7}, 5(u+1)K + 5)` (`theorem29_general_width_tradeoff`).
5. **Atserias–Dalmau width side condition in Remark 16 (`Games.lean`)**: In the forward direction `remark16_adversary_of_not_refutableInWidth`, we include the standard Atserias–Dalmau side condition `hclause : ∀ c ∈ φ, c.width ≠ w`. Without this hypothesis, a formula containing a clause of exact width `w` (for example `φ = [[x], [¬x]]` at `w = 1`) has no width-`w` refutation in the strict sense of never exceeding width `w` while also admitting no proper adversary set of size `≤ w`.
