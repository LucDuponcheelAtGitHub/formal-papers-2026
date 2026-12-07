# Exact Recovery for Seeded Graph Matching (`arXiv:2602.06832`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching* (`arXiv:2602.06832`, 2026-02-09; compiled source `graph_matching.tex`). Each item below is accompanied by a compiling counterexample on genuine `SCSBM` carriers and a amended formulation in the Lean modules.

### 1. Seed-Set Stabilization (`def:plSBM`, Equivariance, Algorithms 1–4)

- **Source location**: `graph_matching.tex`, Section 2 (`def:plSBM` lines 111–168, `Equivariance` lines 187–199) and Section 3 (`alg:seeded_matching`–`alg:fw_linear_matching` lines 207–330).
- **Note**: In `def:plSBM`, $\pi^* : [n] \to [n]$ is sampled uniformly at random without requiring $\pi^*(R) = R$. When $\pi^*(R) \neq R$, the unrevealed image $[n] \setminus \pi^*(R)$ does not coincide with $U = [n] \setminus R$, so an unrevealed matching $\pi_{U}$ cannot be a bijection $U \to U$; the seed-alignment map $P_{\pi_R}$ sending $r \in R$ to $\pi_R(r)$ and $u \in U$ to $u$ fails to be a permutation; and no estimator extending $\pi_R$ on $R$ can be permutation-equivariant with respect to $\tau \in \Pi_{U}$ fixing $R$, since $\tau(\hat{\pi}(r)) = \tau(\pi_R(r)) \neq \pi_R(r) = \hat{\pi}(r)$ whenever $\pi_R(r) \in U$ is moved by $\tau$.
- **Formalized counterexamples & repair**:
  - [`ErrataEquivariance.lean`](Papers/arxiv_2602_06832/ErrataEquivariance.lean): `erratum1_unrevealed_target_mismatch`, `erratum1_naive_seedAlign_not_injective`, `erratum1_no_permEquivariant_extendsSeeds`, and `erratum1_algorithms_not_permEquivariant` exhibit an explicit balanced `SCSBM` instance on `Fin 4` with `R = {0, 1}` and `π = (0 2)(1 3)` where all four estimators fail permutation equivariance under `τ = (2 3)`.
  - [`Model.lean`](Papers/arxiv_2602_06832/Model.lean), [`GreedyMatching.lean`](Papers/arxiv_2602_06832/GreedyMatching.lean), and [`AlgorithmsRelaxed.lean`](Papers/arxiv_2602_06832/AlgorithmsRelaxed.lean) distinguish the domain `unrevealedSet R` (`V \ R`) from the codomain `unrevealedTarget R πR` (`V \ πR(R)`), while [`LowerBound.lean`](Papers/arxiv_2602_06832/LowerBound.lean) explicitly assumes `StabilizesSeeds R π` in `exactRecovery_lowerBound`.

### 2. Transposition Labeling on Hard-Isolated Vertices (`lem:transposition_invariance`, `th:lower_SBM`)

- **Source location**: `graph_matching.tex`, Section 4.1 (`lem:transposition_invariance` lines 478–551, `th:lower_SBM` lines 555–592).
- **Note**: For distinct $u, v \in U$ in the same community, the source defines $\tau$ as the transposition swapping $u$ and $v$ and states that $(A, B, \pi_R, \sigma_R) \stackrel{d}{=} (A, B^\tau, \pi_R, \sigma_R)$ conditioned on $\{u, v \in J\}$. Because $B$ is anonymized via $B(x, y) = B'((\pi^*)^{-1}(x), (\pi^*)^{-1}(y))$, the vertices in $B$ corresponding to $u, v \in U$ are $\pi^*(u)$ and $\pi^*(v)$, not $u$ and $v$. Swapping $u$ and $v$ directly in $B$ exchanges a row/column index in $U$ with an index that can lie outside $\{\pi^*(u), \pi^*(v)\}$ and violates the hard-isolation constraints defining $\{u, v \in J\}$.
- **Formalized counterexample & repair**:
  - [`ErrataEquivariance.lean`](Papers/arxiv_2602_06832/ErrataEquivariance.lean): `erratum2_transposition_invariance_counterexample` constructs a balanced `SCSBM` instance on `Fin 6` with `R = {0, 1}`, `π = (3 4)` (stabilizing `R`), and `u = 2, v = 4 ∈ U` in the same community, showing that `(graphA ω, graphB π ω)` and `(graphA ω, (graphB π ω).comap (Equiv.swap u v))` have different conditional laws given `{u ∈ J, v ∈ J}`.
  - [`LowerBound.lean`](Papers/arxiv_2602_06832/LowerBound.lean): `transposition_invariance_on_hardIsolated` and `exactRecovery_lowerBound` apply the transposition `Equiv.swap (π u) (π v)` on the anonymized graph `B`, matching the underlying involution `hardSwapOmega R u v` exchanging edges `{u, r}` and `{v, r}` for `r ∈ R`.

### 3. LP Objective Coefficient and Row-Replacement Infeasibility (`lem:lp_assignment_equivalence`, `th:lp_SBM`)

- **Source location**: `graph_matching.tex`, Section 4.2 (`lem:lp_assignment_equivalence` lines 760–811, `lem:unrevealed_concentration` lines 816–894, `th:lp_SBM` lines 970–1139).
- **Discrepancies**:
  1. **Cross-block factor `4` instead of `2`**: Summing $|(AD - DB)_{ij}|$ over all $(i, j) \in [n] \times [n]$ produces two off-diagonal blocks, $(U \times \pi_R(R))$ and $(R \times (V \setminus \pi_R(R)))$. By row- and column-stochasticity of $D$, *each* cross-block contributes $-2 \sum_{u \in U, v \in V \setminus \pi_R(R)} D_{uv} \mathrm{Score}(u, v)$, so the total linear score coefficient in $\|AD - DB\|_1$ is $4$ rather than $2$.
  2. **Row replacement `D^x` breaks column-stochasticity**: Replacing a single row $x \in U$ of a bistochastic matrix $D$ with row $x$ of $D^*$ produces a matrix $D^x$ that is generally not column-stochastic. For non-bistochastic matrices, the $(U \times R)$ block retains an uncancelled degree term $\sum_{v \in U} (D^x_{xv} - D_{xv}) \deg_{B, R}(v)$ and the $(R \times U)$ block is nonlinear in $D^x$, so $f(D) - f(D^x)$ does not simplify to $(\Psi(D^x) - \Psi(D)) + (\Phi(D) - \Phi(D^x))$ along intermediate row swaps.
- **Formalized counterexamples & repair**:
  - [`ErrataLPRelaxation.lean`](Papers/arxiv_2602_06832/ErrataLPRelaxation.lean): `erratum3_factor_four_vs_two` exhibits `D₁ = I` and `D₂ = P_{(1 2)}` on `Fin 3` (`R = {0}`, `A = B = {s(0, 1)}`) with `Φ(D₁) = Φ(D₂) = 0` and `lpMatchingObj A B D₂ - lpMatchingObj A B D₁ = 4 ≠ 2`; `erratum3_row_replacement_not_col_stochastic` and `erratum3_row_replacement_uncancelled_blocks` show that single-row replacement `D_row` does not preserve column-stochasticity or the cross-block cancellation.
  - [`LPRelaxation.lean`](Papers/arxiv_2602_06832/LPRelaxation.lean): `lpMatchingObj_eq_decomp` establishes the exact identity `lpMatchingObj A B D = lpConst A B R πR - 4 * ∑_{u, v} D u v * S(u, v) + lpUnrevealedBlockObj A B R πR D`, and `isLPMatchingOutput_exactRecovery` / `lpMatching_exactRecovery` compare any feasible `D` directly against the feasible permutation matrix `D*` via the simultaneous multi-row Lipschitz bound `lpUnrevealedBlockObj_sub_permMatrix_le`.

### 4. Boundary Endpoints `α ∈ {0, 1}` and Threshold Hypothesis (`lem:bad`, `lem:i_size`, `lem:j_size`)

- **Source location**: `graph_matching.tex`, Section 4.1 (`lem:bad` lines 359–368, `lem:i_size` line 395, `lem:j_size` line 431).
- **Discrepancies**:
  1. **Endpoint `α = 0` (`|U| = n`, `R = ∅`)**: When $\alpha = 0$ and $|U| = n$, the seed set $R$ is empty, so $\mathrm{Score}(u, v) = 0$ identically and $\mathbb{P}[\mathrm{Score}(u, \pi^*(u)) \le \varepsilon \log n] = 1$, which cannot be bounded by $n^{-\lambda s^2 + O(\varepsilon)}$ for small $\varepsilon > 0$ when $\lambda s^2 > 0$.
  2. **Endpoint `α = 1` (`|U| = 1`)**: Under `def:plSBM`, both $[n]$ and $R$ have equal numbers of vertices in each community, so $|U| = n - |R|$ is always an even integer and cannot satisfy $|U| / n^{1 - 1} \to 1$.
  3. **Threshold condition in `lem:i_size` and `lem:j_size`**: Both lemmas omit the sub-threshold hypothesis $\lambda s^2 < 1 - \alpha$; when $\lambda s^2 > 1 - \alpha$, $|I| = |J| = 0$ with probability $1 - o(1)$, whereas $n^{1 - \alpha - \lambda s^2 + o(1)} > 0$.
- **Formalized counterexamples & repair**:
  - [`ErrataThresholds.lean`](Papers/arxiv_2602_06832/ErrataThresholds.lean): `erratum4_alpha_zero_empty_seeds`, `erratum4_alpha_zero_no_decay`, `erratum4_alpha_one_even_unrevealed`, `erratum4_alpha_one_no_limit_one`, `erratum4_isolated_vanishes_above_threshold`, and `erratum4_concrete_isolated_vanishes` verify all three boundary and regime behaviors.
  - [`AlgorithmsRelaxed.lean`](Papers/arxiv_2602_06832/AlgorithmsRelaxed.lean), [`IsolatedSets.lean`](Papers/arxiv_2602_06832/IsolatedSets.lean), and [`HardIsolatedConcentration.lean`](Papers/arxiv_2602_06832/HardIsolatedConcentration.lean) restrict `IsAdmissibleSCBMSeq` to `α ∈ Set.Ioo (0 : ℝ) 1` and include `((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α` in `iSize_concentration` and `jSize_concentration`.

## Source & Attribution

- **Title**: *Exact recovery for seeded graph matching*
- **Author(s)**: Nicolas Fraiman, Michael Nisenzon
- **Copyright**: Copyright © 2026 Nicolas Fraiman, Michael Nisenzon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06832 (`arXiv:2602.06832v2`, 2026-02-09); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algorithms, concentration lemmas, information-theoretic impossibility lower bounds, and algorithmic exact-recovery upper bounds in Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching* (`arXiv:2602.06832`, compiled source `graph_matching.tex`, Sections 2–4), proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2602_06832`.

- **Scope & mathematical conventions**:
  - The formalization models the Seeded Correlated Stochastic Block Model (`SCSBM`) on arbitrary finite vertex types `V` (and balanced even sizes `n = 2 * m + 2` in asymptotic sequences `IsAdmissibleSCBMSeq`) with interior seed-exponent parameter `α ∈ (0, 1)` where `|U_n| / n^{1 - α} → 1`.
  - Section 5 (`Experiments and Discussion`, Tables 1–3 and empirical plots) reports numerical experiments rather than mathematical theorems and is outside the scope of formal proof.
  - Four minor statement discrepancies in `graph_matching.tex` (Sections 2–4) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map & Source Correspondence

- [`Papers/arxiv_2602_06832.lean`](Papers/arxiv_2602_06832/): umbrella module re-exporting all submodules below.
- [`Model.lean`](Papers/arxiv_2602_06832/Model.lean) (`graph_matching.tex`, Sections 2–3: `def:plSBM`, Exact Graph Matching, Equivariance, `alg:seeded_matching`):
  - `EdgeIndex`, `clampUnit`, `IsBalancedCommunities`, `IsBalancedSeeds`, `unrevealedSet`, `revealedTarget`, `unrevealedTarget`, `StabilizesSeeds`.
  - `edgeProb`, `SCBMOmega`, `scbmBaseMeasure`, `scbmModelMeasure`, `scbmObservedLaw`, `parentGraph`, `graphA`, `graphBPrime`, `graphB`, `iIndepFun_disjointBlocks_scbmBaseMeasure`.
  - `seedNeighborsA`, `seedNeighborsB`, `overlapScore`, `FixesSeeds`, `ExtendsSeeds`, `IsPermEquivariant`, `IsLabelEquivariant`, `IsEquivariant`.
  - `IsHungarianOutput`, `hungarianEstimator`, `isHungarianOutput_iff_max_score`, `exists_dualPotentials_isHungarianOutput`, `isHungarianOutput_permEquivariant`.
- [`GreedyMatching.lean`](Papers/arxiv_2602_06832/GreedyMatching.lean) (`graph_matching.tex`, Sections 3–4: `alg:greedy_matching`, `th:greedy_SBM` cycle step):
  - `IsGreedyOrder`, `greedyMatchPairs`, `greedyMatchingOfOrder`, `overlapScore_le_of_greedyMatchPairs_first`, `IsGreedyOutput`, `canonicalGreedyOrder`, `greedyEstimator`.
- [`AlgorithmsRelaxed.lean`](Papers/arxiv_2602_06832/AlgorithmsRelaxed.lean) (`graph_matching.tex`, Section 3: `alg:lp_matching`, `alg:fw_linear_matching`):
  - `IsSeedFixedDoublyStochastic`, `lpMatchingObj`, `IsLPFeasible`, `IsLPMatchingMinimizer`, `exists_isLPMatchingMinimizer`, `IsLPMatchingOutput`, `lpMatchingEstimator`.
  - `fwResidualRU`, `fwResidualUR`, `fwResidualUU`, `fwGradient`, `fwStep`, `fwIterate`, `isDoublyStochasticBlock_fwIterate`, `fwEstimator`.
  - `IsAdmissibleSCBMSeq`, `exists_admissibleSCBMSeq`, `exists_fin4_nonvacuity_witness`.
- [`ScoreConcentration.lean`](Papers/arxiv_2602_06832/ScoreConcentration.lean) (`graph_matching.tex`, Sections 4.1–4.2: `lem:bad`, `lem:score_gap_lp`):
  - `iIndepFun_falseScore_indicators`, `falseScore_upper_tail`, `iIndepFun_trueScore_indicators`, `trueScore_lower_tail_bennett`, `trueScore_lower_tail`, `IsOffTargetProbVec`, `scoreGapLP_pointwise`, `scoreGapLP_all`.
- [`DegreeConcentration.lean`](Papers/arxiv_2602_06832/DegreeConcentration.lean) (`graph_matching.tex`, Section 4.2: `th:lp_SBM` unrevealed-degree bound):
  - `unrevealedDegrees_bounded_whp`.
- [`IsolatedSets.lean`](Papers/arxiv_2602_06832/IsolatedSets.lean) & [`HardIsolatedConcentration.lean`](Papers/arxiv_2602_06832/HardIsolatedConcentration.lean) (`graph_matching.tex`, Section 4.1: Definition of `I` and `J`, `lem:i_size`, `lem:j_size`):
  - `isolatedIntersectSet`, `hardIsolatedSet`, `iSize_mean_concentration`, `iSize_concentration`, `jSize_concentration`, `exists_two_sameComm_hardIsolated_whp`.
- [`LowerBound.lean`](Papers/arxiv_2602_06832/LowerBound.lean) (`graph_matching.tex`, Section 4.1: `lem:transposition_invariance`, `th:lower_SBM`):
  - `swapEdge`, `hardSwapOmega`, `transposition_invariance_on_hardIsolated`, `exactRecovery_lowerBound`.
- [`UpperHungarianGreedy.lean`](Papers/arxiv_2602_06832/UpperHungarianGreedy.lean) (`graph_matching.tex`, Section 4.2: `th:upper_SBM`, `th:greedy_SBM`):
  - `strict_overlapScore_whp`, `eq_of_isHungarianOutput_of_strict_overlapScore`, `isHungarianOutput_exactRecovery`, `hungarian_exactRecovery`, `tendsto_hungarian_exactRecovery`.
  - `eq_of_isGreedyOutput_of_strict_overlapScore`, `isGreedyOutput_exactRecovery`, `greedy_exactRecovery`, `tendsto_greedy_exactRecovery`.
- [`LPRelaxation.lean`](Papers/arxiv_2602_06832/LPRelaxation.lean) (`graph_matching.tex`, Section 4.2: `lem:lp_assignment_equivalence`, `lem:unrevealed_concentration`, `th:lp_SBM`):
  - `lpUnrevealedBlockObj`, `lpConst`, `lpMatchingObj_eq_decomp`, `unrevealedDeg`, `lpRowReplace`, `lpUnrevealedBlockObj_rowReplace_le`, `unrevealed_concentration`, `lpUnrevealedBlockObj_sub_permMatrix_le`, `isLPMatchingOutput_exactRecovery`, `lpMatching_exactRecovery`.
- [`ErrataEquivariance.lean`](Papers/arxiv_2602_06832/ErrataEquivariance.lean), [`ErrataLPRelaxation.lean`](Papers/arxiv_2602_06832/ErrataLPRelaxation.lean), & [`ErrataThresholds.lean`](Papers/arxiv_2602_06832/ErrataThresholds.lean):
  - Compiling counterexamples on genuine `SCSBM` carriers for all four entries in `## Formalization Notes`.
