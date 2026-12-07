# Outer Approximation Algorithms for Nonsmooth Convex MINLP Problems (`arXiv:2602.04122v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhou Wei, He-Yi Liu, and Bo Zeng, *"New Outer Approximation Algorithms for Nonsmooth Convex MINLP Problems"* (`arXiv:2602.04122v1`).

## Source & Attribution

- **Title**: *New Outer Approximation Algorithms for Nonsmooth Convex MINLP Problems*
- **Author(s)**: Zhou Wei, He-Yi Liu, Bo Zeng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.04122 (`arXiv:2602.04122v1`); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `PaperLib/Optimization/VariationalAnalysis/ConvexSubdiffCalculus.lean` and `Papers/arxiv_2602_04122/` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Formalized mathematical content (`arXiv:2602.04122v1`, Sections 2–3)**:
  - **Section 2 (Preliminaries)**: Contingent–normal cone polarity, partial subgradient lifting (Lemma 2.1), Moreau–Rockafellar subdifferential sum rules (Lemma 2.2), positive-part subdifferential calculus (Lemma 2.3), and nonsmooth Slater KKT optimality conditions.
  - **Section 3.1 (Feasible Nonlinear Subproblems)**: Existence of `NLP(y_j)` minimizers and joint KKT subgradient tuples, linear cut validity and `LP(r, y_j)` optimality (Propositions 3.1 and 3.2), bounds and convex-hull characterization of `Π_j`, `Υ_i`, and `ρ_j` (Eq. (3.15)), feasible-branch MILP master equivalence (Theorem 3.1), and a concrete example (`exists_isFeasMILPOptimal_not_minlpFeasible`) illustrating why projection back to `x_T(y)` is required.
  - **Section 3.2 (Infeasible Nonlinear Subproblems)**: Equivalence between the slack program `F(y_l)` (Eq. (3.19)) and the `ℓ₁` penalty program `F(y_l)'`, existence and strict positivity on `S`, infeasible KKT derivation, and feasibility cut validity (Proposition 3.3).
  - **Section 3.3 (Master Equivalence and Algorithm 1)**: Full MILP master equivalence (Theorem 3.2), insufficiency of non-KKT subgradients (Remark), non-repetition (`y_{k+1} ∉ T^k ∪ S^k`), existence and finite termination of Algorithm 1 (Theorem 3.3), and end-to-end existence under Slater's constraint qualification `(A1)`.
  - **Section 3.4 (Smooth Specialization, Algorithms 2–3, and Example 3.1)**: Uniqueness of subgradients as gradients for convex `ContDiff ℝ 1` functions, smooth master equivalences, finite termination of Algorithms 2 and 3, polyhedral comparison over integer points and continuous LP relaxations, strict tightening (`ρ_j > 1`) and strict loosening (`0 < ρ_j < 1`) witnesses, and full exact formalization of Example 3.1 (Eq. (3.37), Figures 1–4), plus a concrete 2-dimensional nonlinear multi-constraint MINLP verification (`nonvacuous_nonlinear_minlp_2d`).
- **Source remarks & computational benchmarks**: Section 4 (`Numerical results`, MINLPLib table `tab:detailed_examples` and Figures 5–6) and Section 5 (`Concluding remarks`) present empirical solver benchmarks and summary discussion with no formal mathematical theorems.
- **Statement adjustments & formal observations**: Several subtle statement edge cases in `arXiv:2602.04122v1` (finiteness of `Y ∩ ℤ^p` for Eq. (3.13) / Theorems 3.1–3.2, unboundedness of `MP(∅, S^k)` in Eq. (3.32), complementary slackness in Eq. (3.30), the `Π_k > 0` guard in Eq. (3.34), Example 3.1 Slater CQ at `y = 4` and Figure 4 caption ratio, and polyhedral tightening vs. loosening conditions) are documented with formal witnesses and adjustments in [Formalization Notes](#formalization-notes).

## Module Map

- [`PaperLib/Optimization/VariationalAnalysis/ConvexSubdiffCalculus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/ConvexSubdiffCalculus.lean): Paper-independent Hilbert-space partial subgradient lifting, Moreau–Rockafellar sum rules on `dom ∩ int dom` and finite sums, positive-part subdifferential calculus, contingent–normal polarity, and nonsmooth Slater KKT conditions.
- [`Papers/arxiv_2602_04122.lean`](Papers/arxiv_2602_04122/): Umbrella export module for the paper formalization.
- [`Preliminaries.lean`](Papers/arxiv_2602_04122/Preliminaries.lean): Specializations of Section 2 calculus rules to `EuclideanSpace ℝ (Fin n)` and `JointSpace n p := WithLp 2 (ℝ^n × ℝ^p)`.
- [`Defs.lean`](Papers/arxiv_2602_04122/Defs.lean): Definitions and `@[simp]` / `_def` APIs for `(P)`, `NLP(y)`, `(T, S)`, Slater condition `(A1)`, active/inactive index sets, KKT predicates, `Π_j`, `Υ_i`, `ρ_j`, `F(y_l)`, `F(y_l)'`, and the MILP master/relaxed programs.
- [`FeasibleSubproblem.lean`](Papers/arxiv_2602_04122/FeasibleSubproblem.lean): Section 3.1 (`exists_isNLPOptimal_of_mem_feasibleYSet`, `exists_isFeasibleKKT_of_isNLPOptimal`, `prop_3_1`, `prop_3_2`, `remark_3_15_piParam_eq_sup_upsilonParam`, `thm_3_1`, `exists_isFeasMILPOptimal_not_minlpFeasible`).
- [`InfeasibleSubproblem.lean`](Papers/arxiv_2602_04122/InfeasibleSubproblem.lean): Section 3.2 (`isInfeasOpt_iff_isMinOn_feasSlackSet`, `exists_isInfeasOpt`, `exists_isInfeasibleKKT_of_isInfeasOpt`, `prop_3_3`).
- [`MasterEquivalence.lean`](Papers/arxiv_2602_04122/MasterEquivalence.lean): Section 3.3 (`thm_3_2`, `remark_non_kkt_subgradient_insufficient`, `Alg1Step`, `Alg1Run`, `thm_3_3_dichotomy`, `thm_3_3_finite_termination`, `thm_3_3_exists_terminating_run_of_slater`, and formal witnesses for `MP(∅, S^k)` and Eq. (3.30)).
- [`SmoothAlgorithms.lean`](Papers/arxiv_2602_04122/SmoothAlgorithms.lean): Section 3.4 smooth KKT conditions, `smoothPiParam`, `smoothRhoParam`, `smoothNewMaster_equiv_minlp`, `classicOAMaster_equiv_minlp`, and finite termination of Algorithms 2–3.
- [`IllustrativeExample.lean`](Papers/arxiv_2602_04122/IllustrativeExample.lean): Exact formalization of Example 3.1 (Eq. (3.37)), unique global optimum `(39503/20000, 14)`, Slater CQ analysis at `y = 4`, and Iteration 2 cut and parameter calculations.
- [`SmoothComparison.lean`](Papers/arxiv_2602_04122/SmoothComparison.lean): Polyhedral comparison (`classicOAMPSet_subset_smoothNewMPSet`, `smoothLPRelaxSet_subset_of_le`), strict tightening/loosening separation theorems, formal witnesses for Eq. (3.34) and Eq. (3.13), and Example 3.1 smooth connection.
- [`NonVacuity.lean`](Papers/arxiv_2602_04122/NonVacuity.lean): Joint non-vacuity verification (`nonvacuous_nonlinear_minlp_2d`) on a concrete 2-dimensional nonlinear multi-constraint convex MINLP satisfying `IsSmoothMINLPStanding`, Slater CQ `(A1)`, finite nonempty `Y ∩ ℤ^p`, nonempty feasible and infeasible integer branches, active/inactive constraints, and all master/algorithm theorems.

## Formalization Notes

This section records subtle statement adjustments and formal observations between the compiled preprint `New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`) and the formalized theorems in `Papers.arxiv_2602_04122`, together with formal witnesses proved strictly under standard Lean axioms.

### Substantive Statement Adjustments and Observations

1. **Finiteness/boundedness hypothesis on `Y ∩ ℤ^p` in Eq. (3.13) and Theorems 3.1–3.2** (`New_OA_for_convex_MINLP-WLZ-v1.tex:409, 550–552, 570, 605–607, 806–823`)
   - **Observation**: Section 3 assumes `X ⊆ ℝ^n` is bounded polyhedral (`L409`) and `Y ⊆ ℝ^p` is polyhedral, without assuming `Y` is bounded or `Y ∩ ℤ^p` is finite until Theorem 3.3 (`L951`). However, Eq. (3.13) (`L551`) takes a maximum over `(x, y) ∈ X × (Y ∩ ℤ^p)`, the Remark (`L570`) states `Π_j` involves finitely many MILPs, and Theorems 3.1 (`L605`) and 3.2 (`L806`) define `ρ_j` via Eqs. (3.13)–(3.14). When `Y` is unbounded (e.g., `Y = [0, ∞)`), `Y ∩ ℤ^p` can be infinite and the objective in Eq. (3.13) can be unbounded above.
   - **Formal witness**: `Papers.arxiv_2602_04122.erratum_unbounded_piSet_of_infinite_intSubset` (`SmoothComparison.lean`) constructs a smooth convex MINLP with `X = [0, 1]`, `Y = [0, ∞)`, `f(x, y) = x`, `g(x, y) = y - 1/2` satisfying `IsSmoothMINLPStanding` and `HasMINLPSlater`, where `0 ∈ feasibleYSet`, `x₀ = 0` is optimal for `NLP(0)`, `J(x₀) = {0}` is nonempty, yet `¬ (intSubset Y).Finite` and `¬ BddAbove (piSet ...)`.
   - **Adjustment**: Formalizations depending on `piParam` / `rhoParam` (`bddAbove_piSet`, `thm_3_1`, `thm_3_2`, `remark_3_15_piParam_eq_sup_upsilonParam`, `smoothNewMaster_equiv_minlp`) explicitly include `(hYfin : (intSubset Y).Finite)`. In contrast, classical OA (`classicOAMaster_equiv_minlp`) and `thm_3_2_of_rho_pos_cut` (taking any cut-valid `ρ > 0`) hold without `hYfin`.

2. **Unboundedness of `MP(T^k, S^k)` when `T^k = ∅`** (`New_OA_for_convex_MINLP-WLZ-v1.tex:894–905, 938, 958, 1051, 1103`)
   - **Observation**: In Eq. (3.32) (`L899`), Eq. (3.35) (`L1051`), and Eq. (3.36) (`L1103`), the relaxed master program minimizes `θ ∈ ℝ` subject to `θ < UBD^k` and cuts from `T^k` and `S^k`. When `T^k = ∅` (e.g., after an infeasible initial iterate `y_1 ∈ S^1`), `UBD^k = +∞` and no objective-bounding cuts `θ ≥ f(x_j, y_j) + ...` are present, so `MP(∅, S^k)` is unbounded below (`θ → -∞`) and admits no optimal solution, even for feasible problems satisfying `(A1)`. Moreover, in the proof of Theorem 3.3 (`L958`), non-repetition is stated under the hypothesis that `(\bar x, \bar y, \bar θ)` solves `MP(T^k, S^k)`.
   - **Formal witness**: `Papers.arxiv_2602_04122.erratum_empty_Tk_relaxedMPSet_unbounded` (`MasterEquivalence.lean`) gives a feasible convex MINLP satisfying `IsMINLPStanding`, `HasMINLPSlater`, and `(intSubset Y).Finite`, with `0 ∈ infeasibleYSet`, `(0, 1) ∈ minlpFeasibleSet`, `(0, 1, θ) ∈ relaxedMPSet ... ∅ {0}` for every `θ : ℝ`, and `¬ ∃ q, IsRelaxedMPOptimal ... ∅ {0} q`.
   - **Adjustment**: `Alg1Step`, `Alg2Step`, and `Alg3Step` require a feasible point `q ∈ relaxedMPSet` at every nonempty step and require optimality (`IsRelaxedMPOptimal`) whenever `Tk.Nonempty` (guaranteed by `exists_isRelaxedMPOptimal_of_nonempty`), while `not_mem_union_of_mem_relaxedMPSet` proves `q.1.snd ∉ Tk ∧ q.1.snd ∉ Sk` for every feasible `q` (no optimality assumption needed).

3. **Complementary slackness in `OP(x_k, y_k)` (Eq. (3.30))** (`New_OA_for_convex_MINLP-WLZ-v1.tex:849–866`)
   - **Observation**: Display Eq. (3.30) specifies `OP(x_k, y_k)` using only `λ_{k,i} ≥ 0`, dual feasibility `-\alpha_k - ∑_i λ_{k,i} ξ_{k,i} ∈ N(X, x_k)`, and subgradient inclusions, omitting the complementary slackness equation `λ_{k,i} g_i(x_k, y_k) = 0` from Eq. (3.5) (`L473`). Without complementary slackness, non-KKT multipliers can violate cut validity, breaking `(MP)` equivalence and Algorithm 1 non-repetition.
   - **Formal witness**: `Papers.arxiv_2602_04122.erratum_op_without_compl_slackness_counterexample` (`MasterEquivalence.lean`) constructs `f(x, y) = |x|`, `g(x, y) = -x - 1`, `X = [-1, 1]`, `Y = {0}`, `x₀ = 0`, `α₀ = 1 ∈ ∂|·|(0)`, `λ₀ = 1`, `ξ₀ = -1`, satisfying all four displayed conditions of Eq. (3.30) while `mpOptVal < minlpOptVal` and `y = 0 ∈ T¹` repeats in `MP({0}, ∅)`.
   - **Adjustment**: `IsFeasibleKKT` explicitly includes complementary slackness `∀ i, lam i * g i (x, y) = 0` matching Eq. (3.5).

4. **Strict positivity guard `Π_k > 0` in smooth parameter formula Eq. (3.34)** (`New_OA_for_convex_MINLP-WLZ-v1.tex:1027–1035`)
   - **Observation**: Unlike Eq. (3.14) (`L561`), which requires `Π_j > 0`, Eq. (3.34) (`L1030`) writes `J(x_k) ≠ ∅, Π_k ≥ 0` in the fraction branch `-max_{i ∈ J(x_k)} g_i(x_k, y_k) / Π_k`. When `Π_k = 0` and `J(x_k)` is nonempty, the numerator is strictly positive (`> 0`), leading to division by zero.
   - **Formal witness**: `Papers.arxiv_2602_04122.erratum_smooth_pi_zero_div_counterexample` (`SmoothComparison.lean`) constructs a smooth convex MINLP satisfying `IsSmoothMINLPStanding`, `HasMINLPSlater`, `(intSubset Y).Finite`, optimal `x₀ = 0` for `NLP(0)`, `(inactiveIndices g 0 0).Nonempty`, `smoothPiParam = 0`, positive numerator `1`, and `¬ ∃ r, r * smoothPiParam = 1`.
   - **Adjustment**: `smoothRhoParam` uses the strict guard `0 < Π_k` matching Eq. (3.14).

5. **Example 3.1 (Eq. (3.37)): Slater CQ `(A1)` at `y = 4` and Figure 4 caption** (`New_OA_for_convex_MINLP-WLZ-v1.tex:435–437, 1176–1237`)
   - **Observations**:
     - Although Section 3 assumes `(A1)` throughout, in Example 3.1 (Eq. (3.37)) the initial integer coordinate `y₀ = 4 ∈ T` has `g₁(x, 4) = (x - 1)² / 40 ≥ 0` for all `x ∈ [0, 20]`, so Slater's condition `(A1)` does not hold at `y₀ = 4` (`ex31_not_hasSlaterCondition_four`, `ex31_not_hasMINLPSlater`); it does hold for all integer values `5 ≤ y ≤ 18` (`ex31_hasSlaterCondition_of_ge_five`).
     - In Figure 4 (`L1235`), the caption reports `ρ₂ = 2.3464 / 12.8289 ≈ 0.1829`. Specifically, `-g₀(x₂, 17) ≈ 2.3464` and `-g₁(x₂, 17) ≈ 12.8290`, so `2.3464 / 12.8289` corresponds to the ratio `-g₀(x₂, 17) / (-g₁(x₂, 17))`, whereas evaluating Eq. (3.34) directly gives `Π₂ = 9801038268271 / 512000000000 ≈ 19.1427` and `ρ₂ = 1201368988271 / 9801038268271 ≈ 0.1226` (`ex31_iter2_rho_and_fig4_bounds`).
     - At `L1199`, `f^* = -0.5249` is truncated to four decimal places from `-18899616919 / 36000000000 ≈ -0.524989` (`ex31_optVal_bounds`).

6. **Polyhedral tightening condition (`ρ_j ≥ 1` vs. `0 < ρ_j < 1`)** (`New_OA_for_convex_MINLP-WLZ-v1.tex:663–665, 1169–1170, 1504–1508`)
   - **Observation**: The remarks in Sections 3.1, 3.4, and 5 note that introducing `ρ_j` yields a tighter polyhedral approximation of the nonlinear feasible region than classical OA (`ρ_j = 1`). Formal analysis clarifies the exact regime: monotonicity of the continuous LP relaxation (`smoothLPRelaxSet_subset_of_le`) holds whenever `ρ_j ≥ 1`, yielding strict LP-relaxation tightening in that regime (`exists_strict_tightening_lp_relax_of_smoothRhoParam`). Conversely, when `0 < ρ_j < 1` (as in Iteration 2 of Example 3.1), scaling inactive cuts by `ρ_j` strictly loosens them (`ex31_iter2_inactive_cut_weaker`, `exists_strict_loosening_smoothNewMPSet_of_rho_lt_one`). Over integer points `X × (Y ∩ ℤ^p)`, one always has `classicOAMPSet ⊆ smoothNewMPSet` (`classicOAMPSet_subset_smoothNewMPSet`), with equality whenever `1 ≤ smoothRhoParam` (`smoothNewMPSet_eq_classicOAMPSet_of_one_le_rho`). In addition, for any active constraint `g_i(x_j, y_j) = 0`, every `ρ_j > 0` defines the same cut hyperplane (`active_cut_iff_of_pos`).

### Minor Typographical Notes

- `New_OA_for_convex_MINLP-WLZ-v1.tex:472`: `\sum_{i ∈ I(x_j)}^m` contains a stray superscript `m`.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:619`: `\rho_j (\xi_{j,i}, \eta_{j,i})` uses index `j` where `j_1` is intended.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:783–784`: `I^>(y_l)` is written for `I^>(x_l)`.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:822`: `(\bar x, \bar y, \bar \eta)` is written for `(\bar x, \bar y, \bar \theta)`.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:926`: Algorithm 1 line 6 writes `\rho_j > 0` for `\rho_k > 0`.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:964`: `x - x_{j_k}` is written for `\bar x - x_{j_k}`.
- `New_OA_for_convex_MINLP-WLZ-v1.tex:1014`: references Eq. (3.28) for the definition of `T^k, S^k` instead of Eq. (3.29) (`L843`).
- `New_OA_for_convex_MINLP-WLZ-v1.tex:1020`: the formula for `Π_k` writes `(x - x_j, y - y_j)` for `(x - x_k, y - y_k)`.
