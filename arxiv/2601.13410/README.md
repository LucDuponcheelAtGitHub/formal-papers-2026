# Classifiers in High Dimensional Hilbert Metrics (`arXiv:2601.13410`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Classifiers in High Dimensional Hilbert Metrics* by Aditya Acharya, Auguste H. Gezalyan, and David M. Mount (`arXiv:2601.13410v1`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classifiers in High Dimensional Hilbert Metrics*
- **Author(s)**: Aditya Acharya, Auguste H. Gezalyan, David M. Mount
- **Copyright**: © 2026 Aditya Acharya, Auguste H. Gezalyan, and David M. Mount
- **Source**: https://arxiv.org/abs/2601.13410v1 (`arXiv:2601.13410v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2601_13410` and are exported through `Papers/arxiv_2601_13410.lean`. Upstream canonical carriers reused include `Mathlib` Euclidean spaces, matrices, and Farkas' lemma (`Matrix.exists_dual_le_of_forall_le`); `TauCeti.hilbertProjectiveDist`; `Cslib.Polyhedra.IsPolytope` and `Cslib.Complexity.P`; and `CslibFrontier` multi-tape polynomial-time Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`), exact rational linear-system elimination (`Cslib.LinearAlgebra.ratSolve`), and integer LP feasibility (`Cslib.Complexity.LPFeasibility`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Bounded convex polytope domains `PolytopeDomain`, ray exits, Funk / reverse-Funk / Hilbert distances, and metric balls |
| `BirkhoffBalls.lean` | Proposition 2 (Birkhoff's formula and equivalence with `TauCeti.hilbertProjectiveDist`), Lemmas 3–4 (`Cslib.Polyhedra.IsPolytope`), Section 3.3 explicit ball construction, and Remark 8 analysis |
| `SVMFormulation.lean` | Geodesic additivity, distance to hyperplanes, maximum-margin formulations, repaired Opt. (10) LP duality, Remark 6, literal Opt. (10) counterexamples, and Remark 7 (LP for Funk) |
| `MarginBound.lean` | Sharp repaired `O(d B)` margin upper bound (Lemma 5) and Chinese-Remainder-Theorem counterexample disproving the literal `O(B + log d)` bound |
| `EllipsoidLoewner.lean` | Loewner matrix monotonicity, perturbed central-cut volume contraction, and fixed-point integer ellipsoid decider `lpFeasible` |
| `EllipsoidAnalysis.lean` | Fixed-point ellipsoid invariants, entry bounds, and exact soundness/completeness `lpFeasible_eq_true_iff` |
| `PolyTimeLP.lean` | Multi-tape TM polynomial-time certification (`LPFeasibility ∈ Cslib.Complexity.P`) and self-reducible polynomial-time rational LP solver `lpSolve` |
| `SVMAlgorithm.lean` | Computable rational input/output structures (`HilbertSVMInput`), dyadic grid, LP builders (`buildHilbertLP`, `buildFunkLP`, `buildStrictSepLP`), and polynomial-time certification of `hilbertSVMAlg` and `funkSVMAlg` |
| `SVMCorrectness.lean` | Real-vs-rational LP feasibility bridge, exact denominator clearing, `RepresentsSVMInstance`, and exact LP equivalence for `buildHilbertLP` and `buildStrictSepLP` |
| `MainTheorem.lean` | Dyadic grid bounds, binary-search convergence, `hilbertSVMAlg_correct`, and **Theorem 1 (`thm_main_result`)** |
| `FunkTheorem.lean` | Sharp `O(d B)` Funk margin upper bound, `buildFunkLP_feasible_iff`, `funkSVMAlg_correct`, and **Remark 7 (`thm_funk_main_result`)** |
| `Extensions.lean` | Section 4.1 soft-margin SVM (Opt. (14), repaired formulation + literal counterexamples), Section 4.2 de la Harpe–Vernicos isometric embedding and nearest-neighbor LP (Eq. (15), Opt. (16)), and a concrete 2D unit-square joint non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_13410.*`) |
| :--- | :--- |
| Theorem 1 (lines 150–158) | `thm_main_result`, `hilbertSVMAlg_correct`, `computableInPolyTime_hilbertSVMAlg` |
| Section 2.1, Eqs. (1)–(3) (lines 172–191) | `PolytopeDomain.funkDist`, `PolytopeDomain.revFunkDist`, `PolytopeDomain.hilbertDist`, `PolytopeDomain.hilbertDist_triangle` |
| Proposition 2 (lines 208–221) | `PolytopeDomain.funkDist_eq_birkhoff_eval`, `PolytopeDomain.hilbertDist_eq_birkhoff_eval`, `PolytopeDomain.hilbertDist_eq_birkhoff_euclidDist`, `PolytopeDomain.hilbertDist_eq_half_hilbertProjectiveDist` |
| Lemma 3, Eq. (4) (lines 243–254) | `PolytopeDomain.mem_funkBall_iff`, `PolytopeDomain.isPolytope_funkBall` |
| Lemma 4, Eq. (5) (lines 274–292) | `PolytopeDomain.mem_hilbertBall_iff`, `PolytopeDomain.card_hilbertBall_pairs`, `PolytopeDomain.isPolytope_hilbertBall` |
| Section 3, Eq. (6), Opt. (7) (lines 294–318) | `PolytopeDomain.hilbertDistToHyperplane`, `AchievesMargin`, `optMargin` |
| Lemma 5 (lines 342–344) | `max_margin_repaired_bound`, `max_margin_literal_O_B_add_log_d_false` |
| Section 3.2, Eqs. (8)–(9), Opt. (10) (lines 349–405) | `RepairedDualLPFeasible`, `repairedDualLPFeasible_iff_exists_achievesMargin`, `literal_opt_dual_sign_bug`, `literal_opt_dual_norm_bug` |
| Remark 6 (lines 409–423) | `supporting_hyperplane_of_dual_pos` |
| Remark 7 (lines 425–434) | `RepairedFunkDualLPFeasible`, `repairedFunkDualLPFeasible_iff_exists_funkMargin`, `max_funk_margin_bound`, `buildFunkLP_feasible_iff`, `funkSVMAlg_correct`, `thm_funk_main_result` |
| Section 3.3, Eqs. (11)–(12) (lines 436–467) | `PolytopeDomain.hilbertBallConstructAlpha`, `PolytopeDomain.hilbertBallConstructAlpha_spec` |
| Remark 8, Eq. (13) (lines 469–479) | `PolytopeDomain.funkBallOffset_iff_exp_eq`, `rem_funk_ball_literal_eq_false` |
| Section 3.4 (Complexity Analysis, lines 481–493) | `lpFeasibility_mem_P`, `computableInPolyTime_lpSolve`, `lpSolve_spec`, `computableInPolyTime_hilbertSVMAlg`, `computableInPolyTime_funkSVMAlg` |
| Section 4.1, Opt. (14) (lines 501–532) | `euclidBoundaryWeight`, `SoftMarginFeasible`, `softMarginObj`, `softMarginFeasible_iff_shifted_separation`, `softMarginFeasible_zero_slack_iff`, `softMargin_literal_hilbert_boundary_empty`, `softMargin_literal_neg_sign_bug` |
| Section 4.2, Eq. (15), Opt. (16) (lines 534–565) | `hilbertIsometry`, `hilbertIsometryRed`, `variationNorm`, `variationNormRed`, `hilbertIsometry_isometry`, `hilbertIsometryRed_isometry`, `polyNorm`, `NNClassLPFeasible`, `nnClassLPFeasible_iff_ratio`, `nnClass_approx_separation` |
| Non-vacuity witness (2D unit square) | `unitSquare_joint_witness` |

## Formalization Notes

Four localized statements in `main.tex` (`arXiv:2601.13410v1`) require modest repairs for literal mathematical soundness. In every case, the downstream algorithmic result (Theorem 1 and Remark 7) remains valid as stated. Each discrepancy is accompanied by a compiling counterexample theorem and its repaired counterpart under standard Lean axioms.

1. **Lemma 5 (`main.tex:342–344`)**: The text states an upper bound of `O(B + log d)` on the maximum Hilbert margin of a linearly separable `B`-bit rational instance in `ℝ^d`. Using a Chinese Remainder Theorem construction, one can place a `B`-bit rational interior point at Euclidean distance `2^{-Ω(d B)}` from a facet while keeping a second point at distance `Ω(1)`, yielding a separating margin `γ = Ω(d B)` that satisfies `C * (B + log d) < γ` (with `d ≥ 2`) for every constant `C` (`Papers.arxiv_2601_13410.max_margin_literal_O_B_add_log_d_false`). The sharp repaired bound is `O(d B)` (`Papers.arxiv_2601_13410.max_margin_repaired_bound`), which still gives `O(log(d B / ε))` binary-search iterations and preserves the `O(poly(n, m, d, B, log(1/ε)))` runtime of Theorem 1. The same `O(d B)` bound holds for the Funk margin (`Papers.arxiv_2601_13410.max_funk_margin_bound`).

2. **Dual LP Opt. (10) (`main.tex:390–405`)**: As printed, Opt. (10) contains two small formulation issues:
   - *Negative-class signs*: The negative-class constraints are written `b(r, j)ᵀ y(j) ≥ c` and `A(r, j)ᵀ y(j) = w`, matching the positive-class sign on `A(r, j)ᵀ y(j)` and reversing the inequality direction. With `P⁺ = P⁻ = {(1/2)}` in `[0, 1]`, the literal system admits a feasible point despite linear inseparability (`Papers.arxiv_2601_13410.literal_opt_dual_sign_bug`). Dualizing `∀ x ∈ B_Ω^H(q_j, r), -wᵀ x - c ≥ 0` instead yields `A(r, j)ᵀ y(j) = -w` and `b(r, j)ᵀ y(j) ≤ -c`.
   - *Normalization `1ᵀ w = 1`*: Constraining `∑_t w_t = 1` rules out every separating hyperplane whose normal satisfies `∑_t w_t ≤ 0`. In particular, for the 1D witness `P⁺ = {1/4}` and `P⁻ = {3/4}` in `[0, 1]`, every separating normal has `w < 0` (so `1ᵀ w = w ≠ 1`), making the literal LP infeasible even though a positive-margin separator exists (`Papers.arxiv_2601_13410.literal_opt_dual_norm_bug`). Replacing `1ᵀ w = 1` with the invariant normalization `wᵀ (p_{i₀} - q_{j₀}) = 1` for a fixed pair `(i₀, j₀)` fixes the scale without excluding any separating hyperplane (`Papers.arxiv_2601_13410.repairedDualLPFeasible_iff_exists_achievesMargin`, and `Papers.arxiv_2601_13410.repairedFunkDualLPFeasible_iff_exists_funkMargin` for Remark 7).

3. **Remark 8, Eq. (13) (`main.tex:469–479`)**: Equation (13) writes `(w_jᵀ p_i + c_j) / (w_jᵀ p_i + c_j^*) = e^r` for the shifted Funk-ball hyperplane offset `c_j^* = c_j - e^{-r} (w_jᵀ p_i + c_j)`. Substituting `c_j^*` gives denominator `(1 - e^{-r})(w_jᵀ p_i + c_j)` and ratio `(1 - e^{-r})^{-1} ≠ e^r` (`Papers.arxiv_2601_13410.rem_funk_ball_literal_eq_false`). The ratio equaling `e^r` is `(w_jᵀ p_i + c_j) / (c_j - c_j^*) = e^r`, which uniquely characterizes `c_j^*` (`Papers.arxiv_2601_13410.PolytopeDomain.funkBallOffset_iff_exp_eq`).

4. **Section 4.1, Opt. (14) (`main.tex:501–532`) and Section 4.2 (`main.tex:539`)**:
   - Line 510 writes the slack weight as `1 / min_j d_Ω^H(L_j, p_i)` where `L_j` is a bounding hyperplane of `Ω`. Since every bounding hyperplane `L_j` is disjoint from `int(Ω)` (`Papers.arxiv_2601_13410.softMargin_literal_hilbert_boundary_empty`), the Hilbert distance from `p_i ∈ int(Ω)` to `L_j` is infinite. The formalization models the finite boundary weight via Euclidean distance as `euclidBoundaryWeight Ω hm p = (min_j ((Ω.planes j).eval p / ‖(Ω.planes j).normal‖))⁻¹`.
   - Line 517 inherits the negative-class sign convention from Opt. (10), allowing a zero-slack feasible solution on the inseparable instance `P⁺ = P⁻ = {(1/2)}` in `[0, 1]` (`Papers.arxiv_2601_13410.softMargin_literal_neg_sign_bug`). The repaired formulation `SoftMarginFeasible` uses `A(r, j)ᵀ y(j) = -w` and `b(r, j)ᵀ y(j) ≤ -c + ξ_j`, replaces the restrictive normalization `1ᵀ w = 1` with `w ≠ 0`, characterizes shifted-hyperplane separation (`softMarginFeasible_iff_shifted_separation`), and reduces exactly to `RepairedDualLPFeasible` at zero slack (`softMarginFeasible_zero_slack_iff`).
   - Additionally, in Section 4.2 (`main.tex:539`), the paper notes that the unit ball `Σ` of the variation norm on `ℝ^{m-1}` has `2m` facets; in general, for the `(1/2)`-scaled variation norm, the unit ball `Σ = {v ∈ ℝ^{m-1} : |v_j| ≤ 2, |v_j - v_k| ≤ 2}` has `m(m - 1)` defining inequalities (which equals `2m` when `m = 3`). Both the full `ℝ^m` variation-norm isometry (`hilbertIsometry_isometry`) and the reduced `ℝ^{m-1}` isometry (`hilbertIsometryRed_isometry`) are formalized in full generality for all `m > 0`.
