# Revisiting Distributed Sign-Based Variance Reduction (`arXiv:2609.18656v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *Revisiting Distributed Sign-Based
Variance Reduction* by Wei Jiang, Zechao Li, and Lijun Zhang (`arXiv:2609.18656v1`).

## Source & Attribution

- **Title**: Revisiting Distributed Sign-Based Variance Reduction
- **Authors**: Wei Jiang, Zechao Li, Lijun Zhang
- **Copyright**: Copyright © 2026 Wei Jiang, Zechao Li, Lijun Zhang (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2609.18656 (`arXiv:2609.18656v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and is provided
  "as-is" and "as-available" without warranties or representations of any kind, as set forth in
  Section 5 of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2609_18656.lean`
  and `Papers/arxiv_2609_18656/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from the source preprint `arXiv:2609.18656v1`. The
  adaptation translates the paper's mathematical definitions, assumptions, algorithms,
  propositions, lemmas, theorems, corollaries, and proofs into the Lean 4 theorem prover. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, corollaries, and post-corollary remarks across
Sections 1–5 and Appendices A–C of `arXiv:2609.18656v1` are formalized strictly inside
`namespace Papers.arxiv_2609_18656` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`EuclideanSpace ℝ (Fin d)`, `Convex.lpNorm 1`, `TauCeti.HasLipschitzGrad`,
`Optimization.IsUnbiasedCompressor`) under standard Lean axioms:

1. **Problem formulation, assumptions, and sign-alignment geometry (Sections 1–3)**:
   `Setup.lean` defines the deterministic sign operator `signVec`, proves the sign-alignment
   inequalities (Equations (19) and (B.9)) and Euclidean tracking identity (Equation (22)),
   distributed averaging and $L$-smoothness (`TauCeti.HasLipschitzGrad`), Assumption 1
   (`StochasticOracleProblem`, mean-squared smoothness, Jensen's inequality, and the
   $H^2 = \sigma^2 + G_2^2$ remark), Assumption 2 via canonical
   `Optimization.IsUnbiasedCompressor` together with the scaled stochastic sign compressor
   `scaledSignOp` on `Optimization.unitCubeMeasure (Fin d)` achieving $\omega = d - 1$
   (Equation (8)), Assumption 3 (`FiniteSumProblem`), the independent uniform output distribution
   `uniformFinMeasure` / `uniformOutputExpectation`, and genuine noisy/heterogeneous problem
   instances (`noisyStochasticOracleProblem`, `heterogeneousFiniteSumProblem`).
2. **Product-space moment and orthogonality machinery (Appendices B.1, B.3, C.2)**:
   `ProductMoments.lean` provides shared measure-preserving and $L^2$ helpers
   (`integral_comp_measurePreserving`, `memLp_signVec_comp`, `nontrivial_euclideanSpace_fin`),
   derives initialization variance $E_1 \le c H^2 / B_0$, one-step worker-increment tracking
   (Equations (18) and (B.1)–(B.6)), unbiased compressed downlink moments and descent
   (Equations (20)–(21) and (B.17)–(B.22)), average tracking telescoping (Equation (B.8)), and
   one-step finite-sum paired-difference tracking (Equation (32), Lemma C.1) directly from
   Assumptions 1–3 on product probability spaces via Fubini's theorem.
3. **Majority voting bias and gradient floor (Section 3.1 and Appendix A)**:
   `MajorityVoting.lean` and `MajorityVotingFloor.lean` formalize the local STORM recursion
   (`ssvrMvStormStep`, Equation (10)) and its exactness under a deterministic oracle, the
   bounded-radius randomized sign $S_R(v)$ (Equation (11)) and three-worker majority rule
   (`ssvrMvStepVote`, Equation (12)), the three-worker multilinear majority polynomial and expected
   majority identity (Equations (13)–(14)), the three one-dimensional objectives
   $f_1(x) = f_2(x) = \frac{1}{2}\log\cosh x + \frac{1}{4}x$ and
   $f_3(x) = \frac{1}{2}\log\cosh x - \frac{1}{2}x$, the concrete path-space probability
   distributions (`ssvrMvPathMeasure`, `ssvrMvOption1Measure`, `ssvrMvStormOption1Measure`), the
   finite-horizon gradient floor (Equation (A.7)), and the unified existential Proposition 1
   (`prop_majority_floor`, Equation (15)) proving
   $\liminf_{K \to \infty} \mathbb{E}|f'(x_\tau)| \ge \frac{1}{1542} > 0$.
4. **Stochastic guarantees for DVR-Sign (Sections 3.2–3.3, Section 4.1, Appendices B.1–B.2)**:
   `StochasticL1.lean` constructs Algorithm 1 (DVR-Sign) recursively on the product history
   space `(DvrSignHist, dvrSignMeasure)`, proves the tracking recursion and average error bound
   (Equations (23)–(24)), Theorem 2 (`thm_master`, Equations (23)–(25)),
   Corollary 3 (`cor_rate` and `cor_rate_bigO_bound`, Equations (26)–(27))
   proving the $\ell_1$ rate $O(\sqrt{d/K} + \sqrt{d}((1 + \omega)/(nK))^{1/3})$, initialization
   batch-size order $\Theta(1 + c^{2/3} K^{1/3})$ (Equation (B.14)), target-accuracy iteration
   horizon `cor_rate_le_eps` / `dvrSignAccuracyHorizon_le` / `dvrSignAccuracyHorizon_bigO_bound`
   (Equations (B.15)–(B.16)), and genuine noisy randomized witnesses
   (`dvrSign_noisy_rademacher_cor_rate_le_eps`, `dvrSign_noisy_scaledSign_thm_master`).
5. **Stochastic guarantees for DVR-Q (Section 3.3, Section 4.2, Appendix B.3)**:
   `StochasticL2.lean` constructs Algorithm 1 (DVR-Q) recursively on the two-stage product
   history space `(DvrQHist, dvrQMeasure)` (fresh downlink seed followed by worker samples and
   uplink seeds), proves tracking and squared-norm descent (Equations (B.17)–(B.23)), Theorem 4
   (`thm_master_l2` and `thm_master_l2_drop_tracker`, Equation (28)),
   Corollary 5 (`cor_rate_l2_sq`, `cor_rate_l2`, and `cor_rate_l2_bigO_bound`,
   Equations (29)–(30)), target-accuracy horizon `cor_rate_l2_le_eps` / `dvrQAccuracyHorizon_le` /
   `dvrQAccuracyHorizon_bigO_bound` (Remark Equation (31), Equations (B.28)–(B.29)), and a genuine
   noisy randomized witness (`dvrQ_noisy_nonvacuity`).
6. **Finite-sum guarantees for DVR-Sign-FS (Section 5.1, Appendices C.1–C.3)**:
   `FiniteSum.lean` proves exact refresh and component-gradient counts
   $r = 1 + \lfloor (K - 1)/q \rfloor = \lceil K/q \rceil$ and
   $N_{\mathrm{grad}} = M r + 2 n (K - r) \le M + 3 n K$ for $q = m$ (Equations (C.1)–(C.2),
   `sum_fsStepGradCost_eq_dvrFsGradCount`), constructs Algorithm 2 (DVR-Sign-FS) recursively on
   `(DvrSignFsHist, dvrSignFsMeasure)`, and proves Lemma C.1 (`lemma_fs_tracking_local`,
   `thm_fs_error`, Equation (C.3)), Theorem 6 (`thm_fs_master`, Equations (33)–(35)), Corollary 7
   (`cor_fs_complexity_l1_accuracy_of_ge`, `cor_fs_complexity_l1_accuracy`,
   `dvrSignFs_gradCount_le`, Equations (36)–(37)), the
   post-corollary worker-scaling remark $n \le O(a m)$ (`dvrSignFs_gradCount_le_of_workers_le`,
   `dvrSignFs_gradCount_le_of_workers_le_one`), and genuine heterogeneous randomized witnesses.
7. **Finite-sum guarantees for DVR-Q-FS (Section 5.2, Appendices C.2 & C.4)**:
   `FiniteSumL2.lean` constructs Algorithm 2 (DVR-Q-FS) recursively on the two-stage product
   history space `(DvrQFsHist, dvrQFsMeasure)`, proves Lemma C.1 (`lemma_fs_tracking_q_local`,
   `lemma_fs_tracking_q_average`, Equation (C.4)), the squared-norm descent inequality
   (`dvrQFs_descent_le`, Equation (C.6)), Theorem 8 (`thm_fs_master_l2_sq`,
   `thm_fs_master_l2_norm`, `thm_fs_master_l2`, Equations (38)–(39)),
   Corollary 9 (`cor_fs_complexity_l2_accuracy_of_ge`, `cor_fs_complexity_l2_accuracy`,
   `dvrQFs_gradCount_le`, Equations (40)–(41)), the
   post-corollary worker-scaling remark $n \le O(\sqrt{m})$ (`dvrQFs_gradCount_le_of_workers_le`,
   `dvrQFs_gradCount_le_of_workers_le_one`), and genuine heterogeneous randomized witnesses
   (`dvrQFs_witness_concrete_rademacher`, `dvrQFs_witness_heterogeneous_descent`).

## Section-to-Module Mapping

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Sections 1–2, Section 3.3 alignment (`notation.tex`, `main_intro.tex`, `main_setup.tex`, `main_algorithm.tex`) | `Papers/arxiv_2609_18656/Setup.lean` | `signVec`, Equations (19), (22), and (B.9), Assumptions 1–3 (`StochasticOracleProblem`, `Optimization.IsUnbiasedCompressor`, `FiniteSumProblem`), scaled stochastic sign compressor `scaledSignOp` on `Optimization.unitCubeMeasure (Fin d)` (Equation (8)), `uniformOutputExpectation` |
| Appendices B.1, B.3, C.2 (`appendix_general.tex`, `finite_sum_proofs.tex`) | `Papers/arxiv_2609_18656/ProductMoments.lean` | Shared `MeasurePreserving`/`memLp_signVec_comp` helpers, initialization variance `integral_initError_norm_sq_le`, one-step worker tracking `integral_prod_stochastic_tracking_step_le`, downlink moments & descent, finite-sum paired-difference tracking |
| Section 3.1, Appendix A (`main_algorithm.tex`, `additional_results.tex`) | `Papers/arxiv_2609_18656/MajorityVoting.lean` | Local STORM recursion (Equation (10)), randomized sign $S_R(v)$ (Equation (11)), three-worker majority polynomial & expected vote identity (Equations (13)–(14)), 1D objectives $f_1, f_2, f_3$, slope & drift bounds |
| Section 3.1, Appendix A (`main_algorithm.tex`, `additional_results.tex`) | `Papers/arxiv_2609_18656/MajorityVotingFloor.lean` | Path-space probability measures (`ssvrMvPathMeasure`, `ssvrMvOption1Measure`, `ssvrMvStormOption1Measure`), finite-horizon gradient floor (Equation (A.7)), unified Proposition 1 (`prop_majority_floor`, Equation (15)) |
| Sections 3.2–3.3, Section 4.1, Appendices B.1–B.2 (`main_algorithm.tex`, `main_stochastic.tex`, `appendix_general.tex`) | `Papers/arxiv_2609_18656/StochasticL1.lean` | Recursive Algorithm 1 (DVR-Sign) on `DvrSignHist`, Theorem 2 (`thm_master`), Corollary 3 (`cor_rate`, `cor_rate_bigO_bound`), batch size order (Equation (B.14)), horizon bounds (Equations (B.15)–(B.16)), noisy randomized witnesses |
| Section 3.3, Section 4.2, Appendix B.3 (`main_algorithm.tex`, `main_stochastic.tex`, `appendix_general.tex`) | `Papers/arxiv_2609_18656/StochasticL2.lean` | Two-stage recursive Algorithm 1 (DVR-Q) on `DvrQHist`, Theorem 4 (`thm_master_l2`), Corollary 5 (`cor_rate_l2`, `cor_rate_l2_bigO_bound`), horizon bounds (Equations (31), (B.28)–(B.29)), noisy randomized witness |
| Section 5.1, Appendices C.1–C.3 (`main_finite_sum.tex`, `finite_sum_proofs.tex`) | `Papers/arxiv_2609_18656/FiniteSum.lean` | Exact gradient counts (Equations (C.1)–(C.2)), recursive Algorithm 2 (DVR-Sign-FS) on `DvrSignFsHist`, Lemma C.1 (local + sign, Equation (C.3)), Theorem 6 (`thm_fs_master`), Corollary 7 (`cor_fs_complexity_l1_accuracy_of_ge`, `cor_fs_complexity_l1_accuracy`, `dvrSignFs_gradCount_le`, remark $n \le O(a m)$) |
| Section 5.2, Appendices C.2 & C.4 (`main_finite_sum.tex`, `finite_sum_proofs.tex`) | `Papers/arxiv_2609_18656/FiniteSumL2.lean` | Two-stage recursive Algorithm 2 (DVR-Q-FS) on `DvrQFsHist`, Lemma C.1 (Equation (C.4)), Eq. (C.6), Theorem 8 (`thm_fs_master_l2`), Corollary 9 (`cor_fs_complexity_l2_accuracy_of_ge`, `cor_fs_complexity_l2_accuracy`, `dvrQFs_gradCount_le`, remark $n \le O(\sqrt{m})$) |
| Paper umbrella | `Papers/arxiv_2609_18656.lean` | Re-exports all eight modules above |

## Formalization Notes

None.
