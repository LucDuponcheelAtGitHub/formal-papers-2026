# A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover (`arXiv:2605.10031`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Amey Bhangale and Yezhou Zhang,
*"A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover"* (`arXiv:2605.10031`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A 4.509-Approximation Algorithm for Generalized Min Sum Set Cover*
- **Author(s)**: Amey Bhangale, Yezhou Zhang
- **Copyright**: Copyright © 2026 Amey Bhangale, Yezhou Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10031 (`arXiv:2605.10031v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2605_10031` and are re-exported from
`Papers/arxiv_2605_10031.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `GMSSCInstance`, `IsMLSC`, schedules, cover times, Knapsack Cover LP (`LPFeasible`, `IsNormalizedLP`, `tightU`, `exists_lpOptimal`), prefix sums, and causal kernels (`gmsscKernel`, `mlscKernel`). |
| `RoundingDefs.lean` | Algorithm 1 (`kernelAlphaPointRounding`) on the product probability space `RoundingSpace V` with `roundingMeasure V`, tentative slots `τ(v)`, `Cov_τ(e)`, uncovered probabilities `p_t(e)`, and surrogates `c_z(e)`. |
| `HoeffdingBound.lean` | **Lemma 2.1** (`lemma_hoeffding_bound`): Hoeffding's lower-tail bound for sums of independent Bernoulli random variables via `TauCeti.Probability.poissonBinomialMeasure`. |
| `TailBound.lean` | **Theorem 2.2** (`thm_newtailbound`): exponential upper bound `P^k(x)` (`tailBoundFn` / `tailBoundSmooth`), Section 4 Binomial-to-Poisson lemma (`binomTail_le_poissonTail`), counterexample witness (`binomTail_gt_poissonTail_counterexample`), and Poisson-to-exponential bound (`poissonTail_le_exp_sqrt`). |
| `ConvexOpt.lean` | **Fact 2.4** (`fact_compact`), **Claim 2.5** (`claim_max_point`), and **Lemma 2.6** (`lemma_max_point`): ratio maximization on compact convex domains and single-support-point reduction for arbitrary antitone tail envelopes. |
| `IntegralBound.lean` | **Claim (`claim_max_integral`)**, multi-jump piecewise envelope `multiJumpEnv`, recursive telescoping (`multiJumpEnv_integral_le`), and numerical verification at `β = 2.043` (`exp_one_le_ratio_betaGMSSC`, `gmssc_ratio_le_4509`). |
| `RoundingExpectation.lean` | Measurability and integrability of Algorithm 1, coordinate independence under `alphaMeasure V`, tail-bound bridge (`uncoveredProb_le_tailBoundSmooth`), unified expectation bound `E[Cov_σ(e)] ≤ C · c_z(e)` (`expect_coverTime_le_mul_roundedEdgeCost`), and probabilistic-method schedule extraction. |
| `GMSSCAnalysis.lean` | **Lemma 2.3** (`lemma_E_cov_tau_and_c_z`), **Lemma 2.7** (`lemma_E_cov_sigma_and_E_cov_tau`), and **Theorem 1.1** (`thm_main`): `4.509`-approximation for Generalized Min Sum Set Cover. |
| `MLSCAnalysis.lean` | Section 3 lemmas (`lemma_mlsc_c_z`, `lemma_mlsc_E_cov_sigma`) and **Theorem 1.2** (`thm_main2`): `2`-approximation for Min Latency Set Cover. |
| `Witnesses.lean` | Concrete non-degenerate joint-hypothesis witnesses on 4-vertex multi-hyperedge GMSSC and MLSC instances (`sampleGMSSCInstance`, `sampleMLSCInstance`, `witness_thm_main`, `witness_thm_main2`, `witness_claim_max_integral`). |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_10031.*`) |
| :--- | :--- |
| Algorithm 1 (`\label{alg:round}`, `main.tex:181`) | `kernelAlphaPointRounding`, `roundingMeasure` |
| Theorem 1.1 (`\label{thm:main}`, `main.tex:93`, `644`) | `thm_main`, `gmssc_approx_of_lp`, `gmssc_approx_of_lp_param` |
| Theorem 1.2 (`\label{thm:main2}`, `main.tex:101`, `706`) | `thm_main2`, `mlsc_approx_of_lp_param` |
| Lemma 2.1 (`\label{lemma:Hoeffdingbound}`, `main.tex:226`) | `lemma_hoeffding_bound` |
| Theorem 2.2 (`\label{thm:newtailbound}`, `main.tex:252`, `719`) | `thm_newtailbound`, `tailBoundSmooth`, `tailBoundFn`, `tailBoundSmooth_strictMono_at_one`, `tailBoundSmooth_strictAnti_at_two` |
| Lemma 2.3 (`\label{lemma:E_cov_tau_and_c_z(e)}`, `main.tex:324`) | `lemma_E_cov_tau_and_c_z` |
| Fact 2.4 (`\label{fact:compact}`, `main.tex:380`) | `fact_compact` |
| Lemma 2.6 (`\label{lemma:max_point}`, `main.tex:391`) | `lemma_max_point` |
| Claim 2.5 (`\label{claim:max_point}`, `main.tex:438`) | `claim_max_point` |
| Claim (`\label{claim:max_integral}`, `main.tex:559`) | `claim_max_integral`, `multiJumpEnv_integral_le` |
| Lemma 2.7 (`\label{lemma:E_cov_sigma_and_E_cov_tau}`, `main.tex:634`) | `lemma_E_cov_sigma_and_E_cov_tau` |
| Section 3 Lemma 1 (`main.tex:662`) | `lemma_mlsc_c_z` |
| Section 3 Lemma 2 (`main.tex:694`) | `lemma_mlsc_E_cov_sigma` |
| Section 4 Lemma (`main.tex:726`) | `binomTail_le_poissonTail` (see Formalization Notes) |
| Section 4 Claim (`main.tex:731`) | `poissonTail_le_exp_sqrt` |

## Scope & Implementation Notes

- **Piecewise-antitone generality in Claim 2.5 and Lemma 2.6 (`main.tex:377–478`)**:
  In Section 2.3, the multi-jump envelope `multiJumpEnv k δ` (combining shifted branches `P^i` across
  jump points `1 + δ_i`) is antitone and bounded in `[0, 1]`, with downward jump discontinuities at
  the switch points rather than global `C^2` smoothness. In `ConvexOpt.lean`, `claim_max_point` and
  `lemma_max_point` are proved via an exact differentiability-free Fubini increment identity that
  requires only antitonicity on `[1, ∞)`, bounds `0 ≤ P ≤ 1`, and integrability of `P(y) e^{y/β}`
  on `(1, ∞)`, applying directly to `multiJumpEnv k δ`.
- **Algorithmic scope**:
  The formalization proves the exact randomized approximation guarantees of Algorithm 1 (with
  independent `Uniform(0, 1]` draws and tie-breakers) relative to both any normalized Knapsack
  Cover LP solution and the optimal integral cover time (`exists_lpOptimal`, `thm_main`,
  `thm_main2`), together with the resulting deterministic schedule bounds. Polynomial-time runtime
  analysis of solving the Knapsack Cover LP via the ellipsoid method (cited in Section 2.1 from
  Bansal et al., SODA 2021) is not modeled in Lean.

## Formalization Notes

1. **Threshold hypothesis in the Section 4 Binomial-to-Poisson lemma (`main.tex:726`, `arXiv:2605.10031`)**:
   In Section 4 (`main.tex:726`), the auxiliary Binomial-to-Poisson comparison (attributed to
   Bansal et al., SODA 2021, Lemma 29, and originally Anderson–Samuels 1967) is stated in display
   form for `λ = n p` without repeating the threshold condition `k ≤ λ` (equivalently `x ≥ 1` for
   `λ = k x`). The standalone inequality fails when `k > λ`: for `n = 2`, `p = 1/2`, `λ = 1`, and
   `k = 2`, the binomial lower tail equals `3/4` while the Poisson lower tail equals `2 e^{-1} < 3/4`.
   This is witnessed under standard Lean axioms by
   `Papers.arxiv_2605_10031.binomTail_gt_poissonTail_counterexample`. Within the proof of
   Theorem 2.2 (`main.tex:724`), the condition `x ≥ 1` (hence `k ≤ k x = λ`) is explicitly in force,
   so `Papers.arxiv_2605_10031.binomTail_le_poissonTail` restores the sharp hypothesis
   `(k : ℝ) ≤ (n : ℝ) * p` and the proof of Theorem 2.2 (`thm_newtailbound`) goes through verbatim.
