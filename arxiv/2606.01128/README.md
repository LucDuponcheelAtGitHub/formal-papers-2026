# Local MixVR: Breaking the Communication-Sample Dependence in Distributed Learning (`arXiv:2606.01128v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algorithms, auxiliary inequalities, convergence bounds, stochastic error decomposition, and main convergence theorem of *Local MixVR: Breaking the Communication-Sample Dependence in Distributed Learning* (`arXiv:2606.01128v1`, staged `.source/main.tex`).

All definitions, algorithms, lemmas, headline **Theorem 3.2** (`thm:final`, unmodified with the exact step size of `main.tex:651`), two formal counterexample disproofs for intermediate lemmas (`lem:dist` and `lem:error-bound`) paired with sharp repairs, and a non-degenerate multi-worker 2D joint-hypothesis witness are proved unconditionally under standard Lean axioms with zero `sorry`.

## Source & Attribution

- **Title**: *Local MixVR: Breaking the Communication-Sample Dependence in Distributed Learning*
- **Author(s)**: Tehila Dahan, Bassel Hamoud, Roie Reshef, Martin Jaggi, Kfir Y. Levy
- **Copyright**: Copyright © 2026 Tehila Dahan, Bassel Hamoud, Roie Reshef, Martin Jaggi, Kfir Y. Levy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01128 (`arXiv:2606.01128v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Modules

All declarations live in `namespace Papers.arxiv_2606_01128` across the concrete modules below.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Algorithms 1–3 (`mu2SgdStep`, `accumulationStep`, `localMixVRStep`, `localMixVRRun`), step/averaging schedules (`betaSched`, `gammaSched`, `etaSched`, `alphaCum`), synchronization combinatorics (`isSync`, `numSyncs`, `lastSync`, `kLoc`, `kAvg`), product probability space (`SampleSpace`, `sampleMeasure`), 1-indexed accessors, and `tildeDSq` / `tildeDSqPathwise`. |
| `Smoothness.lean` | Hilbert identities, expected-risk differentiability/unbiasedness/`L`-smoothness (`main.tex:374`), `eq:Main` → `eq:sigmal` (`main.tex:695-702`), **Lemma A.1** (`lemma_smooth_functions`), co-coercivity at a global minimizer, **Lemma C.1** (`lemma_generic`), and **Lemma C.2** (`lemma_average`). |
| `AnytimeAndBound.lean` | **Lemma C.3** (`lemma_anytime`, `lemma_anytime_cocoercive`) and **Lemma D.1** (`lemma_bound_grad`, `lemma_bound`). |
| `Convergence.lean` | Pathwise repaired **Lemma D.2** (`lemma_dist_x_pathwise_alpha`, `lemma_dist_x_pathwise`, `lemma_dist_bx_pathwise`), pathwise repaired **Lemma D.3** (`lemma_diff_pathwise`), and pathwise **Lemma F.1** (`lemma_regret_bound_pathwise_tight`, `lemma_regret_bound_pathwise`). |
| `Filtration.lean` | Canonical coordinate filtration (`coordFiltration`), adaptedness and measurability of Algorithm 3 iterates (`measurable_coordFiltration_localMixVRRun`, `measurable_localMixVRRun`), and `L²`/`L¹` integrability (`memLp_localMixVRRun`, `memLp_iter_quantities`, `integrable_gap_of_memLp`). |
| `Probability.lean` | Algebraic error unrolling (`lemma_unroll_error_algebra`), genuine Mathlib `Martingale` structure (`martingale_xi_partial_sum`), cross-time/cross-worker orthogonality, and **Lemma E.1** (`lemma_unroll_error`). |
| `ExpectationBounds.lean` | Minibatch variance reduction (`integral_batch_norm_sq_le`, `integral_norm_sq_vIter_le`, `integral_norm_sq_vIter_sub_vTildeIter_le`) and expectation forms of repaired **Lemma D.2** (`lemma_dist_alpha`, `lemma_dist`), repaired **Lemma D.3** (`lemma_diff_alpha`, `lemma_diff`), and **Lemma F.1** (`lemma_regret_bound_tight`, `lemma_regret_bound`). |
| `ErrorBound.lean` | Unified parameterized stochastic noise bound (`lemma_error_bound_general`) and three instantiations of repaired **Lemma 3.1** (`lemma_error_bound_exact_rhs`, `lemma_error_bound_exact_coeff`, `lemma_error_bound_for_main`). |
| `MainTheorem.lean` | Exact step size `theoremFinalEta` (`main.tex:651`) and unmodified **Theorem 3.2** (`thm:final`) in both explicit-constant (`theorem_final_explicit`, `main.tex:1281`) and uniform-constant `O(·)` (`theorem_final`, `main.tex:653`) forms. |
| `HuberInterval.lean` | 1-smooth convex Huber loss API (`huberLoss`, `huberGrad`) and checkpointed, kernel-verified fixed-point integer interval arithmetic enclosure for the deterministic 1D Huber trajectory (`detHuber_dist_cert`, `detHuber_error_bound_cert`). |
| `Counterexamples.lean` | Formal disproofs `counterexample_lemma_dist_unrepaired` and `counterexample_lemma_error_bound_unrepaired`, plus the non-degenerate 2D multi-worker joint witness `nonvacuity_witness_theorem_final`. |

### Upstream Declarations Reused

- `CslibFrontier.MachineLearning.LossMinimization.Basic`: `Cslib.MachineLearning.trueRisk`
- `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv`: gradient Lipschitz upper bound
- `CslibFrontier.Foundations.Analysis.Convex.FirstOrder`: first-order convexity characterization
- `CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate`: `integral_apply_eval_eq_integral_integral`
- `TauCeti.MeasureTheory.Function.L2Space`: `MemLp.integrable_inner`
- `TauCeti.Analysis.Calculus.Gradient`: `TauCeti.hasGradientAt_inner_const_left`, `HasDerivAt.comp_hasGradientAt`
- `Mathlib`: Hilbert spaces (`InnerProductSpace`, `EuclideanSpace`), `HasGradientAt`, `ConvexOn`, `Measure.pi`, `Filtration`, `Martingale`, `MemLp`.

## 1:1 Source Coverage

| Source item (`main.tex`, `arXiv:2606.01128v1`) | Lean declaration(s) in `Papers.arxiv_2606_01128` | Status |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:mu2`, `main.tex:384-396`) | `mu2SgdStep` | Faithful |
| Algorithm 2 (`alg:accumulation`, `main.tex:501-518`) | `accumulationStep` | Faithful |
| Algorithm 3 (`alg:local-mu2`, `main.tex:592-628`) | `LocalMixVRState`, `localMixVRStep`, `localMixVRRun` | Faithful |
| Smoothness & unbiasedness of `f` (`main.tex:374`) | `hasGradientAt_trueRisk`, `gradient_trueRisk`, `lipschitzWith_gradient_trueRisk` | Faithful |
| Smoothness variance `σ_L ∈ [0, L]` (`main.tex:695-702`) | `bounded_smoothness_variance_of_lipschitz` | Faithful |
| Lemma A.1 (`lem:smooth-functions`, `main.tex:704-719`) | `lemma_smooth_functions` | Faithful |
| Lemma C.1 (`lem:Generic`, `main.tex:746-763`) | `lemma_generic`, `lemma_generic_factor` | Faithful |
| Lemma C.2 (`lem:average`, `main.tex:765-776`) | `lemma_average` | Faithful |
| Lemma C.3 (`lem:anytime`, `main.tex:779-852`) | `lemma_anytime`, `lemma_anytime_cocoercive` | Faithful |
| Lemma D.1 (`lem:Bound`, `main.tex:856-945`) | `lemma_bound_grad`, `lemma_bound` | Faithful |
| Lemma D.2 (`lem:dist`, `main.tex:947-999`) | `lemma_dist_alpha`, `lemma_dist`, `lemma_dist_x_pathwise`, `lemma_dist_bx_pathwise`, `counterexample_lemma_dist_unrepaired` | Repaired (see Formalization Notes) |
| Lemma D.3 (`lem:diff`, `main.tex:1001-1034`) | `lemma_diff_alpha`, `lemma_diff`, `lemma_diff_pathwise` | Repaired (inherits Lemma D.2) |
| Lemma E.1 (`lem:unroll-error`, `main.tex:1038-1057`) | `lemma_unroll_error_algebra`, `martingale_xi_partial_sum`, `lemma_unroll_error` | Faithful |
| Lemma 3.1 (`lem:error-bound`, `main.tex:634-641`) | `lemma_error_bound_general`, `lemma_error_bound_exact_rhs`, `lemma_error_bound_exact_coeff`, `lemma_error_bound_for_main`, `counterexample_lemma_error_bound_unrepaired` | Repaired (see Formalization Notes) |
| Lemma F.1 (`lem:reg-mu`, `main.tex:1231-1261`) | `lemma_regret_bound_tight`, `lemma_regret_bound`, `lemma_regret_bound_pathwise_tight`, `lemma_regret_bound_pathwise` | Faithful |
| Theorem 3.2 (`thm:final`, `main.tex:649-656, 1281`) | `theoremFinalEta`, `theorem_final_explicit`, `theorem_final` | Faithful (unmodified) |
| Joint non-vacuity witness (`M = 2, R = 2, K = 4, E = ℝ²`) | `nonvacuity_witness_theorem_final` | Verified |

## Formalization Notes

This formalization matches the staged `arXiv:2606.01128v1` manuscript (`.source/main.tex`), including its `v1` step size `η = min(1 / (8 L T), D₁ / (√6 T √(σ² + 16 σ_L² D₁²) √(2 K_loc + 3 T / M)))` (`main.tex:651`), `2 K_loc + 3 t / M` error-bound coefficient (`main.tex:634-641`), and explicit bound `64 L D₁² / (K R) + 8 D₁ (σ + 4 σ_L D₁) (5 / (√K R) + 6 / √(M K R))` (`main.tex:1281`). During formalization, two intermediate step-size/constant refinements were required; **headline Theorem 3.2 (`thm:final`, `main.tex:649-656, 1281`) holds completely unmodified** because its prescribed step size `η ≤ 1 / (8 L T)` already satisfies the tightened intermediate condition.

1. **Step-size condition and expectation in Lemma D.2 (`lem:dist`, `main.tex:947-955`) and Lemma D.3 (`lem:diff`, `main.tex:1001-1008`)**:
   - In the proof of `lem:dist` (`main.tex:976-980`), `lem:anytime` is invoked to cancel the cumulative sum `+(2 L η / M) ∑_i ∑_{t=1}^T t² Δ_t^(i)` under `η ≤ 1 / (2 L)`. However, `lem:anytime` supplies only a single terminal term `-(1 / (2 M)) ∑_i T² Δ_T^(i)`, and the left-hand sides of `lem:dist` and `lem:diff` omit expectations while `D̃_t²` (`main.tex:954`) is defined with expectations.
   - **Formal counterexample**: `Papers.arxiv_2606_01128.counterexample_lemma_dist_unrepaired` constructs a deterministic 1-smooth pointwise-convex Huber loss on `ℝ` (`δ = 31 / 1250`, `L = 1`, `M = 1`, `K = 1`, `σ = 1 > 0`, `σ_L = 0`, `x₀ = 1`, `xStar = 0`, `η = 1 / 2 = 1 / (2 L)`) satisfying all standing and local hypotheses of `lem:dist`, yet violating `lem:dist` both pathwise and in expectation at `t = 50` (`‖x_{50} - xStar‖² > 2.15 > 2 = D̃_{50}²`).
   - **Sharp repair**: Strengthening `η ≤ 1 / (2 L)` to `∀ k, 1 ≤ k → k < T → η ≤ 1 / (2 L k)` (in particular `η ≤ 1 / (2 L T)`, which is already satisfied with room to spare by Theorem 3.2's `η ≤ 1 / (8 L T)`) and using co-coercivity at `xStar` inside `lemma_anytime_cocoercive` recovers the exact stated bounds of `lem:dist` (`lemma_dist`, `lemma_dist_x_pathwise`, `lemma_dist_bx_pathwise`) and `lem:diff` (`lemma_diff`, `lemma_diff_pathwise`), including expectations on the left-hand sides.

2. **Step-size condition and constant factor in Lemma 3.1 (`lem:error-bound`, `main.tex:634-641, 1184`)**:
   - `lem:error-bound` inherits the `η ≤ 1 / (2 L)` condition from `lem:dist` and also drops a factor of `2` at `main.tex:1184` (`16 D̃_τ² / (τ + 1)²` vs. `8 D̃_τ² / τ²` after applying `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²` and `lem:dist`).
   - **Formal counterexample**: `Papers.arxiv_2606_01128.counterexample_lemma_error_bound_unrepaired` constructs a 1-smooth pointwise-convex stochastic Huber objective `(1 - 2 ε) H_δ(x) + ε (1 + s(z)) H_1(x)` on `ℝ` with `Bool`-valued uniform perturbations (`δ = 11 / 1000`, `L = 1`, `M = 1`, `K = 1`, `x₀ = 1`, `xStar = 0`, `σ = σ_L = ε > 0`, `η = 1 / 2 ≤ min(1 / (2 L), 1 / (8 σ_L t √(2 K_loc + 3 t / M)))`) satisfying all standing and local hypotheses of `lem:error-bound` (including pointwise convexity `∀ z, ConvexOn ℝ Set.univ (f_stoch · z)`), yet strictly exceeding the stated bound `(2 K_loc + 3 t / M)(2 σ² + 32 σ_L² D₁²)` at `t = 775`.
   - **Sharp repairs**: Replacing `η ≤ 1 / (2 L)` by `∀ k, 1 ≤ k → k < T → η ≤ 1 / (2 L k)`, `lemma_error_bound_general` proves the parameterized family of bounds yielding:
     - `lemma_error_bound_exact_rhs`: recovers the **exact** right-hand side `(2 K_loc + 3 t / M)(2 σ² + 32 σ_L² D₁²)` under `η ≤ 1 / (13 σ_L t √(2 K_loc + 3 t / M))`;
     - `lemma_error_bound_exact_coeff`: keeps the paper's exact `1 / (8 σ_L t √(2 K_loc + 3 t / M))` branch with right-hand side `(2 K_loc + 3 t / M)(6 σ² + 96 σ_L² D₁²)`;
     - `lemma_error_bound_for_main`: tailored directly to Theorem 3.2's `η` (`main.tex:651`), yielding the unmodified headline convergence guarantee `theorem_final_explicit` and `theorem_final`.
