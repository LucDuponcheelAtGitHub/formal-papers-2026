# Formalization of `arXiv:2608.05463v1` (BMTA)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Source Refutation Notice**: Two headline results in `arXiv:2608.05463v1` — **Lemma 1**
> (`lem:contraction`, `Sections/06-Proof_Sketch.tex:16-24`,
> `Sections/10-Appendix3.tex:287-846`) and **Theorem 1** (`thm:main`,
> `Sections/05-Analysis.tex:47-88`) — are mathematically false as stated because `factorDist` is
> `GL(r₁) × GL(r₂)`-invariant whereas the un-preconditioned gradient descent update `bmtaStep` is
> only `O(r₁) × O(r₂)`-equivariant (`Sections/05-Analysis.tex:13-19` also fails for non-orthogonal
> `GL(r_k)` transformations). All definitions, upstream lemmas, repaired perturbation/alignment
> bounds (`Definitions 1–3`, `Algorithm 1`, `Lemmas 2–8`), counterexamples to the 7 local
> discrepancies, joint standing-hypothesis non-vacuity, and standard-Lean-axioms disproofs of
> `Lemma 1` and `Theorem 1` are formalized here; no conditional `(hFalse : ...) → MainThm` wrappers
> are emitted. See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Structured Tensor Approximation from Lateral Slice Sampling via Basis and Manifold Priors*
- **Author(s)**: Jeongmin Chae, Usama Saleem, Selin Bac, Shaama Mallikarjun Sharada, Urbashi Mitra
- **Copyright**: Copyright © 2026 Jeongmin Chae, Usama Saleem, Selin Bac, Shaama Mallikarjun Sharada, Urbashi Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05463 (`arXiv:2608.05463v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

- **Canonical Upstream Reuse**: Spectral norms, singular values, Moore–Penrose pseudoinverses,
  Kronecker products, and Tucker decomposition interfaces are imported directly from `Mathlib` and
  existing `PaperLib` leaves (`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`,
  `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`,
  `PaperLib.LinearAlgebra.TensorProduct.Rank`, `PaperLib.LinearAlgebra.Matrix.Kronecker`).
- **Source Figures & Non-Theorem Sections**: All seven figure files referenced in the TeX source
  (`Figures/*.png`) were inspected: the three structural diagrams
  (`Figures/tensor_unfolding2.png` `fig:def1`, `Figures/Tucker.png` `fig:def3`,
  and `Figures/slice_based_sampling.png` `fig:lateral`) illustrate mode-`n` fiber
  unfolding/folding, 3-mode Tucker decomposition, and horizontal/lateral/frontal slice geometries,
  matching `unfold{1,2,3}`/`fold{1,2,3}`, `tuckerProd3`, and `sampledLateralSlices` in `Defs.lean`
  and `TensorAlgebra.lean`; the remaining four PNGs (`Figures/d_nmse2_bmta.png`,
  `Figures/noise_nmse_bmta.png`, `Figures/varying_global_bmta.png`,
  `Figures/radio_map_rec_bmta.png`) are empirical NMSE simulation plots and radio-map visuals in
  `Sections/07-Numerical_Experiment.tex`. `Sections/07-Numerical_Experiment.tex` and
  `Sections/08-Conclusion.tex` contain no formal mathematical theorems.

## Formalization Notes

Every counterexample, repair, non-vacuity witness, and refutation below is proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) against `arXiv:2608.05463v1`.

### Refuted Headline Results

1. **Lemma 1 (`lem:contraction`, `Sections/06-Proof_Sketch.tex:16-24`, `Sections/10-Appendix3.tex:287-846`, `arXiv:2608.05463v1`)**
   - **Claimed statement**: Under `dist(F̂_t, F) ≤ ε_1 σ_min` (`0 < ε_1 < 1`), step size `η` in
     `((1 - 1/√2) / (2 min_k σ_min²(Σ_k)), max { 1 / (2 min_k σ_max²(Σ_k)), 1 / (1 + γ² (1 + τ)^{10}) })`,
     and `γ (1 + ε_1 σ_min) ≤ 1`, one step of the BMTA update (`eq:grad_G`, `eq:iterates`) satisfies
     `dist²(F̂_{t+1}, F) ≤ ρ · dist²(F̂_t, F) + O(ε_1² + ‖α E_{Q̂S,(1)} + β E_{CΛ̂_Ω,(1)}‖_F²)` for some
     `0 < ρ < 1`.
   - **Mathematical obstruction**: As shown in `Papers.arxiv_2608_05463.factorDist_groupActFactor`
     and `Papers.arxiv_2608_05463.counterexample_nonorthogonal_gl_equivariance`, the distance
     `factorDist` is invariant under the non-compact group `GL(r_1) × GL(r_2)`, whereas
     un-preconditioned alternating gradient descent `bmtaStep` is equivariant only under the
     orthogonal subgroup `O(r_1) × O(r_2)` (gradients transform contravariantly via `Q^{-⊤}` rather
     than `Q`). Acting on a near-truth initialization `F_base` by `Q = diag(λ, λ) ∈ GL(r_1)`
     preserves `factorDist(F̂, F) = factorDist(F_base, F) ≤ ε_1 σ_min` while amplifying the
     un-preconditioned update asymmetrically (`~ λ^8` in reconstructed tensor error).
   - **Formal refutation & standing-hypothesis non-vacuity**:
     - `Papers.arxiv_2608_05463.exists_joint_standing_bmta_instance` (`RefutationResults.lean`)
       constructs a non-degenerate `2 × 2 × 2` rank-`(2, 2, 2)` ground-truth system `refGroundTruth`
       jointly inhabiting all standing assumptions (`IsGroundTruthTucker`, compact SVD of `S`,
       `σ_min²(Ψ U_S) ≥ 1/√2`, `κ = 1 ∈ (0, 1]`, sample complexity, coincidence of
       `basisCoeffLeastSquares` and `basisCoeffEst`, zero errors `E_{Q̂S} = 0` and `E_{CΛ̂_Ω} = 0`,
       `γ (1 + ε_1 σ_min) ≤ 1`, and valid step sizes in both `max` and `min` intervals).
     - `Papers.arxiv_2608_05463.refute_lem_contraction_all_hypotheses` (`RefutationResults.lean`)
       proves that on `refGroundTruth`, for every `ε_1 ∈ (0, 1)` with `γ (1 + ε_1 σ_min) ≤ 1`, every
       `η` in Lemma 1's interval, every `ρ ∈ (0, 1)`, and every `O(·)` constant `K : ℝ`, there
       exists an initialization `F̂` satisfying `factorDist F̂ F ≤ ε_1 σ_min` (and `< min 1 σ_min`)
       whose next iterate `bmtaStep ... F̂` strictly violates the contraction inequality.
   - **Secondary proof note (`Sections/10-Appendix3.tex:729`)**: The appendix proof of Lemma 1
     expands the core update with `(1 - η)` (corresponding to step size `η / 2` in `gradG` rather
     than the common step size `η` in `eq:iterate_g` at `Sections/04-Problem_Formulation.tex:154`).
     Because the `GL(r_1) × GL(r_2)` blow-up holds for all `η > 0`, this factor-of-2 difference does
     not rescue Lemma 1.

2. **Theorem 1 (`thm:main`, `Sections/05-Analysis.tex:47-88`, `arXiv:2608.05463v1`)**
   - **Claimed statement**: Combining Lemmas 1, 2, and 3, Theorem 1 asserts linear convergence of
     `‖(X̂_1^t, X̂_2^t, X̂_1^t)·Ĝ^t - H‖_F` for all `t > 0` with probability `1 - δ` under the same
     `GL(r_1) × GL(r_2)`-invariant initialization assumption `dist(F̂_0, F) ≤ ε_1 σ_min` and
     un-preconditioned updates `bmtaIterate`.
   - **Mathematical obstruction**: Directly inherits the `GL(r_1) × GL(r_2)` invariance vs
     `O(r_1) × O(r_2)` equivariance obstruction from Lemma 1. Even when `d = n = 2` (100% lateral
     slice sampling, `E_{Q̂S} = 0`, `E_{CΛ̂_Ω} = 0`), scaling `F̂_0` along the `GL(r_1) × GL(r_2)`
     ground-truth neighborhood forces the `t = 1` tensor error above the stated bound for every
     sample subset `Ω`.
   - **Formal refutations (`RefutationResults.lean`)**:
     - `Papers.arxiv_2608_05463.refute_thm_main_gl_scaling` refutes Theorem 1 at `t = 1 > 0` (with
       repaired Eq. (7) least-squares estimator `basisCoeffLeastSquares` and
       `γ (1 + ε_1 σ_min) ≤ 1`) for all `ε_1, ε_2, δ ∈ (0, 1)`, all `η` in Theorem 1's `max`
       interval, all `ρ ∈ (0, 1)`, and all `O(·)` constants `K : ℝ` (yielding empirical success
       probability `0 < 1 - δ`).
     - `Papers.arxiv_2608_05463.refute_thm_main_stricter_min_stepsize` proves that Theorem 1
       remains false even if `max` in the step-size upper bound is tightened to the non-empty `min`
       interval (for `0 < ε_1 ≤ 1/10`) and the `4/3` factor from Lemma 2 is replaced by any
       constant `C_lift : ℝ`.

- **Downstream dependents**: None beyond the directly refuted Lemma 1 (`lem:contraction`) and
  Theorem 1 (`thm:main`) above; all remaining compiled definitions, algorithm steps, and
  lemmas (`Definitions 1–3`, `Algorithm 1`, `Lemmas 2–8`) are formalized in full (with
  `Eq. (7)`/`Algorithm 1` line 4, `Lemma 2`, `Lemma 5`, `Lemma 6`, and `Lemma 8` proved in
  sharp/repaired form and paired with explicit counterexamples to their printed discrepancies).

### Local Discrepancies & Repaired Statements

1. **Factor gradient sign (`eq:grad_X`, `Sections/04-Problem_Formulation.tex:163`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: The printed equation for `∇_{X_n} f(G, X_1, X_2)` carries `- 2 X_n (B_n B_nᵀ)`
     instead of `+ 2 X_n (B_n B_nᵀ)` (whereas the proof of Lemma 1 at
     `Sections/10-Appendix3.tex:442-460` uses `+ 2 X_n (B_n B_nᵀ)`).
   - **Repair & directional-derivative verification**: `Papers.arxiv_2608_05463.gradX1` and
     `Papers.arxiv_2608_05463.gradX2` (`Defs.lean`) use `+ 2 X_n (B_n B_nᵀ)`. In
     `TensorAlgebra.lean`, `hasDerivAt_bmtaObjective_G`, `hasDerivAt_bmtaObjective_mode1`,
     `hasDerivAt_bmtaObjective_X1`, `hasDerivAt_bmtaObjective_X1_of_sym`, and
     `hasDerivAt_bmtaObjective_X2` verify the exact directional derivatives of `bmtaObjective`
     (including that `gradX1` is the exact mode-1 partial gradient and equals half the full symmetric
     `X₁` gradient when `Q̂, C, G` are mode-1/3 symmetric).
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_gradX1_printed_sign`
     (`Counterexamples.lean`) shows that for `1 × 1 × 1` `Q̂ = 0`, `C = 0`, `α = 1/2`, `G = 1`,
     `X_1 = X_2 = [1]`, the printed direction `Papers.arxiv_2608_05463.printedGradX1` equals `[-2]`
     and strictly increases `bmtaObjective` at step size `η = 1/4` (`1 < 81/16`), while `gradX1`
     equals `[2]` and strictly decreases `bmtaObjective` (`1/16 < 1`).

2. **Non-orthogonal `GL(r_k)` iterate equivariance (`Sections/05-Analysis.tex:13-19`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: The text states that un-preconditioned gradient descent iterates (`eq:iterates`)
     are equivariant under arbitrary `Q_k ∈ GL(r_k)`.
   - **Repair**: `TensorAlgebra.lean` proves `GL(r_1) × GL(r_2)` invariance of the tensor and
     objective (`tensor_groupActFactor`, `bmtaObjective_groupActFactor`) and `O(r_1) × O(r_2)`
     equivariance of all gradients and iterates (`gradG_orthogonalAct`, `gradX1_orthogonalAct`,
     `gradX2_orthogonalAct`, `bmtaStep_orthogonalAct`, `bmtaIterate_orthogonalAct`).
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_nonorthogonal_gl_equivariance`
     (`Counterexamples.lean`) takes `Q = [2] ∈ GL(1, ℝ)`, `R = [1]`, `F = ([1], [1], 1)`, `η = 1/4`
     and exhibits `(bmtaStep ... (groupActFactor Q R F)).X_1 0 0 = -41/4 ≠ 7/4 = (groupActFactor
     Q R (bmtaStep ... F)).X_1 0 0`.

3. **Omitted `σ_min ≤ 1` bound in Lemma 6 (`eq:b3`, `Sections/10-Appendix3.tex:78`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: Combining `T_1 ≤ 2 ε_1 σ_min + ε_1² σ_min²` and `T_2 ≤ ε_1 (1 + ε_1 σ_min)²`
     gives `ε_1 + 2 ε_1 σ_min + 2 ε_1² σ_min + ε_1² σ_min² + ε_1³ σ_min²`. Collapsing this to
     `3 ε_1 + 4 ε_1² σ_min + 2 ε_1³ σ_min²` requires `σ_min ≤ 1`.
   - **Repair**: `Papers.arxiv_2608_05463.aligned_xcheck_sub_xbar_bound_exact` proves the exact
     5-term polynomial bound for all `σ_min > 0`, and
     `Papers.arxiv_2608_05463.aligned_xcheck_sub_xbar_bound` proves the printed bound under the
     explicit hypothesis `tensorSigmaMin F.tensor ≤ 1` (`PerturbationBounds.lean`).
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_spec_bound_b3_without_sigmaMin_le_one`
     (`Counterexamples.lean`) exhibits `F = ([1], [1], 59999/100)` (`σ_min = 599.99 > 1`),
     aligned `F̂ = ([4], [3], 600)`, `ε_1 = 1/100` satisfying `factorDist F̂ F ≤ ε_1 σ_min` while
     `‖(X̌_1 - X̄_1) Σ_1⁻¹‖_2 = 660001 / 59999 > 3 ε_1 + 4 ε_1² σ_min + 2 ε_1³ σ_min²`.

4. **Leading constant in Lemma 2 (`lem:tentofac`, `Sections/06-Proof_Sketch.tex:30-34`, `Sections/10-Appendix3.tex:865`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: The proof bounds `‖Δ_{X̂_1}‖_F + ‖Δ_{X̂_2}‖_F + ‖Δ_{Ĝ}‖_F ≤ dist(F, F̂)`
     without the Cauchy–Schwarz factor and bounds `τ² + 2 τ + 2 ≤ (4/3)(1 + τ)³`, which fails near
     `τ = ε_1 σ_min = 0` (where the exact Cauchy–Schwarz constant for weights `(2, 1, 1)` is
     `√6 > 2 > 4/3`).
   - **Repair**: `TensorToFactor.lean` proves `tensor_error_le_factor_dist` with the sharp global
     constant `√6` for all `τ ≥ 0`, `tensor_error_le_factor_dist_two_of_le` (`2` when `1/8 ≤ τ`),
     and `tensor_error_le_factor_dist_four_thirds` (`4/3` when `1/2 ≤ τ`), plus the un-aligned
     global polynomial bound `tensor_error_le_poly_of_alignCostSq`.
   - **Counterexamples**: `Papers.arxiv_2608_05463.counterexample_tentofac_constant_four_thirds`
     and `Papers.arxiv_2608_05463.counterexample_tentofac_constant_two` (`Counterexamples.lean`).

5. **Omitted `dist < 1` bound in Lemma 8 (`lem:inf`, `Sections/10-Appendix3.tex:272-278`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: Lemma 8 claims existence of optimal alignment matrices
     `(Q, R) ∈ GL(r_1) × GL(r_2)` under `dist(F̂, F) < σ_min`. When `σ_min > 1`,
     `dist(F̂, F) < σ_min` alone does not keep minimizing sequences away from the boundary of
     `GL(r_k)` (where `X̂_k Q_k` can lose full column rank while staying at distance `< σ_min` from
     orthonormal `X_k`).
   - **Repair**: `Papers.arxiv_2608_05463.exists_optimal_alignment` (`OptimalAlignment.lean`)
     proves attainment under `factorDist F̂ F < min 1 (tensorSigmaMin F.tensor)`.
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_inf_without_dist_lt_one`
     (`Counterexamples.lean`) exhibits `F = ([1], [1], 2)` (`σ_min = 2 > 1`) and `F̂ = ([0], [1], -1)`
     satisfying `factorDist F̂ F = √2 < 2 = σ_min`, yet `2 < alignCostSq F̂ F Q R` for all
     `(Q, R) ∈ GL(1) × GL(1)` and `factorDistSq F̂ F = 2` is unattained.

6. **Printed closed-form basis estimator (`eq:Qhat`, Alg. 1 line 4, `Sections/04-Problem_Formulation.tex:87-92,123`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: Eq. (7) (`eq:Qhat`) defines
     `Q̂ = argmin_{Q̄} ‖C_(2) - Ψ (Q̄ ×₂ S)_(2)‖_F²`, and both `Sections/04-Problem_Formulation.tex:91`
     and `Algorithm 1` line 4 (`L123`) assert the closed-form solution
     `Q̂ = fold₂(Ψ† C_(2)) ×₂ S†`. Because `(Ψ S)† ≠ S† Ψ†` in general when `d < n` (the paper's
     partial-sampling regime), `fold₂(Ψ† C_(2)) ×₂ S†` (`basisCoeffEst`) fails the normal
     equations `(Ψ S)ᵀ (Ψ S Q̂_(2) - C_(2)) = 0` used in Lemma 3 (`lem:error`) and violates Lemma 3's
     sketching error bound.
   - **Repair**: `Papers.arxiv_2608_05463.basisCoeffLeastSquares` (`Defs.lean`) defines the true
     minimum-norm least-squares estimator `fold₂((Ψ S)† C_(2))`. In `SamplingError.lean`,
     `Papers.arxiv_2608_05463.basisCoeffLeastSquares_normal_eq` and
     `Papers.arxiv_2608_05463.basisCoeffLeastSquares_minimizes_eq_Qhat` prove that it satisfies
     the normal equations and globally minimizes Eq. (7) (`eq:Qhat`) over all `Q̄ : Tensor3 m l m`,
     while `Papers.arxiv_2608_05463.basis_sketching_error_leastSquares_deterministic` and
     `Papers.arxiv_2608_05463.basis_sketching_error_leastSquares_prob` instantiate Lemma 3 directly
     on `basisCoeffLeastSquares`.
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_basisCoeffEst_partial_sampling`
     (`Counterexamples.lean`) exhibits `m = 1, n = 2, d = 1, l = 1`, `S = U_S = [1/√2; 1/√2]`,
     `Ω = {0}` (`d = 1 < 2 = n`), and `H ≡ 1` (with `σ_min²(Ψ U_S) = 1 ≥ 1/√2` and `κ = 1`),
     showing that `basisCoeffEst` violates the normal equations, attains strictly larger
     Eq. (7) (`eq:Qhat`) objective than `basisCoeffLeastSquares`, and gives
     `‖S Q̂_(2) - H_(2)‖_F² = 1/2 > 0`, refuting Lemma 3 for `basisCoeffEst` for all `ε_2 ≥ 0`.

7. **Success probability `δ` vs `1 - δ` and spectral-vs-Frobenius norm in Lemma 5 (`lem:mat_approx`, `Sections/10-Appendix3.tex:15-38`, `arXiv:2608.05463v1`)**
   - **Discrepancy**: The printed statement of Lemma 5 (`Sections/10-Appendix3.tex:18`) asserts that
     `‖U_Sᵀ Ψᵀ Ψ H_{(2)}^⊥‖_F² ≤ ε_2 ‖H_{(2)}^⊥‖²` holds `"with probability δ"` (instead of
     `1 - δ`), while the appendix proof (`Sections/10-Appendix3.tex:32-38`) bounds the failure
     probability via Markov's inequality using Frobenius norm `‖H_{(2)}^⊥‖_F²` and concludes
     `1 - δ`.
   - **Repair**: `Papers.arxiv_2608_05463.subspace_orth_sketch_prob_spectral` (`SamplingError.lean`)
     proves the stronger literal spectral-norm inequality
     `‖U_Sᵀ Ψᵀ Ψ H_{(2)}^⊥‖_F² ≤ ε_2 ‖H_{(2)}^⊥‖₂²` with probability at least `1 - δ` (via
     `Papers.arxiv_2608_05463.sum_mul_row_sq_le_mul_spectralNorm_sq`), and
     `Papers.arxiv_2608_05463.subspace_orth_sketch_prob` deduces the Frobenius-norm bound needed by
     Lemma 3 (`Sections/10-Appendix3.tex:958`) as a direct corollary.
   - **Counterexample**: `Papers.arxiv_2608_05463.counterexample_lem_mat_approx_prob_delta`
     (`Counterexamples.lean`) exhibits `n = 6, l = 1, d = 1, ε_2 = 8, δ = 4/5`,
     `U_S = [3/5, 4/5, 0, 0, 0, 0]ᵀ`, and `H_2 = [4, -3, 0, 0, 0, 0]ᵀ` (`H_2^⊥ = H_2`,
     `‖H_2‖₂² = ‖H_2‖_F² = 25`), where the sample-size condition `36 / 38 ≤ 1` holds yet `{0}`
     and `{1}` fail, so the success probability is at most `2/3 < 4/5 = δ` for both spectral and
     Frobenius norms (while the repaired `1 - δ = 1/5` bound holds).

## Module Map

- [../arxiv_2608_05463.lean](Papers/arxiv_2608_05463/): root module exporting all eight submodules in
  `Papers.arxiv_2608_05463`.
- [Defs.lean](Papers/arxiv_2608_05463/Defs.lean): `Tensor3`, mode unfoldings/foldings (`unfold{1,2,3}`, `fold{1,2,3}`),
  `multilinearRank`, `kronMat`, `mode{1,2,3}Prod`, `tuckerProd3`, `symTuckerProd`, `toMultiway`,
  `toTuckerDecomp`, `tensorFrobNorm`, `tensorSpectralNorm`, `sigmaMax`, `sigmaMinPos`,
  `tensorSigmaMax`, `tensorSigmaMin`, lateral slice sampling (`sliceSamplingMatrix`,
  `rescaledSliceSamplingMatrix`, `sampledLateralSlices`), `basisCoeffEst`,
  `basisCoeffLeastSquares`, `rbfKernelWeight`, `rbfBandwidth`, `bmtaObjective`, corrected
  `gradG`/`gradX1`/`gradX2`, `FactorTriple`, `bmtaStep`, `bmtaIterate`, `groupActFactor`,
  `factorDistSq`, `factorDist`, `IsAligned`, `IsGroundTruthTucker`, `xcheck{1,2}`, `xbar{1,2}`,
  `sigmaMat{1,2}`, `TuckerFactor4`, `scaledFactorDist`.
- [TensorAlgebra.lean](Papers/arxiv_2608_05463/TensorAlgebra.lean): Tucker composition (`tuckerProd3_tuckerProd3`), Kronecker
  unfolding identities (`unfold{1,2,3}_tuckerProd3`), `spectralNorm_kronMat`, Frobenius norm
  invariance and submultiplicativity (`tensorFrobNorm_eq_frobeniusNorm_unfold{1,2,3}`,
  `tensorFrobNorm_tuckerProd3_le`), `toTuckerDecomp_eval`, `multilinearRank_tuckerProd3_le`,
  `tensorSpectralNorm_le_tensorFrobNorm`, `rbfBandwidth_nonneg`, directional gradient verification
  (`hasDerivAt_bmtaObjective_{G,mode1,X1,X1_of_sym,X2}`), `GL(r₁) × GL(r₂)` tensor and objective
  invariance (`tensor_groupActFactor`, `bmtaObjective_groupActFactor`), and `O(r₁) × O(r₂)`
  gradient and iterate equivariance (`gradG_orthogonalAct`, `gradX1_orthogonalAct`,
  `gradX2_orthogonalAct`, `bmtaStep_orthogonalAct`, `bmtaIterate_orthogonalAct`).
- [SamplingError.lean](Papers/arxiv_2608_05463/SamplingError.lean): `Lemma 4` (`single_inclusion_prob`,
  `pair_inclusion_prob`, `drineas_kannan_mahoney_expectation`, `drineas_kannan_mahoney_prob`),
  `Lemma 5` (`orthProjComplement`, `transpose_mul_orthProjComplement_eq_zero`,
  `row_sq_sum_le_of_isOrthonormalCols`, `sum_mul_row_sq_le_mul_spectralNorm_sq`,
  `subspace_orth_sketch_prob_spectral`, `subspace_orth_sketch_prob`), Eq. (7) optimality
  (`basisCoeffLeastSquares_normal_eq`, `basisCoeffLeastSquares_minimizes_eq_Qhat`), and `Lemma 3`
  (`basis_sketching_error_deterministic`, `basis_sketching_error_prob`,
  `basis_sketching_error_leastSquares_deterministic`, `basis_sketching_error_leastSquares_prob`).
- [PerturbationBounds.lean](Papers/arxiv_2608_05463/PerturbationBounds.lean): alignment distance API
  (`factorDist_groupActFactor`, `tensorSigmaMin_pos`, `sigmaMat{1,2}_inv_spectralNorm`) and
  `Lemma 6` (`aligned_factor_spectral_bounds`, `aligned_sigma_inv_core_bound`,
  `aligned_sigma_inv_core_bound_mode2`, `aligned_xcheck_sub_xbar_bound_exact`,
  `aligned_xcheck_sub_xbar_bound`).
- [OptimalAlignment.lean](Papers/arxiv_2608_05463/OptimalAlignment.lean): compactness proofs for `Lemma 8`
  (`exists_optimal_alignment` under `factorDist F̂ F < min 1 σ_min`) and `Lemma 7`
  (`exists_optimal_scaled_alignment`).
- [TensorToFactor.lean](Papers/arxiv_2608_05463/TensorToFactor.lean): global polynomial tensor-error bound and lower-bound
  inversion (`tensor_error_le_poly_of_alignCostSq`, `factorDist_ge_of_tensor_error`) and `Lemma 2`
  (`tensor_error_le_factor_dist`, `tensor_error_le_factor_dist_two_of_le`,
  `tensor_error_le_factor_dist_four_thirds`).
- [Counterexamples.lean](Papers/arxiv_2608_05463/Counterexamples.lean): concrete counterexamples for local source
  discrepancies 1–7 (`counterexample_gradX1_printed_sign`,
  `counterexample_nonorthogonal_gl_equivariance`,
  `counterexample_spec_bound_b3_without_sigmaMin_le_one`,
  `counterexample_tentofac_constant_four_thirds`, `counterexample_tentofac_constant_two`,
  `counterexample_inf_without_dist_lt_one`, `counterexample_basisCoeffEst_partial_sampling`,
  `counterexample_lem_mat_approx_prob_delta`).
- [RefutationResults.lean](Papers/arxiv_2608_05463/RefutationResults.lean): non-vacuity of all standing assumptions
  (`exists_joint_standing_bmta_instance`) and headline refutations (`refute_lem_contraction_all_hypotheses`,
  `refute_thm_main_gl_scaling`, `refute_thm_main_stricter_min_stepsize`).

## Source-to-Formalization Correspondence

| Paper Item | Source Location | Lean Declaration(s) | Status |
| --- | --- | --- | --- |
| Definition 1 (unfolding/folding) & Fig. 1 | `Sections/03-Preliminary.tex:28-38` | `unfold{1,2,3}`, `fold{1,2,3}` (`Defs.lean`) | Formalized |
| Definition 2 (multilinear rank) | `Sections/03-Preliminary.tex:40-42` | `multilinearRank` (`Defs.lean`), `multilinearRank_tuckerProd3_le` (`TensorAlgebra.lean`) | Formalized |
| Definition 3 (Tucker product) & Fig. 2 | `Sections/03-Preliminary.tex:45-59,86-100` | `tuckerProd3`, `mode{1,2,3}Prod`, `symTuckerProd`, `toTuckerDecomp` (`Defs.lean`), `toTuckerDecomp_eval`, `unfold{1,2,3}_tuckerProd3`, `tensorSpectralNorm_le_tensorFrobNorm` (`TensorAlgebra.lean`) | Formalized |
| Algorithm 1 (BMTA), Eq. (7), Eq. (8) & Fig. 3 | `Sections/04-Problem_Formulation.tex:13-29,86-169` | `sampledLateralSlices`, `basisCoeffEst`, `basisCoeffLeastSquares`, `basisCoeffLeastSquares_minimizes_eq_Qhat`, `rbfKernelWeight`, `rbfBandwidth`, `bmtaObjective`, `gradG`, `gradX1`, `gradX2`, `hasDerivAt_bmtaObjective_{G,mode1,X1,X1_of_sym,X2}`, `bmtaStep`, `bmtaIterate` (`Defs.lean`, `TensorAlgebra.lean`, `SamplingError.lean`) | Formalized (`eq:grad_X` sign & `eq:Qhat` least-squares `(Ψ S)†` repaired & witnessed) |
| Symmetry invariance | `Sections/05-Analysis.tex:5-25` | `tensor_groupActFactor`, `bmtaObjective_groupActFactor`, `bmtaStep_orthogonalAct`, `bmtaIterate_orthogonalAct` (`TensorAlgebra.lean`) | Formalized (repaired from `GL` to `O`; non-orth `GL` refuted in `Counterexamples.lean`) |
| Theorem 1 (`thm:main`) | `Sections/05-Analysis.tex:47-88` | `refute_thm_main_gl_scaling`, `refute_thm_main_stricter_min_stepsize` (`RefutationResults.lean`) | Refuted |
| Lemma 1 (`lem:contraction`) | `Sections/06-Proof_Sketch.tex:16-24`, `Sections/10-Appendix3.tex:287-846` | `refute_lem_contraction_all_hypotheses` (`RefutationResults.lean`) | Refuted |
| Lemma 2 (`lem:tentofac`) | `Sections/06-Proof_Sketch.tex:30-34`, `Sections/10-Appendix3.tex:848-881` | `tensor_error_le_factor_dist`, `tensor_error_le_factor_dist_two_of_le`, `tensor_error_le_factor_dist_four_thirds` (`TensorToFactor.lean`) | Formalized (sharp `√6` + `τ ≥ 1/2` repair; counterexamples in `Counterexamples.lean`) |
| Lemma 3 (`lem:error`) | `Sections/06-Proof_Sketch.tex:40-54`, `Sections/10-Appendix3.tex:884-983` | `basis_sketching_error_deterministic`, `basis_sketching_error_prob`, `basis_sketching_error_leastSquares_deterministic`, `basis_sketching_error_leastSquares_prob` (`SamplingError.lean`) | Formalized (incl. direct `basisCoeffLeastSquares` instantiations) |
| Lemma 4 (`lem:mat_approx2`) | `Sections/10-Appendix3.tex:9-14` | `drineas_kannan_mahoney_expectation`, `drineas_kannan_mahoney_prob` (`SamplingError.lean`) | Formalized |
| Lemma 5 (`lem:mat_approx`) | `Sections/10-Appendix3.tex:15-38` | `subspace_orth_sketch_prob_spectral`, `subspace_orth_sketch_prob` (`SamplingError.lean`) | Formalized (spectral + `1 - δ` repair; `δ` typo refuted in `Counterexamples.lean`) |
| Lemma 6 (`lem:spec_bound`) | `Sections/10-Appendix3.tex:72-230` | `aligned_factor_spectral_bounds`, `aligned_sigma_inv_core_bound`, `aligned_sigma_inv_core_bound_mode2`, `aligned_xcheck_sub_xbar_bound_exact`, `aligned_xcheck_sub_xbar_bound` (`PerturbationBounds.lean`) | Formalized (exact + `σ_min ≤ 1` repair; `> 1` counterexample in `Counterexamples.lean`) |
| Lemma 7 (`lem:scaled_inf`) | `Sections/10-Appendix3.tex:234-270` | `exists_optimal_scaled_alignment` (`OptimalAlignment.lean`) | Formalized |
| Lemma 8 (`lem:inf`) | `Sections/10-Appendix3.tex:272-278` | `exists_optimal_alignment` (`OptimalAlignment.lean`) | Formalized (`dist < min 1 σ_min` repair; unconditioned counterexample in `Counterexamples.lean`) |
