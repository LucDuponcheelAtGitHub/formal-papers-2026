# Formalization of `arXiv:2602.20646v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes*
- **Author(s)**: Boao Kong, Hengrui Zhang, Kun Yuan
- **Copyright**: Copyright © 2026 Boao Kong, Hengrui Zhang, Kun Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.20646 (`arXiv:2602.20646`, formalized from `arXiv:2602.20646v1`, 2026-02-24); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical framework, standing assumptions, single-step error propagation bounds, nonconvex and Polyak–Łojasiewicz (PL) convergence theorems, perturbation-regime corollaries (frequent, intermittent, and gradient spikes), and Appendix A analytical counterexamples of Boao Kong, Hengrui Zhang, and Kun Yuan (*On the Convergence of Stochastic Gradient Descent with Perturbed Forward-Backward Passes*, `arXiv:2602.20646v1`) inside `namespace Papers.arxiv_2602_20646`.

- **Discrepancy Repairs**: Several statement and proof discrepancies in `arXiv:2602.20646v1` (Lemma 2 norm specification, Theorem 2 bias coefficients and backward recursion / reversed tower-monotonicity steps, and the geometric-sum estimate inside the proof of Corollary 1's PL part) are disproved on genuine `OperatorChain` instances satisfying all standing assumptions and proved in sharp repaired form; see [Formalization Notes](#formalization-notes).
- **Non-Mathematical / Empirical Boundary**: The empirical logistic-regression experiments and EWMA simulation plots in Section 7 (`main.tex:1167–1312`) are outside the scope of mathematical proof formalization. All formal mathematical results in Sections 1–6 and Appendix A.1–A.3 (including the exact mathematical divergence proofs in Appendix A.3) are covered.

## Module Map

Root entry module: [`../arxiv_2602_20646.lean`](Papers/arxiv_2602_20646/) (`import Papers.arxiv_2602_20646`).

| Module | Summary |
| :--- | :--- |
| [`Tensors.lean`](Papers/arxiv_2602_20646/Tensors.lean) | Euclidean vectors `Euc`, `JointInput`, matrix–CLM Frobenius equivalence (`clmToMatrix`, `matrixToCLM`), third-order tensors `Tensor3`, tensor-matrix/vector contraction, induced operator norm `tensorOpNorm`, Frobenius norm `tensorFrobeniusNorm`, and conditional expectation CLM pull-out `condExp_clm_apply`. |
| [`Defs.lean`](Papers/arxiv_2602_20646/Defs.lean) | `WeightSpace`, `OperatorChain`, partial/full Jacobians and Hessians (`partialFDeriv₁`, `partialFDeriv₂`, `mixedHessian₂₁`, `pureHessian₁₁`), exact and perturbed forward/backward passes (`forwardPass`, `backwardPass`, `pertForwardPass`, `pertBackwardPass`), weight gradients, backpropagation chain rule (`hasGradientAt_compositeEval`, `gradient_sampleLoss_eq`), and `pertSgdIter`. |
| [`Smoothness.lean`](Papers/arxiv_2602_20646/Smoothness.lean) | Perturbation index embeddings (`fwdIdx`, `bwdIdx`), Assumption 3 (`HasOperatorSmoothness`), orthogonal Jacobian/Hessian block splits, Taylor remainders, and uniform exact backward bounds `constCv` / `HasOperatorSmoothness.norm_backwardPass_le`. |
| [`StochasticSetup.lean`](Papers/arxiv_2602_20646/StochasticSetup.lean) | Assumptions 1, 2, and 4 (`HasSmoothLoss`, `HasStochasticOracle`, `HasIterGradOracle`, `HasPLCondition`), conditional Jensen and tower moment inequalities, and the independence bridge `HasStochasticOracle.condExp_grad_and_sq_dev_of_indep`. |
| [`PassFiltrations.lean`](Papers/arxiv_2602_20646/PassFiltrations.lean) | Causal forward-backward filtration structure `HasPassFiltrations`, adaptedness of exact/zero-backward-noise/perturbed passes and weight gradients, and propagated `L²`/`L⁴` integrability. |
| [`SgdProcess.lean`](Papers/arxiv_2602_20646/SgdProcess.lean) | Full multi-step SGD process `HasSgdProcess`, iterate adaptedness `measurable_pertSgdIter`, `L²` integrability `integrable_sq_pertSgdIter`, and trajectory `HasPassFiltrations` / `HasIterGradOracle` derivations. |
| [`ErrorVariance.lean`](Papers/arxiv_2602_20646/ErrorVariance.lean) | Lemma 1 (`lemma_boundness_v`) and Theorem 1 (`norm_pertWeightGrad_sub_sq_le`, `integral_norm_pertWeightGrad_sub_sq_le`, `HasPassFiltrations.integral_norm_pertWeightGrad_sub_sq_le`) with exact constants `constCeDelta` and `constCeEps`. |
| [`ForwardBias.lean`](Papers/arxiv_2602_20646/ForwardBias.lean) | Geometric Cauchy–Schwarz (`sq_sum_Ico_le_geom`), discrete Hölder fourth-power bound, Lemma 2 in operator norm (`C_{∇²f}`) and Frobenius norm (`L_{∇f}`), fourth-moment forward propagation, and `𝒢 t 0`-conditional forward bias propagation. |
| [`ErrorBias.lean`](Papers/arxiv_2602_20646/ErrorBias.lean) | Theorem 2 (`HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`, `_succ`) with exact `constCbEps` and repaired explicit coefficients `constCySq`, `constCbDelta`, `constCbDeltaTilde`. |
| [`Convergence.lean`](Papers/arxiv_2602_20646/Convergence.lean) | Section 5 nonconvex descent (`one_step_descent_nonconvex`), Theorems 3–5 (`convergence_nonconvex_general`, `convergence_nonconvex`, `convergence_nonconvex_succ`, `convergence_pl_general`, `convergence_pl`, `convergence_pl_of_ne_const`), and zero-perturbation recovery (Remarks 1–2). |
| [`PerturbationRegimes.lean`](Papers/arxiv_2602_20646/PerturbationRegimes.lean) | Sharp geometric-sum bound (`sum_range_one_sub_pow_sub_le`), Corollary 1 (`corollary_continuous_nonconvex`, `corollary_continuous_pl`), Corollaries 2–4 & Table 1 (`corollary_spike_unbiased_nonconvex`, `corollary_spike_unbiased_pl`, `corollary_spike_biased_nonconvex`, `corollary_spike_biased_pl`, `card_subset_range_univ_le`), and Section 6.3 gradient-spike convergence theorems. |
| [`NonVacuity.lean`](Papers/arxiv_2602_20646/NonVacuity.lean) | Concrete two-layer nonlinear `OperatorChain` (`witnessNet`), symmetric Rademacher distribution (`witnessDataDist`), and infinite-product probability space (`witnessP`) establishing `exists_joint_nondegenerate_witness`. |
| [`AppendixExamples.lean`](Papers/arxiv_2602_20646/AppendixExamples.lean) | Appendix A.1 (`sigmoidChain`, `integral_jacobian₁_sigmoidChain_ne`), Appendix A.2 (`perturbedQuadIter`, `tendsto_perturbedQuadIter`, `not_tendsto_zero_perturbedQuadIter`), and Appendix A.3 (`a3Chain`, `top1Compress`, `tendsto_a3ExactIter`, `tendsto_norm_a3Top1Iter`, `tendsto_a3MomentumExactIter`, `tendsto_norm_a3MomentumTop1Iter`). |
| [`ErrataDisproofs.lean`](Papers/arxiv_2602_20646/ErrataDisproofs.lean) | Compiling counterexamples `erratum1_lemma_biased_term_frobenius_disproof`, `erratum2a_thm_utilde_u_eqwna1_disproof`, `erratum2b_backward_recursion_pureHessian_disproof`, `erratum2b_reversed_tower_monotonicity_disproof`, and `erratum3_corollary1_geom_sum_disproof`. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex` in `arXiv:2602.20646v1`) | Lean 4 declarations |
| :--- | :--- |
| Composite problem & passes (Section 1, Eqs. 1–5) | `OperatorChain`, `forwardPass`, `backwardPass`, `weightGrad`, `pertForwardPass`, `pertBackwardPass`, `pertWeightGrad`, `pertSgdIter` (`Defs.lean`) |
| Third-order tensor & operator norm (Section 3.2, Eqs. 8–10) | `Tensor3`, `tensorMatrixProd`, `tensorOpNorm`, `tensorFrobeniusNorm` (`Tensors.lean`) |
| Filtrations `ℱ^{(t)}`, `𝒢_i^{(t)}`, `ℋ_i^{(t)}` (Section 3.1) | `HasPassFiltrations` (`PassFiltrations.lean`), `HasSgdProcess` (`SgdProcess.lean`) |
| Assumption 1 (`assumption:smoothness`) | `HasSmoothLoss` (`StochasticSetup.lean`, reusing `TauCeti.HasLipschitzGrad`) |
| Assumption 2 (`assumption:unbiased`) | `HasStochasticOracle`, `HasIterGradOracle` (`StochasticSetup.lean`) |
| Assumption 3 (`assumption:smoothness of the components`) | `HasOperatorSmoothness` (`Smoothness.lean`) |
| Assumption 4 (`assumption:pl`) | `HasPLCondition` (`StochasticSetup.lean`, reusing `TauCeti.IsPolyakLojasiewicz`) |
| Lemma 1 (`lemma:boundness_v`) | `lemma_boundness_v`, `HasOperatorSmoothness.norm_backwardPass_le` (`ErrorVariance.lean`, `Smoothness.lean`) |
| Theorem 1 (`thm-utilde-u-0`, Eq. `expr-C-delta-epsilon`) | `constCeDelta`, `constCeEps`, `norm_pertWeightGrad_sub_sq_le`, `integral_norm_pertWeightGrad_sub_sq_le`, `HasPassFiltrations.integral_norm_pertWeightGrad_sub_sq_le` (`ErrorVariance.lean`) |
| Lemma 2 (`lemma:biased term estimation`, Eq. `eq:lemma_second moment`) | `condExp_jacobian₂_sub_opNorm_sq_ae_le`, `HasPassFiltrations.lemma_biased_term_estimation_opNorm`, `HasPassFiltrations.lemma_biased_term_estimation_frobenius` (`ForwardBias.lean`) |
| Theorem 2 (`thm-utilde-u`, Eqs. `error_bias`, `eqwna`) | `constCbEps`, `constCySq`, `constCbDelta`, `constCbDeltaTilde`, `HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`, `HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le_succ` (`ErrorBias.lean`) |
| Theorem 3 (`eq:l lipschitz1`) | `one_step_descent_nonconvex`, `convergence_nonconvex_general` (`Convergence.lean`) |
| Theorem 4 (`thm: 5.2`, Eq. `eq:l lipschitz1_new`) | `convergence_nonconvex`, `convergence_nonconvex_succ` (`Convergence.lean`) |
| Theorem 5 (`thm54`, Eqs. `eq:new`, `eq:l lipschitz4_new`) | `convergence_pl_general`, `convergence_pl`, `convergence_pl_of_ne_const`, `convergence_pl_eq_const` (`Convergence.lean`) |
| Remarks 1–2 (zero-perturbation recovery) | `remark_nonconvex_zero_pert`, `remark_pl_zero_pert` (`Convergence.lean`) |
| Corollary 1 (`corollary:continous error`, Eqs. `continus_nonconvex`, `continus_pl`) | `corollary_continuous_nonconvex`, `corollary_continuous_nonconvex_of_norm_le`, `corollary_continuous_pl`, `corollary_continuous_pl_of_norm_le` (`PerturbationRegimes.lean`) |
| Corollaries 2–4 & Table 1 (intermittent perturbations) | `corollary_spike_unbiased_nonconvex`, `corollary_spike_unbiased_pl`, `corollary_spike_biased_nonconvex`, `corollary_spike_biased_pl`, `card_subset_range_univ_le` (`PerturbationRegimes.lean`) |
| Section 6.3 (gradient spikes) | `constGradSpike`, `norm_pertWeightGrad_sub_sq_le_of_pert_le`, `convergence_gradient_spike_nonconvex`, `convergence_gradient_spike_pl`, `convergence_gradient_spike_unbiased_nonconvex`, `convergence_gradient_spike_unbiased_pl` (`PerturbationRegimes.lean`) |
| Appendix A.1 (zero-mean bias via sigmoid) | `symmTwoPointDist`, `sigmoidChain`, `integral_deriv_sigmoid_symmTwoPointDist_lt`, `integral_jacobian₁_sigmoidChain_ne`, `integral_partialFDeriv₁_sigmoidChain_ne` (`AppendixExamples.lean`) |
| Appendix A.2 (frequent `O(1)` error on `x²`) | `perturbedQuadIter`, `tendsto_perturbedQuadIter`, `not_tendsto_zero_perturbedQuadIter` (`AppendixExamples.lean`) |
| Appendix A.3 (Top-1 compressor divergence) | `a3Chain`, `top1Compress`, `tendsto_a3ExactIter`, `tendsto_norm_a3Top1Iter`, `not_tendsto_zero_a3Top1Iter`, `tendsto_a3MomentumExactIter`, `tendsto_norm_a3MomentumTop1Iter`, `not_tendsto_zero_a3MomentumTop1Iter` (`AppendixExamples.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2602_20646
lake exe axioms --module Papers.arxiv_2602_20646
```

## Formalization Notes

This section records verified statement and proof-step discrepancies and formalization conventions in `main.tex` (`arXiv:2602.20646v1`, 2026-02-24) under the paper's standing assumptions, together with the compiling counterexamples in [`ErrataDisproofs.lean`](Papers/arxiv_2602_20646/ErrataDisproofs.lean) and the sharp repaired statements formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Norm Specification in Lemma 2 (`lemma:biased term estimation`, `main.tex:624–633`)

- **Compiled claim (`arXiv:2602.20646v1`, `main.tex:399, 466, 630–632`)**: Section 3.1 (`main.tex:399`) defines bare `‖·‖` on matrices as the **Frobenius norm** and `‖·‖_op` as the **induced operator norm**, while Assumption 3 (`main.tex:466`) bounds only the induced operator norm `‖∇²_{21} f_i(y_{i-1}, w_i)‖_op ≤ C_{∇²f}`. Inequality (`eq:lemma_second moment`) (`main.tex:630–632`) states the LHS using bare `‖·‖²` (Frobenius norm) with coefficient `2 C_{∇²f}²` on the RHS:
  `‖E^{G_{i-1}}_t[∇_2 f_i(ỹ_{i-1}^{(t)}, w_i^{(t)}) - ∇_2 f_i(y_{i-1}^{(t)}, w_i^{(t)})]‖² ≤ 2 C_{∇²f}² ‖E^{G_{i-1}}_t[ỹ_{i-1}^{(t)} - y_{i-1}^{(t)}]‖² + L_{∇²f}² E^{G_{i-1}}_t[‖ỹ_{i-1}^{(t)} - y_{i-1}^{(t)}‖⁴]`.
- **Discrepancy**: For matrix dimensions `d_i, d_{w_i} > 1`, the Frobenius norm of `∇²_{21} f_i(y, w)(h)` can exceed `C_{∇²f} ‖h‖` by up to a factor of `√min(d_i, d_{w_i})` (in particular, `d_2 = d_{w_2} = 3` gives factor `√3`, squared `3 > 2`).
- **Counterexample (`ErrataDisproofs.lean:712`)**: `erratum1_lemma_biased_term_frobenius_disproof` constructs a three-layer chain `err1Net` (`d_2 = d_{w_2} = 3`) satisfying all standing assumptions (`HasSmoothLoss`, `HasPLCondition`, `HasStochasticOracle`, `HasOperatorSmoothness`, `HasSgdProcess`, and `HasPassFiltrations`) on which the Frobenius-norm LHS strictly exceeds the RHS of Eq. (`eq:lemma_second moment`) almost surely.
- **Repaired formalization ([`ForwardBias.lean`](Papers/arxiv_2602_20646/ForwardBias.lean))**: Lemma 2 holds as stated in the induced operator norm with `C_{∇²f}` (`condExp_jacobian₂_sub_opNorm_sq_ae_le`, `HasPassFiltrations.lemma_biased_term_estimation_opNorm`) — which is the exact form required for Theorem 2 — and in the Frobenius norm with `L_{∇f}` (`condExp_jacobian₂_sub_frobenius_sq_ae_le`, `HasPassFiltrations.lemma_biased_term_estimation_frobenius`).

### 2. Bias Coefficients and Proof Steps in Theorem 2 (`thm-utilde-u`, `main.tex:652–779`)

### 2a. Coefficient `C^b_{δ_i}` in Eq. (`eqwna-1`) (`main.tex:773`)

- **Compiled claim (`arXiv:2602.20646v1`, `main.tex:766, 773`)**: Eq. (`eqwna-1`) prints `C^b_{δ_i} := 8 L_{∇²f}² C_v² ∑_{j=i}^{N-1} [∑_{k=0}^j (3 C_{∇f}²)^k] (4 C_{∇f}²)^{j-i}`, replacing `C_{∇²f}²` from `main.tex:766` with `L_{∇²f}²`.
- **Discrepancy**: `L_{∇²f}` bounds the Lipschitz modulus of the *Hessian* `∇²f_i`, whereas `C_{∇²f}` bounds the mixed *Jacobian derivative* `∇²_{21} f_i`, so `L_{∇²f}` can be orders of magnitude smaller than `C_{∇²f}` on smooth slowly varying networks.
- **Counterexample (`ErrataDisproofs.lean:850`)**: `erratum2a_thm_utilde_u_eqwna1_disproof` constructs a two-layer chain `err2aNet` satisfying all standing assumptions with `C_{∇²f} = 10⁻⁴` and `L_{∇²f} = 3 · 10⁻⁶`, where `E[‖E_t[ũ^{(t)} - u^{(t)}]‖²]` strictly exceeds the bound assembled from `paperCbDelta`, `paperCbDeltaTilde`, and `paperCbEps`.

### 2b. Backward Recursion Bounds (`main.tex:711, 714`)

- **Compiled claims (`arXiv:2602.20646v1`, `main.tex:711, 714`)**:
  1. Line `714` bounds the variation of `∇_1 f_{i+1}(ỹ_i^{(t)}, w_{i+1}^{(t)}) - ∇_1 f_{i+1}(y_i^{(t)}, w_{i+1}^{(t)})` in the pure-input block by `C_{∇²f}` (which Assumption 3 only assumes for the mixed block `∇²_{21} f_{i+1}`, whereas `∇_1 f_{i+1}` has Frobenius Lipschitz constant `L_{∇f}`) and omits bilinear fourth-moment cross-terms involving `ṽ_{i+1} - v_{i+1}`.
  2. Line `711` invokes `E[‖E^{H_i}_t[Z]‖²] ≤ E[‖E^{H_{i+1}}_t[Z]‖²]`, applying conditional Jensen's tower inequality in reverse despite `ℋ^{(t)}_{i+1} ⊆ ℋ^{(t)}_i`.
- **Counterexamples (`ErrataDisproofs.lean:1106, 1300`)**:
  1. `erratum2b_backward_recursion_pureHessian_disproof` constructs a three-layer chain `err2bNet` satisfying all standing assumptions where the recursion inequality at `main.tex:714` fails strictly even after replacing the `main.tex:715` index typo `ỹ_{i-1} - y_{i-1}` with `ỹ_i - y_i`.
  2. `erratum2b_reversed_tower_monotonicity_disproof` equips the non-degeneracy witness `witnessNet` with an explicit `HasSgdProcess` / `HasPassFiltrations` instance satisfying `ℋ_0(2) ≤ ℋ_0(1)` on which `E[‖E^{H_2}[Z]‖²] = 0 < 1 = E[‖E^{H_1}[Z]‖²]` for both `Z = ε_2` and `Z = ṽ_1 - v_1`.
- **Repaired formalization ([`ErrorBias.lean`](Papers/arxiv_2602_20646/ErrorBias.lean))**: Theorem 2 (`HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`) is proved under the unchanged Assumption 3 hypotheses by projecting directly onto `ℱ^{(t)} ⊆ ℋ^{(t)}_{i+1}` (avoiding the reversed tower inequality) and recording the explicit nonnegative geometric-series constants `constCySq`, `constCbDelta`, and `constCbDeltaTilde` alongside the exact `constCbEps`.

### 3. Geometric-Sum Estimate in the Proof of Corollary 1 (PL Case) (`main.tex:1008`)

- **Compiled claim (`arXiv:2602.20646v1`, `main.tex:1006–1009`)**: In deriving Eq. (`condition_pl_frequent`) for Corollary 1 (`corollary:continous error`), the intermediate display at `main.tex:1008` writes `∑_{t=0}^{T-1} (1 - ln T / T)^{T - t} ≲ ln T / T`.
- **Discrepancy**: For `0 < a := ln T / T ≤ 1`, the geometric sum satisfies `(1 - a)(1 - (1 - a)^T) / a = Θ(T / ln T)`, which diverges rather than tending to `0`.
- **Counterexample (`ErrataDisproofs.lean:1432`)**: `erratum3_corollary1_geom_sum_disproof` proves that for every `C : ℝ`, there exists `T ≥ 2` such that `C * (Real.log T / T) < ∑_{t=0}^{T-1} (1 - Real.log T / T)^{T - t}`.
- **Repaired formalization ([`PerturbationRegimes.lean`](Papers/arxiv_2602_20646/PerturbationRegimes.lean))**: The sharp geometric-sum bound `sum_range_one_sub_pow_sub_le` (`∑_{t=0}^{T-1} (1 - a)^{T - t} ≤ a⁻¹` for `0 < a ≤ 1`) absorbs the `ln T / T` prefactor in `main.tex:995` to `O(1)` while retaining the `ln T / T` decay from the perturbation moments in Eq. (`continus_pl`). Consequently, the stated `O(T⁻¹ ln T)` PL convergence conclusion of Corollary 1 holds verbatim (`corollary_continuous_pl`, `corollary_continuous_pl_of_norm_le`).

### 4. Forward-Pass Filtration Index Convention (Theorem 2, Theorems 4–5, and Corollaries 1–4)

- **Paper notation (`main.tex:403`, Eq. `error_bias`)**: Section 3.1 defines the forward filtration `𝒢_i^{(t)} = σ(ℱ^{(t)} ∪ {ỹ_1^{(t)}, …, ỹ_i^{(t)}})` generated by the perturbed forward outputs up to operator `i`, and Theorem 2 (Eq. `error_bias`) writes the forward-bias term as `E[‖E^{𝒢_i}_t[δ_i^{(t)}]‖²]`. Because `ỹ_i^{(t)} = f_i(ỹ_{i-1}^{(t)}, w_i^{(t)}) + δ_i^{(t)}` and `f_i(ỹ_{i-1}^{(t)}, w_i^{(t)})` is `𝒢_{i-1}^{(t)}`-measurable, `δ_i^{(t)}` is already `𝒢_i^{(t)}`-measurable, so conditioning literally on `𝒢_i^{(t)}` yields `E^{𝒢_i}_t[δ_i^{(t)}] = δ_i^{(t)}` a.s. (and would not vanish for causally unbiased forward noise, unlike the backward term `E^{ℋ_{i+1}}_t[ε_{i+1}^{(t)}]` which conditions on the pre-noise backward filtration `ℋ_{i+1}^{(t)}`).
- **Causal pre-noise filtration in Lean ([`ErrorBias.lean`](Papers/arxiv_2602_20646/ErrorBias.lean), [`Convergence.lean`](Papers/arxiv_2602_20646/Convergence.lean), [`PerturbationRegimes.lean`](Papers/arxiv_2602_20646/PerturbationRegimes.lean))**: For forward perturbation index `k : Fin (N - 1)` (representing `i = k + 1`), the main theorems (`HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le`, `convergence_nonconvex`, `convergence_pl`, `convergence_pl_of_ne_const`, and Corollaries 1–4) condition `δ_i^{(t)}` on the pre-noise causal filtration `𝒢 t (fwdIdx k).castSucc` (corresponding to `𝒢_{i-1}^{(t)}`), matching the backward pre-noise convention `ℋ t (OrderDual.toDual (bwdIdx k).succ)` (`ℋ_{i+1}^{(t)}`). Since `𝒢_{i-1}^{(t)} ⊆ 𝒢_i^{(t)}`, conditional Jensen's tower inequality implies `E[‖E^{𝒢_{i-1}}_t[δ_i^{(t)}]‖²] ≤ E[‖E^{𝒢_i}_t[δ_i^{(t)}]‖²]`, so the pre-noise formulation is strictly sharper.
- **Post-noise `_succ` variants**: For direct literal correspondence with the paper's `𝒢_i^{(t)}` indexing, post-noise variants using `𝒢 t (fwdIdx k).succ` are also proved via tower monotonicity for Theorem 2 (`HasPassFiltrations.integral_norm_condExp_pertWeightGrad_sub_sq_le_succ` in [`ErrorBias.lean`](Papers/arxiv_2602_20646/ErrorBias.lean)) and Theorem 4 (`convergence_nonconvex_succ` in [`Convergence.lean`](Papers/arxiv_2602_20646/Convergence.lean)).
