# Formalization of `arXiv:2607.26603`: Hölder Regularity of Hartman–Grobman Theorem on Vector Bundles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in Xiao Tang, *"Holder regularity of Hartman-Grobman theorem on vector bundle"* (`arXiv:2607.26603`, compiled source `Ksife-GTZ-final.tex`) that render the original statements not holding as written under their standing assumptions, together with compiling Lean 4 counterexamples on genuine compact bases and vector bundles and the sharp amended hypotheses proved in the formalization.

---

### 1. Supremum Operator Norm Bound vs. Fiberwise Lower Bound (Section 1 & Theorem 1)

- **Compiled location**: `arXiv:2607.26603`, `Ksife-GTZ-final.tex`, Section 1, lines 207–212 (`0 < \ell \le \sup_{x \in X} \|A_x\| \le L < \infty`), Theorem 1 (`\label{thm1}`, Eq. `\eqref{expo.alp.}`, lines 233–235), and Section 3 (lines 515–519, 558–567, 680–757).
- **Note**:
  1. Line 208 only states a uniform lower bound on the supremum `sup_{x ∈ X} ‖A_x‖ ≥ ℓ > 0`, whereas the contraction and inverse-bound arguments in Section 3 apply `‖A_x(v)‖_{f(x)}^* ≥ ℓ ‖v‖_x^*` pointwise on every fiber and vector. Taking `ℓ` strictly larger than the stable contraction norm permits `(ℓ - δ)^α` to overestimate the contraction of `(A_x + φ_x)⁻¹` along the stable subbundle `E_x^s`.
  2. When either invariant subbundle is trivial (`P = 0` or `P = id`), the logarithm-ratio interval in Eq. `(1.6)` (`\label{expo.alp.}`, `lines 233–235`) can yield negative endpoints (for instance, `log(τ + δ) / log(ℓ - δ) < 0` when `P = 0` and `ℓ > 1 > τ`), so the exponent condition `(0, min{...})` as written is empty or relies implicitly on a nontrivial splitting.
- **Formalized counterexamples** (`Papers/arxiv_2607_26603/ErrataFiber.lean`):
  - `Papers.arxiv_2607_26603.erratum1_sup_bound_counterexample`: on `Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))` over `id`, `A(u, s) = (4u, s/4)` and `φ(u, s) = (0, -(6/25) * clampUnit(s))` satisfy hyperbolicity (`τ = 1/4`), admissibility (`δ = 3/10`), and `0 < 1/2 ≤ sup_x ‖A_x‖ = 4 ≤ 4`, with `α = 7/20` strictly inside the interval `(0, min{log(1/4 + 3/10)/log(1/2 - 3/10), log((1 - 3/10)/(1/4))/log(4 + 3/10)})`, yet admit no bounded fiberwise `(7/20)`-Hölder conjugacy `H = Id + h` to `A`.
  - `Papers.arxiv_2607_26603.erratum1_degenerate_splitting_nonpos_ratio`: on `Bundle.Trivial (AddCircle (1 : ℝ)) ℝ`, `A(v) = 2v` with trivial stable subbundle `P = 0`, `τ = 1/2`, and `ℓ = L = 2` satisfies all standing assumptions while `Real.log (1/2 + 0) / Real.log (2 - 0) < 0`.
- **Formalization**: Replace the supremum bound by the fiberwise two-sided estimate `HasTwoSidedBundleBounds` (`∀ x v, ℓ * nrm x v ≤ nrm (f x) (A x v) ∧ nrm (f x) (A x v) ≤ L * nrm x v`, proved always to exist over a compact base in `exists_hasTwoSidedBundleBounds`), and formulate the exponent condition directly as `IsAdmissibleFiberExponent τ ℓ L δ α` (`0 < α < 1`, `τ + δ < (ℓ - δ) ^ α`, `τ * (L + δ) ^ α < 1 - δ`), which matches the logarithm-ratio interval whenever `P` is nontrivial at some point (`isAdmissibleFiberExponent_of_lt_log_min_of_ne_zero`).

---

### 2. Implicit Zero-Section Vanishing `φ_x(0) = 0` in Theorem 2 and Lemma 3.2

- **Compiled location**: `arXiv:2607.26603`, `Ksife-GTZ-final.tex`, Section 1, Theorem 2 (`\label{thm2}`, lines 240–258), and Section 3, Lemma 3.2 (`\label{lm-Holder-along.base}`, lines 631–637 and line 773).
- **Note**: Theorem 2 and Lemma 3.2 assume Eq. `(1.8)` (`‖φ_x - φ_{x̃}‖` bounded by `M_φ d(x, x̃)^β ‖ṽ‖`) and `φ ∈ C^{0,1}_b(E; δ)` without explicitly assuming `φ_x(0) = 0` (and `ψ_x(0) = 0`). The base-Hölder estimate for `D_2` and `D_3` in Section 3 (around line 773) relies on zero-section vanishing; when `φ_x(0)` is a nonzero constant, `h_x(0)` depends on `x` through the `x`-varying linear part `A_x` even when `M_φ = 0`, `δ = 0`, and `B_φ = ε` is arbitrarily small.
- **Formalized counterexample** (`Papers/arxiv_2607_26603/ErrataBase.lean`):
  - `Papers.arxiv_2607_26603.erratum2_nonzero_zero_section_counterexample`: on `Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))` over `id`, for every `ε > 0`, `A(x)(u, s) = ((2 + x)u, s/2)` and `φ(x)(u, s) = (ε, 0)` satisfy all stated hypotheses of Theorem 2 (`δ = 0`, `B_φ = ε`, Eq. `(1.7)`–`(1.8)`), yet `(h x 0) 0 = ε / (1 + x)` is nonconstant in `x`, contradicting any local basewise `(alphatilde, α)`-Hölder bound at `v = 0`.
- **Formalization**: Add `∀ x : X, φ x 0 = 0` (and `∀ x : X, ψ x 0 = 0` in Lemma 3.2) to `lemma_3_2_base_holder_perturbed*`, `theorem_2_base_holder_linearization*`, and `IsHyperbolicBundleAuto.exists_base_fiber_holder_linearization`. In Section 4 (`SmoothCutoff.lean`), the cutoff perturbation satisfies this automatically via zero-section preservation of `Φ`.

---

### 3. Forward-Lipschitz vs. Bi-Lipschitz Base Homeomorphism `f` in Theorem 2 and Lemma 3.2

- **Compiled location**: `arXiv:2607.26603`, `Ksife-GTZ-final.tex`, Section 1, Theorem 2 (`\label{thm2}`, line 250: *"We also assume that `f : X → X` is a Lipschitz homeomorphism"*), and Section 3, Lemma 3.2 (line 716, invoking a Lipschitz constant `ℓ_f` for `f⁻¹`).
- **Note**: Theorem 2 only assumes that `f : X → X` is a Lipschitz homeomorphism, whereas the stable-direction estimate in Lemma 3.2 (line 716) bounds `d(f⁻¹(x), f⁻¹(x̃))` linearly by `ℓ_f d(x, x̃)`, requiring `f⁻¹` to be Lipschitz as well (i.e., `f` bi-Lipschitz). On a compact metric space, a Lipschitz homeomorphism need not have a Lipschitz inverse.
- **Formalized counterexample** (`Papers/arxiv_2607_26603/ErrataBase.lean`):
  - `Papers.arxiv_2607_26603.erratum3_non_bilipschitz_counterexample`: on `Bundle.Trivial (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2))`, `f(x) = x ^ 3` is a `3`-Lipschitz homeomorphism with non-Lipschitz inverse `x ^ (1/3)`, `A(u, s) = (2u, s/2)`, and `φ(x)(u, s) = (0, ε * x * clampUnit(s))` (`0 < ε < 1/4`, `φ_x(0) = 0`, `B_φ = ε` arbitrarily small) satisfy every stated hypothesis of Theorem 2, yet admit no bounded conjugacy `H = Id + h` that is locally basewise `(alphatilde, α)`-Hölder for any `0 < alphatilde, α < 1`.
- **Formalization**: Require `IsBiLipschitzHomeomorph f ℓf Lf` (Lipschitz bounds on both `f` and `f⁻¹`) in Lemma 3.2 and Theorem 2. In Theorem 3, any `C^1` diffeomorphism of a compact Riemannian manifold satisfies this condition automatically (`Diffeomorph.exists_isBiLipschitzHomeomorph`).

---

### 4. Implicit Zero-Section Invariance `F(0_x) = 0_{f(x)}` in Theorem 3

- **Compiled location**: `arXiv:2607.26603`, `Ksife-GTZ-final.tex`, Section 1, Theorem 3 (`\label{thm3}`, lines 284–286), and Section 4 (lines 913–915: *"`φ(O_x) = O_{f(x)}`"*).
- **Note**: The statement of Theorem 3 assumes that `F : E → E` is a `C^2` diffeomorphism covering `f` with hyperbolic vertical derivative `A` along the zero section, without explicitly stating `F(0_x) = 0_{f(x)}`. However, Section 4 (line 915) requires `φ(O_x) = O_{f(x)}` (`F(0_x) = 0_{f(x)}`), and if `F` translates the zero section away from itself, no local topological conjugacy `H` mapping the zero section to itself can exist on any open neighborhoods of the zero section.
- **Formalized counterexample** (`Papers/arxiv_2607_26603/ErrataFiber.lean`):
  - `Papers.arxiv_2607_26603.erratum4_nonzero_zeroSection_smooth_counterexample`: on the compact boundaryless `C^1` Riemannian circle `SmoothRiemCircle` and `C^2` Riemannian vector bundle `Bundle.Trivial SmoothRiemCircle ℝ`, `Φ(x, v) = (x, 2v + 1)` is a `C^2` diffeomorphism covering `id` whose vertical derivative `A(x, v) = (x, 2v)` along the zero section is hyperbolic (`τ = 1/2`), yet admits no local homeomorphism `H : U ≃ₜ V` preserving the zero section and conjugating `Φ` to `A` on any open neighborhoods `U, V` of the zero section.
- **Formalization**: Explicitly include `hf_zero : ∀ x : X, Φ (zeroSection F E x) = zeroSection F E (f x)` in `theorem_3_local_smooth_conjugacy`.

## Source & Attribution

- **Title**: *Holder regularity of Hartman-Grobman theorem on vector bundle*
- **Author(s)**: Xiao Tang
- **Copyright**: Copyright © 2026 Xiao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26603 (`arXiv:2607.26603v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Xiao Tang, *"Holder regularity of Hartman-Grobman theorem on vector bundle"* (`arXiv:2607.26603`, compiled TeX source `Ksife-GTZ-final.tex`), including all definitions, constructions, lemmas, propositions, and main theorems (Proposition 2.1, Lemma 2.1, Theorem 1, Lemma 3.1, Theorem 2, Remark 1, Lemma 3.2, and Theorem 3).

- **Namespace containment**: All declarations live strictly inside `namespace Papers.arxiv_2607_26603`, built directly on canonical `Mathlib` and `TauCeti` vector bundle, Riemannian manifold, and metric contraction carriers.
- **Amended hypotheses (`## Formalization Notes`)**: Four statement-level omissions or discrepancies in `arXiv:2607.26603` have been documented in `## Formalization Notes`, proved necessary via compiling counterexamples on compact bases and smooth Riemannian vector bundles (`ErrataBase.lean`, `ErrataFiber.lean`), and incorporated cleanly into the formalized theorems.
- **Strengthening of Theorem 2 and Lemma 3.2**: In `Ksife-GTZ-final.tex` (lines 250–251, 635, 797), Theorem 2 and Lemma 3.2 additionally assumed `B_φ` and `B_ψ` to be sufficiently small. Using bounded-plus-Hölder interpolation (`min_bound_holder_interp` and `interp_baseHolder_of_bound_and_lin_holder` in `BaseHolderCover.lean`), the formalization proves Lemma 3.2 and Theorem 2 without any smallness assumption on `B_φ` or `B_ψ` beyond admissibility in `C^{0,1}_b(E; δ)`.
- **Non-vacuity**: `nontrivial_hyperbolic_bundle_joint_witness` (`JointWitness.lean`) verifies joint satisfiability of all hypotheses on a nontrivial hyperbolic bundle over `AddCircle (1 : ℝ)`.

---

## Module Map & Source Correspondence

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2607_26603/Defs.lean) | Section 1 (defs, `(1.1)`–`(1.8)`) | `IsBundleNorm`, `IsContinuousBundleNorm`, `riemannianBundleNorm`, `IsHyperbolicBundleAuto`, `IsAdaptedBundleNorm`, `HasTwoSidedBundleBounds`, `IsAdmissiblePerturbation`, `IsFiberHolder`, `IsBaseHolderAuto`, `IsBaseHolderFiberMap`, `IsLocalBaseHolderFiberMap`, `IsConjugacyOverId` |
| [`AdaptedNorm.lean`](Papers/arxiv_2607_26603/AdaptedNorm.lean) | Section 2 (Lemma 2.1, Prop. 2.1, Remark 1) | `exists_norm_bounds_of_isCompact_subset`, `exists_nhds_bundleNorm_ratio_lt`, `IsHyperbolicBundleAuto.exists_adaptedBundleNorm`, `exists_hasTwoSidedBundleBounds` |
| [`JointWitness.lean`](Papers/arxiv_2607_26603/JointWitness.lean) | Section 1 joint satisfiability | `nontrivial_hyperbolic_bundle_joint_witness` |
| [`ErrataBase.lean`](Papers/arxiv_2607_26603/ErrataBase.lean) | Theorem 2 / Lemma 3.2 counterexamples | `erratum2_nonzero_zero_section_counterexample`, `erratum3_non_bilipschitz_counterexample` |
| [`ErrataFiber.lean`](Papers/arxiv_2607_26603/ErrataFiber.lean) | Sec. 1 (`L208`), Eq. `(1.6)`, Thm. 3 counterexamples | `erratum1_sup_bound_counterexample`, `erratum1_degenerate_splitting_nonpos_ratio`, `erratum4_nonzero_zeroSection_smooth_counterexample` |
| [`FiberSpace.lean`](Papers/arxiv_2607_26603/FiberSpace.lean) | Section 3 (`C_b(E)`, `(A + φ)⁻¹`, `𝒯`) | `BoundedBundleSection`, `perturbedFiberInvBundleMap`, `perturbedBundleHomeomorph`, `pushforwardOp`, `pushforwardFixedPoint` |
| [`FiberHolder.lean`](Papers/arxiv_2607_26603/FiberHolder.lean) | Section 3 (Lemma 3.1, Theorem 1, `(1.6)`) | `IsAdmissibleFiberExponent`, `conjugacyBundleHomeo`, `lemma_3_1_perturbed_conjugacy`, `theorem_1_fiber_holder_linearization`, `IsHyperbolicBundleAuto.exists_fiber_holder_linearization` |
| [`SplittingHolder.lean`](Papers/arxiv_2607_26603/SplittingHolder.lean) | Section 3 (`P_x, Q_x` basewise Hölder) | `exists_uniform_opBound_on_bundle`, `exists_chart_norm_bounds_on_baseSet`, `exists_baseHolder_splittingProj` |
| [`SplittingOpsHolder.lean`](Papers/arxiv_2607_26603/SplittingOpsHolder.lean) | Section 3 (`A^s, A^u, φ^s, φ^u` Hölder) | `IsBaseHolderAuto.mono_exp`, `IsBaseHolderAuto.proj_comp`, `IsBaseHolderFiberMap.proj_comp`, `exists_baseHolder_restrictedOps` |
| [`SmoothManifoldBridge.lean`](Papers/arxiv_2607_26603/SmoothManifoldBridge.lean) | Section 4 (`C^1` partition of unity, `D_v Φ(0)`) | `exists_contMDiff_one_partitionOfUnity`, `Diffeomorph.exists_isBiLipschitzHomeomorph`, `bundleZeroSectionDeriv`, `hasFDerivAt_bundleFiberMap_zero` |
| [`BaseHolderCover.lean`](Papers/arxiv_2607_26603/BaseHolderCover.lean) | Remark 1 cover & Section 3 stable step | `chartNorm`, `exists_remark1_cover`, `exists_baseHolder_params`, `min_bound_holder_interp`, `BaseHolderSectionSet`, `pushforwardStable_baseHolder_step` |
| [`BaseHolderUnstable.lean`](Papers/arxiv_2607_26603/BaseHolderUnstable.lean) | Section 3 (Lemma 3.2 unstable step) | `pushforwardUnstable_baseHolder_step` |
| [`BaseHolderOperator.lean`](Papers/arxiv_2607_26603/BaseHolderOperator.lean) | Section 3 (Lemma 3.2 `𝒯`-invariance) | `mapsTo_pushforwardOp_baseHolder`, `exists_baseHolder_pushforwardFixedPoint_remark1` |
| [`SmoothCutoffMaps.lean`](Papers/arxiv_2607_26603/SmoothCutoffMaps.lean) | Section 4 (`ξ = ∑ η_i ρ_i`, `F = A + φ`) | `bundleSmoothCutoff`, `cutoffPerturbation`, `cutoffGlobalExtension`, `isContinuousBundleMap_cutoffPerturbation`, `exists_fiberHomeomorph_of_lipschitz` |
| [`SmoothCutoff.lean`](Papers/arxiv_2607_26603/SmoothCutoff.lean) | Section 4 (coordinate `C^2` cutoff bounds) | `exists_isBaseHolderAuto_bundleZeroSectionDeriv`, `exists_smooth_cutoff_global_extension` |
| [`BaseHolder.lean`](Papers/arxiv_2607_26603/BaseHolder.lean) | Lemma 3.2, Theorem 2, Remark 2 | `lemma_3_2_base_holder_perturbed_admissibleExp`, `lemma_3_2_base_holder_perturbed`, `theorem_2_base_holder_linearization`, `IsHyperbolicBundleAuto.exists_base_fiber_holder_linearization` |
| [`LocalSmooth.lean`](Papers/arxiv_2607_26603/LocalSmooth.lean) | Section 4 & Theorem 3 | `theorem_3_local_smooth_conjugacy` |

The root export module [`../arxiv-2607.26603.lean`](Papers/arxiv_2607_26603/) imports all seventeen modules cleanly.
