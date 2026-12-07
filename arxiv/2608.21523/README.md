# What Neural Network Field Theory Can and Cannot Realise on a Computer (`arXiv:2608.21523v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Author:** Thomas R. Harvey
* **Source:** [`arXiv:2608.21523v2`](https://arxiv.org/abs/2608.21523) (submitted 2026-08-27, revised 2026-08-31)
* **Namespace:** `Papers.arxiv_2608_21523`
* **Axioms:** Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers all definitions, propositions, theorems, and appendix proofs of `arXiv:2608.21523v2` (Sections 2–5 and Appendices A–B):

1. **Higher-dimensional no-go theorem (`d ≥ 2`, Section 2 & Appendix A):** Every pointwise random-field ensemble `f : Ω → EuclideanSpace ℝ (Fin d) → ℝ` satisfying finite pointwise variance `(R1)`, Euclidean invariance `(R2)`, continuous two-point kernel `(R3)`, and two-point reflection positivity across `{x | x₀ = 0}` `(R4)` in dimension `d ≥ 2` has a constant two-point correlation function `S₂(x, y) = K(0)` and `f ω x = f ω y` almost surely for all `x, y` (`ae_eq_of_reflectionPositive`, Theorem 2.1). Consequently, any non-constant continuous Euclidean-invariant two-point kernel has a strictly positive reflection-positivity defect (`nonconst_twoPoint_reflectionPositivity_fails`).
2. **QFT vs. EFT regime separation (Section 3):** Consequences of Theorem 2.1 for finite-width neural network ensembles and width-`N` sequences in the exact QFT limit (`qft_finiteWidth_noGo`, `qft_limit_pointwise_noGo`) versus effective field theory (EFT) scale-separated regimes with controlled UV truncation (`eft_finiteWidth_scale_separation`, `eft_limit_truncation_control`).
3. **One-dimensional finite-width obstruction (`d = 1`, Section 4 & Appendix B):** For any random cosine network of width `N ≥ 1` whose infinite-width two-point kernel is a non-constant completely monotone finite-mass kernel `K(t) = ∫_{m>0} e^{-m|t|} dμ(m)`, restricting the Osterwalder–Schrader quadratic form to the two-dimensional subspace `span {v, ψ}` produces `A_{2×2}(N) = A_∞ + N⁻¹ D + N⁻² E` with `det A_{2×2}(N) = -(D_{01}/N)² < 0`, yielding an explicit `Ω(1/N²)` reflection-positivity defect lower bound at every finite width `N ≥ 1` (`cosineNetwork_reflectionPositivity_fails_every_width`, Theorem 4.1). In particular, a Cauchy-distributed frequency network reproduces the free-field two-point function `e^{-m|t|}` at every width `N ≥ 1` while violating reflection positivity at every width `N ≥ 1` (`cauchyCosineNetwork_twoPointFn_eq`, `cauchyCosineNetwork_reflectionPositivity_fails`).
4. **Escape routes (Section 5):**
   * *Relaxing finite pointwise variance (Section 5.1):* Normal-ordered vertex operators `:e^{α f}: = e^{α f - α² K₀ / 2}` for centered Gaussian fields have `𝔼[:e^{α f}:] = 1` and `Var(:e^{α f}:) = e^{α² K₀} - 1` (diverging logarithmically in `d = 2` and as `exp(c α² Λ^{d-2})` in `d ≥ 3` as the UV cutoff `Λ → ∞`), while spatially smeared observables `∫ φ(x) f(x) dx` remain finite-variance when integrated against an integrable correlation bound (`smearedObservable_secondMoment_le`).
   * *Relaxing exact rotation invariance (Section 5.2):* Tensor-product cosine networks with independent Cauchy-distributed frequencies along each coordinate axis reproduce `S₂(x, y) = ∏_{i=0}^{d-1} e^{-m |xᵢ - yᵢ|}` at every width `N ≥ 1`, satisfy `(R1)`, `(R3)`, translation invariance, and reflection positivity across every coordinate hyperplane (`productCosineNetwork_twoPointReflectionPositive`), and break `O(d)` rotation invariance (`productCosineNetwork_not_rotationInvariant`).

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2–4 | [`Papers/arxiv-2608.21523/Defs.lean`](Papers/arxiv_2608_21523/Defs.lean) | `IsPointwiseEnsemble`, `twoPointFn`, `IsEuclideanInvariantTwoPoint`, `hyperplaneReflect`, `IsTwoPointReflectionPositive`, `reflectionPositivityDefect`, `cosineNetworkField`, `completelyMonotoneFiniteMassKernel` |
| Section 4 & Appendix B | [`Papers/arxiv-2608.21523/CosineNetworkMoments.lean`](Papers/arxiv_2608_21523/CosineNetworkMoments.lean) | `integral_cos_three_uniformTwoPi`, `integral_cos_four_uniformTwoPi`, `cosineNetwork_twoPointFn_eq`, `cosineNetwork_fourPoint_eq`, `cosineNetwork_connectedFourPoint_special`, `cauchyWeight_integral_cos` |
| Appendix A (Steps 1–2) | [`Papers/arxiv-2608.21523/MomentumRepresentation.lean`](Papers/arxiv_2608_21523/MomentumRepresentation.lean) | `twoPointKernel_eq_integral_cos`, `momentumMeasure_map_linearIsometryEquiv`, `gaussianSmearedTwoPointFn`, `gaussianSmearedTwoPointFn_eq_integral_cos`, `gaussianSmearedTwoPointFn_convexOn` |
| Sections 2–3 & Appendix A (Steps 3–5) | [`Papers/arxiv-2608.21523/NoGoHigherDim.lean`](Papers/arxiv_2608_21523/NoGoHigherDim.lean) | `gaussianSmearedTwoPointFn_eq_const_of_reflectionPositive`, `twoPointFn_const_of_reflectionPositive`, `ae_eq_of_reflectionPositive` (Theorem 2.1), `nonconst_twoPoint_reflectionPositivity_fails`, `qft_finiteWidth_noGo`, `eft_finiteWidth_scale_separation` |
| Section 4 & Appendix B | [`Papers/arxiv-2608.21523/OneDimFailure.lean`](Papers/arxiv_2608_21523/OneDimFailure.lean) | `expSum_roots_le`, `minRayleigh_reflectedTwoPointMatrix_eq_zero`, `cosineNetworkTwoDimOSMatrix_decomposition`, `cosineNetwork_coupling_ne_zero`, `cosineNetwork_reflectionPositivity_fails_every_width` (Theorem 4.1), `cauchyCosineNetwork_reflectionPositivity_fails` |
| Section 5 | [`Papers/arxiv-2608.21523/WaysOut.lean`](Papers/arxiv_2608_21523/WaysOut.lean) | `normalOrderedVertex`, `normalOrderedVertex_variance`, `vertexVariance_twoDim_cutoff`, `vertexVariance_higherDim_cutoff`, `smearedObservable_secondMoment_le`, `productCosineNetwork_twoPointFn_eq`, `productCosineNetwork_twoPointReflectionPositive`, `productCosineNetwork_not_rotationInvariant` |

## Source & Attribution

- **Title**: *What Neural Network Field Theory Can and Cannot Realise on a Computer*
- **Author(s)**: Thomas R. Harvey
- **Copyright**: Copyright © 2026 Thomas R. Harvey (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2608.21523> (`arXiv:2608.21523v2`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

* **Section 3 EFT regime lemmas (`eft_finiteWidth_scale_separation`, `eft_limit_truncation_control`):** Section 3 of `arXiv:2608.21523v2` discusses the physical and computational implications of Theorem 2.1 (`nonconst_twoPoint_reflectionPositivity_fails`) across the four cells of Table 1 without specifying a concrete EFT Lagrangian or UV-regulated interacting QFT. Accordingly, `eft_finiteWidth_scale_separation` and `eft_limit_truncation_control` in `NoGoHigherDim.lean` formalize the conditional Section 3.3 and 3.4 arguments by pairing the unconditional Theorem 2.1 reflection-positivity obstruction (`¬ IsTwoPointReflectionPositive`) with explicit scaling and truncation-error hypotheses on the parameters `(C_int, C_rp, k, α, ε, p, scale)` and `(O_qft, ε_N, ε_reg)`.
* **Measure normalization:** In `MomentumRepresentation.lean` and `NoGoHigherDim.lean`, `IsPointwiseEnsemble μ f` does not require `[IsProbabilityMeasure μ]`, slightly generalizing Theorem 2.1 to arbitrary measures with finite pointwise second moments; all `cosineNetworkMeasure`, `cauchyMeasure`, `centeredGaussianMeasure`, and `productCosineNetworkMeasure` instances are proven to be probability measures.
