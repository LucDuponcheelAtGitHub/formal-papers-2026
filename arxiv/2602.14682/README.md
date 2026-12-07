# Exposing Diversity Bias in Deep Generative Models (`arXiv:2602.14682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and algorithmic invariants in Farzan Farnia, Mohammad Jalali, and Azim Ospanov, *"Exposing Diversity Bias in Deep Generative Models: Statistical Origins and Correction of Diversity Error"* (`arXiv:2602.14682v1`).

## Formalization Notes

1. **Appendix A.2 (`text/Z-proofs.tex`, lines 48 and 56–58; `prop:vendi_concentration_single_eval_app`)**:
   In Appendix A.2 of `arXiv:2602.14682v1`, the bounded-differences stability constant for the `m`-sample logarithmic Vendi score is defined as
   $$c_m := \frac{1}{m}\log(2m - 1) + h\!\left(\frac{1}{m}\right), \qquad h(t) := -t\log t - (1 - t)\log(1 - t),$$
   and line 48 states that $c_m \le \frac{\log(em)}{m}$ holds for every integer $m$, leading to the simplified deviation radius $t_\delta := \sqrt{\frac{\log^2(em)\log(2/\delta)}{2m}}$ in Proposition 2 (`eq:ent_conc_app`, `eq:vendi_mult_app`).

   While the proof on lines 146–150 correctly bounds the second summand $h(1/m) \le \frac{1}{m}\log(em)$ for $m \ge 2$, the first summand $\frac{1}{m}\log(2m - 1)$ is omitted when combining the two terms. In fact, $c_m > \frac{\log(em)}{m}$ for every integer $m \ge 2$: at $m = 2$,
   $$c_2 = \frac{1}{2}\log 3 + h\!\left(\frac{1}{2}\right) = \frac{1}{2}\log 3 + \log 2 = \frac{1}{2}\log 12 \approx 1.2425 > 0.8466 \approx \frac{1}{2}\log(2e).$$

   - **Counterexample (`Papers/arxiv_2602_14682/AudenaertContinuity.lean`)**: `Papers.arxiv_2602_14682.exists_vendiStabilityConst_gt_paper_bound` exhibits $m = 2 \ge 2$ satisfying $\log(em)/m < c_m$.
   - **Amended Statement (`Papers/arxiv_2602_14682/AudenaertContinuity.lean` and `Papers/arxiv_2602_14682/VendiConcentration.lean`)**: Using $2m - 1 \le em$ for all $m \ge 2$, both summands in $c_m$ are bounded by $\log(em)/m$, giving the valid upper bound $c_m \le \frac{2\log(em)}{m}$ (`Papers.arxiv_2602_14682.vendiStabilityConst_le`). Substituting this bound into the McDiarmid radius yields the valid simplified deviation radius
     $$t_\delta := \sqrt{\frac{2\log^2(em)\log(2/\delta)}{m}}$$
     (`Papers.arxiv_2602_14682.vendiSimplifiedRadius`), under which `Papers.arxiv_2602_14682.vendi_concentration_single_eval` establishes both the exact $c_m$-radius concentration and the multiplicative Vendi concentration interval $e^{\mathbb{E}[\mathsf{Ent}_m] - t_\delta} \le \mathsf{Vendi}_m \le e^{\mathbb{E}[\mathsf{Ent}_m] + t_\delta}$.

## Source & Attribution

- **Title**: *Exposing Diversity Bias in Deep Generative Models: Statistical Origins and Correction of Diversity Error*
- **Author(s)**: Farzan Farnia, Mohammad Jalali, Azim Ospanov
- **Copyright**: Copyright © 2026 Farzan Farnia, Mohammad Jalali, Azim Ospanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14682 (`arXiv:2602.14682v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations in this formalization live inside `namespace Papers.arxiv_2602_14682` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers all theoretical results in Sections 4, 5, and 7 and Appendices A.1–A.3 and B of `arXiv:2602.14682v1`:

1. **Kernel Preliminaries & Diversity Scores (Section 4)**: Normalized positive semidefinite kernels `IsNormalizedPDKernel` (including the infinite-dimensional Gaussian RBF kernel `gaussianRBFKernel`), sample Gram and normalized kernel matrices, Hilbert/inner-product-space feature maps and local Gram-square-root feature extraction (`gramSqrtFeature`), empirical and population kernel covariance matrices, spectral equivalence `H(n⁻¹ K) = H(Ĉ_X)` via singular value invariance, sample and population Vendi scores, and sample and population order-2 RKE scores.
2. **Downward Bias of Plug-In Shannon Entropy & Expected Log-Vendi Monotonicity (Section 5, Proposition 1, Appendix A.1)**: Unbiasedness of empirical frequencies, downward bias `𝔼[H(P̂_n)] ≤ H(P)` via concavity of Shannon entropy, uniform entropy `log r`, and monotone non-decrease of expected log-Vendi `m ≤ n → 𝔼[H(Ĉ_m)] ≤ 𝔼[H(Ĉ_n)]` for arbitrary normalized PSD kernels via leave-one-out subset averaging and concavity of von Neumann entropy.
3. **Audenaert Continuity & Single-Evaluation Concentration of Log-Vendi and Vendi Scores (Proposition 2, Appendix A.2)**: Binary entropy, sharp total-variation continuity of Shannon entropy, Weyl eigenvalue monotonicity, Audenaert's sharp von Neumann entropy continuity bound, rank-one trace-norm perturbation bound `‖uuᵀ - vvᵀ‖₁ ≤ 2`, bounded-differences sensitivity `c_m` for arbitrary normalized PSD kernels, sub-Gaussian MGF concentration via McDiarmid's inequality, and `1 - δ` high-probability concentration intervals for both `log-Vendi` and multiplicative `Vendi`.
4. **Entropy Projection Principle (Section 7, Theorem 1, Appendix A.3)**: Convexity of entropy superlevel sets `𝒞_ρ = {Q ∈ 𝒫 : H(Q) ≥ ρ}`, Pythagorean inequalities for metric projections in inner-product spaces and Bregman I-projections, contraction of Hilbertian discrepancies (including MMD/KD) and Bregman divergences onto `𝒞_ρ`, and specialization to forward Kullback–Leibler divergence on the probability simplex.
5. **Empirical-Support Post-Hoc Projection & Sampling-Time Guidance (Section 7.1, Proposition 3, Algorithms 1–2, Appendix B)**: Reweighted empirical measures on the simplex `Δ_M`, squared MMD/KD quadratic form and Fréchet gradient, concavity of empirical-support and weighted Gram von Neumann entropy (`diag(√q) K diag(√q)`) and convexity of their superlevel sets, Fréchet differentiability (`HasFDerivAt`) of the VNE objective, VNE Lagrangian, order-2 inverse-RKE potential, and RKE-penalized objective, simplex/dual-nonnegativity invariants for primal–dual exponentiated-gradient VNE projection (Algorithm 1), order-2 inverse-RKE projection via the Schur product theorem (Algorithm 2), and sampling-time inverse-RKE guidance updates.

Empirical benchmark tables and training curves in Sections 5.1, 5.2, 6, 8, and Appendix C are experimental evaluations rather than mathematical theorems and are out of scope.

## Module Map

- `Papers/arxiv_2602_14682.lean`: Root umbrella module importing all formalization components.
- `Papers/arxiv_2602_14682/Preliminaries.lean`: Section 4 normalized PSD kernels, Gaussian RBF kernel, Hilbert-space and Gram-square-root feature maps, empirical/population kernel covariances, spectral entropy equivalence, Vendi scores, and RKE scores.
- `Papers/arxiv_2602_14682/AudenaertContinuity.lean`: Binary entropy, Shannon TV continuity, Weyl eigenvalue monotonicity, Audenaert's von Neumann entropy continuity theorem, Vendi stability constant `c_m ≤ 2 log(em) / m`, and `m = 2` counterexample to `c_m ≤ log(em) / m`.
- `Papers/arxiv_2602_14682/EntropyBias.lean`: Section 5 & Appendix A.1 plug-in Shannon entropy downward bias, uniform entropy `log r`, and Proposition 1 (`expected_sampleLogVendi_mono`).
- `Papers/arxiv_2602_14682/VendiConcentration.lean`: Appendix A.2 rank-one trace-norm bound, bounded differences of `sampleLogVendi`, McDiarmid sub-Gaussian MGF, and Proposition 2 (`vendi_concentration_single_eval`).
- `Papers/arxiv_2602_14682/EntropyProjection.lean`: Section 7 & Appendix A.3 superlevel convexity (`superlevel_convex`), Hilbert/Bregman Pythagorean inequalities (`hilbert_pythag`, `three_point`, `bregman_pythag`), Theorem 1 (`entropy_projection_hilbert`, `entropy_projection_bregman`), and KL specialization (`kl_entropy_projection_contraction`).
- `Papers/arxiv_2602_14682/EmpiricalProjection.lean`: Section 7.1 & Appendix B reweighted empirical measures, squared KD convexity, Proposition 3 (`empiricalSupportVNE_concaveOn_simplex`, `weightedGramMatrix_vonNeumannEntropy_concaveOn_simplex`), weighted Gram spectral equivalence, VNE and RKE Fréchet gradients (`HasFDerivAt`), Algorithm 1 (`vneProjStep_invariant`), order-2 RKE projection and Algorithm 2 (`rkeProjStep_mem_probSimplex`), and sampling-time inverse-RKE guidance.
