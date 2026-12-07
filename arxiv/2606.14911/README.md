# Moving Target SAR Imaging Using Planar Arrays and MD-CRT — Part II: Two Subarray Designs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and analytical subarray design comparisons in Guangpu Guo and Xiang-Gen Xia, *Moving Target SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part II: Two Subarray Designs* (`arXiv:2606.14911v1`).

## Formalization Notes

### 1. Interior Non-Wraparound Condition in Theorem 2

- **Source location**: `part2.tex`, Section III-B, Theorem 2 (`part2.tex:616–625`).
- **Note**: Theorem 2 states that under the common-scaling condition $\beta_1 = \beta_2 = \beta$, if $\mathbf{f}^{\mathrm{int}} \in \mathcal{N}(\mathbf{R}_f)$ and $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty < \Lambda_f / 4$, then $\mathbf{f}^{\mathrm{int}}$ can be robustly recovered from the noisy vector remainders $\tilde{\mathbf{r}}_1$ and $\tilde{\mathbf{r}}_2$ with $\|\hat{\mathbf{f}}^{\mathrm{int}} - \mathbf{f}^{\mathrm{int}}\|_\infty \le \max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty$.
- **Mathematical reason**: When $\mathbf{f}^{\mathrm{int}}$ lies on or near the boundary of the half-open fundamental parallelepiped $\mathcal{N}(\mathbf{R}_f)$, a perturbation satisfying $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty < \Lambda_f / 4$ can push $\mathbf{f}^{\mathrm{int}} + \Delta\mathbf{r}_1$ outside $\mathcal{N}(\mathbf{R}_f)$, causing modulo-$\mathbf{R}_f$ reduction to wrap to the opposite boundary of $\mathcal{N}(\mathbf{R}_f)$. Specifically, on the separable planar design of Example 5 (`ex5N₁ = diag(20, 5)`, `ex5N₂ = diag(5, 20)`, `ex5R = 20 I`, `ex5G = 5 I`, $\Lambda_f = 5$), $\mathbf{f}^{\mathrm{int}} = [0, 0]^\top \in \mathcal{N}(\mathbf{R}_f)$ with perturbations $\Delta\mathbf{r}_1 = [-1, 0]^\top$, $\Delta\mathbf{r}_2 = [0, 0]^\top$ satisfies $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty = 1 < 5/4 = \Lambda_f/4$, yet $\mathbf{f}^{\mathrm{int}} + \Delta\mathbf{r}_1 = [-1, 0]^\top \notin \mathcal{N}(\mathbf{R}_f)$ wraps modulo $\mathbf{R}_f$ to $\mathbf{f}_{\mathrm{alt}} = [19, 0]^\top \in \mathcal{N}(\mathbf{R}_f)$ at $\ell_\infty$-distance $19 > 1$, whose own remainders modulo $(\mathbf{N}_1, \mathbf{N}_2)$ with perturbations $([0, 0]^\top, [1, 0]^\top)$ of $\ell_\infty$-norm $1 < 5/4$ are indistinguishable from $([-1, 0]^\top, [0, 0]^\top)$.
- **Formalization repair & counterexample**:
  - Counterexamples: `Papers.arxiv_2606_14911.ex5_boundary_wraparound_counterexample` and `Papers.arxiv_2606_14911.ex5_boundary_wraparound_decoder_failure` in [`Papers/arxiv_2606_14911/PlanarArrayDesigns.lean`](Papers/arxiv_2606_14911/PlanarArrayDesigns.lean).
  - Amended statements: `Papers.arxiv_2606_14911.robust_mdcrt_recovery` in [`Papers/arxiv_2606_14911/LatticeCRT.lean`](Papers/arxiv_2606_14911/LatticeCRT.lean) and `Papers.arxiv_2606_14911.common_scaling_noisy_recovery` in [`Papers/arxiv_2606_14911/CommonScaling.lean`](Papers/arxiv_2606_14911/CommonScaling.lean) retain $\mathbf{f}^{\mathrm{int}} \in \mathcal{N}(\mathbf{R}_f)$ and include the sharp non-wraparound guard $\mathbf{f}^{\mathrm{int}} + \Delta\mathbf{r}_1 \in \mathcal{N}(\mathbf{R}_f)$ (instantiated unconditionally on an interior point in `Papers.arxiv_2606_14911.ex5_noisy_recovery_instantiation`).

### 2. Standing Positivity Convention on Array Scale Factors $\alpha_j$

- **Source location**: `part2.tex`, Section II-A (`part2.tex:169–174`) and Section IV-A (`part2.tex:711–736`).
- **Note**: In Section IV-A, the paper deduces $\alpha_1 = \alpha_2$ and $\det(\mathbf{M}_1) = \det(\mathbf{M}_2)$ from $\alpha_1^2 |\det(\mathbf{M}_1)| = \alpha_2^2 |\det(\mathbf{M}_2)|$ and $\alpha_1 \det(\mathbf{M}_1) = \alpha_2 \det(\mathbf{M}_2)$ using the standing positivity convention $\alpha_1, \alpha_2 > 0$. Without positivity, sign-flipped pairs such as $\alpha_1 = 1$, $\mathbf{M}_1 = \mathbf{I}$ and $\alpha_2 = -1$, $\mathbf{M}_2 = \mathrm{diag}(-1, 1)$ satisfy both equations while $\alpha_1 \ne \alpha_2$.
- **Formalization**: In [`Papers/arxiv_2606_14911/SeparatedComparison.lean`](Papers/arxiv_2606_14911/SeparatedComparison.lean), `Papers.arxiv_2606_14911.planar_common_scaling_equal_elements_abs` proves $|\alpha_1| = |\alpha_2|$ and $|\det(\mathbf{M}_1)| = |\det(\mathbf{M}_2)|$ requiring only $\alpha_1, \alpha_2 \ne 0$, `Papers.arxiv_2606_14911.planar_common_scaling_equal_elements` proves $\alpha_1 = \alpha_2$ and $\det(\mathbf{M}_1) = \det(\mathbf{M}_2)$ under $0 < \alpha_1, \alpha_2$, and `Papers.arxiv_2606_14911.planar_common_scaling_sign_flip_example` exhibits the sign-flip necessity of positivity.

## Source & Attribution

- **Title**: *Moving Target SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part II: Two Subarray Designs*
- **Author(s)**: Guangpu Guo, Xiang-Gen Xia
- **Copyright**: Copyright © 2026 Guangpu Guo, Xiang-Gen Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14911 (`arXiv:2606.14911v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, intermediate lemmas, propositions, theorems, and analytical design examples from Sections II–IV of `part2.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including constructive proofs of exact and robust two-modulus multidimensional Chinese remainder theorem (MD-CRT) recovery. Section V presents empirical Monte Carlo simulation plots (`sim1_*.png`, `sim2_*.png`, `3d*.png`) rather than formal mathematical claims and is outside the formal scope.

## Module Structure

- [`Papers/arxiv_2606_14911/Defs.lean`](Papers/arxiv_2606_14911/Defs.lean): Fundamental parallelepipeds $\mathcal{N}(\mathbf{A})$, integer matrix congruences, left divisibility, $\mathrm{lcrm}$, $\mathrm{gcld}$, lattice minimum nonzero $\ell_\infty$-distance, componentwise nearest-integer rounding, 2D planar SAR signal model, matrix moduli $\mathbf{N}_j$, scaling factors $\beta_j$, quantization and noisy remainder error vectors, and the common-scaling condition.
- [`Papers/arxiv_2606_14911/LatticeCRT.lean`](Papers/arxiv_2606_14911/LatticeCRT.lean): FPD residue uniqueness and remainder map, lattice characterizations and existence of $\mathrm{lcrm}$ and $\mathrm{gcld}$, Bézout matrix identities, exact two-modulus MD-CRT uniqueness and decoding, and constructive robust two-modulus MD-CRT recovery under $\max_{j=1,2}\|\Delta\mathbf{r}_j\|_\infty < \lambda_{\mathcal{L}(\mathbf{G}_f)}/4$.
- [`Papers/arxiv_2606_14911/CommonScaling.lean`](Papers/arxiv_2606_14911/CommonScaling.lean): Quantization and noisy residual bounds from Section II-B, Common-Scaling Noiseless Recovery, Common-Scaling Noisy Recovery, unambiguous range preservation, and strict condition and error-bound comparisons over the general two-subarray formulation.
- [`Papers/arxiv_2606_14911/SeparatedComparison.lean`](Papers/arxiv_2606_14911/SeparatedComparison.lean): Impossibility of common scaling for equal-size 1D linear subarrays, 2D equal-element common-scaling characterization (both magnitude-only and positive-scale forms), real-valued generalized LCM (`realLcm`), concrete verification of Example 1 and Example 2, and shift error-bound comparison.
- [`Papers/arxiv_2606_14911/PlanarArrayDesigns.lean`](Papers/arxiv_2606_14911/PlanarArrayDesigns.lean): Concrete verification of the non-separable, uniform, separable, and orthogonal-1D array designs under fixed platform size and minimum spacing constraints, together with unambiguous range determinant, worst-case error-bound, and element-count comparisons, as well as the Theorem 2 boundary counterexamples and interior noisy recovery witness.
