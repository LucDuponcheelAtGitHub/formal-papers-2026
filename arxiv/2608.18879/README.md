# Adaptive Resolution Frames: A Multilevel Framework in Hilbert Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Adaptive resolution frames: A multilevel framework in Hilbert spaces* (`arXiv:2608.18879v1`).

## Formalization Notes

All citations below refer to the compiled text of Jahangir Cheshmavar, *Adaptive resolution frames: A multilevel framework in Hilbert spaces*, `AR-Frames.tex` (`arXiv:2608.18879v1`).

---

### Note 1: Eigenbasis Diagonalization of $S_k$ on Infinite-Dimensional Levels

- **Source location**: Section 2, Proposition 2.1(i), `AR-Frames.tex` lines 402–404 (statement) and lines 431–440 (proof), `arXiv:2608.18879v1`.
- **Note**: Proposition 2.1(i) states that there exists an orthonormal basis of $\mathcal{H}$ in which every levelwise frame operator $S_k$ is diagonal, and its proof invokes the spectral theorem on each $S_k$ because each $S_k$ is bounded, positive, self-adjoint, and invertible on $\mathcal{H}_k$. However, $S_k \ge A I_{\mathcal{H}_k} > 0$ implies that $S_k$ is never compact when $\mathcal{H}_k$ is infinite-dimensional, so $S_k$ need not possess any eigenvalues or an orthonormal eigenbasis.
- **Lean counterexample** ([`SpectralCounterexample.lean`](Papers/arxiv_2608_18879/SpectralCounterexample.lean)):
  - `ce1Frame` with partition `ce1Partition` and unit weights `1` on the separable Hilbert space `ce1Space` ($\ell^2(\mathbb{N}, \ell^2(\mathbb{Z}, \mathbb{C}))$) is a valid $(1/4, 9/4)$-`AR`-frame (`isARFrameWithBounds_ce1Frame`) with orthogonal level decomposition (`isOrthogonalLevelDecomp_ce1Frame`), and `ce1LevelShift` satisfies $T(\mathcal{H}_k) \subseteq \mathcal{H}_{k+1}$ and $\|S^{-1} T\| < 1$ (`ce1LevelShift_mapsTo`, `norm_arFrameEquiv_symm_comp_ce1LevelShift_lt_one`).
  - Level $0$ has $S_0 = \frac{5}{4} I + \frac{1}{2}(L + R)$ on $\ell^2(\mathbb{Z}, \mathbb{C})$, which has empty point spectrum (`arLevelFrameCLM_zero_ce1Frame_no_eigenvector`), so no Hilbert basis of `ce1Space` diagonalizes $S_0$ (`not_exists_hilbertBasis_diag_ce1Frame`).
- **Adjusted formulation** ([`BlockIteration.lean`](Papers/arxiv_2608_18879/BlockIteration.lean)):
  - Both the block-diagonal structure of $S$ (`conj_arHilbertSumEquiv_arFrameCLM`), the strictly lower-triangular structure of $T$ (`arLevelShiftCLM`, `arHilbertSumEquiv_comp_apply_zero`, `arHilbertSumEquiv_comp_apply_succ`, `arSubspaceBlock_eq_zero_of_ne_succ`), and all of Proposition 2.1(ii) on Richardson iteration (`isUnit_arFrameCLM_sub`, `arSubEquiv`, `norm_sub_arRichardsonSeq_le`, `tendsto_arRichardsonSeq`) hold unconditionally without compactness or finite-dimensionality.
  - Under the additional hypothesis that every resolution subspace $\mathcal{H}_k$ is finite-dimensional (`[∀ k, FiniteDimensional 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)]`), `arEigenBasis` furnishes an orthonormal eigenbasis of $\mathcal{H}$ diagonalizing every $S_k$ and $S$ (`arLevelAmbientCLM_arEigenBasis_self`, `arLevelAmbientCLM_arEigenBasis_ne`, `arFrameCLM_arEigenBasis`).

---

### Note 2: Identification of $I - P_\alpha S$ vs. $I - D_\alpha S$ and Spectral Endpoint Tightness

- **Source location**: Section 2, Proposition 2.3(ii) and Remark 2.4, `AR-Frames.tex` lines 500–537 (statement), lines 587–655 (proof), and lines 659–668 (Remark 2.4), `arXiv:2608.18879v1`.
- **Note**:
  1. *(Preconditioner mismatch)* Proposition 2.3 defines $P_\alpha = \bigoplus_{k=1}^\infty \alpha_k S_k^{-1}$ (Eq. (7)) and shows $P_\alpha S = \bigoplus_{k=1}^\infty \alpha_k I_{\mathcal{H}_k}$ (from Eq. (9)) in Part (i), so the level-$k$ block of $I - P_\alpha S$ is $(1 - \alpha_k) I_{\mathcal{H}_k}$. Part (ii) instead analyzes the level-$k$ error block $I_{\mathcal{H}_k} - \alpha_k S_k$, which corresponds to the scalar-per-level preconditioner $D_\alpha = \bigoplus_{k=1}^\infty \alpha_k I_{\mathcal{H}_k}$ (`arScalarPrecond`) rather than $P_\alpha$ (Remark 2.4 likewise reiterates $P_{\alpha^*} = \bigoplus_{k=1}^\infty \frac{2}{A_k + B_k} S_k^{-1}$). For $P_\alpha$ itself, the optimal choice is $\alpha_k = 1$ (giving $P_1 = S^{-1}$ and $\|I - P_1 S\| = 0$), not $\alpha_k^* = 2 / (A_k + B_k)$.
  2. *(Spectral tightness)* Even for $D_\alpha$, the Loewner hypothesis $0 < A_k I_{\mathcal{H}_k} \le S_k \le B_k I_{\mathcal{H}_k}$ (line 500) implies only $\sigma(S_k) \subseteq [A_k, B_k]$. Unless $A_k$ and $B_k$ are tight spectral endpoints ($A_k, B_k \in \sigma(S_k)$), only the upper bound $\|I - \alpha_k^* S_k\| \le \frac{B_k - A_k}{B_k + A_k}$ holds, and $\alpha_k^* = \frac{2}{A_k + B_k}$ need not minimize $\|I - D_\alpha S\|$.
- **Lean counterexamples** ([`ScalarPreconditioning.lean`](Papers/arxiv_2608_18879/ScalarPreconditioning.lean)):
  - On `ce2Space` ($\ell^2(\mathbb{N}, \mathbb{R})$) with the tight $2$-`AR`-frame `ce2Frame` ($A_k = B_k = 2$, $S_k = 2 I_{\mathcal{H}_k}$):
    - `norm_one_sub_ce2_arBlockPrecond_comp_arFrameCLM` proves $\|I - P_{\alpha^*} S\| = 1/2 \ne 0 = \sup_k \frac{B_k - A_k}{B_k + A_k}$, and `norm_one_sub_ce2_arBlockPrecond_strictly_suboptimal` proves $\|I - P_1 S\| = 0 < 1/2 = \|I - P_{\alpha^*} S\|$.
    - Using valid non-tight bounds $A_k = 1$, $B_k = 5$ ($1 I \le S_k \le 5 I$), `norm_ce2_scalarError_loose_bounds_ne_and_suboptimal` proves $\|I - D_{\alpha^*} S\| = 1/3 \ne 2/3 = \frac{5 - 1}{5 + 1}$ and $\|I - D_{1/2} S\| = 0 < 1/3 = \|I - D_{\alpha^*} S\|$.
- **Adjusted formulation** ([`Preconditioning.lean`](Papers/arxiv_2608_18879/Preconditioning.lean), [`ScalarPreconditioning.lean`](Papers/arxiv_2608_18879/ScalarPreconditioning.lean)):
  - For $P_\alpha = \mathrm{arBlockPrecond}$, `norm_one_sub_arBlockPrecond_comp_arFrameCLM` establishes $\|I - P_\alpha S\| = \sup_k \|(1 - \alpha_k) I_{\mathcal{H}_k}\|$, minimized at $\alpha_k = 1$ with zero error (`norm_one_sub_arBlockPrecond_comp_arFrameCLM_one`).
  - For $D_\alpha = \mathrm{arScalarPrecond}$, `norm_arScalarPrecondError_optimal_le` proves $\|I - D_{\alpha^*} S\| \le \sup_k \frac{B_k - A_k}{B_k + A_k}$ for all Loewner bounds $0 < A_k \le B_k$. Adding tight lower spectral membership (`(A_k k : 𝕜) ∈ spectrum 𝕜 (S_k)`) gives exact equality (`norm_arScalarPrecondError_optimal_eq`), and adding both spectral endpoints (`(A_k k : 𝕜), (B_k k : 𝕜) ∈ spectrum 𝕜 (S_k)`) yields global minimax optimality over all bounded scalar-per-level preconditioners (`norm_arScalarPrecondError_optimal_le_norm`).

---

### Note 3: Domain Types and Numerical Calculations in Example 2.7

- **Source location**: Section 2, Example 2.7 (after Proposition 2.6, `AR-Frames.tex` lines 885–965, specifically lines 933–964), `arXiv:2608.18879v1`.
- **Note**: Three calculation slips appear when evaluating the first-order Neumann approximation at $x = (1, 2)^\top \in \mathbb{R}^2$:
  1. *(Domain/codomain mismatch)* The weighted analysis maps $T_1, T_2, E$ map $\mathbb{R}^2 \to \ell^2(\{1,2,3\})$, so their adjoints $T_1^*, E^*$ and canonical reconstruction operators $R_f, R_g$ map $\ell^2(\{1,2,3\}) \to \mathbb{R}^2$, rather than $\mathbb{R}^2 \to \mathbb{R}^2$. Lines 936–960 apply $R_f, R_g, T_1^*, E^*$ directly to $x \in \mathbb{R}^2$ rather than to analysis coefficient vectors $c_1 = T_1 x$ or $c_2 = T_2 x$ in $\ell^2(\{1,2,3\})$.
  2. *(Omitted weight $\sqrt{\lambda_3} = \sqrt{2}$ in $T_1^*$ and $R_f$)* With $c_1 = T_1 x = (1, 2, 3)^\top$, the exact synthesis map $T_1^* c = \sum_{i=1}^3 \sqrt{\lambda_i}\, c_i f_i = (c_1 + c_3, c_2 + c_3)^\top$ gives $T_1^* c_1 = (4, 5)^\top$ and $R_f c_1 = S_f^{-1} T_1^* c_1 = (1, 2)^\top = x$. Lines 940–948 omit $\sqrt{\lambda_3} = \sqrt{2}$ on $f_3$, reporting $(1 + 3/\sqrt{2},\, 2 + 3/\sqrt{2})^\top \approx (3.1213, 4.1213)^\top$ and $(0.7071, 1.7071)^\top \ne x$.
  3. *(Coordinate placement in $E^*$)* From $E y = (-0.1\, y_2, 0, 0)^\top$, the adjoint is $E^* c = (0, -0.1\, c_1)^\top$, yielding $E^* c_1 = (0, -0.1)^\top$ and $S_f^{-1} E^* c_1 = (1/30, -1/15)^\top$ at $c_1 = (1, 2, 3)^\top$. Line 952 evaluates $S_f^{-1} (-0.2, 0)^\top = (-2/15, 1/15)^\top$, giving the reported $(0.8404, 1.6404)^\top$ in place of $(R_f - S_f^{-1} E^*) c_1 = (29/30, 31/15)^\top$ and $(R_f - S_f^{-1} E^*) c_2 = (82/75, 151/75)^\top$ (where $c_2 = T_2 x = (6/5, 2, 3)^\top$).
- **Lean verification and adjusted formulation** ([`Examples.lean`](Papers/arxiv_2608_18879/Examples.lean)):
  - `arSynthesisCLM_ex1_apply`, `arCanonicalReconstruct_ex1_apply`, `adjoint_arAnalysisCLM_sub_ex2_apply`, `arFrameCLM_ex2_apply`, `arFrameEquiv_ex2_symm_apply`, and `arSynthesisCLM_ex2_apply` derive the exact closed-form operators on $\ell^2(\mathrm{Fin}\, 3, \mathbb{R}) \to \mathbb{R}^2$ and $\mathbb{R}^2 \to \mathbb{R}^2$.
  - `erratum3_ex2_discrepancies` verifies each exact vector equality and inequality against the source values at `ex2Signal = (1, 2)`.
  - `erratum3_ex2_repaired_first_order_neumann_closer` proves the positive recovery comparison on perturbed analysis coefficients $c_2 = T_2 x$:
    $$\|(R_f - S_f^{-1} E^*) c_2 - x\| = \frac{\sqrt{2}}{15} < \frac{\sqrt{5}}{15} = \|R_f c_2 - x\|,$$
    confirming that the first-order Neumann correction strictly improves signal recovery over $R_f$ on $T_2 x$.

## Source & Attribution

- **Title**: *Adaptive resolution frames: A multilevel framework in Hilbert spaces*
- **Author(s)**: Jahangir Cheshmavar
- **Copyright**: Copyright © 2026 Jahangir Cheshmavar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18879 (`arXiv:2608.18879v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

- **Generality**: Whereas the preprint assumes a separable Hilbert space and countable index set, the general operator theory in Sections 1 and 2 is formalized over any scalar field `[RCLike 𝕜]`, arbitrary Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]`), and arbitrary index type `ι : Type*` (with the non-complete frame definitions needing no completeness).
- **Repaired source statements**: Three statements in `arXiv:2608.18879v1` require additional hypotheses or corrected formulas (Proposition 2.1(i)'s levelwise eigenbasis claim, Proposition 2.3(ii) and Remark 2.4's preconditioner identification and minimax endpoint tightness, and the numerical evaluations in Example 2.7). Each discrepancy is isolated with both a compiling counterexample on genuine `AR`-frames and its sharp amended theorem; see `## Formalization Notes`.
- **Intended-domain non-vacuity**: In addition to the finite-dimensional examples in `Examples.lean`, `JointWitness.lean` constructs an explicit infinite-dimensional separable real multilevel `AR`-frame on `ℓ²(ℕ, ℝ²)` (`exInfSpace`) and uses the complex separable multilevel `AR`-frame on `ℓ²(ℕ, ℓ²(ℤ, ℂ))` (`ce1Space`) to inhabit the truncation, spectral, Richardson-iteration, block-preconditioning, scalar minimax-preconditioning, and Neumann-perturbation theorems over both `ℝ` and `ℂ`.

## Module Overview

| Module | Paper Section (`arXiv:2608.18879v1`) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_18879.lean`](Papers/arxiv_2608_18879/) | Root export | Exports all modules under `namespace Papers.arxiv_2608_18879` |
| [`Defs.lean`](Papers/arxiv_2608_18879/Defs.lean) | Section 1 (Definition 1.1, Eq. (1), Remark 1.2) | `IsIndexPartition`, `IsWeightedBessel`, `IsARFrameWithBounds`, `IsTightARFrameWithBound`, `IsParsevalARFrame`, reduction to classical `IsHilbertFrame` |
| [`Operators.lean`](Papers/arxiv_2608_18879/Operators.lean) | Section 1 (weighted operators & duals) | `arAnalysisCLM`, `arSynthesisCLM`, `arFrameCLM`, `coerciveSelfAdjointEquiv`, `arFrameEquiv`, `arDualFamily`, `arCanonicalReconstruct` |
| [`MultiLevel.lean`](Papers/arxiv_2608_18879/MultiLevel.lean) | Section 1 (orthogonal decomposition) | `arLevelSubspace`, `IsOrthogonalLevelDecomp`, `arHilbertSumEquiv`, `arLevelAmbientCLM`, `arLevelFrameCLM`, `arLevelFrameEquiv`, block-diagonalization of `S` and `S⁻¹` |
| [`Truncation.lean`](Papers/arxiv_2608_18879/Truncation.lean) | Section 1 (Eqs. (2)–(3), truncated operators) | `arTruncatedSubspace`, `arTruncatedFrameCLM`, strong convergence `S^{(N)} x → S x`, `arTruncatedFrameEquiv`, `arTruncatedReconstruction`, `tendsto_arTruncatedReconstruction` |
| [`BlockIteration.lean`](Papers/arxiv_2608_18879/BlockIteration.lean) | Section 2, Proposition 2.1 (Eq. (4)) | Unconditional block/lower-triangular shift `arLevelShiftCLM`, finite-dimensional levelwise eigenbasis `arEigenBasis`, Richardson iteration `arRichardsonSeq` and convergence |
| [`SpectralCounterexample.lean`](Papers/arxiv_2608_18879/SpectralCounterexample.lean) | Note #1 (Proposition 2.1(i)) | Infinite-dimensional separable `AR`-frame `ce1Frame` on `ℓ²(ℕ, ℓ²(ℤ, ℂ))` with empty point spectrum on level `0` (`not_exists_hilbertBasis_diag_ce1Frame`) |
| [`Preconditioning.lean`](Papers/arxiv_2608_18879/Preconditioning.lean) | Section 2, Proposition 2.3(i)–(ii) (Eqs. (7)–(9)) | Inverse-scaled block preconditioner `arBlockPrecond`, `P_α S = ⊕_k α_k I`, `arPrecondSeq` geometric error estimate, exact cancellation at `α = 1` |
| [`ScalarPreconditioning.lean`](Papers/arxiv_2608_18879/ScalarPreconditioning.lean) | Section 2, Proposition 2.3(ii), Remark 2.4 & Note #2 | Scalar-per-level preconditioner `arScalarPrecond`, `arOptimalAlpha`, tight-spectral minimax optimality, and counterexamples on `ce2Frame` |
| [`Perturbation.lean`](Papers/arxiv_2608_18879/Perturbation.lean) | Section 2, Propositions 2.5 & 2.6 | Vector-wise and operator-norm frame stability (`isARFrameWithBounds_of_iterated_norm_sub_sq_le`, `isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt`), convergent Neumann reconstruction (`hasSum_arCanonicalReconstruct_neumann`) |
| [`Examples.lean`](Papers/arxiv_2608_18879/Examples.lean) | Example 1.3 & Example 2.7 + Note #3 | Coarse/fine denoising in `ℝ²` (`ex1Frame`), Neumann perturbation (`ex2PerturbedFrame`), discrepancy verification (`erratum3_ex2_discrepancies`), first-order recovery improvement (`erratum3_ex2_repaired_first_order_neumann_closer`) |
| [`JointWitness.lean`](Papers/arxiv_2608_18879/JointWitness.lean) | Sections 1 & 2 (infinite-dimensional witnesses) | Real (`exInfFrame` on `ℓ²(ℕ, ℝ²)`) and complex (`ce1Frame` on `ℓ²(ℕ, ℓ²(ℤ, ℂ))`) witnesses realizing the multilevel and preconditioning theorems (`exInf_joint_witness_instantiates_main_theorems`, `hasSum_arCanonicalReconstruct_neumann_exInf`, `ce1_preconditioning_complex_witness`) |
