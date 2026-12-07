# Spectral Collapse Under Geometric Alignment of Extreme Events

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of J. Petkevicius, *"Spectral Collapse Under Geometric Alignment of Extreme Events"* (`arXiv:2606.25810v1`).

## Formalization Notes

### 1. Converse Characterization Requires Background Diffuseness or Trace Dominance

- **Source locations (`arXiv:2606.25810v1`, `spectral.tex`)**:
  - Abstract (line 22): *"Conversely, we prove that spectral collapse forces both geometric alignment and background negligibility, giving a complete characterization."*
  - Section 1, Motivation (line 48): *"The converse also holds: collapse forces alignment and negligibility."*
  - Section 10.4, Unification (line 725): *"This two-step characterization shows all three are manifestations of the same underlying principle."*
  - Section 11, Conclusion, item 3 (line 742): *"Collapse forces geometry: Conversely, if collapse occurs, then necessarily the jump directions are asymptotically aligned and the background is negligible."*

- **Note**:
  In Sections 5–7 of `arXiv:2606.25810v1`, only the forward implications are stated and proved: Theorem 1 (Section 5) establishes that weighted geometric alignment of the jump matrix $J_n$ implies $\lambda_1(J_n) / \operatorname{tr}(J_n) \to 1$, and Theorem 2 (Section 6) establishes that weighted geometric alignment together with background trace dominance $\operatorname{tr}(B_n) = o(\operatorname{tr} J_n)$ and second-moment dominance $\operatorname{tr}(B_n^2) = o(\lambda_1(J_n)^2)$ implies spectral collapse of $Q_n = B_n + J_n$.

  While the jump-matrix concentration equivalence $\lambda_1(J_n) / \operatorname{tr}(J_n) \to 1 \iff$ weighted geometric alignment holds unconditionally (by choosing $u_n$ to be a leading unit eigenvector of $J_n$; formalized in `weightedAlignment_of_spectral_concentration` and `tendsto_spectralConcentration_iff_weightedAlignment`), the full-system converse for $Q_n = B_n + J_n$ does **not** hold under the standing assumption of Section 3.3 and Theorem 2 that $B_n$ is merely symmetric positive semidefinite. Without an additional diffuseness or trace-dominance assumption preventing the background $B_n$ itself from concentrating in a single direction, $B_n$ can drive spectral collapse of $Q_n$ even when $B_n$ dominates $J_n$ and the jump directions are completely unaligned.

- **Counterexample (`converse_without_diffuseness_counterexample` in `Papers/arxiv_2606_25810/DeterministicCollapse.lean`)**:
  In ambient dimension $d = 2$ with standard orthonormal basis $e_0, e_1 \in \mathbb{R}^2$, consider the deterministic sequence
  $$B_n = (n + 1)^2 e_0 e_0^\top, \qquad J_n = e_0 e_0^\top + e_1 e_1^\top = I_2$$
  ($m_n = 2$, unit jump directions $v_{n,0} = e_0$, $v_{n,1} = e_1$, and jump magnitudes $\theta_{n,0} = \theta_{n,1} = 1$). Then:
  1. All standing assumptions hold: $B_n$ is symmetric positive semidefinite, $\|v_{n,k}\| = 1$, and $\theta_{n,k} = 1 > 0$.
  2. $Q_n = B_n + J_n = \operatorname{diag}\bigl((n + 1)^2 + 1, 1\bigr)$ has leading eigenvalue $\lambda_1(Q_n) = (n + 1)^2 + 1$ and trace $\operatorname{tr}(Q_n) = (n + 1)^2 + 2$, so full spectral collapse holds:
     $$\frac{\lambda_1(Q_n)}{\operatorname{tr}(Q_n)} = \frac{(n + 1)^2 + 1}{(n + 1)^2 + 2} \to 1, \qquad \operatorname{erank}(Q_n) \to 1 \quad (n \to \infty).$$
  3. Background negligibility fails: $\operatorname{tr}(B_n) / \operatorname{tr}(J_n) = (n + 1)^2 / 2 \to \infty$.
  4. Weighted geometric alignment fails: for every unit vector $u = (u_0, u_1) \in \mathbb{R}^2$ ($\|u\| = 1$),
     $$\sum_{k=0}^{1} \theta_{n,k}\bigl(1 - \langle v_{n,k}, u \rangle^2\bigr) = (1 - u_0^2) + (1 - u_1^2) = 1,$$
     which is not $o(\operatorname{tr} J_n) = o(2)$.

- **Amended converse theorems (`Papers/arxiv_2606_25810/DeterministicCollapse.lean`)**:
  1. `weightedAlignment_of_spectralCollapse_of_traceDominance`: if $\lambda_1(Q_n) / \operatorname{tr}(Q_n) \to 1$ and the background trace is asymptotically negligible ($\operatorname{tr}(B_n) = o(\operatorname{tr} J_n)$), then $\lambda_1(J_n) / \operatorname{tr}(J_n) \to 1$ and the jump directions satisfy weighted geometric alignment.
  2. `spectralCollapse_converse_of_diffuse`: if $\lambda_1(Q_n) / \operatorname{tr}(Q_n) \to 1$ and the background satisfies a uniform diffuseness bound $\lambda_1(B_n) \le c \operatorname{tr}(B_n)$ for some constant $c < 1$ (formalizing the description of $B_n$ in Section 2 as diffuse variation), then all three sufficient conditions of Theorem 2 hold: $\operatorname{tr}(B_n) = o(\operatorname{tr} J_n)$, $\operatorname{tr}(B_n^2) = o(\lambda_1(J_n)^2)$, and weighted geometric alignment of the jump directions.

## Source & Attribution

- **Title**: *Spectral Collapse Under Geometric Alignment of Extreme Events*
- **Author(s)**: Jokubas Petkevicius
- **Copyright**: Copyright © 2026 Jokubas Petkevicius (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25810 (`arXiv:2606.25810v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal definitions, preliminary matrix inequalities, deterministic concentration and collapse theorems, determinant factorization, stochastic collapse theorems (in probability and almost surely), spectral weight decay corollaries, and worked deterministic and Poisson jump-process examples (Sections 2–8 and Section 10.1 of `arXiv:2606.25810v1`) are formalized and proved in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 1, 9, 10.2–10.4, and 11 consist of expository motivation, qualitative interpretation of the asymptotic hypotheses, and summary remarks. In particular, the converse claim stated in the Abstract, Section 1, Section 10.4, and Section 11 (item 3) — that spectral collapse of $Q_n = B_n + J_n$ forces both background negligibility and geometric alignment of jump directions — requires an additional diffuseness or trace-dominance condition on the background matrix $B_n$ beyond positive semidefiniteness; both an explicit counterexample without diffuseness and the repaired converse theorems under trace dominance or background diffuseness are formalized in `DeterministicCollapse.lean` and documented in `## Formalization Notes`.

## Module Overview

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions) | [`Papers/arxiv_2606_25810/Basic.lean`](Papers/arxiv_2606_25810/Basic.lean) | `incrementMatrixDensity`, `isPredictableQuadVar_matrix_diag`, `jumpMatrix`, `orderedEigenvalues`, `leadingEigenvalue`, `topEigenvalue`, `effectiveRank`, `one_le_effectiveRank`, `effectiveRank_le_dim`, `effectiveRank_eq_one_iff`, `effectiveRank_eq_dim_iff`, `spectralWeight`, `matrixSpectralWeight` |
| Section 3 (Stochastic Model) | [`Papers/arxiv_2606_25810/Basic.lean`](Papers/arxiv_2606_25810/Basic.lean) | `normalizedDir`, `pathwiseDiffusionCov`, `pathwiseJumpCov`, `pathwiseQuadCov`, `posSemidef_pathwiseQuadCov`, `pathwiseJumpCov_eq_jumpMatrix`, `meanQuadCov`, `meanQuadCov_eq_add` |
| Section 4 (Preliminary Lemmas) | [`Papers/arxiv_2606_25810/Basic.lean`](Papers/arxiv_2606_25810/Basic.lean) | `leadingEigenvalue_le_trace`, `trace_le_dim_mul_leadingEigenvalue`, `trace_jumpMatrix`, `abs_dotProduct_mulVec_le_opNorm`, `opNorm_sq_le_trace_mul_self`, `weyl_eigenvalues_le_add`, `weyl_add_le_eigenvalues`, `weyl_eigenvalues_of_posSemidef` |
| Section 5 (Geometric Conditions for Spectral Concentration) | [`Papers/arxiv_2606_25810/DeterministicCollapse.lean`](Papers/arxiv_2606_25810/DeterministicCollapse.lean) | `weightedAlignmentLoss`, `quadForm_jumpMatrix_eq_trace_sub`, `leadingEigenvalue_jumpMatrix_ge_of_unit`, `geometric_alignment_implies_spectral_concentration`, `weightedAlignment_of_spectral_concentration`, `tendsto_spectralConcentration_iff_weightedAlignment` |
| Section 6 (Spectral Collapse of the Full System) | [`Papers/arxiv_2606_25810/DeterministicCollapse.lean`](Papers/arxiv_2606_25810/DeterministicCollapse.lean) | `spectral_collapse_under_aligned_jumps`, `subleading_eigenvalue_littleO_of_aligned_jumps` |
| Section 10.1 (Determinant Criterion) | [`Papers/arxiv_2606_25810/DeterministicCollapse.lean`](Papers/arxiv_2606_25810/DeterministicCollapse.lean) | `det_add_eq_det_mul_det_one_add_invSqrt` |
| Converse Analysis (Abstract, §§1, 10.4, 11) | [`Papers/arxiv_2606_25810/DeterministicCollapse.lean`](Papers/arxiv_2606_25810/DeterministicCollapse.lean) | `converse_without_diffuseness_counterexample`, `weightedAlignment_of_spectralCollapse_of_traceDominance`, `spectralCollapse_converse_of_diffuse` |
| Section 7 (Stochastic Extension) | [`Papers/arxiv_2606_25810/StochasticCollapse.lean`](Papers/arxiv_2606_25810/StochasticCollapse.lean) | `nonasymptotic_spectral_collapse_bounds`, `stochastic_spectral_collapse_in_prob`, `stochastic_spectral_collapse_ae`, `weight_collapse_in_prob`, `weight_collapse_ae`, `jumpDiffusion_spectral_collapse_in_prob`, `jumpDiffusion_spectral_collapse_ae` |
| Section 8 (Examples) | [`Papers/arxiv_2606_25810/Examples.lean`](Papers/arxiv_2606_25810/Examples.lean) | `single_dominant_jump_collapse`, `single_dominant_jump_witness`, `multiple_collinear_jumps_collapse`, `multiple_collinear_jumps_witness`, `approx_aligned_jumps_spectral_concentration`, `approx_aligned_jumps_collapse`, `approx_aligned_jumps_witness`, `poisson_aligned_jumps_collapse`, `poisson_aligned_jumps_collapse_witness` |
| Umbrella Export | [`Papers/arxiv_2606_25810.lean`](Papers/arxiv_2606_25810/) | Imports and re-exports `Basic`, `DeterministicCollapse`, `StochasticCollapse`, and `Examples` |
