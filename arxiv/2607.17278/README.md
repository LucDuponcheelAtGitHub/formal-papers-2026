# Log-Concavity of Conic Intrinsic Volumes (`arXiv:2607.17278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Houshan Fu and Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes* (`arXiv:2607.17278v1`, 2026), resolving Amelunxen's log-concavity conjecture for conic intrinsic volumes of closed convex cones in the strengthened Aleksandrov–Fenchel form and establishing the circular-cone and polyhedral counterexamples to ultra-log-concavity.

## Source & Attribution

- **Title**: *Log-Concavity of Conic Intrinsic Volumes*
- **Author(s)**: Houshan Fu, Suijie Wang
- **Copyright**: Copyright © 2026 Houshan Fu, Suijie Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17278 (`arXiv:2607.17278v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all** formalizable definitions, propositions, theorems, and counterexamples in `Manuscript.tex` (Sections 1–4), proved unconditionally **in Lean with standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

- **General conic intrinsic volumes and Master Steiner formula**: constructed from first principles for arbitrary closed convex cones (`ProperCone ℝ E`) in finite-dimensional real inner product spaces via polyhedral face partitions, conic Hausdorff approximation, and bivariate chi-squared Laplace determinacy (`PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic`).
- **Alexandrov–Fenchel inequality and Minkowski expansion**: unconditional general convex-body Alexandrov–Fenchel inequality and binary mixed-volume polynomial expansion (`SetIdentity`).
- **Takemura–Kuriki representation in full closed-cone generality**: set identity, tilted chi-squared exponential moments, and Master Steiner derivation of the volume and mixed-volume formulas without nonempty-interior assumptions (`SetIdentity`, `TakemuraKuriki`).
- **Strengthened log-concavity and Amelunxen's conjecture**: Legendre duplication identity and strict half-step Gamma log-convexity showing `1 < ρ_l` (`GammaDuplication`), combined with the Takemura–Kuriki formula and Alexandrov–Fenchel inequality in both `EuclideanSpace ℝ (Fin n)` and arbitrary finite-dimensional real inner product spaces `E` (`MainResults`).
- **Limits of ultra-log-concavity**: exact computation of the conic intrinsic volumes of `Circ_4(π / 3)` via spherical polar coordinates and Laplace transform uniqueness, strict refutation of Poisson ultra-log-concavity and binomial `ULC(4)`, and extension to arbitrarily close inscribed polyhedral subcones (`GammaDuplication`, `CircularCone`, `MainResults`).

## Source-to-Module Correspondence

| Source location (`Manuscript.tex`) | Content | Lean module(s) & key declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1, eq. (1.2)) | Strengthened log-concavity $v_k(C)^2 \ge \rho_k \rho_{n-k} v_{k-1}(C) v_{k+1}(C)$ | `MainResults`: `refined_logConcavity_conicIntrinsicVolume`, `refined_logConcavity_conicIntrinsicVolume_of_innerProductSpace` |
| Section 1 (Amelunxen's conjecture) | Conic log-concavity $v_k(C)^2 \ge v_{k-1}(C) v_{k+1}(C)$ and strictness | `MainResults`: `logConcavity_conicIntrinsicVolume`, `logConcavity_conicIntrinsicVolume_of_innerProductSpace`, `strict_logConcavity_of_pos_adjacent` |
| Section 1 & Section 4 ($\rho_l > 1$) | Ball volume ratios, $b_j = j! \omega_j$, duplication formula, strict Gamma log-convexity | `GammaDuplication`: `omega`, `rho`, `factorialMulOmega_eq`, `strict_logConvex_Gamma_half_step`, `one_lt_rho`, `one_lt_rho_mul_rho`, `choose_ratio_mul_omega_ratio` |
| Section 2 (eqs. (2.1), (2.2)) | Moreau decomposition, conic intrinsic volumes, Master Steiner formula | `PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic`: `ProperCone.conicIntrinsicVolume`, `ProperCone.sum_conicIntrinsicVolume`, `ProperCone.conic_master_steiner` |
| Section 2 (eqs. (2.3), (2.4)) | Mixed-volume polynomial expansion and binary Alexandrov–Fenchel inequality | `SetIdentity`: `binaryMixedVolume`, `volumeReal_t_smul_add_s_smul`, `binaryMixedVolume_sq_ge_mul` |
| Section 3 (eq. (3.1)) | Distance identities and $t A + s D = (C + s B^n) \cap (C^\circ + t B^n)$ | `SetIdentity`: `coneBallBody`, `polarBallBody`, `infDist_cone_eq_norm_polar_proj`, `takemura_kuriki_set_identity`, `takemura_kuriki_set_identity_proj` |
| Section 3 (eqs. (3.3), (3.4)) | Gaussian tilted-box identity and truncated chi-squared exponential moment | `SetIdentity`: `integral_exp_half_indicator_chiSquaredMeasure`; `TakemuraKuriki`: `tiltedBoxFun`, `master_left_volumeReal`, `integral_tiltedBoxFun_chiSquared_prod` |
| Section 3 (Proposition 3.1, eqs. (3.2), (1.1)) | Takemura–Kuriki volume and mixed-volume formulas for closed convex cones | `TakemuraKuriki`: `takemura_kuriki_volume`, `takemura_kuriki_mixedVolume`, `takemura_kuriki_mixedVolume_nonnegOrthant_fin2` |
| Section 4 (eq. (4.1)) | Alexandrov–Fenchel inequality applied to $(C \cap B^n, C^\circ \cap B^n)$ | `TakemuraKuriki`: `binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul` |
| Section 4 (ULC counterexamples) | `Circ_4(π / 3)` intrinsic volumes, ULC refutation, rational deficit, polyhedral approximation | `GammaDuplication`: `circFourThirdPi_rational_bound`, `circFourThirdPi_poisson_violation`, `circFourThirdPi_ulc4_violation`; `CircularCone`: `IsPoissonULC`, `IsBinomialULC`, `circCone`, `circFourThirdPi`, `laplace_circFourThirdPi`, `conicIntrinsicVolume_circFourThirdPi_zero`–`four`, `not_isPoissonULC_circFourThirdPi`, `not_isBinomialULC_circFourThirdPi`, `exists_polyhedral_subcone_not_ulc` |
| Concrete & degenerate cone witnesses | Strict refined gap on $\mathbb{R}_+^2$, non-salient halfspace, non-solid ray, full ULC/log-concavity synthesis | `MainResults`: `rho_one_eq`, `nonnegOrthant_fin2_strict_refined_logConcavity`, `planarHalfspace_refined_logConcavity`, `planarRay_refined_logConcavity`, `circFourThirdPi_pos_on_support`, `exists_polyhedral_subcone_pos_support_not_ulc`, `circFourThirdPi_logConcave_and_not_ulc` |

## Build & Entrypoint

The unified Lean module is [`Papers.arxiv_2607_17278`](Papers/arxiv_2607_17278/), with all paper-local definitions and theorems scoped under `namespace Papers.arxiv_2607_17278`.
