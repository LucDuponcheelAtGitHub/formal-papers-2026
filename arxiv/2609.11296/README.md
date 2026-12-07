# Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`,
`Quot.sound`) of Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein, *Geometric Analysis of
Doppler-Based Navigation with Low Earth Orbit Satellites* (`arXiv:2609.11296v1`,
`main.tex`), isolated inside `namespace Papers.arxiv_2609_11296`.

## Scope & Formalization Boundary

All analytical definitions, propositions, lemmas, theorems, and corollaries of Sections 2–6 are
formalized and proved in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and the Section 7 Schur-complement, collinearity, permutation-invariance, structural
position-coupling, and GDOP inflation identities are verified constructively on the two-shell
8-satellite witness `Papers.arxiv_2609_11296.multiShellConstellation` under both per-satellite
and common-reference normalizations (`multiShellConstellation_verified`,
`multiShellConstellation_ref_verified`, `multiShellConstellation_ref_exceedance_verified`),
alongside constructive 8-satellite uniform single-shell witnesses (`uniformConstellation_verified`,
`uniformHorizonInPlaneConstellation_counterexample`). The stochastic 400-particle swarm optimization
search, 30-restart empirical statistics, and floating-point finite-difference ephemeris sweeps in
Section 7 are outside the scope of the Lean formalization.

## Formalization Notes

1. **Standing full-rank assumption and zero-sensitivity boundary in Proposition 2**
   (`main.tex`, `arXiv:2609.11296v1`, Section 5.1 line 478,
   Section 5.2 Eq. (28) lines 523–526, and Section 5.3 Proposition 2 lines 569–575):
   - **Note**: Section 5.1 (line 478) takes full column rank $\mathrm{rank}(H_7) = 7$
     (invertible $M_7 = H_7^T H_7$, $G_7 = M_7^{-1}$) as the standing assumption throughout
     Section 5 and defines $P_{H_7} = H_7(H_7^T H_7)^{-1}H_7^T$ and
     $\zeta^2 = \mathbf{b}^T G_7 \mathbf{b} / d$ in Eq. (28). Under Proposition 2's hypothesis
     that every visible satellite shares a common elevation sine $z^j = z$, the vertical-velocity
     column $A_{v,z} = (z^1, \dots, z^N)^T$ satisfies $A_{v,z} = z\,\mathbf{1} = z\,A_d$, where
     $A_d = \mathbf{1}$ is the clock-drift column already in $H_7$. Hence the columns of $H_7$ are
     linearly dependent ($\mathrm{rank}(H_7) \le 6 < 7$ and $\det(M_7) = 0$) for every
     $N \in \mathbb{N}$ (`Papers.arxiv_2609_11296.Constellation.gram7_det_eq_zero_of_uniform`,
     `Papers.arxiv_2609_11296.Constellation.not_gram7_posDef_of_uniform`), so $M_7^{-1}$ does not
     exist and $P_{H_7}$ cannot be formed as $H_7 M_7^{-1} H_7^T$ (under totalized matrix inversion
     $M_7^{-1} = 0$, the Gram-inverse formula $\mathbf{b}^T M_7^{-1} \mathbf{b} / d$ evaluates to
     $0 \neq 1$). Furthermore, even when $P_{H_7}$ is defined via the rank-independent orthogonal
     projector onto $\mathrm{col}(H_7)$ (`Papers.arxiv_2609_11296.Constellation.orthCollinearityCoeff`),
     the clock-bias column $\mathbf{c} = c(z; \beta, \chi)\,\mathbf{1}$ vanishes identically
     ($\mathbf{c} = \mathbf{0}$ and $d = 0$) whenever $N = 0$ or all satellites lie on the horizon
     in the orbital plane ($z = 0$ and $\sin\chi = 0$), leaving $\zeta^2 = 0/0$ undefined
     (evaluating to $0 \neq 1$ under convention $0/0 = 0$).
   - **Constructive Lean witnesses (`Papers/arxiv_2609_11296/SchurAnalysis.lean`)**:
     - `Papers.arxiv_2609_11296.uniformConstellation_verified` instantiates an explicit
       8-satellite uniform LEO constellation
       `Papers.arxiv_2609_11296.uniformConstellation : Constellation 8` ($z^j = 1/2$,
       $\beta^j = 12/13$, $\chi^j = \pi/4$, distinct azimuths $j\pi/4$) and proves that
       `uniformConstellation.gram7.det = 0`, `¬ uniformConstellation.gram7.PosDef`, and the
       Gram-inverse formula gives `uniformConstellation.collinearityCoeff = 0`, while the
       rank-independent orthogonal projector gives `uniformConstellation.orthSchurComplement = 0`
       and `uniformConstellation.orthCollinearityCoeff = 1`.
     - `Papers.arxiv_2609_11296.uniformHorizonInPlaneConstellation_counterexample` instantiates the
       genuine 8-satellite horizon in-plane constellation
       `Papers.arxiv_2609_11296.uniformHorizonInPlaneConstellation` ($z^j = 0$, $\beta^j = 12/13$,
       $\chi^j = 0$) and proves that its clock-bias column and total sensitivity vanish
       (`clockBiasCol = 0`, `totalClockBiasSensitivity = 0`), so even under the rank-independent
       orthogonal projector, `orthCollinearityCoeff = 0 ≠ 1`.
   - **Amended statements**: `Papers.arxiv_2609_11296.Constellation.schurComplement_eq_zero_of_uniform`
     proves unconditionally that `C.orthSchurComplement = 0`, `C.gram8.det = 0`, and
     `¬ C.gram8.PosDef`, and `Papers.arxiv_2609_11296.Constellation.collinearityCoeff_eq_one_of_uniform`
     proves `C.orthCollinearityCoeff = 1` under the sharp hypotheses `[NeZero N]` ($N \ge 1$) and
     `0 < z ∨ Real.sin chi ≠ 0`.

## Source & Attribution

- **Title**: *Geometric Analysis of Doppler-Based Navigation with Low Earth Orbit Satellites*
- **Authors**: Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein
- **Copyright**: Copyright © 2026 Carlos Caravaca Gallego, Pini Gurfil, and Hector Rotstein
  (retained under the source license)
- **Source**: [arXiv:2609.11296](https://arxiv.org/abs/2609.11296) (`arXiv:2609.11296v1`, submitted
  2026-09-10)
- **Source Paper License**: CC BY 4.0 International
  ([license](https://creativecommons.org/licenses/by/4.0/),
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided as-is
  without warranties or representations of any kind; see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and the accompanying
  `README.md` are an AI-generated adaptation of `arXiv:2609.11296v1` in which
  the mathematical definitions, geometric parameterizations, Schur-complement identities, bounds,
  and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Mathematical Scope & Module Overview

1. **`Papers/arxiv_2609_11296/DopplerModel.lean`** (Sections 2.1 and 3.1):
   - Simplified carrier Doppler observable (`simplifiedDopplerObservable`), position and
     clock-bias nondimensionalization parameters (`posScale`, `clockScale`), East–North–Up
     topocentric unit line-of-sight vector (`losUnitVec`), and normalized slant range
     (`normSlantRange`) satisfying the spherical Earth–receiver–satellite Law of Cosines
     (`law_of_cosines_slantRange`) and slant-range quadratic identity (`normSlantRange_sq_identity`).
   - Normalized LOS-rate magnitude (`normLosRate`), in-plane and cross-track envelopes
     (`inPlaneNormLosRate`, `normLosRate_le_one`), sky-plane orthonormal basis built via
     `crossProduct` (`skyCrossTrackUnit_eq_crossProduct`, `skyAlongTrackUnit_eq_crossProduct`,
     `skyHeadingUnit`), and closed-form clock-bias sensitivity definitions (`clockBiasSensitivity`,
     `clockBiasSensitivityInPlane`, `clockBiasSensitivityCrossTrack`, `atan2Nonneg`).
2. **`Papers/arxiv_2609_11296/Kinematics.lean`** (Sections 3.1 and 4.2):
   - Three-dimensional Euclidean circular-orbit derivation (`CircularOrbitKinematics`, with `@[ext]`
     extensionality) of the clock-bias sensitivity `c(z; β, χ)` as the sum of the relative
     acceleration projection onto the line of sight (`CircularOrbitKinematics.relAccelProj_eq`) and
     the relative velocity projection onto the line-of-sight rate (`relVelProj_eq`,
     `relVelProj_eq_normLosRate_sq`, `relAccelProj_add_relVelProj_eq_clockBiasSensitivity`), plus
     joint 3D non-vacuity (`sampleCircularOrbitKinematics_spec`).
3. **`Papers/arxiv_2609_11296/SensitivityBounds.lean`** (Sections 3.2 and 4.2):
   - In-plane and cross-track sensitivity bracketing (`clockBiasSensitivity_between_envelopes`),
     latitude/azimuth/inclination invariance of the bounding band (Proposition 1:
     `latitude_independence_sensitivity_band`, `CircularOrbitKinematics.sensitivity_band_invariant`),
     strict negativity above the horizon (Lemma 1: `clockBiasSensitivity_neg_of_pos`),
     horizon and zenith boundary laws (`clockBiasSensitivity_horizon`,
     `clockBiasSensitivity_ne_zero`, `clockBiasSensitivity_zenith`), and the sharp bound
     `|c(z; β, χ)| ≤ 1` iff `z = 1` (`abs_clockBiasSensitivity_le_one`,
     `abs_clockBiasSensitivity_eq_one_iff`).
4. **`Papers/arxiv_2609_11296/Jacobian.lean`** (Sections 2.1, 2.2, and 4.1):
   - Visible `N`-satellite circular LEO constellation (`Constellation N`, with `@[ext]`
     extensionality and `Constellation.ofHeading`), 7-state and 8-state measurement Jacobians
     (`jacobian7`, `jacobian8`, `unpermutedJacobian8`, `jacobian7Ref`, `jacobian8Ref`,
     `unpermutedJacobian8Ref`), pseudorange Jacobian and determinant–adjugate GDOP formula
     (`pseudorangeJacobian`, `pseudorangeGdop_eq_sqrt_trace_adjugate_div_det`), and permutation
     invariance of `GDOP_8` between `[A_p | A_b | A_v | A_d]` and `[H_7 | c]`
     (`trace_inv_unpermutedGram8_eq_gdopSq8`,
     `trace_inv_unpermutedGram8Ref_eq_trace_inv_gram8Ref`).
5. **`Papers/arxiv_2609_11296/Coupling.lean`** (Sections 4.1, 4.2, 5.2, and 5.3):
   - Block Gram matrix decomposition (`gram8_eq_blockBorder`), total sensitivity bound `d ≤ N`
     with equality iff all zenith (`totalClockBiasSensitivity_le`,
     `totalClockBiasSensitivity_eq_card_iff`), irreducible negative correlation of clock bias with
     clock drift (`couplingDrift_neg`, `couplingDriftRef_neg`) and vertical velocity
     (`couplingVelZ_neg`), and both full-rank Gram-inverse (`schurComplement`, `collinearityCoeff`)
     and rank-independent Moore–Penrose (`orthLsCoeffs`, `orthColProjMatrix`,
     `orthComplementProjMatrix`, `orthSchurComplement`, `orthCollinearityCoeff`) definitions with
     agreement lemmas (`orthLsCoeffs_eq_lsCoeffs`, `orthSchurComplement_eq_schurComplement`,
     `orthCollinearityCoeff_eq_collinearityCoeff`).
6. **`Papers/arxiv_2609_11296/Invariance.lean`** (Section 2.1):
   - Arbitrary column sign-flip and LOS-convention sign-flip invariance
     (`jacobian7LosFlipped`, `jacobian8LosFlipped`, `trace_inv_gram8_mul_diagonal_eq_gdopSq8`,
     `trace_inv_gram8_losFlipped_eq_gdopSq8`, `schur_collinearity_losFlipped_invariant`) and 3D
     orthogonal coordinate-frame rotation invariance (`frameRot7`, `frameRot8`, `frameRot_invariant`)
     across `PosDef`, variances, `GDOP_7`, `GDOP_8`, `schurComplement`, and `collinearityCoeff`.
7. **`Papers/arxiv_2609_11296/SchurAnalysis.lean`** (Section 5):
   - Exact block Schur-complement inverse (`cov8_eq_blockBorder`), extra-state covariance
     monotonicity in Loewner order (`cov8_leading7_sub_cov7_posSemidef`, strictness in
     `dotProduct_cov7_mulVec_lt_cov8`), rank-1 covariance inflation by state group
     (`cov8_posBlock_sub_cov7_posSemidef`, `cov8_velBlock_sub_cov7_posSemidef`,
     `cov8_drift_sub_cov7`), and exact GDOP inflation (`gdopSq8_sub_gdopSq7`,
     `gdopSq8_sub_gdopSq7_eq_collinearityCoeff`, `gdop7_lt_gdop8`).
   - Orthogonal projection interpretation `S = ‖P_{H_7^⊥} c‖²`
     (`schurComplement_eq_normSq_orthProj`, `orthSchurComplement_eq_normSq_orthProj`,
     `orthSchurComplement_eq_norm_sq_starProjection`,
     `orthCollinearityCoeff_eq_norm_sq_starProjection_div`), impossibility of perfect decorrelation
     (`collinearityCoeff_pos_of_above_horizon`, `orthCollinearityCoeff_pos_of_above_horizon`),
     single-shell 7-state singularity (`gram7_det_eq_zero_of_uniform`, `not_gram7_posDef_of_uniform`)
     and rank-independent collinearity ceiling (`schurComplement_eq_zero_of_uniform`,
     `collinearityCoeff_eq_one_of_uniform`), clock-bias variance lower bound `1 / d ≤ σ_{δ_R}^2`
     with strict inequality above the horizon
     (`inv_totalClockBiasSensitivity_le_clockBiasVariance`,
     `inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon`), single-column
     correlation comparison `r_{c,z}^2 ≤ ζ²` (`velZClockBiasCorr_sq_le_collinearityCoeff`), the
     7-state proxy bound (`gdopSq8_sub_gdopSq7_lt_of_collinearityCoeff_lt_half`), and constructive
     uniform-constellation witnesses with horizontal velocity vanishing
     (`uniformConstellation_couplingVel_horiz_eq_zero`, `uniformConstellation_verified`,
     `uniformHorizonInPlaneConstellation_counterexample`).
8. **`Papers/arxiv_2609_11296/AltitudeDiversity.lean`** (Section 6):
   - Strict monotonicity of scaling parameters with circular orbital radius
     (`posScale_lt_posScale_of_lt`, `clockScale_lt_clockScale_of_lt`), zenith altitude degeneracy
     (`zenith_altitude_degenerate`) versus off-zenith sensitivity separation across orbital shells
     (`ref_sensitivity_lt_of_lt`, `clockBiasSensitivity_horizon_lt_of_lt`,
     `clockBiasSensitivityInPlane_lt_of_lt`, `clockBiasSensitivityCrossTrack_lt_of_lt`,
     `clockBiasSensitivity_offZenith_lt_of_lt`), common-reference unit and aggregate exceedance
     (`abs_zenith_ref_sensitivity_gt_one_of_lt`, `Constellation.abs_clockBiasColRef_gt_one_of_zenith`,
     `Constellation.card_lt_sum_sq_clockBiasColRef`), exact Lagrange identity for
     `1 - r_{c,z}^2` (`one_sub_velZClockBiasCorr_sq_eq`), single-shell equal-elevation correlation
     collapse, and multi-shell decorrelation (`velZClockBiasCorr_sq_lt_one_of_equal_elev_distinct_altitude`).
9. **`Papers/arxiv_2609_11296/MultiShellWitness.lean`** (Section 7):
   - Constructive 8-satellite multi-shell LEO constellation verification under per-satellite and
     common-reference normalizations (`multiShellConstellation_verified`,
     `multiShellConstellation_ref_verified`, `multiShellConstellation_ref_exceedance_verified`),
     including `multiShellConstellation.couplingPos ≠ 0`.
10. **`Papers/arxiv_2609_11296.lean`**:
    - Top-level library module re-exporting all modules of the formalization.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Formalization (`Papers.arxiv_2609_11296`) |
|:--- |:--- |
| Section 2.1, Eq. (1), Eq. (3), rotation & LOS sign-flip notes | `simplifiedDopplerObservable`, `posScale`, `clockScale`, `frameRot_invariant`, `trace_inv_gram8_losFlipped_eq_gdopSq8`, `schur_collinearity_losFlipped_invariant` |
| Section 2.2, Eq. (4) | `Constellation.pseudorangeJacobian`, `pseudorangeGdopSq_eq_trace_adjugate_div_det`, `pseudorangeGdop_eq_sqrt_trace_adjugate_div_det` |
| Section 3.1, Eqs. (6)–(21) | `losUnitVec`, `normSlantRange`, `law_of_cosines_slantRange`, `normLosRate`, `skyCrossTrackUnit_eq_crossProduct`, `skyAlongTrackUnit_eq_crossProduct`, `CircularOrbitKinematics.relAccelProj_eq`, `relVelProj_eq`, `relAccelProj_add_relVelProj_eq_clockBiasSensitivity` |
| Section 3.2, Proposition 1 | `latitude_independence_sensitivity_band`, `CircularOrbitKinematics.sensitivity_band_invariant` |
| Section 4.1–4.2, Eq. (22), Lemma 1, Corollary 1, line 458 | `gram8_eq_blockBorder`, `clockBiasSensitivity_neg_of_pos`, `abs_clockBiasSensitivity_le_one`, `abs_clockBiasSensitivity_eq_one_iff`, `Constellation.totalClockBiasSensitivity_le`, `totalClockBiasSensitivity_eq_card_iff`, `couplingDrift_neg`, `couplingDriftRef_neg`, `couplingVelZ_neg`, `uniformConstellation_couplingVel_horiz_eq_zero`, `multiShellConstellation_couplingPos_ne_zero` |
| Section 5.1, Eq. (25), Theorem 1, Eq. (27) | `Constellation.cov8_eq_blockBorder`, `cov8_leading7_sub_cov7_posSemidef`, `dotProduct_cov7_mulVec_lt_cov8`, `gdopSq8_sub_gdopSq7`, `gdop7_lt_gdop8` |
| Section 5.2, Theorem 2, Eqs. (28)–(31) | `Constellation.schurComplement_eq_normSq_orthProj`, `orthSchurComplement_eq_norm_sq_starProjection`, `orthCollinearityCoeff_eq_norm_sq_starProjection_div`, `gdopSq8_sub_gdopSq7_eq_collinearityCoeff`, `cov8_posBlock_sub_cov7_posSemidef`, `cov8_velBlock_sub_cov7_posSemidef`, `cov8_drift_sub_cov7` |
| Section 5.3, Corollary 2, Propositions 2–3, Eqs. (32)–(34), Corollary 3 | `Constellation.collinearityCoeff_pos_of_above_horizon`, `orthCollinearityCoeff_pos_of_above_horizon`, `gram7_det_eq_zero_of_uniform`, `gram8_det_eq_zero_of_uniform`, `schurComplement_eq_zero_of_uniform`, `collinearityCoeff_eq_one_of_uniform`, `inv_totalClockBiasSensitivity_le_clockBiasVariance`, `inv_totalClockBiasSensitivity_lt_clockBiasVariance_of_above_horizon`, `velZClockBiasCorr_sq_le_collinearityCoeff`, `gdopSq8_sub_gdopSq7_lt_of_collinearityCoeff_lt_half` |
| Sections 6 & 7, Multi-shell altitude diversity and `N = 8` verification (lines 380, 782) | `posScale_lt_posScale_of_lt`, `clockScale_lt_clockScale_of_lt`, `zenith_altitude_degenerate`, `zenith_ref_sensitivity_lt_of_lt`, `abs_zenith_ref_sensitivity_gt_one_of_lt`, `ref_sensitivity_lt_of_lt`, `clockBiasSensitivity_offZenith_lt_of_lt`, `Constellation.card_lt_sum_sq_clockBiasColRef`, `Constellation.one_sub_velZClockBiasCorr_sq_eq`, `multiShellConstellation_verified`, `multiShellConstellation_ref_verified`, `multiShellConstellation_ref_exceedance_verified` |
