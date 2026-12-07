# The Epistemic Support-Point Filter (`arXiv:2603.10065v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

* **Author**: Moriba Kemessia Jah
* **Title**: *The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets Popperian
  Falsification — A Possibilistic Minimax-Entropy Optimality Proof*
* **Version**: `arXiv:2603.10065v2` (`https://arxiv.org/abs/2603.10065`)

> **Important mathematical finding:** On the paper's genuine Euclidean Minimum-Volume Enclosing
> Ellipsoids (`IsMVEE`, `mveeDet`, `mveeVolume`) and exact 7D orbital range/range-rate Jacobian,
> three key Section 3 results of `arXiv:2603.10065v2` — **Lemma 3.3 (PCRB)**, **Lemma 3.7
> (Minimax Evidence-Optimality)**, and **Proposition 3.10 (Orbital Isotropy)** — are formally
> **refuted** under all standing and local hypotheses using standard Lean axioms alone (see
> [Formalization Notes](#formalization-notes)).
> All sound definitions, upstream lemmas, independent results (including Theorem 5.2, Remark 5.3,
> the sound clauses of Corollary 5.4, and Sections 6–7 EWM diagnostics), six repairable statement
> discrepancies, and standing-hypothesis non-vacuity witnesses are formalized in
> `namespace Papers.arxiv_2603_10065`; no conditional-on-false-premise wrapper is given for the
> downstream optimality claims invalidated by the refuted Section 3 results (Theorem 4.1 and the
> non-Gaussian minimum-$H_\pi$ optimality clause of Corollary 5.4).

## Formalization Notes

Every counterexample, disproof, non-vacuity witness, and repaired theorem below is proved in
`namespace Papers.arxiv_2603_10065` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

### Part I. Section 3 Counterexamples

1. **Lemma 3.3 — Possibilistic Cramér–Rao Bound (`ESPF_Optimality_v5.tex:333–385`, `arXiv:2603.10065v2`)**:
   * **Compiled source statement**: For every epistemically admissible filter $F \in \mathcal{F}$
     (Definition 2.7), $H_{\pi,k|k} \ge H_{\pi,k|k-1} + \frac{n}{2} \log(1 - I_k)$.
   * **Mathematical obstruction**: Step 2 (`ESPF_Optimality_v5.tex:349`) reverses the compatibility
     inequality (`Comp^(i*) ≤ 1 - I_k` in general when $\frac{1}{2}q^{(i^*)} > \pi^{(i^*)}$,
     formalized in `Papers.arxiv_2603_10065.pcrb_step2_attaining_bounds` and
     `Papers.arxiv_2603_10065.refute_lemma_3_3_step2_compatibility_ge`), and even when Step 2
     holds with equality, Step 3 (`ESPF_Optimality_v5.tex:355–368`) asserts that retaining $i^*$ in
     $C_\alpha^{\mathrm{post}}$ for $\alpha \le 1 - I_k$ forces $\Pi_\alpha^J \succeq
     \frac{1}{n}(1 - I_k)\Pi_\alpha^{\mathrm{pre}}$ and $V_\alpha^{\mathrm{post}} \ge
     (1 - I_k)^{n/2} V_\alpha^{\mathrm{pre}}$. On a pairwise distinct 10-point origin-symmetric 2D
     cross-polytope cloud under exact ESPF conjunctive update and max-normalization, linear identity
     observation $h(x) = x$, exact isotropy eq. (10), falsification regime ($\log \det \Pi_k < 0$),
     VFI spectral bounds on both full and inner MVEEs, non-degenerate $\alpha$-cuts on $(0, 1]$, and
     both Sugeno (`espfInfoContent`) and canonical Choquet (`espfChoquetInfoContent`) information
     content, retaining inner points tightly clustered near $y_k$ shrinks the inner $\alpha$-cut
     MVEE arbitrarily while keeping outer innovations bounded, driving $H_{\pi,k|k} - H_{\pi,k|k-1}$
     arbitrarily negative.
   * **Formal disproof and upstream proofs (`Papers/arxiv_2603_10065/PCRBAndMinimax.lean`)**:
     `Papers.arxiv_2603_10065.refute_lemma_3_3_pcrb` (under both Sugeno `espfInfoContent` and
     Choquet `espfChoquetInfoContent`), `Papers.arxiv_2603_10065.nonvacuity_pcrb_standing_hypotheses`,
     `Papers.arxiv_2603_10065.pcrb_step1_alphaCut_subset`,
     `Papers.arxiv_2603_10065.pcrb_step1_alphaCutVolume_le`, and
     `Papers.arxiv_2603_10065.pcrb_step2_attaining_bounds`.

2. **Lemma 3.7 — Minimax Evidence-Optimality (`ESPF_Optimality_v5.tex:401–449`, `arXiv:2603.10065v2`)**:
   * **Compiled source statement**: Within the evidence-only comparison class of normalized pairs
     $(J, \rho)$ with $|J| = N_{\mathrm{target}}$ and $\max_{i \in J} \rho(i) = 1$, (a) the
     minimum-$q$ subset $J^*$ uniquely minimizes $\log\det(\mathrm{MVEE}(\{\chi^{(i)} : i \in J\}))$,
     and (b) $(J^*, \rho^*)$ with $\rho^*(i) = e^{-q^{(i)}_k/2}$ uniquely minimizes $H(J, \rho)$.
   * **Mathematical obstruction**: (1) Minimum-$q$ selection minimizes distance to $\chi^*$, whereas
     the MVEE is translation-invariant and depends only on the spread of the retained points;
     replacing a point on one side of $\chi^*$ by a slightly higher-$q$ point clustered closer to
     the remaining points strictly shrinks the MVEE determinant. Specifically,
     `Papers.arxiv_2603_10065.refute_lemma_3_7_min_q_mvee` constructs an injective 4-point 1D cloud
     with linear $h = \mathrm{id}$, pairwise distinct innovations, and $\log \det \Pi < 0$ where the
     unique minimum-$q$ subset $J^*$ has strictly larger genuine MVEE determinant ($81/1600$) than
     an evidence-only ordinal alternative ($9/400$). (2) Raw $\rho^*(i) = e^{-q^{(i)}/2}$ fails
     normalization $\max_{i \in J}\rho(i) = 1$ whenever all $q^{(i)} > 0$; even after
     max-normalization $\tilde{\rho}^*(i) = \mathrm{Comp}(q_i) / \max_j \mathrm{Comp}(q_j)$,
     $\rho'(i) = (\tilde{\rho}^*(i))^2$ remains evidence-only, normalized, and identically ordered by
     $q$, yet strictly reduces $H(J^*, \rho') < H(J^*, \tilde{\rho}^*)$ under linear $h = \mathrm{id}$,
     exact isotropy eq. (10), and $\log \det \Pi < 0$.
   * **Formal disproofs and upstream proofs (`Papers/arxiv_2603_10065/PCRBAndMinimax.lean`)**:
     `Papers.arxiv_2603_10065.refute_lemma_3_7_min_q_mvee`,
     `Papers.arxiv_2603_10065.refute_lemma_3_7_rhoStar_unnormalized`,
     `Papers.arxiv_2603_10065.refute_lemma_3_7_compatibility_suboptimal`, together with sound
     upstream results `isStrictMinQSurvivorSet_unique`, `espfSurvivorAlphaCut_compatibility_eq`,
     `whitenedInnovation_linear_eq`, `espfKernelExtension_mono`,
     `espfKernelExtension_alphaCut_subset`, `espfKernelExtension_mveeVolume_mono`, and
     `survivor_mem_espfKernelExtension_alphaCut`.

3. **Proposition 3.10 — Isotropy for Orbital Mechanics (`ESPF_Optimality_v5.tex:459–474`, `arXiv:2603.10065v2`)**:
   * **Compiled source statement**: For $x = (r, \dot{r}, C_d) \in \mathbb{R}^7$ and
     $h(x) = (\rho(x), \dot{\rho}(x))$, claims eq. (10) holds to first order outside the
     tangential set $\hat{u} \perp \dot{r}$, claiming $\|L_e^{-1} H\|_F^2 \le \sigma_R^{-2} +
     \sigma_{\dot{R}}^{-2}$, parallel position gradients at tangential geometry, and eq. (10) with
     margin under diagonal LEO whitening.
   * **Mathematical obstruction**: The exact Fréchet derivative satisfies $\partial \rho/\partial r
     = \hat{u}$ and $\partial \dot{\rho}/\partial r = \rho^{-1}(\dot{r} - (\hat{u}\cdot\dot{r})\hat{u})$,
     which is identically orthogonal to $\hat{u}$, vanishes iff $\dot{r} \parallel \hat{u}$ (radial
     viewing), and attains maximum norm $\|\dot{r}\|/\rho > 0$ at tangential viewing ($\hat{u}\perp\dot{r}$);
     $H$ has rank $2$ whenever $\rho > 0$; $\|L_e^{-1} H\|_F^2 = \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}(1 +
     \|\partial \dot{\rho}/\partial r\|^2) > \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$ whenever
     $\partial \dot{\rho}/\partial r \ne 0$; and under nominal LEO diagonal whitening
     ($\sigma_R = 10^{-3}\text{ km}$, $\sigma_{\dot{R}} = 10^{-5}\text{ km/s}$, 10 km cloud), on a
     16-point pairwise distinct 7D LEO cloud around a strictly non-tangential state, a 10 km offset
     produces whitened squared range innovation $10^8$, violating eq. (10) by $> 10^{14}$.
   * **Formal disproofs and sound Jacobian results (`Papers/arxiv_2603_10065/OrbitalIsotropy.lean`)**:
     `Papers.arxiv_2603_10065.refute_prop_3_10_diagonal_whitening_isotropy`,
     `Papers.arxiv_2603_10065.matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero`,
     `Papers.arxiv_2603_10065.matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_orthogonal`,
     plus `trace_mul_core_mul_transpose_le_frobenius_mul_lambdaMax`, `hasFDerivAt_orbitalRange`,
     `hasFDerivAt_orbitalRangeRate`, `hasFDerivAt_orbitalMeasurement`,
     `orbitalMeasurementJacobian_rank`, `Papers.arxiv_2603_10065.orbitalLOS_dot_gradPosRangeRate_eq_zero`,
     `Papers.arxiv_2603_10065.orbitalGradPosRangeRate_eq_zero_iff_parallel`,
     `Papers.arxiv_2603_10065.orbitalGradPosRangeRate_ne_zero_of_orthogonal`, and
     `matrixFrobeniusNormSq_whitened_orbitalJacobian`.

**Downstream results invalidated by refuted Lemma 3.3, Lemma 3.7, and Proposition 3.10:** Theorem 4.1 (`ESPF_Optimality_v5.tex:479–506`) and the non-Gaussian minimum-$H_\pi$ optimality clause of Corollary 5.4 (`ESPF_Optimality_v5.tex:581–583`) depend directly on these refuted Section 3 claims and therefore carry no conditional-on-false-premise Lean proof (their sound definitions and independent Gaussian/Hölder clauses are proved in `RegimesAndEWM.lean` and `GaussianLimit.lean`).

### Part II. Repairable Source Statement Discrepancies

4. **Remark 2.3 and Lemma 3.1(i)/(iii)/(iv) (`ESPF_Optimality_v5.tex:185–190, 306–314`): Double-Counting $\kappa_n$**:
   * $V = c_n(\det \Pi)^{1/2}$ already satisfies $\log V = \frac{1}{2}\log\det\Pi + \kappa_n$, so for
     uniform $\pi$, $H_\pi = \log V = \frac{1}{2}\log\det\Pi + \kappa_n$ (whereas writing
     $\log V + \kappa_n$ counts $\kappa_n$ twice).
   * **Counterexamples and repairs (`Setup.lean`, `EntropyLemma.lean`)**:
     `Papers.arxiv_2603_10065.possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim`,
     `Papers.arxiv_2603_10065.possibilisticEntropy_uniform_ne_log_vol_add_kappa`;
     repaired by `possibilisticEntropy_uniformFinitePossibilityDist`,
     `possibilisticEntropy_uniform_eq_half_log_det_add_kappa`,
     `possibilisticEntropy_uniform_reduction`, and `possibilisticEntropy_decomposition`.

5. **Remark 2.4 (`ESPF_Optimality_v5.tex:192–205`): Product-Ellipsoid Dimensional Offset and Maxitivity**:
   * For block-diagonal shape $\mathrm{diag}(P_1, P_2)$, $\frac{1}{2}\log\det$ is additive while the
     ellipsoid log-volume carries the dimensional offset $\kappa_{n_1+n_2} - \kappa_{n_1} -
     \kappa_{n_2}$ (e.g., $c_2 = \pi \ne 4 = c_1^2$), and $-\log\min(a,b) = \max(-\log a, -\log b)$.
   * **Counterexamples and repairs (`EllipsoidMVEE.lean`, `Setup.lean`)**:
     `exists_block_ellipsoidVolume_ne_mul`, `neg_log_min_ne_add_of_mem_Ioo`,
     `exists_neg_log_min_ne_add`; repaired by `half_log_det_fromBlocks_zero_eq_add`,
     `log_ellipsoidVolume_fromBlocks_eq_add`, and `neg_log_min_eq_max_neg_log`.

6. **Definition 2.10 and Remark 2.11 (`ESPF_Optimality_v5.tex:265–295`): Choquet vs. Sugeno Integral**:
   * Equation (6) and Remark 2.11 equate the Choquet integral $(C)\int \frac{1}{2}q^{(i)}_k\,d\pi$
     with the Sugeno integral $\sup_i \min(\frac{1}{2}q^{(i)}_k, \pi^{(i)})$, whereas Sugeno takes
     values in $[0, 1]$ while canonical Choquet `MeasureTheory.choquetIntegral` is positively
     homogeneous (e.g., $2 \ne 1$ on $\pi = (1, 1/2), q = (4, 0)$). Both functionals are formalized,
     separated by `Papers.arxiv_2603_10065.exists_choquetSurprisal_ne_aggregateSurprisal`, and
     `refute_lemma_3_3_pcrb` holds under both.

7. **Lemma 3.1(ii) and (iii) (`ESPF_Optimality_v5.tex:307–312, 320`): Interior-Point MVEE Invariance**:
   * Lowering the possibility of an interior support point preserves every $\alpha$-cut MVEE, leaving
     $H_{\pi'} = H_\pi$ and $H_{\mathrm{grad}}(\pi') = 0$ despite non-uniformity; strict decrease
     holds iff some $\alpha_0 \in (0, 1]$ has strictly smaller MVEE determinant.
   * **Counterexamples and sharp repairs (`EntropyLemma.lean`)**:
     `exists_strictly_concentrated_same_possibilisticEntropy`,
     `exists_nonuniform_zero_gradientEntropy`; repaired by `possibilisticEntropy_mono_dist`,
     `possibilisticEntropy_strict_mono_of_mveeDet_lt`, and `espfGradientEntropy_neg_iff`.

8. **Lemma 3.1(iv) and Definition 2.7(iii) (`ESPF_Optimality_v5.tex:238, 313`): Full-Support VFI vs. Inner Collapse**:
   * Full-support VFI yields the upper bound $H_\pi \le \frac{n}{2}\log\Lambda + \kappa_n$ and the
     two-sided bound for uniform $\pi$, but alone neither prevents inner $\alpha$-cut collapse nor
     enforces the general lower bound $\frac{n}{2}\log\varepsilon + \kappa_n \le H_\pi$, which
     requires VFI bounds on the $1$-cut MVEE $P_1$.
   * **Counterexamples and repairs (`EntropyLemma.lean`)**:
     `exists_admissible_fullSupportVFI_innerCollapse`,
     `exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`; repaired by
     `possibilisticEntropy_le_vfiUpper`, `possibilisticEntropy_uniform_vfi_bounds`, and
     `possibilisticEntropy_vfi_bounds`.

9. **Remark 5.3 (`ESPF_Optimality_v5.tex:562`): $\log V_0$ vs. $\log \det(\mathrm{MVEE})$**:
   * Line 562 writes $\log M_{+\infty} = \log V_0 = \log\det(\mathrm{MVEE})$, dropping the factor
     $\frac{1}{2}$ and $\kappa_n$. Witnessed for $\Pi = I_1$ by
     `Papers.arxiv_2603_10065.log_ellipsoidVolume_ne_log_det_oneDim` ($\log 2 \ne 0$) and repaired
     in `holder_hierarchy_chain` and `tendsto_espfLogHolderMean_atTop`.

## Scope & Module Map

All declarations live in `namespace Papers.arxiv_2603_10065` and are built on canonical
Mathlib, TauCeti, and PaperLib carriers (`Matrix.PosDef`, `AffineEquiv`,
`Matrix.Frobenius`, `MeasureTheory.volume`, `Real.Gamma`, `intervalIntegral`,
`intervalIntegral.powerMean`, `ProbabilityTheory.kalmanFilterGain`,
`ProbabilityTheory.kalmanMeasUpdateCov`, `ProbabilityTheory.PossibilityMeasure`,
`ProbabilityTheory.necessity`, `MeasureTheory.choquetIntegral`, and `HasFDerivAt`).
Section 6's 2-day 877-step orbital simulation logs and numerical Tables 1–2 are empirical
simulation data; all mathematical EWM diagnostic definitions, Remark 6.1's Shannon surrogate, and
the Section 6.3–6.4 7D 106-point diffusion-regime stress behavior are formalized in
`RegimesAndEWM.lean`.

| Paper Section | Lean Module | Principal Declarations |
| :--- | :--- | :--- |
| Section 2 & Section 5 Geometry | [`Papers/arxiv_2603_10065/EllipsoidMVEE.lean`](Papers/arxiv_2603_10065/EllipsoidMVEE.lean) | `espfUnitBallVolumeConst`, `espfKappaConst`, `ellipsoidVolumeOfShape`, `scaledEllipsoidSet`, `ellipsoidSet`, `volume_scaledEllipsoidSet`, `volume_ellipsoidSet`, `posDef_det_le_prod_diag`, `posDef_det_le_det_add_posSemidef`, `posDef_det_lt_det_add_posSemidef`, `HasVFISpectralBounds`, `IsEnclosingEllipsoid`, `IsMVEE`, `mveeDet`, `mveeVolume`, `isMVEE_oneDim_interval`, `isMVEE_crossPolytope`, `isMVEE_iff_minimal_volume_affineBall`, `log_ellipsoidVolume_fromBlocks_eq_add` |
| Section 2: Mathematical Setup | [`Papers/arxiv_2603_10065/Setup.lean`](Papers/arxiv_2603_10065/Setup.lean) | `FinitePossibilityDist`, `FinitePossibilityDist.toPossibilityMeasure`, `uniformFinitePossibilityDist`, `espfAlphaCut`, `espfMinSurvivors`, `espfAlphaCutVolume`, `possibilisticEntropy`, `possibilisticEntropy_uniformFinitePossibilityDist`, `possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim`, `neg_log_min_eq_max_neg_log`, `exists_block_ellipsoidVolume_ne_mul`, `whitenedInnovation`, `espfCompatibility`, `espfConjunctiveUpdate`, `espfNormalizedDist`, `espfKernelExtension`, `IsEpistemicallyAdmissibleStep`, `exists_isEpistemicallyAdmissibleStep_twoDim`, `espfAggregateSurprisal`, `espfChoquetSurprisal`, `exists_choquetSurprisal_ne_aggregateSurprisal`, `espfInfoContent`, `espfChoquetInfoContent` |
| Section 3.1: Possibilistic Entropy Lemma | [`Papers/arxiv_2603_10065/EntropyLemma.lean`](Papers/arxiv_2603_10065/EntropyLemma.lean) | `espfSupportEntropy`, `espfGradientEntropy`, `possibilisticEntropy_uniform_reduction`, `possibilisticEntropy_uniform_ne_log_vol_add_kappa`, `possibilisticEntropy_mono_dist`, `exists_strictly_concentrated_same_possibilisticEntropy`, `possibilisticEntropy_strict_mono_of_mveeDet_lt`, `possibilisticEntropy_decomposition`, `espfGradientEntropy_nonpos`, `exists_nonuniform_zero_gradientEntropy`, `espfGradientEntropy_neg_iff`, `possibilisticEntropy_le_uniform_same_support`, `espfAlphaCutVolume_singleton_eq_zero`, `tendsto_log_scaledEllipsoidVolume_atBot`, `exists_admissible_fullSupportVFI_innerCollapse`, `exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`, `possibilisticEntropy_le_vfiUpper`, `possibilisticEntropy_uniform_vfi_bounds`, `possibilisticEntropy_vfi_bounds` |
| Section 3.2–3.3: Lemma 3.3, Lemma 3.7, Remark 3.9 | [`Papers/arxiv_2603_10065/PCRBAndMinimax.lean`](Papers/arxiv_2603_10065/PCRBAndMinimax.lean) | `pcrb_step1_alphaCut_subset`, `pcrb_step1_alphaCutVolume_le`, `pcrb_step2_attaining_bounds`, `refute_lemma_3_3_step2_compatibility_ge`, `refute_lemma_3_3_pcrb`, `nonvacuity_pcrb_standing_hypotheses`, `IsMinQSurvivorSet`, `IsStrictMinQSurvivorSet`, `isStrictMinQSurvivorSet_unique`, `espfSurvivorAlphaCut`, `espfSurvivorAlphaCutVolume`, `espfSurvivorPairEntropy`, `espfSurvivorAlphaCut_compatibility_eq`, `whitenedInnovation_linear_eq`, `espfKernelExtension_mono`, `espfKernelExtension_alphaCut_subset`, `espfKernelExtension_mveeVolume_mono`, `survivor_mem_espfKernelExtension_alphaCut`, `refute_lemma_3_7_min_q_mvee`, `refute_lemma_3_7_rhoStar_unnormalized`, `refute_lemma_3_7_compatibility_suboptimal` |
| Section 3.3: Proposition 3.10 (Orbital Isotropy) | [`Papers/arxiv_2603_10065/OrbitalIsotropy.lean`](Papers/arxiv_2603_10065/OrbitalIsotropy.lean) | `matrixFrobeniusNormSq`, `trace_mul_core_mul_transpose_le_frobenius_mul_lambdaMax`, `orbitalRange`, `orbitalLOS`, `orbitalRangeRate`, `orbitalMeasurement`, `orbitalGradPosRangeRate`, `orbitalMeasurementJacobian`, `hasFDerivAt_orbitalMeasurement`, `orbitalMeasurementJacobian_rank`, `orbitalLOS_dot_gradPosRangeRate_eq_zero`, `orbitalGradPosRangeRate_eq_zero_iff_parallel`, `orbitalGradPosRangeRate_ne_zero_of_orthogonal`, `matrixFrobeniusNormSq_whitened_orbitalJacobian`, `matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero`, `matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_orthogonal`, `refute_prop_3_10_diagonal_whitening_isotropy` |
| Section 5: Gaussian Limit & Hölder Hierarchy | [`Papers/arxiv_2603_10065/GaussianLimit.lean`](Papers/arxiv_2603_10065/GaussianLimit.lean) | `GaussianEpistemicLimit`, `standardGaussianEpistemicLimit`, `standardGaussianEpistemicLimit_obsMatrix_ne_zero`, `gaussianPossibilityProfile`, `gaussianConfidenceEllipsoid`, `gaussianAlphaCutVolume`, `volume_gaussianConfidenceEllipsoid`, `intervalIntegral_log_neg_log`, `intervalIntegral_log_neg_two_mul_log`, `gaussianPossibilisticEntropy`, `gaussianPossibilisticEntropy_eq`, `gaussianDifferentialEntropy`, `gaussianPossibilisticEntropy_eq_gaussianDifferentialEntropy_sub`, `gaussianPossibilisticEntropy_le_iff_det_le`, `kalmanJosephCov`, `gaussianPossibilisticEntropy_kalmanFilterGain_le`, `gaussianPossibilisticEntropy_kalmanFilterGain_lt_of_ne`, `GaussianEpistemicLimit.possibilisticEntropy_eq`, `GaussianEpistemicLimit.kalmanPostCov_eq_inv_precision`, `GaussianEpistemicLimit.kalmanFilterGain_le`, `GaussianEpistemicLimit.kalmanFilterGain_lt_of_ne`, `espfLogHolderMean`, `tendsto_espfLogHolderMean_zero`, `tendsto_espfLogHolderMean_atTop`, `tendsto_espfLogHolderMean_atBot`, `monotone_espfLogHolderMean`, `strictMono_espfLogHolderMean_iff`, `holder_hierarchy_chain`, `log_ellipsoidVolume_ne_log_det_oneDim`, `espf_kalman_recovery_and_nongaussian_hierarchy` |
| Sections 1.3, 4, 6 & 7: Regimes, EWM Diagnostics & Smolyak Pruning | [`Papers/arxiv_2603_10065/RegimesAndEWM.lean`](Papers/arxiv_2603_10065/RegimesAndEWM.lean) | `IsFalsificationRegime`, `IsDiffusionRegime`, `isFalsificationRegime_iff_det_lt_one`, `espfPCRBTargetSurvivors`, `eq_univ_of_minSurvivors_le_of_eq_minSurvivors`, `exists_proper_survivor_subset_of_minSurvivors_le_lt`, `smolyak_level3_sevenDim_pruning`, `forfeiting_gradient_increases_entropy`, `espfNecessity`, `espfNecessity_eq_one_sub_sSup`, `espfNecessity_eq_necessity`, `espfNecessity_mem_Icc`, `espfNecessity_uniform_eq_zero`, `espfPruneCount`, `espfPruneCount_add_card`, `espfRawMaxSurprisal`, `espfAggregateSurprisal_le_rawMaxSurprisal`, `espfShannonSurrogate`, `espfShannonSurrogate_nonneg`, `espfShannonSurrogate_uniform`, `exists_ewm_sevenDim_106_stress_without_regime_flip`, `exists_ewm_necessity_saturation_sevenDim_106` |

## Mathematical Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1.3 (`ESPF_Optimality_v5.tex:124–138`) | `Papers.arxiv_2603_10065.IsFalsificationRegime`, `IsDiffusionRegime`, `not_isFalsificationRegime_iff_isDiffusionRegime`, `isFalsificationRegime_iff_det_lt_one`, `isDiffusionRegime_iff_one_le_det` | Source takes positive-definite MVEE shape matrix $\Pi \succ 0$; Lean takes `(P : Matrix (Fin n) (Fin n) ℝ)` (and `hP : P.PosDef` for determinant equivalences) | Source partitions steps into falsification ($\log\det \Pi < 0$) and diffusion ($\log\det \Pi \ge 0$); Lean proves exact partition and $\det < 1$ / $1 \le \det$ equivalences | `IsFalsificationRegime`, `IsDiffusionRegime`, `Matrix.det`, `Real.log` | Direct characterization on canonical `Matrix (Fin n) (Fin n) ℝ` | `FAITHFUL` |
| Definition 2.1 (`ESPF_Optimality_v5.tex:160–174`) | `Papers.arxiv_2603_10065.FinitePossibilityDist`, `espfAlphaCut`, `espfMinSurvivors`, `IsMVEE`, `mveeDet`, `mveeVolume`, `espfAlphaCutVolume`, `volume_ellipsoidSet` | Source takes $\{\chi^{(i)}\}_{i=1}^M \subset \mathbb{R}^n$, $\pi : \{1,\ldots,M\} \to (0,1]$ with $\max_i \pi^{(i)} = 1$, and threshold $N_{\min} = 2n+1$; Lean takes `χ : Fin M → (Fin n → ℝ)` and `p : FinitePossibilityDist M` | Source defines $C_\alpha = \{i : \pi^{(i)} \ge \alpha\}$ and $V_\alpha = c_n (\det \Pi_\alpha)^{1/2}$ (zero if $|C_\alpha| < 2n+1$); Lean defines genuine MVEE infimum `mveeDet`/`mveeVolume`, proves exact Lebesgue volume `volume_ellipsoidSet`, and proves nesting & monotonicity | `FinitePossibilityDist`, `espfAlphaCut`, `IsMVEE`, `mveeDet`, `mveeVolume`, `espfAlphaCutVolume`, `MeasureTheory.volume` | Genuine Euclidean MVEE via `sInf` of enclosing-ellipsoid determinants + exact Lebesgue volume proof | `FAITHFUL` |
| Definition 2.2 (`ESPF_Optimality_v5.tex:176–183`) | `Papers.arxiv_2603_10065.possibilisticEntropy`, `possibilisticEntropy_eq_integral_half_log_det_add_kappa` | Source takes support $\{\chi^{(i)}\}_{i=1}^M$ and possibility distribution $\pi$; Lean takes `χ : Fin M → (Fin n → ℝ)` and `p : Fin M → ℝ` (plus non-degeneracy on $(0,1]$ for the log-det form) | Source defines $H_\pi = \int_0^1 \log V_\alpha\,d\alpha = \int_0^1 (\frac{1}{2}\log\det \Pi_\alpha + \kappa_n)\,d\alpha$; Lean defines `possibilisticEntropy` via `intervalIntegral` and proves exact equality | `possibilisticEntropy`, `espfAlphaCutVolume`, `espfKappaConst`, `intervalIntegral` | Bochner `intervalIntegral` on $[0, 1]$ with `Real.Gamma` constant $c_n$ | `FAITHFUL` |
| Remark 2.3 (`ESPF_Optimality_v5.tex:185–190`) | `Papers.arxiv_2603_10065.possibilisticEntropy_uniformFinitePossibilityDist`, `possibilisticEntropy_uniform_eq_half_log_det_add_kappa`, `possibilisticEntropy_uniform_ne_log_vol_add_kappa_oneDim` | Source takes uniform $\pi^{(i)} = 1$ on support with $M \ge 2n+1$; Lean takes `χ : Fin M → (Fin n → ℝ)` with `hM : espfMinSurvivors n ≤ M` | Source writes $H_\pi = \log V + \kappa_n$; Lean proves $H_\pi = \log V = \frac{1}{2}\log\det \Pi + \kappa_n$ and disproves $\log V + \kappa_n$ for $n = 1$ | `uniformFinitePossibilityDist`, `possibilisticEntropy`, `mveeVolume`, `espfKappaConst` | Counterexample and sharp repair documented in Formalization Notes §4 | `SOURCE_DISCREPANCY_REPAIRED` |
| Remark 2.4 (`ESPF_Optimality_v5.tex:192–205`) | `Papers.arxiv_2603_10065.half_log_det_fromBlocks_zero_eq_add`, `log_ellipsoidVolume_fromBlocks_eq_add`, `exists_block_ellipsoidVolume_ne_mul`, `neg_log_min_eq_max_neg_log`, `neg_log_min_ne_add_of_mem_Ioo`, `exists_neg_log_min_ne_add` | Source takes independent block shape matrices $P_1, P_2 \succ 0$ and possibilities $a, b \in (0, 1]$; Lean takes `h₁ : P₁.PosDef`, `h₂ : P₂.PosDef` and `ha, hb` | Source claims joint ellipsoid volume equals product of marginal volumes and $-\log\min$ is non-additive; Lean proves exact block-diagonal log-volume with dimensional offset $\kappa_{n_1+n_2} - \kappa_{n_1} - \kappa_{n_2}$, counterexample in $1+1$ dimensions, and point-level maxitivity | `Matrix.fromBlocks`, `ellipsoidVolumeOfShape`, `espfKappaConst`, `Real.log` | Genuine block-diagonal positive-definite matrices; counterexample and repair in Formalization Notes §5 | `SOURCE_DISCREPANCY_REPAIRED` |
| Definition 2.5 & Remark 2.6 (`ESPF_Optimality_v5.tex:207–229`) | `Papers.arxiv_2603_10065.espfCompatibility`, `espfConjunctiveUpdate`, `espfMaxConjunctive`, `espfNormalizedUpdate`, `espfNormalizedDist`, `espfNormalizedUpdate_lt_one_of_lt`, `espfKernelExtension`, `espfKernelExtension_mem_Icc`, `espfKernelExtension_mono_dist` | Source takes prior $\pi_{k|k-1}$, innovations $q^{(i)}_k \ge 0$, survivor set $J_{\mathrm{surv}}$, and proximity kernel $\kappa \in [0, 1]$; Lean takes the exact same arguments | Source defines $\hat{\pi}^{(i)}_k = \min(\pi^{(i)}_{k|k-1}, e^{-q^{(i)}_k/2})$, max-normalization $\tilde{\pi}$, strict non-uniformity when $q$ varies, and max-min kernel extension; Lean defines and proves all properties | `espfCompatibility`, `espfConjunctiveUpdate`, `espfNormalizedDist`, `espfKernelExtension` | Guarded division by strictly positive `espfMaxConjunctive`; exact normalization witness | `FAITHFUL` |
| Definition 2.7 & Remark 2.8 (`ESPF_Optimality_v5.tex:233–249`) | `Papers.arxiv_2603_10065.HasVFISpectralBounds`, `IsEpistemicallyAdmissibleStep`, `exists_isEpistemicallyAdmissibleStep_twoDim` | Source specifies conditions (i)–(v) for admissible class $\mathcal{F}$; Lean defines `IsEpistemicallyAdmissibleStep n M` grounded in genuine `IsMVEE` and `HasVFISpectralBounds` | Source defines $\mathcal{F}$; Lean formalizes all five conditions and exhibits an explicit injective 6-point 2D witness in the falsification regime with non-uniform posterior | `IsEpistemicallyAdmissibleStep`, `IsMVEE`, `HasVFISpectralBounds`, `isMVEE_crossPolytope` | Genuine MVEE witness (`isMVEE_crossPolytope`), non-degenerate injective cloud, non-vacuity verified | `FAITHFUL` |
| Definition 2.9 (`ESPF_Optimality_v5.tex:253–263`) | `Papers.arxiv_2603_10065.whitenedInnovation`, `whitenedInnovation_nonneg`, `whitenedInnovation_eq_zero_of_apply_eq`, `espfCompatibility_whitenedInnovation_mem_Ioc` | Source takes $h : \mathbb{R}^n \to \mathbb{R}^m$, $L_e$ with $\Pi_e = L_e L_e^\top$, and $y_k \in \mathbb{R}^m$; Lean takes `L_e : Matrix (Fin m) (Fin m) ℝ`, `h`, `y_k`, `x` | Source defines $q^{(i)}_k = \|L_e^{-1}(y_k - h(\chi^{(i)}))\|_2^2$ and $\mathrm{Comp}^{(i)}_k = \exp(-\frac{1}{2}q^{(i)}_k) \in (0, 1]$; Lean defines both and proves range invariants | `whitenedInnovation`, `espfCompatibility` | Direct quadratic-form definition via `Matrix.mulVec` and `dotProduct` | `FAITHFUL` |
| Definition 2.10 & Remark 2.11 (`ESPF_Optimality_v5.tex:265–295`) | `Papers.arxiv_2603_10065.espfAggregateSurprisal`, `espfChoquetSurprisal`, `exists_choquetSurprisal_ne_aggregateSurprisal`, `exists_credible_and_surprised_iff_le_aggregateSurprisal`, `espfInfoContent`, `espfInfoContent_mem_Ico`, `espfInfoContent_eq_zero_iff`, `espfChoquetInfoContent` | Source takes prior $\pi_{k|k-1}$ and nonnegative innovations $q^{(i)}_k \ge 0$; Lean takes `p : FinitePossibilityDist M` and `q : Fin M → ℝ` with `hq : ∀ i, 0 ≤ q i` | Source equates Choquet integral with Sugeno $\sup_i \min(\frac{1}{2}q^{(i)}_k, \pi^{(i)}_{k|k-1})$ and defines $I_k = 1 - e^{-\bar{S}_k} \in [0, 1)$; Lean formalizes both integrals separately, separates them on a 2-point witness (`2 ≠ 1`), and proves all range/zero/level properties | `espfAggregateSurprisal`, `espfChoquetSurprisal`, `MeasureTheory.choquetIntegral`, `espfInfoContent`, `espfChoquetInfoContent` | Reuses canonical `MeasureTheory.choquetIntegral`; discrepancy documented in Formalization Notes §6 | `SOURCE_DISCREPANCY_REPAIRED` |
| Lemma 3.1 & Remark 3.2 (`ESPF_Optimality_v5.tex:302–329`) | `Papers.arxiv_2603_10065.espfSupportEntropy`, `espfGradientEntropy`, `possibilisticEntropy_uniform_reduction`, `possibilisticEntropy_uniform_ne_log_vol_add_kappa`, `possibilisticEntropy_mono_dist`, `exists_strictly_concentrated_same_possibilisticEntropy`, `possibilisticEntropy_strict_mono_of_mveeDet_lt`, `possibilisticEntropy_decomposition`, `espfGradientEntropy_nonpos`, `exists_nonuniform_zero_gradientEntropy`, `espfGradientEntropy_neg_iff`, `possibilisticEntropy_le_uniform_same_support`, `espfAlphaCutVolume_singleton_eq_zero`, `tendsto_log_scaledEllipsoidVolume_atBot`, `exists_admissible_fullSupportVFI_innerCollapse`, `exists_fullSupportVFI_nondegenerate_entropy_lt_vfiLower`, `possibilisticEntropy_le_vfiUpper`, `possibilisticEntropy_uniform_vfi_bounds`, `possibilisticEntropy_vfi_bounds` | Source takes normalized possibility distributions $\pi, \pi'$ on fixed support $\{\chi^{(i)}\}_{i=1}^M$ and full-support VFI; Lean takes genuine MVEEs on `χ : Fin M → (Fin n → ℝ)` with full-support VFI for upper & uniform bounds and $1$-cut VFI for the general non-uniform lower bound | Source states (i) uniform reduction, (ii) strict concentration monotonicity, (iii) support + gradient decomposition with $H_{\mathrm{grad}} < 0$ for non-uniform $\pi$, and (iv) extremes & VFI bounds; Lean proves all sound parts, disproves the $\kappa_n$ double-counting, interior-point strictness, and full-support-VFI-only lower/collapse claims on genuine MVEEs, and proves sharp repairs | `espfSupportEntropy`, `espfGradientEntropy`, `possibilisticEntropy`, `IsMVEE`, `HasVFISpectralBounds` | Genuine MVEEs throughout; all three discrepancies backed by counterexamples and sharp repairs in Formalization Notes §§4, 7, 8 | `SOURCE_DISCREPANCY_REPAIRED` |
| Lemma 3.3 & Remarks 3.4–3.6 (`ESPF_Optimality_v5.tex:333–397`) | `Papers.arxiv_2603_10065.pcrb_step1_alphaCut_subset`, `pcrb_step1_alphaCutVolume_le`, `pcrb_step2_attaining_bounds`, `refute_lemma_3_3_step2_compatibility_ge`, `refute_lemma_3_3_pcrb`, `nonvacuity_pcrb_standing_hypotheses` | Source takes any $F \in \mathcal{F}$ (Definition 2.7), with Step 3 invoking eq. (10) isotropy and VFI; Lean enforces ALL standing & local hypotheses (injective 10-point 2D cross-polytope, exact ESPF update, linear $h = \mathrm{id}$, falsification regime, exact eq. (10), full & inner VFI, non-degenerate $\alpha$-cuts) | Source claims $H_{\pi,k|k} \ge H_{\pi,k|k-1} + \frac{n}{2}\log(1 - I_k)$; Lean proves Steps 1–2 and formally refutes the claimed bound under both Sugeno and Choquet $I_k$, with explicit standing-hypothesis non-vacuity | `IsEpistemicallyAdmissibleStep`, `possibilisticEntropy`, `espfInfoContent`, `espfChoquetInfoContent`, `isMVEE_crossPolytope` | Standard Lean axioms only; genuine MVEEs; non-vacuity witnessed; see Formalization Notes §1 | `REFUTED` |
| Lemma 3.7 & Remarks 3.8–3.9 (`ESPF_Optimality_v5.tex:401–457`) | `Papers.arxiv_2603_10065.IsMinQSurvivorSet`, `IsStrictMinQSurvivorSet`, `isStrictMinQSurvivorSet_unique`, `espfSurvivorAlphaCut`, `espfSurvivorAlphaCutVolume`, `espfSurvivorPairEntropy`, `espfSurvivorAlphaCut_compatibility_eq`, `whitenedInnovation_linear_eq`, `espfKernelExtension_mono`, `espfKernelExtension_alphaCut_subset`, `espfKernelExtension_mveeVolume_mono`, `survivor_mem_espfKernelExtension_alphaCut`, `refute_lemma_3_7_min_q_mvee`, `refute_lemma_3_7_rhoStar_unnormalized`, `refute_lemma_3_7_compatibility_suboptimal` | Source takes support $\{\chi^{(i)}\}$, innovations $q^{(i)}_k$, linear $h$ (or nonlinear with eq. (10)), and evidence-only pairs $(J, \rho)$ with $|J| = N_{\mathrm{target}}$ and $\max_{i \in J} \rho(i) = 1$; Lean checks all hypotheses on linear $h = \mathrm{id}$ in falsification regime | Source claims $J^*$ uniquely minimizes $\log\det(\mathrm{MVEE})$ and $(J^*, \rho^*)$ uniquely minimizes $H(J, \rho)$; Lean proves sound upstream lemmas and Remark 3.9 kernel dilation, and formally refutes both claims (including after max-normalization of $\rho^*$) | `IsStrictMinQSurvivorSet`, `espfSurvivorPairEntropy`, `espfCompatibility`, `espfNormalizedDist`, `isMVEE_oneDim_interval`, `isMVEE_crossPolytope` | Standard Lean axioms only; genuine MVEEs; see Formalization Notes §2 | `REFUTED` |
| Proposition 3.10 (`ESPF_Optimality_v5.tex:459–474`) | `Papers.arxiv_2603_10065.trace_mul_core_mul_transpose_le_frobenius_mul_lambdaMax`, `hasFDerivAt_orbitalMeasurement`, `orbitalMeasurementJacobian_rank`, `orbitalLOS_dot_gradPosRangeRate_eq_zero`, `orbitalGradPosRangeRate_eq_zero_iff_parallel`, `orbitalGradPosRangeRate_ne_zero_of_orthogonal`, `matrixFrobeniusNormSq_whitened_orbitalJacobian`, `matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_grad_ne_zero`, `matrixFrobeniusNormSq_whitened_orbitalJacobian_gt_of_orthogonal`, `refute_prop_3_10_diagonal_whitening_isotropy` | Source takes 7D Cartesian state $(r, \dot{r}, C_d) \in \mathbb{R}^7$, range/range-rate $h(x) = (\rho, \dot{\rho})$, and LEO sensor noise $\sigma_R = 1\text{ m}$, $\sigma_{\dot{R}} = 10^{-5}\text{ km/s}$; Lean uses exact 7D `Fin 7 → ℝ` and `HasFDerivAt` | Source proves Frobenius–trace bound and rank-2 Jacobian, but claims $\|L_e^{-1} H\|_F^2 \le \sigma_R^{-2} + \sigma_{\dot{R}}^{-2}$, radial/tangential swap, and literal eq. (10) under diagonal whitening in LEO; Lean proves the genuine Fréchet Jacobian, rank 2, orthogonality, exact Frobenius norm, and refutes the false bound and diagonal-whitening eq. (10) | `orbitalMeasurement`, `orbitalMeasurementJacobian`, `HasFDerivAt`, `Matrix.rank`, `matrixFrobeniusNormSq`, `empiricalVar` | Genuine Fréchet calculus via `HasFDerivAt` and `Matrix.rank`; standard Lean axioms only; see Formalization Notes §3 | `REFUTED` |
| Theorem 4.1 (`ESPF_Optimality_v5.tex:479–506`) | Sound definitions `IsFalsificationRegime`, `IsDiffusionRegime`, `espfPCRBTargetSurvivors` in `RegimesAndEWM.lean` (optimality conclusion invalidated by refuted Section 3 premises) | Strictly depends on refuted Lemma 3.3 (PCRB), Lemma 3.7 (Minimax Evidence-Optimality), and Proposition 3.10 | Downstream optimality claims depend on refuted premises; no conditional-on-false-premise wrapper is given | `IsFalsificationRegime`, `IsDiffusionRegime`, `espfPCRBTargetSurvivors` | Sound definitions retained; invalidated optimality conclusion documented in Formalization Notes | `DOWNSTREAM_OF_REFUTED (Lemma 3.3 / Lemma 3.7 / Proposition 3.10)` |
| Definition 5.1 (`ESPF_Optimality_v5.tex:538–540`) | `Papers.arxiv_2603_10065.GaussianEpistemicLimit`, `standardGaussianEpistemicLimit`, `standardGaussianEpistemicLimit_obsMatrix_ne_zero`, `gaussianPossibilityProfile`, `gaussianConfidenceEllipsoid`, `mem_gaussianConfidenceEllipsoid_iff_le_gaussianPossibilityProfile`, `volume_gaussianConfidenceEllipsoid` | Source specifies $\Pi_k \to \Sigma_k \succ 0$, Gaussian profile $\pi$, linear $h(x) = Hx$, linear $f(x) = Fx$, $\Pi_y = R \succ 0$; Lean bundles these in `GaussianEpistemicLimit n m` with non-degenerate observation witness `standardGaussianEpistemicLimit` | Source defines Gaussian confidence ellipsoids $\mathcal{E}_\alpha$ and volume $V_\alpha^{\mathrm{Gauss}} = c_n (-2\log\alpha)^{n/2}(\det \Sigma)^{1/2}$; Lean proves level-set equivalence, exact Lebesgue volume `volume_gaussianConfidenceEllipsoid`, and directly wires `GaussianEpistemicLimit` into Theorem 5.2 and Corollary 5.4 | `GaussianEpistemicLimit`, `gaussianPossibilityProfile`, `gaussianConfidenceEllipsoid`, `volume_scaledEllipsoidSet` | Genuine Lebesgue measure via `volume_scaledEllipsoidSet`; non-degenerate witness for all `(n, m)` with nonzero observation matrix | `FAITHFUL` |
| Theorem 5.2 (`ESPF_Optimality_v5.tex:542–548`) | `Papers.arxiv_2603_10065.intervalIntegral_log_neg_log`, `intervalIntegral_log_neg_two_mul_log`, `gaussianPossibilisticEntropy_eq`, `gaussianPossibilisticEntropy_eq_gaussianDifferentialEntropy_sub`, `gaussianPossibilisticEntropy_le_iff_det_le`, `kalmanJosephCov`, `gaussianPossibilisticEntropy_kalmanFilterGain_le`, `gaussianPossibilisticEntropy_kalmanFilterGain_lt_of_ne`, `GaussianEpistemicLimit.possibilisticEntropy_eq`, `GaussianEpistemicLimit.kalmanPostCov_eq_inv_precision`, `GaussianEpistemicLimit.kalmanFilterGain_le`, `GaussianEpistemicLimit.kalmanFilterGain_lt_of_ne` | Source takes Gaussian epistemic limit with $\Sigma, R \succ 0$ and linear $H$; Lean proves both free-matrix forms and dot-notation theorems directly on `(G : GaussianEpistemicLimit n m)` | Source proves $\int_0^1 \log(-2\log\alpha)\,d\alpha = \log 2 - \gamma$, exact reduction to Gaussian differential entropy up to $n$-only constant, determinant-ordering equivalence, and Kalman optimality; Lean proves all four plus exact precision-matrix posterior identity and strict uniqueness of `ProbabilityTheory.kalmanFilterGain` | `GaussianEpistemicLimit`, `gaussianPossibilisticEntropy`, `gaussianDifferentialEntropy`, `Real.eulerMascheroniConstant`, `ProbabilityTheory.kalmanFilterGain`, `ProbabilityTheory.kalmanMeasUpdateCov` | Reuses canonical `ProbabilityTheory.kalmanFilterGain` & `kalmanMeasUpdateCov`; proves Euler–Mascheroni integral from Mathlib `Real.eulerMascheroniConstant_eq_neg_integral_log` | `FAITHFUL` |
| Remark 5.3 (`ESPF_Optimality_v5.tex:550–579`) | `Papers.arxiv_2603_10065.espfLogHolderMean`, `espfLogHolderMean_zero_eq_integral`, `espfLogHolderMean_zero_espfAlphaCutVolume`, `espfLogHolderMean_zero_gaussianAlphaCutVolume`, `tendsto_espfLogHolderMean_zero`, `tendsto_espfLogHolderMean_atTop`, `tendsto_espfLogHolderMean_atBot`, `monotone_espfLogHolderMean`, `strictMono_espfLogHolderMean_iff`, `holder_hierarchy_chain`, `log_ellipsoidVolume_ne_log_det_oneDim` | Source considers continuous Hölder power means $\log M_p(\{V_\alpha\})$ for positive volume profiles on $[0, 1]$ and genuine MVEE $\alpha$-cut volumes; Lean uses canonical `intervalIntegral.powerMean` | Source establishes $p \to 0, \pm\infty$ limits, monotonicity (strict iff non-constant), and $M_{-\infty} \le M_0 \le M_{+\infty}$, while line 562 conflates $\log V_0$ with $\log\det(\mathrm{MVEE})$; Lean proves all power-mean limits, strict monotonicity iff, MVEE hierarchy, and discrepancy witness `log_ellipsoidVolume_ne_log_det_oneDim` | `espfLogHolderMean`, `intervalIntegral.powerMean`, `possibilisticEntropy`, `gaussianPossibilisticEntropy` | Reuses canonical PaperLib `intervalIntegral.powerMean`; line 562 discrepancy in Formalization Notes §9 | `SOURCE_DISCREPANCY_REPAIRED` |
| Corollary 5.4 (`ESPF_Optimality_v5.tex:581–583`) | `Papers.arxiv_2603_10065.espf_kalman_recovery_and_nongaussian_hierarchy` | Source combines Gaussian Kalman recovery with non-Gaussian ESPF behavior; Lean takes `(G : GaussianEpistemicLimit n m)`, gain `K`, and admissible step `F` with non-degenerate $C_1$ | Lean proves the sound Gaussian Kalman recovery, differential-entropy identity, and non-Gaussian Hölder hierarchy directly on `G` and `F`; the non-Gaussian minimum-$H_\pi$ optimality clause depends on refuted Theorem 4.1 and carries no conditional-on-false-premise wrapper | `GaussianEpistemicLimit`, `GaussianEpistemicLimit.kalmanFilterGain_le`, `GaussianEpistemicLimit.possibilisticEntropy_eq_differentialEntropy_sub`, `holder_hierarchy_chain` | Sound clauses proved on `GaussianEpistemicLimit` and `IsEpistemicallyAdmissibleStep`; invalidated optimality clause documented in Formalization Notes | `FAITHFUL (sound clauses; optimality clause DOWNSTREAM_OF_REFUTED)` |
| Section 6 & Remark 6.1 (`ESPF_Optimality_v5.tex:585–654`) | `Papers.arxiv_2603_10065.espfNecessity`, `espfNecessity_eq_one_sub_sSup`, `espfNecessity_eq_necessity`, `espfNecessity_mem_Icc`, `espfNecessity_uniform_eq_zero`, `espfPruneCount`, `espfPruneCount_add_card`, `espfRawMaxSurprisal`, `espfAggregateSurprisal_le_rawMaxSurprisal`, `espfShannonSurrogate`, `espfShannonSurrogate_nonneg`, `espfShannonSurrogate_uniform`, `exists_ewm_sevenDim_106_stress_without_regime_flip`, `exists_ewm_necessity_saturation_sevenDim_106` | Source studies 7D Smolyak Level 3 ($n = 7, M = 106, N_{\min} = 15$) EWM diagnostics under nominal and stress conditions; Lean constructs explicit injective 106-point 7D clouds with genuine `IsMVEE` | Source defines necessity, prune count, and Shannon surrogate, and shows epistemic stress (surprisal saturation, necessity saturation, gradient contraction) can occur while $\log\det(\mathrm{MVEE}) > 0$ remains in the diffusion regime; Lean proves all diagnostic properties and explicit 7D 106-point stress witnesses | `espfNecessity`, `ProbabilityTheory.necessity`, `espfPruneCount`, `espfRawMaxSurprisal`, `espfShannonSurrogate`, `IsMVEE`, `IsDiffusionRegime`, `isMVEE_crossPolytope` | Genuine 7D 106-point injective clouds and MVEEs; empirical 877-step simulation logs & Tables 1–2 are non-deductive numerical data | `FAITHFUL` |
| Section 7 (`ESPF_Optimality_v5.tex:750–809`) | `Papers.arxiv_2603_10065.eq_univ_of_minSurvivors_le_of_eq_minSurvivors`, `exists_proper_survivor_subset_of_minSurvivors_le_lt`, `smolyak_level3_sevenDim_pruning`, `forfeiting_gradient_increases_entropy` | Source analyzes §7.2 gradient preservation and §7.4 Smolyak Level 2 ($M = N_{\min}$) vs. Level 3 ($M = 106 > 15$) pruning; Lean takes finite support clouds and genuine MVEEs | Source notes forfeiting a negative gradient entropy strictly increases $H_\pi$, Level 2 allows no non-degenerate pruning, and Level 3 ($M = 106, n = 7$) permits proper pruning (e.g. $N_{\mathrm{target}} = 82$); Lean proves all four theorems | `espfMinSurvivors`, `espfGradientEntropy`, `possibilisticEntropy`, `uniformFinitePossibilityDist` | Direct structural consequences of Lemma 3.1 and `espfMinSurvivors` | `FAITHFUL` |

## Source & Attribution

- **Title**: *The Epistemic Support-Point Filter: Jaynesian Maximum Entropy Meets Popperian
  Falsification — A Possibilistic Minimax-Entropy Optimality Proof*
- **Author(s)**: Moriba Kemessia Jah (Black Swan Research Group, GaiaVerse, Ltd.; Jah Decision
  Intelligence Group, Aerospace Engineering & Engineering Mechanics, The University of Texas at
  Austin)
- **Copyright**: Copyright © 2026 Moriba Kemessia Jah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10065 (`arXiv:2603.10065v2`; arXiv cs.IT, submitted 12
  March 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided "AS IS" and "AS AVAILABLE" without warranties of any kind
  (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_10065.lean`,
  `Papers/arxiv_2603_10065/EllipsoidMVEE.lean`, `Papers/arxiv_2603_10065/OrbitalIsotropy.lean`,
  `Papers/arxiv_2603_10065/Setup.lean`, `Papers/arxiv_2603_10065/EntropyLemma.lean`,
  `Papers/arxiv_2603_10065/GaussianLimit.lean`, `Papers/arxiv_2603_10065/PCRBAndMinimax.lean`,
  and `Papers/arxiv_2603_10065/RegimesAndEWM.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint. No endorsement by or affiliation with
  the original author or copyright holder is implied.
