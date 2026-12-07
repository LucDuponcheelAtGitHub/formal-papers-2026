# Genuine Certifiable Randomness from a Black-Box (`arXiv:2603.00401v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, examples, remarks,
propositions, and theorems of **Liam P. McGuinness**, *"Genuine certifiable randomness from a
black-box"* (`arXiv:2603.00401v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Genuine certifiable randomness from a black-box*
- **Author(s)**: Liam P. McGuinness
- **Copyright**: Copyright © 2026 Liam P. McGuinness (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.00401 (`arXiv:2603.00401v3`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, examples, remarks, propositions, and theorems from the compiled
source (`Certifiable_randomness_10.tex`, `arXiv:2603.00401v3`) are formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, together with six minor source qualifications,
repairs, and verified counterexamples documented in `## Formalization Notes` below:

1. **The Born Rule, Non-Eigenstate Randomness, Non-Separable States, and Statistical Estimation**
   (`Papers/arxiv_2603_00401/Defs.lean`, building on
   `PaperLib.LinearAlgebra.QuantumInformation.Defs`,
   `PaperLib.LinearAlgebra.QuantumInformation.HilbertMeasurement`,
   `PaperLib.LinearAlgebra.QuantumInformation.BipartiteSeparability`, and
   `PaperLib.Probability.MonteCarlo.Multilevel.Basic`):
   - Quantum states (`IsQuantumState`, reusing `QuantumInformation.IsNormalizedState`) as unit vectors
     in a complex Hilbert space, Born rule outcome probabilities (`bornProb` /
     `QuantumInformation.bornProbOp`, `bornProb_eq_inner_adjoint`, `bornProb_eq_inner_selfAdjoint`),
     and countable/finite completeness (`QuantumMeasurement` /
     `QuantumInformation.HilbertMeasurement`, `IsHermitianMeasurement`, `tsum_bornProb_eq_one`,
     `sum_bornProb_eq_one`, `bornProb_le_one`).
   - Non-eigenstate condition `(M2)` (`IsNonEigenstateMeasurement`), deterministic concentration on
     unit-eigenvalue eigenstates (`bornProb_eq_one_of_unit_eigenstate`,
     `bornProb_other_eq_zero_of_unit_eigenstate`), orthogonal projections (`IsOrthogonalProjection`,
     `IsProjectiveMeasurement`), and the projective randomness equivalence
     `IsProjectiveMeasurement.isNonEigenstateMeasurement_iff_bornProb_lt_one`.
   - Fixed-bipartition and universal tensor product decompositions (`IsProductVector`,
     `IsBipartiteDecomposition`, `IsSeparableQuantumState`, `IsNonSeparableQuantumState`,
     `IsIntrinsicallyNonSeparableState`), prime-dimension indivisibility across all candidate
     decompositions (`not_isBipartiteDecomposition_of_prime_finrank`,
     `IsQuantumState.isNonSeparableQuantumState_of_prime_finrank`), and non-separability, linear
     isomorphism, and cardinal dimension invariance under tensoring with a 1-dimensional vacuum
     factor (`not_isBipartiteDecomposition_vacuum_right`,
     `IsQuantumState.isNonSeparableQuantumState_vacuum_right`,
     `nonempty_linearEquiv_tensor_vacuum_right`, `rank_tensor_vacuum_right`, and left counterparts).
   - Discrete and measure-theoretic mean squared error (`discreteMSE`, `measureMSE`, bridged to
     `ProbabilityTheory.meanSquaredError` via `measureMSE_real_eq_meanSquaredError`), expected mean
     squared error (`discreteEMSE`, `measureEMSE`), Assumption 1 (`IsNoHiddenInfoEstimator`,
     `isNoHiddenInfoEstimator_const`, `quantumOutcomeEstimatorKernel`, `discreteNoMeasEMSE`,
     `noMeasEMSE`), and Example 1
     (`uniformEuclideanMSE`, `noMeasEMSE_uniformIco_dirac`,
     `noMeasEMSE_uniformIco_eq_integral`, `one_third_le_uniformEuclideanMSE`,
     `one_third_le_lintegral_uniformEuclideanMSE`, `lintegral_uniformEuclideanMSE_eq_dirac_iff`,
     `one_third_le_lintegral_noMeasEMSE_uniformIco`, `lintegral_noMeasEMSE_uniformIco_eq_dirac_iff`,
     `noMeasEMSE_uniformIco_eq_dirac_iff`, `finset_prior_mse_eq_var_add_bias_sq`).

2. **Antipodal Metric Spaces and Theorem 1 (No-Measurement Antipodal Estimation Bound)**
   (`Papers/arxiv_2603_00401/AntipodalMetric.lean`,
   `Papers/arxiv_2603_00401/AntipodalEstimation.lean`, building on
   `PaperLib.Geometry.Metric.AntipodalSpace`):
   - Antipodal pairs, antipode points, and antipodal spaces (`Metric.IsAntipodalPair`,
     `Metric.IsAntipodePoint`, `Metric.IsAntipodalSpace`, Glossary Definition 9), uniqueness of
     antipodes and isometric antipodal involution (`IsAntipodalPair.unique`,
     `IsAntipodalSpace.antipode`, `IsAntipodalSpace.isometry_antipode`), and Remark 4 proving that
     every antipodal pair achieves the metric diameter (`IsAntipodalPair.ediam_univ_eq`,
     `IsAntipodalPair.diam_univ_eq`).
   - Unit antipodal phase pseudo-metric $d^\circ(\theta_1, \theta_2) = |\sin(\pi(\theta_1 - \theta_2)/2)|$
     (`antipodalDist`), antipodal involution $\theta \mapsto (\theta + 1) \bmod 2$ (`phaseAntipode`),
     and the metric space `PhaseCircle` (`Metric.AntipodalCircle`) on $[0, 2)$ with its canonical
     equivalence `phaseCircleEquivAddCircle` to `AddCircle (2 : ℝ)` (`isAntipodalSpace_phaseCircle`,
     `ediam_phaseCircle`, `diam_phaseCircle`).
   - Theorem 1 (Eq. (5)): for any antipodal prior (`IsDiscreteAntipodalPrior`,
     `IsCountableAntipodalPrior`, `IsContinuousAntipodalPrior`, `IsGeneralAntipodalPrior`,
     `IsAntipodalMeasure`) and any $\theta$-independent estimator distribution or Assumption-1 kernel
     (`IsNoHiddenInfoEstimator`), the expected mean squared antipodal error equals $1/2$ in the
     finite discrete (`discrete_antipodal_mse_eq_half`, `no_measurement_antipodal_emse_discrete`,
     `discreteNoMeasEMSE_antipodal_eq_half`), countable discrete
     (`no_measurement_antipodal_emse_countable`), continuous (`continuous_antipodal_mse_eq_half`,
     `no_measurement_antipodal_emse_continuous`, `noMeasEMSE_withDensity_antipodalDist_eq_half`,
     `noMeasEMSE_withDensity_volume_antipodalDist_eq_half`,
     `measureEMSE_of_isNoHiddenInfoEstimator_withDensity_eq_half`), and measure-theoretic
     pseudo-metric and metric (`no_measurement_antipodal_emse_measure`,
     `noMeasEMSE_of_isAntipodalMeasure_pseudo`, `noMeasEMSE_of_isAntipodalMeasure`,
     `noMeasEMSE_phaseCircle_eq_half`, `measureEMSE_of_isNoHiddenInfoEstimator_phaseCircle_eq_half`,
     `measureEMSE_of_isNoHiddenInfoEstimator_diam_eq`,
     `isNoHiddenInfoEstimator_antipodal_witness`) settings, $d^2/2$ on a general diameter-$d$
     antipodal space (`no_measurement_general_antipodal_emse`), and $1/2$ under deterministic
     $n$-round sequential selection (`sequential_selection_average_eq`,
     `sequential_no_measurement_antipodal_emse`) as well as arbitrary non-measurable estimator maps
     (`no_measurement_arbitrary_estimator_map`).

3. **Qubit Phase States, NV Spin Control, Kraus Phase Decomposition, and Phase Harmonics**
   (`Papers/arxiv_2603_00401/QubitPhase.lean`,
   `Papers/arxiv_2603_00401/PhaseHarmonics.lean`):
   - Qubit Hilbert space `Qubit` (`EuclideanSpace ℂ (Fin 2)`), equatorial phase state
     $|\theta\rangle = \frac{1}{\sqrt{2}}(|\uparrow\rangle + e^{i\pi\theta}|\downarrow\rangle)$
     (`phaseState`, `isNonSeparableQuantumState_phaseState`), canonical two-qubit tensor
     decomposition `twoQubitEquiv` with both separable product (`ketUpPair`,
     `isSeparableQuantumState_ketUpPair`) and entangled Bell-state (`bellState`,
     `isNonSeparableQuantumState_bellState`) benchmarks, Pauli matrices (`TauCeti.pauli`) and
     resonant NV spin Hamiltonian (`nvHamiltonian`, `nvHamiltonian_isHermitian`), rotating-frame
     transformation (`nvRotatingFrame`, `nvHamiltonian_rotatingFrame`), unitary $\pi/2$-pulse
     preparation (`nvPrepPulse`, `nvPrepPulse_mulVec_ketUp`), readout $\pi/2$-pulse
     (`piHalfPulse`, `rotatedPhaseState`), projective measurements (`zBasisMeasurement`,
     `phiMeasurement`, `isProjectiveMeasurement_phiMeasurement`), matrix-defined NV readout
     (`nvReadoutMeasurement`, `bornProb_nvReadoutMeasurement_phaseState`), readout probability
     families (`expMeasProb`, `optMeasProb`, `genMeasProb`, `exists_genMeasProb_of_unit_qubit`),
     and arbitrary-Hilbert-space Kraus/POVM phase parameters (`krausPhaseCenter`,
     `krausPhaseRadius`, `krausPhaseShift`, `bornProb_comp_phaseState_eq`).
   - Fourier decompositions of `phaseLossIntegrand` and `krausLossIntegrand` (Appendix EMSE
     harmonic expansion), Cauchy-Schwarz second-harmonic lower bound
     (`krausLoss_bound_of_secondHarmonic`) and optimal readout phase achievability
     (`optReadoutPhase`, `cos_mul_add_sin_mul_optReadoutPhase`), continuous and discrete antipodal
     harmonic identities (`antipodal_krausLoss_integral`,
     `antipodal_sum_exp_firstHarmonic_eq_zero`, `antipodal_sum_krausLossIntegrand`), regular phase
     grids (`regularPhaseGrid`) and the 6-phase experimental set $\Theta_6$ (`thetaSixFinset`,
     `thetaSixGrid`), and radix-2 optimization (`optPhaseEstimator`,
     `phaseLossFormula_radixTwo_eq_quarter_iff`).

4. **Propositions 1–2 (Post-Processing Optimality) and Theorem 2 (Quantum Phase Estimation Bounds)**
   (`Papers/arxiv_2603_00401/PostProcessingBounds.lean`,
   `Papers/arxiv_2603_00401/QuantumMeasurementRisk.lean`,
   `Papers/arxiv_2603_00401/QuantumPhaseBounds.lean`):
   - Proposition 1: convex mixture `disjointOutcomeMix` on the disjoint
     measurable sum `X ⊕ Y` (`isProbabilityMeasure_disjointOutcomeMix`,
     `high_fidelity_disjointOutcomeMix_emse_measure`,
     `high_fidelity_disjointOutcomeMix_strict_increase_measure`), alongside discrete, continuous,
     and general diameter-$d$ formulations (`high_fidelity_strict_increase_discrete`,
     `high_fidelity_strict_increase_continuous`, `high_fidelity_strict_increase_general`).
   - Proposition 2: existence of deterministic post-processing maps
     achieving per-outcome risk $\le \frac{1}{2} P(x) \le 1/2$ across arbitrary discrete (finite or
     countable) and continuous outcome spaces (`exists_no_cherry_picking_estimator_discrete`,
     `exists_no_cherry_picking_estimator_continuous`), explicit closed-form Bayes-optimal outcome
     estimators (`cherryOptDiscrete`, `cherryOptContinuous`), normalized selective-discard
     optimality (`cherryOptDiscrete_le_selective_discard`,
     `cherryOptContinuous_le_selective_discard`), superiority over every $\theta$-independent
     measure (`cherryOptContinuous_emse_le_noMeasEMSE`), strict $< 1/2$ risk under any nonzero
     first harmonic (`cherryOptContinuous_emse_lt_half_of_firstHarmonic`), and sharpness against
     purely second-harmonic $\theta$-dependence (`secondHarmonicOnly_no_subhalf_emse`).
   - Theorem 2:
     - Part (1): Universal second-harmonic lower bound `(1 - √(A₂² + B₂²)) / 4` over all general
       (including Hermitian) quantum measurements `M : QuantumMeasurement ι H` (`V : Qubit →ₗᵢ[ℂ] H`)
       and randomized or deterministic estimators (`krausContinuousRandEMSE`, `krausContinuousEMSE`,
       `krausDiscreteRandEMSE`, bridged to `measureEMSE` on `quantumOutcomeEstimatorKernel` via
       `measureEMSE_withDensity_quantumOutcomeEstimatorKernel_eq`), achieved by `phiMeasurement` and
       `nvReadoutMeasurement` with `optPhaseEstimator` (`thm2_part1_continuous_randomized`,
       `thm2_part1_nvReadout_continuous_randomized`, `thm2_part1_quantumOutcomeEstimatorKernel_continuous`,
       `thm2_part1_qubit_continuous`, `thm2_part1_discrete_randomized`,
       `thm2_part1_nvReadout_discrete_randomized`, `thm2_part1_qubit_discrete`,
       `thm2_part1_witness_trine`, `qubitContinuousEMSE_nvReadoutMeasurement_eq`,
       `qubitDiscreteEMSE_nvReadoutMeasurement_eq`, `exists_optMeasProb_le_any_unit_qubit_continuous`,
       `exists_optMeasProb_le_any_unit_qubit_discrete`).
     - Part (2): Under the uniform prior on $[0, 2)$, the minimum expected mean squared antipodal
       error over all general (including Hermitian) quantum measurements and estimators is $1/4$
       (`quarter_le_krausUniformRandEMSE`, `quarter_le_quantumOutcomeEstimatorKernel_uniform`,
       `quarter_le_qubitUniformEMSE`), achieved by `phiMeasurement φ` and `nvReadoutMeasurement φ`
       with `optPhaseEstimator φ` (`phiMeasurement_uniform_optPhaseEstimator_eq_quarter`,
       `nvReadoutMeasurement_uniform_optPhaseEstimator_eq_quarter`), with radix-2 uniqueness at
       $\varphi \in \{0, 1\}$ (`uniformQuantumEMSE_radixTwo_eq_quarter_iff`,
       `phiMeasurement_uniform_radixTwo_eq_quarter_iff`,
       `nvReadoutMeasurement_uniform_radixTwo_eq_quarter_iff`) and active-outcome $X$-basis POVM
       rigidity (`krausUniformEMSE_radixTwo_eq_quarter_iff`).
     - Part (3): Under the uniform antipodal prior on any finite phase set $S$ with vanishing second
       harmonic $\sum_{\theta \in S} e^{2\pi i \theta} = 0$ (which automatically forces
       `Even S.card ∧ 2 < S.card` via `even_and_two_lt_card_of_antipodal_secondHarmonic` and
       `two_point_antipodal_secondHarmonic_ne_zero`), the minimum expected mean squared antipodal
       error over all general (including Hermitian) quantum measurements and estimators is $1/4$
       (`quarter_le_krausDiscreteRandEMSE_of_secondHarmonic`,
       `quarter_le_qubitDiscreteEMSE_of_secondHarmonic`), achieved by `phiMeasurement φ` and
       `nvReadoutMeasurement φ` with `optPhaseEstimator φ`
       (`phiMeasurement_discrete_optPhaseEstimator_eq_quarter`,
       `nvReadoutMeasurement_discrete_optPhaseEstimator_eq_quarter`), with radix-2 uniqueness
       (`phiMeasurement_discrete_radixTwo_eq_quarter_iff`,
       `nvReadoutMeasurement_discrete_radixTwo_eq_quarter_iff`), $N = 2$ zero-error sharpness
       (`two_point_antipodal_zero_emse`), $N = 4$ non-antipodal sharpness
       (`even_four_phase_nonantipodal_lt_quarter`), almost-everywhere `(M2)` non-eigenstate
       randomness under `phiMeasurement` (`isNonEigenstateMeasurement_phiMeasurement_phaseState`,
       `ae_isNonEigenstateMeasurement_phiMeasurement_phaseState`), 6-phase experimental set
       $\Theta_6$ and regular even grid specializations
       (`quarter_le_qubitDiscreteEMSE_thetaSixFinset`,
       `phiMeasurement_thetaSixFinset_radixTwo_zero_eq_quarter`,
       `gridQuantumEMSE_regularPhaseGrid_optPhaseEstimator`), odd-$N$ achievability
       (`gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic`), and deterministic $n$-round
       sequential selection (`sequential_quarter_le_qubitEMSE`,
       `sequential_phiMeasurement_opt_eq_quarter`,
       `sequential_nvReadoutMeasurement_opt_eq_quarter`, `sequential_thetaSixGrid_witness`).
   - Empirical photoluminescence readout plots and experimental count statistics in Figures 2b and 3
     are experimental benchmarks rather than mathematical theorems; the mathematical models and
     ideal/radix-2 benchmark curves underlying Figures 1–3 (Eq. (7), $\Theta_6$) are
     formalized in `QubitPhase.lean`, `PhaseHarmonics.lean`, and `QuantumPhaseBounds.lean`.

## Formalization Notes

1. **Circular arc-length vs. chordal antipodal metric**
   (`Certifiable_randomness_10.tex:308, 353` & Fig. 1c vs. `Certifiable_randomness_10.tex:365, 720–724`, `arXiv:2603.00401v3`):
   - Figure 1c caption (line 308) and the prose discussion (line 353) describe the antipodal
     distance $\mathrm{d}^\circ(\theta_1, \theta_2)$ on the circle as the shortest circular arc length
     (giving $\mathrm{d}^\circ(\theta_1, \theta_2) = \pi r$ for antipodal points), whereas line 365
     and Glossary Definition 9 (lines 720–724) define the unit-diameter
     chordal metric $\mathrm{d}^\circ(\theta_1, \theta_2) := |\sin(\pi(\theta_1 - \theta_2)/2)|$
     satisfying the Pythagorean antipodal identity $d(x, y)^2 = d(x, z)^2 + d(y, z)^2$ for all $z$.
   - `Papers.arxiv_2603_00401.not_isAntipodalSpace_phaseCircleArc` proves under standard Lean
     axioms that for every positive scale $r > 0$, the shortest circular arc-length metric
     `PhaseCircleArc r` fails Definition 9 (`IsAntipodalSpace`), whereas the chordal metric
     `antipodalDist` on `PhaseCircle` satisfies Definition 9 with diameter $1$
     (`isAntipodalSpace_phaseCircle`, `diam_phaseCircle`).

2. **Projective measurement hypothesis in the non-eigenstate randomness equivalence `(M2)`**
   (`Certifiable_randomness_10.tex:265, 276`, `arXiv:2603.00401v3`):
   - Line 265 states that if $|\psi\rangle$ is not an eigenstate of any measurement operator
     $\mathbf{X}_x$, then $p_{|\psi\rangle}(x) < 1$ for all $x$, and Remark 1 (line 276) asserts the
     converse that $\mathbf{X}_x |\psi\rangle = \lambda |\psi\rangle$ implies outcome $x$ occurs with
     unit probability. For general Hermitian (non-projective) operators, both directions can fail.
   - `Papers.arxiv_2603_00401.IsProjectiveMeasurement.isNonEigenstateMeasurement_iff_bornProb_lt_one`
     proves the exact equivalence when the measurement operators are orthogonal projections
     (`IsProjectiveMeasurement`), while `pauliXMeasurement_nonEigenstate_yet_prob_one` ($\{\sigma_x\}$)
     and `scaledIdMeasurement_prob_lt_one_yet_eigenstate` ($\{\frac{1}{\sqrt{2}}I, \frac{1}{\sqrt{2}}I\}$)
     provide Hermitian non-projective counterexamples to both directions.

3. **Phase dependence of extra outcomes in general multi-outcome qubit POVMs**
   (`Certifiable_randomness_10.tex:536–537`, Appendix, `arXiv:2603.00401v3`):
   - Appendix lines 536–537 remark that any general quantum measurement (POVM) on $|\theta\rangle$
     with more than two outcomes has a two-outcome phase-modulated part of the form given in the
     Appendix measurement-probability equation while every extra outcome $y \in Y$ has a constant
     $\theta$-independent probability $p(y; \theta) = b$.
   - `Papers.arxiv_2603_00401.trineMeasurement_nonconstant_all_outcomes` proves that for the
     3-outcome Hermitian symmetric trine POVM $M_k = \sqrt{2/3}\,|2k/3\rangle\langle 2k/3|$
     ($k \in \{0, 1, 2\}$), every single outcome has strictly $\theta$-dependent Born probability
     $\frac{2}{3}\cos^2(\pi(\theta - 2k/3)/2)$. Our formalization of Theorem 2 does not rely on that
     side remark, proving the exact harmonic decomposition `bornProb_comp_phaseState_eq` for every
     Kraus/POVM operator in arbitrary dimension.

4. **Antipodal-closure hypothesis and odd-$N$ second-harmonic balanced phase sets**
   (`Certifiable_randomness_10.tex:417, 645`, Appendix, `arXiv:2603.00401v3`):
   - Theorem 2 (line 413) is stated for the unit antipodal estimation problem
     (Definition 3, requiring an antipodal prior), so even for even $N > 2$ the antipodal-closure
     hypothesis `IsDiscreteAntipodalPrior` in `quarter_le_krausDiscreteRandEMSE_of_secondHarmonic` is
     essential: `Papers.arxiv_2603_00401.even_four_phase_nonantipodal_lt_quarter` proves that the
     4-phase set $\{0, 1/4, 1/2, 3/4\} \subset [0, 2)$ has even cardinality $4 > 2$ and
     $\sum_{\theta \in S} e^{2\pi i \theta} = 0$, yet fails antipodal closure and admits the
     constant estimator $g \equiv 1/2$ with expected error $(3 - \sqrt{2})/8 < 1/4$.
   - The post-proof remark on line 645 states that if $\theta$ is sampled uniformly from an odd-$N$
     ($N > 2$) point set with $\sum_{k=1}^N e^{2\pi i \theta_k} = 0$ and optimal two-outcome
     measurement data (Appendix), the best estimate $\hat{\theta} = x + \varphi$ achieves
     $\overline{\mathrm{mse}}^\circ = 1/4$ for all $\varphi$. While $\hat{\theta} = (\varphi + x) \bmod 2$
     achieves $1/4$ (`gridQuantumEMSE_optPhaseEstimator_of_secondHarmonic`), without vanishing first
     harmonic $\sum_{k=1}^N e^{i\pi \theta_k} = 0$ it is not optimal.
   - `Papers.arxiv_2603_00401.odd_three_phase_const_emse_lt_quarter` proves that the 3-phase set
     $\theta = (0, 1/3, 2/3) \subset [0, 2)$ satisfies `IsSecondHarmonicBalanced θ` and gives
     `optPhaseEstimator φ` expected error $1/4$, yet the constant no-measurement estimator
     $g \equiv 1/3$ achieves expected mean squared error $1/6 < 1/4$ for every $(\Phi, \varphi)$,
     whereas regular grids (`regularPhaseGrid N ε` for $N \ge 3$) satisfy both harmonic conditions
     and obey the $1/4$ lower bound (`quarter_le_gridQuantumEMSE_regularPhaseGrid_of_three_le`).

5. **First-harmonic condition for strict $< 1/2$ post-processing in Proposition 2**
   (`Certifiable_randomness_10.tex:586`, Appendix, `arXiv:2603.00401v3`):
   - Following the proof of Proposition 2, line 586 remarks that one might
     expect any $\theta$-dependent measurement outcome distribution to admit a mapping achieving
     expected mean squared error strictly less than $1/2$.
   - `Papers.arxiv_2603_00401.cherryOptContinuous_emse_lt_half_of_firstHarmonic` proves strict
     $< 1/2$ risk whenever some outcome carries a nonzero first circular harmonic under $\pi$, while
     `Papers.arxiv_2603_00401.secondHarmonicOnly_no_subhalf_emse` constructs a genuinely
     $\theta$-dependent binary probability channel $p(0; \theta) = \frac{1}{2}(1 + \cos(2\pi\theta))$,
     $p(1; \theta) = \frac{1}{2}(1 - \cos(2\pi\theta))$ under the uniform prior on $[0, 2)$ for
     which every estimator achieves expected mean squared error identically equal to $1/2$.

6. **Minor notation typos in sequential selection and Figure 2a caption**
   (`Certifiable_randomness_10.tex:382, 424`, `arXiv:2603.00401v3`):
   - In Discussion (line 424), the deterministic $n$-round selection condition is printed as
     $k_i \theta_i / n = \pi^\circ[\theta_i]$ where $k_i$ is the number of times $\theta_i$ is
     selected; this is a minor typo for the empirical selection frequency $k_i / n = \pi^\circ[\theta_i]$
     (e.g. at $\theta_0 = 0 \in \Theta_6$, $k_0 \cdot 0 / n = 0 \neq 1/6$). Our sequential bounds
     (`sequential_selection_average_eq`, `sequential_no_measurement_antipodal_emse`,
     `sequential_quarter_le_qubitEMSE`, `sequential_thetaSixGrid_witness`) formalize the intended
     empirical-frequency condition $k_i / n = \pi(\theta_i)$.
   - Figure 2a's caption (line 382) writes $\exp(-i\pi\theta)$ in $|\theta\rangle$, whereas Eq. (2)
     (line 313), line 389, line 391, and Theorem 2 (line 413) write
     $\exp(+i\pi\theta)$; our formalization follows the canonical $+i\pi\theta$ phase convention
     of Eq. (2), matching `nvPrepPulse_mulVec_ketUp` and Eq. (7).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_00401/Defs.lean` | Born rule, `(M1)`–`(M2)` non-eigenstate randomness equivalence, tensor-product non-separable states, MSE/EMSE, Assumption 1, and Example 1 |
| `Papers/arxiv_2603_00401/AntipodalMetric.lean` | Antipodal metric spaces (Glossary Definition 9), isometric antipodal involution, Remark 4 diameter theorem, `antipodalDist`, and `PhaseCircle` |
| `Papers/arxiv_2603_00401/AntipodalEstimation.lean` | Antipodal prior distributions, Theorem 1 (Eq. (5)), Assumption-1 kernel bridges, non-measurable estimator invariance, and $n$-round sequential selection |
| `Papers/arxiv_2603_00401/QubitPhase.lean` | `Qubit`, equatorial `phaseState`, NV spin Hamiltonian (Eq. (6)), unitary $\pi/2$-pulses, projective measurements, and general Kraus phase decomposition |
| `Papers/arxiv_2603_00401/PhaseHarmonics.lean` | Fourier expansions (Appendix EMSE harmonic expansion), Cauchy-Schwarz second-harmonic bounds, antipodal harmonic sums, `regularPhaseGrid`, $\Theta_6$, and radix-2 optimization |
| `Papers/arxiv_2603_00401/PostProcessingBounds.lean` | Proposition 1 (including `X ⊕ Y` measure mixtures) and Proposition 2 (closed-form optimal outcome post-processing and first-harmonic sharpness) |
| `Papers/arxiv_2603_00401/QuantumMeasurementRisk.lean` | General POVM/Kraus quantum measurement EMSE functionals, `quantumOutcomeEstimatorKernel` risk bridge, and Theorem 2 Part (1) |
| `Papers/arxiv_2603_00401/QuantumPhaseBounds.lean` | Theorem 2 Parts (2) and (3), radix-2 POVM rigidity, $N = 2$ sharpness, $\Theta_6$, odd-$N$ remark, and sequential ECR |
| `Papers/arxiv_2603_00401.lean` | Top-level paper umbrella module re-exporting all eight content modules |
