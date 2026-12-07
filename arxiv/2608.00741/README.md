# Formalization of "Quantum Speedups for Testing Similar Means" (`arXiv:2608.00741`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, self-contained Lean 4 (`v4.36.0`) formalization of
Chengshen Gao, Yongzhen Xu, Shenggen Zheng, and Lvzhou Li,
*"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`),
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Speedups for Testing Similar Means*
- **Author(s)**: Chengshen Gao, Yongzhen Xu, Shenggen Zheng, Lvzhou Li
- **Copyright**: Copyright © 2026 Chengshen Gao, Yongzhen Xu, Shenggen Zheng, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00741 (`arXiv:2608.00741v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited quantum and classical subroutines—including Brassard–Høyer–Mosca–Tapp amplitude estimation
and deterministic amplitude amplification, Kothari–O'Donnell quantum mean estimation, Belovs'
Hellinger distinguishing lower bound, and the $\Omega(n^{1/3} + n^{1/4}/\epsilon)$ purified
uniformity testing lower bound—are proved from first principles under standard Lean axioms on top
of `Mathlib`, `Cslib`, and `CslibFrontier`.

## Upstream Libraries Reused

- `CslibFrontier.Foundations.Quantum.Measurement`, `CslibFrontier.Foundations.Quantum.Bipartite`,
  `CslibFrontier.Foundations.Quantum.Measurement.Overlap`,
  `CslibFrontier.Foundations.Quantum.POVM.Density`,
  `CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing`,
  `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`
  (`Cslib.Quantum.ket`, `ket_apply`, `norm_ket`, `prodState`, `measure`, `measureProb`,
  `abs_measureProb_sub_le_norm_sub`, `traceDistance`)
- `Cslib.Probability.StatisticalDistance`, `CslibFrontier.Probability.PMF`,
  `CslibFrontier.Probability.Hellinger`, `CslibFrontier.Probability.IID`,
  `CslibFrontier.Probability.Collision`, `CslibFrontier.Probability.Chernoff`
  (`Cslib.Probability.PMF.dist_eq`, `dist_bind_le`, `hellingerDist`, `iid`, `iid_uniformOfFintype`,
  `piFin`, `sum_toReal`, `bind_apply_toReal`, `toOuterMeasure_apply_toReal`,
  `collisionProbability`, `dist_uniform_sq_le`, `iid_card_ge_le`,
  `pi_sum_ge_one_add_mul_of_le_one`, `pi_sum_le_one_sub_mul`)
- `CslibFrontier.Computability.PropertyTesting.Distribution.UniformityLowerBound`
  (`Cslib.DistributionTesting.paninski`, `paninskiWeight`, `paninskiMixture`,
  `dist_paninski_uniform`, `dist_paninskiMixture_sq_le`)
- `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`

## Correspondence with Source Paper (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_00741`) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`main.tex:130–137`, Quantum query access) | `IsQuantumQueryAccess`, `IsQuantumQueryTester`, `exists_quantumQueryAccess` | `QuantumOracle` |
| Definition 1.2 (`main.tex:140–149`, Quantum sampling access) | `IsQuantumSamplingAccess`, `IsQuantumSamplingTester`, `exists_quantumSamplingAccess` | `QuantumOracle` |
| Definition 2.1 (`main.tex:176–184`, `def: extremal mean`) | `upperExtremalMean`, `lowerExtremalMean`, `HasSimilarMeans`, `IsFarFromSimilarMeans` | `SimilarMeans` |
| Lemma 2.2 (`main.tex:186–188`, `lem: distance sum`) | `upperExtremalMean_eq_sSup`, `lowerExtremalMean_eq_sInf`, `minL1ToMean_upperExtremalMean` | `SimilarMeans` |
| Lemma 2.3 (`main.tex:202–213`, `lem: property of far from`) | `exists_interval_far_from_similar_means` | `SimilarMeans` |
| Lemma 2.4 (`main.tex:217–223`, `lem: amplitude estimation`) | `quantum_amplitude_estimation`, `quantum_amplitude_estimation_of_decomp` | `AmplitudeEstimation` |
| Lemma 2.5 (`main.tex:227–238`, `lem: mean estimation`) | `quantum_mean_estimation`, `quantum_mean_estimation_le` | `MeanEstimation` |
| Lemma 2.6 (`main.tex:242–249`, `lem: deterministic amplitude amplification`) | `deterministic_amplitude_amplification`, `detAmpAmpUnitary_apply` | `AmplitudeAmplification` |
| Algorithm 1 & Theorem 3.1 (`main.tex:276–325`, `alg: QuantumGetBounds`, `thm:l1qeme`) | `l1_quantum_feasible_mean_estimation` | `QFME` |
| Algorithm 2 & Theorem 3.2 (`main.tex:405–407, 448–469`, `alg: test-similar-means`, `thm: upper bound of Oracle A`) | `query_access_upper_bound` | `QueryUpperBound` |
| Lemma 3.3 (`main.tex:472–484`, `lem: distinguishing distributions`) | `belovs_distinguishing_lower_bound` | `QueryLowerBound` |
| Theorem 3.4 (`main.tex:488–490`, `thm: lower bound of Oracle A`) | `query_access_lower_bound`, `query_access_lower_bound_uniform` | `QueryLowerBound` |
| Lemma 4.1 (`main.tex:514–516`, `lem: construct A by B`) | `construct_query_access_from_sampling`, `QuantumOracleCircuit.exists_subst_sim` | `SamplingUpperBound` |
| Theorem 4.2 (`main.tex:539–541`, `thm: upper bound of Oracle B`) | `sampling_access_upper_bound` | `SamplingUpperBound` |
| Lemma 4.3 (`main.tex:554–556`, `chen2025listlemma`) | `uniformity_testing_lower_bound`, `uniformity_testing_cube_root_lower_bound`, `uniformity_testing_quarter_lower_bound` | `SamplingLowerBound`, `UniformityCubeRootLowerBound`, `SampleToQueryLifting` |
| Theorem 4.4 (`main.tex:560–562`, `thm: lower bound of Oracle B`) | `sampling_access_lower_bound`, `sampling_access_cube_root_lower_bound`, `sampling_access_quarter_lower_bound` | `SamplingLowerBound`, `CubeRootLowerBound` |
| Joint non-degenerate witnesses | `witness_query_tester_bounds`, `witness_sampling_tester_bounds`, `witness_oracles_and_similar_means` | `Witnesses` |

## Module Overview

- `UnitaryGadgets`, `QuantumOracle`, `CircuitCombinators`: finite-dimensional quantum unitary
  building blocks, oracle access predicates, coherent query circuits, sequential/padding
  combinators, and hybrid operator-norm continuity.
- `SimilarMeans`: $\ell_1$ distance, distribution means, convex-optimization characterization of
  extremal feasible means, and interval-separation lemma.
- `PhaseEstimation`, `AmplitudeEstimation`, `AmplitudeAmplification`: inverse QFT phase estimation,
  median-boosted amplitude estimation, and exact deterministic amplitude amplification.
- `CayleyOperator`, `CayleyMeanEstimation`, `GroverSampler`, `QuantileSearch`, `MeanEstimation`:
  full self-contained proof of Kothari–O'Donnell quantum mean estimation (`Lemma 2.5`).
- `QFME`, `QueryUpperBound`: $\ell_1$ quantum feasible mean estimation (`Theorem 3.1`) and dyadic
  bucketed testing in the query access model (`Theorem 3.2`).
- `QueryLowerBound`: Belovs' Hellinger lower bound (`Lemma 3.3`) and the $\Omega(1/\epsilon)$
  query-access lower bound (`Theorem 3.4`).
- `SamplingUpperBound`: coherent `OracleSim` circuit compilation, deterministic $O(\sqrt{m})$
  simulation of $O_A$ from $O_B$ (`Lemma 4.1`), and the $\tilde{O}(\sqrt{m}/\epsilon)$ sampling
  upper bound (`Theorem 4.2`).
- `DensityMatrixExponentiation`, `SampleToQueryLifting`: controlled density-matrix exponentiation,
  phase-randomized Householder purified oracles, finite-Fourier dephasing, and the
  $\Omega(n^{1/4}/\epsilon)$ uniformity lower bound.
- `CompressedOracleCore`, `CompressedOracleOperators`, `CompressedOracleLeak`,
  `CompressedOracleCoupling`, `CompressedOracle`, `CubeRootLowerBoundCore`,
  `UniformityCubeRootLowerBound`, `CubeRootLowerBound`: Zhandry's compressed-oracle coupling and
  the $\Omega(n^{1/3})$ / $\Omega(m^{1/3})$ cube-root lower bounds.
- `SamplingLowerBound`, `Witnesses`: combined Lemma 4.3, quarter-power and combined Theorem 4.4,
  and unconditional non-degenerate finite witnesses.

## Formalization Notes

Every theorem statement in `arXiv:2608.00741` holds as stated (with explicit constant factors in
place of asymptotic notation), and all proofs are formalized cleanly in Lean. In three places, an
intermediate constant or auxiliary construction in the source proof requires a minor adjustment;
in each case we both record a compiling witness for the literal source construction and formalize
the repaired proof of the full theorem:

1. **QME tolerance scaling in Algorithm 1 / Theorem 3.1 (`main.tex:310, 386`)**:
   In Algorithm 1 Step 12, `QME` is invoked on the clipped variable $Y$ with literal accuracy
   parameter $\beta$. On $D = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_n$ ($n \ge 1$,
   $\beta \in (0, 1)$), the mean shift satisfies $\mu(Y) - \mu(D) = \beta n / 8$, whereas
   $\sigma(Y) \cdot \beta = \frac{n}{2}(1 - \beta/4)\beta > \beta n / 8$, so calling `QME` with
   unscaled accuracy $\beta$ does not by itself force $\mu(D) \le e$. Scaling the `QME` accuracy
   parameter by a constant factor ($\beta / 32$) preserves the $O(\log(1/\delta)/\beta)$ query
   complexity and yields both inequalities of `l1_quantum_feasible_mean_estimation`.
   Compiling witness: `Papers.arxiv_2608_00741.l1qfme_literal_beta_counterexample` (`QFME.lean`).

2. **Two-distribution separation in the proof of Theorem 3.4 (`main.tex:493–498`)**:
   The proof constructs $D_1 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_n$,
   $D_2 = (\frac{1}{2} + \epsilon)\delta_0 + (\frac{1}{2} - \epsilon)\delta_n$, and
   $D_3 = (\frac{1}{2} - \gamma)\delta_0 + (\frac{1}{2} + \gamma)\delta_n$, asserting that
   $(D_2, D_3)$ is $2\epsilon$-far from $\gamma$-similar means. Since
   $\|D_2 - D_1\|_1 = 2\epsilon$ and $(D_1, D_3)$ has $\gamma$-similar means, the average
   $\ell_1$ distance of $(D_2, D_3)$ to $\gamma$-similar means is at most
   $\frac{1}{2}(2\epsilon + 0) = \epsilon$, which does not strictly exceed $\epsilon$.
   Using a $2\epsilon$ shift on the first half of the $m$ coordinates (with $D_1$ placed at
   mean $\frac{1 - \gamma}{2} n$ and $D_3$ at mean $\frac{1 + \gamma}{2} n$, for
   $0 < \epsilon \le (1 - \gamma)/8$) makes the collection strictly $\epsilon$-far from
   $\gamma$-similar means while preserving $d_H(D_1, D_2) = O(\epsilon / \sqrt{1 - \gamma})$,
   yielding `query_access_lower_bound` and `query_access_lower_bound_uniform`.
   Compiling witness: `Papers.arxiv_2608_00741.source_query_lower_bound_pair_not_far`
   (`QueryLowerBound.lean`).

3. **Hard-instance construction in the proof of Theorem 4.4 (`main.tex:567–568`)**:
   The proof defines $\mathcal{D}' = (D'_1, \dots, D'_m)$ with identical marginals
   $D'_i(0) = \frac{1+\epsilon}{2}$, $D'_i(n) = \frac{1-\epsilon}{2}$ for all $i \in [m]$ and
   treats $\mathcal{D}'$ as $\epsilon$-far from $\gamma$-similar means. Because every component
   of $\mathcal{D}'$ shares the same mean $\frac{1 - \epsilon}{2} n$, $\mathcal{D}'$ itself has
   $\gamma$-similar means (distance $0$ from the property). Theorem 4.4 is nevertheless true as
   stated (with the natural $(1 - \gamma)$ factor on the $m^{1/4}/\epsilon$ term and
   $0 < \epsilon \le (1 - \gamma)/5$): we prove the $\Omega(m^{1/3})$ term via compressed-oracle
   indistinguishability (`sampling_access_cube_root_lower_bound`) on balanced extreme collections
   and the $\Omega((1 - \gamma) m^{1/4}/\epsilon)$ term via sample-to-query lifting on paired
   Paninski perturbations with opposing mean shifts (`sampling_access_quarter_lower_bound`),
   combining them into `sampling_access_lower_bound`.
   Compiling witness: `Papers.arxiv_2608_00741.source_sampling_lower_bound_D'_has_similar_means`
   (`SamplingLowerBound.lean`).
