# On couplings for kinetic Langevin diffusions (`arXiv:2605.31088`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven,
*On couplings for kinetic Langevin diffusions* (`arXiv:2605.31088`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven, *On couplings for kinetic Langevin diffusions*, `arXiv:2605.31088` (compiled LaTeX source `Paper_BouRabeeCoxSchieven.tex`).

### 1. Theorem 4.3 — Missing non-coincidence hypothesis $z \neq \tilde{z}$

- **Location**: Section 4, Theorem 4.3 (continuous-time Markovian coupling suboptimality, `Paper_BouRabeeCoxSchieven.tex`, lines 1921–1933).
- **Published statement**: The second sentence asserts that *"for all choices of $\Delta x, \Delta v \in \mathbb{R}^d$ and for every Markovian coupling $\mu$ of $(Z_t, \tilde{Z}_t)_{t \ge 0}$ there exists constants $t_\mu, c_\mu > 0$ such that for all $t \ge t_\mu$ one has $\mu(Z_t \neq \tilde{Z}_t) \ge c_\mu \min(t^{-1/2}, e^{\lambda_+ t})$."*
- **Mathematical issue**: When $\Delta x = 0$ and $\Delta v = 0$ (i.e., $z = \tilde{z}$), the synchronous coupling $(Z_t, Z_t)_{t \ge 0}$ is a continuous-time Markovian coupling satisfying the now-equals-forever property with $\mu(Z_t \neq \tilde{Z}_t) = 0$ for all $t \ge 0$, contradicting the strictly positive lower bound $c_\mu \min(t^{-1/2}, e^{\lambda_+ t}) > 0$.
- **Formalized counterexample**: `Papers.arxiv_2605_31088.counterexample_theorem_4_3_same_initial` in `Papers/arxiv-2605.31088/MarkovianSuboptimalityContinuous.lean`.
- **Formalization**: Require $z \neq \tilde{z}$ (equivalently $(\Delta x, \Delta v) \neq (0, 0)$). Under this hypothesis, both the asymptotic lower bound and the all-time bound under the now-equals-forever property hold as proved in `Papers.arxiv_2605_31088.theorem_4_3_lower_bound`.

### 2. Theorem 4.5 — Missing non-coincidence hypothesis $z \neq \tilde{z}$

- **Location**: Section 4, Theorem 4.5 (discrete-time Markovian coupling suboptimality, `Paper_BouRabeeCoxSchieven.tex`, lines 1946–1965).
- **Published statement**: The second sentence asserts that *"for all choices of $\Delta x, \Delta v \in \mathbb{R}^d$, every $h > 0$ and every Markovian coupling $\mu_h$ of $(Z_k^h, \tilde{Z}_k^h)_{k \in \mathbb{N}}$ there exist constants $k_{\mu_h} \in \mathbb{N}$, $c_{\mu_h} > 0$ and $c > 0$ (with $c$ independent of $\mu_h$) such that for all $k \ge k_{\mu_h}$ one has $\mu_h(Z_k^h \neq \tilde{Z}_k^h) \ge c \min(c_{\mu_h}(hk + 1)^{-1/2}, c_{\mu_h} e^{\lambda_+ hk}, h^{-1} e^{\lambda_- hk})$."*
- **Mathematical issue**: When $\Delta x = 0$ and $\Delta v = 0$ ($z = \tilde{z}$), the synchronous discrete-time coupling $(Z_k^h, Z_k^h)_{k \in \mathbb{N}}$ is a discrete-time Markovian coupling satisfying the now-equals-forever property with $\mu_h(Z_k^h \neq \tilde{Z}_k^h) = 0$ for every $k \in \mathbb{N}$, contradicting the strictly positive right-hand side.
- **Formalized counterexample**: `Papers.arxiv_2605_31088.counterexample_theorem_4_5_same_initial` in `Papers/arxiv-2605.31088/MarkovianSuboptimality.lean`.
- **Formalization**: Require $z \neq \tilde{z}$, proved in `Papers.arxiv_2605_31088.theorem_4_5_lower_bound`.

### 3. Example 5.11 — Off-by-one covariance index and denominator in contracting-drift bound

- **Location**: Section 5.3, Example 5.11 (`Paper_BouRabeeCoxSchieven.tex`, lines 2727–2753).
- **Published statement**: For a homogeneous linear Markov chain $Z_{k+1} = A Z_k + B \xi_{k+1}$ with $B B^T = \sigma^2 I_d$ and $\|A\| \le \alpha < 1$, the text writes the $n$-step covariance as $\Sigma_n = \sigma^2 \sum_{k=1}^n A^k (A^T)^k$ and deduces
  $$\mathbb{P}(Z_n \neq \tilde{Z}_n) \le 2\Phi\!\left(\frac{\sqrt{1 - \alpha^{2n}}\,|\Sigma_n^{-1/2} A^n \Delta z|}{2\sqrt{\alpha^{-2} - 1}}\right) - 1,$$
  concluding that for small $|\Sigma_n^{-1/2} A^n \Delta z|$ the meeting-failure probability differs from the TV distance by a factor of at most $1/\sqrt{\alpha^{-2} - 1}$.
- **Mathematical issue**: Unrolling the recursion $Z_n = A^n z + \sum_{k=0}^{n-1} A^k B \xi_{n-k}$ shows that the true $n$-step covariance is $\Sigma_n = \sigma^2 \sum_{k=0}^{n-1} A^k (A^T)^k$ (starting at $k = 0$, not $k = 1$). Using the shifted index underestimates the operator-norm bound by a factor of $\alpha^2$, making the printed inequality strictly false. Specifically, at $d = 1$, $n = 1$, $A = \frac{1}{2}$, $B = 1$ ($\sigma = 1$), $\alpha = \frac{1}{2}$, and $\Delta z = 1$, the actual covariance is $\Sigma_1 = 1$ and $\mathbb{P}(Z_1 \neq \tilde{Z}_1) = 2\Phi(1/4) - 1$, whereas the printed upper bound evaluates to $2\Phi(1/8) - 1 < 2\Phi(1/4) - 1$.
- **Formalized counterexample**: `Papers.arxiv_2605_31088.counterexample_example511_paper_bound` in `Papers/arxiv-2605.31088/IteratedOneShotExamples.lean`.
- **Formalization**: Using the correct $n$-step covariance $\Sigma_n = \sigma^2 \sum_{k=0}^{n-1} A^k (A^T)^k$ gives $\|\Sigma_n\| \le \sigma^2 \frac{1 - \alpha^{2n}}{1 - \alpha^2}$ and the valid upper bound
  $$\mathbb{P}(Z_n \neq \tilde{Z}_n) \le 2\Phi\!\left(\frac{\sqrt{1 - \alpha^{2n}}\,|\Sigma_n^{-1/2} A^n \Delta z|}{2\sqrt{1 - \alpha^2}}\right) - 1,$$
  with the small-argument ratio relative to the TV distance bounded by $1/\sqrt{1 - \alpha^2}$, proved in `Papers.arxiv_2605_31088.example511_contracting_bound_repaired` (`Papers/arxiv-2605.31088/IteratedOneShotExamples.lean`).

## Source & Attribution

- **Title**: *On couplings for kinetic Langevin diffusions*
- **Author(s)**: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven
- **Copyright**: Copyright © 2026 Nawaf Bou-Rabee, Sonja Cox, Roy Schieven (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.31088v1 (`arXiv:2605.31088v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, mathematical example, and
  mathematical remark (Remarks 3.17, 3.18, 5.7, and 5.8) from Sections 1–5 and Appendices A–D of
  `Paper_BouRabeeCoxSchieven.tex` (`arXiv:2605.31088`) is formalized inside
  `namespace Papers.arxiv_2605_31088`. (Informal prose discussion remarks — Remarks 3.4, 3.5,
  3.13, 3.19, 3.20, 3.23, 3.24, 4.2, 4.6, 4.11, and 5.2 — and the illustrative plot in Figure 1
  are explanatory commentary rather than formal theorems.)
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Three formalization notes in the compiled preprint (missing $z \neq \tilde{z}$ hypotheses
  in the second sentences of Theorems 4.3 and 4.5, and an off-by-one covariance sum in Example 5.11)
  are documented in `## Formalization Notes` together with formalized counterexamples
  and sharp amended theorems.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Preliminaries.lean` | Section 2, Lemma 3.22 | `PhaseSpace`, `NoiseSpace`, `dTV`, `dTV_multivariateGaussian_eq`, `no_coincidental_coalescence` |
| `DiffeoBounds.lean` | Appendix A (Lemma A.1), Gaussian diffeomorphism TV & KL bounds | `auxiliary_exp_bound_1`–`auxiliary_exp_bound_6`, `dTV_stdGaussian_map_diffeo_le`, `dTV_stdGaussian_map_unitLowerTriangular_le`, `klDiv_stdGaussian_map_unitLowerTriangular_eq` |
| `OBABOScheme.lean` | Section 3.1, Lemma 3.1, Definition 3.6, Lemmas 3.7–3.8 | `obaboStep`, `obaboMultiStep`, `obaboLaw`, `obaboKernel`, `obaboStep_diffeo`, `obaboLaw_eq_obaboKernel_pow`, `IsCoalescenceMap`, `dTV_obaboLaw_le_of_isCoalescenceMap`, `dTV_obaboLaw_le_of_diffeo_coalescenceMap` |
| `CoalescenceMaps.lean` | Section 3.2, Lemma/Definition 3.9, Lemmas 3.10–3.11, Corollary 3.12, Remark 3.17 | `trajectoryCoalescenceMap`, `trajectoryCoalescenceMap_diffeo`, `dTV_obaboLaw_le_trajectoryCoalescenceMap`, `dTV_obaboLaw_le_trajectoryCoalescenceMap_lintegral`, `klDiv_obaboLaw_le_trajectoryCoalescenceMap` |
| `OptimizedControl.lean` | Appendix B (Lemma B.1), minimum-energy OBABO control | `linearControlGramian`, `obaboCovMatrix`, `obaboAlpha`, `obaboBeta`, `optimizedTrajectory` |
| `OptimizedTrajectory.lean` | Appendix C (Proposition C.1), Lemmas 3.14–3.16, Theorem 3.2, Corollary 3.3, Theorem 1.1, Remarks 3.17–3.18 | `opNorm_obaboCovMatrix_inv_sqrt_mul_pow_le`, `dTV_obaboLaw_le`, `klDiv_obaboLaw_le`, `dTV_obaboMeasureLaw_le_wasserstein`, `dTV_obaboMeasureLaw_le_wasserstein_toReal`, `dTV_obaboLaw_le_chakMonmarche`, `dTV_obaboLaw_zero_eq_coalescence` |
| `NonMarkovianCoupling.lean` | Section 3.4, Proposition 3.21, canonical realization | `rejectionCoupledNoise`, `proposition_rejectionCoupling_marginals_and_optimal`, `proposition_optimizedRejectionCoupling`, `exists_nonMarkovianOBABOCoupling` |
| `KineticLangevinSDE/TransitionSemigroup.lean` | Section 4 (drift matrix $A$, eigenvalues $\lambda_\pm$, $e^{tA}$, covariance $\Sigma_t$) | `kineticTransitionMatrix`, `kineticCovMatrix`, `lambdaPlus`, `lambdaMinus`, `exists_kineticCovPosVar_div_le_sq` |
| `KineticLangevinSDE/StrongSolutionAndLaw.lean` | Section 4 (canonical Wiener space, linear Itô SDE solution, Gaussian marginal law) | `kineticLangevinSol`, `isLinearItoSDESolution_kineticLangevinSol`, `hasLaw_kineticLangevinSol_eval`, `hasLaw_kineticLangevin_eval` |
| `KineticLangevinSDE/PathLaw.lean` | Section 4 (path laws, step kernel, Lemma 4.7, TV upper bounds) | `kineticLangevinPathLaw`, `kineticLangevinStepKernel`, `kineticCovMatrix_inv_sqrt_opNorm_antitone`, `dTV_kineticLangevin_le`, `dTV_kineticLangevin_disc_le` |
| `KineticLangevinSDE/QProcess.lean` | Section 4 ($Q_t$ projection, OU law, synchronous $Q$ dynamics) | `qProjMatrix`, `qProcess`, `dTV_qProcess_eq_of_pos`, `dTV_qProcess_eq_of_zero`, `pos_sub_eq_of_qProcess_eq`, `exists_kineticLangevin_nonvacuity_witness` |
| `MarkovianSuboptimalityContinuous.lean` | Section 4, Definition 4.1, Lemma 4.8, Theorem 4.3 | `IsContinuousMarkovianCoupling`, `ContinuousNowEqualsForever`, `continuous_markovian_coupling_lower_bound_pos`, `continuous_markovian_coupling_lower_bound_zero`, `theorem_4_3_upper_bound`, `theorem_4_3_lower_bound`, `counterexample_theorem_4_3_same_initial` |
| `MarkovianSuboptimality.lean` | Section 4, Definition 4.4, Lemmas 4.9–4.10, Theorems 4.5 and 1.2 | `IsDiscreteMarkovianCoupling`, `DiscreteNowEqualsForever`, `discrete_markovian_coupling_lower_bound_nonzero_q_zero`, `discrete_markovian_coupling_lower_bound_zero_q`, `theorem_4_5_upper_bound`, `theorem_4_5_lower_bound`, `theorem_4_5_liminf`, `theorem_1_2`, `counterexample_theorem_4_5_same_initial` |
| `IteratedOneShot.lean` | Section 5.1 (reflection coupling, iterated one-shot coupling, sticky property) | `reflectionCouplingPair`, `iteratedOneShotPair`, `iteratedOneShotPair_now_equals_forever`, `iteratedOneShotPair_ne_prob_succ` |
| `IteratedOneShotExact.lean` | Section 5.2, Lemmas 5.3–5.5, Theorem 5.1 | `durmusMoulines_integral`, `iteratedOneShotPair_ne_prob_eq`, `iteratedOneShotPair_ne_prob_eq_const` |
| `IteratedOneShotExamples.lean` | Appendix D, Section 5.3, Examples 5.6, 5.9–5.12, Remarks 5.7–5.8 | `example56_homogeneous_optimality`, `mul_cov_mul_transpose_eq_iff_orthogonal`, `remark58_inhomogeneous_optimality`, `example59_inhomogeneous_scaling`, `example510_ou_exact`, `counterexample_example511_paper_bound`, `example511_contracting_bound_repaired`, `example512_free_kinetic_lambdaMinus_lower`, `example512_free_kinetic_lambdaPlus_lower` |
