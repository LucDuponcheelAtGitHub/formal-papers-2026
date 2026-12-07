# The Contact Temperature of Arbitrary Quantum States (`arXiv:2606.31969v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Alain Joye and Marco Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized pillars and no open-conjecture hypotheses. All formalization statements reuse canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with concrete counterexamples and sharp repairs for four source statement/display discrepancies documented under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The contact temperature of arbitrary quantum states*
- **Author(s)**: Alain Joye, Marco Merkli
- **Copyright**: Copyright © 2026 Alain Joye, Marco Merkli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31969 (`arXiv:2606.31969v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Axiom footprint**: Strictly **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across the root module [`Papers/arxiv_2606_31969.lean`](Papers/arxiv_2606_31969/), all 19 paper modules, and all imported `PaperLib` prerequisites.
- **Paper coverage**: Formalizes Sections 2–5 and Appendices A.1–A.2 of the source preprint, including:
  - Unbounded thermometer bath $H_{\mathrm{B}}$, commensurate spectrum `(S)`, uniform `(G)` and Haar-random `(R)` thermal processes, energy conservation $Q_{\mathrm{A}} + Q_{\mathrm{B}} = 0$, and Theorem 1 (Section 2, Appendix A.1).
  - $K$-level truncated thermometer Gibbs state $\tau_{\beta,K}$, closed-form finite-$K$ transition matrix $G_K(\beta)$, infinite-level limit Theorem 4 (Section 3.2), and extended heat flow $\bar Q_{\mathrm{A}}(\beta)$ across $\mathbb{R}$.
  - Theorems 2–3 (Section 3): global existence/uniqueness, sign equivalences, continuity, real analyticity via the implicit function theorem, constant-contact-temperature $(d - 2)$-dimensional simplex fibers, passivity characterization and Corollary 1 (Section 3.1), qubit/qutrit comparison with effective temperature $\beta^*$ (Eq. (23)), and qutrit non-differentiability/non-analyticity sharpness across $\bar Q_{\mathrm{A}}(0) = 0$.
  - Proposition 1 (Section 4) and Lemma 5 (Appendix A.2): entrywise positivity, detailed-balance congruence $\Gamma = T P T^{\mathsf{T}}$, positive spectrum in $(0, 1]$, and Section 4 Remarks (i)–(iv).
  - General reduced thermal quantum channels ($\dim \mathcal{H} < \infty$, $\dim \mathcal{H}_{\mathrm{R}} \le \infty$), Bohr diagonal/off-diagonal block reduction (Lemma 1), Perron–Frobenius spectral gap (Lemma 2 and Corollary 2), homogeneity and detailed balance (Lemma 3), free-energy monotonicity and Landauer's bound (Lemma 4), entropy growth and the Section 5.1 monotonicity remark, Theorem 5, exponential convergence to $\gamma_\beta$, and matrix-IFT convergence $\beta_{\mathrm{c}}(\rho^{(k)}) \to \beta$ (Section 5.1).
- **Source statement clarifications**: Four minor statement/display discrepancies in `arXiv:2606.31969v1` (Theorem 2(i) domain on $\mathcal{S}$ vs $\mathcal{S}_+$, Corollary 1 maximally mixed passive state $\beta_{\mathrm{c}} = 0$, Section 3.2 Example (1) Eq. (22) duplicated denominator, and Appendix A.2 Eq. (108) omitted $+ 1$) are paired with canonical-carrier counterexamples and sharp repaired statements in [`Errata.lean`](Papers/arxiv_2606_31969/Errata.lean) and detailed under [Formalization Notes](#formalization-notes).
- **Source figures**: `Figure.pdf` (Figure 1) illustrates the three qualitative monotonicity regimes of $Q_{\mathrm{A}}(\beta)$ in Theorems 2 and 3; `barQ_plot.png` (Figure 2) is a numerical plot of $\bar Q_{\mathrm{A}}(\beta)$ on the parameterized three-level family in Eq. (27).

## Module Map

### Supporting `PaperLib` Modules

| Module | Mathematical Role |
| :--- | :--- |
| [`PaperLib/Analysis/Calculus/AnalyticImplicit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/AnalyticImplicit.lean) | Real and complex Banach-space analytic implicit function theorem, local uniqueness, and regularity upgrade |
| [`PaperLib/InformationTheory/Quantum/PositiveMaps.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Quantum/PositiveMaps.lean) | Positive, trace-preserving, and unital matrix maps, Hilbert–Schmidt adjoint, Russo–Dye bound, complex matrix powers |
| [`PaperLib/InformationTheory/Quantum/PositiveDataProcessing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Quantum/PositiveDataProcessing.lean) | Müller–Hermes–Reeb sandwiched Rényi and Umegaki relative-entropy data processing inequality, free-energy monotonicity, Landauer bound |
| [`PaperLib/InformationTheory/UnitaryDesign/HaarSecondMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/UnitaryDesign/HaarSecondMoment.lean) | Second-moment Haar unitary orthogonality, transition-probability expectation, and unitary 1-design expectations |

### Paper Formalization Modules (`Papers/arxiv_2606_31969/`)

| Module | Source Coverage & Principal Declarations |
| :--- | :--- |
| [`../arxiv_2606_31969.lean`](Papers/arxiv_2606_31969/) | Root export importing all 19 modules in `Papers.arxiv_2606_31969` |
| [`Basic.lean`](Papers/arxiv_2606_31969/Basic.lean) | Sec. 2.1–2.2: `CanonicalSystemSpace`, `systemGibbs`, `ThermometerSpace`, `IsCommensurateSpectrum`, `bathHamiltonian`, `bathGibbsOp` |
| [`JointThermalModel.lean`](Papers/arxiv_2606_31969/JointThermalModel.lean) | Sec. 2.3–2.4: `IsCommensurateSpectrum.nat_le_of_pos`, `JointSpace`, `jointHamiltonian`, `jointProductState`, `IsThermalProcess`, `energyFlowA`, `energyFlowA_add_energyFlowB` |
| [`JointShellProcess.lean`](Papers/arxiv_2606_31969/JointShellProcess.lean) | Sec. 2.4 & 4: `ShellIdx`, `unitaryOfShellUnitaries`, `IsUniformThermalProcess`, `infiniteHaarShellMeasure`, `thermometerChannel`, `thermometerStochasticMatrix`, Haar expectations |
| [`TruncatedGibbs.lean`](Papers/arxiv_2606_31969/TruncatedGibbs.lean) | Sec. 3.2 & App. A.2: basis operator calculus `matrixToCLM`, `truncatedBathHamiltonian`, `truncatedPartition`, `truncatedBathGibbs` |
| [`TruncatedThermometer.lean`](Papers/arxiv_2606_31969/TruncatedThermometer.lean) | Sec. 3.2 & App. A.2: `truncatedJointHamiltonian`, `TruncatedShellIdx`, `IsUniformTruncatedThermalProcess`, `haarShellMeasure`, `truncatedHeatFlow` |
| [`TruncatedTransition.lean`](Papers/arxiv_2606_31969/TruncatedTransition.lean) | App. A.2: `truncatedTransitionMatrix`, shell degeneracy profile, exact finite-$K$ transition formulas at $\beta \neq 0$ and repaired $\beta = 0$ (Eq. (108)) |
| [`HeatFlowAnalytic.lean`](Papers/arxiv_2606_31969/HeatFlowAnalytic.lean) | Sec. 3.2 & App. A.2: `upperTransitionMatrix`, `lowerTransitionMatrix`, `upperHeatFlow`, `lowerHeatFlow`, `extendedHeatFlow`, entire analyticity and reversal symmetry |
| [`InfiniteLevelLimit.lean`](Papers/arxiv_2606_31969/InfiniteLevelLimit.lean) | Sec. 3.2 & App. A.2: Theorem 4 (`tendsto_truncatedTransitionMatrix`, `tendsto_truncatedHeatFlow_of_uniform`, `tendsto_haarExpectation_truncatedHeatFlow`) |
| [`HeatFlowMonotonicity.lean`](Papers/arxiv_2606_31969/HeatFlowMonotonicity.lean) | Sec. 3: extreme eigenstates (Eq. (11)), `iteratedDeriv_upperHeatFlow`, alternating derivative signs, strict decrease, convexity/concavity, asymptotics |
| [`TheoremOne.lean`](Papers/arxiv_2606_31969/TheoremOne.lean) | Sec. 2.4 & App. A.1: Theorem 1 (`energyFlowA_eq_upperHeatFlow_of_uniform`, `tendsto_energyFlowA_nhdsWithin_zero_of_uniform`), Remarks (i)–(iv), derivative matching at $\beta = 0$ |
| [`TransitionSpectrum.lean`](Papers/arxiv_2606_31969/TransitionSpectrum.lean) | Sec. 4: Proposition 1 (`upperGamma`, `posDef_upperGamma`, `detailed_balance_upperTransitionMatrix`, `mem_Ioc_zero_one_of_mem_spectrum_upperTransitionMatrix`) |
| [`TransitionAsymptotics.lean`](Papers/arxiv_2606_31969/TransitionAsymptotics.lean) | Sec. 4 Remarks (i)–(iv) & App. A.2 (Lemma 5): complex analyticity, `upperTransitionMatrixInfty`, negative-$\beta$ sign-change, `mem_Ioc_zero_one_of_mem_spectrum_lowerTransitionMatrix` |
| [`ContactTemperature.lean`](Papers/arxiv_2606_31969/ContactTemperature.lean) | Sec. 3 & 5.1: `openSimplex`, `positiveFlowSimplex`, `contactTemperature`, Theorems 2–3, `analyticOnNhd_contactTemperature_nonzeroFlow`, constant-temperature $(d - 2)$-fibers, matrix IFT |
| [`ContactExamples.lean`](Papers/arxiv_2606_31969/ContactExamples.lean) | Sec. 3.1: `IsPassiveState`, `isPassiveState_iff`, sharp Corollary 1 (`corollary_passive_stateContactTemperature`), active-state examples |
| [`EffectiveTemperature.lean`](Papers/arxiv_2606_31969/EffectiveTemperature.lean) | Sec. 3.2: `effectiveTemperature` (Eq. (23)), `relativeEntropy_effectiveTemperature_le`, qubit/qutrit Examples (1)–(2), Eq. (31) asymptotics, qutrit $\bar Q_{\mathrm{A}}(0) = 0$ non-analyticity witness |
| [`StochasticChannel.lean`](Papers/arxiv_2606_31969/StochasticChannel.lean) | Sec. 5: general bipartite `reducedThermalChannel` ($\dim \mathcal{H}_{\mathrm{R}} \le \infty$), CPTP, `diagSubspace`/`offDiagSubspace` reduction (Lemma 1), `channelStochasticMatrix` |
| [`ThermalFreeEnergy.lean`](Papers/arxiv_2606_31969/ThermalFreeEnergy.lean) | Sec. 5: `dualThermalChannel`, Hilbert–Schmidt intertwining, Perron–Frobenius spectral gap (Lemma 2, Corollary 2), `IsHomogeneousChannel` (Lemma 3), `freeEnergy`, Landauer bound (Lemma 4) |
| [`ThermalChannels.lean`](Papers/arxiv_2606_31969/ThermalChannels.lean) | Sec. 5.1: thermometer-channel bridge, entropy growth and monotonicity remark, Theorem 5, exponential convergence to $\gamma_\beta$, `tendsto_stateContactTemperature_iterate_thermometerChannel` |
| [`Errata.lean`](Papers/arxiv_2606_31969/Errata.lean) | Concrete canonical-carrier counterexamples and sharp repaired theorems for all four source discrepancies |

## Formalization Notes

All items below concern compiled statements and displays in Alain Joye and Marco Merkli, *The contact temperature of arbitrary quantum states* (`arXiv:2606.31969v1`). Each item is paired with a concrete canonical-carrier counterexample and a sharp repaired theorem verified in [`Errata.lean`](Papers/arxiv_2606_31969/Errata.lean) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Positive-temperature open-simplex domain in Theorem 2(i) (Section 3.1)

- **Compiled source text**: Theorem 2(i) (Section 3.1) states that $\beta_{\mathrm{c}}$ is real analytic on the entire open simplex $\mathcal{S} = \{(p_1, \dots, p_d) \in (0, \infty)^d \mid \sum_{j=1}^d p_j = 1\}$, and its proof states that every $\mathbf{p} \in (0, 1)^d$ admits a unique positive root $\beta(\mathbf{p}) > 0$ of $Q_{\mathrm{A}}(\mathbf{p}, \beta) = 0$.
- **Clarification**: States in $\mathcal{S}$ with $Q_{\mathrm{A}}^+(p, 0) \le 0$ lie inside $(0, 1)^d$ and $\mathcal{S}$ yet have no positive root of $Q_{\mathrm{A}}^+(p, \beta) = 0$; rather, $\beta_{\mathrm{c}}(p) \le 0$ (and $\beta_{\mathrm{c}}$ is generically non-differentiable across $\bar Q_{\mathrm{A}}(p, 0) = 0$ for $d \ge 3$, as explicitly isolated by the hypothesis $\bar Q_{\mathrm{A}}(0) \neq 0$ in Theorem 3(1)).
- **Verified counterexample (`Errata.lean`)**: For $d = 2$, $\varepsilon = (0, 1)$ (`Papers.arxiv_2606_31969.qubitErratumEnergies`), and $\rho = \mathrm{diag}(1/4, 3/4)$ (`Papers.arxiv_2606_31969.qubitErratumState`), `Papers.arxiv_2606_31969.population_qubitErratumState_mem_openSimplex` establishes $p \in \mathrm{openSimplex}\, 2$, `Papers.arxiv_2606_31969.upperHeatFlow_qubitErratumState_zero` and `Papers.arxiv_2606_31969.upperHeatFlow_qubitErratumState_neg_on_pos` give $Q_{\mathrm{A}}^+(0) = -1/4 < 0$ and $Q_{\mathrm{A}}^+(\beta) < -1/4$ for all $\beta > 0$, `Papers.arxiv_2606_31969.not_exists_pos_upperHeatFlow_qubitErratumState` rules out a positive root on $(0, \infty)$, and `Papers.arxiv_2606_31969.stateContactTemperature_qubitErratumState` computes $\beta_{\mathrm{c}}(\rho) = -\ln 3 < 0$.
- **Sharp repair (`Errata.lean`, `ContactTemperature.lean`, `EffectiveTemperature.lean`)**: Restricting to the open positive-flow region `positiveFlowSimplex ε` ($\{p \in \mathcal{S} \mid Q_{\mathrm{A}}^+(p, 0) > 0\}$) yields unique positive roots and real analyticity (`Papers.arxiv_2606_31969.theorem2i_sharp_positiveFlowSimplex_repair`, `Papers.arxiv_2606_31969.analyticOnNhd_contactTemperature_comp_simplexChart_posFlow`), while `upperRoot ε` extends real-analytically across $(0, \infty)^d$ (`Papers.arxiv_2606_31969.analyticOnNhd_upperRoot_posOrthant`). Sharpness at $\bar Q_{\mathrm{A}}(0) = 0$ is verified by `Papers.arxiv_2606_31969.not_differentiableAt_contactTemperature_sharp` and `Papers.arxiv_2606_31969.not_analyticAt_contactTemperature_sharp`.

### 2. Boundary case in Corollary 1 for passive states (Section 3.1)

- **Compiled source text**: Corollary 1 (Section 3.1) states that $\beta_{\mathrm{c}} > 0$ for every passive state other than the ground state $|\psi_1\rangle\langle\psi_1|$.
- **Clarification**: For $d \ge 2$, the maximally mixed state $\rho = \frac{1}{d} I_d$ is passive and distinct from $|\psi_1\rangle\langle\psi_1|$, yet $Q_{\mathrm{A}}(0) = 0$ and hence $\beta_{\mathrm{c}}(\rho) = 0$ (as noted in the adjacent qubit example in Section 3.1).
- **Verified counterexample (`Errata.lean`)**: For $d = 2$ and $\varepsilon = (0, 1)$, `Papers.arxiv_2606_31969.maximallyMixedQubit` ($\frac{1}{2} I_2$) satisfies `Papers.arxiv_2606_31969.isDensityMatrix_maximallyMixedQubit`, `Papers.arxiv_2606_31969.isPassiveState_maximallyMixedQubit`, and `Papers.arxiv_2606_31969.maximallyMixedQubit_ne_ground`, while `Papers.arxiv_2606_31969.stateContactTemperature_maximallyMixedQubit` proves $\beta_{\mathrm{c}}(\frac{1}{2} I_2) = 0$.
- **Sharp repair (`Errata.lean`, `ContactExamples.lean`)**: `Papers.arxiv_2606_31969.corollary1_sharp_repair` (`Papers.arxiv_2606_31969.corollary_passive_stateContactTemperature`) proves $\beta_{\mathrm{c}}(\rho) \ge 0$ for every passive state $\rho \neq |\psi_1\rangle\langle\psi_1|$, with strict inequality $\beta_{\mathrm{c}}(\rho) > 0 \iff \rho \neq \frac{1}{d} I_d$.

### 3. Duplicated denominator in Section 3.2 Example (1), Eq. (22)

- **Compiled source text**: Eq. (22) (Section 3.2, Example (1)) displays
  $$p_j = \frac{e^{-\beta \varepsilon_j}}{e^{-\beta \varepsilon_1} + e^{-\beta \varepsilon_1}} = \langle \psi_j^{\mathrm{A}} | \gamma_\beta \psi_j^{\mathrm{A}} \rangle, \quad j = 1, 2.$$
- **Clarification**: The second term in the denominator duplicates $e^{-\beta \varepsilon_1}$ instead of $e^{-\beta \varepsilon_2}$. (Note that the subsequent text accurately explains that $\bar Q_{\mathrm{A}}(\beta) = 0$ fixes only the energy-basis diagonal populations rather than off-diagonal coherences; see `Papers.arxiv_2606_31969.qubitCoherentState_ne_systemGibbs`.)
- **Verified counterexample (`Errata.lean`)**: `Papers.arxiv_2606_31969.displayedGibbsPopulation_ne_population_systemGibbs` proves that for any strictly increasing two-level spectrum and any $\beta \neq 0$, the displayed formula disagrees with `population (systemGibbs ε β) 0` and fails to sum to $1$, with concrete witness `Papers.arxiv_2606_31969.displayedGibbsPopulation_fin_two_witness` ($1/2 \neq (1 + e^{-1})^{-1}$ at $\varepsilon = (0, 1)$, $\beta = 1$).
- **Sharp repair (`Errata.lean`)**: `Papers.arxiv_2606_31969.repaired_gibbstemp_iff` establishes the exact equivalence $\bar Q_{\mathrm{A}}(\beta) = 0 \iff \forall j \in \{0, 1\},\, p_j(\rho) = e^{-\beta\varepsilon_j} / (e^{-\beta\varepsilon_0} + e^{-\beta\varepsilon_1})$.

### 4. Omitted $+ 1$ plateau count at $\beta = 0$ in Appendix A.2, Eq. (108)

- **Compiled source text**: Eq. (108) (Appendix A.2) evaluates the plateau sum $\sum_{\ell_d \le \ell \le K} 1$ inside $[G_K(0)]_{jj'}$ as $(K - (\varepsilon_d - \varepsilon_1) N)/d$.
- **Clarification**: By the paper's own identity $\sum_{r \le \ell \le s} 1 = s - r + 1$ in Appendix A.2, $\sum_{\ell_d \le \ell \le K} 1 = K + 1 - \ell_d = K + 1 - (\varepsilon_d - \varepsilon_1) N$. Omitting $+ 1$ reduces every entry of $[G_K(0)]$ by $((K + 1) d)^{-1}$, making every column sum $1 - (K + 1)^{-1} \neq 1$.
- **Verified counterexample (`Errata.lean`)**: `Papers.arxiv_2606_31969.truncatedTransitionMatrix_zero_sub_displayedBetaZeroMatrix` proves the exact entrywise difference $((K + 1) d)^{-1}$, `Papers.arxiv_2606_31969.sum_col_displayedBetaZeroMatrix_ne_one` proves every column of `displayedBetaZeroMatrix` sums to $1 - (K + 1)^{-1} \neq 1$, and `Papers.arxiv_2606_31969.beta0_erratum_concrete_witness` gives an explicit $d = 2, N = 1, K = 2$ witness with column sums $2/3 \neq 1$.
- **Sharp repair (`Errata.lean`, `TruncatedTransition.lean`)**: `Papers.arxiv_2606_31969.truncatedTransitionMatrix_zero` restores the $+ 1$ term and `Papers.arxiv_2606_31969.sum_col_truncatedTransitionMatrix_zero_eq_one` proves that every column sums to $1$.
