# Deep Learning Estimation of the Spectral Density of Functional Time Series on Large Domains (`arXiv:2601.00284v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`, compiled source `spectral_NN.tex`).

## Source & Attribution

- **Title**: *Deep learning estimation of the spectral density of functional time series on large domains*
- **Author(s)**: Neda Mohammadi, Soham Sarkar, Piotr Kokoszka
- **Copyright**: Copyright © 2026 Neda Mohammadi, Soham Sarkar, Piotr Kokoszka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00284 (`arXiv:2601.00284v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical assumptions, definitions, intermediate lemmas, propositions, theorems, remarks, simulation covariance/process models, and the $O(G)$ estimator algorithm in `arXiv:2601.00284v1` (Sections 2–5 and Appendices A–C up to `\end{document}`) are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars:

- **Proof from first principles of Proposition 1**: The universal approximation theorem of Leshno, Lin, Pinkus, and Schocken (1993) for arbitrary continuous non-polynomial activations $\sigma : \mathbb{R} \to \mathbb{R}$ on any compact spatial domain $\mathcal{Q} \subseteq \mathbb{R}^d$ (`hasUniversalApprox_of_continuous_nonpoly`) is proved directly from standard Lean axioms via smooth mollification and Stone–Weierstrass / polynomial density.
- **Identified discrepancies & formal counterexamples**: Five minor statement or proof discrepancies discovered during formalization—on Proposition 1 (Proposition A.1) activation regularity, deep network depth indexing between Eqs. (3.1)–(3.2) and prose/Proposition A.1, literal equality in Eq. (3.8) (Theorem 2 / Theorem 3.2), the $(2\pi)^{-1}$ factor in Eq. (4.1), and the $(2\pi)^{-1}$ / Cauchy–Schwarz / Parseval constants in the Appendix C proof of Theorem 3 (Theorem 3.3)—are documented with exact repaired theorems (and machine-checked counterexamples for the four false literal claims) in [Formalization Notes](#formalization-notes).
- **Empirical / numerical boundaries**: The Monte Carlo error tables, GPU/CPU timing and memory benchmarks (Section 5 Tables 1–4 and Appendix D), and the 3D fMRI data analysis plot (Section 6, Figure 1 / `fMRI_data.pdf`) are empirical computational studies outside mathematical theorem proving; all underlying theoretical models (white noise, causal FAR(1), Brownian sheet, integrated Brownian sheet, Matérn kernels, exact FAR(1) transfer-function spectral densities, and the $O(G)$ cospectrum/quadspectrum algorithm) are formally verified.

## Module Map

Root package: [`Papers.arxiv_2601_00284`](Papers/arxiv_2601_00284/).

| Module | Mathematical scope |
| :--- | :--- |
| [Preliminaries.lean](Papers/arxiv_2601_00284/Preliminaries.lean) | $L^2(\mathcal{Q})$ and $L^2(\mathcal{Q}\times\mathcal{Q})$ Hilbert spaces, Hilbert–Schmidt integral operators `kernelCLM`, tensor kernels, non-negative/self-adjoint kernels |
| [SpectralProcess.lean](Papers/arxiv_2601_00284/SpectralProcess.lean) | Stationary $L^2(\mathcal{Q})$ processes (`L2QProcess`), Assumption 1 (Assumption 2.1, `SummableAutocovKernel`), spectral density $f^X(\theta)$ / $F^X(\theta)$, cospectrum, quadspectrum |
| [FrequencyFPC.lean](Papers/arxiv_2601_00284/FrequencyFPC.lean) | Spectral expansions (`SpectralDecomposition`), Definition 1 (`IsFourierTransformable`), Lemmas 1–3 (Lemmas 2.1, B.1, B.2), classes $\mathcal{A}_{\mathbb{D}}$ / $\mathcal{A}$, constant-eigenfunction DFPC |
| [NeuralArchitectures.lean](Papers/arxiv_2601_00284/NeuralArchitectures.lean) | Network architectures $\mathcal{C}^{\mathrm{sh}}, \mathcal{C}^{\mathrm{ds}}, \mathcal{C}^{\mathrm{d}}, \mathcal{C}^{\mathrm{nn}}$ (`InNNClass`, `InRealNNClass`), depth-indexing harmonization (`hidden.numHidden + 1 = J`), depth-lifting, shared-bottleneck separation |
| [UniversalApproximation.lean](Papers/arxiv_2601_00284/UniversalApproximation.lean) | Assumption 2 (Assumption 3.1, `HasUniversalApprox`), repaired Proposition 1 (Proposition A.1, `hasUniversalApprox_of_continuous_nonpoly`), and $\mathbf{1}_{\{0\}}$ counterexample |
| [MeasurableSpectral.lean](Papers/arxiv_2601_00284/MeasurableSpectral.lean) | Separability/atomlessness of $L^2(\mathcal{Q})$, measurable & Hermitian spectral decompositions, Remark 1 (Remark 3.1) conjugate-symmetry identities |
| [DynamicFPC.lean](Papers/arxiv_2601_00284/DynamicFPC.lean) | Dynamic FPC scores $Y_{m,t}$, score covariances, $\sqrt{F^X(\theta)}$, Lemma 4 (Lemma C.1, `hilbertSchmidtEnergy_spectralSqrtOp_sub_gammaFilterOp`), general DFPC existence |
| [SpectralClasses.lean](Papers/arxiv_2601_00284/SpectralClasses.lean) | Spectral classes $\mathcal{C}, \mathcal{D}, \mathcal{E}$, conditional Theorem 1 (Theorem 3.1), `NeuralFieldProcess` (Assumption 3 / Assumption 3.2), Theorem 2 (Theorem 3.2, Eq. (3.7)), Eq. (3.8) step counterexample, Wiener class repair (`InNNSpectralWienerClass`) |
| [UnconditionalAndRealNN.lean](Papers/arxiv_2601_00284/UnconditionalAndRealNN.lean) | Unconditional Theorem 1 (Theorem 3.1) over every finite-measure/compact domain (including $d=0$ and null sets), real-readout density |
| [PeriodicSpectralEnvelope.lean](Papers/arxiv_2601_00284/PeriodicSpectralEnvelope.lean) | Smooth $2\pi$-periodic nonnegative spectral lower envelopes and uniform parity-preserving trigonometric polynomial approximation |
| [IsometricSpectralFilter.lean](Papers/arxiv_2601_00284/IsometricSpectralFilter.lean) | Spectral-envelope isometric filtering producing stationary uncorrelated latent scores $\xi_{m,t}$ (`exists_filtered_scores_system`) |
| [FiniteFilteredApprox.lean](Papers/arxiv_2601_00284/FiniteFilteredApprox.lean) | Zero-expectation DFPC scores, finite-lag filter $L^2$-error identity (`iNSDT_gammaFilter`), and $d=0$ Proposition 2 (Proposition C.1) family |
| [SpectralFiltering.lean](Papers/arxiv_2601_00284/SpectralFiltering.lean) | Constructive Proposition 2 (Proposition C.1) $(M,L)$-indexed neural field approximation and real-valued Remark 1 (Remark 3.1) variant |
| [NetworkEstimators.lean](Papers/arxiv_2601_00284/NetworkEstimators.lean) | Truncated/Bartlett/Parzen kernels, empirical estimators Eqs. (4.2)–(4.3), Eq. (4.1) $(2\pi)^{-1}$ discrepancy & repair, $O(G)$ identity Eq. (4.4), Algorithm 1 cospectrum/quadspectrum |
| [SimulationModels.lean](Papers/arxiv_2601_00284/SimulationModels.lean) | White-noise and causal FAR(1) $L^2(\mathcal{Q})$ processes (`far1Process`), rational spectral density formula, Assumption 4 (Assumption 3.3) verification |
| [InnovationKernels.lean](Papers/arxiv_2601_00284/InnovationKernels.lean) | Brownian sheet, integrated Brownian sheet, and Matérn covariance kernels on $[0,1]^d$; joint infinite-dimensional non-vacuity witness `witnessFAR1` |
| [LagWindowCov.lean](Papers/arxiv_2601_00284/LagWindowCov.lean) | Assumption 4 (Assumption 3.3, `HasLagWindowDecay`, `IsAdmissibleBandwidthSeq`), lag-window spectral kernels/ops, score rescaling, Lemma 5 (Lemma C.2, Eq. (C.20)) |
| [LagWindowApprox.lean](Papers/arxiv_2601_00284/LagWindowApprox.lean) | Theorem 3 (Theorem 3.3) in normalized, literal unnormalized, operator, compact-domain, real-valued, and along-bandwidth forms; Remark 2 (Remark 3.2) |
| [TheoremThreeErratum.lean](Papers/arxiv_2601_00284/TheoremThreeErratum.lean) | Proof-of-Theorem-3 $A_1$/$2\pi$ discrepancy counterexample (`witnessWhiteNoise`), sharp Cauchy–Schwarz factor, and exact Parseval tail repair |

## Source-to-Lean Result Correspondence

| Paper item (`spectral_NN.tex`) | Key Lean declarations |
| :--- | :--- |
| Assumption 1 (Assumption 2.1, `spectral_NN.tex:305-311`) | `SummableAutocovKernel` |
| Definition 1 (Definition 2.1, `spectral_NN.tex:382-391`) | `IsFourierTransformable`, `isFourierTransformable_of_memLp` |
| Lemmas 1–3 (Lemma 2.1, Lemmas B.1–B.2, `spectral_NN.tex:423-428, 1249-1262`) | `continuous_eigval`, `boundedNonnegMultiplier_eigval`, `hasSum_integral_eigval`, `exists_integral_norm_spectralDensityKernel_sub_truncated_lt` |
| Classes $\mathcal{C}^{\mathrm{sh}}, \mathcal{C}^{\mathrm{ds}}, \mathcal{C}^{\mathrm{d}}, \mathcal{C}^{\mathrm{nn}}$ (Eqs. (3.1)–(3.2), `spectral_NN.tex:466-514`) | `InShallowClass`, `InDeepSharedClass`, `InDeepClass`, `InNNClass`, `InRealNNClass` |
| Assumption 2 (Assumption 3.1) & Proposition 1 (Proposition A.1, `spectral_NN.tex:550-555, 1220-1225`) | `HasUniversalApprox`, `hasUniversalApprox_of_continuous_nonpoly`, `not_hasUniversalApprox_pointIndicator` |
| Theorem 1 (Theorem 3.1, `spectral_NN.tex:562-568`) | `exists_inNNSpectralClass_integral_norm_lt`, `exists_inNNSpectralClass_integral_norm_lt_of_isCompact` |
| Assumption 3 (Assumption 3.2), Theorem 2 (Theorem 3.2), Remark 1 (Remark 3.1, `spectral_NN.tex:588-627`) | `NeuralFieldProcess`, `spectralDensityOp_neuralFieldProcess`, `inNNSpectralWienerClass_iff_exists_neuralFieldProcess`, `not_exists_neuralFieldProcess_stepCounterexample` |
| Lemma 4 (Lemma C.1) & Proposition 2 (Proposition C.1, `spectral_NN.tex:1558-1599`) | `hilbertSchmidtEnergy_spectralSqrtOp_sub_gammaFilterOp`, `exists_neuralFieldProcess_seq_of_prop2`, `exists_real_neuralFieldProcess_seq_of_prop2` |
| Assumption 4 (Assumption 3.3) & Lemma 5 (Lemma C.2, `spectral_NN.tex:673-679, 1710-1720`) | `HasLagWindowDecay`, `IsAdmissibleBandwidthSeq`, `exists_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt` |
| Theorem 3 (Theorem 3.3) & Remark 2 (Remark 3.2, `spectral_NN.tex:682-704`) | `exists_lagWindow_neuralFieldProcess_integral_norm_lt`, `_literal_lt`, `_op_integral_norm_literal_lt`, `_along_bandwidth`, `exists_lagWindow_neuralFieldProcess_integral_norm_sq_lt`, `_sub_lagWindow_lt`, `repaired_normalized_A1_parseval_and_tendsto` |
| Estimators (Eqs. (4.1)–(4.4)), Algorithm 1, Simulation Models (`spectral_NN.tex:719-946`) | `empSpectralOp`, `spectralNNLoss`, `exists_literalUnnormalizedRHS_ne_spectralNNLoss`, `norm_sq_empSpectralKernel_sub_eq`, `empCospectrumKernel`, `empQuadspectrumKernel`, `far1Process`, `exists_joint_nonvacuity_far1_witness` |

## Formalization Notes

This file records minor statement, indexing, and proof discrepancies identified while formalizing Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`, `spectral_NN.tex`). All remaining results in Sections 2–5 and Appendices A–C hold verbatim under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition 1 (Proposition A.1): Activation Regularity and Domain Hypotheses

* **Compiled source location**: `spectral_NN.tex`, lines 558–560 (discussion in Section 3) and lines 1220–1237 (Appendix A, Proposition A.1).
* **Discrepancy**: Literally, Proposition A.1 states only that if $\sigma : \mathbb{R} \to \mathbb{R}$ is not a polynomial, then each neural network class $\mathcal{C}^{\mathrm{nn}}$ is dense in $L^2(\mathcal{Q})$ (without stating continuity or local essential boundedness hypotheses on $\sigma$, or finite-measure/compactness conditions on $\mathcal{Q} \subseteq \mathbb{R}^d$, although continuity and compact domains are discussed in the preceding lines 1213–1219). The cited theorem of Leshno, Lin, Pinkus, and Schocken (1993, Theorem 1 and Proposition 1) requires local essential boundedness ($\mathcal{L}^\infty_{\mathrm{loc}}$), a Lebesgue-null discontinuity set, and that $\sigma$ not agree almost everywhere with a polynomial on $\mathbb{R}$.
* **Formal counterexample**: In [UniversalApproximation.lean](Papers/arxiv_2601_00284/UniversalApproximation.lean), `pointIndicatorAct` ($\sigma = \mathbf{1}_{\{0\}} : \mathbb{R} \to \mathbb{R}$) is proved non-polynomial (`pointIndicatorAct_not_polynomial`) and Borel measurable/bounded, yet on the compact domain $\mathcal{Q} = \overline{B(0, 2)} = [-2, 2] \subseteq \mathbb{R}^1$ every affine ridge $\sigma(a u + b)$ vanishes almost everywhere unless $a = 0$, so every function in $\mathcal{C}^{\mathrm{nn}}$ is almost everywhere constant (`not_hasUniversalApprox_pointIndicator`).
* **Repaired formalization**: `hasUniversalApprox_sh_of_continuous_nonpoly` and `hasUniversalApprox_of_continuous_nonpoly` prove universal approximation across all four architectures (`sh`, `ds`, `d`, `nn`) for any continuous non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$ on any compact spatial domain $\mathcal{Q} \subseteq \mathbb{R}^d$.

---

### 2. Theorem 2 (Theorem 3.2, Eq. (3.8)): Spectral Neural Random Field Representation

* **Compiled source location**: `spectral_NN.tex`, lines 597–613 (Theorem 3.2, Eq. (3.8)) and Appendix C, lines 1511–1529.
* **Discrepancy**: Eq. (3.8) asserts exact equality between the class $\mathcal{E}$ (`InNNSpectralClass`), whose frequency multipliers $\eta_m \in \mathcal{A}$ (`BoundedNonnegMultiplier`) are bounded measurable non-negative functions on $[-\pi, \pi]$, and the family of spectral density kernels $\{f^{\widetilde{\mathfrak{X}}}(\theta)\}_{\theta \in [-\pi, \pi]}$ of neural random fields satisfying Assumption 3 (Assumption 3.2). However, every process satisfying Assumption 3 has absolutely summable autocovariance matrices and finite-support filters $\mathfrak{g}_{m,h}$, so its spectral density kernel $\theta \mapsto f^{\widetilde{\mathfrak{X}}}(\theta)$ is norm-continuous (`continuous_spectralDensityKernel`). Meanwhile $\mathcal{E}$ allows bounded measurable multipliers with jump discontinuities.
* **Formal counterexample**: In [SpectralClasses.lean](Papers/arxiv_2601_00284/SpectralClasses.lean), `stepCounterexampleKernel` (the indicator multiplier $\mathbf{1}_{[-\pi/2, \pi/2]}$ paired with constant $\mathbf{1}_{[0,1]}$ and `Real.sigmoid`) lies in `InNNSpectralClass`, yet cannot equal the spectral density kernel of any `NeuralFieldProcess` even almost everywhere on $(-\pi, \pi]$ (`not_ae_eq_continuous_stepCounterexample`, `not_exists_neuralFieldProcess_stepCounterexample`).
* **Repaired formalization**: The exact spectral characterization `inNNSpectralWienerClass_iff_exists_neuralFieldProcess` (`InNNSpectralWienerClass`) characterizes neural random fields satisfying Assumption 3 via `IsWienerMultiplierOn` multipliers whose Fourier coefficients are absolutely summable (matching the Wiener-series construction in Appendix C, lines 1511–1529), and preserves real-valuedness when $\eta_m$ is even (`exists_real_neuralFieldProcess_of_even_wiener`).

---

### 3. Empirical Loss Expression (Eq. (4.1)): Omitted $(2\pi)^{-1}$ Factor

* **Compiled source location**: `spectral_NN.tex`, lines 719–727 (Eq. (4.1), Section 4).
* **Discrepancy**: While Eqs. (4.2)–(4.3) include the factor $\frac{1}{2\pi}$, the expanded right-hand side written in Eq. (4.1) omits $(2\pi)^{-1}$ (and writes $\widehat{C}_h^{\mathfrak{X}}$ instead of $\widehat{C}_h^{\widetilde{\mathfrak{X}}}$), so the written unnormalized right-hand side equals $2\pi \cdot \ell$ rather than $\ell$ (note that the subsequent expanded identity Eq. (4.4) correctly includes $\frac{1}{4\pi^2} = (2\pi)^{-2}$).
* **Formal counterexample**: In [NetworkEstimators.lean](Papers/arxiv_2601_00284/NetworkEstimators.lean), `literalUnnormalizedRHS_eq_two_pi_mul_spectralNNLoss` proves $\mathrm{RHS}_{\mathrm{lit}} = 2\pi \cdot \ell$ identically, and `exists_literalUnnormalizedRHS_ne_spectralNNLoss` exhibits an explicit witness on $\mathcal{Q} = [0,1]$ ($N=1$, $q=1$, truncated kernel, $X_1 = \mathbf{1}_{[0,1]}$, $Y_1 = 0$) where $\ell = 1 > 0$ while the written unnormalized RHS equals $2\pi \neq 1$.
* **Repaired formalization**: `spectralNNLoss_eq_inv_two_pi_mul_literalUnnormalizedRHS` restores the $(2\pi)^{-1}$ factor, and `norm_sq_empSpectralKernel_sub_eq` proves the $O(G)$ expansion Eq. (4.4) cleanly for the normalized loss integrand.

---

### 4. Proof of Theorem 3 (Theorem 3.3): $(2\pi)^{-1}$ Normalization and Cauchy–Schwarz / Parseval Factors

* **Compiled source location**: `spectral_NN.tex`, Appendix C (proof of Theorem 3.3), lines 1775–1797.
* **Discrepancy**: In the proof of Theorem 3.3, the decomposition $A_1 + A_2 + A_3$ omits $(2\pi)^{-1}$ on $\sum_{|h| \le q} C_h^X \exp(-\mi h \theta)$ in $A_1$ and $A_2$ (lines 1775–1780), omits the length factor $2\pi$ from Cauchy–Schwarz / Hölder's inequality on $[-\pi, \pi]$ (writing $A_1^2 \le \int_{-\pi}^{\pi} \|\cdots\|_{\mathcal{S}}^2\, d\theta$ instead of $A_1^2 \le 2\pi \int_{-\pi}^{\pi} \|\cdots\|_{\mathcal{S}}^2\, d\theta$, line 1785), and writes $2\pi \sum_{|h| > q} \|C_h^X\|_{\mathcal{S}}^2$ on line 1796 rather than matching Parseval's equality $\int_{-\pi}^{\pi} \|\sum_{|h| > q} c_h^X e^{-\mi h \theta}\|_{\mathcal{S}}^2\, d\theta = 2\pi \sum_{|h| > q} \|c_h^X\|_{\mathcal{S}}^2$ under the $(2\pi)^{-1}$ normalization of $f^X(\theta)$ ($(2\pi)^{-1}\sum_{|h|>q}\|C_h^X\|_{\mathcal{S}}^2$).
  (Note: the statement of Theorem 3.3 itself—`exists_lagWindow_neuralFieldProcess_integral_norm_literal_lt` without $(2\pi)^{-1}$ on $\widehat{f}_{\omega,q}^{\mathfrak{X}}$ as well as `exists_lagWindow_neuralFieldProcess_integral_norm_lt` with $(2\pi)^{-1}$—remains true as written because the latent scores $\xi_{m,t}$ of `NeuralFieldProcess` can be rescaled by $(2\pi)^{-1/2}$ via `NeuralFieldProcess.scaleScores`.)
* **Formal counterexample**: In [TheoremThreeErratum.lean](Papers/arxiv_2601_00284/TheoremThreeErratum.lean), `exists_literalUnnormalizedA1_erratum_witness` proves on the Gaussian white-noise process `witnessWhiteNoise` that for every $q \in \mathbb{N}$:
  1. the literal unnormalized integral $A_1(q)$ equals $(2\pi - 1)\|c_0^Z\|_{\mathcal{S}} > 0$ and therefore fails to converge to $0$ as $q \to \infty$;
  2. the unscaled inequality $A_1(q)^2 \le \int_{-\pi}^{\pi} \|f^Z(\theta) - \sum_{|h|\le q} e^{-\mi h \theta} c_h^Z\|_{\mathcal{S}}^2\, d\theta$ fails strictly; and
  3. the written tail bound $2\pi \sum_{|h| > q} \|c_h^Z\|_{\mathcal{S}}^2$ is $0$ for every $q$ despite $A_1(q) > 0$.
* **Repaired formalization**: `sq_intervalIntegral_norm_le_two_pi_mul_integral_sq` restores the $2\pi$ Cauchy–Schwarz factor on $[-\pi, \pi]$, and `repaired_normalized_A1_parseval_and_tendsto` proves the exact $(2\pi)^{-1}$-normalized Parseval identity
  $$2\pi \int_{-\pi}^{\pi} \bigl\|f^X(\theta) - \tfrac{1}{2\pi} \textstyle\sum_{|h|\le q} e^{-\mi h \theta} c_h^X\bigr\|_{\mathcal{S}}^2 \, d\theta = \textstyle\sum_{|h| > q} \|c_h^X\|_{\mathcal{S}}^2$$
  and convergence $A_{1,\mathrm{norm}}(q) \to 0$. Both the normalized and literal unnormalized forms of Theorem 3.3 and Remark 2 (Remark 3.2) are proved cleanly in [LagWindowApprox.lean](Papers/arxiv_2601_00284/LagWindowApprox.lean).

---

### 5. Deep Network Depth Indexing (Eqs. (3.1)–(3.2) vs. Prose and Proposition A.1)

* **Compiled source location**: `spectral_NN.tex`, lines 482–510 (Eqs. (3.1)–(3.2) and prose at line 489) and lines 1226–1227 (proof of Proposition A.1).
* **Discrepancy**: Eqs. (3.1) and (3.2) write $J \ge 1$ hidden layers $u_1, \dots, u_J$ followed by an output layer $g_r(u) = c_r \sigma(w_r^\top u_J + b_r)$ ($J + 1$ total $\sigma$-layers), whereas line 489 describes this architecture as having "depth $J$" with "the first $J-1$ layers ... shared among $g_r(\cdot)$ ... and only the last layer varies with $r$", and the proof of Proposition A.1 (lines 1226–1227) states that each class $\mathcal{C}^{\mathrm{nn}}$ contains $\mathcal{C}^{\mathrm{sh}}$ (which holds for arbitrary $\sigma$ only when $J = 1$ allows $0$ hidden layers).
* **Harmonized formalization**: In [NeuralArchitectures.lean](Papers/arxiv_2601_00284/NeuralArchitectures.lean), `DeepSharedNetwork d J R` and `DeepNetwork d J R` follow the total-depth convention `hidden.numHidden + 1 = J` ($J \ge 1$, i.e., $J - 1$ hidden layers plus the output layer), matching line 489 and lines 1226–1227. Consequently, `J = 1` recovers $\mathcal{C}^{\mathrm{sh}}$ (`inDeepSharedClass_one_iff_inShallowClass`, `inDeepClass_one_iff_inShallowClass`), while `J + 1` for $J \ge 1$ has exactly $J$ hidden layers plus the output layer, matching literal Eqs. (3.1)–(3.2) (`inDeepSharedClassAt_succ_iff`, `inDeepClassAt_succ_iff`, `inDeepSharedClass_iff_shallow_or_pos_hidden`, `inDeepClass_iff_shallow_or_pos_hidden`).
