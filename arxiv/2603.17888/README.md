# On Single-Frequency Asymptotics for the Maxwell--Bloch Equations: Pure States (`arXiv:2603.17888v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30).

## Formalization Notes

The following minor algebraic and sign discrepancies were identified while formalizing A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30, source file `Komech-Kopylova_revised-8.tex`). Each item is witnessed by a compiling Lean 4 counterexample on genuine Maxwell--Bloch carriers satisfying all standing assumptions of the paper, and the formalization proves the sharp corrected statements.

### 1. Frequency exclusion `Ω_k ≠ -Ω` in quasiperiodic pumping

- **Source location**: `arXiv:2603.17888v5`, Section 2, equation `\label{qpp}` (lines 525--529) and Section 4.3, equation `\label{Apav}` (lines 1270--1276).
- **Note**: Equation `\label{qpp}` defines quasiperiodic pumping as
  $$A^e(t) = \operatorname{Re}\Big[\mathbf{A}^e e^{-i\Omega t} + \sum_{k=1}^N \mathbf{A}^e_k e^{-i\Omega_k t}\Big]$$
  under the non-resonance condition $\Omega_k \neq \Omega$ for $k = 1,\dots,N$. However, $\operatorname{Re}(\mathbf{A}^e_k e^{-i\Omega_k t}) = \frac{1}{2}(\mathbf{A}^e_k e^{-i\Omega_k t} + \overline{\mathbf{A}^e_k} e^{i\Omega_k t})$, so if a mode has $\Omega_k = -\Omega$ (with $\Omega > 0$), then $2 A^e(t) e^{i\Omega t}$ contains the non-oscillatory term $\overline{\mathbf{A}^e_k}$, changing the Cesàro time average $\lim_{T\to\infty} \frac{2}{T}\int_0^T A^e(t) e^{i\Omega t}\,dt$ from $\mathbf{A}^e$ to $\mathbf{A}^e + \overline{\mathbf{A}^e_k}$.
- **Counterexample**: [`qpp_neg_freq_erratum_counterexample`](Papers/arxiv_2603_17888/HarmonicStates.lean) constructs `rawQuasiperiodicEval 1 0 ![1] ![-1]`, which has resonant amplitude `0` and single non-resonant frequency `Ω₁ = -1 ≠ 1`, and proves that its Cesàro average converges to `1 ≠ 0`.
- **Corrected formalization**: `QuasiperiodicPumping` in [`Model.lean`](Papers/arxiv_2603_17888/Model.lean) includes both `freqs k ≠ Ω` and `freqs k ≠ -Ω`, under which `tendsto_cesaro_two_mul_eval_mul_cexp` in [`InteractionAveraging.lean`](Papers/arxiv_2603_17888/InteractionAveraging.lean) proves convergence to `P.resAmp`.

### 2. Sign restriction `p ≥ 0` in the quantum current bound

- **Source location**: `arXiv:2603.17888v5`, Section 2 (line 522, where $p \in \mathbb{R}$) and Appendix A, proof of Lemma `\label{swp}` (line 2021).
- **Note**: In Appendix A (line 2021), the proof of the a priori energy bound states $|j(t)| \le \varkappa = p\omega$. When $p < 0$ (which is permitted on line 522 with $\gamma > 0$), $\varkappa = p\omega < 0$ while $|j(t)| \ge 0$, so $|j(t)| \le p\omega$ cannot hold; the valid bound is $|j(t)| \le |\varkappa| = |p|\omega$.
- **Counterexample**: [`current_neg_p_erratum_counterexample`](Papers/arxiv_2603_17888/HarmonicStates.lean) exhibits unit-norm amplitudes $C_1 = 1/\sqrt{2}$, $C_2 = i/\sqrt{2}$ and parameters with $p = -1$, $\omega = 1$, proving $|j| = |\varkappa| = 1 > -1 = \varkappa$.
- **Corrected formalization**: `abs_current_le` and `current_sq_le` in [`Model.lean`](Papers/arxiv_2603_17888/Model.lean) state $|j| \le |\varkappa|$ and $j^2 \le p^2\omega^2$ for arbitrary $p \in \mathbb{R}$, and `exists_uniform_apriori_bound` holds uniformly for all $p \in \mathbb{R} \setminus \{0\}$ with $|p|/\gamma = r$.

### 3. Frequency sign in the South Pole stereographic chart

- **Source location**: `arXiv:2603.17888v5`, Section 4.2, equation `\label{ItS1s}` (line 1134).
- **Note**: For the South Pole stereographic coordinate $\sigma = \overline{C_1 / C_2}$ ($C_2 \neq 0$), differentiating $\sigma(t)$ along the Schrödinger equations $i\dot{C}_1 = \omega_1 C_1 + a(t) C_2$ and $i\dot{C}_2 = \omega_2 C_2 + a(t) C_1$ with $\omega = \omega_2 - \omega_1$ yields
  $$\dot{\sigma} = -i\omega\sigma + b(A + A^e(t))(\sigma^2 + 1),$$
  with $-i\omega\sigma$ rather than the printed $+i\omega\sigma$ on line 1134. (Because $\mathbf{Z} \mapsto \sigma$ conjugates $(x_1, x_2, x_3) \mapsto (x_1, -x_2, -x_3)$, the $\omega$-rotation around the $x_3$-axis reverses orientation in the South Pole chart, so both North and South charts carry $-i\omega$.)
- **Counterexample**: [`southReduced_sign_erratum_counterexample`](Papers/arxiv_2603_17888/HopfReduction.lean) evaluates the derivative at $t = 0$ for `unitResonantParams` ($\omega = 1$), $A^e \equiv 0$, and $X_0 = (0, 0, (1/\sqrt{2}, 1/\sqrt{2}))$ ($\sigma(0) = 1$), proving $\dot{\sigma}(0) = -i$ and giving a counterexample to $\dot{\sigma}(0) = +i$.
- **Corrected formalization**: `southReducedField` and `hasDerivWithinAt_southReduced_of_isMBESolutionOn` in [`HopfReduction.lean`](Papers/arxiv_2603_17888/HopfReduction.lean) use `-i ω σ`, which matches the co-rotating interaction coordinate $e^{i\omega t}\sigma(t)$ in [`InteractionPicture.lean`](Papers/arxiv_2603_17888/InteractionPicture.lean).

### 4. Skew-block signs in the rotated Jacobian and factor of `2` in the nonzero-inversion eigenvalues

- **Source location**: `arXiv:2603.17888v5`, Section 6.2, equation `\label{mafo}` (lines 1608 and 1612) and Section 6.4, equations `\label{lam1}` (lines 1690, 1721, and 1729).
- **Note**:
  1. In the rotated Jacobian matrix `\label{mafo}` (with $\mathbf{Q} = |\mathbf{Q}| > 0$ and $\mathbf{A}^e \wedge \mathbf{Q} = w$), the $(3, 4)$ and $(4, 3)$ entries of the linearization of $g_r(\mathbf{M}, \mathbf{Q}) = -\frac{b_1}{2}\big((\mathbf{M}+\mathbf{A}^e)(|\mathbf{Q}|^2 - 1) - 2\mathbf{Q}((\mathbf{M}+\mathbf{A}^e)\cdot \mathbf{Q})\big)$ are $+b_1 w$ and $-b_1 w$, respectively, whereas lines 1608 and 1612 print $-b_1 w$ and $+b_1 w$.
  2. In Section 6.4 (lines 1690, 1721, 1729), the secular equation for the nonzero-inversion branch $(\mathbf{M}_\pm, \mathbf{Q}_\pm)$ is written as $\det(2\mathbf{J}_\pm - \lambda) = 0$, giving $\lambda_{1,2} = \frac{1}{2}\big(-\gamma_1 \pm \sqrt{\gamma_1^2 + 4b_1\varkappa_1 I(\mathbf{Q}_\pm)}\big)$. The eigenvalues of $\mathbf{J}_\pm$ itself satisfy $\det(\mathbf{J}_\pm - \lambda) = 0$ and are half as large:
     $$\lambda_{1,2} = \frac{1}{4}\Big(-\gamma_1 \pm \sqrt{\gamma_1^2 + 4b_1\varkappa_1 I(\mathbf{Q}_\pm)}\Big).$$
     Since $I(\mathbf{Q}_+) < 0 < I(\mathbf{Q}_-)$ and $\gamma_1, b_1, \varkappa_1 > 0$, the stability signs ($\operatorname{Re}\lambda_{1,2}(\mathbf{S}_+) < 0$ and $\lambda_1(\mathbf{S}_-) > 0$) are unaffected.
- **Counterexamples**: [`mafo_sign_erratum_counterexample`](Papers/arxiv_2603_17888/Stability.lean) exhibits a genuine zero-inversion harmonic equilibrium witnessing the opposite signs at entries `(2, 3)` and `(3, 2)` of `printedMafoMatrix`, and [`lam1_factor_two_erratum_counterexample`](Papers/arxiv_2603_17888/Stability.lean) exhibits a genuine nonzero-inversion equilibrium $(\mathbf{M}_+, \mathbf{Q}_+)$ where $(-\gamma_1 \pm \sqrt{\gamma_1^2 + 4b_1\varkappa_1 I(\mathbf{Q}_+)})/4$ are roots of the characteristic polynomial of `avgResFDeriv` while $(-\gamma_1 \pm \sqrt{\dots})/2$ are not.
- **Corrected formalization**: `avgResRotatedMatrix`, `charpoly_smul_avgResFDeriv_nonzero`, `isHurwitzStable_smul_avgResFDeriv_nonzeroPlus`, and `not_isUniformlyStable_smul_avgResFDeriv_nonzeroMinus` in [`Stability.lean`](Papers/arxiv_2603_17888/Stability.lean) establish the exact characteristic polynomial and stability/instability conclusions.

## Source & Attribution

- **Title**: *On single-frequency asymptotics for the Maxwell-Bloch equations: pure states*
- **Author(s)**: A. I. Komech, E. A. Kopylova
- **Copyright**: Copyright © 2026 A. I. Komech, E. A. Kopylova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17888 (`arXiv:2603.17888v5`, submitted 2026-03-30); arXiv `math.AP`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized results**:
  - **Well-posedness & uniform a priori bounds (Sections 1--2, Appendix A)**: charge conservation `|C₁(t)|² + |C₂(t)|² = 1`, uniform-in-`(p, γ)` a priori bounds at fixed ratio `r = p / γ > 0`, global existence and uniqueness of pure-state solutions on `ℝ² × S³`, and short-time `O(|p|^{1/2})` asymptotics on `[0, |p|^{-1/2}]`.
  - **Hopf fibration, stereographic charts, and interaction picture (Sections 3--4)**: `U(1)` gauge equivariance, Hopf reduction `S³ → S²` onto `ℂ × S²`, North and South Pole stereographic chart ODEs, co-rotating interaction-picture equations, Cesàro time averaging for quasiperiodic pumping, and resonant/non-resonant averaged systems.
  - **Harmonic states & triple resonance (Section 5)**: stereographic population inversion formula, complete classification of stationary (harmonic) states of the resonant averaged system (zero-inversion family `(M_±, Q_±)` for `c r ≤ ‖A^e‖`, nonzero-inversion branches `(M_±, Q_±)` for `‖A^e‖ < c r`, nonexistence at the North Pole `I = 1`, and non-resonant triviality), and necessary triple-resonance condition for single-frequency asymptotics.
  - **Linear stability analysis (Section 6)**: Fréchet Jacobian of the averaged system, `U(1)` rotation conjugation to real `4 × 4` block form, spectral analysis of the zero-inversion states, Hurwitz stability of `(M_+, Q_+)` for all `p > 0`, and linear instability (existence of a positive real eigenvalue) of `(M_-, Q_-)` for all `p ≠ 0`.
  - **Single-frequency asymptotics (Section 7, Appendices B--C)**: KBM trigonometric antiderivative correctors on `[0, p⁻¹]`, compact-manifold averaging on `ℂ × S²` for general KBM order functions (`ODE.compact_averaging` in `PaperLib.Analysis.ODE.Averaging`, covering both `O(p)` quasiperiodic pumping and general order functions `δ_D(p)` as noted in `\label{rape}`(ii)), nonlinear Lyapunov asymptotic stability and attracting-domain theory without positive-invariance assumptions (`AttractorStability.lean`), Theorem `\label{t1}`(i)--(iii) including the population-inversion tracking bounds on `[0, p⁻¹]` and `[0, ∞)` and global exponential attraction in the linearly stable regime, and Corollary `\label{cin}`(i)--(iii) (deriving a bounded attracting ball `ball (M_±, Q_±) δ₀` and global averaged trajectories for the zero-inversion states in the regime `c r ≤ ‖A^e‖`, `A^e ≠ 0` under nonlinear Lyapunov asymptotic stability, in accordance with `\label{rape}`(i)).
- **Formalization notes**: Four minor algebraic/sign discrepancies in `arXiv:2603.17888v5` are documented in `## Formalization Notes`, together with compiling counterexamples on genuine carriers and proofs of the sharp corrected statements.

## Module Organization

All declarations live in `namespace Papers.arxiv_2603_17888` and are re-exported by [`Papers/arxiv_2603_17888.lean`](Papers/arxiv_2603_17888/).

| Source Section (`arXiv:2603.17888v5`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 1--2, Appendix A | [`Model.lean`](Papers/arxiv_2603_17888/Model.lean) | `MBEParams`, `QuasiperiodicPumping`, `AmbientState`, `PhasePoint`, `IsMBESolution`, `mbeSol`, `mbePhaseSol`, `normSq_C_eq_one_of_isMBESolution`, `exists_uniform_apriori_bound` |
| Section 3, Sections 4.1--4.2 | [`HopfReduction.lean`](Papers/arxiv_2603_17888/HopfReduction.lean) | `hopfZ`, `populationInversion`, `northStereo`, `southStereo`, `northReducedField`, `southReducedField`, `sphereMBEField`, `southReduced_sign_erratum_counterexample` |
| Section 3, Section 4.3 | [`InteractionPicture.lean`](Papers/arxiv_2603_17888/InteractionPicture.lean) | `rotComplex`, `northIntField`, `southIntField`, `sphereIntField`, `hasDerivWithinAt_northInt_of_northReduced`, `hasDerivWithinAt_southInt_of_southReduced`, `hasDerivWithinAt_sphereInt_of_sphereMBE` |
| Section 4.3, Section 6.1 | [`InteractionAveraging.lean`](Papers/arxiv_2603_17888/InteractionAveraging.lean) | `avgResField`, `avgSouthField`, `avgSphereField`, `avgNonResF`, `tendsto_cesaro_northIntField`, `avgResField_rot_unit`, `avgSphereField_xyRot` |
| Section 7.1 | [`InteractionCorrectors.lean`](Papers/arxiv_2603_17888/InteractionCorrectors.lean) | `intNorthCorrector`, `intSphereCorrector`, `isKBM_northIntField`, `hasKBMOrderBound_northIntField`, `hasKBMOrderBound_sphereIntField` |
| Section 5 | [`HarmonicStates.lean`](Papers/arxiv_2603_17888/HarmonicStates.lean) | `popInversionStereo`, `invNorthStereo`, `liftNorthPhasePoint`, `harmonicZero_iff`, `harmonicNonzero_iff`, `avgSphereField_eq_zero_iff`, `tripleResonance_necessary`, `qpp_neg_freq_erratum_counterexample`, `current_neg_p_erratum_counterexample` |
| Section 6 | [`Stability.lean`](Papers/arxiv_2603_17888/Stability.lean) | `avgResFDeriv`, `hasFDerivAt_avgResField`, `charpoly_smul_avgResFDeriv_nonzero`, `isHurwitzStable_smul_avgResFDeriv_nonzeroPlus`, `not_isUniformlyStable_smul_avgResFDeriv_nonzeroMinus`, `mafo_sign_erratum_counterexample`, `lam1_factor_two_erratum_counterexample` |
| Section 1, Section 7.2 (`\label{t1}`(ii), `\label{cin}`(ii)) | [`AttractorStability.lean`](Papers/arxiv_2603_17888/AttractorStability.lean) | `IsAsymptoticallyStable`, `isAsymptoticallyStable_avgResField_of_isHurwitzStable`, `bounded_of_continuousOn_tendsto`, `exists_attracting_ball_of_isAsymptoticallyStable`, `uniform_bound_on_compact_of_isAsymptoticallyStable` |
| Section 1, Section 7.2 | [`SphereAveraging.lean`](Papers/arxiv_2603_17888/SphereAveraging.lean) | `shortTime_maxwellComplex_linear_bound`, `shortTime_singleFreq_asymptotics`, `shortTime_singleFreq_isBigO_mbeSol`, `sphere_compact_averaging`, `sphere_avg_track_on_Icc` |
| Section 7.2 | [`SingleFrequencyAsymptotics.lean`](Papers/arxiv_2603_17888/SingleFrequencyAsymptotics.lean) | `singleFreq_harmonic_asymptotics`, `singleFreq_harmonic_isBigO_mbeSol`, `singleFreq_attractorDomain_asymptotics`, `singleFreq_attractorDomain_uniform_asymptotics`, `singleFreq_linearlyStable_asymptotics`, `singleFreq_linearlyStable_at_harmonic_asymptotics`, `isAsymptoticallyStable_avgResField_nonzeroPlus`, `corollary_cin_part1_zeroInv`, `corollary_cin_part1_nonzeroInv`, `corollary_cin_part2_zeroInv_attractor`, `corollary_cin_part3_nonzeroPlus` |
