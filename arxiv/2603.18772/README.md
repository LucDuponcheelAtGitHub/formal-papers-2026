# Single-Frequency Asymptotics for the Maxwell--Bloch Equations: Mixed States

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed states*, `arXiv:2603.18772v5` (2026).

## Formalization Notes

All references below refer to the compiled LaTeX source `KKlas-denma-45-f-revised-arX.tex` of A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed states* (`arXiv:2603.18772v5`). Each item records a minor mathematical discrepancy in the source text together with its formal repair and a machine-checked counterexample witness in `Papers.arxiv_2603_18772`.

### 1. Non-Anti-Resonance Hypothesis in Quasiperiodic Pumping Time-Average (§1 & §4, `\eqref{qpp}`, lines 520–524; `\eqref{trip}`, lines 714–720; `\eqref{Apav}`, lines 1037–1043)

- **Source statement**: In `\eqref{qpp}` (`lines 520–524`), the quasiperiodic external pumping field is defined as
  $$A^e(t) = \mathrm{Re}[\mathbf{A}^e e^{-i\Omega t}] + \mathrm{Re}\sum_{k=1}^N \mathbf{A}^e_k e^{-i\Omega_k t}, \qquad \mathbf{A}^e, \mathbf{A}^e_k \in \mathbb{C},\quad \Omega_k \in \mathbb{R},\quad \Omega_k \neq \Omega,$$
  `\eqref{trip}` (`lines 714–720`) asserts that for single-frequency pumping $A^e(t) = \mathrm{Re}[\mathbf{A}_p e^{-i\omega_p t}]$, harmonic states with $\mathbf{M} \neq 0$ require $\mathbf{A}_p \neq 0$ and $\Omega = \omega = \omega_p$, and `\eqref{Apav}` (`lines 1037–1043`) states that
  $$\mathbf{A}^e = 2\langle A^e(t) e^{i\Omega t}\rangle = \lim_{T \to \infty} \frac{2}{T} \int_0^T e^{i\Omega t} A^e(t)\,dt.$$
- **Note**: Expanding $\mathrm{Re}[\mathbf{A}^e_k e^{-i\Omega_k t}] = \frac{1}{2}(\mathbf{A}^e_k e^{-i\Omega_k t} + \overline{\mathbf{A}^e_k} e^{i\Omega_k t})$ and multiplying by $2 e^{i\Omega t}$ gives
  $$\mathbf{A}^e_k e^{i(\Omega - \Omega_k) t} + \overline{\mathbf{A}^e_k} e^{i(\Omega + \Omega_k) t}.$$
  Because `\eqref{qpp}` and `\eqref{trip}` only exclude $\Omega_k = \Omega$ (respectively $\omega_p = \Omega$), they allow the anti-resonant frequency $\Omega_k = -\Omega$ or $\omega_p = -\Omega$ (since $\Omega > 0 \implies -\Omega \neq \Omega$). When $\Omega_k = -\Omega$ (or $\omega_p = -\Omega$), the conjugate term $\overline{\mathbf{A}^e_k} e^{i(\Omega + \Omega_k) t} = \overline{\mathbf{A}^e_k}$ is constant and adds $\overline{\mathbf{A}^e_k}$ to $2\langle A^e(t) e^{i\Omega t}\rangle$, falsifying `\eqref{Apav}` whenever $\mathbf{A}^e_k \neq 0$ and producing nonzero harmonic states on $Z^r_2$ with $\mathbf{M} = -\overline{\mathbf{A}_p} \neq 0$ despite $\omega_p \neq \Omega$ (falsifying `\eqref{trip}`). (Both `\eqref{Apav}` and `\eqref{trip}` are restored under $|\Omega_k| \neq \Omega$, resp. $|\omega_p| \neq \Omega$, which holds automatically for positive frequencies.)
- **Formalization & witness**:
  - `hasTimeAverage_pumping_exp` (`Papers/arxiv_2603_18772/AveragingEstimates.lean`) proves `\eqref{Apav}` and `eq_zero_of_isHarmonicState_nonres_singleFreq` (`Papers/arxiv_2603_18772/HarmonicStates.lean`) proves `\eqref{trip}` under the repaired non-resonance conditions `Ae.IsNonResonant Omega` ($|\Omega_k| \neq \Omega$) and $|\omega_p| \neq \Omega$.
  - `exists_isPaperQppCondition_not_isNonResonant` (`Papers/arxiv_2603_18772/Equations.lean`), `pumping_average_counterexample_of_neg_freq` (`Papers/arxiv_2603_18772/AveragingEstimates.lean`), and `eq_zero_of_isHarmonicState_neg_freq_counterexample` (`Papers/arxiv_2603_18772/HarmonicStates.lean`) construct explicit counterexamples ($N = 1$, $\mathbf{A}^e = 0$, $\mathbf{A}^e_1 = 1$, $\Omega_1 = \omega_p = -\Omega \neq \Omega$) with $2\langle A^e(t) e^{i\Omega t}\rangle = 1 \neq 0$ and a genuine harmonic state $(\mathbf{M}, \mathbf{S}) \in Z^r_2$ with $\mathbf{M} = -1 \neq 0$.

### 2. Scalar Factor $1/4$ in the Density-Matrix Determinant Identity (§2, `\eqref{rhob}`–`\eqref{BS}`, lines 845–857)

- **Source statement**: For a $2 \times 2$ Hermitian matrix $\rho = \frac{1}{2}(E + \mathbf{S} \cdot \boldsymbol{\sigma})$ with Bloch vector $\mathbf{S} = (S_1, S_2, S_3) \in \mathbb{R}^3$, line 849 states $\det \rho = 1 - S_1^2 - S_2^2 - S_3^2 \ge 0$ and deduces positivity $\rho \ge 0 \iff |\mathbf{S}| \le 1$.
- **Note**: Expanding
  $$\rho = \frac{1}{2}\begin{pmatrix} 1 + S_3 & S_1 - i S_2 \\ S_1 + i S_2 & 1 - S_3 \end{pmatrix}$$
  gives
  $$\det \rho = \frac{1}{4}\bigl((1 + S_3)(1 - S_3) - (S_1^2 + S_2^2)\bigr) = \frac{1}{4}(1 - |\mathbf{S}|^2).$$
  For instance, at the maximally mixed state $\mathbf{S} = \mathbf{0}$, $\rho = \frac{1}{2} I_2$ has $\det \rho = \frac{1}{4} \neq 1$. The equivalence $\rho \ge 0 \iff |\mathbf{S}| \le 1$ (given $\mathrm{Tr}\,\rho = 1$) remains completely valid because $1/4 > 0$.
- **Formalization & witness**:
  - `densityMatrixOfBloch_det` (`Papers/arxiv_2603_18772/Equations.lean`) proves `(densityMatrixOfBloch S).det = (((1 - ‖S‖ ^ 2) / 4 : ℝ) : ℂ)`.
  - `densityMatrixOfBloch_posSemidef_iff` (`Papers/arxiv_2603_18772/Equations.lean`) proves `(densityMatrixOfBloch S).PosSemidef ↔ ‖S‖ ≤ 1`.
  - `densityMatrixOfBloch_det_counterexample` (`Papers/arxiv_2603_18772/Equations.lean`) exhibits `S = 0 ∈ blochBall` where `(densityMatrixOfBloch 0).det = 1 / 4 ≠ 1`.

### 3. Factor of $1/2$ in the Rescaled Eigenvalues of $p J(\mathbf{M}, \mathbf{S})$ (§6, lines 1396–1403)

- **Source statement**: In Section 6, the averaged system (`\eqref{aveq}`) has the form $\dot{\mathbf{M}} = \frac{p}{2} F_M(\mathbf{M}, \mathbf{S})$, $\dot{\mathbf{S}} = \frac{p}{2} F_S(\mathbf{M}, \mathbf{S})$, so its linearization at $(\mathbf{M}, \mathbf{S}) \in Z^r$ is $p J(\mathbf{M}, \mathbf{S})$ where $2 J(\mathbf{M}, \mathbf{S})$ is the Jacobian of $(F_M, F_S)$. Lines 1396–1403 state that the eigenvalues of $p J(\mathbf{M}, \mathbf{S})$ are $p \lambda_k(\mathbf{S}_3)$ where $\lambda_k(\mathbf{S}_3)$ are the roots of the characteristic polynomials `\eqref{lam14}` and `\eqref{eig2}`.
- **Note**: Because the factor $1/2$ sits in front of $(F_M, F_S)$ in `\eqref{aveq}`, `\eqref{lam14}` and `\eqref{eig2}` are the characteristic polynomials of $2 J(\mathbf{M}, \mathbf{S})$ (`2 • avgJacobianMat`), so the eigenvalues of the averaged linearization $p J(\mathbf{M}, \mathbf{S})$ (`p • avgJacobianMat`) are $\frac{1}{2} p \lambda_k(\mathbf{S}_3)$ rather than $p \lambda_k(\mathbf{S}_3)$.
- **Formalization & witness**:
  - `charpoly_two_smul_avgJacobianMat_branchOne`, `charpoly_two_smul_avgJacobianMat_branchTwo`, and `charpoly_smul_avgJacobianMat_branchTwo` (`Papers/arxiv_2603_18772/LinearizedSpectra.lean`) prove the exact characteristic polynomials of `2 • avgJacobianMat` and `p • avgJacobianMat`.
  - `eigenvalue_missing_half_counterexample` (`Papers/arxiv_2603_18772/LinearizedSpectra.lean`) exhibits an explicit parameter set where the roots of `\eqref{eig2}` differ by the exact factor $1/2$ from the eigenvalues of $p J(\mathbf{M}, \mathbf{S})$.

### 4. Eigenvalue Coalescence and Fixed-Band Lyapunov Proof on $Z^r_+$ (§7, lines 1472 & 1553)

- **Source statement**:
  1. Line 1472 states that on $\mathbf{S}_3 \in (0, \beta_r]$, the eigenvalues $\lambda_k(\mathbf{S}_3)$ in `\eqref{eig2}` have constant multiplicity, yielding a piecewise-continuous eigenbasis $v_k(\mathbf{S}_3)$.
  2. Line 1553 sets $s = 2 C \delta^2$ at the end of the proof of Lemma `\ref{lat}`, after `lines 1448–1450` and `line 1495` fixed $s \in (0, \beta_r / 4)$ and $D^r_d = \mathcal{U}^r_d(2s, \beta_r - 2s)$ beforehand.
- **Note**:
  1. On $Z^r_+$, the two transverse roots of $\lambda^2 + \gamma_1 \lambda + b \varkappa_1 \mathbf{S}_3 = 0$ (`\eqref{eig2}`) have discriminant $\Delta(\mathbf{S}_3) = \gamma_1^2 - 4 b \varkappa_1 \mathbf{S}_3$. Whenever $\gamma_1^2 / (4 b \varkappa_1) \le \beta_r$, the discriminant vanishes at the interior point $\mathbf{S}_3^* = \gamma_1^2 / (4 b \varkappa_1) \in (0, \beta_r]$, where the roots coalesce into a double root $-\gamma_1 / 2$ of algebraic multiplicity $4$ and geometric multiplicity $2 < 4$ (a non-trivial Jordan block), so eigenvalue multiplicity is not constant on $(0, \beta_r]$.
  2. Setting $s = 2 C \delta^2$ in the final step makes the band parameter $s$ and initial domain $D^r_d = \mathcal{U}^r_d(2s, \beta_r - 2s)$ shrink with the perturbation radius $d$. Keeping $s \in (0, \beta_r / 4)$ fixed independently of $d$ already guarantees the exit-time bound $t_* > p^{-1} \frac{s}{2 C \delta^2} \ge p^{-1}$ once $\delta \le \sqrt{s / (2 C)}$.
- **Formalization & witness**:
  - `eigenvalue_coalescence_witness` (`Papers/arxiv_2603_18772/LinearizedSpectra.lean`) exhibits an explicit parameter set where at $\mathbf{S}_3^* \in (0, \beta_r]$ the quadratic factor has a double root with eigenspace dimension strictly less than $4$ while for $\mathbf{S}_3 \neq \mathbf{S}_3^*$ in $(0, \beta_r]$ the multiplicity of $-\gamma_1 / 2$ is $0$.
  - `anchoredLyap`, `branchPlus_exponential_attraction`, and `infDist_harmonicBranchPlus_le` (`Papers/arxiv_2603_18772/Attraction.lean`) prove Lemma `\ref{lat}` (`\eqref{Drd2}`) and Theorem `\ref{t1}`(ii) directly for any fixed $s \in (0, \beta_r / 4)$ via an explicit state-dependent quadratic Lyapunov functional with uniform cross-coupling control on $[s, \beta_r - s]$, avoiding both Jordan-block eigenbases and any $d$-dependent shrinking of $s$.

### 5. Sign of the Bloch Rotation $e^{V_1 \theta}$ in Rotational Equivariance (§5, Remark `\ref{runif}`, lines 1175–1188)

- **Source statement**: Remark `\ref{runif}` (`lines 1175–1188`) states that if $(\mathbf{M}(t), \mathbf{S}(t))$ solves the averaged equations (`\eqref{aveq}`) or stationary equations (`\eqref{perNa1}`/`\eqref{Sr2}`), then $(e^{i\theta}\mathbf{M}(t), e^{V_1\theta}\mathbf{S}(t))$ solves the corresponding equations with $\mathbf{A}^e$ replaced by $e^{i\theta}\mathbf{A}^e$ (and rotated vectors $e_1, e_2$).
- **Note**: In `\eqref{enu2}`, the matrix $e^{V_1\theta} = \begin{pmatrix} \cos\theta & \sin\theta & 0 \\ -\sin\theta & \cos\theta & 0 \\ 0 & 0 & 1 \end{pmatrix}$ rotates $(S_1, S_2)$ clockwise by angle $\theta$ (multiplying $S_1 + i S_2$ by $e^{-i\theta}$), opposite to the counterclockwise factor $e^{i\theta}$ on $\mathbf{M}$ and $\mathbf{A}^e$. Thus $S_1 + i S_2 = -\alpha_r (M_1 + i M_2)$ (`\eqref{Sr2}`) and the averaged system `\eqref{aveq}` are equivariant under $(e^{i\theta}\mathbf{M}, e^{-V_1\theta}\mathbf{S})$, whereas $(e^{i\theta}\mathbf{M}, e^{V_1\theta}\mathbf{S})$ violates `\eqref{aveq}` and `\eqref{perNa1}` whenever $\sin\theta \neq 0$ and $\mathbf{M} + \mathbf{A}^e$ or $\mathbf{S}_\perp$ is nonzero (for instance on `\eqref{Sr2}` at $\theta = \pi / 2$ with $\mathbf{A}^e = 1$).
- **Formalization & witness**:
  - `rotPhase`, `avgField_rotPhase`, `isAveragedODESol_rotPhase`, and `isHarmonicState_rotPhase_iff` (`Papers/arxiv_2603_18772/HarmonicStates.lean`) formalize the corrected $U(1)$ symmetry `(exp(I * θ) * M, expVVec 1 (-θ) S)`.
  - `rotPhase_positive_sign_counterexample` (`Papers/arxiv_2603_18772/HarmonicStates.lean`) verifies at $\Omega = \omega = c = \hbar = p = \gamma = 1$, $\mathbf{A}^e = 1$, $\theta = \pi / 2$, and $(\mathbf{M}, \mathbf{S}) = (-1, (-1, 0, 0)) \in Z^r_2$ that `(exp(I * θ) * M, expVVec 1 θ S) = (-i, (0, 1, 0))` fails `avgField` equivariance, is not a harmonic state for $e^{i\theta}\mathbf{A}^e = i$, and does not solve `\eqref{aveq}`.

## Source & Attribution

- **Title**: *On single-frequency asymptotics for the Maxwell--Bloch equations: mixed states*
- **Author(s)**: A. I. Komech, E. A. Kopylova
- **Copyright**: Copyright © 2026 A. I. Komech, E. A. Kopylova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18772 (`arXiv:2603.18772v5`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Every theorem, lemma, and counterexample in `Papers.arxiv_2603_18772` (as well as the supporting ODE averaging module `PaperLib.Analysis.ODE.AveragingExt`) is verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Scope**: Formalizes the full analytical argument of `arXiv:2603.18772v5` (`KKlas-denma-45-f-revised-arX.tex`, Sections 1–8 and Appendices A–C):
  1. **Maxwell--Bloch equations & density-matrix/Bloch equivalence** (`Equations.lean`): Complex--Bloch and real Maxwell--Bloch systems (`\eqref{HMB2}`, `\eqref{Max}`, `\eqref{HMB2M}`), von Neumann equation (`\eqref{vN}`), Bloch-vector correspondence (`\eqref{roS}`, `\eqref{rhob}`–`\eqref{BS}`), conservation of trace (lines 525–532), Hermiticity, and Bloch-norm $|\mathbf{S}|^2$ (`\eqref{Sc}`), and exact trajectory equivalence between density-matrix and Complex--Bloch solutions.
  2. **Global a priori bounds, forward well-posedness & pure-state ensembles** (`WellPosedness.lean`): Quadratic Lyapunov energy estimates (`\eqref{apri}`, `\eqref{aprL}`–`\eqref{apr2}`), global forward existence and uniqueness on $[0, \infty)$ for both Complex--Bloch and density-matrix systems, pure-state Maxwell--Bloch reduction (Appendix B, `\eqref{HMB}`, `\eqref{HMB21}`), and convex ensembles of pure states (Appendices A–B).
  3. **Short-time asymptotics & interaction picture** (`Interaction.lean`): Short-time Maxwell asymptotics (`\eqref{intriad0}`), the rotation group $e^{V_\omega t}$ (`\eqref{enu2}`), interaction-picture transformation (`\eqref{intr}`), and equivalence with the slow non-autonomous system (`\eqref{perN}`, `\eqref{fg}`).
  4. **Quasiperiodic time-averaging & $O(\sqrt{p})$ estimates** (`AveragingEstimates.lean`): Time-averaging of quasiperiodic external pumping (`\eqref{Apav}`), non-resonance Maxwell decay (`\eqref{avrnr}`, `\eqref{avrnr2}`), KBM Lipschitz and residual estimates (`\eqref{KBM}`, `\eqref{KBM2}`), and the $O(p^{1/2})$ averaging error bound (`\eqref{intriadeq}`, `\eqref{Bt51}`).
  5. **Resonant harmonic manifolds & stability branch** (`HarmonicStates.lean`): Equilibrium manifolds $Z^r = Z^r_1 \cup Z^r_2$ of the averaged system (`\eqref{Sr1}`, `\eqref{Sr2}`, `\eqref{S12}`, `\eqref{Sr22}`), the stable branch $Z^r_+$, and the triple-resonance remark (`\eqref{trip}`).
  6. **Linearized spectra along $Z^r$** (`LinearizedSpectra.lean`): Fréchet differentiability and explicit $5 \times 5$ Jacobian of the averaged vector field, characteristic polynomials on $Z^r_1$ and $Z^r_2$ (`\eqref{J2}`, `\eqref{eig2}`), and linear stability criterion (`\eqref{lam14}`).
  7. **Tubular neighborhoods & $O(d^4)$ Lebesgue volumes** (`TubularMeasure.lean`): Normal tubular neighborhoods $\mathcal{U}^r_d(a, b)$ (`\eqref{Sr2e}`), exact volume formula $|\mathcal{U}^r_d(a, b)| = (b - a)\pi^2 d^4$ (`\eqref{slo}`), and Lebesgue null measure $|Z^r| = 0$ (Appendix C).
  8. **Global well-posedness of the averaged system** (`AveragedWellPosedness.lean`): Bloch-norm conservation, uniform Maxwell a priori bounds, and global forward existence and uniqueness on $[0, \infty)$ for the averaged system (`\eqref{aveq}`).
  9. **Exponential transverse attraction & basin trapping** (`Attraction.lean`): Uniform spectral gap (`\eqref{max}`), state-dependent quadratic Lyapunov functional on $Z^r_+$, exponential transverse attraction (lines 1558–1565), and Lemma `\ref{lat}` (`\eqref{Drd2}`) trapping trajectories starting in $D^r_d = \mathcal{U}^r_d(2s, \beta_r - 2s)$ inside $\mathcal{U}^r_{C d}(s, \beta_r - s)$ for all $t \ge 0$.
  10. **Main single-frequency asymptotics & necessity of $p / \gamma = r$** (`MainTheorem.lean`): Theorem `\ref{t1}`(i) (`\eqref{intriad}`) and Theorem `\ref{t1}`(ii) (`\eqref{intrias}`, `\eqref{slo}`) in both Complex--Bloch and density-matrix formulations, together with the Remark on lines 669–678 showing failure of uniform a priori bounds and single-frequency asymptotics when $p / \gamma$ is not held fixed.

## Module & Theorem Map

| Lean Module | Paper Sections | Key Declarations (`Papers.arxiv_2603_18772`) |
|:--- |:--- |:--- |
| `Equations.lean` | §1–§2 (`\eqref{HMB2}`–`\eqref{HMB2M}`) | `MBEParams`, `densityMatrixOfBloch`, `densityMatrixOfBloch_det`, `densityMatrixOfBloch_det_counterexample`, `densityMatrixOfBloch_posSemidef_iff`, `IsBlochMBESol`, `IsMBEDensitySol`, `isMBEDensitySol_iff_isBlochMBESol` |
| `WellPosedness.lean` | §1, App. A–B (`\eqref{apri}`–`\eqref{apr2}`, `\eqref{HMB}`–`\eqref{denmar}`) | `MBEParams.lyapV`, `IsBlochMBESol.lyapV_le`, `existsUnique_isBlochMBESol`, `existsUnique_isMBEDensitySol`, `isMBEDensitySol_of_pureEnsemble` |
| `Interaction.lean` | §1, §3 (`\eqref{intriad0}`–`\eqref{fg}`) | `short_time_maxwell_asymptotics`, `expVMat`, `expVVec`, `toInteraction`, `fromInteraction`, `isBlochMBESol_iff_isInteractionODESol` |
| `AveragingEstimates.lean` | §1, §4, §8.1 (`\eqref{qpp}`, `\eqref{Apav}`–`\eqref{Bt51}`) | `hasTimeAverage_pumping_exp`, `pumping_average_counterexample_of_neg_freq`, `hasAveragingResidualBound_interactionField`, `norm_interaction_sub_avg_le_order_sqrt` |
| `HarmonicStates.lean` | §5 (`\eqref{Sr1}`–`\eqref{trip}`, Remark `\ref{runif}`) | `IsHarmonicState`, `harmonicSet`, `harmonicBranchOne`, `harmonicBranchTwo`, `harmonicBranchPlus`, `isHarmonicState_iff_mem_union`, `eq_zero_of_isHarmonicState_neg_freq_counterexample`, `rotPhase_positive_sign_counterexample` |
| `LinearizedSpectra.lean` | §6 (`\eqref{J2}`–`\eqref{lam14}`) | `hasFDerivAt_avgField`, `avgJacobianMat`, `charpoly_two_smul_avgJacobianMat_branchOne`, `charpoly_smul_avgJacobianMat_branchTwo`, `re_p_mul_lamJ_neg_iff`, `eigenvalue_missing_half_counterexample`, `eigenvalue_coalescence_witness` |
| `TubularMeasure.lean` | §7, App. C (`\eqref{Sr2e}`, `\eqref{slo}`) | `tubularNeighborhood`, `volume_tubularNeighborhood`, `volume_euclideanTubularNeighborhood`, `volume_harmonicSet` |
| `AveragedWellPosedness.lean` | §4, §7 (`\eqref{aveq}`) | `IsAveragedODESol`, `IsAveragedODESol.norm_S_const`, `IsAveragedODESol.maxwell_norm_sq_le`, `existsUnique_isAveragedODESol` |
| `Attraction.lean` | §7 (`\eqref{max}`, Lemma `\ref{lat}`, `\eqref{Drd2}`) | `spectralGapNu`, `spectral_gap_branchPlus`, `anchoredLyap`, `branchPlus_exponential_attraction`, `infDist_harmonicBranchPlus_le` |
| `MainTheorem.lean` | §1, §8.2 (Theorem `\ref{t1}`, lines 669–678) | `main_theorem_part1_bloch`, `main_theorem_part1_density`, `main_theorem_part2_bloch`, `main_theorem_part2_density`, `main_theorem_part2_nonvacuity`, `counterexample_apriori_blowup_without_ratio`, `counterexample_asymptotics_fail_without_ratio`, `steady_state_depends_on_ratio` |

See `## Formalization Notes` for five minor statement discrepancies identified and repaired during formalization.
