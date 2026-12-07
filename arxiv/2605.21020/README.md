# Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming Design and DoA Estimation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical model, definitions,
theorems, optimization formulations, and derivations of `arXiv:2605.21020v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or custom
axioms.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Ziang Liu, Zheyu
Wu, and Bruno Clerckx, *"Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing:
Transmit Beamforming Design and DoA Estimation"*, `arXiv:2605.21020v1`
(`main_now.tex`). Every item below is a repairable Case-1 statement
discrepancy; all main results, amended formulations, and downstream derivations are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Optimization Sense in Intermediate Procrustes Subproblems $\mathcal{P}8$ and $\mathcal{P}9$

- **Source location (`arXiv:2605.21020v1`)**: Section III-C1 (*Inner Loop Block Update — Update
  $\mathbf{X}$*), display equations (32) (`\label{eq:optxequ}`, Problem $\mathcal{P}8$,
  `main_now.tex:793–797`) and (33) (`\label{eq:optq}`, Problem $\mathcal{P}9$,
  `main_now.tex:799–803`).
- **Source statement**: Expanding the objective of subproblem $\mathcal{P}7$ (`\label{eq:optx}`,
  equation (30)) with $\boldsymbol{\Delta} \triangleq \rho\boldsymbol{\Gamma} + \mathbf{W}$ yields
  $$\mathrm{tr}(\mathbf{X}\mathbf{X}^H) - 2\,\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H
    \mathbf{X})) + \mathrm{tr}(\boldsymbol{\Delta}\boldsymbol{\Delta}^H)$$
  in equation (31). Dropping the constant trace terms and the factor $-2$, equations (32) and (33)
  write
  $$\mathcal{P}8:\quad \min_{\mathbf{X} \,:\, \mathbf{X}\mathbf{X}^H = \mathbf{R}_x}
    \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H \mathbf{X})), \qquad
    \mathcal{P}9:\quad \min_{\mathbf{Q} \,:\, \mathbf{Q}\mathbf{Q}^H = \mathbf{I}}
    \mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q})),$$
  where $\boldsymbol{\Psi} \triangleq \mathbf{R}_x^{1/2}\boldsymbol{\Delta}$, followed in
  equations (34)–(35) by $\mathbf{Q} = \mathbf{U}\mathbf{V}^H$ and
  $\mathbf{X} = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$ for $\boldsymbol{\Psi} =
  \mathbf{U}\boldsymbol{\Sigma}\mathbf{V}^H$.
- **Mathematical note**: Because the cross-term carries coefficient $-2 < 0$, minimizing
  $\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2$ in $\mathcal{P}7$ is equivalent to **maximizing**
  $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Delta}^H \mathbf{X}))$ and
  $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}))$ (or minimizing
  $-\mathfrak{R}(\mathrm{tr}(\cdot))$). The SVD formula $\mathbf{Q} = \mathbf{U}\mathbf{V}^H$ and
  $\mathbf{X} = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$ in equations (34)–(35) maximizes
  $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}))$ and is the true global minimizer of
  $\mathcal{P}7$, whereas minimizing $\mathfrak{R}(\mathrm{tr}(\boldsymbol{\Psi}^H \mathbf{Q}))$
  maximizes $\|\mathbf{X} - \boldsymbol{\Delta}\|_F^2$.
- **Formalization in Lean (`Papers/arxiv_2605_21020/BeamformingOptimization.lean`)**:
  - Counterexample: `Papers.arxiv_2605_21020.procrustes_min_trace_maximizes_frobeniusNormSq_witness`
    (for $\mathbf{R}_x = \mathbf{I}, \boldsymbol{\Delta} = \mathbf{I}$, $\mathbf{Q} = -\mathbf{I}$
    has strictly smaller trace inner product than $\mathbf{Q}^\star = \mathbf{I}$ but strictly
    larger $\mathcal{P}7$ objective).
  - Repair and unconditional global optimality over all $\mathbf{X}$ with
    $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$:
    `Papers.arxiv_2605_21020.re_trace_conjTranspose_mul_le_of_svd`,
    `Papers.arxiv_2605_21020.frobeniusNormSq_procrustesOptX_sub_le_of_mul_conjTranspose_eq`, and
    `Papers.arxiv_2605_21020.exists_procrustesOptX_globalMin_P7`.

### 2. Omitted Trace Power Bound in Inner-Loop Subproblem $\mathcal{P}5$

- **Source location (`arXiv:2605.21020v1`)**: Section III-C1 (*Inner Loop Block Update — Update
  $\mathbf{R}_x, \{t_k\}_{k=1}^{4K}$*), Problem $\mathcal{P}5$ (`\label{eq:optrxt}`, equation (28),
  `main_now.tex:755–765`).
- **Source statement**: Subproblem $\mathcal{P}5$ minimizes $\sum_{k=1}^{4K} \mu_k t_k$ over
  $\mathbf{R}_x \succeq \mathbf{0}$ and $\{t_k\}_{k=1}^{4K}$ subject only to the CRB epigraph LMIs
  $\begin{bmatrix}\mathbf{J}(\mathbf{R}_x) & \mathbf{e}_k \\ \mathbf{e}_k^\top & t_k\end{bmatrix}
  \succeq \mathbf{0}$, omitting both $\mathbf{R}_x = \mathbf{X}\mathbf{X}^H$ (from $\mathcal{P}4$)
  and the transmit power constraint $\mathrm{tr}(\mathbf{R}_x) \le P_T$.
- **Mathematical note**: Because $\mathbf{J}(\mathbf{R}_x)$ is positively homogeneous of degree $1$
  in $\mathbf{R}_x$, whenever a feasible pair $(\mathbf{R}_{x,0}, \mathbf{t}_0)$ exists with
  $\mathrm{tr}(\mathbf{R}_{x,0}) > 0$, rescaling $(\mathbf{R}_x, \mathbf{t}) =
  (c\mathbf{R}_{x,0}, c^{-1}\mathbf{t}_0)$ for $c > 0$ remains feasible for $\mathcal{P}5$, driving
  $\mathrm{tr}(\mathbf{R}_x) \to +\infty$ (violating $\mathrm{tr}(\mathbf{R}_x) \le P_T$) and the
  nonnegative weighted objective arbitrarily close to $0$ without attaining a finite minimizer.
  Restoring $\mathrm{tr}(\mathbf{R}_x) \le P_T$ recovers the well-posed digital SDP $\mathcal{P}11$.
- **Formalization in Lean (`Papers/arxiv_2605_21020/BeamformingOptimization.lean`)**:
  - Scaling invariance and unboundedness witness:
    `Papers.arxiv_2605_21020.isFeasibleP5_scale_of_homogeneous` and
    `Papers.arxiv_2605_21020.isFeasibleP5_unbounded_trace_and_obj_lt_eps`.
  - Repaired trace-bounded equivalence with $\mathcal{P}11$:
    `Papers.arxiv_2605_21020.isFeasibleDigitalSdp_iff_isFeasibleP5_and_trace_le`.

### 3. Non-Convexity of Subproblem $\mathcal{P}7$ in Convergence Analysis

- **Source location (`arXiv:2605.21020v1`)**: Section III-E (*Convergence Analysis*),
  `main_now.tex:1066`.
- **Source statement**: *"In the inner loop of Algorithm 1, the three subproblems $\mathcal{P}5$,
  $\mathcal{P}6$, and $\mathcal{P}7$ are both convex and thus can be solved to global optimality,
  ensuring that $f^t$ is non-increasing..."*
- **Mathematical note**: Subproblem $\mathcal{P}7$ imposes the quadratic equality constraint
  $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$, whose feasible set is non-convex whenever
  $\mathbf{R}_x \neq \mathbf{0}$ (for instance, at $\mathbf{R}_x = \mathbf{I}$, both $\mathbf{I}$
  and $-\mathbf{I}$ are feasible while their midpoint $\mathbf{0}$ is not). Nevertheless,
  $\mathcal{P}7$ admits an exact closed-form global minimizer via unitary Procrustes SVD, so the
  conclusion that each inner-loop block update achieves global optimality and keeps $f^t$
  monotonically non-increasing remains valid.
- **Formalization in Lean (`Papers/arxiv_2605_21020/BeamformingOptimization.lean`)**:
  - Counterexample to convexity of the $\mathcal{P}7$ feasible set:
    `Papers.arxiv_2605_21020.not_convex_procrustesFeasibleSet`.
  - Preserved global optimality and three-block monotonic descent:
    `Papers.arxiv_2605_21020.exists_procrustesOptX_globalMin_P7` and
    `Papers.arxiv_2605_21020.pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`.

### 4. Subproblem Label Typo in Complexity Analysis

- **Source location (`arXiv:2605.21020v1`)**: Section III-F (*Complexity Analysis*),
  `main_now.tex:1071`.
- **Source statement**: Attributes the dominating $(N+M)$-size LMI constraint and $\mathcal{O}(N^{6.5})$
  per-iteration interior-point SDP complexity to *"sub-problem $\mathcal{P}7$"*.
- **Mathematical note**: In the compiled problem numbering of Section III-C1, the $(N+M)$-size LMI
  constraint $\begin{bmatrix}\mathbf{I} & \mathbf{W} \\ \mathbf{W}^H & \mathrm{diag}(\mathbf{p})
  \end{bmatrix} \succeq \mathbf{0}$ belongs to subproblem $\mathcal{P}6$ (`\label{eq:optw}`,
  equation (29)), whereas $\mathcal{P}7$ (`\label{eq:optx}`, equation (30)) is the closed-form SVD
  update. The complexity scaling identity $\mathcal{O}(N^{6.5})$ for the $(N+M)$-size SDP block
  itself holds as stated (`Papers.arxiv_2605_21020.sdpInteriorPointComplexity_milacSubproblem`).

### 5. Index Placement (Transposition) in Fractional 2D-DFT Matrix (Equation (43))

- **Source location (`arXiv:2605.21020v1`)**: Section IV-B (*Fractional 2D DFT for DoA Estimation*),
  equation (43) (`\label{eq:2ddft_L}`, `main_now.tex:1132–1135`).
- **Source statement**: Defines the $(n, n')$-th entry of the fractional 2D DFT matrix
  $\mathbf{F}_{\mathsf{DFT},\ell}$ at snapshot $\ell$ by
  $$f_{n, n', \ell} = \frac{1}{\sqrt{N}}
    e^{-j 2\pi \frac{n_x - 1}{N_x}\left(n'_x - 1 + \frac{\ell_x - 1}{L_x}\right)}
    e^{-j 2\pi \frac{n_y - 1}{N_y}\left(n'_y - 1 + \frac{\ell_y - 1}{L_y}\right)}.$$
- **Mathematical note**: In this literal formula, the fractional shift $(\ell_x - 1)/L_x$ and
  $(\ell_y - 1)/L_y$ multiplies the **row** index $(n_x - 1, n_y - 1)$ rather than the **column**
  (antenna) index $(n'_x - 1, n'_y - 1)$. Consequently,
  $\mathbf{F}_{\mathsf{DFT},\ell} = \mathbf{\Phi}_\ell \mathbf{F}_{\mathsf{DFT}}$ for a diagonal
  unit-modulus matrix $\mathbf{\Phi}_\ell$, so for every received vector $\mathbf{r}$ and every
  output bin $n$, the output energy $|(\mathbf{F}_{\mathsf{DFT},\ell}\mathbf{r})_n|^2 =
  |(\mathbf{F}_{\mathsf{DFT}}\mathbf{r})_n|^2$ is completely independent of the snapshot $\ell$
  and does not refine the spatial-frequency grid. Transposing the matrix (swapping $n$ and $n'$ so
  the fractional shift multiplies the antenna index) yields
  $\mathbf{F}_{\mathsf{DFT},\ell}^{\mathrm{shift}} = \mathbf{F}_{\mathsf{DFT},\ell}^\top =
  \mathbf{F}_{\mathsf{DFT}} \mathbf{\Phi}_\ell$, which remains unitary, admits an exact lossless
  reciprocal MiLAC scattering realization at every snapshot, and achieves exact noiseless peak
  alignment on the refined fractional grid.
- **Formalization in Lean (`Papers/arxiv_2605_21020/ReceiverDoa.lean`)**:
  - Literal spectrum-invariance proof (counterexample to fractional grid refinement):
    `Papers.arxiv_2605_21020.fracDftMatrix2D_eq_fracPhaseDiag_mul`,
    `Papers.arxiv_2605_21020.norm_fracDftMatrix2D_mulVec_eq`, and
    `Papers.arxiv_2605_21020.norm_fracDftMatrix2D_mulVec_sq_eq`.
  - Repaired transposed matrix, unitarity, MiLAC realizability, and exact peak alignment:
    `Papers.arxiv_2605_21020.fracDftMatrix2DShift`,
    `Papers.arxiv_2605_21020.rxFracDftShiftMilacTransfer_mem_rxMilacFeasibleSet`,
    `Papers.arxiv_2605_21020.norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak`, and
    `Papers.arxiv_2605_21020.norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak_estPsiRad`.

### 6. Missing Factor of $\pi$ in Electrical-Angle Estimators (Equation (46))

- **Source location (`arXiv:2605.21020v1`)**: Section IV-B, equation (46) (`main_now.tex:1154–1159`).
- **Source statement**: Estimates the electrical angles from the peak bin
  $(\widehat{n}_k, \widehat{\ell}_k)$ as
  $$\widehat{\psi}_{x,k} = \mathrm{mod}\!\left(2\left(\frac{\widehat{n}_{x,k}-1}{N_x} +
    \frac{\widehat{\ell}_{x,k}-1}{N_x L_x}\right) + 1, 2\right) - 1, \quad
    \widehat{\psi}_{y,k} = \mathrm{mod}\!\left(2\left(\frac{\widehat{n}_{y,k}-1}{N_y} +
    \frac{\widehat{\ell}_{y,k}-1}{N_y L_y}\right) + 1, 2\right) - 1,$$
  and substitutes these directly into equation (47) (`main_now.tex:1161–1164`) to invert
  equation (1) (`\label{eq:psi_xy}`, where $\psi_{x,k} = \kappa d_x \sin\vartheta_k \cos\varphi_k$,
  $\psi_{y,k} = \kappa d_y \sin\vartheta_k \sin\varphi_k$ are in radians, ranging in $[-\pi, \pi)$ at
  half-wavelength spacing).
- **Mathematical note**: The literal expressions in equation (46) lie in $[-1, 1)$ (cycles per
  half-wavelength, i.e., $\psi / \pi$) and omit a factor of $\pi$ needed to match the radian
  electrical angles $\psi_{x,k}, \psi_{y,k} \in [-\pi, \pi)$ expected by equation (47) (which
  divides by $\kappa = 2\pi/\lambda$). Multiplying equation (46) by $\pi$ yields
  $\widehat{\psi}_{x,k}^{\mathrm{rad}} = \pi \widehat{\psi}_{x,k}$ and
  $\widehat{\psi}_{y,k}^{\mathrm{rad}} = \pi \widehat{\psi}_{y,k}$, which recover
  $(\psi_{x,k}, \psi_{y,k})$ and $(\vartheta_k, \varphi_k)$ exactly on matched fractional bins.
- **Formalization in Lean (`Papers/arxiv_2605_21020/ReceiverDoa.lean`)**:
  - Concrete counterexample showing literal `estPsiX` disagrees with `psiX` and causes `estTheta`
    to evaluate to $\arcsin(1/(2\pi)) \neq \pi/6$ at half-wavelength spacing:
    `Papers.arxiv_2605_21020.estTheta_literal_estPsi_ne_counterexample`.
  - Repaired radian estimators and end-to-end exact recovery:
    `Papers.arxiv_2605_21020.estPsiXRad`, `Papers.arxiv_2605_21020.estPsiYRad`,
    `Papers.arxiv_2605_21020.estPsiXRad_of_psiX`, `Papers.arxiv_2605_21020.estPsiYRad_of_psiY`,
    and `Papers.arxiv_2605_21020.estTheta_estPhi_estPsiRad_eq`.

### 7. Single-Argument $\arctan$ Azimuth Quadrant Restriction (Equation (47))

- **Source location (`arXiv:2605.21020v1`)**: Section IV-B, equation (47) (`main_now.tex:1161–1164`),
  paired with the domain declaration $\varphi_k \in [0, 2\pi)$ in Section II-A (`main_now.tex:373`).
- **Source statement**: Computes $\widehat{\varphi}_k = \arctan\!\left(\frac{\widehat{\psi}_{y,k}
  d_x}{\widehat{\psi}_{x,k} d_y}\right)$.
- **Mathematical note**: Because the principal branch of single-argument $\arctan$ takes values in
  $(-\pi/2, \pi/2)$, equation (47) recovers $\varphi_k$ exactly on $(-\pi/2, \pi/2)$ (with
  $\vartheta_k \in (0, \pi/2]$), but aliases azimuth angles in $[\pi/2, 3\pi/2]$ by $\pm\pi$ (and
  requires a two-argument $\operatorname{atan2}$ to cover all of $[0, 2\pi)$).
- **Formalization in Lean (`Papers/arxiv_2605_21020/ReceiverDoa.lean`)**:
  - Counterexample at $(\vartheta, \varphi) = (\pi/4, \pi)$ where the denominator is nonzero yet
    `estPhi` returns $0 \neq \pi$: `Papers.arxiv_2605_21020.estPhi_pi_ne_pi`.
  - Exact recovery on $(-\pi/2, \pi/2)$: `Papers.arxiv_2605_21020.estPhi_psiX_psiY`.

## Source & Attribution

- **Title**: *Microwave Linear Analog Computer (MiLAC)-Aided MIMO Radar Sensing: Transmit Beamforming Design and DoA Estimation*
- **Author(s)**: Ziang Liu, Zheyu Wu, Bruno Clerckx
- **Copyright**: Copyright © 2026 Ziang Liu, Zheyu Wu, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21020 (`arXiv:2605.21020v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All deductive mathematical definitions, lemmas, propositions, theorems, optimization reformulations,
and appendix derivations from `arXiv:2605.21020v1` are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Empirical simulation plots and numerical experiments
in Section V (Figures 4–10) are not mathematical proofs and are outside the formalization scope,
except for the analytical digital 2D-DFT floating-point complexity derivation in Section V-B1,
which is formalized in `ReceiverDoa.lean`. Minor Case-1 statement discrepancies identified during
formalization are documented with explicit counterexamples and amended formulations in
`## Formalization Notes`.

1. **Uniform Planar Array (UPA) Geometry and Steering Derivatives (Section II-A and Appendix A)**:
   - Wavenumber $\kappa = 2\pi / \lambda$, electrical angles
     $\psi_{x,k} = \kappa d_x \sin(\vartheta_k)\cos(\varphi_k)$ and
     $\psi_{y,k} = \kappa d_y \sin(\vartheta_k)\sin(\varphi_k)$, and
     1-indexed ceiling/remainder coordinates $n_y = \lceil n / N_x \rceil$,
     $n_x = n - (n_y - 1) N_x$.
   - 1D and 2D Kronecker steering vectors
     $\boldsymbol{a}(\psi_x, \psi_y) = \boldsymbol{a}_y(\psi_y) \otimes \boldsymbol{a}_x(\psi_x)$,
     per-target round-trip steering matrices
     $\mathbf{A}_k(\psi_x, \psi_y) = \boldsymbol{b}(\psi_x, \psi_y)\boldsymbol{a}^\top(\psi_x,
     \psi_y)$, and the composite round-trip steering matrix
     $\mathbf{A} = \frac{1}{2}\sum_{k=1}^K \alpha_{r,k}\mathbf{A}_k(\psi_{x,k}, \psi_{y,k})$.
   - Full calculus (`HasDerivAt`) and Kronecker-product algebraic proofs of all Appendix A
     identities (`\label{appendix_derivative}`, equations (48)–(61)), including
     $\frac{\partial \mathbf{a}}{\partial \psi_x} = \mathbf{D}_{\psi_x}\mathbf{a}$,
     $\frac{\partial \mathbf{a}}{\partial \psi_y} = \mathbf{D}_{\psi_y}\mathbf{a}$,
     $\frac{\partial \mathbf{A}}{\partial \psi_x} = \mathbf{D}_{\psi_x}\mathbf{A} +
     \mathbf{A}\mathbf{D}_{\psi_x}$,
     $\frac{\partial \mathbf{A}}{\partial \psi_y} = \mathbf{D}_{\psi_y}\mathbf{A} +
     \mathbf{A}\mathbf{D}_{\psi_y}$, and the chain-rule physical-angle derivatives
     $\dot{\mathbf{A}}_{\vartheta_k}$ and $\dot{\mathbf{A}}_{\varphi_k}$.
2. **Multiport MiLAC Microwave Network and Beamforming Feasible Sets (Sections II-B, II-C, II-D)**:
   - Admittance-to-scattering matrix relation
     $\boldsymbol{\Theta} = (\mathbf{I} + Z_0\mathbf{Y})^{-1}(\mathbf{I} - Z_0\mathbf{Y})$, losslessness ($\boldsymbol{\Theta}^H \boldsymbol{\Theta} =
     \mathbf{I}$), reciprocity ($\boldsymbol{\Theta} = \boldsymbol{\Theta}^\top$), and transfer
     matrix extraction $\mathbf{F}_{\mathsf{MiLAC}} = \frac{1}{2}[\boldsymbol{\Theta}]_{M+1:M+N,
     1:M}$.
   - Full set equalities among the scattering-matrix transmit beamforming set,
     the spectral-norm contraction beamforming set (`\label{MiLAC2}`, linked directly to canonical
     `Matrix.Norms.L2Operator` $\|\mathbf{F}\|_2 \le 1$ via symmetric unitary dilation in
     `PaperLib.Analysis.Matrix.SymmetricUnitaryDilation`), and the Gram-LMI beamforming set
     $\mathcal{W}_{\mathsf{MiLAC}} = \{\mathbf{W} \mid \mathbf{W}^H \mathbf{W} \preceq
     \mathrm{diag}(\mathbf{p}),\, \mathbf{1}^\top \mathbf{p} \le P_T\}$.
   - Canonical Frobenius-norm characterization of the digital beamforming set
     $\mathcal{W}_{\mathsf{Digital}} = \{\mathbf{W} \mid \|\mathbf{W}\|_F^2 \le P_T\}$, and exact
     $\leftrightarrow$ spectral-norm/PSD characterizations of the receiver-side MiLAC feasible set
     `\label{eq:milac_2DDFT}` ($\|\mathbf{V}_{\mathsf{MiLAC}}\|_2 \le 1/2$).
3. **Multi-Target Fisher Information Matrix and CRB Equivalence (Sections III-A and III-B)**:
   - Noise-free received signal $\boldsymbol{\mu} = \mathbf{A}\mathbf{W}\mathbf{S}$ and its
     derivatives with respect to $\vartheta_k, \varphi_k, \mathfrak{R}\{\alpha_{r,k}\},
     \mathfrak{I}\{\alpha_{r,k}\}$ (`\label{eq:76}`, `\label{eq:76a}`–`\label{eq:76c}`).
   - Equivalence between the raw-observation FIM entry formula and the
     transmit-covariance trace formula
     $[\mathbf{J}]_{i,j} = \frac{2L}{\sigma_r^2}\mathfrak{R}\{\mathrm{tr}(\frac{\partial
     \mathbf{A}^H}{\partial \xi_i}\frac{\partial \mathbf{A}}{\partial \xi_j}\mathbf{R}_x)\}$ under orthogonal waveforms $\mathbf{S}\mathbf{S}^H = L\mathbf{I}$,
     together with the $2 \times 2$ block decomposition, symmetry,
     $\mathbb{R}$-linearity, and positive semidefiniteness of $\mathbf{J}$.
   - **Theorem 1**: for $M = N$,
     $$\mathcal{R}_{\mathsf{MiLAC}} = \mathcal{R}_{\mathsf{Digital}} =
       \{\mathbf{R}_x \succeq \mathbf{0} \mid \mathrm{tr}(\mathbf{R}_x) \le P_T\},$$
     and consequently MiLAC-aided and fully-digital transmit beamforming achieve the same set of
     FIMs and the same optimal CRB value over the positive-definite FIM regime
     $\mathbf{J}(\mathbf{W}\mathbf{W}^H) \succ \mathbf{0}$.
   - **Remark 1**: any full-power MiLAC beamformer
     ($\|\mathbf{W}\|_F^2 = P_T$) has mutually orthogonal columns
     ($\mathbf{W}^H \mathbf{W} = \mathrm{diag}(\mathbf{p})$), establishing strict inclusion
     $\mathcal{W}_{\mathsf{MiLAC}} \subsetneq \mathcal{W}_{\mathsf{Digital}}$ for any nonempty
     antenna array and $M \ge 2$ waveforms with $P_T > 0$.
4. **Transmit Beamforming SDP, PDD Algorithm, and Procrustes SVD Solution (Sections III-C to III-F)**:
   - Schur-complement LMI equivalences for the CRB epigraph blocks and the
     MiLAC Gram constraint, automatic positive definiteness of $\mathbf{J}$
     from the CRB epigraph LMIs (`posDef_of_forall_posSemidef_crbEpigraphBlock`), and exact `sInf`
     equivalence across $\mathcal{P}1$, $\mathcal{P}2$, $\mathcal{P}11$, and $\mathcal{P}10$.
   - Variable-splitting Problem $\mathcal{P}3$, PDD augmented Lagrangian
     Problem $\mathcal{P}4$, inner-loop subproblems
     $\mathcal{P}5$ and $\mathcal{P}6$, and the unitary
     Procrustes update $\mathcal{P}7$–$\mathcal{P}9$ with unconditional existence and global optimality of the closed-form SVD
     solution $\mathbf{X}^\star = \mathbf{R}_x^{1/2}\mathbf{U}\mathbf{V}^H$
     over all $\mathbf{X}$ satisfying $\mathbf{X}\mathbf{X}^H = \mathbf{R}_x$.
   - Outer-loop dual multiplier update and geometric penalty decay (Algorithm 1
     `\label{alg:milac_beamforming}`), three-block monotonic inner-loop descent (Section III-E),
     interior-point SDP complexity scaling $\mathcal{O}(N^{6.5})$ (Section III-F), equivalence
     between the MiLAC SDP ($\mathcal{P}2$) and the digital SDP ($\mathcal{P}11$, Algorithm 2 `\label{alg:digital_beamforming}`), and Case-1 counterexample
     witnesses for $\mathcal{P}8$/$\mathcal{P}9$, $\mathcal{P}5$, and $\mathcal{P}7$ (`## Formalization Notes`).
5. **Receiver-Side MiLAC 2D-DFT and Fractional 2D-DFT DoA Estimation (Section IV and Section V-B1)**:
   - Normalized 1D and 2D DFT matrices (`\label{eq:2ddft}`, built on canonical `Matrix.dftMatrix`),
     Kronecker factorization $\mathbf{F}_{\mathsf{DFT}} = \mathbf{F}_{\mathsf{DFT},y} \otimes
     \mathbf{F}_{\mathsf{DFT},x}$, symmetry, and unitarity
     $\mathbf{F}_{\mathsf{DFT}}^H \mathbf{F}_{\mathsf{DFT}} = \mathbf{I}$.
   - Closed-form lossless reciprocal scattering matrix
     $\boldsymbol{\Theta} = \begin{bmatrix} \mathbf{0} & \mathbf{F}_{\mathsf{DFT}}^\top \\
     \mathbf{F}_{\mathsf{DFT}} & \mathbf{0} \end{bmatrix}$ achieving zero
     Frobenius-norm approximation error at $\beta = 2$ for Problem $\mathcal{P}12$, with strict positivity for $|\beta| < 2$.
   - Multi-snapshot fractional 2D DFT matrix $\mathbf{F}_{\mathsf{DFT},\ell}$: proof of snapshot energy-spectrum invariance for the literal formula together
     with the repaired transposed fractional 2D-DFT matrix `fracDftMatrix2DShift`, its unitarity,
     exact lossless reciprocal MiLAC realization, and exact single-target peak alignment.
   - Sequential peak detection (equation (45)), modulo-$2$ electrical-angle estimators
     $\widehat{\psi}_{x,k}, \widehat{\psi}_{y,k}$ (equation (46)) and their repaired radian-scaled
     versions `estPsiXRad`, `estPsiYRad`, physical azimuth and elevation angle inversion
     $\widehat{\varphi}_k, \widehat{\vartheta}_k$ (equation (47)) with exact round-trip recovery
     and quadrant/scaling counterexamples (`## Formalization Notes`), and digital 2D-DFT floating-point
     complexity $\frac{34}{9} L N \log_2(N)$ (Section V-B1).
6. **End-to-End Intended-Domain Non-Vacuity**:
   - Concrete $2 \times 2$ UPA ($N_x = 2, N_y = 2, N = 4$, $K = 1$ target at half-wavelength spacing)
     witness simultaneously verifying strict positive definiteness of the physical $4 \times 4$ FIM,
     feasibility of both $\mathcal{P}2$ and $\mathcal{P}11$, orthogonal waveforms, and exact
     receiver-side MiLAC 2D-DFT realization (`intended_domain_upa_2x2_nonvacuity`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.21020v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable Matrix Dilation & Gram Equivalence Foundation | `PaperLib.Analysis.Matrix.SymmetricUnitaryDilation` | `Matrix.exists_unitary_rectangular_svd`, `Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_exists_isSymm_unitary`, `Matrix.l2_opNorm_le_one_iff_exists_isSymm_unitary`, `Matrix.mul_conjTranspose_eq_iff_exists_unitary_mul_right`, `Matrix.mul_conjTranspose_eq_iff_exists_sqrt_mul_unitary` |
| Section II-A & Appendix A (`\label{sec:sys}`, eqs. (1)–(6), (18), (48)–(61)) | `Papers.arxiv_2605_21020.ArraySteering` | `wavenumber`, `psiX`, `psiY`, `gridCoordX`, `gridCoordY`, `steeringVecX`, `steeringVecY`, `steeringVec2D`, `roundTripSteering`, `compositeSteering`, `derivGenPsiX`, `derivGenPsiY`, `roundTripDerivPsiX`, `roundTripDerivPsiY`, `roundTripDerivTheta`, `roundTripDerivPhi`, `hasDerivAt_targetRoundTripSteering_theta`, `hasDerivAt_targetRoundTripSteering_phi` |
| Sections II-B, II-C, II-D & III-B (`\label{subsec:milac_model}`, eqs. (8)–(13), (15), (23)) | `Papers.arxiv_2605_21020.MilacNetwork` | `scatteringMatrix`, `IsLosslessScattering`, `IsReciprocalScattering`, `milacTransferMatrix`, `antiDiagScattering`, `milacBeamformingSetScattering_eq_contraction`, `milacBeamformingSetScattering_eq_milacBeamformingSet`, `mem_milacBeamformingSetContraction_iff_l2_opNorm`, `frobeniusNormSq_eq_frobenius_norm_sq`, `mem_rxMilacFeasibleSet_iff_l2_opNorm`, `milacCovarianceSet_eq_digitalCovarianceSet`, `milacCovarianceSet_eq_psdTraceBoundedSet`, `milacBeamformingSet_ssubset_digitalBeamformingSet_of_two_le_card` |
| Sections II-A, II-D, III-A & III-B (`\label{eq:rx_signal}`, eqs. (7), (14), (16)–(22)) | `Papers.arxiv_2605_21020.FisherCrb` | `rfSourceSignal`, `txAntennaSignal`, `IsOrthogonalWaveform`, `rxSignal`, `rxMilacOutput`, `ParamIdx`, `noiselessSignal`, `compositeParamDeriv`, `fimFromSignal`, `fimFromCov`, `fimFromSignal_signalParamDeriv_eq_fimFromCov`, `fimFromCov_eq_fromBlocks`, `posSemidef_fimFromCov`, `crbMatrix`, `crbTraceCov`, `weightedCrbCov`, `crbTraceCov_pos_of_posDef`, `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_digitalBeamformingSet`, `sInf_crbTraceCov_posDef_milacBeamformingSet_eq_psdTraceBoundedSet` |
| Sections III-C, III-D, III-E & III-F (`\label{eq:opt}`–`\label{eq:opt5_rs}`, Algorithms 1 & 2, eqs. (24)–(38)) | `Papers.arxiv_2605_21020.BeamformingOptimization` | `crbEpigraphBlock`, `posSemidef_crbEpigraphBlock_iff`, `posDef_of_forall_posSemidef_crbEpigraphBlock`, `milacLmiBlock`, `posSemidef_milacLmiBlock_iff`, `IsFeasibleP1`, `IsFeasibleP2`, `IsFeasibleP3`, `pddAugLagObj`, `isFeasibleP5_unbounded_trace_and_obj_lt_eps`, `procrustesPsi`, `procrustesOptQ`, `procrustesOptX`, `exists_procrustesOptX_globalMin_P7`, `not_convex_procrustesFeasibleSet`, `procrustes_min_trace_maximizes_frobeniusNormSq_witness`, `pddDualUpdate`, `pddPenaltyUpdate`, `pddAugLagObj_threeBlock_descent_of_mul_conjTranspose_eq`, `sdpInteriorPointComplexity_milacSubproblem`, `IsFeasibleDigitalSdp`, `sInf_weightedAuxObj_isFeasibleP2_eq_sInf_weightedCrbObj_isFeasibleP1`, `sInf_weightedAuxObj_isFeasibleP2_eq_isFeasibleDigitalSdp`, `sInf_weightedAuxObj_isFeasibleDigitalSdp_eq_sInf_weightedCrbObj_isFeasibleP10` |
| Section IV & Section V-B1 (`\label{sec:receiver}`, eqs. (39)–(47)) | `Papers.arxiv_2605_21020.ReceiverDoa` | `dftMatrix1D`, `dftMatrix2D`, `dftMatrix2D_eq_kronecker`, `conjTranspose_dftMatrix2D_mul_self`, `dftApproxLoss`, `rxDftScattering`, `rxDftMilacTransfer`, `dftApproxLoss_rxDftMilacTransfer`, `fracDftMatrix2D`, `norm_fracDftMatrix2D_mulVec_sq_eq`, `fracDftMatrix2DShift`, `norm_fracDftMatrix2DShift_mulVec_steeringVec2D_peak`, `IsSequentialPeakSeq`, `estPsiX`, `estPsiY`, `estPsiXRad`, `estPsiYRad`, `estPhi`, `estTheta`, `estTheta_estPhi_estPsiRad_eq`, `estTheta_literal_estPsi_ne_counterexample`, `estPhi_pi_ne_pi`, `mul_digital2DDftSnapshotComplexity_eq_digitalFrac2DDftComplexity` |
| Paper Umbrella & End-to-End Integration | `Papers.arxiv_2605_21020` | `sInf_weightedAuxObj_compositeFim_milac_eq_digital`, `sInf_weightedCrb_compositeFim_P1_eq_P2_eq_P11_eq_P10`, `intended_domain_upa_2x2_fim_posDef`, `intended_domain_upa_2x2_nonvacuity` |
