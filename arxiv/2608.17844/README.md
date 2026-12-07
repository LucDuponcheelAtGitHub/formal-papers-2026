# Formalization of `arXiv:2608.17844v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, multilevel block-Toeplitz (MBT) fast Fourier
transform commutation theorems, block-diagonal normal-equation preconditioning, and active
impedance coupling predictors from Harald Hultin, Lucas Åkerstedt, and B. L. G. Jonsson,
*"Investigation of the Asymptotic Properties of Active Impedance in Large Finite Array Antennas"*
(`arXiv:2608.17844v2`).

## Source & Attribution

- **Title**: *Investigation of the Asymptotic Properties of Active Impedance in Large Finite Array Antennas*
- **Author(s)**: Harald Hultin, Lucas Åkerstedt, B. L. G. Jonsson
- **Copyright**: Copyright © 2026 Harald Hultin, Lucas Åkerstedt, B. L. G. Jonsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17844 (`arXiv:2608.17844v2`); arXiv physics.comp-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All main mathematical derivations in `arXiv:2608.17844v2` hold and are formalized in full under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with joint intended-domain
non-vacuity verified on a $3 \times 3$ planar regular array with finite margin in
`Papers.arxiv_2608_17844.exists_planar3x3_mom_and_scattering_model`. Below we record four minor,
locally repairable statement discrepancies in `bare_jrnl.tex` (`arXiv:2608.17844v2`), each
accompanied by a public counterexample theorem and a sharp amended theorem.

### 1. Subscript Order in Middle Sum of `eq:precondA` (`bare_jrnl.tex:382`, `arXiv:2608.17844v2`)

- **Compiled statement**: Equation `eq:precondA` (`bare_jrnl.tex:382`) writes
  $$[P_A]_{i,i} = \sum_{j=1}^{N^{[2]} N^{[1]}} [Z_A^{\mathrm{H}}]_{j,i} [Z_A]_{j,i} =
    \sum_{j=1}^{N^{[2]} N^{[1]}} [Z_A^*]_{i,j} [Z_A]_{j,i}.$$
- **Formalization note**: For a partitioned matrix $Z_A$, the $(i, i)$ diagonal block of
  $Z_A^{\mathrm{H}} Z_A$ is $\sum_j [Z_A^{\mathrm{H}}]_{i,j} [Z_A]_{j,i} =
  \sum_j ([Z_A]_{j,i})^{\mathrm{H}} [Z_A]_{j,i}$. Under reciprocity symmetry
  $Z_A^{\mathrm{T}} = Z_A$, $([Z_A]_{j,i})^{\mathrm{H}} = [Z_A^*]_{i,j}$, so the outer equality
  $[P_A]_{i,i} = \sum_j [Z_A^*]_{i,j} [Z_A]_{j,i}$ (also illustrated in Fig. 2, `fig:PAcalc`)
  holds identically. However, if $[Z_A^{\mathrm{H}}]_{j,i}$ is read literally as the $(j, i)$
  block of $Z_A^{\mathrm{H}}$ rather than $([Z_A]_{j,i})^{\mathrm{H}}$, it equals
  $([Z_A]_{i,j})^{\mathrm{H}} = [Z_A^*]_{j,i}$, which differs from $[Z_A^*]_{i,j}$ whenever
  off-diagonal element blocks are non-symmetric (as in Figs. 1–2).
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2608_17844.exists_isSymm_precondBlockA_ne_swapped_conjTranspose`
  - Amended identities: `Papers.arxiv_2608_17844.precondBlockA_eq_sum_conjTranspose`,
    `Papers.arxiv_2608_17844.precondBlockA_eq_sum_map_star_of_isSymm`

### 2. Near-Field $\ell_2$-Norm Monotonicity (`bare_jrnl.tex:702`, `arXiv:2608.17844v2`)

- **Compiled statement**: In Appendix B (`app:scaling`, `bare_jrnl.tex:702`), after decomposing
  the scattering matrix as $S = S_L + S_W$ into close (strong) and far (weak) couplings, the prose
  writes:
  *"Given that \eqref{eq:S2Z} is well defined, $\|S\|_2 < 1 \implies \|S_L\|_2 < 1$. Therefore
  $\mathbb{I} - S_L$ is invertible."*
- **Formalization note**: Banded entrywise truncation in the Euclidean $\ell_2$ operator norm is
  not contractive in general: even for a passive, real-symmetric $3 \times 3$ Toeplitz scattering
  matrix $S$ with strictly decaying coupling magnitudes $|s_0| > |s_1| > |s_2| > 0$ and
  $\|S\|_2 < 1$, the distance-$\le 1$ near-field truncation $S_L$ can satisfy $\|S_L\|_2 \ge 1$
  with $\mathbb{I} - S_L$ singular. Invertibility of $\mathbb{I} - S_L$ and all downstream
  perturbation bounds hold under either the explicit coercivity condition
  $\|(\mathbb{I} - S_L) u\|_2 \ge G_2 \|u\|_2$ already stated at `bare_jrnl.tex:697` or the
  asymptotic small-tail condition $\|S\|_2 + \|S_W\|_2 < 1$.
- **Lean declarations**:
  - Counterexample:
    `Papers.arxiv_2608_17844.exists_isSymm_toeplitz_opNorm_lt_one_nearField_not_isUnit`
  - Amended theorems: `Papers.arxiv_2608_17844.opNorm_nearField_lt_one_of_opNorm_add_lt_one`,
    `Papers.arxiv_2608_17844.norm_passiveImpedance_sub_zetaL_le`

### 3. Operator Factor on the Right-Hand Side of `eq:ZAexp` (`bare_jrnl.tex:698-701`, `arXiv:2608.17844v2`)

- **Compiled statement**: Equation `eq:ZAexp` in Appendix B (`app:scaling`,
  `bare_jrnl.tex:698-701`) writes, for center-element boresight active impedance,
  $$\|\hat{e}_c^{\mathrm{T}} Z_a - \hat{e}_c^{\mathrm{T}} Z_0 I_{p,c}^{-1} \zeta_L I_p\|_2
    \le G_3 \|\hat{e}_c^{\mathrm{T}} I_{p,c}^{-1} S_W I_p\|_2.$$
- **Formalization note**: Although `v2` restored the $I_{p,c}^{-1}$ prefactor, the exact
  perturbation is $Z_p - Z_0 \zeta_L = 2 Z_0 (\mathbb{I} - S)^{-1} S_W (\mathbb{I} - S_L)^{-1}$,
  so $S_W$ acts on $(\mathbb{I} - S_L)^{-1} I_p$ rather than directly on $I_p$ (and is multiplied
  on the left by the matrix $(\mathbb{I} - S)^{-1}$ rather than $\hat{e}_c^{\mathrm{T}}$ alone).
  On a finite $7$-element symmetric array at normalized boresight $I_p = (1, \dots, 1)^{\mathrm{T}}$,
  boundary asymmetry makes $(\mathbb{I} - S_L)^{-1} I_p$ non-constant, allowing a symmetric
  far-field matrix $S_W$ to satisfy $S_W I_p = 0$ (hence both
  $\hat{e}_c^{\mathrm{T}} I_{p,c}^{-1} S_W I_p = 0$ and $\|S_W I_p\|_2 = 0$) while
  $Z_{a,c} \ne Z_0 I_{p,c}^{-1} (\hat{e}_c^{\mathrm{T}} \zeta_L I_p)$. Replacing the right-hand
  side by $G_3 \|S_W (\mathbb{I} - S_L)^{-1} I_p\|_2 \le (G_3 / G_2) \|S_W\|_2 \|I_p\|_2$
  restores the inequality and preserves the linear $\|S_W\|_2$ scaling conclusion of
  `bare_jrnl.tex:702`.
- **Lean declarations**:
  - Counterexample:
    `Papers.arxiv_2608_17844.exists_boresight_activeImpedance_not_le_mul_norm_mulVec`
  - Amended theorem: `Papers.arxiv_2608_17844.norm_activeImpedance_center_sub_zetaL_le`

### 4. Eigenvalues of $Z^{\mathrm{H}} Z$ vs. Squared Eigenvalue Magnitudes of $Z$ (`bare_jrnl.tex:518`, `arXiv:2608.17844v2`)

- **Compiled statement**: In Section IV-A (`bare_jrnl.tex:518`), discussing the unpreconditioned
  normal matrix $Z^{\mathrm{H}} Z$, the prose remarks that its eigenvalues *"have the squared
  amplitude of those of $Z$"*.
- **Formalization note**: The eigenvalues of $Z^{\mathrm{H}} Z$ are the squared singular values of
  $Z$; for complex-symmetric ($Z^{\mathrm{T}} = Z$) but non-normal MoM matrices, $\sigma(Z^{\mathrm{H}} Z)$
  need not coincide with $\{|\lambda|^2 \mid \lambda \in \sigma(Z)\}$. However, for every square
  matrix $Z$ on a nonempty finite index set and every $\lambda \in \sigma(Z)$, Schur's norm
  inequality gives $|\lambda|^2 \le \|Z\|_2^2 = \max \sigma_{\mathbb{R}}(Z^{\mathrm{H}} Z)$,
  confirming that the largest eigenvalue of $Z^{\mathrm{H}} Z$ is always at least
  $\max_{\lambda \in \sigma(Z)} |\lambda|^2$.
- **Lean declarations**:
  - Counterexample:
    `Papers.arxiv_2608_17844.exists_isSymm_isUnit_spectrum_conjTranspose_mul_self_ne_sq`
  - Amended bound: `Papers.arxiv_2608_17844.norm_sq_le_opNorm_sq_of_mem_spectrum`

## Mathematical Scope

All formalized declarations live in `namespace Papers.arxiv_2608_17844` and are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized Sections**:
  - **Section II-A & Section III-B (`sec:MBT`, `sec:dataStruct`)**: partitioned MoM impedance
    matrix (`eq:Zblock`), 1-level and 2-level Multilevel Block-Toeplitz (MBT) structures, linear
    $O(N^{[2]} N^{[1]})$ unique-block scaling, 2-level MLFFT Kronecker operator (`eq:F2`),
    $(2N^{[2]}-1) \times (2N^{[1]}-1)$ block-circulant embedding and fast zero-padded vector and
    multi-excitation matrix multiplication (`eq:multL`, `eq:eqProb`), and the 4D data arrangement
    coordinate equivalence aligning dimensions 3 and 4 with the two FFT axes.
  - **Section II-B, Section II-C, Section III-A & Section IV-A (`sec:precond`, `sec:PCG`,
    `sec:precondcalc`, `sec:results`)**: left-preconditioned normal equations (`eq:precondTBBT`),
    self-adjointness, real nonnegative spectrum, and positive definiteness of $Z^{\mathrm{H}} Z$,
    normal-equation block product (`eq:Z2`), lowest-level block-diagonal preconditioner
    $P = \mathrm{diag}(P_A, P_C)$ (`eq:precondA`, `fig:PAcalc`, `eq:precond`), Hermitian positive
    definiteness, Cholesky factorization $P = L L^{\mathrm{H}}$, PCG split-preconditioned system
    via the principal square root $P^{-1/2}$ of $P^{-1}$, and spectral equality
    $\sigma(P^{-1} Z^{\mathrm{H}} Z) = \sigma(P^{-1/2} Z^{\mathrm{H}} Z P^{-\mathrm{H}/2})$.
  - **Section II-D & Appendix A (`sec:hermprop`, `app:herm`)**: general non-commutativity of the
    discrete Fourier transform with blockwise Hermitian conjugation, 1-level circulant conjugation
    (`eq:scalarC`, `eq:CHerm`, `eq:FHerm`), 1-level block-Fourier diagonalization, 1-level
    blockwise Hermitian conjugate commutation (`eq:FCC`, `eq:FHC`, `eq:FHC2`), and the 2-level MBT
    commutative Hermitian conjugate theorem (`eq:multCom`) enabling transform-domain evaluation of
    $Z_A^{\mathrm{H}} w$ from $\mathcal{F}^{[2]}(C_1^{[2]}(Z_A))$ alone.
  - **Section II-E, Section V & Appendix B (`sec:predict`, `sec:discussion`, `app:scaling`)**:
    port active and passive impedance equations (`eq:actZ`, `eq:actZmat`, `eq:passZ`), Active
    Reflection Coefficient (`eq:ARC`), relative error (`eq:xi`), exact ARC perturbation formula
    and the Section V amplifier safety-margin sensitivity example (`bare_jrnl.tex:586`),
    border-addition triangle-inequality bounds (`eq:badpred`) and $\xi_Z$ predictors (`eq:predZ`),
    planar phased-array ARC Fourier series and scan-angle coupling integrals (`eq:amitayPred`,
    `eq:amitayPredTheta`), scattering-to-impedance Cayley transform (`eq:S2Z`), strict
    $\ell_2$-passivity and Neumann series (`eq:neumann`), strong/weak coupling resolvent
    factorization (`eq:Sexp`), exact quadratic remainder and Lipschitz perturbation bounds for
    $Z_p$ and $Z_{a,c}$ (`eq:ZAexp`), $\xi_S$ predictor (`eq:predS`), and a joint non-vacuity
    witness on a $3 \times 3$ planar regular array with margin.
- **Empirical & CAD Simulation Sections**: Section III-C (solver workflow diagram), Section III-D
  (bowtie, Vivaldi, and body-of-revolution unit-cell geometries), and Section IV (MATLAB runtime
  scaling curves, solver RRMSE / condition-number table, and empirical finite-array coupling decay
  fits) report numerical simulations without additional mathematical theorem claims beyond the
  spectral and perturbation results formalized here.
- **Statement Discrepancies**: Four minor repairable statement discrepancies in `bare_jrnl.tex`
  are paired with explicit counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2608_17844.lean`: umbrella module re-exporting all submodules.
- `Papers/arxiv_2608_17844/BlockToeplitz1D.lean`: DFT matrices, 1-level and 2-level MLFFT
  Kronecker operators, 1-level block-Toeplitz circulant extensions, and 1-level Hermitian
  commutation (`eq:F2`, `eq:scalarC`–`eq:FHC2`, Appendix A `app:herm`).
- `Papers/arxiv_2608_17844/MultilevelToeplitz.lean`: 2-level MBT structure, linear block scaling,
  fast zero-padded MLFFT multiplication, 2-level Hermitian commutation, and 4D data arrangement
  (`eq:multL`, `eq:multCom`, `eq:eqProb`, `sec:dataStruct`).
- `Papers/arxiv_2608_17844/Preconditioner.lean`: partitioned MoM normal equations, lowest-level
  block-diagonal preconditioner $P = \mathrm{diag}(P_A, P_C)$, Cholesky factorization, PCG split
  preconditioning, and preconditioned spectral identities (`eq:Zblock`, `eq:precondTBBT`, `eq:Z2`,
  `eq:precondA`, `eq:precond`).
- `Papers/arxiv_2608_17844/PortCouplingFourier.lean`: port active/passive impedances, ARC and
  Section V sensitivity bounds, border-addition bounds, $\xi_Z$ predictors, and planar ARC Fourier
  / scan-angle integrals (`eq:actZ`–`eq:amitayPredTheta`, `sec:discussion`).
- `Papers/arxiv_2608_17844/CouplingPredictors.lean`: Cayley scattering-to-impedance conversion,
  Neumann series, strong/weak coupling resolvent factorizations and perturbation bounds, $\xi_S$
  predictor, discrepancy counterexamples and repairs, and $3 \times 3$ planar array non-vacuity
  (`eq:S2Z`, `eq:predS`, `eq:neumann`–`eq:ZAexp`, Appendix B `app:scaling`).
