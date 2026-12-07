# Formalization of arXiv:2608.19519v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. UV RG Flow Orientation in the Upper Half-Plane (`main.tex:149`, `fig1.pdf`)

In `main.tex` (`arXiv:2608.19519v1`), Section *RG invariants in the static model*, the one-loop renormalization-group equation (`main.tex:147`) is

$$\frac{d}{d\log\Lambda}\left(\frac{1}{J}\right) = \frac{1}{\pi}.$$

Setting $\ell = \log\Lambda$, every nonvanishing solution takes the form $J(\ell) = (\ell/\pi + f_{r0} - i f_i)^{-1}$ (`Papers.arxiv_2608_19519.rgTrajectory`) with constant RG invariant $f_i = -\mathrm{Im}(1/J) \neq 0$, tracing a circle centered at $c = i / (2 f_i)$ of radius $R = 1 / (2|f_i|)$ (`Papers.arxiv_2608_19519.rg_circle_trajectory`).

Immediately below `\label{rg}`, `main.tex:149` states:

> *"The flow in the UV (increasing the cutoff $\Lambda$) is along the counter-clockwise direction."*

Likewise, Figure 1 (`fig1.pdf`) draws an upper-half-plane RG circle ($\mathrm{Im}(J) > 0$, corresponding to $f_i > 0$) with its UV arrow oriented counter-clockwise.

#### Exact Orientation Calculation and Formal Counterexample

Differentiating $J(\ell)$ with respect to $\ell = \log\Lambda$ yields $J'(\ell) = -\frac{1}{\pi} J(\ell)^2$ (`Papers.arxiv_2608_19519.hasDerivAt_rgTrajectory`), and an explicit calculation (`Papers.arxiv_2608_19519.angularVelocity_rgTrajectory`) gives

$$\mathrm{Im}\!\left(\overline{J(\ell) - c}\, J'(\ell)\right) = -\frac{1}{2\pi f_i \bigl((\ell/\pi + f_{r0})^2 + f_i^2\bigr)}.$$

Consequently:

- In the **upper half-plane** ($f_i > 0$, $\mathrm{Im}(J) > 0$, as plotted in `fig1.pdf`), the signed angular velocity is strictly negative for all $\ell \in \mathbb{R}$, so increasing $\ell = \log\Lambda$ traverses the circle in the **clockwise** direction (`Papers.arxiv_2608_19519.angularVelocity_rgTrajectory_neg_of_pos`). Concretely, as $\ell$ runs from $-\infty$ to $+\infty$, $\mathrm{Re}(J(\ell))$ goes from negative values through $J = i/f_i$ (at $\ell = -\pi f_{r0}$) to positive values.
- In the **lower half-plane** ($f_i < 0$, $\mathrm{Im}(J) < 0$), the signed angular velocity is strictly positive, so the UV flow is **counter-clockwise** (`Papers.arxiv_2608_19519.angularVelocity_rgTrajectory_pos_of_neg`).

This upper-half-plane orientation discrepancy is formally proved strictly under standard Lean axioms in `Papers/arxiv_2608_19519/StaticRG.lean` by the explicit witness $f_{r0} = 0$, $f_i = 1$ (where $J(0) = i$, $c = i/2$, $J'(0) = 1/\pi$, and $\mathrm{Im}\bigl(\overline{J(0) - c}\, J'(0)\bigr) = -1/(2\pi) < 0$):

- `Papers.arxiv_2608_19519.erratum_rg_uv_clockwise_in_upper_half_plane`
- `Papers.arxiv_2608_19519.erratum_exists_clockwise_upper_half_plane_rg`

All downstream time-dependent integrability results in the paper (`BeyondRG.lean`, `BetheQKZ.lean`) are unaffected by this static-plot orientation note and are formalized in full.

#### Comparison with Figure 2 (`main.tex:200-204`, `fig2.pdf`)

For the general time-dependent inverse-linear trajectory $J(t) = (a t + b)^{-1}$ (`Papers.arxiv_2608_19519.invLinearCoupling`) with $\mathrm{Im}(a\bar{b}) \neq 0$, the exact signed angular velocity is (`Papers.arxiv_2608_19519.angularVelocity_invLinearCoupling`):

$$\mathrm{Im}\!\left(\overline{J(t) - c}\, J'(t)\right) = -\frac{\|a\|^2}{2\,\mathrm{Im}(a\bar{b})\,\|at + b\|^2}.$$

Unlike `fig1.pdf`, the circles depicted in `fig2.pdf` have centers in the first quadrant ($\mathrm{Re}(c) > 0$, $\mathrm{Im}(c) > 0$), corresponding to $\mathrm{Re}(a) < 0$, $\mathrm{Im}(a) < 0$, and $\mathrm{Im}(a\bar{b}) < 0$. In that regime the signed angular velocity is strictly positive (counter-clockwise), with past infinity ($t < 0$) on the right ($\mathrm{Re}(J(t)) > 0$) and future infinity ($t > 0$) on the left ($\mathrm{Re}(J(t)) < 0$), consistent with both the arrows in `fig2.pdf` and the caption at `main.tex:202` (witnessed by `Papers.arxiv_2608_19519.fig2_quadrant_orientation_witness`).

### 2. Argument Shift in the Generalized qKZ Transfer Operator (`main.tex:224-230`)

In Section *Generalized Bethe ansatz solution of the time-dependent model*, `main.tex:223-230` states that combining the periodic boundary condition (`\label{pbcnp}`, `main.tex:178`), the particle-impurity relation (`\label{nprel}`, `main.tex:181`), and the particle-particle exchange relation (`\label{eemateqsn}`, `main.tex:210`) yields the difference equation `\label{GqKZ}`:

$$f^{N\dots j\dots 10}(z_1,\dots,z_j-L,\dots,z_N) = Z_j(z_1,\dots,z_N)\, f^{N\dots j\dots 10}(z_1,\dots,z_j,\dots,z_N),$$

where `\label{transfermat}` (`main.tex:229`) writes the right-shifted transfer product (`Papers.arxiv_2608_19519.kondoTransferOp`):

$$Z_j(z_1,\dots,z_N) = S^{j,j+1}(z_j, z_{j+1}+L)\cdots S^{jN}(z_j, z_N+L)\,S^{j0}(z_j)\,S^{j1}(z_j, z_1)\cdots S^{j,j-1}(z_j, z_{j-1}).$$

When particle $j$ is transported through the system without assuming a shift law on $g$, applying `\label{pbcnp}` sets particle $j$'s coordinate to $z_j - L$ before crossing particles $N, \dots, j+1$, so the direct algebraic consequence of `\label{pbcnp}`, and `\label{eemateqsn}` replaces the left factors $S^{jk}(z_j, z_k + L)$ by $S^{jk}(z_j - L, z_k)$ (`Papers.arxiv_2608_19519.kondoLeftTransferOp`, proved unconditionally in `Papers.arxiv_2608_19519.qkz_of_amplitude_relations`).

Without the additive shift constraint $g(r \pm L) = g(r) \pm \kappa$ (derived only afterward from `\label{commutations}` at `main.tex:244`), the two transfer operators `kondoTransferOp` and `kondoLeftTransferOp` do not coincide. This discrepancy is formally verified strictly under standard Lean axioms in `Papers/arxiv_2608_19519/BetheQKZ.lean`:

- **Counterexample**: `Papers.arxiv_2608_19519.kondoTransferOp_ne_kondoLeftTransferOp_witness` proves at $N = 2$, $g(r) = r^2$, $L = 1$, and $z = (0, 0)$ that `kondoTransferOp g 1 z 0 ≠ kondoLeftTransferOp g 1 z 0` (already differing on the basis vector $|100\rangle$).
- **Non-circular derivation and repair**: `Papers.arxiv_2608_19519.qkz_of_amplitude_relations` and `qkz_leftTransferOp_comm_apply_of_amplitude_relations` establish qKZ and its amplitude-level commutation for `kondoLeftTransferOp` unconditionally; `Papers.arxiv_2608_19519.kondoLeftTransferOp_comm_imp_shift_eq` (via `RationalQKZ.leftShiftedMonodromyOp_comm_imp_shift_eq`) proves that $N = 2$ operator commutation of `kondoLeftTransferOp` forces $g(z_0) - g(z_0 - L) = g(z_1) - g(z_1 - L)$ without assuming shift invariance upfront; and under the shift relation $g(r \pm L) = g(r) \pm \kappa$, `kondoTransferOp_eq_kondoLeftTransferOp` and `qkz_shifted_of_amplitude_relations` identify `kondoTransferOp` with `kondoLeftTransferOp`.

## Source & Attribution

- **Title**: *Beyond Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with Time-Dependent Interaction Strengths*
- **Author(s)**: Parameshwar R. Pasnoori
- **Copyright**: Copyright © 2026 Parameshwar R. Pasnoori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19519 (`arXiv:2608.19519v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in `Papers.arxiv_2608_19519` are formalized in Lean 4 (`v4.36.0`, `module` system) and verified **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms. All compiled mathematical constructions, equations, figures (`fig1.pdf`, `fig2.pdf`), and results in `main.tex` (`arXiv:2608.19519v1`) are formalized in `Papers/arxiv_2608_19519/`, with two amended statement discrepancies documented in `## Formalization Notes`.

## Shared Mathematical Infrastructure

Rather than rebuilding quantum spin spaces, Cayley transforms, rational $R$-matrices, or rational qKZ combinatorics locally, this formalization states its constructions and theorems directly on canonical shared carriers from `Mathlib` and `PaperLib`:

- `PaperLib.LinearAlgebra.QuantumInformation.Defs` & `PaperLib.LinearAlgebra.QuantumInformation.SiteSwap`: multi-qubit Hilbert space `QuantumInformation.QubitSpace`, computational basis kets, symmetric-group site permutations (`sitePermOp`, `sitePermHom`, `sitePermLinearIsometryEquiv`), site swaps (`siteSwapOp`), Heisenberg spin-exchange operators (`heisenbergSpinOp`), and triplet/singlet eigenstates.
- `PaperLib.LinearAlgebra.Endomorphism.CayleyTransform`: algebraic Cayley transform `Module.End.cayleyTransform` and inversion identities used to pass from the point-interaction Rankine–Hugoniot jump equation to the rational Kondo $S$-matrix.
- `PaperLib.Algebra.QuantumGroup.RationalRMatrix`: Yang's parametric rational $R$-matrix `YangRMatrix.rMatrixParam`, unitarity (with its algebraic converse), and additive/difference/impurity Yang–Baxter equations.
- `PaperLib.Algebra.QuantumGroup.RationalQKZ`: ordered site products `RationalQKZ.particleProd`, shifted monodromy operators (`shiftedMonodromyOp`, `leftShiftedMonodromyOp`), the general-$N$ rational qKZ shift-commutation theorem, and the $N = 2$ algebraic converses for both right-shifted and left-shifted monodromy (`shiftedMonodromyOp_comm_imp_shift_eq`, `leftShiftedMonodromyOp_comm_imp_shift_eq`).

## Module Map

- [`../arxiv-2608.19519.lean`](Papers/arxiv_2608_19519/): top-level export module re-exporting all six submodules below.
- [`StaticRG.lean`](Papers/arxiv_2608_19519/StaticRG.lean) (`main.tex:117-150`, `fig1.pdf`):
  - Bare coupling parameter `bareCouplingParam`, its components `bareCouplingRe` and `bareCouplingIm`, and universal small-coupling asymptotics (`bareCouplingParam_sub_inv_half`, `tendsto_two_mul_id_mul_bareCouplingParam`).
  - Kondo scale `kondoTemp`, positivity, exact inverse-cutoff relations (`kondoTemp_eq_iff`, `kondoTemp_eq_iff_log`), and scaling-limit equivalence (`kondoTemp_scaling_limit_iff`).
  - Complex $\widetilde{\mathrm{YSR}}$ bound-state energy `boundEnergy` (`boundEnergy_eq_i_mul_exp`) and exact sign behavior across $(1/2, 1)$, at the first-order transition $f_i = 1$, and on $(1, 3/2)$ (`boundEnergyRe_neg_of_mem_Ioo`, `boundEnergyRe_one`, `boundEnergyRe_pos_of_mem_Ioo`, `boundEnergyIm_neg_of_mem_Ioo`).
  - One-loop RG trajectory `rgTrajectory`, ODE solution uniqueness and RG invariance of $\mathrm{Im}(1/J)$ (`rg_ode_solution`), limit-cycle circle theorem (`rg_circle_trajectory`, `rgTrajectory_bijOn`), phase-boundary sphere/disk geometry (`rgInvariant_eq_iff_mem_sphere`, `rgInvariant_lt_iff_dist_gt`, `lt_rgInvariant_iff_mem_ball`), exact signed angular velocity `angularVelocity_rgTrajectory`, and the upper-half-plane clockwise UV orientation disproof (`erratum_rg_uv_clockwise_in_upper_half_plane`, `erratum_exists_clockwise_upper_half_plane_rg`).
- [`ElectronSymmetry.lean`](Papers/arxiv_2608_19519/ElectronSymmetry.lean) (`main.tex:113, 158-170`):
  - Impurity-fixing electron site permutation `electronSitePerm` / `electronSitePermHom` and simultaneous coordinate-spin action `wavefunctionPermAction`.
  - Fermionic antisymmetrization projector `antisymmetrize`, equivariance (`antisymmetrize_action`, `wavefunctionPermAction_antisymmetrize`), transposition oddness (`antisymmetrize_swap_neg`), idempotence (`antisymmetrize_idempotent`), two-electron nontriviality (`exists_antisymmetrize_ne_zero_fin_two`), and permutation invariance of `totalImpuritySpinOp` (`sitePermOp_comp_totalImpuritySpinOp`, `commutatorOp_sitePermOp_totalImpuritySpinOp`).
- [`ChiralJump.lean`](Papers/arxiv_2608_19519/ChiralJump.lean) (`main.tex:169-186`):
  - Moving chiral coordinates `movingCoord` and `movingCoordCLM`, vanishing directional derivative along characteristics (`hasDerivAt_chiralCharacteristic`, `fderiv_chiralWave_characteristic`), and the chiral transport PDE on differentiable and antisymmetrized amplitudes (`chiralTransportPDE_of_differentiableAt`, `chiralTransportPDE_antisymmetrize`).
  - Piecewise one-particle chiral wavefunction `piecewiseChiralWave`, weak Schrödinger residual `weakSchrodingerResidual`, distributional $\delta(x)$ integration-by-parts identity (`distributional_chiral_jump`), and equivalence to the pointwise Rankine–Hugoniot jump equation (`weak_schrodinger_eq_iff_jump`).
- [`ImpuritySMatrix.lean`](Papers/arxiv_2608_19519/ImpuritySMatrix.lean) (`main.tex:186-190`, Footnote 1):
  - Kondo jump operator `kondoJumpOp`, exact spectral invertibility criterion (`isUnit_one_add_kondoJumpOp_iff`), bare $S$-matrix coupling parameter `bareCouplingSParam`, denominator factorization (`one_add_I_mul_bareCouplingSParam`), and particle-impurity $S$-matrix `impuritySMatrix`.
  - Exact Cayley-transform equivalence (`kondo_jump_iff_cayleyTransform`, `cayleyTransform_kondoJumpOp_eq_impuritySMatrix`, `kondo_jump_iff_impuritySMatrix`), retaining the exact overall scalar phase `(1 - I * lam / 2) / (1 + I * lam / 2)` omitted from `\label{smatk}` as noted at `main.tex:187`, together with the pole sharpness witness `kondo_jump_pole_witness_at_neg_two_I` at $\lambda = -2i$ and the unrescaled spin-$1/2$ convention (`spinHalfDotOp`, `spinHalfCouplingSParam`, `kondo_jump_spinHalf_iff_impuritySMatrix`).
- [`BeyondRG.lean`](Papers/arxiv_2608_19519/BeyondRG.lean) (`main.tex:133, 187, 200-204, 242-267`, `fig2.pdf`):
  - Inverse-linear trajectories `invLinearCoupling` ($J(t) = (at + b)^{-1}$), exact nonvanishing criterion (`forall_linear_ne_zero_iff`), ODE characterization (`hasDerivAt_inv_invLinearCoupling`, `invLinearCoupling_eq_of_hasDerivAt_inv`), and constancy criterion for $\mathrm{Im}(1/J(t))$ (`im_inv_invLinearCoupling_const_iff`).
  - Universal coupling `universalCoupling`, shift relations (`universalCoupling_invLinearCoupling_shift`), continuous Cauchy functional equation derivation (`exists_affine_of_continuous_shift_const`), and small-coupling limit (`tendsto_bareCouplingParam_invLinearCoupling`).
  - Strict containment hierarchy `strictRGFlowTrajectories_ssubset_rgProtocolTrajectories` and `rgProtocolTrajectories_ssubset_integrableTrajectories` (plus non-reparametrizability `not_exists_reparam_rgTrajectory_of_im_ne_zero`).
  - Dynamical center and radius invariants (`integrableCenter`, `integrableRadius`), circle bijection (`invLinearCoupling_bijOn`), center-line slope formula and monotonicity (`integrableCenter_slope_eq`, `integrableCenter_slope_strictAntiOn`), signed angular velocity (`angularVelocity_invLinearCoupling`), `fig2.pdf` first-quadrant orientation witness (`fig2_quadrant_orientation_witness`), and multi-phase traversal (`exists_all_static_phases_of_im_ne_zero`, `exists_phase_boundary_crossings_of_im_ne_zero`).
- [`BetheQKZ.lean`](Papers/arxiv_2608_19519/BetheQKZ.lean) (`main.tex:172-251`):
  - General-$N$ ordering regions `orderingRegion` and piecewise chiral Bethe wavefunction `betheAnsatzWave` with chamber uniqueness and PDE satisfaction (`betheAnsatzWave_eq_of_strictMono`, `chiralTransportPDE_betheAnsatzWave`), plus the one-particle crossing-jump equivalence `single_particle_crossing_jump_particleImpuritySMatrix`.
  - Particle-impurity and particle-particle $S$-matrices (`particleImpuritySMatrix`, `particleParticleSMatrix`), unitarity (`particleParticleSMatrix_mul_symm`), and Yang–Baxter equations (`particleImpurity_ybe`, `particleParticle_ybe`).
  - Reference ordering `refOrdering`, transfer operators `kondoTransferOp` and `kondoLeftTransferOp`, separation witness without shift invariance (`kondoTransferOp_ne_kondoLeftTransferOp_witness`), unconditional generalized qKZ and amplitude commutation (`qkz_of_amplitude_relations`, `qkz_leftTransferOp_comm_apply_of_amplitude_relations`), shifted qKZ (`qkz_shifted_of_amplitude_relations`), $N = 1$ nontriviality witness (`exists_nontrivial_qkz_amplitude_witness`), general-$N$ qKZ consistency (`kondoTransferOp_comm_of_shift`, `kondoLeftTransferOp_comm_of_shift`), non-circular and shifted $N = 2$ algebraic converses (`kondoLeftTransferOp_comm_imp_shift_eq`, `kondoTransferOp_comm_imp_shift_eq`), end-to-end integrability (`invLinearCoupling_preserves_kondoTransferOp_comm`), and concrete non-RG non-Hermitian $N = 2$ witness (`exists_non_rg_kondoTransferOp_comm_witness`).
