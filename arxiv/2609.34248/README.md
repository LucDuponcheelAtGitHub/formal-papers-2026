# Lean 4 Formalization of `arXiv:2609.34248v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical content and derivations of Parameshwar R.
Pasnoori, *"RG Limit Cycles in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current
Perturbed $SU(2)_1$ WZW Model"*, `arXiv:2609.34248v1` (`RGcycle.tex`
and phase-portrait figure `kt.pdf`, included as `KT.pdf` in `RGcycle.tex:117`).

All modules in `Papers.arxiv_2609_34248` and its supporting `PaperLib` libraries compile with
zero `sorry`s strictly **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**.
All formalizable results of the paper are proved; two minor sign/branch discrepancies in `RGcycle.tex`
are disproved under standard Lean axioms and sharply repaired without loss of downstream theorems
(see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *RG Limit Cycles in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the Current-Current Perturbed $SU(2)_1$ WZW Model*
- **Author(s)**: Parameshwar R. Pasnoori
- **Copyright**: Copyright © 2026 Parameshwar R. Pasnoori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34248 (`arXiv:2609.34248v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### `Papers.arxiv_2609_34248`

- [Papers/arxiv_2609_34248.lean](Papers/arxiv_2609_34248/): Root export module importing all six paper modules.
- [Defs.lean](Papers/arxiv_2609_34248/Defs.lean): One-loop BKT beta functions (`bktBetaParallel`, `bktBetaPerp`, `rgInvariant`,
  `IsBKTFlowOn`), Pauli matrices (`pauliX`, `pauliY`, `pauliZ`, `pauliPlus`, `pauliMinus`) via
  `TauCeti.pauli`, anisotropic interaction tensor (`anisoMatrix`, `anisoTensor`), exact Bethe
  crossing/spectral relations (`SatisfiesCrossingRel`, `SatisfiesSpectralRel`, `arccothReal`,
  `spectralCothSq`, `massGap`), and weak/exact cyclic couplings (`weakCyclicParallel`,
  `weakCyclicPerp`, `exactPerp`, `exactParallel`).
- [BKTFlow.lean](Papers/arxiv_2609_34248/BKTFlow.lean): Conservation of $Q = g_\parallel^2 - g_\perp^2$
  (`rgInvariant_const_of_isBKTFlow`), strict monotonicity (`gPar_strictAnti_of_isBKTFlow`), phase
  portrait trajectories matching Fig.  (`kt.pdf`) in the AF (`afTrajectory`),
  WC (`wcTrajectory`), and separatrix (`separatrixTrajectory`) regimes, one-loop cyclic trajectories
  (`oneLoopCyclicTan`, `oneLoopCyclicSec`, `oneLoopCyclicCot`, `oneLoopCyclicCsc`) with least
  positive period `oneLoopPeriod_minimal` ($\pi/h$), and the Cauchy shifted-difference lemma
  (`continuous_affine_of_diff_indep`).
- [WZWThirring.lean](Papers/arxiv_2609_34248/WZWThirring.lean): $\mathfrak{su}(2)$ spin-$1/2$ generators on
  `SpecialLinear.sl (Fin 2) ℂ`, chiral Dirac fermion CAR algebra (`ChiralFermionCAR M`) via
  `TauCeti.carGenerator`, equivalence of `ccDensity`, `ccDensityPM`, and `thirringDensity`,
  $SU(2)$ and $U(1)_z$ invariances, $U(1) \times SU(2)_1$ Kac-Moody and Sugawara commutators via
  `TauCeti.CurrentAlgebra`, central charge decomposition (`freeFermion_centralCharge_decomp`),
  quadratic weak-coupling invariant bounds (`weakCoupling_rgInvariant_bound_real`,
  `weakCoupling_rgInvariant_bound_imag`), mass-gap scaling (`massGap_scaling_tendsto`), and the
  Erratum 1 disproofs (`eq1Density_ne_ccDensity`, `eq1Density_ne_neg_ccDensity`,
  `eq1Density_not_su2_invariant`).
- [GeneralizedBetheAnsatz.lean](Papers/arxiv_2609_34248/GeneralizedBetheAnsatz.lean): Light-cone coordinates and $2$- /
  $N$-particle free chiral transport annihilation (`twoParticle_chiralTransport_zero`,
  `nParticle_chiralTransport_zero`), 1D tempered distributional Heaviside jump forcing the $S$-matrix
  discontinuity (`heavisideRefl`, `lineDerivOp_heaviside_linearCombo`,
  `heaviside_jump_of_delta_eq`), Bell-basis diagonalization (`anisoMatrix_bell_diag`), and the exact
  $4 \times 4$ matrix-exponential bridge to XXZ $R$-matrices (`exp_half_I_anisoMatrix`,
  `xxzRMatrix_eq_exp_anisoMatrix`, `xxzTrigRMatrix_eq_exp_anisoMatrix`).
- [YangBaxterQKZ.lean](Papers/arxiv_2609_34248/YangBaxterQKZ.lean): Two-particle mixed- and same-chirality $S$-matrices,
  forward Yang-Baxter equations (`hyperbolic_mixed_ybe`, `hyperbolic_same_ybe`, `trig_mixed_ybe`,
  `trig_same_ybe`), hyperbolic and trigonometric integrability rigidity theorems forcing constant
  $u$/$\bar{u}$ and affine $f$/$\bar{f}$ (`hyperbolic_integrability_rigidity`,
  `trig_integrability_rigidity`), unconditional real-parameter XXZ unitarity and difference-form
  YBE, Thirring qKZ transport operators and discrete zero curvature (`thirringHyperbolicTransport`,
  `thirringTrigTransport`, `thirring_zero_curvature_hyperbolic`, `thirring_zero_curvature_trig`,
  `thirring_qkz_consistency_hyperbolic`, `thirring_qkz_consistency_trig`), and the weak-coupling
  derivation of the BKT time-flow ODEs with $\ell = \frac{\alpha}{4c} t + \ell_0$
  (`weakCoupling_hasDerivAt_gPar`, `weakCoupling_hasDerivAt_gPerp`, `isBKTFlowOn_iff_timeFlow`,
  `weakCoupling_eq_afTrajectory`, `weakCoupling_eq_wcTrajectory`).
- [CyclicDynamics.lean](Papers/arxiv_2609_34248/CyclicDynamics.lean): Wick rotation to `xxzTrigRMatrix`,
  $\pi/|\alpha_I|$ weak vs. $2\pi/|\alpha_I|$ exact periodicity and RG-time correspondence
  (`weakPhysicalPeriod_minimal`, `weakPhysicalPeriod_map_rg`, `exact_half_period_shift`,
  `exactPhysicalPeriod_minimal`, `exactPhysicalPeriod_map_rg`), Erratum 2 counterexamples for
  principal-branch $\arccos$ (`exact_arccos_spectralRel_false`, `exact_arccos_regime_ineq_false`),
  continuous $S^1$-valued trajectory and signed phase repair satisfying both crossing and spectral relations globally
  (`exactParallelPhase`, `exactBranch_satisfiesCrossingRel`, `exactBranch_satisfiesSpectralRel`,
  `exactParallelPhase_weak_limit`, `exactPerp_weak_limit`), and hyperbolic-vs-trigonometric
  periodicity separation (`xxzRMatrix_anisotropy_real_vs_trig`, `afPar_not_periodic_on_Ioi`,
  `wcPar_not_periodic_on_Iio`).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib.Algebra.QuantumGroup.SixVertex` ([SixVertex.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/SixVertex.lean)):
  General algebraic six-vertex $R$-matrices over commutative rings, Baxter anisotropy invariant
  rigidity (`sixVertexMatrix_ybe_iff`, `sixVertexMatrix_anisotropy_eq_of_ybe`), hyperbolic and
  trigonometric XXZ $R$-matrices (`xxzRMatrix`, `xxzTrigRMatrix`) with unitarity, YBE, and
  inverse-YBE rigidity, and the spin-$1/2$ Baxterization bridge from
  `TauCeti.UqSl2.fundamentalCheckRMatrix` (`baxterizedCheckR_gauge_flip_eq_xxzRMatrix`).
- `PaperLib.Algebra.QuantumGroup.QuantumKnizhnikZamolodchikov` ([QuantumKnizhnikZamolodchikov.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/QuantumKnizhnikZamolodchikov.lean)):
  Multi-site tensor leg embeddings (`embedLeg`), difference-type $R$-matrix axioms (`IsUnitaryR`,
  `SatisfiesDiffYBE`), ordered leg products, homogeneous and two-chirality qKZ transport operators
  (`transportOp`, `chiralTransportOp`), general discrete zero-curvature commutation theorems
  (`transportOp_comm`, `chiralTransportOp_comm`), and two-step qKZ consistency
  (`transportOp_qkz_consistency`).

## Build and Verification

```bash
lake build \
  'PaperLib.Algebra.QuantumGroup.SixVertex' \
  'PaperLib.Algebra.QuantumGroup.QuantumKnizhnikZamolodchikov'
lake exe axioms --module 'Papers.arxiv_2609_34248'
```

## Formalization Notes

This document records the two statement discrepancies identified during the Lean 4 formalization of
Parameshwar R. Pasnoori, *"RG Limit Cycles in BKT Flows $\equiv$ Periodic Real-Time Dynamics in the
Current-Current Perturbed $SU(2)_1$ WZW Model"*, `arXiv:2609.34248v1` (source file
`RGcycle.tex`). Both discrepancies are minor and repairable while
preserving all downstream results of the paper; each is accompanied below by a formalized
counterexample under standard Lean axioms, a standing-hypothesis non-vacuity witness, and a sharp
repair.

---

### 1. Sign and Normalization of the Introductory Perturbation Density (, `RGcycle.tex:102`)

### Discrepancy

In Section 1 (`RGcycle.tex:100-103`, Eq. ), the anisotropic current-current
perturbation density in the $SU(2)_1$ WZW action is written as

$$4 g_\perp \bigl(J^+_R J^-_L + J^-_R J^+_L\bigr) - 4 g_\parallel J^z_R J^z_L,$$

whose Hamiltonian density equivalent `eq1Density M gPar gPerp x` carries relative sign and $J^z_R J^z_L$
factor differing from both the Section 2 perturbation

$$H_{\mathrm{cc}} = -8 \int dx\, \bigl[g_\perp(J^x_R J^x_L + J^y_R J^y_L) + g_\parallel J^z_R J^z_L\bigr]
= -4 g_\perp \int dx\, (J^+_R J^-_L + J^-_R J^+_L) - 8 g_\parallel \int dx\, J^z_R J^z_L$$

(`RGcycle.tex:259-274`, , formalized as `ccDensity` / `ccDensityPM`) and the
associated four-fermion Thirring interaction (`RGcycle.tex:290-296`, ,
formalized as `thirringDensity`). Specifically, because $J^x_R J^x_L + J^y_R J^y_L = \frac{1}{2}(J^+_R
J^-_L + J^-_R J^+_L)$, matching $H_{\mathrm{cc}}$ up to overall action-vs-Hamiltonian sign gives
$-H_{\mathrm{cc}}$ with coefficient $+8 g_\parallel$ (rather than $-4 g_\parallel$) on $J^z_R J^z_L$.
In particular, at the isotropic point $g_\parallel = g_\perp = g \neq 0$, the literal density in
 breaks $SU(2)$ isospin invariance (`RGcycle.tex:303`), whereas `ccDensity` (and
`-ccDensity`) is $SU(2)$-invariant.

### Lean Verification (`Papers.arxiv_2609_34248.WZWThirring`)

- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2609_34248.eq1Density_ne_ccDensity`: for all $M \in \mathbb{N}$, $x : \mathrm{Fin}\,M$,
    $g_\parallel \neq 0$, and $g_\perp \in \mathbb{C}$,
    `eq1Density M gPar gPerp x ≠ ccDensity M gPar gPerp x`.
  - `Papers.arxiv_2609_34248.eq1Density_ne_neg_ccDensity`: under the same hypotheses,
    `eq1Density M gPar gPerp x ≠ -ccDensity M gPar gPerp x`.
  - `Papers.arxiv_2609_34248.eq1Density_not_su2_invariant`: at the isotropic point
    $g_\parallel = g_\perp = g \neq 0$, the total spin generator $J^x_R(x) + J^x_L(x)$ has nonzero
    commutator with `eq1Density M g g x`.
- **Non-vacuity**: `Papers.arxiv_2609_34248.erratum1_standing_nonvacuity` proves all three
  discrepancies simultaneously on a non-degenerate CAR witness (`M = 1, x = 0, gPar = gPerp = 1`).
- **Sharp repair**: using the consistent Section 2 perturbation density `ccDensity` (equivalently
  `ccDensityPM`), the formalization establishes `ccDensity_eq_pm`, `ccDensity_eq_thirring`,
  `isotropic_su2_invariance_ccDensity`, and `u1_z_invariance_ccDensity`, preserving every downstream
  Thirring-WZW correspondence, one-loop beta function, and generalized Bethe ansatz result.

---

### 2. Principal-Branch $\arccos$ Choice in the Exact Cyclic Couplings (, , `RGcycle.tex:611-619, 665`)

### Discrepancy

In Section 4 (`RGcycle.tex:611-619`), the exact cyclic couplings for $\bar{u} \neq 0$ and
$\theta(t) = \alpha_I t + \beta_I$ are written using the principal branch $\arccos : [-1, 1] \to [0, \pi]$:

$$g_\perp(t) = \arccos\!\left[\frac{\sin\theta(t)}{\sqrt{\sinh^2\bar{u} + \sin^2\theta(t)}}\right],
\qquad
g_\parallel(t) = \arccos\!\left[\frac{\cosh\bar{u}\sin\theta(t)}{\sqrt{\sinh^2\bar{u} + \sin^2\theta(t)}}\right].$$

While this principal-branch pair (`exactPerp`, `exactParallel`) everywhere satisfies the crossing
relation  (`exact_satisfiesCrossingRel`) and the $2\pi/|\alpha_I|$ periodicity with
$\pi$-shift $g \mapsto \pi - g$ (`exact_half_period_shift`, `exactPhysicalPeriod_minimal`), it has two
quantifiable branch discrepancies:

1. **Failure of  on half of the parameter space**: Since
   $g_\parallel(t) \in [0, \pi]$, $\sin g_\parallel(t) \ge 0$ everywhere, whereas the trigonometric
   spectral relation  (`SatisfiesSpectralRel (I * uBar) (I * θ)`) requires
   $$\sinh\bar{u}\,\cos\theta\,\cos g_\perp = \sin g_\parallel\,\sin\theta.$$
   Whenever $\sinh\bar{u}\,\cos\theta < 0$ and $\sin\theta > 0$ (e.g., $\bar{u} > 0, \theta = 3\pi/4$,
   or $\bar{u} < 0, \theta = \pi/4$), the left-hand side is strictly negative while the right-hand side
   is nonnegative, so the principal-branch $\arccos$ pair violates .
2. **Inversion of the crossover inequality $|g_\parallel| < |g_\perp|$ on the negative half-cycle**:
   In the crossover regime (`RGcycle.tex:324, 665`), the paper notes $|g_\parallel(t)| < |g_\perp(t)|$.
   For $\sin\theta > 0$, `exactParallelCosArg > exactPerpCosArg`, so $\arccos$ yields
   $|g_\parallel| < |g_\perp|$; however, on the negative half-cycle $\sin\theta < 0$ (e.g.,
   $\theta = -\pi/2$), $\arccos$ puts $g_\parallel, g_\perp \in (\pi/2, \pi]$ with
   $\pi/2 < g_\perp < g_\parallel \le \pi$, reversing the inequality to $|g_\perp(t)| < |g_\parallel(t)|$.

### Lean Verification (`Papers.arxiv_2609_34248.CyclicDynamics`)

- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2609_34248.exact_arccos_spectralRel_false`: for every $\bar{u} \neq 0$,
    $\alpha_I \neq 0$, and $\beta_I \in \mathbb{R}$, there exists $t \in \mathbb{R}$ such that
    `¬ SatisfiesSpectralRel (I * uBar) (I * (αI * t + βI)) (exactParallel uBar αI βI t) (exactPerp uBar αI βI t)`.
  - `Papers.arxiv_2609_34248.exact_arccos_regime_ineq_false`: for every $\bar{u} \neq 0$,
    $\alpha_I \neq 0$, and $\beta_I \in \mathbb{R}$, there exists $t \in \mathbb{R}$ such that
    `|exactPerp uBar αI βI t| < |exactParallel uBar αI βI t|`.
- **Non-vacuity**: `Papers.arxiv_2609_34248.cyclic_standing_nonvacuous` exhibits explicit
  parameters ($\bar{u} = 1, \alpha_I = 1, \beta_I = 0$) satisfying `SatisfiesCrossingRel` while
  witnessing both discrepancies.
- **Sharp repairs**:
  1. Modulo $2\pi$ (equivalently via $\sin^2$), `sin_sq_exactParallel_lt_sin_sq_exactPerp` holds
     globally whenever $\bar{u} \neq 0$ and $\sin\theta \neq 0$; `abs_exactParallel_lt_abs_exactPerp_of_sin_pos`
     recovers $|g_\parallel| < |g_\perp|$ for $\sin\theta > 0$, and
     `abs_pi_sub_exactParallel_lt_of_sin_neg` gives $|\pi - g_\parallel| < |\pi - g_\perp|$ for
     $\sin\theta < 0$.
  2. Defining the continuous $S^1$-valued trajectory `exactBranchPoint` with coordinates
     `exactBranchCos uBar θ = cosh uBar * sin θ / D` and `exactBranchSin uBar θ = sinh uBar * cos θ / D`,
     the signed phase `exactParallelPhase uBar αI βI t = Complex.arg (exactBranchPoint uBar θ)`
     satisfies **both** `SatisfiesCrossingRel` (`exactBranch_satisfiesCrossingRel`) **and**
     `SatisfiesSpectralRel` (`exactBranch_satisfiesSpectralRel`) globally for all $t \in \mathbb{R}$,
     retains the minimal physical period `exactPhysicalPeriod αI = 2 * π / |αI|`
     (`exactParallelPhase_periodic`, `exactParallelPhase_minimal_period`), and converges directly to
     $\cot\theta$ in the weak-coupling limit $\bar{u} \to 0$ (`exactParallelPhase_weak_limit`,
     `exactPerp_weak_limit`).
