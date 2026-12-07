# Formalization of `arXiv:2608.03827`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective of Classical Mechanics and Mathematics** by Roblêdo Mak's Miranda Sette.

## Formalization Notes

The notes below record one analytic regularity discrepancy identified in the compiled source
`Teleportation_RBEF.tex` (`arXiv:2608.03827`), together with an
explicit counterexample satisfying every hypothesis of Definition 3.1 and
the repaired vector-measure and regularized-impulse statements proved in
`Papers/arxiv_2608_03827/ImpulseMeasure.lean`.

---

### 1. Bounded Variation of Velocity in Theorem 3.5

- **Source location**: `Teleportation_RBEF.tex`
  (`arXiv:2608.03827`), Section 3, Theorem `\label{thm:impulse}` and its
  proof (lines 392–415).
- **Note**: Theorem `\label{thm:impulse}` assumes only that $m > 0$ and $\gamma_P$ is a
  trajectory with teleportation instant $t_0$ in the sense of Definition `\label{def:traj}`
  ($\gamma_P$ is $C^2$ on $I \setminus \{t_0\}$ with finite one-sided limits $P_\pm$ and
  $\mathbf{v}_\pm$), and its proof concludes that assigning $\mathbf{p}_\pm = m\mathbf{v}_\pm$ at
  $t_0$ produces a function of bounded variation on every compact subinterval of $I$ containing
  $t_0$, on the ground that it is $C^1$ on each side of $t_0$ with a single jump there. Being $C^1$
  on $(a, t_0)$ and $(t_0, b)$ with finite one-sided limits at $t_0$, however, does not prevent
  oscillatory behavior of $\dot\gamma_P$ whose total variation diverges near $t_0$. In fact,
  $\gamma(t) = \mathbf{e}_0$ for $t < 0$ and $\gamma(t) = t^5 \cos(t^{-2}) \mathbf{e}_0$ for
  $t \ge 0$ is $C^2$ on $\mathbb{R} \setminus \{0\}$ with finite one-sided position limits
  $P_- = \mathbf{e}_0$, $P_+ = \mathbf{0}$ and finite one-sided velocity limits
  $\mathbf{v}_- = \mathbf{v}_+ = \mathbf{0}$, yet on $(0, 1]$ its derivative
  $\dot\gamma(t) = (5 t^4 \cos(t^{-2}) + 2 t^2 \sin(t^{-2})) \mathbf{e}_0$ oscillates with
  harmonic step sizes $\sim 2 / (\pi (k + 3/2))$ at $t_k = (\pi k + \pi/2)^{-1/2}$, so the total
  variation of $\dot\gamma$ on $[0, 1]$ is infinite regardless of the value assigned at $t = 0$.
- **Formal counterexample**:
  - `Papers.arxiv_2608_03827.errataTraj`, `Papers.arxiv_2608_03827.teleportsAt_errataTraj`, and
    `Papers.arxiv_2608_03827.not_boundedVariationOn_errataTraj`
    (`Papers/arxiv_2608_03827/ImpulseMeasure.lean`): constructs $\gamma$ on $I = \mathbb{R}$ around
    $t_0 = 0$, verifies `TeleportsAt Set.univ 0 errataTraj` (hence all hypotheses of Definitions
    `\label{def:traj}` and `\label{def:teleport}`), and proves
    `¬ BoundedVariationOn (Function.update (deriv errataTraj) 0 c) (Set.Icc 0 1)` for every
    `c : EuclideanSpace ℝ (Fin 3)` via divergence of the harmonic series.
- **Amended statements**:
  - **Bounded-variation vector-measure form**:
    `Papers.arxiv_2608_03827.locallyBoundedVariationOn_of_integrableOn_deriv_deriv` shows that if
    the acceleration $\ddot\gamma$ is additionally integrable on every compact subinterval of $I$
    (which holds in all piecewise-$C^2$-up-to-$t_0$ branch examples and all physical models in
    Sections 4–6), then `Function.update (deriv γ) t₀ (leftVelLim γ t₀)` has locally bounded
    variation on $I$; `Papers.arxiv_2608_03827.boundedVariationOn_clampedMomentum` and
    `Papers.arxiv_2608_03827.vectorMeasure_clampedMomentum_singleton`
    (`Papers/arxiv_2608_03827/ImpulseMeasure.lean`) then yield the exact Stieltjes vector-measure
    atom $\mathbf{F}(\{t_0\}) = \mathbf{p}_+ - \mathbf{p}_- = m\,\Delta\mathbf{v}$.
  - **Unconditional regularized-impulse form**:
    `Papers.arxiv_2608_03827.tendsto_regularizedImpulse`
    (`Papers/arxiv_2608_03827/ImpulseMeasure.lean`) proves under Definition `\label{def:traj}`
    alone (without extra acceleration integrability) that the symmetric transition momentum jump
    $m \dot\gamma(t_0 + \varepsilon) - m \dot\gamma(t_0 - \varepsilon)$ converges to
    $m\,\Delta\mathbf{v}$ as $\varepsilon \to 0^+$.
  - **Unconditional distributional derivative form**:
    `Papers.arxiv_2608_03827.deriv_momentum_distribution_eq` and
    `Papers.arxiv_2608_03827.secondDeriv_distribution_eq`
    (`Papers/arxiv_2608_03827/ImpulseMeasure.lean`) prove the distributional decomposition on any
    open interval assuming only local integrability of $\ddot\gamma$ on $I$.

## Source & Attribution

- **Title**: Mechanical Implications of the Teleportation of Rigid Extended Bodies from the Perspective of Classical Mechanics and Mathematics
- **Author**: Roblêdo Mak's Miranda Sette (Robledo Maks Miranda Sette)
- **Source**: [arXiv:2608.03827v1](https://arxiv.org/abs/2608.03827) (`arXiv:2608.03827`, `Teleportation_RBEF.tex`, as recorded in `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2026 Robledo Maks Miranda Sette (retained under the source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Deed](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2608_03827.lean` and `Papers/arxiv_2608_03827/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original author nor the licensors endorse this adapted work or its maintainers.

## Scope

This formalization covers all definitions, kinematic propositions, distributional and measure-theoretic impulse characterizations, extended rigid-body compatibility results, Earth-trajectory orbital cancellation bounds, continuum balance distinctions, linear-elastic acoustic stress and strain identities, and Table 1–2 numerical estimates in `arXiv:2608.03827` (`Teleportation_RBEF.tex`). Qualitative physical outlook remarks deferred to future work in Section 7 (full three-dimensional elastodynamic and shock simulations, axial obliquity / orbital eccentricity / barycentric-offset perturbations, deformable bodies, and thermodynamic accounting) lie outside formal claim scope.

Every declaration in `Papers.arxiv_2608_03827` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. One analytic regularity discrepancy identified in Theorem 3.5 is documented with an explicit formal counterexample and amended theorems in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2608_03827/PointKinematics.lean` | `linearMomentum`, `kineticEnergy`, `intervalIntegral_force_eq_sub_linearMomentum`, `avgForce`, `smul_avgForce_eq_impulse`, `tendsto_norm_avgForce_atTop` |
| Section 3 | `Papers/arxiv_2608_03827/PointKinematics.lean` | `IsTeleportationTrajectory`, `leftPosLim`, `rightPosLim`, `leftVelLim`, `rightVelLim`, `posJump`, `velJump`, `TeleportsAt`, `IsMomentumCompatible`, `isTeleportationTrajectory_of_branches`, `contDiffOn_one_update_of_posJump_eq_zero_of_velJump_eq_zero`, `exists_c1_not_c2_of_posJump_eq_zero_of_velJump_eq_zero`, `impulse_eq_zero_iff_isMomentumCompatible`, `kineticEnergy_reversal_eq` |
| Section 3 Remark 3.4 & Theorem 3.5 | `Papers/arxiv_2608_03827/ImpulseMeasure.lean` | `locallyIntegrableOn_of_isTeleportationTrajectory`, `deriv_momentum_distribution_eq`, `secondDeriv_distribution_eq`, `deltaDeriv_one_apply_eq_zero_of_eventually_const`, `clampedMomentum`, `boundedVariationOn_clampedMomentum`, `locallyBoundedVariationOn_of_integrableOn_deriv_deriv`, `vectorMeasure_clampedMomentum_singleton`, `tendsto_regularizedImpulse`, `errataTraj`, `teleportsAt_errataTraj`, `not_boundedVariationOn_errataTraj`, `nontrivialTeleportationWitness` |
| Section 3 Remark 3.8 & Section 5 (`\label{sec:extended}`, `\label{eq:rigidconfig}`–`\label{eq:cauchy}`) | `Papers/arxiv_2608_03827/ExtendedRigidBody.lean` | `rotateVec`, `rigidConfigPos`, `rigidVelField`, `impulseDensity`, `rigidVelField_sub`, `rigidVelField_sub_of_same_orientation`, `exists_momentumCompatible_nonzero_pointwise_velJump`, `exists_twoPoint_rigid_zero_netImpulse_nonzero_pointwise`, `rigidVelJump_eq_zero_iff`, `rigidVelJump_eq_zero_iff_of_insert`, `rigidVelJump_eq_zero_iff_of_centerOfMass`, `exists_collinear_rigidVelJump_eq_zero_ne_zero`, `stressDivergence`, `IsCauchyBalanced`, `isCauchyBalanced_const_stress`, `exists_not_isCauchyBalanced`, `not_uniform_cross3_rotateVec` |
| Section 4 (`\label{sec:curve}`, `\label{eq:decomp}`–`\label{eq:interbound}`) | `Papers/arxiv_2608_03827/EarthTrajectory.lean` | `orbitalPos`, `rotationalPos`, `earthPointTraj`, `orbitalVel`, `rotationalVel`, `hasDerivAt_earthPointTraj`, `contDiff_earthPointTraj`, `twoBranchEarthTraj`, `velJump_twoBranchEarthTraj`, `rotationalVel_eq_cross3`, `sameEarth_velJump_eq_cross3`, `norm_sameEarth_velJump_le`, `sameEarth_antipodal_traj_attainment`, `norm_sub_le_two_mul_add`, `norm_sub_eq_two_mul_add_iff`, `interFrame_antiparallel_traj_attainment`, `earthEquatorialRadius`, `earthSiderealOmega`, `earthEquatorialSpeedTab`, `earthOrbitRadius`, `earthOrbitalOmega`, `earthOrbitalSpeedTab`, `earthOrbitEccentricity`, `norm_sameEarth_velJump_table1_le`, `norm_interFrame_velJump_table1_le`, `norm_impulse_div_mass_eq_norm_velJump` |
| Section 6 (`\label{sec:deformation}`, `\label{eq:stressstrain}`–`\label{eq:strain}`) | `Papers/arxiv_2608_03827/DeformationEstimates.lean` | `normalStress`, `axialStrain`, `hookeStress`, `barElongation_of_hooke`, `ElasticMaterial`, `mildStructuralSteel`, `stainlessSteel304`, `aluminium6061T6`, `titanium6Al4V`, `table2Materials`, `steelDensity`, `barWaveSpeed`, `acousticImpedance`, `acousticStress`, `impliedStrain`, `acousticStress_div_youngsModulus`, `steelBarWaveSpeed_bounds`, `sameEarth_tab_acousticStress_bounds`, `sameEarth_tab_exceeds_table2Materials`, `sameEarth_tab_impliedStrain_bounds`, `sameEarth_traj_attainment_estimates`, `interFrame_tab_acousticStress_bounds`, `interFrame_tab_mildSteel_log10_bounds`, `interFrame_tab_impliedStrain_bounds`, `interFrame_traj_attainment_estimates` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2608_03827'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2608_03827'`
