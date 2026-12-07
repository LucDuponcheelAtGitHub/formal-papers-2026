# Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics (`arXiv:2604.14812v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics:
Formulation and Applications* (`arXiv:2604.14812v2`, source TeX file `TDLPT-revised_v2.tex`), by
Juan Carlos del Valle, Paul Bergold, and Karolina Kropielnicka.

All definitions, intermediate constructions, theorems, and the statement-discrepancy counterexample
are placed strictly inside `namespace Papers.arxiv_2604_14812` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. One remaining minor
coupling-exponent discrepancy in the Section 4.1 prose of `TDLPT-revised_v2.tex` is repaired in the
main modules and witnessed by an explicit counterexample in [`Errata.lean`](Papers/arxiv_2604_14812/Errata.lean) (detailed
under [`## Formalization Notes`](#formalization-notes) below).

## Source & Attribution

- **Title**: *Time-Dependent Logarithmic Perturbation Theory for Quantum Dynamics: Formulation and Applications*
- **Author(s)**: Juan Carlos del Valle, Paul Bergold, and Karolina Kropielnicka
- **Copyright**: Copyright © 2026 Juan Carlos del Valle, Paul Bergold, and Karolina Kropielnicka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.14812 (`arXiv:2604.14812v2`); DOI: https://doi.org/10.1088/1751-8121/ae8c92; arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Correspondence

Every mathematical definition, differential/semigroup/unitary-group identity, perturbative
hierarchy, coordinate transformation, exact solution, asymptotic expansion, and selection-rule
closure in `TDLPT-revised_v2.tex` (Sections 1–4, Figures 3–4, and
Appendices A–D) is formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers. Empirical Crank–Nicolson finite-difference numerical benchmarks (`TDLPT-revised_v2.tex`
lines 933–1013 and 1024–1038, Table 1, and Figures 1–2), bibliographic remarks on multi-electron
model potentials (`TDLPT-revised_v2.tex` lines 1108–1109), and concluding/acknowledgment prose
(Section 5, lines 1114–1157) do not state additional mathematical theorems.

## Module Overview

- **[`Defs.lean`](Papers/arxiv_2604_14812/Defs.lean)** — Spatial calculus on `EuclideanSpace ℝ (Fin d)` (`partialDir` and
  `laplacian` via `PaperLib.Analysis.Calculus.VectorCalculus.Operators`, `gradDot`), free
  Hamiltonian `schrodingerOp`, gauge-rotated operator `gaugeOp`, recursive pseudopotentials
  `pseudopotential`, `weightedExpectation`, `instantaneousEnergyShift`, and `dynamicEnergyShift`.
- **[`TimeIndependentLPT.lean`](Papers/arxiv_2604_14812/TimeIndependentLPT.lean)** (Sections 1 and 3) — Time-independent
  logarithmic perturbation theory (`tiExpAnsatz`, `ti_exp_ansatz_schrodinger_iff_riccati`,
  `tiPseudopotential`, `ti_truncated_riccati_residual`, `ti_truncated_riccati_isBigO_iff`,
  `ti_lpt_divergence`, `ti_lpt_energy_integral`), conjugated generator intertwining
  `gaugeOp_exp_phi0_mul` and `exp_neg_phi0_mul_gaugeOp_exp_phi0`, `O(λ^{N+1})` truncation
  normalization breaking (`truncExpWavefun_norm_sq_sub_one_isBigO`,
  `truncExpWavefun_norm_breaks_of_ne_zero`), and the 1D harmonic oscillator ground-state witness
  `ti_lpt_harmonic_ground_witness`.
- **[`Hierarchy.lean`](Papers/arxiv_2604_14812/Hierarchy.lean)** (Sections 2–3, Appendix B) — Exponential ansatz equivalence
  (`exp_ansatz_tdse_iff_nonlinear`), ground-state Riccati equivalence (`groundState_eigen_iff_riccati`),
  free evolution (`freeEvolution_solves_tdse`), truncated polynomial residual and vanishing-tail
  solution (`truncated_series_nonlinear_residual`, `exact_tdse_of_truncated_hierarchy`), pointwise
  gauge intertwining and divergence identities (`gauge_intertwining_pointwise`,
  `psi0Sq_mul_gaugeOp_eq_divergence`), exponential Bell-partition expansion (`omegaPartition`,
  `coeff_subst_exp_sum`, `exp_sum_eq_sum_omegaPartition_add_isBigO`), and Dyson/Neumann bootstrap
  correspondence (`dysonIter`, `dysonTerm`, `dyson_bootstrap_eq`, `tdlpt_eq_dyson_order_one`).
- **[`GaugeSemigroup.lean`](Papers/arxiv_2604_14812/GaugeSemigroup.lean)** (Sections 3.1–3.4, Appendix A) — Ground-state
  weighted Hilbert space `WeightedL2` (`weightedMeasure`), unitary gauge equivalence `gaugeEquiv`,
  strongly continuous unitary semigroup `gaugeSemigroup` (op-norm `1`, generator conjugation),
  closed Duhamel integral solutions (`tdlpt_duhamel_solution`, `tdlpt_duhamel_solution_zero_init`,
  `tdlpt_duhamel_isClassicalSolution`), expectation-value conservation and evolution ODE
  (`weighted_expectation_gaugeSemigroup_eq`, `expectation_duhamel_integral_eq`,
  `expectation_evolution_ode`), vanishing volume divergence and Gauss–Ostrogradsky boundary
  particle flux on both general bounded Lipschitz domains (`boundedLipschitz_divergence_eq_boundary_flux`,
  `boundedLipschitz_boundary_flux_eq_zero`, `boundedLipschitz_boundary_flux_nonvacuity_witness`) and
  coordinate boxes (`volume_divergence_eq_zero_of_expectation_ode`,
  `box_divergence_eq_boundary_flux`, `box_boundary_flux_eq_zero`), and time-independent LPT recovery
  (`recover_ti_energy_correction`, `instantaneousEnergyShift_const`, `dynamicEnergyShift_const`).
- **[`GaugeGroup.lean`](Papers/arxiv_2604_14812/GaugeGroup.lean)** (Section 4.1 footnote, Appendix A) — Weighted inner
  product (`weightedL2_inner_eq`, `norm_sq_gaugeEquiv`), unitary gauge-rotated strongly continuous
  group for all `t : ℝ` (`gaugeGroup`, `gaugeGroup_isUnitary`, `gaugeGroup_complexGenerator_eq`,
  `gaugeGroup_stoneGenerator_eq`), Stone's theorem construction from self-adjoint `H₀`
  (`freeUnitaryGroup`, `freeUnitaryGroup_apply_eq_phase_smul`, `gaugeHamiltonian`,
  `gaugeUnitaryGroup`, `gaugeUnitaryGroup_eq_unique_stone`), `t₀`-anchored Duhamel formula
  (`duhamelFrom`, `duhamelFrom_hasDerivAt`, `duhamelFrom_schrodinger_hasDerivAt`), and
  `gaugeUnitaryGroup_nonvacuity_witness`.
- **[`HarmonicOscillator.lean`](Papers/arxiv_2604_14812/HarmonicOscillator.lean)** (Section 4.1, Appendix C) — Driven 1D
  harmonic oscillator ground state `hoPsi0` via `TauCeti.hermiteFunction 0`, normalization and
  eigen-equation, reduction to `hoGaugeOp`, closed-form `hoPhi1`, `hoQ2`, and triple-integral
  `hoPhi2`, vanishing of higher pseudopotentials (`hoPhiSeq_higher_pseudopotential_zero`), exact
  TDSE satisfaction (`hoExactWavefun_tdse`), adiabatic monochromatic limit and AC Stark shift
  `1 / (4 (ω² - 1))` (`adiabatic_integral_tendsto`, `hoACStarkShift_eq`,
  `hoAdiabaticDynamicShift_eq`), nonadiabatic turn-on convergence (`hoNonadiabatic_tendsto_ACStarkShift`),
  and Kramers–Heisenberg sum-over-states agreement (`hoKramersHeisenberg_eq`).
- **[`HarmonicOscillatorNorm.lean`](Papers/arxiv_2604_14812/HarmonicOscillatorNorm.lean)** (Section 4.1, Appendix A) —
  Appendix A explicit harmonic oscillator `L²` vs. weighted-`L²` separation (`hoPhi1_not_memLp`,
  `hoPhi1_oneD_not_memLp`, `hoPhi1_memLp_weighted`, `hoPhi1_weighted_norm_sq_integral`,
  `hoPhi1_constOne_witness`), exact wave-function `L²` normalization
  (`hoPhi2_re_eq_neg_half_im_sq`, `hoExactWavefun_norm_sq`, `hoExactWavefun_normalized`), and
  `O(λ³)` Dyson Taylor expansion (`hoExactWavefun_taylor_isBigO`).
- **[`HybridCoordinates.lean`](Papers/arxiv_2604_14812/HybridCoordinates.lean)** (Appendix D, Figure 4) — Hybrid
  cylindrical–spherical map `hybridToCart` / `hybridToCartVec`, explicit inverse `cartToHybrid`
  between `hybridOpenDomain` (`φ ∈ (-π, π)`) and the full-measure slit domain `cartSlitDomain`, Jacobian
  determinant `r` (`hybridToCartVec_det_fderiv`), 3D volume change of variables
  (`integral_euclidean3_eq_hybrid`), and hybrid pullbacks of the gradient inner product and
  Laplacian (`gradDot_hybrid`, `laplacian_hybrid`, `laplacian_hybrid_axisymmetric`).
- **[`HybridCoordinatesHalfOpen.lean`](Papers/arxiv_2604_14812/HybridCoordinatesHalfOpen.lean)** (Appendix D) —
  Half-open azimuthal domain `hybridHalfOpenDomain` (`r > 0`, `|z| < r`, `φ ∈ [0, 2π)`), inverse
  `cartToHybridHalfOpen` on the off-axis domain `cartOffAxisDomain` (`|x₂| < ‖x‖`), bijection
  `hybridToCartVec_bijOn_halfOpen`, and 3D change-of-variables volume integrals over `φ ∈ [0, 2π)`
  and `φ ∈ (0, 2π)` (`integral_euclidean3_eq_hybrid_Ico`,
  `integral_euclidean3_eq_hybrid_Ioo_zero_two_pi`).
- **[`HydrogenFirstOrder.lean`](Papers/arxiv_2604_14812/HydrogenFirstOrder.lean)** (Section 4.2.1) — Hydrogen ground state
  `hydrogenPsi0` normalization (`hydrogenPsi0_normalized`) and Coulomb eigen-equation
  (`hydrogenPsi0_eigen_eq`), hybrid gauge operator (`hydrogen_gaugeOp_hybrid`), first-order
  `p`-state factorization (`Phi1OfPhi11`, `hydrogen_firstOrder_factorization_iff`), small-`r`
  indicial matching (`hydrogenRadialOp1_rpow`, `small_r_indicial_coeff`), and both radial and 3D
  `L²`-normalizability selection (`small_r_normalizable_selects_two`,
  `small_r_3d_normalizable_selects_two`).
- **[`HydrogenAsymptotics.lean`](Papers/arxiv_2604_14812/HydrogenAsymptotics.lean)** (Section 4.2.1) — Large-`r` conjugated
  operator `tOp` (`hydrogenRadialOp1_conj`), exact iterates `tIter 0` through `tIter 7`,
  two-term asymptotic (`large_r_series_two_term_isBigO`, `resummedH_two_term_isBigO`), uniform and
  pointwise `O(r⁻⁸)` resummation estimates (`large_r_resummation_uniform_bound`,
  `large_r_resummation_isBigO`), `r → ∞` decay (`phi11Series8_tendsto_zero`,
  `phi11Resummed_tendsto_zero`), first-order wave-function asymptotic
  (`hydrogen_wavefun_large_r_asymptotic`), and first-order induced dipole evaluation and
  small-coupling asymptotic (`hydrogen_firstOrder_dipole_integral`, `hydrogen_dipole_asymptotic`).
- **[`HydrogenAsymptoticsPDE.lean`](Papers/arxiv_2604_14812/HydrogenAsymptoticsPDE.lean)** (Section 4.2.1) — Direct
  PDE link for `phi11Series8`: eighth iterate `T_iter_eight` and `T_iter_eight_isBigO` (`O(r⁻⁹)`),
  initial condition `phi11Series8_zero`, exact telescoping radial PDE residual
  `phi11Series8_pde_residual` in Eq. (IV.21), `O(r⁻⁹)` relative radial residual
  `phi11Series8_pde_residual_isBigO`, and exact / `O(r⁻⁹)` 3D first-order gauge PDE residual for
  `Phi1OfPhi11 (phi11Series8 g)` (`phi11Series8_gauge3d_pde_residual`,
  `phi11Series8_gauge3d_pde_residual_isBigO`).
- **[`HydrogenHierarchy.lean`](Papers/arxiv_2604_14812/HydrogenHierarchy.lean)** (Section 4.2.2, Figure 3) — Second-order
  hydrogen reduction to coupled `s`- and `d`-wave radial PDEs (`Phi2OfSAndD`,
  `hydrogen_secondOrder_reduction_iff`), general radial-potential parity/degree hierarchy
  (`radialAngularOp`, `radialPhaseAnsatz`, `gaugeOp_radialPhaseAnsatz`,
  `hydrogen_gaugeOp_radialPhaseAnsatz`), and dipolar `Δℓ = ±1` selection-rule closure
  (`gradDot_monomial_selection_rule`, `gradDot_radialPhaseAnsatz_closed`,
  `pseudopotential_radialPhaseAnsatz_closed`).
- **[`Errata.lean`](Papers/arxiv_2604_14812/Errata.lean)** — Standard-Lean-axioms counterexample witnessing the remaining
  prose coupling-exponent discrepancy documented under `## Formalization Notes` below.

## Formalization Notes

All notes below refer to the compiled source `TDLPT-revised_v2.tex`
from `arXiv:2604.14812v2`.

### 1. Coupling exponent on $\Phi_2$ in Section 4.1 prose (`TDLPT-revised_v2.tex:741`)

- **Literal source expression**: `TDLPT-revised_v2.tex:741` states in prose that
  $\mathrm{e}^{\Phi_0 + \lambda\Phi_1 + \lambda\Phi_2}$ provides the exact solution of the driven
  harmonic oscillator TDSE (whereas `TDLPT-revised_v2.tex:743` writes the intended factor
  $\mathrm{e}^{\Phi_0 + \lambda\Phi_1 + \lambda^2\Phi_2}$).
- **Mathematical discrepancy and repair**: By the perturbative series Eq. (III.7)
  ($\Phi = \sum_{n=0}^\infty \lambda^n \Phi_n$), the second-order correction carries factor
  $\lambda^2$, giving $\mathrm{e}^{\Phi_0 + \lambda\Phi_1 + \lambda^2\Phi_2}$.
- **Formalized repair and counterexample**:
  - Exact TDSE satisfaction and Taylor/Dyson recovery for `hoExactWavefun`
    ($\exp(\Phi_0 + \lambda\Phi_1 + \lambda^2\Phi_2)$): `Papers.arxiv_2604_14812.hoExactWavefun_tdse`
    in [`HarmonicOscillator.lean`](Papers/arxiv_2604_14812/HarmonicOscillator.lean) and
    `Papers.arxiv_2604_14812.hoExactWavefun_taylor_isBigO` in
    [`HarmonicOscillatorNorm.lean`](Papers/arxiv_2604_14812/HarmonicOscillatorNorm.lean).
  - Counterexample proving the literal $\lambda\Phi_2$ formula fails the TDSE at $x = 0, t = \pi$
    with $g \equiv 1$ for every $\lambda \notin \{0, 1\}$:
    `Papers.arxiv_2604_14812.errata_harmonic_prose_lambda_exponent_counterexample` in
    [`Errata.lean`](Papers/arxiv_2604_14812/Errata.lean).

### 2. Bounded-domain vs. box Gauss–Ostrogradsky flux and large-`r` / azimuthal conventions

- **Bounded Lipschitz Gauss–Ostrogradsky boundary flux (`TDLPT-revised_v2.tex:551–556`)**:
  Alongside the coordinate-box formulas (`box_divergence_eq_boundary_flux` and
  `box_boundary_flux_eq_zero`), [`GaugeSemigroup.lean`](Papers/arxiv_2604_14812/GaugeSemigroup.lean)
  also proves the boundary-flux identity and vanishing outward flux on arbitrary bounded
  Lipschitz domains `Ω ⊆ ℝ^d` against `(d - 1)`-dimensional Euclidean Hausdorff measure on `∂Ω`
  (`boundedLipschitz_divergence_eq_boundary_flux`, `boundedLipschitz_boundary_flux_eq_zero`).
- **Large-`r` radial series PDE residual (`TDLPT-revised_v2.tex:889–927`)**:
  Consistent with the paper's formal semigroup expansion in Section 4.2.1,
  [`HydrogenAsymptotics.lean`](Papers/arxiv_2604_14812/HydrogenAsymptotics.lean) establishes the
  uniform `O(r⁻⁸)` resummation bound against the eight-term formal series `phi11Series8`, and
  [`HydrogenAsymptoticsPDE.lean`](Papers/arxiv_2604_14812/HydrogenAsymptoticsPDE.lean) proves
  that `phi11Series8` satisfies both the driven radial PDE Eq. (IV.21) and (under `Phi1OfPhi11`)
  the 3D first-order gauge PDE Eq. (IV.19) up to explicit telescoping `O(r⁻⁹)` residuals.
- **Azimuthal coordinate intervals (`TDLPT-revised_v2.tex:1342, 1413`)**:
  [`HybridCoordinates.lean`](Papers/arxiv_2604_14812/HybridCoordinates.lean) works on the open
  slit domain with `φ ∈ (-π, π)` for local differentiability, while
  [`HybridCoordinatesHalfOpen.lean`](Papers/arxiv_2604_14812/HybridCoordinatesHalfOpen.lean)
  complements it with the literal `[0, 2π)` bijection onto the off-axis domain `|z| < ‖x‖` and
  change-of-variables volume integrals on both `[0, 2π)` and `(0, 2π)`.

### Minor typographical observation

- **Appendix B semigroup exponent (`TDLPT-revised_v2.tex:1292`)**: Writes
  $\mathrm{e}^{-\mathrm{i} s_n \hat{H}_0}\psi_0(x)$ in place of
  $\mathrm{e}^{-\mathrm{i} s_n E_0}\psi_0(x)$ from line `1263`; both expressions coincide because
  $\hat{H}_0 \psi_0 = E_0 \psi_0$.
