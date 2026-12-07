# Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`).

## Summary

All definitions, analytical derivations, stability/dichotomy classifications, local invariant-graph reductions, Melnikov integral evaluations, unimodality/threshold trichotomies, manifold-splitting transport/separation bridges, refutations and repairs of three localized source discrepancies, and Table 1 non-vacuity checks in Sections 2–5 and Appendices A–B are formalized cleanly inside `namespace Papers.arxiv_2604_24042` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In Section 5.2, persistence of the perturbed hyperbolic saddle and invariant-manifold splitting, transversal crossings, and separation are deduced from the proved `PaperLib` theorem:

* `Dynamics.malhotraWiggins_aperiodic_melnikov_splitting` ([`AperiodicMelnikov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Melnikov/AperiodicMelnikov.lean), proved under standard Lean axioms): N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci. 8 (1998), 401–456, Theorem 2.1.

Numerical ODE solver integrations and quadrature diagnostics in Appendix A/B (`Fig1_AdiabaticLag.pdf`–`Fig6_Appendix_Leakage.pdf`, Table 1 BDF runs) are outside the analytic scope, while all algebraic, asymptotic, and threshold parameter assumptions from Table 1 and Figure 3 are witnessed analytically in [`NonVacuity.lean`](Papers/arxiv_2604_24042/NonVacuity.lean). Three localized mathematical discrepancies in the source preprint are refuted and repaired with full downstream proofs; see `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers/arxiv_2604_24042/`)

* [`Model.lean`](Papers/arxiv_2604_24042/Model.lean) — **Sec. 2 & App. A.1**: Complex KPO right-hand side `complexKpoRHS`, planar Cartesian vector field `planarKpoField`, complex/planar ODE equivalence, `ContDiff ℝ ⊤` smoothness, origin Jacobian `kpoOriginJacobian` and characteristic roots, threshold `kpoThreshold`, linear & nonlinear asymptotic stability (`origin_locallyAsymptoticallyStable_of_lt_threshold`), super-threshold saddle eigenstructure & Lyapunov instability (`origin_saddle_of_gt_threshold`, `origin_not_isLyapunovStable_of_gt_threshold`), and complete classification of frozen-time resonant equilibria (`frozenResonantEqPos`/`Neg`, `planarKpoField_resonant_eq_zero_iff`).
* [`HamiltonianSkeleton.lean`](Papers/arxiv_2604_24042/HamiltonianSkeleton.lean) — **Sec. 3 & App. A.2**: Undamped `effectiveHamiltonian`, identification of `TauCeti.stdSymplecticForm.hamiltonianVectorField` with `planarKpoField 0 Δ K p₀`, energy conservation, origin pitchfork & elliptic centers, symplectomorphism `rotatedFrameEquiv`, bounded lemniscate geometry (`‖u‖² ≤ 2 p₀ / K`), `canonicalHomoclinic` orbit (`isHomoclinicOrbit_canonicalHomoclinic`, tube containment, nonzero velocity), `canonicalLobeArea`, and refutations and exact repairs for the three localized source discrepancies.
* [`VariationalDichotomy.lean`](Papers/arxiv_2604_24042/VariationalDichotomy.lean) — **Sec. 4.1**: Resonant vacuum solution invariance, origin variational generator `variationalGen` and explicit diagonal propagator `variationalEvol`, autonomous classification, `logisticPump` and exact closed-form integral `logistic_sub_half_integral`, subcritical Coppel exponential dichotomy on `ℝ` (`subcritical_logistic_hasUniformDichotomy`), failure of global dichotomy across threshold (`not_hasUniformDichotomy_of_crosses_threshold`, `supercritical_logistic_not_hasUniformDichotomy`), early-time stable and late-time saddle half-line dichotomies, and detuning roughness (`subcritical_logistic_detuned_hasUniformDichotomy`, `lateTime_logistic_detuned_hasUniformDichotomy`).
* [`InvariantGraphReduction.lean`](Papers/arxiv_2604_24042/InvariantGraphReduction.lean) — **Sec. 4.2–4.3 & App. A.1/B.1**: Local invariant-graph ansatz `y = a₃(t) x³ + x⁵ R(t, x)`, exact PDE residual `graphInvarianceResidual` and `o(x³)` equivalence to `a₃' + (4 p - κ) a₃ = -K`, forward coefficient ODE `a3Forward` (uniqueness, logistic integrating factor, exponential forgetting, asymptotic limit `-K / (4 pMax - κ)` and eventual negativity), quintic reduced normal form `reducedQuinticRHS` (`O(x⁷)` error), sign preservation, `w = x⁻⁴` transform, `movingBranch` existence/forgetting/transient-insensitivity/convergence, and frozen-time algebraic root `reducedFrozenRoot` mismatch (`not_solution_reducedFrozenRoot`, `tendsto_movingBranch_sub_reducedFrozenRoot_atTop`).
* [`MelnikovSplitting.lean`](Papers/arxiv_2604_24042/MelnikovSplitting.lean) — **Sec. 5.1 & App. A.2**: Gaussian gate modulation `gaussianPulse`, `gatePump`, and `kpoGatePerturbation`, exact decomposition `planarKpoField_gate_eq`, smoothness and uniform `C²` bounds (`exists_bound_kpoGatePerturbation`), `Dynamics.aperiodicMelnikov` splitting (`kpo_melnikov_detuning_zero`, `kpo_melnikov_dissipation`, `kpo_melnikov_pulse_ibp`, `aperiodicMelnikov_kpoGatePerturbation`, `aperiodicMelnikov_canonical_eval_zero`), `sech²` kernel `melnikovKernelG`, oddness, decay at `±∞`, and folded half-line derivative `melnikovKernelGDeriv` (`hasDerivAt_melnikovKernelG`, `continuous_melnikovKernelGDeriv`).
* [`MelnikovTransport.lean`](Papers/arxiv_2604_24042/MelnikovTransport.lean) — **Sec. 5.2 & App. A.2**: Evenness and zero-crossing unimodality proof of `melnikovKernelGDeriv` (`melnikovKernelGDeriv_zero_pos`, unique peak `melnikovPeakTime`, global maximum `melnikovKernelMax`), `kpoMelnikovMax` and `kpoCriticalAmplitude`, zero-count trichotomy (`kpo_melnikov_no_zeros_of_lt_critical`, `kpo_melnikov_unique_tangential_zero_of_eq_critical`, `kpo_melnikov_two_simple_zeros_of_gt_critical`, `kpo_melnikov_zero_dissipation_always_splits`), detuning invariance, and Malhotra–Wiggins transport/separation bridge theorems (`kpo_gate_separated_of_lt_critical`, `kpo_gate_transversal_at_simpleZero`, `kpo_gate_two_transversal_crossings_of_gt_critical`, `kpo_gate_transversal_at_zero_dissipation`).
* [`NonVacuity.lean`](Papers/arxiv_2604_24042/NonVacuity.lean) — **App. A Table 1**: Joint non-vacuity witnesses across all parameter regimes (`κ = 1, K = 1, p₀ = 3/2, pMax = 5/2, γ = 3/2, tc = 5, σ = 3/10`), including explicit rigorous threshold bracket `1 / 10 < kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10) < 6` witnessing both sub-threshold manifold separation (`A = 1 / 10`) and super-threshold two-crossing turnstile transport (`A = 6`).
* `## Formalization Notes` — Refutations and exact repairs for the three localized source discrepancies.

### Supporting Reusable Modules (`PaperLib/Dynamics/Melnikov/`)

* [`AperiodicSection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Melnikov/AperiodicSection.lean) (standard Lean axioms) — Planar Euclidean norm `euclidNorm2D`, `IsPlanarHyperbolicSaddle`, `IsHomoclinicOrbit`, improper `aperiodicMelnikov` integral and Hamiltonian Fréchet-derivative identities, normal cross-section `normalCrossSectionDir`, perturbed saddle and primary crossing predicates, and construction of global perturbed homoclinic orbits from equal crossings.
* [`AperiodicMelnikov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/Melnikov/AperiodicMelnikov.lean) (standard Lean axioms) — Proved Malhotra–Wiggins splitting theorem `Dynamics.malhotraWiggins_aperiodic_melnikov_splitting`, simple-zero transversal homoclinic corollary `aperiodic_melnikov_transversal_of_simpleZero`, uniform-negativity manifold separation corollary `aperiodic_melnikov_separated_of_neg_sup`, and baseline/sharpness theorems (`aperiodicMelnikov_zero_perturbation`, `isPlanarHyperbolicSaddle_quartic_saddle`, `melnikov_simple_zero_sharpness`).

## Formalization Notes

The notes below record three localized mathematical discrepancies in the source preprint identified during the Lean 4 formalization of Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit* (`arXiv:2604.24042v1`), `Kerr_cat_qubit_Arxiv.tex`. Each discrepancy admits an exact mathematical repair preserving all downstream Section 5 Melnikov splitting and transport results; all counterexamples, repairs, and downstream proofs are formalized under standard Lean axioms in [`HamiltonianSkeleton.lean`](Papers/arxiv_2604_24042/HamiltonianSkeleton.lean), [`MelnikovSplitting.lean`](Papers/arxiv_2604_24042/MelnikovSplitting.lean), [`MelnikovTransport.lean`](Papers/arxiv_2604_24042/MelnikovTransport.lean), and [`NonVacuity.lean`](Papers/arxiv_2604_24042/NonVacuity.lean).

### 1. Hardware-Frame Homoclinic Time-Reversal Symmetry (`Kerr_cat_qubit_Arxiv.tex:370-379`)

* **Source claim (`arXiv:2604.24042v1`, Sec. 3.2, `Kerr_cat_qubit_Arxiv.tex:370-379`)**:
  The manuscript states that in the original `(x, y)` hardware frame the right homoclinic lobe `(x_h(t), y_h(t))` can be parameterized so that `x_h(-t) = x_h(t)` (even) and `y_h(-t) = -y_h(t)` (odd).
* **Obstruction / Counterexample**:
  Along the resonant zero-energy contour `H(x, y) = (K / 4)(x² + y²)² + p₀ x y = 0` (`K > 0`), any trajectory satisfying `y_h(-t) = -y_h(t)` must satisfy `y_h(0) = 0`, which forces `(K / 4) x_h(0)⁴ = 0`, i.e., `u_h(0) = (0, 0)`. Consequently, no nonconstant `H = 0` homoclinic orbit to `(0, 0)` can satisfy `y_h(-t) = -y_h(t)`.
  * Counterexample theorems in `Papers.arxiv_2604_24042`:
    * `eq_zero_at_zero_of_effectiveHamiltonian_eq_zero_of_odd_snd`
    * `not_even_fst_of_nonconstant_homoclinic`
    * `not_odd_snd_of_isHomoclinicOrbit`
* **Exact Repair**:
  In the rotated frame `(X, Y) = ((x + y)/√2, (y - x)/√2)` (`rotatedFrameEquiv`), `X_h(t)` is odd and `Y_h(t)` is even (`rotatedFrameEquiv_canonicalHomoclinic_neg_time`). In the hardware frame `(x, y)`, this corresponds to the anti-diagonal reflection `(x_h(-t), y_h(-t)) = (-y_h(t), -x_h(t))` (`canonicalHomoclinic_neg_time`). In particular, the product `x_h(t) y_h(t)` entering the Melnikov integrand remains strictly even (`canonicalHomoclinic_prod_even`), so every downstream Melnikov integral in Section 5 is unaffected.

### 2. Exact Resonant Lobe Area (`Kerr_cat_qubit_Arxiv.tex:1461`)

* **Source claim (`arXiv:2604.24042v1`, App. A.2, `Kerr_cat_qubit_Arxiv.tex:1461`)**:
  Appendix A.2 writes `A_lobe = 4 p₀ / (3 K)` for the positive geometric phase-space area enclosed by one lobe of the `H = 0` lemniscate separatrix.
* **Obstruction / Counterexample**:
  Integrating the exact polar representation `r²(θ) = -(2 p₀ / K) cos(2 θ)` on `θ ∈ [π / 4, 3 π / 4]` (`canonicalLobeArea_eq_polar_integral`), as well as evaluating the improper symplectic line integral `(1 / 2) ∫_{-∞}^{∞} (x_h y_h' - y_h x_h') dt` along the canonical homoclinic orbit (`canonicalHomoclinic_signed_area`), gives exact area `p₀ / K` (consistent with `M(0) = -κ A_lobe = -1.5` at `κ = 1, K = 1, p₀ = 1.5` in `Fig3_MelnikovSplitting_canonical.pdf`), rather than `4 p₀ / (3 K)`.
  * Refutation theorem in `Papers.arxiv_2604_24042`:
    * `canonicalLobeArea_ne_paper_claim` (`canonicalLobeArea K p₀ ≠ 4 * p₀ / (3 * K)` for `0 < K, 0 < p₀`)
* **Exact Repair**:
  Define `canonicalLobeArea K p₀ := p₀ / K`, verified by both polar quadrature (`canonicalLobeArea_eq_polar_integral`) and the signed symplectic line integral (`canonicalHomoclinic_signed_area`), and used in `kpo_melnikov_dissipation`, `aperiodicMelnikov_kpoGatePerturbation`, `aperiodicMelnikov_canonical_eval_zero`, and `kpoCriticalAmplitude`.

### 3. Time Orientation of Appendix A.2 Homoclinic Ansatz (`Kerr_cat_qubit_Arxiv.tex:1488-1495`)

* **Source claim (`arXiv:2604.24042v1`, App. A.2, `Kerr_cat_qubit_Arxiv.tex:1488-1495`)**:
  Appendix A.2 evaluates the Melnikov integral using `x_h(t) = √(p₀ / K) e^{p₀ t} sech(2 p₀ t)` and `y_h(t) = -√(p₀ / K) e^{-p₀ t} sech(2 p₀ t)` (`paperHomoclinicAnsatz`), stating that this parameterization fixes the orientation making the signed line integral `(1 / 2) ∫ (x_h y_h' - y_h x_h') dt = -A_lobe < 0`.
* **Obstruction / Counterexample**:
  Because of the exponential signs `e^{± p₀ t}`, `paperHomoclinicAnsatz K p₀` lies on `H = 0` and decays to `(0, 0)` as `t → ±∞`, yet solves the **time-reversed** Hamiltonian ODE `u'(t) = -X_H(u(t))` (`paperHomoclinicAnsatz_hasDerivAt_neg`), fails the forward Hamiltonian ODE `u'(t) = X_H(u(t))` at `t = 0` (`paperHomoclinicAnsatz_not_hasDerivAt_zero`), and has **positive** signed area `+canonicalLobeArea K p₀` (`paperHomoclinicAnsatz_signed_area`), opposite to `-A_lobe` in `Kerr_cat_qubit_Arxiv.tex:1475`.
  * Counterexample theorems in `Papers.arxiv_2604_24042`:
    * `paperHomoclinicAnsatz_hasDerivAt_neg`
    * `paperHomoclinicAnsatz_not_hasDerivAt_zero`
    * `paperHomoclinicAnsatz_signed_area`
* **Exact Repair**:
  Reverse time `t ↦ -t` (`paperHomoclinicAnsatz_eq_neg_time`), giving the forward canonical homoclinic parameterization
  `canonicalHomoclinic K p₀ t = (√(p₀ / K) e^{-p₀ t} sech(2 p₀ t), -√(p₀ / K) e^{p₀ t} sech(2 p₀ t))`.
  This solves the forward Hamiltonian ODE `HasDerivAt (canonicalHomoclinic K p₀) (X_H (canonicalHomoclinic K p₀ t)) t` (`canonicalHomoclinic_hasDerivAt`), satisfies `Dynamics.IsHomoclinicOrbit` (`isHomoclinicOrbit_canonicalHomoclinic`), and yields `(1 / 2) ∫ (x_h y_h' - y_h x_h') dt = -p₀ / K = -A_lobe` (`canonicalHomoclinic_signed_area`), restoring all signs in Section 5 and Appendix A.2.

## Source & Attribution

* **Title**: *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit*
* **Author**: Stephen Wiggins
* **Canonical Source**: `https://arxiv.org/abs/2604.24042` (`arXiv:2604.24042v1`)
* **Copyright**: Copyright © 2026 Stephen Wiggins (`arXiv:2604.24042v1`).
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — `https://creativecommons.org/licenses/by/4.0/` (legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Warranty Disclaimer**: The original work and this adaptation are provided on an "as-is" basis without warranties of any kind (see CC BY 4.0 Section 5, `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Modifications / Adaptation Notice**: AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2604.24042v1` LaTeX source (mathematical definitions, theorems, and proofs translated and formalized in Lean 4; three localized mathematical discrepancies in the source preprint repaired and documented in `## Formalization Notes`).
* **Non-Endorsement**: No endorsement by the original author is implied.
