# Explicit Counterexamples to Frank--Loss Optimizer Conjectures (`arXiv:2610.15787v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Explicit counterexamples to Frank-Loss optimizer conjectures for critical Dirac and vector Sobolev inequalities*
- **Author(s)**: Bartosz Bieganowski, Jarosław Mederski
- **Copyright**: Copyright © 2026 Bartosz Bieganowski, Jarosław Mederski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15787v2 (`arXiv:2610.15787v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the results and proofs of `manuscript2.tex` (`arXiv:2610.15787v2`) inside `namespace Papers.arxiv_2610_15787`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero new `megatheorem` declarations.

Main formalized results:
- **3D & arbitrary-dimension spinorial disproof (`thm_FL_spinor_all_d`, `corollary_spinor_d3`, `psiLY_nonoptimal`)**: explicit Hermitian Clifford representations in all dimensions `d ≥ 2`, exact quotients for the constant-direction Aubin--Talenti spinor and the entire Frank--Loss conformal spinor family, strict log-convexity of `Real.Gamma` proving `I_AT d / I_FL d < 1`, and the 3D bound `C_s ≤ (18π)^{1/3} < C_s^{LY}`.
- **Gauge seminorm & conformal invariance (`lem_gauge`, `lem_vector_conformal_invariance`)**: exact minimization of the nonlinear `L^p` gauge seminorm by divergence-free fields (`∇ · (|A|^{p-2} A) = 0`), smooth compactly supported density in `Y_d`, and Möbius pullback invariance of `MemCurlSpaceD`, `curlNormD`, `gaugeSeminormD`, `R_d_v`, and `Q_d_v` for `d ≥ 3`.
- **Higher-dimensional vector disproof (`thm_FL_vector_all_d`, `thm_FL_vector_odd`)**: exact Beta and Gamma formulas `beta_G_d` / `G_d_eq_gamma`, exact Rayleigh quotients of `lydmPotD m` (`d = 2m + 1`, `m ≥ 1`) and of the azimuthal trial field `trialAzimD d` (`d ≥ 3`), the sub-optimality ratio `Theta_d d = Z_d d ^ (1 / d) < 1` (`eq:Theta-d`) and energy-level ratio `ThetaQ_d d = √(Z_d d) < 1` for all `d ≥ 3` (verified explicitly for `d = 3` and by central-binomial bounds and exponential monotonicity for `d ≥ 4`), the universal upper bound `S_d^v ≤ Q_d^v(A_{T,d}) = 2^{d/2} |S^d|^{1/2} b_d / √G_d` for all `d ≥ 3` (both even and odd), and for odd `d = 2m + 1` the strict disproof `S_d^v ≤ Q_d^v(A_{T,d}) < Q_d^v(c F^* A_{LYDM,d} + G)`.
- **3D main theorem, Wang--Zhang symmetric comparison & product threshold (`thm_main`, `question_WZ_symmetric_neg`, `sharpCurl3D_bounds_and_wangZhangJ2`, `sharpDiracConst3D_mul_sharpCurlConst3D_lt_four_sharpScalarSobolev3D`)**: `S ≤ S^T ≤ (8√10 / 7)π < 4π`, `C_v ≤ C_v^T < C_v^{LY}`, `J_2(A_T) = (40/49)^{2/3} J_2(A_{LY}^+) < J_2(A_{LY}^+)`, non-optimality of the full conformal/gauge orbit of `lossYauPot3D w` for every unit direction `w ∈ S^2`, and the strict Section 7 threshold `C_s C_v < 4 S_3`.

## Module Map

| Module | Source Scope | Main Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2610_15787.Defs` | Sections 1–6 | Core spaces (`MemDiracDomain3D`, `MemCurlSpaceD`), operators (`HasWeakDiracDeriv3D`, `HasWeakExtDeriv`, `HasWeakCurl3D`, `HasWeakDivZero`), gauge seminorms, sharp constants, and symmetry classes |
| `Papers.arxiv_2610_15787.Gauge` | Lemma `lem:gauge` | Hölder/Young optimality for `HasWeakDivZero` fields and smooth exterior-derivative computations |
| `Papers.arxiv_2610_15787.Conformal` | Section 5 | Smooth compactly supported density in `Y_d` via Friedrichs mollifiers and cutoff stability |
| `Papers.arxiv_2610_15787.Spinor3D` | Section 3 | Constant-direction Pauli spinor reduction and 3D Aubin--Talenti bound `C_s ≤ (18π)^{1/3} < C_s^{LY}` |
| `Papers.arxiv_2610_15787.SpinorAllDim` | Section 4 | Explicit Clifford matrices (`d ≥ 2`), `thm_FL_spinor_all_d`, `corollary_spinor_d3`, and `psiLY_nonoptimal` |
| `Papers.arxiv_2610_15787.LYDM` | Section 5 | Odd-dimensional `lydmPotD m`, skew endomorphism `sigmaEndo`, Jacobian projection, and exact `L^d` / `L^{d/2}` Beta norms |
| `Papers.arxiv_2610_15787.VectorSlicing` | Section 5 | Azimuthal trial field `trialAzimD d`, `HasWeakExtDeriv`, `HasWeakDivZero`, and stereographic slice formula |
| `Papers.arxiv_2610_15787.MobiusGroup` | Section 5 | Bilinear two-form pullback algebra, `MobiusTransform d`, singular locus regularity, and `pullbackOneForm`/`pullbackTwoForm` |
| `Papers.arxiv_2610_15787.MobiusInvariance` | Lemma `lem:vector-conformal-invariance` | `L^d` / `L^{d/2}` isometries, exterior-derivative commutation, gauge-seminorm invariances, and conformal quotient invariance |
| `Papers.arxiv_2610_15787.VectorAllDim` | Section 5 (`thm:FL-vector-all-d`) | Beta/Gamma constants `G_d`, `b_d`, `Z_d`, `Theta_d < 1`, exact trial evaluation, universal `d ≥ 3` bound on `S_d^v`, and odd-dimensional orbit disproof |
| `Papers.arxiv_2610_15787.AzimuthalThreeD` | Sections 2 & 6 | Reflected twin potentials `lossYauTwinPlus`/`Minus`, `SO(2)` invariance, `S ≤ S^T ≤ (8√10 / 7)π < 4π`, and `J_2` comparison |
| `Papers.arxiv_2610_15787.MainTheorems` | Sections 1 & 7 (`thm:main`) | `SO(3)` orbit conjugation for arbitrary unit `w ∈ S^2`, full 3D `thm_main`, `question_WZ_symmetric_neg`, and `C_s C_v < 4 S_3` |
| `Papers.arxiv_2610_15787` | Root export | Public re-export of all paper formalization modules |

Reusable paper-independent background was placed in `PaperLib/Analysis/Sobolev/HomogeneousGradient.lean` (`IsDistributionalCurlFree`, compact-connected and annulus Poincaré--Wirtinger inequalities, distributional Poincaré lemma on `ℝ^n`, and `∇ C_c^∞` density / curl-free characterization of `TauCeti.d1p0Submodule`).
