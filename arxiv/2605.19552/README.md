# Large Order Enumerative Geometry, Black Holes and Black Rings (`arXiv:2605.19552v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, generating-series identities, asymptotic
expansions, black-hole/black-ring entropy diagnostics, and convergence-acceleration transforms in
`arXiv:2605.19552v3` (*SciPost Phys.* 21, 118 (2026)).

## Formalization Notes

This file records minor typographical and normalization discrepancies encountered while formalizing
`DTgrowthpap_v3.tex` (`arXiv:2605.19552v3`, Sergei Alexandrov, Albrecht Klemm, and Boris Pioline,
*Large Order Enumerative Geometry, Black Holes and Black Rings*, *SciPost Phys.* 21, 118 (2026),
https://arxiv.org/abs/2605.19552, DOI: https://doi.org/10.21468/SciPostPhys.21.5.118, CC BY 4.0).
In each case, the underlying physical and mathematical argument in the paper is sound; the Lean
modules include both a concrete counterexample witness to the literal printed expression and the
amended statement used downstream.

---

### 1. Genus-Zero Sign in the Fixed-Genus Conifold Prefactor (Section 2.3, eq. `aggrowth`)

- **Source location**: `DTgrowthpap_v3.tex`, Section 2.3, eq. `aggrowth` and eq. `allgenusleading`.
- **Note**: Equation `aggrowth` writes the leading fixed-genus asymptotic prefactor
  as `a_g = (2g - 1) |B_{2g}| / (2g)! · (𝒱 / (2π))^{2g - 2}` (`gvAsympCoeffUnrepaired V g`). For
  every `g ≥ 1`, `2g - 1 > 0` and this coincides with `|(2g - 1) B_{2g}| / (2g)! · (𝒱 / (2π))^{2g - 2}`
  (`gvAsympCoeff V g`). At `g = 0`, however, `B_0 = 1` and `2g - 1 = -1`, so placing `2g - 1`
  outside the absolute value produces `-(2π / V)² < 0` instead of the positive genus-zero constant
  `+(2π / V)² > 0` from eq. `eq:asymg0`.
- **Lean declarations** (`Defs.lean`, `ConifoldAndGVAsymptotics.lean`):
  - Repaired prefactor and large-genus equivalence:
    `Papers.arxiv_2605_19552.gvAsympCoeff`,
    `Papers.arxiv_2605_19552.gvAsympCoeffUnrepaired_eq_gvAsympCoeff_of_one_le`,
    `Papers.arxiv_2605_19552.gvAsympCoeff_isEquivalent_atTop`.
  - Discrepancy witnesses at `g = 0`:
    `Papers.arxiv_2605_19552.erratum_gvAsympCoeffUnrepaired_zero_eq`,
    `Papers.arxiv_2605_19552.erratum_gvAsympCoeffUnrepaired_zero_lt_zero`,
    `Papers.arxiv_2605_19552.erratum_gvAsympCoeffUnrepaired_X5_witness`,
    `Papers.arxiv_2605_19552.erratum_gvLeadingAsymp_zero_neg`.

---

### 2. Subleading `O(d^{-1})` Coefficient in the Kink Spin Expansion (Section 3.3.3, eq. `omkink-app`)

- **Source location**: `DTgrowthpap_v3.tex`, Section 3.3.3, eq. `omkink-app`.
- **Note**: Expanding the exact BMPV–black-ring transition spin parameter
  `ω_kink(d) = bmpvOmega κ d (kinkChargeExact κ c₂ d)` (eq. `omkink`) at large degree `d` yields
  `1 - (3 κ + 4 c₂) / (16 d) + √(κ / 8) (κ + c₂) / d^{3/2} + O(d^{-2})` (formalized as
  `kinkOmegaApprox`). Equation `omkink-app` prints `1 - (3 κ + 4 c₂) / (8 d)` in place of
  `1 - (3 κ + 4 c₂) / (16 d)` (`kinkOmegaApproxUnrepaired`), leaving a non-vanishing `O(d^{-1})`
  discrepancy `(3 κ + 4 c₂) / (16 d)` (whose rescaled limit `d (ω_kink(d) - kinkOmegaApproxUnrepaired) → (3 κ + 4 c₂) / 16`
  evaluates to `215 / 16` on `X5` and `31 / 2` on `X4_2`).
- **Lean declarations** (`Defs.lean`, `BlackRingsAndKink.lean`):
  - Exact kink charge and `O(d^{-2})` repaired expansion:
    `Papers.arxiv_2605_19552.kinkChargeExact_eq`,
    `Papers.arxiv_2605_19552.kinkOmegaApprox`,
    `Papers.arxiv_2605_19552.kinkOmega_approx_isBigO`.
  - Counterexamples to the printed `O(d^{-1})` term:
    `Papers.arxiv_2605_19552.kinkOmegaApproxUnrepaired_tendsto_error`,
    `Papers.arxiv_2605_19552.kinkOmegaApproxUnrepaired_not_isBigO`,
    `Papers.arxiv_2605_19552.kinkOmegaApproxUnrepaired_X5_counterexample`,
    `Papers.arxiv_2605_19552.kinkOmegaApproxUnrepaired_X4_2_counterexample`.

---

### 3. Summation Cutoff in the Taub–NUT Plethystic Exponent (Section 4, eq. `ZPTOm5`)

- **Source location**: `DTgrowthpap_v3.tex`, Section 4, eq. `ZPTOm5`.
- **Note**: Rewriting the single-particle GV–PT exponent in terms of the 5D BPS index
  `Ω_5(d, m)` with prefactor `q² / (1 - q)⁴` (`taubNUTPrefactor`) requires summing over the full
  support `|m| ≤ g_max(d) + 1 = |m_min(d)| + 2` (`ptTaubNUTSingleParticle`), because multiplying by
  `(1 - q)²` extends a Laurent polynomial supported on `[1 - g_max, g_max - 1]` to
  `[-g_max - 1, g_max + 1]`. Equation `ZPTOm5` restricts the inner sum to
  `|m| ≤ |m_min(d)|` (`ptTaubNUTSingleParticleUnrepaired`), which on `X5` at `d = 1` (`m_min(1) = 0`,
  `GV_1^{(0)} = 2875`, `GV_1^{(1)} = 0`) yields `[q¹][y¹] = 0` instead of `PT(1, 1) = 2875`.
- **Lean declarations** (`PTInvariants.lean`):
  - Counterexample on `X5` at `(d, m) = (1, 1)`:
    `Papers.arxiv_2605_19552.erratum_ptTaubNUTUnrepaired_X5_counterexample`.
  - Repaired Taub–NUT plethystic identities:
    `Papers.arxiv_2605_19552.ptSingleParticle_eq_taubNUT`,
    `Papers.arxiv_2605_19552.ptPartitionSeries_eq_taubNUT`.

---

### 4. Auxiliary Index in the `E`-Algorithm Recurrence (Appendix B, eq. `E_N`)

- **Source location**: `DTgrowthpap_v3.tex`, Appendix B, eq. `E_N`.
- **Note**: In Brezinski's `E`-algorithm recurrence eliminating `∑_{k = 1}^N c_k f_k(d)`, the
  step-`(N + 1)` denominator evaluates the finite difference of the auxiliary sequence at index
  `N + 1` (`g_{N, N + 1}(d + 1) - g_{N, N + 1}(d)`, formalized as `NumericalAnalysis.eAlgorithm`).
  Equation `E_N` prints an unbound index `k` (`f_{N - 1}^{(k)}(d + 1) - f_{N - 1}^{(N)}(d)`,
  formalized as `eAlgorithmUnrepaired`), which for `k = 2, N = 1, d = 1` on `s_d = u_* + c / d`
  evaluates to `u_* + c / 3 ≠ u_*` (`c ≠ 0`).
- **Lean declarations** (`ExtrapolationAndMellin.lean`):
  - Counterexample at `(k, N, d) = (2, 1, 1)`:
    `Papers.arxiv_2605_19552.eAlgorithmUnrepaired_erratum_N1`.
  - Repaired exact elimination theorem:
    `Papers.arxiv_2605_19552.eAlgorithm_asymptotic_elim`.

---

### 5. Positive-`χ` MacMahon Saddle-Point Prefactor (Appendix D, eq. `assMcMpos`)

- **Source location**: `DTgrowthpap_v3.tex`, Appendix D, eq. `assMcMpos`.
- **Note**: For `χ > 0`, the coefficients `ω_χ(n)` of `M(q)^χ = ∏_{k ≥ 1} (1 - q^k)^{-k χ}`
  are non-negative and the Cauchy integral on `|q| = e^{-t_*}` is dominated by a single real saddle
  point `t_* = (2 χ ζ(3) / n)^{1/3}`. Evaluating the Gaussian integral `(2π)⁻¹ ∫_{-∞}^∞
  exp(-3 χ ζ(3) t_*^{-4} y²) dy = t_*² / √(12π χ ζ(3))` yields the prefactor `1 / √(12π χ)`
  (agreeing at `χ = 1` with Wright, *Quart. J. Math.* 2 (1931), 177–189, and Meinardus, *Math. Z.*
  61 (1954), 289–302). Equation `assMcMpos` prints `2 / √(12π χ)`—carrying over the factor of `2`
  from eq. `assMcMneg`, where `2` legitimately arises from summing two complex-conjugate saddle
  points `t_± = (2 |χ| ζ(3) / n)^{1/3} e^{± iπ/3}` for `χ < 0`.
- **Lean declarations** (`MacMahonAsymptotics.lean`):
  - Single-saddle Gaussian evaluation and factor-of-`2` comparison (`χ ≥ 1`):
    `Papers.arxiv_2605_19552.macMahonPosAsympRepaired`,
    `Papers.arxiv_2605_19552.erratum_macMahonPosAsymp_factor_two`.
  - Conjugate two-saddle Gaussian evaluation (`χ < 0`, confirming eq. `assMcMneg`):
    `Papers.arxiv_2605_19552.macMahonNegAsymp`,
    `Papers.arxiv_2605_19552.macMahonNeg_two_saddles_eq`.

---

### 6. Minor Typographical Notes in Intermediate Displays (Appendices C–D)

- **Appendix C (eq. `gsp-Fd` vs eq. `contr-saddle`)**: maximizing `2g Re log(2 sin(λ / 2)) - 𝒜 g²`
  gives `g_sp = Re log(2 sin(λ / 2)) / 𝒜` with `+1 / 2` in the expanded leading expression
  (`Papers.arxiv_2605_19552.saddlePointGenus`,
  `Papers.arxiv_2605_19552.saddlePointAction_critical_and_square`). In addition, eq. `gsp-Fd`
  writes `L_2 = log((V / (2π²)) d_k log d_k)` (`2ξ`) in place of `L_1 = log((V / (4π²)) d_k log d_k)`
  (`ξ`) in the numerator (`saddlePointGenusLiteral` vs `saddlePointGenus` in `ExtrapolationAndMellin.lean`),
  whereas eq. `contr-saddle` uses `L_1`.
- **Appendix D (Mellin transform and Cauchy contour integral for `ω_χ(n)`)**: in the Mellin
  transform of `log M(e^{-t})`, the upper integration limit is `∞`
  (`Papers.arxiv_2605_19552.hasMellin_macMahonLogF`), and in the Cauchy integral representation of
  `ω_χ(n)`, the integrand is `dq / q^{n + 1}` with `+1 / (2πi) ∫_{-iπ + ε}^{iπ + ε}` after
  accounting for clockwise circle orientation under `q = e^{-t}`
  (`Papers.arxiv_2605_19552.macMahonPowerCoeff_eq_cauchy_integral`,
  `Papers.arxiv_2605_19552.cauchy_orientation_sign_at_zero`).

## Source & Attribution

- **Title**: *Large Order Enumerative Geometry, Black Holes and Black Rings*
- **Author(s)**: Sergei Alexandrov, Albrecht Klemm, Boris Pioline
- **Copyright**: Copyright © 2026 Sergei Alexandrov, Albrecht Klemm, Boris Pioline (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19552 (`arXiv:2605.19552v3`); DOI: https://doi.org/10.21468/SciPostPhys.21.5.118; SciPost Phys. 21, 118 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Modeling Notes

All Lean declarations reside in `namespace Papers.arxiv_2605_19552` (re-exported by
`Papers/arxiv_2605_19552.lean`) and compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Scope of formalization**: Every analytical derivation, formal power/Laurent series identity,
  plethystic wall-crossing relation, saddle-point integral, large-order asymptotic limit, and
  extrapolation operator across Sections 2–5 and Appendices A–D of `DTgrowthpap_v3.tex`
  (`arXiv:2605.19552v3`) is formalized.
- **Geometric and physical inputs**: One-parameter Calabi–Yau threefolds (including the 13
  hypergeometric models `X5` through `X2_2_2_2`), their topological invariants `(χ, κ, c₂, μ⁻¹)`,
  Picard–Fuchs operators, period transition matrices, and integer Gopakumar–Vafa sequences
  `gv : ℕ → ℕ → ℤ` are represented directly via their explicit hypergeometric,
  differential-operator, and generating-series definitions (`HypergeometricCYModel`), rather than
  moduli stacks of stable maps or 5D supergravity field equations. High-degree numerical period
  tabulations and plots reported in the paper are represented analytically via their exact symbolic
  definitions and low-degree witnesses on `X5` and `X4_2`.
- **Explicit asymptotic hypotheses**: Theorems whose conclusions in the physics text depend on
  input asymptotic regimes—such as conifold gap dominance for fixed-genus GV growth, subquadratic
  GV bounds and Castelnuovo non-cancellation in Mariño's fixed-degree conjecture, or MSW/conifold
  inputs in PT/DT saddle-point regimes—carry those assumptions as explicit hypotheses on the theorem
  signatures. Five minor statement discrepancies in printed formulas (a genus-zero sign in
  eq. `aggrowth`, a subleading `O(d^{-1})` kink spin coefficient in eq. `omkink-app`, the summation
  cutoff in the Taub–NUT plethystic exponent eq. `ZPTOm5`, an unbound auxiliary index in the
  `E`-algorithm recurrence eq. `E_N`, and a factor of `2` in the positive-`χ` MacMahon prefactor
  eq. `assMcMpos`) are documented alongside both concrete counterexamples to the literal printed
  expressions and proved amended forms in `## Formalization Notes`.

## Module Overview

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Defs.lean` | §§2.1, 3.1–3.3, App. D | `HypergeometricCYModel`, `X5`, `X4_2`, `largeVolumeTransMatrix`, `conifoldTransMatrix`, `castelnuovoMaxGenus`, `omega5D`, `tildeOmega5D`, `ptShellSum`, `bmpvEntropy0`, `blackRingEntropy0`, `macMahonPowerCoeff` |
| `PeriodsAndMulticovering.lean` | §§2.1–2.2, App. A (eqs. `eq:hypergeom`–`multicover`, `eq:hae`, `Fgpol`) | `hypergeometricPFApply`, `polyPrepotential0`, `polyFreeEnergy`, `polyFreeEnergy1`, `picardLefschetzMonodromy`, `kahlerCovariantDeriv`, `multicoverGWFromGV` |
| `ConifoldAndGVAsymptotics.lean` | §2.3 (eqs. `Transitionmatrix`–`ag-largeg`) | `conifold_genus1_deriv_asymp_x`, `laplaceLogPow_higherGenus_isEquivalent`, `multicoverGWFromGV_isEquivalent_gv`, `gvAsympCoeff_isEquivalent_atTop`, `erratum_gvAsympCoeffUnrepaired_X5_witness` |
| `BlackHolesAndIndex.lean` | §§3.1–3.3.1 (eqs. `Om5D`–`allp`) | `omega5D_laurentGenerating`, `ensembleRatio`, `staticDiagS0`, `staticDiagS1`, `staticDiagSLog`, `staticDiagSDLog`, `staticDiag_tendsto_limits`, `slowSpinTildeS1_tendsto` |
| `BlackRingsAndKink.lean` | §§2.4, 3.2–3.3.3 (eqs. `gCast`, `S0br`–`omkink-app`) | `gvKinkGenus`, `gvTopGenus`, `fastSpinTest1_nonlin_tendsto_one`, `blackRing_q0_quantized`, `blackRingQHat0_spectralFlow`, `kinkOmega_approx_isBigO`, `kinkOmegaApproxUnrepaired_X5_counterexample` |
| `GVGaussianApproximation.lean` | §3.4 (eqs. `GV-gauss-new`–`GVtop`) | `gvGaussianAnsatz`, `centralBinom_succ_isEquivalent`, `gvGaussian_saddle_integral`, `gvGaussianInvAAsymp_isEquivalent`, `gvGaussianGTop_and_maxVal_asymptotics`, `ensemble_saddle_log_ratio_tendsto` |
| `PTInvariants.lean` | §§4.0–4.2 (eqs. `PTGV`–`PT1`) | `ptPartitionSeries`, `ptPartitionSeries_eq_halo_mul_core`, `ptPartitionSeries_eq_taubNUT`, `erratum_ptTaubNUTUnrepaired_X5_counterexample`, `ptInvariant_eq_ptShellSum_of_below_splittings`, `ptMSWRecursiveSum_singleton_zero_eq_ptMSW1` |
| `PTPlateauAndDT.lean` | §§4.3–5 (eqs. `genplateau`–`asDT`) | `ptPlateauSeries_eq_k2_halo_mul_core_ge_two`, `coeff_ptPlateauSeries_eq_linear_of_ge`, `coeff_exp_subst_halo_eq_ptHaloDegreeSeries`, `log_abs_coeff_ptHaloDegreeSeries_div_log_tendsto`, `dtPartitionSeries`, `log_abs_dtCoreEnvelopeApprox_div_rpow_tendsto` |
| `ExtrapolationAndMellin.lean` | Apps. B–C (eqs. `defRichardN`–`E_N`, `defFd`–`expectFd`) | `discreteRichardson_inv_pow_series_elim`, `logRichardson_inv_log_pow_series_elim`, `eAlgorithm_asymptotic_elim`, `eAlgorithmUnrepaired_erratum_N1`, `fixedDegreeFreeEnergy_marino_asymptotics`, `marino_fixedDegree_X5_witness` |
| `MacMahonMellin.lean` | App. D (Mellin transform & polar residues) | `aperyZeta3`, `macMahonLogF`, `neg_macMahonLogF_isEquivalent_nhdsGT_zero`, `hasMellin_macMahonLogF`, `macMahonMellin_residue_two`, `hasSum_macMahonPowerCoeff_mul_exp` |
| `MacMahonAsymptotics.lean` | App. D (Cauchy integral, eqs. `assMcMpos`–`assMcMneg`) | `macMahonPowerCoeff_eq_cauchy_integral`, `log_macMahonPowerCoeff_le`, `log_macMahonPowerCoeff_div_rpow_tendsto`, `erratum_macMahonPosAsymp_factor_two`, `macMahonNeg_two_saddles_eq` |

## Companion Reusable Library Modules

Two general-purpose mathematical modules added to `PaperLib/` support this formalization:
- `PaperLib.Analysis.SpecialFunctions.TrigBernoulliReciprocal`: Laurent/Taylor series of
  `(2 sin(z / 2))^{-2}` and `(2 cot(z / 2))` via Bernoulli numbers and zeta values.
- `PaperLib.NumericalAnalysis.Approximation.DiscreteExtrapolation`: exact polynomial-annihilation
  identities and recurrences of discrete Richardson, logarithmic-Richardson, and Brezinski
  `E`-algorithm sequence extrapolation operators.
