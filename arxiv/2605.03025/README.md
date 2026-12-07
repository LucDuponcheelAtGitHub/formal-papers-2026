# Can Wormholes Have Vanishing Love Numbers? (`arXiv:2605.03025v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations and results of:

> Shauvik Biswas, *"Can wormholes have vanishing Love numbers?"*, `arXiv:2605.03025v2`,
> Phys. Rev. D 114, 064050 (Published 10 September 2026), DOI:
> [`10.1103/z8hm-fvx3`](https://doi.org/10.1103/z8hm-fvx3).

## Formalization Notes

All items below concern the compiled text of Shauvik Biswas, *"Can wormholes have vanishing Love
numbers?"*, `arXiv:2605.03025v2` (`main.tex`). Each entry gives the
exact source location (section, and `main.tex` line range), a brief statement of
the discrepancy, the Lean counterexample on genuine canonical carriers, and the formalized
statement.

### 1. Asymptotic limit in shape-function flatness (`Sec. 2`, `main.tex:93`, `arXiv:2605.03025v2`)

- **Note**: `main.tex:93` writes that asymptotic flatness requires `b(r) / r → 0` as `r → 0`
  (alongside `Φ(r → ∞) = 0`). For any Morris–Thorne wormhole with positive throat radius
  `b(r₀) = r₀ > 0`, the coordinate domain is `[r₀, ∞)` and `b(r) / r` vanishes as `r → ∞`, not as
  `r → 0`. On the paper's Dadhich wormhole (`b(r) = 2M > 0`), `b(r) / r → +∞` as `r → 0+`.
- **Counterexample**: `erratum1_shape_limit` in [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean)
  verifies `IsWormholeSpacetime 2 (dadhichF 1 (1 / 2)) (dadhichPhi 1 (1 / 2)) (fun _ ↦ 2)` with
  `(2 : ℝ) / r → 0` at `atTop`, while `(2 : ℝ) / r → atTop` along `𝓝[>] 0` so no finite limit
  exists as `r → 0+`.
- **Formalized statement**: `IsWormholeSpacetime.asymp_shape` in
  [`SpacetimeGeometry.lean`](Papers/arxiv_2605_03025/SpacetimeGeometry.lean) and `isWormholeSpacetime_dadhich` in
  [`DadhichWormhole.lean`](Papers/arxiv_2605_03025/DadhichWormhole.lean) state `Tendsto (fun r ↦ b r / r) atTop (𝓝 0)`.

### 2. Missing `1/2` factor and scalar-curvature expansion in `δG_{rφ}` (`Sec. 3`, `main.tex:139–144`, `arXiv:2605.03025v2`)

- **Note**: `\label{G-r-Phi}` (`main.tex:139–144`) writes `δG_{rφ} = δR_{rφ} - R δg_{rφ}` without
  the `1/2` factor in the Einstein tensor variation `δG_{μν} = δR_{μν} - (1/2) R^{(0)} δg_{μν}`
  (note that `δR = 0` for axisymmetric axial perturbations, proved in
  `deriv_scalarCurvature_axial_eq_zero`), and expands `R` with `1/g` in place of `g` and altered
  derivative signs. On a scalar-flat background (`R^{(0)} = 0`) the discrepancy disappears, whereas
  on general non-scalar-flat backgrounds it shifts `δG_{rφ}` by `(1/2) R^{(0)} h_{rφ}`.
- **Counterexample**: `erratum3_deltaG_13_half_factor` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) evaluates the smooth `axialMetricFamily`
  on the regular Lorentzian background `f(r) = 1, g(r) = 2` (`r > 1`, where `R^{(0)}(2) = -1/2 ≠ 0`)
  with `l = 2, ω = 0, h₀ = 0, h₁ = 1` at `r = 2, θ = π/4`, proving
  `HasDerivAt (fun s ↦ einsteinTensor (fam.metric s) x (B 1) (B 3)) (1 / 2 * S₂(π/4)) 0`,
  whereas `δR_{rφ} - R^{(0)} h_{rφ} = 3 / 4 * S₂(π/4) ≠ (1 / 2) S₂(π/4)`.
- **Formalized statement**: `hasDerivAt_einsteinTensor_axial`
  ([`AxialMetricVariation.lean`](Papers/arxiv_2605_03025/AxialMetricVariation.lean)), `axialDeltaG13C`, and
  `axialDeltaG13C_mode` ([`AxialPerturbations.lean`](Papers/arxiv_2605_03025/AxialPerturbations.lean)) prove the exact
  formula `δG_{rφ} = δR_{rφ} - (1/2) R^{(0)} h_{rφ}` using `scalarCurvature_wormholeMetric`.

### 3. Index misprint `δT_{rθ} = p_t h_{rφ}` (`Sec. 3`, `main.tex:157`, `arXiv:2605.03025v2`)

- **Note**: `main.tex:157` prints `δT_{rθ} = p_t h_{rφ}` on the left-hand side instead of the
  `(r, φ)` axial component `δT_{rφ} = p_t h_{rφ}`. For an axial metric perturbation (`h_{rθ} = 0`),
  `δT_{rθ}` vanishes identically.
- **Counterexample**: `erratum4_deltaT_12_vs_13` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) verifies on `dadhichMetric 1 (1 / 2)`
  at `r = 4, θ = π/4` (`l = 2, h₀ = 0, h₁ = 1`) that the `(1, 2)` (`rθ`) first variation of
  `fluidTensorFamilyCase1` and `fluidTensorFamilyCase2` is `0`, while the `(1, 3)` (`rφ`)
  variation equals `dadhichPt 1 (1 / 2) 4 * h_{rφ} ≠ 0`.
- **Formalized statement**: `hasDerivAt_fluidTensorFamilyCase1` and
  `hasDerivAt_fluidTensorFamilyCase2` in
  [`FluidMasterEquations.lean`](Papers/arxiv_2605_03025/FluidMasterEquations.lean) prove `δT_{12} = 0` and
  `δT_{13} = p_t h_{rφ}`.

### 4. Placement of `c₁` and source truncation in Case 2 `h₀₁` (`Sec. 4`, `main.tex:278–283`, `arXiv:2605.03025v2`)

- **Note**: `main.tex:278–283` places the homogeneous integration constant `c₁` inside the
  logarithmic factor `(c₁ + A / 12) r³ (1 - 2M/r) ln(1 - 2M/r)` instead of multiplying the
  growing homogeneous mode `c₁ r³ (1 - 2M/r)`, and matches the `O(r⁻¹)` truncated source
  `sourceSTildeApprox1 A M r = -A M - A M² / r` rather than `O(r⁻³)`.
- **Counterexample**: `erratum5_case2_c1_inside_log` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) shows at `A = 0, M = 1, c₁ = 1,
  c₂ = 0, r = 4` that `r³ (1 - 2/r) ln(1 - 2/r)` gives `O[h] = 5 ≠ 0 = sourceSTildeApprox1 0 1 4`.
- **Formalized statement**: [`PerturbativeLove.lean`](Papers/arxiv_2605_03025/PerturbativeLove.lean) formalizes both the
  repaired `O(r⁻¹)` solution `h01Case2Order1` (`diffOpO_h01Case2Order1`,
  `vanishing_love_case2_order1`) and the `O(r⁻³)` solution `h01Case2Order3`
  (`diffOpO_h01Case2Order3`, `vanishing_love_case2_order3`).

### 5. `O(δ²)` source `S_D[r]` and exact `O(δ²)` ODE for the Damour–Solodukhin wormhole (`Sec. 6`, `main.tex:350–364`, `arXiv:2605.03025v2`)

- **Note**: `main.tex:352` states the `O(δ²)` Damour–Solodukhin source term as `S_D[r] = A M₂`,
  whereas linearizing the Case 2 master equation `\label{master-Love-2}` (`masterFluidLHS2`) on the
  Damour–Solodukhin metric yields `sourceSD M₂ h₀₀ h₀₀' r = -A M₂ / (1 - 2 M₂ / r)`. While
  `h01DSPaper` (`main.tex:355–359`) solves the printed constant-source ODE `O[h₀₁] = A M₂` and
  reduces to `h0TotalDSPaper` when `q₂ = 0`, solving the exact linearized `O(δ²)` ODE
  `O[h₀₁] = sourceSD` via variation of parameters (`exactSolutionDS`) yields throat blow-up for
  every `(q₁, q₂)` when `A ≠ 0` and an un-cancellable `(16/5) (ln x) / x²` asymptotic tail.
- **Counterexample**: `Papers.arxiv_2605_03025.sourceSD_h00Mode` and
  `Papers.arxiv_2605_03025.sourceSD_ne_paper` in
  [`DamourSolodukhinWormhole.lean`](Papers/arxiv_2605_03025/DamourSolodukhinWormhole.lean) prove
  `sourceSD ≠ A * M₂` for `A ≠ 0, r > 2M₂ > 0`;
  `Papers.arxiv_2605_03025.not_tendsto_exactSolutionDS_throat` proves
  `exactSolutionDS` has no finite right limit as `r → (2M₂)+` for any `(q₁, q₂)` when `A ≠ 0`;
  and `Papers.arxiv_2605_03025.no_laurent_cancel_exactSolutionDS` rules out any pure Laurent
  expansion up to `o((ln x) / x²)`.
- **Formalized statement**: [`DamourSolodukhinWormhole.lean`](Papers/arxiv_2605_03025/DamourSolodukhinWormhole.lean)
  formalizes the Damour–Solodukhin metric, exact `O(δ⁴)` fluid stress-energy bounds, NEC/WEC
  violations, the paper's constant-source model (`Papers.arxiv_2605_03025.diffOpO_h01DSPaper`,
  `Papers.arxiv_2605_03025.throat_regularity_h01DSPaper_iff`,
  `Papers.arxiv_2605_03025.vanishing_love_ds_paper`), and the exact linearized `O(δ²)`
  bridge (`Papers.arxiv_2605_03025.ds_static_master_bridge`,
  `Papers.arxiv_2605_03025.diffOpO_exactSolutionDS`).

### 6. Near-throat approximated source term (`App. A`, `main.tex:404`, `arXiv:2605.03025v2`)

- **Note**: `\label{source-near-thraor-1}` (`main.tex:404`) writes the approximated source
  `A M (1 - 4M/r)(1 - M/r + M²/r²)` (`sourceSNearPaper`), which strictly underestimates both the
  exact source `sourceS` and its Taylor expansion `sourceSApprox`.
- **Counterexample**: `erratum6_near_throat_source` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) checks at `A = 1, M = 1, r = 6` that
  `sourceSNearPaper 1 1 6 = 31 / 108 < sourceS ... 6` and `< sourceSApprox 1 1 6 = 179 / 432`.
- **Formalized statement**: `sqrt_one_sub_two_div_eq` and `sqrt_one_sub_two_div_lt`
  ([`NearThroatAsymptotics.lean`](Papers/arxiv_2605_03025/NearThroatAsymptotics.lean)) record the exact square-root
  identity and upper bound, while `diffOpONear_h01NearPaper` and
  `tendsto_deriv_h01NearPaper_iff` characterize `h01NearPaper` for `sourceSNearPaper`.

### 7. Non-vanishing `1/r²` Love coefficient in the exact unapproximated ODE (`App. A`, `main.tex:418–419`, `arXiv:2605.03025v2`)

- **Note**: Appendix A (`main.tex:418–419`) states that solving the unapproximated `l = 2`
  perturbative ODE yields no `1/r²` tidal Love number term after fixing integration constants for
  throat regularity. In the exact ODE (`O[h₀₁] = S[r]` for Case 1 and `O[h₀₁] = S̃[r]` for
  Case 2), throat regularity as `x = r/M → 2+` forces zero coefficient `C = 0` on `homH1`, leaving
  strictly nonzero `1/x²` Love coefficients `exactLove1 = 87/40 - (217/32 - 45/8 ln 2)/5 > 1`
  (Case 1) and `exactLove2 > 1/2` (Case 2). Moreover, even if `c₂` (`C`) varies freely, the exact
  particular integral contains a `(9/8)(ln x)/x²` (resp. `(7/8)(ln x)/x²`) term that cannot be
  cancelled by any linear combination `c₁ homH0 + c₂ homH1`.
- **Counterexample**: `Papers.arxiv_2605_03025.erratum7_exact_love_nonvanishing` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) proves for arbitrary `A, M > 0, c₁`
  that: (i) `exactSolution1` and `exactSolution2` solve the exact unapproximated ODEs
  `O[h₀₁] = S` and `O[h₀₁] = S̃`; (ii) proper-coordinate throat regularity holds iff `C = 0`;
  (iii) `1 < exactLove1` and `1/2 < exactLove2`; and (iv) no choice of
  `(c₁', c₂', a₃, a₂, a₁, a₀, a_{-1}, a_{-2})` satisfies a pure Laurent expansion up to
  `o((ln x) / x²)`.
- **Formalized statement**: Sections 3–5 of [`NearThroatAsymptotics.lean`](Papers/arxiv_2605_03025/NearThroatAsymptotics.lean)
  (`Papers.arxiv_2605_03025.exactSolution1`, `Papers.arxiv_2605_03025.exactSolution2`,
  `Papers.arxiv_2605_03025.tendsto_throat_regular_iff_flux_zero_exactInnerG1`,
  `Papers.arxiv_2605_03025.tendsto_throat_regular_iff_flux_zero_exactInnerG2`,
  `Papers.arxiv_2605_03025.one_lt_exactLove1`, `Papers.arxiv_2605_03025.one_half_lt_exactLove2`,
  `Papers.arxiv_2605_03025.no_laurent_cancel_exactSolution1`,
  `Papers.arxiv_2605_03025.no_laurent_cancel_exactSolution2`).

### 8. Missing `f(r)` factor, `p` factor, and throat regularity in the free scalar perturbation (`App. B`, `\label{scalar-maste equation}`–`\label{l=2-NLO-scalar}`, `main.tex:430–462`, `arXiv:2605.03025v2`)

- **Note**:
  1. `\label{scalar-maste equation}` (`main.tex:430–434`) omits the factor `-g_{tt} = f(r)`
     multiplying `l(l + 1)` in the radial d'Alembertian master equation.
  2. `\label{Linear-scalar}` (`main.tex:437`) prints `O_s χ_{(0)} + p O_s χ_{(1)} = S_s[r]`,
     omitting the `p` factor in front of `S_s[r]` on the right-hand side.
  3. `main.tex:459–460` remarks that the particular integral `A(...)` contains
     `(log(1 - 2M/r))²` terms, whereas the exact `O(p)` solution `exactScalarSol` has a finite
     limit and bounded proper-distance derivative at `r → (2M)+` whenever `c₂ = 0`; rather, it is
     *coordinate*-derivative regularity (`deriv χ_{(1)}` finite at `r → (2M)+`) that holds iff
     `A = 0 ∧ c₂ = 0`, while `A ≠ 0` leaves an un-cancellable `-(A M³ / 8) (log r) / r³` tail.
- **Counterexample**: `Papers.arxiv_2605_03025.erratum_scalar_master_f_factor` in
  [`ScalarWaveEquation.lean`](Papers/arxiv_2605_03025/ScalarWaveEquation.lean) proves on `dadhichMetric 1 0` at
  `l = 2, ω = 0, r = 4` that `chi0Mode 1 1` annihilates `dalembertianScalar` and the true radial
  equation with `f(r)` (`0 = 0`), while omitting `f(r)` evaluates to `-39 ≠ 0`;
  `Papers.arxiv_2605_03025.tendsto_exactScalarSol_throat_finite` and
  `Papers.arxiv_2605_03025.no_laurent_cancel_exactScalarSol` in
  [`ScalarPerturbations.lean`](Papers/arxiv_2605_03025/ScalarPerturbations.lean) establish throat finiteness at `c₂ = 0`
  and non-cancellation when `A ≠ 0`.
- **Formalized statement**: [`ScalarWaveEquation.lean`](Papers/arxiv_2605_03025/ScalarWaveEquation.lean) proves exact
  d'Alembertian separation (`Papers.arxiv_2605_03025.dalembertianScalar_wormholeMetric_mode`) and
  `O(p)` linearization (`Papers.arxiv_2605_03025.hasDerivAt_scalarMaster_dadhich_zero`);
  [`ScalarPerturbations.lean`](Papers/arxiv_2605_03025/ScalarPerturbations.lean) proves
  `Papers.arxiv_2605_03025.scalarOpOs_exactScalarSol`,
  `Papers.arxiv_2605_03025.proper_deriv_exactScalarSol_tendsto`,
  `Papers.arxiv_2605_03025.throat_coord_deriv_regular_exactScalarSol_iff`, and
  `Papers.arxiv_2605_03025.vanishing_scalar_love_of_coord_regular`.
- **Scope across Notes 5, 7, 8**: All compiled Section 6, Appendix A, and Appendix B calculations
  are formalized — the paper's printed constant-source Sec. 6 model
  (`Papers.arxiv_2605_03025.h01DSPaper` / `Papers.arxiv_2605_03025.vanishing_love_ds_paper`),
  near-throat truncated App. A model (`Papers.arxiv_2605_03025.h01NearPaper` /
  `Papers.arxiv_2605_03025.tendsto_deriv_h01NearPaper_iff`), and App. B coordinate-regularity
  vanishing scalar Love conclusion (`Papers.arxiv_2605_03025.vanishing_scalar_love_of_coord_regular`)
  are formalized alongside the exact disproofs (`Papers.arxiv_2605_03025.sourceSD_ne_paper`,
  `Papers.arxiv_2605_03025.not_tendsto_exactSolutionDS_throat`,
  `Papers.arxiv_2605_03025.no_laurent_cancel_exactSolutionDS`,
  `Papers.arxiv_2605_03025.erratum7_exact_love_nonvanishing`,
  `Papers.arxiv_2605_03025.erratum_scalar_master_f_factor`,
  `Papers.arxiv_2605_03025.no_laurent_cancel_exactScalarSol`), while the refuted unconditional
  exact-ODE `1/r²` vanishing Love claim at `main.tex:418–419` and literal `f(r)`-missing equation at
  `main.tex:430–434` are disproved directly on standard Lean axioms rather than wrapped conditionally.

## Source & Attribution

- **Title**: *Can wormholes have vanishing Love numbers?*
- **Author(s)**: Shauvik Biswas
- **Copyright**: Copyright © 2026 Shauvik Biswas (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2605.03025`](https://arxiv.org/abs/2605.03025)
  (`arXiv:2605.03025v2`); DOI:
  [`https://doi.org/10.1103/z8hm-fvx3`](https://doi.org/10.1103/z8hm-fvx3); published in *Physical
  Review D* 114, 064050 (10 September 2026).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (full legal text at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: Provided "as-is" without warranties of any kind (see Section 5 of the
  CC BY 4.0 license at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2605_03025.lean`,
  `Papers/arxiv_2605_03025/*.lean`, and `README.md`) is an AI-generated adapted work
  translating and formalizing the mathematical definitions, calculations, and proofs of the source
  article, with explicit discrepancies and Lean counterexamples documented in `## Formalization Notes`.
- **Non-Endorsement**: Neither the original author nor the publisher endorses this formalization.

## Mathematical Scope

Covers Sections 1–7 and Appendices A–B of `arXiv:2605.03025v2` on canonical smooth
Lorentzian manifold, Levi-Civita connection, covariant derivative, covariant d'Alembertian,
Legendre / spherical-harmonic, and asymptotic (`Filter`/`Asymptotics`) carriers, including:

1. The static spherically symmetric Lorentzian `(3, 1)` wormhole metric, intrinsic curvature tensor,
   scalar curvature, mixed Einstein tensor, covariant conservation `∇_μ T^μ_r = 0`, derivation of
   `b(r) = 2M` and Dadhich's scalar-flat wormhole metric `dadhichMetric`, NEC/WEC violations,
   horizon-free `IsWormholeSpacetime` separation from `p = 0` Schwarzschild, and non-vacuity
   witness (Sections 1–2).
2. Smooth axial metric perturbations (`axialMetricFamily`), intrinsic Koszul and jet variations,
   exact mode expansions for `δR_{rφ}`, `δG_{tφ}`, and `δG_{θφ}` via `Polynomial.legendre` /
   `Real.assocLegendre`, perturbed anisotropic fluid stress-energy tensors for both Case 1 (`u^μ`
   perturbed) and Case 2 (`u_μ` hypersurface orthogonal), static gauge deduction `h₁ = 0`, and
   derivation of the static axial master equations `\label{master-Love}` and
   `\label{master-Love-2}` (Section 3).
3. The `O(p)` perturbative expansion around the `p = 0` Schwarzschild limit, `l = 2` background
   solution `h00Mode`, quantitative Taylor remainder bounds, closed-form truncated solutions
   (`h01Case1`, repaired `h01Case2Order1`, and `h01Case2Order3`), throat derivative regularity
   criteria at `r → (2M)+`, `magneticTLN2`, black-hole-like throat vanishing (`h₀(2M) = 0 ↔ A = 0`),
   and vanishing of the `r⁻²` Love term at truncated order (Section 4).
4. Section 6's Damour–Solodukhin wormhole geometry (`dsMetric`), exact and `O(δ⁴)` anisotropic
   fluid stress-energy bounds, NEC/WEC violations, joint non-vacuity witness, paper's constant-source
   solution (`h01DSPaper`), and exact linearized `O(δ²)` ODE analysis (`exactSolutionDS`).
5. Appendix A's near-throat approximation (`h01NearPaper`) together with the exact unapproximated
   `l = 2` ODE analysis via variation of parameters (`exactSolution1`, `exactSolution2`), proving
   that throat regularity uniquely eliminates `homH1` (`C = 0`), leaves strictly nonzero `1/x²`
   Love coefficients (`exactLove1 > 1`, `exactLove2 > 1/2`), and yields an un-cancellable
   `(ln x) / x²` asymptotic tail for every choice of `(c₁, c₂)`.
6. Appendix B's massless free scalar perturbation (`dalembertianScalar`), spherical-harmonic
   angular Laplacian ODE, `O(p)` static reduction on `dadhichMetric`, exact `l = 2` particular
   integral `exactScalarSol`, proper vs. coordinate throat regularity, vanishing scalar Love under
   coordinate regularity, and un-cancellable `(log r) / r³` tail when `A ≠ 0`.
7. Black-hole-like throat boundary condition `h₀(2M) = 0 ↔ A = 0` (`\label{bc-bh-1}`,
   `\label{Modified-Bh-bc}` at `y = 0`; `h0TotalCase1Poly_throat_eq_zero_iff`,
   `h0TotalCase2Order1Poly_throat_eq_zero_iff`) corresponding to Section 5's boundary-condition
   sensitivity analysis (Section 5 otherwise presents Mathematica numerical plots and Section 7
   summarizes conclusions and future directions).

## Section-to-Module Map

| Source Section / Appendix | Module | Main Contents |
| --- | --- | --- |
| Secs. 1–2 (`\label{sec-2}`, `main.tex:84–95`) | [`SpacetimeGeometry.lean`](Papers/arxiv_2605_03025/SpacetimeGeometry.lean) | `wormholeMetric`, Lorentzian `(3, 1)` signature, `IsWormholeSpacetime`, Ricci/Einstein jet bridge on `Opens E4` |
| Sec. 2 (curvature, `main.tex:95`) | [`WormholeCurvature.lean`](Papers/arxiv_2605_03025/WormholeCurvature.lean) | Closed-form Christoffel symbols, `ricci_wormholeMetric`, `scalarCurvature_wormholeMetric`, `einsteinOp_{tt,rr,thetatheta,offDiag}` |
| Sec. 2 (Dadhich solution, `main.tex:95–109`) | [`DadhichWormhole.lean`](Papers/arxiv_2605_03025/DadhichWormhole.lean) | `anisotropicFluidTensor`, `divBilin_dadhich_anisotropicFluid`, `dadhich_eq92_of_scalarFlat`, `dadhichMetric`, `isWormholeSpacetime_dadhich`, `not_isWormholeSpacetime_dadhich_zero`, NEC/WEC violations, `dadhich_nonvacuity_witness` |
| Sec. 3 (`\label{pert_grav_ax}`, `main.tex:113–129`) | [`AxialMetricFamily.lean`](Papers/arxiv_2605_03025/AxialMetricFamily.lean) | `axialBilin`, `axialTensor`, `det_wormhole_add_axial`, `axialMetricFamily`, `exists_axialMetricFamily_nhds`, `axialMetricFamily_first_variation_cov` |
| Sec. 3 (curvature jets, `main.tex:118–154`) | [`AxialJetVariation.lean`](Papers/arxiv_2605_03025/AxialJetVariation.lean) | Parity vanishing `riemannVarOfJet_axial_sameParity` and algebraic curvature variation jet identities |
| Sec. 3 (Ricci/Einstein var., `main.tex:137–154`) | [`AxialMetricVariation.lean`](Papers/arxiv_2605_03025/AxialMetricVariation.lean) | `hasDerivAt_ricci_axial_{sameParity,03,13,23}`, `deriv_scalarCurvature_axial_eq_zero`, `hasDerivAt_einsteinTensor_axial` |
| Sec. 3 (`\label{components-h-mu-nu}`–`\label{G-t-phi}`, `main.tex:131–154`) | [`AxialPerturbations.lean`](Papers/arxiv_2605_03025/AxialPerturbations.lean) | `axialAngularFactor`, `axialAngularFactor_ode`, `modePert`, `axialDeltaR13C_mode`, `axialDeltaG13C_mode`, `axialDeltaG03C_mode`, `axialDeltaR23C_mode` |
| Sec. 3 (`\label{staticity}`–`\label{master-Love-2}`, `main.tex:155–185`) | [`FluidMasterEquations.lean`](Papers/arxiv_2605_03025/FluidMasterEquations.lean) | `fluidTensorFamilyCase1`/`2`, `hasDerivAt_fluidTensorFamilyCase1`/`2`, `static_h1_eq_zero_of_linearized_einstein_13`, `masterFluidLHS1_eq_zero_of_linearized_einstein_03`, `masterFluidLHS2_eq_zero_of_linearized_einstein_03`, `dadhich_static_master_and_love_bridge` |
| Sec. 4 (`\label{sec-4}`, `main.tex:187–298`) | [`PerturbativeLove.lean`](Papers/arxiv_2605_03025/PerturbativeLove.lean) | `order_one_eq_source{S,STilde}_of_masterFluidLHS{1,2}`, `h00Mode`, `sourceS_approx_isBigO`, `sourceSTilde_approx{1,3}_isBigO`, `h01Case1`, `h01Case2Order{1,3}`, `magneticTLN2`, `vanishing_love_case1`, `vanishing_love_case2_order{1,3}` |
| Sec. 6 (`\label{sec-6}`, `main.tex:335–365`) | [`DamourSolodukhinWormhole.lean`](Papers/arxiv_2605_03025/DamourSolodukhinWormhole.lean) | `dsMetric`, `isWormholeSpacetime_ds`, `einsteinOp_dsMetric`, `divBilin_ds_anisotropicFluid`, `dsPr_sub_dsPrApprox_isBigO`, `dsPtExact_sub_dsPtApprox_isBigO`, `ds_static_master_bridge`, `h01DSPaper`, `exactSolutionDS`, `not_tendsto_exactSolutionDS_throat`, `no_laurent_cancel_exactSolutionDS` |
| App. A (`\label{app-A}`, `main.tex:392–419`) | [`NearThroatAsymptotics.lean`](Papers/arxiv_2605_03025/NearThroatAsymptotics.lean) | `sourceSNearPaper`, `h01NearPaper`, `exactSolution{1,2}`, `tendsto_throat_regular_iff_flux_zero_exactInnerG{1,2}`, `one_lt_exactLove1`, `one_half_lt_exactLove2`, `no_laurent_cancel_exactSolution{1,2}` |
| App. B (`\label{app-B}`, `main.tex:420–453`) | [`ScalarWaveEquation.lean`](Papers/arxiv_2605_03025/ScalarWaveEquation.lean) | `sphericalHarmonic_laplacian_ode`, `dalembertianScalar_wormholeMetric_mode`, `erratum_scalar_master_f_factor`, `hasDerivAt_scalarMaster_dadhich_zero`, `chi0Mode` |
| App. B (`\label{app-B}`, `main.tex:454–465`) | [`ScalarPerturbations.lean`](Papers/arxiv_2605_03025/ScalarPerturbations.lean) | `scalarQ2Mode`, `scalarQ2Mode_isBigO_inv_cube`, `exactScalarSol`, `tendsto_exactScalarSol_throat_finite`, `proper_deriv_exactScalarSol_tendsto`, `throat_coord_deriv_regular_exactScalarSol_iff`, `vanishing_scalar_love_of_coord_regular`, `no_laurent_cancel_exactScalarSol` |
| Formalization notes counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2605_03025/ErrataCounterexamples.lean) | Formal Lean counterexamples on genuine carriers for `## Formalization Notes` |
| Barrel export | [`Papers/arxiv_2605_03025.lean`](Papers/arxiv_2605_03025/) | Root module re-exporting all formalized modules |
