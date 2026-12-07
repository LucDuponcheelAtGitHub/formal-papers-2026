# Formalization of `arXiv:2603.18978v3`: Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for Nonconservative Hyperbolic Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Artiano and Hendrik Ranocha, *On Affordable High-Order
Entropy-Conservative/Stable and Well-Balanced Methods for Nonconservative Hyperbolic Systems*
(`arXiv:2603.18978v3`, v1, submitted 2026-03-25), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Formalization Notes

The notes below record three statement discrepancies identified in the compiled LaTeX source of
Marco Artiano and Hendrik Ranocha, *On Affordable High-Order Entropy-Conservative/Stable and
Well-Balanced Methods for Nonconservative Hyperbolic Systems*, `arXiv:2603.18978v3` (v1, submitted
2026-03-25; the source archive), together with compiling counterexamples and sharp amended theorems
verified in Lean 4 under standard Lean axioms, followed by three convention and scope notes for
Sections 5–6.

---

### 1. Parity Regime for the Monomial Fluctuation Formula (`4_construct_entropy_fluxes.tex`, lines 176–181)

- **Source location (`arXiv:2603.18978v3` v1)**: `4_construct_entropy_fluxes.tex`,
  Section 4.3, Theorem 4.1 (Eq. (111), lines 176–181).
- **Printed statement**: For `m ∈ ℕ` and odd `n`, the semi-discretization Eq. (104) with
  `α = (m + 1) / (m + n + 1)` is stated to be entropy-conservative with fluctuation
  ```text
  h^{num} ⟦u^n⟧ = (2 n / (m + 1)) *
      (∑_{k=0}^{m+n} (-1)^k u_+^{m+n-k} u_-^k
        - {{u^{m+1}}} ∑_{k=0}^{n-1} (-1)^k u_+^{n-1-k} u_-^k).
  ```
- **Observed discrepancy**: Because the alternating geometric sum satisfies
  `(u_+ + u_-) ∑_{k=0}^{r-1} (-1)^k u_+^{r-1-k} u_-^k = u_+^r - (-1)^r u_-^r`, the polynomial
  quotient `P(u_-, u_+) / (α {{u}})` produces a minus sign in front of `u_-^r` only when the
  summation length `r` is even. Specifically, the printed expression (`monomialFluctPaper`) equals
  `P(u_-, u_+) / (α {{u}})` when **`m` is odd and `n` is even** (where `m + n + 1` and `n` are both
  even), whereas when `n` is odd the alternating sum of length `n` equals `(u_+^n + u_-^n) / (u_+ + u_-)`
  rather than `⟦u^n⟧ / (u_+ + u_-)`:
  - For even `m` and odd `n` (e.g., `m = 2, n = 1`), `monomialFluctPaper` does not vanish on the
    diagonal (`monomialFluctPaper 2 1 1 1 = -2/3 ≠ 0`), violates the two-point entropy-conservation
    identity at `(u_-, u_+) = (1, 2)`, and fails finite-volume entropy conservation.
  - For odd `m` and odd `n` (e.g., `m = 1, n = 1`), `monomialFluctPaper` vanishes on the diagonal
    but still fails the two-point entropy-conservation identity at `(u_-, u_+) = (1, 2)` and fails
    finite-volume entropy conservation.
- **Lean counterexamples** (`Papers/arxiv_2603_18978/ScalarAndBurgersFluxes.lean`, inside
  `namespace Papers.arxiv_2603_18978`):
  - `monomialFluctPaper_two_one_diag`
  - `monomialFluctPaper_two_one_ec_counterexample`
  - `monomialFluctPaper_two_one_not_isFVEntropyConservative`
  - `monomialFluctPaper_one_one_ec_counterexample`
  - `monomialFluctPaper_one_one_not_isFVEntropyConservative`
- **Sharp amended statements** (`Papers/arxiv_2603_18978/ScalarAndBurgersFluxes.lean`):
  - **Valid regime of the printed formula (`Odd m`, `Even n`)**: `monomialFluctPaper_diag`,
    `monomialFluctPaper_antisymm`, `monomialFluctPaper_ec_eq`, and
    `monomialFluctPaper_isFVEntropyConservative`.
  - **All `m ∈ ℕ`, odd `n`**: using the exact factorized fluctuation
    `monomialFluctOddN m n u_- u_+ = (2 n / (m + 1)) * ⟦u^{m+1}⟧ * (1/2) ∑_{k=0}^{n-1} (-1)^k u_+^{n-1-k} u_-^k`
    (with the exact factor `1/2` from dividing by `{{u}}`), proved entropy-conservative in
    `monomialFluctOddN_ec_eq` and `monomialFluctOddN_isFVEntropyConservative`.
  - **Odd `m`, all `n ∈ ℕ`**: using the dual factorized fluctuation
    `monomialFluctOddM m n u_- u_+ = (2 n / (m + 1)) * {{u^n}} * ∑_{k=0}^{m} (-1)^k u_+^{m-k} u_-^k`,
    proved entropy-conservative in `monomialFluctOddM_ec_eq` and
    `monomialFluctOddM_isFVEntropyConservative`, agreeing with `monomialFluctPaper` on `(Odd m, Even n)`
    (`monomialFluctOddM_eq_paper`) and with `monomialFluctOddN` on `(Odd m, Odd n)`
    (`monomialFluctOddM_eq_oddN`).

---

### 2. Sign of Entry `(3, 2)` in the Nonconservative Compressible Euler Matrix (`4_construct_entropy_fluxes.tex`, lines 603–608)

- **Source location (`arXiv:2603.18978v3` v1)**: `4_construct_entropy_fluxes.tex`,
  Section 4.7, Eq. (174) (lines 603–608).
- **Printed statement**: For the nonconservative compressible Euler system Eq. (170)
  (lines 551–556), where the internal energy equation reads
  `∂_t (ρ e) + ∂_x (ρ e v + p v) - v ∂_x p = 0`, the semi-discretization Eq. (173)
  uses `+ (H^{num}_{i+1/2} ⟦g⟧_{i+1/2} + H^{num}_{i-1/2} ⟦g⟧_{i-1/2}) / (2 Δx)` with
  `g = (φ, p)^T`, and Eq. (174) prints entry `(3, 2)` of `H^{num}` as
  `+v^{num}`.
- **Observed discrepancy**: The PDE Eq. (170) carries the sign `-v ∂_x p`, and both
  subsequent entropy-conservation equations in Section 4.7 (line 621 for total energy `ρ E`, with
  `+v^{num} ⟦p⟧` after subtracting `-ω · H^{num} ⟦g⟧`, and line 659 for thermodynamic entropy
  `-ρ s`, with `-{{ρ / (ρ e)}} v^{num} ⟦p⟧`) correspond to entry `(3, 2)` being **`-v^{num}`**.
  With the printed `+v^{num}` matrix (`eulerNCNumMatPaper`), neither the KEP total-energy
  conservation condition nor the thermodynamic
  entropy-conservation condition holds on the physical domain
  `eulerDomain = {u | 0 < ρ ∧ 0 < ρ e}`.
- **Lean counterexamples** (`Papers/arxiv_2603_18978/CompressibleEuler.lean`, inside
  `namespace Papers.arxiv_2603_18978`):
  - `not_eulerNCNumMatPaper_totalEnergy_ec`: for every `γ > 1` and every KEP flux tuple,
    `IsNCConvexEntropyConservative` for total energy fails with `eulerNCNumMatPaper` on
    `eulerDomain`.
  - `not_eulerNCNumMatPaper_entropy_ec`: for every `γ > 1` and every `ρ^{num}`,
    `IsNCConvexEntropyConservative` for thermodynamic entropy fails for `eulerECFlux` with
    `eulerNCNumMatPaper` on `eulerDomain`.
- **Amended statements** (`Papers/arxiv_2603_18978/CompressibleEuler.lean`):
  Using the PDE-consistent matrix `eulerNCNumMat` with entry `(2, 1)` (0-indexed; `(3, 2)`
  1-indexed) equal to `-v^{num}`, all claimed results in Section 4.7 hold:
  `thm_total_energy_conservation`, `eulerEC_isNCConvexEntropyConservative`,
  `eulerEC_fvNCForm3_isFVEntropyConservative`, `eulerEC_totalEnergy_isFVEntropyConservative`,
  `eulerES_isNCConvexEntropyStable`, `eulerES_fvNCForm3_isFVEntropyStable`, `eulerEC_pep`, and
  `eulerShima_pep`.

---

### 3. Missing `-H(u_i) g(u_i)` Term in the Form 2 Row of Table 3 (`6_sbp_curvilinear.tex`, line 283)

- **Source location (`arXiv:2603.18978v3` v1)**: `6_sbp_curvilinear.tex`,
  Section 6.1, Table 3 (line 283, Row 2).
- **Printed statement**: For the second nonconservative finite-volume form
  `∂_t u_i + (f^{num}_{i+1/2} - f^{num}_{i-1/2}) / Δx_i + H_i (g^{num}_{i+1/2} - g^{num}_{i-1/2}) / Δx_i = 0`,
  the right-interface well-balanced condition is printed as
  `f^{num}(u_i, u_{i+1}) + H(u_i) g^{num}(u_i, u_{i+1}) = f(u_i)`.
- **Observed discrepancy**: Evaluating the printed condition on the diagonal `u_{i+1} = u_i` under
  flux consistency `f^{num}(u_i, u_i) = f(u_i)` and `g^{num}(u_i, u_i) = g(u_i)` forces
  `H(u_i) g(u_i) = 0`. Thus the printed condition fails for every consistent flux pair whenever any
  steady state `u ∈ S` has `H(u) g(u) ≠ 0`, even when the Form 2 finite-volume scheme is
  well-balanced on `S` (for example, the 1D shallow-water lake-at-rest steady state with nonzero
  bathymetry `b = 1` and `g^{num} = {{g}}`).
- **Lean counterexamples** (`Papers/arxiv_2603_18978/WellBalanced.lean`, inside
  `namespace Papers.arxiv_2603_18978`):
  - `not_table_wb_form2_printed_of_mulVec_ne_zero`: general obstruction whenever `f^{num}`, `g^{num}`
    are consistent on `S` and `H(u) g(u) ≠ 0` for some `u ∈ S`.
  - `table_wb_form2_printed_condition_false_sw`: concrete 1D shallow-water lake-at-rest
    counterexample on `S = {u | IsLakeAtRestSW 2 u}` with `g_grav = 1`, `f^{num} = swNumFlux 1 0`,
    and `g^{num} = arithmeticMeanFlux swNCVar`, showing that the Form 2 scheme is well-balanced on
    `S` while the printed Row 2 condition fails at `u = ![1, 0, 1] ∈ S`.
- **Sharp amended statements** (`Papers/arxiv_2603_18978/WellBalanced.lean`):
  - `fvNCForm2_isFVWellBalanced_iff` and `fvNCForm2_isFVWellBalanced_iff_right_of_symm` establish
    the exact necessary-and-sufficient characterization with right-interface condition
    `f^{num}(u_-, u_+) + H(u_-) (g^{num}(u_-, u_+) - g(u_-)) = f(u_-)` and left-interface condition
    `-f^{num}(u_-, u_+) - H(u_+) (g^{num}(u_-, u_+) - g(u_+)) = -f(u_+)`.

---

### 4. Fluctuation Superscript Convention in Table 3, Row 5 (`6_sbp_curvilinear.tex`, line 290)

- **Source location (`arXiv:2603.18978v3` v1)**: `6_sbp_curvilinear.tex`, Section 6.1, Table 3
  (line 290, Row 5), compared with `1_introduction.tex`, Eq. (4) (lines 43–48) and Section 3.
- **Convention alignment**: Eq. (4) (`1_introduction.tex:43-48`) and Section 3 define the
  fluctuation scheme as `(D^+(u_{i-1}, u_i) + D^-(u_i, u_{i+1})) / Δx_i`, placing `D^-` on the
  right interface `(u_i, u_{i+1})`, whereas Table 3 Row 5 (`6_sbp_curvilinear.tex:290`) swaps
  the superscripts to `(D^-(u_{i-1}, u_i) + D^+(u_i, u_{i+1})) / Δx_i` with right-interface
  condition `D^+(u_i, u_{i+1}) = 0`. In `Papers/arxiv_2603_18978/WellBalanced.lean`,
  `fvFluctuation_isFVWellBalanced_iff` and `fvFluctuation_isFVWellBalanced_iff_right_of_antisymm`
  follow the Section 1 / Section 3 convention (`DPlus` left, `DMinus` right), yielding the
  mathematically identical right-interface condition `DMinus uMinus uPlus = 0`.

---

### 5. Volume-Term Design-Order Accuracy in `d` Dimensions and 1D (`5_sbp_cartesian.tex`, lines 191–207)

- **Source location (`arXiv:2603.18978v3` v1)**: `5_sbp_cartesian.tex`, Section 5.2.1, Theorem 5.5
  (lines 191–207) and Eqs. (199)–(201).
- **Lean formalization**: Theorem 5.5 states order-`p` accuracy for the `d`-dimensional
  nonconservative volume discretizations without assuming the SBP property, and its proof at
  line 195 reduces to the 1D directional case. Both are formalized:
  - `Papers/arxiv_2603_18978/SBPSplitForms.lean` proves the 1D directional vector-valued theorems
    `ncVolForm1_accuracy`–`ncVolForm4_accuracy` plus `ncVolForm3_accuracy_scaledTrapezoidal_witness`.
  - `Papers/arxiv_2603_18978/SBPMultidimAccuracy.lean` proves the full `d`-dimensional
    sum-over-directions estimates `multidim_ncVolForm1_accuracy`–`multidim_ncVolForm4_accuracy`
    for `sbpNCVolMultidimForm1`–`sbpNCVolMultidimForm4` directly from `HasMultidimDesignOrder`
    and `IsMultidimNormBoundedFamily` (together with `hasMultidimDesignOrder_of_isMultidimSBPOperator`,
    the tensor-product theorem `hasMultidimDesignOrder_tensorProduct`, and the 2D witness
    `multidim_ncVolForm3_accuracy_scaledTrapezoidal_witness`).

---

### 6. Nodal Boundary Restriction `R = nodalBoundaryMatrix bndNode` (`5_sbp_cartesian.tex`, lines 37, 236, 309–311)

- **Source location (`arXiv:2603.18978v3` v1)**: `5_sbp_cartesian.tex`, Section 5.1 (line 37),
  Section 5.3 (line 236), and Theorem 5.8 (lines 309–311); `6_sbp_curvilinear.tex`, Sections 6–6.1.
- **Structural justification**: At `5_sbp_cartesian.tex:37`, the paper assumes nodal bases with
  boundary nodes (e.g., tensor-product GLL nodes) so that boundary evaluations act directly on
  nodal values (`5_sbp_cartesian.tex:236`). In Lean, the volume entropy identities
  (`sbpCartesianVol_entropy_eq` in `SBPCartesian.lean` and `sbpCurvilinearVol_entropy_eq` in
  `SBPCurvilinearEntropy.lean`) hold for an arbitrary matrix `R`, while the coupled
  volume-plus-surface entropy balance/stability and well-balancedness theorems
  (`sbpCartesian_entropy_balance_eq`, `sbpCartesian_entropy_stable`,
  `sbpCartesian_entropy_conservative`, `sbpCurvilinear_entropy_balance_eq`,
  `sbpCurvilinear_entropy_stable`, `sbpCurvilinear_entropy_conservative`,
  `sbpCurvilinear_wellBalanced`, `sbpCurvilinearMulti_wellBalanced`) use
  `R = nodalBoundaryMatrix bndNode` (`bndNode : Fin Nb → Fin N`) so that `R` commutes with
  nonlinear fluxes and entropy potentials as required by the boundary cancellation step.


## Source & Attribution

- **Title**: *On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for Nonconservative Hyperbolic Systems*
- **Author(s)**: Marco Artiano, Hendrik Ranocha
- **Copyright**: Copyright © 2026 Marco Artiano, Hendrik Ranocha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18978 (`arXiv:2603.18978v3`, v1); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization proves every mathematical definition, lemma, theorem, and structural remark in
Sections 2–6 of `main.tex` (`arXiv:2603.18978v3` v1) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Hyperbolic conservation laws)**: interface averages, jumps, and product-means; smooth
  entropy conservation; Tadmor's algebraic equivalence and uniqueness of the numerical entropy flux
  without convexity assumptions; concrete Burgers counterexamples to alternative candidate entropy
  fluxes; and the local shuffle pressure-equilibrium characterization.
- **Section 3 (Nonconservative hyperbolic systems)**: smooth nonconservative entropy conservation;
  purely algebraic fluctuation characterization; exact necessary-and-sufficient entropy conservation
  and entropy stability characterizations for all four specialized nonconservative semi-discretizations
  (Forms 1–4); and both single-parameter (`α`) and multi-term (`α : Fin K → ℝ`) affine
  linear-combination characterizations.
- **Section 4 (Constructing entropy-conservative/stable fluxes)**: variable-coefficient advection,
  coupled Burgers' equation, general monomial equations (including parity analysis and both schemes
  EC1 and EC2), 1D shallow-water equations with bathymetry, 3-parameter hyperbolized Sainte-Marie
  equations with lake-at-rest well-balancedness, 3D ideal GLM-MHD (`α = 0` entropy-conservation
  reduction), and compressible Euler equations in nonconservative internal-energy form with gravity
  (total energy conservation, KEP, thermodynamic entropy conservation and stability, PEP, and
  induced total energy fluxes).
- **Section 5 (Cartesian SBP operators and nonconservative systems)**: multidimensional SBP
  operators (`IsMultidimSBPOperator`), 1D GLL and trapezoidal operator bridges, discrete
  nonconservative split forms, design-order volume accuracy without assuming the SBP property,
  Cartesian multidimensional SBP semi-discretizations, degree-`0` finite-volume recovery, exact
  entropy balance/stability/conservation, skew-symmetric modified derivative reformulation, and an
  arbitrary-order GLL witness.
- **Section 6 (Curvilinear SBP operators and well-balancedness)**: discrete metric identities, 2D
  contravariant geometry, free-stream preservation, curvilinear SBP entropy balance, stability, and
  conservation, arbitrary-order (`P ≥ 1`) 2D tensor-product GLL SBP operators with curved-mesh
  witnesses and a `badMetric1D` sharpness counterexample, continuous steady states, finite-volume
  well-balanced characterizations (single-parameter, multi-term, and Forms 1–4 / fluctuation form),
  and curvilinear SBP well-balancedness with curved 2D GLL lake-at-rest witnesses for shallow water
  and hyperbolized Sainte-Marie.

Section 7 (`7_numerical_examples.tex`) reports external Julia/Trixi.jl numerical simulations and
Section 8 (`8_conclusions.tex`) summarizes the conclusions; neither contains mathematical theorems.

All declarations live inside `namespace Papers.arxiv_2603_18978` and are built on canonical
`Mathlib` types and shared `PaperLib` carriers:
`PaperLib.NumericalAnalysis.SummationByParts.{TwoPointFlux,Operator,Accuracy,CurvilinearTensor}`
and `PaperLib.Analysis.Real.LogarithmicMean`.

## Module Guide

| Module | Sections | Key Declarations |
|:--- |:--- |:--- |
| [`ConservationLaws.lean`](Papers/arxiv_2603_18978/ConservationLaws.lean) | Sec. 2 | `IsFVEntropyStable`, `IsFVEntropyConservative`, `algebraic_lemma_ineq`, `algebraic_lemma_unique_entropyFlux`, `fvCons_isFVEntropyStable_iff`, `fvCons_isFVEntropyConservative_iff`, `pressure_equilibrium_iff` |
| [`NonconservativeFluctuations.lean`](Papers/arxiv_2603_18978/NonconservativeFluctuations.lean) | Sec. 3.1–3.2 | `algebraic_lemma_fluctuation_ineq`, `fvFluctuation_isFVEntropyConservative_iff`, `fvNCForm1_isFVEntropyStable_iff`–`fvNCForm4_isFVEntropyConservative_iff` |
| [`NonconservativeSystems.lean`](Papers/arxiv_2603_18978/NonconservativeSystems.lean) | Sec. 3.3 | `fvNCConvexCellRHS`, `th_ec_linear_combination_es`, `th_ec_linear_combination_ec`, `fvNCMultiConvex_isFVEntropyConservative_iff`, `coupledBurgers_fvNCConvex_isFVEntropyConservative` |
| [`ScalarAndBurgersFluxes.lean`](Papers/arxiv_2603_18978/ScalarAndBurgersFluxes.lean) | Sec. 4.1–4.3 | `varAdv_fvNCConvex_isFVEntropyConservative`, `coupledBurgers_isNCConvexEntropyConservative_iff`, `not_exists_alpha_hNum_even_monomial`, `monomialFluctOddN_isFVEntropyConservative`, `monomialFluctOddM_isFVEntropyConservative`, `monomialFluctPaper_isFVEntropyConservative`, `ec2_monomial_fvNCConvex_isFVEntropyConservative` |
| [`ShallowWaterAndMHD.lean`](Papers/arxiv_2603_18978/ShallowWaterAndMHD.lean) | Sec. 4.4–4.6 | `sw_fvNCConvex_isFVEntropyConservative`, `sw_fvNCConvex_wellBalanced`, `th_ec_saintmarie`, `lemma_wb_saintemarie`, `fluxPotential_mhd`, `mhdNCMat_transpose_mulVec_mhdEntropyVar` |
| [`CompressibleEuler.lean`](Papers/arxiv_2603_18978/CompressibleEuler.lean) | Sec. 4.7 | `thm_total_energy_conservation`, `eulerEC_fvNCForm3_isFVEntropyConservative`, `eulerEC_totalEnergy_isFVEntropyConservative`, `eulerES_fvNCForm3_isFVEntropyStable`, `eulerEC_pep`, `eulerShima_pep`, `euler_inducedTotalEnergyFlux_ranocha` |
| [`SBPSplitForms.lean`](Papers/arxiv_2603_18978/SBPSplitForms.lean) | Sec. 5.1–5.2 | `IsMultidimSBPOperator`, `isMultidimSBPOperator_gll`, `discrete_nc_split_form1`–`3`, `split_form_fourth_form_*`, `ncVolForm1_accuracy`–`ncVolForm4_accuracy` |
| [`SBPMultidimAccuracy.lean`](Papers/arxiv_2603_18978/SBPMultidimAccuracy.lean) | Sec. 5.2.1 | `sbpNCVolMultidimForm1`–`4`, `IsMultidimNormBoundedFamily`, `HasMultidimDesignOrder`, `hasMultidimDesignOrder_tensorProduct`, `multidim_ncVolForm1_accuracy`–`multidim_ncVolForm4_accuracy` |
| [`SBPCartesian.lean`](Papers/arxiv_2603_18978/SBPCartesian.lean) | Sec. 5.3–5.4 | `sbpCartesianRHS`, `sbpCartesianRHS_deg0_eq_fvNCConvexCellRHS`, `sbpCartesian_entropy_balance_eq`, `sbpCartesian_entropy_stable`, `sbpCartesian_entropy_conservative`, `sbpModifiedDiff_skew`, `sbpCartesian_gll_coupledBurgers_entropy_conservative` |
| [`SBPCurvilinear.lean`](Papers/arxiv_2603_18978/SBPCurvilinear.lean) | Sec. 6 | `IsDiscreteMetricIdentity`, `curvilinearMetric2D`, `sbpCurvilinearVol`, `sbpCurvilinearRHS`, `sbpCurvilinearVol_const_eq_zero`, `sbpCurvilinearRHS_cartesianMetric` |
| [`SBPCurvilinearEntropy.lean`](Papers/arxiv_2603_18978/SBPCurvilinearEntropy.lean) | Sec. 6 | `sbpCurvilinearVol_entropy_eq`, `sbpCurvilinear_entropy_balance_eq`, `sbpCurvilinear_entropy_stable`, `sbpCurvilinear_entropy_conservative`, `sbpCurvilinear_jacobian_entropy_stable` |
| [`SBPGLL2D.lean`](Papers/arxiv_2603_18978/SBPGLL2D.lean) | Sec. 6 | `isMultidimSBPOperator_gll2D`, `isDiscreteMetricIdentity_gll2D_iff_satisfiesMetricIdentities`, `sbpCurvilinear_gll2D_coupledBurgers_entropy_conservative`, `sbpCurvilinearVol_const_ne_zero_of_badMetric1D` |
| [`WellBalanced.lean`](Papers/arxiv_2603_18978/WellBalanced.lean) | Sec. 6.1 | `IsSteadyStateNC`, `IsSteadyStateNC1D`, `IsFVWellBalanced`, `algebraic_wb`, `well_balanced_fluxes`, `fvNCForm1_isFVWellBalanced_iff`–`fvFluctuation_isFVWellBalanced_iff` |
| [`WellBalancedCurvilinear.lean`](Papers/arxiv_2603_18978/WellBalancedCurvilinear.lean) | Sec. 6.1 | `sbpCurvilinear_wellBalanced`, `sbpCartesian_wellBalanced`, `sbpCurvilinear_gll2D_sw_lakeAtRest_wellBalanced`, `sbpCurvilinearMulti_wellBalanced`, `sbpCurvilinearMulti_gll2D_sm_lakeAtRest_wellBalanced` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system
lake exe axioms
```
