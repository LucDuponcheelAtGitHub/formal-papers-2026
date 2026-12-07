# Sensitivity Analysis of Stochastic Fluid Models: Stationary and Transient Quantities with Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sensitivity analysis of Stochastic Fluid Models: Stationary and transient quantities with applications*
- **Author(s)**: Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski
- **Copyright**: Copyright © 2026 Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21209 (`arXiv:2605.21209v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` / `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of `arXiv:2605.21209v1` (`sens_sfms_2024_v32.tex`). Every compiled definition, construction, lemma, proposition, theorem, corollary, note, and analytical example in Sections 2–5 is formalized inside `namespace Papers.arxiv_2605_21209` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s (see `## Formalization Notes` below for minor typographical and algebraic repairs in the source manuscript):

- **Section 2 (Preliminaries & Key Matrices)**: Matrix product, inverse, power, and exponential-integral derivative identities (Equations (3)–(5)); fluid generator subblocks `Q_{++}`, `Q_{+-}`, `Q_{--}`, `Q_{-+}` and zero-rate resolvent derivatives; block-Kronecker Sylvester equations and unique solvability for `∂_θ Ψ(s; θ)` (**Theorem 1**) and `∂_θ Ξ(s; θ)` (**Theorem 2**).
- **Section 3 (Stationary Quantities)**: Stationary normalizing constant `α(θ)`, boundary probability vector `[p_-(θ) | p_0(θ)]`, return-to-zero matrix `ξ(θ)`, stationary densities `π_+(x; θ)`, `π_-(x; θ)`, `π_0(θ)`, and Laplace–Stieltjes transforms `L_π(v; θ)` (**Theorem 3** and **Corollary 1**).
- **Section 4 (Transient Quantities)**: First-passage operator matrices `G^{(x,y)}(s; θ)` and `H^{(x,y)}(s; θ)` and their parametric derivatives (**Lemmas 1–2**), transient boundary hitting-probability and density Laplace–Stieltjes transform derivatives (**Theorem 4**), and the extension to processes starting in `S_+` at level `z > 0`.
- **Section 5 (Examples & Applications)**:
  - **Subsection 5.1**: Two-phase stochastic fluid model closed-form stationary and transient formulas, derivative sign thresholds, normalization verification (**Note 1**), and mean busy-period limit `lim_{s ↓ 0} ∂_s Ψ(s) = -2/(a - b)` (**Note 2**).
  - **Subsection 5.2**: Six-phase hydro-power generation model (`S_+` of size 5, `S_-` of size 1, `S_0 = ∅`), Markov generator verification, boundary/first-passage matrices `W(s; θ)` and `L(s; θ)`, and exact parameter derivatives.
  - **Subsection 5.3**: Five-phase insurer ruin model with symmetric two-component `Erlang(2)` mixture claims, positive net-profit condition at `(θ₁, θ₂) = (1, 2)`, embedded generator derivatives, and `∂_θ D(θ)` / `∂_θ (Ψ(θ) e^{D(θ)x})` formulas.
- **Numerical inversion plots & conclusion prose**: All analytical formulas and parametric derivatives in Subsections 5.1–5.3 are formalized above; Figures 1–7 (`L4320–4381`, `L4964–5008`, `L5284–5308`) and Section 6 (`L5385–5414`) present numerical Laplace-inversion plots and future-work discussion rather than mathematical theorems.

## Formalization Notes

The following minor typographical and algebraic discrepancies were identified in the compiled LaTeX source `sens_sfms_2024_v32.tex` (`arXiv:2605.21209v1`). Each is verified via a standard-Lean-axioms counterexample on genuine stochastic fluid model and matrix carriers in [`Papers/arxiv_2605_21209/ErrataCounterexamples.lean`](Papers/arxiv_2605_21209/ErrataCounterexamples.lean), alongside the repaired statement proved in full:

1. **Bottom row of `Q(s; θ)` and `∂_θ Q(s; θ)` (`sens_sfms_2024_v32.tex:340–348`, `:4848–4855`, `arXiv:2605.21209v1`)**: The block displays repeat the top row `[Q_{++}, Q_{+-}]` (respectively `[∂_θ Q_{++}, ∂_θ Q_{+-}]`) in the bottom row instead of `[Q_{-+}, Q_{--}]` (respectively `[∂_θ Q_{-+}, ∂_θ Q_{--}]`). Refuted on `twoPhaseGen 3 2` in `Papers.arxiv_2605_21209.erratum_Q_bottom_row_false`; the repaired blocks and derivatives are proved in `Defs.lean` (`isParamDiffAt_fluidQpp`, `isParamDiffAt_fluidQpm`, `isParamDiffAt_fluidQmm`, `isParamDiffAt_fluidQmp`, `paramDeriv_fluidQpp_of_isEmpty`, `paramDeriv_fluidQpm_of_isEmpty`, `paramDeriv_fluidQmm_of_isEmpty`, `paramDeriv_fluidQmp_of_isEmpty`).
2. **Missing `-v I` shift in Theorem 3 Laplace transform derivatives (`sens_sfms_2024_v32.tex:803–805`, `:834–836`, `:852–854`, `:875–877`, `:1526–1528`, `arXiv:2605.21209v1`)**: In the formulas for `L_{∂π}(v; θ)_+`, `L_{∂π}(v; θ)_-`, `L_{∂π}(v; θ)_±`, and `L_{∂π}(v; θ)`, the factor `(-K(θ))⁻¹` omits the Laplace argument `-v I` (`(v I - K(θ))⁻¹`). Refuted in `Papers.arxiv_2605_21209.erratum_theorem3_laplace_missing_v_false`; repaired in `Papers.arxiv_2605_21209.stationaryLaplaceActive_paramDeriv` and `Papers.arxiv_2605_21209.stationaryLaplaceZero_paramDeriv`.
3. **Missing `-α(θ)^2` factor and inverted summands in Theorem 3 `∂_θ α(θ)` (`sens_sfms_2024_v32.tex:1123–1335`, `arXiv:2605.21209v1`)**: For scalar `α(θ) = D(θ)⁻¹`, the chain rule gives `∂_θ α(θ) = -α(θ)^2 ∂_θ D(θ)`, whereas the display omits `-α(θ)^2` and places `⁻¹` on each of the three product-rule summands of `∂_θ D(θ)`. Refuted in `Papers.arxiv_2605_21209.erratum_theorem3_alpha_deriv_missing_factor_false`; repaired in `Papers.arxiv_2605_21209.stationaryAlphaMat_paramDeriv` and `Papers.arxiv_2605_21209.stationaryAlpha_hasDerivAt`.
4. **Omitted `I ⊗` factor and missing `-v I` shift in Corollary 1 (`sens_sfms_2024_v32.tex:1785`, `:1855`, `arXiv:2605.21209v1`)**: (a) In the second summand of `∂_θ [π_+(x; θ) | π_-(x; θ)]` (`L1785`), the Kronecker factor `I ⊗` is omitted before `e^{K(θ)x} [C_+(θ)⁻¹ | Ψ(θ) |C_-(θ)|⁻¹]`; repaired in `Papers.arxiv_2605_21209.stationaryDensityActive_paramDeriv`. (b) In the exponential-integral Laplace identity (`L1855`), the right Kronecker factor is printed as `(I ⊗ K(θ)⁻¹)` instead of `(I ⊗ (K(θ) - v I)⁻¹)`; refuted in `Papers.arxiv_2605_21209.erratum_corollary1_exptrick_missing_v_false` and repaired in `Papers.arxiv_2605_21209.stationaryExpK_laplace_deriv`.
5. **Missing inverse `⁻¹` in Lemma 1 (`sens_sfms_2024_v32.tex:2027–2047`, `arXiv:2605.21209v1`)**: The first product-rule summand omits `⁻¹` on the `4 × 4` denominator block matrix `M_den(y; θ)`. Refuted in `Papers.arxiv_2605_21209.erratum_lemma1_missing_inv_false`; repaired in `Papers.arxiv_2605_21209.paramDeriv_sfmFirstPassagePair_lemma1`.
6. **Theorem 4 notation and copy-paste discrepancies (`sens_sfms_2024_v32.tex:2822`, `:2890`, `:2927`, `:2995`, `:3080–3143`, `:3272`, `:3313`, `:3532`, `:3565`, `:3610`, `:3659`, `:3697`, `:3701`, `arXiv:2605.21209v1`)**: (a) Kronecker sum `I ⊕ B` is written instead of Kronecker product `I ⊗ B`; (b) a duplicate `T_{⊖+}` appears after `∂_θ \tilde{p}` at `L2927`; (c) `Ψ |C_-|⁻¹` is copy-pasted for `(C_+)⁻¹` in the `1{x > z}` term of `∂_θ \tilde{f}_+` (`L3080–3133`); (d) `H_{-+}^{(z,z)}` is written for `H_{-+}^{(x,x)}` in the `1{x ≤ z}` term of `\tilde{f}_-` (and `\tilde{Ψ}` for `Ψ` in the `S_+` extension); (e) `T_{±0}` is omitted before `∂_θ (-T_{00} + s I)⁻¹` in `∂_θ \tilde{f}_0` (`L2890`); (f) an extra outer minus sign is retained in `∂_θ (I - H_{-+}^{(x,x)} Ψ)⁻¹` and `∂_θ (I - Ψ H_{-+}^{(x,x)})⁻¹` (`L3272`, `L3313`). Refuted in `Papers.arxiv_2605_21209.erratum_theorem4_kronecker_and_cPosInv_false`; repaired in `Papers.arxiv_2605_21209.paramDeriv_inv_sub_Hmp_mul_psi`, `Papers.arxiv_2605_21209.paramDeriv_inv_sub_psi_mul_Hmp`, `Papers.arxiv_2605_21209.paramDeriv_boundaryProb_thetaPos_expK_psi_cNegInv`, `Papers.arxiv_2605_21209.paramDeriv_superLevel_posTerm`, `Papers.arxiv_2605_21209.paramDeriv_transientDensityNeg`, `Papers.arxiv_2605_21209.paramDeriv_transientDensityZero`, and `Papers.arxiv_2605_21209.paramDeriv_transientDensityPosStartNeg`.
7. **Section 5.1 minor slips and Section 5.2 typing clarification (`sens_sfms_2024_v32.tex:3855`, `:3924`, `:4939–4941`, `arXiv:2605.21209v1`)**: (a) `\int_{x=0}^\infty` is duplicated at `L3855` (repaired in `Papers.arxiv_2605_21209.simpleSfm_stationaryMassPos`); (b) the positivity threshold for `∂_a π_+(x)` at `L3924` prints numerator `2` instead of `2b` (refuted in `Papers.arxiv_2605_21209.erratum_section5_1_threshold_missing_b_false`; sharp equivalence `x < 2b / (a^2 - b^2)` proved in `Papers.arxiv_2605_21209.simpleSfm_stationaryDensityPos_paramDeriv_a_pos_iff`); (c) as a `1 × 1` matrix-vs-scalar typing clarification (rather than a source slip), `∂_{θ_6} |C_-(s; θ)|⁻¹` at `L4939–4941` identifies `-diag(e_6)|c_6|^{-2}` with the scalar `-|c_6|^{-2}`, which holds in Section 5.2 because `|S_-| = 1` (`Papers.arxiv_2605_21209.hydro_coordMatrixDeriv_absCNeg_inv`), whereas for general `|S_-| ≥ 2` the `|S_-| × |S_-|` matrix form is required (`Papers.arxiv_2605_21209.erratum_section5_2_scalar_vs_matrix_false`).

## Module Map

### Paper Modules (`Papers/arxiv_2605_21209/`)

| Module | File | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2605_21209` | `Papers/arxiv_2605_21209.lean` | Root umbrella exporting all submodules |
| `...Defs` | `Papers/arxiv_2605_21209/Defs.lean` | Section 2.1 matrix calculus, composite generator blocks, and fluid generator block derivatives |
| `...KeyMatrices` | `Papers/arxiv_2605_21209/KeyMatrices.lean` | Section 2.2 block-Kronecker Sylvester characterizations for `∂_θ Ψ(s; θ)` (Theorem 1) and `∂_θ Ξ(s; θ)` (Theorem 2) |
| `...StationaryDefs` | `Papers/arxiv_2605_21209/StationaryDefs.lean` | Section 3 stationary boundary probabilities, densities, Laplace transforms, and mass normalization |
| `...Stationary` | `Papers/arxiv_2605_21209/Stationary.lean` | Section 3 stationary parametric sensitivities (Theorem 3 and Corollary 1) |
| `...TransientLemmas` | `Papers/arxiv_2605_21209/TransientLemmas.lean` | Section 4 first-passage matrices `G^{(x,y)}`, `H^{(x,y)}` and parametric derivatives (Lemmas 1–2) |
| `...Transient` | `Papers/arxiv_2605_21209/Transient.lean` | Section 4 transient boundary hitting-probability sensitivities (Theorem 4, Part 1) |
| `...TransientDensities` | `Papers/arxiv_2605_21209/TransientDensities.lean` | Section 4 transient density transform sensitivities (Theorem 4, Part 2) |
| `...TransientPosStart` | `Papers/arxiv_2605_21209/TransientPosStart.lean` | Section 4 extension to `S_+` initial states at level `z > 0` |
| `...ExampleSimple` | `Papers/arxiv_2605_21209/ExampleSimple.lean` | Section 5.1 two-phase SFM closed forms, sign thresholds, and Notes 1–2 |
| `...ExamplesApps` | `Papers/arxiv_2605_21209/ExamplesApps.lean` | Section 5.2 hydro-power model and Section 5.3 Erlang(2) insurer ruin model |
| `...ErrataCounterexamples` | `Papers/arxiv_2605_21209/ErrataCounterexamples.lean` | Compiling genuine-carrier counterexamples for verified source statement discrepancies |

### Shared Library Modules (`PaperLib/`)

- `PaperLib/Analysis/Matrix/ParametricDeriv.lean`: Coordinate matrix partial derivatives `coordMatrixDeriv` and block-concatenated parametric Jacobian `paramDeriv` (`∂_θ M(θ)`), product/inverse/power/exponential derivative rules, and Laplace exponential-derivative identities.
- `PaperLib/Probability/Distributions/PhaseType.lean`: Phase-type subintensity generators, survival/CDF/PDF/measure identities, mixtures, `Erlang(2)` distributions, and phase-type Cramér–Lundberg ruin generators.
- `PaperLib/Probability/Queueing/StochasticFluid/Basic.lean`: Bounded/reflected stochastic fluid processes, drift, positive/negative/zero rate partitions, generator subblocks, and sign-reversed dual fluid models.
- `PaperLib/Probability/Queueing/StochasticFluid/FluidBlocks.lean`: Zero-rate resolvent invertibility, fluid generator blocks `Q_{++}`, `Q_{+-}`, `Q_{--}`, `Q_{-+}`, key matrices `D`, `U`, `K`, `J`, Riccati / dual Riccati equations, and the two-phase SFM carrier.
