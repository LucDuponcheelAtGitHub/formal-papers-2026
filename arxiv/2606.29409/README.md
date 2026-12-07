# New Beta Integral from Supersymmetric Gauge Theory on Projective Space

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *New Beta Integral from Supersymmetric Gauge Theory on Projective Space* (`arXiv:2606.29409v1`).

## Formalization Notes

The notes below record four minor typographical and missing-hypothesis discrepancies observed in Appendix A of `main.tex` (`arXiv:2606.29409v1`, *New Beta Integral from Supersymmetric Gauge Theory on Projective Space* by Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, and Hjalmar Rosengren). Each item is paired with a standard-Lean-axioms counterexample theorem in [`ErrataCounterexamples.lean`](Papers/arxiv_2606_29409/ErrataCounterexamples.lean) using the joint non-vacuity witness `Papers.arxiv_2606_29409.errataWitness_nonvacuous`, together with the sharp amended statement used throughout the main development.

### Summary Table

| Location (`arXiv:2606.29409v1`) | Source Expression | Repair in Formalization | Counterexample Theorem |
|:--- |:--- |:--- |:--- |
| `main.tex:341`, Eq. (A.1) | $\theta(z q a_1^{-1} b_2 b_3; q)$ | $\theta(z q a_1^{-1} b_2^{-1} b_3^{-1}; q)$ | `Papers.arxiv_2606_29409.erratum1_literal_gci_ne_gasperRHS` |
| `main.tex:350`, Eq. (A.2) | Meromorphic $f$ on $\mathbb{C} \setminus \{0\}$; no explicit $a_1 a_2^{-1} \notin q^{\mathbb{Z}}$ guard | Require `AnalyticOnNhd ℂ f {0}ᶜ` and `∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k` | `Papers.arxiv_2606_29409.erratum2_gcig_meromorphic_counterexample` |
| `main.tex:374`, Eq. (A.5) | $\theta(a x^\pm + b c^\pm; p)$ | $\theta(a x^\pm, b c^\pm; p)$ | `Papers.arxiv_2606_29409.erratum3_literal_threetermiden_ne` |
| `main.tex:381` (concluding Appendix A evaluation of Eq. (A.4), defined at `main.tex:363`) | $\theta(q a_i^{-1} b_j^{-1}; q^2)_\infty$ | $(q a_i^{-1} b_j^{-1}; q^2)_\infty$ | `Papers.arxiv_2606_29409.erratum4_literal_l381_ne_repaired` |

### Detailed Notes

#### 1. Typographical exponent signs in Gasper's integral (`main.tex:341`, Eq. (A.1))

- **Source expression**: In the specialized Gasper integral (`main.tex:341`, Eq. (A.1), `arXiv:2606.29409v1`), the theta factor in the numerator is printed as $\theta(z q a_1^{-1} b_2 b_3; q)$.
- **Note**: With $b_2$ and $b_3$ in positive powers rather than inverses, the integrand lacks the quasi-periodicity matching the remaining $q$-Pochhammer factors and evaluates to a different value from the printed right-hand side (`gasperRHS`).
- **Counterexample**: Using the standing non-vacuous parameters `errataWitnessQ = 2⁻¹ ^ 27`, `errataWitnessA = ![1/4, 1/8, 1/16]`, `errataWitnessB = ![1/32, 1/64, 1/128]` on `circleCycle 0 1` (`errataWitness_nonvacuous`), `erratum1_gasperRHS_re_pos` shows the real part of `gasperRHS` is positive whereas `erratum1_literalGci_re_neg` shows the contour integral of `literalGciIntegrand` has negative real part, yielding `Papers.arxiv_2606_29409.erratum1_literal_gci_ne_gasperRHS`.
- **Formalization**: Using $\theta(z q a_1^{-1} b_2^{-1} b_3^{-1}; q)$ (`gasperIntegrand`), matching the standard Gasper (4.11.3) formula after specialization, the full contour-integral identity is proved in `Papers.arxiv_2606_29409.gasperIntegral`.

#### 2. Missing holomorphy (and denominator nonvanishing) hypothesis in Eq. (A.2) (`main.tex:350`)

- **Source expression**: The generalized theta-space integral (`main.tex:350`, `arXiv:2606.29409v1`) states that if $f$ is meromorphic on $\mathbb{C} \setminus \{0\}$ and satisfies the quasi-periodicity relation Eq. (A.3), then Eq. (A.2) holds (the subsequent spanning argument at `main.tex:355` also uses `qTheta q (a 0 * (a 1)⁻¹) ≠ 0`, i.e., $a_1 a_2^{-1} \notin q^{\mathbb{Z}}$, so the right-hand side denominator is nonzero).
- **Note**: Mere meromorphy on $\mathbb{C} \setminus \{0\}$ allows poles inside the region bounded by the contour that are not among the $b_j q^k$ poles, adding an uncompensated residue contribution while vanishing at $a_1^{-1}$ and $a_2^{-1}$.
- **Counterexample**: `erratum2PoleFn` is proved meromorphic on $\mathbb{C} \setminus \{0\}$ (`erratum2_poleFn_meromorphicOn`) and `IsQuasiPeriodic` (`erratum2_poleFn_isQuasiPeriodic`), while vanishing at $(a_0)^{-1}$ and $(a_1)^{-1}$ so `genGasperRHS` is zero (`erratum2_genGasperRHS_eq_zero`, with nonzero denominator `erratum2_genGasperRHS_denom_ne_zero`). Meanwhile `erratum2_integral_re_pos` proves the contour integral has strictly positive real part, yielding `Papers.arxiv_2606_29409.erratum2_gcig_meromorphic_counterexample`.
- **Formalization**: Requiring $f$ to be holomorphic on $\mathbb{C} \setminus \{0\}$ (`AnalyticOnNhd ℂ f {0}ᶜ`) together with `∀ k : ℤ, a 0 * (a 1)⁻¹ ≠ q ^ k`, the generalized integral identity is proved in `Papers.arxiv_2606_29409.genGasperIntegral`.

#### 3. Typographical `+` instead of `,` in the theta three-term identity (`main.tex:374`, Eq. (A.5))

- **Source expression**: The right-hand side of Eq. (A.5) (`main.tex:374`, `arXiv:2606.29409v1`) is printed as $\theta(a x^\pm + b c^\pm; p)$.
- **Note**: The intended notation is the condensed product $\theta(a x^\pm, b c^\pm; p) := \theta(a x; p)\theta(a/x; p)\theta(b c; p)\theta(b/c; p)$ rather than an addition.
- **Counterexample**: At $(p, a, b, c, x) = (1/4, 1/2, -1/2, 1, 1/2)$, `erratum3_threeTermLHS_eq_zero` shows the left-hand side vanishes, while both additive readings `literalThreeTermRHSAddProd` and `literalThreeTermRHSAddArg` are nonzero (`erratum3_literalAddProd_ne_zero`, `erratum3_literalAddArg_ne_zero`), yielding `Papers.arxiv_2606_29409.erratum3_literal_threetermiden_ne`.
- **Formalization**: With comma-separated product notation (`qTheta p (a * x) * qTheta p (a / x) * qTheta p (b * c) * qTheta p (b / c)`), the three-term identity is proved in `Papers.arxiv_2606_29409.qTheta_three_term`.

#### 4. Typographical $\theta(\cdots)_\infty$ instead of $q$-Pochhammer symbol (`main.tex:381`, concluding Appendix A evaluation of Eq. (A.4))

- **Source expression**: The concluding unnumbered display of the Appendix A evaluation (`main.tex:381`, `arXiv:2606.29409v1`), which evaluates the integral Eq. (A.4) (defined at `main.tex:363`), prints $\theta(q a_i^{-1} b_j^{-1}; q^2)_\infty$ in the numerator of the $3 \times 3$ product.
- **Note**: Combining $\theta$ with the infinite $q$-Pochhammer subscript $\infty$ mixes notation; the exact simplification from `main.tex:380` yields the $q$-Pochhammer symbol $(q a_i^{-1} b_j^{-1}; q^2)_\infty$, whereas keeping $\theta(q a_i^{-1} b_j^{-1}; q^2)$ introduces an extra factor $\prod_{i,j} (q a_i b_j; q^2)_\infty$ (`erratum4_literalL381RHS_eq_mul_tail`).
- **Counterexample**: On `(errataWitnessQ, errataWitnessA, errataWitnessB)`, `repairedL381RHS` is nonzero (`erratum4_repairedL381RHS_re_pos`) while the extra product factor has norm strictly less than $1$, yielding `Papers.arxiv_2606_29409.erratum4_literal_l381_ne_repaired`.
- **Formalization**: Using $(q a_i^{-1} b_j^{-1}; q^2)_\infty$ (`mainRHS`), the Appendix A simplification and the main integral (`mainIntegral`) hold as proved in `Papers.arxiv_2606_29409.duality_rhs_simplify` and `Papers.arxiv_2606_29409.mainIntegral`.

## Source & Attribution

- **Title**: *New Beta Integral from Supersymmetric Gauge Theory on Projective Space*
- **Author(s)**: Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Hjalmar Rosengren
- **Copyright**: Copyright © 2026 Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Hjalmar Rosengren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29409 (`arXiv:2606.29409v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Axioms**: Every theorem in `Papers.arxiv_2606_29409` is proved under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- **Mathematical scope**: All compiled definitions, constructions, intermediate steps, and headline results of `main.tex` (`arXiv:2606.29409v1`) are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `TauCeti.qTheta`, `TauCeti.Contour.Cycle`, `QCalculus.tsum_ramanujan_psi11`, `QCalculus.tsum_qBinomial`, `QCalculus.heine_first_transform`, `QSeries.exists_eq_const_mul_prod_qTheta`).
- **Source repairs**: Four minor typographical and missing-hypothesis discrepancies in Appendix A of `arXiv:2606.29409v1` are amended in the main proofs and paired with formal standard-Lean-axioms counterexample theorems in `Papers.arxiv_2606_29409.ErrataCounterexamples`; see `## Formalization Notes`.
- **Non-vacuity**: Concrete non-degenerate parameter witnesses (`Function.Injective` distinct parameters on `circleCycle 0 1`) inhabit all hypotheses of the headline theorems (`mainIntegral_hypotheses_nonvacuous`, `genGasperIntegral_hypotheses_nonvacuous`, `starTriangleRelation_hypotheses_nonvacuous`, `pentagonRelation_hypotheses_nonvacuous`, `errataWitness_nonvacuous`).

## Module Map

| File | Namespace / Key Declarations | Role |
|:--- |:--- |:--- |
| [Papers/arxiv_2606_29409.lean](Papers/arxiv_2606_29409/) | `Papers.arxiv_2606_29409` | Public barrel re-exporting all 10 modules |
| [Defs.lean](Papers/arxiv_2606_29409/Defs.lean) | `contourIntegral`, `SeparatesPoles`, `IsQuasiPeriodic`, `gasperIntegrand`, `gasperRHS`, `genGasperIntegrand`, `genGasperRHS`, `dualityThetaFn`, `mainIntegrand`, `mainLHS`, `mainRHS`, `theoryAIndex`, `theoryBIndex`, `boltzmannWeight`, `spinNormFactor`, `pentagonB` | Core contour-integral, $q$-series, superconformal index, and lattice-model definitions |
| [GasperCircle.lean](Papers/arxiv_2606_29409/GasperCircle.lean) | `gasperIntegral_circle_generic` | Proof of specialized Gasper integral (Eq. (A.1)) on `circleCycle 0 1` under generic unit-disk assumptions |
| [GasperAnnulus.lean](Papers/arxiv_2606_29409/GasperAnnulus.lean) | `analyticOnNhd_contourIntegral`, `contourIntegral_circleCycle_scale`, `gasperIntegral_circle_unit`, `gasperIntegral_circle` | Analytic continuation across the unit disk and radius scaling to `circleCycle 0 R` |
| [GasperIntegral.lean](Papers/arxiv_2606_29409/GasperIntegral.lean) | `separatesPoles_eventually`, `gasperIntegral` | Extension of Eq. (A.1) to arbitrary pole-separating cycles `C` and removal of generic non-resonance assumptions |
| [ThetaBasis.lean](Papers/arxiv_2606_29409/ThetaBasis.lean) | `thetaBasisFn`, `specMu`, `isQuasiPeriodic_eq_linear_comb`, `genGasperIntegrand_specMu`, `genGasperRHS_specMu` | Three-basis spanning of holomorphic $q$-quasi-periodic functions on $\mathbb{C} \setminus \{0\}$ and six-specialization reductions |
| [ThetaSpace.lean](Papers/arxiv_2606_29409/ThetaSpace.lean) | `genGasperIntegral` | Proof of the generalized theta-space Gasper integral (Eq. (A.2)) for holomorphic $q$-quasi-periodic functions |
| [DualityAlgebra.lean](Papers/arxiv_2606_29409/DualityAlgebra.lean) | `qTheta_three_term`, `dualityThetaFn_analyticOnNhd`, `dualityThetaFn_isQuasiPeriodic`, `genGasperIntegrand_dualityThetaFn`, `duality_rhs_simplify` | Repaired multiplicative theta three-term identity and Appendix A algebraic/analytic reductions |
| [DualityIntegral.lean](Papers/arxiv_2606_29409/DualityIntegral.lean) | `mainIntegral`, `theoryAIndex_eq_theoryBIndex` | Proof of the $\mathbb{RP}^2 \times \mathbb{S}^1$ beta integral (Eq. (1)) and dual index equality (Eqs. (3) and (5)) |
| [LatticeRelations.lean](Papers/arxiv_2606_29409/LatticeRelations.lean) | `parametrized_duality_identity`, `starTriangleRelation`, `pentagonRelation`, `*_hypotheses_nonvacuous` | Section 3 spectral-parameter duality, star-triangle relation, Section 4 pentagon relation, and non-vacuity witnesses |
| [ErrataCounterexamples.lean](Papers/arxiv_2606_29409/ErrataCounterexamples.lean) | `errataWitness_nonvacuous`, `erratum1_literal_gci_ne_gasperRHS`, `erratum2_gcig_meromorphic_counterexample`, `erratum3_literal_threetermiden_ne`, `erratum4_literal_l381_ne_repaired` | Standard-Lean-axioms counterexamples refuting the four literal Appendix A discrepancies |

## Appendix A Discrepancies and Repairs

Four minor discrepancies in Appendix A of `arXiv:2606.29409v1` are documented in full in `## Formalization Notes`:

1. **`main.tex:341` (Eq. (A.1))**: literal $\theta(z q a_1^{-1} b_2 b_3; q)$ corrected to $\theta(z q a_1^{-1} b_2^{-1} b_3^{-1}; q)$ (`erratum1_literal_gci_ne_gasperRHS` vs. `gasperIntegral`).
2. **`main.tex:350` (Eq. (A.2))**: meromorphic quasi-periodic $f$ on $\mathbb{C} \setminus \{0\}$ repaired by requiring holomorphy on $\mathbb{C} \setminus \{0\}$ (`AnalyticOnNhd ℂ f {0}ᶜ`) and denominator nonvanishing $a_1 a_2^{-1} \notin q^{\mathbb{Z}}$ (`erratum2_gcig_meromorphic_counterexample` vs. `genGasperIntegral`).
3. **`main.tex:374` (Eq. (A.5))**: printed right-hand side $\theta(a x^\pm + b c^\pm; p)$ corrected from `+` to `,` (`erratum3_literal_threetermiden_ne` vs. `qTheta_three_term`).
4. **`main.tex:381` (concluding Appendix A evaluation of Eq. (A.4), defined at `main.tex:363`)**: printed $\theta(q a_i^{-1} b_j^{-1}; q^2)_\infty$ corrected to $(q a_i^{-1} b_j^{-1}; q^2)_\infty$ (`erratum4_literal_l381_ne_repaired` vs. `duality_rhs_simplify`).
