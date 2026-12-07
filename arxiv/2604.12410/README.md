# Formalization of `arXiv:2604.12410v3`: Inequalities, Uncertainty Relations, and Quantum Correlations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Urbanowski, *Notes on some inequalities, resulting uncertainty relations and correlations* (`arXiv:2604.12410v3`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record localized mathematical discrepancies and minor typographical slips found while formalizing Krzysztof Urbanowski, *Notes on some inequalities, resulting uncertainty relations and correlations* (`arXiv:2604.12410v3`, source file `urba-16-06-2025-1c4.tex`), together with their Lean 4 counterexamples and repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean), [`Inequalities.lean`](Papers/arxiv_2604_12410/Inequalities.lean), and [`ProductUncertainty.lean`](Papers/arxiv_2604_12410/ProductUncertainty.lean).

### Discrepancies with Concrete Counterexamples and Repairs

1. **Section 2, Eq. (J3b) (`urba-16-06-2025-1c4.tex:251` — repeated subscript typo)**
   - **Printed statement (`arXiv:2604.12410v3`, line 251)**:
     `‖|ψ₁⟩‖² + ‖|ψ₁⟩‖² ≥ (1 / 2) * ‖|ψ₁⟩ + |ψ₂⟩‖²`, duplicating `ψ₁` on the second summand in place of `ψ₂`.
   - **Lean 4 counterexample**: `Papers.arxiv_2604_12410.erratum_norm_sq_sum_two_self` in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean) exhibits `ψ₁ = 0` and `ψ₂ = EuclideanSpace.single 0 1` in `EuclideanSpace ℂ (Fin 2)`, giving `0 < 1 / 2`.
   - **Formalization**: `Papers.arxiv_2604_12410.jensen_norm_sq_two` in [`Inequalities.lean`](Papers/arxiv_2604_12410/Inequalities.lean) proves the intended $n = 2$ specialization of Eq. (J3a): `(1 / 2 : ℝ) * ‖ψ₁ + ψ₂‖ ^ 2 ≤ ‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2`.

2. **Section 3, Eq. (Lu2b) (`urba-16-06-2025-1c4.tex` — factor `1 / 6` vs `1 / 12`)**
   - **Printed statement (`arXiv:2604.12410v3`)**:
     `(Δ_φ A₁)² (Δ_φ A₂)² (Δ_φ A₃)² ≥ (1 / 6) [(Δ_φ A₁)² |⟨[A₂, A₃]⟩_φ|² + (Δ_φ A₂)² |⟨[A₁, A₃]⟩_φ|² + (Δ_φ A₃)² |⟨[A₁, A₂]⟩_φ|²]`.
   - **Mathematical cause**: Substituting `|C_φ(Aᵢ, Aⱼ)| ≥ (1 / 2) |⟨[Aᵢ, Aⱼ]⟩_φ|` into Eq. (Lu2a) squares `(1 / 2)` to `(1 / 4)`, turning the prefactor `1 / 3` into `(1 / 3) * (1 / 4) = 1 / 12` rather than `(1 / 3) * (1 / 2) = 1 / 6`.
   - **Lean 4 counterexample**: `Papers.arxiv_2604_12410.erratum_weak_lupu_schwarz_hr_factor_one_sixth` in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean) constructs a normalized qubit state `φ = |0⟩` in `QubitSpace 1` and three pairwise non-commuting symmetric observables `A₁ = pauliXOp 0`, `A₂ = pauliYOp 0`, `A₃ = pauliXOp 0 + pauliZOp 0` with `stdDev Aᵢ φ = 1` for all `i`, yielding LHS `= 1 < 4 / 3 =` RHS under the printed `1 / 6` constant.
   - **Formalization**: `Papers.arxiv_2604_12410.weak_lupu_schwarz_hr_uncertainty_three` in [`ProductUncertainty.lean`](Papers/arxiv_2604_12410/ProductUncertainty.lean) proves the inequality derived from Eq. (Lu2a) with constant `1 / 12`. (Note further that `1 / 9` is optimal for the Heisenberg–Robertson form on `QubitSpace 1`, whereas `1 / 12` is the exact constant produced by the paper's proof path via Eq. (Lu2a).)

3. **Section 6, prose claim following Theorem 2 (`urba-16-06-2025-1c4.tex` — `(A₁ A₂ A₃)`-entanglement of intelligent states)**
   - **Printed statement (`arXiv:2604.12410v3`)**:
     States that by Definition 2, any state `|φ⟩` that is an intelligent state for two of three non-commuting observables `A₁, A₂, A₃` (say `A₁` and `A₂`) is `(A₁ A₂ A₃)`-entangled.
   - **Mathematical cause**: Theorem 2 (Eq. (R3r=1-sol)) forces `r_φ(A₁, A₃) = r_φ(A₂, A₃)`, which in dimension `≥ 3` permits both correlations to vanish simultaneously (`C_φ(A₁, A₃) = C_φ(A₂, A₃) = 0`), violating `(A₁ A₃)`- and `(A₂ A₃)`-entanglement in Definition 2.
   - **Lean 4 counterexample**: `Papers.arxiv_2604_12410.erratum_intelligent_not_implies_abc_entangled` in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean) exhibits a normalized state `φ = e₀` in `EuclideanSpace ℂ (Fin 3)` and three pairwise non-commuting symmetric observables `A₁, A₂, A₃` with positive standard deviations satisfying `IsIntelligentState A₁ A₂ φ` and `quantumPearson A₁ A₂ φ = 1`, yet `¬ IsABCEntangled A₁ A₂ A₃ φ`.
   - **Formalization**: `Papers.arxiv_2604_12410.isABCEntangled_of_isIntelligentState_of_isABEntangled` in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean) proves that adding `IsABEntangled A₁ A₃ φ` (equivalently `IsABEntangled A₂ A₃ φ` or `0 < r_φ(A₁, A₃)`) restores `IsABCEntangled A₁ A₂ A₃ φ`.

### Minor Typographical Slips

- **Section 2, Eq. (conv)**: The source prints `f(α x + (1 - α y))`, misplacing the closing parenthesis in `(1 - α) y`; `convexOn_iff_forall_Ioo` in [`Inequalities.lean`](Papers/arxiv_2604_12410/Inequalities.lean) formalizes the intended `(1 - α) • y`.
- **Section 5, orthogonal-deviation critical points**: The prose prints `|C_φ(A₁ A₂) C_φ(A₂ A₃) C_φ(A₁ A₂)| = 0`, duplicating `A₁ A₂` where the third factor from Eq. (Lu1a) is `C_φ(A₁, A₃)`; `lupu_schwarz_orthog_pair_pos` in [`SumAndCritical.lean`](Papers/arxiv_2604_12410/SumAndCritical.lean) uses the Eq. (Lu1a) factor.

## Source & Attribution

- **Title**: *Notes on some inequalities, resulting uncertainty relations and correlations*
- **Author(s)**: Krzysztof Urbanowski
- **Copyright**: Copyright © 2026 Krzysztof Urbanowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12410 (`arXiv:2604.12410v3`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Architecture

All compiled definitions, inequalities, propositions, theorems, corollaries, and figure-based correlation region bounds in `urba-16-06-2025-1c4.tex` (`arXiv:2604.12410v3`, Sections 1–6 and Figures 1–2; Section 7 summarizes Sections 2–6) are formalized inside `namespace Papers.arxiv_2604_12410` under standard Lean axioms. All quantum-mechanical observables and states are modeled directly on canonical inner-product and quantum-information carriers (`PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic,RobertsonSchrodinger,PauliGroup}`, `PaperLib.Analysis.InnerProductSpace.BuzanoInequality`, `TauCeti.Analysis.Convex.Midpoint`, and `TauCeti.Analysis.Convex.StrictConvexSpace`).

Three localized source statement discrepancies identified during formalization (the subscript typo at Eq. (J3b) line 251, the constant `1 / 6` vs `1 / 12` in Eq. (Lu2b), and the dimension `≥ 3` counterexample to the prose claim after Theorem 2) are disproved on concrete genuine carriers and repaired in [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean) and `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2604_12410.lean`](Papers/arxiv_2604_12410/): Umbrella entry point re-exporting all six formalization modules.
- [`Defs.lean`](Papers/arxiv_2604_12410/Defs.lean): Complex quantum covariance `complexCovariance`, `IsUncorrelatedIn`, `IsABEntangled` (Definition 1), `IsABCEntangled` (Definition 2), `IsIntelligentState`, `quantumPearson`, and correlation matrices `corrMatrix2`, `corrMatrix3`, `corrMatrix` with determinant identities.
- [`Inequalities.lean`](Papers/arxiv_2604_12410/Inequalities.lean): Section 2 Hilbert-space and convexity inequalities — Cauchy–Schwarz products (`S`, `3S`, `S3`, `S4`, general `Fin n`), Buzano (`B1`, `B2`), Lupu–Schwarz (`Lu1`, `Lu2`), midpoint convexity equivalence (`conv`, `mid-con`), convexity of `‖·‖` and `‖·‖²`, and Jensen inequalities (`J1`, `J2`, `J3`, `J2a`, `J3a`, repaired `J3b`).
- [`ProductUncertainty.lean`](Papers/arxiv_2604_12410/ProductUncertainty.lean): Section 3 product uncertainty relations — Robertson–Schrödinger and Heisenberg–Robertson bounds for 2, 3, 4 (`1 / 16` exact factor via the 4-vector imaginary-part Gram product bound), and $N$ observables (`RS2`, `HR2`, `RS3`, `HR3`, `RS4`, `HR4`), Buzano bounds (`B1a`, `B2a`, `B2b`, cyclic symmetrization), Lupu–Schwarz bounds (`Lu1a`, `Lu2a`, repaired `Lu2b` with constant `1 / 12` derived from `Lu2a`), and intelligent-state constraints (`i1`, `B3a`, `Lu3a`, `Lu3b`).
- [`SumAndCritical.lean`](Papers/arxiv_2604_12410/SumAndCritical.lean): Section 1 eigenstate and variance identities, Section 4 sum uncertainty relations (`sum1`, `DF-N`, `Pat1`, `M12`, `Pat2`, `J3b+1`), Section 5 eigenvector collapse theorems across all product and sum inequalities (`sum1a`, `DF-N1a`, `fi=a2`, `Pat2a`, `J3bb` with both `1 / n` and `1 / (n - 1)` bounds), orthogonal-deviation critical-point simplifications, and concrete non-vacuity witnesses on `QubitSpace 1` and `EuclideanSpace ℂ (Fin 3)`.
- [`Correlations.lean`](Papers/arxiv_2604_12410/Correlations.lean): Section 6 correlation theory — expectation formula Eq. (C), **Theorem 1** (`not_isUncorrelatedIn_of_finrank_eq_two`) and **Corollary 1** (`isABEntangled_of_finrank_eq_two_of_not_eigenvector`) in 2D state spaces, Pearson uncertainty relations (`r1`, `r-2`, `r1-RS`, `RS3r`, `RS4r`, `Fin n`, `B1ar`, `B2ar`, `Lu1ar`), determinant bounds `0 ≤ det ≤ 1` (`R2`, `R3`) with exact `det = 1` characterization, **Theorem 2** (Eqs. (R3r=1), (R3r=1-sol)), uncorrelated spherical bound (`r-A1A2=0`), Figures 1–2 elliptic correlation region characterization `(y - r * x)^2 ≤ (1 - r^2) * (1 - x^2)`, strip half-width monotonicity, **Corollary 2** (`quantumPearson_eq_one_of_eq_one_right`, `isIntelligentState_trans`), and concrete `QubitSpace 1` / `EuclideanSpace ℂ (Fin 3)` witnesses.
- [`Errata.lean`](Papers/arxiv_2604_12410/Errata.lean): Concrete counterexamples (`erratum_norm_sq_sum_two_self`, `erratum_weak_lupu_schwarz_hr_factor_one_sixth`, `erratum_intelligent_not_implies_abc_entangled`) and adjusted formulation (`isABCEntangled_of_isIntelligentState_of_isABEntangled`).

## Upstream Reusable Additions (`PaperLib`)

- [`PaperLib/Analysis/InnerProductSpace/BuzanoInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/BuzanoInequality.lean): Buzano and Lupu–Schwarz inequalities, $n$-vector pairwise Cauchy–Schwarz product bounds, 4-vector complex imaginary-part Gram product inequality (`1 / 4` bound), and `EuclideanSpace ℂ (Fin 2)` equality witnesses.
