# Tight Bounds for Purity and Product Testing from Partial Transposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Oren Akresh and Jacob Beckey, *Tight Bounds for Purity and Product Testing from Partial Transposition* (`arXiv:2608.27217v1`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Tight Bounds for Purity and Product Testing from Partial Transposition*
- **Author(s)**: Oren Akresh, Jacob Beckey
- **Copyright**: Copyright © 2026 Oren Akresh, Jacob Beckey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27217 (`arXiv:2608.27217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every theorem, lemma, and proposition in `main.tex` (`arXiv:2608.27217v1`) is formalized under `namespace Papers.arxiv_2608_27217` without `sorry` or extra axioms:

| Paper result (`main.tex`) | Lean declaration | Statement summary |
| :--- | :--- | :--- |
| Lemma 4 (`lem:last-leg-depolarize-trace-norm-bound`, L318–322, L427–458; restated as Lemma 6) | `lem_last_leg_depolarize_trace_norm_bound`, `half_traceNorm_partialTranspose_singleDepolarize_le` | `(1 / 2) ‖D_m(σ^(m))^{Γ_m}‖₁ ≤ (m - 1) / (d + m - 1)` for `m ≥ 1` |
| Theorem 1 bias bound (`thm:eps-ind-PPT-purity-LB`, L165–179, L377–425; restated as Theorem 5) | `pptBoth_purity_bias_le`, `pptBoth_purity_bias_le_general` | `‖tr(M (σ^(n) - τ_d^{⊗ n}))‖ ≤ n (n - 1) / (2 d)` for every PPT-BOTH measurement `{M, 1 - M}` |
| Theorem 1 sample lower bound (`thm:eps-ind-PPT-purity-LB`, L178, L390–404; restated as Theorem 5) | `pptBoth_purity_tester_sample_lower_bound` | Any PPT-BOTH `ε`-purity tester (`d ≥ 2`, `ε ≤ 1 - 1 / d`) satisfies `√(2 d / 3) ≤ n` (`n = Ω(√d)`) |
| Proposition 2 depolarized distance (`prop:eps-dep-purity-LB`, L474–478; restated as Proposition 7) | `traceDistance_depolarizedPureState_pureState_ge`, `traceDistance_depolarizedPureState_ket_zero` | `min_{‖ψ‖ = 1} d_tr(ρ_δ, |ψ⟩⟨ψ|) = δ (1 - 1 / d)` for `ρ_δ = (1 - δ) |0⟩⟨0| + δ τ_d` |
| Proposition 2 bias bound (`prop:eps-dep-purity-LB`, L513–535; restated as Proposition 7) | `pptBoth_eps_purity_bias_le` | `‖tr(M (σ^(n) - 𝔼_U[(U ρ_δ Uᴴ)^{⊗ n}]))‖ ≤ n² δ / d` for every PPT-BOTH effect `M` |
| Proposition 2 sample lower bound (`prop:eps-dep-purity-LB`, L211–215, L463–546; restated as Proposition 7) | `pptBoth_eps_purity_tester_sample_lower_bound` | Any PPT-BOTH `ε`-purity tester (`d ≥ 2`, `0 < ε ≤ 1 - 1 / d`) satisfies `√(d / (6 ε)) ≤ n` (`n = Ω(√(d / ε))`) |
| Theorem 3 bipartite bias bound (`thm:product-testing-LB`, L235–257, L353–371, L595–624) | `pptBoth_bipartite_prod_vs_maxMixed_bias_le`, `pptBoth_product_testing_bias_le` | `‖tr(M (ρ_prod^(n) - τ_{d²}^{⊗ n}))‖ ≤ n (n - 1) / d` and `‖tr(M (ρ_prod^(n) - ρ_far^(n)))‖ ≤ n (n - 1) / d + n (n - 1) / (2 d²)` |
| Theorem 3 Haar entanglement concentration (L244, L576–593) | `traceDistance_pureState_pureState`, `norm_inner_prodState_pow_four_le_purity`, `haar_integral_reduced_purity`, `haar_prob_high_purity_le` | Exact pure-state trace distance `√(1 - ‖⟨φ, ψ⟩‖²)`, exact 2-copy Haar reduced-purity expectation `2 d / (d² + 1)`, and Markov bound `Pr_U[(1 - ε²)² ≤ tr(ψ_A(U)²)] ≤ 2 d / ((d² + 1)(1 - ε²)²)` |
| Theorem 3 sample lower bound (`thm:product-testing-LB`, L235–237, L549–624) | `pptBoth_product_testing_sample_lower_bound` | For `0 < ε < 1` and `8 / (1 - ε²)² ≤ d`, any PPT-BOTH `ε`-product tester on `ℂ^d ⊗ ℂ^d` satisfies `√d / 3 ≤ n` (`n = Ω(√d)`) |

### Proof Notes

- **Elementary Haar integration**: Rather than importing external representation-theoretic Schur–Weyl machinery, `HaarAverage.lean` proves `𝔼_{U ∈ U(d)}[(U |i₀⟩⟨i₀| Uᴴ)^{⊗ n}] = σ^(n)` directly from left-invariance of Haar measure under diagonal phase unitaries and discrete Fourier transform unitaries.
- **Unconditional entanglement concentration**: For Theorem 3, instead of appealing to external Lévy concentration results, `ProductTesting.lean` derives the required `o(1)` closeness probability directly under standard Lean axioms from the exact 2-copy Haar reduced-purity expectation `𝔼_U[tr(ψ_A(U)²)] = 2 d / (d² + 1)` and Markov's inequality, which already yields the explicit asymptotic threshold `8 / (1 - ε²)² ≤ d` and `n ≥ √d / 3`.

## Module Structure

- [Papers/arxiv_2608_27217.lean](Papers/arxiv_2608_27217/): Root umbrella re-exporting all submodules.
- [Basic.lean](Papers/arxiv_2608_27217/Basic.lean): Maximally mixed states, tensor powers, `tensorWithTail`, partial transposition `Γ_S`, trace-norm inequalities, and `IsPPTBothEffect` / `IsPPTBothPOVM`.
- [SymmetricSubspace.lean](Papers/arxiv_2608_27217/SymmetricSubspace.lean): Permutation operators, symmetric projector `Π_n`, symmetric state `σ^(n)`, maximally entangled pair projections, single-leg depolarization `D_m`, and **Lemma 4** (restated as **Lemma 6**).
- [HaarAverage.lean](Papers/arxiv_2608_27217/HaarAverage.lean): Entrywise Bochner integrals over `U(d)`, Haar averages of `n`-copy pure states and depolarized pure states.
- [PurityTesting.lean](Papers/arxiv_2608_27217/PurityTesting.lean): Telescoping identities, `IsPurityTester`, **Theorem 1** (restated as **Theorem 5**), and **Proposition 2** (restated as **Proposition 7**).
- [ProductTesting.lean](Papers/arxiv_2608_27217/ProductTesting.lean): Bipartite tensor product `⊗̃`, `ρ_prod^(n)`, `ρ_far^(n)`, `IsProductTester`, exact pure-state trace distance, 2-copy Haar reduced-purity expectation, and **Theorem 3**.
- [Witnesses.lean](Papers/arxiv_2608_27217/Witnesses.lean): Non-degenerate joint-hypothesis non-vacuity witnesses for all main theorems, including constructive PPT-BOTH tomographic purity and product testers (`exists_pptBoth_purityTester`, `exists_pptBoth_productTester`) in arbitrary dimension `d ≥ 1`.

## Upstream Libraries Reused

This formalization builds directly on canonical quantum-information and matrix-analysis carriers from:

- **`CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `pureState`, `partialTraceRight`, `traceDistance`, `POVM`, `POVM.densityProb`, `prodState`, `ket`, `Matrix.traceNorm`, `Matrix.PosSemidef.trace_mul_nonneg`, `Nat.multichoose_succ_mul`.
- **`TauCeti`**: `CompactSpace (Matrix.unitaryGroup n ℂ)` (`TauCeti.Topology.Algebra.UnitaryGroup`).
- **`Mathlib`**: Haar probability measure on compact topological groups (`MeasureTheory.Measure.haarMeasure`), Bochner integration, Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`), and `Matrix.PosSemidef`.
