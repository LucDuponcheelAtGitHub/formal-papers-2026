# A Geometric Criterion for Optimal Measurements in Multiparameter Quantum Metrology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jing Yang, Satoya Imai, and Luca Pezzè, *A geometric criterion for optimal measurements in multiparameter quantum metrology* (`arXiv:2601.21801v1`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope summary:** All sound definitions, theorems, lemmas, observations, quasi-pure state results, and the two-qubit plus qubit ancilla example in `main.tex` (`arXiv:2601.21801v1`) are formally proved. Two headline sufficiency claims in `arXiv:2601.21801v1` — **Theorem 3** (`thm:suff-ineq` / `thm:sufficiency`, `main.tex:377-388`) and **Observation 3** (asymptotic sufficiency of the partial commutativity condition, `main.tex:400-411`) — do not hold as stated under all standing and local hypotheses of the paper and are formally refuted below (`## Formalization Notes`).

## Source & Attribution

- **Title**: *A geometric criterion for optimal measurements in multiparameter quantum metrology*
- **Author(s)**: Jing Yang, Satoya Imai, Luca Pezzè
- **Copyright**: Copyright © 2026 Jing Yang, Satoya Imai, Luca Pezzè (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.21801 (`arXiv:2601.21801v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2601_21801` and are re-exported by `Papers/arxiv_2601_21801.lean`:

- `Papers/arxiv_2601_21801/Defs.lean`: Core carriers (`HermMat`, `MetrologyModel`, `HasSpectralDerivatives`, `RankOnePOVM`, outcome-wise and global Fisher information matrices, PCC, and hollowization subspaces `𝒱`, `𝒱_⊥`) built on upstream `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.POVM`, `TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic`, and `Mathlib.Analysis.Matrix.Spectrum`.
- `Papers/arxiv_2601_21801/Hollowization.lean`: Refined Helstrom inequality (Eq. (1)), regular and null saturation criteria (Eqs. (2)–(3), (S10)), Theorem 1 (Simultaneous Hollowization), Observation S1, reduced pair-hollowization (Eqs. (4)–(5)), necessity of PCC (Eq. (6)), geometric orthogonality and convex-hull characterizations (Eqs. (8), (10)), `1 ∈ 𝒱_⊥ ↔ PCC`, and `dim_ℝ 𝒱 ≤ s(s + 1) r² / 2`.
- `Papers/arxiv_2601_21801/LinearIndependence.lean`: Spectral SLD formulas, real linear independence of the support basis `{σ_{ab}^{(α)}}`, Lemmas S1–S3, Theorems S1–S3 on vanishing `M` operators and linear (in)dependence of `{M_{i,ab}^{(α)}}`, and Observation 1 (no-go theorem for IC-POVMs).
- `Papers/arxiv_2601_21801/GeometricCriteria.lean`: Observation 2 (`dim_ℝ 𝒱_⊥ < d` / `n < d - 1` obstruction), traceless orthogonal basis `{T_k}` (Eq. (11)), Theorem 2 (outcome-wise saturability criterion), Theorem S4 (global and projective saturability criteria), Lemma S4, and Observations S2–S3.
- `Papers/arxiv_2601_21801/Refutation.lean`: Dilation-invariance under zero-padding (`MetrologyModel.zeroPad`), explicit `d₀ = 4, r = 3, s = 2` base counterexample (`counterexampleBase`, `dim_ℝ 𝒱 = 15`, `dim_ℝ 𝒱_⊥ = 1`), refutations of Theorem 3 and Observation 3, standing-hypothesis non-vacuity witness, and Eq. (2) reciprocal witness.
- `Papers/arxiv_2601_21801/QuasiPure.lean`: Direct proof of pure-state QCRB saturation under the weak commutativity condition (`pureStateModel_projectivelySaturable_of_wcc`), bipartite quasi-pure states (`QuasiPureModel`), PCC reduction (Eq. (15)), Kronecker factorizations of `W` and `M`, LMCC saturation theorem, and commuting-Hamiltonians corollary.
- `Papers/arxiv_2601_21801/TwoQubitExample.lean`: Two-qubit primary plus qubit ancilla example (`twoQubitModel`, `twoQubitLMCCPOVM`), exact QFIM (`diag(4q + 4(1 - q) sin² θ, 4)`), local optimality of the explicit LMCC basis at `λ = (0, 0)`, and witnesses for the QFIM diagonal swap and non-global optimality at `λ = (π/4, 0)`.

## Mapping from Source Paper to Lean Declarations

| Source item (`main.tex`, `arXiv:2601.21801v1`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Eq. (1) Refined Helstrom (`main.tex:122`) | `Papers.arxiv_2601_21801.MetrologyModel.outcomeCFIM_le_outcomeQFIM` | Proved |
| Eqs. (2)–(3), (S10) Saturation (`main.tex:136,143,742`) | `Papers.arxiv_2601_21801.MetrologyModel.outcomeCFIM_eq_outcomeQFIM_iff`, `rank_outcomeQFIM_le_one_iff`, `eq_opt_reg_reciprocal_counterexample` | Proved (see Notes) |
| Theorem 1 (Simultaneous Hollowization, `main.tex:154-166`) | `Papers.arxiv_2601_21801.MetrologyModel.simultaneous_hollowization_theorem` | Proved |
| Eqs. (4)–(5) Reduced pair hollowization (`main.tex:184-188`) | `Papers.arxiv_2601_21801.MetrologyModel.pair_hollowization_theorem` | Proved |
| Eq. (6) Necessity of PCC (`main.tex:210`) | `Papers.arxiv_2601_21801.MetrologyModel.pcc_of_isOptimalRankOnePOVM`, `pcc_of_isQCRBSaturable` | Proved |
| Eqs. (8), (10) Geometric orthogonality & convex hull (`main.tex:273,290-303`) | `Papers.arxiv_2601_21801.MetrologyModel.isOutcomeOptimal_iff_mem_hollowOrtho`, `isOptimalRankOnePOVM_iff_convexHull_subset`, `oneHerm_mem_hollowOrtho_iff_pcc`, `finrank_hollowSubspace_le` | Proved |
| Observation 1 (No-go for IC-POVMs, `main.tex:322-327`) | `Papers.arxiv_2601_21801.MetrologyModel.no_go_ic_povm` | Proved |
| Eq. (11) Traceless orthogonal basis (`main.tex:341`) | `Papers.arxiv_2601_21801.MetrologyModel.exists_tracelessOrthoBasis` | Proved |
| Observation 2 (Dimension bound, `main.tex:349-353`) | `Papers.arxiv_2601_21801.MetrologyModel.not_saturable_of_finrank_hollowOrtho_lt`, `not_saturable_of_hollowDimN_lt`, `pcc_not_sufficient_dim_bound` | Proved |
| Theorem 2 (Outcome-wise saturability criterion, `main.tex:355-372`) | `Papers.arxiv_2601_21801.MetrologyModel.outcome_wise_saturability_criterion`, `exists_optimal_projector_of_eigenspaceDim` | Proved |
| Theorem 3 (Eq. (13) sufficiency bound, `main.tex:377-388`) | `Papers.arxiv_2601_21801.disproof_theorem_sufficiency`, `not_theorem_sufficiency`, `nonvacuity_standing_hypotheses_and_thm3_bound` | Refuted |
| Observation 3 (Asymptotic sufficiency of PCC, `main.tex:400-411`) | `Papers.arxiv_2601_21801.disproof_observation_asymptotic_sufficiency` | Refuted |
| Quasi-pure states (`main.tex:414-435,563-613`) | `Papers.arxiv_2601_21801.pureStateModel_projectivelySaturable_of_wcc`, `QuasiPureModel.pcc_iff`, `qfim_eq_sum_branches`, `wOp_eq_kron`, `mOp_eq_kron`, `lmcc_isOutcomeOptimal_iff`, `saturable_of_pcc`, `saturable_of_commuting_hamiltonians` | Proved (see Notes) |
| Two-qubit + ancilla example (`main.tex:614-665`) | `Papers.arxiv_2601_21801.twoQubitExample_hamiltonians_commute`, `twoQubitExample_qfim`, `twoQubitExample_qfim_swap_counterexample`, `twoQubitLMCCVec_orthonormal`, `twoQubitExample_lmcc_optimal_at_zero`, `twoQubitExample_not_globally_optimal` | Proved (see Notes) |
| Observation S1 (`main.tex:791-795`) | `Papers.arxiv_2601_21801.MetrologyModel.exists_central_pair_of_outcomeQFIM_ne_zero` | Proved |
| Lemma S1 (`main.tex:843-846`) | `Papers.arxiv_2601_21801.MetrologyModel.linearIndependent_sld_of_nonsingular_qfim` | Proved |
| Lemma S2 (`main.tex:856-859`) | `Papers.arxiv_2601_21801.MetrologyModel.qfim_diag_pos_of_nonsingular` | Proved |
| Lemma S3 (`main.tex:872-876`) | `Papers.arxiv_2601_21801.MetrologyModel.exists_sld_mulVec_ne_zero_of_nonsingular` | Proved |
| Theorem S1 (Vanishing `M` condition, `main.tex:893-909`) | `Papers.arxiv_2601_21801.MetrologyModel.vanishing_m_condition` | Proved |
| Theorem S2 (`main.tex:934-939`) | `Papers.arxiv_2601_21801.MetrologyModel.linearIndependent_mAntiHerm_of_linearIndependent_kernel_derivs` | Proved |
| Theorem S3 (`main.tex:971-975`) | `Papers.arxiv_2601_21801.MetrologyModel.not_linearIndependent_mAntiHerm_of_sldSK_eq_zero` | Proved |
| Theorem S4 (Global saturability criterion, `main.tex:999-1010`) | `Papers.arxiv_2601_21801.MetrologyModel.global_saturability_criterion`, `projective_saturability_criterion` | Proved |
| Lemma S4 (`main.tex:1045-1054`) | `Papers.arxiv_2601_21801.rank_one_generalized_structure` | Proved |
| Observation S2 (`main.tex:1080-1089`) | `Papers.arxiv_2601_21801.kernel_eq_span_iff_degenerate_in_span` | Proved |
| Observation S3 (`main.tex:1101-1112`) | `Papers.arxiv_2601_21801.mem_span_iff_orthogonal_complement_constraints` | Proved |

## Formalization Notes

The following mathematical discrepancies were identified while formalizing `main.tex` (`arXiv:2601.21801v1`):

1. **Theorem 3 (`thm:suff-ineq` / `thm:sufficiency`, Eq. (13), `main.tex:377-388`, `arXiv:2601.21801v1`) and Observation 3 (Asymptotic sufficiency of PCC, `main.tex:400-411`, `arXiv:2601.21801v1`) do not hold as stated.**
   Both sufficiency claims are refuted unconditionally under standard Lean axioms under all standing hypotheses (strictly positive pairwise distinct eigenvalues, canonical SLDs `L_i^{kk} = 0`, explicit smooth spectral derivatives realizing `(L_i ρ + ρ L_i) / 2 = ∂_i ρ`, non-singular QFIM, and exact partial commutativity condition). Specifically, zero-padding any `MetrologyModel d₀ r s` into `ℂ^d` (`d ≥ d₀`) preserves `qfim`, `SatisfiesPCC`, `IsCanonicalSLD`, `HasSpectralDerivatives`, `dim_ℝ 𝒱`, and non-saturability (`Papers.arxiv_2601_21801.MetrologyModel.not_saturable_zeroPad_of_not_saturable`), while increasing `n = d² - dim_ℝ 𝒱 - 1` quadratically in `d`. Starting from the explicit rank-`3`, `2`-parameter model `counterexampleBase` in `d₀ = 4` (distinct positive eigenvalues `(1/2, 1/3, 1/6)`, canonical real symmetric SLDs with `det F^Q = 14 ≠ 0`, exact PCC, `dim_ℝ 𝒱 = 15`, and no nonzero optimal outcome vector), zero-padding yields for every dimension `d ≥ 7` a model `counterexampleModel d` satisfying all standing hypotheses and Theorem 3's inequality (`n = d² - 16 ≥ max_{1 ≤ μ ≤ d-2} (2μ(d + 1/2 - μ) + (d - 2))`), yet `¬ IsQCRBSaturable`: Theorem 3 is refuted for every `d ≥ 7` by `Papers.arxiv_2601_21801.disproof_theorem_sufficiency` and in negated universal form by `Papers.arxiv_2601_21801.not_theorem_sufficiency`, and Observation 3 is refuted for arbitrarily large dimension `d ≥ D₀` (fixed rank `r = 3` and parameter count `s = 2`, with `n = d² - 16`) by `Papers.arxiv_2601_21801.disproof_observation_asymptotic_sufficiency`. In the paper's schematic proof (`main.tex:548-560, 1185-1192`), for forcing a `k`-fold degenerate eigenvalue `1` (`k = d - μ - 1`) in the traceless `m × m` complement block (`m = d - μ = k + 1`), Step (ii) counts `k = d - μ - 1` real constraints whereas the true codimension is `(m² - 1) - 2(m - 1) = (m - 1)² = k² = (d - μ - 1)²` (on a fixed `k`-dimensional subspace, `k² - 1` real constraints force a scalar multiple of the identity, plus `1` constraint fixing that scalar to `1`), and Step (i) omits off-diagonal couplings within the `μ`-dimensional kernel; in addition, the proof assumes generic positioning of `𝒱_⊥` rather than covering arbitrary subspaces of dimension `n + 1`. Joint non-vacuity of all standing hypotheses together with Theorem 3's dimension bound and projective saturability is witnessed by `Papers.arxiv_2601_21801.nonvacuity_standing_hypotheses_and_thm3_bound`. Downstream results not formalized: None—no other compiled theorem, lemma, observation, or application in `main.tex` depends on Theorem 3 or Observation 3 (the quasi-pure state analysis relies only on Theorem 1).

2. **Reciprocal ratio in Eq. (2) (`main.tex:136`).**
   Eq. (2) prints `⟨π_ω | ψ_{aλ}⟩ = ξ_{ω,i} ⟨π_ω | L_i | ψ_{aλ}⟩` rather than the forward relation `⟨π_ω | L_i | ψ_{aλ}⟩ = ξ_{ω,i} ⟨π_ω | ψ_{aλ}⟩` used in the Supplemental Material proof (Eq. (S10), `main.tex:742`). Whenever an optimal regular outcome satisfies `⟨π_ω | L_i | ψ_{aλ}⟩ = 0` for all `a` while `p(ω) > 0`, no real `ξ` satisfies the printed reciprocal form. We formalize the exact equivalence using the forward relation (`Papers.arxiv_2601_21801.MetrologyModel.outcomeCFIM_eq_outcomeQFIM_iff`) and include a concrete counterexample to the printed reciprocal form (`Papers.arxiv_2601_21801.eq_opt_reg_reciprocal_counterexample`).

3. **Sign convention in Eq. (7) (`main.tex:261,264`).**
   In the text, `M_{i,ab} = [L_i, P_{ab}]` and `M_{i,ab}^{(α)} = [σ_{ab}^{(α)}, L_i]` carry opposite commutator orders, so `M_{i,ab} = -(1/2)(M_{i,ab}^{(x)} + i M_{i,ab}^{(y)})` rather than `+(1/2)`. This sign convention leaves `𝒱`, `𝒱_⊥`, and all hollowization criteria unchanged (`Papers.arxiv_2601_21801.MetrologyModel.mAntiHerm_sym`, `mAntiHerm_antisym`, `mAntiHerm_diag`).

4. **Prefactor in the quasi-pure `W_{ij,ab}` formula (`main.tex:583`).**
   For the pure-state SLD `L_{i,a} = 2(|D_i φ_a⟩⟨φ_a| + |φ_a⟩⟨D_i φ_a|)` (`main.tex:573`), the product `L_{i,a} |φ_a⟩⟨φ_b| L_{j,b}` carries prefactor `2 · 2 = 4`, giving `W_{ij,ab} = 4(|D_i φ_a⟩⟨D_j φ_b| - |D_j φ_a⟩⟨D_i φ_b|) ⊗ |a⟩⟨b|` (`Papers.arxiv_2601_21801.QuasiPureModel.wOp_eq_kron`), whereas `main.tex:583` prints a factor of `2`. Since the hollowization equations are homogeneous, this scalar factor does not affect any saturation result.

5. **Diagonal entry swap in the two-qubit QFIM (`main.tex:633-635`).**
   With `H₁ = σ_z^{(1)} ⊗ σ_z^{(2)}` and `H₂ = σ_x^{(1)} ⊗ σ_x^{(2)}` acting on `|0, +⟩` and `|1, φ⟩ = cos(θ/2)|10⟩ + sin(θ/2)|11⟩`, the expectation `⟨1, φ | H₁ | 1, φ⟩ = -cos θ` reduces the `λ₁` variance to `sin² θ` while `⟨H₂⟩ = 0` on both branches, yielding `F^Q = diag(4q + 4(1 - q) sin² θ, 4)` (`Papers.arxiv_2601_21801.twoQubitExample_qfim`). The manuscript prints the two diagonal entries swapped (`diag(4, 4q + 4(1 - q) sin² θ)`), witnessed at `q = 1/2, θ = 0, λ = 0` by `Papers.arxiv_2601_21801.twoQubitExample_qfim_swap_counterexample`.

6. **Local (`λ = 0`) vs. global optimality of the explicit LMCC basis (`main.tex:663-665`).**
   The explicit parameter-independent LMCC projective basis `{|e_ν^{(a)}⟩ ⊗ |a⟩}` (`main.tex:642-654`) is indeed orthonormal and saturates the QCRB at `λ = (0, 0)` for all `q ∈ (0, 1)` and `θ ∈ ℝ` (`Papers.arxiv_2601_21801.twoQubitExample_lmcc_optimal_at_zero`). However, because `H₁` and `H₂` rotate the relative phases of `|φ_a(λ)⟩` away from `λ = 0`, the fixed `λ = 0` basis does not saturate the QCRB globally for all `λ`: at `q = 1/2, θ = π/3, λ = (π/4, 0)`, the outcome `|e_1^{(1)}⟩ ⊗ |1⟩` satisfies `⟨e_1^{(1)} | M_{1,11} | e_1^{(1)}⟩ = i / 4 ≠ 0` (`Papers.arxiv_2601_21801.twoQubitExample_not_globally_optimal`).

## Upstream Libraries Reused

- **Cslib / CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.posSemidef_pureState`, `Cslib.Quantum.trace_pureState`, `Cslib.Quantum.POVM` (`CslibFrontier.Foundations.Quantum.DensityMatrix`, `CslibFrontier.Foundations.Quantum.POVM`).
- **TauCeti**: `selfAdjoint.submodule ℝ`, `selfAdjoint.inner_eq_re_trace_mul`, `TauCeti.finrank_hermitianMatrix` (`TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic`).
- **Mathlib**: Spectral theorem for Hermitian matrices (`Mathlib.Analysis.Matrix.Spectrum`), matrix positive semidefiniteness (`Mathlib.Analysis.Matrix.PosDef`), `EuclideanSpace` & orthonormal bases (`Mathlib.Analysis.InnerProductSpace.PiL2`, `OrthonormalBasis`), convexity (`Mathlib.Analysis.Convex.Hull`), and linear algebra/rank theory.
