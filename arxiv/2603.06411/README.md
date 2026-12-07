# Exponential stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov function (`arXiv:2603.06411v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Amaury Hayat and Nathan Lichtlé, *"Exponential stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov function"*, `arXiv:2603.06411v1` (published in *IEEE Transactions on Automatic Control*, DOI `10.1109/TAC.2025.3644127`).

## Scope

- **Version formalized**: `arXiv:2603.06411v1` (submitted `2026-03-06`, updated `2026-03-09`; latest version `v1`).
- **Compiled source coverage**: Covers all mathematical definitions, propositions, lemmas, appendices, and the main exponential stability theorem from `main_arxiv.tex`:
  - Section 2 & Appendix C: Steady-state existence, uniqueness, monotonicity `V*_x ≥ 0`, and `O(μ)` asymptotic bounds (`Proposition 2.1`, `Lemma C.1`, Equations `(6)–(8)`).
  - Section 3 & Appendices A–B: Diagonal structure of the quadratic Lyapunov weight `Q(x)` (`Proposition 3.1`), energy identity along classical states (`Appendix B`), and exponential `L²`-stability (`Definition 3.1`, `Theorem 3.1`).
  - Section 4 & Appendix D: Uniform `L²` equivalence and strict dissipation of the quadratic Lyapunov functional (`Proposition 4.1`), interior Schur-complement matrix negativity (`Proposition 4.2`), boundary quadratic form non-positivity (`Proposition 4.3`), and `C₀`-semigroup generation via the Lumer–Phillips theorem (`Appendix D`).
- **Discrepancy documented in `## Formalization Notes`**: The unguarded `y₀ = c_y` boundary and uniform interior margin `c_y + η ≤ y₀` required in Lemma C.1 when `μ*` is quantified before `(y₀, z₀)` are documented with machine-checked counterexamples and a non-vacuity witness in `## Formalization Notes`.

## Implementation Notes

- **Classical core and `L²`-graph closure in Appendix D**: On `(0, L)` with `μ > 0` and `V* > 0`, distributional membership `𝒜(h, v) ∈ L²((0, L); ℝ²)` for `(h, v) ∈ L²((0, L); ℝ²)` forces `v_{xx} ∈ L²(0, L)` and `h_x ∈ L²(0, L)`, i.e., `(h, v) ∈ H¹(0, L) × H²(0, L)`, so pointwise boundary traces in Equation `(70)` are well-defined. In Lean 4 (`Operator.lean`, `Resolvent.lean`, `Stability.lean`), we formalize this generator cleanly without constructing 1D Sobolev trace spaces by defining `linSpatialOperator` on the classical `C²([0, L])` core `IsClassicalDomainState`, proving classical solvability of `((1 + γ / 2) Id - 𝒜) u = f` for smooth compactly supported forcing `f ∈ C_c^∞((0, L); ℝ²)` to obtain dense range in `L²((0, L); ℝ²)`, and passing to the `L²`-graph closure `𝒜.closure` to apply the Lumer–Phillips theorem (`isMDissipative_closure_of_dissipative_denseRange` and `linearized_viscous_saintVenant_exponentially_stable`).

## Module Map

| Paper Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2–3, Eqs. `(1)–(5)`, `(9)–(18)`, Def. 3.1 | `Papers.arxiv_2603_06411.System` | `IsSteadyState`, `IsSubcritical`, `HasSteadyStateThreshold`, `SatisfiesBCConstraints`, `lyapWeightQ`, `lyapFunctional`, `L2StateSpace`, `linDifferentialExpr`, `IsExponentiallyStable` |
| Appendix C, Lemma C.1 | `Papers.arxiv_2603_06411.SteadyStateODE` | `invariantDomain`, `steadyStateODE_boundary_counterexample`, `steadyStateODE_lemmaC1_counterexample`, `steadyStateODE_strict_margin_counterexample`, `steadyStateODE_existence_and_bounds`, `steadyStateODE_lemmaC1_repaired_witness` |
| Section 2 & Appendix C, Eqs. `(6)–(8)` | `Papers.arxiv_2603_06411.SteadyStateBounds` | Asymptotic `O(μ)` estimates for `V* - V₀`, `V*_x`, and `V*_{xx}` |
| Section 2, Proposition 2.1 | `Papers.arxiv_2603_06411.SteadyState` | `exists_unique_steadyState` |
| Section 3 & Appendices A–B, Proposition 3.1 | `Papers.arxiv_2603_06411.Diagonality` | `lyapunov_energy_identity`, `lyapunov_weight_must_be_diagonal` |
| Section 4, Proposition 4.1 `(1)` | `Papers.arxiv_2603_06411.LyapunovNorm` | `lyapWeightQ_bounds`, `lyapFunctional_l2_equiv`, `lyapFunctional_lp_equiv` |
| Appendix D `(i)` | `Papers.arxiv_2603_06411.Operator` | `linSpatialOperator`, `linSpatialOperator_congr_eqOn`, `linSpatialOperator_domain_dense` |
| Section 4, Proposition 4.3 | `Papers.arxiv_2603_06411.BoundaryEstimate` | `lyapBoundaryTerm_nonpos`, `exists_steadyState_lyapBoundaryTerm_nonpos` |
| Section 4, Proposition 4.2 | `Papers.arxiv_2603_06411.InteriorMatrix`, `InteriorEstimate` | `interiorMatrixD`, `interiorMatrixPhi`, `interior_matrix_negDef`, `lyapIntegralTerm_nonpos` |
| Appendix D `(iii)` | `Papers.arxiv_2603_06411.Resolvent` | `exists_classical_resolvent_of_contDiff`, `denseRange_subScalar_linSpatialOperator` |
| Section 4, Proposition 4.1 | `Papers.arxiv_2603_06411.LyapunovDissipation` | `lyapFunctional_deriv_le` |
| Section 3 & Appendix D, Theorem 3.1 | `Papers.arxiv_2603_06411.Stability` | `equivSqrtQ`, `isMDissipative_closure_of_dissipative_denseRange`, `linSpatialOperator_closure_expStable_of_dissipation`, `linearized_viscous_saintVenant_exponentially_stable` |

## Formalization Notes

The notes below record a boundary and quantifier-margin discrepancy identified in Appendix C of the compiled LaTeX source (`main_arxiv.tex`, version `arXiv:2603.06411v1`), together with machine-checked counterexamples and the sharp formulation proved in Lean 4.

---

### 1. Boundary `y₀ = c_y` and Uniform Interior Margin in Lemma C.1

- **Source location**: `main_arxiv.tex`, lines `876–893` (`\begin{lem}\label{lem:appendix}`).
- **Source statement**: For `Q₀ > 0`, `ε > 0`, `c_y > 0`, and `C_z > 0`, Lemma C.1 defines
  $$\Omega(\varepsilon) := \Big\{(y, z) \in (0, +\infty) \times \mathbb{R} \;\Big|\; \frac{g Q_0}{y^2} - y > \varepsilon,\; y \ge c_y,\; |z| \le C_z\Big\}$$
  and asserts that there exists `μ* > 0` such that for any `μ ∈ (0, μ*)` and *any* initial data `(y₀, z₀) ∈ Ω(2ε)`, there exists a unique solution `(y, z) ∈ C¹([0, L]; Ω(ε))` to the reduced steady-state ODE system `(y_x, μ z_x) = (z, …)` on `[0, L]`.
- **Note**:
  1. Because the lower bound `y ≥ c_y` in `Ω(2ε)` is closed, any boundary point `(c_y, z₀)` with `z₀ < 0`, `|z₀| ≤ C_z`, and `g Q₀ / c_y² - c_y > 2ε` belongs to `Ω(2ε)`, whereas any `C¹` trajectory with `y(0) = c_y` and `y'(0) = z(0) = z₀ < 0` satisfies `y(x) < c_y` for all sufficiently small `x > 0` and immediately leaves `Ω(ε)`.
  2. Moreover, because `∃ μ* > 0` is quantified *before* `(y₀, z₀)`, merely replacing `y₀ ≥ c_y` by the strict inequality `y₀ > c_y` without fixing a positive margin `η > 0` prior to `μ*` also fails: for any fixed `μ > 0`, on `Ω(ε)` the derivative `z_x` is bounded above by `2 / μ + 9` (for the normalized parameters below), so taking `z₀ = -1` and `y₀ = c_y + δ` sufficiently close to `c_y` forces `y` below `c_y` within `[0, L]`.
- **Machine-checked counterexamples**: In `Papers/arxiv_2603_06411/SteadyStateODE.lean` (at `g = 1`, `Q₀ = 1`, `c_y = 1/2`, `C_z = 2`, `ε = 1`, where `g Q₀ / (1/2)² - 1/2 = 7/2 > 2 = 2ε`):
  - `steadyStateODE_lemmaC1_counterexample` (specializing `steadyStateODE_boundary_counterexample`) proves `(1/2, -1) ∈ Ω(2ε)` while no `C¹` trajectory `(y, z)` on `[0, L]` (`L > 0`) with `(y(0), z(0)) = (1/2, -1)` and `y' = z` stays in `Ω(ε)`.
  - `steadyStateODE_strict_margin_counterexample` proves that for every `L > 0`, `κ > 0`, and `μ > 0`, there exists `y₀ > 1/2` with `(y₀, -1) ∈ Ω(2ε)` for which no `C¹` solution `(y, z)` of the ODE on `[0, L]` stays in `Ω(ε)`.
- **Resolution in Lean 4**: `invariantDomain` (`Papers/arxiv_2603_06411/SteadyStateODE.lean`) preserves the exact source set `Ω(ε)` (`y ≥ c_y`), while `steadyStateODE_existence_and_bounds` adds the uniform interior margin hypothesis `c_y + η ≤ y₀` (`η > 0` fixed prior to `μ*`), instantiated at `(y₀, z₀) = (3/5, -1)` with `η = 1/10` in `steadyStateODE_lemmaC1_repaired_witness`. In Proposition 2.1 (`exists_unique_steadyState` in `Papers/arxiv_2603_06411/SteadyState.lean`), the lemma is applied with `c_y = V₀ / 4`, `η = V₀ / 4`, `y₀ = V₀`, and `z₀ = 0`, satisfying `c_y + η = V₀ / 2 ≤ V₀`.

## Source & Attribution

- **Title**: Exponential stability of the linearized viscous Saint-Venant equations using a quadratic Lyapunov function
- **Authors**: Amaury Hayat, Nathan Lichtlé
- **Preprint & DOI**: `arXiv:2603.06411v1` (<https://arxiv.org/abs/2603.06411>), DOI `10.1109/TAC.2025.3644127` (<https://doi.org/10.1109/TAC.2025.3644127>)
- **Copyright**: Original paper copyright © 2026 the author(s).
- **License**: Distributed under the Creative Commons Attribution 4.0 International License (CC BY 4.0): <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties as set forth in Section 5 of the license.
- **Modifications & Non-Endorsement**: This Lean 4 formalization adapts and translates the mathematical definitions, theorem statements, and proofs from the source archive into Lean 4. No endorsement by the original authors is implied.
