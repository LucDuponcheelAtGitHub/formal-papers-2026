# Gauss curvature solitons on invariant surfaces in the homogeneous space Sol

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gauss curvature solitons on invariant surfaces in the homogeneous space Sol*
- **Author(s)**: Rafael Belli, Rafael López
- **Copyright**: Copyright © 2026 Rafael Belli, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.17097v1 (`arXiv:2605.17097v1`); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, theorems, corollaries, remarks, and tables of Belli–López (`arXiv:2605.17097v1`, source file `gauss-flow-sol-for-arxiv.tex`) on the canonical homogeneous Riemannian 3-manifold `TauCeti.Sol` (`e^{2z} dx² + e^{-2z} dy² + dz²`). All declarations live inside `namespace Papers.arxiv_2605_17097` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `TauCeti.Sol`, `Real.lambertW`, `Real.lambertWLower`, and `Real.cauchyExpIntegral`.

Three mathematical errata were identified in the source preprint (the last sentence of Theorem 5.7, the second sentence of Theorem 6.4(2), and an intermediate inequality in the proof of Theorem 5.5(4)); see [Formalization Notes](#formalization-notes). For each affected statement, the main modules prove the sharp repaired theorem, and `Errata.lean` provides explicit compiling counterexamples on `TauCeti.Sol`. Numerical illustrations in Figures 1–5 are schematic phase portraits and curve plots illustrating the theorems rather than separate formal claims; all mathematical properties depicted in the figures (equilibria, Jacobians, finite-length vertical tangency, and entire graphs) are proved analytically.

## Module Map

| Module | Paper Section | Key Results |
| --- | --- | --- |
| `Papers.arxiv_2605_17097.SolGeometry` | Sec. 2 | Orthonormal left-invariant frame `{E₁, E₂, E₃}`, Levi-Civita connection (Eq. (3)), sectional curvatures, Killing fields `F₁, F₂, F₃`, `axisSwap` symmetry, `Fᵢ`-invariant surfaces, first/second fundamental forms, extrinsic & intrinsic Gauss curvatures |
| `Papers.arxiv_2605_17097.InvariantCurvature` | Sec. 2–3 | Propositions 2.2 & 2.4, Corollaries 2.3 & 2.5, Remark 2.6, Proposition 3.2 (soliton equation), Lemma 3.3, Theorem 3.4, Table 1 coordinate-plane examples |
| `Papers.arxiv_2605_17097.F3InvariantSolitons` | Sec. 4 | Theorems 4.1 & 4.2, Corollary 4.3 (`F₃`-invariant `F₁`- and `F₂`-solitons) |
| `Papers.arxiv_2605_17097.F1InvariantF2Extrinsic` | Sec. 5 (extrinsic) | Proposition 5.1, Theorems 5.2 & 5.3, Theorem 5.4 (global graph & Lambert `W` integral), dynamical system (22), Theorem 5.5 (including maximal-solution existence and slope-`1` asymptote), Remark 5.6 |
| `Papers.arxiv_2605_17097.F1InvariantF2Intrinsic` | Sec. 5 (intrinsic) | Theorem 5.7 (height ODE, horizontal-plane uniqueness, `Ei` representation via `Real.cauchyExpIntegral`, sharp `C ≤ 1` global existence criterion and asymptotics) |
| `Papers.arxiv_2605_17097.F1InvariantF3Linear` | Sec. 6 (linear & planes) | Proposition 6.1, Theorems 6.2 & 6.3, Table 2 (`F₃` rows), Theorem 6.4 (with sharp repair of part (2)) |
| `Papers.arxiv_2605_17097.F1InvariantF3Phase` | Sec. 6 (phase portraits) | Systems (29)–(32), equilibria & Jacobians (`P₁, P₂, Q₁, Q₂`), non-geometricity of `Q₁, Q₂`, global ODE existence for (32), Theorem 6.5(1)–(3) (finite-length non-extendable vertical tangency and entire graph over the `y`-axis) |
| `Papers.arxiv_2605_17097.Errata` | Errata | Explicit counterexamples on `TauCeti.Sol` for the three errata in [Formalization Notes](#formalization-notes) |

## Formalization Notes

Source checked: Rafael Belli and Rafael López, *"Gauss curvature solitons on invariant surfaces in the homogeneous space Sol"*, `arXiv:2605.17097v1` (`gauss-flow-sol-for-arxiv.tex`).

### 1. Theorem 5.7 (Section 5, last sentence)

- **Location**: Section 5, Theorem 5.7, last sentence (`gauss-flow-sol-for-arxiv.tex`, line 681).
- **Statement in source**: For any non-horizontal `F₁`-invariant intrinsic `F₂`-soliton with implicit height relation `s = e^{-C} Ei(z + C) + A`, *"a branch of `γ` is asymptotic to a horizontal line at finite height `z = -C` and the height of the other branch goes to `+∞`."*
- **Issue**: This asymptotic description requires both `z > -C` and `C ≤ 1` (the latter is derived inside the proof of Theorem 5.7, line 713, as the condition `e^{C - 1} ≤ 1` for `|z'| = |(z + C) e^{-z}| ≤ 1` on `(-C, +∞)`, but is omitted from the theorem statement). Without these two hypotheses, a non-horizontal maximal generating curve can remain bounded above and terminate at a vertical tangency in finite arc length:
  1. **Negative branch `z < -C`** (`C = 0`, `A = 0`): On `z ∈ (-W₀(1), 0)`, `z' = z e^{-z} ∈ (-1, 0)` and `s = Ei(z)` maps `(-W₀(1), 0)` bijectively onto `(-∞, s₀)` where `s₀ = Ei(-W₀(1))`. The resulting maximal soliton has `z(s) → 0` as `s → -∞` and reaches a non-extendable vertical tangency `θ → -π/2` at finite arc length `s₀` with finite height `z(s) → -W₀(1) < 0`. Formalized in `Papers.arxiv_2605_17097.erratum_thm57_negative_branch` (`Errata.lean`).
  2. **Parameter `C > 1`** (`C = 2`, `A = 0`): On `z ∈ (-2, z_max)` where `z_max ∈ (-2, -1)` is the unique solution of `(z + 2) e^{-z} = 1` in `(-2, -1)`, `s = e^{-2} Ei(z + 2)` maps `(-2, z_max)` bijectively onto `(-∞, s_max)`. The resulting maximal soliton is asymptotic to `z = -2` as `s → -∞`, remains strictly below `z_max < -1`, and reaches a non-extendable vertical tangency `θ → π/2` at finite arc length `s_max`. Formalized in `Papers.arxiv_2605_17097.erratum_thm57_C_gt_one` (`Errata.lean`).
- **Sharp repair**: If the generating curve is globally defined on `ℝ` (equivalently, satisfies `z(s) > -C` and `C ≤ 1`, with smooth global solutions on `ℝ` for every `C ≤ 1`), then `z(s) → -C` as `s → -∞`, `z(s) → +∞` as `s → +∞`, and `z'(s) → 0` as `s → +∞`. Formalized in `thm_f1_inv_f2_intrinsic_global_criterion`, `thm_f1_inv_f2_intrinsic_global_existence`, and `thm_f1_inv_f2_intrinsic_global_asymptotics` (`F1InvariantF2Intrinsic.lean`).

### 2. Theorem 6.4(2) (Section 6, second sentence)

- **Location**: Section 6, Theorem 6.4, part (2), second sentence and its proof (`gauss-flow-sol-for-arxiv.tex`, lines 839 and 847–849).
- **Statement in source**: *"The plane `y = 0` is the unique solution generated by a vertical line. Any other generating curve is a graph over the `y`-axis."*
- **Issue**: The proof deduces from `θ(0) = ±π/2` that `y(0) = 0` and then invokes ODE uniqueness for the system (8)–(27) to conclude `γ` must be the vertical line `y = 0`. However, Eq. (27) (`θ' cos θ = y sin θ e^{-z} - cos θ - cos² θ`) is singular when `cos θ = 0`, so uniqueness fails at `(y, z, θ) = (0, z₀, ±π/2)`. Indeed, introducing `r = θ - π/2` and `u = y e^{-z} = r w(r)` yields the regular integral equation `w(r) = ∫₀¹ F(r ξ, w(r ξ)) dξ` with `F(r, w) = (sin r + r w cos r) / (1 - sin r + (r / sin r) w cos r)`, which is a `9/100`-contraction on `C([-1/10, 1/10], ℝ)` with `‖w‖_∞ ≤ 1/2`. Its fixed point produces a smooth non-vertical `F₁`-invariant extrinsic `F₃`-soliton on `(-δ, δ)` with `y(0) = 0`, `z(0) = 0`, `θ(0) = π/2`, `θ'(0) = -1`, and `y(s) > 0` for all `s ∈ (-δ, δ) \ {0}`; by the intermediate value theorem there exist `s₁ < 0 < s₂` with `y(s₁) = y(s₂)` and `z(s₁) < z(s₂)`, so the generating curve is neither the vertical line `y = 0` nor a graph over the `y`-axis. Formalized in `Papers.arxiv_2605_17097.erratum_thm64_non_graph_extrinsic_f3_soliton` (`Errata.lean`).
- **Sharp repair**: The plane `y = 0` is the unique solution generated by a vertical line; any point of vertical tangency (`cos θ(s) = 0`) must occur at `y(s) = 0`; and any generating curve on a connected open interval that avoids `y = 0` (or avoids vertical tangencies) is strictly monotonic in `y`, hence a graph over the `y`-axis. Formalized in `thm_f1_inv_f3_soliton_unique_vertical_line`, `thm_f1_inv_f3_soliton_vertical_tangency_eq_zero`, `thm_f1_inv_f3_soliton_graph_of_cos_ne_zero`, `thm_f1_inv_f3_soliton_graph_of_y_ne_zero`, and `thm_f1_inv_f3_soliton_horiz_and_vert` (`F1InvariantF3Linear.lean`).

### 3. Theorem 5.5(4) (Section 5, intermediate inequality in proof)

- **Location**: Section 5, proof of Theorem 5.5, part (4) (`gauss-flow-sol-for-arxiv.tex`, line 633).
- **Statement in source**: For `s < 0` and `w(s) = e^{-z(s)}`, *"Since `0 < v ≤ 1`, then the second equation of (22) yields `w'/w ≥ -1`. Thus `w(s) ≥ w(0) e^{-s}`."*
- **Issue**: Integrating `w'/w ≥ -1` over `[s, 0]` (`s < 0`) gives `log w(0) - log w(s) ≥ s`, which implies the opposite bound `w(s) ≤ w(0) e^{-s}`. Because `cos θ(τ) ≠ 0` gives `v(τ) = sin θ(τ) < 1` everywhere, the strict reversed inequality `w(s) < w(0) e^{-s}` holds for every `s < 0` on every `F₁`-invariant extrinsic `F₂`-soliton defined on `(-∞, 0]` (and maximal such solitons exist for all initial data). Formalized in `Papers.arxiv_2605_17097.erratum_thm55_proof_step_w_bound` (`Errata.lean`).
- **Repair**: The statement of Theorem 5.5(4) (`z(s) → -∞`, `v(s) w(s) → 1`, and asymptotic straight line of slope `1` as `s → -∞`) is true as stated and is proved without the reversed bound in `thm_f1_inv_f2_extrinsic_horizontal_tangent` (`F1InvariantF2Extrinsic.lean`) by first establishing `0 < 1 - v(s) w(s) ≤ e^{w(0) s} → 0` using `w(τ) ≥ w(0)` for `τ ≤ 0`, which gives `w'(s) = -v(s) w(s) ≤ -1/2` for large `-s` and hence linear divergence `w(s) → +∞` (`z(s) → -∞`).
