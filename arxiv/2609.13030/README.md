# Equal-Phase Monotonicity for Weighted Jacobi–Radau Functions and Jacobi Lebesgue Constants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Castillo and P.-C. Hang, *Equal-Phase Monotonicity for Weighted
Jacobi–Radau Functions and Jacobi Lebesgue Constants* (`arXiv:2609.13030`).

## Scope

This formalization covers all definitions, algebraic and differential identities, endpoint Taylor
expansions, Prüfer phase and amplitude constructions, continuous equal-phase comparison (`β ≥ -1/3`),
small-phase sharpness (`-1 < β < -1/3`), endpoint and global Jacobi Lebesgue constant monotonicity
(`-1/3 ≤ β ≤ 0` and `-1/3 ≤ γ ≤ 0`), the Qu–Wong Legendre Lebesgue constant monotonicity corollary,
and the structural `α = 0` obstruction analysis from Sections 1–6 of `arXiv:2609.13030`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including Koornwinder's positive product formula and probability-measure kernel for
Jacobi polynomials (`-1/2 ≤ β ≤ 0`), which are established in
`PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct`.

## Source & Attribution

- **Title**: *Equal-Phase Monotonicity for Weighted Jacobi–Radau Functions and Jacobi Lebesgue Constants*
- **Author(s)**: K. Castillo, P.-C. Hang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: <https://arxiv.org/abs/2609.13030> (`arXiv:2609.13030v1`); arXiv math.CA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion
  [Formalization Notes](#formalization-notes) section are an AI-generated mathematical
  formalization adapted from the source preprint (`JacobiLebesgue.tex`, `arXiv:2609.13030v1`). No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2609_13030.lean`: Root export module importing all paper formalization leaves.
- `Papers/arxiv_2609_13030/Defs.lean`: Jacobi kernel `K_n^{(α,β)}`, Lebesgue function
  `λ_n^{(α,β)}`, Lebesgue constant `Λ_n^{(α,β)}`, weighted Jacobi–Radau function `Q_m^{(β)}`,
  frequency `ω_m`, damping `H_β`, angular lift `Y_m`, endpoint constants, and second-order ODEs.
- `Papers/arxiv_2609_13030/Radau.lean`: Angular ODE for `Y_m(θ) = Q_m^{(β)}(cos θ)` and fourth- /
  third-order Taylor expansions at `θ = 0` and `θ = π`.
- `Papers/arxiv_2609_13030/PruferPhase.lean`: Prüfer amplitude `r_m(θ)` and phase `ϕ_m(θ)`, strict
  monotonicity of `ϕ_m` on `(0, π)` for `β ≥ -1/3` (Lemma 3.1), exact phase range `[0, S_m]` with
  `S_m = (m - 1/2)π` (Lemma 3.2), and inverse phase `Θ_m(s)`.
- `Papers/arxiv_2609_13030/RadauExtrema.lean`: Interior relative extrema `ξ_{k,m}^{(β)}`, complete
  critical-point characterization of `(Q_m^{(β)})'` on `(-1, 1)`, right-to-left identification with
  `Polynomial.jacobiZero 1 β (m - 1)`, and strict local maximality of `|Q_m^{(β)}|` at each
  `ξ_{k,m}^{(β)}` (Lemma 3.2).
- `Papers/arxiv_2609_13030/EqualPhase.lean`: Strict phase ordering `ϕ_m(θ) < ϕ_{m+1}(θ)` and
  `Θ_{m+1}(s) < Θ_m(s)` (Lemma 4.1), normalized damping `q_m(s)`, phase speed factor `D_m(s)`, and
  small-phase Taylor expansions of `ϕ_m(θ)` at `θ = 0`.
- `Papers/arxiv_2609_13030/EqualPhaseComparison.lean`: Local ordering `q_{m+1}(s) < q_m(s)` near
  `s = 0` (Lemma 4.2), global ordering on `(0, S_m)` (Lemma 4.3), continuous equal-phase comparison
  `Θ_{m+1}(s) < Θ_m(s)` and `R_{m+1}(s) > R_m(s)` on `(0, S_m]` (Theorem 4.4), and ordering at
  relative extrema (Corollary 4.5).
- `Papers/arxiv_2609_13030/EqualPhaseSharpness.lean`: Small-phase asymptotic expansion and ordering
  reversal `R_{m+1}(s) < R_m(s)` for `-1 < β < -1/3` (Proposition 4.6).
- `Papers/arxiv_2609_13030/Lebesgue.lean`: Total-variation formula for endpoint Lebesgue constants
  `ℓ_n^{(β)}` (Lemma 5.1), endpoint maximality `Λ_n^{(0,β)} = ℓ_n^{(β)}` on `-1/2 ≤ β ≤ 0`
  (Proposition 5.3) via Koornwinder's Jacobi product kernel, parameter reflection symmetry
  `Λ_n^{(γ,0)} = Λ_n^{(0,γ)}`, Legendre total variation, and the `α = 0` differential-equation
  obstruction for cumulative endpoint kernels.
- `Papers/arxiv_2609_13030/LebesgueMonotonicity.lean`: Strict monotonicity of `ℓ_n^{(β)}` for
  `β ≥ -1/3` (Theorem 5.2), strict monotonicity of `Λ_n^{(0,β)}` and `Λ_n^{(γ,0)}` on `[-1/3, 0]`
  (Theorem 5.4), and Corollary 5.5 (Qu–Wong) for Legendre Lebesgue constants (Section 5).

## Formalization Fidelity Summary

| Source result (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1–2 definitions & identities (`JacobiLebesgue.tex:93-496`) | `jacobiKernel`, `jacobiLebesgueFn`, `jacobiLebesgueConst`, `jacobiRadau`, `radauFreq`, `radauDamping`, `radauAngular`, `jacobiRadau_ode`, `radauAngular_ode`, `isBigO_radauAngular_zero`, `isBigO_radauAngular_pi_sub` | Exact parameter domains `α, β > -1` and `m ≥ 1` (`1 ≤ m`) with `x ∈ (-1, 1)` or `θ ∈ (0, π)`. | Reproducing kernel, Lebesgue function/constant, weighted Jacobi–Radau function, endpoint values, second-order ODEs, and endpoint Taylor expansions match verbatim. | Canonical `Polynomial.jacobiPoly`, `Polynomial.jacobiWeight`, `Real.rpow`, `Asymptotics.IsBigO`. | `#check @decl` and bare `#check (decl)` verified; `rpow` guarded on `(-1, 1)` and `sin θ > 0` on `(0, π)`. | FAITHFUL |
| Lemma 3.1 (`JacobiLebesgue.tex:544-550`) | `deriv_pruferPhase_pos` | Source: `β ≥ -1/3`, `m ≥ 1`, `0 < θ < π`. Lean: `{β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)`. | Source: `ϕ_m'(θ) > 0` on `(0, π)`. Lean: `0 < deriv (pruferPhase β m) θ`. | `pruferPhase`, `radauAngular`, `radauFreq`, `Real.arctan`. | All binders match 1:1; non-vacuous at `β = 0, m = 1, θ = π / 2` where `ϕ_1'(π / 2) = 1`. | FAITHFUL |
| Lemma 3.2 (`JacobiLebesgue.tex:677-705`) | `tendsto_pruferPhase_nhdsLT_pi`, `mapsTo_pruferPhase_Icc`, `deriv_jacobiRadau_eq_zero_iff`, `radauExtremum_eq_jacobiZero`, `isStrictLocalMax_abs_jacobiRadau_radauExtremum` | Source: `β ≥ -1/3`, `m ≥ 1`, `1 ≤ k ≤ m - 1`. Lean: `(hβ : -1 / 3 ≤ β) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 1)`. | Source: `lim_{θ → π-} ϕ_m(θ) = S_m = (m - 1/2)π`, `ϕ_m` maps `[0, π]` homeomorphically onto `[0, S_m]`, `ξ_{k,m}^{(β)} = cos(Θ_m(kπ))` are the `m - 1` simple zeros of `(Q_m^{(β)})'` / `P_{m-1}^{(1,β)}` ordered right-to-left, and `|Q_m^{(β)}|` has a strict local maximum at each `ξ_{k,m}^{(β)}`. | `pruferPhase`, `pruferPhaseInv`, `pruferTerminalPhase`, `radauExtremum`, `Polynomial.jacobiZero`. | Exact index range `1 ≤ k ≤ m - 1`; non-vacuous for `m = 2, k = 1, β = 0` (`ξ_{1,2}^{(0)} = -1/3`). | FAITHFUL |
| Lemma 4.1 (`JacobiLebesgue.tex:800-813`) | `pruferPhase_lt_succ`, `pruferPhaseInv_succ_lt` | Source: `β ≥ -1/3`, `m ≥ 1`, `0 < θ ≤ π` and `0 < s ≤ S_m`. Lean: `(hβ : -1 / 3 ≤ β) (hm : 1 ≤ m)` with `hθ : θ ∈ Set.Ioc 0 Real.pi` and `hs : s ∈ Set.Ioc 0 (pruferTerminalPhase m)`. | Source: `ϕ_m(θ) < ϕ_{m+1}(θ)` on `(0, π]` and `Θ_{m+1}(s) < Θ_m(s)` on `(0, S_m]`. Lean: exact strict inequalities. | `pruferPhase`, `pruferPhaseInv`, `pruferTerminalPhase`. | All binders match 1:1; Sturm-type phase comparison proved via `pruferPhase` ODE. | FAITHFUL |
| Lemma 4.2 (`JacobiLebesgue.tex:867-873`) | `exists_delta_normDamping_succ_lt` | Source: `β ≥ -1/3`, `m ≥ 1`. Lean: `{β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m)`. | Source: `∃ δ > 0` such that `q_{m+1}(s) < q_m(s)` for `s ∈ (0, δ)`. Lean: `∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo 0 δ, normDamping β (m + 1) s < normDamping β m s`. | `normDamping`, `radauDamping`, `radauFreq`, `pruferPhaseInv`. | Includes both `β > -1/3` (`O(s)` gap) and `β = -1/3` (`O(s^3)` gap) branches. | FAITHFUL |
| Lemma 4.3 (`JacobiLebesgue.tex:1039-1046`) | `normDamping_succ_lt` | Source: `β ≥ -1/3`, `m ≥ 1`, `0 < s < S_m`. Lean: `(hβ : -1 / 3 ≤ β) (hm : 1 ≤ m) (hs : s ∈ Set.Ioo 0 (pruferTerminalPhase m))`. | Source: `q_{m+1}(s) < q_m(s)` for `0 < s < S_m`. Lean: `normDamping β (m + 1) s < normDamping β m s`. | `normDamping`, `phaseSpeedFactor`, `dampingLogRatio`. | First-crossing argument proved unconditionally via `sInf` and half-angle identities. | FAITHFUL |
| Theorem 4.4 (`JacobiLebesgue.tex:1166-1175`) | `equalPhaseComparison` | Source: `β ≥ -1/3`, `m ≥ 1`, `0 < s ≤ S_m`. Lean: `{β : ℝ} (hβ : -1 / 3 ≤ β) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Set.Ioc 0 (pruferTerminalPhase m))`. | Source: `Θ_{m+1}(s) < Θ_m(s)` and `R_{m+1}(s) > R_m(s)` for all `0 < s ≤ S_m`. Lean: `pruferPhaseInv β (m + 1) s < pruferPhaseInv β m s ∧ equalPhaseAmp β m s < equalPhaseAmp β (m + 1) s`. | `equalPhaseAmp`, `radauRadius`, `pruferPhaseInv`, `pruferTerminalPhase`. | Both `(0, S_m)` and boundary `s = S_m` (`R_m(S_m) = 0 < R_{m+1}(S_m)`) covered. | FAITHFUL |
| Corollary 4.5 (`JacobiLebesgue.tex:1238-1256`) | `radauExtremum_succ_gt`, `abs_jacobiRadau_radauExtremum_succ_gt` | Source: `β ≥ -1/3`, `m ≥ 2`, `1 ≤ k ≤ m - 1`. Lean: `(hβ : -1 / 3 ≤ β) {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 1)`. | Source: `ξ_{k,m+1}^{(β)} > ξ_{k,m}^{(β)}` and `|Q_{m+1}^{(β)}(ξ_{k,m+1}^{(β)})| > |Q_m^{(β)}(ξ_{k,m}^{(β)})|`. Lean: exact strict inequalities. | `radauExtremum`, `jacobiRadau`, `equalPhaseAmp`. | Specializes `equalPhaseComparison` at `s = kπ` without asymptotic error bounds. | FAITHFUL |
| Proposition 4.6 (`JacobiLebesgue.tex:1268-1300`) | `equalPhase_sharpness_small_phase` | Source: `-1 < β < -1/3`, `m ≥ 1`. Lean: `{β : ℝ} (hβ1 : -1 < β) (hβ2 : β < -1 / 3) {m : ℕ} (hm : 1 ≤ m)`. | Source: `R_{m+1}(s) - R_m(s) = ((3β + 1)/4)(1/ω_m^2 - 1/ω_{m+1}^2) s^4 + O(s^6)` as `s → 0+`, hence `R_{m+1}(s) < R_m(s)` for small `s > 0`. Lean: `IsBigO` at `𝓝[>] 0` + `∃ δ > 0`. | `equalPhaseAmp`, `radauFreq`, `Asymptotics.IsBigO`. | Non-vacuous at `β = -1/2, m = 1` where `(3β + 1)/4 = -1/8 < 0`. | FAITHFUL |
| Remark 4.7 (`JacobiLebesgue.tex:1343-1349`) | `equalPhase_sharpness_small_phase`, `radauExtremum` | Scope note: Proposition 4.6 governs `s → 0+` whereas relative extrema occur at separated phases `s = kπ`. | Captured by the domain separation between small-phase `Ioo 0 δ` in `equalPhase_sharpness_small_phase` and `s = kπ` (`1 ≤ k`) in `radauExtremum`. | `equalPhaseAmp`, `radauExtremum`. | Structural remark; no separate false claim. | FAITHFUL |
| Lemma 5.1 (`JacobiLebesgue.tex:1376-1390`) | `endpointLebesgue_eq_total_variation` | Source: `β ≥ -1/3`, `n ≥ 0`. Lean: `{β : ℝ} (hβ : -1 / 3 ≤ β) (n : ℕ)`. | Source: `ℓ_n^{(β)} = 1 + 2 ∑_{k=1}^n |Q_{n+1}^{(β)}(ξ_{k,n+1}^{(β)})|`. Lean: `endpointLebesgue β n = 1 + 2 * ∑ k ∈ Finset.Icc 1 n, \|jacobiRadau β (n + 1) (radauExtremum β (n + 1) k)\|`. | `endpointLebesgue`, `jacobiRadau`, `radauExtremum`. | Empty sum at `n = 0` yields `ℓ_0^{(β)} = 1`. | FAITHFUL |
| Theorem 5.2 (`JacobiLebesgue.tex:1435-1442`) | `endpointLebesgue_strictMono` | Source: `β ≥ -1/3`, `n ≥ 0`. Lean: `{β : ℝ} (hβ : -1 / 3 ≤ β)`. | Source: `ℓ_{n+1}^{(β)} > ℓ_n^{(β)}` for all `n ≥ 0`. Lean: `StrictMono (endpointLebesgue β)`. | `endpointLebesgue`. | Proved for all `β ≥ -1/3` (including `β > 0`). | FAITHFUL |
| Proposition 5.3 (`JacobiLebesgue.tex:1481-1492`) | `jacobiLebesgueConst_zero_left_eq_endpoint` | Source: `-1/2 ≤ β ≤ 0`, `n ≥ 0`. Lean: `{β : ℝ} (hβ1 : -1 / 2 ≤ β) (hβ2 : β ≤ 0) (n : ℕ)`. | Source: `Λ_n^{(0,β)} = λ_n^{(0,β)}(1) = ℓ_n^{(β)}`. Lean: `jacobiLebesgueConst 0 β n = endpointLebesgue β n`. | `jacobiLebesgueConst`, `endpointLebesgue`, `Polynomial.jacobiProductProbMeasure`. | Proved unconditionally via Koornwinder's Jacobi product probability kernel. | FAITHFUL |
| Theorem 5.4 (`JacobiLebesgue.tex:1567-1579`) | `jacobiLebesgueConst_zero_left_strictMono`, `jacobiLebesgueConst_zero_right_strictMono` | Source: `-1/3 ≤ β ≤ 0` and `-1/3 ≤ γ ≤ 0`. Lean: `(hβ1 : -1 / 3 ≤ β) (hβ2 : β ≤ 0)` and `(hγ1 : -1 / 3 ≤ γ) (hγ2 : γ ≤ 0)`. | Source: `Λ_{n+1}^{(0,β)} > Λ_n^{(0,β)}` and `Λ_{n+1}^{(γ,0)} > Λ_n^{(γ,0)}` for all `n ≥ 0`. Lean: `StrictMono` for both families. | `jacobiLebesgueConst`. | Reflection `P_j^{(γ,0)}(x) = (-1)^j P_j^{(0,γ)}(-x)` proved in `Lebesgue.lean`. | FAITHFUL |
| Corollary 5.5 (Qu–Wong) (`JacobiLebesgue.tex:1661-1667`) | `legendreLebesgueConst_strictMono` | Source: `n ≥ 0` (Legendre case `α = β = 0`). Lean: `StrictMono legendreLebesgueConst`. | Source: `L_{n+1} > L_n` for all `n ≥ 0`. Lean: `StrictMono legendreLebesgueConst`. | `legendreLebesgueConst`, `jacobiLebesgueConst`. | Direct specialization of `jacobiLebesgueConst_zero_left_strictMono` at `β = 0`. | FAITHFUL |
| Section 6 (`α = 0` obstruction) (`JacobiLebesgue.tex:1675-1943`) | `cumulEndpointKernel`, `jacobiObstructionOp`, `deriv_jacobiObstructionOp_cumulEndpointKernel`, `jacobiObstructionOp_cumulEndpointKernel_zero_left`, `hasDerivAt_general_weighted_jacobiPoly` | Source: `α, β > -1`, `n ≥ 0`, `x ∈ (-1, 1)`. Lean: `(hα : -1 < α) (hβ : -1 < β) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1)`. | Source: the second-order operator applied to `F_{n+1}^{(α,β)}` leaves an obstructing boundary-derivative term proportional to `α`, which vanishes identically iff `α = 0`. Lean: exact operator identity and `α = 0` vanishing. | `cumulEndpointKernel`, `jacobiObstructionOp`, `jacobiKernel`, `Polynomial.jacobiPoly`. | Exact algebraic identity verified for all `α, β > -1`. | FAITHFUL |

## Formalization Notes

- All 13 numbered statements (Lemmas 3.1, 3.2, 4.1, 4.2, 4.3, 5.1; Theorems 4.4, 5.2, 5.4;
  Corollaries 4.5, 5.5; Propositions 4.6, 5.3), Remark 4.7, and the Section 6 `α = 0` obstruction
  analysis are formalized directly from `JacobiLebesgue.tex` (`arXiv:2609.13030v1`) without
  mathematical errata or substantive hypothesis adjustments.
- For Proposition 5.3, the positive Jacobi product formula (cited via Gasper 1971 in the source
  preprint) is proved unconditionally in `PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct` via
  Koornwinder's probability-measure kernel for `-1/2 ≤ β ≤ 0`.
- All declarations live in `namespace Papers.arxiv_2609_13030` and are proved without `sorry` under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
