# Formalization of `arXiv:2603.25149`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Haihua Liang and Jianfeng Huang,
*"Bifurcation of limit cycles in a class of piecewise smooth generalized Abel equations with two
asymmetric zones"*, `arXiv:2603.25149` (`LiangHuang-PiecewiseAbelEqu-ANS-accept.tex`).

## Formalization Notes

All five mathematical statement discrepancies below were identified while formalizing Haihua Liang
and Jianfeng Huang, *"Bifurcation of limit cycles in a class of piecewise smooth generalized Abel
equations with two asymmetric zones"*, `arXiv:2603.25149`
(`LiangHuang-PiecewiseAbelEqu-ANS-accept.tex`). Every witness and repair theorem is verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Omitted `n₀ ≤ l₀` Condition in the Mixed Secular Sine System (`\label{prop3-3}`, lines 1263–1268)

- **Source statement**: Proposition `prop3-3` assumes `k₀ > n₀ ≥ 1` and `k₀ > l₀ ≥ 0` on `(0, π)`.
- **Note**: Without `n₀ ≤ l₀`, the trailing block `s_{k₀}, ..., s_{l₀+1}` overlaps the secular block `(c_k, s_k, θ s_k)_{k=1}^{n₀}`, repeating `sin ((l₀ + 1)θ)` and making the tuple linearly dependent.
- **Counterexamples**: `Papers.arxiv_2603_25149.errata_prop3_3_counterexample_not_ect` and `Papers.arxiv_2603_25149.errata_prop3_3_counterexample_not_tSystem` (`ErrataWitnesses.lean`, at `(n₀, k₀, l₀) = (1, 2, 0)`).
- **Formalization**: `prop3_3_ect`, `prop3_3_ndw`, and `prop3_3_ct` (`ChebyshevFamilies.lean`) under the sharp condition `n₀ ≤ l₀ ≤ k₀` (which covers both `n₀ ≥ 1` and `n₀ = 0`, and holds in all downstream applications `prop3-5` and `thm1-1`, where `(n₀, k₀, l₀) = (m - 1, n, n)` or `(0, m, m)`).

---

### 2. Nonnegative-Integer Exponent Exclusion and Absolute Values (`\label{prop3-5}`, lines 1376, 1452–1455)

- **Source statement**: Line 404 states `β ∉ ℤ_{≥ 0}`, whereas lines 1376 and 1452 write `β ∉ ℤ_{≤ 2}` and omit `|·|` in `ρ^β`, `(ρ + 2)^β`, and `(1 + ρ - cos θ)^β` on `Ihat` (including `(-∞, -2)`).
- **Note**: `β = 3` satisfies `β ∉ ℤ_{≤ 2}` while lying in `ℤ_{≥ 0}`, causing all entries of `(equa49-0)` and `(equa60-1)` to lie in `span(1, ρ, ρ², ρ³)` on `(0, +∞)` and failing the Chebyshev property; additionally `(-∞, -2)` requires `|1 + ρ - cos θ|^β`, `|ρ|^β`, and `|ρ + 2|^β`.
- **Counterexamples**: `Papers.arxiv_2603_25149.errata_prop3_7_beta_three_counterexample` and `Papers.arxiv_2603_25149.errata_prop3_5_beta_three_counterexample` (`ErrataWitnesses.lean`, at `β = 3`).
- **Formalization**: `prop3_5_*` and `prop3_7_*` (`ChebyshevFamilies.lean`) use `∀ j : ℕ, β ≠ j` (`β ∉ ℤ_{≥ 0}`) and `|·|^β` on each connected component.

---

### 3. Extraneous Index Factor `i` in Second-Order Reduction (`\label{equa18}`, lines 694–853; `\label{poequa-12}`, lines 972–1002)

- **Source statement**: Equations `(equa18)` (lines 700–703), `lem5` (line 756), and `lem6` (line 798) insert an extraneous factor `i` inside the cosine-cosine and cosine-sine product sums originating from `U_{k-1}(cos θ) * P₁(θ)` in `(equa17)` (where the `cos(iθ)` weight is `1`, not `i`), leading at `m ≥ 3` to incorrect scaling factors in `(equa25)` and `prop3` (lines 829–833). (Similarly, lines 659, 671, 682, 694 write `P₁^±(θ₁)` for `F₁^±(θ₁)`, lines 831–832 write `c₁ₖ^±` for `\tilde{c}₁ₖ`, and lines 972–1002 introduce an alternating `(-1)^{k+1}` factor in `s_k`.)
- **Counterexample**: `Papers.arxiv_2603_25149.errata_equa18_m3_counterexample` (`ErrataWitnesses.lean`, at `m = 3` with `P₁(θ) = cos(3θ)` and `Qtilde₁(θ) = sin(3θ)`), showing the true `cos(5θ)` Fourier projection `(5/3)π` differs from `(equa18)`/`lem5`'s `(8/3)π`.
- **Formalization**: Exact decompositions `rQuotDerivZone_decomp`, `prop3_decomp`, and downward triangular solver `highCrossRealize_eq` (`MelnikovSecondDecomp.lean`), together with `piQuotPoly_eq_trigPoly` (`MelnikovSecondPi.lean`), recover the full independent parameter realization for `prop5`, `pro5cor`, and `cor1`.

---

### 4. Disconnected Period Annulus and Sharp `θ₁ = 2π` Second-Order Bound (`\label{thm1-1}` / Table 1, lines 299–315; Proof Case 2, lines 1641–1645)

- **Source statement**: Theorem `thm1-1` / Table 1 states `Z₁(m)` and `Z₂(m)` on all of `Ihat` (without restricting to a single connected component), and Table 1 / Proof Case 2 states `Z₂(m) = 2m - 1` for `θ₁ = 2π`.
- **Discrepancies**:
  1. When `p` is even and `α` is even (so `y^α = |y|^α` and `branchScale p q 1 = branchScale p q (-1) = |1 - p|^α`), `Ihat = (-∞, -2) ∪ (0, +∞)` is disconnected; combining zeros across both components exceeds the single-component Chebyshev bound (`4 > Z₁(2) = 3`) for both `(equa3)` and `(equa1)`. (By contrast, when `α` is odd, e.g. `(p, q) = (2, 3)`, `y^α` changes sign on `(-∞, -2)` and `branchScale 2 3 (-1) = -branchScale 2 3 1`, so an even-cosine perturbation does not reflect zeros across both components.)
  2. Even on a single connected component at `θ₁ = 2π`, `M₂(ρ) = 2π b₂₀^+ + ∑_{k=0}^{2m-1} μ_k C_k^{[0,π]}(ρ, α)` lies in the `(2m + 1)`-element ECT span `(1, C₀, ..., C_{2m-1})` with `2π b₂₀^+` and `μ_k` independently controllable, giving sharp maximum `2m` rather than `2m - 1` (and `4m` rather than `4m - 2` in Table 2 when `p` is odd and `q - p` is even).
- **Counterexamples**: `Papers.arxiv_2603_25149.errata_thm1_1_disconnected_counterexample` (`ErrataWitnesses.lean`, `4` simple zeros on `Ihat` for both `(equa3)` with `y^(-2)` and `abelM1`, with `branchScale 2 4 (±1) = 1`, at `(p, q) = (2, 4)`, `α = -2`, `m = 2`, `θ₁ = 2π`) and `Papers.arxiv_2603_25149.errata_case2_two_m_zeros_witness` (`ErrataWitnesses.lean`, `2` simple zeros in `(0, +∞)` at `(p, q) = (2, 3)`, `m = 1`, `θ₁ = 2π`).
- **Repairs**: Componentwise upper and lower bounds in `MainTheorems.lean` and `MainTheoremsM2Lower.lean`, including `thm1_1_M2_upper_two_pi` (`≤ 2m`), `thm1_1_M2_lower_two_pi` (`2m`), `thm1_1_M2_lower_two_pi_strong` (`2m - 1` with `p₂₀ = 0`), `theorem1_3_even_two_pi` (`2m`), and `theorem1_3_odd_even_sub_two_pi` (`4m`).

---

### 5. Parity-Doubling Obstruction for Odd `p` and Even `q` (`\label{Theorem1-3}` / Table 2, lines 319–336)

- **Source statement**: Lines 319–320 assert that for odd `p`, every non-zero limit cycle of `(equa3)` doubles to two non-zero limit cycles of `(equa1)` (one positive, one negative), yielding the Table 2 bounds `≥ 14m - 6`, `≥ 8m + 2`, `≥ 4m - 2`.
- **Note**: Under `y = x^{1-p}/(1-p)`, rescaling `Q₁, Q₂` on `x = σ|x|` (`σ ∈ {1, -1}`) multiplies by `branchScale p q σ = σ^{q-p}|1-p|^α`, while `P₁, P₂` and their mean drifts `p₁₀, p₂₀` are independent of `σ`. When `p` is odd and `q` is even (`Odd (q - p)`), `Q̃_i` changes sign between the two branches while `pᵢ₀` does not:
  - **First-order / general counterexample**: `Papers.arxiv_2603_25149.errata_parity_doubling_counterexample` (`ErrataParity.lean`, at `(p, q) = (3, 2)`, `m = 1`, `θ₁ = 2π`) constructs `P₁, Q₁` having an isolated limit cycle on `x < 0` (`σ = -1`) and strictly positive `M₁⁺ > π` (with no periodic orbit on any compact subinterval of `(0, h(3))` for small `ε ≠ 0`) on `x > 0` (`σ = 1`).
  - **Table 2 `θ₁ = π` (`8m + 2`) obstruction for odd `p`, even `q`**: Under Assumption `(H)`, `M₁ ≡ 0` gives `M₂^±(ρ) = p₂₀ ± G(ρ)` where `G` lies in a `(4m + 1)`-element ECT span `Fin.tail (prop37Tuple m α)`. By Rolle's theorem and Kauffman's constant-adjoining theorem (`thm1_1` / `prop3-7`), any finite sets `Zpos, Zneg` of zeros of `M₂⁺` and `M₂⁻` on the reduced branches satisfy **`Zpos.card + Zneg.card ≤ 8m + 1 < 8m + 2`**: `Papers.arxiv_2603_25149.theorem1_3_odd_odd_sub_pi_obstruction` (`MainTheoremsTable2.lean`).
- **Repairs**:
  - `Papers.arxiv_2603_25149.errata_parity_doubling_repair` (`ErrataParity.lean`) proves exact parity doubling whenever `Even (q - p)` (`Odd q`, giving all three Table 2 bounds `14m - 6`, `8m + 2`, `4m` via `theorem1_3_odd_even_sub_pi`, `theorem1_3_odd_even_sub_two_pi`, and `theorem1_3_odd_split`), or `Odd (q - p)` with zero mean drifts (`p₁₀ = 0`, `p₂₀ = 0`, and `IsQtildeOddShift` at order 2).
  - Using zero-drift realizations (`p₂₀ = 0`), `theorem1_3_odd_split` (`14m - 6`), `theorem1_3_odd_two_pi` (`4m - 2`), `remark1_classical_abel_two_pi` (`4m - 1` for `(3, 2)`), and `theorem1_3_odd_pi_eight_m` (`8m` for `Odd p, Even q` at `θ₁ = π` under `(H)`) are formally proved in `MainTheoremsTable2.lean`.

## Lean Encoding & Domain Conventions

- **Real odd-root branch of `h(p)` (`\label{equa1I}`, lines 229–240)**: For even `p < 1`, `1 - p` is an odd positive integer, so the source expression `h(p) = (2p - 2)^{1/(1-p)}` denotes the standard real odd `(1 - p)`-th root `-((2 - 2p)^{1/(1-p)}) < 0` (not a mathematical discrepancy in the paper). Because Lean's `Real.rpow` evaluates negative bases via its principal real-part branch (`0 < (-6 : ℝ) ^ (1 / 3 : ℝ)`), `abelThreshold p` (`Defs.lean`) defines the real odd root `-((2 - 2p)^{1/(1-p)})` directly; `equa1I_real_odd_root_convention` (`ErrataWitnesses.lean`) records this convention difference alongside `abelThreshold_neg_of_lt_one` and `abelThreshold_zpow_eq_neg_two`.

## Source & Attribution

- **Title**: *Bifurcation of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric zones*
- **Author(s)**: Haihua Liang, Jianfeng Huang
- **Copyright**: Copyright © 2026 Haihua Liang, Jianfeng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25149 (`arXiv:2603.25149v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Namespace & Carriers**: All paper declarations reside in `namespace Papers.arxiv_2603_25149`, building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for Chebyshev / ECT systems (`Real.HasNonvanishingWronskiansOn`, `Real.IsECTSystemOn`, `Real.IsTSystemOn`) and two-zone piecewise Melnikov bifurcation (`ODE.IsPiecewisePeriodicClosedOrbit`, `ODE.IsPiecewiseIsolatedLimitCycle`, `ODE.exists_piecewise_limit_cycles_of_simple_melnikov_zeros`, `ODE.exists_piecewise_limit_cycles_of_simple_M2_zeros`).
- **Source Discrepancies & Adjusted Formulations**: Five mathematical source statement discrepancies are verified via explicit counterexample theorems and amended formulations in `## Formalization Notes` (plus the `(equa1I)` real odd-root vs. `Real.rpow` convention note under `## Lean Encoding & Domain Conventions`):
  1. Sharp `n₀ ≤ l₀ ≤ k₀` hypothesis in the mixed secular sine ECT system.
  2. Non-polynomial condition `β ∉ ℤ_{≥ 0}` (not `ℤ_{≤ 2}`) and `|·|` on `(-∞, -2)`.
  3. Corrected high-frequency cross sums without the extraneous `i` factor.
  4. Connected-component framing for Table 1 (`thm1-1`) when `p` is even, and the sharp `2m` bound (strengthening `2m - 1`) for `θ₁ = 2π` at order 2 (`thm1_1_M2_upper_two_pi`, `thm1_1_M2_lower_two_pi`, `theorem1_3_even_two_pi`, `theorem1_3_odd_even_sub_two_pi`).
  5. Parity-doubling counterexample and sharp zero-drift repair for `Odd p, Even q`: Table 2 holds in full for `Even p` (`7m - 3`, `4m + 1`, `2m`) and for `Odd p, Odd q` (`14m - 6`, `8m + 2`, `4m`), and holds for `Odd p, Even q` at `θ₁ ∈ (0, π) ∪ (π, 2π)` (`14m - 6`, `theorem1_3_odd_split`) and `θ₁ = 2π` (`4m - 2`, `theorem1_3_odd_two_pi`, plus `4m - 1` in `remark1_classical_abel_two_pi`); for `Odd p, Even q` at `θ₁ = π` under Assumption `(H)`, `8m` cycles are realized (`theorem1_3_odd_pi_eight_m`) while `theorem1_3_odd_odd_sub_pi_obstruction` proves `Zpos.card + Zneg.card ≤ 8m + 1 < 8m + 2`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2603_25149.lean` | Umbrella re-exporting all 15 paper modules |
| `Papers/arxiv_2603_25149/Defs.lean` | Exponents, `abelThreshold`, `abelAnnulus`, `reducedAnnulus`, `TwoZoneTrigCoeffs`, `(equa1)`/`(equa3)` vector fields, `abelM1`, `abelS1`, `abelM2`, `(equa2-1)` basis integrals |
| `Papers/arxiv_2603_25149/ChebyshevFamilies.lean` | Karlin–Studden / Kauffman lemmas (`lem0-1`, `lem3-1`–`lem3-3`), trigonometric ECT (`prop3-2`, `prop3-3`), split-interval integral families (`prop3-5`), and `θ₁ = π` 7-step Wronskian family (`prop3-7`) |
| `Papers/arxiv_2603_25149/MelnikovFirst.lean` | `2π - θ` symmetries, `lemforSCD`, `prop1`, `IsQtildeOddShift`, vanishing of `(equa4-2a1)`, `(equa7-2)` |
| `Papers/arxiv_2603_25149/MelnikovSecondTrig.lean` | `prop1+1`, Chebyshev `chebUTrig`, integration by parts `(equa9)`–`(equa10-1)` |
| `Papers/arxiv_2603_25149/MelnikovSecondDecomp.lean` | `C^3` ODE regularity bridge, `lem4`, `lem5`, `lem6`, `prop3`, downward triangular solvers |
| `Papers/arxiv_2603_25149/MelnikovFirstSurj.lean` | First-order surjectivity (`prop1`) and smooth `θ₁ = 2π` second-order formula/surjectivity (`pro5cor`) |
| `Papers/arxiv_2603_25149/MelnikovSecondSplit.lean` | `prop5` second-order expansion (`prop5_formula`) and surjectivity (`prop5_surjective`) |
| `Papers/arxiv_2603_25149/MelnikovSecondDict.lean` | Linear basis dictionaries from `prop5TupleEval` to `prop35TupleII` and `prop35TupleIII` |
| `Papers/arxiv_2603_25149/MelnikovSecondPi.lean` | Assumption `(H)`, `θ₁ = π` quotient polynomials, `cor1_formula`, and `cor1_surjective` |
| `Papers/arxiv_2603_25149/ErrataWitnesses.lean` | `(equa1I)` `Real.rpow` encoding convention note and explicit counterexamples for `prop3-3`, `prop3-5`, `prop3-7`, `(equa18)`/`lem5`, disconnected `Ihat` (`(p, q) = (2, 4)`), and `2m > 2m - 1` |
| `Papers/arxiv_2603_25149/ErrataParity.lean` | `(3, 2)` parity-doubling counterexample and `errata_parity_doubling_repair` |
| `Papers/arxiv_2603_25149/LimitCycleBridge.lean` | Branch lifting `(equa2)`, strip-Grönwall isolation, `abel_limit_cycles_of_simple_M1_zeros`, `abel_limit_cycles_of_simple_M2_zeros` |
| `Papers/arxiv_2603_25149/MainTheorems.lean` | `thm1-1` `M₁` upper/lower bounds (`3m + 2`, `2m + 1`, `m + 1`) and `M₂` upper bounds (`9m - 4`, `4m + 1`, `2m`) |
| `Papers/arxiv_2603_25149/MainTheoremsM2Lower.lean` | `thm1-1` `M₂` lower bounds and `(equa1)` limit cycles (`7m - 3`, `4m + 1`, `4m`, `2m`, `2m - 1`) |
| `Papers/arxiv_2603_25149/MainTheoremsTable2.lean` | `Theorem1-3` (Table 2), `θ₁ = π` `8m + 1` obstruction, `Remark 1` (`4m - 1` for `(3, 2)`), `joint_nonvacuity_witnesses` |

## Upstream Canonical Foundations Reused

- `PaperLib.Analysis.Approximation.ChebyshevSystem`: `Real.HasNonvanishingWronskiansOn`, `Real.IsCTSystemOn`, `Real.IsECTSystemOn`, `Real.IsTSystemOn`.
- `PaperLib.Analysis.Approximation.DiscreteWronskian`: simple-zero perturbation (`Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn`), all-nonzero-coefficient perturbation, and constant-derivative Wronskian equivalence.
- `PaperLib.Analysis.Approximation.KernelAndreiefECT`: integral-kernel ECT transfer via `PaperLib.Analysis.Approximation.KernelAndreiefECT` and `cot^2` monotonicity.
- `PaperLib.Analysis.Approximation.TrigonometricECT`: trigonometric/secular ECT systems `Real.trigHL2022Tuple`, `Real.trigHP2020Tuple`, `Real.trigThetaSinTuple`.
- `PaperLib.Analysis.ODE.PiecewiseMelnikov` & `PaperLib.Analysis.ODE.PiecewiseBifurcation`: canonical two-zone piecewise ODE solutions, periodic closed orbits, isolated limit cycles, and first-/second-order Melnikov bifurcation theorems.
- `TauCeti.Analysis.ODE.Gronwall.TwoSided`: `TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le` for strip uniqueness and `Remark 1` zero-orbit isolation.

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2603_25149'`
- `lake exe axioms --module 'Papers.arxiv_2603_25149'` (`propext`, `Classical.choice`, `Quot.sound` only)
