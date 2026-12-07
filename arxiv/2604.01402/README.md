# Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion (`arXiv:2604.01402v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bowen Xie and Yijin Gao, *Joint Pricing and Innovation Control in
Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`), proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below document mathematical discrepancies verified in the compiled LaTeX source
(`main.tex`, `arXiv:2604.01402v1`), accompanied by compiling Lean 4
counterexamples on strictly valid intended-domain parameters and the amended statements proved in
this formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unconstrained-Price HJB Singularity at `r = 1` when `a₁ > 1`

- **Compiled source location (`arXiv:2604.01402v1`)**:
  `main.tex`, Section 3.3 (`eq: equations for u and p` at line 631,
  `eq: ode` at line 657, `eq: function G` at line 745, `eq: ode with extensions` at line 773),
  Section 4 (`prop: solution to HJB` at line 871, `An optimal control` at line 891,
  `eq: optimal u^* and p^*` at line 908), and Section 5 (`Example 1` / `example1` at line 1054,
  where `a₁ = 1.1 > 1`).
- **Note**:
  In the unconstrained-price problem ($p > 0$ with no upper cap or positive lower price floor),
  the profit term at $r = 1$ with $u = 0$ evaluates to
  $$\pi(p, 0, 1) = p \cdot a_0 p^{-a_1} \cdot 1^{a_2} = a_0 p^{1 - a_1}.$$
  Whenever $a_0 > 0$ and $a_1 > 1$, the exponent $1 - a_1 < 0$ is strictly negative, so
  $\pi(p, 0, 1) \to +\infty$ as $p \to 0^+$. Consequently, for every $Q : \mathbb{R} \to \mathbb{R}$,
  the supremum in the formal HJB equation (`equ: formal HJB`) at $r = 1$ is $+\infty$ rather than
  $\alpha Q(1)$. Equivalently, the unconstrained first-order pricing formula
  $p^*(r) = a_1 c_v (1 - r)/(a_1 - 1)$ vanishes at $r = 1$, and the ODE source term
  $G(r, a_1) = c (1 - r)^{1 - a_1} r^{a_2}$ diverges to $+\infty$ as $r \to 1^-$, so no bounded
  $C^2([0, 1])$ solution exists on $[0, 1]$ without a bounded price regime or positive price floor.
- **Lean counterexample (`Papers/arxiv-2604.01402/ErrataAndExamples.lean`)**:
  - `tendsto_extG_atTop_one`: proves `Tendsto (extG a₀ a₁ a₂ cᵥ p₀) (𝓝[<] 1) atTop` whenever
    `0 < a₀`, `1 < a₁`, and `0 < cᵥ`.
  - `not_exists_unconstrainedHJBSolution`: proves
    `¬ ∃ Q : ℝ → ℝ, IsUnconstrainedHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L Q` for arbitrary
    parameters with `0 < a₀` and `1 < a₁`.
  - `example1_not_exists_unconstrainedHJBSolution`: specializes both results to the `Example 1`
    parameter values (`C_L = 0.5`, `σ² = 2`, `γ = 5`, `a₁ = 1.1`, `a₂ = 5`, `δ = 0.5`, `cᵥ = 0.2`,
    `α = 0.25`).
- **Formalized statement**:
  Under the price-capped specification $0 < a_1 \le 1$, $c_v \le p_0$
  (Remark 3), `IsHJBSolution` optimizes over $p \in (0, p_0]$,
  admits a unique $C^2([0, 1])$ solution (`exists_hjb_solution`, `isHJBSolution_eq_shootY`), and
  achieves optimal joint control at $p^*(t) = p_0$ (`optimal_control`, instantiated on `Example 2`
  in `example2_hjb_and_optimal_control`).

---

### 2. Endpoint Equality Claim in `lemma: comparison lemma`

- **Compiled source location (`arXiv:2604.01402v1`)**:
  `main.tex`, Appendix A, `lemma: comparison lemma` (line 1730:
  *"Then, we have $W_{k_1}(x) \geq W_{k_2}(x)$ for all $x \in [0, 1]$ (equality holds only if
  $x = 0, 1$)."*; proof line 1737: *"Note that since $f(1) = W_{k_1}(1) - W_{k_2}(1) = 0$..."*;
  line 1758: *"...equality holds only when $x = 0, 1$."*).
- **Note**:
  In the shooting family `(eq: parameterized Y_k)`–`(eq: W_k with integral)`, $W_k$ is defined by
  the initial-value problem $W_k(0) = C_L$, $W_k'(0) = k$, $Y_k(0) = K_k$, without imposing the
  terminal condition $W_k(1) = 0$ for arbitrary $k$. Whenever $k_2 < k_1$, the comparison proof's
  own difference identity `(eq: difference of W_{k_1} and W_{k_2})` shows that
  $f(x) = W_{k_1}(x) - W_{k_2}(x)$ cannot vanish tangentially or cross $0$ anywhere in $(0, 1]$,
  including at $x = 1$. Hence $W_{k_2}(1) < W_{k_1}(1)$ strictly for every $k_2 < k_1$.
- **Lean counterexample (`Papers/arxiv-2604.01402/ErrataAndExamples.lean`)**:
  - `erratum2_comparison_endpoint_strict`: on the bounded-price `Example 2` parameters
    (`σ = √2`, `γ = 5`, `δ = 0.5`, `a₀ = 1`, `a₁ = 0.3`, `a₂ = 5`, `cᵥ = 0.2`, `α = 0.25`,
    `C_L = 0.5`, `p₀ = 1`) with `k₂ = 0 < k₁ = 1`, proves strictly `W₀(1) < W₁(1)` and
    `W₁(1) ≠ W₀(1)`.
- **Amended statement (`Papers/arxiv-2604.01402/ShootingODE/Bounds.lean`)**:
  - `shoot_comparison`: for all valid bounded-price parameters and all `k₂ < k₁`, proves
    `W_{k₂}(x) < W_{k₁}(x)` strictly on all of `(0, 1]` and `Y_{k₂}(x) < Y_{k₁}(x)` strictly on
    all of `[0, 1]`.

---

### 3. Existence of a Local Maximum of `W_k` for Large `k` in `lemma: large k` and `(eq: k^*)`

- **Compiled source location (`arXiv:2604.01402v1`)**:
  `main.tex`, Appendix A, `lemma: large k` (lines 2244–2248:
  *"There exists $k_2 > 0$ large enough such that for each $k > k_2$, we have $W_k(x) > 0$, and it
  has a local maximum."*; proof lines 2260–2264 deducing a local maximum at $x = 0$ from
  $W_k''(0) < 0$) and Proposition `prop: solution profile for Y_k^*`, equation `(eq: k^*)`
  (lines 2393–2396:
  $k^* = \inf\{k \in \mathbb{R} : W_k \text{ has a local maximum and } W_k(1) \geq 0\}$).
- **Note**:
  First, for any $k > 0$, $W_k'(0) = k > 0$ forces $W_k$ to be strictly increasing on a right
  neighborhood $[0, \eta)$ of $0$, so $W_k$ cannot attain a local maximum at $x = 0$ even when
  $W_k''(0) < 0$. Second, on valid strictly interior bounded-price parameter choices
  ($\gamma > 1, \delta > 0, a_0 > 0, 0 < a_1 < 1, a_2 > 0, c_v > 0, p_0 > c_v, \alpha > 0,
  C_L > 0$), $W_k'(x) > 0$ can hold for **all** $x \in [0, 1]$ and **all** $k > 0$, making
  $W_k$ strictly increasing on $[0, 1]$ with no local maximum on $[0, 1)$ (nor in $(0, 1)$) for
  every $k > 0$. Consequently, the local-maximum clause of `lemma: large k` fails and the filtered
  set in `(eq: k^*)` can be empty.
- **Lean counterexamples (`Papers/arxiv-2604.01402/ErrataAndExamples.lean`)**:
  On the strictly interior parameter set
  `σ = √2`, `γ = 2`, `δ = 1/100`, `a₀ = 1/100`, `a₁ = 1/2`, `a₂ = 1`, `cᵥ = 1`, `p₀ = 4`,
  `α = 1`, `C_L = 1`:
  - `erratum3_strictMonoOn_of_pos`: for every `k > 0`, `0 < W_k'(x)` for all `x ∈ [0, 1]` and
    `StrictMonoOn W_k (Icc 0 1)`.
  - `erratum3_deriv_zero_neg`: for every `k > 3 / 2`, `W_k` satisfies `W_k''(0) = 599/200 - 2k < 0`
    (`HasDerivWithinAt W_k' (599 / 200 - 2 * k) (Icc 0 1) 0`), demonstrating that negative second
    derivative at `0` does not produce a local maximum when `W_k'(0) = k > 0`.
  - `erratum3_large_k_no_local_max`: no `k > 0` admits a local maximum of `W_k` on `[0, 1)` or
    `(0, 1)`, disproving the existential `k₂ > 0` local-maximum assertion of `lemma: large k`.
- **Amended statements**:
  - `shoot_large_k` (`Papers/arxiv-2604.01402/ShootingODE/Bounds.lean`): establishes the valid
    large-`k` positivity bound `C_L < W_k(x)` for all `x ∈ (0, 1]` and all sufficiently large
    `k > 0`.
  - `optShootParam` and `solution_profile_shooting` (`Papers/arxiv-2604.01402/ShootingODE/Profile.lean`):
    defines $k^* = \inf \{k \in \mathbb{R} : W_k(1) \ge 0\}$ without the local-maximum filter and
    proves all conclusions of `prop: solution profile for Y_k^*` and `prop: solution to HJB`
    (`exists_hjb_solution`).

## Source & Attribution

- **Title**: *Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion*
- **Author(s)**: Bowen Xie, Yijin Gao
- **Copyright**: Copyright © 2026 Bowen Xie, Yijin Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01402 (`arXiv:2604.01402v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

- **Axiom basis**: Every theorem and lemma is verified strictly under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Bounded-price stochastic control theory (`0 < a₁ ≤ 1`, `cᵥ ≤ p₀`)**:
  - Formalizes the deterministic motivating model (`Section 2`), the two-sided Skorokhod-regulated
    recycling-rate diffusion $dr(t) = R(u(t), r(t))\,dt + \sigma\,dW(t) + dL(t) - dU(t)$ on
    $[0, 1]$ with lower-barrier penalty rate $C_L$ (`Section 3`), the formal HJB equation
    (`IsHJBSolution`), and the reflected space-time Itô expectation formula (`ReflectedIto`).
  - Constructs the global parameterized shooting ODE flow `(shootY, shootW)` on `[0, 1]`
    (`ShootingODE.System`), establishes strict parameter comparison, nontangential zero-crossing,
    the predatory-pricing sign trichotomy for $p_0 < c_v$, and small/large-$k$ asymptotics
    (`ShootingODE.Bounds`), and proves existence and uniqueness of the $C^2([0, 1])$ HJB solution
    `Y_{k*}` (`ShootingODE.Profile`).
  - Proves the verification upper bound `valueFn r₀ (some p₀) ≤ Q r₀` (`verification_lemma`) and
    explicitly constructs an admissible optimal reflected diffusion on canonical Wiener space
    attaining `Q(r₀) = valueFn r₀ (some p₀)` with constant optimal price `p*(t) = p₀` and
    innovation investment `u*(t) = ((1 - r*(t)) Q'(r*(t)))^(γ / (γ - 1))` (`optimal_control`).
- **Scope boundaries & source discrepancies (`## Formalization Notes`)**:
  - In the unconstrained-price regime `a₁ > 1`, the source term `extG(r, a₁)` diverges as
    `r → 1⁻` (`tendsto_extG_atTop_one`) and no `C²([0, 1])` solution exists for the unconstrained
    HJB equation (`not_exists_unconstrainedHJBSolution`, `example1_not_exists_unconstrainedHJBSolution`).
    Accordingly, the HJB existence, shooting ODE, verification, and optimal-control theorems are
    formalized in the regular price-capped regime `0 < a₁ ≤ 1`, `cᵥ ≤ p₀`.
  - Section 5 `Example 1–3` parameter sets are verified in `ErrataAndExamples.lean`
    (`example1_not_exists_unconstrainedHJBSolution`, `example2_hjb_and_optimal_control`,
    `example2_closed_optimal_control`, `example3_shooting_sandwich`,
    `example3_closed_bounds_example2`). Where the preprint omits numerical values for `a₀` and
    `p₀` in Section 5, the theorems either quantify universally over valid `a₀ > 0`, `p₀ ≥ cᵥ` or
    supply explicit closed-form witnesses (`a₀ = 1, p₀ = 1`). Pathwise Euler/finite-difference plots
    in Section 5 are not modeled as numerical PDE simulations.
  - Two further source statement discrepancies in Appendix A (`lemma: comparison lemma` endpoint
    equality and `lemma: large k` / `(eq: k^*)` local-maximum requirement) are documented with
    compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Source-to-Module Map

| Preprint Location (`arXiv:2604.01402v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (`iniwithoutbm`, demand assumptions) | [`Model.lean`](Papers/arxiv_2604_01402/Model.lean), [`Control.lean`](Papers/arxiv_2604_01402/Control.lean) | `cobbDouglasDemand`, `profitFn`, `IsDeterministicControl`, `detValueFn`, `deterministic_recycling_mem_Icc` |
| Sec. 3.1 (`sec: assumptions`) | [`Model.lean`](Papers/arxiv_2604_01402/Model.lean) | `recyclingDrift`, `deriv_recyclingDrift_u_pos`, `deriv_deriv_recyclingDrift_u_neg`, `deriv_recyclingDrift_r_le_one`, `profitFn_le_of_a1_le_one` |
| Sec. 3.2 (`sec: stochastic control problem`, `rm: L and U`, `equwithbm`) | [`Control.lean`](Papers/arxiv_2604_01402/Control.lean), [`StieltjesRegulator.lean`](Papers/arxiv_2604_01402/StieltjesRegulator.lean), [`FeedbackControl.lean`](Papers/arxiv_2604_01402/FeedbackControl.lean) | `IsAdmissibleControl`, `HasObjectiveValue`, `valueFn`, `pathStieltjes`, `exists_isAdmissibleControl_zero_drift`, `exists_isAdmissibleControl_of_feedback_drift`, `exists_isAdmissibleControl_of_general_params` |
| Sec. 3.3 (`sec: hjb`, `equ: formal HJB`, `eq: function F`, `eq: function G`) | [`Model.lean`](Papers/arxiv_2604_01402/Model.lean), [`HJB.lean`](Papers/arxiv_2604_01402/HJB.lean) | `constC`, `extF`, `extFDeriv`, `extG`, `extGDeriv`, `IsHJBSolution`, `IsUnconstrainedHJBSolution`, `isLUB_hjb_hamiltonian`, `isHJBSolution_of_ode` |
| Sec. 4 (`veriflemma`, `An optimal control`) & Itô step | [`ReflectedIto.lean`](Papers/arxiv_2604_01402/ReflectedIto.lean), [`Verification.lean`](Papers/arxiv_2604_01402/Verification.lean) | `integrable_localTimeL`, `integrable_localTimeU`, `ito_reflected_expectation`, `verification_lemma`, `bddAbove_admissibleObjectives`, `optimal_control` |
| Appendix A ODE system (`eq: parameterized Y_k`, `eq: W_k with integral`, `eq: W_k second order`) | [`ShootingODE/System.lean`](Papers/arxiv_2604_01402/ShootingODE/System.lean) | `shootInitY`, `shootBound`, `shootPair`, `shootY`, `shootW`, `shootWDeriv`, `shootW_integral_eq`, `hasDerivWithinAt_shootWDeriv`, `shootPair_unique`, `dist_shootPair_le` |
| Appendix A qualitative bounds (`lemma: comparison lemma`, `remark: p_0 < c_v`, `lemma: touch x axis tangentially`, `lemma: small k`, `lemma: large k`) | [`ShootingODE/Bounds.lean`](Papers/arxiv_2604_01402/ShootingODE/Bounds.lean) | `shoot_comparison`, `predatory_pricing_critical_point`, `shootW_nontangential_zero`, `shootW_neg_after_zero`, `shoot_small_k`, `shoot_large_k` |
| Sec. 4 (`prop: solution to HJB`) & Appendix A (`eq: k^*`, `prop: solution profile for Y_k^*`) | [`ShootingODE/Profile.lean`](Papers/arxiv_2604_01402/ShootingODE/Profile.lean) | `optShootParam`, `shootW_optShootParam_one_eq_zero`, `contDiffOn_two_shootY`, `solution_profile_shooting`, `exists_hjb_solution`, `isHJBSolution_eq_shootY` |
| Sec. 5 (`Example 1–3`) & source discrepancy disproofs | [`ErrataAndExamples.lean`](Papers/arxiv_2604_01402/ErrataAndExamples.lean) | `tendsto_extG_atTop_one`, `not_exists_unconstrainedHJBSolution`, `example1_not_exists_unconstrainedHJBSolution`, `example2_hjb_and_optimal_control`, `example2_closed_optimal_control`, `example3_shooting_sandwich`, `example3_closed_bounds_example2`, `erratum2_comparison_endpoint_strict`, `erratum3_large_k_no_local_max` |

## Reusable Mathematical Infrastructure

Two-sided Skorokhod reflection operators, regulator path regularity, filtration adaptedness, and
reflected SDE pathwise flows used across [`Control.lean`](Papers/arxiv_2604_01402/Control.lean) and
[`FeedbackControl.lean`](Papers/arxiv_2604_01402/FeedbackControl.lean) live in the library modules:

- `PaperLib.Probability.LevyProcess.TwoSidedSkorokhod`
- `PaperLib.Probability.LevyProcess.TwoSidedRegulator`
- `PaperLib.Probability.LevyProcess.ReflectedOde`
