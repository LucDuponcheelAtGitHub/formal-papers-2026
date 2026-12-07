# The Traveling Wave Solutions of the 1D Hyperbolic Keller–Segel Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors:** Xin Liu, William Kyle Barker
**Source:** `arXiv:2608.12226` ([https://arxiv.org/abs/2608.12226](https://arxiv.org/abs/2608.12226))
**Namespace:** `Papers.arxiv_2608_12226`

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of the stationary and traveling-wave
classification for the one-dimensional hyperbolic Keller–Segel system with logistic/quorum
sensitivity:

$$\partial_t \sigma + \partial_x\bigl(\sigma(1 - \sigma)\,\partial_x S\bigr) = 0, \qquad -\partial_{xx} S + S = \sigma,$$

with one-sided left far-field state $\sigma(-\infty) = S(-\infty) = \sigma_\infty \in [0, 1]$,
under the distributional entropy inequality `(2.4)` (`eq:entropy_inequality`). All definitions,
intermediate lemmas, propositions, main theorems (Theorem 1.1, Theorem 1.2, and Remark 1.3), and
formalization notes counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Four discrepancies in `arXiv:2608.12226` — chiefly a sign inversion in the shock entropy jump
inequality `(2.10)` (`eq:RH-3`) relative to the distributional entropy inequality `(2.4)`
(`eq:entropy_inequality`), which reverses the jump admissibility signs in `prop:jump-entropy`,
Theorem 1.1(1) ($A_0 \ge 0$), `prop:no-jump-tw`, `prop:rg-jump-tw`, and `prop:lg-jump-tw`,
together with three localized discrepancies in asymptotic inequalities and a branch equation
citation — are documented in `## Formalization Notes`, with sharp amended theorems in the main
modules and machine-checked counterexamples on genuine solutions in
`ErrataCounterexamples.lean`.

## Section-to-Module Map

| Paper section / result | Lean module | Key declarations |
|---|---|---|
| Section 1.1, 2 (`sys:hyperbolicKS`, `eq:entropy_equality`, `eq:entropy_inequality`, `prop:jump-entropy`, symmetries) | `Defs.lean` | `IsClassicalHKS`, `smooth_entropy_equality`, `distributionalEntropyPairing`, `SatisfiesDistributionalEntropyIneq`, `distributional_entropy_pairing_single_jump`, `shock_entropy_dissipation_of_distributional_single_jump`, `HasAdmissibleJump`, `prop_jump_conditions`, `hasRHJump_and_kruzkov_iff_admissible`, `hasConvexEntropyJump_of_admissible`, `IsEntropyTravelingWave`, `IsLeftFarField`, `IsOneSidedTravelingSemiWave`, `IsEntropyTravelingWave.flux_eq_const`, `IsEntropyTravelingWave.complement`, `IsEntropyTravelingWave.reflect` |
| Section 1.3 (`thm:stn-sol`), 3.1, 3.2, 5.2 (Stationary solutions) | `Stationary.lean` | `vacuumStationarySigma`, `vacuumStationaryS`, `nonVacuumStationaryTypeISigma`, `nonVacuumStationaryTypeIISigma`, `vacuum_typeI_to_typeII_jump`, `vacuum_typeII_no_second_jump`, `nonVacuum_typeIII_to_typeI_jump`, `nonVacuum_typeIII_to_typeII_jump`, `thm_stationary_solutions_vacuum`, `thm_stationary_solutions_nonvacuum`, `thm_stationary_solutions` |
| Section 4.1 (`prop:no-jump-tw`, `lm:no-asymptotic-vaccum`, vacuum ODE) | `VacuumJumps.lean` | `vacuum_zero_flux`, `vacuum_active_relation`, `no_typeB_jump_vacuum`, `prop_no_jump_tw`, `lm_no_asymptotic_vacuum`, `vacuum_ode_cosh_sinh_Icc`, `left_vacuum_exp_profile`, `vacuum_ode_pos_growth_on_Ioi`, `vacuum_ode_neg_growth_on_Ioi` |
| Section 4.2.1 (`lm:S-Y-cnt-global`, `lm:asymptotic-S-Y-cnt`, `prop:tw-cnt`) | `VacuumRightGoing.lean` | `rightActiveVF`, `lm_S_Y_cnt_global`, `lm_asymptotic_S_Y_cnt`, `rightContSigma`, `rightContS`, `prop_rightGoing_continuous_tw` |
| Section 4.2.2 (`prop:rg-jump-tw`, jump exclusion and uniqueness for $c > 0$) | `VacuumRightGoingJump.lean` | `existsUnique_rightActive_global_of_init`, `rightActiveJumpS`, `rightActiveJumpY`, `rightJumpSigma`, `rightJumpS`, `prop_rightGoing_jump_tw`, `no_active_to_vacuum_jump_of_pos`, `at_most_one_jump_of_pos` |
| Section 4.3 (`prop:lg-cnt-tw`, `prop:lg-jump-tw`, jump exclusion and uniqueness for $c < 0$) | `VacuumLeftGoing.lean` | `leftActiveVF`, `existsUnique_leftActive_global`, `leftActive_exp_bounds_self`, `leftContSigma`, `leftContS`, `prop_leftGoing_continuous_tw`, `leftJumpSigma`, `leftJumpS`, `prop_leftGoing_jump_tw`, `no_vacuum_to_active_jump_of_neg`, `vacuum_after_jump_leftGoing`, `no_second_active_region_leftGoing`, `at_most_one_jump_of_neg` |
| Section 5.3 (`lm:no-trivial-point` through `prop:tw-nv-cnt`) | `NonVacuumContinuity.lean` | `lm_no_trivial_point`, `lm_cnt_trivial_point`, `lm_no_trivial_eq_point`, `lm_no_crossing_asymptotics`, `lm_no_jump_tw_nv`, `prop_tw_nv_cnt`, `hasDerivAt_deriv_S_of_nonVacuum` |
| Section 5.3.1–5.3.4 (Algebraic flux branches & integral curves) | `NonVacuumCurves.lean` | `sigmaBranchPos`, `sigmaBranchNeg`, `dampedLowerSlope`, `existsUnique_damped_integralCurve`, `existsUnique_antidamped_integralCurve`, `exists_global_profile_of_integralCurve` |
| Section 5.3.1–5.3.4 (`prop:tw++`, `prop:tw+-`, `prop:tw-+`, `prop:tw--`) | `NonVacuumWaves.lean` | `eq_012_tw_nv`, `eq_013_tw_nv_repaired`, `integralCurvePP`, `integralCurvePM`, `integralCurveMP`, `integralCurveMM`, `prop_tw_pos_pos`, `prop_tw_pos_neg`, `prop_tw_neg_pos`, `prop_tw_neg_neg`, `tw_pos_pos_asymptotic_slope_gap`, `tendsto_ratio_tw_pos_pos_atTop` |
| Section 1.3 (`thm:tvl-sol`, `remark:thm`), 5.1 (`subsec:saturation-far-field`) | `MainTheorems.lean` | `remark_saturated_far_field_equivalence`, `remark_saturated_stationary_solutions`, `remark_saturated_traveling_waves`, `thm_traveling_wave_vacuum`, `thm_traveling_wave_nonvacuum`, `thm_traveling_wave_solutions`, `nonvacuity_witness_*` |
| Formalization notes counterexamples | `ErrataCounterexamples.lean` | `counterexample_eq_RH_3_and_thm_stn_sol_neg_A0`, `counterexample_stationary_two_jump_vacuum`, `counterexample_stationary_two_jump_nonvacuum_typeI`, `counterexample_stationary_two_jump_nonvacuum_typeII`, `counterexample_prop_rg_jump_tw_rarefaction`, `counterexample_prop_lg_jump_tw_rarefaction`, `counterexample_prop_tw_global_same_param_bound`, `counterexample_prop_tw_neg_global_same_param_bound`, `counterexample_prop_tw_pp_decoupled_global_exp_bound`, `counterexample_prop_tw_pp_actual_solution`, `counterexample_eq_013_tw_nv`, `counterexample_prop_tw_mp_wrong_branch`, `counterexample_prop_tw_mp_concrete_point`, `counterexample_cnt_tw_l_012` |

## Upstream Carrier Reuse

- Conservation-law entropy pairs (`TauCeti.PDE.kruzkovEntropy`, `TauCeti.PDE.kruzkovFlux`,
  `TauCeti.PDE.IsSmoothConvexEntropyPair`) from `PaperLib.Analysis.PDE.ConservationLaw`, and
  shock entropy dissipation (`MeasureTheory.SatisfiesShockEntropyDissipation`) from
  `PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation`.
- Global ODE continuation, compact exit, and uniqueness (`ODE.IsForwardODESolIco`,
  `ODE.IsLocalForwardODESol`, `ODE.IsGlobalForwardODESol`,
  `ODE.exists_globalForwardODESol_or_compact_exit`, `ODE.eqOn_Icc_of_locallyLipschitzOn`) from
  `PaperLib.Analysis.ODE.CompactExit`.

## Formalization Notes

The notes below record four discrepancies encountered in the compiled LaTeX source of
`arXiv:2608.12226` (*"The traveling wave solutions of the 1D hyperbolic Keller-Segel equations"*,
Xin Liu and William Kyle Barker, `main.tex`). Each discrepancy is
accompanied by a machine-checked Lean counterexample on genuine traveling-wave solutions in
`ErrataCounterexamples.lean` and a sharp amended theorem in the main modules.

---

### 1. Sign of the shock entropy jump inequality `eq:RH-3` and Proposition `prop:jump-entropy`, with downstream sign reversals in Theorem 1.1(1), Sections 3.1–3.2, 4.1–4.3, and 5.2

- **Compiled source location (`arXiv:2608.12226`, `main.tex`):**
  - Section 2, equation `eq:RH-3` (L268) and Proposition `prop:jump-entropy` (`eq:jump-3`,
    L245–L248, L277, L303, L309).
  - Downstream consequences relying directly on `eq:jump-3`:
    - Theorem 1.1 item 1 (`thm:stn-sol`, L119–L133) and Section 3.1 (`eq:stn-18`–`eq:stn-24`,
      L401–L474): sign constraint $A_0 \le 0$ and single-jump uniqueness.
    - Section 3.2 (L614–L618) and Section 5.2 (L2200, L2280): exclusion of a second jump for
      $A_0 = 0$ and for non-vacuum stationary waves.
    - Section 4.1, Proposition `prop:no-jump-tw` (L810–L827, L852–L860): sign of $c$ for
      vacuum-to-active and active-to-vacuum jumps.
    - Section 4.2.2, Proposition `prop:rg-jump-tw` (L1756–L1809): right-going ($c > 0$) downward
      jump from active to vacuum.
    - Section 4.3.2, Proposition `prop:lg-jump-tw` (L1988–L2020): left-going ($c < 0$) upward
      jump from vacuum to active.
- **Mathematical discrepancy:**
  Integrating the distributional entropy inequality `eq:entropy_inequality` (L213),
  $$\partial_t \eta(\sigma) + \partial_x(\partial_x S\,q(\sigma)) +
    (\sigma - S)(q(\sigma) - g(\sigma)\eta'(\sigma)) \le 0,$$
  against a nonnegative test function $\psi \in C_c^1$ across a discontinuity curve $x = x(t)$
  with normal $\vec\nu = (1 + x'(t)^2)^{-1/2}(x'(t), -1)^T$ pointing into the left region
  ($x < x(t)$) yields, by integration by parts (`distributional_entropy_pairing_single_jump` and
  `shock_entropy_dissipation_of_distributional_single_jump` in `Defs.lean`), the standard Lax /
  Kružkov shock entropy dissipation inequality
  $$[[\partial_x S\,q(\sigma)]] - x'(t)[[\eta(\sigma)]] \le 0,$$
  not the negated expression $x'(t)[[\eta(\sigma)]] - [[\partial_x S\,q(\sigma)]] \le 0$ written
  in `eq:RH-3` (L268). Substituting $x'(t) = \partial_x S(1 - \sigma^+ - \sigma^-)$ and testing
  with Kružkov entropies $\eta_{\sigma_0}(\sigma) = |\sigma - \sigma_0|$ therefore gives the
  reversed admissibility sign in `eq:jump-3`:
  $$\partial_x S \ge 0 \quad \text{if } \sigma^+ > \sigma^-, \qquad
    \partial_x S \le 0 \quad \text{if } \sigma^+ < \sigma^-.$$
  (Equivalently, since $g(\sigma) = \sigma(1 - \sigma)$ is strictly concave, the characteristic
  speed $\lambda(\sigma) = \partial_x S\cdot g'(\sigma) = \partial_x S(1 - 2\sigma)$ satisfies
  the Lax shock condition $\lambda(\sigma^-) > s > \lambda(\sigma^+)$ iff
  $\partial_x S(\sigma^+ - \sigma^-) > 0$.) Under the distributional entropy inequality `(2.4)`:
  1. In Theorem 1.1(1) (`thm:stn-sol`) and Section 3.1, the vacuum stationary family
     `(eq:stn-first-kind)`–`(eq:stn-24)` is entropy-admissible precisely for $A_0 \ge 0$ (not
     $A_0 \le 0$). Moreover, a second jump after Type II is excluded precisely in the regime
     $A_0 e^{x_0} \ge 1/2$ ($C_0 \ge 0$), whereas admissible two-jump stationary solutions exist
     when $0 \le A_0 e^{x_0} < 1/2$ (including $A_0 = 0$ in Section 3.2).
  2. In Proposition `prop:no-jump-tw` (Section 4.1), a vacuum-to-active jump
     ($0 \to \sigma^+ \in (0, 1)$) forces $0 < c < \partial_\xi S(\xi_0)$, while an
     active-to-vacuum jump ($\sigma^- \in (0, 1) \to 0$) forces $\partial_\xi S(\xi_0) < c < 0$.
  3. Consequently, the single-jump profiles of Propositions `prop:rg-jump-tw` ($c > 0$) and
     `prop:lg-jump-tw` ($c < 0$) swap roles under `(2.4)`: right-going ($c > 0$) discontinuous
     waves jump upward from vacuum at $\xi = 0$ for arbitrary $A > c$ and continue globally in
     the active region, whereas left-going ($c < 0$) discontinuous waves transition continuously
     into the active region at $\xi_0$ and jump downward to vacuum at arbitrary $\xi_1 > \xi_0$.
     In both directions, every finite-jump vacuum traveling wave still has at most one jump.
  4. In Section 5.2 (`main.tex` L2200 and L2280), both single-jump non-vacuum stationary
     families (`eq:stn-nv-105`–`eq:stn-nv-206`, jumping at $S'(x_0) = 0$) remain valid entropy
     solutions, and a second jump back to Type III is still excluded, but the single-jump
     exclusion at $x_1 > x_0$ fails under `(2.4)`: after Type III $\to$ Type I ($\sigma = 0$),
     $S'(x_1) > 0$ permits an admissible second jump Type I $\to$ Type II ($0 \to 1$), and
     after Type III $\to$ Type II ($\sigma = 1$), $S'(x_1) < 0$ permits an admissible second
     jump Type II $\to$ Type I ($1 \to 0$).
  5. The continuous vacuum traveling waves (`prop:tw-cnt`, `prop:lg-cnt-tw`) and all non-vacuum
     traveling waves (`lm:no-jump-tw-nv`, `prop:tw-nv-cnt`, `prop:tw++`/`+-`/`-+`/`--`) remain
     valid unchanged.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `counterexample_eq_RH_3_and_thm_stn_sol_neg_A0` (evaluates `distributionalEntropyPairing`
    explicitly against $\psi(\xi) = ((\xi + 1)(1 - \xi))^2$ and the smooth convex entropy pair
    $(\sigma^2 / 2, \sigma^2 / 2 - 2\sigma^3 / 3)$, obtaining $+1/6 > 0$ at $A_0 = -1$ and
    $-1/6 < 0$ at $A_0 = 1$, disproving `SatisfiesDistributionalEntropyIneq` and
    `IsEntropyTravelingWave` for $A_0 = -1$ while proving admissibility for $A_0 = 1$ with
    $S'(0) = 1 > 0$).
  - `counterexample_stationary_two_jump_vacuum` (explicit admissible two-jump stationary wave
    with vacuum left far field at $A_0 = 0$, jumping at $x_0 = 0$ and $x_1 = 1$).
  - `counterexample_stationary_two_jump_nonvacuum_typeI` and
    `counterexample_stationary_two_jump_nonvacuum_typeII` (for every $\sigma_\infty \in (0, 1)$,
    explicit admissible two-jump stationary waves with non-vacuum left far field jumping
    $\sigma_\infty \to 0 \to 1$ and $\sigma_\infty \to 1 \to 0$ at $x_0 = 0$ and $x_1 = 1$,
    refuting the single-jump exclusions at `main.tex` L2200 and L2280).
  - `counterexample_prop_rg_jump_tw_rarefaction` (proves no right-going $c > 0$ vacuum entropy
    traveling wave can have a downward active-to-vacuum jump).
  - `counterexample_prop_lg_jump_tw_rarefaction` (proves no left-going $c < 0$ vacuum entropy
    traveling wave can have an upward vacuum-to-active jump).
- **Sharp amended statements (`Defs.lean`, `Stationary.lean`, `VacuumJumps.lean`,
  `VacuumRightGoingJump.lean`, `VacuumLeftGoing.lean`, `MainTheorems.lean`):**
  - `distributional_entropy_pairing_single_jump`,
    `shock_entropy_dissipation_of_distributional_single_jump`, and `prop_jump_conditions`
    derive the corrected shock entropy dissipation condition from `eq:entropy_inequality`.
  - `thm_stationary_solutions_vacuum` ($A_0 \ge 0$), `vacuum_typeII_no_second_jump`
    ($C_0 \ge 0 \iff A_0 e^{x_0} \ge 1/2$), `vacuum_typeIII_to_typeII_jump`,
    `nonVacuum_typeIII_to_typeI_jump`, `nonVacuum_typeIII_to_typeII_jump`, `prop_no_jump_tw`,
    `prop_rightGoing_jump_tw` ($A > c > 0$, upward jump at $0$), `at_most_one_jump_of_pos`,
    `prop_leftGoing_jump_tw` ($c < 0$, $\xi_0 < \xi_1$, downward jump at $\xi_1$), and
    `at_most_one_jump_of_neg`.

---

### 2. Global two-sided exponential inequalities in Propositions `prop:tw++`, `prop:tw+-`, `prop:tw-+`, `prop:tw--` and intermediate steps `013-tw-nv`–`014-tw-nv`

- **Compiled source location (`arXiv:2608.12226`, `main.tex`):**
  - Equation `013-tw-nv` (L2571) and equation `014-tw-nv` (L2576) in Section 5.3.1.
  - Proposition `prop:tw++` item 2, bullet 3 (L2646):
    $c_{1,++} e^{c_{1,++} \xi} < R_c(\xi),\, T_c(\xi) < c_{2,++} e^{c_{2,++} \xi}$ for all
    $\xi \in \mathbb{R}$.
  - Analogous bullets in Proposition `prop:tw+-` (L2734), Proposition `prop:tw-+` (L2784), and
    Proposition `prop:tw--` (L2833).
- **Mathematical discrepancy:**
  1. In `013-tw-nv` (L2571), the differential inequality
     $R_c + \frac{1}{4c} T_c \le \partial_\xi\bigl(T_c + \frac{1}{2c} R_c\bigr) < R_c + \frac{1}{2c} T_c$
     (`012-tw-nv`) is combined into the lower rate $\frac{1}{4c} + 2c$ instead of
     $\min\bigl(2c, \frac{1}{4c}\bigr)$ and the upper rate $\frac{1}{2c} + 2c$ instead of
     $\max\bigl(2c, \frac{1}{2c}\bigr)$. Because $R_c, T_c > 0$, the additive lower bound
     $\bigl(\frac{1}{4c} + 2c\bigr)\bigl(T_c + \frac{1}{2c} R_c\bigr)$ strictly exceeds the true
     derivative whenever $c = 1$ (indeed at every $\xi \in \mathbb{R}$).
  2. Integrating a two-sided differential inequality $\lambda_1 F \le F' \le \lambda_2 F$
     ($0 < \lambda_1 < \lambda_2$) from $0$ to $\xi$ reverses the inequalities for $\xi < 0$, so
     a single ordering $a_1 e^{\lambda_1 \xi} \le F(\xi) \le a_2 e^{\lambda_2 \xi}$ cannot hold
     simultaneously on both $\xi \ge 0$ and $\xi \le 0$ whenever $\lambda_1 \ne \lambda_2$.
     Furthermore, on any actual `prop:tw++` traveling-wave solution, the asymptotic exponential
     growth rate at $-\infty$ is strictly less than $1$ while the asymptotic growth rate at
     $+\infty$ equals $1$ (`tw_pos_pos_asymptotic_slope_gap`), so no single global bound
     $a_1 e^{\lambda_1 \xi} \le R_c(\xi) \le a_2 e^{\lambda_2 \xi}$ holds on all of $\mathbb{R}$
     even with decoupled prefactors and equal exponents $\lambda_1 = \lambda_2$.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `counterexample_prop_tw_global_same_param_bound` and
    `counterexample_prop_tw_neg_global_same_param_bound` (impossibility of the literal
    $c_1 e^{c_1 \xi} < f(\xi) < c_2 e^{c_2 \xi}$ and negative-sign global inequalities).
  - `counterexample_prop_tw_pp_decoupled_global_exp_bound` and
    `counterexample_prop_tw_pp_actual_solution` (impossibility of any decoupled global bound
    $a_1 e^{\lambda_1 \xi} \le R_c(\xi) \le a_2 e^{\lambda_2 \xi}$ on an actual `prop:tw++`
    solution at $c = 1, \sigma_\infty = 1/2, R_0 = 1$).
  - `counterexample_eq_013_tw_nv` (strict failure of the lower inequality in `013-tw-nv` at every
    $\xi \in \mathbb{R}$ on an actual `prop:tw++` solution at $c = 1, \sigma_\infty = 1/2$).
- **Sharp amended statements (`NonVacuumWaves.lean`):**
  - `eq_013_tw_nv_repaired` proves the sharp differential bounds with rates
    $\min\bigl(2c, \frac{1}{4c}\bigr)$ and $\max\bigl(2c, \frac{1}{2c}\bigr)$.
  - `prop_tw_pos_pos`, `prop_tw_pos_neg`, `prop_tw_neg_pos`, and `prop_tw_neg_neg` prove the
    sharp split two-sided exponential estimates on $\xi \ge 0$ and $\xi \le 0$ separately (with
    the two rates $\lambda_1 \le \lambda_2$ swapped on $\xi \le 0$).

---

### 3. Equation reference `\eqref{203-tw-nv}` in Proposition `prop:tw-+` item 2

- **Compiled source location (`arXiv:2608.12226`, `main.tex`):**
  - Section 5.3.3, Proposition `prop:tw-+`, item 2 (L2779): *"Consider the system of ODEs in
    `\eqref{008-tw-nv}` with `\eqref{203-tw-nv}`..."* (item 3 on L2788 correctly cites
    `\eqref{303-tw-nv}`).
- **Mathematical discrepancy:**
  In the `-+` regime ($c > 0$, $\sigma_\infty \in (0, 1)$, $T_c < 0$), equation `203-tw-nv`
  (L2708),
  $$\sigma_{\mathrm{203}}(T_c) = \frac{(T_c - c) - \sqrt{(c - T_c)^2 + 4 c T_c \sigma_\infty}}{2 T_c},$$
  selects the wrong root of the quadratic $p(\sigma) = 0$: it satisfies
  $\sigma_{\mathrm{203}}(T_c) > 1$ for every $c > 0$, $\sigma_\infty \in (0, 1)$, and $T_c < 0$,
  lying outside the physical density interval $[0, 1]$. For example, at $c = 1$,
  $\sigma_\infty = 1/2$, and $T_c = -1$, equation `203-tw-nv` evaluates to $1 + \sqrt{2}/2 > 1$,
  whereas equation `303-tw-nv` (`sigmaBranchPos`) evaluates to $1 - \sqrt{2}/2 \in (0, 1/2)$.
- **Lean counterexamples (`ErrataCounterexamples.lean`):**
  - `counterexample_prop_tw_mp_wrong_branch` (shows `1 < formula203 c σ_inf T` for all $c > 0$,
    $\sigma_\infty \in (0, 1)$, and $T < 0$, while `sigmaBranchPos c σ_inf T ∈ Ioo 0 σ_inf`).
  - `counterexample_prop_tw_mp_concrete_point` (exact closed-form evaluation at $c = 1$,
    $\sigma_\infty = 1/2$, $T = -1$).
- **Sharp amended statement (`NonVacuumWaves.lean`):**
  - `prop_tw_neg_pos` uses the intended branch `303-tw-nv` (`sigmaBranchPos`) throughout both
    items 2 and 3.

---

### 4. Intermediate exponential estimate `cnt-tw-l:012` near $\xi = 0^+$

- **Compiled source location (`arXiv:2608.12226`, `main.tex`):**
  - Section 4.3.1, proof of Proposition `prop:lg-cnt-tw`, equation `cnt-tw-l:012` (L1914–L1918):
    *"for some $0 < -2c < c_1$ and for all $\xi \in (0, \xi_1)$,"*
    $$-c_1 e^\xi < S_c,\, Y_c < 2 c e^\xi < 0, \qquad 1 - \frac{1}{2 e^\xi} < \sigma_c < 1 + \frac{c}{c_1 e^\xi}.$$
- **Mathematical discrepancy:**
  For any continuous left-going traveling wave of Proposition `prop:lg-cnt-tw` ($c < 0$), the
  initial data at $\xi = 0$ satisfy $S_c(0) = Y_c(0) = c$ and $\sigma_c(0) = 0$. Since $c < 0$,
  we have $2 c e^0 = 2 c < c = S_c(0) = Y_c(0)$ and $\sigma_c(0) = 0 < \frac{1}{2} = 1 - \frac{1}{2 e^0}$.
  By continuity at $\xi = 0$, all three inequalities $S_c(\xi) < 2 c e^\xi$,
  $Y_c(\xi) < 2 c e^\xi$, and $1 - \frac{1}{2 e^\xi} < \sigma_c(\xi)$ fail strictly on a right
  neighborhood $(0, \delta)$ of $0$. Integrating `cnt-tw-l:010` yields $S_c(\xi) + Y_c(\xi) < 2 c e^\xi$,
  from which the sharp individual upper bound is $Y_c(\xi) < S_c(\xi) < c e^\xi$ (since
  $S_c(\xi) > Y_c(\xi)$ from `cnt-tw-l:011`), giving $1 - e^{-\xi} < \sigma_c(\xi)$.
- **Lean counterexample (`ErrataCounterexamples.lean`):**
  - `counterexample_cnt_tw_l_012` (for every $c < 0$, exhibits $\delta > 0$ on which the actual
    Proposition `prop:lg-cnt-tw` solution `(leftContSigma c, leftContS c)` strictly violates all
    three inequalities on $(0, \delta)$).
- **Sharp amended statement (`VacuumLeftGoing.lean`):**
  - `leftActive_exp_bounds` and `leftActive_exp_bounds_self` prove the sharp global bounds
    $(2 c - 1) e^\xi < Y_c(\xi) < S_c(\xi) < c e^\xi < 0$ and
    $1 - e^{-\xi} < \sigma_c(\xi) < 1 - \frac{c}{(2 c - 1) e^\xi}$ for all $\xi > 0$, completing
    the global continuation proof of `prop_leftGoing_continuous_tw` unchanged.

## Source & Attribution

- **Title**: *The traveling wave solutions of the 1D hyperbolic Keller-Segel equations*
- **Author(s)**: Xin Liu, William Kyle Barker
- **Copyright**: Copyright © 2026 Xin Liu, William Kyle Barker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12226 (`arXiv:2608.12226v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, with four discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.
