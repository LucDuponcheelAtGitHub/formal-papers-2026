# Shock Wavefronts for Parabolic Equations with Sign-Changing Diffusivity (`arXiv:2604.19595`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Diego Berti, Andrea Corli, and Luisa Malaguti,
*"Shock wavefronts for parabolic equations with sign-changing diffusivity"* (`arXiv:2604.19595`),
formalized from the compiled LaTeX source `BCM6_78.tex`
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on
`Mathlib` and `TauCeti`. All compiled definitions, lemmas, propositions, theorems, and remarks in
the paper are formalized, with two verified source statement discrepancies (`Proposition 3.1(iii)`
and `Proposition 5.1(ii)`) accompanied by formal counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Shock wavefronts for parabolic equations with sign-changing diffusivity*
- **Author(s)**: Diego Berti, Andrea Corli, Luisa Malaguti
- **Copyright**: Copyright © 2026 Diego Berti, Andrea Corli, Luisa Malaguti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19595 (`arXiv:2604.19595v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Upstream Libraries**: Uses `Mathlib` (distribution test functions `𝓓(Ω, ℝ)`, absolutely
  continuous functions, Picard–Lindelöf ODE theory, `ContDiff`, interval integration) and `TauCeti`
  (`TauCeti.Analysis.Distribution.DuBoisReymond` and
  `TauCeti.Analysis.Calculus.Deriv.CountableLevels`).
- **Namespace Isolation**: All formalization symbols reside strictly inside
  `Papers.arxiv_2604_19595`.
- **Source Notes**: Proposition 3.1(iii) and Proposition 5.1(ii) are formalized in their sharp repaired forms alongside concrete
  counterexamples to the literal printed claims; see [Formalization Notes](#formalization-notes) for details.

## Module Architecture

The top-level entry point [`Papers/arxiv_2604_19595.lean`](Papers/arxiv_2604_19595/) re-exports
the following 16 modules in dependency order:

1. [`Defs.lean`](Papers/arxiv_2604_19595/Defs.lean) — Standing hypotheses `(R)`, `(P)`, `(g)`, reflection symmetries
   ($u \mapsto 1 - u$), distributional traveling-wave and wavefront definitions, jump loci,
   admissible pairs, and admissible maps $\eta$ and $\zeta$.
2. [`SingularFluxODE.lean`](Papers/arxiv_2604_19595/SingularFluxODE.lean) — Existence, barrier comparison, uniqueness,
   strict speed monotonicity, $(1 - u)$-Lipschitz continuity, and critical-speed theory for
   $\dot{z} = -c - K(u)/z$ on $[b, 1]$.
3. [`FluxRegularity.lean`](Papers/arxiv_2604_19595/FluxRegularity.lean) — Distributional du Bois–Reymond argument,
   absolute continuity of $P \circ \varphi$, continuous extension of $P(\varphi)' + c\varphi$,
   Rankine–Hugoniot jump relations, and positive-diffusivity exclusion.
4. [`Generalities.lean`](Papers/arxiv_2604_19595/Generalities.lean) — Level-set constancy, sharp $C^2$ regularity on
   `regLocus`, classical equivalence, corner counterexample on $\partial I_0 \cap \mathrm{int}(I_*)$,
   and monotone derivative nonvanishing.
5. [`StepWaveProfiles.lean`](Papers/arxiv_2604_19595/StepWaveProfiles.lean) — Characterization of stationary ($c = 0$,
   $\varphi' = 0$ a.e.) piecewise-constant shock waves via finite step profiles.
6. [`SemiWavefronts.lean`](Papers/arxiv_2604_19595/SemiWavefronts.lean) — Singular first-order reduction
   $z(\mu) = D(\varphi(\xi))\varphi'(\xi)$ on the active locus.
7. [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) — Rankine–Hugoniot mismatch $\mathcal{F}(c, \varphi_\ell)$,
   unique shock speed $c^*(\varphi_\ell)$, continuity and strict antitonicity, minimal-speed state
   $\varphi_\ell^* = \max \mathcal{I}$, critical-speed and integral-supremum estimates, and
   hyperbolic Lax characteristic-speed inequalities.
8. [`ExtendedFlux.lean`](Papers/arxiv_2604_19595/ExtendedFlux.lean) — Continuous extension of $z$ across singular points,
   vanishing at constant plateaus and critical points, and reflection symmetry.
9. [`FluxIdentification.lean`](Papers/arxiv_2604_19595/FluxIdentification.lean) — Closure continuity of $z$ (`Lemma 4.1`),
   vanishing at asymptotic states (`Lemma 4.2`), and identification with `rightFluxSol` and
   `leftFluxSol`.
10. [`RightTravelTime.lean`](Papers/arxiv_2604_19595/RightTravelTime.lean) — Singular travel-time integral $T_\beta(u)$
    and canonical semi-wavefront profile on $(-\infty, 0)$.
11. [`RightSemiWavefront.lean`](Papers/arxiv_2604_19595/RightSemiWavefront.lean) — Existence, reachability of states in
    $[\beta, 1)$, and shift uniqueness of regular semi-wavefronts from $1$.
12. [`LeftSemiWavefront.lean`](Papers/arxiv_2604_19595/LeftSemiWavefront.lean) — Reflected left semi-wavefronts to $0$,
    Proposition 4.1 (`prop_twins_right`, `prop_twins_left`), Proposition 4.2 (`prop_2eta`), and
    nonexistence of regular wavefronts (`not_isRegularWavefront10`).
13. [`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean) — Classification of $\varphi' = 0$ a.e. shock
    wavefronts (`remark_2jumps`), speed-sign lemma (`lemma_signC`), and repaired necessity result
    (`prop_necess`).
14. [`ShockWavefronts.lean`](Papers/arxiv_2604_19595/ShockWavefronts.lean) — Glued shock profiles, converse gluing lemma
    (`lemma_converse`), structure of $\mathcal{I}$ (`prop_necess2`, `remark_struttura_I`), the full
    three-case dichotomy `theorem_main`, and introduction remarks.
15. [`InvasionParameters.lean`](Papers/arxiv_2604_19595/InvasionParameters.lean) — Explicit algebraic and analytic
    parameter theory for the Section 2 isolated–grouped invasion model.
16. [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) — Section 2 theorems (`lemma_invasion_conditions`,
    `prop_A`, `remark_P1_le_Palpha`, `prop_emm`, `prop_jump`, `remark_jump_critical_omega`,
    `prop_interval_c`) and the concrete invasion-model witness `prop_necess_erratum_counterexample`.

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2604_19595`.

| Paper item (`BCM6_78.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Hypotheses `(R)`, `(P)`, `(g)` (`L146`–`158`) | `diffusivity`, `IsConditionR`, `IsOrderedThresholds`, `IsConditionP`, `IsConditionG` | [`Defs.lean`](Papers/arxiv_2604_19595/Defs.lean) |
| Theorem 1.1 (`\label{t:main}`, `L252`) | `theorem_main_part1`, `theorem_main_part2`, `theorem_main_part3`, `theorem_main` | [`ShockWavefronts.lean`](Papers/arxiv_2604_19595/ShockWavefronts.lean) |
| Regular wavefront exclusion (`L232`) | `not_isRegularWavefront10` | [`LeftSemiWavefront.lean`](Papers/arxiv_2604_19595/LeftSemiWavefront.lean) |
| Intro tail/head shocks & minimal speed (`L399`–`474`) | `exists_shockWavefront_zero_tail`, `exists_shockWavefront_one_head`, `not_isShockWavefront10_of_integral_diffusivity_neg`, `speed_eq_zero_and_ae_deriv_zero_of_integral_diffusivity_eq_zero`, `exists_minSpeed_shockWavefront` | [`ShockWavefronts.lean`](Papers/arxiv_2604_19595/ShockWavefronts.lean), [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) |
| Invasion model & Lemma 2.1 (`\label{l:la}`, `L519`) | `invasionDiffusivity`, `invasionPotential`, `invasionReaction`, `IsInvasionReactionAdmissible`, `lemma_invasion_conditions`, `lemma_invasion_conditions_potential` | [`InvasionParameters.lean`](Papers/arxiv_2604_19595/InvasionParameters.lean), [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Proposition 2.1 (`\label{prop:A}`, `L534`) | `prop_A`, `invasionInterval`, `invasionEta` | [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Remark 2.1 (`\label{r:P1alpha}`, `L651`) | `remark_P1_le_Palpha` | [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Proposition 2.2 (`\label{p:emm}`, `L672`) | `prop_emm`, `exists_admissibleShockPair_diffusivity_eq_iff` | [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Proposition 2.3 & Remark 2.2 (`\label{p:jump}`, `L716`–`743`) | `prop_jump`, `remark_jump_critical_omega`, `invasion_critical_omega_summary` | [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Proposition 2.4 (`\label{p:interval-c}`, `L756`) | `prop_interval_c` | [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Definition 3.1 & Remark 3.1 (`\label{d:regular-shock}`, `L791`) | `IsWaveProfile`, `IsTravelingWave`, `IsRegularTravelingWave`, `IsShockTravelingWave`, `IsClassicalTravelingWave`, `jumpPoints`, `contLocus`, `posDiffLocus`, `negDiffLocus`, `zeroDiffLocus` | [`Defs.lean`](Papers/arxiv_2604_19595/Defs.lean) |
| Remarks 3.2–3.3 (`\label{r:I0}`, `L815`–`848`) | `IsTravelingWave.reaction_eq_zero_of_eqOn_const`, `IsWaveProfile.eq_of_isPreconnected_subset_zeroDiffLocus`, `IsTravelingWave.diffusivity_and_reaction_eq_zero_of_mem_interior_zeroDiffLocus` | [`Generalities.lean`](Papers/arxiv_2604_19595/Generalities.lean) |
| Proposition 3.1(i)–(ii) & Remark 3.4 (`\label{p:Pconditions}`, `L853`–`915`) | `IsTravelingWave.absolutelyContinuousOnInterval_potential_comp`, `IsTravelingWave.contDiffOn_potential_comp_contLocus`, `IsTravelingWave.exists_continuousOn_flux_add_convection`, `not_isShockTravelingWave_of_ae_diffusivity_pos`, `IsTravelingWave.speed_eq_at_jumpPoint` | [`FluxRegularity.lean`](Papers/arxiv_2604_19595/FluxRegularity.lean) |
| Proposition 3.1(iii) (`L858`, repaired + counterexample) | `regLocus`, `IsTravelingWave.contDiffOn_regLocus`, `not_contDiffOn_interior_contLocus_counterexample` | [`Generalities.lean`](Papers/arxiv_2604_19595/Generalities.lean) |
| Lemma 3.1 (`\label{l:Dphine0}`, `L919`) | `IsTravelingWave.deriv_ne_zero_of_reaction_ne_zero`, `IsTravelingWave.deriv_neg_of_antitoneOn` | [`Generalities.lean`](Papers/arxiv_2604_19595/Generalities.lean) |
| Proposition 3.2 (`\label{p:tratti}`, `L927`) | `stepWaveProfile`, `isShockTravelingWave_and_ae_deriv_eq_zero_iff`, `isShockWavefront10_and_ae_deriv_eq_zero_iff` | [`StepWaveProfiles.lean`](Papers/arxiv_2604_19595/StepWaveProfiles.lean) |
| First-order reduction (`\label{e:z}`, `L963`–`977`) | `activeWaveLocus`, `rawFluxProfile`, `IsRegularTravelingWave.hasDerivAt_rawFluxProfile` | [`SemiWavefronts.lean`](Papers/arxiv_2604_19595/SemiWavefronts.lean) |
| Lemma 4.1, Remark 4.1, Lemma 4.2 (`\label{l:extended}`, `L978`–`1048`) | `extendedFluxProfile`, `IsRegularTravelingWave.continuousOn_extendedFluxProfile`, `IsRegularTravelingWave.extendedFluxProfile_gamma_eq_zero_of_const_interval`, `IsRegularSemiWavefrontFrom1.extendedFluxProfile_one_eq_zero`, `IsRegularSemiWavefrontTo0.extendedFluxProfile_zero_eq_zero` | [`ExtendedFlux.lean`](Papers/arxiv_2604_19595/ExtendedFlux.lean), [`FluxIdentification.lean`](Papers/arxiv_2604_19595/FluxIdentification.lean) |
| Proposition 4.1 (`\label{p:twins}`, `L1049`) | `prop_twins_right`, `prop_twins_left`, `rightFluxSol`, `leftFluxSol` | [`LeftSemiWavefront.lean`](Papers/arxiv_2604_19595/LeftSemiWavefront.lean), [`RightSemiWavefront.lean`](Papers/arxiv_2604_19595/RightSemiWavefront.lean), [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) |
| Proposition 4.2 (`\label{p:2eta}`, `L1141`) | `prop_2eta`, `pos_speed_of_isRegularSemiWavefrontFrom1To`, `neg_speed_of_isRegularSemiWavefrontTo0From` | [`LeftSemiWavefront.lean`](Papers/arxiv_2604_19595/LeftSemiWavefront.lean) |
| Remark 5.1 (`\label{rem:2jumps}`, `L1182`) | `oneJumpStepProfile`, `twoJumpStepProfile`, `remark_2jumps` | [`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean) |
| Lemma 5.1 (`\label{l:signC}`, `L1213`) | `lemma_signC` | [`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean) |
| Proposition 5.1 (`\label{prop:necess}`, `L1233`, repaired + counterexample) | `prop_necess` ([`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean)), `prop_necess_erratum_counterexample` ([`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean)) | [`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean), [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean) |
| Definition 5.1, Proposition 5.2, Remark 5.2 (`\label{d:admissible}`, `L1276`–`1335`) | `IsAdmissibleShockPair`, `admissibleInterval`, `admissibleRightInterval`, `admissibleMap`, `admissibleInvMap`, `prop_necess2`, `remark_struttura_I` | [`Defs.lean`](Papers/arxiv_2604_19595/Defs.lean), [`ShockWavefronts.lean`](Papers/arxiv_2604_19595/ShockWavefronts.lean) |
| Gluing, Lemma 5.2, speed curve (`L1342`–`1540`) | `gluedShockProfile`, `lemma_converse`, `shockMismatch`, `shockSpeed`, `continuousOn_shockSpeed`, `strictAntiOn_shockSpeed` | [`ShockWavefronts.lean`](Papers/arxiv_2604_19595/ShockWavefronts.lean), [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) |
| Proposition 5.3 & Remarks 5.3–5.4 (`\label{prop:c*_bounds}`, `L1547`–`1650`) | `prop_cStar_bounds`, `shockSpeed_zero_bounds_of_potential_beta_eq`, `shockSpeed_alpha_bounds_of_potential_one_eq`, `shockSpeed_zero_pos_of_potential_beta_lt`, `shockSpeed_admissibleInvMap_one_neg_of_potential_one_lt` | [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) |
| Hyperbolic counterpart & Lax inequalities (`L1653`–`1714`) | `combinedFluxSol`, `characteristicSpeed`, `neg_deriv_combinedFluxSol_eq_characteristicSpeed`, `slope_neg_combinedFluxSol_shockSpeed`, `characteristicSpeed_lt_self`, `lt_characteristicSpeed_self`, `lax_entropy_inequalities_interior` | [`SpeedBounds.lean`](Papers/arxiv_2604_19595/SpeedBounds.lean) |

## Formalization Notes

During the formalization of Diego Berti, Andrea Corli, and Luisa Malaguti, *"Shock wavefronts
for parabolic equations with sign-changing diffusivity"* (`arXiv:2604.19595`, compiled source
`BCM6_78.tex`),
two minor statement discrepancies were identified between the printed proposition statements and
their proofs. Both are local, repairable discrepancies: we provide formal counterexamples under
all standing hypotheses under standard Lean axioms, formalize the sharp intended statements, and
complete all downstream proofs in the paper without modification.

### 1. Proposition 3.1(iii) (`\label{p:Pconditions}`, `BCM6_78.tex:858`)

- **Printed statement**: Under standing regularity condition `(R)`, a traveling-wave solution
  $\varphi$ on an open interval $I$ is asserted to satisfy $\varphi \in C^2(\mathrm{int}(I_*))$,
  where $I_* = I \setminus I_s$ is the continuity locus (`contLocus I φ`).
- **Discrepancy**: The proof (`BCM6_78.tex:880–884`) establishes $C^2$ regularity separately on
  $\mathrm{int}(I_0)$ and on $I_+ \cup I_-$, where $I_0 = \{\xi \in I_* : D(\varphi(\xi)) = 0\}$
  and $I_\pm = \{\xi \in I_* : \pm D(\varphi(\xi)) > 0\}$. It does not exclude corners at
  transition points $\xi_0 \in \partial I_0 \cap \mathrm{int}(I_*)$. Specifically, for the smooth
  potential $P(u) = (u - 1/2)^2$ and bistable-type smooth reaction $g(u) = 8 u (u - 1)$
  satisfying condition `(R)`, the stationary profile
  $$\varphi(\xi) = \frac{1}{2} + \frac{1}{\sqrt{2}} \left|\sin(\sqrt{2}\,\xi)\right|$$
  on $I = (-1/2, 1/2)$ with speed $c = 0$ defines a regular traveling wave with
  $I_* = (-1/2, 1/2)$ and $0 \in \mathrm{int}(I_*) \cap \partial I_0$, which fails to be
  differentiable (hence fails to be $C^2$) at $\xi = 0$.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2604_19595.not_contDiffOn_interior_contLocus_counterexample` in
  [`Generalities.lean`](Papers/arxiv_2604_19595/Generalities.lean) (using `counterexamplePotential`,
  `counterexampleReaction`, and `counterexampleProfile`).
- **Sharp repair**: Replace $\mathrm{int}(I_*)$ with the open regularity locus
  `regLocus P I φ = interior (zeroDiffLocus P I φ) ∪ posDiffLocus P I φ ∪ negDiffLocus P I φ`,
  matching the exact domain proved in `BCM6_78.tex:880–884`. This sharp statement is proved in
  `Papers.arxiv_2604_19595.IsTravelingWave.contDiffOn_regLocus` (along with
  `contDiffOn_potential_comp_regLocus`, `ode_of_mem_regLocus`, and
  `isRegularTravelingWave_iff_isClassicalTravelingWave_of_contLocus_eq_regLocus`). All downstream
  monotone traveling-wave and semi-wavefront arguments in Sections 4 and 5 invoke $C^2$ regularity
  on `posDiffLocus` and `negDiffLocus` (and constant intervals), so every subsequent theorem
  proceeds unchanged.

### 2. Proposition 5.1(ii) (`\label{prop:necess}`, `BCM6_78.tex:1238`)

- **Printed statement**: Assumes a shock wavefront $\varphi$ connecting $1$ to $0$ with
  $\varphi' \not\equiv 0$ a.e. under `(R)`, `(P)`, `(g)` and prints
  $(\varphi_\ell, \varphi_r) \in [0, \alpha] \times [0, \beta]$ with
  $(\varphi_\ell, \varphi_r) \neq (0, 1)$.
- **Discrepancy**: The proof (`BCM6_78.tex:1264–1268`) rules out $\varphi_\ell, \varphi_r \in
  (\alpha, \beta)$ and concludes $\varphi_\ell \in [0, \alpha]$ and $\varphi_r \in [\beta, 1]$.
  Printing `[0, β]` instead of `[β, 1]` on line 1238 is a typographical slip inconsistent with
  line 1268, Definition 5.1 (`\label{d:admissible}`, line 1276), and Theorem 1.1 (line 258). Using
  the Section 2 biological invasion parameters from Figure 2 (left: $D_i = 35$, $D_g = 8$,
  $\omega = 1/3$, $\alpha = 5/9$, $\beta = 7/9$, $\lambda_i = \lambda_g = 1/2$, $k_i = 3/2$,
  $k_g = 0$, $\gamma = 2/3$), the admissible shock wavefront with $\varphi_\ell = 5/9$ and
  $\varphi_r = 8/9 > \beta$ satisfies all hypotheses `(R)`, `(P)`, `(g)` and $\varphi' \not\equiv
  0$ a.e., while $\varphi_r \notin [0, \beta]$.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2604_19595.prop_necess_erratum_counterexample` in
  [`InvasionModel.lean`](Papers/arxiv_2604_19595/InvasionModel.lean).
- **Sharp repair**: Formalized in `Papers.arxiv_2604_19595.prop_necess` in
  [`ShockNecessity.lean`](Papers/arxiv_2604_19595/ShockNecessity.lean) with `IsAdmissibleShockPair P α β φ_l φ_r`
  ($(\varphi_\ell, \varphi_r) \in [0, \alpha] \times [\beta, 1]$ and $P(\varphi_\ell) =
  P(\varphi_r)$) and $(\varphi_\ell, \varphi_r) \neq (0, 1)$, matching the proof on line 1268 and
  all downstream arguments in Section 5 and Section 2.
