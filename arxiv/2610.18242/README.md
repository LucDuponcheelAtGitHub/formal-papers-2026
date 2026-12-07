# Formalization of `arXiv:2610.18242v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and analytical examples in *One-way
pressure-independent valves with hysteresis and chattering* (`arXiv:2610.18242v1`), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional
axioms and no `sorry`s.

## Source & Attribution

- **Title**: *One-way pressure-independent valves with hysteresis and chattering*
- **Author(s)**: Fabio Bagagiolo, Andrea Corli, Stefan Moreti, Massimiliano D. Rosini
- **Copyright**: Copyright © 2026 Fabio Bagagiolo, Andrea Corli, Stefan Moreti, Massimiliano D. Rosini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.18242 (`arXiv:2610.18242v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered content**: Every mathematical definition, lemma, proposition, theorem, remark, and
  analytical Riemann example in `arXiv:2610.18242v1` (Sections 2–7), including:
  - Isothermal Euler system, distributional weak and Lax–Kružkov entropy solutions
    (Definitions 2.1, 2.2), Lax curve geometry (Lemma 2.3, Definition 2.4), standard Riemann
    solver $\mathcal{RS}_{\mathrm{s}}$ wave speeds and traces (Propositions 2.5, 2.6, 2.8),
    and demand function $\overline{Q}$ (Lemma 2.7).
  - Global c-solutions of the coupled valve Cauchy problem, c-Riemann solvers, and coherence
    (Definitions 3.1, 3.3, 3.5, Remarks 3.2, 3.4).
  - Delayed-relay hysteresis operator $H$ (semigroup, causality, rate-independence, and dynamic
    behavior equivalence: Propositions 4.4, 4.6, Remarks 4.1–4.3, 4.5),
    $\mathbf{BV}_{\mathrm{loc}}$ preservation, pressure-independent valve coupling function $C$,
    fixed-point equivalence (Proposition 4.7), and the Section 7 open-relay variant.
  - Complete characterization of the incoherence domain $\mathsf{CH}^{\complement}$
    (Theorem 5.1), decomposition sets, Remarks 5.2 and 5.3 ($C \circ C$ failure of coupling
    admissibility), incoherence-region area formulas, monotonicity, and asymptotic limits
    (Proposition 5.4), and area minimization / equal-threshold boundary analysis (Remarks 5.5,
    5.6).
  - Section 6 Random Choice Method (RCM) scheme definitions (van der Corput sequence, spatial
    grid, adaptive CFL time step, cell and mode updates), analytical Riemann Examples 6.1–6.7,
    Subsection 6.4 equilibrium configuration, total-variation scaling, open-valve flux deviation
    functional $F$, and hysteresis-regime comparisons across Examples 6.8–6.11.
- **Non-theorem boundary**: Floating-point numerical plots and empirical convergence tables in
  Section 6 are numerical simulation outputs rather than formal theorem statements and are not
  reproduced as floating-point runs; all mathematical scheme definitions and analytical
  properties of Section 6 are formalized.
- **Source discrepancies**: Three verified mathematical discrepancies in `arXiv:2610.18242v1`
  (Proposition 2.6 item (I), Proposition 4.7, and Remark 5.6) are documented with compiling
  counterexamples and sharp repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

Root umbrella: [`Papers/arxiv_2610_18242.lean`](Papers/arxiv_2610_18242/) (all declarations live
in `namespace Papers.arxiv_2610_18242`).

| Module | Paper sections & main formalized results |
| :--- | :--- |
| `EulerDefs.lean` | §2.1–2.2: isothermal Euler system, weak/entropy solutions (Defs. 2.1–2.2), rarefaction/shock/Lax curves, intersection state definitions |
| `Defs.lean` | §2.3, §3: standard Riemann solver $\mathcal{RS}_{\mathrm{s}}$, demand function $\overline{Q}$, global c-solutions (Def. 3.1), c-Riemann solvers (Def. 3.3), coherence (Def. 3.5) |
| `ValveDefs.lean` | §4, §5, §6.1, §7: delayed-relay hysteresis operator $H$, valve coupling function $C$, valve c-Riemann solver $\mathcal{RS}_{\mathrm{c}}$, reference states, incoherence regions, RCM definitions, open-relay variant |
| `LaxCurves.lean` | §2.1–2.2: strict hyperbolicity, Rankine–Hugoniot relations, Lax curve regularity/monotonicity/limits (Lemma 2.3) |
| `IntersectionStates.lean` | §2.2: existence, uniqueness, and phase-space characterizations of $\hat{u}$, $\check{u}$, $u^a$, and $\bar{u}$ (Definition 2.4) |
| `DemandFunction.lean` | §2.3: $\mathbf{C}^1$ regularity, positivity, and upper/lower bounds of $\overline{Q}$ (Lemma 2.7) |
| `RiemannTraces.lean` | §2.3, §3.2: right-continuity, BV bounds, traces of $\mathcal{RS}_{\mathrm{s}}$, Propositions 2.5, 2.6 (with counterexample and repair), 2.8, Remark 3.4(iii)–(iv) |
| `EntropyDissipation.lean` | §2.1, §2.3: mechanical convex entropy pair, Lax shock dissipation inequalities, rarefaction derivatives, and 2D self-similar BV estimates |
| `RiemannEntropy.lean` | §2.1, §2.3: verification that $\mathcal{RS}_{\mathrm{s}}$ defines a distributional weak and entropy solution (Definitions 2.1, 2.2) |
| `CoupledSolutions.lean` | §3.1–3.2: BV regularity, trace limits, weak mass conservation, momentum-jump obstruction, global c-solution verification (Def. 3.1, Remark 3.4(i)), and coherence fixed-point equivalence |
| `RelayHysteresis.lean` | §4.1, §7: causality, rate-independence, semigroup and dynamic-behavior characterizations of $H$ (Propositions 4.4, 4.6, Remarks 4.1–4.3, 4.5), and Section 7 open-relay variant |
| `ValveSolver.lean` | §4.1–4.2: $\mathbf{BV}_{\mathrm{loc}}$ preservation under $\overline{Q}$, coupling-function admissibility of $C$, and Proposition 4.7 (with counterexamples and repaired equivalences) |
| `ReferenceStates.lean` | §5: Section 5 reference states $u_{*a}^+$, $u_{*0}^+$, $u_{*a0}^-$, depressed-cubic trigonometric parameterization, and shock helper identities |
| `Coherence.lean` | §5: Theorem 5.1 characterization of $\mathsf{CH}^{\complement}$, decomposition sets, Remark 5.2 hysteresis characterization, and Remark 5.3 ($C \circ C$ analysis) |
| `IncoherenceArea.lean` | §5: Proposition 5.4 exact 2D Lebesgue area formulas, derivatives, strict monotonicity, and asymptotic limits |
| `IncoherenceMinimization.lean` | §5: Remark 5.5 total-area minimization, strict region inclusions, and Remark 5.6 equal-threshold boundary analysis (with counterexample and measure-zero difference) |
| `Examples.lean` | §6: RCM discretization properties, Examples 6.1–6.7, Subsection 6.4 equilibrium, TV scaling, flux deviation functional $F$, and Examples 6.8–6.11 regime comparisons |

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled source of
F. Bagagiolo, A. Corli, S. Moreti, and M. D. Rosini, *One-way pressure-independent valves with
hysteresis and chattering*, `arXiv:2610.18242v1`
(`Bagagiolo-Corli-Moreti-Rosini-preprint.tex`), together with
the compiling counterexamples and sharp repaired statements formalized in Lean 4 under standard
Lean axioms.

### 1. Proposition 2.6, item (I) (Section 2.3, lines 436–452)

- **Printed statement**: Item (I) states $\rho_\ell \in (0, \rho^a]$ and
  $q_\ell \in \mathcal{BL}_2^{u_r}(\rho_\ell)$ as part of the characterization of states
  $u_\ell \in \Omega$ satisfying $\mathcal{RS}_{\mathrm{s}}[u_\ell, u_r](0^+) = u_\ell$ and
  $v(u_\ell) \in [0, a]$.
- **Discrepancy**: The backward 2-Lax curve $\mathcal{BL}_2^{u_r}$ is a real-valued function (so
  membership $q_\ell \in \mathcal{BL}_2^{u_r}(\rho_\ell)$ should be equality
  $q_\ell = \mathcal{BL}_2^{u_r}(\rho_\ell)$), and for $\rho_\ell \in (0, \check{\rho}(0, u_r))$
  the curve takes strictly negative values $\mathcal{BL}_2^{u_r}(\rho_\ell) < 0$, yielding
  $v(u_\ell) < 0$ and violating the requirement $v(u_\ell) \in [0, a]$.
- **Counterexample**: `Papers.arxiv_2610_18242.gammaPlusLiteral_counterexample` in
  `Papers/arxiv_2610_18242/RiemannTraces.lean` evaluates at $a = 1$, $u_r = (1, 0)$, and
  $u_\ell = (1/2, \mathcal{BL}_2^{u_r}(1/2))$, proving $u_\ell \in \Gamma^+_{\mathrm{lit}}(u_r)$
  while $v(u_\ell) = \log(1/2) < 0$, so $v(u_\ell) \notin [0, 1]$ and $u_\ell \notin \Gamma^+(u_r)$.
- **Repair**: Restricting item (I) to $\rho_\ell \in [\check{\rho}(0, u_r), \rho^a]$ and
  $q_\ell = \mathcal{BL}_2^{u_r}(\rho_\ell)$ (matching Figure 4 and (3.7)) yields the
  exact characterization `gammaPlus`, proved in `prop_loathe_iff` and `gammaPlus_wave_structure`
  (`Papers/arxiv_2610_18242/RiemannTraces.lean`).

### 2. Proposition 4.7 (Section 4.2, lines 1209–1264)

- **Printed statement**: For a global c-solution $(u, h)$ of the coupled Cauchy problem (3.1)
  (Definition 3.1) with initial datum $(u_o, h_o)$ and a fixed $t > 0$, the history-dependent
  hysteresis condition
  $$h(t) = H\bigl[\overline{Q}(u(\cdot, 0^-)), h_o\bigr](t), \qquad
    q(t, 0) = h(t) \min\bigl\{q_*, \overline{Q}(u(t, 0^-))\bigr\}, \qquad
    v(u(t, 0^+)) \le a$$
  is asserted to be equivalent to the instantaneous fixed-point condition
  $$C\bigl(u(t, 0^-), u(t, 0^+), h(t)\bigr) = \bigl(u(t, 0^-), u(t, 0^+), h(t)\bigr).$$
- **Discrepancies**:
  1. For the converse (instantaneous fixed-point condition $\implies$ history-dependent hysteresis
     condition), the fixed-point equation at a single time $t > 0$ constrains only the instantaneous
     values $(u(t, 0^-), u(t, 0^+), h(t))$ and cannot enforce agreement of $h(t)$ with the
     delayed-relay memory $H[\overline{Q}(u(\cdot, 0^-)), h_o](t)$ when
     $\overline{Q}(u(t, 0^-)) \in [q_*^-, q_*^+]$.
  2. For the forward implication (history-dependent hysteresis condition $\implies$ instantaneous
     fixed-point condition), applying the semigroup identity at $\tau = t$ requires left-continuity
     of $s \mapsto u(s, 0^-)$ on $(0, t]$; without left-continuity at $t$, $H$ can output $0$ while
     $h_{\mathrm{c}}(u(t, 0^-), 0) = 1$.
- **Counterexamples**:
  - `Papers.arxiv_2610_18242.prop_equi_counterexample` in `Papers/arxiv_2610_18242/ValveSolver.lean`
    constructs the constant-state global c-solution $u \equiv (3, 0)$ for $a = 2$, $q_*^- = 2$,
    $q_* = 3$, $q_*^+ = 4$ with initial datum $((3, 0), 1)$ and $h(0) = 1$, $h(t) = 0$ for $t > 0$.
    Since $\overline{Q}(3, 0) = 6 / e \in [2, 4]$, the instantaneous fixed-point condition holds at
    $t = 1$, whereas $H[\overline{Q}(u(\cdot, 0^-)), 1](1) = 1 \neq 0 = h(1)$.
  - `Papers.arxiv_2610_18242.relayHysteresis_not_fixedPoint_without_leftCont` in
    `Papers/arxiv_2610_18242/ValveSolver.lean` constructs a step input $u_\ell^0(s)$ jumping from
    $(1, 0)$ for $s < 1$ to $(6, 0)$ for $s \ge 1$ (with $a = 2, q_*^- = 2, q_*^+ = 4, h_o = 0$),
    for which $H[\overline{Q}(u_\ell^0), 0](1) = 0$ yet $h_{\mathrm{c}}(u_\ell^0(1), 0) = 1$.
- **Repairs**:
  - Under left-continuity of $s \mapsto u(s, 0^-)$ on $(0, t]$, the forward implication
    (history-dependent hysteresis condition $\implies$ instantaneous fixed-point condition) holds
    (`prop_equi_forward`).
  - The instantaneous fixed-point condition is equivalent pointwise (and a.e. in $t > 0$) to the
    instantaneous system with $h(t) = h_{\mathrm{c}}(u(t, 0^-), h(t))$
    (`prop_equi_instantaneous_iff`, `prop_equi_instantaneous_ae_iff`).
  - For the self-similar valve c-Riemann evolution $(u, h)$, the full history-dependent hysteresis
    condition holds for all $t > 0$ (equivalently for a.e. $t > 0$) if and only if
    $(u_\ell, u_r, h_o) \in \mathsf{CH}$ (`valveCRiemannEvolution_hysteresis_iff` in
    `Papers/arxiv_2610_18242/Coherence.lean`).

### 3. Remark 5.6 (Section 5, line 1772)

- **Printed statement**: Remark 5.6 states that if $q_*^- = q_*^+ = q_*$, then
  $\mathsf{CH}_{\ell, 0}^\complement(q_*^+) = \mathsf{CH}_{\ell, 1}^\complement(q_*^-, q_*^+)$.
- **Discrepancy**: In (5.2) (Section 5),
  $\mathsf{CH}_{\ell, 0}^\complement(q_*)$ imposes the non-strict upper bound $q \le q_*$, whereas
  $\mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$ imposes the strict upper bound $q < q_*$. Thus
  the two sets differ on the nonempty top horizontal segment
  $(0, \rho_{*a0}^+) \times \{q_*\}$.
- **Counterexample**: `Papers.arxiv_2610_18242.incoherenceLeftZero_sdiff_incoherenceLeftOne_witness`
  in `Papers/arxiv_2610_18242/IncoherenceMinimization.lean` shows that for every $a > 0$ and
  $q_* > 0$, $(\rho_{*a0}^+ / 2, q_*) \in
  \mathsf{CH}_{\ell, 0}^\complement(q_*) \setminus \mathsf{CH}_{\ell, 1}^\complement(q_*, q_*)$.
- **Repair**: `incoherenceLeftZero_eq_union_top`,
  `volume_incoherenceLeftZero_sdiff_incoherenceLeftOne`,
  `closure_incoherenceLeftOne_eq_closure_incoherenceLeftZero`, and
  `interior_incoherenceLeftZero_eq_incoherenceLeftOne` in
  `Papers/arxiv_2610_18242/IncoherenceMinimization.lean` show that the set difference is exactly
  $(0, \rho_{*a0}^+) \times \{q_*\}$, which has two-dimensional Lebesgue measure zero; hence the
  two regions have identical closures, interiors, and two-dimensional areas.
