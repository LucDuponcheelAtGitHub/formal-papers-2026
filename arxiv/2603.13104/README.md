# Formalization of *The Bianchi IX Attractor in Modified Gravity* (`arXiv:2603.13104`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ester Beatriz, Everaldo M. Bonotto, and Phillipo Lappicy,
*The Bianchi IX attractor in modified gravity* (`arXiv:2603.13104`), proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2603_13104`
and exported through [`Papers/arxiv_2603_13104.lean`](Papers/arxiv_2603_13104/).

## Source & Attribution

- **Title**: *The Bianchi IX attractor in modified gravity*
- **Author(s)**: Ester Beatriz, Everaldo M. Bonotto, Phillipo Lappicy
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.13104 (`arXiv:2603.13104v1`); DOI: https://doi.org/10.1063/5.0333743; Journal of Mathematical Physics (Rank #112)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results Formalized

Every compiled mathematical definition, construction, proposition, lemma, and theorem in
`main.tex` is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or conjectures:

- **6D & 5D Misner Bianchi systems and Table 1 hierarchy** (`Defs.lean`, `Hierarchy.lean`):
  the 6D system,
  5D Misner system, linear conjugacy `misnerToSix` /
  `sixToMisner`, discrete `ℤ₂ × D₃` symmetries, Table 1 invariant strata (`BianchiI` through
  `BianchiIX`), Kasner circle `\label{defKC}`, Taub points `\label{Taubpoints}`, unstable arcs
  `\label{A_1}`, stable Kasner sets `\label{setS}`, `p_{VI₀}`, period-2 cycles,
  and `LRS^\pm` / `LRS_α` strata.
- **Bianchi Types `II`, `VI₀`, and `VII₀`** (`BianchiII.lean`, `BianchiVI0.lean`,
  `BianchiVI0Super.lean`, `BianchiVII0.lean`, `BianchiVII0Limit.lean`, `BianchiVII0Super.lean`,
  `BianchiVII0Full.lean`): complete limit-set classifications across `v ∈ (0, 1)` for Bianchi type
  `II`, `LRS^\pm`, Bianchi type `VI₀`,
  and Bianchi type `VII₀`, including supercritical backward unboundedness
  on `BianchiVII0Five`.
- **Global existence, asymptotic decay, and supercritical boundedness**
  (`GlobalExistence.lean`, `AsymptoticDecay.lean`, `GlobalBoundedness.lean`): monotone curvature
  functional `Δ = 3 |N₁ N₂ N₃|^{2/3}`, Schur and AM–GM bounds `-Δ ≤ Ω_k ≤ 1`
  and `Σ² ≤ 1 + Δ`, global forward existence on `[t₀, ∞)`
  for `v ∈ (0, 1)`, decay `Δ → 0`, asymptotic bounds on `Ω_k` and `Σ²`, and
  uniform forward boundedness for `v ∈ (1 / 2, 1)` (`lemma_bdd_bianchi5`, `lemma_bdd_bianchi6`).
- **Strong-stable manifold of `p_{VI₀}`**
  (`StrongStableChart.lean`, `StrongStableManifold.lean`): 5D/4D constraint chart, exact
  strong-stable eigenvector `e_{ss}` with eigenvalue `-3 / v`, hyperbolic
  exponential dichotomy, existence and `C²` regularity of `W^{ss}(p_{VI₀})`, and quadratic
  `Σ₋`-expansions.
- **Forward and repaired backward `LRS₁` dynamics** (`LRSInvariant.lean`,
  `LRSBackwardFlow.lean`, `LRSBackwardLeftCone.lean`, `LRSBackwardMiddle.lean`,
  `LRSBackwardSubQuarter.lean`, `LRSBackwardSeparatrix.lean`, `LRSBackwardClassification.lean`,
  `Errata.lean`): complete forward `(i)–(iii)` classification (`lrs1Set5_forward_subcritical`,
  `lrs1Set5_forward_critical`, `lrs1Set5_forward_supercritical`), standard-Lean-axioms refutations
  of four backward-time statement discrepancies in `\label{lem:LRS3d}` (`main.tex:1378–1379`; see
  [Formalization Notes](#formalization-notes)), and the sharp repaired backward classification
  `lrs1Set5_backward_critical_supercritical`, `lrs1Set5_backward_fiber_trichotomy`, and
  `lrs1Set5_backward_trichotomy`.
- **Generic exclusion and Supercritical Bianchi `IX` Attractor** (`Attractor.lean`): exclusion of `BianchiVII0` and `LRS^\pm` from `ω(γ)` for
  all `v ∈ (1 / 2, 1)` type `VIII`/`IX` solutions (`lem_generic_5d`, `lem_generic_6d`,
  generalizing the paper statement by omitting the superfluous non-`LRS` assumption), convergence of
  all supercritical type `IX` solutions to `BianchiI ∪ BianchiII` (`mainthm_bianchiIX5`,
  `mainthm_bianchiIX6`, plus positive-cone and `LRS` Taub-point corollaries), and joint non-vacuity
  witnesses (`bianchiIX_supercritical_nonvacuity_witness`, `lrs1Set5_nonvacuity_witness`).

## Formalization Notes

All forward-time results in Ester Beatriz, Everaldo M. Bonotto, and Phillipo Lappicy,
*The Bianchi IX attractor in modified gravity* (`arXiv:2603.13104`,
`main.tex`) — `\label{lem:genVIalpha}`, the forward part of `\label{lem:LRS3d}`, and the main theorem `\label{mainthm}` — hold as stated (with
`\label{lem:generic}` generalized in [`Attractor.lean`](Papers/arxiv_2603_13104/Attractor.lean) by omitting the unused
non-`LRS` assumption). As noted in `main.tex` (lines 2031 and 2120),
the backward-time behavior on $\mathcal{LRS}_1$ does not enter the proof of `\label{mainthm}`.

In the backward-time half of Lemma `\label{lem:LRS3d}` (`main.tex`,
lines 1378–1379), four details of the backward ($\tau_- \to -\infty$ / finite backward exit time)
asymptotics on $\mathcal{LRS}_1 \subseteq \mathbb{R}^5$ differ from the behavior of system
`\label{LRSIXeq}` under the constraint $4 N_1 N_2 = \Sigma_+^2 + N_1^2 - 1 > 0$ (`LRS1Set5`). All
four discrepancies are proved false under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2603_13104/Errata.lean),
paired with an explicit joint non-vacuity witness
`Papers.arxiv_2603_13104.lrs1Set5_nonvacuity_witness`, and the sharp repaired classification is
proved in [`LRSBackwardMiddle.lean`](Papers/arxiv_2603_13104/LRSBackwardMiddle.lean) and
[`LRSBackwardClassification.lean`](Papers/arxiv_2603_13104/LRSBackwardClassification.lean):

1. **Critical parameter $v = 1/4$ belongs to the finite-time blowup regime (`main.tex:1378`)**:
   The text groups $v = 1/4$ with $v \in (0, 1/4)$ as admitting a backward separatrix and
   $\mathrm{Q}_1$-convergent backward orbits. At $v = 1/4$ (and throughout $v \in [1/4, 1)$), the
   equilibrium $(1/(4v), 0)$ coincides with or lies at or to the left of $(1, 0)$ (so $\Sigma_+' < 0$
   off the boundary), and every solution starting in $\mathcal{LRS}_1$ blows up in finite backward
   time $T_{\min} < t_0$.
   - *Disproof*: `Papers.arxiv_2603_13104.erratum_lemLRS3d_critical_supercritical_no_backward_global`
     and `Papers.arxiv_2603_13104.erratum_lemLRS3d_critical_no_Q1_or_separatrix`.
   - *Sharp repair*: `Papers.arxiv_2603_13104.lrs1Set5_backward_critical_supercritical`.

2. **Sign of the sub-quarter separatrix equilibrium (`main.tex:1378`)**:
   For $v \in (0, 1/4)$, the statement writes $\lim_{\tau_- \to -\infty} (\Sigma_+, N_1, N_2) =
   (-1/(4v), 0, \infty)$. The third equilibrium computed in the proof (`main.tex:1426`) is
   $(+1/(4v), 0)$, so the backward separatrix satisfies $\Sigma_+(\tau_-) \to +1/(4v) > 1$ as
   $\tau_- \to -\infty$ rather than $-1/(4v)$.
   - *Disproof*: `Papers.arxiv_2603_13104.erratum_lemLRS3d_separatrix_sign`.
   - *Sharp repair*: `Papers.arxiv_2603_13104.lrs1Set5_backward_fiber_trichotomy`.

3. **Divergence $N_2 = N_3 \to +\infty$ on the $\mathrm{Q}_1$-basin (`main.tex:1378`)**:
   On the sub-separatrix region for $v \in (0, 1/4)$, the statement writes that solutions converge
   backward in $\mathbb{R}^5$ to $\mathrm{Q}_1 = (1, 0, 0)$ (implying $N_2 \to 0$). While the
   projected planar coordinates satisfy $(\Sigma_+, N_1) \to (1, 0)$ as $\tau_- \to -\infty$, the
   conserved quantity $U = \Sigma_+^2 + N_1^2 - 1 = 4 N_1 N_2$ (`lrsInvariant`) equals
   $4 N_1(t_0) N_2(t_0) > 0$ on $\mathcal{LRS}_1$; since $N_1 \to 0^+$, the constraint forces
   $N_2 = N_3 = U / (4 N_1) \to +\infty$ and $\alpha(\gamma) = \emptyset$ in $\mathbb{R}^5$.
   - *Disproof*: `Papers.arxiv_2603_13104.erratum_lemLRS3d_subQuarter_Q1_unbounded`.
   - *Sharp repair*: `Papers.arxiv_2603_13104.lrs1Set5_backward_subQuarter_Q1_of_U_lt` and
     `Papers.arxiv_2603_13104.lrs1Set5_backward_fiber_trichotomy`.

4. **Finite-time backward blowup and left-cone $-\infty$ sign (`main.tex:1378–1379`)**:
   Both items write blowup limits as infinite-time ($\tau_- \to -\infty$ at `main.tex:1378` and
   $\tau_- \to \infty$ at `main.tex:1379`) with $\Sigma_+ \to +\infty$ across the entire blowup
   regime. Because $\Sigma_+'$ grows cubically outside the bounded region, every backward blowup
   trajectory exists only on a maximal interval $(T_{\min}, \infty)$ with $T_{\min} < t_0$ and blows
   up as $t \to T_{\min}^+$. Moreover, inside the invariant left cone $\Sigma_+ < -1$,
   $N_1^2 / (-\Sigma_+)^3 \le v/3$ (`lrs1Set5_backward_leftInvariantCone_blowup`), trajectories
   blow up with $\Sigma_+(t) \to -\infty$ and $N_1, N_2, N_3 \to +\infty$ as $t \to T_{\min}^+$.
   - *Disproof*: `Papers.arxiv_2603_13104.erratum_lemLRS3d_blowup_finite_time_and_left_sign`.
   - *Sharp repair*: `Papers.arxiv_2603_13104.lrs1Set5_backward_trichotomy`.

## Module Architecture

- **Upstream dynamical-systems prerequisites**: `PaperLib.Analysis.ODE.TwoSidedLimit` (two-sided
  `ω`/`α`-limit sets extending `PaperLib.Analysis.Calculus.PoincareGradient`, Arzelà–Ascoli
  complete-orbit extraction, and LaSalle criteria), `PaperLib.Analysis.ODE.AutonomousFlow`, and
  `TauCeti.Dynamics.Flow.OfLipschitz`.
- **Paper modules (`Papers.arxiv_2603_13104`)**: `Defs`, `Hierarchy`, `BianchiII`, `BianchiVI0`,
  `BianchiVI0Super`, `BianchiVII0`, `BianchiVII0Limit`, `BianchiVII0Super`, `BianchiVII0Full`,
  `GlobalExistence`, `AsymptoticDecay`, `GlobalBoundedness`, `StrongStableChart`,
  `StrongStableManifold`, `LRSInvariant`, `LRSBackwardFlow`, `LRSBackwardLeftCone`,
  `LRSBackwardMiddle`, `LRSBackwardSubQuarter`, `LRSBackwardSeparatrix`,
  `LRSBackwardClassification`, `Errata`, and `Attractor`, aggregated in
  [`Papers/arxiv_2603_13104.lean`](Papers/arxiv_2603_13104/).
