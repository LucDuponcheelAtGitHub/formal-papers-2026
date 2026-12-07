# Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Forré, *Type-II Error Bounds for Test Supermartingales from
Lower-Tail Hypotheses* (`arXiv:2609.27766v1`).

## Source & Attribution

- **Title**: *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*
- **Author(s)**: Patrick Forré
- **Copyright**: Copyright © 2026 Patrick Forré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27766 (`arXiv:2609.27766v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, hypothesis, lemma, proposition, theorem, corollary, example, and
mathematical remark in `t2tsmg-ladder-arxiv-v1.tex`
(`arXiv:2609.27766v1`), including all seven rungs of the lower-tail ladder, Legendre–Fenchel
duality, the observable empirical-Bernstein rung, composite alternatives, the threshold-price
theorem, the implication/non-implication structure of Appendix A.11, and all quoted concentration
results of Appendix B, is formalized with zero `sorry`s.

Two minor source issues identified in `arXiv:2609.27766v1` (`cor:rung1`/`rem:jensenfloor` and
`thm:master`(c)) are documented under `## Formalization Notes` below together with compiling
counterexamples under all standing assumptions and their sharp repaired statements.

All paper-specific declarations live inside `namespace Papers.arxiv_2609_27766` and are
re-exported by `Papers/arxiv-2609.27766.lean`.

## Formalization Notes

1. **Sign reversal in conditional Jensen for Rung 1 (`cor:rung1`, `app:rung1`, `rem:jensenfloor`,
   `t2tsmg-ladder-arxiv-v1.tex:832–842,2775–2784,2824–2836`,
   `arXiv:2609.27766v1`)**: The preprint claims that under `hyp:cramer`
   ($\mathbb{E}_{\mathbb{P}_1}[E_n^{-s_0} \mid \mathcal{F}_{n-1}] \le \rho_n$) and the drift
   certificate inequality $\mathbb{E}_{\mathbb{P}_1}[L_n \mid \mathcal{F}_{n-1}] \ge c_n$
   (`eq:anchor`), $\kappa_n := \log \rho_n + s_0 c_n$ is nonnegative (and
   $\log(1/\rho_n) \le s_0 c_n$ in `rem:jensenfloor`), arguing that
   $\mathbb{E}_{\mathbb{P}_1}[E_n^{-s_0} \mid \mathcal{F}_{n-1}] \ge
   \exp(-s_0 \mathbb{E}_{\mathbb{P}_1}[L_n \mid \mathcal{F}_{n-1}]) \ge e^{-s_0 c_n}$.
   Because $-s_0 < 0$, the second inequality reverses when $\mathbb{E}_{\mathbb{P}_1}[L_n \mid
   \mathcal{F}_{n-1}] > c_n$, allowing $\kappa_n < 0$ for strictly slack drift certificates.
   `Papers.arxiv_2609_27766.counterexample_rung1_kappa_neg` in
   `Papers/arxiv-2609.27766/Counterexamples.lean` verifies this on the i.i.d. Bernoulli
   likelihood-ratio space `ℕ → Bool` ($\mu_0 = (1/4, 3/4)$, $\mu_1 = (3/4, 1/4)$,
   $c_n \equiv 1/100$, $s_0 = 1/2$, $\rho_n \equiv 9/10$). In `Papers/arxiv-2609.27766/RungOne.lean`,
   `rung1Kappa_nonneg_of_exact_drift` and `rung1_rate_le_drift` prove $\kappa_n \ge 0$ and
   $\log(1/\rho_n) \le s_0 c_n$ under exact conditional drift
   $\mathbb{E}_{\mathbb{P}_1}[L_n \mid \mathcal{F}_{n-1}] = c_n$, while `rung1Majorant` uses
   $\frac{s}{s_0} \max(\kappa_n, 0)$ on $[0, s_0]$ (agreeing with $\frac{s}{s_0}\kappa_n$ when
   $\kappa_n \ge 0$, `rung1Majorant_eq_of_nonneg`) so `isMajorant_rung1`, `rung1_typeII_bound`,
   `rung1_typeII_bound_of_combined`, and `rung1_typeII_bound_const` hold without restricting $c_n$.
2. **Missing right-continuity at $0$ in the optimizing-tilt criterion (`thm:master`(c),
   `t2tsmg-ladder-arxiv-v1.tex:575–586,2517–2525`,
   `arXiv:2609.27766v1`)**: Part (c) assumes $\Psi^{(t)}$ is finite, differentiable, and strictly
   convex only on the open interval $(0, s_{\max})$ with $\Psi^{(t)}(0) = 0$, which allows an
   upward jump at $0^+$ so that the unique interior critical point $s_t^\ast \in (0, s_{\max})$
   yields $s_t^\ast \Delta_t - \Psi^{(t)}(s_t^\ast) < 0$ while $s = 0$ achieves $0$.
   `Papers.arxiv_2609_27766.counterexample_master_interior_tilt_no_right_cont` in
   `Papers/arxiv-2609.27766/Counterexamples.lean` constructs an explicit `IsAggregate` witness
   with $\Psi^{(4)}(s) = 1 + 4 s^2$ ($s > 0$), $\Psi^{(4)}(0) = 0$. In
   `Papers/arxiv-2609.27766/MasterPrinciple.lean`, `master_optimising_tilt_interior`,
   `master_optimising_tilt_boundary`, and `master_optimising_tilt_zero` add right-continuity of
   $\Psi^{(t)}$ at $0$ (`ContinuousWithinAt (fun s ↦ (Ψ s).toReal) (Ici 0) 0`), which holds
   automatically for every concrete rung in Section 4.

## Module Map

### Paper Modules (`Papers/arxiv-2609.27766/`)

- `Papers/arxiv-2609.27766.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv-2609.27766/Defs.lean`: Section 2 (`sec:setup`) — filtered betting setting
  (`def:setting`, `ex:iidsetting`), wealth process, rejection time, type-I and type-II errors
  (`def:typeII`, `thm:typeI`, `lem:ordering`), drift certificates, anchored conditional CGF,
  predictable majorants, separate and combined deterministic aggregates (`def:main`,
  `rem:onlyaggregate`), and Legendre–Fenchel rate function (`def:rate`).
- `Papers/arxiv-2609.27766/MasterPrinciple.lean`: Sections 3.1–3.3, 6, 7 & Appendices A.1–A.3,
  A.13 — one-step lemma (`lem:onestep`), tilted test supermartingale, master principle
  (`thm:master`(a)–(e)), homogeneous and i.i.d. product form (`cor:iid`), composite alternatives
  (`prp:composite`), and threshold-price / second-order bound (`prp:price`).
- `Papers/arxiv-2609.27766/DualityHelpers.lean`,
  `Papers/arxiv-2609.27766/DualityBoundary.lean`,
  `Papers/arxiv-2609.27766/Duality.lean`: Section 3.4 & Appendix A.4 — Donsker–Varadhan /
  Legendre–Fenchel duality (`prp:duality`), KL-divergence minimization over tilted probability laws,
  and boundary / steepness behavior (`rem:steep`).
- `Papers/arxiv-2609.27766/RungOne.lean`: Section 4.1 & Appendix A.5 — Rung 1 (`hyp:cramer`,
  `cor:rung1`), drift-free and constant-$\rho$ forms (`rem:rung1nodrift`, `rem:rung1-horizon`),
  null-measure Jensen floor (`rem:jensenfloor`), likelihood-ratio-free and harmonic-rate regimes
  (`rem:lrfree`, `rem:uniformity`), and equivalent forms of Cramér's condition
  (`prp:cramer-equiv`).
- `Papers/arxiv-2609.27766/RungTwo.lean`,
  `Papers/arxiv-2609.27766/RungTwoDoublePrime.lean`,
  `Papers/arxiv-2609.27766/RungTwoPrime.lean`: Section 4.2 & Appendix A.5 — constant $c_p$
  (`lem:cp`), Rung 2 (`hyp:crash`, `lem:maj-crash`, `cor:rung2`, `rem:rung2-regimes`), failure of
  $p = 1$ and sharpness of exponent $q$ (`prp:p1-fails`), Rung $2''$ (`hyp:crash2`, `cor:rung2pp`,
  `rem:rung2pp`, `rem:optional`), and Rung $2'$ $L \log L$ moment (`rem:rung2prime`).
- `Papers/arxiv-2609.27766/RungThree.lean`: Section 4.3 & Appendix A.6 — monotonicity of the
  Bennett quotient (`lem:elem`), Rung 3 (`hyp:freedman`, `cor:rung3`), Bernstein moments from a
  wealth floor (`lem:floor-bernstein`, `rem:rung3prime`), horizon dichotomy (`rem:dichotomy`),
  Fan–Grama–Liu sharper supermartingale bound (`rem:fgl`), and one-sided clipping (`ex:clipping`).
- `Papers/arxiv-2609.27766/RungFour.lean`: Section 4.4 & Appendix A.7 — Rung 4 (`hyp:subgauss`,
  `cor:rung4`) and optimal deterministic tilt analysis (`rem:factor2`).
- `Papers/arxiv-2609.27766/RungFourPrime.lean`: Section 4.4 & Appendix A.7 — Rung $4'$ via regular
  conditional distributions (`ProbabilityTheory.condDistrib`) and exponentially tilted conditional
  laws (`Measure.tilted`) (`hyp:tiltvar`, `cor:rung4p`), plus the two-point separation witness
  (`rem:tiltvar`).
- `Papers/arxiv-2609.27766/RungFive.lean`,
  `Papers/arxiv-2609.27766/RungFiveExamples.lean`: Section 4.5 & Appendix A.8 — Rung 5
  (`hyp:bounded`, `cor:rung5`(a)–(b)), predictable aggregation (`rem:predictable`), two-sided
  clipping (`ex:twosided`), betting e-variables (`ex:betting`), and exactness of the binary KL rate
  (`prp:bdd-sharp`).
- `Papers/arxiv-2609.27766/RungSix.lean`: Section 4.6 & Appendix A.9 — Rung 6 i.i.d. exact rate
  and Cramér large-deviation asymptotics (`hyp:iid`, `cor:rung6`) and existence of a positive
  exponent (`lem:positive`).
- `Papers/arxiv-2609.27766/ObservableRung.lean`: Section 5 & Appendix A.12 — ceiling hypothesis
  (`hyp:ceiling`), empirical-Bernstein floor and observable rejection time (`thm:empbern`), tuned
  deficit (`rem:eb`), and predictable empirical variance (`rem:eb-lil`).
- `Papers/arxiv-2609.27766/Implications.lean`: Appendix A.11 — all positive implications between
  rung hypotheses (`lem:implications`(a)–(f)).
- `Papers/arxiv-2609.27766/Counterexamples.lean`: Appendix A.11 & source-repair witnesses —
  non-implication counterexamples (`rem:notachain`, `lem:implications`(c), (f), (g)), compiling
  counterexamples for the two source issues in `## Formalization Notes`, and an intended-domain
  joint non-vacuity witness satisfying all standing assumptions and main ladder hypotheses
  simultaneously.

### Shared Foundation Modules (`PaperLib/Probability/LargeDeviations/`)

Reusable, paper-independent concentration inequalities proved under standard Lean axioms (covering
Appendix B of the paper):

- `PaperLib/Probability/LargeDeviations/SequentialDeviation.lean`: Bennett quotient
  monotonicity, Fan's cumulant inequality (`thm:app-fan`), binary Pinsker inequality
  (`thm:app-pinsker`), conditional Hoeffding's lemma (`thm:app-hoeffding`), and conditional
  expectation / `condLExp` exponential bridges.
- `PaperLib/Probability/LargeDeviations/CramerTail.lean`: Cramér's large-deviation upper and
  lower tail limits for i.i.d. real random variables (`thm:app-cramer`).
- `PaperLib/Probability/LargeDeviations/HoeffdingSupermartingale.lean`: Fan–Grama–Liu
  Hoeffding-type supermartingale inequality (`thm:app-fgl`) and Bernstein comparison.
