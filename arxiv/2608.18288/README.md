# Anytime Solver Evaluation with a Normalized Signed Primal Integral and Explicit Reference Policies

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, instantaneous gap kernels, best-so-far step
trajectories, integral metrics, reference-policy comparisons, companion evaluation views,
logarithmic time reweightings, and hierarchical scalarization results from `arXiv:2608.18288v3`.

## Formalization Notes

### 1. Appendix D, Eq. (21) (`eq:lexico-condition`) — Contiguity Hypothesis for Multi-Step Scalarization Order Preservation

- **Source location**: `arXiv:2608.18288v3`, Appendix D (*Hierarchical Objectives as an
  Extended Example*), `sections/1-appendices.tex`, lines 244–248,
  Eq. (21) (`eq:lexico-condition`).
- **Formalization note**: For the scalarized objective $z(y) = M K(y) + C(y)$ with $M > 0$,
  primary integer count $K(y)$, and secondary continuous cost $C(y)$, Appendix D observes that for
  two solutions satisfying $K(y') = K(y) + 1$, $z(y) < z(y')$ holds iff $M > C(y) - C(y')$, and
  states
  $$M > \max\{C(y) - C(y') : K(y') = K(y) + 1\}$$
  as a sufficient condition to preserve lexicographic preference over an evaluated family $S$.
  While this inequality unconditionally preserves order on all unit-step pairs $K(y') = K(y) + 1$,
  extending it by telescoping sums to arbitrary pairs $K(y) < K(y')$ requires that every integer
  primary count strictly between $K(y)$ and $K(y')$ be attained by some element of $S$. When the
  evaluated set $S$ has a gap in its attained primary counts $K(S)$, the unit-step maximum places
  no bound on cost differences across the gap.
- **Counterexample under standing assumptions**
  (`Papers.arxiv_2608_18288.exists_noncontiguous_unitStep_insufficient` in
  `Papers/arxiv_2608_18288/Lexicographic.lean`): On $S = \{0, 1, 2\} \subseteq \mathrm{Fin}\, 3$
  with positive integer counts $K = (1, 3, 4) \ge 1$, positive costs $C = (100, 10, 9) > 0$, and
  multiplier $M = 2 > 0$, the unit-step difference set is the nonempty singleton
  $\{C(1) - C(2)\} = \{1\}$ with maximum $1 < 2 = M$, and solution $0$ is lexicographically
  preferred to solution $1$ ($K(0) = 1 < 3 = K(1)$), yet
  $z(1) = 2 \cdot 3 + 10 = 16 < 102 = 2 \cdot 1 + 100 = z(0)$.
- **Formalized statements** (`Papers/arxiv_2608_18288/Lexicographic.lean`):
  - `Papers.arxiv_2608_18288.lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`: unconditional
    order preservation on all unit-step pairs $K(y') = K(y) + 1$ in $S$.
  - `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_of_max_unitStepCostDiffs_lt`:
    full lexicographic order equivalence across $S$ under contiguous attained primary counts
    (`Papers.arxiv_2608_18288.IsContiguousResource (S : Set α) K`).
  - `Papers.arxiv_2608_18288.lexicoPrefers_iff_lexicoScalarObj_lt_on_iff`: exact
    necessary-and-sufficient characterization on an arbitrary (possibly non-contiguous) set $S$,
    namely $(C(y) - C(y')) / (K(y') - K(y)) < M$ for all $y, y' \in S$ with $K(y) < K(y')$.

## Source & Attribution

- **Title**: *Anytime Solver Evaluation with a Normalized Signed Primal Integral and Explicit
  Reference Policies - Extended Version*
- **Authors**: Florian Rascoussier, Romain Billot, Lina Fahed, and Christine Solnon
- **Copyright**: Copyright © 2026 Florian Rascoussier, Romain Billot, Lina Fahed, and Christine
  Solnon, retained under the Creative Commons Attribution 4.0 International license
- **Source**: https://arxiv.org/abs/2608.18288 (`arXiv:2608.18288v3`, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  stated in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_18288.lean` and
  `Papers/arxiv_2608_18288/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint. Mathematical definitions, properties, worked
  examples, and proofs were translated and formalized in Lean 4. No endorsement by, or affiliation
  with, the original authors or licensors is implied.

## Scope

Every declaration exported by `Papers.arxiv_2608_18288` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using no custom axioms, megatheorems, or
open-conjecture hypotheses:

- **Formalized mathematical content**: All definitions, analytic properties, integral identities,
  worked-example evaluations, limit theorems, and scalarization equivalences across Sections 2–4,
  Section 6, and Appendices A, B.3, C, and D, together with the structural properties underlying
  the sensitivity and complementarity analyses in Section 5 (coincidence of the signed max-form
  with Berthold's primal integral under post-fold references, score monotonicity and elimination of
  negative scores under reference folding, and monotonicity of the RQ3 complementarity contrast
  count across threshold grids).
- **Outside deductive formalization scope**: The empirical TDVRPTW solver-campaign run counts and
  pooled numerical benchmark tables in Section 5 and Appendix B.1–B.2 (Tables 3, 5, 6, 7, and 8),
  which summarize an external Zenodo dataset of 8,800 one-hour solver executions.

## Module Architecture and Section Mapping

All declarations reside in `namespace Papers.arxiv_2608_18288` and are re-exported through
`Papers/arxiv_2608_18288.lean`:

| Paper Section | Lean Module | Key Mathematical Content |
|:--- |:--- |:--- |
| §2.2, §3.1, §3.3, App. A.1, App. A.3 | `Papers/arxiv-2608.18288/GapKernels.lean` | Raw, Berthold, DIMACS, squeezed ($\varrho$), and signed max-form ($\varrho_B$) gaps on `ℝ` and `WithTop ℝ`; $\tanh(\frac{1}{2}\ln x)$ identity; monotonicity, scale invariance, log-symmetry, and non-translation-invariance; exact ranges `(-1, 1)` / `(-1, 1]` / `[-1, 1]`; $C^\infty$ smoothness and tangent $\varrho'(0) = 1/2$; $C^1$ regularity and second-derivative jump ($0$ vs. $-2$) of $\varrho_B$ at $x = 1$; `OrderIso` scale conversions and Table 4 landmarks. |
| §2.4, §3.1, §3.2, App. A.2 | `Papers/arxiv-2608.18288/Trajectories.lean` | External-checker candidate filtering, equal-time coalescing, best-so-far envelope `IncumbentTrace.trajectory` in `WithTop ℝ`, right-constancy, antitonicity, uniform and weighted step-function Bochner integration formulas, and the three Section 3.4 worked-example runs. |
| §3.2, §3.3, §3.4, App. A.1, App. A.2 | `Papers/arxiv-2608.18288/PrimalIntegral.lean` | `ascore` ($\Lambda$), `ascoreMax` ($\Lambda_B$), `bertholdScore`, `dimacsScore`, `dimacsScore100`, `rawMeanGap`, and `rawMeanGap?`; exact finite-sum evaluation; `(-1, 1]` bounds, DIMACS threshold saturation, empty-run and immediate-reference characterizations; dominance, scale invariance, horizon ranking-reversal, signed-area counterexamples, $\Lambda$ vs. $\Lambda_B$ ranking reversal, and exact rational verification of every cell of Table 2. |
| §3.5, §4.1–4.3, §5.1–5.3, App. A.2, App. B.3 | `Papers/arxiv-2608.18288/ReferenceAndViews.lean` | `panelEqualMean` vs. `runEqualMean`; folded analysis-time reference `postFoldRef` vs. frozen snapshots (nonnegativity, Berthold coincidence, strict score increase under reference strengthening); `rawFinalGap?`, `squeezedFinalGap`, `meanConvergenceCurve`, `weightedConvergenceCurve`, and `goalAttainmentCurve`; unweighted and weighted area identities; median non-commutativity witness; equal-integral distinct-endpoint/attainment witness; RQ3 threshold-grid monotonicity. |
| App. C | `Papers/arxiv-2608.18288/LogTimeWeighting.lean` | General `ascoreWeighted` and normalized `interruptionMeasure` (`IsProbabilityMeasure` and expectation identity); non-integrability of $1/t$ on $[0, \Gamma]$ and $1/(\Gamma - t)$ on $[0, \Gamma]$; early-weighted `ascoreLog` ($t_{\min} \to 0^+$ limit and `workedRun3` sign flip) and end-weighted `ascoreEnd` ($t_{\mathrm{cut}} \to 0^+$ endpoint convergence and late-improver separation). |
| §6.2, App. D | `Papers/arxiv-2608.18288/Lexicographic.lean` | Scalarization $z(y) = M K(y) + C(y)$, `LexicoPrefers`, unit-step and contiguous-spectrum order preservation, general difference-quotient characterization, gap-in-resource sharpness witness, non-universality of $M = 10n$, and secondary-cost invisibility under $\varrho$ as $M \to \infty$. |
