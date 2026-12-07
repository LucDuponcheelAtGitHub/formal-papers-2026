# Macroscopic Loops in the Random Loop Model on Sparse Random Graphs (`arXiv:2604.20514`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Andreas Klippel, *"Macroscopic loops in the random loop model on sparse random
graphs"*, `arXiv:2604.20514v1` (2026-04-22), from `main.tex`.

## Source & Attribution

- **Title**: *Macroscopic loops in the random loop model on sparse random graphs*
- **Author(s)**: Andreas Klippel
- **Copyright**: Copyright © 2026 Andreas Klippel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20514 (`arXiv:2604.20514v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries in
`main.tex`—including the deterministic split--merge--rewire
analysis, finite-intensity Poisson differentiation formula, slice identity, small-set sparsity
verification for Erdős–Rényi graphs, bounded-degree configuration models, and random regular
graphs, finite-dimensional quantum-spin trace representation and log-convexity, abstract averaged
and pointwise criteria, concrete ensemble corollaries, and the acyclic/tree obstruction remark—are
formalized in full **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

A proof-step discrepancy concerning the pointwise loop-count upper bound `λ(ω) ≤ n` in the presence
of bars (`u < 1`) is documented in [Formalization Notes](#formalization-notes), accompanied by an explicit `K_2`
counterexample (`loopCount_bar_counterexample`) and unconditional seam-cutting and Poisson-thinning
replacements (`loopCount_le_card_add_card`, `expectedLoopCount_sub_le`,
`log_partitionFun_sub_le_of_le_one`, `le_log_partitionFun_sub_of_one_le`) under standard Lean
axioms so that every downstream theorem holds unconditionally.

## Module Map

| Module | Contents & Source Results |
| :--- | :--- |
| [`Papers/arxiv_2604_20514.lean`](Papers/arxiv_2604_20514/) | Root export importing all modules of the formalization. |
| [`LoopModel.lean`](Papers/arxiv_2604_20514/LoopModel.lean) | `LoopMark`, `GraphEdge`, `TimedConfig`, `HalfStrand`, `loopPermOn`, `loopCount`, `suppV`, `sliceAt`, `indPlus`/`indMinus`/`indNeq`/`indSame`, `JPlus`/`JMinus`, `isMacroLoop`, `smallSetSparsity`, `cCoeff`, `capC`, `pointwiseTime` (Section 2.1, Section 2.3, Section 3.1, Section 5.1). |
| [`SparseGraphs.lean`](Papers/arxiv_2604_20514/SparseGraphs.lean) | Small-set sparsity and edge-density concentration for `G(n, λ/n)`, the bounded-degree pairing and simple configuration models, and random `d`-regular graphs (Lemma 4.1, Lemma 5.2, Lemma 4.2, Corollary 4.3, Corollary 4.4). |
| [`CutIntervals.lean`](Papers/arxiv_2604_20514/CutIntervals.lean) | Cut-interval permutation equivalence, loop count invariance under extra regular cut times, and unconditional lower bound `1 ≤ loopCount ω` (`loopCount_pos`). |
| [`LocalSurgery.lean`](Papers/arxiv_2604_20514/LocalSurgery.lean) | Local split--merge--rewire rules (Lemma 3.2), pointwise slice identity (Lemma 3.5), integrated slice identity (Corollary 3.6), and small-set sparsity slice bound (Lemma 3.7). |
| [`LoopRescaling.lean`](Papers/arxiv_2604_20514/LoopRescaling.lean) | Seam-cutting upper bound (`loopCount_le_card_add_card`), explicit `3`-bar counterexample on `K_2` (`loopCount_bar_counterexample`), time restriction bound (`loopCount_restrict_le`), and linear time rescaling invariance (`loopCount_scale_eq`). |
| [`LoopPointProcess.lean`](Papers/arxiv_2604_20514/LoopPointProcess.lean) | Finite Poisson point process law `ρ^G_{t,u}` (`loopPointLaw`) on `G × S^1 × {×, |}`, dyadic bin regularity, and almost-sure representation by `TimedConfig.toMeasure`. |
| [`LoopMeasure.lean`](Papers/arxiv_2604_20514/LoopMeasure.lean) | Globally measurable observables `measLoopCount`, `measMacroInd`, `measJPlus`, `measJMinus`, exponential Poisson integrability, `partitionFun` (`Z_G`), `weightedLoopMeasure` (`P^G_{θ,t,u}`), `weightedLoopProb`, `weightedLoopExp`, and `macroLoopEvent` (`A_η`). |
| [`PoissonDiff.lean`](Papers/arxiv_2604_20514/PoissonDiff.lean) | Differentiation formula for finite-intensity Poisson point processes (Lemma 3.3), generalized to observables with exponential total-mass growth (`hasDerivWithinAt_integral_finitePoissonLawOf`, `hasDerivAt_integral_finitePoissonLawOf`). |
| [`LoopThinning.lean`](Papers/arxiv_2604_20514/LoopThinning.lean) | Independent Poisson thinning and `[0, a/(a+s)) → [0, 1)` rescaling coupling, proving `expectedLoopCount_sub_le`, `log_partitionFun_sub_le_of_le_one`, and `le_log_partitionFun_sub_of_one_le`. |
| [`LoopDrift.lean`](Papers/arxiv_2604_20514/LoopDrift.lean) | Exact differential identity Proposition 3.4 (`loopDrift_eq`) and deterministic drift bound under `(A1)` Proposition 3.1 (`loopDrift_le_of_smallSetSparsity`). |
| [`TraceLogConvex.lean`](Papers/arxiv_2604_20514/TraceLogConvex.lean) | Quantum-spin trace representation `Z_G(θ, t, u) = Tr(exp(-t H_{G,θ,u}))` (Proposition A.2) and log-convexity of `t ↦ Z_G(θ, t, u)` for integer `θ > 1` (Proposition A.1). |
| [`AbstractBounds.lean`](Papers/arxiv_2604_20514/AbstractBounds.lean) | Continuity and FTC lower bound for `loopDrift`, `averaged_macroLoopProb_ge` (Proposition 5.1), `SparseRandomGraphAssumptions` (Assumption 2.1), `tendsto_averaged_macroLoopProb_of_assumptions` (Theorem 2.2), `tendsto_exists_good_time_of_assumptions` (Corollary 2.4), `pointwise_macroLoopProb_ge` (Proposition 5.3), `tendsto_pointwise_macroLoopProb_of_assumptions` (Theorem 2.5), and acyclic/tree obstruction lemmas (Remark 2.9). |
| [`MainTheorems.lean`](Papers/arxiv_2604_20514/MainTheorems.lean) | Verification of `SparseRandomGraphAssumptions` and averaged/pointwise bounds for random `d`-regular graphs, sparse Erdős–Rényi graphs, and simple bounded-degree configuration models (Corollary 2.6, Corollary 2.8), plus joint non-vacuity witnesses (`nonvacuity_completeSix_bounds`, `nonvacuity_erdosRenyi_assumptions`, `nonvacuity_rrg_assumptions`). |

## Formalization Notes

Formalization target: Andreas Klippel, *"Macroscopic loops in the random loop model on sparse
random graphs"*, `arXiv:2604.20514v1` (2026-04-22), `main.tex`.

### Summary

The source preprint invokes the pointwise upper bound `1 ≤ λ(ω) ≤ n` in the proofs of
Proposition 3.4, Proposition 5.1, and Proposition 5.3. While this bound holds for pure-cross
configurations (`u = 1`), it does not hold in general when bars (`|`) are present (`u < 1`), even
on `K_2`. In the formalization, we record an explicit `K_2` counterexample
(`loopCount_bar_counterexample`) under standard Lean axioms and replace the intermediate step with
unconditional seam-cutting and Poisson-thinning arguments, so that every proposition, theorem, and
corollary in the paper holds verbatim.

---

### 1. Pointwise Loop-Count Upper Bound `λ(ω) ≤ n` with Bars

- **Source location**: Section 3.2 (proof of Proposition 3.4), Section 5.1 (proof of
  Proposition 5.1), and Section 5.4 (proof of Proposition 5.3).
- **Original intermediate claim**:
  - Proof of Proposition 3.4: `λ(ω) ∈ {1, …, |V|}` (used to justify boundedness of `θ^{λ(ω)}` and
    `λ(ω)` in Lemma 3.3).
  - Proof of Proposition 5.1: `since always 1 ≤ λ(ω) ≤ n`, hence
    `(E[λ(ω_{a+s})] - E[λ(ω_a)]) / s ≥ -n / s`, and `θ^n ≤ Z_G(θ, t, u) ≤ θ` for `0 < θ < 1`
    and `θ ≤ Z_G(θ, t, u) ≤ θ^n` for `θ > 1`.
  - Proof of Proposition 5.3: `since 1 ≤ λ(ω) ≤ n`, `θ ≤ Z_G(θ, t, u) ≤ θ^n` and
    `Z_G(θ, 0, u) = θ^n`.

- **Why the pointwise upper bound `λ(ω) ≤ n` fails for `u < 1`**:
  Inserting a bar mark (`|`) at a time `s` on an edge `e = {x, y}` where `(x, s)` and `(y, s)` lie
  on the same loop with opposite vertical orientations (`I_-(ω; e, s) = 1`) splits that loop into
  two loops (one of which need not visit height `0` or every height; indeed, in `K_2` with three
  bar marks on the unique edge `s(0, 1)` at distinct heights `0, 1/3, 2/3 ∈ ℝ / ℤ`, each of the
  three cut intervals forms a closed horizontal-and-vertical loop of its own). Thus `λ(ω) = 3 > 2 =
  |V(K_2)|`, and repeated bar insertions can make `λ(ω)` arbitrarily large. Consequently:
  - for `0 < θ < 1`, `θ^{λ(ω)}` is still bounded by `1` (`< θ` can occur; `Z_G(θ, t, u)` can be
    strictly smaller than `θ^n`), and
  - for `θ > 1`, `θ^{λ(ω)}` is unbounded on the configuration space (though Poisson-integrable),
    and `Z_G(θ, t, u)` can exceed `θ^n`.

- **Formal counterexample (under standard Lean axioms)**:
  - `Papers.arxiv_2604_20514.loopCount_bar_counterexample` (`LoopRescaling.lean`): exhibits an
    explicit `TimedConfig (⊤ : SimpleGraph (Fin 2))` with `3` bar marks on `K_2` satisfying
    `loopCount ω = 3` and `Fintype.card (Fin 2) < loopCount ω`.

- **Unconditional proof replacements**:
  1. **Pointwise seam-cutting bound (`LoopRescaling.lean`, `LoopMeasure.lean`, `PoissonDiff.lean`)**:
     `loopCount_le_card_add_card` proves `loopCount ω ≤ |V| + |T(ω)|` unconditionally (and
     `measLoopCount_le_card_add_floor` gives the corresponding bound on point measures).
     `PoissonDiff.lean` proves `hasDerivWithinAt_integral_finitePoissonLawOf` for any measurable
     functional with exponential growth in total configuration mass `|F ξ| ≤ C * R ^ ⌊ξ(X)⌋`,
     so Proposition 3.4 (`loopDrift_eq`) holds unconditionally for all `θ > 0` and `u ∈ [0, 1]`.
  2. **Monotonicity of partition-function differences via Poisson thinning (`LoopRescaling.lean`,
     `LoopThinning.lean`)**:
     Restricting a configuration from `[0, 1)` to `[0, p)` removes marks outside `[0, p)`,
     changing `loopCount` by at most `|V| - 1` in the downward direction (`loopCount_restrict_le`:
     `loopCount (restrictConfig ω p) ≤ loopCount ω + |V| - 1`), and linear rescaling `[0, p) → [0,
     1)` preserves `loopCount` (`loopCount_scale_eq`). Coupling `ρ^G_{a, u}` as a thinning and
     rescaling of `ρ^G_{a+s, u}` (`LoopThinning.lean`) proves unconditionally:
     - `expectedLoopCount_sub_le`: `E^G_{1,a,u}[λ] - E^G_{1,a+s,u}[λ] ≤ n - 1` (improving on
       `-n` in the proof of Proposition 5.1),
     - `log_partitionFun_sub_le_of_le_one`: `log Z_G(θ, a+s, u) - log Z_G(θ, a, u) ≤ n |log θ|`
       for `0 < θ ≤ 1`,
     - `le_log_partitionFun_sub_of_one_le`: `-n |log θ| ≤ log Z_G(θ, a+s, u) - log Z_G(θ, a, u)`
       for `θ ≥ 1`.
     Together these prove the exact averaged drift lower bound `-(C_θ * n) ≤ ∫_a^{a+s} D_{θ,u}(t) dt`
     in `AbstractBounds.lean` (`integral_loopDrift_ge`).
  3. **Pointwise lower bound (Proposition 5.3)**:
     The lower bound `1 ≤ λ(ω)` (`loopCount_pos` in `CutIntervals.lean`) and the initial value
     `Z_G(θ, 0, u) = θ^n` (`partitionFun_zero_time` in `LoopMeasure.lean`) both hold unconditionally
     for all `u ∈ [0, 1]`, yielding `θ ≤ Z_G(θ, t, u)` for `θ ≥ 1` (`le_partitionFun_of_one_le`).
     Since the convexity slope inequality only uses `log Z_G(θ, t, u) - log Z_G(θ, 0, u) ≥ log θ -
     n log θ ≥ -n log θ`, the upper bound `Z_G(θ, t, u) ≤ θ^n` is unnecessary and
     `pointwise_macroLoopProb_ge` holds with the exact formula stated in Proposition 5.3.

All downstream results (Proposition 5.1, Theorem 2.2, Corollary 2.4, Proposition 5.3, Theorem 2.5,
Corollary 2.6, and Corollary 2.8) therefore hold verbatim and unconditionally.
