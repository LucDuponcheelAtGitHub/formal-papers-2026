# Tight Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of John Jeang and Vladimir Podolskii, *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting* (`arXiv:2602.22108`).

## Source & Attribution

- **Title**: *Tight Bounds for Online Scheduling in the One-Fast-Many-Slow Machines Setting*
- **Author(s)**: John Jeang, Vladimir Podolskii
- **Copyright**: Copyright © 2026 John Jeang, Vladimir Podolskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22108 (`arXiv:2602.22108v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper resolves the tight competitive ratios for online scheduling in the **One-Fast-Many-Slow (OFMS)** model with task arrival times, under two commitment models:

1. **Eventually-committing model (Theorem 1)**: An online scheduler may hold arriving tasks on standby, but once a task begins executing on either the single fast machine or one of the infinitely many slow machines, it runs uninterrupted to completion. We explicitly construct Algorithm `H` as a causal discrete-event online scheduler (`algH : EventuallyCommittingScheduler`) and prove that it is `φ`-competitive (`algH_isCompetitive`), where `φ = Real.goldenRatio = (1 + √5) / 2`.
2. **Never-committing model (Theorem 2)**: An online scheduler may interrupt and restart tasks arbitrarily on any machine (still with at most one task executing on the fast machine at any instant). We prove that for every `ε > 0`, no causal never-committing online scheduler achieves competitive ratio `3 / 2 - ε` (`neverCommitting_not_isCompetitive`).

All definitions, lemmas, claims, and theorems in `main.tex` are formalized completely without `sorry` under standard Lean axioms.

## Upstream Reuse

- `Real.goldenRatio` (and its fundamental algebraic/order lemmas `Real.goldenRatio_sq`, `Real.goldenRatio_pos`, `Real.one_lt_goldenRatio`) is reused directly from `Mathlib.NumberTheory.Real.GoldenRatio`.

## Module Structure

| Module | Contents |
|---|---|
| `Papers.arxiv_2602_22108.Defs` | OFMS task arrival patterns (`TAP`), optimal offline `OPT` (`optMakespan`, `optMachine`, `knowTime`), Lemma 1 (`opt_no_slow_swap`), `EventuallyCommittingScheduler` & `NeverCommittingScheduler`, offline lower bounds, and non-vacuity witnesses (`ofms_models_nonvacuous`). |
| `Papers.arxiv_2602_22108.FreeIntervals` | Continuous busy-interval bounds, existence of the last free time `t_max < H_f` (`exists_last_fastFree`), and the stuck task `τ_u` (`exists_stuck_task_of_no_late_fastFree`). |
| `Papers.arxiv_2602_22108.AlgorithmH` | Explicit discrete-event construction of Algorithm `H`, online causality proof (`algH`), and continuous-time behavioral invariants (`algH_slow_safe`, `algH_fast_slowCheck_failed`, `algH_fast_eligible`, `algH_fast_maximal`, `algH_idle_ineligible`). |
| `Papers.arxiv_2602_22108.EventuallyCommitting` | Task sets `A`, `F`, `F_big`, `F_small`, `S_t`, `S_{t⁻}`, `R(C^∞ / φ)`, `α`, `β`, `β^t`, slack `ε`, and Lemmas 2–9. |
| `Papers.arxiv_2602_22108.AlgHCompetitive` | Claim 1 (`fastMakespan_le_of_stuck_small_fbigPrime_empty`), **Theorem 1** (`algH_fastMakespan_le`, `algH_isCompetitive`), and joint witness (`algH_nonvacuous_witness`). |
| `Papers.arxiv_2602_22108.NeverCommitting` | Adaptive adversary lower bound proving **Theorem 2** (`neverCommitting_not_isCompetitive`). |
| `Papers.arxiv_2602_22108` | Root umbrella module re-exporting the full formalization. |

## Paper-to-Lean Correspondence

All 13 compiled mathematical statements in `main.tex` are formalized under `namespace Papers.arxiv_2602_22108`:

| Paper Item | Location (`main.tex`) | Lean Declaration |
|---|---|---|
| Lemma 1 (`lem:noslowswap`) | L246–249 | `opt_no_slow_swap` |
| Lemma 2 (`lem:AFstartfast`) | L265–268 | `actual_or_fake_opt_fast_at_arrival` |
| Lemma 3 (`lem:setprops`) | L284–295 | `set_properties` |
| Theorem 1 (`thm:competitive`) | L316–318 | `algH_isCompetitive` |
| Lemma 4 (`lem:nolatearrive`) | L324–327 | `fake_arrival_lt_rcopt` |
| Lemma 5 (`lem:boundalphabeta`) | L363–366 | `fastLoad_alpha_add_beta_lt` |
| Lemma 6 (`lem:early_eligible`) | L385–388 | `early_eligible` |
| Lemma 7 (`lem:weirdgood`) | L430–442 | `fastMakespan_le_of_last_free_eligible` |
| Lemma 8 (`lem:nolatesmall`) | L478–481 | `fastMakespan_le_of_late_small_start` |
| Lemma 9 (`lem:lategaps`) | L515–518 | `fastMakespan_le_of_late_free` |
| Theorem 1 (restatement) | L590–592 | `algH_isCompetitive` (with `algH_fastMakespan_le`) |
| Claim 1 | L694–696 | `fastMakespan_le_of_stuck_small_fbigPrime_empty` |
| Theorem 2 | L757–759 | `neverCommitting_not_isCompetitive` |

## Implementation Notes

- **Canonical `OPT` tie-breaking**: Offline `OPT` is canonically defined via the threshold assignment putting every arrived task with `s_j + t_j ≤ C^t` on a slow machine and the remaining tasks on the fast machine (`optMachineAt`, `optFastSetAt`), proved to achieve the exact optimal makespan over all subsets (`optMakespanOn_le_assignmentMakespan`, `optMakespanOn_eq_threshold`).
- **Adaptive adversary in Theorem 2**: Section 4 of the preprint outlines a prefix-truncation argument on a fixed TAP. In the full never-committing model, an online algorithm can speculatively start `τ_0 = (1, 1.5, 0)` on a slow machine at `t = 0` and only migrate it to the fast machine if subsequent tasks fail to arrive. Our formal proof of `neverCommitting_not_isCompetitive` uses an adaptive adversary that tracks the scheduler's earliest fast-machine start time `a_i` for `τ_0` at each prefix `T_i`, handling all causal never-committing schedulers unconditionally.
