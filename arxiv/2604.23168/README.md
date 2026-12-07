# Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model* (`arXiv:2604.23168`) by Ryo Suzuki and Yutaro Yamaguchi, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximate Maintenance of Maximum Subarray Sum in the Sliding Window Model*
- **Author(s)**: Ryo Suzuki, Yutaro Yamaguchi
- **Copyright**: Copyright © 2026 Ryo Suzuki, Yutaro Yamaguchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23168 (`arXiv:2604.23168v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

We formalize all definitions, lemmas, theorems, corollaries, and algorithmic extensions in `arXiv:2604.23168`, built directly on Mathlib, `Cslib.Algorithms.Lean.TimeM` (for per-update elementary operation counts), and `CslibFrontier.Computability.Streaming.Basic` (`Cslib.Streaming.Algorithm` and `Cslib.Streaming.Algorithm.SpaceLE` for bit-level memory complexity via injective encodings into `Cslib.BitString`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2604_23168/Defs.lean) | Active sliding window (`eq:active_window`), relative and signed `(1 ± ε)`-approximation (`eq:approximation`, Section 4.5), maximum subarray/prefix/suffix sums (`eq:MSS`, Section 4.1), Basic Decomposition (`eq:decomposition`), weak additivity (`def:weakly_additive`), and smoothness (`def:smooth`, Footnote 3). |
| [Kadane.lean](Papers/arxiv_2604_23168/Kadane.lean) | Kadane's streaming algorithm (`sec:Kadane`) with exact invariant `(Suf(W), f(W))`, constant update time (`TimeM ℕ`), and `O(log n)` bit space (`SpaceLE`). |
| [DecayBounds.lean](Papers/arxiv_2604_23168/DecayBounds.lean) | Reusable single- and dual-sequence geometric-decay length bounds, base-2 ceiling logarithm bounds, and finite list-slot encodings for `SpaceLE`. |
| [SmoothHistogram.lean](Papers/arxiv_2604_23168/SmoothHistogram.lean) | Lemma 4.1 (`lem:constant_smooth`), Theorem 3.2 (`thm:SH`, Braverman–Ostrovsky Smooth Histogram, proved unconditionally in both explicit and asymptotic `IsBigO` forms), and the Section 4.2 constant-factor approximation corollary. |
| [RefinedSH.lean](Papers/arxiv_2604_23168/RefinedSH.lean) | Lemma 4.2 (`lem:pruning`), the refined Smooth Histogram algorithm checking both `f` and `Suf`, Lemma 4.3 (Section 4.4), and Theorem 1.1 (`thm:main`, both asymptotic `IsBigO` and uniform-constant forms). |
| [Nonempty.lean](Papers/arxiv_2604_23168/Nonempty.lean) | Section 4.5 extension to the nonempty maximum subarray sum `f̃(W)` (`sec:nonempty`), Footnote 3 decreasing smoothness of `min`, geometric bucketing for the all-negative case, and joint non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2604_23168.*`) |
| :--- | :--- |
| Active window `W_t` (`eq:active_window`) & `(1 ± ε)`-approximation (`eq:approximation`) | `activeWindow`, `IsApprox`, `IsSignedApprox` |
| Maximum subarray sum `f(W)` (`eq:MSS`), zero & `{0, 1}` characterizations (§1.2) | `maxSubarraySum`, `maxSubarraySum_eq_zero_iff`, `maxSubarraySum_of_zero_one` |
| Theorem 1.1 (`thm:main`) | `main_theorem`, `main_theorem_uniform` |
| Definition 2.1 (`def:weakly_additive`) & additive `1`-counting (§2.1) | `IsWeaklyAdditive`, `IsAdditive`, `countOnes_isAdditive` |
| Kadane's algorithm (§2.2, `sec:Kadane`) | `kadaneAlg`, `kadaneAlg_state`, `kadaneAlg_run`, `kadaneBoundedAlg_spaceLE`, `kadaneStepT_time` |
| Definition 3.1 (`def:smooth`) & Footnote 3 decreasing smoothness | `IsSmooth`, `IsDecreasingSmooth`, `listMin_isDecreasingSmooth` |
| Theorem 3.2 (Braverman–Ostrovsky, `thm:SH`) | `braverman_ostrovsky_smooth_histogram`, `braverman_ostrovsky_smooth_histogram_asymptotic` |
| Basic Decomposition (`eq:decomposition`, §4.1) | `maxSubarraySum_append`, `maxSuffixSum_append` |
| Lemma 4.1 (`lem:constant_smooth`) & §4.2 constant-factor corollary | `maxSubarraySum_isSmooth`, `maxSubarraySum_const_factor_approx` |
| Lemma 4.2 (`lem:pruning`) | `pruning_stability` |
| Refined Smooth Histogram & Lemma 4.3 (§4.4) | `refinedSHAlg`, `refinedSHAlg_approx`, `refinedSHBoundedAlg_spaceLE`, `refinedSH_lemma` |
| Nonempty subarray extension `f̃(W)` (§4.5, `sec:nonempty`) | `nonemptyMaxSubarraySum`, `maxSubarraySum_eq_max_zero_nonempty`, `nonemptyMaxSubarraySum_lt_zero_iff`, `nonemptyMaxSubarraySum_eq_max_of_all_neg`, `nonemptyBoundedAlg`, `nonempty_main_theorem` |

## Formalization Notes

- **Capped relative ages for timestamps**: To achieve a bit-space bound (`Cslib.Streaming.Algorithm.SpaceLE`) that is `O(ε⁻¹ (log n)^2)` uniformly over arbitrarily long streams (independent of the stream length `t`), each maintained instance stores its capped age `min (t - s_i) n ∈ {0, …, n}` rather than an unbounded absolute timestamp. Expiration (`s_i ≤ t - n`) is decided identically (`age = n`), while keeping every reachable state bounded in `O(log n)` bits per instance.
- **Parameter range `ε > 0` vs. `0 < ε < 1`**: Lemma 4.3 (`refinedSH_lemma`) formalizes the literal refined Smooth Histogram pruning rule for all `0 < ε < 1`. For Theorem 1.1 (`main_theorem`, `main_theorem_uniform`) and the nonempty extension (`nonempty_main_theorem`), which quantify over all `ε > 0`, the algorithm instantiates the pruning threshold at `ε_eff = min ε (1 / 2)` so that `(1 - ε_eff)⁻¹ ≤ 2` holds uniformly and the first sentinel instance `I_1` remains bounded by `O(n M)` independently of stream length even when `ε ≥ 1`.
- **Nonempty version sign detection**: In Section 4.5 (`nonemptyBoundedAlg`), distinguishing the zero case `f̃(W_t) = 0` from the all-negative case `f̃(W_t) < 0` is implemented explicitly via a single capped-age tracker `lastNonnegAge ∈ {0, …, n}` recording the most recent arrival of an element `x ≥ 0` (`O(log n)` bits and `O(1)` time per update).
- **Space lower bound remark**: Section 1.3 notes asymptotic optimality of `O(ε⁻¹ (log n)^2)` bits by citing Datar, Gionis, Indyk, and Motwani (2002) for counting `1`s over bit streams; this formalization proves the exact reduction `maxSubarraySum_of_zero_one` showing that `maxSubarraySum` coincides with `1`-counting on `{0, 1}` streams.
