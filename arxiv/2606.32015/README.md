# The Online Monotone Array Completion Problem (`arXiv:2606.32015v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The online monotone array completion problem* by Vishesh Jain, Dylan King,
and Clayton Mizgerd (`arXiv:2606.32015v1`). Every compiled definition, algorithm, lemma,
proposition, remark, and theorem of `arXiv:2606.32015v1` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_32015`.

## Formalization Notes

- **Paper**: *The online monotone array completion problem*
- **Authors**: Vishesh Jain, Dylan King, Clayton Mizgerd
- **Source**: https://arxiv.org/abs/2606.32015 (`arXiv:2606.32015v1`)

None.

## Source & Attribution

- **Title**: *The online monotone array completion problem*
- **Author(s)**: Vishesh Jain, Dylan King, Clayton Mizgerd
- **Copyright**: Copyright © 2026 Vishesh Jain, Dylan King, Clayton Mizgerd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.32015 (`arXiv:2606.32015v1`); arXiv cs.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical probability & combinatorics carriers**:
  - $\mathrm{Unif}[0, 1]$ is modeled by `TauCeti.Probability.uniformMeasure 0 1` (`unif01`), and the
    infinite arrival stream $X_0, X_1, \dots$ is modeled by `MeasureTheory.Measure.infinitePi`
    (`sampleLaw` on `ℕ → ℝ`).
  - Possibly randomized adaptive strategies (`Strategy n`, `RepStrategy n`) carry an arbitrary
    measurable auxiliary probability space `(Υ, ν)` (`[IsProbabilityMeasure ν]`) and non-anticipative
    measurable decision kernels conditioned on `(υ, (X_0, …, X_{t-1}), X_t)`.
  - Uniform random permutations and longest increasing subsequences reuse
    `Equiv.Perm.uniformMeasure` and `Equiv.Perm.lis`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2606.32015v1`) |
|:--- |:--- |
| `Papers/arxiv_2606_32015.lean` | Top-level umbrella exporting all formalization modules. |
| `Papers/arxiv_2606_32015/Defs.lean` | Section 1 & Section 1.1 problem formulation: `PartialArray`, `Move`, `unif01`, `sampleLaw`, `Strategy`, `DetStrategy`, `RepStrategy`, `DetRepStrategy`, `completionTime`, `expectedTime`, `optimalValue`, `repCompletionTime`, `repExpectedTime`, `optimalRepValue`, elementary lower bounds $v_n \ge n$ and $v_n^{\mathrm{rep}} \ge n$, and filtration independence. |
| `Papers/arxiv_2606_32015/CouponCollector.lean` | Section 1 coupon-collector strategy: equal-width partition of $[0, 1]$, `couponCollectorStrategy`, exact expected completion time $n H_n$, finiteness $v_n < \infty$, and $(1 + o(1)) n \log n$ asymptotics. |
| `Papers/arxiv_2606_32015/Potential.lean` | Section 2 maximal empty blocks, admissible intervals, parameterized potential $Q_t = \sum_{B \in \mathcal{B}_t} (c(B) + 1 - a L(B))_+$, and deterministic properties of interior moves, edge moves, and singleton completions. |
| `Papers/arxiv_2606_32015/LowerBound.lean` | Section 2 stochastic potential analysis: conditional positive-decrement bound, logarithmic scale $\Phi(q) = \log(1 + q / 2)$ and finite-horizon expectation/tail bounds, supremum and $(1/2 - o(1)) n \log n$ expectation lower bounds, and polynomial high-probability lower bound. |
| `Papers/arxiv_2606_32015/BlockStrategy.lean` | Section 3 balanced block partition, deterministic without-replacement block strategy $S_b$, admissibility and monotonicity invariant, and feasible-interval length and acceptance-rate lower bounds. |
| `Papers/arxiv_2606_32015/UpperBound.lean` | Section 3 per-block completion-time MGF bounds (`\eqref{eq:block-mgf-discrete}`, `\eqref{eq:block-mgf-specialized}`), specialized tail inequality (`\eqref{eq:block-tail-specialized}`), explicit deterministic strategy sequence $\widehat{S}^{(n)}$ (`upperStrategy`) proving , and fixed-$b$ asymptotics. |
| `Papers/arxiv_2606_32015/PatienceSorting.lean` | Section 4 truncated patience sorting on lists and blocks, strategy $S'_r$, admissibility, $\min(s, \mathrm{LIS})$ invariant, and permutation $\mathrm{LIS}$ counting bound. |
| `Papers/arxiv_2606_32015/WithReplacement.lean` | Section 4 probabilistic phase analysis: one-block rank-symmetry bound, Chernoff + factorial one-phase bound, conditional fresh-phase monotonicity, and $v_n^{\mathrm{rep}} = O(n \sqrt{\log n})$ with polynomial tail bounds. |
| `Papers/arxiv_2606_32015/MainTheorem.lean` | Section 1 & Section 1.1 headline synthesis: $v_n = (1/2 + o(1)) n \log n$, combined polynomial lower and upper tail bounds, asymptotic model separation $v_n^{\mathrm{rep}} = o(v_n)$, and concrete non-vacuity checks. |
