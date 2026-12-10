# Counterexample to a Conjecture on the Pairwise Independent Correlation Gap Using AI

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arjun Ramachandra and Karthik Natarajan, *"Counterexample to a conjecture on the pairwise independent correlation gap using AI"* (`arXiv:2606.19663v1`, June 2026).

## Source & Attribution

- **Title**: *Counterexample to a conjecture on the pairwise independent correlation gap using AI*
- **Authors / Creators**: Arjun Ramachandra (Indian Institute of Management Bangalore) and Karthik Natarajan (Singapore University of Technology and Design)
- **Source**: `arXiv:2606.19663v1` — <https://arxiv.org/abs/2606.19663>
- **Copyright**: Copyright © 2026 Arjun Ramachandra, Karthik Natarajan (retained under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is licensed "as-is" without warranties of any kind, as set forth in the Section 5 disclaimer of warranties of `CC BY 4.0`.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_19663.lean` and `Papers/arxiv_2606_19663/`, together with `README.md`, constitute an AI-generated formalization in Lean 4 adapted from the `arXiv:2606.19663v1` preprint.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or licensors.

## Scope

Every mathematical definition, linear program, primal/dual certificate, table verification, and theorem in `arXiv:2606.19663v1` is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorems:

- All $32$ subset rows of Table 2, the three-point primal optimum of Table 1, the exact concave closure value $f^+(\mathbf{x}) = 4$, the dual objective value $\mathbb{E}[\lambda(S)] = 479 / 160$, the pairwise-independent extension bound $f^{++}(\mathbf{x}) \le 479 / 160$ (strengthened to the exact equality $f^{++}(\mathbf{x}) = 479 / 160$ via an explicit primal optimal pairwise-independent distribution), and the ratio bound $f^+(\mathbf{x}) / f^{++}(\mathbf{x}) = 640 / 479 > 4 / 3$ refuting Conjecture 1 are proved unconditionally.
- All proved dimension-status entries in Section 3, Table 3 — validity of the $4 / 3$ bound for $n = 2$ (Chekuri–Vondrák–Zenklusen, Lemma 4.10) and $n = 3$ (Ramachandra–Natarajan, Theorem 5), as well as failure of the $4 / 3$ bound for every $n \ge 5$ — are proved unconditionally under standard Lean axioms.
- The $n = 4$ case, which remains an open question in Section 3 (Table 3), is formalized as the open proposition `Optimization.PairwiseIndepCorrelationGapConjectureAt 4`. The narrative remarks on AI search methodology in Section 3 and Section 3.1 (Appendix) contain no additional mathematical theorems beyond the programs and certificates formalized here.

## Section-to-Module Mapping

| Source section (`arXiv:2606.19663v1`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1: Marginal & pairwise-independent extensions `(1)`–`(2)` | `PaperLib.Optimization.CorrelationGap.Basic` | `Optimization.setExpectation`, `Optimization.marginalDistSet`, `Optimization.pairwiseIndepDistSet`, `Optimization.mem_pairwiseIndepDistSet_iff_pairwise_indepFun`, `Optimization.concaveClosure`, `Optimization.pairwiseIndepExt`, `Optimization.coverageFn` |
| Section 1: Conjecture 1 ($4 / 3$ correlation gap bound) | `PaperLib.Optimization.CorrelationGap.LowDim` | `Optimization.pairwiseIndepCorrelationGap`, `Optimization.PairwiseIndepCorrelationGapBoundAt`, `Optimization.PairwiseIndepCorrelationGapConjectureAt`, `Optimization.PairwiseIndepCorrelationGapConjecture` |
| Section 2: $5$-element coverage instance, Table 1, and $f^+(\mathbf{x}) = 4$ | `Papers.arxiv_2606_19663.CoverageInstance` | `Feature`, `featureSet`, `coverageCounterexampleFn`, `monotone_coverageCounterexampleFn`, `isSubmodular_coverageCounterexampleFn`, `counterexampleMarginals`, `table1PrimalDist`, `concaveClosure_coverageCounterexampleFn_eq` |
| Section 2: Quadratic dual LP | `PaperLib.Optimization.CorrelationGap.Duality` | `Optimization.quadEnvelope`, `Optimization.IsPairwiseIndepDualFeasible`, `Optimization.pairwiseIndepDualObj`, `Optimization.pairwiseIndepExt_le_of_isPairwiseIndepDualFeasible`, `Optimization.isLeast_pairwiseIndepExt` |
| Section 2: Table 2, $f^{++}(\mathbf{x}) \le 479 / 160$, gap $640 / 479 > 4 / 3$, refutation of Conjecture 1 | `Papers.arxiv_2606_19663.Disproof` | `dualLam0`, `dualLam1`, `dualLam2`, `dualEnvelope`, `isPairwiseIndepDualFeasible_dualLam`, `pairwiseIndepDualObj_counterexample_eq`, `pairwiseIndepExt_coverageCounterexampleFn_le`, `pairwiseIndepExt_coverageCounterexampleFn_eq`, `four_thirds_lt_pairwiseIndepCorrelationGap_counterexample`, `exists_counterexample_pairwise_indep_correlation_gap`, `not_pairwiseIndepCorrelationGapConjecture` |
| Section 3: Table 3 dimension summary ($n = 2$, $n = 3$, open $n = 4$, $n \ge 5$) | `PaperLib.Optimization.CorrelationGap.LowDim`, `Papers.arxiv_2606_19663.Disproof` | `Optimization.pairwiseIndepCorrelationGapConjectureAt_two`, `Optimization.pairwiseIndepCorrelationGapConjectureAt_three`, `Optimization.PairwiseIndepCorrelationGapConjectureAt`, `not_pairwiseIndepCorrelationGapConjectureAt_of_five_le`, `pairwiseIndepCorrelationGap_dimension_status` |

## Related formalizations

- [https://github.com/iiis-lean/FinitePairwiseCoverageGap](https://github.com/iiis-lean/FinitePairwiseCoverageGap) — Independent Lean 4 formalization referencing arXiv:2606.19663.

## Verification

```bash
lake build \
  PaperLib.Optimization.CorrelationGap.Basic \
  PaperLib.Optimization.CorrelationGap.Duality \
  PaperLib.Optimization.CorrelationGap.LowDim
lake exe runLinter --no-build \
  PaperLib.Optimization.CorrelationGap.Basic \
  PaperLib.Optimization.CorrelationGap.Duality \
  PaperLib.Optimization.CorrelationGap.LowDim
lake exe axioms --module 'Papers.arxiv_2606_19663'
```
