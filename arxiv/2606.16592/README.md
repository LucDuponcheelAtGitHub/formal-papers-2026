# Formalization of `arXiv:2606.16592v2`: Closure-Preserving Rate-Distortion for Reversible Logging

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Closure-Preserving Rate-Distortion for Reversible Logging*
- **Author(s)**: Jianfeng Xu
- **Copyright**: Copyright © 2026 Jianfeng Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16592 (`arXiv:2606.16592v2`); arXiv cs.IT, math.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Jianfeng Xu's preprint *"Closure-Preserving Rate-Distortion for Reversible Logging"* (`arXiv:2606.16592v2`, compiled from `main.tex`) in Lean 4 (`v4.36.0`).

All formalized statements and proofs are verified in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Every paper-specific declaration lives in `namespace Papers.arxiv_2606_16592`.

### Formalization Boundary

- **Formalized in full**: All definitions, assumptions, lemmas, propositions, theorems, corollaries, and counterexamples across Sections 2–5, together with the formal definitions, baseline channels, set-valued lifting operator, and theoretical channel properties of Section 6. Non-degenerate intended-domain witnesses (`RevAtom (Fin 2)`, 3-transition fork net `forkNetFin3`, and 3-transition concurrent net `concNetFin3`) inhabit all main hypotheses simultaneously.
- **Explicitly outside scope in the source paper**:
  - Section 5.1.5 outlines reversible prime event structures (rPES) informally at a correspondence level and explicitly defers theorem-level rPES proofs in `arXiv:2606.16592v2` to a subsequent version.
  - Section 6.3 reports Monte Carlo runs and empirical summary tables (`Tables A, B1, B2, C`) on synthetic layered DAGs, which are numerical evaluations outside the formal theorem-proving scope.

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2606_16592.lean` | Re-exports all seven modules under `Papers.arxiv_2606_16592` |
| Sec. 2: Ground Horn rules, saturation, Tarski axioms, rollback equivalence | [`Preliminaries.lean`](Papers/arxiv_2606_16592/Preliminaries.lean) | `HornRule`, `HornDerivable`, `RevAtom`, `LogFactBase`, `hornClosure`, `backgroundClosure`, `finite_horn_closure_computable`, `horn_closure_tarski`, `rbCapability`, `RollbackEquiv`, `rollbackEquiv_iff_closure_eq_of_eq_univ`, `IsRbAdequate` |
| Sec. 3.1–3.2: Admissibility, Jaccard closure fidelity, deletion-scan core | [`ClosureCore.lean`](Papers/arxiv_2606_16592/ClosureCore.lean) | `IsAdmissible`, `semanticFidelity`, `editReplace`, `semanticDist`, `semanticDist_basic`, `deletionScanStep`, `deletionScanFold`, `semanticCore`, `semanticRemainder`, `semanticCore_properties`, `semanticDist_redundant_eq_zero` |
| Sec. 3.3–3.4: Semantic RD, hypergraph entropy law, core factorization | [`SemanticRD.lean`](Papers/arxiv_2606_16592/SemanticRD.lean) | `zeroDistSet`, `activeCore_erateDistortion_eq_mul`, `zeroDistHypergraph`, `coreMass`, `coreDist`, `semanticConfusabilityHypergraph`, `semanticRateDistortion`, `semanticRateDistortion_zero`, `semanticRateDistortion_zero_of_disjoint`, `semanticRateDistortion_factorization`, `semantic_rd_witness_fin2` |
| Sec. 4: Rollback safety from semantic RD, rollback-task RD, hypergraph comparison | [`RollbackSafety.lean`](Papers/arxiv_2606_16592/RollbackSafety.lean) | `editedLog`, `rbViolIndicator`, `closureViolIndicator`, `perfect_rb_observable_from_Rsem`, `approx_rb_safety_from_Rsem`, `rbTaskLoss`, `rbRateDistortion`, `rbCoreRateDistortion`, `rbRateDistortion_factorization`, `rbConfusabilityHypergraph`, `rbRateDistortion_zero`, `rateDistortion_membershipDist_zero_le_of_subset`, `rbRateDistortion_zero_le_semanticRateDistortion_zero`, `rb_safety_witness_fin2` |
| Sec. 5.1–5.2 & `(Summ)` schema: RCN background, disciplines, frontier cores | [`RcnCore.lean`](Papers/arxiv_2606_16592/RcnCore.lean) | `RcnNet`, `RcnAtom`, `rcnBackground`, `rcnLogFactBase`, `r1Rules`–`summRules`, `RcnDiscipline`, `rcnRules`, `rcnClosure`, `rcnQuerySet`, `rcnFrontier`, `IsCauseStarAcyclic`, `frontier_core_of_downward`, `frontier_core_causal`, `frontier_core_cr`, `exists_inverse_core_ne_frontier`, `forkNetFin3_frontier_core_witness` |
| Sec. 5.3: RCN safety rates, pair summaries, Blahut–Arimoto computability | [`RcnRates.lean`](Papers/arxiv_2606_16592/RcnRates.lean) | `rcn_perfect_safety_rate`, `rcn_approx_rb_safety`, `rcn_rbRateDistortion_factorization`, `rcn_perfect_rollback_hypergraph`, `sumAlphabet`, `rcnSummClosure`, `isAdmissible_sumAlphabet`, `pairSummaryHypergraphFin3`, `pairSummary_zero_distortion_gain_toy`, `concNetFin3`, `concNetFin3_pair_summary_witness`, `finite_alphabet_core_rateDistortion_blahutArimoto`, `finite_alphabet_rbCore_rateDistortion_blahutArimoto` |
| Sec. 6: Log-level metrics, baseline channels, and set-valued lifting | [`LogEvaluation.lean`](Papers/arxiv_2606_16592/LogEvaluation.lean) | `logTaskLoss`, `logViolIndicator`, `logTaskLoss_range`, `fullLoggingChannel`, `coreOnlyChannel`, `randomDropChannel`, `liftSetLogPMF`, `liftSetLogPMF_subset`, `fullLoggingChannel_properties`, `coreOnlyChannel_properties` |

Reusable information-theoretic infrastructure supporting this paper is housed in [`PaperLib.InformationTheory.RateDistortion.Duality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/RateDistortion/Duality.lean) and [`PaperLib.InformationTheory.RateDistortion.HypergraphEntropy`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/RateDistortion/HypergraphEntropy.lean) (extended rate–distortion, Hahn–Banach strong duality, Blahut–Arimoto $O(1/N)$ convergence, and Körner-type hypergraph entropy).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_16592'
lake exe module-system 'Papers.arxiv_2606_16592'
```
