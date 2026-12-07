# Generic Variational Principles for Supinf Problems with Constraints (`arXiv:2609.28289v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of D. Gaumont, D. Kamburova, and
J. P. Revalski, *"Generic variational principles for supinf problems with constraints"*
(`arXiv:2609.28289v1`, Sections 1–3).

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Generic variational principles for supinf problems with constraints*
- **Authors / Creators**: D. Gaumont, D. Kamburova, and J. P. Revalski (no separate designated
  attribution party or DOI is listed in `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2026 D. Gaumont, D. Kamburova, and J. P. Revalski (retained under the
  Creative Commons license; no separate copyright line appears in `Generic_Supinf.tex`)
- **Source**: [`https://arxiv.org/abs/2609.28289`](https://arxiv.org/abs/2609.28289)
  (`arXiv:2609.28289v1`, staged at `Generic_Supinf.tex`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties, per CC BY 4.0 Section 5 (Disclaimer of
  Warranties and Limitation of Liability).
- **Modification / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_28289.lean`,
  `Papers/arxiv_2609_28289/*.lean`, and `PaperLib/Topology/Semicontinuity/QuasiContinuous.lean`),
  `README.md` are an AI-generated formalization adapted from the source
  preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization or adaptation by the original
  authors or licensors is implied.

## Scope & Foundations

- **Foundational axioms**: Every declaration in `Papers.arxiv_2609_28289` (and its supporting
  `PaperLib` topology modules) is proved in **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom axioms, external
  pillars, or unproven conjectures.
- **Compiled source coverage**: Covers all formalizable definitions, hypotheses, propositions,
  lemmas, theorems, corollaries, and remarks in Sections 1–3 of
  `Generic_Supinf.tex` (`arXiv:2609.28289v1`).
- **Topological separation and `(A1)` conventions**:
  - In the authors' (Engelking) convention, "completely regular topological space" means completely
    regular Hausdorff ($T_{3\frac{1}{2}}$, `T35Space` in Mathlib), which provides $T_2$ separation
    for closed graphs (`UpperHemicontinuous.isClosed_graph`) and uniqueness of limits. Where a
    result does not require $T_1$/$T_2$ separation (`exists_nonneg_perturb_isSupInfSolution`,
    `dense_dom_*`, `isQuasiContinuous_*`, `isOpenIntoSubspace_*`, and
    `berge_infValue_proper_continuous`), the formalization states it over `CompletelyRegularSpace`
    or general `TopologicalSpace` directly.
  - Hypothesis `(A1)` (`IsProperBoundedAboveInf f K`) — asserting that
    $w(x) = \inf_{y \in K(x)} f(x, y)$ is uniformly bounded above by a real constant $M$ and proper —
    entails `Nonempty X`, `(K x).Nonempty` for every $x \in X$, `infValue f K x < ⊤` everywhere,
    and `IsProperEReal f`, avoiding redundant binders for those deduced properties. Similarly, for
    the one-level corollary (`varPrinciple_oneLevel_max`), uniform real boundedness above
    (`∃ M : ℝ, ∀ x : X, f x ≤ (M : EReal)`) captures both $f : X \to [-\infty, +\infty)$ and
    boundedness above.
  - Several results (`exists_nonneg_perturb_isSupInfSolution`,
    `isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt`, and
    `isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt`) generalize the preprint by
    omitting the unnecessary closed-fiber hypothesis on $K$.

## Module Architecture

| Module | LOC | Scope |
|:--- | ---: |:--- |
| [`Papers/arxiv_2609_28289.lean`](Papers/arxiv_2609_28289/) | 82 | Root umbrella `Papers.arxiv_2609_28289` |
| [`Preliminaries.lean`](Papers/arxiv_2609_28289/Preliminaries.lean) | 1148 | Problem `(P)`, `infValue`/`supInfValue`, `effDom`, Stackelberg constraints, `(A1)`–`(A3)`, `(A2')`, `Berge`, perturbation invariance, and `exists_nonneg_perturb_isSupInfSolution` |
| [`SolutionMapping.lean`](Papers/arxiv_2609_28289/SolutionMapping.lean) | 908 | Dense domains, joint continuity, closed graphs, quasi-continuity, and openness into $\mathrm{graph}(K)$ for $S_f$ and $\tilde{S}_f$ |
| [`WellPosedness.lean`](Papers/arxiv_2609_28289/WellPosedness.lean) | 1206 | Tykhonov well-posedness, `IsSupWellPosed`, `IsWellPosed`, Moore–Smith `IsGeneralizedWellPosed`, and solution-map characterizations |
| [`GenericPrinciples.lean`](Papers/arxiv_2609_28289/GenericPrinciples.lean) | 898 | Dense $G_\delta$ generic variational principles (metrizable, complete metric, unconstrained compact, Čech-complete, one-level), separation, and intended-domain witnesses |

Supporting general topology libraries:
- `PaperLib.Topology.Semicontinuity.QuasiContinuous` (newly authored alongside this
  formalization): quasi-continuous correspondences (`SetValuedMap.IsQuasiContinuous`), openness
  into subspaces (`SetValuedMap.IsOpenIntoSubspace`), compact-valued closed-graph criterion, and
  the Čoban–Kenderov--Revalski generic single-valuedness and compact-valuedness theorems with
  sharpness witnesses.
- `PaperLib.Topology.Compactification.CechComplete` (existing `PaperLib` library):
  Čech-complete spaces (`TopologicalSpace.IsCechCompleteSpace`) and Baire category / product
  permanence properties.

## Source Correspondence

All line numbers refer to `Generic_Supinf.tex` (`arXiv:2609.28289v1`):

| Source Item | Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Problem `(P)`, $w(x)$, $v_f$, solutions, Stackelberg constraints | Sec. 1 (L88–109) | `infValue`, `supInfValue`, `IsSupInfSolution`, `stackelbergConstraint` |
| Hypotheses `(A1)`–`(A3)`, `dom(f)`, `IsProperEReal` | Sec. 1 (L125–138) | `effDom`, `IsProperEReal`, `IsProperBoundedAboveInf` |
| Non-negative perturbation lemma & approximate attainment | Sec. 1 (L143–150) | `exists_nonneg_perturb_isSupInfSolution`, `exists_approx_supInf_points` |
| Solution maps $S_f$, $\tilde{S}_f$, `(A2')`, `(*)` | Sec. 2 (L159–178, L399–418) | `perturbFun`, `separablePerturb`, `perturbSeparable`, `separableSolMap`, `generalSolMap`, `norm_separablePerturb_le`, `isOpen_effDom_of_continuous` |
| Berge's theorem | Sec. 2 (L181–183) | `upperSemicontinuous_infValue`, `lowerSemicontinuous_infValue`, `continuous_infValue`, `berge_infValue_proper_continuous` |
| Perturbation invariance remark | Sec. 2 (L187–192) | `effDom_perturbFun`, `effDom_infValue_perturbFun`, `IsProperBoundedAboveInf.perturbFun`, `continuous_supInfValue_perturbFun` |
| Quasi-continuity definition | Sec. 2 (L198) | `SetValuedMap.IsQuasiContinuous`, `SetValuedMap.IsOpenIntoSubspace` |
| Properties of $S_f$ | Sec. 2 (L202–218) | `dense_dom_separableSolMap_of_semicontinuous`, `dense_dom_separableSolMap`, `isClosed_graph_separableSolMap`, `isQuasiContinuous_separableSolMap`, `isOpenIntoSubspace_separableSolMap`, `separableSolMap_properties` |
| Properties of $\tilde{S}_f$ | Sec. 2 (L409–422) | `dense_dom_generalSolMap_of_semicontinuous`, `dense_dom_generalSolMap`, `isClosed_graph_generalSolMap`, `isQuasiContinuous_generalSolMap`, `isOpenIntoSubspace_generalSolMap`, `generalSolMap_properties` |
| One-variable Tykhonov well-posedness | Sec. 3 (L441) | `IsTykhonovWellPosedMin`, `IsTykhonovWellPosedMax`, `isTykhonovWellPosedMax_iff_forall_maximizingSeq`, `isTykhonovWellPosedMin_iff_forall_minimizingSeq` |
| Sup-well-posedness, optimizing sequences, well-posedness, and counterexample | Sec. 3 (L450–464) | `IsSupSolution`, `IsSupWellPosed`, `IsOptimizingSeq`, `exists_isOptimizingSeq`, `IsWellPosed`, `IsWellPosed.isSupWellPosed`, `exists_isSupWellPosed_not_isWellPosed` |
| Well-posedness vs $S_f$ & $\tilde{S}_f$ | Sec. 3 (L469–478) | `isWellPosed_perturbSeparable_iff_singleton_upperHemicontinuousAt`, `isWellPosed_perturbFun_iff_singleton_upperHemicontinuousAt` |
| Generic variational principles | Sec. 3 (L485–497) | `varPrinciple_separable`, `varPrinciple_general` |
| Complete metric space corollary | Sec. 3 (L506–517) | `varPrinciple_separable_of_completeMetric`, `varPrinciple_general_of_completeMetric`, `varPrinciple_of_completeMetric` |
| Unconstrained compact-follower variational principle | Sec. 3 (L522–537) | `varPrinciple_unconstrained_separable`, `varPrinciple_unconstrained_general`, `varPrinciple_unconstrained_of_compact` |
| Generalized well-posedness via nets, compact solution set, sequence reduction, & $S_f$/$\tilde{S}_f$ equivalences | Sec. 3 (L540–541) | `IsOptimizingNet`, `IsGeneralizedWellPosed`, `isWellPosed_iff_forall_optimizingNet_tendsto`, `IsWellPosed.isGeneralizedWellPosed`, `IsGeneralizedWellPosed.nonempty_and_isCompact_solutions`, `isGeneralizedWellPosed_perturbSeparable_iff_isCompact_upperHemicontinuousAt`, `isGeneralizedWellPosed_perturbFun_iff_isCompact_upperHemicontinuousAt` |
| Čech-complete generalized variational principle | Sec. 3 (L542–557) | `TopologicalSpace.IsCechCompleteSpace`, `varPrinciple_generalized_separable`, `varPrinciple_generalized_general`, `varPrinciple_generalized_of_cechComplete` |
| One-level maximization corollary | Sec. 3 (L564–573) | `varPrinciple_oneLevel_max` |

## Verification

```bash
lake build --no-ansi -q PaperLib.Topology.Semicontinuity.QuasiContinuous 'Papers.arxiv_2609_28289'
lake exe runLinter --no-build PaperLib.Topology.Semicontinuity.QuasiContinuous 'Papers.arxiv_2609_28289.Preliminaries' 'Papers.arxiv_2609_28289.SolutionMapping' 'Papers.arxiv_2609_28289.WellPosedness' 'Papers.arxiv_2609_28289.GenericPrinciples' 'Papers.arxiv_2609_28289'
lake exe module-system PaperLib.Topology.Semicontinuity.QuasiContinuous 'Papers.arxiv_2609_28289'
lake exe axioms --module PaperLib.Topology.Semicontinuity.QuasiContinuous --module 'Papers.arxiv_2609_28289'
```
