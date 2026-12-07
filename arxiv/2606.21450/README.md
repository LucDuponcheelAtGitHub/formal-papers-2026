# Minimal and Canonical Quotients for Simulation Equivalences (`arXiv:2606.21450`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes *Minimal and Canonical Quotients for Simulation Equivalences* by Eduardo Costa Martins and Tim A. C. Willemse (`arXiv:2606.21450`) in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2606_21450`, built on `Cslib`, `CslibFrontier`, and `Mathlib`.

All results — covering the `∀`-quotient, covered transitions, `τ`-desaturation and canonicity (Algorithm 1), `τ`-saturation and transition-minimal quotients (Algorithm 2), deterministic canonical minimal quotients, NP-hardness of simulation minimisation via Set Cover, and NP-completeness of the minimisation decision problem for both weak simulation equivalence and coupled simulation equivalence — are proved unconditionally under standard Lean axioms with zero `sorry`s. Two lemmas whose source statements omitted a quotient hypothesis (`lem:covered_persist` and `prop:cover_max`) are accompanied by public counterexample theorems and sharp repaired theorems (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Minimal and Canonical Quotients for Simulation Equivalences*
- **Author(s)**: Eduardo Costa Martins, Tim Willemse
- **Copyright**: © 2026 Eduardo Costa Martins and Tim A. C. Willemse
- **Source**: https://arxiv.org/abs/2606.21450 (`arXiv:2606.21450`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2606_21450` | Root re-export of all 8 submodules. |
| `Papers.arxiv_2606_21450.Defs` | §2 preliminaries: pointed LTSs, finiteness, size order, isomorphism, reachability, weak & coupled simulations, disjoint union, inert transitions, quotients, minimality. |
| `Papers.arxiv_2606_21450.QuotientAndCovered` | §3: `∀`-quotient, duplicate and covered transitions, covered-transition removal, `lem:covered_persist` counterexample & repair, quotient size inequality. |
| `Papers.arxiv_2606_21450.Canonicity` | §4: `τ`-desaturation, well-founded termination, Eloranta's Lemma 21, canonicity theorem (`thm:can`), Algorithm 1 (`canQuotient`). |
| `Papers.arxiv_2606_21450.Saturation` | §5: `τ`-saturation, transition covers & minimal covers, `prop:cover_max` counterexample & repair, `lem:desaturate_new`, `saturateWithCovers`. |
| `Papers.arxiv_2606_21450.Minimality` | §5: Algorithm 2 (`minQuotient`), `cor:desaturate_new`, `lem:cover`, `thm:min`, `minquotient`, canonical-ordering minimal quotients, Example `eg:cover1`, non-vacuity witness. |
| `Papers.arxiv_2606_21450.ComplexityDefs` | §5 complexity setup: `NatAction`, `FinLTS`, `MinimisationProblem`, unweighted `SetCover` NP-hardness, polynomial-time antichain normalization and reduction. |
| `Papers.arxiv_2606_21450.Hardness` | §5 gadget analysis and Theorem `minhard` (`minimisation_npHard`). |
| `Papers.arxiv_2606_21450.NPCompleteness` | §6: polynomial-time verifier (`minCheck`), `minimisation_mem_NP`, `minimisation_npComplete`, and YES/NO witnesses. |

## Formalized Results

All declarations below reside in `namespace Papers.arxiv_2606_21450`.

| Paper item (`main.tex` lines) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Def. LTS (`351–359`) | `PointedLTS`, `PointedLTS.IsFinite`, `PointedLTS.AllReachable`, `PointedLTS.reachableSubLTS` | `Defs` |
| Def. Weak Simulation (`390–398`) | `IsWeakSimulation`, `SimKind.weakSim`, `SimPreorder`, `SimEquiv`, `SimStrict` | `Defs` |
| Def. Coupled Simulation (`406–412`) | `IsCoupledSimulation`, `SimKind.coupledSim`, `IsSim`, `isSim_simPreorder` | `Defs` |
| Def. Quotient & Inert (`429–432`) | `IsInert`, `NoInert`, `IsQuotient`, `LTSEquiv` | `Defs` |
| Def. Isomorphism (`438–445`) | `PointedLTS.Iso`, `PointedLTS.IsIso` | `Defs` |
| Def. Size & Minimality (`449–456`) | `PointedLTS.stateCount`, `PointedLTS.trCount`, `PointedLTS.SizeLe`, `IsMinimal` | `Defs` |
| Def. `∀`-Quotient & Remark (`463–475`) | `forallQuotient`, `forallQuotient_tr_mk_iff`, `forallQuotient_noInert` | `QuotientAndCovered` |
| Lemma `lem:tau_succ` (`530–532`) | `simPreorder_of_tauSTr` | `QuotientAndCovered` |
| Lemma `lem:sim_act` (`534–536`) | `simPreorder_sTr` | `QuotientAndCovered` |
| Lemma `lem:max` (`538–540`) | `weakSuccSet`, `MaxSet`, `exists_sTr_equiv_of_mem_maxSet` | `QuotientAndCovered` |
| Lemma `lem:min` (`542–544`) | `MinSet`, `exists_tauSTr_equiv_of_mem_minSet` | `QuotientAndCovered` |
| Prop. `prop:quotient` (`546–548`) | `forallQuotient_ltsEquiv`, `forallQuotient_isQuotient`, `forallQuotient_noInert`, `forallQuotient_isFinite` | `QuotientAndCovered` |
| Def. Duplicate Transitions (`552–560`) | `Duplicates`, `IsDuplicate`, `NoDuplicate` | `QuotientAndCovered` |
| Def. Covered Transitions (`603–611`) | `CoveredBy`, `IsCovered`, `NoCovered`, `coveredSet`, `removeAllCovered` | `QuotientAndCovered` |
| Lemma `prop:covered` (`650–655`) | `removeCovered_state_equiv`, `removeCovered_ltsEquiv`, `removeCovered_noInert` | `QuotientAndCovered` |
| Cor. `cor:covered` (`657–659`) | `removeAllCovered_state_equiv`, `removeAllCovered_ltsEquiv`, `removeAllCovered_noCovered` | `QuotientAndCovered` |
| Lemma `lem:covered_persist` (`663–665`) | `lem_covered_persist_counterexample` (counterexample), `covered_persist_of_isQuotient` (repaired) | `QuotientAndCovered` |
| Prop. `prop:covered_quotient` (`669–671`) | `coveredQuotient_sizeLe` | `QuotientAndCovered` |
| Prop. `prop:tau` (`785–791`) | `CanDesaturate`, `desaturateStep`, `desaturateStep_state_equiv`, `desaturateStep_ltsEquiv`, `desaturateStep_noInert` | `Canonicity` |
| Prop. `prop:termination` (`795–797`) | `DesaturateRel`, `desaturate_wf`, `desaturate`, `desaturate_isDesaturated` | `Canonicity` |
| Lemma `lem:sim_equiv` (`812–814`) | `sim_equiv_of_desaturated_noCovered`, `sim_equiv_cross_of_desaturated_noCovered` | `Canonicity` |
| Eloranta (1997) Lemma 21 (cited in `thm:can`) | `iso_of_weakBisim_stateMinimal_noDuplicate` | `Canonicity` |
| Theorem `thm:can` (`815–817`) | `IsReduced`, `reduced_ltsEquiv_iff_isIso`, `reduced_ltsEquiv_iff_isIso_hetero` | `Canonicity` |
| Algorithm 1 `alg:non_min_quotient` (`834–846`) | `canQuotient`, `canQuotient_ltsEquiv`, `canQuotient_isReduced`, `canQuotient_isCanonical` | `Canonicity` |
| Prop. `prop:saturate` (`892–894`) | `saturateStep`, `addTauTransitions_state_equiv`, `saturateStep_ltsEquiv`, `saturateStep_noInert` | `Saturation` |
| Def. Covers & Remark (`896–905`) | `CoverableBy`, `Coverable`, `IsCoverOf`, `IsCover`, `IsMinimalCoverOf`, `IsMinimalCover`, `saturateWithCovers` | `Saturation` |
| Example `eg:cover1` (`907–945`) | `CoverExAction`, `coverExampleLTS`, `coverExample_strict_and_cover` | `Minimality` |
| Def. Set Cover (`954–956`) | `Cslib.Complexity.SetCover`, `setCover_npHard` | `ComplexityDefs` |
| Theorem `minhard` (`960–962`) | `MinimisationProblem`, `setCoverToMinLTS`, `computableInPolyTime_setCoverToMinLTS`, `polyTimeReducible_setCover_minimisation`, `minimisation_npHard` | `ComplexityDefs`, `Hardness` |
| Algorithm 2 `alg:min_quotient` (`964–982`) | `minQuotientL1`–`minQuotientL7`, `minCoverChoice`, `minQuotient`, `minQuotient_ltsEquiv`, `minQuotient_isQuotient` | `Minimality` |
| Lemma `lem:desaturate_new` (`1060–1062`) | `desaturate_new_tr` | `Saturation` |
| Cor. `cor:desaturate_new` (`1064–1066`) | `desaturateRemovedSet`, `cor_desaturate_new` | `Minimality` |
| Lemma `lem:cover` (`1070–1077`) | `union_cover_of_minQuotient` | `Minimality` |
| Theorem `thm:min` (`1081–1083`) | `minQuotient_sizeLe` | `Minimality` |
| Cor. `minquotient` (`1140–1142`) | `minQuotient_isMinimal` | `Minimality` |
| Prop. `prop:cover_max` (`1149–1151`) | `prop_cover_max_counterexample` (counterexample), `coverableBy_subset_of_simPreorder_of_isQuotient`, `mem_coverable_iff_exists_max` (repaired) | `Saturation` |
| Canonical minimal quotients (`1153–1155`) | `coverLexRank`, `lexMinCover`, `canonicalMinQuotient_isIso` | `Minimality` |
| NP-completeness (`29–31, 1162`) | `MinWitness`, `minCheck`, `computableInPolyTime_minCheck`, `minimisation_mem_NP`, `minimisation_npComplete` | `NPCompleteness` |

## Upstream Reuse

This formalization builds directly on existing upstream libraries without duplicating carriers or complexity foundations:

- **`Cslib.LTS`**: `Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`, `Cslib.LTS.MTr`, `Cslib.LTS.saturate`, `Cslib.LTS.IsSimulation`, `Cslib.LTS.CanReach`, `Cslib.LTS.generatedBy`, `Cslib.LTS.WeakBisimilarity`, `Cslib.LTS.IsSWBisimulation`.
- **`Cslib.Complexity`**: `Cslib.Complexity.SetCover`, `Cslib.Complexity.encSetCover`, `Cslib.Complexity.GapSetCover_npHard`, `Cslib.Complexity.SetSystem`.
- **`CslibFrontier.Computability`**: `Turing.MultiTapeTM.ComputableInPolyTime`, `Turing.MultiTapeTM.Decoder`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.mem_NP_of_check`.

## Formalization Notes

1. **Lemma `lem:covered_persist` (`main.tex:663–665`, `arXiv:2606.21450`)**:
   The stated lemma assumes only that `L` has no inert transitions (`NoInert L.toLTS x`), and concludes that if `p →^α q` is covered in `L` and a distinct transition `s →^β t` is also covered, then removing `p →^α q` leaves `s →^β t` covered. Without the additional assumption that `L` is a quotient (`IsQuotient L.toLTS x`), two distinct equivalent target states can mutually cover one another's transitions, so removing one transition uncovers the other.
   - **Counterexample**: `Papers.arxiv_2606_21450.lem_covered_persist_counterexample` (`QuotientAndCovered.lean`) constructs a concrete finite 3-state LTS without inert transitions (with two distinct `a`-transitions to two distinct equivalent sink states, valid for both `SimKind.weakSim` and `SimKind.coupledSim`) in which removing one covered transition leaves the other uncovered.
   - **Sharp repair**: `Papers.arxiv_2606_21450.covered_persist_of_isQuotient` proves the statement under `NoInert L.toLTS x` and `IsQuotient L.toLTS x`, matching every application site in the paper (where `L` is already a quotient LTS).

2. **Proposition `prop:cover_max` (`main.tex:1149–1151`, `arXiv:2606.21450`)**:
   The stated proposition assumes only that `L` has no inert or covered transitions (`NoInert L.toLTS x` and `NoCovered L.toLTS x`), and concludes that whenever `p' ⊑_x p'' ⊏_x p`, one has `CoverableBy(p, p') ⊆ CoverableBy(p, p'')`. Without the quotient assumption `IsQuotient L.toLTS x`, two distinct equivalent states `p' ≡_x p''` can behave asymmetrically with respect to `CoverableBy` (a `τ`-transition `p →^τ p''` is not covered by itself, yet is covered by `p →^τ p'`).
   - **Counterexample**: `Papers.arxiv_2606_21450.prop_cover_max_counterexample` (`Saturation.lean`) constructs a concrete finite 3-state LTS without inert or covered transitions (`0 →^a 1`, `0 →^τ 2`, valid for both `SimKind.weakSim` and `SimKind.coupledSim`) witnessing `1 ⊑_x 2 ⊏_x 0` with `(0, τ, 2) ∈ CoverableBy(0, 1) \ CoverableBy(0, 2)`.
   - **Sharp repair**: `Papers.arxiv_2606_21450.coverableBy_subset_of_simPreorder_of_isQuotient` and `Papers.arxiv_2606_21450.mem_coverable_iff_exists_max` prove both the inclusion and the maximality characterization under `NoInert L.toLTS x`, `NoCovered L.toLTS x`, and `IsQuotient L.toLTS x`, which holds at all call sites in Algorithm 2.

## Non-Vacuity & Witness Checks

- `Papers.arxiv_2606_21450.nonvacuity_algorithms_witness` (`Minimality.lean`): exercises both Algorithm 1 (`canQuotient`) and Algorithm 2 (`minQuotient`) on a concrete non-trivial 5-state LTS, verifying `IsReduced`, `IsMinimal`, and non-degenerate size reduction.
- `Papers.arxiv_2606_21450.coverExample_strict_and_cover` (`Minimality.lean`): formalizes Example `eg:cover1` (`main.tex:907–945`), witnessing strict cover-choice sensitivity on a concrete 5-state LTS.
- `Papers.arxiv_2606_21450.nonvacuity_minimisation_yes_no` (`NPCompleteness.lean`): exhibits concrete YES and NO instances of `MinimisationProblem x` for both `weakSim` and `coupledSim`.
- `Papers.arxiv_2606_21450.lem_covered_persist_counterexample` and `Papers.arxiv_2606_21450.prop_cover_max_counterexample`: concrete non-degenerate witnesses for the two repaired hypotheses.
