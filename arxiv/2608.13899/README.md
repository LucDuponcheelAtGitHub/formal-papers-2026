# Formalization of `arXiv:2608.13899`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source audited: `Hardin_Taylor_for_arxiv.tex` (`arXiv:2608.13899`).

### Note

None. Every compiled definition, lemma, proposition, theorem, and probabilistic argument in `arXiv:2608.13899` holds verbatim as stated and has been formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalization Notes

- **General trajectory codomain `S : Type*` in Sections II–III**: The paper states Section II's setup for a multi-element state set `S` (noting `S = {0, 1}` or `S = ℝ`). Because the monotonicity lemma, well-ordering of `failureSet`, countability, nowhere density, and course-correction anchoring hold without assuming `Nontrivial S` (when `Subsingleton S`, `failureSet r f` is empty), `Papers.arxiv_2608_13899.Predictor` leaves `S : Type*` unconstrained, while `[Nontrivial S]` is restored for the existence of failing continuations in Section V (`exists_continuation_fail_at`, `no_online_criterion_for_failureSet`), and `S = ℝ` is specialized in Sections IV and VI exactly as in the paper.
- **Countable rational union in `[ftnote1]` and Section VI**: `measure_successEvent_eq_zero_of_rat_null` proves `μ (successEvent r h) = 0` directly from the positive-rational interval-agreement null condition of `[ftnote1]` for any measurable space structure on `continuationClass h`, and `figure_one_realization` instantiates the Section VI reconciliation theorem on the concrete Gaussian-shift probability measure `continuationGaussianLaw r h` on the product subtype measurable space.

## Source & Attribution

- **Title**: *Does the Hardin-Taylor Predictor Actually Predict the Future? Yes; but Only in Retrospect*
- **Author(s)**: Ulvi Yurtsever
- **Copyright**: Copyright © 2026 Ulvi Yurtsever (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13899 (`arXiv:2608.13899v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, footnotes, and figures of `Hardin_Taylor_for_arxiv.tex` (`arXiv:2608.13899`).

## Modules

- [`PaperLib.Topology.Order.WellOrderedSet`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Order/WellOrderedSet.lean): reusable order-theoretic, topological, and measure-theoretic library for well-ordered subsets (`Set.IsWF`) of linearly ordered spaces (least strict upper successors `Set.IsWF.strictSucc`, disjoint gap intervals, countability in second-countable and separable dense order topologies `Set.IsWF.countable`, nowhere density `Set.IsWF.isNowhereDense`, vanishing under singleton-null and absolutely continuous Borel measures `Set.IsWF.measure_zero_of_absolutelyContinuous`, and sharpness examples).
- [`Papers.arxiv_2608_13899.Predictor`](Papers/arxiv_2608_13899/Predictor.lean) (Sections II–III): `pastHistory`, `continuationClass`, `woLe`, `selector`, `predictor`, `SucceedsAt`, `failureSet`, monotonicity (`predictor_woLe_of_lt`, `predictor_lt_of_disagree`), the Hardin–Taylor theorem (`failureSet_isWF`, `failureSet_countable`, `failureSet_isNowhereDense`, `hardinTaylor_theorem`), and course-correction anchoring (`courseCorrection_anchoring`, `predictor_eq_self_of_no_later_failure`).
- [`Papers.arxiv_2608_13899.SanityCheck`](Papers/arxiv_2608_13899/SanityCheck.lean) (Sections IV–V): the two-function sanity check (`stepZeroOne`, `constZeroTraj`, `two_function_sanity_check`, `pastHistory_stepZeroOne_ne_of_pos`), sharpness witnesses across well-orders (`exists_wellOrder_two_func_fail_f1_succ_f2`, `exists_wellOrder_two_func_succ_f1_fail_f2`), and the online-prediction / offline-verification dichotomy (`predictor_online_of_pastHistory_eq`, `succeedsAt_selector_continuation`, `exists_continuation_fail_at`, `no_online_criterion_for_failureSet`).
- [`Papers.arxiv_2608_13899.Probabilistic`](Papers/arxiv_2608_13899/Probabilistic.lean) (Section VI, `[ftnote1]`, Figure 1): Lebesgue and absolutely-continuous nullity of `failureSet` in time (`volume_failureSet_eq_zero`, `measure_failureSet_eq_zero_of_ac`, `ae_not_mem_failureSet_of_ac`), the continuation-space success event `successEvent` and its countable rational-union decomposition (`successEvent_eq_iUnion_rat`, `measure_successEvent_eq_zero_of_rat_null`, `measure_successEvent_eq_zero`, `ae_mem_failureSet_continuation`), the concrete Gaussian continuation law `continuationGaussianLaw`, the Section VI reconciliation theorem (`section_six_reconciliation`), and its Figure 1 instantiation (`figure_one_realization`).
- [`Papers.arxiv_2608_13899`](Papers/arxiv_2608_13899/): top-level umbrella module re-exporting `Predictor`, `SanityCheck`, and `Probabilistic`.
