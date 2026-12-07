# `arxiv-2604.07750`: A Finite-Sample Borel–Cantelli Inequality under $m$-Dependence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chatchawan Panraksa,
*A finite-sample Borel–Cantelli inequality under $m$-dependence*,
*Statistics and Probability Letters* 236 (2026), 110775, DOI `10.1016/j.spl.2026.110775`
(`arXiv:2604.07750v1`, `STAPRO-D-25-00587_Arxiv.tex`).

## Formalization Notes

All headline results (Theorem 2, Corollary 3, and Theorem 4), supporting definitions, exponent
comparisons, and proof steps match `arXiv:2604.07750v1` faithfully with no source discrepancies. The Lean
formalization adopts the following minor, strictly generalizing conventions:

- **All nonnegative dependence ranges $m \in \mathbb{N}$**: Theorem 2 and Theorem 4 are stated in
  the paper for $m \ge 1$; the Lean theorems hold uniformly for all `m : ℕ`, recovering the
  mutually independent case at $m = 0$.
- **Restricted and global index domains**: Theorem 2 and Theorem 4 are proved both for sequences
  that are $m$-dependent on `Set.Icc 1 N` (`IsMDependentEventsOn (Set.Icc 1 N) m A P`) and for
  globally $m$-dependent sequences (`IsMDependentEvents m A P`); Corollary 3 is proved for both
  `IsMDependentEventsOn (Set.Ici 1) m A P` and `IsMDependentEvents m A P`.
- **Unrestricted window function in Corollary 3**: The proof uses only
  $\sum_{k=1}^{\phi(n)} \mathbb{P}(A_k) \ge n$ and $\mathbb{P}(A_k) \le 1$ (which automatically
  ensure $i < \phi(i + N)$ for all $i \ge 0$ and $N \ge 1$ via
  `lt_apply_add_of_le_sum_measureReal`), so monotonicity of `φ : ℕ → ℕ` is not required as a
  hypothesis.
- **Explicit measure-theoretic hypotheses**: Ambient probability-space (`[IsProbabilityMeasure P]`)
  and measurability (`MeasurableSet (A k)`) assumptions are recorded explicitly, with real-valued
  probabilities written via `MeasureTheory.Measure.real` (`P.real`).
- **Exact shift-weighted intermediate bound**: For Theorem 4, the formalization also exposes the
  sharper `weightedLocalIntersectionSum` bound reflecting the exact pair shift multiplicity
  $m - (\ell - i)$ before applying $1 - (\ell - i)/m \le 1$ to obtain `localIntersectionSum`.

## Source & Attribution

- **Title**: *A finite-sample Borel--Cantelli inequality under $m$-dependence*
- **Author(s)**: Chatchawan Panraksa
- **Copyright**: Copyright © 2026 Chatchawan Panraksa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07750 (`arXiv:2604.07750v1`); DOI: https://doi.org/10.1016/j.spl.2026.110775; Statistics and Probability Letters 236 (2026), 110775
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, theorem, corollary, proof step, and comparison remark in `arXiv:2604.07750v1`
is formalized in the `Papers.arxiv_2604_07750` namespace and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), together with concrete moving-conjunction Bernoulli
witnesses demonstrating non-vacuity and both comparison regimes between Theorem 2 and Theorem 4.

## Umbrella Target

- `Papers.arxiv_2604_07750` (`Papers/arxiv_2604_07750.lean`)

## Module Breakdown and Source Correspondence

| Module (`Papers.arxiv_2604_07750.*`) | Source Coverage (`arXiv:2604.07750v1`) | Key Formalized Declarations |
|---|---|---|
| `MDependence` | Section 1, Section 2 (Definition 1) | `indexSetEdist`, `eventBlockSigma`, `IsMDependentEventsOn`, `IsMDependentEvents`, `IsMDependentEventsOn.iIndepSet_of_lt_natAbs`, `IsMDependentEventsOn.iIndepSet_modEq_subtype`, `isMDependentEvents_zero_iff_iIndepSet`, `IsKIndependent.isMDependentEvents_preimage`, `prod_one_sub_le_exp_neg_sum`, `movingConjEvent`, `isMDependentEvents_movingConjEvent`, `not_isMDependentEventsOn_pred_movingConjEvent` |
| `FiniteSample` | Section 1, Section 3 (Theorem 2, Corollary 3) | `sum_Icc_eq_sum_range_filter_mod`, `exists_mod_class_sum_ge_div_succ`, `IsMDependentEventsOn.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum`, `IsMDependentEventsOn.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc` (Theorem 2), `IsMDependentEventsOn.one_sub_exp_neg_sum_le_measureReal_biUnion_Icc_zero`, `one_div_two_mul_lt_one_div_succ`, `IsMDependentEventsOn.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window` (Corollary 3), `IsMDependentEventsOn.measure_limsup_eq_one_of_tendsto_sum_atTop` |
| `ShiftedBlocks` | Section 3.1 (Theorem 4 proof Steps 1, 3, and 4; Eqs. (3) and (4)) | `shiftedBlockIndices`, `shiftedBlockEvent`, `IsMDependentEventsOn.isMDependentEvents_shiftedBlockEvent` (Step 1), `localPairFinset`, `localIntersectionSum`, `weightedLocalIntersectionSum`, `sub_sum_lt_le_measureReal_biUnion` (Step 3), `card_filter_mem_shiftedBlockIndices_pair` (Step 4), `le_avg_sum_measureReal_shiftedBlockEvent`, `sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent` |
| `LocalIntersection` | Section 3.1 (Theorem 4, Eq. (1), Step 2 Eq. (2), Step 5, Comparison with Theorem 2), Section 4 | `IsMDependentEventsOn.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc` & `..._tsum_...` (Step 2), `IsMDependentEventsOn.one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc` & `IsMDependentEventsOn.one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc` (Theorem 4), `localIntersection_bound_eq_finiteSample_bound_one`, `finiteSample_bound_lt_localIntersection_bound_iff`, `joint_nonvacuity_movingConjEvent_two`, `finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter`, `localIntersection_bound_lt_finiteSample_bound_movingConjEvent_half` |
