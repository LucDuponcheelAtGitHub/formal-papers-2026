# Sharp Order-Preserving Integer Models for Short Additive Equalities (`arXiv:2609.08915`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms, of the main article and mathematical
technical supplement of Enkai Zhang, *Sharp order-preserving integer models for short additive
equalities* (`arXiv:2609.08915`).

## Source & Attribution

- **Title**: *Sharp order-preserving integer models for short additive equalities*
- **Author(s)**: Enkai Zhang
- **Copyright**: Copyright © 2026 Enkai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08915 (`arXiv:2609.08915v1`); arXiv math.NT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For an ordered `m`-element real alphabet `T : Fin m → ℝ` (`StrictMono T`) and an integer order
`q ≥ 1`, an ordered integer alphabet `S : Fin m → ℤ` is an order-preserving `q`-model of `T`
(`IsOrderModel q T S`) when `S` is strictly increasing and vanishes on the exact same balanced
integer relations of positive mass at most `q` as `T` (equivalently, when the order-preserving
bijection `T_i ↦ S_i` is an additive Freiman `q`-isomorphism). Writing `M_q(T)` (`minModelDiam q T`)
for the minimum diameter `S_{m-1} - S_0` among order-preserving integer `q`-models of `T`, `H_m(q)`
(`universalModelDiam m q`) for the supremum of `M_q(T)` over all ordered `m`-element real
alphabets, and `L_m(q)` (`minRelFreeDiam m q`) for the minimum diameter of an `m`-element integer
alphabet with no nonzero balanced relation of mass at most `q`, this formalization proves under
standard Lean axioms:

- **Main Theorem A (`theorem_A`, `universalModelDiam_four_eq`)**: Every ordered four-element real
  alphabet admits a primitive order-preserving `q`-model of diameter at most `q(q + 1)` for `q ≥ 2`
  (and `3` for `q = 1`), with equality `H_4(q) = q(q + 1)` for `q ≥ 2`, `H_4(1) = 3`, exact
  relation-free minimum `L_4(q) = ⌊(q + 1)(q + 2)/2⌋ + [q odd]` (`minRelFreeDiam_four_eq`), and
  exact per-rank maxima `L_4(q)`, `q(q + 1)`, and `q^2` (`maxModelDiamOfRank_four_zero`,
  `maxModelDiamOfRank_four_one`, `maxModelDiamOfRank_four_two`).
- **Main Theorem B (`theorem_B`, `universalModelDiam_five_eq`)**: Every ordered five-element real
  alphabet admits a primitive order-preserving `q`-model of diameter at most `q^2(q + 1)` for
  `q ≥ 2`, and `H_5(q) = q^2(q + 1)`.
- **Main Theorem C (`theorem_C`, `universalModelDiam_six_two`)**: Every ordered six-element real
  alphabet admits a primitive order-preserving `2`-model of diameter at most `24`, and
  `H_6(2) = 24`, backed by a complete certified classification of all feasible rank-`≤ 2`
  two-relation flats (`six_classification_prop`).
- **Main Theorem D (`flag_primitive_model`, `flag_rank_sensitive_bound`)**: General flag-sum
  existence and explicit diameter bound `d · H · q^{d(d - 1)/2}` in terms of relation kernel
  dimension `d` and basis mass product `H`.
- **Main Theorem E (`corank_two_primitive_model`, `corank_two_universal_sharp`)**: Sharp `H · (q + 1)`
  and `q^{m - 3}(q + 1)` bounds for two-dimensional relation kernels, together with the alternative
  lattice-cone subdivision proof (`lattice_corank_two_primitive_model_of_basis`) and the
  three-dimensional empty-tetrahedron obstruction (`empty_tetrahedron_obstruction`).
- **Main Theorem F (`theorem_F`, `general_bounds`)**: Face-lifting recurrence
  `H_m(q) ≤ q^{m - 2} + H_{m - 1}(q)` (`universalModelDiam_lifting_le`), two-sided bounds
  `q^{m - 2} + q^{m - 3} ≤ H_m(q) ≤ ∑_{j = 2}^{m - 2} q^j` (`m ≥ 5`), fixed-`m` asymptotic
  `H_m(q) - (q^{m - 2} + q^{m - 3}) = O_m(q^{m - 4})`, `H_3(q) = q + 1`, and `48 ≤ H_7(2) ≤ 56`.
- **Main Theorem G & Exact Families (`cluster_family_exact`, `theorem_G`, `append_qmax_exact`,
  `proper_power_family`)**: Exact `(k + 1)`-letter cluster formula `M_q(A) = q L_k(q)`, five-letter
  cluster formula `q L_4(q)`, power-appending identity `M_q(T ∪ {q C}) = q M_q(T)`, exact value
  `L_5(2) = 11` (`minRelFreeDiam_five_two`), and the rank-one proper-power family of mass `q - 1`
  and diameter `(q - 1)(q/2)(q + 4) = q L_4(q) - 3q` for even `q ≥ 4` with `q ≢ 2 (mod 6)`.
- **Applications (`finite_spectrum_transfer`, `relationLine_failure_set_finite`,
  `labelRealizationLen_bounds`)**: Equality of finite real and integer additive-square-free word
  spectra `finiteRealSpectrum m = finiteIntSpectrum m` (`m ≥ 2`) with explicit diameter bounds below
  any length cutoff `L ≥ 4`, rationality and finiteness of the failure set on the fixed four-letter
  relation line `{0, 1, x, x + 2}`, and improved bounds on Nathanson's label-level sumset
  realization length `N(h, k)`.

## Module Structure and Source Correspondence

All declarations live in `namespace Papers.arxiv_2609_08915` and are re-exported by the top-level
module `Papers/arxiv_2609_08915.lean`.

| Module | Source Labels | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | `M-def:model`, `M-rem:freiman`, `M-sec:prelim` | `IsBalanced`, `balancedMass`, `zeroProfile`, `IsOrderEquiv`, `IsOrderModel`, `minModelDiam`, `universalModelDiam`, `minRelFreeDiam`, `IsAddFreimanIso`, `shortRelSubspace`, `shortRelRank`, `realKernel` |
| `Elementary.lean` | `M-lem:elementary`, `M-sec:prelim` | `exists_hasNoShortRelInt`, `exists_primitive_isOrderModel_alphabetDiam_eq_minModelDiam`, `universalModelDiam_one`, `universalModelDiam_two`, `universalModelDiam_mono`, `finrank_realKernel`, `exists_isOrderModel` |
| `TransferMinor.lean` | `M-lem:mass-minor`, `M-rem:mass-minor-rows`, `M-cor:max-rank` | `IsUnitTransfer`, `det_abs_le_prod_mass`, `cofactorVec`, `max_rank_primitive_model_of_basis`, `max_rank_primitive_model`, `four_rank_two_sharp`, `max_rank_power_sharp` |
| `FlagModel.lean` | `M-lem:chamber-extension`, `M-thmD`, `M-thm:flag-model` | `IsOrderingFace`, `IsFaceChamber`, `chamber_extension`, `exists_chamber_extreme_ray_outside`, `flag_primitive_model_of_basis`, `flag_primitive_model`, `flag_rank_sensitive_bound`, `universalModelDiam_le_geom_sum` |
| `L4Formula.lean` | `M-rem:four-ranks`, `S-tab:L4` | `rankZeroFourModel`, `hasNoShortRelInt_rankZeroFourModel`, `le_minRelFreeDiam_four`, `minRelFreeDiam_four_eq`, `minRelFreeDiam_four_eq_choose`, `minRelFreeDiam_four_table` |
| `FiveSupport.lean` | `M-lem:append-qc-plus-one`, `M-lem:model-near-end`, `M-lem:model-append-minus-one`, `M-lem:rank-one-support` | `hasNoShortRelInt_append_qc_plus_one`, `isOrderModel_snoc_q_mul_sub_one`, `isOrderModel_insertOneMulQ`, `HasMassDropFacet`, `HasTwoZeroGapFace`, `IsThreeAnchorSupport`, `IsMiddleFreeCoprime`, `rank_one_support_reduction` |
| `SixHyperplanes.lean`, `SixFlats.lean`, `SixFlatData.lean`, `SixFlatCerts.lean` | `M-prop:six-classification`, `S-tab:hyperplanes`, `S-tab:distribution`, `S-supp:models` | `sixHypRows`, `zeroMask2`, `feasibleFlats`, `recordedModel`, `recordedDiam`, `minModelDiam_eq_recordedDiam`, `extremal_models_six_two`, `six_classification_prop` |
| `CorankAndLattice.lean` | `M-thmE`, `M-thm:corank-model`, `S-rem:lattice-proof`, `S-rem:empty-tetrahedron` | `corank_two_primitive_model`, `corankTwoWitness_sharp`, `corank_two_universal_sharp`, `example_four_minModelDiam_eq_six`, `lattice_corank_two_primitive_model_of_basis`, `empty_tetrahedron_obstruction` |
| `FourLetters.lean` | `M-thmA`, `M-thm:sharp-four-model`, `M-rem:four-ranks` | `sharp_four_model`, `universalModelDiam_four_eq`, `theorem_A`, `four_non_monotone_freiman_witness`, `maxModelDiamOfRank_four_zero`, `maxModelDiamOfRank_four_one`, `maxModelDiamOfRank_four_two` |
| `FiveRankOne.lean`, `FiveLetters.lean` | `M-lem:model-near-end`, `M-prop:rank-one-mass`, `M-thmB`, `M-thm:sharp-five-model`, `M-cor:five-rank-zero`, `S-tab:instances` | `isOrderModel_snoc_q_mul_sub_one`, `rank_one_five_mass_bound`, `sharp_five_model`, `universalModelDiam_five_eq`, `theorem_B`, `five_rank_zero_explicit`, `minRelFreeDiam_five_le`, `five_instances_table` |
| `LiftingAndSix.lean` | `M-thm:lifting`, `M-thmF`, `M-thm:general-bounds`, `M-cor:seven-two`, `M-cor:label`, `M-thmC`, `M-thm:six-two` | `exists_primitive_isOrderModel_lifting`, `universalModelDiam_lifting_le`, `universalModelDiam_asymptotic`, `theorem_F`, `exists_orderPreserving_addFreimanIso_int`, `universalModelDiam_six_two`, `theorem_C`, `universalModelDiam_seven_two_bounds` |
| `ExactFamilies.lean` | `M-thm:cluster-k`, `M-thmG`, `M-thm:cluster-model`, `M-lem:append-qmax` | `exists_rationally_independent_strictMono_Ioo`, `cluster_family_exact`, `cluster_five_exact`, `theorem_G`, `append_qmax_exact`, `universalModelDiam_mul_le_succ` |
| `ProperPower.lean` | `M-cor:six-explanations`, `M-rem:mass-range`, `M-prop:proper-power`, `M-rem:proper-power-scope` | `minRelFreeDiam_five_two`, `six_explanations`, `mass_range_comparison`, `proper_power_family`, `proper_power_scope` |
| `AdditiveSquareFree.lean` | `M-lem:good-transfer`, `M-prop:spectrum-transfer`, `M-rem:relation-line`, `M-rem:label-length`, `S-tab:witnesses` | `hasAdditiveSquare_iff_of_isOrderEquiv`, `finite_spectrum_four`, `finite_spectrum_transfer`, `anisotropic_four_rank_two_bound`, `relationLine_failure_set_finite`, `labelRealizationLen_bounds`, `witnesses_table_summary` |
