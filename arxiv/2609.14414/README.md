# Universal Measurability via Alternating Measures (`arXiv:2609.14414v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory formalizes Reznichenko E. A. and Sadovnichiy Yu., *A New Approach to Universal Measurability* (`arXiv:2609.14414v2`, compiled source `gums-en-corrected.tex`), in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

The formalization proves 100% of the definitions, intermediate lemmas, propositions, theorems, and counterexample claims of the `v2` paper:
- **Section 3** (`WeakLocallyConvex.lean`): weak locally convex embeddings into $\mathbb{R}^\Gamma$, perfect $\kappa$-normality, $C$-/$C^*$-/$G_\delta$-density equivalence, and Arhangel'skii countable factorization (`l:lvs:rg`, `p:lvs:kappa`, `t:lcs:c-emb`, `t:lcs:`, `c:lcs:`).
- **Section 1.1 & Section 2** (`Defs.lean`, `MeasureProperties.lean`): signed measure-class structure, Jordan decomposition, weak* compactness, cones and unit balls, functorial pushforwards, and Banakh's embedding and weight theorem (`p:defs:2`, proving equality for `engelkingWeight` on all Tychonoff spaces and for `topologicalWeight` on infinite Tychonoff spaces, matching the Russian/Engelking $w(X) \ge \aleph_0$ convention).
- **Section 1.2** (`UniversalMeasurability.lean`): Rudin–Knowles theorem on compact Hausdorff spaces, universal $\tau$-measurability (`t:gum:1`), and universal measure zero characterizations (`p:umnR`, `p:umnR-ast`).
- **Section 1.4 & Section 4** (`MainTheorem.lean`): full four-way equivalence `(i) ⇔ (ii) ⇔ (iii) ⇔ (iv)` of Theorem `t:main:1` (`gums-en-corrected.tex:731-743`) under $M_p(X) \subseteq M_q(X)$, plus the pushforward inclusion `M(β f)(M_q(X)) ⊆ M_p(Y)` and image equality `M(β f)(M_p(X)) = M(β f)(M_q(X))` (`About this version` `(a)`, `gums-en-corrected.tex:979`).
- **Section 1.5** (`AlternatingMeasures.lean`): all subfunctor reductions (`p:pmpu:1`, `t:pmpu:2`, `t:pmpu:3`).
- **`About this version` counterexamples & verification of `v2` retractions** (`Counterexamples.lean`): constructs the convergent MAD family `convMadFamily` and locally compact, pseudocompact Mrówka–Isbell space `convMadSpace` witnessing `exists_pseudocompact_locallyCompact_not_cStarEmbedded_tau_sigma` (`About this version` `(b)`, `gums-en-corrected.tex:980`), formally verifying why `v2` marked Corollaries `c:main:1` and `c:main:2` as `(Incorrect statement.)` (`L747-753`), removed `v1` condition `(v)` from `t:main:1` (`L979`), and included $M_p(X) \subseteq M_q(X)$ (`L656, L732`, verified on `unitInterval`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A New Approach to Universal Measurability*
- **Author(s)**: Reznichenko E. A., Sadovnichiy Yu.
- **Copyright**: Copyright © 2026 Reznichenko E. A., Sadovnichiy Yu. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14414 (`arXiv:2609.14414v2`, compiled source `gums-en-corrected.tex`; E. A. Reznichenko and Yu V. Sadovnichiy. A new approach to universal measurement. Bulletin of the Institute of Mathematics of the National Academy of Sciences of the Kyrgyz Republic, (2):2, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory & Source Correspondence

All declarations live in `namespace Papers.arxiv_2609_14414` and are exported by `Papers/arxiv_2609_14414.lean`.

### 1. `Papers/arxiv_2609_14414/CompactRiesz.lean`
Compact Hausdorff signed Riesz–Markov–Kakutani representation built directly on `TauCeti`'s `VectorMeasure.regularSubmodule` and `TauCeti.RealRMK`:
- `variation_regular_iff_jordanParts_regular`, `integralContinuousMap_apply_eq_integral`, `integralContinuousMap_toSignedMeasure`, `norm_toDual_regularSubmodule`, `signedRieszCompactEquiv`, `signedRieszCompactEquiv_apply`, `signedRieszCompactEquiv_symm_eq_iff`, `integralContinuousMap_injective`, `regular_signedMeasure_nonneg_iff`.

### 2. `Papers/arxiv_2609_14414/Defs.lean`
Core definitions (§1.1 `L536-563`, §1.2 `L570-578`, §1.3 `L639-656`, §1.4 `L716-727`, §2 `L813-886` of `gums-en-corrected.tex`):
- Weak\* duals & signed Riesz bridge: `MeasureDual`, `measureDualToStrong`, `evalDualCLM`, `diracDual`, `unitBallMeasures`, `nonnegMeasures`, `probMeasures`, `unitBallNonnegMeasures`, `measureDualToSignedMeasure`, `measureDualVariation`, `measureDualPosPart`, `measureDualNegPart`, `measureDual_apply_eq_integral`.
- Measure classes & subfunctors: `MeasureClass` (`d`, `beta`, `R`, `tau`, `sigma`, `a`), `FunctorClass` (`M`, `MPlus`, `U`, `UPlus`, `P`), `isMeasureClass`, `measureSpace`.
- Topological & universal measurability predicates: `IsGδDense`, `IsCEmbeddedIn`, `IsCStarEmbeddedIn`, `IsGδDenseIn`, `IsPerfectlyKappaNormal`, `IsUniversallyPQMeasurable`, `IsUniversallyPMeasurable`, `IsUniversallyPMeasureZero`, `IsUniversallyQPQMeasurable`, `IsUniversallyQPQStarMeasurable`, `IsUniversallyQPMeasurable`, `IsUniversallyQPStarMeasurable`, `IsUniversallyQPMeasureZero`, `IsUniversallyQPStarMeasureZero`, `measureDualMap`, `stoneCechMap`.

### 3. `Papers/arxiv_2609_14414/WeakLocallyConvex.lean`
Section 3 (`gums-en-corrected.tex:892-950`) locally convex spaces in the weak topology and weak\* dual subspaces:
- `isPerfectlyKappaNormal_pi_real`, `IsPerfectlyKappaNormal.of_dense_isEmbedding`, `dense_subspace_cStarEmbedded_implies_gDeltaDense`, `gDeltaDense_implies_cEmbedded_of_perfectlyKappaNormal`, `tfae_dense_in_dense_linearSubspace_pi_real`, `exists_countable_factor_dense_pi_real`.
- `l:lvs:rg`: `weakSpace_dense_linear_embedding_pi_real` (plus weak\* dual analogue `weakDual_dense_linear_embedding_pi_real`).
- `p:lvs:kappa`: `isPerfectlyKappaNormal_weakSpace` (plus `isPerfectlyKappaNormal_dense_submodule_weakDual`).
- `t:lcs:c-emb`: `tfae_dense_weakSpace_embeddings` (plus `tfae_dense_in_dense_submodule_weakDual`).
- `t:lcs:`: `exists_countable_factor_dense_weakSpace` (plus `exists_countable_factor_dense_in_dense_submodule_weakDual`).
- `c:lcs:`: `exists_countable_factor_weakSpace`.

### 4. `Papers/arxiv_2609_14414/MeasureProperties.lean`
Jordan decomposition, measure-class algebra, functorial pushforwards, and Proposition `p:defs:2` (`gums-en-corrected.tex:536-563, 716-727, 813-863`, `p:defs:2` `L840-849`):
- Jordan & compactness: `measureDualVariation_eq_posPart_add_negPart`, `norm_measureDualToStrong_eq_variation`, `mem_nonnegMeasures_iff_negPart_eq_zero`, `isCompact_unitBallMeasures`, `isCompact_probMeasures`, `isEmbedding_diracDual`.
- Inclusions, cones, and weak\* density: `isMeasureClass_{d,beta}_subset_R`, `isMeasureClass_R_subset_tau`, `isMeasureClass_tau_subset_sigma`, `isMeasureClass_sigma_subset_a`, `isMeasureClass_a_eq_univ`, `measureSpace_mono`, `measureClassSubmodule`, `mem_isMeasureClass_iff_posPart_negPart`, `dense_{finiteDiracSpan,measureClassSubmodule,measureSpace_M}`, `isMeasureClass_eq_cone_diff`, `measureSpace_MPlus_eq_cone`, `measureSpace_U_eq_convex`.
- Pushforwards: `measureDualVariation_measureDualMap_le`, `measureDualMap_stoneCechMap_mapsTo`.
- Proposition `p:defs:2` (`Banakh1995ru`): `stoneCechInclusion`, `isEmbedding_measureDualMap_probMeasures_{tau,R}`, `image_measureDualMap_probMeasures_{tau,R}` (using canonical `MeasureTheory.innerMeasure`), `engelkingWeight_probMeasures_{tau,R}_eq`, `topologicalWeight_probMeasures_{tau,R}_eq`, `engelkingWeight_image_probMeasures_{tau,R}_eq`, `topologicalWeight_image_probMeasures_{tau,R}_eq`.

### 5. `Papers/arxiv_2609_14414/UniversalMeasurability.lean`
Section 1.2 (`gums-en-corrected.tex:609-636`):
- Rudin–Knowles theorem: `rudin_knowles_compact`, `rudin_knowles_compact_signed`.
- Theorem `t:gum:1`: `universallyTauMeasurable_nullMeasurable_any_embedding`, `tfae_universallyTauMeasurable`.
- Proposition `p:umnR`: `universallyRMeasureZero_iff_forall_compact_isScattered`.
- Proposition `p:umnR-ast`: `universallyPMeasureZero_iff`.

### 6. `Papers/arxiv_2609_14414/MainTheorem.lean`
Theorem `t:main:1` and `About this version` `(a)` (`gums-en-corrected.tex:731-743, 958-967, 979`):
- Theorem `t:main:1`: `tfae_universallyM_pq_measurable` (`(i) ⇔ (ii) ⇔ (iii) ⇔ (iv)` under $M_p(X) \subseteq M_q(X)$), `gDeltaDense_sigma_a_implies_isPseudocompact`.
- `About this version` `(a)`: `universallyM_pq_measurable_implies_pushforward` (`M(β f)(M_q(X)) ⊆ M_p(Y)`) and `image_measureDualMap_stoneCechMap_eq_of_gDeltaDenseIn` (`M(β f)(M_p(X)) = M(β f)(M_q(X))`).

### 7. `Papers/arxiv_2609_14414/AlternatingMeasures.lean`
Re-exports `MainTheorem` and formalizes Section 1.5 (`gums-en-corrected.tex:763-783, 971`):
- Proposition `p:pmpu:1`: `universallyQPQStarMeasurable_of_universallyQPQMeasurable`.
- Theorem `t:pmpu:2`: `universallyM_pq_of_convex_subfunctor_star`.
- Theorem `t:pmpu:3`: `universallyP_iff_universallyMPlus`, `universallyPStar_iff_universallyMPlusStar`.

### 8. `Papers/arxiv_2609_14414/Counterexamples.lean`
Convergent MAD family `convMadFamily` and Mrówka–Isbell space `convMadSpace` witnessing `About this version` `(b)` and verifying the `v2` retractions (`gums-en-corrected.tex:731-753, 974-983`):
- Construction & properties: `convMadFamily`, `convMadSpace`, `isMaximalAlmostDisjointFamily_convMadFamily`, `t35Space_convMadSpace`, `locallyCompactSpace_convMadSpace`, `isPseudocompact_convMadSpace`, `countable_of_isCompact_convMadSpace`, `isMeasureClass_{tau,R}_eq_d_convMadSpace`, `isMeasureClass_sigma_eq_univ_convMadSpace`, `convLimitMap`, `surjective_convLimitMap`, `pushforward_convMadSpace`, `lebesgueUnitDual`, `lebesgueLift`.
- `About this version` `(b)` counterexample & retraction witnesses: `nonvacuous_psiCounterexample`, `exists_pseudocompact_locallyCompact_not_cStarEmbedded_tau_sigma`, `refute_corollary_main_1`, `refute_corollary_main_2`, `refute_theorem_main_1_v_implies_iv`, `refute_theorem_main_1_v_implies_i`, `counterexample_theorem_main_1_without_inclusion`.

*(Note: Literature summary `Note` blocks `n:1` at `gums-en-corrected.tex:583-605` and `gums-en-corrected.tex:674-709` and open `Problem` environments at `gums-en-corrected.tex:661-664` and `gums-en-corrected.tex:785-800` report background literature or open questions without paper proofs.)*
