# Formalization of `arXiv:2609.36313v2` (*On canonicity of almost linear minimal orders*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On canonicity of almost linear minimal orders*
- **Author(s)**: Grzegorz Jagiella
- **Copyright**: Copyright © 2026 Grzegorz Jagiella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36313 (`arXiv:2609.36313v2`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all definitions, facts, remarks, lemmas, propositions, theorems, and corollaries of Grzegorz Jagiella's *On canonicity of almost linear minimal orders* (`arXiv:2609.36313v2`, `minimal2.tex`) in Lean 4 inside `namespace Papers.arxiv_2609_36313`, built on canonical model-theoretic and order-theoretic carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Every theorem and intermediate result (including the Tanović dichotomy `I_<(M)` infinite ⇒ cofinite, quantifier elimination for `(ℕ, ≤, succ, 0)`, and the stable-embedding trace theorem for `(L(M), <)`) is proved directly under standard Lean axioms, with no external axioms and no `sorry`.

## Module Structure & Source Correspondence

| Module | Source Section (`minimal2.tex`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `OrderRelations.lean` | Section 1.2 (lines 104–126) | `RelBicomparable`, `RelStrictPart`, `RelIncomp`, `upperCone`, `lowerCone`, `incompSet`, `DefinableRel₂` |
| `DimOneInterpretations.lean` | Sections 1.1 & 1.3 (lines 101–103, 130–147) | `DimOneInterprets`, `isMinimal_of_dimOneInterprets`, `quotientLinearOrder`, `OrderInterprets`, `orderInterprets_iff_exists_surjective`, `OrderInterprets.infinite_iff_exists_infinite_chain`, `exists_orderInterprets_iff_forall_isAntichain_incompSet`, `InterpretsLinearOrder`, `InterpretsOmega` |
| `AlmostEqual.lean` | Section 2 (`def:almost_equal`, `def:omega_interpreting`, lines 149–163, 240–247) | `AlmostEqual`, `definable_empty_symmDiff_of_almostEqual`, `interdefinable_of_almostEqual`, `nat_orderIso_eq_refl`, `OrderInterprets.levelMap`, `OrderInterprets.levelSet`, `OrderInterprets.finite_levelSet` |
| `MonsterModel.lean` | Section 2 (Remark 2.2, lines 160–162) | `inducedConstantsStructure`, `IsNonAlgebraicType`, `existsUnique_isNonAlgebraicType`, `nonAlgType`, `RealizesTypeOver`, `typeRealizations`, `almostEqual_iff_agree_on_nonAlg`, `exists_monster_almostEqual_iff_agree_on_nonAlg` |
| `TanovicDichotomy.lean` | Section 2 (lines 166–180) | `lowerPart`, `upperPart`, `incompPart`, `exists_infinite_chain_iff_forall_fin_chain`, `countable_of_exists_infinite_chain`, `incompPart_compl_finite_of_infinite` |
| `MinimalOrders.lean` | Section 2 (`fact:chains_type`, `fact:type_fixed`, lines 180–239) | `IsTypeZero`, `IsTypeOm`, `IsTypemO`, `IsTypeOmO`, `isType_cases`, `normalization`, `IsNormalized`, `exists_almostEqual_parts_empty_or_infinite`, `exists_ascending_chain_iff`, `exists_descending_chain_iff`, `type_fixed_of_isTypeOm`, `type_fixed_of_isTypemO`, `type_fixed_of_isTypeOmO`, `infinite_minimal_linearOrder_orderIso`, `infinite_minimal_linearOrder_interdefinable` |
| `NatSumDualMinimality.lean` | Section 2 (lines 187–188, 235–237) | `isMinimal_natSumDualStrictOrder` |
| `MinimalOrderExamples.lean` | Section 2 (lines 187–188, 235–237) | `isTypeOm_nat_lt`, `isNormalized_nat_lt`, `isMinimal_natDualStrictOrder`, `isTypemO_natDual_lt`, `isTypeOmO_natSumDual_lt`, `unique_normalized_of_isTypeOm`, `unique_normalized_of_isTypemO`, `unique_normalized_of_isTypeOmO`, `fact2_8_exact_two_minimal_linearOrders` |
| `TriangleOrder.lean` | Section 2 (line 230) | `TrianglePair`, `exists_incomparable_trianglePair`, `not_trichotomous_trianglePair`, `not_total_trianglePair`, `incompSet_trianglePair`, `incompSetEquivFin`, `orderInterprets_nat_trianglePair`, `isTypeOm_trianglePair`, `isMinimal_trianglePair` |
| `TypeOmUniqueness.lean` | Section 3.1 (`lem:limits`–`thm:characterization`, lines 248–316) | `interpretsOmega_iff_isTypeOm_or_isTypemO`, `interpretsOmegaPlusDual_iff_isTypeOmO`, `finite_classes_and_eventually_isAntichain_of_infinite_quotient`, `omega_extends_of_isNormalized`, `omega_extends_cofinite`, `almostEqual_of_orderInterprets_nat`, `greatest_almostEqual_of_orderInterprets_nat`, `strictPlus`, `orderInterprets_nat_iff_eq_strictPlus`, `characterization_maximal_almostEqual_class` |
| `PreorderIterates.lean` | Section 3.2 (`fact:order_preorder`–`lem:not_minimal`, lines 318–363) | `preorderOfStrictOrder`, `interpretsOmega_iff_exists_linear_preorder`, `preorderPlus`, `incompMax`, `preorderPlus_iff_or_incompMax`, `relStrictPart_le_relStrictPart_preorderPlus`, `preorderIter`, `total_of_eq_preorderPlus`, `natOrderFunLang`, `isMinimal_natOrderFun_iff_eventually_const_sub` |
| `PreorderExtension.lean` | Section 3.2 (`prop:bounded_chains`–end of Sec. 3, lines 365–406) | `exists_uniform_bound_chains_incompSet`, `stabilizes_preorderIter_iff_interpretsOmega`, `reflClosureRel`, `normalization_relStrictPart_preorderIter_interpretsOmega`, `definable_strictOrder_of_orderInterprets`, `coarsest_equivalence_relIncomp_of_orderInterprets_nat` |
| `OmegaQE.lean` | Section 4 (lines 408–414) | `omegaOrderSuccZero`, `hasQuantifierElimination_omegaOrderSuccZero`, `definableFun_succ_order`, `definable_order_iff_omegaOrderSuccZero`, `isMinimal_natOrder`, `isMinimal_natStrictOrder` |
| `OmegaOrders.lean` | Section 4 (`fact:submonoid`, lines 414–430) | `natSubmonoidLe`, `definable₂_empty_natSubmonoidLe_of_cofinite`, `isPartialOrder_natSubmonoidLe_iff`, `exists_cofinite_addSubmonoid_of_definable_order`, `exists_cofinite_set_addSubmonoid_of_definable_order` |
| `ColexReduction.lean` | Section 5 (`prop:n_to_one`, lines 445–458) | `toColex_lt_toColex_iff_sdiff`, `dim_pos_of_infinite`, `extCoord`, `definable_extCoord_lt`, `exists_definable₂_strictOrder_of_surjective_fin`, `exists_definable₂_strictOrder_nat_of_surjective_fin` |
| `DimensionReduction.lean` | Section 5 (`prop:n_to_one`, lines 445–458) | `ofWholeDimOneStrictOrder`, `ofWholeDimOneOrder`, `exists_dim_one_interpretation_strictOrder_of_interpretable`, `exists_dim_one_interpretation_strictOrder_nat_of_interpretable`, `exists_dim_one_interpretation_order_of_interpretable`, `exists_dim_one_interpretation_order_nat_of_interpretable` |
| `PureOrderTrace.lean` | Section 5 (`thm:stable_embedding`, lines 435–444) | `isTypeOm_lowerPart_strictOrder`, `definable_lowerPart_iff_exists_trace`, `definableRel₂_lowerPart_iff_exists_trace`, `isMinimal_lowerPart_strictOrder`, `stablyEmbedded_lowerPart_strictOrder` |
| `StableEmbedding.lean` | Section 5 (`prop:interpretation_M_LM`, `thm:question_variants`, lines 459–480) | `subrelStructure`, `interpretsLinearOrder_of_lowerPart`, `Variant1`–`Variant4`, `variant1_iff_variant2`, `variant2_iff_variant4`, `variant3_iff_variant4`, `variant4_imp_variant1`, `question_variants_tfae` |

## Canonical Upstream Carriers

- `PaperLib.ModelTheory.Stability.DefinableClosure`: `FirstOrder.Language.IsMinimal`, `Set.Definable₁`
- `PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation`: `FirstOrder.Language.Interpretation`, `Interpretable`
- `PaperLib.ModelTheory.LinearOrder.StrictOrder`: `Language.strictOrder`, `IsStrictOrdered`, `StrictOrderedStructure`, `strictOrderStructure`, `linearOrderOfStrictTotalOrder`
- `PaperLib.ModelTheory.LinearOrder.{QuantifierElimination,AtomicDNF,IntervalWitness}`: quantifier elimination infrastructure
- `PaperLib.ModelTheory.Saturation.{Defs,KappaSaturatedExtension,DefinableSetDichotomy}`: `IsLambdaSaturated`, `exists_elementaryEmbedding_isLambdaSaturated_succ_lift_mk`, `IsLambdaSaturated.exists_realize_fin_type`
- `Mathlib.ModelTheory.Types`: `Theory.CompleteType`, `typeOf`
- `Mathlib.ModelTheory.Order`: `Language.order`, `Language.orderStructure`
- `TauCeti.ModelTheory.Order`: `orderedStructure_orderStructure`
- `Mathlib.Combinatorics.Colex`, `Mathlib.Order.Sum.Order`, `Mathlib.Order.WithBot`, `Mathlib.Data.List.TFAE`

## Verification

Scoped verification targets the Lake library `Papers_arxiv_2609_36313` (all 18 modules in `Papers/arxiv_2609_36313/`), checking compilation, linter hygiene, `module-system`, and axiom usage (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only).

## Related formalizations

- **Companion Lean 4 formalization (Grzegorz Jagiella)** — Authors' companion Lean 4 formalization described in arXiv:2609.36313 (no separate public repository URL); this Lean 4 package is an independent AI-generated formalization from the paper.
