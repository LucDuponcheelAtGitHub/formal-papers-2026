# The Unique Limit Subvariety of the Max-Plus Variety and Finite Basis Properties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaolei Shao and Mengya Yue, *The unique limit subvariety of the max-plus
variety and finite basis properties* (`arXiv:2609.25843`, compiled TeX source
`SY.tex`, lines 1–1123).

## Formalization Notes

None.

All formalizable compiled definitions, lemmas, propositions, theorems, and corollaries in
`SY.tex` (*The unique limit subvariety of the max-plus variety and
finite basis properties*, Xiaolei Shao and Mengya Yue, `arXiv:2609.25843`, submitted 2026-09-22,
lines 1–1123) were verified and formalized faithfully under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without statement corrections or mathematical discrepancies.

## Source & Attribution

- **Title**: *The unique limit subvariety of the max-plus variety and finite basis properties*
- **Author(s)**: Xiaolei Shao, Mengya Yue
- **Copyright**: Copyright © 2026 Xiaolei Shao, Mengya Yue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25843 (`arXiv:2609.25843v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All formalizable compiled definitions, lemmas, propositions, theorems, and corollaries across
Sections 1–12 of `SY.tex` (submitted 2026-09-22) are formalized
inside `namespace Papers.arxiv_2609_25843` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms.

- The external results from Shao–Ren–Gao (`TR6 ∈ M`, nonfinite basedness of `V(TR6)`, and the
  equational characterization of identities failing in `TR6`) and Aceto–Ésik–Ingólfsdóttir
  (nonfinite axiomatizability of the AEI identities in the max-plus semiring) that the paper cites
  are also proved directly in Lean under standard Lean axioms (`bundled_TR6_mem_varM`,
  `not_satisfies_absorb_TR6_iff`, `not_isFinitelyBasedClass_aiVarietyOf_TR6`, and
  `not_forall_derives_aeiEq_of_finite_maxPlusNat`).
- Section 12 concludes with an open research problem: determining all
  finitely based subvarieties `V` with `V(TR6) ≤ V ≤ M` and `D ≰ V` (especially inside
  `[V(TR6), V(A2)]`). While the open question itself has no proof claim to formalize, the
  accompanying structural observation—that every `V ≤ M` not containing `D` satisfies `V < M` and
  is locally finite—is formalized as `lt_varM_and_isLocallyFiniteClass_of_not_varD_le`.

## Canonical Carriers & Prerequisites Used

The formalization builds on shared definitions of constant-free additively idempotent semirings,
equational classes, finite basedness, local finiteness, and linear-programming duality:

- `AddIdempSemiring`, `FirstOrder.Language.addIdempSemiring`, `AddIdempSemiring.natLE`,
  `AddIdempSemiring.finsetSum`, `SatisfiesEquation` (`PaperLib.Algebra.Semiring.AddIdempotent`)
- `FreeSemigroup.ofList`, `toList`, `toTerm` (`PaperLib.Algebra.Semiring.AddIdempotentWord`)
- `AddIdempSemiring.listProd`, `mkHom`, `mkEquiv`, `variety`, `instSubstructure`
  (`PaperLib.Algebra.Semiring.AdditivelyIdempotent`)
- `AddIdempSemiring.M2`, `AddIdempSemiring.T2` (`PaperLib.Algebra.Semiring.TwoElementIdempotent`)
- `IsFinitelyBasedClass`, `IsLocallyFiniteClass`, `modelsFinEquations`
  (`PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis`)
- `Matrix.exists_nonneg_mulVec_le_and_eq_iff` (`PaperLib.Optimization.IntegerProgramming.Farkas`)

## Module Organization & Main Theorems

Root umbrella: `Papers/arxiv_2609_25843.lean` (`Papers.arxiv_2609_25843`).

1. **`Varieties.lean`**: Lattice `AiVariety`, `SubvarietyLattice`, `IsHereditarilyFinitelyBased`,
   `IsLimitVariety`, commutative axioms `commAiAxioms`, defining equations `eqA`, `eqB`, `eqP`,
   `powerStabEq`, `greatestPowEq`, `prodSquaresGreatestEq`, and varieties `varA`, `varK`.
2. **`CommWords.lean`**: Commutative words `CommWord`, word support `commWordSupport`, syntactic
   absorption reductions, and the isomorphism `freeCommAiSemiringEquiv` for `FreeCommAiSemiring`.
3. **`Basic.lean`**: Max-plus semiring `MaxPlusNat`, varieties `varM`, `varW`, `varD`, `varP`,
   Farkas convex-hull characterization `satisfies_maxPlusNat_absorb_iff_convex`, finite truncations
   `Truncation k`, and six-element algebra `TR6` (`not_satisfies_absorb_TR6_iff`,
   `bundled_TR6_mem_varM`, `bundled_TR6_mem_varW_two`).
4. **`ExclusionNormalForm.lean`**: Theorem  (`exclude_TR6_tfae`), Lemma
    (`derives_sigmaK_cube_stable`, `derives_sigmaK_triple_sum`,
   `derives_sigmaK_long_word`), Lemma , Corollary 
   (`isLocallyFiniteClass_varK`), and Lemma  (`exists_quadraticRep`).
5. **`SubvarietiesOfK.lean`**: Proposition  (`exists_normalRep`), Corollary
   , Lemma  (`exists_ten_var_equiv_of_normalRep`), Theorem
    (`exists_finite_basis_le_ten_of_le_varK`,
   `finite_subvarietyLattice_varK`), Corollary  (`isHereditarilyFinitelyBased_varK`,
   `exists_finset_subset_inf_varK_eq`), and Proposition  (`varK_le_varM`).
6. **`Truncations.lean`**: Proposition  (`congruence_maxPlusNat_ne_bot_iff`,
   `maxPlusNat_residuallyFinite`, `strictMono_aiVarietyOf_truncation`,
   `iSup_aiVarietyOf_truncation_pos`), Proposition 
   (`nonempty_truncation_embedding_iff`, `isEmpty_truncation_embedding_succ`), Lemma
    (`exists_gt_eval_not_satisfies_maxPlusNat`), Corollary 
   (`aiVarietyOf_maxPlusTail`), convex free algebra `FreeMaxPlusSemiring`, Theorem 
   (`exists_powerStabEq_of_lt_varM`, `isLocallyFiniteClass_of_lt_varM`), and Corollary 
   (`not_isLocallyFiniteClass_varM`, `not_exists_finite_generator_varM`).
7. **`UnitSemirings.lean`**: Theorem  (`exists_basis_card_le_of_finite_mulIdentity`,
   `isFinitelyBased_of_finite_mulIdentity`), Corollary  (`isFinitelyBased_truncation`),
   short basis `sigmaA2` (`aiVarietyOf_truncation_two_eq`), Proposition 
   (`UnitExtension`, `bundled_unitExtension_mem_varM`), and Corollary 
   (`exists_finite_finitelyBased_embedding_of_mem_varM`).
8. **`AeiIndependence.lean`**: AEI identities `aeiEq n hn` and their independence over every finite
   subset of the equational theory of `MaxPlusNat` (`not_forall_derives_aeiEq_of_finite_maxPlusNat`,
   `not_forall_derives_commAiAxioms_aeiEq_of_finite_maxPlusNat`).
9. **`NonfiniteInterval.lean`**: Lemma 
   (`derives_aeiEq_of_derives_varD_axioms`), Theorem 
   (`not_isFinitelyBasedClass_of_varD_le_of_le_varM`), and Proposition 
   (`varW_two_lt_varD`, `varD_lt_varW_three`).
10. **`OddCycleVarieties.lean`**: Odd-cycle varieties `varB N`, intersection equality
    `iInf_varB_eq_aiVarietyOf_TR6`, and greatest-word characterizations
    (`satisfies_greatestWord_TR6_iff`, `varB_models_greatestWord_iff`).
11. **`OddCycleSemiring.lean`**: Separating semirings `OddCycleSemiring N`, strict descending chain
    `varB_succ_lt_varB`, `aiVarietyOf_TR6_lt_varB`, and nonfinite basedness of `V(TR6)` and `TR6`
    (`not_isFinitelyBasedClass_aiVarietyOf_TR6`, `not_isFinitelyBased_TR6`).
12. **`PowerStabilization.lean`**: Lemma  (`combineCommWord`,
    `derives_sigmaP2_combineCommWord_absorb`), Theorem 
    (`varP_two_eq_aiVarietyModels`, `isFinitelyBasedClass_varP_two`), Theorem
     (`isFinitelyBasedClass_varP_iff`, `strictMonoOn_varP`,
    `iSup_varP_eq_varM`), and Corollary  (`exists_strictly_between_varM`,
    `not_covBy_varM`, `not_isCoatom_subvarietyLattice_varM`).
13. **`UniqueLimitAtoms.lean`**: Theorem  (`main_hfb_tfae`,
    `existsUnique_limitSubvariety_varA`, `existsUnique_limitSubvariety_varM`,
    `main_unique_limit_and_hfb`), Corollary  (`isGreatest_hfb_subvariety_varA`,
    `isGreatest_hfb_subvariety_varM`), Proposition  (`not_mem_T2_tfae`,
    `not_mem_M2_iff_exists_greatestPowEq`, `isAtom_subvarietyLattice_varM_iff`), Proposition
     (`varAtomsJoin_eq_aiVarietyModels`, `le_varAtomsJoin_iff`,
    `varAtomsJoin_lt_aiVarietyOf_truncation_two`), Corollary 
    (`preimage_restrictToAtomsJoin_*`), and Section  (`varB_le_aiVarietyOf_truncation_two`,
    `descending_greatestWord_tfae`, `lt_varM_and_isLocallyFiniteClass_of_not_varD_le`).
14. **`GreatestSubterms.lean`**: Canonical greatest-subterm identities `greatestWordEq`, relative
    subvarieties `varVOmega`, and absorption-transfer lemmas for `linearGreatestEq` and
    `singleSquareGreatestEq`.
15. **`OneGreatestBasis.lean`**: Lemma 
    (`isFinitelyBasedClass_varM_inf_linearGreatestEq`, `varM_inf_singleSquareGreatestEq_zero_eq`,
    `isFinitelyBasedClass_varM_inf_singleSquareGreatestEq`).
16. **`GreatestSubtermClassification.lean`**: Theorem 
    (`isFinitelyBasedClass_varVOmega_tfae`) and Corollary 
    (`varW_two_eq_aiVarietyModels`, `isFinitelyBasedClass_varW_two`,
    `not_isHereditarilyFinitelyBased_varW_two`, `not_isFinitelyBasedClass_varW_of_three_le`).
17. **`GreatestPowerChain.lean`**: Proposition  (`varW_lt_varW_succ`,
    `strictMonoOn_varW`, `iSup_varW_eq_varM`, `isNilpotentMulAt_of_finite_mem_varW`,
    `isNilpotentMul_bundled_of_finite_mem_varW`, `TruncVecSemiring`,
    `not_exists_uniform_nilpotencyIndex_varW_two`).

## Verification

- Build all modules: `lake build`
- Verify axiom usage: `lake exe axioms --module 'Papers.arxiv_2609_25843'`
