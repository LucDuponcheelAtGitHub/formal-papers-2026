# Formalization of *An infinite completely normal basis theorem* (`arXiv:2610.22247v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrik Lundström's paper *"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`, `math.RA`, 2026-11-20).

## Source & Attribution

- **Title**: *An infinite completely normal basis theorem*
- **Author(s)**: Patrik Lundström
- **Copyright**: Copyright © 2026 Patrik Lundström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22247 (`arXiv:2610.22247v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Verification Scope

Every definition, construction, lemma, proposition, theorem, remark, and counterexample in `An_infinite_completely_normal_basis_theorem_arxiv_v2.tex` (`arXiv:2610.22247v2`) is formalized inside `namespace Papers.arxiv_2610_22247` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

Supporting reusable prerequisites in `PaperLib/` (also proved under standard Lean axioms):
- `PaperLib.AlgebraicGeometry.Variety.{AffineZariski,ModuleZariski}`: Zariski topology `AlgebraicGeometry.affineZariskiTopology` on coordinate spaces and `Module.zariskiTopology` on finite-dimensional vector spaces.
- `PaperLib.Topology.Category.DirectedInverseLimit`: `Topology.DirectedInverseLimit` and `Topology.DirectedInverseLimit.restrict` for directed inverse limits of sets over preorders.
- `PaperLib.RingTheory.Etale.GaloisNormalBasis`: Chase–Harrison–Rosenberg subgroup/quotient permanence and semilocal normal basis theorem for finite étale torsors (`TauCeti.Algebra.IsFiniteEtaleTorsor`), together with Mazur's resolvent unit criterion.
- `PaperLib.FieldTheory.Finite.{CompletelyNormalElement,CyclotomicOrderBound,CyclotomicEigenspace,CompletelyNormalBasis}`: the Blessenohl–Johnsen completely normal basis theorem for finite extensions of finite fields.

## Module & Theorem Map

| Module | Paper Section & Labels | Key Formalized Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2610_22247/ZariskiOpen.lean` | §2.1 | `affineSpaceZariskiTopology`, `affineSpaceZariskiTopology_self_eq_module_zariskiTopology`, `affineMap_isOpenMap_zariski`, `nonempty_iInter_zariskiOpen_of_card_lt`, `nonempty_iInter_zariskiOpen_of_mk_lt` |
| `Papers/arxiv_2610_22247/InverseLimits.lean` | §2.2 | `coherent_of_isFinitelyLiftable`, `isFinitelyLiftable_of_directed_coherent`, `inverseLimit_nonempty_pnat_dvd`, `inverseLimitRestrict_surjective_of_finitelyLiftable_extension`, `inverseLimitRestrict_surjective_of_cardinal_compact`, `inverseLimitRestrict_surjective_zariskiOpen`, `waterhouse_counterexample_relative_affine_open_limit` |
| `Papers/arxiv_2610_22247/AlgebraUnits.lean` | §2.3 | `isUnit_iff_bijective_mulLeft`, `units_isZariskiBasicOpen_and_nonempty`, `image_isUnit_eq`, `units_map_surjective_of_surjective` |
| `Papers/arxiv_2610_22247/FiniteGaloisRing.lean` | §3 | `finiteDimensional_of_isFiniteEtaleTorsor`, `exists_normalBasisGenerator`, `mem_normalBasisSet_iff_isUnit_resolvent`, `subgroupTrace_surjective`, `image_subgroupTrace_normalBasisSet`, `normalBasisSet_nonempty_and_isOpen_zariski`, `completelyNormalBasisSet_nonempty_and_isOpen_zariski`, `prodSwap_smul_zmod3`, `completelyNormalBasisSet_zmod3_prod_empty`, `image_subgroupTrace_completelyNormalBasisSet_subset`, `exists_lift_mem_normalBasisSet_of_nonempty_completelyNormal`, `image_subgroupTrace_completelyNormalBasisSet_eq` |
| `Papers/arxiv_2610_22247/ProfiniteGaloisExtension.lean` | §4 | `IsProfiniteGaloisExtension`, `exists_openNormalSubgroup_fixing`, `iUnion_fixedPoints_openNormalSubgroup_eq_univ`, `levelTrace`, `levelTrace_comp`, `IsTraceCoherent`, `IsTraceCoherentOn`, `isTraceCoherentOn_of_isTraceCoherent` |
| `Papers/arxiv_2610_22247/ProfiniteFunctionModules.lean` | §4 | `leftTranslate`, `locallyConstantEquivContinuousMapDiscrete`, `extendByZero`, `tensorLocallyConstantEquiv`, `inducedOpenSubgroupMap`, `inducedOpenSubgroupContinuousMap` |
| `Papers/arxiv_2610_22247/ProfiniteNormalBijection.lean` | §4 | `quotientInflate`, `traceCoherentNormalEquiv`, `traceCoherentNormalContinuousEquiv`, `eq_traceCoherentNormalEquiv_of_apply_charFn` |
| `Papers/arxiv_2610_22247/ProfiniteGaloisRing.lean` | §4 | `traceCoherentCompletelyNormalEquiv`, `traceCoherentCompletelyNormalContinuousEquiv`, `eq_traceCoherentCompletelyNormalEquiv_of_apply_charFn`, `exists_traceCoherent_completelyNormal_extension`, `exists_traceCoherent_completelyNormal_extension_of_mk_lt` |
| `Papers/arxiv_2610_22247/MainTheorem.lean` | §1 & §4 | `exists_normalBasis_field`, `exists_completelyNormalBasis_field`, `isProfiniteGaloisExtension_of_isGalois`, `exists_traceCoherent_completelyNormal_field`, `inducedFixedFieldContinuousMap`, `inducedFixedFieldContinuousMap_smul_extend`, `infinite_completely_normal_basis`, `infinite_completely_normal_basis_fixedField`, `infinite_completely_normal_basis_locallyConstant`, `infinite_normal_basis` |
