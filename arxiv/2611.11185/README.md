# On Proximity Subgroups of Groups (`arXiv:2611.11185v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kishan Dayaram, Zurab Janelidze, and Ronald Mwita Kerario,
*On proximity subgroups of groups* (`arXiv:2611.11185v1`).

## Source & Attribution

- **Title**: *On Proximity Subgroups of Groups*
- **Author(s)**: Kishan Dayaram, Zurab Janelidze and Ronald Kerario
- **Copyright**: Copyright © 2026 Kishan Dayaram, Zurab Janelidze and Ronald Kerario (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11185 (`arXiv:2611.11185v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizations are proved cleanly without `sorry` and solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), built on `Mathlib` and the shared
`CategoryTheory.NoetherianForm` and `GrpCat.noetherianForm` foundations in `PaperLib`.
All statements, definitions, propositions, lemmas, theorems, corollaries, examples, and
remarks from Sections 1–5 of `arXiv:2611.11185v1` are covered; see
[Formalization Notes](#formalization-notes) below.

## Module Map

| Module | Paper Section | Main Content |
|---|---|---|
| [Papers/arxiv_2611_11185.lean](Papers/arxiv_2611_11185/) | Umbrella | Re-exports all modules of `Papers.arxiv_2611_11185` |
| [Defs.lean](Papers/arxiv_2611_11185/Defs.lean) | §§1–2 | `FunctorialForm`, `IsFibreComplete`, `NoetherianFormMorphism`, `FormOperator`, `FullOperator`, `IsAdditiveMCL`, `MCLCat`, `GroupNormVal`, `NormFiber`, `NormedGrpCat`, `normClosure`, `rawDirect`, `charNorm` |
| [Forms.lean](Papers/arxiv_2611_11185/Forms.lean) | §1 | Total category equivalence, `lem:preserve` (`mapObj_ker`, `mapObj_im`, embeddings/projections), `prop:grpclasses` (`grp_isEmbedding_iff_injective`, `grp_isProjection_iff_surjective`), `subgroupFormS` |
| [ProximityForm.lean](Papers/arxiv_2611_11185/ProximityForm.lean) | §2 | `lem:bifibration`, `lem:intervals`, `thm:nf` (`proximityNoetherianForm`), `cor:normalconormal`, `prop:characteristic`, `U_2 ≅ S`, `Norm_L(C_2) ≃o Lᵒᵈ`, trivial-coefficient failure |
| [QuantaleAndCuts.lean](Papers/arxiv_2611_11185/QuantaleAndCuts.lean) | §2 | `prop:quantaledirect` (`normClosure_rawDirect_eq_of_add_sInf`, `ℝ≥0∞` case), `ex:closure` (`DiamondM3`), `prop:cuts` (`sublevelSet_isSubgroup_iff_idempotent`) |
| [FullEmbedding.lean](Papers/arxiv_2611_11185/FullEmbedding.lean) | §3 | `prop:coefficient`, `lem:pointwise`, `lem:addition`, `lem:arbitrarymeets`, `thm:full` (`proximityFunctor_full`, `proximityFunctor_faithful`), `cor:latticeembedding` (`CLmCat`, `CLjCat`), `cor:range`, `rem:infinite` |
| [OptimalForm.lean](Papers/arxiv_2611_11185/OptimalForm.lean) | §4 | `IsOptimalIn`, `lem:rigidity` (`subgroupForm_fullOperator_eq_id`), `thm:optimal` (`optimal_unique_iso`), `cor:conormal` (`optimal_tfae`), `cor:optimalcoefficient`, `rem:D_example` (`productBoolForm`) |
| [Pseudometrics.lean](Papers/arxiv_2611_11185/Pseudometrics.lean) | §5 | Idempotent level-set isomorphism (`eq:tensor`), `pseudometricNoetherianForm` (`V_L`), faithful functor `Q`, inversion automorphism (`¬ pmetFunctor.Full`), quantale closure failure on `C_6 → C_3`, non-existence of `S ↔ V_L` morphisms, reflection `R_L ⊣ I_L` |

## Formalization Notes

- **Multiplicative group notation**: The formalization uses multiplicative groups (`GrpCat` and
  `Subgroup G`, canonical in `Mathlib`) rather than the paper's additive notation for non-abelian
  groups; this is an inessential notational isomorphism.
- **Statement fidelity**: All numbered definitions, lemmas, propositions, theorems, corollaries,
  examples, and remarks from Sections 1–5 of `arXiv:2611.11185v1` are formalized directly without
  substantive mathematical adjustments.
