# Formalization of `arXiv:2609.11576v1`: Medvedev Logic is $\Pi^0_1$-Complete

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Medvedev Logic is Not Decidable. It is π01 -complete. Who Would Have Guessed?*
- **Author(s)**: Pawel Pawlowski
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.11576 (`arXiv:2609.11576v1`); arXiv cs.LO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of every compiled definition, construction, fact, lemma, proposition, theorem, and corollary in `The_one.tex` (`arXiv:2609.11576v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_11576`.

- **Constructive effective periodic domino theorem**: Rather than axiomatizing Gurevich–Koryakov / Jeandel, the formalization constructs the explicit 3-layer periodic domino reduction `tm0EmptyWang` on top of Kari's aperiodic tileset `PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2` (`KariTile`, `kariWitness`), compiles a universal `Turing.TM0` evaluator (`univFinTM0`) from `Mathlib.Computability.PartrecCode`, and proves the primitive recursive reduction `codeToFinWang` and equivalence `(q.1.eval q.2).Dom ↔ TilesTorus (codeToFinWang q).toWangSystem` entirely under standard Lean axioms.
- **Uncompiled source comments**: In `The_one.tex` (lines 2433–2484), `cor:nobound` and `cor:inq` (along with the remark text introducing uniform substitutions and inquisitive logic) are `%`-commented out and do not appear in the compiled manuscript; accordingly they are outside the compiled paper scope. All other compiled items across Sections 1–6 and Appendix A are formalized.
- **Canonical carriers**: Reuses `PaperLib.Logic.Intuitionistic.Kripke` (`IntFormula`, `IntFormula.Forces`, `IntFormula.KripkeValidOn`), `PaperLib.Logic.Intuitionistic.Intermediate` (`MedvedevFrame`, `mlLogic`, `kpAxiom`), `PaperLib.Dynamics.SymbolicDynamics.AperiodicZ2` (`KariTile`, `kariWitness`), `PaperLib.Computability.Halting.Completeness` (`REPred.IsManyOneComplete`, `Nat.Partrec.Code.pairedHaltingSet`), `TauCeti.ArithmeticalHierarchy` (`IsSigma`, `IsPi`), and `Mathlib.Computability` (`Turing.TM0`, `Nat.Partrec.Code`, `Primrec`, `Computable`, `ManyOneReducible`).

## Module Map

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv_2609_11576.lean`](Papers/arxiv_2609_11576/) | Public umbrella re-exporting all 13 submodules |
| [`Defs.lean`](Papers/arxiv_2609_11576/Defs.lean) | Section 2 (`sec:wmpair`): `WangSystem`, `IsTorusTiling`, `TilesTorus`, `WMGen`, `WMMax`, `WMMid`, `WMRole`, `WMDemand`, cardinalities, `WMRealization`, `HasFiniteRealization` |
| [`ResponseTable.lean`](Papers/arxiv_2609_11576/ResponseTable.lean) | Section 2 & Appendix A (`app:opening-proofs`): `fact:parts-union`, `lem:basic-concrete`, `cor:roles`, `lem:response-test`, axis swap `axisSwap`, and forced response-role table `(M1)–(M12)` (`prop:forced-table`) |
| [`RealizationToTorus.lean`](Papers/arxiv_2609_11576/RealizationToTorus.lean) | Section 3 (`sec:realization-to-torus`): `fact:coordinate-cycles`, `fact:cell-parts`, and `thm:realization-torus` (`tilesTorus_of_hasFiniteRealization`) |
| [`TorusToRealization.lean`](Papers/arxiv_2609_11576/TorusToRealization.lean) | Section 4 (`sec:torus-to-realization`): compressed blocklist construction, `lem:response-columns`, `lem:compressed-support`, `lem:compressed-separation`, `prop:compressed-roles`, and `thm:torus-realization` (`torusTiling_hasFiniteRealization`) |
| [`Recognition.lean`](Papers/arxiv_2609_11576/Recognition.lean) | Section 5 (`sec:recognition`): recognizing formula `alphaRole` / `alphaNat` / `recognizingRoleFormula`, traces (`lem:trace`, `lem:forbidden-trace`), forward/reverse recognition (`prop:recognition-forward`, `lem:G`, `lem:climb`, `prop:recognition-cone`), surjection lifting (`lem:carrier-lifting`), and `thm:recognition` / `cor:recognition-finite` |
| [`PeriodicDominoDefs.lean`](Papers/arxiv_2609_11576/PeriodicDominoDefs.lean) | `KariTile` enumeration, 3-layer tile alphabet `PeriodicDominoTile`, `tm0EmptyWang`, and `TM0` execution snapshots |
| [`PeriodicDominoFwd.lean`](Papers/arxiv_2609_11576/PeriodicDominoFwd.lean) | Forward periodic domino theorem (`tilesTorus_tm0EmptyWang_of_eval_dom`) |
| [`PeriodicDomino.lean`](Papers/arxiv_2609_11576/PeriodicDomino.lean) | Backward periodic domino theorem and full equivalence `tm0_eval_nil_dom_iff_tilesTorus` |
| [`PrependTM0.lean`](Papers/arxiv_2609_11576/PrependTM0.lean) | Blank-tape input prepending (`prependInput`), universal finite `TM0` (`univFinTM0`), and `FinWangSystem` |
| [`UniversalTM.lean`](Papers/arxiv_2609_11576/UniversalTM.lean) | Primitive recursive `codeToFinWang` and halting equivalence `tilesTorus_codeToFinWang_iff` (`thm:import`, `eq:old-5-2`) |
| [`UpperBound.lean`](Papers/arxiv_2609_11576/UpperBound.lean) | Primitive recursive Gödel numbering of `IntFormula ℕ` and bounded countermodel search (`prop:upper`) |
| [`FormulaReduction.lean`](Papers/arxiv_2609_11576/FormulaReduction.lean) | Primitive recursive reduction `finWangToAlphaNat` and torus-tiling equivalence `tilesTorus_finWang_iff_not_mem_mlLogic` (`eq:old-5-6`) |
| [`Assembly.lean`](Papers/arxiv_2609_11576/Assembly.lean) | `codeToAlphaNat`, `IsPiOneHard`, `IsPiOneComplete`, `isPiOneComplete_mlLogic` (`thm:main`, `eq:old-5-8`), `not_computablePred_mlLogic`, `not_rePred_mlLogic`, `no_re_sound_complete_calculus_mlLogic`, `no_computable_proof_checker_mlLogic` (`cor:nore`), and non-vacuity witnesses |

## Claim Inventory (`The_one.tex`)

| Source item (`The_one.tex`) | Lean declaration(s) in `Papers.arxiv_2609_11576` |
|:--- |:--- |
| `\eqref{eq:old-5-1}` (L285–289) | `PaperLib.Logic.Intuitionistic.Intermediate.mlLogic`, `mem_mlLogic_iff` |
| `\label{def:wang}` (L431–439) | `WangSystem`, `FinWangSystem` |
| `\label{def:torus}` (L441–448) | `IsTorusTiling`, `TilesTorus` |
| `\label{def:wmpair}` (L477–615) | `WMGen`, `WMMax`, `WMMid`, `WMRole`, `WMDemand`, `card_wmGen`, `card_wmMax`, `card_wmMid`, `ncard_wmDemand` |
| `\label{def:realization}` (L793–821) | `WMRealization`, `HasFiniteRealization`, `WMRealization.part`, `WMRealization.resp` |
| `\label{fact:parts-union}` (L838–850) | `WMRealization.part_subset_union`, `part_subset_left_of_empty`, `part_subset_right_of_empty` |
| `\label{lem:basic-concrete}` (L865–882) | `WMRealization.role_singleton_of_role_max`, `hasMax_of_mem_of_role_mid`, `exists_mem_of_hasMax`, `part_nonempty_iff_hasMax`, `not_subset_of_not_le`, `not_subset_of_mid_ne` |
| `\label{cor:roles}` (L886–898) | `WMRealization.exists_role`, `WMRealization.role_unique` |
| `\label{lem:response-test}` (L915–925) | `WMDemand.exists_omitted_step_key`, `WMRealization.response_test`, `WMRealization.response_test_resp` |
| `\label{prop:forced-table}` / `\label{app:opening-proofs}` (L956–994, 2519–2716) | `axisSwap`, `IsAdmissible`, `isAdmissible_M1`–`isAdmissible_M12`, `WMRealization.respRole_M1_eq_colSep`–`WMRealization.respRole_M12_or` |
| `\label{fact:coordinate-cycles}` (L1045–1064) | `CoordCycle`, `CoordCycles`, `WMRealization.coordCycles` |
| `\label{fact:cell-parts}` (L1129–1143) | `CoordCycles.cell`, `CoordCycles.tile`, `CoordCycles.cell_subset_union`, `cell_parts_col`, `cell_parts_row` |
| `\label{thm:realization-torus}` (L1297–1310) | `realization_isTorusTiling`, `realization_tilesTorus`, `tilesTorus_of_hasFiniteRealization` |
| `\label{lem:response-columns}` / `\eqref{eq:column-test}` (L1416–1440) | `stateSet_subset_union_of`, `stateSet_subset_union_iff` |
| `\label{lem:compressed-support}` (L1533–1548) | `stateSet_ne_univ`, `stateSet_two_points`, `snd_image_stateSet` |
| `\label{lem:compressed-separation}` (L1550–1599) | `stateSet_not_subset_of_role_ne` |
| `\label{prop:compressed-roles}` (L1601–1629) | `compressedRole`, `compressedRole_univ`, `compressedRole_singleton`, `compressedRole_stateSet` |
| `\label{thm:torus-realization}` (L1859–1881) | `torusTiling_realization`, `card_torusTiling_carrier`, `torusTiling_hasFiniteRealization` |
| `\label{lem:trace}` (L1995–2014) | `WMRealization.trace`, `trace_nonempty`, `trace_upper`, `trace_mono`, `trace_eq_Ici_of_role` |
| `\label{lem:forbidden-trace}` (L2018–2042) | `forbidden_trace_iff`, `WMRealization.not_exists_trace_eq_union` |
| `\label{prop:recognition-forward}` (L2049–2083) | `WMRealization.traceValuation`, `kripkeInvalid_alphaRole_of_realization` |
| `\label{lem:G}` (L2094–2113) | `visibleRoles`, `visibleRoles_nonempty`, `visibleRoles_upper`, `visibleRoles_mono`, `forces_bigAnd_filter_iff_visibleRoles_subset` |
| `\label{lem:climb}` (L2120–2135) | `exists_subset_visibleRoles_eq_Ici` |
| `\label{prop:recognition-cone}` (L2137–2188) | `realization_on_world_of_forces_gammaFormula` |
| `\label{lem:carrier-lifting}` (L2197–2229) | `WMRealization.liftSurjection` |
| `\label{thm:recognition}` / `\eqref{eq:old-4-34}` (L2231–2254) | `kripkeInvalid_alphaRole_iff_nonempty_realization`, `kripkeInvalid_medvedevFrame_alphaRole_iff_nonempty_realization`, `kripkeInvalid_recognizingRoleFormula_iff_nonempty_realization` |
| `\label{cor:recognition-finite}` (L2256–2269) | `hasFiniteRealization_iff_exists_kripkeInvalid_alphaRole`, `hasFiniteRealization_iff_alphaNat_not_mem_mlLogic`, `hasFiniteRealization_iff_recognizingFormula_not_mem_mlLogic`, `exists_threshold_realization_fin` |
| `\label{thm:import}` / `\eqref{eq:old-5-2}` (L2306–2344) | `tm0_eval_nil_dom_iff_tilesTorus`, `codeToFinWang`, `primrec_codeToFinWang`, `computable_codeToFinWang`, `tilesTorus_codeToFinWang_iff` |
| `\label{prop:upper}` (L2347–2365) | `countermodelsFrameBool`, `primrec₂_countermodelsFrameBool`, `countermodelsFrameBool_eq_true_iff`, `isSigma_one_not_mem_mlLogic`, `rePred_not_mem_mlLogic`, `isPi_one_mlLogic`, `isPi_one_mlLogic_nat` |
| `\label{thm:main}` / `\eqref{eq:old-5-6}` / `\eqref{eq:old-5-8}` (L2368–2412) | `finWangToAlphaNat`, `tilesTorus_finWang_iff_not_mem_mlLogic`, `codeToAlphaNat`, `pairedHaltingSet_iff_not_mem_mlLogic`, `not_pairedHaltingSet_iff_mem_mlLogic`, `IsPiOneHard`, `IsPiOneComplete`, `rePred_isManyOneComplete_not_mem_mlLogic`, `isPiOneComplete_mlLogic`, `isPiOneComplete_mlLogic_nat` |
| `\label{cor:nore}` (L2414–2431) | `not_computablePred_mlLogic`, `not_rePred_mlLogic`, `not_computablePred_and_not_rePred_mlLogic_nat`, `no_re_sound_complete_calculus_mlLogic`, `no_computable_proof_checker_mlLogic` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2609_11576'`
- `lake exe axioms --module 'Papers.arxiv_2609_11576'`

## Related formalizations

- **Companion Lean formalization (Pawel Pawlowski)** ([https://github.com/Haptism89/medvedev-lean](https://github.com/Haptism89/medvedev-lean)) — Original Lean formalization referenced in arXiv:2609.11576; this Lean 4 package is an independent AI-generated formalization from the paper.
