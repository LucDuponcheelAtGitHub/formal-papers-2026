# Relational Dualities and Bisimulation (`arXiv:2605.06533`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piotr Kozicki and Alex Kavvos, *Relational Dualities and Bisimulation* (`arXiv:2605.06533`), proving all definitions, lemmas, propositions, theorems, extension diagrams, formal-system inference rules, and the Section 5.2 buffer-systems worked example unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Relational Dualities and Bisimulation*
- **Author(s)**: Piotr Kozicki, Alex Kavvos
- **Copyright**: Copyright © 2026 Piotr Kozicki and G. A. Kavvos
- **Source**: https://arxiv.org/abs/2605.06533 (`arXiv:2605.06533v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_06533` and are exported by `Papers/arxiv_2605_06533.lean`:

- `Papers/arxiv_2605_06533/TarskiDuality.lean`: Adjoint functor theorem for complete lattices, atoms and complete atomicity in CABAs, left/right adjoints of preimage, the category `CABA`, and Tarski duality `(Type u)ᵒᵖ ≌ CABA.{u}` (§2–§3).
- `Papers/arxiv_2605_06533/RelationalTarski.lean`: Lower relation lifting `lowerRel`, bimodule / left-disjunctive / atomic-founded / directionally atomic relations, `CABARel`, `RelCat.{u} ≌ CABARel.{u}`, Relational Tarski duality `RelCat.{u}ᵒᵖ ≌ CABARel.{u}`, Diagram (1) extending Tarski duality, and the §4.1 relational formal-system rules (§4).
- `Papers/arxiv_2605_06533/ThomasonDuality.lean`: Kripke frames, `frameDiamond` (`◆`) and `frameBox` (`□`), open morphisms, `CABAOObj`, `CABAOW`, `CABAO`, Weak Thomason duality `KripkeFrm.{u}ᵒᵖ ≌ CABAOW.{u}`, and Thomason duality `FrmOpen.{u}ᵒᵖ ≌ CABAO.{u}` (§5, first part).
- `Papers/arxiv_2605_06533/RelationalThomasonSim.lean`: Simulations, cosimulations, bisimulations (with 1:1 bridges to `Cslib.LTS.IsSimulation` and `Cslib.LTS.IsBisimulation`), `FrmSim`, `FrmBisim` with dagger self-duality `FrmBisim.opEquivalence`, simulatory relations, `CABAOSim`, and `FrmSim.{u} ≌ CABAOSim.{u}` (§5, simulations).
- `Papers/arxiv_2605_06533/RelationalThomasonBisim.lean`: Upper and variant relations, `CABARel.{u}ᵒᵖ ≌ CABARel.{u}`, cosimulatory and bisimulatory relations, `CABAOBisim`, `FrmBisim.{u} ≌ CABAOBisim.{u}`, Relational Thomason duality `FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u}`, Diagram (2) extending Thomason duality, and the §5.1 modal inference rules (§5, bisimulations).
- `Papers/arxiv_2605_06533/BufferExample.lean`: Complete §5.2 infinite-state buffer-systems bisimulation example (`BufferX`, `BufferY`, `bufferBisim`, non-functionality, all six background-theory facts, and the main modal derivation) plus non-degenerate separation witnesses (`FrmOpen ⊂ KripkeFrm`, `FrmBisim ⊂ FrmSim`).

## Upstream Libraries Reused

- **Mathlib**: `SetRel` (`SetRel.id`, `SetRel.comp`, `SetRel.inv`, `SetRel.image`, `SetRel.core`, `SetRel.image_core_gc`), `Function.graph`, `CategoryTheory.RelCat` (`RelCat.graphFunctor`, `RelCat.opEquivalence`), `CompleteAtomicBooleanAlgebra`, `IsAtom`, `IsAtomistic`, `CompleteAtomicBooleanAlgebra.toSetOfIsAtom`, `CompleteLatticeHom`, `sInfHom`, `sSupHom`, `GaloisConnection`.
- **Cslib**: `Cslib.LTS.IsSimulation` and `Cslib.LTS.IsBisimulation` (bridged 1:1 with `IsSimulation` and `IsBisimulation` on `KripkeFrm.toLTS`).

## Correspondence with Source (`main.tex`)

### Section 2–3: Preliminaries and Tarski Duality

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_06533.*`) |
| :--- | :--- |
| Adjoint Functor Theorem (§2, L328–333) | `leftAdjointOfSInfHom`, `galoisConnection_leftAdjointOfSInfHom`, `rightAdjointOfSSupHom`, `galoisConnection_rightAdjointOfSSupHom` |
| Definition: Atom (L353–358) | `IsAtom`, `AtomType`, `isAtom_iff_paper` |
| Definition: Atomic complete lattice (L360–364) | `IsAtomistic`, `isAtomistic_iff_eq_sSup_atoms` |
| CABA morphisms preserve complement; `f_!`, `f_*` of preimage (L371–397) | `completeLatticeHom_map_compl`, `leftAdjoint_setPreimage_eq_image`, `rightAdjoint_setPreimage_eq`, `CABA` |
| Lemma `lemma:left-adj-atoms` (L449–453) | `leftAdjoint_isAtom`, `CABA.leftAdjoint_isAtom` |
| Theorem: Tarski duality (L465–467) | `tarskiDuality : (Type u)ᵒᵖ ≌ CABA.{u}` |

### Section 4: Relational Tarski Duality

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_06533.*`) |
| :--- | :--- |
| Definition: Lower Relation (L510–516) | `lowerRel`, `mem_lowerRel` |
| Definition: Directionally atomic relation (L532–549) | `IsBimodule`, `IsLeftDisjunctive`, `isLeftDisjunctive_iff_iSup`, `IsAtomicFounded`, `IsDirectionallyAtomic` |
| Proposition: Composition of directionally atomic relations (L553–557) | `IsDirectionallyAtomic.comp` |
| Proposition: Order `≤` is directionally atomic identity (L584–587) | `isDirectionallyAtomic_leRel`, `IsBimodule.comp_leRel`, `IsBimodule.leRel_comp`, `CABARel` |
| Lemma `lemma:lower-then-cabarel` (L640–643) | `isDirectionallyAtomic_lowerRel` |
| Lemma `lemma:lower-functor` (L658–660) | `lowerRel_id`, `lowerRel_comp`, `lowerFunctor` |
| Lemma `lem:lower-faithful` (L688–690) | `lowerFunctor_faithful` |
| Lemma `lem:cabarel-then-lower` (L698–702) | `eq_lowerRel_of_isDirectionallyAtomic`, `lowerFunctor_full` |
| Lemma `lemma:lower-dense` (L732–735) | `cabaRelIsoPowersetAtoms`, `lowerFunctor_essSurj` |
| Theorem `theorem:cabarel-preduality` (L758–761) | `cabaRelPreduality : RelCat.{u} ≌ CABARel.{u}` |
| Theorem `theorem:rel-tarski` (L771–774) | `relationalTarskiDuality : RelCat.{u}ᵒᵖ ≌ CABARel.{u}` |
| Lemma `lemma:j-faithful` (L799–802) | `cabaToCABARel`, `cabaToCABARel_faithful`, `cabaToCABARel_obj_injective` |
| Lemma: `Gr : Set ⥤ Rel` faithful & injective-on-objects (L852–854) | `graphFunctor_faithful`, `graphFunctor_obj_injective` |
| Diagram (1): Relational Tarski extends Tarski (L782–789, L861–862) | `relTarski_extends_tarski`, `relTarski_extends_tarski_iso` |
| §4.1 Formal system rules (L879–918) | `simulates_consequence`, `simulates_or_left`, `simulates_iSup_left`, `simulates_comp`, `simulates_id_intro`, `simulates_id_elim` |

### Section 5: Thomason Duality, Simulations, Bisimulations, and Relational Thomason Duality

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_06533.*`) |
| :--- | :--- |
| Kripke frames, `◆_R`, `□_R`, `◆_R ⊣ □_R` (L932–975) | `KripkeFrm`, `frameDiamond`, `frameBox`, `frameDiamond_box_gc`, `frameDiamondHom`, `frameBoxHom`, `frameDiamondHom_unique` |
| Lemma `lemma:frm-morphism-box` (L978–982) | `isFrameHom_iff_preimage_box_le` |
| Notation & CABAOs (L984–1003) | `CABAOObj`, `CABAOObj.diamond`, `CABAOObj.diamond_box_gc`, `CABAOW` |
| Theorem `theorem:thomason` (Weak Thomason duality, L1005–1008) | `weakThomasonDuality : KripkeFrm.{u}ᵒᵖ ≌ CABAOW.{u}` |
| Definition: Open frame morphism (L1016–1020) | `IsOpenFrameHom`, `isOpenFrameHom_iff_preimage_box_eq`, `FrmOpen`, `CABAO` |
| Theorem `theorem:open-thomason` (Thomason duality, L1029–1032) | `thomasonDuality : FrmOpen.{u}ᵒᵖ ≌ CABAO.{u}` |
| Definition: Simulations, Cosimulations, Bisimulations (L1040–1051) | `IsSimulation`, `IsCosimulation`, `IsBisimulation`, `isBisimulation_graph_iff_isOpenFrameHom`, `isSimulation_iff_cslib_isSimulation`, `isBisimulation_iff_cslib_isBisimulation` |
| Categories `FrmSim`, `FrmBisim`, `FrmBisim ≌ FrmBisimᵒᵖ` (L1073–1079) | `FrmSim`, `FrmBisim`, `FrmBisim.opEquivalence` |
| Lemma `lemma:sim-black`, `lemma:simulatory` (L1084–1095) | `isSimulation_tfae`, `isSimulation_iff_lowerRel_diamond`, `isSimulation_iff_lowerRel_box` |
| Definition: Simulatory relation (L1127–1138) | `IsSimulatory`, `CABAOSim` |
| Proposition `proposition:simulatory-compose` (L1140–1150) | `IsSimulatory.comp`, `isSimulatory_leRel` |
| Lemma `lemma:lower-frmsim-functor` (L1169–1172) | `isSimulatory_lowerRel`, `lowerSimFunctor` |
| Lemma `lemma:lower-frmsim-faithful` (L1179–1182) | `lowerSimFunctor_faithful` |
| Lemma `lemma:lower-frmsim-full` (L1187–1193) | `exists_lowerRel_of_isSimulatory`, `lowerSimFunctor_full` |
| Lemma `lemma:lower-frmsim-dense` (L1206–1209) | `cabaosimIsoPowersetAtoms`, `lowerSimFunctor_essSurj` |
| Theorem `theorem:rel-thomason` (L1243–1248) | `relationalThomasonSim : FrmSim.{u} ≌ CABAOSim.{u}` |
| Definition: Upper Relation (L1266–1272) | `upperRel`, `upperRel_eq_inv_lowerRel_inv` |
| Definition: Variant Relation (L1280–1291) | `variantRel`, `mem_variantRel`, `isDirectionallyAtomic_variantRel` |
| Lemma `lemma:variant-lower` (L1294–1298) | `variantRel_lowerRel`, `upperRel_eq_inv_variantRel_lowerRel` |
| Theorem: `(-)• : CABARelᵒᵖ ⥤ CABARel` is an equivalence (L1310–1312) | `variantFunctor`, `variantEquivalence : CABARel.{u}ᵒᵖ ≌ CABARel.{u}`, `variantFunctor_isEquivalence` |
| Lemma `lemma:cosim-black`, `lemma:cosimulatory` (L1331–1343) | `isCosimulation_tfae`, `isCosimulation_iff_variantRel_diamond`, `isCosimulation_iff_variantRel_box` |
| Definition: Cosimulatory & Bisimulatory relations (L1349–1377) | `IsCosimulatory`, `IsBisimulatory`, `CABAOBisim` |
| Proposition `proposition:cosimulatory-compose` (L1365–1375) | `IsCosimulatory.comp`, `IsBisimulatory.comp` |
| Lemmas: `L : FrmBisim ⥤ CABAOBisim` functor, faithful, full, dense (L1385–1446) | `lowerBisimFunctor`, `lowerBisimFunctor_faithful`, `lowerBisimFunctor_full`, `cabaobisimIsoPowersetAtoms`, `lowerBisimFunctor_essSurj` |
| Theorem: `FrmBisim ≌ CABAOBisim` (L1450–1452) | `frmBisimEquivCABAOBisim : FrmBisim.{u} ≌ CABAOBisim.{u}` |
| Theorem `theorem:rel-thomason-bisim` (Relational Thomason duality, L1457–1460) | `relationalThomasonDuality : FrmBisim.{u}ᵒᵖ ≌ CABAOBisim.{u}` |
| Lemma: `j : CABAO ⥤ CABAOBisim` faithful & injective-on-objects (L1481–1483) | `cabaoToCABAOBisim`, `cabaoToCABAOBisim_faithful`, `cabaoToCABAOBisim_obj_injective` |
| Lemma: `Gr : FrmOpen ⥤ FrmBisim` faithful & injective-on-objects (L1519–1522) | `frmOpenGraphFunctor`, `frmOpenGraphFunctor_faithful`, `frmOpenGraphFunctor_obj_injective` |
| Diagram (2): Relational Thomason extends Thomason (L1465–1472, L1529–1530) | `relThomason_extends_thomason`, `relThomason_extends_thomason_iso` |
| §5.1 Modal inference rules (L1541–1567) | `simulates_diamond_diamond`, `simulates_box_to_diamond`, `cosimulates_diamond_diamond`, `cosimulates_box_to_diamond` |
| §5.2 Buffer systems worked example (L1572–1680) | `BufferX`, `BufferY`, `bufferRelX`, `bufferRelY`, `bufferBisim`, `isBisimulation_bufferBisim`, `not_functional_bufferBisim`, `buffer_diamond_emptyX`, `buffer_box_emptyX`, `buffer_diamond_emptyY`, `buffer_box_emptyY`, `buffer_left_sim_fullY`, `buffer_right_sim_fullY`, `buffer_main_derivation` |
