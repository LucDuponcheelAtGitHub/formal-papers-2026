# Formalization of *Avoiding abelian squares with three colours in the continuous setting* (`arXiv:2610.28376v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ville Salo, Ingrid Vukusic, and Charlie Wilson, *"Avoiding abelian squares with three colours in the continuous setting"*, `arXiv:2610.28376v1` (`abelianSquares3colours_2026_10_16.tex`, submitted 2026-10-20).

## Source & Attribution

- **Title**: *Avoiding abelian squares with three colours in the continuous setting*
- **Author(s)**: Ville Salo, Ingrid Vukusic, Charlie Wilson
- **Copyright**: Copyright © 2026 Ville Salo, Ingrid Vukusic, Charlie Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28376 (`arXiv:2610.28376v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and figure-supported geometric constructions up to `\end{document}` in `abelianSquares3colours_2026_10_16.tex` inside `namespace Papers.arxiv_2610_28376`.
- **Canonical shared infrastructure**: Builds on Mathlib Lebesgue measure, metric spaces, and Baire category theorems, together with the two-dimensional KKM / Ky Fan fixed-point machinery in `PaperLib.Topology.FixedPoint.KyFanEquilibrium` (also under standard Lean axioms).

## Module Architecture

- `Papers/arxiv-2610.28376.lean` — Root module re-exporting all submodules below.
- `Papers/arxiv-2610.28376/Defs.lean` — Colour alphabet `{R, G, B}`, `IsColourPerm`, half-interval colour measures `colourLeft` / `colourRight`, `IsAbelianSquare`, `AvoidsAbelianSquares`, `AvoidsAbelianSquaresOn`, and disagreement measures `distSet` / `distReal`.
- `Papers/arxiv-2610.28376/ColouringSpace.lean` — Metric space `ColouringSpace` ($\mathcal{M}$) of measurable three-colourings modulo a.e. equality, estimate $d_I \le 4 d_{\mathcal{M}}$, and completeness (`lem:M-complete`).
- `Papers/arxiv-2610.28376/MeagreAvoiding.lean` — Two-dimensional KKM lemma on triangles and rectangles, Sperner-type base colouring `spernerBaseColouring`, rescaling onto $[-\varepsilon, \varepsilon]$, dense open subset of colourings containing an abelian square, meagreness of avoiding colourings, and Baire non-meagreness (`lem:kkm`, `rem:rect`, `lem:Sperner-f`, `thm:not-first-cat`, `cor:3-avoiding-meagre`, `thm:Baire`, `cor:not-meagre`).
- `Papers/arxiv-2610.28376/SquareAreas.lean` — Strict square areas (`typeA`, `typeBl`, `typeBr`), witness and validity predicates (`ValidWit`, `Valid`), type-`a` modification `typeAMod`, new areas (`typeANewJb1`, `typeANewJb2`, `typeANewJa`), and `lem_A_splits`.
- `Papers/arxiv-2610.28376/TypeBModifications.lean` — Type-`b` modifications `typeBlMod` / `typeBrMod`, new areas (`typeBlNewJa1`, `typeBlNewJb`, `typeBlNewJa2`, `typeBrNewJa1`, `typeBrNewJb`, `typeBrNewJa2`), length bounds, and `lem_Bl_splits` / `lem_Br_splits`.
- `Papers/arxiv-2610.28376/UnmodifiedIntervals.lean` — Inductive localization on unmodified square areas (`lem_no_mod`).
- `Papers/arxiv-2610.28376/AdmissibleCoverings.lean` — Neighbouring/overlap predicates, the four admissible overlap types, `IsAdmissibleCovering`, shortest monochromatic interval length `lmin`, and `lmin` preservation under type-`a`/`b` modifications.
- `Papers/arxiv-2610.28376/DeltaSeries.lean` — Rapidly decreasing step sizes `deltaSeq` ($\delta_k$), tail sums `deltaTail` ($\Delta_k$), telescoping $d_{\mathbb{R}}$ bounds, and measurable limit extraction.
- `Papers/arxiv-2610.28376/DyadicColouring.lean` — Dyadic base colouring `dyadicBaseColouring` on $\mathbb{R}$ and localization of abelian squares within $\varepsilon < 1/2$ (`lem:base-col-R`).
- `Papers/arxiv-2610.28376/CoveringSteps.lean` — Admissibility preservation under single type-`a` (`lem_A_step_admissible`) and type-`b` (`lem_B_step_admissible_left`, `lem_B_step_admissible_right`) steps.
- `Papers/arxiv-2610.28376/CoveringPropagation.lean` — Uncovering overlap-adjacent type-`a` areas (`rem_uncover_left`, `rem_uncover_right`), witness margin propagation, and abelian-square containment propagation across one step.
- `Papers/arxiv-2610.28376/CoveringListBounds.lean` — Interior interval extraction (`interiorAreas`), maximum interior length (`interiorMaxLen`), longest index selection, and count of intervals above threshold (`countBig`).
- `Papers/arxiv-2610.28376/StepChoice.lean` — State machine invariants `ConstrPlan`, `ConstrPlanInv`, `ConstrState`, and `StepChoice` transition operations.
- `Papers/arxiv-2610.28376/ConstructionMachine.lean` — Deterministic next-step rule `chooseStep`, `stepConstrState`, and iterated state sequence `stepConstrSeq`.
- `Papers/arxiv-2610.28376/ConstructionShrink.lean` — Multiplicative shrinking factor `stepConstrState_shrink_factor` and arbitrary interior length reduction `stepConstrState_shrink_exists`.
- `Papers/arxiv-2610.28376/UnitInterval.lean` — Construction on $[0, 1]$, `lem_well_def`, `lem_sas_get_small`, and `thm_constr_0_1_works`.
- `Papers/arxiv-2610.28376/DyadicInit.lean` — Dyadic dummy areas `leftDummy` / `rightDummy`, `realInitCovering`, $\ell_{\min}$ verification (`lmin_dyadicBaseColouring`), and `realInitState`.
- `Papers/arxiv-2610.28376/MacroStages.lean` — Macro-stage extension (`MacroStage`, `macroStage`, `stageEnd`, `stageOf`), global micro-step states `realConstrState`, `realConstrFun`, and `realConstrCovering`.
- `Papers/arxiv-2610.28376/AugmentedCovering.lean` — Prepending/appending dummy segments (`leftSeg`, `rightSeg`, `augState`) and shifted `StepChoice` replay (`shiftChoice`).
- `Papers/arxiv-2610.28376/RealLineExtension.lean` — Limit colouring `realLimitColouring` on $\mathbb{R}$ and proof of `thm_Lason_counterex_avoid`, `thm_Lason_counterex`, and `thm_Lason_counterex_measure`.

## Source-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2610_28376`. Line numbers refer to `abelianSquares3colours_2026_10_16.tex`.

| Source Item | Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem `thm:Lason-counterex` | `L184–190`, `L1557–1595` | `thm_Lason_counterex_avoid`, `thm_Lason_counterex`, `thm_Lason_counterex_measure` (`RealLineExtension.lean`) |
| Setup: $d_I, d_{\mathbb{R}}, d^{(n)}, d, \mathcal{M}$ | `L204–224` | `distSet`, `distReal`, `distLevel`, `colouringDist`, `ColouringSpace` (`Defs.lean`, `ColouringSpace.lean`) |
| Lemma `lem:M-complete` | `L225–227` | `completeSpace_colouringSpace`, `ColouringSpace.instCompleteSpace` (`ColouringSpace.lean`) |
| Estimate $d_{\mathcal{M}} \le d_{\mathbb{R}}$ & `eq:dI-leq-4dm` | `L229–238` | `ColouringSpace.ofReal_dist_le_distReal`, `ColouringSpace.distSet_le_four_mul_dist` (`ColouringSpace.lean`) |
| $X_{\mathrm{left}}, X_{\mathrm{right}}$, abelian square & `eq:equilibrium` | `L241–247`, `L363` | `colourLeft`, `colourRight`, `IsAbelianSquare`, `AvoidsAbelianSquares`, `sum_colourLeft_Icc_mid`, `sum_colourRight_Icc_mid` (`Defs.lean`) |
| Lemma `lem:kkm` (`it:kkm1`–`it:kkm3`) | `L261–273` | `kkm_triangle` (`MeagreAvoiding.lean`) |
| Remark `rem:rect` | `L276–281` | `kkm_rectangle` (`MeagreAvoiding.lean`) |
| Lemma `lem:Sperner-f` & Figure `fig:kkm-appl` | `L284–340` | `spernerBaseColouring`, `measurable_spernerBaseColouring`, `exists_isAbelianSquare_of_distSet_le_half` (`MeagreAvoiding.lean`) |
| Theorem `thm:not-first-cat` | `L450–470` | `scaledSperner`, `denseOpenAbelianSquareSet`, `exists_dense_isOpen_subset_hasAbelianSquare` (`MeagreAvoiding.lean`) |
| Corollary `cor:3-avoiding-meagre` | `L478–480` | `isNowhereDense_avoidsAbelianSquares`, `isMeagre_avoidsAbelianSquares` (`MeagreAvoiding.lean`) |
| Theorem `thm:Baire` | `L484–488` | `baire_category_ball_iUnion`, `not_ball_subset_iUnion_isNowhereDense` (`MeagreAvoiding.lean`) |
| Corollary `cor:not-meagre` | `L493–499` | `not_isMeagre_hasAbelianSquare` (`MeagreAvoiding.lean`) |
| Definition `defi:strict-square-areas` (`eq:def-A`, `eq:def-B`, `eq:def-B-right`, Figs. `fig:A`, `fig:Bl`, `fig:B`) | `L551–663` | `SquareAreaKind`, `IsTypeAWit`, `IsTypeA`, `IsTypeBlWit`, `IsTypeBl`, `IsTypeBrWit`, `IsTypeBr`, `SquareArea`, `SquareArea.ValidWit`, `SquareArea.Valid` (`SquareAreas.lean`) |
| Definition `def:A-mod` & Figure `fig:A-mod` | `L677–734` | `typeAMod`, `typeAMod_measurable`, `distReal_typeAMod_le` (`SquareAreas.lean`) |
| Definition `def:A-new-areas` & Figure `fig:A-new-areas` | `L740–807` | `typeANewJb1`, `typeANewJb2`, `typeANewJa`, `typeAMod_newAreas_valid` (`SquareAreas.lean`) |
| Remark `rem:A-new-small` | `L810–813` | `typeANewJb1_length`, `typeANewJb2_length`, `typeANewJa_length`, `rem_A_new_small` (`SquareAreas.lean`) |
| Lemma `lem:A-splits` & `eq:A-new-areas` | `L818–875` | `lem_A_splits` (`SquareAreas.lean`) |
| Definition `def:B-mod` & Figure `fig:B-mod` | `L885–948` | `typeBlMod`, `typeBrMod`, `typeBlMod_measurable`, `typeBrMod_measurable` (`TypeBModifications.lean`) |
| Definition `def:B-new-areas` & Figure `fig:B-new-areas` | `L951–1024` | `typeBlNewJa1`, `typeBlNewJb`, `typeBlNewJa2`, `typeBrNewJa1`, `typeBrNewJb`, `typeBrNewJa2`, `typeBlMod_newAreas_valid`, `typeBrMod_newAreas_valid` (`TypeBModifications.lean`) |
| Remark `rem:B-new-small` | `L1027–1033` | `rem_Bl_new_small`, `rem_Bl_new_small_two_thirds`, `rem_Br_new_small`, `rem_Br_new_small_two_thirds` (`TypeBModifications.lean`) |
| Lemma `lem:B-splits` & `eq:B-new-areas` | `L1036–1080` | `lem_Bl_splits`, `lem_Br_splits` (`TypeBModifications.lean`) |
| Lemma `lem:no-mod` & `eq:no-mod` | `L1089–1121` | `lem_no_mod_typeA`, `lem_no_mod_typeBl`, `lem_no_mod_typeBr`, `lem_no_mod` (`UnmodifiedIntervals.lean`) |
| Admissible overlaps, coverings & `eq:lmin` | `L1133–1173` | `AreNeighbouring`, `OverlapFree`, `Overlaps`, `AdmissibleOverlap`, `AdmissiblePair`, `IsAdmissibleCovering`, `lmin` (`AdmissibleCoverings.lean`) |
| Lemma `lem:A-step-admissible` | `L1178–1200` | `lem_A_step_admissible` (`CoveringSteps.lean`) |
| Lemma `lem:B-step-admissible` | `L1203–1231` | `lem_B_step_admissible_left`, `lem_B_step_admissible_right` (`CoveringSteps.lean`) |
| Remark `rem:uncover` | `L1235–1241` | `rem_uncover_left`, `rem_uncover_right`, `stepConstrState_readyTypeA`, `stepConstrState_afterLeft` (`CoveringPropagation.lean`, `ConstructionMachine.lean`) |
| Definition `def:constr-0-1` | `L1247–1275` | `deltaSeq`, `deltaTail`, `unitBaseColouring`, `unitBaseCovering`, `unitInitState`, `unitConstrState`, `unitConstrFun`, `unitConstrCovering` (`DeltaSeries.lean`, `UnitInterval.lean`) |
| Lemma `lem:well-def` | `L1279–1299` | `lem_well_def`, `unitLimitColouring`, `measurable_unitLimitColouring`, `tendsto_unitConstrFun` (`UnitInterval.lean`) |
| Lemma `lem:sas-get-small` | `L1306–1319` | `stepConstrState_shrink_exists`, `lem_sas_get_small` (`ConstructionShrink.lean`, `UnitInterval.lean`) |
| Theorem `thm:constr-0-1-works` | `L1324–1363` | `thm_constr_0_1_works` (`UnitInterval.lean`) |
| Lemma `lem:base-col-R`, `eq:intervals-big` & Figure `fig:base-col-R` | `L1375–1553` | `dyadicBaseColouring`, `measurable_dyadicBaseColouring`, `exists_subset_baseInterval_of_isAbelianSquare` (`DyadicColouring.lean`) |
| Macro-step extension to $\mathbb{R}$ (`sec:extend`) | `L1557–1595` | `realInitCovering`, `realInitState`, `macroStage`, `realConstrState`, `augState`, `realLimitColouring`, `thm_Lason_counterex` (`DyadicInit.lean`, `MacroStages.lean`, `AugmentedCovering.lean`, `RealLineExtension.lean`) |
