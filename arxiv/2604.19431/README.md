# Counting Worlds Branching Time Semantics for post-hoc Bias Mitigation in generative AI (`arXiv:2604.19431`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counting Worlds Branching Time Semantics for post-hoc Bias Mitigation in generative AI*
- **Author(s)**: Alessandro G. Buda, Giuseppe Primiero, Leonardo Ceragioli, Melissa Antonelli
- **Copyright**: Copyright © 2026 Alessandro G. Buda, Giuseppe Primiero, Leonardo Ceragioli, Melissa Antonelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.19431 (`arXiv:2604.19431v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the branching-time counting logic `CTLF` introduced in `arXiv:2604.19431`, together with its counting-worlds tree semantics, path-counting theorems, general semantic meta-theorems, Section 2 odds and mitigation bounds, and every worked model-checking assertion in Section 4 (Examples 1–3). All declarations live in `namespace Papers.arxiv_2604_19431` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules and Main Results

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Def. 1: Language of `CTLF` (`main.tex:166-175`) | `Syntax.lean` | `UnitRat`, `StateFormula`, `PathFormula`, `StateFormula.disj` |
| Def. 2: Model of `CTLF` (`main.tex:186-239`) | `Tree.lean` | `World`, `levelWorlds`, `rootWorlds`, `leafWorlds`, `parentIndex_eq_ceil`, `rf`, `re`, `rf_eq_reflTransGen`, `re_eq_reflTransGen`, `existsUnique_directParent`, `ncard_directChildren`, `Model`, `Model.toBTLModel`, `Model.IsExclusiveExhaustive` |
| Def. 6: Reachable Worlds (`main.tex:296-305`) | `Tree.lean` | `reSet`, `rfSet`, `ncard_reSet`, `ncard_rfSet_leaves`, `ncard_rfSet` |
| Defs. 3–4: Path and Set of Paths (`main.tex:246-268`) | `Paths.lean` | `Path`, `Path.step_rel_iff_re`, `existsUnique_path_between`, `existsUnique_completePath_of_leaf`, `completePaths`, `pathsFrom`, `ncard_completePaths`, `ncard_pathsFrom` |
| Def. 5: `Φ_Σ` and `Π*_Σ` / `Π^{[i.j]}_Σ` (`main.tex:272-292`) | `Paths.lean` | `phiSigma`, `sigmaCompletePaths`, `sigmaPathsFrom`, `mem_sigmaCompletePaths_iff_count_eq`, `rfOnPath`, `ncard_rfOnPath_next_of_isComplete` |
| Def. 7: Semantics of `CTLF` (`main.tex:308-339`) & MECE duality (`main.tex:163`) | `Semantics.lean` | `StateSat`, `PathSat`, `stateSat_*_mono`, `pathSat_*_mono`, `stateSat_sat_iff_div_length`, `stateSat_wbox_of_sat`, `stateSat_bbox_of_wbox`, `stateSat_bbox_congr_step`, `pathSat_bstar_iff_worlds`, `pathSat_dagger_iff_simplified`, `pathSat_dagger_one_of_complete`, `stateSat_neg_atom_iff_disj_other`, `sum_dist_eq_one_of_sigma`, `wbox_ratio_add_neg` |
| Section 2: Odds and mitigation bound (`main.tex:151-158`) | `Examples.lean` | `section2_odds_o5_o6_o7`, `balanced_subset_card_le`, `section2_mitigation_max_balanced_six` |
| Example 1 (`main.tex:344-352`) | `Examples.lean` | `engModel`, `fairDist`, `example1_card_completePaths`, `example1_w35_directParent`, `example1_w23_children_and_leaves` |
| Example 2 (`main.tex:354-380`) | `Examples.lean` | `example2_w11_M`, `example2_w11_not_F`, `example2_w31_wbox_M`, `example2_w32_wbox_M`, `example2_w31_w32_bbox_F`, `example2_w31_sat`, `example2_w31_wnext_F`, `example2_w32_wnext_F`, `example2_pi2_63_bstar_M`, `example2_pi11_31_dagger_M` |
| Example 3 (`main.tex:382-400`) | `Examples.lean` | `example3_w47_path_and_wbox`, `example3_w47_continuations_and_dagger`, `example3_w47_wnext_and_no_redundancy`, `example3_mitigation_w513`, `ctlf_joint_nonvacuity` |
| Formalization-notes witnesses | `SourceNotes.lean` | `literal_root_axiom_inconsistent`, `literal_leaf_axiom_inconsistent`, `levelWorlds_card_exceeds_outcomes`, `literal_reFilter_w32_discrepancy`, `fullTree_rf_wnext_w31_discrepancy`, `fullTree_rf_wnext_w32_discrepancy`, `fullTree_rf_bstar_discrepancy` |

## Upstream Reuse

- `Cslib.Foundations.Logic.Operators`: `HasNot`, `HasAnd`, and `HasOr` instances for `StateFormula`.
- `Cslib.Logics.BTL.Basic`: `Model.toBTLModel` embeds every `CTLF` model into `Cslib.Logic.Modal.BTL.Model (World l n) Atom` so that the BTL future diagonal coincides with `R_f` (`Model.toBTLModel_future_iff`) and the past diagonal coincides with `R_e` (`Model.toBTLModel_past_iff`).
- `Mathlib`: `Set.Icc (0 : ℚ) 1`, `Relation.ReflTransGen`, `Set.ncard`, `Fintype`, `Finset`, and `Nat.ceil`.

## Formalization Notes

All references below cite compiled lines of `main.tex` (`arXiv:2604.19431`), with compiling witnesses under standard Lean axioms in `Papers/arxiv_2604_19431/SourceNotes.lean`:

1. **Argument order in the root and leaf axioms of `R_e` and `R_f` (`main.tex:206, 220`)**: Definition 2 states `∀ w ∈ W¹, w' R_e w ↔ w' = w` ("root events have no parents") and `∀ w ∈ Wⁿ, w' R_f w ↔ w' = w` ("leaf events have no children"). Because `w_{i.x} R_e w_{j.y} → i ≥ j` and `w_{2.1} R_e w_{1.1}` (`main.tex:208, 211`), and dually `w_{i.x} R_f w_{j.y} → i ≤ j` with `w_{n-1.1} R_f w_{n.1}` (`main.tex:222, 225`), the literal argument order is unsatisfiable whenever `l ≥ 1` and `n ≥ 2` (witnessed by `Papers.arxiv_2604_19431.literal_root_axiom_inconsistent` and `Papers.arxiv_2604_19431.literal_leaf_axiom_inconsistent`). The formalization uses the intended swapped conditions `∀ w ∈ W¹, w R_e w' ↔ w' = w` (`re_of_mem_rootWorlds_iff`) and `∀ w ∈ Wⁿ, w R_f w' ↔ w' = w` (`rf_of_mem_leafWorlds_iff`).
2. **Level-set cardinality notation (`main.tex:243`)**: The prose writes `W^i = {w_{i.1}, w_{i.2}, ..., w_{i.l}}`, whereas Definition 2 (`main.tex:191, 202`) and Section 4 (`main.tex:346, 366`, where `w_{3.8} ∈ W³` with `l = 2`) use `l^i` worlds at step `i`. We define `levelWorlds l n i := {w | w.step = i}` with cardinality `l^i` (`ncard_levelWorlds`; discrepancy witnessed by `Papers.arxiv_2604_19431.levelWorlds_card_exceeds_outcomes`).
3. **Bound-world variable in filtered reachable sets (`main.tex:324`)**: Definition 7 writes `R_e^{w_{i.j}}(φ) = {w' ∈ R_e^{w_{i.j}} : ℳ, w_{i.j} ⊨ φ}` (and analogously for `R_f^{w_{i.j}}(φ)`), evaluating `φ` at the fixed world `w_{i.j}` rather than the bound world `w'`. Evaluating at `w_{3.2}` yields ratio `0` for `M` rather than `2 / 3`, conflicting with Example 2 (`main.tex:364`; witnessed by `Papers.arxiv_2604_19431.literal_reFilter_w32_discrepancy`). The formalization evaluates `φ` at `w'`.
4. **Tree-wide vs. path-restricted forward reachability in `▷_q` and `▽_q` (`main.tex:302, 321-322, 331`)**: Definition 6 defines `R_f^w` as the full forward subtree of `w`, which has `∑_{k=0}^{n-i} l^k` worlds (`ncard_rfSet`). Using the full forward subtree in `▷_q` and `▽_q` yields ratios `4 / 7 < 1` at `w_{4.2}`, `3 / 7 < 2 / 3` and `4 / 7 < 2 / 3` at both step-4 children `w_{4.3}, w_{4.4}` of `w_{3.2}`, and `31 / 6 ≠ 1 / 6` at `w_{1.2}` (witnessed by `Papers.arxiv_2604_19431.fullTree_rf_wnext_w31_discrepancy`, `Papers.arxiv_2604_19431.fullTree_rf_wnext_w32_discrepancy`, and `Papers.arxiv_2604_19431.fullTree_rf_bstar_discrepancy`). In alignment with the informal semantics (`main.tex:181`, citing `q × (n - m)` remaining steps) and every worked calculation in Examples 2 and 3 (`main.tex:370, 372, 374, 395`, explicitly computing `R_f` "across the path"), `StateSat` and `PathSat` evaluate forward reachability along the chosen complete path via `rfOnPath w π = R_f^w ∩ π`, while `rfSet` preserves Definition 6 verbatim.
5. **Minor notational clarifications**: Definition 3 (`main.tex:247`) is formalized for `i ≤ j` (extending `i < j` to include singleton leaf paths in `Π^{[n.k]}`). In Definition 7 for `†_q φ` (`main.tex:335-337`), the threshold `q'` in `π* ⊨ ▽_{q'} φ` is existentially quantified over `UnitRat` and `π*` is any complete `Σ`-compatible extension containing `π` (so the simplified characterization `pathSat_dagger_iff_simplified` holds cleanly; in addition, for atomic `φ = p`, `q' = μ(p)` also witnesses `▽_{q'} p` via `pathSat_bstar_atom_of_sigma`). Finally, in Example 2, bullet 4 (`main.tex:364`), the formula `w_{3.2} ⊨ □_{2/3} M` is proved true (`example2_w32_wbox_M`), with the explanatory prose referring to `w_{3.1}` instead of `w_{3.2}`.
