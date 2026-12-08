# Four Paradoxes and a Proof Assistant (`arXiv:2605.27633`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Bernardo Alonso, *"Four Paradoxes and a Proof Assistant: Burali-Forti, Diaconescu, Reynolds, and Hurkens in the `coq-paradoxes` library"* (`arXiv:2605.27633`).

## Source & Attribution

- **Title**: *Four Paradoxes and a Proof Assistant: Burali-Forti, Diaconescu, Reynolds, and Hurkens in the coq-paradoxes library*
- **Author(s)**: Bernardo Alonso
- **Copyright**: Copyright © 2026 Bernardo Alonso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.27633 (`arXiv:2605.27633v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all four paradox developments and shared logical infrastructure analyzed in `arXiv:2605.27633`, together with the kernel boundary-condition syntheses of Section 7, all inside `namespace Papers.arxiv_2605_27633` and exported via `Papers/arxiv_2605_27633.lean`. Every core paradox derivation (`acc_nonreflexive`, `wf_invImage`, `burali_forti`, `em_of_tChoice`, `em_of_tChoiceRep`, `em_set_of_tChoiceSet`, `reynolds`, `em_pi`, `hurkens_set_neg`, `not_em_set_neg`, `not_em_set`, `reynolds_impredicative`, and `not_tChoiceSet_impredicative`) is proved constructively with zero axioms; classical inhabitation and sharpness witnesses (`tChoice_classical`, `tChoiceRep_classical`, `tChoiceSet_classical`, `exists_reynolds_injection_bool_classical`, and `not_impredicativeUniverse_classical`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Axioms

All core paradox theorems and constructive reductions use zero axioms (pure dependent type theory in Lean 4); only the auxiliary classical inhabitation and sharpness witnesses invoke standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Modules

- `Papers/arxiv_2605_27633/WellFounded.lean` — Section 2 (`Logics.v`, `main.tex:84–111`): canonical reuse of Lean's `Acc`, `WellFounded`, and `InvImage`, irreflexivity `acc_nonreflexive` / `wf_nonreflexive`, and inverse-image preservation `acc_invImage` / `wf_invImage`.
- `Papers/arxiv_2605_27633/BuraliForti.lean` — Section 3 (`BuraliForti.v`, `main.tex:113–152`): `RelMorphism`, `RelEncodingInj`, strict initial-segment embedding `Emb`, transitivity `emb_trans`, accessibility and well-foundedness `acc_emb` / `wf_emb`, universal code `omega`, initial-segment map `subEmbMap`, `subEmbMap_emb_omega`, `subEmbMap_morphism`, `omega_refl`, `burali_forti : False`, and the stratified record `RelType : Type (u + 1)` with `relType_inj`.
- `Papers/arxiv_2605_27633/Diaconescu.lean` — Section 4 (`diaconescu.v`, `main.tex:154–195`): equivalence-class choice `TChoice` on canonical `Equivalence`, inductive relation `DiaconescuRel` (`diaconescuRel_symm`, `diaconescuRel_trans`, `diaconescuRel_equivalence`), `em_of_tChoice` / `em_of_tChoice_univ`, existential system-of-representatives variant `TChoiceRep` (`TTDiaconescu2`) with `tChoice_implies_tChoiceRep` / `em_of_tChoiceRep`, computational `TChoiceSet` / `em_set_of_tChoiceSet`, and classical inhabitation witnesses.
- `Papers/arxiv_2605_27633/Reynolds.lean` — Section 5 (`Reynolds.v` & `Log_Rel.v`, `main.tex:197–268, 317`): partial equivalence relations `IsPer` / `FunPer`, setoid Lawvere fixed-point theorem `lawvere_fixpoint_per` and Mathlib recall `lawvere_fixpoint_function` (`Function.exists_fixed_point_of_surjective`), retract `reynoldsT` / `reynolds_e1` / `reynolds_e2` / `HeytEq`, double-powerset functor `PHI` / `phi`, Church-encoded preinitial algebra `A0` / `a0Ind` / `a0Cons` / `a0Match`, initial-algebra PER `E0` (`isPer_e0`, `a0Cons_set_func`, `id_a0Cons_match`, `a0Match_set_func`, `id_a0Match_cons`), `F0`, `intersect` / `singleton` / `id_intersect_singleton`, `khi` / `psi`, `lawvere_fixpoint`, `negnofix`, `reynolds : False`, and `em_pi`.
- `Papers/arxiv_2605_27633/Hurkens.lean` — Section 6 (`Hurkens_Set.v`, `main.tex:270–311`) and Section 7 (`main.tex:314–330`): explicit impredicative universe interface `ImpredicativeUniverse` / `ImpredicativeSet`, `DoubleNeg`, Geuvers–Hurkens `HurkensV`, `HurkensU`, `hurkensSb`, `hurkensLe`, `hurkensInduct`, `hurkensWF`, `hurkens_omega`, `hurkens_induct_I`, `hurkens_lemma2`, `hurkens_set_neg`, `not_em_set_neg`, `not_em_set`, proof-relevant impredicative Reynolds `reynolds_impredicative`, sharpness witness `exists_reynolds_injection_bool_classical`, combined Diaconescu–Hurkens `not_tChoiceSet_impredicative`, and `not_impredicativeUniverse_classical`.
- `Papers/arxiv_2605_27633.lean` — Root re-export module for all five submodules.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2605_27633.*`) |
| :--- | :--- |
| `ACC`, `WF`, `Rof` (`main.tex:91–110`) | `AccRel` (`Acc`), `WFRel` (`WellFounded`), `InvRel` (`InvImage`) |
| `ACC_nonreflexive` (`main.tex:103–106`) | `acc_nonreflexive`, `wf_nonreflexive` |
| `WF B R -> WF A Rof` (`main.tex:110`) | `acc_invImage`, `wf_invImage` |
| `morphism`, `inj`, `emb` (`main.tex:124–133`) | `RelMorphism`, `RelEncodingInj`, `Emb` |
| `ACC_emb`, `WF_emb` (`main.tex:135`) | `acc_emb`, `acc_emb_of_wf`, `wf_emb` |
| `Omega`, `sub`, `F`, `F_emb_Omega`, `F_morphism`, `Omega_refl` (`main.tex:137`) | `omega`, `SubEmb`, `subRel`, `subEmbMap`, `subEmbMap_emb_omega`, `subEmbMap_morphism`, `omega_refl` |
| `Burali_Forti : False` (`main.tex:139`) | `burali_forti` |
| `Record A0 := i0 { X0; R0 }` & `inj` (`main.tex:142–150`) | `RelType`, `relType_inj` |
| `EquivRel`, `Tchoice`, `rel` (`main.tex:161–184`) | `EquivRel` (`Equivalence`), `TChoice`, `DiaconescuRel` |
| `rel_sym`, `rel_trans`, `rel_equiv` (`main.tex:186`) | `diaconescuRel_symm`, `diaconescuRel_trans`, `diaconescuRel_equivalence` |
| `EM : P ∨ ¬ P` (`main.tex:188`) | `ExcludedMiddle`, `em_of_tChoice`, `em_of_tChoice_univ` |
| `TTDiaconescu2` (`main.tex:194`) | `TChoiceRep`, `tChoice_implies_tChoiceRep`, `em_of_tChoiceRep`, `em_of_tChoiceRep_univ` |
| `Tchoice` in `Set` (`main.tex:192, 323`) | `TChoiceSet`, `em_set_of_tChoiceSet`, `em_set_of_tChoiceSet_univ` |
| `Iinject`, `T`, `E1`, `E2`, `Heyt_Eq` (`main.tex:204–210`) | `ReynoldsInjective`, `reynoldsT`, `reynolds_e1`, `reynolds_e2`, `HeytEq`, `heytEq_equivalence` |
| `PHI`, `phi`, `A0`, `A0_ind`, `A0_cons`, `A0_match` (`main.tex:214–234`) | `PHI`, `phi`, `A0`, `a0Ind`, `a0Cons`, `a0Match` |
| `per`, `phi2`, `E0`, `per_E0`, `A0_cons_set_func`, `id_A0_cons_match`, `A0_match_set_func` (`main.tex:238–246`) | `IsPer`, `FunPer`, `phi2`, `E0`, `isPer_e0`, `a0Cons_set_func`, `id_a0Cons_match`, `a0Match_set_func`, `id_a0Match_cons` |
| `F0`, `intersect`, `singleton`, `id_intersect_singleton`, `khi`, `psi` (`main.tex:248–261`) | `F0`, `intersect`, `singleton`, `id_intersect_singleton`, `khi`, `psi`, `khi_psi` |
| `Lawvere_fixpoint`, `negnofix`, `Reynolds : False` (`main.tex:258–265`) | `lawvere_fixpoint`, `lawvere_fixpoint_per`, `lawvere_fixpoint_function`, `heytNeg`, `negnofix`, `reynolds` |
| `EM_PI` (`main.tex:267`) | `em_pi` |
| `dn`, `V`, `U`, `sb`, `le`, `induct`, `WF` (`main.tex:280–294`) | `DoubleNeg`, `ImpredicativeUniverse`, `HurkensV`, `HurkensU`, `hurkensSb`, `hurkensLe`, `hurkensInduct`, `hurkensWF` |
| `Omega`, `lemma`, `lemma2`, `Hurkens_set_neg` (`main.tex:299`) | `hurkens_omega`, `hurkens_induct_I`, `hurkens_lemma2`, `hurkens_set_neg`, `hurkens_set_neg_bool` |
| `not_EM_set_neg`, `not_EM_set` (`main.tex:301–306`) | `not_em_set_neg`, `not_em_set`, `not_em_type_univ` |
| Boundary syntheses (`main.tex:192, 314–330`) | `reynolds_impredicative`, `exists_reynolds_injection_bool_classical`, `not_tChoiceSet_impredicative`, `not_impredicativeUniverse_classical` |

## Formalization Notes

1. **Lean 4 `Prop` proof irrelevance in `Reynolds.v` (`main.tex:197–268`)**: Unlike Rocq's `Prop`, Lean 4's `Prop` enforces definitional proof irrelevance at the kernel level, so `I True = I False` holds definitionally for any `I : Prop → Heyt` with `Heyt : Prop`, and `a = b` holds definitionally for `a b : Q` with `Q : Prop`. To preserve the mathematical content of `Reynolds.v`, `Papers/arxiv_2605_27633/Reynolds.lean` faithfully executes the entire Barras–Werner preinitial `PHI`-algebra, Lambek PER quotient `E0`, `intersect`/`singleton` retraction, and Lawvere fixed-point derivation without short-circuiting through proof irrelevance. In addition, `Papers/arxiv_2605_27633/Hurkens.lean` proves `reynolds_impredicative` for a genuinely proof-relevant carrier `Heyt : Type u` under `ImpredicativeUniverse.{u}`, together with the sharpness witness `exists_reynolds_injection_bool_classical` showing that predicative `Bool : Type 0` admits a Reynolds injection under classical logic.
2. **Predicative `Type 0` in Lean 4 vs. `-impredicative-set` in `Hurkens_Set.v` (`main.tex:270–311`)**: Because Lean 4 keeps `Type 0` strictly predicative and provides no `-impredicative-set` flag, the impredicative quantification required to form `V` and `U` inside `Type 0` is stated explicitly as a parameter `ImpredicativeUniverse.{u}` (`ImpredicativeSet` at `u = 0`), directly paralleling `BuraliForti.v`'s explicit parameterization of System U. Every theorem of `Hurkens_Set.v` (`hurkens_set_neg`, `not_em_set_neg`, `not_em_set`) is proved constructively with zero axioms from `ImpredicativeSet`; under classical Lean axioms (`Classical.choice`), `not_impredicativeUniverse_classical` additionally proves `¬ Nonempty ImpredicativeUniverse.{u}`.
3. **Canonical upstream carriers**: `Acc`, `WellFounded`, `InvImage`, and `Equivalence` from Lean core directly realize `ACC`, `WF`, `Rof`, and `EquivRel`, and `Function.exists_fixed_point_of_surjective` from `Mathlib.Logic.Function.Basic` is recalled directly as `lawvere_fixpoint_function`.

## Related formalizations

- **Original Rocq/Coq formalization (Bernardo Alonso)** — Original Rocq/Coq formalization described in arXiv:2605.27633; this Lean 4 package is an independent AI-generated formalization from the paper.
