module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18526.FirstOrderBivaluation
public import Papers.arxiv_2604_18526.FirstOrderDeduction

/-!
# Soundness of $ND_{QF}$ for $QLET_F^+$

This module proves soundness of the natural deduction system `NDQF` ($ND_{QF}$) with respect to
both six-valued semantics (`SixValEntailsOn`, `SixValEntails`) and bivalued semantics
(`BivalEntailsOn`, `BivalEntails`).

## Main declarations

- `NDQF.sixValEntailsOn`, `NDQF.sixValEntails`: soundness $\Gamma \vdash_{QF} A \implies
  \Gamma \models_{QF}^6 A$.
- `NDQF.bivalEntailsOn`, `NDQF.bivalEntails`: soundness $\Gamma \vdash_{QF} A \implies
  \Gamma \models_{QF}^2 A$ for sentences `Γ ⊆ Sent(L)`.

## Source correspondence

`QLETF+.tex`:
- **Section 4.3**, **Theorem 4.13** (lines 2459–2636):
  `NDQF.sixValEntailsOn`, `NDQF.sixValEntails`, `NDQF.bivalEntailsOn`, `NDQF.bivalEntails`.

## Formalization notes

None (uses `NDQF`, which places the freshness side condition on binary $E\forall F$; the paper's
printed restriction on unary $I\forall F$ is refuted in `Papers.arxiv_2604_18526.Errata`).
-/

universe u v w

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section Soundness
variable {L : Language.{u, v}}

private lemma twistVal_posRel_pos (z : TwistVal) :
    (z.conOp.and z).pos = true ↔ z.rel = true ∧ z.pos = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
private lemma twistVal_negRel_pos (z : TwistVal) :
    (z.conOp.and z.negOp).pos = true ↔ z.rel = true ∧ z.neg = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma twistVal_posRel_and_intro {z w : TwistVal}
    (hz : z.rel = true ∧ z.pos = true) (hw : w.rel = true ∧ w.pos = true) :
    (z.and w).rel = true ∧ (z.and w).pos = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hz hw <;> decide
private lemma twistVal_negRel_and_left {z w : TwistVal} (hz : z.rel = true ∧ z.neg = true) :
    (z.and w).rel = true ∧ (z.and w).neg = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hz <;> decide
private lemma twistVal_negRel_and_right {z w : TwistVal} (hw : w.rel = true ∧ w.neg = true) :
    (z.and w).rel = true ∧ (z.and w).neg = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hw <;> decide
private lemma twistVal_posRel_or_left {z w : TwistVal} (hz : z.rel = true ∧ z.pos = true) :
    (z.or w).rel = true ∧ (z.or w).pos = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hz <;> decide
private lemma twistVal_posRel_or_right {z w : TwistVal} (hw : w.rel = true ∧ w.pos = true) :
    (z.or w).rel = true ∧ (z.or w).pos = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hw <;> decide
private lemma twistVal_negRel_or_intro {z w : TwistVal}
    (hz : z.rel = true ∧ z.neg = true) (hw : w.rel = true ∧ w.neg = true) :
    (z.or w).rel = true ∧ (z.or w).neg = true := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hz hw <;> decide
private lemma twistVal_posRel_and_elim {z w : TwistVal}
    (h : (z.and w).rel = true ∧ (z.and w).pos = true) :
    (z.rel = true ∧ z.pos = true) ∧ (w.rel = true ∧ w.pos = true) := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide
private lemma twistVal_negRel_and_elim {z w : TwistVal}
    (h : (z.and w).rel = true ∧ (z.and w).neg = true) :
    (z.rel = true ∧ z.neg = true) ∨ (w.rel = true ∧ w.neg = true) := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide
private lemma twistVal_posRel_or_elim {z w : TwistVal}
    (h : (z.or w).rel = true ∧ (z.or w).pos = true) :
    (z.rel = true ∧ z.pos = true) ∨ (w.rel = true ∧ w.pos = true) := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide
private lemma twistVal_negRel_or_elim {z w : TwistVal}
    (h : (z.or w).rel = true ∧ (z.or w).neg = true) :
    (z.rel = true ∧ z.neg = true) ∧ (w.rel = true ∧ w.neg = true) := by
  rcases TwistVal.cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TwistVal.cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private lemma models_posRel_iff {S : QStruct.{u, v, w} L} {A : QFormula L} :
    S.Models A.posRel ↔
      (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).rel = true ∧
        (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).pos = true := by
  simp only [QStruct.models_iff, QFormula.mapLang_posRel, diagramVal_posRel]
  exact twistVal_posRel_pos _

private lemma models_negRel_iff {S : QStruct.{u, v, w} L} {A : QFormula L} :
    S.Models A.negRel ↔
      (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).rel = true ∧
        (diagramVal S (A.mapLang (L.lhomWithConstants S.Domain))).neg = true := by
  simp only [QStruct.models_iff, QFormula.mapLang_negRel, diagramVal_negRel]
  exact twistVal_negRel_pos _

private lemma models_split {S : QStruct.{u, v, w} L} {Γ : Set (QFormula L)} {X C : QFormula L}
    (hΓ : ∀ B ∈ Γ, S.Models B) (hX : S.Models X)
    (ih : ∀ S' : QStruct.{u, v, w} L, (∀ B ∈ insert X Γ, S'.Models B) → S'.Models C) :
    S.Models C :=
  ih S fun B hB ↦ (Set.mem_insert_iff.mp hB).elim (fun e ↦ e ▸ hX) (hΓ B)

private lemma notMem_mapLang_consts {c : L.Constants} {A : QFormula L} (hc : c ∉ A.consts)
    (α : Type w) : (L.lhomWithConstants α).onFunction c ∉
      (A.mapLang (L.lhomWithConstants α)).consts := by
  rw [QFormula.consts_mapLang]
  rintro ⟨d, hd, hdc⟩
  exact hc ((Language.lhomWithConstants_injective L α).onFunction hdc ▸ hd)

private lemma diagramVal_withConst_substConst_mapLang (S : QStruct.{u, v, w} L) {c : L.Constants}
    (a : S.Domain) (x : ℕ) {A : QFormula L} (hc : c ∉ A.consts) :
    diagramVal (S.withConst c a)
        ((A.substConst x c).mapLang (L.lhomWithConstants (S.withConst c a).Domain)) =
      diagramVal S ((A.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a)) := by
  rw [QFormula.substConst_mapLang]
  exact diagramVal_withConst_substConst S a x (notMem_mapLang_consts hc S.Domain)

/-- Soundness of $ND_{QF}$ with respect to six-valued semantics (`SixValEntailsOn`) over every
domain universe `w`. -/
theorem NDQF.sixValEntailsOn {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A) :
    SixValEntailsOn.{u, v, w} Γ A := by
  induction h with
  | ax hm _ => exact fun _ hΓ ↦ hΓ _ hm
  | weak hsub _ ih => exact fun S hΓ ↦ ih S fun B hB ↦ hΓ B (hsub hB)
  | andIntro _ _ i1 i2 =>
    intro S hΓ; have h1 := i1 S hΓ; have h2 := i2 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_and, diagramVal_and] at h1 h2 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.and w).pos = true ↔
      z.pos = true ∧ w.pos = true) _ _).mpr ⟨h1, h2⟩
  | andElimLeft _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_and, diagramVal_and] at h1 ⊢
    exact (((by decide : ∀ z w : TwistVal, (z.and w).pos = true ↔
      z.pos = true ∧ w.pos = true) _ _).mp h1).1
  | andElimRight _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_and, diagramVal_and] at h1 ⊢
    exact (((by decide : ∀ z w : TwistVal, (z.and w).pos = true ↔
      z.pos = true ∧ w.pos = true) _ _).mp h1).2
  | orIntroLeft _ _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_or, diagramVal_or] at h1 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
      z.pos = true ∨ w.pos = true) _ _).mpr (.inl h1)
  | orIntroRight _ _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_or, diagramVal_or] at h1 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
      z.pos = true ∨ w.pos = true) _ _).mpr (.inr h1)
  | orElim _ _ _ i1 i2 i3 =>
    intro S hΓ; have h1 := i1 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_or, diagramVal_or] at h1
    rcases ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
      z.pos = true ∨ w.pos = true) _ _).mp h1 with hA | hB
    · exact models_split hΓ hA i2
    · exact models_split hΓ hB i3
  | negAndIntroLeft _ _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_and,
      diagramVal_neg, diagramVal_and] at h1 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.and w).negOp.pos = true ↔
      z.negOp.pos = true ∨ w.negOp.pos = true) _ _).mpr (.inl h1)
  | negAndIntroRight _ _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_and,
      diagramVal_neg, diagramVal_and] at h1 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.and w).negOp.pos = true ↔
      z.negOp.pos = true ∨ w.negOp.pos = true) _ _).mpr (.inr h1)
  | negAndElim _ _ _ i1 i2 i3 =>
    intro S hΓ; have h1 := i1 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_and,
      diagramVal_neg, diagramVal_and] at h1
    rcases ((by decide : ∀ z w : TwistVal, (z.and w).negOp.pos = true ↔
      z.negOp.pos = true ∨ w.negOp.pos = true) _ _).mp h1 with hA | hB
    · exact models_split hΓ (by simpa only [QStruct.models_iff, QFormula.mapLang_neg,
        diagramVal_neg] using hA) i2
    · exact models_split hΓ (by simpa only [QStruct.models_iff, QFormula.mapLang_neg,
        diagramVal_neg] using hB) i3
  | negOrIntro _ _ i1 i2 =>
    intro S hΓ; have h1 := i1 S hΓ; have h2 := i2 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_or,
      diagramVal_neg, diagramVal_or] at h1 h2 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.or w).negOp.pos = true ↔
      z.negOp.pos = true ∧ w.negOp.pos = true) _ _).mpr ⟨h1, h2⟩
  | negOrElimLeft _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_or,
      diagramVal_neg, diagramVal_or] at h1 ⊢
    exact (((by decide : ∀ z w : TwistVal, (z.or w).negOp.pos = true ↔
      z.negOp.pos = true ∧ w.negOp.pos = true) _ _).mp h1).1
  | negOrElimRight _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_or,
      diagramVal_neg, diagramVal_or] at h1 ⊢
    exact (((by decide : ∀ z w : TwistVal, (z.or w).negOp.pos = true ↔
      z.negOp.pos = true ∧ w.negOp.pos = true) _ _).mp h1).2
  | dnIntro _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, diagramVal_neg] at h1 ⊢
    exact ((by decide : ∀ z : TwistVal, z.negOp.negOp.pos = true ↔ z.pos = true) _).mpr h1
  | dnElim _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, diagramVal_neg] at h1 ⊢
    exact ((by decide : ∀ z : TwistVal, z.negOp.negOp.pos = true ↔ z.pos = true) _).mp h1
  | expCon _ _ _ _ i1 i2 i3 =>
    intro S hΓ; have h1 := i1 S hΓ; have h2 := i2 S hΓ; have h3 := i3 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_con, QFormula.mapLang_neg,
      diagramVal_con, diagramVal_neg] at h1 h2 h3
    exact absurd ⟨h2, h3⟩ (TwistVal.not_both_zero_one_of_rel h1).2
  | pemCon _ i =>
    intro S hΓ; have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_or, QFormula.mapLang_con,
      QFormula.mapLang_neg, diagramVal_or, diagramVal_con, diagramVal_neg] at h1 ⊢
    exact ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
      z.pos = true ∨ w.pos = true) _ _).mpr (TwistVal.not_both_zero_one_of_rel h1).1
  | conConIntro _ =>
    intro S _
    simp only [QStruct.models_iff, QFormula.mapLang_con, diagramVal_con,
      TwistVal.pos_conOp, TwistVal.rel_conOp]
  | conNegIntro _ i =>
    intro S hΓ; simpa [QStruct.models_iff, QFormula.mapLang_con, QFormula.mapLang_neg,
      diagramVal_con, diagramVal_neg, TwistVal.pos_conOp, TwistVal.rel_negOp] using i S hΓ
  | conNegElim _ i =>
    intro S hΓ; simpa [QStruct.models_iff, QFormula.mapLang_con, QFormula.mapLang_neg,
      diagramVal_con, diagramVal_neg, TwistVal.pos_conOp, TwistVal.rel_negOp] using i S hΓ
  | andPosIntro _ _ i1 i2 =>
    intro S hΓ
    have h1 := models_posRel_iff.mp (i1 S hΓ); have h2 := models_posRel_iff.mp (i2 S hΓ)
    rw [models_posRel_iff, QFormula.mapLang_and, diagramVal_and]
    exact twistVal_posRel_and_intro h1 h2
  | andNegIntroLeft _ _ i =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i S hΓ)
    rw [models_negRel_iff, QFormula.mapLang_and, diagramVal_and]
    exact twistVal_negRel_and_left h1
  | andNegIntroRight _ _ i =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i S hΓ)
    rw [models_negRel_iff, QFormula.mapLang_and, diagramVal_and]
    exact twistVal_negRel_and_right h1
  | orPosIntroLeft _ _ i =>
    intro S hΓ; have h1 := models_posRel_iff.mp (i S hΓ)
    rw [models_posRel_iff, QFormula.mapLang_or, diagramVal_or]
    exact twistVal_posRel_or_left h1
  | orPosIntroRight _ _ i =>
    intro S hΓ; have h1 := models_posRel_iff.mp (i S hΓ)
    rw [models_posRel_iff, QFormula.mapLang_or, diagramVal_or]
    exact twistVal_posRel_or_right h1
  | orNegIntro _ _ i1 i2 =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i1 S hΓ); have h2 := models_negRel_iff.mp (i2 S hΓ)
    rw [models_negRel_iff, QFormula.mapLang_or, diagramVal_or]
    exact twistVal_negRel_or_intro h1 h2
  | andPosElimLeft _ i =>
    intro S hΓ; have h1 := models_posRel_iff.mp (i S hΓ)
    simp only [QFormula.mapLang_and, diagramVal_and] at h1
    exact models_posRel_iff.mpr (twistVal_posRel_and_elim h1).1
  | andPosElimRight _ i =>
    intro S hΓ; have h1 := models_posRel_iff.mp (i S hΓ)
    simp only [QFormula.mapLang_and, diagramVal_and] at h1
    exact models_posRel_iff.mpr (twistVal_posRel_and_elim h1).2
  | andNegElim _ _ _ i1 i2 i3 =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i1 S hΓ)
    simp only [QFormula.mapLang_and, diagramVal_and] at h1
    rcases twistVal_negRel_and_elim h1 with hA | hB
    · exact models_split hΓ (models_negRel_iff.mpr hA) i2
    · exact models_split hΓ (models_negRel_iff.mpr hB) i3
  | orPosElim _ _ _ i1 i2 i3 =>
    intro S hΓ; have h1 := models_posRel_iff.mp (i1 S hΓ)
    simp only [QFormula.mapLang_or, diagramVal_or] at h1
    rcases twistVal_posRel_or_elim h1 with hA | hB
    · exact models_split hΓ (models_posRel_iff.mpr hA) i2
    · exact models_split hΓ (models_posRel_iff.mpr hB) i3
  | orNegElimLeft _ i =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i S hΓ)
    simp only [QFormula.mapLang_or, diagramVal_or] at h1
    exact models_negRel_iff.mpr (twistVal_negRel_or_elim h1).1
  | orNegElimRight _ i =>
    intro S hΓ; have h1 := models_negRel_iff.mp (i S hΓ)
    simp only [QFormula.mapLang_or, diagramVal_or] at h1
    exact models_negRel_iff.mpr (twistVal_negRel_or_elim h1).2
  | @allIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    intro S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_all, diagramVal_all,
      TwistVal.pos_forallOp_eq_true_iff]
    intro a
    have hΓ' : ∀ B ∈ Γ₀, (S.withConst c a).Models B := fun B hB ↦
      (S.models_withConst_iff_of_notMem a (hcΓ B hB)).mpr (hΓ B hB)
    have hmod := i (S.withConst c a) hΓ'
    rw [QStruct.models_iff, diagramVal_withConst_substConst_mapLang S a x hcA] at hmod
    exact hmod
  | @allElim Γ₀ x A₀ c _ i =>
    intro S hΓ
    have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_all, diagramVal_all,
      TwistVal.pos_forallOp_eq_true_iff] at h1
    rw [QStruct.models_iff, QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c]
    exact h1 (S.interpConst c)
  | @exIntro Γ₀ x A₀ c _ _ i =>
    intro S hΓ
    have h1 := i S hΓ
    rw [QStruct.models_iff, QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c] at h1
    simp only [QStruct.models_iff, QFormula.mapLang_ex, diagramVal_ex,
      TwistVal.pos_existsOp_eq_true_iff]
    exact ⟨S.interpConst c, h1⟩
  | @exElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    intro S hΓ
    have h1 := i1 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_ex, diagramVal_ex,
      TwistVal.pos_existsOp_eq_true_iff] at h1
    rcases h1 with ⟨a, ha⟩
    have hmod := i2 (S.withConst c a) fun B hB ↦ by
      rcases Set.mem_insert_iff.mp hB with rfl | hBG
      · rw [QStruct.models_iff, diagramVal_withConst_substConst_mapLang S a x hcA]
        exact ha
      · exact (S.models_withConst_iff_of_notMem a (hcΓ B hBG)).mpr (hΓ B hBG)
    exact (S.models_withConst_iff_of_notMem a hcC).mp hmod
  | @negAllIntro Γ₀ x A₀ c _ _ i =>
    intro S hΓ
    have h1 := i S hΓ
    rw [QStruct.models_iff, QFormula.mapLang_neg, QFormula.substConst_mapLang, diagramVal_neg,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c] at h1
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_all, diagramVal_neg,
      diagramVal_all, TwistVal.pos_negOp, TwistVal.neg_forallOp_eq_true_iff]
    exact ⟨S.interpConst c, h1⟩
  | @negAllElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    intro S hΓ
    have h1 := i1 S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_all, diagramVal_neg,
      diagramVal_all, TwistVal.pos_negOp, TwistVal.neg_forallOp_eq_true_iff] at h1
    rcases h1 with ⟨a, ha⟩
    have hmod := i2 (S.withConst c a) fun B hB ↦ by
      rcases Set.mem_insert_iff.mp hB with rfl | hBG
      · rw [QStruct.models_iff, QFormula.mapLang_neg, diagramVal_neg,
          diagramVal_withConst_substConst_mapLang S a x hcA]
        exact ha
      · exact (S.models_withConst_iff_of_notMem a (hcΓ B hBG)).mpr (hΓ B hBG)
    exact (S.models_withConst_iff_of_notMem a hcC).mp hmod
  | @negExIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    intro S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_ex, diagramVal_neg,
      diagramVal_ex, TwistVal.pos_negOp, TwistVal.neg_existsOp_eq_true_iff]
    intro a
    have hΓ' : ∀ B ∈ Γ₀, (S.withConst c a).Models B := fun B hB ↦
      (S.models_withConst_iff_of_notMem a (hcΓ B hB)).mpr (hΓ B hB)
    have hmod := i (S.withConst c a) hΓ'
    rw [QStruct.models_iff, QFormula.mapLang_neg, diagramVal_neg,
      diagramVal_withConst_substConst_mapLang S a x hcA] at hmod
    exact hmod
  | @negExElim Γ₀ x A₀ c _ i =>
    intro S hΓ
    have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_neg, QFormula.mapLang_ex, diagramVal_neg,
      diagramVal_ex, TwistVal.pos_negOp, TwistVal.neg_existsOp_eq_true_iff] at h1
    rw [QStruct.models_iff, QFormula.mapLang_neg, QFormula.substConst_mapLang, diagramVal_neg,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c]
    exact h1 (S.interpConst c)
  | @cd Γ₀ x B₀ A₀ hsB _ i =>
    intro S hΓ
    have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_all, QFormula.mapLang_or, diagramVal_all,
      QFormula.substConst_or, diagramVal_or, TwistVal.pos_forallOp_eq_true_iff] at h1 ⊢
    have hsBl : (B₀.mapLang (L.lhomWithConstants S.Domain)).IsSent :=
      (QFormula.isSent_mapLang _ _).mpr hsB
    simp_rw [QFormula.substConst_eq_self_of_isSent hsBl] at h1
    by_cases hB : (diagramVal S (B₀.mapLang (L.lhomWithConstants S.Domain))).pos = true
    · exact ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _).mpr (.inl hB)
    · refine ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _).mpr (.inr ?_)
      rw [TwistVal.pos_forallOp_eq_true_iff]
      intro a
      have hor := ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _).mp (h1 a)
      exact hor.resolve_left hB
  | @allPosRelIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    intro S hΓ
    rw [models_posRel_iff, QFormula.mapLang_all, rel_diagramVal_all_eq_true_iff, diagramVal_all,
      TwistVal.pos_forallOp_eq_true_iff]
    have hall : ∀ a : S.Domain,
        (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).rel =
            true ∧
          (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x
            (L.con a))).pos = true := fun a ↦ by
      have hΓ' : ∀ B ∈ Γ₀, (S.withConst c a).Models B := fun B hB ↦
        (S.models_withConst_iff_of_notMem a (hcΓ B hB)).mpr (hΓ B hB)
      have hmod := models_posRel_iff.mp (i (S.withConst c a) hΓ')
      rw [diagramVal_withConst_substConst_mapLang S a x hcA] at hmod
      exact hmod
    exact ⟨.inl hall, fun a ↦ (hall a).2⟩
  | @allPosRelElim Γ₀ x A₀ c _ i =>
    intro S hΓ
    obtain ⟨hrel, hpos⟩ := models_posRel_iff.mp (i S hΓ)
    rw [QFormula.mapLang_all, rel_diagramVal_all_eq_true_iff] at hrel
    rw [QFormula.mapLang_all, diagramVal_all, TwistVal.pos_forallOp_eq_true_iff] at hpos
    rw [models_posRel_iff, QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c]
    rcases hrel with hall | ⟨b, hrb, hnb⟩
    · exact hall (S.interpConst c)
    · exact absurd ⟨hpos b, hnb⟩ (TwistVal.not_both_zero_one_of_rel hrb).2
  | @exPosRelIntro Γ₀ x A₀ c _ _ i =>
    intro S hΓ
    have h1 := models_posRel_iff.mp (i S hΓ)
    rw [QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c] at h1
    rw [models_posRel_iff, QFormula.mapLang_ex, rel_diagramVal_ex_eq_true_iff, diagramVal_ex,
      TwistVal.pos_existsOp_eq_true_iff]
    exact ⟨.inl ⟨S.interpConst c, h1⟩, ⟨S.interpConst c, h1.2⟩⟩
  | @exPosRelElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    intro S hΓ
    obtain ⟨hrel, hpos⟩ := models_posRel_iff.mp (i1 S hΓ)
    rw [QFormula.mapLang_ex, rel_diagramVal_ex_eq_true_iff] at hrel
    rw [QFormula.mapLang_ex, diagramVal_ex, TwistVal.pos_existsOp_eq_true_iff] at hpos
    have hex : ∃ a : S.Domain,
        (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).rel =
            true ∧
          (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x
            (L.con a))).pos = true := by
      rcases hrel with hex | hall
      · exact hex
      · rcases hpos with ⟨b, hpb⟩
        exact absurd ⟨hpb, (hall b).2⟩ (TwistVal.not_both_zero_one_of_rel (hall b).1).2
    rcases hex with ⟨a, ha⟩
    have hmod := i2 (S.withConst c a) fun B hB ↦ by
      rcases Set.mem_insert_iff.mp hB with rfl | hBG
      · rw [models_posRel_iff, diagramVal_withConst_substConst_mapLang S a x hcA]
        exact ha
      · exact (S.models_withConst_iff_of_notMem a (hcΓ B hBG)).mpr (hΓ B hBG)
    exact (S.models_withConst_iff_of_notMem a hcC).mp hmod
  | @allNegRelIntro Γ₀ x A₀ c _ _ i =>
    intro S hΓ
    have h1 := models_negRel_iff.mp (i S hΓ)
    rw [QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c] at h1
    rw [models_negRel_iff, QFormula.mapLang_all, rel_diagramVal_all_eq_true_iff, diagramVal_all,
      TwistVal.neg_forallOp_eq_true_iff]
    exact ⟨.inr ⟨S.interpConst c, h1⟩, ⟨S.interpConst c, h1.2⟩⟩
  | @allNegRelElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    intro S hΓ
    obtain ⟨hrel, hneg⟩ := models_negRel_iff.mp (i1 S hΓ)
    rw [QFormula.mapLang_all, rel_diagramVal_all_eq_true_iff] at hrel
    rw [QFormula.mapLang_all, diagramVal_all, TwistVal.neg_forallOp_eq_true_iff] at hneg
    have hex : ∃ a : S.Domain,
        (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).rel =
            true ∧
          (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x
            (L.con a))).neg = true := by
      rcases hrel with hall | hex
      · rcases hneg with ⟨b, hnb⟩
        exact absurd ⟨(hall b).2, hnb⟩ (TwistVal.not_both_zero_one_of_rel (hall b).1).2
      · exact hex
    rcases hex with ⟨a, ha⟩
    have hmod := i2 (S.withConst c a) fun B hB ↦ by
      rcases Set.mem_insert_iff.mp hB with rfl | hBG
      · rw [models_negRel_iff, diagramVal_withConst_substConst_mapLang S a x hcA]
        exact ha
      · exact (S.models_withConst_iff_of_notMem a (hcΓ B hBG)).mpr (hΓ B hBG)
    exact (S.models_withConst_iff_of_notMem a hcC).mp hmod
  | @exNegRelIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    intro S hΓ
    rw [models_negRel_iff, QFormula.mapLang_ex, rel_diagramVal_ex_eq_true_iff, diagramVal_ex,
      TwistVal.neg_existsOp_eq_true_iff]
    have hall : ∀ a : S.Domain,
        (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).rel =
            true ∧
          (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x
            (L.con a))).neg = true := fun a ↦ by
      have hΓ' : ∀ B ∈ Γ₀, (S.withConst c a).Models B := fun B hB ↦
        (S.models_withConst_iff_of_notMem a (hcΓ B hB)).mpr (hΓ B hB)
      have hmod := models_negRel_iff.mp (i (S.withConst c a) hΓ')
      rw [diagramVal_withConst_substConst_mapLang S a x hcA] at hmod
      exact hmod
    exact ⟨.inr hall, fun a ↦ (hall a).2⟩
  | @exNegRelElim Γ₀ x A₀ c _ i =>
    intro S hΓ
    obtain ⟨hrel, hneg⟩ := models_negRel_iff.mp (i S hΓ)
    rw [QFormula.mapLang_ex, rel_diagramVal_ex_eq_true_iff] at hrel
    rw [QFormula.mapLang_ex, diagramVal_ex, TwistVal.neg_existsOp_eq_true_iff] at hneg
    rw [models_negRel_iff, QFormula.substConst_mapLang,
      diagramVal_substConst_inl S (A₀.mapLang (L.lhomWithConstants S.Domain)) x c]
    rcases hrel with ⟨b, hrb, hpb⟩ | hall
    · exact absurd ⟨hpb, hneg b⟩ (TwistVal.not_both_zero_one_of_rel hrb).2
    · exact hall (S.interpConst c)
  | @cdPosRel Γ₀ x B₀ A₀ hsB _ i =>
    intro S hΓ
    have h1 := i S hΓ
    simp only [QStruct.models_iff, QFormula.mapLang_all, QFormula.mapLang_or, diagramVal_all,
      QFormula.substConst_or, diagramVal_or, TwistVal.pos_forallOp_eq_true_iff] at h1
    have hsBl : (B₀.mapLang (L.lhomWithConstants S.Domain)).IsSent :=
      (QFormula.isSent_mapLang _ _).mpr hsB
    simp_rw [QFormula.substConst_eq_self_of_isSent hsBl] at h1
    simp only [QStruct.models_iff, QFormula.mapLang_or, diagramVal_or]
    by_cases hB : (diagramVal S (B₀.mapLang (L.lhomWithConstants S.Domain))).pos = true
    · exact ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _).mpr (.inl hB)
    · refine ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _).mpr (.inr ?_)
      have hall : ∀ a : S.Domain,
          (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).rel =
              true ∧
            (diagramVal S ((A₀.mapLang (L.lhomWithConstants S.Domain)).substConst x
              (L.con a))).pos = true := fun a ↦ by
        have hor := ((by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
          z.pos = true ∨ w.pos = true) _ _).mp (h1 a)
        have hposR : (diagramVal S
            (((A₀.posRel).mapLang (L.lhomWithConstants S.Domain)).substConst x (L.con a))).pos =
            true := hor.resolve_left hB
        rw [QFormula.mapLang_posRel, QFormula.substConst_posRel, diagramVal_posRel] at hposR
        exact (twistVal_posRel_pos _).mp hposR
      rw [QFormula.mapLang_posRel, diagramVal_posRel, twistVal_posRel_pos,
        QFormula.mapLang_all, rel_diagramVal_all_eq_true_iff, diagramVal_all,
        TwistVal.pos_forallOp_eq_true_iff]
      exact ⟨.inl hall, fun a ↦ (hall a).2⟩

/-- Soundness of $ND_{QF}$ at the canonical universe level (`SixValEntails`). -/
theorem NDQF.sixValEntails {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A) :
    SixValEntails Γ A := h.sixValEntailsOn

/-- Soundness of $ND_{QF}$ with respect to bivalued semantics (`BivalEntailsOn`) over every
domain universe `w` when `Γ ⊆ Sent(L)`. -/
theorem NDQF.bivalEntailsOn {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A)
    (hΓ : ∀ B ∈ Γ, B.IsSent) : BivalEntailsOn.{u, v, w} Γ A :=
  (sixValEntailsOn_iff_bivalEntailsOn hΓ h.isSent).mp h.sixValEntailsOn

/-- Soundness of $ND_{QF}$ with respect to canonical-universe bivalued semantics (`BivalEntails`)
when `Γ ⊆ Sent(L)`. -/
theorem NDQF.bivalEntails {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A)
    (hΓ : ∀ B ∈ Γ, B.IsSent) : BivalEntails Γ A :=
  h.bivalEntailsOn hΓ

end Soundness

end
end Papers.arxiv_2604_18526
