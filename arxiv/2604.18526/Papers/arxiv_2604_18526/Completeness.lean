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

public import Papers.arxiv_2604_18526.ConservativeExtension
public import Papers.arxiv_2604_18526.FirstOrderBivaluation
public import Papers.arxiv_2604_18526.HenkinSets
import Papers.arxiv_2604_18526.FirstOrderSoundness
import Papers.arxiv_2604_18526.Lindenbaum

/-!
# Canonical Model and Completeness of $ND_{QF}$ for $QLET_F^+$

This module constructs the canonical six-valued structure and bivaluation induced by a regular
Henkin set (**Lemma 4.17**), proves completeness of $ND_{QF}$ with respect to six-valued and
bivalued semantics (**Theorem 4.18**), and establishes the three-way soundness-and-completeness
equivalence between derivability, six-valued consequence, and bivalued consequence
(**Corollary 4.19**).

## Main declarations

- `collapseHom`, `canonicalStruct`, `canonicalBival`, `isQBivaluation_canonicalBival`,
  `canonicalStruct_models_iff`: canonical six-valued structure and truth lemma (**Lemma 4.17**).
- `QStruct.ulift`, `QStruct.models_ulift_iff`: domain universe lifting.
- `ndqf_of_sixValEntailsOn`, `ndqf_of_sixValEntails`, `ndqf_of_bivalEntailsOn`,
  `ndqf_of_bivalEntails`: completeness theorems (**Theorem 4.18**).
- `ndqf_iff_sixValEntails`, `ndqf_iff_bivalEntails`,
  `ndqf_sixValEntails_bivalEntails_tfae`: soundness–completeness equivalences (**Corollary 4.19**).

## Source correspondence

`QLETF+.tex`:
- **Section 4.4** (lines 3039–3147):
  - **Lemma 4.17**: `canonicalStruct`, `canonicalBival`,
    `isQBivaluation_canonicalBival`, `canonicalStruct_models_iff`.
  - **Theorem 4.18**: `ndqf_of_sixValEntails`,
    `ndqf_of_sixValEntailsOn`, `ndqf_of_bivalEntails`, `ndqf_of_bivalEntailsOn`.
  - **Corollary 4.19**: `ndqf_iff_sixValEntails`,
    `ndqf_iff_bivalEntails`, `ndqf_sixValEntails_bivalEntails_tfae`.
-/

universe u v w w'

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section CanonicalCompleteness
variable {L : Language.{u, v}}

/-- Collapse language homomorphism `L[[L.Constants]] →ᴸ L` mapping both original constants
`.inl c` and diagram constants `L.con c` to `c`. -/
abbrev collapseHom (L : Language.{u, v}) : L[[L.Constants]] →ᴸ L := liftConstsHom id

theorem collapseHom_onFunction_inl (c : L.Constants) :
    (collapseHom L).onFunction (Sum.inl c : (L[[L.Constants]]).Constants) = c := rfl

theorem collapseHom_onFunction_con (a : L.Constants) :
    (collapseHom L).onFunction (L.con a) = a := rfl

theorem collapseHom_comp_lhomWithConstants :
    (collapseHom L).comp (L.lhomWithConstants L.Constants) = Language.LHom.id L :=
  liftConstsHom_comp_lhomWithConstants id

/-- **Lemma 4.17**: canonical six-valued structure `canonicalStruct hΔ` induced by a regular
Henkin set `Δ` over `L` (assuming `L.Constants` is nonempty). -/
@[expose] noncomputable def canonicalStruct [Nonempty L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) : QStruct.{u, v, u} L where
  Domain := L.Constants
  interpConst := id
  interpRel {n} P cs := by
    classical
    let atom : QFormula L := .pred P fun i ↦ .const (cs i)
    exact TwistVal.mk (decide (atom ∈ Δ)) (decide (atom.neg ∈ Δ)) (decide (atom.con ∈ Δ))
      (isSnapshot_decide hΔ.mem_iff_neg_notMem_of_mem_con)

@[simp] theorem canonicalStruct_domain [Nonempty L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) : (canonicalStruct hΔ).Domain = L.Constants := rfl

private lemma expandDiagram_canonicalStruct_interpConst [Nonempty L.Constants]
    {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ) (c : (L[[L.Constants]]).Constants) :
    (canonicalStruct hΔ).expandDiagram.interpConst c = (collapseHom L).onFunction c := by
  rcases c with c₀ | a <;> rfl

/-- **Lemma 4.17**: canonical bivaluation `canonicalBival Δ` over `L[[L.Constants]]`. -/
@[expose] noncomputable def canonicalBival (Δ : Set (QFormula L))
    (B : QFormula (L[[L.Constants]])) : Bool := by
  classical exact decide (B.mapLang (collapseHom L) ∈ Δ)

@[simp] theorem canonicalBival_eq_true_iff (Δ : Set (QFormula L))
    (B : QFormula (L[[L.Constants]])) :
    canonicalBival Δ B = true ↔ B.mapLang (collapseHom L) ∈ Δ := by
  classical simp [canonicalBival]

private lemma canonicalStruct_posExt_iff [Nonempty L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {n : ℕ} (P : L.Relations n)
    (cs : Fin n → (L[[L.Constants]]).Constants) :
    (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
        (canonicalStruct hΔ).posExt P ↔
      (QFormula.pred ((L.lhomWithConstants L.Constants).onRelation P)
        fun i ↦ .const (cs i)).mapLang (collapseHom L) ∈ Δ := by
  classical
  have h : (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
      (canonicalStruct hΔ).posExt P ↔
      ((canonicalStruct hΔ).interpRel P
        fun i ↦ (collapseHom L).onFunction (cs i)).pos = true := by
    change ((canonicalStruct hΔ).interpRel P fun i ↦
      (canonicalStruct hΔ).expandDiagram.interpConst (cs i)).pos = true ↔ _
    simp only [expandDiagram_canonicalStruct_interpConst]
  rw [h]
  change (TwistVal.mk (decide _) _ _ _).pos = true ↔ _
  simp only [TwistVal.pos_mk, decide_eq_true_eq]; rfl

private lemma canonicalStruct_negExt_iff [Nonempty L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {n : ℕ} (P : L.Relations n)
    (cs : Fin n → (L[[L.Constants]]).Constants) :
    (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
        (canonicalStruct hΔ).negExt P ↔
      ((QFormula.pred ((L.lhomWithConstants L.Constants).onRelation P)
        fun i ↦ .const (cs i)).neg).mapLang (collapseHom L) ∈ Δ := by
  classical
  have h : (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
      (canonicalStruct hΔ).negExt P ↔
      ((canonicalStruct hΔ).interpRel P
        fun i ↦ (collapseHom L).onFunction (cs i)).neg = true := by
    change ((canonicalStruct hΔ).interpRel P fun i ↦
      (canonicalStruct hΔ).expandDiagram.interpConst (cs i)).neg = true ↔ _
    simp only [expandDiagram_canonicalStruct_interpConst]
  rw [h]
  change (TwistVal.mk _ (decide _) _ _).neg = true ↔ _
  simp only [TwistVal.neg_mk, decide_eq_true_eq]; rfl

private lemma canonicalStruct_conExt_iff [Nonempty L.Constants] {Δ : Set (QFormula L)}
    (hΔ : IsRegularHenkinSet Δ) {n : ℕ} (P : L.Relations n)
    (cs : Fin n → (L[[L.Constants]]).Constants) :
    (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
        (canonicalStruct hΔ).conExt P ↔
      ((QFormula.pred ((L.lhomWithConstants L.Constants).onRelation P)
        fun i ↦ .const (cs i)).con).mapLang (collapseHom L) ∈ Δ := by
  classical
  have h : (fun i ↦ (canonicalStruct hΔ).expandDiagram.interpConst (cs i)) ∈
      (canonicalStruct hΔ).conExt P ↔
      ((canonicalStruct hΔ).interpRel P
        fun i ↦ (collapseHom L).onFunction (cs i)).rel = true := by
    change ((canonicalStruct hΔ).interpRel P fun i ↦
      (canonicalStruct hΔ).expandDiagram.interpConst (cs i)).rel = true ↔ _
    simp only [expandDiagram_canonicalStruct_interpConst]
  rw [h]
  change (TwistVal.mk _ _ (decide _) _).rel = true ↔ _
  simp only [TwistVal.rel_mk, decide_eq_true_eq]; rfl

/-- The canonical bivaluation `canonicalBival Δ` satisfies `IsQBivaluation (canonicalStruct hΔ)`
whenever `Δ` is a regular Henkin set and `L.Constants` is nonempty and infinite. -/
theorem isQBivaluation_canonicalBival [Nonempty L.Constants] [Infinite L.Constants]
    {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ) :
    IsQBivaluation (canonicalStruct hΔ) (canonicalBival Δ) := by
  classical
  have hsent : ∀ {B : QFormula (L[[L.Constants]])},
      B.IsSent → (B.mapLang (collapseHom L)).IsSent := fun h ↦
    (QFormula.isSent_mapLang _ _).mpr h
  refine (isQBivaluation_iff_base_alt_fo (S := canonicalStruct hΔ)
    (ρ := canonicalBival Δ)).mpr ⟨?_, ?_, ?_⟩
  · have hbase :
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.and B) = true ↔
            canonicalBival Δ A = true ∧ canonicalBival Δ B = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.or B) = true ↔
            canonicalBival Δ A = true ∨ canonicalBival Δ B = true)) ∧
        (∀ {A : QFormula (L[[L.Constants]])}, A.IsSent →
          (canonicalBival Δ A.neg.neg = true ↔ canonicalBival Δ A = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.and B).neg = true ↔
            canonicalBival Δ A.neg = true ∨ canonicalBival Δ B.neg = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.or B).neg = true ↔
            canonicalBival Δ A.neg = true ∧ canonicalBival Δ B.neg = true)) ∧
        (∀ {A : QFormula (L[[L.Constants]])}, A.IsSent → canonicalBival Δ A.con = true →
          (canonicalBival Δ A.neg = true ↔ canonicalBival Δ A = false)) ∧
        (∀ {A : QFormula (L[[L.Constants]])}, A.IsSent →
          canonicalBival Δ A.con.con = true) ∧
        (∀ {A : QFormula (L[[L.Constants]])}, A.IsSent →
          canonicalBival Δ A.neg.con = canonicalBival Δ A.con) := by
      simp only [canonicalBival_eq_true_iff, Bool.eq_false_iff, ne_eq,
        QFormula.mapLang_and, QFormula.mapLang_or, QFormula.mapLang_neg, QFormula.mapLang_con]
      refine ⟨fun _ _ ↦ hΔ.mem_and_iff, fun hA hB ↦ hΔ.mem_or_iff (hsent hA) (hsent hB),
        fun _ ↦ hΔ.mem_neg_neg_iff, fun hA hB ↦ hΔ.mem_neg_and_iff (hsent hA) (hsent hB),
        fun _ _ ↦ hΔ.mem_neg_or_iff, fun _ hc ↦ ?_,
        fun hA ↦ hΔ.mem_con_con (hsent hA), fun _ ↦ ?_⟩
      · have hc' := hΔ.mem_iff_neg_notMem_of_mem_con hc
        exact ⟨fun hn h ↦ hc'.mp h hn,
          fun hn ↦ Classical.byContradiction fun hnn ↦ hn (hc'.mpr hnn)⟩
      · exact Bool.eq_iff_iff.mpr (by
          simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_neg, QFormula.mapLang_con]
            using hΔ.mem_con_iff_mem_con_neg.symm)
    exact (isQBivaluationBase_iff (canonicalStruct hΔ) (canonicalBival Δ)).mpr hbase
  · have halt :
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.and B).posRel = true ↔
            canonicalBival Δ A.posRel = true ∧ canonicalBival Δ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.or B).posRel = true ↔
            canonicalBival Δ A.posRel = true ∨ canonicalBival Δ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.and B).negRel = true ↔
            canonicalBival Δ A.negRel = true ∨ canonicalBival Δ B.negRel = true)) ∧
        (∀ {A B : QFormula (L[[L.Constants]])}, A.IsSent → B.IsSent →
          (canonicalBival Δ (A.or B).negRel = true ↔
            canonicalBival Δ A.negRel = true ∧ canonicalBival Δ B.negRel = true)) := by
      simp only [canonicalBival_eq_true_iff,
        QFormula.mapLang_posRel, QFormula.mapLang_negRel, QFormula.mapLang_and, QFormula.mapLang_or]
      exact ⟨fun _ _ ↦ hΔ.mem_posRel_and_iff,
        fun hA hB ↦ hΔ.mem_posRel_or_iff (hsent hA) (hsent hB),
        fun hA hB ↦ hΔ.mem_negRel_and_iff (hsent hA) (hsent hB),
        fun _ _ ↦ hΔ.mem_negRel_or_iff⟩
    exact (isQBivaluationAltClauses_iff (canonicalStruct hΔ) (canonicalBival Δ)).mpr halt
  · refine (isQBivaluationFOClauses_iff (canonicalStruct hΔ) (canonicalBival Δ)).mpr
      ⟨fun P cs ↦ ?_, fun P cs ↦ ?_, fun P cs ↦ ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (canonicalBival_eq_true_iff Δ _).trans (canonicalStruct_posExt_iff hΔ P cs).symm
    · exact (canonicalBival_eq_true_iff Δ _).trans (canonicalStruct_negExt_iff hΔ P cs).symm
    · exact (canonicalBival_eq_true_iff Δ _).trans (canonicalStruct_conExt_iff hΔ P cs).symm
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.all x).IsSent := hB
      change canonicalBival Δ (B₀.all x) = true ↔
        ∀ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)) = true
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_all, QFormula.substConst_mapLang,
        collapseHom_onFunction_con] using hΔ.mem_all_iff (hsent hB₀)
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.ex x).IsSent := hB
      change canonicalBival Δ (B₀.ex x) = true ↔
        ∃ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)) = true
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_ex, QFormula.substConst_mapLang,
        collapseHom_onFunction_con] using hΔ.mem_ex_iff (hsent hB₀)
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.all x).IsSent := hB
      change canonicalBival Δ (B₀.all x).neg = true ↔
        ∃ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)).neg = true
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_neg, QFormula.mapLang_all,
        QFormula.substConst_mapLang, collapseHom_onFunction_con] using
          hΔ.mem_neg_all_iff (hsent hB₀)
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.ex x).IsSent := hB
      change canonicalBival Δ (B₀.ex x).neg = true ↔
        ∀ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)).neg = true
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_neg, QFormula.mapLang_ex,
        QFormula.substConst_mapLang, collapseHom_onFunction_con] using hΔ.mem_neg_ex_iff (hsent hB₀)
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.all x).IsSent := hB
      change canonicalBival Δ (B₀.all x).con = true ↔
        (∀ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)) = true ∧
          canonicalBival Δ (B₀.substConst x (L.con a)).con = true) ∨
        (∃ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)).neg = true ∧
          canonicalBival Δ (B₀.substConst x (L.con a)).con = true)
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_con, QFormula.mapLang_all,
        QFormula.substConst_mapLang, collapseHom_onFunction_con, QFormula.mapLang_neg] using
          hΔ.mem_con_all_iff (hsent hB₀)
    · intro x B hB
      let B₀ : QFormula (L[[L.Constants]]) := B
      have hB₀ : (B₀.ex x).IsSent := hB
      change canonicalBival Δ (B₀.ex x).con = true ↔
        (∃ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)) = true ∧
          canonicalBival Δ (B₀.substConst x (L.con a)).con = true) ∨
        (∀ a : L.Constants, canonicalBival Δ (B₀.substConst x (L.con a)).neg = true ∧
          canonicalBival Δ (B₀.substConst x (L.con a)).con = true)
      simpa only [canonicalBival_eq_true_iff, QFormula.mapLang_con, QFormula.mapLang_ex,
        QFormula.substConst_mapLang, collapseHom_onFunction_con, QFormula.mapLang_neg] using
          hΔ.mem_con_ex_iff (hsent hB₀)

/-- **Lemma 4.17 (Truth Lemma)**: every sentence `B : QFormula L` holds in `canonicalStruct hΔ`
if and only if `B ∈ Δ`. -/
theorem canonicalStruct_models_iff [Nonempty L.Constants] [Infinite L.Constants]
    {Δ : Set (QFormula L)} (hΔ : IsRegularHenkinSet Δ) {B : QFormula L} (hB : B.IsSent) :
    (canonicalStruct hΔ).Models B ↔ B ∈ Δ := by
  rw [QStruct.models_iff, ← bivalOfVal_apply,
    ← bival_eq_bivalOfVal_of_isSent (S := canonicalStruct hΔ) (ρ := canonicalBival Δ)
      (isQBivaluation_canonicalBival hΔ) ((QFormula.isSent_mapLang _ _).mpr hB)]
  change canonicalBival Δ (B.mapLang (L.lhomWithConstants L.Constants)) = true ↔ B ∈ Δ
  rw [canonicalBival_eq_true_iff, QFormula.mapLang_comp, collapseHom_comp_lhomWithConstants,
    QFormula.mapLang_id]

/-- Lift a structure `S : QStruct.{u, v, w} L` to `ULift.{w'} S.Domain : Type (max w w')`. -/
@[expose] def QStruct.ulift (S : QStruct.{u, v, w} L) : QStruct.{u, v, max w w'} L where
  Domain := ULift.{w'} S.Domain
  nonempty := ⟨ULift.up (Classical.arbitrary S.Domain)⟩
  interpConst c := ULift.up (S.interpConst c)
  interpRel P xs := S.interpRel P fun i ↦ (xs i).down

/-- Lifting the domain of `S` preserves satisfaction of every sentence `A`. -/
theorem QStruct.models_ulift_iff (S : QStruct.{u, v, w} L) {A : QFormula L} (hA : A.IsSent) :
    (QStruct.ulift S : QStruct.{u, v, max w w'} L).Models A ↔ S.Models A := by
  have hcomp : A.mapLang (L.lhomWithConstants (ULift.{w'} S.Domain)) =
      (A.mapLang (L.lhomWithConstants S.Domain)).mapLang
        (L.lhomWithConstantsMap (Equiv.ulift.{w', w}).symm) := by
    rw [QFormula.mapLang_comp]; rfl
  have hd := @diagramVal_mapLang_of_equiv L L S (QStruct.ulift.{u, v, w, w'} S)
    (Equiv.ulift.{w', w}).symm (L.lhomWithConstantsMap (Equiv.ulift.{w', w}).symm)
    (fun _ ↦ rfl) (fun {m} P xs ↦ by rcases P with P₀ | e <;> [rfl; exact Empty.elim e])
    (A.mapLang (L.lhomWithConstants S.Domain)) (.inl (by simp [hA.1]))
    fun d _ ↦ by rcases d with d₀ | b <;> rfl
  have heq : diagramVal (QStruct.ulift.{u, v, w, w'} S)
        (A.mapLang (L.lhomWithConstants (QStruct.ulift.{u, v, w, w'} S).Domain)) =
      diagramVal S (A.mapLang (L.lhomWithConstants S.Domain)) :=
    (congrArg (diagramVal (QStruct.ulift.{u, v, w, w'} S)) hcomp).trans hd
  rw [QStruct.models_def, QStruct.models_def, heq]

/-- **Theorem 4.18 (Completeness for `SixValEntailsOn`)**: if `Γ ⊨_{QF}^6 A` holds over
all structures with domains in `Type (max u v w')`, then `Γ ⊢_{QF} A`. -/
theorem ndqf_of_sixValEntailsOn [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent)
    (hent : SixValEntailsOn.{u, v, max u v w'} Γ A) : NDQF Γ A := by
  by_contra hnd
  obtain ⟨Δ, hΔ, hΓΔ, hnot⟩ := exists_regularHenkinSet_extension hΓ hA hnd
  have : Nonempty (L[[HenkinWitness L]]).Constants := ⟨Sum.inr ⟨0, none⟩⟩
  have : Infinite (L[[HenkinWitness L]]).Constants :=
    Infinite.of_injective Sum.inl Sum.inl_injective
  let S : QStruct.{u, v, max u v w'} L :=
    QStruct.ulift ((canonicalStruct hΔ).reduct (L.lhomWithConstants (HenkinWitness L)))
  have hmodΓ : ∀ B ∈ Γ, S.Models B := fun B hB ↦ by
    rw [show S = (QStruct.ulift ((canonicalStruct hΔ).reduct
        (L.lhomWithConstants (HenkinWitness L))) : QStruct.{u, v, max u v w'} L) from rfl,
      QStruct.models_ulift_iff _ (hΓ B hB), QStruct.models_reduct_iff,
      canonicalStruct_models_iff hΔ ((QFormula.isSent_mapLang _ _).mpr (hΓ B hB))]
    exact hΓΔ ⟨B, hB, rfl⟩
  have hmodA := hent S hmodΓ
  rw [show S = (QStruct.ulift ((canonicalStruct hΔ).reduct
      (L.lhomWithConstants (HenkinWitness L))) : QStruct.{u, v, max u v w'} L) from rfl,
    QStruct.models_ulift_iff _ hA, QStruct.models_reduct_iff,
    canonicalStruct_models_iff hΔ ((QFormula.isSent_mapLang _ _).mpr hA)] at hmodA
  exact hnot (.ax hmodA ((QFormula.isSent_mapLang _ _).mpr hA))

/-- **Theorem 4.18 (Completeness of $ND_{QF}$ w.r.t. six-valued valuations)**:
whenever `L.Constants` is infinite and `Γ ∪ {A} ⊆ Sent(L)`, `Γ ⊨_{QF}^6 A` implies `Γ ⊢_{QF} A`. -/
theorem ndqf_of_sixValEntails [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hent : SixValEntails Γ A) : NDQF Γ A := by
  by_contra hnd
  obtain ⟨Δ, hΔ, hΓΔ, hnot⟩ := exists_regularHenkinSet_extension hΓ hA hnd
  have : Nonempty (L[[HenkinWitness L]]).Constants := ⟨Sum.inr ⟨0, none⟩⟩
  have : Infinite (L[[HenkinWitness L]]).Constants :=
    Infinite.of_injective Sum.inl Sum.inl_injective
  let S : QStruct.{u, v, max u v} L :=
    (canonicalStruct hΔ).reduct (L.lhomWithConstants (HenkinWitness L))
  have hmodΓ : ∀ B ∈ Γ, S.Models B := fun B hB ↦ by
    rw [QStruct.models_reduct_iff,
      canonicalStruct_models_iff hΔ ((QFormula.isSent_mapLang _ _).mpr (hΓ B hB))]
    exact hΓΔ ⟨B, hB, rfl⟩
  have hmodA := hent S hmodΓ
  rw [QStruct.models_reduct_iff,
    canonicalStruct_models_iff hΔ ((QFormula.isSent_mapLang _ _).mpr hA)] at hmodA
  exact hnot (.ax hmodA ((QFormula.isSent_mapLang _ _).mpr hA))

/-- Completeness of $ND_{QF}$ with respect to bivalued semantics (`BivalEntailsOn`). -/
theorem ndqf_of_bivalEntailsOn [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent)
    (hent : BivalEntailsOn.{u, v, max u v w'} Γ A) : NDQF Γ A :=
  ndqf_of_sixValEntailsOn hΓ hA ((sixValEntailsOn_iff_bivalEntailsOn hΓ hA).mpr hent)

/-- Completeness of $ND_{QF}$ with respect to canonical-universe bivalued semantics
(`BivalEntails`). -/
theorem ndqf_of_bivalEntails [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) (hent : BivalEntails Γ A) : NDQF Γ A :=
  ndqf_of_sixValEntails hΓ hA ((sixValEntails_iff_bivalEntails hΓ hA).mpr hent)

/-- **Corollary 4.19 (Soundness and completeness for six-valued semantics)**:
`Γ ⊢_{QF} A ↔ Γ ⊨_{QF}^6 A` for sentences `Γ ∪ {A} ⊆ Sent(L)` when `L.Constants` is infinite. -/
theorem ndqf_iff_sixValEntails [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) : NDQF Γ A ↔ SixValEntails Γ A :=
  ⟨NDQF.sixValEntails, ndqf_of_sixValEntails hΓ hA⟩

/-- **Corollary 4.19 (Soundness and completeness for bivalued semantics)**:
`Γ ⊢_{QF} A ↔ Γ ⊨_{QF}^2 A` for sentences `Γ ∪ {A} ⊆ Sent(L)` when `L.Constants` is infinite. -/
theorem ndqf_iff_bivalEntails [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) : NDQF Γ A ↔ BivalEntails Γ A :=
  ⟨fun h ↦ h.bivalEntails hΓ, ndqf_of_bivalEntails hΓ hA⟩

/-- **Corollary 4.19 (Three-way equivalence)**: `NDQF Γ A`, `SixValEntails Γ A`, and
`BivalEntails Γ A` are equivalent for sentences `Γ ∪ {A} ⊆ Sent(L)` when `L.Constants` is
infinite. -/
theorem ndqf_sixValEntails_bivalEntails_tfae [Infinite L.Constants]
    {Γ : Set (QFormula L)} {A : QFormula L} (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) :
    List.TFAE [NDQF Γ A, SixValEntails Γ A, BivalEntails Γ A] := by
  have h12 : NDQF Γ A ↔ SixValEntails Γ A := ndqf_iff_sixValEntails hΓ hA
  have h23 : SixValEntails Γ A ↔ BivalEntails Γ A := sixValEntails_iff_bivalEntails hΓ hA
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;>
    first | exact Iff.rfl | exact h12 | exact h12.symm | exact h23 | exact h23.symm |
      exact h12.trans h23 | exact (h12.trans h23).symm

end CanonicalCompleteness
end
end Papers.arxiv_2604_18526
