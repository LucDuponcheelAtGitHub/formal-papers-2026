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

public import Papers.arxiv_2604_18526.FirstOrderCut
import Mathlib.Data.Set.Finite.Lattice

/-!
# Conservative Extension of $ND_{QF}$ under Constant Expansions

This module establishes the syntactic conservative extension property for `NDQF`: when
`L.Constants` is infinite, adjoining any type `W` of fresh constants via `L.lhomWithConstants W`
proves no new `L`-sentences from premises `Γ ⊆ Form(L)`.

## Main declarations

- `liftConstsHom`: language homomorphism `L[[W]] →ᴸ L` collapsing added constants `W` along a
  map `f : W → L.Constants`.
- `ndqf_of_mapLang_lhomWithConstants`: conservative extension of `NDQF` under
  `L.lhomWithConstants W`.

## Source correspondence

`QLETF+.tex`:
- **Section 4.4** (lines 2814–3029): syntactic constant-replacement invariance underlying
  **Lemma 4.16**.
-/

universe u v w

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section ConservativeExtension
variable {L : Language.{u, v}}

/-- Language homomorphism `L[[W]] →ᴸ L` mapping original symbols identically and interpreting each
added constant `w : W` as `f w : L.Constants`. -/
@[expose] def liftConstsHom {W : Type w} (f : W → L.Constants) : L[[W]] →ᴸ L where
  onFunction {n} g := match n, g with
    | 0, .inl c => c
    | 0, .inr w => f w
    | _ + 1, .inl g₀ => g₀
    | _ + 1, .inr e => PEmpty.elim e
  onRelation {_} R := match R with | .inl R₀ => R₀ | .inr e => Empty.elim e

@[simp] theorem liftConstsHom_onFunction_inl {W : Type w} (f : W → L.Constants) (c : L.Constants) :
    (liftConstsHom f).onFunction (Sum.inl c : (L[[W]]).Constants) = c := rfl

@[simp] theorem liftConstsHom_onFunction_inr {W : Type w} (f : W → L.Constants) (w : W) :
    (liftConstsHom f).onFunction (Sum.inr w : (L[[W]]).Constants) = f w := rfl

@[simp] theorem liftConstsHom_onFunction_con {W : Type w} (f : W → L.Constants) (w : W) :
    (liftConstsHom f).onFunction (L.con w) = f w := rfl

@[simp] theorem liftConstsHom_comp_lhomWithConstants {W : Type w} (f : W → L.Constants) :
    (liftConstsHom f).comp (L.lhomWithConstants W) = Language.LHom.id L := by
  ext n s
  · cases n <;> rfl
  · rfl

private lemma liftConstsHom_injOn {W : Type w} {S : Set (L[[W]]).Constants} {f : W → L.Constants}
    (hinj : Set.InjOn f (Sum.inr ⁻¹' S)) (hdisj : ∀ w ∈ Sum.inr ⁻¹' S, f w ∉ Sum.inl ⁻¹' S) :
    Set.InjOn (@(liftConstsHom f).onFunction 0) S := by
  intro x h₁ y h₂ heq
  rcases x with c₁ | w₁ <;> rcases y with c₂ | w₂
  · change c₁ = c₂ at heq; subst heq; rfl
  · change c₁ = f w₂ at heq; exact absurd (heq ▸ h₁) (hdisj w₂ h₂)
  · change f w₁ = c₂ at heq; exact absurd (heq.symm ▸ h₂) (hdisj w₁ h₁)
  · change f w₁ = f w₂ at heq; exact congrArg Sum.inr (hinj h₁ h₂ heq)

private lemma exists_injOn_disj [Infinite L.Constants] {W : Type w} {TW : Set W}
    (hTW : TW.Finite) {TL : Set L.Constants} (hTL : TL.Finite) :
    ∃ f : W → L.Constants, Set.InjOn f TW ∧ ∀ w ∈ TW, f w ∉ TL := by
  classical
  refine Set.Finite.induction_on (motive := fun S _ ↦
    ∃ f : W → L.Constants, Set.InjOn f S ∧ ∀ w ∈ S, f w ∉ TL) TW hTW
    ⟨fun _ ↦ Classical.arbitrary L.Constants, by simp, by simp⟩ fun {w s} hw hs ih ↦ ?_
  rcases ih with ⟨f₀, hinj, hdisj⟩
  obtain ⟨c₀, hc₀⟩ := (hTL.union (hs.image f₀)).infinite_compl.nonempty
  refine ⟨fun u ↦ if u = w then c₀ else f₀ u, fun u hu v hv heq ↦ ?_, fun u hu ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hu with rfl | hus <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hvs
    · rfl
    · have hne : v ≠ u := fun e ↦ hw (e ▸ hvs)
      simp only [ite_true, hne, ite_false] at heq; exact absurd (.inr ⟨v, hvs, heq.symm⟩) hc₀
    · have hne : u ≠ v := fun e ↦ hw (e ▸ hus)
      simp only [hne, ite_false, ite_true] at heq; exact absurd (.inr ⟨u, hus, heq⟩) hc₀
    · have huw : u ≠ w := fun e ↦ hw (e ▸ hus); have hvw : v ≠ w := fun e ↦ hw (e ▸ hvs)
      simp only [huw, hvw, ite_false] at heq; exact hinj hus hvs heq
  · rcases Set.mem_insert_iff.mp hu with rfl | hus
    · simp only [ite_true]; exact fun hm ↦ hc₀ (.inl hm)
    · have huw : u ≠ w := fun e ↦ hw (e ▸ hus)
      simp only [huw, ite_false]; exact hdisj u hus

private abbrev LiftInv {W : Type w} (Δ : Set (QFormula (L[[W]])))
    (B : QFormula (L[[W]])) : Prop :=
  ∃ (TL : Set L.Constants) (TW : Set W), TL.Finite ∧ TW.Finite ∧
    ∀ f : W → L.Constants, Set.InjOn f TW → (∀ w ∈ TW, f w ∉ TL) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (B.mapLang (liftConstsHom f))

private lemma ce_u {W : Type w} {Δ : Set (QFormula (L[[W]]))} {A B : QFormula (L[[W]])}
    (ih : LiftInv Δ A)
    (rule : ∀ {f : W → L.Constants},
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (A.mapLang (liftConstsHom f)) →
        NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (B.mapLang (liftConstsHom f))) :
    LiftInv Δ B :=
  let ⟨TL, TW, hL, hW, h⟩ := ih; ⟨TL, TW, hL, hW, fun f hi hd ↦ rule (h f hi hd)⟩

private lemma ce_b {W : Type w} {Δ : Set (QFormula (L[[W]]))} {A B C : QFormula (L[[W]])}
    (ih1 : LiftInv Δ A) (ih2 : LiftInv Δ B)
    (rule : ∀ {f : W → L.Constants},
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (A.mapLang (liftConstsHom f)) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (B.mapLang (liftConstsHom f)) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (C.mapLang (liftConstsHom f))) :
    LiftInv Δ C := by
  rcases ih1 with ⟨L₁, W₁, fL1, fW1, h1⟩; rcases ih2 with ⟨L₂, W₂, fL2, fW2, h2⟩
  exact ⟨L₁ ∪ L₂, W₁ ∪ W₂, fL1.union fL2, fW1.union fW2, fun f hi hd ↦
    rule (h1 f (hi.mono Set.subset_union_left) fun w hw hL ↦ hd w (.inl hw) (.inl hL))
      (h2 f (hi.mono Set.subset_union_right) fun w hw hL ↦ hd w (.inr hw) (.inr hL))⟩

private lemma ce_e {W : Type w} {Δ : Set (QFormula (L[[W]]))} {M X Y C : QFormula (L[[W]])}
    (ih1 : LiftInv Δ M) (ih2 : LiftInv (insert X Δ) C) (ih3 : LiftInv (insert Y Δ) C)
    (rule : ∀ {f : W → L.Constants},
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (M.mapLang (liftConstsHom f)) →
      NDQF (insert (X.mapLang (liftConstsHom f)) (QFormula.mapLang (liftConstsHom f) '' Δ))
        (C.mapLang (liftConstsHom f)) →
      NDQF (insert (Y.mapLang (liftConstsHom f)) (QFormula.mapLang (liftConstsHom f) '' Δ))
        (C.mapLang (liftConstsHom f)) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (C.mapLang (liftConstsHom f))) :
    LiftInv Δ C := by
  rcases ih1 with ⟨L₁, W₁, fL1, fW1, h1⟩; rcases ih2 with ⟨L₂, W₂, fL2, fW2, h2⟩
  rcases ih3 with ⟨L₃, W₃, fL3, fW3, h3⟩
  refine ⟨L₁ ∪ L₂ ∪ L₃, W₁ ∪ W₂ ∪ W₃, (fL1.union fL2).union fL3, (fW1.union fW2).union fW3,
    fun f hi hd ↦ ?_⟩
  have h1' := h1 f (hi.mono (Set.subset_union_left.trans Set.subset_union_left))
    fun w hw hL ↦ hd w (.inl (.inl hw)) (.inl (.inl hL))
  have h2' := h2 f (hi.mono (Set.subset_union_right.trans Set.subset_union_left))
    fun w hw hL ↦ hd w (.inl (.inr hw)) (.inl (.inr hL))
  have h3' := h3 f (hi.mono Set.subset_union_right) fun w hw hL ↦ hd w (.inr hw) (.inr hL)
  rw [Set.image_insert_eq] at h2' h3'; exact rule h1' h2' h3'

private lemma ce_qintro {W : Type w} {Δ : Set (QFormula (L[[W]]))} (hΔ : Δ.Finite)
    {A P R : QFormula (L[[W]])} {c : (L[[W]]).Constants}
    (hcA : c ∉ A.consts) (hcΔ : ∀ G ∈ Δ, c ∉ G.consts) (ih : LiftInv Δ P)
    (rule : ∀ {f : W → L.Constants},
      (liftConstsHom f).onFunction c ∉ (A.mapLang (liftConstsHom f)).consts →
      (∀ G ∈ QFormula.mapLang (liftConstsHom f) '' Δ, (liftConstsHom f).onFunction c ∉ G.consts) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (P.mapLang (liftConstsHom f)) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (R.mapLang (liftConstsHom f))) :
    LiftInv Δ R := by
  rcases ih with ⟨TL0, TW0, fL0, fW0, h0⟩
  let S : Set (L[[W]]).Constants := insert c (A.consts ∪ ⋃ G ∈ Δ, G.consts)
  have hS : S.Finite := (A.consts_finite.union (hΔ.biUnion fun G _ ↦ G.consts_finite)).insert c
  refine ⟨TL0 ∪ Sum.inl ⁻¹' S, TW0 ∪ Sum.inr ⁻¹' S,
    fL0.union (hS.preimage Sum.inl_injective.injOn),
    fW0.union (hS.preimage Sum.inr_injective.injOn), fun f hi hd ↦ ?_⟩
  have hinjS : Set.InjOn (@(liftConstsHom f).onFunction 0) S :=
    liftConstsHom_injOn (hi.mono Set.subset_union_right) fun w hw hL ↦ hd w (.inr hw) (.inr hL)
  refine rule ?_ ?_ (h0 f (hi.mono Set.subset_union_left) fun w hw hL ↦ hd w (.inl hw) (.inl hL))
  · rw [QFormula.consts_mapLang]; rintro ⟨d, hdA, hdc⟩
    exact hcA ((hinjS (.inr (.inl hdA)) (.inl rfl) hdc) ▸ hdA)
  · rintro _ ⟨G, hG, rfl⟩ hcG; rw [QFormula.consts_mapLang] at hcG
    rcases hcG with ⟨d, hdG, hdc⟩
    exact hcΔ G hG ((hinjS (.inr (.inr (Set.mem_biUnion hG hdG))) (.inl rfl) hdc) ▸ hdG)

private lemma ce_qelim {W : Type w} {Δ : Set (QFormula (L[[W]]))} (hΔ : Δ.Finite)
    {A C M X R : QFormula (L[[W]])} {c : (L[[W]]).Constants}
    (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΔ : ∀ G ∈ Δ, c ∉ G.consts)
    (ih1 : LiftInv Δ M) (ih2 : LiftInv (insert X Δ) R)
    (rule : ∀ {f : W → L.Constants},
      (liftConstsHom f).onFunction c ∉ (A.mapLang (liftConstsHom f)).consts →
      (liftConstsHom f).onFunction c ∉ (C.mapLang (liftConstsHom f)).consts →
      (∀ G ∈ QFormula.mapLang (liftConstsHom f) '' Δ, (liftConstsHom f).onFunction c ∉ G.consts) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (M.mapLang (liftConstsHom f)) →
      NDQF (insert (X.mapLang (liftConstsHom f)) (QFormula.mapLang (liftConstsHom f) '' Δ))
        (R.mapLang (liftConstsHom f)) →
      NDQF (QFormula.mapLang (liftConstsHom f) '' Δ) (R.mapLang (liftConstsHom f))) :
    LiftInv Δ R := by
  rcases ih1 with ⟨L₁, W₁, fL1, fW1, h1⟩; rcases ih2 with ⟨L₂, W₂, fL2, fW2, h2⟩
  let S : Set (L[[W]]).Constants := insert c (A.consts ∪ C.consts ∪ ⋃ G ∈ Δ, G.consts)
  have hS : S.Finite :=
    ((A.consts_finite.union C.consts_finite).union (hΔ.biUnion fun G _ ↦ G.consts_finite)).insert c
  refine ⟨L₁ ∪ L₂ ∪ Sum.inl ⁻¹' S, W₁ ∪ W₂ ∪ Sum.inr ⁻¹' S,
    (fL1.union fL2).union (hS.preimage Sum.inl_injective.injOn),
    (fW1.union fW2).union (hS.preimage Sum.inr_injective.injOn), fun f hi hd ↦ ?_⟩
  have hinjS : Set.InjOn (@(liftConstsHom f).onFunction 0) S :=
    liftConstsHom_injOn (hi.mono Set.subset_union_right) fun w hw hL ↦ hd w (.inr hw) (.inr hL)
  have h1' := h1 f (hi.mono (Set.subset_union_left.trans Set.subset_union_left))
    fun w hw hL ↦ hd w (.inl (.inl hw)) (.inl (.inl hL))
  have h2' := h2 f (hi.mono (Set.subset_union_right.trans Set.subset_union_left))
    fun w hw hL ↦ hd w (.inl (.inr hw)) (.inl (.inr hL))
  rw [Set.image_insert_eq] at h2'; refine rule ?_ ?_ ?_ h1' h2'
  · rw [QFormula.consts_mapLang]; rintro ⟨d, hdA, hdc⟩
    exact hcA ((hinjS (.inr (.inl (.inl hdA))) (.inl rfl) hdc) ▸ hdA)
  · rw [QFormula.consts_mapLang]; rintro ⟨d, hdC, hdc⟩
    exact hcC ((hinjS (.inr (.inl (.inr hdC))) (.inl rfl) hdc) ▸ hdC)
  · rintro _ ⟨G, hG, rfl⟩ hcG; rw [QFormula.consts_mapLang] at hcG
    rcases hcG with ⟨d, hdG, hdc⟩
    exact hcΔ G hG ((hinjS (.inr (.inr (Set.mem_biUnion hG hdG))) (.inl rfl) hdc) ▸ hdG)

private lemma ndqf_finite_liftConstsHom {W : Type w} {Δ : Set (QFormula (L[[W]]))}
    {B : QFormula (L[[W]])} (h : NDQF Δ B) : Δ.Finite → LiftInv Δ B := by
  induction h with
  | ax hm hs =>
    exact fun _ ↦ ⟨∅, ∅, Set.finite_empty, Set.finite_empty, fun _ _ _ ↦
      .ax (Set.mem_image_of_mem _ hm) ((QFormula.isSent_mapLang _ _).mpr hs)⟩
  | weak hsub _ ih =>
    intro hΔ; rcases ih (hΔ.subset hsub) with ⟨TL, TW, fL, fW, h⟩
    exact ⟨TL, TW, fL, fW, fun f hi hd ↦ (h f hi hd).weak (Set.image_mono hsub)⟩
  | andIntro _ _ i1 i2 => exact fun hΔ ↦ ce_b (i1 hΔ) (i2 hΔ) .andIntro
  | andElimLeft _ i => exact fun hΔ ↦ ce_u (i hΔ) .andElimLeft
  | andElimRight _ i => exact fun hΔ ↦ ce_u (i hΔ) .andElimRight
  | orIntroLeft hsB _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.orIntroLeft ((QFormula.isSent_mapLang _ _).mpr hsB))
  | orIntroRight hsA _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.orIntroRight ((QFormula.isSent_mapLang _ _).mpr hsA))
  | orElim _ _ _ i1 i2 i3 =>
    exact fun hΔ ↦ ce_e (i1 hΔ) (i2 (hΔ.insert _)) (i3 (hΔ.insert _)) .orElim
  | negAndIntroLeft hsB _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.negAndIntroLeft ((QFormula.isSent_mapLang _ _).mpr hsB))
  | negAndIntroRight hsA _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.negAndIntroRight ((QFormula.isSent_mapLang _ _).mpr hsA))
  | negAndElim _ _ _ i1 i2 i3 =>
    exact fun hΔ ↦ ce_e (i1 hΔ) (i2 (hΔ.insert _)) (i3 (hΔ.insert _)) .negAndElim
  | negOrIntro _ _ i1 i2 => exact fun hΔ ↦ ce_b (i1 hΔ) (i2 hΔ) .negOrIntro
  | negOrElimLeft _ i => exact fun hΔ ↦ ce_u (i hΔ) .negOrElimLeft
  | negOrElimRight _ i => exact fun hΔ ↦ ce_u (i hΔ) .negOrElimRight
  | dnIntro _ i => exact fun hΔ ↦ ce_u (i hΔ) .dnIntro
  | dnElim _ i => exact fun hΔ ↦ ce_u (i hΔ) .dnElim
  | expCon hsB _ _ _ i1 i2 i3 =>
    intro hΔ
    rcases i1 hΔ with ⟨L₁, W₁, fL1, fW1, h1⟩; rcases i2 hΔ with ⟨L₂, W₂, fL2, fW2, h2⟩
    rcases i3 hΔ with ⟨L₃, W₃, fL3, fW3, h3⟩
    refine ⟨L₁ ∪ L₂ ∪ L₃, W₁ ∪ W₂ ∪ W₃, (fL1.union fL2).union fL3, (fW1.union fW2).union fW3,
      fun f hi hd ↦ .expCon ((QFormula.isSent_mapLang _ _).mpr hsB)
        (h1 f (hi.mono (Set.subset_union_left.trans Set.subset_union_left))
          fun w hw hL ↦ hd w (.inl (.inl hw)) (.inl (.inl hL)))
        (h2 f (hi.mono (Set.subset_union_right.trans Set.subset_union_left))
          fun w hw hL ↦ hd w (.inl (.inr hw)) (.inl (.inr hL)))
        (h3 f (hi.mono Set.subset_union_right) fun w hw hL ↦ hd w (.inr hw) (.inr hL))⟩
  | pemCon _ i => exact fun hΔ ↦ ce_u (i hΔ) .pemCon
  | conConIntro hsA =>
    exact fun _ ↦ ⟨∅, ∅, Set.finite_empty, Set.finite_empty, fun _ _ _ ↦
      .conConIntro ((QFormula.isSent_mapLang _ _).mpr hsA)⟩
  | conNegIntro _ i => exact fun hΔ ↦ ce_u (i hΔ) .conNegIntro
  | conNegElim _ i => exact fun hΔ ↦ ce_u (i hΔ) .conNegElim
  | andPosIntro _ _ i1 i2 => exact fun hΔ ↦ ce_b (i1 hΔ) (i2 hΔ) .andPosIntro
  | andNegIntroLeft hsB _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.andNegIntroLeft ((QFormula.isSent_mapLang _ _).mpr hsB))
  | andNegIntroRight hsA _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.andNegIntroRight ((QFormula.isSent_mapLang _ _).mpr hsA))
  | orPosIntroLeft hsB _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.orPosIntroLeft ((QFormula.isSent_mapLang _ _).mpr hsB))
  | orPosIntroRight hsA _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.orPosIntroRight ((QFormula.isSent_mapLang _ _).mpr hsA))
  | orNegIntro _ _ i1 i2 => exact fun hΔ ↦ ce_b (i1 hΔ) (i2 hΔ) .orNegIntro
  | andPosElimLeft _ i => exact fun hΔ ↦ ce_u (i hΔ) .andPosElimLeft
  | andPosElimRight _ i => exact fun hΔ ↦ ce_u (i hΔ) .andPosElimRight
  | andNegElim _ _ _ i1 i2 i3 =>
    exact fun hΔ ↦ ce_e (i1 hΔ) (i2 (hΔ.insert _)) (i3 (hΔ.insert _)) .andNegElim
  | orPosElim _ _ _ i1 i2 i3 =>
    exact fun hΔ ↦ ce_e (i1 hΔ) (i2 (hΔ.insert _)) (i3 (hΔ.insert _)) .orPosElim
  | orNegElimLeft _ i => exact fun hΔ ↦ ce_u (i hΔ) .orNegElimLeft
  | orNegElimRight _ i => exact fun hΔ ↦ ce_u (i hΔ) .orNegElimRight
  | allIntro hs hcA hcΔ _ i =>
    exact fun hΔ ↦ ce_qintro hΔ hcA hcΔ (i hΔ) fun hcA' hcΔ' hp ↦
      .allIntro ((QFormula.isSent_mapLang _ _).mpr hs) hcA' hcΔ'
        (QFormula.substConst_mapLang _ _ _ _ ▸ hp)
  | allElim c _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦
      QFormula.substConst_mapLang _ _ _ _ ▸ .allElim ((liftConstsHom f).onFunction c) h
  | exIntro c hs _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦
      .exIntro ((liftConstsHom f).onFunction c) ((QFormula.isSent_mapLang _ _).mpr hs)
        (QFormula.substConst_mapLang _ _ _ _ ▸ h)
  | exElim hcA hcC hcΔ _ _ i1 i2 =>
    exact fun hΔ ↦ ce_qelim hΔ hcA hcC hcΔ (i1 hΔ) (i2 (hΔ.insert _))
      fun hcA' hcC' hcΔ' h1 h2 ↦ .exElim hcA' hcC' hcΔ' h1
        (QFormula.substConst_mapLang _ _ _ _ ▸ h2)
  | negAllIntro c hs _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦
      .negAllIntro ((liftConstsHom f).onFunction c) ((QFormula.isSent_mapLang _ _).mpr hs)
        (by simpa [QFormula.substConst_mapLang] using h)
  | negAllElim hcA hcC hcΔ _ _ i1 i2 =>
    exact fun hΔ ↦ ce_qelim hΔ hcA hcC hcΔ (i1 hΔ) (i2 (hΔ.insert _))
      fun hcA' hcC' hcΔ' h1 h2 ↦
        .negAllElim hcA' hcC' hcΔ' h1 (by simpa [QFormula.substConst_mapLang] using h2)
  | negExIntro hs hcA hcΔ _ i =>
    exact fun hΔ ↦ ce_qintro hΔ hcA hcΔ (i hΔ) fun hcA' hcΔ' hp ↦
      .negExIntro ((QFormula.isSent_mapLang _ _).mpr hs) hcA' hcΔ'
        (by simpa [QFormula.substConst_mapLang] using hp)
  | negExElim c _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦ by
      simpa [QFormula.substConst_mapLang] using .negExElim ((liftConstsHom f).onFunction c) h
  | cd hsB _ i => exact fun hΔ ↦ ce_u (i hΔ) (.cd ((QFormula.isSent_mapLang _ _).mpr hsB))
  | allPosRelIntro hs hcA hcΔ _ i =>
    exact fun hΔ ↦ ce_qintro hΔ hcA hcΔ (i hΔ) fun hcA' hcΔ' hp ↦
      .allPosRelIntro ((QFormula.isSent_mapLang _ _).mpr hs) hcA' hcΔ'
        (by simpa [QFormula.substConst_mapLang] using hp)
  | allPosRelElim c _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦ by
      simpa [QFormula.substConst_mapLang] using .allPosRelElim ((liftConstsHom f).onFunction c) h
  | exPosRelIntro c hs _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦
      .exPosRelIntro ((liftConstsHom f).onFunction c) ((QFormula.isSent_mapLang _ _).mpr hs)
        (by simpa [QFormula.substConst_mapLang] using h)
  | exPosRelElim hcA hcC hcΔ _ _ i1 i2 =>
    exact fun hΔ ↦ ce_qelim hΔ hcA hcC hcΔ (i1 hΔ) (i2 (hΔ.insert _))
      fun hcA' hcC' hcΔ' h1 h2 ↦
        .exPosRelElim hcA' hcC' hcΔ' h1 (by simpa [QFormula.substConst_mapLang] using h2)
  | allNegRelIntro c hs _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦
      .allNegRelIntro ((liftConstsHom f).onFunction c) ((QFormula.isSent_mapLang _ _).mpr hs)
        (by simpa [QFormula.substConst_mapLang] using h)
  | allNegRelElim hcA hcC hcΔ _ _ i1 i2 =>
    exact fun hΔ ↦ ce_qelim hΔ hcA hcC hcΔ (i1 hΔ) (i2 (hΔ.insert _))
      fun hcA' hcC' hcΔ' h1 h2 ↦
        .allNegRelElim hcA' hcC' hcΔ' h1 (by simpa [QFormula.substConst_mapLang] using h2)
  | exNegRelIntro hs hcA hcΔ _ i =>
    exact fun hΔ ↦ ce_qintro hΔ hcA hcΔ (i hΔ) fun hcA' hcΔ' hp ↦
      .exNegRelIntro ((QFormula.isSent_mapLang _ _).mpr hs) hcA' hcΔ'
        (by simpa [QFormula.substConst_mapLang] using hp)
  | exNegRelElim c _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) fun {f} h ↦ by
      simpa [QFormula.substConst_mapLang] using .exNegRelElim ((liftConstsHom f).onFunction c) h
  | cdPosRel hsB _ i =>
    exact fun hΔ ↦ ce_u (i hΔ) (.cdPosRel ((QFormula.isSent_mapLang _ _).mpr hsB))

/-- Conservative extension for `NDQF` along constant additions `L.lhomWithConstants W`: whenever
`L.Constants` is infinite, adding new constants `W` does not prove any new `L`-sentence from `Γ`. -/
theorem ndqf_of_mapLang_lhomWithConstants [Infinite L.Constants] {W : Type w}
    {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF (QFormula.mapLang (L.lhomWithConstants W) '' Γ)
      (A.mapLang (L.lhomWithConstants W))) : NDQF Γ A := by
  rcases NDQF.iff_exists_finite_subset.mp h with ⟨Δ, hsub, hfin, hΔ⟩
  rcases ndqf_finite_liftConstsHom hΔ hfin with ⟨TL, TW, fL, fW, hmap⟩
  obtain ⟨f, hinj, hdisj⟩ := exists_injOn_disj (L := L) fW fL
  have hres := hmap f hinj hdisj
  rw [QFormula.mapLang_comp, liftConstsHom_comp_lhomWithConstants, QFormula.mapLang_id] at hres
  refine hres.weak ?_
  rintro _ ⟨B, hBΔ, rfl⟩
  rcases hsub hBΔ with ⟨G, hG, rfl⟩
  rwa [QFormula.mapLang_comp, liftConstsHom_comp_lhomWithConstants, QFormula.mapLang_id]

end ConservativeExtension
end
end Papers.arxiv_2604_18526
