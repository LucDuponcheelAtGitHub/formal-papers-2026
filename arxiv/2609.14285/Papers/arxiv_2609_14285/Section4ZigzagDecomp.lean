module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Simon Pacaud Lemay, "Characterizing
   (Co)Free Dagger Categories", arXiv:2609.14285, https://arxiv.org/abs/2609.14285. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14285.FreeDefs
public import Papers.arxiv_2609_14285.Section4FreeZigzag

/-!
# Section 4.2: ZigZag Decomposition Characterization of Free Dagger Categories

This module formalizes Section 4.2 ("ZigZag Decomposition",
`main.tex` lines 933–1132) of Pacaud Lemay (*Characterizing
(Co)Free Dagger Categories*, `arXiv:2609.14285`), developing the elementary calculus of zigs, zags,
true zigs, and true zags, the dual zag-zig structure `ZigzagStructure.zag`, the equivalence between
zigzag dagger categories and free dagger categories, and the explicit decomposition formula for free
extensions along `inclZig D`.

## Main declarations

- `Papers.arxiv_2609_14285.zig_iff_isZag_dagger`,
  `Papers.arxiv_2609_14285.isZag_iff_zig_dagger`,
  `Papers.arxiv_2609_14285.isTrueZig_iff`, `Papers.arxiv_2609_14285.isTrueZag_iff`:
  adjoint characterizations of zigs, zags, true zigs, and true zags.
- `Papers.arxiv_2609_14285.zig_and_isZag_id`,
  `Papers.arxiv_2609_14285.not_isTrueZig_and_not_isTrueZag_id`,
  `Papers.arxiv_2609_14285.decomp_id`, `Papers.arxiv_2609_14285.zig_iff_decomp_eq`,
  `Papers.arxiv_2609_14285.isZag_iff_decomp_eq`,
  `Papers.arxiv_2609_14285.zig_and_isZag_iff_isIdHom`,
  `Papers.arxiv_2609_14285.isTrueZig_iff_not_isIdHom`,
  `Papers.arxiv_2609_14285.isTrueZag_iff_not_isIdHom`: identity and decomposition
  characterizations of zigs and zags.
- `Papers.arxiv_2609_14285.ZigzagStructure.zag`: dual zigzag structure whose zigs are the zags
  of a zigzag dagger category.
- `Papers.arxiv_2609_14285.strictDaggerIsoZigzagDaggerZigCat`,
  `Papers.arxiv_2609_14285.isFreeOver_inclZig`, `Papers.arxiv_2609_14285.AltZigzag.evalZig`,
  `Papers.arxiv_2609_14285.freeExtend_inclZig_obj`,
  `Papers.arxiv_2609_14285.freeExtend_inclZig_map`: freeness of a zigzag dagger category over
  its wide subcategory of zigs and explicit universal extension formula.
- `Papers.arxiv_2609_14285.zigzagStructureOfIsFreeOver`,
  `Papers.arxiv_2609_14285.zigzagStructureOfIsFreeOver_zigzagDaggerIncl`,
  `Papers.arxiv_2609_14285.isFree_iff_nonempty_zigzagStructure`,
  `Papers.arxiv_2609_14285.zigzagStructureOfIsFreeOver_inclZig`,
  `Papers.arxiv_2609_14285.zigCatStrictCatIsoImageCategory`,
  `Papers.arxiv_2609_14285.zigCatStrictCatIsoBase`: zigzag structure on any free dagger category,
  equivalence `IsFree D ↔ Nonempty (ZigzagStructure D)`, and inverse/isomorphism properties.

## Source correspondence

Formalizes Section 4.2 (`\label{sec:zigzag-decomp}`, `main.tex:933–1132`) of Pacaud Lemay,
*Characterizing (Co)Free Dagger Categories*, `arXiv:2609.14285`:
- `\label{lemma:zigzagiff}` (`main.tex:972–981`): `zig_iff_isZag_dagger`, `isZag_iff_zig_dagger`,
  `isTrueZig_iff`, `isTrueZag_iff`.
- `\label{lemma:zigzagid}` (`main.tex:985–993`): `zig_and_isZag_id`,
  `not_isTrueZig_and_not_isTrueZag_id`, `decomp_id`.
- `\label{lemma:zigzag-zigzag-decomp}` (`main.tex:997–1004`): `zig_iff_decomp_eq`,
  `isZag_iff_decomp_eq`.
- `\label{lemma:bothzigzag}` (`main.tex:1008–1015`): `zig_and_isZag_iff_isIdHom`,
  `zig_and_isZag_endo_iff`, `isTrueZig_iff_not_isIdHom`, `isTrueZag_iff_not_isIdHom`,
  `isTrueZig_endo_iff`, `isTrueZag_endo_iff`.
- Dual zag structure lemma (`main.tex:1029–1040`): `ZigzagStructure.zag`.
- `\label{prop:zigzag-to-free}` (`main.tex:1044–1066`): `strictDaggerIsoZigzagDaggerZigCat`,
  `isFreeOver_inclZig`.
- `\label{cor:free-explicit}` (`main.tex:1070–1084`): `AltZigzag.evalZig`,
  `freeExtend_inclZig_obj`, `freeExtend_inclZig_map`.
- `\label{prop:free-to-zigzag}` (`main.tex:1088–1109`) & Corollary (`main.tex:1111–1114`):
  `zigzagStructureOfIsFreeOver`, `zigzagStructure_ext`,
  `zigzagStructureOfIsFreeOver_zigzagDaggerIncl`.
- `\label{thm:free=zigzag}` (`main.tex:1118–1119`): `isFree_iff_nonempty_zigzagStructure`.
- Inverse propositions (`main.tex:1123–1131`): `zigzagStructureOfIsFreeOver_inclZig`,
  `zigCatStrictCatIsoImageCategory`, `zigCatStrictCatIsoBase`.

## Formalization Notes

- In `main.tex:1076` (Corollary `\label{cor:free-explicit}`), the displayed formula writes
  `\mathcal{F}({}_i\mathcal{Z}[f])^\dagger` without the inner dagger on `{}_i\mathcal{Z}[f]`,
  even though `{}_i\mathcal{Z}[f]` is a zag and only `{}_i\mathcal{Z}[f]^\dagger` lies in
  `\mathbb{D}_{\mathsf{Zig}}` (as written correctly in the proof at `main.tex:1081`).
  `AltZigzag.evalZig` and `freeExtend_inclZig_map` formalize the intended formula
  `\mathcal{F}({}_i\mathcal{Z}[f]^\dagger)^\dagger`.
- Minor typographical citation/order slips in proofs (`main.tex:1003` writes `(f, \mathsf{id}_B)`
  in place of `(\mathsf{id}_B, f)`; `main.tex:1063` omits `\dagger` on `{}_i f^\dagger`;
  `main.tex:1100,1106` cite `Cor \ref{cor:cofree-iso.1}` instead of `Cor \ref{cor:free-iso.1}`;
  `main.tex:1130` cites `Lemma \ref{lemma:N-faithful}` instead of `Cor \ref{cor:N-faithful}`).
  Note also that in the 4-case `Zag` decomposition proof (`main.tex:1034`), the single-pair
  identity case `n = 1` (`\mathcal{Z}[f] = (\mathsf{id}_A, \mathsf{id}_A)`) cannot drop both
  factors to form an empty list and is instead represented by `(\mathsf{id}_A, \mathsf{id}_A)`.
-/

public section

namespace Papers.arxiv_2609_14285

open CategoryTheory
open scoped CategoryTheory.DaggerCategory

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Elementary Properties of Zigs, Zags, and Decompositions -/

section BasicZigzagLemmas

variable {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]

/-- A morphism `f` is a zig if and only if `f†` is a zag. -/
theorem zig_iff_isZag_dagger {A B : D} (f : A ⟶ B) :
    ZigzagStructure.zig f ↔ ZigzagStructure.IsZag (f†) := by
  rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]

/-- A morphism `f` is a zag if and only if `f†` is a zig. -/
theorem isZag_iff_zig_dagger {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsZag f ↔ ZigzagStructure.zig (f†) :=
  ZigzagStructure.isZag_iff

/-- A morphism `f` is a true zig if and only if `f` is a zig and `f†` is not a zig. -/
theorem isTrueZig_iff {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZig f ↔
      ZigzagStructure.zig f ∧ ¬ ZigzagStructure.zig (f†) :=
  ZigzagStructure.isTrueZig_iff

/-- A morphism `f` is a true zig if and only if `f` is a zig and not a zag. -/
theorem isTrueZig_iff_not_isZag {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZig f ↔
      ZigzagStructure.zig f ∧ ¬ ZigzagStructure.IsZag f := by
  rw [ZigzagStructure.isTrueZig_iff, ZigzagStructure.isZag_iff]

/-- A morphism `f` is a true zag if and only if `f` is a zag and `f†` is not a zag. -/
theorem isTrueZag_iff {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZag f ↔
      ZigzagStructure.IsZag f ∧ ¬ ZigzagStructure.IsZag (f†) := by
  rw [ZigzagStructure.isTrueZag_iff, ZigzagStructure.isZag_iff,
    ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]

/-- A morphism `f` is a true zag if and only if `f` is a zag and not a zig. -/
theorem isTrueZag_iff_not_zig {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZag f ↔
      ZigzagStructure.IsZag f ∧ ¬ ZigzagStructure.zig f := by
  rw [ZigzagStructure.isTrueZag_iff, ZigzagStructure.isZag_iff]

/-- `f†` is a true zig if and only if `f` is a true zag. -/
theorem isTrueZig_dagger_iff {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZig (f†) ↔ ZigzagStructure.IsTrueZag f := by
  rw [ZigzagStructure.isTrueZig_iff, DaggerCategory.dagger_dagger,
    ZigzagStructure.isTrueZag_iff]

/-- `f†` is a true zag if and only if `f` is a true zig. -/
theorem isTrueZag_dagger_iff {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZag (f†) ↔ ZigzagStructure.IsTrueZig f := by
  rw [ZigzagStructure.isTrueZag_iff, DaggerCategory.dagger_dagger,
    ZigzagStructure.isTrueZig_iff]

/-- Every identity morphism `𝟙 A` is a zag. -/
theorem isZag_id (A : D) : ZigzagStructure.IsZag (𝟙 A) := by
  rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_id]
  exact ZigzagStructure.zig_id A

/-- Every identity morphism `𝟙 A` is both a zig and a zag. -/
theorem zig_and_isZag_id (A : D) :
    ZigzagStructure.zig (𝟙 A) ∧ ZigzagStructure.IsZag (𝟙 A) :=
  ⟨ZigzagStructure.zig_id A, isZag_id A⟩

/-- An identity morphism `𝟙 A` is not a true zig. -/
theorem not_isTrueZig_id (A : D) : ¬ ZigzagStructure.IsTrueZig (𝟙 A) := by
  rw [isTrueZig_iff_not_isZag]
  exact fun h ↦ h.2 (isZag_id A)

/-- An identity morphism `𝟙 A` is not a true zag. -/
theorem not_isTrueZag_id (A : D) : ¬ ZigzagStructure.IsTrueZag (𝟙 A) := by
  rw [isTrueZag_iff_not_zig]
  exact fun h ↦ h.2 (ZigzagStructure.zig_id A)

/-- Every identity morphism `𝟙 A` is neither a true zig nor a true zag. -/
theorem not_isTrueZig_and_not_isTrueZag_id (A : D) :
    ¬ ZigzagStructure.IsTrueZig (𝟙 A) ∧ ¬ ZigzagStructure.IsTrueZag (𝟙 A) :=
  ⟨not_isTrueZig_id A, not_isTrueZag_id A⟩

/-- The canonical zigzag decomposition of `𝟙 A` is `AltZigzag.single (𝟙 A) (𝟙 A)`. -/
@[simp] theorem decomp_id (A : D) :
    ZigzagStructure.decomp (𝟙 A) = AltZigzag.single (𝟙 A) (𝟙 A) := by
  refine (ZigzagStructure.decomp_eq_iff ?_).mpr (by simp)
  exact (AltZigzag.isZigzagDecomp_single _ _ _).mpr
    ⟨ZigzagStructure.zig_id A, by simp⟩

/-- A morphism `f : A ⟶ B` is a zig iff its zigzag decomposition is `single f (𝟙 B)`. -/
theorem zig_iff_decomp_eq {A B : D} (f : A ⟶ B) :
    ZigzagStructure.zig f ↔ ZigzagStructure.decomp f = AltZigzag.single f (𝟙 B) := by
  constructor
  · intro hf
    refine (ZigzagStructure.decomp_eq_iff ?_).mpr (by simp)
    exact (AltZigzag.isZigzagDecomp_single _ _ _).mpr ⟨hf, by simp⟩
  · intro h
    have hdec := ZigzagStructure.isZigzagDecomp_decomp f
    rw [h, AltZigzag.isZigzagDecomp_single] at hdec
    exact hdec.1

/-- A morphism `f : A ⟶ B` is a zag iff its zigzag decomposition is `single (𝟙 A) f`. -/
theorem isZag_iff_decomp_eq {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsZag f ↔ ZigzagStructure.decomp f = AltZigzag.single (𝟙 A) f := by
  constructor
  · intro hf
    rw [ZigzagStructure.isZag_iff] at hf
    refine (ZigzagStructure.decomp_eq_iff ?_).mpr (by simp)
    exact (AltZigzag.isZigzagDecomp_single _ _ _).mpr ⟨ZigzagStructure.zig_id A, hf⟩
  · intro h
    have hdec := ZigzagStructure.isZigzagDecomp_decomp f
    rw [h, AltZigzag.isZigzagDecomp_single] at hdec
    rw [ZigzagStructure.isZag_iff]
    exact hdec.2

/-- A morphism `f : A ⟶ B` is both a zig and a zag if and only if `ZigzagDagger.IsIdHom f`
(i.e., `∃ h : A = B, f = eqToHom h`). -/
theorem zig_and_isZag_iff_isIdHom {A B : D} (f : A ⟶ B) :
    ZigzagStructure.zig f ∧ ZigzagStructure.IsZag f ↔ ZigzagDagger.IsIdHom f := by
  constructor
  · rintro ⟨hzig, hzag⟩
    have h1 := (zig_iff_decomp_eq f).mp hzig
    have h2 := (isZag_iff_decomp_eq f).mp hzag
    have heq : AltZigzag.single f (𝟙 B) = AltZigzag.single (𝟙 A) f := h1.symm.trans h2
    obtain ⟨hBA, hf, _⟩ := (AltZigzag.single_eq_single_iff).mp heq
    subst hBA
    cases eq_of_heq hf
    exact ZigzagDagger.isIdHom_id B
  · intro hid
    rw [ZigzagDagger.isIdHom_iff] at hid
    obtain ⟨rfl, rfl⟩ := hid
    simpa only [eqToHom_refl] using zig_and_isZag_id A

/-- An endomorphism `f : A ⟶ A` is both a zig and a zag if and only if `f = 𝟙 A`. -/
theorem zig_and_isZag_endo_iff {A : D} (f : A ⟶ A) :
    ZigzagStructure.zig f ∧ ZigzagStructure.IsZag f ↔ f = 𝟙 A :=
  (zig_and_isZag_iff_isIdHom f).trans ZigzagDagger.isIdHom_iff_eq_id

/-- A morphism `f : A ⟶ B` is a true zig if and only if it is a zig and not an identity
morphism. -/
theorem isTrueZig_iff_not_isIdHom {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZig f ↔ ZigzagStructure.zig f ∧ ¬ ZigzagDagger.IsIdHom f := by
  rw [isTrueZig_iff_not_isZag, ← zig_and_isZag_iff_isIdHom f]
  tauto

/-- A morphism `f : A ⟶ B` is a true zag if and only if it is a zag and not an identity
morphism. -/
theorem isTrueZag_iff_not_isIdHom {A B : D} (f : A ⟶ B) :
    ZigzagStructure.IsTrueZag f ↔ ZigzagStructure.IsZag f ∧ ¬ ZigzagDagger.IsIdHom f := by
  rw [isTrueZag_iff_not_zig, ← zig_and_isZag_iff_isIdHom f]
  tauto

/-- An endomorphism `f : A ⟶ A` is a true zig if and only if it is a zig with `f ≠ 𝟙 A`. -/
theorem isTrueZig_endo_iff {A : D} (f : A ⟶ A) :
    ZigzagStructure.IsTrueZig f ↔ ZigzagStructure.zig f ∧ f ≠ 𝟙 A := by
  rw [isTrueZig_iff_not_isIdHom, ZigzagDagger.isIdHom_iff_eq_id]

/-- An endomorphism `f : A ⟶ A` is a true zag if and only if it is a zag with `f ≠ 𝟙 A`. -/
theorem isTrueZag_endo_iff {A : D} (f : A ⟶ A) :
    ZigzagStructure.IsTrueZag f ↔ ZigzagStructure.IsZag f ∧ f ≠ 𝟙 A := by
  rw [isTrueZag_iff_not_isIdHom, ZigzagDagger.isIdHom_iff_eq_id]

end BasicZigzagLemmas

/-! ### 2. The Dual Zag-Zig Structure -/

section DualZagStructure

private def prependLeftAlt {D : Type u} [Category.{v} D] {X' X Y : D} (u : X' ⟶ X) :
    AltZigzag D X Y → AltZigzag D X' Y
  | .single z w => .single (u ≫ z) w
  | .cons z w rest => .cons (u ≫ z) w rest

private theorem prependLeftAlt_id {D : Type u} [Category.{v} D] {X Y : D}
    (p : AltZigzag D X Y) : prependLeftAlt (𝟙 X) p = p := by
  cases p <;> simp [prependLeftAlt]

private def IsHeadTruePQ {D : Type u} [Category.{v} D] (P Q : MorphismProperty D) :
    ∀ {X Y : D}, AltZigzag D X Y → Prop
  | _, _, .single z _ => P z ∧ ¬ Q z
  | _, _, .cons z _ _ => P z ∧ ¬ Q z

private def IsDecompPQ {D : Type u} [Category.{v} D] (P Q : MorphismProperty D) :
    ∀ {X Y : D}, AltZigzag D X Y → Prop
  | _, _, .single z w => P z ∧ Q w
  | _, _, .cons z w rest =>
      P z ∧ (Q w ∧ ¬ P w) ∧ IsHeadTruePQ P Q rest ∧ IsDecompPQ P Q rest

private noncomputable def shiftTail {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D) {A' Z B : D} (w : A' ⟶ Z) :
    AltZigzag D Z B → AltZigzag D A' B
  | .single z' w' => by
    classical
    exact if Q w' ∧ ¬ P w' then .cons w z' (.single w' (𝟙 B)) else .single w (z' ≫ w')
  | .cons z' w' rest' => .cons w z' (shiftTail P Q w' rest')

private noncomputable def shiftDecomp {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D) : ∀ {A B : D}, AltZigzag D A B → AltZigzag D A B
  | A, B, .single z w => by
    classical
    exact
      if P z ∧ ¬ Q z then
        if Q w ∧ ¬ P w then .cons (𝟙 A) z (.single w (𝟙 B)) else .single (𝟙 A) (z ≫ w)
      else
        if Q w ∧ ¬ P w then .single (z ≫ w) (𝟙 B) else .single (𝟙 A) (z ≫ w)
  | A, _, .cons z w rest => by
    classical
    exact if P z ∧ ¬ Q z then .cons (𝟙 A) z (shiftTail P Q w rest)
      else prependLeftAlt z (shiftTail P Q w rest)

private theorem shiftTail_spec {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D)
    (h_id : ∀ X : D, P (𝟙 X) ∧ Q (𝟙 X))
    (h_both : ∀ {X Y : D} (f : X ⟶ Y), P f ∧ Q f ↔ ZigzagDagger.IsIdHom f)
    {A' Z B : D} (w : A' ⟶ Z) (hw : Q w ∧ ¬ P w) {rest : AltZigzag D Z B}
    (hhead : IsHeadTruePQ P Q rest) (hdec : IsDecompPQ P Q rest) :
    IsHeadTruePQ Q P (shiftTail P Q w rest) ∧
      IsDecompPQ Q P (shiftTail P Q w rest) ∧
      (shiftTail P Q w rest).compVal = w ≫ rest.compVal := by
  classical
  induction rest generalizing A' with
  | @single _ M' Y' z' w' =>
    rcases hhead with ⟨hz'P, hz'nQ⟩
    rcases hdec with ⟨_, hw'Q⟩
    by_cases hw' : Q w' ∧ ¬ P w'
    · rw [shiftTail, ite_eq_left_iff.mpr (fun hn ↦ absurd hw' hn)]
      refine ⟨hw, ⟨hw.1, ⟨⟨hz'P, hz'nQ⟩, hw', ⟨hw'.1, (h_id Y').1⟩⟩⟩, ?_⟩
      simp [Category.assoc]
    · have hw'P : P w' := by by_contra hn; exact hw' ⟨hw'Q, hn⟩
      have hid := (h_both w').mp ⟨hw'P, hw'Q⟩
      rw [ZigzagDagger.isIdHom_iff] at hid
      obtain ⟨hM'B, rfl⟩ := hid
      subst hM'B
      rw [shiftTail, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw')]
      refine ⟨hw, ⟨hw.1, ?_⟩, by simp⟩
      simpa only [eqToHom_refl, Category.comp_id] using hz'P
  | @cons _ M' Z' Y' z' w' rest' ih =>
    rcases hhead with ⟨hz'P, hz'nQ⟩
    rcases hdec with ⟨_, ⟨hw'Q, hw'nP⟩, hhead', hdec'⟩
    obtain ⟨ihHead, ihDec, ihComp⟩ := ih w' ⟨hw'Q, hw'nP⟩ hhead' hdec'
    refine ⟨hw, ⟨hw.1, ⟨hz'P, hz'nQ⟩, ihHead, ihDec⟩, ?_⟩
    simp only [shiftTail, AltZigzag.compVal_cons, ihComp, Category.assoc]

private theorem shiftDecomp_spec {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D)
    (h_id : ∀ X : D, P (𝟙 X) ∧ Q (𝟙 X))
    (h_both : ∀ {X Y : D} (f : X ⟶ Y), P f ∧ Q f ↔ ZigzagDagger.IsIdHom f)
    {A B : D} (p : AltZigzag D A B) (hp : IsDecompPQ P Q p) :
    IsDecompPQ Q P (shiftDecomp P Q p) ∧ (shiftDecomp P Q p).compVal = p.compVal := by
  classical
  cases p with
  | @single _ M _ z w =>
    rcases hp with ⟨hzP, hwQ⟩
    by_cases hz : P z ∧ ¬ Q z
    · by_cases hw : Q w ∧ ¬ P w
      · rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn)]
        refine ⟨⟨(h_id A).2, ⟨hz.1, hz.2⟩, hw, ⟨hw.1, (h_id B).1⟩⟩, ?_⟩
        simp
      · have hwP : P w := by by_contra hn; exact hw ⟨hwQ, hn⟩
        have hid := (h_both w).mp ⟨hwP, hwQ⟩
        rw [ZigzagDagger.isIdHom_iff] at hid
        obtain ⟨hMB, rfl⟩ := hid
        subst hMB
        rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw)]
        refine ⟨⟨(h_id A).2, ?_⟩, by simp⟩
        simpa only [eqToHom_refl, Category.comp_id] using hz.1
    · have hzQ : Q z := by by_contra hn; exact hz ⟨hzP, hn⟩
      have hidz := (h_both z).mp ⟨hzP, hzQ⟩
      rw [ZigzagDagger.isIdHom_iff] at hidz
      obtain ⟨hAM, rfl⟩ := hidz
      subst hAM
      by_cases hw : Q w ∧ ¬ P w
      · rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn)]
        refine ⟨⟨?_, (h_id B).1⟩, by simp⟩
        simpa only [eqToHom_refl, Category.id_comp] using hw.1
      · have hwP : P w := by by_contra hn; exact hw ⟨hwQ, hn⟩
        have hidw := (h_both w).mp ⟨hwP, hwQ⟩
        rw [ZigzagDagger.isIdHom_iff] at hidw
        obtain ⟨hMB, rfl⟩ := hidw
        subst hMB
        rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw)]
        refine ⟨⟨(h_id A).2, ?_⟩, by simp⟩
        simpa only [eqToHom_refl, Category.id_comp] using (h_id A).1
  | @cons _ M Z _ z w rest =>
    rcases hp with ⟨hzP, ⟨hwQ, hwnP⟩, hhead, hdec⟩
    obtain ⟨htHead, htDec, htComp⟩ := shiftTail_spec P Q h_id h_both w ⟨hwQ, hwnP⟩ hhead hdec
    by_cases hz : P z ∧ ¬ Q z
    · rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
      refine ⟨⟨(h_id A).2, hz, htHead, htDec⟩, ?_⟩
      simp only [AltZigzag.compVal_cons, htComp, Category.id_comp, Category.assoc]
    · have hzQ : Q z := by by_contra hn; exact hz ⟨hzP, hn⟩
      have hid := (h_both z).mp ⟨hzP, hzQ⟩
      rw [ZigzagDagger.isIdHom_iff] at hid
      obtain ⟨hAM, rfl⟩ := hid
      subst hAM
      rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
        eqToHom_refl, prependLeftAlt_id]
      refine ⟨htDec, ?_⟩
      simp only [AltZigzag.compVal_cons, htComp, Category.id_comp]

private theorem shiftDecomp_shiftTail_and_shiftTail {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D)
    (h_id : ∀ X : D, P (𝟙 X) ∧ Q (𝟙 X))
    (h_both : ∀ {X Y : D} (f : X ⟶ Y), P f ∧ Q f ↔ ZigzagDagger.IsIdHom f)
    {M Z B : D} (b : M ⟶ Z) (hb : Q b ∧ ¬ P b) {rest : AltZigzag D Z B}
    (hhead : IsHeadTruePQ P Q rest) (hdec : IsDecompPQ P Q rest) :
    shiftDecomp Q P (shiftTail P Q b rest) = .cons (𝟙 M) b rest ∧
      ∀ {A : D} (a : A ⟶ M), (P a ∧ ¬ Q a) →
        shiftTail Q P a (shiftTail P Q b rest) = .cons a b rest := by
  classical
  induction rest generalizing M with
  | @single _ M' Y' a' b' =>
    rcases hhead with ⟨ha'P, ha'nQ⟩
    rcases hdec with ⟨_, hb'Q⟩
    by_cases hb' : Q b' ∧ ¬ P b'
    · have hB_not : ¬ (P (𝟙 Y') ∧ ¬ Q (𝟙 Y')) := fun h ↦ h.2 (h_id Y').2
      have hTailInner :
          shiftTail Q P a' (.single b' (𝟙 Y')) = .single a' b' := by
        rw [shiftTail, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hB_not), Category.comp_id]
      constructor
      · rw [shiftTail, ite_eq_left_iff.mpr (fun hn ↦ absurd hb' hn),
          shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn), hTailInner]
      · intro _ a _
        rw [shiftTail, ite_eq_left_iff.mpr (fun hn ↦ absurd hb' hn), shiftTail, hTailInner]
    · have hb'P : P b' := by by_contra hn; exact hb' ⟨hb'Q, hn⟩
      have hid := (h_both b').mp ⟨hb'P, hb'Q⟩
      rw [ZigzagDagger.isIdHom_iff] at hid
      obtain ⟨hM'B, rfl⟩ := hid
      subst hM'B
      have ha' : P a' ∧ ¬ Q a' := ⟨ha'P, ha'nQ⟩
      constructor
      · rw [shiftTail, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hb'),
          eqToHom_refl, Category.comp_id, shiftDecomp,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd ha' hn)]
      · intro _ a _
        rw [shiftTail, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hb'),
          eqToHom_refl, Category.comp_id, shiftTail,
          ite_eq_left_iff.mpr (fun hn ↦ absurd ha' hn)]
  | @cons _ M' Z' _ a' b' rest' ih =>
    rcases hhead with ⟨ha'P, ha'nQ⟩
    rcases hdec with ⟨_, ⟨hb'Q, hb'nP⟩, hhead', hdec'⟩
    have ih2 := (ih b' ⟨hb'Q, hb'nP⟩ hhead' hdec').2 a' ⟨ha'P, ha'nQ⟩
    constructor
    · rw [shiftTail, shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn), ih2]
    · intro _ a _
      rw [shiftTail, shiftTail, ih2]

private theorem shiftDecomp_shiftDecomp_eq {D : Type u} [Category.{v} D]
    (P Q : MorphismProperty D)
    (h_id : ∀ X : D, P (𝟙 X) ∧ Q (𝟙 X))
    (h_both : ∀ {X Y : D} (f : X ⟶ Y), P f ∧ Q f ↔ ZigzagDagger.IsIdHom f)
    {A B : D} (p : AltZigzag D A B) (hp : IsDecompPQ P Q p) :
    shiftDecomp Q P (shiftDecomp P Q p) = p := by
  classical
  cases p with
  | @single _ M _ z w =>
    rcases hp with ⟨hzP, hwQ⟩
    have hA_not : ¬ (Q (𝟙 A) ∧ ¬ P (𝟙 A)) := fun h ↦ h.2 (h_id A).1
    have hB_not : ¬ (P (𝟙 B) ∧ ¬ Q (𝟙 B)) := fun h ↦ h.2 (h_id B).2
    by_cases hz : P z ∧ ¬ Q z
    · by_cases hw : Q w ∧ ¬ P w
      · rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn),
          shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA_not)]
        change prependLeftAlt (𝟙 A) (shiftTail Q P z (.single w (𝟙 B))) = .single z w
        rw [shiftTail, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hB_not),
          Category.comp_id, prependLeftAlt_id]
      · have hwP : P w := by by_contra hn; exact hw ⟨hwQ, hn⟩
        have hid := (h_both w).mp ⟨hwP, hwQ⟩
        rw [ZigzagDagger.isIdHom_iff] at hid
        obtain ⟨hMB, rfl⟩ := hid
        subst hMB
        rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw), eqToHom_refl, Category.comp_id,
          shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA_not),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn), Category.id_comp]
    · have hzQ : Q z := by by_contra hn; exact hz ⟨hzP, hn⟩
      have hidz := (h_both z).mp ⟨hzP, hzQ⟩
      rw [ZigzagDagger.isIdHom_iff] at hidz
      obtain ⟨hAM, rfl⟩ := hidz
      subst hAM
      by_cases hw : Q w ∧ ¬ P w
      · rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn), eqToHom_refl, Category.id_comp,
          shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hw hn),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hB_not), Category.comp_id]
      · have hwP : P w := by by_contra hn; exact hw ⟨hwQ, hn⟩
        have hidw := (h_both w).mp ⟨hwP, hwQ⟩
        rw [ZigzagDagger.isIdHom_iff] at hidw
        obtain ⟨hMB, rfl⟩ := hidw
        subst hMB
        have hA_not' : ¬ (P (𝟙 A) ∧ ¬ Q (𝟙 A)) := fun h ↦ h.2 (h_id A).2
        rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw), eqToHom_refl, Category.id_comp,
          shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA_not),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA_not'), Category.id_comp]
  | @cons _ M Z _ z w rest =>
    rcases hp with ⟨hzP, ⟨hwQ, hwnP⟩, hhead, hdec⟩
    have h_pair := shiftDecomp_shiftTail_and_shiftTail P Q h_id h_both w ⟨hwQ, hwnP⟩ hhead hdec
    by_cases hz : P z ∧ ¬ Q z
    · have hA_not : ¬ (Q (𝟙 A) ∧ ¬ P (𝟙 A)) := fun h ↦ h.2 (h_id A).1
      rw [shiftDecomp, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn),
        shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hA_not), prependLeftAlt_id]
      exact h_pair.2 z hz
    · have hzQ : Q z := by by_contra hn; exact hz ⟨hzP, hn⟩
      have hid := (h_both z).mp ⟨hzP, hzQ⟩
      rw [ZigzagDagger.isIdHom_iff] at hid
      obtain ⟨hAM, rfl⟩ := hid
      subst hAM
      rw [shiftDecomp, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
        eqToHom_refl, prependLeftAlt_id]
      exact h_pair.1

private theorem isDecompPQ_zig_iff {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {A B : D} (p : AltZigzag D A B) :
    IsDecompPQ ZigzagStructure.zig (fun _ _ f ↦ ZigzagStructure.IsZag f) p ↔
      p.IsZigzagDecomp ZigzagStructure.zig := by
  induction p with
  | single z w => simp [IsDecompPQ]
  | cons z w rest ih =>
    have hhead : IsHeadTruePQ ZigzagStructure.zig (fun _ _ f ↦ ZigzagStructure.IsZag f) rest ↔
        rest.HeadTrueZig ZigzagStructure.zig := by
      cases rest <;> simp [IsHeadTruePQ]
    dsimp only [IsDecompPQ]
    rw [AltZigzag.isZigzagDecomp_cons, ih, hhead, ZigzagStructure.isZag_iff]

private theorem isDecompPQ_isZag_iff {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {A B : D} (p : AltZigzag D A B) :
    IsDecompPQ (fun _ _ f ↦ ZigzagStructure.IsZag f) ZigzagStructure.zig p ↔
      p.IsZigzagDecomp (fun _ _ f ↦ ZigzagStructure.IsZag f) := by
  induction p with
  | single z w =>
    simp only [IsDecompPQ]
    constructor
    · intro ⟨hz, hw⟩
      exact (AltZigzag.isZigzagDecomp_single _ z w).mpr
        ⟨hz, by rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]; exact hw⟩
    · intro h
      obtain ⟨hz, hw⟩ := (AltZigzag.isZigzagDecomp_single _ z w).mp h
      rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger] at hw
      exact ⟨hz, hw⟩
  | cons z w rest ih =>
    have hhead : IsHeadTruePQ (fun _ _ f ↦ ZigzagStructure.IsZag f) ZigzagStructure.zig rest ↔
        rest.HeadTrueZig (fun _ _ f ↦ ZigzagStructure.IsZag f) := by
      cases rest with
      | single z' w' =>
        simp only [IsHeadTruePQ]
        constructor
        · intro ⟨hz', hw'⟩
          exact (AltZigzag.headTrueZig_single _ z' w').mpr
            ⟨hz', by rwa [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]⟩
        · intro h
          obtain ⟨hz', hw'⟩ := (AltZigzag.headTrueZig_single _ z' w').mp h
          rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger] at hw'
          exact ⟨hz', hw'⟩
      | cons z' w' rest' =>
        simp only [IsHeadTruePQ]
        constructor
        · intro ⟨hz', hw'⟩
          exact (AltZigzag.headTrueZig_cons _ z' w' rest').mpr
            ⟨hz', by rwa [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]⟩
        · intro h
          obtain ⟨hz', hw'⟩ := (AltZigzag.headTrueZig_cons _ z' w' rest').mp h
          rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger] at hw'
          exact ⟨hz', hw'⟩
    simp only [IsDecompPQ]
    constructor
    · intro ⟨hz, ⟨hw1, hw2⟩, hr1, hr2⟩
      have hw1' : ZigzagStructure.IsZag (w†) := by
        rwa [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]
      exact (AltZigzag.isZigzagDecomp_cons _ z w rest).mpr
        ⟨hz, ⟨hw1', hw2⟩, hhead.mp hr1, ih.mp hr2⟩
    · intro h
      obtain ⟨hz, ⟨hw1, hw2⟩, hr1, hr2⟩ := (AltZigzag.isZigzagDecomp_cons _ z w rest).mp h
      rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger] at hw1
      exact ⟨hz, ⟨hw1, hw2⟩, hhead.mpr hr1, ih.mpr hr2⟩

/-- Dual zigzag structure on a zigzag dagger category `(D, †, Zig)`, taking the zags `IsZag`
as the new zig class (`main.tex:1029–1040`). Declared as a non-global `def` to avoid instance
diamonds with `[ZigzagStructure D]`. -/
@[instance_reducible]
noncomputable def ZigzagStructure.zag (D : Type u) [DaggerCategory.{v} D] [z : ZigzagStructure D] :
    ZigzagStructure D where
  zig := fun _ _ f ↦ ZigzagStructure.IsZag f
  zig_id X := isZag_id X
  zig_comp {X Y Z} f g hf hg := by
    rw [ZigzagStructure.isZag_iff] at hf hg ⊢
    rw [DaggerCategory.dagger_comp]
    exact ZigzagStructure.zig_comp hg hf
  existsUnique_decomp {A B} f := by
    let P : MorphismProperty D := ZigzagStructure.zig
    let Q : MorphismProperty D := fun _ _ g ↦ ZigzagStructure.IsZag g
    have h_id : ∀ X : D, P (𝟙 X) ∧ Q (𝟙 X) := zig_and_isZag_id
    have h_both : ∀ {X Y : D} (g : X ⟶ Y), P g ∧ Q g ↔ ZigzagDagger.IsIdHom g :=
      fun g ↦ zig_and_isZag_iff_isIdHom g
    have h_id_opp : ∀ X : D, Q (𝟙 X) ∧ P (𝟙 X) := fun X ↦ (h_id X).symm
    have h_both_opp : ∀ {X Y : D} (g : X ⟶ Y), Q g ∧ P g ↔ ZigzagDagger.IsIdHom g :=
      fun g ↦ and_comm.trans (h_both g)
    let q₀ := shiftDecomp P Q (ZigzagStructure.decomp f)
    have hdec_p₀ : IsDecompPQ P Q (ZigzagStructure.decomp f) :=
      (isDecompPQ_zig_iff _).mpr (ZigzagStructure.isZigzagDecomp_decomp f)
    have hspec₀ := shiftDecomp_spec P Q h_id h_both (ZigzagStructure.decomp f) hdec_p₀
    refine ⟨q₀, ⟨(isDecompPQ_isZag_iff q₀).mp hspec₀.1,
      hspec₀.2.trans (ZigzagStructure.compVal_decomp f)⟩, ?_⟩
    rintro q ⟨hqDec, hqVal⟩
    have hqDec' : IsDecompPQ Q P q := (isDecompPQ_isZag_iff q).mpr hqDec
    have hspec := shiftDecomp_spec Q P h_id_opp h_both_opp q hqDec'
    have hp_eq : shiftDecomp Q P q = ZigzagStructure.decomp f :=
      ZigzagStructure.decomp_unique ((isDecompPQ_zig_iff _).mp hspec.1) (hspec.2.trans hqVal)
    calc
      q = shiftDecomp P Q (shiftDecomp Q P q) :=
        (shiftDecomp_shiftDecomp_eq Q P h_id_opp h_both_opp q hqDec').symm
      _ = q₀ := congrArg (shiftDecomp P Q) hp_eq

/-- Characterization of zig morphisms in `ZigzagStructure.zag D`. -/
@[simp] theorem ZigzagStructure.zag_zig_iff (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] {X Y : D} (f : X ⟶ Y) :
    (ZigzagStructure.zag D).zig f ↔ ZigzagStructure.IsZag f := by exact Iff.rfl

end DualZagStructure

/-! ### 3. Zigzag Dagger Categories Are Free Over Their Zig Subcategory -/

section ZigzagToFree

private theorem decomp_single_left {D : Type u} [DaggerCategory.{v} D]
    {P : MorphismProperty D} {X M Y : D} {z : X ⟶ M} {w : M ⟶ Y}
    (h : (AltZigzag.single z w).IsZigzagDecomp P) : P z :=
  ((AltZigzag.isZigzagDecomp_single P z w).mp h).1

private theorem decomp_single_right {D : Type u} [DaggerCategory.{v} D]
    {P : MorphismProperty D} {X M Y : D} {z : X ⟶ M} {w : M ⟶ Y}
    (h : (AltZigzag.single z w).IsZigzagDecomp P) : P (w†) :=
  ((AltZigzag.isZigzagDecomp_single P z w).mp h).2

private theorem decomp_cons_zig {D : Type u} [DaggerCategory.{v} D]
    {P : MorphismProperty D} {X M Z Y : D} {z : X ⟶ M} {w : M ⟶ Z} {rest : AltZigzag D Z Y}
    (h : (AltZigzag.cons z w rest).IsZigzagDecomp P) : P z :=
  ((AltZigzag.isZigzagDecomp_cons P z w rest).mp h).1

private theorem decomp_cons_zag {D : Type u} [DaggerCategory.{v} D]
    {P : MorphismProperty D} {X M Z Y : D} {z : X ⟶ M} {w : M ⟶ Z} {rest : AltZigzag D Z Y}
    (h : (AltZigzag.cons z w rest).IsZigzagDecomp P) : P (w†) :=
  ((AltZigzag.isZigzagDecomp_cons P z w rest).mp h).2.1.1

private theorem decomp_cons_rest {D : Type u} [DaggerCategory.{v} D]
    {P : MorphismProperty D} {X M Z Y : D} {z : X ⟶ M} {w : M ⟶ Z} {rest : AltZigzag D Z Y}
    (h : (AltZigzag.cons z w rest).IsZigzagDecomp P) : rest.IsZigzagDecomp P :=
  ((AltZigzag.isZigzagDecomp_cons P z w rest).mp h).2.2.2

private def altZigzagToPreZigzag {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D] :
    ∀ {A B : D} (q : AltZigzag D A B),
      q.IsZigzagDecomp ZigzagStructure.zig → ZigzagDagger.PreZigzag (ZigCat D) ⟨A⟩ ⟨B⟩
  | _, _, .single z w, h =>
      .single ⟨z, decomp_single_left h⟩ ⟨w†, decomp_single_right h⟩
  | _, _, .cons z w rest, h =>
      .cons ⟨z, decomp_cons_zig h⟩ ⟨w†, decomp_cons_zag h⟩
        (altZigzagToPreZigzag rest (decomp_cons_rest h))

private theorem eval_inclZig_altZigzagToPreZigzag {D : Type u} [DaggerCategory.{v} D]
    [ZigzagStructure D] {A B : D} (q : AltZigzag D A B)
    (hq : q.IsZigzagDecomp ZigzagStructure.zig) :
    (altZigzagToPreZigzag q hq).eval (inclZig D) = q.compVal := by
  induction q with
  | single z w =>
    simp [altZigzagToPreZigzag]
  | cons z w rest ih =>
    simp [altZigzagToPreZigzag, ih (decomp_cons_rest hq)]

private def preZigzagZigToAltZigzag {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D] :
    ∀ {U V : ZigCat D}, ZigzagDagger.PreZigzag (ZigCat D) U V → AltZigzag D U.obj V.obj
  | _, _, .single f g => .single f.hom (g.hom†)
  | _, _, .cons f g rest => .cons f.hom (g.hom†) (preZigzagZigToAltZigzag rest)

private theorem compVal_preZigzagZigToAltZigzag {D : Type u} [DaggerCategory.{v} D]
    [ZigzagStructure D] {U V : ZigCat D} (p : ZigzagDagger.PreZigzag (ZigCat D) U V) :
    (preZigzagZigToAltZigzag p).compVal = p.eval (inclZig D) := by
  induction p with
  | single f g => simp [preZigzagZigToAltZigzag]
  | cons f g rest ih => simp [preZigzagZigToAltZigzag, ih]

private theorem isIdHom_zigCat_iff {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {U V : ZigCat D} (f : U ⟶ V) :
    ZigzagDagger.IsIdHom f ↔ ZigzagDagger.IsIdHom f.hom := by
  constructor
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, rfl⟩
    subst h
    exact ZigzagDagger.isIdHom_id U.obj
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, hf⟩
    rcases U with ⟨U⟩; rcases V with ⟨V⟩
    dsimp at h hf
    subst h
    have hf' : f = 𝟙 (⟨U⟩ : ZigCat D) := WideSubcategory.hom_ext _ (by simpa using hf)
    subst hf'
    exact ZigzagDagger.isIdHom_id (⟨U⟩ : ZigCat D)

private theorem headTrueZig_preZigzagZigToAltZigzag {D : Type u} [DaggerCategory.{v} D]
    [ZigzagStructure D] {U V : ZigCat D} (p : ZigzagDagger.PreZigzag (ZigCat D) U V) :
    (preZigzagZigToAltZigzag p).HeadTrueZig ZigzagStructure.zig ↔ ¬ p.headIsId := by
  cases p with
  | single f g =>
    simp only [preZigzagZigToAltZigzag, AltZigzag.headTrueZig_single,
      ZigzagDagger.PreZigzag.headIsId_single, isIdHom_zigCat_iff f]
    rw [← ZigzagStructure.isTrueZig_iff, isTrueZig_iff_not_isIdHom f.hom]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.property, h⟩⟩
  | cons f g rest =>
    simp only [preZigzagZigToAltZigzag, AltZigzag.headTrueZig_cons,
      ZigzagDagger.PreZigzag.headIsId_cons, isIdHom_zigCat_iff f]
    rw [← ZigzagStructure.isTrueZig_iff, isTrueZig_iff_not_isIdHom f.hom]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.property, h⟩⟩

private theorem isIdHom_dagger_iff {D : Type u} [DaggerCategory.{v} D] {X Y : D} (f : X ⟶ Y) :
    ZigzagDagger.IsIdHom (f†) ↔ ZigzagDagger.IsIdHom f := by
  constructor
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, hdag⟩
    have h' : f = eqToHom h.symm := by
      have := congrArg DaggerCategory.dagger hdag
      simpa using this
    exact (ZigzagDagger.isIdHom_iff f).mpr ⟨h.symm, h'⟩
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, hval⟩
    exact (ZigzagDagger.isIdHom_iff (f†)).mpr ⟨h.symm, by rw [hval, DaggerCategory.dagger_eqToHom]⟩

private theorem isZigzagDecomp_preZigzagZigToAltZigzag {D : Type u} [DaggerCategory.{v} D]
    [ZigzagStructure D] {U V : ZigCat D} (p : ZigzagDagger.PreZigzag (ZigCat D) U V) :
    (preZigzagZigToAltZigzag p).IsZigzagDecomp ZigzagStructure.zig ↔ p.IsNormal := by
  induction p with
  | single f g =>
    simp [preZigzagZigToAltZigzag, f.property, g.property]
  | cons f g rest ih =>
    simp only [preZigzagZigToAltZigzag, AltZigzag.isZigzagDecomp_cons,
      ZigzagDagger.PreZigzag.isNormal_cons, f.property, true_and, DaggerCategory.dagger_dagger,
      g.property, headTrueZig_preZigzagZigToAltZigzag, ih, isIdHom_zigCat_iff g]
    have hzag : ZigzagStructure.IsZag (g.hom†) := by
      rw [ZigzagStructure.isZag_iff, DaggerCategory.dagger_dagger]
      exact g.property
    have hiff : ZigzagStructure.zig (g.hom†) ↔ ZigzagDagger.IsIdHom (g.hom†) :=
      ⟨fun h ↦ (zig_and_isZag_iff_isIdHom (g.hom†)).mp ⟨h, hzag⟩,
        fun h ↦ ((zig_and_isZag_iff_isIdHom (g.hom†)).mpr h).1⟩
    rw [hiff, isIdHom_dagger_iff]

private theorem cons_eq_cons_alt_iff {D : Type u} [Category.{v} D] {X M₁ M₂ Z₁ Z₂ Y : D}
    {z₁ : X ⟶ M₁} {w₁ : M₁ ⟶ Z₁} {r₁ : AltZigzag D Z₁ Y}
    {z₂ : X ⟶ M₂} {w₂ : M₂ ⟶ Z₂} {r₂ : AltZigzag D Z₂ Y} :
    AltZigzag.cons z₁ w₁ r₁ = AltZigzag.cons z₂ w₂ r₂ ↔
      M₁ = M₂ ∧ Z₁ = Z₂ ∧ HEq z₁ z₂ ∧ HEq w₁ w₂ ∧ HEq r₁ r₂ := by
  refine ⟨fun h ↦ by cases h; exact ⟨rfl, rfl, .rfl, .rfl, .rfl⟩, ?_⟩
  rintro ⟨rfl, rfl, hz, hw, hr⟩
  cases eq_of_heq hz; cases eq_of_heq hw; cases eq_of_heq hr; rfl

private theorem preZigzagZigToAltZigzag_injective {D : Type u} [DaggerCategory.{v} D]
    [ZigzagStructure D] {U V : ZigCat D} :
    Function.Injective (preZigzagZigToAltZigzag (D := D) (U := U) (V := V)) := by
  intro p₁
  induction p₁ with
  | @single _ M₁ _ f₁ g₁ =>
    intro p₂ hp
    cases p₂ with
    | @single _ M₂ _ f₂ g₂ =>
      simp only [preZigzagZigToAltZigzag, AltZigzag.single_eq_single_iff] at hp
      obtain ⟨hM, hf, hg⟩ := hp
      have hM_sub : M₁ = M₂ := WideSubcategory.ext hM
      subst hM_sub
      have hf' : f₁ = f₂ := WideSubcategory.hom_ext _ (eq_of_heq hf)
      have hg' : g₁ = g₂ :=
        WideSubcategory.hom_ext _ (DaggerCategory.dagger_injective (eq_of_heq hg))
      subst hf'; subst hg'; rfl
    | cons _ _ _ => cases hp
  | @cons _ M₁ Z₁ _ f₁ g₁ rest₁ ih =>
    intro p₂ hp
    cases p₂ with
    | single _ _ => cases hp
    | @cons _ M₂ Z₂ _ f₂ g₂ rest₂ =>
      simp only [preZigzagZigToAltZigzag, cons_eq_cons_alt_iff] at hp
      obtain ⟨hM, hZ, hf, hg, hrest⟩ := hp
      have hM_sub : M₁ = M₂ := WideSubcategory.ext hM
      have hZ_sub : Z₁ = Z₂ := WideSubcategory.ext hZ
      subst hM_sub; subst hZ_sub
      have hf' : f₁ = f₂ := WideSubcategory.hom_ext _ (eq_of_heq hf)
      have hg' : g₁ = g₂ :=
        WideSubcategory.hom_ext _ (DaggerCategory.dagger_injective (eq_of_heq hg))
      have hrest' : rest₁ = rest₂ := ih (eq_of_heq hrest)
      subst hf'; subst hg'; subst hrest'; rfl

private theorem zigzagDaggerLiftInclZig_bijective_obj (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] :
    Function.Bijective (ZigzagDagger.lift (inclZig D)).obj := by
  constructor
  · intro X Y h
    rcases X with ⟨⟨X⟩⟩
    rcases Y with ⟨⟨Y⟩⟩
    change X = Y at h
    subst h
    rfl
  · intro A
    exact ⟨ZigzagDagger.mk ⟨A⟩, rfl⟩

private theorem zigzagDaggerLiftInclZig_full (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] : (ZigzagDagger.lift (inclZig D)).Full where
  map_surjective {X Y} f := by
    rcases X with ⟨⟨A⟩⟩
    rcases Y with ⟨⟨B⟩⟩
    change A ⟶ B at f
    refine ⟨ZigzagDagger.homMk
      (altZigzagToPreZigzag (ZigzagStructure.decomp f) (ZigzagStructure.isZigzagDecomp_decomp f)),
      ?_⟩
    change (altZigzagToPreZigzag _ _).eval (inclZig D) = f
    rw [eval_inclZig_altZigzagToPreZigzag, ZigzagStructure.compVal_decomp]

private theorem zigzagDaggerLiftInclZig_faithful (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] : (ZigzagDagger.lift (inclZig D)).Faithful where
  map_injective {X Y} φ ψ h := by
    let p₁ := (ZigzagDagger.normalForm φ).1
    let p₂ := (ZigzagDagger.normalForm ψ).1
    have hp₁_norm : p₁.IsNormal := (ZigzagDagger.normalForm φ).2
    have hp₂_norm : p₂.IsNormal := (ZigzagDagger.normalForm ψ).2
    have h₁ : (ZigzagDagger.lift (inclZig D)).map φ = (preZigzagZigToAltZigzag p₁).compVal := by
      rw [compVal_preZigzagZigToAltZigzag, ← ZigzagDagger.lift_map_homMk (inclZig D) p₁,
        ZigzagDagger.homMk_normalForm]
    have h₂ : (ZigzagDagger.lift (inclZig D)).map ψ = (preZigzagZigToAltZigzag p₂).compVal := by
      rw [compVal_preZigzagZigToAltZigzag, ← ZigzagDagger.lift_map_homMk (inclZig D) p₂,
        ZigzagDagger.homMk_normalForm]
    have hcomp : (preZigzagZigToAltZigzag p₁).compVal =
        (preZigzagZigToAltZigzag p₂).compVal := h₁.symm.trans (h.trans h₂)
    have hdec₁ : (preZigzagZigToAltZigzag p₁).IsZigzagDecomp ZigzagStructure.zig :=
      (isZigzagDecomp_preZigzagZigToAltZigzag p₁).mpr hp₁_norm
    have hdec₂ : (preZigzagZigToAltZigzag p₂).IsZigzagDecomp ZigzagStructure.zig :=
      (isZigzagDecomp_preZigzagZigToAltZigzag p₂).mpr hp₂_norm
    have halt : preZigzagZigToAltZigzag p₁ = preZigzagZigToAltZigzag p₂ :=
      (ZigzagStructure.decomp_unique hdec₁ rfl).trans
        (ZigzagStructure.decomp_unique hdec₂ hcomp.symm).symm
    have hp_eq : p₁ = p₂ := preZigzagZigToAltZigzag_injective halt
    calc
      φ = ZigzagDagger.homMk p₁ := (ZigzagDagger.homMk_normalForm φ).symm
      _ = ZigzagDagger.homMk p₂ := by rw [hp_eq]
      _ = ψ := ZigzagDagger.homMk_normalForm ψ

/-- Proposition `\label{prop:zigzag-to-free}` (`main.tex:1044–1066`): for any zigzag dagger
category `D`, the lifted dagger functor `ZigzagDagger.lift (inclZig D)` is a strict dagger
isomorphism `ZigzagDagger (ZigCat D) ≅ D`. -/
noncomputable def strictDaggerIsoZigzagDaggerZigCat (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] : StrictDaggerIso (ZigzagDagger (ZigCat D)) D :=
  let _ := zigzagDaggerLiftInclZig_full D
  let _ := zigzagDaggerLiftInclZig_faithful D
  StrictDaggerIso.ofBijective (ZigzagDagger.lift (inclZig D))
    (zigzagDaggerLiftInclZig_bijective_obj D)

/-- The forward functor of `strictDaggerIsoZigzagDaggerZigCat D` is
`ZigzagDagger.lift (inclZig D)`. -/
@[simp] theorem strictDaggerIsoZigzagDaggerZigCat_hom (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] :
    (strictDaggerIsoZigzagDaggerZigCat D).hom = ZigzagDagger.lift (inclZig D) :=
  let _ := zigzagDaggerLiftInclZig_full D
  let _ := zigzagDaggerLiftInclZig_faithful D
  StrictDaggerIso.ofBijective_hom (ZigzagDagger.lift (inclZig D))
    (zigzagDaggerLiftInclZig_bijective_obj D)

/-- Object action of `(strictDaggerIsoZigzagDaggerZigCat D).inv`. -/
theorem strictDaggerIsoZigzagDaggerZigCat_inv_obj (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] (A : D) :
    (strictDaggerIsoZigzagDaggerZigCat D).inv.obj A = ZigzagDagger.mk ⟨A⟩ := by
  let e := strictDaggerIsoZigzagDaggerZigCat D
  have hobj : e.hom.obj (ZigzagDagger.mk ⟨A⟩) = A := by
    rw [strictDaggerIsoZigzagDaggerZigCat_hom]
    rfl
  calc
    e.inv.obj A = e.inv.obj (e.hom.obj (ZigzagDagger.mk ⟨A⟩)) := by rw [hobj]
    _ = ZigzagDagger.mk ⟨A⟩ := e.inv_hom_obj (ZigzagDagger.mk ⟨A⟩)

private theorem strictDaggerIsoZigzagDaggerZigCat_inv_map (D : Type u) [DaggerCategory.{v} D]
    [ZigzagStructure D] {A B : D} (f : A ⟶ B) :
    (strictDaggerIsoZigzagDaggerZigCat D).inv.map f =
      eqToHom (strictDaggerIsoZigzagDaggerZigCat_inv_obj D A) ≫
        ZigzagDagger.homMk (altZigzagToPreZigzag (ZigzagStructure.decomp f)
          (ZigzagStructure.isZigzagDecomp_decomp f)) ≫
        eqToHom (strictDaggerIsoZigzagDaggerZigCat_inv_obj D B).symm := by
  let e := strictDaggerIsoZigzagDaggerZigCat D
  let p := altZigzagToPreZigzag (ZigzagStructure.decomp f)
    (ZigzagStructure.isZigzagDecomp_decomp f)
  have hobj (Z : D) : e.hom.obj (ZigzagDagger.mk ⟨Z⟩) = Z := by
    rw [strictDaggerIsoZigzagDaggerZigCat_hom, ZigzagDagger.lift_obj, inclZig_obj]
  have hf : e.hom.map (ZigzagDagger.homMk p) =
      eqToHom (hobj A) ≫ f ≫ eqToHom (hobj B).symm := by
    have h1 := Functor.congr_hom (strictDaggerIsoZigzagDaggerZigCat_hom D) (ZigzagDagger.homMk p)
    have h2 : (ZigzagDagger.lift (inclZig D)).map (ZigzagDagger.homMk p) = f := by
      change p.eval (inclZig D) = f
      rw [eval_inclZig_altZigzagToPreZigzag, ZigzagStructure.compVal_decomp]
    rw [h1, h2]
    rfl
  have hcongr := Functor.congr_hom e.hom_inv_id (ZigzagDagger.homMk p)
  dsimp at hcongr
  have hinv := congrArg e.inv.map hf
  simp only [Functor.map_comp, eqToHom_map] at hinv
  rw [hcongr] at hinv
  have hcancel := congrArg
    (fun k ↦ eqToHom (congrArg e.inv.obj (hobj A)).symm ≫ k ≫
      eqToHom (congrArg e.inv.obj (hobj B))) hinv
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans, Category.comp_id] at hcancel
  exact hcancel.symm

/-- Proposition `\label{prop:zigzag-to-free}` (`main.tex:1044–1066`): every zigzag dagger category
`(D, †, Zig)` is free over its wide subcategory `ZigCat D` of zig morphisms via `inclZig D`. -/
theorem isFreeOver_inclZig (D : Type u) [DaggerCategory.{v} D] [ZigzagStructure D] :
    IsFreeOver (inclZig D) := by
  have h := isFreeOver_of_strictDaggerIso (isFreeOver_zigzagDaggerIncl (ZigCat D))
    (strictDaggerIsoZigzagDaggerZigCat D)
  have hcomp : ZigzagDagger.incl (ZigCat D) ⋙ (strictDaggerIsoZigzagDaggerZigCat D).hom =
      inclZig D := by
    rw [strictDaggerIsoZigzagDaggerZigCat_hom, ZigzagDagger.lift_spec]
  simpa only [hcomp] using h

/-- Evaluate an `AltZigzag D X Y` satisfying `IsZigzagDecomp ZigzagStructure.zig` along a
functor `F : ZigCat D ⥤ C` into a dagger category `C`, sending `z` to `F(z)` and `w` to
`F(w†)†`. -/
def AltZigzag.evalZig {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C) :
    ∀ {X Y : D} (p : AltZigzag D X Y),
      p.IsZigzagDecomp ZigzagStructure.zig → (F.obj ⟨X⟩ ⟶ F.obj ⟨Y⟩)
  | _, _, .single z w, h => F.map ⟨z, decomp_single_left h⟩ ≫ (F.map ⟨w†, decomp_single_right h⟩)†
  | _, _, .cons z w rest, h =>
      (F.map ⟨z, decomp_cons_zig h⟩ ≫ (F.map ⟨w†, decomp_cons_zag h⟩)†) ≫
        rest.evalZig F (decomp_cons_rest h)

/-- Definitional evaluation of `AltZigzag.evalZig` on `AltZigzag.single`. -/
@[simp] theorem AltZigzag.evalZig_single {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C)
    {X M Y : D} (z : X ⟶ M) (w : M ⟶ Y)
    (h : (AltZigzag.single z w).IsZigzagDecomp ZigzagStructure.zig) :
    (AltZigzag.single z w).evalZig F h =
      F.map ⟨z, ((AltZigzag.isZigzagDecomp_single _ z w).mp h).1⟩ ≫
        (F.map ⟨w†, ((AltZigzag.isZigzagDecomp_single _ z w).mp h).2⟩)† := by rfl

/-- Definitional evaluation of `AltZigzag.evalZig` on `AltZigzag.cons`. -/
@[simp] theorem AltZigzag.evalZig_cons {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C)
    {X M Z Y : D} (z : X ⟶ M) (w : M ⟶ Z) (rest : AltZigzag D Z Y)
    (h : (AltZigzag.cons z w rest).IsZigzagDecomp ZigzagStructure.zig) :
    (AltZigzag.cons z w rest).evalZig F h =
      (F.map ⟨z, ((AltZigzag.isZigzagDecomp_cons _ z w rest).mp h).1⟩ ≫
        (F.map ⟨w†, ((AltZigzag.isZigzagDecomp_cons _ z w rest).mp h).2.1.1⟩)†) ≫
        rest.evalZig F ((AltZigzag.isZigzagDecomp_cons _ z w rest).mp h).2.2.2 := by rfl

private theorem eval_altZigzagToPreZigzag {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C)
    {X Y : D} (q : AltZigzag D X Y) (hq : q.IsZigzagDecomp ZigzagStructure.zig) :
    (altZigzagToPreZigzag q hq).eval F = q.evalZig F hq := by
  induction q with
  | single z w => simp [altZigzagToPreZigzag, AltZigzag.evalZig_single]
  | cons z w rest ih => simp [altZigzagToPreZigzag, ih (decomp_cons_rest hq)]

/-- Object action of the unique dagger extension `freeExtend (isFreeOver_inclZig D) F`
(`main.tex:1074`). -/
theorem freeExtend_inclZig_obj {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C) (A : D) :
    (freeExtend (isFreeOver_inclZig D) F).obj A = F.obj ⟨A⟩ :=
  Functor.congr_obj (freeExtend_spec (isFreeOver_inclZig D) F) ⟨A⟩

/-- Corollary `\label{cor:free-explicit}` (`main.tex:1070–1084`): morphism action of the unique
dagger extension `freeExtend (isFreeOver_inclZig D) F` evaluates `decomp f` via
`AltZigzag.evalZig`. -/
theorem freeExtend_inclZig_map {D : Type u} [DaggerCategory.{v} D] [ZigzagStructure D]
    {C : Type u₂} [DaggerCategory.{v₂} C] (F : ZigCat D ⥤ C) {A B : D} (f : A ⟶ B) :
    (freeExtend (isFreeOver_inclZig D) F).map f =
      eqToHom (freeExtend_inclZig_obj F A) ≫
        (ZigzagStructure.decomp f).evalZig F (ZigzagStructure.isZigzagDecomp_decomp f) ≫
        eqToHom (freeExtend_inclZig_obj F B).symm := by
  let e := strictDaggerIsoZigzagDaggerZigCat D
  let G : D ⥤ C := e.inv ⋙ ZigzagDagger.lift F
  have _ : e.inv.IsDagger := e.inv_isDagger
  have _ : G.IsDagger := Functor.IsDagger.comp e.inv (ZigzagDagger.lift F)
  have hcomp_inv : inclZig D ⋙ e.inv = ZigzagDagger.incl (ZigCat D) := by
    calc
      inclZig D ⋙ e.inv = (ZigzagDagger.incl (ZigCat D) ⋙ e.hom) ⋙ e.inv := by
        rw [strictDaggerIsoZigzagDaggerZigCat_hom, ZigzagDagger.lift_spec]
      _ = ZigzagDagger.incl (ZigCat D) ⋙ (e.hom ⋙ e.inv) := Functor.assoc _ _ _
      _ = ZigzagDagger.incl (ZigCat D) ⋙ 𝟭 (ZigzagDagger (ZigCat D)) := by rw [e.hom_inv_id]
      _ = ZigzagDagger.incl (ZigCat D) := Functor.comp_id _
  have hG_spec : inclZig D ⋙ G = F := by
    calc
      inclZig D ⋙ (e.inv ⋙ ZigzagDagger.lift F) =
          (inclZig D ⋙ e.inv) ⋙ ZigzagDagger.lift F := (Functor.assoc _ _ _).symm
      _ = ZigzagDagger.incl (ZigCat D) ⋙ ZigzagDagger.lift F := by rw [hcomp_inv]
      _ = F := ZigzagDagger.lift_spec F
  have hG_eq : freeExtend (isFreeOver_inclZig D) F = G :=
    (freeExtend_unique (isFreeOver_inclZig D) G hG_spec).symm
  have hcongr := Functor.congr_hom hG_eq f
  have hG_map : G.map f =
      eqToHom (Functor.congr_obj hG_eq A).symm ≫
        eqToHom (freeExtend_inclZig_obj F A) ≫
        (ZigzagStructure.decomp f).evalZig F (ZigzagStructure.isZigzagDecomp_decomp f) ≫
        eqToHom (freeExtend_inclZig_obj F B).symm ≫
        eqToHom (Functor.congr_obj hG_eq B) := by
    change (ZigzagDagger.lift F).map (e.inv.map f) = _
    rw [strictDaggerIsoZigzagDaggerZigCat_inv_map D f]
    simp only [Functor.map_comp, eqToHom_map, ZigzagDagger.lift_map_homMk,
      eval_altZigzagToPreZigzag, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  rw [hcongr, hG_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end ZigzagToFree

/-! ### 4. Free Dagger Categories Carry a Canonical Zigzag Structure -/

section FreeToZigzag

private def preZigzagToAltZigzagImage
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B] (N : B ⥤ D) :
    ∀ {A C : B}, ZigzagDagger.PreZigzag B A C → AltZigzag D (N.obj A) (N.obj C)
  | _, _, .single u v => .single (N.map u) (N.map v)†
  | _, _, .cons u v rest => .cons (N.map u) (N.map v)† (preZigzagToAltZigzagImage N rest)

private theorem compVal_preZigzagToAltZigzagImage
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B] (N : B ⥤ D)
    {A C : B} (p : ZigzagDagger.PreZigzag B A C) :
    (preZigzagToAltZigzagImage N p).compVal = p.eval N := by
  induction p with
  | single u v => simp [preZigzagToAltZigzagImage]
  | cons u v rest ih => simp [preZigzagToAltZigzagImage, ih]

private theorem imageMorphism_dagger_map_iff
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) {X Y : B} (u : X ⟶ Y) :
    N.imageMorphism ((N.map u)†) ↔ ZigzagDagger.IsIdHom u := by
  let _ := bijectiveObj_of_isFreeOver hN
  let e := strictDaggerIsoOfIsFreeOver hN
  have _ : e.hom.IsDagger := e.isDagger_hom
  have hcomp : N ⋙ e.hom = ZigzagDagger.incl B := comp_strictDaggerIsoOfIsFreeOver_hom hN
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (Functor.imageMorphism_iff_of_bijective N).mp h
    have hmap : e.hom.map ((N.map u)†) = e.hom.map (N.map v) := congrArg e.hom.map hv
    rw [Functor.IsDagger.map_dagger] at hmap
    have h1 := Functor.congr_hom hcomp u
    have h2 := Functor.congr_hom hcomp v
    have h1' : e.hom.map (N.map u) =
        eqToHom (Functor.congr_obj hcomp X) ≫ (ZigzagDagger.incl B).map u ≫
          eqToHom (Functor.congr_obj hcomp Y).symm := by simpa using h1
    have h2' : e.hom.map (N.map v) =
        eqToHom (Functor.congr_obj hcomp Y) ≫ (ZigzagDagger.incl B).map v ≫
          eqToHom (Functor.congr_obj hcomp X).symm := by simpa using h2
    rw [h1', h2'] at hmap
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_eqToHom, Category.assoc] at hmap
    have hcancel : ((ZigzagDagger.incl B).map u)† = (ZigzagDagger.incl B).map v := by
      have hL := congrArg (fun k ↦ eqToHom (Functor.congr_obj hcomp Y).symm ≫ k ≫
        eqToHom (Functor.congr_obj hcomp X)) hmap
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp] using hL
    have hzig : zigzagDaggerZig (((ZigzagDagger.incl B).map u)†) := by
      rw [hcancel]
      exact zigzagDaggerZig_incl_map v
    exact (zigzagDaggerZig_dagger_incl_map_iff u).mp hzig
  · intro h
    rw [ZigzagDagger.isIdHom_iff] at h
    rcases h with ⟨h, rfl⟩
    subst h
    exact (Functor.imageMorphism_iff_of_bijective N).mpr ⟨𝟙 X, by simp⟩

private theorem headTrueZig_preZigzagToAltZigzagImage
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) {A C : B} (p : ZigzagDagger.PreZigzag B A C) :
    (preZigzagToAltZigzagImage N p).HeadTrueZig N.imageMorphism ↔ ¬ p.headIsId := by
  cases p with
  | single u v =>
    simp [preZigzagToAltZigzagImage, Functor.imageMorphism_map, imageMorphism_dagger_map_iff hN u]
  | cons u v rest =>
    simp [preZigzagToAltZigzagImage, Functor.imageMorphism_map, imageMorphism_dagger_map_iff hN u]

private theorem isZigzagDecomp_preZigzagToAltZigzagImage
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) {A C : B} (p : ZigzagDagger.PreZigzag B A C) :
    (preZigzagToAltZigzagImage N p).IsZigzagDecomp N.imageMorphism ↔ p.IsNormal := by
  induction p with
  | single u v =>
    simp [preZigzagToAltZigzagImage, Functor.imageMorphism_map]
  | cons u v rest ih =>
    simp only [preZigzagToAltZigzagImage, AltZigzag.isZigzagDecomp_cons,
      ZigzagDagger.PreZigzag.isNormal_cons, Functor.imageMorphism_map, true_and,
      DaggerCategory.dagger_dagger, headTrueZig_preZigzagToAltZigzagImage hN, ih,
      imageMorphism_dagger_map_iff hN v]

private theorem exists_preZigzag_of_isZigzagDecomp_imageMorphism
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) {A C : B}
    {q : AltZigzag D (N.obj A) (N.obj C)} (hq : q.IsZigzagDecomp N.imageMorphism) :
    ∃ p : ZigzagDagger.PreZigzag B A C, preZigzagToAltZigzagImage N p = q := by
  let _ := bijectiveObj_of_isFreeOver hN
  have hsurj := (bijective_obj_of_isFreeOver hN).surjective
  suffices ∀ {X Y : D} (q : AltZigzag D X Y), q.IsZigzagDecomp N.imageMorphism →
      ∀ (A C : B) (hA : N.obj A = X) (hC : N.obj C = Y),
        ∃ p : ZigzagDagger.PreZigzag B A C,
          HEq (preZigzagToAltZigzagImage N p) q by
    obtain ⟨p, hp⟩ := this q hq A C rfl rfl
    exact ⟨p, eq_of_heq hp⟩
  intro X Y q' hq'
  induction q' with
  | @single X' M' Y' z w =>
    intro A C hA hC
    subst hA; subst hC
    obtain ⟨M₀, rfl⟩ := hsurj M'
    rw [AltZigzag.isZigzagDecomp_single] at hq'
    rcases hq' with ⟨hz, hw⟩
    obtain ⟨u, rfl⟩ := (Functor.imageMorphism_iff_of_bijective N).mp hz
    obtain ⟨v, hv⟩ := (Functor.imageMorphism_iff_of_bijective N).mp hw
    have hw_eq : w = (N.map v)† :=
      (DaggerCategory.dagger_dagger w).symm.trans (congrArg DaggerCategory.dagger hv)
    subst hw_eq
    exact ⟨.single u v, .rfl⟩
  | @cons X' M' Z' Y' z w rest ih =>
    intro A C hA hC
    subst hA; subst hC
    obtain ⟨M₀, rfl⟩ := hsurj M'
    obtain ⟨Z₀, rfl⟩ := hsurj Z'
    rw [AltZigzag.isZigzagDecomp_cons] at hq'
    rcases hq' with ⟨hz, ⟨hw, _⟩, _, hrest⟩
    obtain ⟨u, rfl⟩ := (Functor.imageMorphism_iff_of_bijective N).mp hz
    obtain ⟨v, hv⟩ := (Functor.imageMorphism_iff_of_bijective N).mp hw
    have hw_eq : w = (N.map v)† :=
      (DaggerCategory.dagger_dagger w).symm.trans (congrArg DaggerCategory.dagger hv)
    subst hw_eq
    obtain ⟨p_rest, hp_rest⟩ := ih hrest Z₀ C rfl rfl
    cases eq_of_heq hp_rest
    exact ⟨.cons u v p_rest, .rfl⟩

/-- Proposition `\label{prop:free-to-zigzag}` (`main.tex:1088–1109`): every free dagger category
`(D, †, N)` over `B` carries a canonical zigzag structure whose zig morphisms are `N.imageMorphism`
(the morphisms in the image of `N`). Declared as a non-global `def`. -/
@[instance_reducible]
noncomputable def zigzagStructureOfIsFreeOver
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) : ZigzagStructure D where
  zig := N.imageMorphism
  zig_id X := by
    let _ := bijectiveObj_of_isFreeOver hN
    exact (Functor.instIsMultiplicativeImageMorphism N).id_mem X
  zig_comp {X Y Z} f g hf hg := by
    let _ := bijectiveObj_of_isFreeOver hN
    exact (Functor.instIsMultiplicativeImageMorphism N).comp_mem f g hf hg
  existsUnique_decomp {X Y} f := by
    let _ := bijectiveObj_of_isFreeOver hN
    obtain ⟨A, rfl⟩ := (bijective_obj_of_isFreeOver hN).surjective X
    obtain ⟨C, rfl⟩ := (bijective_obj_of_isFreeOver hN).surjective Y
    let e := strictDaggerIsoOfIsFreeOver hN
    have hcomp : N ⋙ e.hom = ZigzagDagger.incl B :=
      comp_strictDaggerIsoOfIsFreeOver_hom hN
    have hA : e.hom.obj (N.obj A) = ZigzagDagger.mk A := Functor.congr_obj hcomp A
    have hC : e.hom.obj (N.obj C) = ZigzagDagger.mk C := Functor.congr_obj hcomp C
    let φ : ZigzagDagger.mk A ⟶ ZigzagDagger.mk C :=
      eqToHom hA.symm ≫ e.hom.map f ≫ eqToHom hC
    have hinv_obj (Z : B) : e.inv.obj (ZigzagDagger.mk Z) = N.obj Z :=
      (Functor.congr_obj (strictDaggerIsoOfIsFreeOver_inv hN) ⟨Z⟩).trans
        (ZigzagDagger.lift_obj N ⟨Z⟩)
    have he_inv_φ : e.inv.map φ =
        eqToHom (hinv_obj A) ≫ f ≫ eqToHom (hinv_obj C).symm := by
      have hcongr := Functor.congr_hom e.hom_inv_id f
      dsimp at hcongr
      simp only [φ, Functor.map_comp, eqToHom_map, hcongr, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans]
    have h_lift_φ : (ZigzagDagger.lift N).map φ = f := by
      have h1 := Functor.congr_hom (strictDaggerIsoOfIsFreeOver_inv hN).symm φ
      rw [h1, he_inv_φ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      change eqToHom rfl ≫ f ≫ eqToHom rfl = f
      simp
    let p₀ := (ZigzagDagger.normalForm φ).1
    have hp₀_norm : p₀.IsNormal := (ZigzagDagger.normalForm φ).2
    have h_eval_p₀ : p₀.eval N = f := by
      rw [← ZigzagDagger.lift_map_homMk N p₀, ZigzagDagger.homMk_normalForm φ, h_lift_φ]
    refine ⟨preZigzagToAltZigzagImage N p₀,
      ⟨(isZigzagDecomp_preZigzagToAltZigzagImage hN p₀).mpr hp₀_norm,
        (compVal_preZigzagToAltZigzagImage N p₀).trans h_eval_p₀⟩, ?_⟩
    rintro q ⟨hqDec, hqVal⟩
    obtain ⟨p, rfl⟩ := exists_preZigzag_of_isZigzagDecomp_imageMorphism hN hqDec
    have hp_norm : p.IsNormal := (isZigzagDecomp_preZigzagToAltZigzagImage hN p).mp hqDec
    have h_lift_p : (ZigzagDagger.lift N).map (ZigzagDagger.homMk p) =
        (ZigzagDagger.lift N).map φ := by
      rw [ZigzagDagger.lift_map_homMk, ← compVal_preZigzagToAltZigzagImage N p, hqVal, h_lift_φ]
    have h_inv_faithful : e.inv.Faithful :=
      Functor.Faithful.of_comp_iso (G := e.hom) (H := 𝟭 (ZigzagDagger B))
        (eqToIso e.inv_hom_id)
    have h_lift_faithful : (ZigzagDagger.lift N).Faithful := by
      rw [← strictDaggerIsoOfIsFreeOver_inv hN]
      exact h_inv_faithful
    have h_homMk : ZigzagDagger.homMk p = φ :=
      (ZigzagDagger.lift N).map_injective h_lift_p
    have hp_eq : p = p₀ :=
      (zigzagDagger_existsUnique_normalForm φ).unique ⟨hp_norm, h_homMk⟩
        ⟨hp₀_norm, ZigzagDagger.homMk_normalForm φ⟩
    exact congrArg (preZigzagToAltZigzagImage N) hp_eq

/-- The zig morphisms of `zigzagStructureOfIsFreeOver hN` are definitionally `N.imageMorphism`.
-/
@[simp] theorem zigzagStructureOfIsFreeOver_zig
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    (zigzagStructureOfIsFreeOver hN).zig = N.imageMorphism := by rfl

/-- Extensionality for `ZigzagStructure D`: equality is determined by `zig`. -/
theorem zigzagStructure_ext {D : Type u} [DaggerCategory.{v} D] {z₁ z₂ : ZigzagStructure D}
    (h : ∀ {X Y : D} (f : X ⟶ Y), z₁.zig f ↔ z₂.zig f) : z₁ = z₂ :=
  ZigzagStructure.ext h

/-- Corollary (`main.tex:1111–1114`): the zigzag structure on `ZigzagDagger B` induced by
`isFreeOver_zigzagDaggerIncl B` coincides with the canonical `instZigzagStructureZigzagDagger B`.
-/
theorem zigzagStructureOfIsFreeOver_zigzagDaggerIncl (B : Type u) [Category.{v} B] :
    zigzagStructureOfIsFreeOver (isFreeOver_zigzagDaggerIncl B) =
      instZigzagStructureZigzagDagger B := by
  let _ := bijectiveObj_of_isFreeOver (isFreeOver_zigzagDaggerIncl B)
  apply zigzagStructure_ext
  intro X Y φ
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  rw [zigzagStructureOfIsFreeOver_zig]
  have himg := Functor.imageMorphism_iff_of_bijective (ZigzagDagger.incl B)
    (X' := X) (Y' := Y) (g := φ)
  exact himg.trans (zigzagDaggerZig_iff (φ := φ)).symm

/-- Theorem `\label{thm:free=zigzag}` (`main.tex:1118–1119`): a dagger category `(D, †)` is free
if and only if it admits a `ZigzagStructure`. -/
theorem isFree_iff_nonempty_zigzagStructure {D : Type u} [DaggerCategory.{v} D] :
    IsFree D ↔ Nonempty (ZigzagStructure D) := by
  rw [isFree_iff]
  constructor
  · rintro ⟨B, _, N, hN⟩
    exact ⟨zigzagStructureOfIsFreeOver hN⟩
  · rintro ⟨z⟩
    let _ := z
    exact ⟨ZigCat D, inferInstance, inclZig D, isFreeOver_inclZig D⟩

/-- Proposition (`main.tex:1123–1126`): passing from a zigzag dagger category `(D, †, z)` to its
free base `inclZig D : ZigCat D ⥤ D` and back via `zigzagStructureOfIsFreeOver` recovers `z`
strictly. -/
theorem zigzagStructureOfIsFreeOver_inclZig (D : Type u) [DaggerCategory.{v} D]
    [z : ZigzagStructure D] :
    zigzagStructureOfIsFreeOver (isFreeOver_inclZig D) = z := by
  let _ := bijectiveObj_of_isFreeOver (isFreeOver_inclZig D)
  apply zigzagStructure_ext
  intro X Y f
  rw [zigzagStructureOfIsFreeOver_zig]
  have himg := Functor.imageMorphism_iff_of_bijective (inclZig D)
    (X' := ⟨X⟩) (Y' := ⟨Y⟩) (g := f)
  exact himg.trans ⟨by rintro ⟨g, rfl⟩; exact g.property, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- The zig morphism class of `zigzagStructureOfIsFreeOver (isFreeOver_inclZig D)` equals `z.zig`.
-/
theorem zigzagStructureOfIsFreeOver_inclZig_zig (D : Type u) [DaggerCategory.{v} D]
    [z : ZigzagStructure D] :
    (zigzagStructureOfIsFreeOver (isFreeOver_inclZig D)).zig = z.zig :=
  congrArg (fun zz : ZigzagStructure D ↦ zz.zig) (zigzagStructureOfIsFreeOver_inclZig D)

/-- Proposition (`main.tex:1128–1131`): for a free dagger category `(D, †, N)` equipped with
`zigzagStructureOfIsFreeOver hN`, the zig subcategory `ZigCat D` is strictly isomorphic to the
image subcategory `N.ImageCategory`. -/
noncomputable def zigCatStrictCatIsoImageCategory
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ := zigzagStructureOfIsFreeOver hN
    let _ := bijectiveObj_of_isFreeOver hN
    StrictCatIso (ZigCat D) N.ImageCategory :=
  let _ := zigzagStructureOfIsFreeOver hN
  let _ := bijectiveObj_of_isFreeOver hN
  { hom :=
      { obj := fun X ↦ ⟨X.obj⟩
        map := fun f ↦ ⟨f.hom, f.property⟩
        map_id := fun _ ↦ WideSubcategory.hom_ext _ rfl
        map_comp := fun _ _ ↦ WideSubcategory.hom_ext _ rfl }
    inv :=
      { obj := fun X ↦ ⟨X.obj⟩
        map := fun f ↦ ⟨f.hom, f.property⟩
        map_id := fun _ ↦ WideSubcategory.hom_ext _ rfl
        map_comp := fun _ _ ↦ WideSubcategory.hom_ext _ rfl }
    hom_inv_id := by rfl
    inv_hom_id := by rfl }

/-- Compatibility of `zigCatStrictCatIsoImageCategory hN` with the inclusion functors into `D`.
-/
@[simp] theorem zigCatStrictCatIsoImageCategory_hom_comp_imageIncl
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ := zigzagStructureOfIsFreeOver hN
    let _ := bijectiveObj_of_isFreeOver hN
    (zigCatStrictCatIsoImageCategory hN).hom ⋙ N.imageIncl = inclZig D := by
  rfl

/-- Compatibility of `(zigCatStrictCatIsoImageCategory hN).inv` with the inclusion functors into
`D`. -/
@[simp] theorem zigCatStrictCatIsoImageCategory_inv_comp_inclZig
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ := zigzagStructureOfIsFreeOver hN
    let _ := bijectiveObj_of_isFreeOver hN
    (zigCatStrictCatIsoImageCategory hN).inv ⋙ inclZig D = N.imageIncl := by
  rfl

/-- Proposition (`main.tex:1128–1131`): for a free dagger category `(D, †, N)` over `B` equipped
with `zigzagStructureOfIsFreeOver hN`, the zig subcategory `ZigCat D` is strictly isomorphic to
the base category `B`. -/
noncomputable def zigCatStrictCatIsoBase
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ := zigzagStructureOfIsFreeOver hN
    StrictCatIso (ZigCat D) B :=
  let _ := zigzagStructureOfIsFreeOver hN
  (zigCatStrictCatIsoImageCategory hN).trans (imageFactorStrictCatIsoOfIsFreeOver hN).symm

/-- Precomposing `inclZig D` with `(zigCatStrictCatIsoBase hN).inv` recovers the base functor `N`.
-/
@[simp] theorem zigCatStrictCatIsoBase_inv_comp_inclZig
    {D : Type u₁} [DaggerCategory.{v₁} D] {B : Type u₂} [Category.{v₂} B]
    {N : B ⥤ D} (hN : IsFreeOver N) :
    let _ := zigzagStructureOfIsFreeOver hN
    (zigCatStrictCatIsoBase hN).inv ⋙ inclZig D = N := by
  let _ := zigzagStructureOfIsFreeOver hN
  simp only [zigCatStrictCatIsoBase, StrictCatIso.trans_inv, StrictCatIso.symm_inv, Functor.assoc,
    zigCatStrictCatIsoImageCategory_inv_comp_inclZig, imageFactorStrictCatIsoOfIsFreeOver_hom,
    Functor.imageFactor_comp_imageIncl]

end FreeToZigzag

end Papers.arxiv_2609_14285
