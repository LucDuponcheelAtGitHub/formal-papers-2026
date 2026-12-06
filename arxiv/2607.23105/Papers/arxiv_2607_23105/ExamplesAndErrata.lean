module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "The factorization
   system of a radical on a homological category", arXiv:2607.23105,
   https://arxiv.org/abs/2607.23105. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23105.Defs
public import Papers.arxiv_2607_23105.HomologicalPrelims
public import Papers.arxiv_2607_23105.RadicalFactorization
public import PaperLib.CategoryTheory.RegularCategory.Homological
public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Subobject.WellPowered
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.GroupTheory.Torsion

/-!
# Torsion Radical Example and Counterexample to Literal Theorem 3.1

This module provides two concrete constructions in `AddCommGrpCat.{0}` and its full subcategory of
torsion-free abelian groups:

1. The classical torsion radical `torsionRadical` on `AddCommGrpCat.{0}`, proved to be a
   nontrivial idempotent radical (`ℤ` is torsion-free while `ZMod 2` is not), together with
   completeness and well-poweredness of `AddCommGrpCat.{0}` and concrete non-vacuity
   instantiations of Lemma 4.1 (`isHomological_tfAb`), Theorem 4.4
   (`torsionRadical_factorization_of_complete_wellPowered`), and Theorem 4.9
   (`torsionRadical_factorization_of_isIdempotent`).
2. A concrete counterexample in torsion-free abelian groups
   `TfAb := torsionRadical.TorsionFree` disproving the literal normality clause of Theorem 3.1
   (`Factorization_system.tex:281`): the subgroups `ℤ(1, 0)` and `ℤ(1, 2)` of `ℤ × ℤ` are disjoint
   normal subobjects in the homological category `TfAb`, yet the unique induced monomorphism
   `t : ℤ × ℤ ⟶ ℤ × ℤ`, `(a, b) ↦ (a + b, 2b)`, is not a normal monomorphism in `TfAb`.

## Main declarations
- `Papers.arxiv_2607_23105.torsionRadical`
- `Papers.arxiv_2607_23105.torsionRadical_isIdempotent`
- `Papers.arxiv_2607_23105.torsionFree_int`,
  `Papers.arxiv_2607_23105.torsionFree_int_prod_int`,
  `Papers.arxiv_2607_23105.not_torsionFree_zmod_two`
- `Papers.arxiv_2607_23105.wellPowered_addCommGrpCat`
- `Papers.arxiv_2607_23105.torsionRadical_factorization_of_complete_wellPowered`
- `Papers.arxiv_2607_23105.torsionRadical_factorization_of_isIdempotent`
- `Papers.arxiv_2607_23105.TfAb`, `Papers.arxiv_2607_23105.isHomological_tfAb`
- `Papers.arxiv_2607_23105.zObj`, `Papers.arxiv_2607_23105.z2Obj`,
  `Papers.arxiv_2607_23105.m₁`, `Papers.arxiv_2607_23105.m₂`
- `Papers.arxiv_2607_23105.isNormalMono_m₁`, `Papers.arxiv_2607_23105.isNormalMono_m₂`,
  `Papers.arxiv_2607_23105.isZero_pullback_m₁_m₂`
- `Papers.arxiv_2607_23105.prodDescCounterexample`,
  `Papers.arxiv_2607_23105.leftIncl_comp_prodDescCounterexample`,
  `Papers.arxiv_2607_23105.rightIncl_comp_prodDescCounterexample`,
  `Papers.arxiv_2607_23105.not_isNormalMono_prodDescCounterexample`
- `Papers.arxiv_2607_23105.not_forall_isNormalMono_prod_desc_in_homological_category`

## Source correspondence
- `Factorization_system.tex` Section 3: Theorem 3.1 (lines 275--282)
- `Factorization_system.tex` Section 4: Lemma 4.1, Theorem 4.4, Theorem 4.9

## Formalization Notes
- Theorem 3.1 (`Factorization_system.tex:281`): disproved in its literal
  normality clause via `TfAb`, `m₁(a) = (a, 0)`, `m₂(b) = (b, 2b)`.
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits

section TorsionRadical

private def torsionMapHom {A B : AddCommGrpCat.{0}} (f : A ⟶ B) :
    AddCommGroup.torsion A →+ AddCommGroup.torsion B where
  toFun x := ⟨f.hom x.1, f.hom.isOfFinAddOrder x.2⟩
  map_zero' := Subtype.ext (map_zero f.hom)
  map_add' x y := Subtype.ext (map_add f.hom x.1 y.1)

private def torsionFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (AddCommGroup.torsion A)
  map f := AddCommGrpCat.ofHom (torsionMapHom f)
  map_id _ := AddCommGrpCat.ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ Subtype.ext rfl

private def torsionInclusion : torsionFunctor ⟶ 𝟭 AddCommGrpCat.{0} where
  app A := AddCommGrpCat.ofHom (AddCommGroup.torsion A).subtype
  naturality _ _ _ := AddCommGrpCat.ext fun _ ↦ rfl

private lemma mono_torsionInclusion (A : AddCommGrpCat.{0}) :
    Mono (torsionInclusion.app A) where
  right_cancellation {Z} _ _ hgh :=
    AddCommGrpCat.ext fun z ↦ Subtype.ext (congrArg (fun k : Z ⟶ A ↦ k z) hgh)

private lemma isNormalMono_torsionInclusion (A : AddCommGrpCat.{0}) :
    IsNormalMono (torsionInclusion.app A) :=
  ⟨AddCommGrpCat.normalMono (torsionInclusion.app A) (mono_torsionInclusion A)⟩

private lemma torsionInclusion_comp_quotMk (A : AddCommGrpCat.{0}) :
    torsionInclusion.app A ≫
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddCommGroup.torsion A)) = 0 := by
  apply AddCommGrpCat.ext
  intro x
  exact (QuotientAddGroup.eq_zero_iff x.1).mpr x.2

private def isColimit_quotientTorsion (A : AddCommGrpCat.{0}) :
    IsColimit (CokernelCofork.ofπ
      (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddCommGroup.torsion A)))
      (torsionInclusion_comp_quotMk A)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {Z'} g' hg' ↦ AddCommGrpCat.ofHom (QuotientAddGroup.lift (AddCommGroup.torsion A) g'.hom
      fun x hx ↦ congrArg (fun k : torsionFunctor.obj A ⟶ Z' ↦ k ⟨x, hx⟩) hg'))
    (fun _ _ ↦ AddCommGrpCat.ext fun _ ↦ rfl)
    (fun {Z'} _ _ _ hm ↦ AddCommGrpCat.ext fun q ↦ QuotientAddGroup.induction_on q fun a ↦
      congrArg (fun k : A ⟶ Z' ↦ k a) hm)

private lemma isOfFinAddOrder_eq_zero_in_quotientTorsion {A : Type} [AddCommGroup A]
    {q : A ⧸ AddCommGroup.torsion A} (hq : IsOfFinAddOrder q) : q = 0 := by
  refine QuotientAddGroup.induction_on q (fun a ha ↦ ?_) hq
  obtain ⟨m, hm_pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ha
  have hma : m • a ∈ AddCommGroup.torsion A := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simpa [map_nsmul] using hm
  obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hma
  refine (QuotientAddGroup.eq_zero_iff a).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m * n, Nat.mul_pos hm_pos hn_pos, ?_⟩)
  rw [mul_nsmul, hn]

private lemma isZero_torsionFunctor_of_isCokernel {A Q : AddCommGrpCat.{0}} {q : A ⟶ Q}
    {w : torsionInclusion.app A ≫ q = 0} (hq : IsColimit (CokernelCofork.ofπ q w)) :
    IsZero (torsionFunctor.obj Q) := by
  let e : Q ≅ AddCommGrpCat.of (A ⧸ AddCommGroup.torsion A) :=
    IsColimit.coconePointUniqueUpToIso hq (isColimit_quotientTorsion A)
  have hsub : Subsingleton (torsionFunctor.obj Q) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.1 = 0 := by
      have hfin : IsOfFinAddOrder (e.hom.hom x.1) := e.hom.hom.isOfFinAddOrder x.2
      have heq : e.hom.hom x.1 = 0 := isOfFinAddOrder_eq_zero_in_quotientTorsion hfin
      have hinv := congrArg e.inv.hom heq
      simpa using hinv
    have hy : y.1 = 0 := by
      have hfin : IsOfFinAddOrder (e.hom.hom y.1) := e.hom.hom.isOfFinAddOrder y.2
      have heq : e.hom.hom y.1 = 0 := isOfFinAddOrder_eq_zero_in_quotientTorsion hfin
      have hinv := congrArg e.inv.hom heq
      simpa using hinv
    rw [hx, hy]
  exact @AddCommGrpCat.isZero_of_subsingleton (torsionFunctor.obj Q) hsub

/-- The classical torsion radical `(T, μ)` on the abelian (hence homological) category
`AddCommGrpCat.{0}`, sending an abelian group `A` to its torsion subgroup `AddCommGroup.torsion A`
with the canonical inclusion `μ_A : AddCommGroup.torsion A ↪ A`. -/
@[nolint defsWithUnderscore]
noncomputable def torsionRadical :
    HomologicalRadical AddCommGrpCat.{0} (isHomological_of_abelian AddCommGrpCat.{0}) where
  R := torsionFunctor
  μ := torsionInclusion
  isNormalMono_μ := isNormalMono_torsionInclusion
  isZero_R_of_isCokernel := isZero_torsionFunctor_of_isCokernel

/-- The torsion radical on `AddCommGrpCat.{0}` is idempotent: every element of the torsion
subgroup is already torsion, so `μ_{T(A)}` is an isomorphism. -/
theorem torsionRadical_isIdempotent : torsionRadical.IsIdempotent := by
  rw [HomologicalRadical.isIdempotent_iff_isIso_μ_R]
  intro A
  let invHom : AddCommGroup.torsion A →+ AddCommGroup.torsion (AddCommGroup.torsion A) :=
    { toFun := fun x ↦ ⟨x, by
        obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, Subtype.ext hn⟩⟩
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  exact ⟨⟨AddCommGrpCat.ofHom invHom,
    AddCommGrpCat.ext fun _ ↦ Subtype.ext rfl,
    AddCommGrpCat.ext fun _ ↦ rfl⟩⟩

private lemma isZero_torsion_of_torsionFree {A : Type} [AddCommGroup A]
    (hA : ∀ x : A, ∀ n : ℕ, 0 < n → n • x = 0 → x = 0) :
    torsionRadical.torsionFree (AddCommGrpCat.of A) := by
  have hsub : Subsingleton (torsionRadical.R.obj (AddCommGrpCat.of A)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    obtain ⟨m, hm_pos, hm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp x.2
    obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp y.2
    rw [hA x.1 m hm_pos hm, hA y.1 n hn_pos hn]
  exact @AddCommGrpCat.isZero_of_subsingleton (torsionRadical.R.obj (AddCommGrpCat.of A)) hsub

/-- The group of integers `ℤ` is torsion-free for `torsionRadical`. -/
theorem torsionFree_int : torsionRadical.torsionFree (AddCommGrpCat.of ℤ) :=
  isZero_torsion_of_torsionFree fun x n hn hnx ↦ by
    have hmul : (n : ℤ) * x = 0 := by simpa [zsmul_eq_mul] using hnx
    rcases mul_eq_zero.mp hmul with h | h
    · omega
    · exact h

/-- The group `ℤ × ℤ` is torsion-free for `torsionRadical`. -/
theorem torsionFree_int_prod_int : torsionRadical.torsionFree (AddCommGrpCat.of (ℤ × ℤ)) :=
  isZero_torsion_of_torsionFree fun x n hn hnx ↦ by
    have h1 : (n : ℤ) * x.1 = 0 := by
      have := congrArg Prod.fst hnx
      simpa [zsmul_eq_mul] using this
    have h2 : (n : ℤ) * x.2 = 0 := by
      have := congrArg Prod.snd hnx
      simpa [zsmul_eq_mul] using this
    ext
    · rcases mul_eq_zero.mp h1 with h | h
      · omega
      · exact h
    · rcases mul_eq_zero.mp h2 with h | h
      · omega
      · exact h

/-- The cyclic group `ZMod 2` is not torsion-free for `torsionRadical`, witnessing that
`torsionRadical` is nontrivial. -/
theorem not_torsionFree_zmod_two :
    ¬ torsionRadical.torsionFree (AddCommGrpCat.of (ZMod 2)) := by
  intro htf
  have hsub : Subsingleton (AddCommGroup.torsion (ZMod 2)) :=
    AddCommGrpCat.subsingleton_of_isZero htf
  have h1 : (1 : ZMod 2) ∈ AddCommGroup.torsion (ZMod 2) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, by decide⟩
  have heq : (⟨1, h1⟩ : AddCommGroup.torsion (ZMod 2)) = 0 := Subsingleton.elim _ _
  have h10 : (1 : ZMod 2) = 0 := congrArg Subtype.val heq
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

/-- The category `AddCommGrpCat.{0}` is well-powered, since `ℤ` is a separator in the balanced
category `AddCommGrpCat.{0}` with pullbacks. -/
theorem wellPowered_addCommGrpCat : WellPowered.{0} AddCommGrpCat.{0} := by
  have hsep : IsSeparator (AddCommGrpCat.of ℤ) := by
    rw [isSeparator_def]
    intro X Y f g hfg
    apply AddCommGrpCat.ext
    intro x
    have hx := congrArg (fun k : AddCommGrpCat.of ℤ ⟶ Y ↦ k (1 : ℤ))
      (hfg (AddCommGrpCat.asHom x))
    simpa [AddCommGrpCat.asHom] using hx
  exact wellPowered_of_isSeparator (AddCommGrpCat.of ℤ) hsep

/-- Concrete non-vacuity instantiation of Theorem 4.4 on the complete,
well-powered, homological category `AddCommGrpCat.{0}` with the nontrivial torsion radical
`torsionRadical` (witnessed by `torsionFree_int` and `not_torsionFree_zmod_two`). -/
theorem torsionRadical_factorization_of_complete_wellPowered :
    MorphismProperty.IsOrthogonalFactorization
      ((MorphismProperty.regularEpi torsionRadical.TorsionFree).inverseImage
        torsionRadical.reflector)
      (((MorphismProperty.monomorphisms torsionRadical.TorsionFree).map
        torsionRadical.incl).ullp.urlp) := by
  have : WellPowered.{0} AddCommGrpCat.{0} := wellPowered_addCommGrpCat
  exact isOrthogonalFactorization_of_complete_wellPowered_radical torsionRadical

/-- Concrete non-vacuity instantiation of Theorem 4.9 on `AddCommGrpCat.{0}`
with the nontrivial idempotent radical `torsionRadical`. -/
theorem torsionRadical_factorization_of_isIdempotent :
    MorphismProperty.IsOrthogonalFactorization
        ((MorphismProperty.regularEpi torsionRadical.TorsionFree).inverseImage
          torsionRadical.reflector)
        (((MorphismProperty.monomorphisms torsionRadical.TorsionFree).map
          torsionRadical.incl).ullp.urlp) ∧
      (∀ {A B : AddCommGrpCat.{0}} (f : A ⟶ B),
        (MorphismProperty.regularEpi torsionRadical.TorsionFree).inverseImage
          torsionRadical.reflector f ↔ IsRegularEpi (f ≫ torsionRadical.quotPi B)) ∧
      (∀ {A B : AddCommGrpCat.{0}} (m : A ⟶ B),
        ((MorphismProperty.monomorphisms torsionRadical.TorsionFree).map
          torsionRadical.incl).ullp.urlp m ↔
          Mono m ∧ ∃ θ : torsionRadical.R.obj B ⟶ A, θ ≫ m = torsionRadical.μ.app B) ∧
      (((MorphismProperty.monomorphisms torsionRadical.TorsionFree).map
          torsionRadical.incl).ullp.urlp =
        ((MorphismProperty.regularEpi torsionRadical.TorsionFree).inverseImage
          torsionRadical.reflector).urlp) :=
  factorization_system_of_isIdempotent_radical torsionRadical torsionRadical_isIdempotent

end TorsionRadical

section Theorem31Counterexample

/-- The full subcategory `TfAb` of torsion-free abelian groups. -/
@[nolint defsWithUnderscore]
abbrev TfAb : Type 1 := torsionRadical.TorsionFree

/-- By Lemma 4.1, the category `TfAb` of torsion-free abelian groups is a
homological category. -/
theorem isHomological_tfAb : IsHomological TfAb :=
  isHomological_torsionFree torsionRadical

/-- The object `ℤ` in `TfAb`. -/
@[nolint defsWithUnderscore]
abbrev zObj : TfAb := ⟨AddCommGrpCat.of ℤ, torsionFree_int⟩

/-- The object `ℤ × ℤ` in `TfAb`. -/
@[nolint defsWithUnderscore]
abbrev z2Obj : TfAb := ⟨AddCommGrpCat.of (ℤ × ℤ), torsionFree_int_prod_int⟩

private def m₁Hom : ℤ →+ ℤ × ℤ where
  toFun a := (a, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

private def m₂Hom : ℤ →+ ℤ × ℤ where
  toFun b := (b, 2 * b)
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp [mul_add]

private def fstHom : ℤ × ℤ →+ ℤ where
  toFun p := p.1
  map_zero' := rfl
  map_add' _ _ := rfl

private def sndHom : ℤ × ℤ →+ ℤ where
  toFun p := p.2
  map_zero' := rfl
  map_add' _ _ := rfl

private def q₂Hom : ℤ × ℤ →+ ℤ where
  toFun p := 2 * p.1 - p.2
  map_zero' := by simp
  map_add' p q := by dsimp; ring

private def t₀Hom : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.1 + p.2, 2 * p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> dsimp <;> ring

private def uHom : ℤ →+ ℤ × ℤ where
  toFun k := (0, k)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- The normal inclusion `m₁ : ℤ ⟶ ℤ × ℤ`, `a ↦ (a, 0)` in `TfAb`. -/
@[nolint defsWithUnderscore]
def m₁ : zObj ⟶ z2Obj := ObjectProperty.homMk (AddCommGrpCat.ofHom m₁Hom)

/-- The normal inclusion `m₂ : ℤ ⟶ ℤ × ℤ`, `b ↦ (b, 2b)` in `TfAb`. -/
@[nolint defsWithUnderscore]
def m₂ : zObj ⟶ z2Obj := ObjectProperty.homMk (AddCommGrpCat.ofHom m₂Hom)

private def fstTf : z2Obj ⟶ zObj := ObjectProperty.homMk (AddCommGrpCat.ofHom fstHom)

private def sndTf : z2Obj ⟶ zObj := ObjectProperty.homMk (AddCommGrpCat.ofHom sndHom)

private def q₂Tf : z2Obj ⟶ zObj := ObjectProperty.homMk (AddCommGrpCat.ofHom q₂Hom)

private def t₀Tf : z2Obj ⟶ z2Obj := ObjectProperty.homMk (AddCommGrpCat.ofHom t₀Hom)

private def uTf : zObj ⟶ z2Obj := ObjectProperty.homMk (AddCommGrpCat.ofHom uHom)

private lemma m₁_comp_sndTf : m₁ ≫ sndTf = 0 := by
  apply ObjectProperty.hom_ext
  apply AddCommGrpCat.ext
  intro a
  rfl

private lemma m₂_comp_q₂Tf : m₂ ≫ q₂Tf = 0 := by
  apply ObjectProperty.hom_ext
  apply AddCommGrpCat.ext
  intro b
  exact sub_self (2 * (b : ℤ))

/-- The inclusion `m₁ : ℤ ⟶ ℤ × ℤ`, `a ↦ (a, 0)`, is a normal monomorphism in `TfAb`, being the
kernel of the second projection `(x, y) ↦ y`. -/
theorem isNormalMono_m₁ : IsNormalMono m₁ := by
  refine ⟨{ Z := zObj, g := sndTf, w := m₁_comp_sndTf, isLimit := ?_ }⟩
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} k _ ↦ ObjectProperty.homMk (AddCommGrpCat.ofHom (fstHom.comp k.hom.hom)))
    (fun {W} k hk ↦ ?_)
    (fun {W} k _ v hv ↦ ?_)
  · apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    have hw : (k.hom w).2 = 0 := by
      have h := congrArg (fun f : W ⟶ zObj ↦ f.hom w) hk
      exact h
    exact Prod.ext rfl hw.symm
  · apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    exact congrArg (fun f : W ⟶ z2Obj ↦ (f.hom w).1) hv

/-- The inclusion `m₂ : ℤ ⟶ ℤ × ℤ`, `b ↦ (b, 2b)`, is a normal monomorphism in `TfAb`, being the
kernel of `(x, y) ↦ 2x - y`. -/
theorem isNormalMono_m₂ : IsNormalMono m₂ := by
  refine ⟨{ Z := zObj, g := q₂Tf, w := m₂_comp_q₂Tf, isLimit := ?_ }⟩
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} k _ ↦ ObjectProperty.homMk (AddCommGrpCat.ofHom (fstHom.comp k.hom.hom)))
    (fun {W} k hk ↦ ?_)
    (fun {W} k _ v hv ↦ ?_)
  · apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    have hw : 2 * (k.hom w).1 - (k.hom w).2 = 0 := by
      have h := congrArg (fun f : W ⟶ zObj ↦ f.hom w) hk
      exact h
    refine Prod.ext rfl ?_
    change 2 * (k.hom w).1 = (k.hom w).2
    omega
  · apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    exact congrArg (fun f : W ⟶ z2Obj ↦ (f.hom w).1) hv

/-- The pullback intersection of `m₁` and `m₂` in `TfAb` is a zero object. -/
theorem isZero_pullback_m₁_m₂ (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    IsZero (pullback m₁ m₂) := by
  have := hlim
  have hfst : pullback.fst m₁ m₂ = 0 := by
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    let x : ℤ := (pullback.fst m₁ m₂).hom w
    let y : ℤ := (pullback.snd m₁ m₂).hom w
    have hcond := congrArg (fun f : pullback m₁ m₂ ⟶ z2Obj ↦ f.hom w)
      (pullback.condition (f := m₁) (g := m₂))
    have h1 : x = y := congrArg Prod.fst hcond
    have h2 : (0 : ℤ) = 2 * y := congrArg Prod.snd hcond
    change x = 0
    omega
  have hsnd : pullback.snd m₁ m₂ = 0 := by
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro w
    let y : ℤ := (pullback.snd m₁ m₂).hom w
    have hcond := congrArg (fun f : pullback m₁ m₂ ⟶ z2Obj ↦ f.hom w)
      (pullback.condition (f := m₁) (g := m₂))
    have h2 : (0 : ℤ) = 2 * y := congrArg Prod.snd hcond
    change y = 0
    omega
  have hid : 𝟙 (pullback m₁ m₂) = 0 :=
    pullback.hom_ext (by simp [hfst]) (by simp [hsnd])
  exact (IsZero.iff_id_eq_zero _).mpr hid

private def isLimit_Z2_binaryFan :
    IsLimit (BinaryFan.mk fstTf sndTf) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ ObjectProperty.homMk (AddCommGrpCat.ofHom (f.hom.hom.prod g.hom.hom)))
    (fun _ _ ↦ by apply ObjectProperty.hom_ext; exact AddCommGrpCat.ext fun _ ↦ rfl)
    (fun _ _ ↦ by apply ObjectProperty.hom_ext; exact AddCommGrpCat.ext fun _ ↦ rfl)
    (fun f g m hm₁ hm₂ ↦ by
      apply ObjectProperty.hom_ext
      apply AddCommGrpCat.ext
      intro w
      have h1 := congrArg (fun k : _ ⟶ zObj ↦ k.hom w) hm₁
      have h2 := congrArg (fun k : _ ⟶ zObj ↦ k.hom w) hm₂
      exact Prod.ext h1 h2)

private noncomputable def prodIsoZ2 (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    zObj ⨯ zObj ≅ z2Obj :=
  let _ := hlim
  IsLimit.conePointUniqueUpToIso (prodIsProd zObj zObj) isLimit_Z2_binaryFan

private lemma prodIsoZ2_hom_comp_fst (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    (prodIsoZ2 hlim).hom ≫ fstTf = prod.fst :=
  let _ := hlim
  IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd zObj zObj) isLimit_Z2_binaryFan
    ⟨WalkingPair.left⟩

private lemma prodIsoZ2_hom_comp_snd (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    (prodIsoZ2 hlim).hom ≫ sndTf = prod.snd :=
  let _ := hlim
  IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd zObj zObj) isLimit_Z2_binaryFan
    ⟨WalkingPair.right⟩

/-- The induced morphism `t : zObj ⨯ zObj ⟶ z2Obj` sending `(a, b) ↦ (a + b, 2b)` in `TfAb`. -/
@[nolint defsWithUnderscore]
noncomputable def prodDescCounterexample (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    zObj ⨯ zObj ⟶ z2Obj :=
  let _ := hlim
  (prodIsoZ2 hlim).hom ≫ t₀Tf

theorem leftIncl_comp_prodDescCounterexample (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    leftIncl zObj zObj ≫ prodDescCounterexample hlim = m₁ := by
  have := hlim
  have h1 : (leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom) ≫ fstTf = 𝟙 zObj := by
    rw [Category.assoc, prodIsoZ2_hom_comp_fst hlim, leftIncl_fst]
  have h2 : (leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom) ≫ sndTf = 0 := by
    rw [Category.assoc, prodIsoZ2_hom_comp_snd hlim, leftIncl_snd]
  apply ObjectProperty.hom_ext
  apply AddCommGrpCat.ext
  intro a
  have ha1 : ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a).1 = a :=
    congrArg (fun k : zObj ⟶ zObj ↦ k.hom a) h1
  have ha2 : ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a).2 = 0 :=
    congrArg (fun k : zObj ⟶ zObj ↦ k.hom a) h2
  have hval : (leftIncl zObj zObj ≫ prodDescCounterexample hlim).hom a =
      t₀Hom ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a) := rfl
  rw [hval]
  ext
  · change ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a).1 +
        ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a).2 = a
    rw [ha1, ha2, add_zero]
  · change 2 * ((leftIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom a).2 = 0
    rw [ha2, mul_zero]

theorem rightIncl_comp_prodDescCounterexample (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    rightIncl zObj zObj ≫ prodDescCounterexample hlim = m₂ := by
  have := hlim
  have h1 : (rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom) ≫ fstTf = 0 := by
    rw [Category.assoc, prodIsoZ2_hom_comp_fst hlim, rightIncl_fst]
  have h2 : (rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom) ≫ sndTf = 𝟙 zObj := by
    rw [Category.assoc, prodIsoZ2_hom_comp_snd hlim, rightIncl_snd]
  apply ObjectProperty.hom_ext
  apply AddCommGrpCat.ext
  intro b
  have hb1 : ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b).1 = 0 :=
    congrArg (fun k : zObj ⟶ zObj ↦ k.hom b) h1
  have hb2 : ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b).2 = b :=
    congrArg (fun k : zObj ⟶ zObj ↦ k.hom b) h2
  have hval : (rightIncl zObj zObj ≫ prodDescCounterexample hlim).hom b =
      t₀Hom ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b) := rfl
  rw [hval]
  ext
  · change ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b).1 +
        ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b).2 = b
    rw [hb1, hb2, zero_add]
  · change 2 * ((rightIncl zObj zObj ≫ (prodIsoZ2 hlim).hom).hom b).2 = 2 * b
    rw [hb2]

/-- The induced morphism `prodDescCounterexample : zObj ⨯ zObj ⟶ z2Obj` is NOT a normal
monomorphism in `TfAb`, refuting the literal normality assertion in Theorem 3.1.
-/
theorem not_isNormalMono_prodDescCounterexample (hlim : HasFiniteLimits TfAb) :
    let _ := hlim
    ¬ IsNormalMono (prodDescCounterexample hlim) := by
  have := hlim
  dsimp only
  intro ⟨nm⟩
  have hm₁g : m₁ ≫ nm.g = 0 := by
    rw [← leftIncl_comp_prodDescCounterexample hlim, Category.assoc, nm.w, comp_zero]
  have hm₂g : m₂ ≫ nm.g = 0 := by
    rw [← rightIncl_comp_prodDescCounterexample hlim, Category.assoc, nm.w, comp_zero]
  have hg10 : nm.g.hom (1, 0) = 0 :=
    congrArg (fun f : zObj ⟶ nm.Z ↦ f.hom (1 : ℤ)) hm₁g
  have hg12 : nm.g.hom (1, 2) = 0 :=
    congrArg (fun f : zObj ⟶ nm.Z ↦ f.hom (1 : ℤ)) hm₂g
  have h2g01 : (2 : ℕ) • nm.g.hom (0, 1) = 0 := by
    have hsub_eq : (2 : ℕ) • ((0 : ℤ), (1 : ℤ)) = (1, 2) - (1, 0) := by
      ext <;> decide
    calc (2 : ℕ) • nm.g.hom (0, 1)
      _ = nm.g.hom ((2 : ℕ) • ((0 : ℤ), (1 : ℤ))) := (map_nsmul nm.g.hom.hom 2 _).symm
      _ = nm.g.hom ((1, 2) - (1, 0)) := congrArg nm.g.hom hsub_eq
      _ = nm.g.hom (1, 2) - nm.g.hom (1, 0) := map_sub nm.g.hom.hom _ _
      _ = 0 := by rw [hg12, hg10, sub_self]
  have hsubZ : Subsingleton (AddCommGroup.torsion nm.Z.obj) :=
    AddCommGrpCat.subsingleton_of_isZero nm.Z.property
  have hmem : nm.g.hom (0, 1) ∈ AddCommGroup.torsion nm.Z.obj :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by omega, h2g01⟩
  have hg01 : nm.g.hom (0, 1) = 0 :=
    congrArg Subtype.val (Subsingleton.elim (⟨nm.g.hom (0, 1), hmem⟩ :
      AddCommGroup.torsion nm.Z.obj) 0)
  have hug : uTf ≫ nm.g = 0 := by
    apply ObjectProperty.hom_ext
    apply AddCommGrpCat.ext
    intro k
    have hk : uHom k = k • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp [uHom]
    change nm.g.hom (uHom k) = 0
    rw [hk, map_zsmul nm.g.hom.hom k, hg01, smul_zero]
  obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' nm.isLimit uTf hug
  let p : ℤ × ℤ := (v ≫ (prodIsoZ2 hlim).hom).hom (1 : ℤ)
  have hp : t₀Hom p = (0, 1) :=
    congrArg (fun f : zObj ⟶ z2Obj ↦ f.hom (1 : ℤ)) hv
  have h2p : 2 * p.2 = 1 := congrArg Prod.snd hp
  omega

/-- **Disproof of the literal normality clause of Theorem 3.1
(`Factorization_system.tex:281`)**: There exists a homological category `C` (namely `TfAb`,
the category of torsion-free abelian groups) and two disjoint normal monomorphisms
`m₁ : A₁ ⟶ X` and `m₂ : A₂ ⟶ X` (namely `a ↦ (a, 0)` and `b ↦ (b, 2b)` from `ℤ` into `ℤ × ℤ`)
such that the unique induced morphism `t : A₁ ⨯ A₂ ⟶ X` satisfying `leftIncl ≫ t = m₁` and
`rightIncl ≫ t = m₂` is a monomorphism, yet is NOT a normal monomorphism. -/
theorem not_forall_isNormalMono_prod_desc_in_homological_category :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (hC : IsHomological C)
      (A₁ A₂ X : C) (m₁ : A₁ ⟶ X) (m₂ : A₂ ⟶ X),
      let _ := hC.hasFiniteLimits
      IsNormalMono m₁ ∧ IsNormalMono m₂ ∧ IsZero (pullback m₁ m₂) ∧
      (∀ ⦃P : C⦄ (p₁ : P ⟶ A₁) (p₂ : P ⟶ A₂), IsPullback p₁ p₂ m₁ m₂ → IsZero P) ∧
      ∃ t : A₁ ⨯ A₂ ⟶ X,
        leftIncl A₁ A₂ ≫ t = m₁ ∧ rightIncl A₁ A₂ ≫ t = m₂ ∧
        (∀ t' : A₁ ⨯ A₂ ⟶ X,
          leftIncl A₁ A₂ ≫ t' = m₁ → rightIncl A₁ A₂ ≫ t' = m₂ → t' = t) ∧
        Mono t ∧ ¬ IsNormalMono t := by
  let hC : IsHomological TfAb := isHomological_tfAb
  let hlim : HasFiniteLimits TfAb := hC.hasFiniteLimits
  have := hlim
  have hzero : IsZero (pullback m₁ m₂) := isZero_pullback_m₁_m₂ hlim
  have hl : leftIncl zObj zObj ≫ prodDescCounterexample hlim = m₁ :=
    leftIncl_comp_prodDescCounterexample hlim
  have hr : rightIncl zObj zObj ≫ prodDescCounterexample hlim = m₂ :=
    rightIncl_comp_prodDescCounterexample hlim
  have hmono : Mono (prodDescCounterexample hlim) :=
    (mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos hC isNormalMono_m₁ isNormalMono_m₂
      hzero hl hr).1
  have huniq : ∀ t' : zObj ⨯ zObj ⟶ z2Obj,
      leftIncl zObj zObj ≫ t' = m₁ → rightIncl zObj zObj ≫ t' = m₂ →
      t' = prodDescCounterexample hlim := by
    obtain ⟨t₀, _, ht₀_uniq⟩ := existsUnique_prod_desc_of_disjoint_normalMonos hC m₁ m₂
      isNormalMono_m₁ isNormalMono_m₂ hzero
    intro t' hl' hr'
    exact (ht₀_uniq t' ⟨hl', hr'⟩).trans (ht₀_uniq (prodDescCounterexample hlim) ⟨hl, hr⟩).symm
  refine ⟨TfAb, inferInstance, inferInstance, hC, zObj, zObj, z2Obj, m₁, m₂,
    isNormalMono_m₁, isNormalMono_m₂, hzero, ?_, prodDescCounterexample hlim, hl, hr, huniq,
    hmono, not_isNormalMono_prodDescCounterexample hlim⟩
  intro P p₁ p₂ hpb
  exact IsZero.of_iso hzero hpb.isoPullback

end Theorem31Counterexample

end Papers.arxiv_2607_23105
