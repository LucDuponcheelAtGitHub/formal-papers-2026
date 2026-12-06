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
public import Papers.arxiv_2607_23105.TransportFactorization
public import Papers.arxiv_2607_23105.HomologicalPrelims
public import Papers.arxiv_2607_23105.NormalSuprema
public import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization
public import Mathlib.CategoryTheory.Abelian.Basic

import PaperLib.CategoryTheory.RegularCategory.SemiLocalization

/-!
# Radicals and Their Factorization Systems on a Homological Category

This module formalizes Section 4 of Dali Zangurashvili's paper *The factorization system of a
radical on a homological category* (`arXiv:2607.23105`):

1. **Lemma 4.1**: For a radical `rad` on a homological category `C`, the full reflective
   subcategory `rad.TorsionFree` of `R`-torsion-free objects is closed under subobjects, its
   regular epimorphisms are precisely those morphisms that are regular epimorphisms in `C`, and
   `rad.TorsionFree` is itself homological.
2. **Proposition 4.2**: Description of `I⁻¹(RegEpi 𝒳)` as morphisms `f : A ⟶ B` with
   `f ≫ η_B` a regular epimorphism, together with the normal-image criterion `Im f + R(B) = B`
   and its abelian specialization.
3. **Proposition 4.3**: Pullback characterization of `(I⁻¹(RegEpi 𝒳))↓` via Lemma 2.7.
4. **Theorem 4.4**: When `C` is complete, well-powered, and homological, every radical yields an
   orthogonal factorization system `(I⁻¹(RegEpi 𝒳), (H(Mono 𝒳))↑↓)` on `C`.
5. **Proposition 4.7**: The reflection `I ⊣ H` is semi-left-exact if and only if `rad` is
   idempotent.
6. **Proposition 4.8**: When `rad` is idempotent, `(H(Mono 𝒳))↑↓` consists precisely of the
   monomorphisms `m : A ⟶ B` containing `R(B)`.
7. **Theorem 4.9**: When `rad` is idempotent on an arbitrary homological category `C`,
   `(I⁻¹(RegEpi 𝒳), (H(Mono 𝒳))↑↓)` is an orthogonal factorization system on `C`.

## Main declarations
- `Papers.arxiv_2607_23105.torsionFree_of_mono`,
  `Papers.arxiv_2607_23105.isRegularEpi_torsionFree_iff`,
  `Papers.arxiv_2607_23105.isHomological_torsionFree`
- `Papers.arxiv_2607_23105.mem_inverseImage_regularEpi_iff`,
  `Papers.arxiv_2607_23105.mem_inverseImage_regularEpi_iff_sup_eq_top_of_isNormalMono_image`,
  `Papers.arxiv_2607_23105.mem_inverseImage_regularEpi_iff_sup_eq_top_of_abelian`
- `Papers.arxiv_2607_23105.mem_urlp_inverseImage_regularEpi_iff`,
  `Papers.arxiv_2607_23105.mem_urlp_inverseImage_regularEpi_iff_subobject`
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_complete_wellPowered_radical`,
  `Papers.arxiv_2607_23105.urlp_ullp_mono_eq_urlp_inverseImage_regularEpi`
- `Papers.arxiv_2607_23105.isSemiLeftExact_iff_isIdempotent`
- `Papers.arxiv_2607_23105.mem_urlp_ullp_mono_iff_of_isIdempotent`,
  `Papers.arxiv_2607_23105.mem_urlp_ullp_mono_iff_subobject_of_isIdempotent`
- `Papers.arxiv_2607_23105.isOrthogonalFactorization_of_isIdempotent_radical`,
  `Papers.arxiv_2607_23105.factorization_system_of_isIdempotent_radical`

## Source correspondence
- `Factorization_system.tex` Section 4: Lemma 4.1 (lines 379--381),
  Proposition 4.2 (lines 398--400), Proposition 4.3 (lines 415--417),
  Theorem 4.4 (lines 423--425), Proposition 4.7 (lines 444--446),
  Proposition 4.8 (lines 505--507), Theorem 4.9 (lines 522--524).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped ZeroObject

universe w v u

section Lemma41

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {hC : IsHomological C} (rad : HomologicalRadical C hC)

/-- The full subcategory `rad.TorsionFree` of `R`-torsion-free objects is closed under
subobjects. -/
theorem torsionFree_of_mono {X Y : C} (m : X ⟶ Y) [Mono m] (hY : rad.torsionFree Y) :
    rad.torsionFree X := by
  have hzero : rad.μ.app X ≫ m = 0 :=
    rad.μ_comp_eq_zero_of_isZero_R ((rad.torsionFree_iff Y).mp hY) m
  have hμ0 : rad.μ.app X = 0 := (cancel_mono m).mp (by simpa using hzero)
  have : Mono (rad.μ.app X) := rad.mono_μ X
  rw [rad.torsionFree_iff]
  exact IsZero.of_mono_eq_zero (rad.μ.app X) hμ0

private lemma mono_of_mono_incl {X Y : rad.TorsionFree} (f : X ⟶ Y) [Mono f.hom] :
    Mono f where
  right_cancellation g h hgh := by
    apply ObjectProperty.hom_ext
    apply (cancel_mono f.hom).mp
    exact congrArg InducedCategory.Hom.hom hgh

private lemma mono_hom_of_mono {X Y : rad.TorsionFree} (f : X ⟶ Y) [Mono f] :
    Mono f.hom := by
  have : Reflective rad.incl := rad.reflective
  exact rad.incl.map_mono f

private noncomputable def isColimitCoforkOfIsKernelPairOfRegularEpi
    {X Y Z : C} {e : X ⟶ Y} [IsRegularEpi e] {g₁ g₂ : Z ⟶ X}
    (hkp : IsKernelPair e g₁ g₂) : IsColimit (Cofork.ofπ e hkp.w) := by
  let reg := IsRegularEpi.getStruct e
  have : Epi e := reg.epi
  let mkFork (s : Cofork g₁ g₂) : Cofork reg.left reg.right :=
    Cofork.ofπ s.π (by
      let u : reg.W ⟶ Z := hkp.lift reg.left reg.right reg.w
      calc reg.left ≫ s.π = (u ≫ g₁) ≫ s.π := by rw [hkp.lift_fst]
        _ = u ≫ (g₁ ≫ s.π) := Category.assoc _ _ _
        _ = u ≫ (g₂ ≫ s.π) := by rw [s.condition]
        _ = (u ≫ g₂) ≫ s.π := (Category.assoc _ _ _).symm
        _ = reg.right ≫ s.π := by rw [hkp.lift_snd])
  refine Cofork.IsColimit.mk (Cofork.ofπ e hkp.w)
    (fun s ↦ reg.isColimit.desc (mkFork s))
    (fun s ↦ reg.isColimit.fac (mkFork s) WalkingParallelPair.one)
    (fun s m hm ↦ by
      apply (cancel_epi e).mp
      have hfac : e ≫ reg.isColimit.desc (mkFork s) = s.π :=
        reg.isColimit.fac (mkFork s) WalkingParallelPair.one
      exact hm.trans hfac.symm)

/-- **Lemma 4.1 (part 1)**: A morphism in the full subcategory
`rad.TorsionFree` is a regular epimorphism in `rad.TorsionFree` if and only if its underlying
morphism is a regular epimorphism in `C`. -/
theorem isRegularEpi_torsionFree_iff {X Y : rad.TorsionFree} (f : X ⟶ Y) :
    IsRegularEpi f ↔ IsRegularEpi f.hom := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  constructor
  · intro hf
    let fac := Regular.strongEpiMonoFactorisation f.hom
    have hI_tf : rad.torsionFree fac.I :=
      torsionFree_of_mono rad fac.m Y.property
    let I_obj : rad.TorsionFree := ⟨fac.I, hI_tf⟩
    let e' : X ⟶ I_obj := ObjectProperty.homMk fac.e
    let m' : I_obj ⟶ Y := ObjectProperty.homMk fac.m
    have hfac' : e' ≫ m' = f := by
      apply ObjectProperty.hom_ext
      exact fac.fac
    have : Mono m'.hom := fac.m_mono
    have : Mono m' := mono_of_mono_incl rad m'
    have hsq : CommSq e' f m' (𝟙 Y) := ⟨by simp [hfac']⟩
    have : StrongEpi f := inferInstance
    have hlp : HasLiftingProperty f m' := inferInstance
    obtain ⟨⟨l⟩⟩ := hlp.sq_hasLift hsq
    have : IsSplitEpi m' := ⟨⟨⟨l.l, l.fac_right⟩⟩⟩
    have : IsIso m' := isIso_of_mono_of_isSplitEpi m'
    have : IsIso fac.m := by
      change IsIso (rad.incl.map m')
      infer_instance
    have : IsRegularEpi fac.e := inferInstance
    rw [← fac.fac]
    exact isRegularEpi_comp fac.e fac.m
  · intro hf
    let K : C := kernel f.hom
    let k : K ⟶ X.obj := kernel.ι f.hom
    have hK_tf : rad.torsionFree K := torsionFree_of_mono rad k X.property
    let K_obj : rad.TorsionFree := ⟨K, hK_tf⟩
    let k' : K_obj ⟶ X := ObjectProperty.homMk k
    let z' : K_obj ⟶ X := ObjectProperty.homMk 0
    have hw : k ≫ f.hom = 0 := kernel.condition f.hom
    have hw' : k' ≫ f = z' ≫ f := by
      apply ObjectProperty.hom_ext
      change k ≫ f.hom = 0 ≫ f.hom
      simp [hw]
    have hker : IsLimit (KernelFork.ofι k hw) :=
      IsLimit.ofIsoLimit (kernelIsKernel f.hom) (Fork.ext (Iso.refl _) (by simp [k]))
    obtain ⟨hcok⟩ := regularEpi_isCokernel_of_kernel hC hker
    let cf : Cofork k' z' := Cofork.ofπ f hw'
    let mkCok (s : Cofork k' z') : CokernelCofork k :=
      CokernelCofork.ofπ s.π.hom (by
        have h := congrArg InducedCategory.Hom.hom s.condition
        change k ≫ s.π.hom = 0 ≫ s.π.hom at h
        simpa using h)
    have hcolim : IsColimit cf :=
      Cofork.IsColimit.mk cf
        (fun s ↦ ObjectProperty.homMk (hcok.desc (mkCok s)))
        (fun s ↦ by
          apply ObjectProperty.hom_ext
          exact hcok.fac (mkCok s) WalkingParallelPair.one)
        (fun s m hm ↦ by
          have : Epi f.hom := (IsRegularEpi.getStruct f.hom).epi
          apply ObjectProperty.hom_ext
          apply (cancel_epi f.hom).mp
          have hm' : f.hom ≫ m.hom = s.π.hom := congrArg InducedCategory.Hom.hom hm
          rw [hm']
          exact (hcok.fac (mkCok s) WalkingParallelPair.one).symm)
    exact ⟨⟨{ W := K_obj, left := k', right := z', w := hw', isColimit := hcolim }⟩⟩

/-- **Lemma 4.1 (part 2)**: The full reflective subcategory `rad.TorsionFree`
of `R`-torsion-free objects of a homological category `C` is itself a homological category. -/
theorem isHomological_torsionFree : IsHomological rad.TorsionFree := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  have : Reflective rad.incl := rad.reflective
  have hzero : HasZeroObject rad.TorsionFree := Reflective.hasZeroObject rad.incl
  have hfin : HasFiniteLimits rad.TorsionFree := hasFiniteLimits_of_reflective rad.incl
  have hpb : HasPullbacks rad.TorsionFree := inferInstance
  have hproto : IsBournProtomodular rad.TorsionFree :=
    Reflective.isBournProtomodular rad.incl hC.isBournProtomodular
  have hreg : Regular rad.TorsionFree :=
    { toHasFiniteLimits := hfin
      hasCoequalizer_of_isKernelPair := fun {X Y Z} {f g₁ g₂} hkp ↦ by
        have hkpC : IsKernelPair f.hom g₁.hom g₂.hom := hkp.map rad.incl
        let fac := Regular.strongEpiMonoFactorisation f.hom
        have hI_tf : rad.torsionFree fac.I := torsionFree_of_mono rad fac.m Y.property
        let I_obj : rad.TorsionFree := ⟨fac.I, hI_tf⟩
        let e' : X ⟶ I_obj := ObjectProperty.homMk fac.e
        have hge : g₁.hom ≫ fac.e = g₂.hom ≫ fac.e := by
          apply (cancel_mono fac.m).mp
          rw [Category.assoc, Category.assoc, fac.fac]
          exact hkpC.w
        have hge' : g₁ ≫ e' = g₂ ≫ e' := by
          apply ObjectProperty.hom_ext
          exact hge
        have hkp_e : IsKernelPair fac.e g₁.hom g₂.hom :=
          { w := hge
            isLimit' := ⟨PullbackCone.IsLimit.mk _
              (fun s ↦ hkpC.lift s.fst s.snd (by
                calc s.fst ≫ f.hom = (s.fst ≫ fac.e) ≫ fac.m := by
                      rw [Category.assoc, fac.fac]
                  _ = (s.snd ≫ fac.e) ≫ fac.m := by rw [s.condition]
                  _ = s.snd ≫ f.hom := by rw [Category.assoc, fac.fac]))
              (fun s ↦ hkpC.lift_fst _ _ _)
              (fun s ↦ hkpC.lift_snd _ _ _)
              (fun s m hm₁ hm₂ ↦ hkpC.hom_ext
                (by rw [hm₁, hkpC.lift_fst])
                (by rw [hm₂, hkpC.lift_snd]))⟩ }
        have hcolimC : IsColimit (Cofork.ofπ fac.e hge) :=
          isColimitCoforkOfIsKernelPairOfRegularEpi hkp_e
        let cf : Cofork g₁ g₂ := Cofork.ofπ e' hge'
        let mkC (s : Cofork g₁ g₂) : Cofork g₁.hom g₂.hom :=
          Cofork.ofπ s.π.hom (congrArg InducedCategory.Hom.hom s.condition)
        have hcolim : IsColimit cf :=
          Cofork.IsColimit.mk cf
            (fun s ↦ ObjectProperty.homMk (hcolimC.desc (mkC s)))
            (fun s ↦ by
              apply ObjectProperty.hom_ext
              exact hcolimC.fac (mkC s) WalkingParallelPair.one)
            (fun s m hm ↦ by
              have : Epi fac.e := (IsRegularEpi.getStruct fac.e).epi
              apply ObjectProperty.hom_ext
              apply (cancel_epi fac.e).mp
              have hm' : fac.e ≫ m.hom = s.π.hom := congrArg InducedCategory.Hom.hom hm
              rw [hm']
              exact (hcolimC.fac (mkC s) WalkingParallelPair.one).symm)
        exact ⟨⟨⟨cf, hcolim⟩⟩⟩
      regularEpiIsStableUnderBaseChange :=
        { of_isPullback := fun {P X Y S} {f g fst snd} hsq hg ↦ by
            rw [MorphismProperty.regularEpi_iff] at hg ⊢
            rw [isRegularEpi_torsionFree_iff rad] at hg ⊢
            have hsqC := hsq.map rad.incl
            exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback hsqC
              ((MorphismProperty.regularEpi_iff g.hom).mpr hg) } }
  exact IsHomological.mk' hproto

end Lemma41

section Propositions42To44

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {hC : IsHomological C} (rad : HomologicalRadical C hC)

/-- **Proposition 4.2 (part 1)**: A morphism `f : A ⟶ B` in `C` belongs to
`I⁻¹(RegEpi 𝒳)` if and only if the composite `f ≫ η_B` is a regular epimorphism in `C`. -/
theorem mem_inverseImage_regularEpi_iff {A B : C} (f : A ⟶ B) :
    (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector f ↔
      IsRegularEpi (f ≫ rad.quotPi B) := by
  have := hC.regular
  rw [MorphismProperty.inverseImage_iff, MorphismProperty.regularEpi_iff,
    isRegularEpi_torsionFree_iff rad]
  let rf : rad.quotObj A ⟶ rad.quotObj B := (rad.reflector.map f).hom
  have hcomm : rad.quotPi A ≫ rf = f ≫ rad.quotPi B := rad.quotPi_comp_reflector_map f
  have : IsRegularEpi (rad.quotPi A) := rad.isRegularEpi_quotPi A
  change IsRegularEpi rf ↔ IsRegularEpi (f ≫ rad.quotPi B)
  constructor
  · intro _
    rw [← hcomm]
    exact isRegularEpi_comp (rad.quotPi A) rf
  · intro hreg
    have : IsRegularEpi (rad.quotPi A ≫ rf) := by rwa [hcomm]
    exact isRegularEpi_of_comp (rad.quotPi A) rf

/-- **Proposition 4.2 (part 2)**: If `f : A ⟶ B` has a `(RegEpi, Mono)`
factorization `f = e ≫ m` whose image `m : I ⟶ B` is a normal monomorphism, then
`f ∈ I⁻¹(RegEpi 𝒳)` if and only if `Im f + R(B) = B` (i.e., the supremum of `m` and `μ_B` in
`Subobject B` is `⊤`). -/
theorem mem_inverseImage_regularEpi_iff_sup_eq_top_of_isNormalMono_image
    {A B I : C} {f : A ⟶ B} {e : A ⟶ I} {m : I ⟶ B} [IsRegularEpi e]
    (hm : IsNormalMono m) (hfac : e ≫ m = f) :
    (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector f ↔
      IsLUB {@Subobject.mk _ _ _ _ m hm.mono,
        @Subobject.mk _ _ _ _ (rad.μ.app B) (rad.mono_μ B)} ⊤ := by
  have := hC.regular
  rw [mem_inverseImage_regularEpi_iff rad f, ← hfac, Category.assoc]
  have hiff : IsRegularEpi (e ≫ (m ≫ rad.quotPi B)) ↔ IsRegularEpi (m ≫ rad.quotPi B) :=
    ⟨fun h ↦ isRegularEpi_of_comp e (m ≫ rad.quotPi B),
      fun h ↦ isRegularEpi_comp e (m ≫ rad.quotPi B)⟩
  rw [hiff]
  exact isRegularEpi_comp_cokernel_iff_sup_eq_top hC hm (rad.isNormalMono_μ B)
    (rad.isColimitQuotPi B)

end Propositions42To44

section AbelianProp42

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Proposition 4.2 (part 3, abelian specialization)**: If `C` is abelian,
then for every morphism `f : A ⟶ B`, `f ∈ I⁻¹(RegEpi 𝒳)` if and only if `Im f + R(B) = B`. -/
theorem mem_inverseImage_regularEpi_iff_sup_eq_top_of_abelian
    (rad : HomologicalRadical C (isHomological_of_abelian C)) {A B : C} (f : A ⟶ B) :
    (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector f ↔
      IsLUB {Subobject.mk (image.ι f), @Subobject.mk _ _ _ _ (rad.μ.app B) (rad.mono_μ B)} ⊤ := by
  have : IsRegularEpi (factorThruImage f) := by
    have : Epi (factorThruImage f) := inferInstance
    have : StrongEpi (factorThruImage f) := inferInstance
    exact isRegularEpi_of_strongEpi (factorThruImage f)
  have hm : IsNormalMono (image.ι f) := ⟨normalMonoOfMono (image.ι f)⟩
  exact mem_inverseImage_regularEpi_iff_sup_eq_top_of_isNormalMono_image rad hm
    (image.fac f)

end AbelianProp42

section Propositions43To44

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {hC : IsHomological C} (rad : HomologicalRadical C hC)

/-- **Proposition 4.3**: A morphism `m : A ⟶ B` in `C` lies in
`(I⁻¹(RegEpi 𝒳))↓` if and only if `m` is a monomorphism and for every subobject `d : D ↣ B`,
if the pullback `p₁ : A ∩ D ↣ D` of `m` along `d` satisfies `IsRegularEpi (p₁ ≫ η_D)`, then `d`
factors through `m` (`D ⊆ A`). -/
theorem mem_urlp_inverseImage_regularEpi_iff {A B : C} (m : A ⟶ B) :
    ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector).urlp m ↔
      Mono m ∧
        ∀ ⦃D P : C⦄ (d : D ⟶ B) [Mono d] (p₁ : P ⟶ D) (p₂ : P ⟶ A),
          IsPullback p₁ p₂ d m → IsRegularEpi (p₁ ≫ rad.quotPi D) →
            ∃ u : D ⟶ A, u ≫ m = d := by
  have := hC.regular
  have := hC.hasFiniteLimits
  have hN_comp :
      ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage
        rad.reflector).IsStableUnderComposition :=
    { comp_mem := fun {X Y Z} f g hf hg ↦ by
        rw [mem_inverseImage_regularEpi_iff rad] at hf hg ⊢
        let rg : rad.quotObj Y ⟶ rad.quotObj Z := (rad.reflector.map g).hom
        have hrg_comm : rad.quotPi Y ≫ rg = g ≫ rad.quotPi Z :=
          rad.quotPi_comp_reflector_map g
        have heq : (f ≫ g) ≫ rad.quotPi Z = (f ≫ rad.quotPi Y) ≫ rg := by
          rw [Category.assoc, ← hrg_comm, Category.assoc]
        rw [heq]
        have : IsRegularEpi rg := by
          change IsRegularEpi (rad.reflector.map g).hom
          rw [← isRegularEpi_torsionFree_iff rad]
          exact (MorphismProperty.regularEpi_iff _).mp
            ((mem_inverseImage_regularEpi_iff rad g).mpr hg)
        exact isRegularEpi_comp (f ≫ rad.quotPi Y) rg }
  have hN_cancel : ∀ ⦃X Y Z : C⦄ (g : X ⟶ Y) (f : Y ⟶ Z),
      (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector (g ≫ f) →
      (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector f := by
    intro X Y Z g f hgf
    rw [mem_inverseImage_regularEpi_iff rad] at hgf ⊢
    rw [Category.assoc] at hgf
    exact isRegularEpi_of_comp g (f ≫ rad.quotPi Z)
  have hE'_le_N : MorphismProperty.regularEpi C ≤
      (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector := by
    intro X Y e he
    rw [MorphismProperty.regularEpi_iff] at he
    rw [mem_inverseImage_regularEpi_iff rad]
    have : IsRegularEpi (rad.quotPi Y) := rad.isRegularEpi_quotPi Y
    exact isRegularEpi_comp e (rad.quotPi Y)
  have hlem := mem_urlp_iff_isIso_pullback (E' := MorphismProperty.regularEpi C)
    (M' := MorphismProperty.monomorphisms C) hN_cancel hE'_le_N m
  have hle : ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector).urlp ≤
      MorphismProperty.monomorphisms C :=
    urlp_le_right_of_left_le (E' := MorphismProperty.regularEpi C)
      (M' := MorphismProperty.monomorphisms C) hE'_le_N
  constructor
  · intro hm
    have hm_mono : Mono m := hle m hm
    refine ⟨hm_mono, fun D P d hd p₁ p₂ hpb hreg ↦ ?_⟩
    have hp₁_N : (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector p₁ :=
      (mem_inverseImage_regularEpi_iff rad p₁).mpr hreg
    have hp₁_iso : IsIso p₁ := (hlem.mp hm) d p₁ p₂ hd hpb hp₁_N
    refine ⟨inv p₁ ≫ p₂, ?_⟩
    rw [Category.assoc, ← hpb.w, IsIso.inv_hom_id_assoc]
  · rintro ⟨hm_mono, hcond⟩
    rw [hlem]
    intro D P d p₁ p₂ hd hpb hp₁_N
    have : Mono d := hd
    have hp₁_reg : IsRegularEpi (p₁ ≫ rad.quotPi D) :=
      (mem_inverseImage_regularEpi_iff rad p₁).mp hp₁_N
    obtain ⟨u, hu⟩ := hcond d p₁ p₂ hpb hp₁_reg
    have : Mono p₁ := hpb.mono_fst_of_mono
    let s : D ⟶ P := hpb.lift (𝟙 D) u (by simp [hu])
    have hs_sec : s ≫ p₁ = 𝟙 D := hpb.lift_fst _ _ _
    have : IsSplitEpi p₁ := ⟨⟨⟨s, hs_sec⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi p₁

/-- **Proposition 4.3 (`Subobject` phrasing)**: Equivalent subobject-order
formulation of `mem_urlp_inverseImage_regularEpi_iff`. -/
theorem mem_urlp_inverseImage_regularEpi_iff_subobject {A B : C} (m : A ⟶ B) :
    ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector).urlp m ↔
      ∃ hm : Mono m,
        ∀ ⦃D P : C⦄ (d : D ⟶ B) [Mono d] (p₁ : P ⟶ D) (p₂ : P ⟶ A),
          IsPullback p₁ p₂ d m → IsRegularEpi (p₁ ≫ rad.quotPi D) →
            Subobject.mk d ≤ @Subobject.mk _ _ _ _ m hm := by
  rw [mem_urlp_inverseImage_regularEpi_iff rad m]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun D P d hd p₁ p₂ hpb hreg ↦ ?_⟩
    obtain ⟨u, hu⟩ := h d p₁ p₂ hpb hreg
    exact Subobject.mk_le_mk_of_comm u hu
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun D P d hd p₁ p₂ hpb hreg ↦ ?_⟩
    have hle : Subobject.mk d ≤ Subobject.mk m := h d p₁ p₂ hpb hreg
    refine ⟨(Subobject.underlyingIso d).inv ≫ Subobject.ofLE _ _ hle ≫
      (Subobject.underlyingIso m).hom, ?_⟩
    simp

/-- Equality `(H(Mono 𝒳))↑↓ = (I⁻¹(RegEpi 𝒳))↓` for any radical on a homological category. -/
theorem urlp_ullp_mono_eq_urlp_inverseImage_regularEpi :
    ((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp =
      ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector).urlp := by
  have : Regular rad.TorsionFree := (isHomological_torsionFree rad).regular
  exact (urlp_inverseImage_eq_urlp_ullp_map (E := MorphismProperty.regularEpi rad.TorsionFree)
    (M := MorphismProperty.monomorphisms rad.TorsionFree) rad.adj).symm

/-- **Theorem 4.4**: Let `C` be a complete, well-powered, homological category
and `rad` a radical on `C`. Then `(I⁻¹(RegEpi 𝒳), (H(Mono 𝒳))↑↓)` is an orthogonal factorization
system on `C` (whose classes are described by Propositions 4.2 and 4.3). -/
theorem isOrthogonalFactorization_of_complete_wellPowered_radical
    [HasLimitsOfSize.{w, w} C] [LocallySmall.{w} C] [WellPowered.{w} C] :
    IsOrthogonalFactorization
      ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector)
      (((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp) := by
  have : Regular rad.TorsionFree := (isHomological_torsionFree rad).regular
  exact isOrthogonalFactorization_of_complete_wellPowered
    (E := MorphismProperty.regularEpi rad.TorsionFree)
    (M := MorphismProperty.monomorphisms rad.TorsionFree)
    rad.adj le_rfl

end Propositions43To44

section IdempotentRadicals

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {hC : IsHomological C} (rad : HomologicalRadical C hC)

/-- **Proposition 4.7**: For a radical `rad` on a homological category `C`,
the reflection `I ⊣ H` onto `rad.TorsionFree` is semi-left-exact if and only if `rad` is
idempotent. -/
theorem isSemiLeftExact_iff_isIdempotent :
    IsSemiLeftExact rad.adj ↔ rad.IsIdempotent := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  have : rad.incl.Full := rad.incl_full
  have : rad.incl.Faithful := rad.incl_faithful
  constructor
  · intro hsle
    rw [isSemiLeftExact_iff] at hsle
    rw [rad.isIdempotent_iff_isIso_μ_R]
    intro C₀
    have hZ_tf : rad.torsionFree (0 : C) := by
      rw [rad.torsionFree_iff]
      have hμ0 : rad.μ.app (0 : C) = 0 := Limits.zero_of_target_iso_zero _ (Iso.refl 0)
      have : Mono (rad.μ.app (0 : C)) := rad.mono_μ 0
      exact IsZero.of_mono_eq_zero (rad.μ.app 0) hμ0
    let Z : rad.TorsionFree := ⟨0, hZ_tf⟩
    let f : Z ⟶ rad.reflector.obj C₀ := ObjectProperty.homMk 0
    have hpb : IsPullback (rad.μ.app C₀) (0 : rad.R.obj C₀ ⟶ rad.incl.obj Z)
        (rad.adj.unit.app C₀) (rad.incl.map f) := by
      have hw : rad.μ.app C₀ ≫ rad.adj.unit.app C₀ =
          (0 : rad.R.obj C₀ ⟶ rad.incl.obj Z) ≫ rad.incl.map f := by
        rw [rad.adj_unit_app, zero_comp]
        exact rad.μ_comp_quotPi C₀
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ (rad.isLimitMuQuotPi C₀).lift (KernelFork.ofι s.fst (by
          have hs0 : s.snd = 0 := Limits.zero_of_target_iso_zero _ (Iso.refl 0)
          have hcond : s.fst ≫ rad.adj.unit.app C₀ = 0 := by
            rw [s.condition, hs0, zero_comp]
          exact (congrArg (s.fst ≫ ·) (rad.adj_unit_app C₀).symm).trans hcond)))
        (fun s ↦ (rad.isLimitMuQuotPi C₀).fac _ WalkingParallelPair.zero)
        (fun s ↦ by
          rw [comp_zero]
          exact (Limits.zero_of_target_iso_zero s.snd (Iso.refl 0)).symm)
        (fun s m hm₁ _ ↦ by
          have : Mono (rad.μ.app C₀) := rad.mono_μ C₀
          apply (cancel_mono (rad.μ.app C₀)).mp
          rw [hm₁]
          exact ((rad.isLimitMuQuotPi C₀).fac
            (KernelFork.ofι s.fst _) WalkingParallelPair.zero).symm)⟩⟩
    have hiso : IsIso (rad.reflector.map (0 : rad.R.obj C₀ ⟶ rad.incl.obj Z)) := hsle hpb
    have hZ_zero : IsZero (rad.reflector.obj (rad.incl.obj Z)) := by
      have hq0 : IsZero (rad.quotObj (0 : C)) := by
        have : Epi (rad.quotPi (0 : C)) := (rad.isShortExact_μ_quotPi 0).epi_f
        have h0 : rad.quotPi (0 : C) = 0 := Limits.zero_of_source_iso_zero _ (Iso.refl 0)
        exact IsZero.of_epi_eq_zero (rad.quotPi 0) h0
      exact ⟨fun Y ↦ ⟨⟨⟨ObjectProperty.homMk (hq0.to_ Y.obj)⟩, fun g ↦ by
          apply ObjectProperty.hom_ext
          exact hq0.eq_of_src _ _⟩⟩,
        fun Y ↦ ⟨⟨⟨ObjectProperty.homMk (hq0.from_ Y.obj)⟩, fun g ↦ by
          apply ObjectProperty.hom_ext
          exact hq0.eq_of_tgt _ _⟩⟩⟩
    have h1 : IsZero (rad.reflector.obj (rad.R.obj C₀)) :=
      IsZero.of_iso hZ_zero (asIso (rad.reflector.map (0 : rad.R.obj C₀ ⟶ rad.incl.obj Z)))
    have hid0 : 𝟙 (rad.quotObj (rad.R.obj C₀)) = 0 := by
      have heq : rad.incl.map (𝟙 (rad.reflector.obj (rad.R.obj C₀))) =
          rad.incl.map (ObjectProperty.homMk
            (0 : rad.quotObj (rad.R.obj C₀) ⟶ rad.quotObj (rad.R.obj C₀)) :
            rad.reflector.obj (rad.R.obj C₀) ⟶ rad.reflector.obj (rad.R.obj C₀)) :=
        congrArg rad.incl.map (h1.eq_of_tgt _ _)
      exact heq
    have hpi0 : rad.quotPi (rad.R.obj C₀) = 0 := by
      rw [← Category.comp_id (rad.quotPi (rad.R.obj C₀)), hid0, comp_zero]
    let s : rad.R.obj C₀ ⟶ rad.R.obj (rad.R.obj C₀) :=
      (rad.isLimitMuQuotPi (rad.R.obj C₀)).lift (KernelFork.ofι (𝟙 _) (by simp [hpi0]))
    have hs : s ≫ rad.μ.app (rad.R.obj C₀) = 𝟙 _ :=
      (rad.isLimitMuQuotPi (rad.R.obj C₀)).fac _ WalkingParallelPair.zero
    have : IsSplitEpi (rad.μ.app (rad.R.obj C₀)) := ⟨⟨⟨s, hs⟩⟩⟩
    have : Mono (rad.μ.app (rad.R.obj C₀)) := rad.mono_μ (rad.R.obj C₀)
    exact isIso_of_mono_of_isSplitEpi (rad.μ.app (rad.R.obj C₀))
  · intro hidem
    rw [rad.isIdempotent_iff] at hidem
    rw [isSemiLeftExact_iff]
    intro C₀ X A f f' g hpb
    let fhom : X.obj ⟶ rad.quotObj C₀ := f.hom
    have hpb' : IsPullback f' g (rad.quotPi C₀) fhom := by
      have h1 := hpb
      rw [rad.adj_unit_app] at h1
      exact h1
    let θ : rad.R.obj C₀ ⟶ A := hpb'.lift (rad.μ.app C₀) 0 (by
      rw [rad.μ_comp_quotPi, zero_comp])
    have hθ_f' : θ ≫ f' = rad.μ.app C₀ := hpb'.lift_fst _ _ _
    have hθ_g : θ ≫ g = 0 := hpb'.lift_snd _ _ _
    let f'' : rad.R.obj A ⟶ rad.R.obj C₀ := rad.R.map f'
    have hR_comp : rad.R.map θ ≫ f'' = rad.R.map (rad.μ.app C₀) := by
      rw [← rad.R.map_comp, hθ_f']
    have : IsIso (rad.R.map (rad.μ.app C₀)) := hidem C₀
    have : IsSplitEpi f'' :=
      ⟨⟨⟨inv (rad.R.map (rad.μ.app C₀)) ≫ rad.R.map θ, by
        rw [Category.assoc, hR_comp, IsIso.inv_hom_id]⟩⟩⟩
    have hμA_g : rad.μ.app A ≫ g = 0 :=
      rad.μ_comp_eq_zero_of_isZero_R ((rad.torsionFree_iff _).mp X.property) g
    have hf''θ : f'' ≫ θ = rad.μ.app A := by
      apply hpb'.hom_ext
      · rw [Category.assoc, hθ_f']
        have hnat := rad.μ.naturality f'
        dsimp at hnat
        exact hnat
      · rw [Category.assoc, hθ_g, comp_zero, hμA_g]
    have : Mono f'' := by
      have : Mono (rad.μ.app A) := rad.mono_μ A
      exact mono_of_mono_fac hf''θ
    have : IsIso f'' := isIso_of_mono_of_isSplitEpi f''
    have hker_g : IsLimit (KernelFork.ofι (rad.μ.app A) hμA_g) :=
      KernelFork.IsLimit.ofι (rad.μ.app A) hμA_g
        (fun {B} h hh ↦
          let hf'pi : (h ≫ f') ≫ rad.quotPi C₀ = 0 := by
            calc (h ≫ f') ≫ rad.quotPi C₀ = h ≫ (f' ≫ rad.quotPi C₀) := Category.assoc _ _ _
              _ = h ≫ (g ≫ fhom) := by rw [hpb'.w]
              _ = (h ≫ g) ≫ fhom := (Category.assoc _ _ _).symm
              _ = 0 := by rw [hh, zero_comp]
          let α : B ⟶ rad.R.obj C₀ :=
            (rad.isLimitMuQuotPi C₀).lift (KernelFork.ofι (h ≫ f') hf'pi)
          α ≫ inv f'')
        (fun {B} h hh ↦ by
          have hf'pi : (h ≫ f') ≫ rad.quotPi C₀ = 0 := by
            calc (h ≫ f') ≫ rad.quotPi C₀ = h ≫ (f' ≫ rad.quotPi C₀) := Category.assoc _ _ _
              _ = h ≫ (g ≫ fhom) := by rw [hpb'.w]
              _ = (h ≫ g) ≫ fhom := (Category.assoc _ _ _).symm
              _ = 0 := by rw [hh, zero_comp]
          let α : B ⟶ rad.R.obj C₀ :=
            (rad.isLimitMuQuotPi C₀).lift (KernelFork.ofι (h ≫ f') hf'pi)
          have hα : α ≫ rad.μ.app C₀ = h ≫ f' :=
            (rad.isLimitMuQuotPi C₀).fac _ WalkingParallelPair.zero
          apply hpb'.hom_ext
          · calc ((α ≫ inv f'') ≫ rad.μ.app A) ≫ f'
                = α ≫ (inv f'' ≫ (f'' ≫ θ)) ≫ f' := by
                  rw [← hf''θ]
                  simp only [Category.assoc]
              _ = α ≫ (θ ≫ f') := by rw [IsIso.inv_hom_id_assoc]
              _ = h ≫ f' := by rw [hθ_f', hα]
          · rw [Category.assoc, Category.assoc, hμA_g, comp_zero, comp_zero, hh])
        (fun {B} h hh m hm ↦ by
          have : Mono (rad.μ.app A) := rad.mono_μ A
          apply (cancel_mono (rad.μ.app A)).mp
          rw [hm]
          have hf'pi : (h ≫ f') ≫ rad.quotPi C₀ = 0 := by
            calc (h ≫ f') ≫ rad.quotPi C₀ = h ≫ (f' ≫ rad.quotPi C₀) := Category.assoc _ _ _
              _ = h ≫ (g ≫ fhom) := by rw [hpb'.w]
              _ = (h ≫ g) ≫ fhom := (Category.assoc _ _ _).symm
              _ = 0 := by rw [hh, zero_comp]
          let α : B ⟶ rad.R.obj C₀ :=
            (rad.isLimitMuQuotPi C₀).lift (KernelFork.ofι (h ≫ f') hf'pi)
          have hα : α ≫ rad.μ.app C₀ = h ≫ f' :=
            (rad.isLimitMuQuotPi C₀).fac _ WalkingParallelPair.zero
          apply hpb'.hom_ext
          · symm
            calc ((α ≫ inv f'') ≫ rad.μ.app A) ≫ f'
                = α ≫ (inv f'' ≫ (f'' ≫ θ)) ≫ f' := by
                  rw [← hf''θ]
                  simp only [Category.assoc]
              _ = α ≫ (θ ≫ f') := by rw [IsIso.inv_hom_id_assoc]
              _ = h ≫ f' := by rw [hθ_f', hα]
          · rw [Category.assoc, Category.assoc, hμA_g, comp_zero, comp_zero, hh])
    have : IsRegularEpi g :=
      Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb'
        ((MorphismProperty.regularEpi_iff (rad.quotPi C₀)).mpr (rad.isRegularEpi_quotPi C₀))
    obtain ⟨hcok_g⟩ := regularEpi_isCokernel_of_kernel hC hker_g
    let descIso : rad.quotObj A ≅ X.obj :=
      IsColimit.coconePointUniqueUpToIso (rad.isColimitQuotPi A) hcok_g
    have hdesc_hom : descIso.hom = rad.quotDesc ((rad.torsionFree_iff _).mp X.property) g := by
      apply rad.quotDesc_unique
      exact IsColimit.comp_coconePointUniqueUpToIso_hom (rad.isColimitQuotPi A) hcok_g
        WalkingParallelPair.one
    have hiso_desc : IsIso (rad.quotDesc ((rad.torsionFree_iff _).mp X.property) g) := by
      rw [← hdesc_hom]
      infer_instance
    have : IsIso (rad.adj.counit.app X) := inferInstance
    let rg : rad.quotObj A ⟶ rad.quotObj X.obj := (rad.reflector.map g).hom
    let εX : rad.quotObj X.obj ⟶ X.obj := (rad.adj.counit.app X).hom
    have hcomp_eq : rg ≫ εX = rad.quotDesc ((rad.torsionFree_iff _).mp X.property) g := by
      apply rad.quotDesc_unique
      have hnat : rad.quotPi A ≫ rg = g ≫ rad.quotPi X.obj := rad.quotPi_comp_reflector_map g
      have htri : rad.quotPi X.obj ≫ εX = 𝟙 X.obj := by
        have h := rad.adj.right_triangle_components X
        rw [rad.adj_unit_app] at h
        exact h
      rw [← Category.assoc, hnat, Category.assoc, htri]
      exact Category.comp_id g
    have : IsIso (rad.incl.map (rad.reflector.map g ≫ rad.adj.counit.app X)) := by
      change IsIso (rg ≫ εX)
      rw [hcomp_eq]
      exact hiso_desc
    have : rad.incl.ReflectsIsomorphisms := inferInstance
    have : IsIso (rad.reflector.map g ≫ rad.adj.counit.app X) :=
      isIso_of_reflects_iso (rad.reflector.map g ≫ rad.adj.counit.app X) rad.incl
    exact IsIso.of_isIso_comp_right (rad.reflector.map g) (rad.adj.counit.app X)

/-- **Proposition 4.8**: When `rad` is an idempotent radical on a homological
category `C`, a morphism `m : A ⟶ B` lies in `(H(Mono 𝒳))↑↓` if and only if `m` is a
monomorphism and `R(B) ⊆ A` (i.e., `rad.μ.app B` factors through `m`). -/
theorem mem_urlp_ullp_mono_iff_of_isIdempotent (hidem : rad.IsIdempotent) {A B : C} (m : A ⟶ B) :
    ((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp m ↔
      Mono m ∧ ∃ θ : rad.R.obj B ⟶ A, θ ≫ m = rad.μ.app B := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  have : rad.incl.Full := rad.incl_full
  have : rad.incl.Faithful := rad.incl_faithful
  have : Regular rad.TorsionFree := (isHomological_torsionFree rad).regular
  have hsle : IsSemiLeftExact rad.adj := (isSemiLeftExact_iff_isIdempotent rad).mpr hidem
  rw [mem_urlp_ullp_iff_isTrivialCovering_of_isSemiLeftExact
    (E := MorphismProperty.regularEpi rad.TorsionFree)
    (M := MorphismProperty.monomorphisms rad.TorsionFree) rad.adj hsle m]
  let rm : rad.quotObj A ⟶ rad.quotObj B := (rad.reflector.map m).hom
  constructor
  · rintro ⟨hcov, hmono_Im⟩
    rw [isTrivialCovering_iff] at hcov
    have : Mono (rad.reflector.map m) := hmono_Im
    have : Mono (rad.incl.map (rad.reflector.map m)) :=
      mono_hom_of_mono rad (rad.reflector.map m)
    have hm_mono : Mono m := hcov.mono_fst_of_mono
    have hcov' : IsPullback m (rad.quotPi A) (rad.quotPi B) rm := by
      have h1 := hcov
      rw [rad.adj_unit_app, rad.adj_unit_app] at h1
      exact h1
    let θ : rad.R.obj B ⟶ A := hcov'.lift (rad.μ.app B) 0 (by
      rw [rad.μ_comp_quotPi, zero_comp])
    exact ⟨hm_mono, θ, hcov'.lift_fst _ _ _⟩
  · rintro ⟨hm_mono, θ, hθ⟩
    have hcomm_l : rad.μ.app A ≫ m = rad.R.map m ≫ rad.μ.app B := by
      have h := rad.μ.naturality m
      dsimp at h
      exact h.symm
    have hcomm_r : rad.quotPi A ≫ rm = m ≫ rad.quotPi B := rad.quotPi_comp_reflector_map m
    have : Mono (rad.R.map m) := by
      have : Mono (rad.μ.app A) := rad.mono_μ A
      have : Mono (rad.μ.app A ≫ m) := mono_comp (rad.μ.app A) m
      rw [hcomm_l] at this
      exact mono_of_mono (rad.R.map m) (rad.μ.app B)
    have hRθ_Rm : rad.R.map θ ≫ rad.R.map m = rad.R.map (rad.μ.app B) := by
      rw [← rad.R.map_comp, hθ]
    have : IsIso (rad.R.map (rad.μ.app B)) := (rad.isIdempotent_iff.mp hidem) B
    have : IsSplitEpi (rad.R.map m) :=
      ⟨⟨⟨inv (rad.R.map (rad.μ.app B)) ≫ rad.R.map θ, by
        rw [Category.assoc, hRθ_Rm, IsIso.inv_hom_id]⟩⟩⟩
    have : IsIso (rad.R.map m) := isIso_of_mono_of_isSplitEpi (rad.R.map m)
    have hpb_left : IsPullback (rad.μ.app A) (rad.R.map m) m (rad.μ.app B) :=
      ⟨⟨hcomm_l⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ s.snd ≫ inv (rad.R.map m))
        (fun s ↦ by
          apply (cancel_mono m).mp
          rw [Category.assoc, hcomm_l, Category.assoc, IsIso.inv_hom_id_assoc]
          exact s.condition.symm)
        (fun s ↦ by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])
        (fun s u _ hu₂ ↦ by
          apply (cancel_mono (rad.R.map m)).mp
          rw [hu₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩⟩
    have : IsRegularEpi (rad.quotPi A) := rad.isRegularEpi_quotPi A
    have hrm_mono : Mono rm :=
      mono_right_of_isPullback_left hC (rad.μ_comp_quotPi A) (rad.isLimitMuQuotPi B)
        hcomm_r hpb_left
    have : Mono (rad.reflector.map m).hom := hrm_mono
    have hIm_mono : Mono (rad.reflector.map m) := mono_of_mono_incl rad (rad.reflector.map m)
    have hpb_right : IsPullback m (rad.quotPi A) (rad.quotPi B) rm :=
      isPullback_right_of_isIso_left hC (rad.isLimitMuQuotPi A) (rad.isLimitMuQuotPi B)
        hcomm_l hcomm_r
    refine ⟨?_, hIm_mono⟩
    rw [isTrivialCovering_iff, rad.adj_unit_app, rad.adj_unit_app]
    exact hpb_right

/-- **Proposition 4.8 (`Subobject` phrasing)**: Equivalent subobject-order
formulation of `mem_urlp_ullp_mono_iff_of_isIdempotent`. -/
theorem mem_urlp_ullp_mono_iff_subobject_of_isIdempotent (hidem : rad.IsIdempotent)
    {A B : C} (m : A ⟶ B) :
    ((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp m ↔
      ∃ hm : Mono m,
        @Subobject.mk _ _ _ _ (rad.μ.app B) (rad.mono_μ B) ≤ @Subobject.mk _ _ _ _ m hm := by
  rw [mem_urlp_ullp_mono_iff_of_isIdempotent rad hidem m]
  have : Mono (rad.μ.app B) := rad.mono_μ B
  constructor
  · rintro ⟨hm, θ, hθ⟩
    exact ⟨hm, Subobject.mk_le_mk_of_comm θ hθ⟩
  · rintro ⟨hm, hle⟩
    refine ⟨hm, (Subobject.underlyingIso (rad.μ.app B)).inv ≫ Subobject.ofLE _ _ hle ≫
      (Subobject.underlyingIso m).hom, ?_⟩
    simp

/-- **Theorem 4.9**: Let `C` be a homological category and `rad` an idempotent
radical on `C`. Then `(I⁻¹(RegEpi 𝒳), (H(Mono 𝒳))↑↓)` is an orthogonal factorization system on
`C`. -/
theorem isOrthogonalFactorization_of_isIdempotent_radical (hidem : rad.IsIdempotent) :
    IsOrthogonalFactorization
      ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector)
      (((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp) := by
  have := hC.hasFiniteLimits
  have : rad.incl.Full := rad.incl_full
  have : rad.incl.Faithful := rad.incl_faithful
  have : Regular rad.TorsionFree := (isHomological_torsionFree rad).regular
  exact isOrthogonalFactorization_of_isSemiLeftExact
    (E := MorphismProperty.regularEpi rad.TorsionFree)
    (M := MorphismProperty.monomorphisms rad.TorsionFree)
    rad.adj ((isSemiLeftExact_iff_isIdempotent rad).mpr hidem)

/-- **Theorem 4.9 (combined statement)**: For an idempotent radical `rad` on a
homological category `C`, `(I⁻¹(RegEpi 𝒳), (H(Mono 𝒳))↑↓)` is an orthogonal factorization system
on `C`, with left class characterized by Proposition 4.2 and right class characterized by
Proposition 4.8 (and equivalently Proposition 4.3). -/
theorem factorization_system_of_isIdempotent_radical (hidem : rad.IsIdempotent) :
    IsOrthogonalFactorization
        ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector)
        (((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp) ∧
      (∀ {A B : C} (f : A ⟶ B),
        (MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector f ↔
          IsRegularEpi (f ≫ rad.quotPi B)) ∧
      (∀ {A B : C} (m : A ⟶ B),
        ((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp m ↔
          Mono m ∧ ∃ θ : rad.R.obj B ⟶ A, θ ≫ m = rad.μ.app B) ∧
      (((MorphismProperty.monomorphisms rad.TorsionFree).map rad.incl).ullp.urlp =
        ((MorphismProperty.regularEpi rad.TorsionFree).inverseImage rad.reflector).urlp) :=
  ⟨isOrthogonalFactorization_of_isIdempotent_radical rad hidem,
    fun f ↦ mem_inverseImage_regularEpi_iff rad f,
    fun m ↦ mem_urlp_ullp_mono_iff_of_isIdempotent rad hidem m,
    urlp_ullp_mono_eq_urlp_inverseImage_regularEpi rad⟩

end IdempotentRadicals

end Papers.arxiv_2607_23105
