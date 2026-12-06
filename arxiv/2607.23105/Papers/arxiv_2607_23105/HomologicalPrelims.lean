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
public import PaperLib.CategoryTheory.RegularCategory.Homological
public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Homological Preliminaries and the Couniversal Property of Products

This module formalizes the homological preliminaries in Section 2 (Propositions 2.8 and 2.9) and
the repaired couniversal property of products in Section 3 (Theorem 3.1) of Dali Zangurashvili's
paper *The factorization system of a radical on a homological category* (`arXiv:2607.23105`):

1. Reusable regular-epimorphism closure properties in regular categories (`isRegularEpi_comp`,
   `isRegularEpi_of_comp`, and `isIso_of_mono_of_isRegularEpi`).
2. Proposition 2.8: in a homological category, every normal monomorphism has a
   cokernel of which it is the kernel (`normalMono_hasCokernel_and_isKernel`), and every regular
   epimorphism is the cokernel of its kernel (`regularEpi_isCokernel_of_kernel`).
3. Proposition 2.9: for a morphism between a regular short exact row and a
   kernel row in a homological category, a pullback left-hand square forces the right vertical map
   to be monic (`mono_right_of_isPullback_left`), an isomorphism on the left forces the right-hand
   square to be a pullback (`isPullback_right_of_isIso_left`), and regular epimorphisms on the outer
   vertical arrows force the middle vertical arrow to be a regular epimorphism
   (`isRegularEpi_mid_of_isRegularEpi_outer`).
4. Theorem 3.1 (repaired): the product inclusions `leftIncl A B` and
   `rightIncl A B` are normal monomorphisms with zero pullback, and any two disjoint normal
   monomorphisms `m : A ⟶ D` and `m' : B ⟶ D` admit a unique morphism `t : A ⨯ B ⟶ D` restricting
   to `m` and `m'`, which is a monomorphism representing the supremum of `m` and `m'` in
   `Subobject D`.

## Main declarations
- `Papers.arxiv_2607_23105.isRegularEpi_comp`,
  `Papers.arxiv_2607_23105.isRegularEpi_of_comp`,
  `Papers.arxiv_2607_23105.isIso_of_mono_of_isRegularEpi`
- `Papers.arxiv_2607_23105.normalMono_hasCokernel_and_isKernel`,
  `Papers.arxiv_2607_23105.regularEpi_isCokernel_of_kernel`
- `Papers.arxiv_2607_23105.mono_right_of_isPullback_left`,
  `Papers.arxiv_2607_23105.isPullback_right_of_isIso_left`,
  `Papers.arxiv_2607_23105.isRegularEpi_mid_of_isRegularEpi_outer`
- `Papers.arxiv_2607_23105.isNormalMono_leftIncl`,
  `Papers.arxiv_2607_23105.isNormalMono_rightIncl`,
  `Papers.arxiv_2607_23105.isZero_pullback_leftIncl_rightIncl`,
  `Papers.arxiv_2607_23105.existsUnique_prod_desc_of_disjoint_normalMonos`,
  `Papers.arxiv_2607_23105.mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos`

## Source correspondence
- `Factorization_system.tex` Section 2: Proposition 2.8 (lines 240--246),
  Proposition 2.9 (lines 256--269)
- `Factorization_system.tex` Section 3: Theorem 3.1 (lines 275--282)

## Formalization Notes
- Theorem 3.1 (`Factorization_system.tex:281`): the paper asserts that the
  induced morphism `t : A ⨯ B ⟶ D` is a normal subobject of `D` in an arbitrary homological
  category. In a general homological category `t` is a monomorphism and the supremum of `m` and
  `m'` in `Subobject D`, but need not be a normal monomorphism (as witnessed in torsion-free
  abelian groups, formalized separately).
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits

section RegularEpiHelpers

universe v u
variable {C : Type u} [Category.{v} C]

/-- In a regular category, regular epimorphisms are closed under composition. -/
theorem isRegularEpi_comp [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi f] [IsRegularEpi g] : IsRegularEpi (f ≫ g) := by
  have : StrongEpi f := (strongEpi_iff_isRegularEpi f).mpr inferInstance
  have : StrongEpi g := (strongEpi_iff_isRegularEpi g).mpr inferInstance
  have : StrongEpi (f ≫ g) := strongEpi_comp f g
  exact isRegularEpi_of_strongEpi (f ≫ g)

/-- In a regular category, if `f ≫ g` is a regular epimorphism then so is `g`. -/
theorem isRegularEpi_of_comp [Regular C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsRegularEpi (f ≫ g)] : IsRegularEpi g := by
  have : StrongEpi (f ≫ g) := (strongEpi_iff_isRegularEpi (f ≫ g)).mpr inferInstance
  have : StrongEpi g := strongEpi_of_strongEpi f g
  exact isRegularEpi_of_strongEpi g

/-- In a regular category, a morphism that is both a monomorphism and a regular epimorphism is an
isomorphism. -/
theorem isIso_of_mono_of_isRegularEpi [Regular C] {X Y : C} (f : X ⟶ Y)
    [Mono f] [IsRegularEpi f] : IsIso f := by
  have : StrongEpi f := (strongEpi_iff_isRegularEpi f).mpr inferInstance
  exact isIso_of_mono_of_strongEpi f

end RegularEpiHelpers

section Proposition28

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Proposition 2.8(a): in a homological category, every normal monomorphism
`m : K ⟶ X` admits a cokernel whose projection is a regular epimorphism with kernel `m`. -/
theorem normalMono_hasCokernel_and_isKernel (hC : IsHomological C) {K X : C} {m : K ⟶ X}
    (hm : IsNormalMono m) :
    ∃ hcok : HasCokernel m,
      Nonempty (IsLimit (KernelFork.ofι m (@cokernel.condition _ _ _ _ _ m hcok))) ∧
        IsRegularEpi (@cokernel.π _ _ _ _ _ m hcok) := by
  have := hC.regular
  obtain ⟨hcok, hse⟩ := hm.hasCokernel_and_isShortExact hC.isProtomodular
  exact ⟨hcok, ⟨hse.isLimitKernelFork⟩, hse.isRegularEpi_f⟩

/-- Proposition 2.8(b): in a homological category, every regular epimorphism
`p : X ⟶ Y` is the cokernel of its kernel `k : K ⟶ X`. -/
theorem regularEpi_isCokernel_of_kernel (hC : IsHomological C) {K X Y : C}
    {k : K ⟶ X} {p : X ⟶ Y} [IsRegularEpi p] {w : k ≫ p = 0}
    (hk : IsLimit (KernelFork.ofι k w)) :
    Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  have := hC.hasFiniteLimits
  have hse : IsShortExact k p := ⟨w, ⟨hk⟩, inferInstance⟩
  exact ⟨hse.isColimitCokernelCofork hC.isProtomodular⟩

end Proposition28

section Proposition29

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Proposition 2.9(a): in a commutative diagram with `p` a regular
epimorphism, `m ≫ p = 0`, and `m'` the kernel of `p'`, if the left-hand square is a pullback then
the right-hand vertical morphism `w` is a monomorphism. -/
theorem mono_right_of_isPullback_left (hC : IsHomological C)
    {A B X A' B' X' : C} {m : A ⟶ B} {p : B ⟶ X} {m' : A' ⟶ B'} {p' : B' ⟶ X'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : X ⟶ X'} [IsRegularEpi p]
    (hmp : m ≫ p = 0) {hm'p' : m' ≫ p' = 0}
    (hm' : IsLimit (KernelFork.ofι m' hm'p'))
    (comm_r : p ≫ w = v ≫ p') (hpb : IsPullback m u v m') :
    Mono w := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  refine mono_of_zero_kernel_of_isProtomodular hC.isProtomodular w fun {W} x hx ↦ ?_
  let q₂ : pullback p x ⟶ B := pullback.fst p x
  let q₁ : pullback p x ⟶ W := pullback.snd p x
  have hq₁_reg : IsRegularEpi q₁ :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback p x)
      ((MorphismProperty.regularEpi_iff p).mpr inferInstance)
  have : Epi q₁ := (IsRegularEpi.getStruct q₁).epi
  have hq₂v_p' : (q₂ ≫ v) ≫ p' = 0 := by
    rw [Category.assoc, ← comm_r, ← Category.assoc, pullback.condition, Category.assoc, hx,
      comp_zero]
  obtain ⟨a', ha'⟩ := KernelFork.IsLimit.lift' hm' (q₂ ≫ v) hq₂v_p'
  let a : pullback p x ⟶ A := hpb.lift q₂ a' ha'.symm
  have ham : a ≫ m = q₂ := hpb.lift_fst q₂ a' ha'.symm
  have hq₁x : q₁ ≫ x = 0 := by
    rw [← pullback.condition]
    change q₂ ≫ p = 0
    rw [← ham, Category.assoc, hmp, comp_zero]
  exact (cancel_epi q₁).mp (by rw [hq₁x, comp_zero])

/-- Proposition 2.9(b): in a commutative diagram with `p` a regular
epimorphism, `m = ker p`, and `m' = ker p'`, if the left vertical arrow `u` is an isomorphism then
the right-hand square is a pullback. -/
theorem isPullback_right_of_isIso_left (hC : IsHomological C)
    {A B X A' B' X' : C} {m : A ⟶ B} {p : B ⟶ X} {m' : A' ⟶ B'} {p' : B' ⟶ X'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : X ⟶ X'} [IsRegularEpi p]
    {hmp : m ≫ p = 0} {hm'p' : m' ≫ p' = 0}
    (hm : IsLimit (KernelFork.ofι m hmp)) (hm' : IsLimit (KernelFork.ofι m' hm'p'))
    (comm_l : m ≫ v = u ≫ m') (comm_r : p ≫ w = v ≫ p') [IsIso u] :
    IsPullback v p p' w := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  let hp : IsPullback (pullback.fst p' w) (pullback.snd p' w) p' w :=
    IsPullback.of_hasPullback p' w
  let θ : B ⟶ pullback p' w := pullback.lift v p comm_r.symm
  have hθ_fst : θ ≫ pullback.fst p' w = v := pullback.lift_fst v p comm_r.symm
  have hθ_snd : θ ≫ pullback.snd p' w = p := pullback.lift_snd v p comm_r.symm
  have hreg_θ_snd : IsRegularEpi (θ ≫ pullback.snd p' w) := by
    rw [hθ_snd]
    infer_instance
  have hreg_snd : IsRegularEpi (pullback.snd p' w) :=
    isRegularEpi_of_comp θ (pullback.snd p' w)
  let kP : A' ⟶ pullback p' w := hp.lift m' 0 (by simp [hm'p'])
  have hse₁ : IsShortExact m p := ⟨hmp, ⟨hm⟩, inferInstance⟩
  have hse₂ : IsShortExact kP (pullback.snd p' w) :=
    ⟨hp.lift_snd m' 0 (by simp [hm'p']), ⟨hp.isLimitKernelForkLift hm'⟩, hreg_snd⟩
  have hcomm_k : u ≫ kP = m ≫ θ := by
    apply hp.hom_ext
    · rw [Category.assoc, hp.lift_fst, Category.assoc, hθ_fst, comm_l]
    · rw [Category.assoc, hp.lift_snd, comp_zero, Category.assoc, hθ_snd, hmp]
  have hcomm_f : θ ≫ pullback.snd p' w = p ≫ 𝟙 X := by
    rw [hθ_snd, Category.comp_id]
  have : IsIso θ :=
    hse₁.isIso_mid_of_isProtomodular hC.isProtomodular hse₂ u θ (𝟙 X) hcomm_k hcomm_f
  exact IsPullback.of_iso_pullback ⟨comm_r.symm⟩ (asIso θ) hθ_fst hθ_snd

/-- Proposition 2.9(c): in a commutative diagram with `p` a regular
epimorphism, `m = ker p`, and `m' = ker p'`, if the outer vertical arrows `u` and `w` are regular
epimorphisms then so is the middle vertical arrow `v`. -/
theorem isRegularEpi_mid_of_isRegularEpi_outer (hC : IsHomological C)
    {A B X A' B' X' : C} {m : A ⟶ B} {p : B ⟶ X} {m' : A' ⟶ B'} {p' : B' ⟶ X'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : X ⟶ X'} [IsRegularEpi p]
    {hmp : m ≫ p = 0} {hm'p' : m' ≫ p' = 0}
    (hm : IsLimit (KernelFork.ofι m hmp)) (hm' : IsLimit (KernelFork.ofι m' hm'p'))
    (comm_l : m ≫ v = u ≫ m') (comm_r : p ≫ w = v ≫ p')
    [IsRegularEpi u] [IsRegularEpi w] :
    IsRegularEpi v := by
  have := hC.regular
  have := hC.hasFiniteLimits
  have hpw : IsRegularEpi (p ≫ w) := isRegularEpi_comp p w
  have hvp' : IsRegularEpi (v ≫ p') := by
    rw [← comm_r]
    exact hpw
  have hp' : IsRegularEpi p' := isRegularEpi_of_comp v p'
  let hp : IsPullback (pullback.fst p' w) (pullback.snd p' w) p' w :=
    IsPullback.of_hasPullback p' w
  have hfst_reg : IsRegularEpi (pullback.fst p' w) :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hp.flip
      ((MorphismProperty.regularEpi_iff w).mpr inferInstance)
  let θ : B ⟶ pullback p' w := pullback.lift v p comm_r.symm
  have hθ_fst : θ ≫ pullback.fst p' w = v := pullback.lift_fst v p comm_r.symm
  have hθ_snd : θ ≫ pullback.snd p' w = p := pullback.lift_snd v p comm_r.symm
  have hse₁ : IsShortExact m p := ⟨hmp, ⟨hm⟩, inferInstance⟩
  have hse₂ : IsShortExact m' p' := ⟨hm'p', ⟨hm'⟩, hp'⟩
  have hseP : IsShortExact (hp.lift m' 0 (by simp [hse₂.w])) (pullback.snd p' w) :=
    hse₂.of_isPullback hp
  have hcomm_k : u ≫ hp.lift m' 0 (by simp [hse₂.w]) = m ≫ θ := by
    apply hp.hom_ext
    · rw [Category.assoc, hp.lift_fst, Category.assoc, hθ_fst, comm_l]
    · rw [Category.assoc, hp.lift_snd, comp_zero, Category.assoc, hθ_snd, hmp]
  have hcomm_f : θ ≫ pullback.snd p' w = p ≫ 𝟙 X := by
    rw [hθ_snd, Category.comp_id]
  have hθ_reg : IsRegularEpi θ :=
    hse₁.isRegularEpi_mid_of_isProtomodular hC.isProtomodular hseP u θ (𝟙 X) hcomm_k hcomm_f
  rw [← hθ_fst]
  exact isRegularEpi_comp θ (pullback.fst p' w)

end Proposition29

section Theorem31

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

private noncomputable def isLimit_leftIncl_snd [HasBinaryProducts C] (A B : C) :
    IsLimit (KernelFork.ofι (leftIncl A B) (leftIncl_snd A B)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} x _ ↦ x ≫ prod.fst)
    (fun {W} x hx ↦ prod.hom_ext
      (by rw [Category.assoc, leftIncl_fst, Category.comp_id])
      (by rw [Category.assoc, leftIncl_snd, comp_zero, hx]))
    (fun {W} x _ u hu ↦ by
      rw [← hu, Category.assoc, leftIncl_fst, Category.comp_id])

private noncomputable def isLimit_rightIncl_fst [HasBinaryProducts C] (A B : C) :
    IsLimit (KernelFork.ofι (rightIncl A B) (rightIncl_fst A B)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {W} x _ ↦ x ≫ prod.snd)
    (fun {W} x hx ↦ prod.hom_ext
      (by rw [Category.assoc, rightIncl_fst, comp_zero, hx])
      (by rw [Category.assoc, rightIncl_snd, Category.comp_id]))
    (fun {W} x _ u hu ↦ by
      rw [← hu, Category.assoc, rightIncl_snd, Category.comp_id])

/-- Theorem 3.1: the left inclusion `leftIncl A B : A ⟶ A ⨯ B` is a normal
monomorphism, being the kernel of `prod.snd`. -/
theorem isNormalMono_leftIncl [HasBinaryProducts C] (A B : C) :
    IsNormalMono (leftIncl A B) :=
  ⟨{ Z := B
     g := prod.snd
     w := leftIncl_snd A B
     isLimit := isLimit_leftIncl_snd A B }⟩

/-- Theorem 3.1: the right inclusion `rightIncl A B : B ⟶ A ⨯ B` is a normal
monomorphism, being the kernel of `prod.fst`. -/
theorem isNormalMono_rightIncl [HasBinaryProducts C] (A B : C) :
    IsNormalMono (rightIncl A B) :=
  ⟨{ Z := A
     g := prod.fst
     w := rightIncl_fst A B
     isLimit := isLimit_rightIncl_fst A B }⟩

/-- Theorem 3.1: the pullback intersection of `leftIncl A B` and `rightIncl A B`
is a zero object. -/
theorem isZero_pullback_leftIncl_rightIncl [HasBinaryProducts C] (A B : C)
    [HasPullback (leftIncl A B) (rightIncl A B)] :
    IsZero (pullback (leftIncl A B) (rightIncl A B)) := by
  have hfst : pullback.fst (leftIncl A B) (rightIncl A B) = 0 := by
    calc pullback.fst (leftIncl A B) (rightIncl A B)
      _ = pullback.fst (leftIncl A B) (rightIncl A B) ≫ leftIncl A B ≫ prod.fst := by
          rw [leftIncl_fst, Category.comp_id]
      _ = (pullback.fst (leftIncl A B) (rightIncl A B) ≫ leftIncl A B) ≫ prod.fst := by
          rw [Category.assoc]
      _ = (pullback.snd (leftIncl A B) (rightIncl A B) ≫ rightIncl A B) ≫ prod.fst := by
          rw [pullback.condition]
      _ = pullback.snd (leftIncl A B) (rightIncl A B) ≫ rightIncl A B ≫ prod.fst := by
          rw [Category.assoc]
      _ = 0 := by rw [rightIncl_fst, comp_zero]
  have hsnd : pullback.snd (leftIncl A B) (rightIncl A B) = 0 := by
    calc pullback.snd (leftIncl A B) (rightIncl A B)
      _ = pullback.snd (leftIncl A B) (rightIncl A B) ≫ rightIncl A B ≫ prod.snd := by
          rw [rightIncl_snd, Category.comp_id]
      _ = (pullback.snd (leftIncl A B) (rightIncl A B) ≫ rightIncl A B) ≫ prod.snd := by
          rw [Category.assoc]
      _ = (pullback.fst (leftIncl A B) (rightIncl A B) ≫ leftIncl A B) ≫ prod.snd := by
          rw [pullback.condition]
      _ = pullback.fst (leftIncl A B) (rightIncl A B) ≫ leftIncl A B ≫ prod.snd := by
          rw [Category.assoc]
      _ = 0 := by rw [leftIncl_snd, comp_zero]
  have hid : 𝟙 (pullback (leftIncl A B) (rightIncl A B)) = 0 :=
    pullback.hom_ext (by simp [hfst]) (by simp [hsnd])
  exact ⟨fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.id_comp f, hid, zero_comp] }⟩,
    fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.comp_id f, hid, comp_zero] }⟩⟩

private noncomputable def prodSplitShortExact [HasBinaryProducts C] (A B : C) :
    SplitShortExact C where
  K := A
  A := A ⨯ B
  B := B
  k := leftIncl A B
  f := prod.snd
  s := rightIncl A B
  w := leftIncl_snd A B
  isKernel := isLimit_leftIncl_snd A B
  sec := rightIncl_snd A B

private lemma isIso_of_leftIncl_rightIncl_factor (hC : IsHomological C) [HasBinaryProducts C]
    {A B E : C} (e : E ⟶ A ⨯ B) [he : Mono e] (a : A ⟶ E) (b : B ⟶ E)
    (ha : a ≫ e = leftIncl A B) (hb : b ≫ e = rightIncl A B) :
    IsIso e :=
  @SplitShortExact.isIso_of_mono_of_fac_of_isProtomodular _ _ _ hC.isProtomodular
    (prodSplitShortExact A B) E e he a b ha hb

private lemma exists_mono_prod_desc_of_disjoint_normalMonos (hC : IsHomological C)
    [HasBinaryProducts C] {A B D : C} (m : A ⟶ D) (m' : B ⟶ D)
    (hm : IsNormalMono m) (hm' : IsNormalMono m')
    (hdisj_eq : ∀ {W : C} (a : W ⟶ A) (b : W ⟶ B), a ≫ m = b ≫ m' → a = 0 ∧ b = 0) :
    ∃ t : A ⨯ B ⟶ D, Mono t ∧ leftIncl A B ≫ t = m ∧ rightIncl A B ≫ t = m' := by
  have : HasZeroObject C := hC.hasZeroObject
  have : HasPullbacks C := hC.hasPullbacks
  have hP : IsProtomodular C := hC.isProtomodular
  have : Mono m := hm.mono
  have : Mono m' := hm'.mono
  obtain ⟨hcok₁, hse₁⟩ : ∃ hcok : HasCokernel m, IsShortExact m (@cokernel.π _ _ _ _ _ m hcok) := by
    have := hC.regular
    exact hm.hasCokernel_and_isShortExact hP
  obtain ⟨hcok₂, hse₂⟩ : ∃ hcok : HasCokernel m', IsShortExact m' (@cokernel.π _ _ _ _ _ m' hcok) :=
    by
      have := hC.regular
      exact hm'.hasCokernel_and_isShortExact hP
  let π : D ⟶ @cokernel _ _ _ _ _ m hcok₁ := @cokernel.π _ _ _ _ _ m hcok₁
  let π' : D ⟶ @cokernel _ _ _ _ _ m' hcok₂ := @cokernel.π _ _ _ _ _ m' hcok₂
  have hm'π : Mono (m' ≫ π) :=
    mono_of_zero_kernel_of_isProtomodular hP (m' ≫ π) fun {W} x hx ↦ by
      have hx' : (x ≫ m') ≫ π = 0 := by rw [Category.assoc, hx]
      obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' hse₁.isLimitKernelFork (x ≫ m') hx'
      exact (hdisj_eq a x ha).2
  have hmπ' : Mono (m ≫ π') :=
    mono_of_zero_kernel_of_isProtomodular hP (m ≫ π') fun {W} x hx ↦ by
      have hx' : (x ≫ m) ≫ π' = 0 := by rw [Category.assoc, hx]
      obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' hse₂.isLimitKernelFork (x ≫ m) hx'
      exact (hdisj_eq x b hb.symm).1
  let p₁ : pullback π (m' ≫ π) ⟶ D := pullback.fst π (m' ≫ π)
  let p₂ : pullback π (m' ≫ π) ⟶ B := pullback.snd π (m' ≫ π)
  let q₁ : pullback π' (m ≫ π') ⟶ D := pullback.fst π' (m ≫ π')
  let q₂ : pullback π' (m ≫ π') ⟶ A := pullback.snd π' (m ≫ π')
  have hp₁_mono : Mono p₁ := pullback.fst_of_mono
  have hq₁_mono : Mono q₁ := pullback.fst_of_mono
  let kP : A ⟶ pullback π (m' ≫ π) := pullback.lift m 0 (by simp [π, hse₁.w])
  let sP : B ⟶ pullback π (m' ≫ π) := pullback.lift m' (𝟙 B) (by simp)
  let kQ : B ⟶ pullback π' (m ≫ π') := pullback.lift m' 0 (by simp [π', hse₂.w])
  let sQ : A ⟶ pullback π' (m ≫ π') := pullback.lift m (𝟙 A) (by simp)
  let r₁ : pullback p₁ q₁ ⟶ pullback π (m' ≫ π) := pullback.fst p₁ q₁
  let r₂ : pullback p₁ q₁ ⟶ pullback π' (m ≫ π') := pullback.snd p₁ q₁
  have hr₁_mono : Mono r₁ := pullback.fst_of_mono
  have hr₁p₁_mono : Mono (r₁ ≫ p₁) := mono_comp r₁ p₁
  let kR : A ⟶ pullback p₁ q₁ := pullback.lift kP sQ (by simp [kP, sQ, p₁, q₁])
  let sR : B ⟶ pullback p₁ q₁ := pullback.lift sP kQ (by simp [sP, kQ, p₁, q₁])
  have hkR_r₁ : kR ≫ r₁ = kP := pullback.lift_fst kP sQ _
  have hkR_r₂ : kR ≫ r₂ = sQ := pullback.lift_snd kP sQ _
  have hsR_r₁ : sR ≫ r₁ = sP := pullback.lift_fst sP kQ _
  have hsR_r₂ : sR ≫ r₂ = kQ := pullback.lift_snd sP kQ _
  have hkR_D : kR ≫ r₁ ≫ p₁ = m := by
    rw [← Category.assoc, hkR_r₁]
    exact pullback.lift_fst m 0 _
  have hsR_D : sR ≫ r₁ ≫ p₁ = m' := by
    rw [← Category.assoc, hsR_r₁]
    exact pullback.lift_fst m' (𝟙 B) _
  have hkR_f : kR ≫ r₁ ≫ p₂ = 0 := by
    rw [← Category.assoc, hkR_r₁]
    exact pullback.lift_snd m 0 _
  have hsR_f : sR ≫ r₁ ≫ p₂ = 𝟙 B := by
    rw [← Category.assoc, hsR_r₁]
    exact pullback.lift_snd m' (𝟙 B) _
  have hxπ : ∀ {W : C} {x : W ⟶ pullback p₁ q₁}, x ≫ r₁ ≫ p₂ = 0 → (x ≫ r₁ ≫ p₁) ≫ π = 0 := by
    intro W x hx
    calc (x ≫ r₁ ≫ p₁) ≫ π
      _ = x ≫ r₁ ≫ (p₁ ≫ π) := by simp [Category.assoc]
      _ = x ≫ r₁ ≫ (p₂ ≫ m' ≫ π) := by rw [pullback.condition]
      _ = (x ≫ r₁ ≫ p₂) ≫ m' ≫ π := by simp [Category.assoc]
      _ = 0 := by rw [hx, zero_comp]
  have hkR_ker : IsLimit (KernelFork.ofι kR hkR_f) := by
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} x hx ↦ (KernelFork.IsLimit.lift' hse₁.isLimitKernelFork (x ≫ r₁ ≫ p₁) (hxπ hx)).1)
      (fun {W} x hx ↦ ?_)
      (fun {W} x hx u hu ↦ ?_)
    · apply (cancel_mono (r₁ ≫ p₁)).mp
      rw [Category.assoc, hkR_D]
      exact (KernelFork.IsLimit.lift' hse₁.isLimitKernelFork (x ≫ r₁ ≫ p₁) (hxπ hx)).2
    · apply (cancel_mono m).mp
      have huD : u ≫ m = x ≫ r₁ ≫ p₁ := by
        calc u ≫ m = u ≫ (kR ≫ r₁ ≫ p₁) := congrArg (u ≫ ·) hkR_D.symm
          _ = (u ≫ kR) ≫ r₁ ≫ p₁ := by rw [Category.assoc]
          _ = x ≫ r₁ ≫ p₁ := by rw [hu]
      exact huD.trans
        (KernelFork.IsLimit.lift' hse₁.isLimitKernelFork (x ≫ r₁ ≫ p₁) (hxπ hx)).2.symm
  let S_R : SplitShortExact C :=
    { K := A
      A := pullback p₁ q₁
      B := B
      k := kR
      f := r₁ ≫ p₂
      s := sR
      w := hkR_f
      isKernel := hkR_ker
      sec := hsR_f }
  let φ : pullback p₁ q₁ ⟶ A ⨯ B := prod.lift (r₂ ≫ q₂) (r₁ ≫ p₂)
  have hcomm_k : 𝟙 A ≫ leftIncl A B = kR ≫ φ := by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [leftIncl_fst, Category.assoc, prod.lift_fst, ← Category.assoc, hkR_r₂]
      exact (pullback.lift_snd m (𝟙 A) _).symm
    · rw [leftIncl_snd, Category.assoc, prod.lift_snd, hkR_f]
  have hcomm_f : φ ≫ prod.snd = (r₁ ≫ p₂) ≫ 𝟙 B := by
    rw [prod.lift_snd, Category.comp_id]
  have hcomm_s : 𝟙 B ≫ rightIncl A B = sR ≫ φ := by
    rw [Category.id_comp]
    apply prod.hom_ext
    · rw [rightIncl_fst, Category.assoc, prod.lift_fst, ← Category.assoc, hsR_r₂]
      exact (pullback.lift_snd m' 0 _).symm
    · rw [rightIncl_snd, Category.assoc, prod.lift_snd, hsR_f]
  let ψ : S_R ⟶ prodSplitShortExact A B :=
    { τK := 𝟙 A
      τA := φ
      τB := 𝟙 B
      comm_k := hcomm_k
      comm_f := hcomm_f
      comm_s := hcomm_s }
  have : IsIso ψ.τK := inferInstanceAs (IsIso (𝟙 A))
  have : IsIso ψ.τB := inferInstanceAs (IsIso (𝟙 B))
  have hφ_iso : IsIso φ := SplitShortExact.isIso_τA_of_isProtomodular hP ψ
  let t : A ⨯ B ⟶ D := inv φ ≫ r₁ ≫ p₁
  refine ⟨t, mono_comp (inv φ) (r₁ ≫ p₁), ?_, ?_⟩
  · have hl_inv : leftIncl A B ≫ inv φ = kR := by
      rw [IsIso.comp_inv_eq, ← Category.id_comp (leftIncl A B), hcomm_k]
    rw [← Category.assoc, hl_inv, hkR_D]
  · have hr_inv : rightIncl A B ≫ inv φ = sR := by
      rw [IsIso.comp_inv_eq, ← Category.id_comp (rightIncl A B), hcomm_s]
    rw [← Category.assoc, hr_inv, hsR_D]

/-- Theorem 3.1: in a homological category, given two normal monomorphisms
`m : A ⟶ D` and `m' : B ⟶ D` whose pullback intersection is zero, there exists a unique morphism
`t : A ⨯ B ⟶ D` satisfying `leftIncl A B ≫ t = m` and `rightIncl A B ≫ t = m'`. -/
theorem existsUnique_prod_desc_of_disjoint_normalMonos (hC : IsHomological C)
    [HasBinaryProducts C] {A B D : C} (m : A ⟶ D) (m' : B ⟶ D) [HasPullback m m']
    (hm : IsNormalMono m) (hm' : IsNormalMono m') (hdisj : IsZero (pullback m m')) :
    ∃! t : A ⨯ B ⟶ D, leftIncl A B ≫ t = m ∧ rightIncl A B ≫ t = m' := by
  have hdisj_eq : ∀ {W : C} (a : W ⟶ A) (b : W ⟶ B), a ≫ m = b ≫ m' → a = 0 ∧ b = 0 := by
    intro W a b hab
    have hl : pullback.lift a b hab = 0 := hdisj.eq_of_tgt _ 0
    exact ⟨by rw [← pullback.lift_fst a b hab, hl, zero_comp],
      by rw [← pullback.lift_snd a b hab, hl, zero_comp]⟩
  obtain ⟨t, _, hl, hr⟩ := exists_mono_prod_desc_of_disjoint_normalMonos hC m m' hm hm' hdisj_eq
  refine ⟨t, ⟨hl, hr⟩, fun t' ⟨hl', hr'⟩ ↦ ?_⟩
  have hEq : HasEqualizers C := by
    have := hC.hasFiniteLimits
    infer_instance
  exact (prodSplitShortExact A B).hom_ext_of_isProtomodular hC.isProtomodular
    (hl'.trans hl.symm) (hr'.trans hr.symm)

/-- Theorem 3.1 (repaired): in a homological category, the unique morphism
`t : A ⨯ B ⟶ D` induced by two disjoint normal monomorphisms `m : A ⟶ D` and `m' : B ⟶ D` is a
monomorphism and represents the supremum of `m` and `m'` in `Subobject D`. -/
theorem mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos (hC : IsHomological C)
    [HasBinaryProducts C] {A B D : C} {m : A ⟶ D} {m' : B ⟶ D} [HasPullback m m']
    (hm : IsNormalMono m) (hm' : IsNormalMono m') (hdisj : IsZero (pullback m m'))
    {t : A ⨯ B ⟶ D} (hl : leftIncl A B ≫ t = m) (hr : rightIncl A B ≫ t = m') :
    ∃ (ht : Mono t),
      IsLUB {@Subobject.mk _ _ _ _ m hm.mono, @Subobject.mk _ _ _ _ m' hm'.mono}
        (@Subobject.mk _ _ _ _ t ht) := by
  have hdisj_eq : ∀ {W : C} (a : W ⟶ A) (b : W ⟶ B), a ≫ m = b ≫ m' → a = 0 ∧ b = 0 := by
    intro W a b hab
    have hlift : pullback.lift a b hab = 0 := hdisj.eq_of_tgt _ 0
    exact ⟨by rw [← pullback.lift_fst a b hab, hlift, zero_comp],
      by rw [← pullback.lift_snd a b hab, hlift, zero_comp]⟩
  obtain ⟨t₀, ht₀_mono, hl₀, hr₀⟩ :=
    exists_mono_prod_desc_of_disjoint_normalMonos hC m m' hm hm' hdisj_eq
  have hEq : HasEqualizers C := by
    have := hC.hasFiniteLimits
    infer_instance
  have ht_eq : t = t₀ :=
    (prodSplitShortExact A B).hom_ext_of_isProtomodular hC.isProtomodular
      (hl.trans hl₀.symm) (hr.trans hr₀.symm)
  have ht_mono : Mono t := ht_eq.symm ▸ ht₀_mono
  have : Mono m := hm.mono
  have : Mono m' := hm'.mono
  refine ⟨ht_mono, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · exact Subobject.mk_le_mk_of_comm (leftIncl A B) hl
    · exact Subobject.mk_le_mk_of_comm (rightIncl A B) hr
  · intro s hs
    have hms : Subobject.mk m ≤ s := hs (Set.mem_insert _ _)
    have hm's : Subobject.mk m' ≤ s := hs (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [← Subobject.mk_arrow s] at hms hm's ⊢
    let u : A ⟶ (s : C) := Subobject.ofMkLEMk m s.arrow hms
    let v : B ⟶ (s : C) := Subobject.ofMkLEMk m' s.arrow hm's
    have hu : u ≫ s.arrow = m := Subobject.ofMkLEMk_comp hms
    have hv : v ≫ s.arrow = m' := Subobject.ofMkLEMk_comp hm's
    have : HasPullbacks C := hC.hasPullbacks
    let e : pullback t s.arrow ⟶ A ⨯ B := pullback.fst t s.arrow
    let g : pullback t s.arrow ⟶ (s : C) := pullback.snd t s.arrow
    have he_mono : Mono e := pullback.fst_of_mono
    let a : A ⟶ pullback t s.arrow := pullback.lift (leftIncl A B) u (by rw [hl, hu])
    let b : B ⟶ pullback t s.arrow := pullback.lift (rightIncl A B) v (by rw [hr, hv])
    have he_iso : IsIso e :=
      isIso_of_leftIncl_rightIncl_factor hC e a b
        (pullback.lift_fst (leftIncl A B) u _)
        (pullback.lift_fst (rightIncl A B) v _)
    refine Subobject.mk_le_mk_of_comm (inv e ≫ g) ?_
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

end Theorem31

end Papers.arxiv_2607_23105
