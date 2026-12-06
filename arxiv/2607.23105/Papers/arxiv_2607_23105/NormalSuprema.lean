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

public import Papers.arxiv_2607_23105.HomologicalPrelims
public import PaperLib.CategoryTheory.RegularCategory.NormalSubobject
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Normal Subobject Suprema in Homological Categories

This module formalizes Section 3 (Propositions 3.2, 3.3, and 3.4) of Dali Zangurashvili's paper
*The factorization system of a radical on a homological category* (`arXiv:2607.23105`):

1. Proposition 3.2: for two normal subobjects `i₁ : H ⟶ X` and `i₂ : K ⟶ X`
   in a homological category, their intersection `H ∩ K` is normal in `H`, `K`, and `X`
   (`intersection_isNormalMono`); their images `φ(H)` and `φ(K)` in `X / (H ∩ K)` are disjoint
   normal subobjects (`image_quotient_isNormalMono_and_disjoint`); and pulling back the couniversal
   morphism `t : φ(H) ⨯ φ(K) ⟶ X / (H ∩ K)` along `φ` constructs their supremum `H + K ⟶ X`
   (`normalSup_diagram_isLUB`).
2. Proposition 3.3: in the supremum diagram of Proposition 3.2, the composite
   `φ_{H,K} ≫ prod.fst` is a cokernel of `i'₂ : K ⟶ H + K` (and `i'₂` is its kernel), and
   symmetrically `φ_{H,K} ≫ prod.snd` is a cokernel of `i'₁ : H ⟶ H + K` (and `i'₁` is its kernel)
   (`cokernel_of_right_incl_in_normalSup`, `cokernel_of_left_incl_in_normalSup`).
3. Proposition 3.4: for two normal subobjects `i₁ : H ⟶ X` and `i₂ : K ⟶ X`
   with cokernels `π₁` and `π₂` and supremum `i : H + K ⟶ X`, the three conditions
   `IsRegularEpi (i₁ ≫ π₂)`, `IsIso i`, and `IsRegularEpi (i₂ ≫ π₁)` are equivalent
   (`tfae_normalSup_isIso`, `isRegularEpi_comp_cokernel_iff_isIso_sup`,
   `isRegularEpi_comp_cokernel_iff_sup_eq_top`).

## Main declarations
- `Papers.arxiv_2607_23105.intersection_isNormalMono`
- `Papers.arxiv_2607_23105.image_quotient_isNormalMono_and_disjoint`
- `Papers.arxiv_2607_23105.normalSup_diagram_isLUB`
- `Papers.arxiv_2607_23105.exists_normalSup`
- `Papers.arxiv_2607_23105.cokernel_of_right_incl_in_normalSup`
- `Papers.arxiv_2607_23105.cokernel_of_left_incl_in_normalSup`
- `Papers.arxiv_2607_23105.tfae_normalSup_isIso`
- `Papers.arxiv_2607_23105.isRegularEpi_comp_cokernel_iff_isIso_sup`
- `Papers.arxiv_2607_23105.isRegularEpi_comp_cokernel_iff_sup_eq_top`

## Source correspondence
- `Factorization_system.tex` Section 3: Proposition 3.2 (lines 285--301),
  Proposition 3.3 (lines 303--305),
  Proposition 3.4 (lines 309--358)

## Formalization Notes
- Proposition 3.2 invokes the couniversal morphism `t` of Theorem 3.1; only monomorphicity of
  `t` (not normality of `t`) is used here, so
  Propositions 3.2, 3.3, and 3.4 hold verbatim in every homological category.
-/

public section

namespace Papers.arxiv_2607_23105

open CategoryTheory CategoryTheory.Limits

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

section PrivateHelpers

private lemma isRegularEpi_of_isColimit_cokernelCofork {P X Q : C} {j : P ⟶ X} {φ : X ⟶ Q}
    {wφ : j ≫ φ = 0} (hφ : IsColimit (CokernelCofork.ofπ φ wφ)) : IsRegularEpi φ :=
  ⟨⟨{ W := P
      left := j
      right := 0
      w := by simp [wφ]
      isColimit := hφ }⟩⟩

private lemma nonempty_isLimit_kernel_of_isNormalMono_of_isColimit_cokernel
    (hC : IsHomological C) {K X Q : C} {k : K ⟶ X} (hk : IsNormalMono k)
    {π : X ⟶ Q} {w : k ≫ π = 0} (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    Nonempty (IsLimit (KernelFork.ofι k w)) := by
  obtain ⟨hcok, ⟨hker⟩, _⟩ := normalMono_hasCokernel_and_isKernel hC hk
  let e : Q ⟶ @cokernel _ _ _ _ _ k hcok :=
    hπ.desc (CokernelCofork.ofπ (@cokernel.π _ _ _ _ _ k hcok)
      (@cokernel.condition _ _ _ _ _ k hcok))
  have hπe : π ≫ e = @cokernel.π _ _ _ _ _ k hcok :=
    hπ.fac _ WalkingParallelPair.one
  have : Mono k := hk.mono
  refine ⟨KernelFork.IsLimit.ofι _ _
    (fun {W} x hx ↦
      (KernelFork.IsLimit.lift' hker x (by rw [← hπe, ← Category.assoc, hx, zero_comp])).1)
    (fun {W} x hx ↦
      (KernelFork.IsLimit.lift' hker x (by rw [← hπe, ← Category.assoc, hx, zero_comp])).2)
    (fun {W} x hx u hu ↦ by
      apply (cancel_mono k).mp
      exact hu.trans
        (KernelFork.IsLimit.lift' hker x
          (by rw [← hπe, ← Category.assoc, hx, zero_comp])).2.symm)⟩

private lemma isNormalMono_pullback_fst {A B X : C} {f : A ⟶ X} {k : B ⟶ X} [HasPullback f k]
    (hk : IsNormalMono k) : IsNormalMono (pullback.fst f k) := by
  obtain ⟨⟨Z, g, w, hlim⟩⟩ := (isNormalMono_iff k).mp hk
  have : Mono k := hk.mono
  have : Mono (pullback.fst f k) := pullback.fst_of_mono
  have hw : pullback.fst f k ≫ f ≫ g = 0 := by
    rw [← Category.assoc, pullback.condition, Category.assoc, w, comp_zero]
  refine (isNormalMono_iff _).mpr ⟨{ Z := Z, g := f ≫ g, w := hw, isLimit := ?_ }⟩
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} x hx ↦
      pullback.lift x
        (KernelFork.IsLimit.lift' hlim (x ≫ f) (by rw [Category.assoc, hx])).1
        (show x ≫ f = _ ≫ k from
          (KernelFork.IsLimit.lift' hlim (x ≫ f) (by rw [Category.assoc, hx])).2.symm))
    (fun {W} x hx ↦ pullback.lift_fst _ _ _)
    (fun {W} x hx u hu ↦ by
      apply (cancel_mono (pullback.fst f k)).mp
      rw [hu]
      exact (pullback.lift_fst _ _ _).symm)

private lemma isNormalMono_pullback_snd {A B X : C} {k : A ⟶ X} {f : B ⟶ X} [HasPullback k f]
    (hk : IsNormalMono k) : IsNormalMono (pullback.snd k f) := by
  obtain ⟨⟨Z, g, w, hlim⟩⟩ := (isNormalMono_iff k).mp hk
  have : Mono k := hk.mono
  have : Mono (pullback.snd k f) := pullback.snd_of_mono
  have hw : pullback.snd k f ≫ f ≫ g = 0 := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc, w, comp_zero]
  refine (isNormalMono_iff _).mpr ⟨{ Z := Z, g := f ≫ g, w := hw, isLimit := ?_ }⟩
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} x hx ↦
      pullback.lift
        (KernelFork.IsLimit.lift' hlim (x ≫ f) (by rw [Category.assoc, hx])).1
        x
        (show _ ≫ k = x ≫ f from
          (KernelFork.IsLimit.lift' hlim (x ≫ f) (by rw [Category.assoc, hx])).2))
    (fun {W} x hx ↦ pullback.lift_snd _ _ _)
    (fun {W} x hx u hu ↦ by
      apply (cancel_mono (pullback.snd k f)).mp
      rw [hu]
      exact (pullback.lift_snd _ _ _).symm)

private lemma isLimit_image_quotient_kernel (hC : IsHomological C)
    {P X H Q Q₁ φH : C} {j : P ⟶ X} {i₁ : H ⟶ X} {p₁ : P ⟶ H} (hp₁ : p₁ ≫ i₁ = j)
    {φ : X ⟶ Q} {wφ : j ≫ φ = 0} (hφ : IsColimit (CokernelCofork.ofπ φ wφ))
    {π₁ : X ⟶ Q₁} {w₁ : i₁ ≫ π₁ = 0} (hker₁ : IsLimit (KernelFork.ofι i₁ w₁))
    {e₁ : H ⟶ φH} [IsRegularEpi e₁] {m₁ : φH ⟶ Q} [Mono m₁] (hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ) :
    ∃ (σ₁ : Q ⟶ Q₁) (_ : φ ≫ σ₁ = π₁) (hm₁σ₁ : m₁ ≫ σ₁ = 0),
      Nonempty (IsLimit (KernelFork.ofι m₁ hm₁σ₁)) := by
  have := hC.regular
  have := hC.hasFiniteLimits
  have hφ_reg : IsRegularEpi φ := isRegularEpi_of_isColimit_cokernelCofork hφ
  have hjπ₁ : j ≫ π₁ = 0 := by rw [← hp₁, Category.assoc, w₁, comp_zero]
  let σ₁ : Q ⟶ Q₁ := hφ.desc (CokernelCofork.ofπ π₁ hjπ₁)
  have hφσ₁ : φ ≫ σ₁ = π₁ := hφ.fac (CokernelCofork.ofπ π₁ hjπ₁) WalkingParallelPair.one
  have : Epi e₁ := (IsRegularEpi.getStruct e₁).epi
  have hm₁σ₁ : m₁ ≫ σ₁ = 0 := by
    apply (cancel_epi e₁).mp
    rw [← Category.assoc, hfac₁, Category.assoc, hφσ₁, w₁, comp_zero]
  refine ⟨σ₁, hφσ₁, hm₁σ₁, ⟨?_⟩⟩
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} y hy ↦ by
      let q₂ : pullback φ y ⟶ X := pullback.fst φ y
      let q₁ : pullback φ y ⟶ W := pullback.snd φ y
      have hq₁_reg : IsRegularEpi q₁ :=
        Regular.regularEpiIsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback φ y)
          ((MorphismProperty.regularEpi_iff φ).mpr hφ_reg)
      have : StrongEpi q₁ := (strongEpi_iff_isRegularEpi q₁).mpr hq₁_reg
      have hq₂π₁ : q₂ ≫ π₁ = 0 := by
        rw [← hφσ₁, ← Category.assoc, pullback.condition, Category.assoc, hy, comp_zero]
      let r : pullback φ y ⟶ H := (KernelFork.IsLimit.lift' hker₁ q₂ hq₂π₁).1
      have hr : r ≫ i₁ = q₂ := (KernelFork.IsLimit.lift' hker₁ q₂ hq₂π₁).2
      have hsq : CommSq (r ≫ e₁) q₁ m₁ y :=
        ⟨by rw [Category.assoc, hfac₁, ← Category.assoc, hr]; exact pullback.condition⟩
      exact hsq.lift)
    (fun {W} y hy ↦ by
      dsimp only
      exact CommSq.fac_right _)
    (fun {W} y hy u hu ↦ by
      apply (cancel_mono m₁).mp
      dsimp only
      rw [hu, CommSq.fac_right])

omit [HasZeroMorphisms C] in
private lemma mono_of_isPullback_snd_mono {P A B X : C} {p₁ : P ⟶ A} {p₂ : P ⟶ B}
    {f : A ⟶ X} {g : B ⟶ X} (hpb : IsPullback p₁ p₂ f g) [Mono g] : Mono p₁ := by
  refine ⟨fun {W} u v huv ↦ ?_⟩
  apply hpb.hom_ext huv
  apply (cancel_mono g).mp
  rw [Category.assoc, ← hpb.w, ← Category.assoc, huv, Category.assoc, hpb.w, Category.assoc]

private lemma isIso_of_factors_leftIncl_rightIncl (hC : IsHomological C) [HasBinaryProducts C]
    {A B E : C} {r : E ⟶ A ⨯ B} [Mono r] {l₁ : A ⟶ E} {l₂ : B ⟶ E}
    (hl₁ : l₁ ≫ r = leftIncl A B) (hl₂ : l₂ ≫ r = rightIncl A B) : IsIso r := by
  have := hC.hasFiniteLimits
  have := mono_leftIncl A B
  have := mono_rightIncl A B
  obtain ⟨_, hsup⟩ :=
    mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos hC (isNormalMono_leftIncl A B)
      (isNormalMono_rightIncl A B) (isZero_pullback_leftIncl_rightIncl A B)
      (t := 𝟙 (A ⨯ B)) (Category.comp_id _) (Category.comp_id _)
  have hub : Subobject.mk r ∈ upperBounds
      {@Subobject.mk _ _ _ _ (leftIncl A B) (isNormalMono_leftIncl A B).mono,
       @Subobject.mk _ _ _ _ (rightIncl A B) (isNormalMono_rightIncl A B).mono} := by
    intro s hs
    rcases hs with rfl | rfl
    · exact Subobject.mk_le_mk_of_comm l₁ hl₁
    · exact Subobject.mk_le_mk_of_comm l₂ hl₂
  have hle : Subobject.mk (𝟙 (A ⨯ B)) ≤ Subobject.mk r := hsup.2 hub
  let v : A ⨯ B ⟶ E := Subobject.ofMkLEMk (𝟙 (A ⨯ B)) r hle
  have hvr : v ≫ r = 𝟙 (A ⨯ B) := Subobject.ofMkLEMk_comp hle
  have hrv : r ≫ v = 𝟙 E := by
    apply (cancel_mono r).mp
    rw [Category.assoc, hvr, Category.comp_id, Category.id_comp]
  exact ⟨⟨v, hrv, hvr⟩⟩

omit [HasZeroMorphisms C] in
private lemma isRegularEpi_of_splitEpi [Regular C] {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ f = 𝟙 Y) : IsRegularEpi f := by
  have : IsSplitEpi f := ⟨⟨s, hs⟩⟩
  exact isRegularEpi_of_strongEpi f

end PrivateHelpers

section Proposition31

/-- Proposition 3.2(a): in a homological category, the intersection
`H ∩ K = pullback i₁ i₂` of two normal subobjects `i₁ : H ⟶ X` and `i₂ : K ⟶ X` is a normal
subobject of `H`, of `K`, and of `X`. -/
theorem intersection_isNormalMono (hC : IsHomological C) {X H K : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} [HasPullback i₁ i₂]
    (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂) :
    IsNormalMono (pullback.fst i₁ i₂) ∧
      IsNormalMono (pullback.snd i₁ i₂) ∧
      IsNormalMono (pullback.fst i₁ i₂ ≫ i₁) := by
  have := hC.hasFiniteLimits
  exact ⟨isNormalMono_pullback_fst hi₂, isNormalMono_pullback_snd hi₁, hi₁.pullback_comp hi₂⟩

/-- Proposition 3.2(b): in a homological category, for two normal subobjects
`i₁ : H ⟶ X` and `i₂ : K ⟶ X` with intersection quotient `φ : X ⟶ Q`, the regular images
`m₁ : φH ⟶ Q` and `m₂ : φK ⟶ Q` of `i₁ ≫ φ` and `i₂ ≫ φ` are normal monomorphisms whose pullback
intersection is a zero object. -/
theorem image_quotient_isNormalMono_and_disjoint (hC : IsHomological C) {X H K Q φH φK : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} [HasPullback i₁ i₂]
    (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {φ : X ⟶ Q} {wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0}
    (hφ : IsColimit (CokernelCofork.ofπ φ wφ))
    {e₁ : H ⟶ φH} [IsRegularEpi e₁] {m₁ : φH ⟶ Q} [Mono m₁] (hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ)
    {e₂ : K ⟶ φK} [IsRegularEpi e₂] {m₂ : φK ⟶ Q} [Mono m₂] (hfac₂ : e₂ ≫ m₂ = i₂ ≫ φ)
    [HasPullback m₁ m₂] :
    IsNormalMono m₁ ∧ IsNormalMono m₂ ∧ IsZero (pullback m₁ m₂) := by
  have := hC.regular
  have := hC.hasFiniteLimits
  obtain ⟨hcok₁, ⟨hker₁⟩, _⟩ := normalMono_hasCokernel_and_isKernel hC hi₁
  obtain ⟨hcok₂, ⟨hker₂⟩, _⟩ := normalMono_hasCokernel_and_isKernel hC hi₂
  obtain ⟨σ₁, hφσ₁, hm₁σ₁, ⟨hker_m₁⟩⟩ :=
    isLimit_image_quotient_kernel hC (rfl : pullback.fst i₁ i₂ ≫ i₁ = pullback.fst i₁ i₂ ≫ i₁)
      hφ hker₁ hfac₁
  obtain ⟨σ₂, hφσ₂, hm₂σ₂, ⟨hker_m₂⟩⟩ :=
    isLimit_image_quotient_kernel hC (pullback.condition (f := i₁) (g := i₂)).symm
      hφ hker₂ hfac₂
  have hm₁ : IsNormalMono m₁ :=
    (isNormalMono_iff m₁).mpr ⟨{ Z := _, g := σ₁, w := hm₁σ₁, isLimit := hker_m₁ }⟩
  have hm₂ : IsNormalMono m₂ :=
    (isNormalMono_iff m₂).mpr ⟨{ Z := _, g := σ₂, w := hm₂σ₂, isLimit := hker_m₂ }⟩
  refine ⟨hm₁, hm₂, ?_⟩
  let u : pullback m₁ m₂ ⟶ φH := pullback.fst m₁ m₂
  let v : pullback m₁ m₂ ⟶ φK := pullback.snd m₁ m₂
  have huv : u ≫ m₁ = v ≫ m₂ := pullback.condition
  let q₂ : pullback φ (u ≫ m₁) ⟶ X := pullback.fst φ (u ≫ m₁)
  let q₁ : pullback φ (u ≫ m₁) ⟶ pullback m₁ m₂ := pullback.snd φ (u ≫ m₁)
  have hq₂φ : q₂ ≫ φ = q₁ ≫ u ≫ m₁ := pullback.condition
  have hφ_reg : IsRegularEpi φ := isRegularEpi_of_isColimit_cokernelCofork hφ
  have hq₁_reg : IsRegularEpi q₁ :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback φ (u ≫ m₁))
      ((MorphismProperty.regularEpi_iff φ).mpr hφ_reg)
  have : Epi q₁ := (IsRegularEpi.getStruct q₁).epi
  have hq₂π₁ : q₂ ≫ @cokernel.π _ _ _ _ _ i₁ hcok₁ = 0 := by
    rw [← hφσ₁, ← Category.assoc, hq₂φ, Category.assoc, Category.assoc, hm₁σ₁, comp_zero,
      comp_zero]
  have hq₂π₂ : q₂ ≫ @cokernel.π _ _ _ _ _ i₂ hcok₂ = 0 :=
    calc q₂ ≫ @cokernel.π _ _ _ _ _ i₂ hcok₂
      _ = (q₂ ≫ φ) ≫ σ₂ := by rw [← hφσ₂, Category.assoc]
      _ = q₁ ≫ (u ≫ m₁) ≫ σ₂ := by rw [hq₂φ, Category.assoc]
      _ = q₁ ≫ (v ≫ m₂) ≫ σ₂ := congrArg (fun f ↦ q₁ ≫ f ≫ σ₂) huv
      _ = 0 := by rw [Category.assoc, hm₂σ₂, comp_zero, comp_zero]
  obtain ⟨r₁, hr₁⟩ := KernelFork.IsLimit.lift' hker₁ q₂ hq₂π₁
  obtain ⟨r₂, hr₂⟩ := KernelFork.IsLimit.lift' hker₂ q₂ hq₂π₂
  have hr₁' : r₁ ≫ i₁ = q₂ := hr₁
  have hr₂' : r₂ ≫ i₂ = q₂ := hr₂
  let r : pullback φ (u ≫ m₁) ⟶ pullback i₁ i₂ := pullback.lift r₁ r₂ (hr₁'.trans hr₂'.symm)
  have hrj : r ≫ (pullback.fst i₁ i₂ ≫ i₁) = q₂ := by
    rw [← Category.assoc]
    change (pullback.lift r₁ r₂ _ ≫ pullback.fst i₁ i₂) ≫ i₁ = q₂
    rw [pullback.lift_fst, hr₁']
  have hq₁um₁ : q₁ ≫ (u ≫ m₁) = 0 := by
    rw [← hq₂φ, ← hrj, Category.assoc, wφ, comp_zero]
  have hum₁ : u ≫ m₁ = 0 := (cancel_epi q₁).mp (by rw [hq₁um₁, comp_zero])
  have hu : u = 0 := (cancel_mono m₁).mp (by rw [hum₁, zero_comp])
  have hv : v = 0 := (cancel_mono m₂).mp (by rw [← huv, hum₁, zero_comp])
  have hid : 𝟙 (pullback m₁ m₂) = 0 :=
    pullback.hom_ext (by simp [u, hu]) (by simp [v, hv])
  exact ⟨fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.id_comp f, hid, zero_comp] }⟩,
    fun _ ↦ ⟨{ default := 0, uniq := fun f ↦ by rw [← Category.comp_id f, hid, comp_zero] }⟩⟩

/-- Proposition 3.2(c): in the pullback square `IsPullback i φHK φ t` of
diagram (3.2), `i : S ⟶ X` is a monomorphism, `φHK : S ⟶ φH ⨯ φK` is a regular epimorphism,
there are unique morphisms `i'₁ : H ⟶ S` and `i'₂ : K ⟶ S` making the diagram commute, and `i`
represents the supremum of `i₁` and `i₂` in `Subobject X`. -/
theorem normalSup_diagram_isLUB (hC : IsHomological C) [HasBinaryProducts C]
    {X H K Q φH φK S : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} [HasPullback i₁ i₂]
    (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {φ : X ⟶ Q} {wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0}
    (hφ : IsColimit (CokernelCofork.ofπ φ wφ))
    {e₁ : H ⟶ φH} [IsRegularEpi e₁] {m₁ : φH ⟶ Q} [Mono m₁] (hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ)
    {e₂ : K ⟶ φK} [IsRegularEpi e₂] {m₂ : φK ⟶ Q} [Mono m₂] (hfac₂ : e₂ ≫ m₂ = i₂ ≫ φ)
    {t : φH ⨯ φK ⟶ Q} (hl : leftIncl φH φK ≫ t = m₁) (hr : rightIncl φH φK ≫ t = m₂)
    {i : S ⟶ X} {φHK : S ⟶ φH ⨯ φK} (hpb : IsPullback i φHK φ t) :
    ∃ (hi : Mono i),
      IsRegularEpi φHK ∧
      (∃! i'₁ : H ⟶ S, i'₁ ≫ i = i₁ ∧ i'₁ ≫ φHK = e₁ ≫ leftIncl φH φK) ∧
      (∃! i'₂ : K ⟶ S, i'₂ ≫ i = i₂ ∧ i'₂ ≫ φHK = e₂ ≫ rightIncl φH φK) ∧
      IsLUB {@Subobject.mk _ _ _ _ i₁ hi₁.mono, @Subobject.mk _ _ _ _ i₂ hi₂.mono}
        (@Subobject.mk _ _ _ _ i hi) := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  obtain ⟨hm₁, hm₂, hdisj⟩ :=
    image_quotient_isNormalMono_and_disjoint hC hi₁ hi₂ hφ hfac₁ hfac₂
  obtain ⟨ht_mono, _⟩ :=
    mono_and_isLUB_of_prod_desc_of_disjoint_normalMonos hC hm₁ hm₂ hdisj hl hr
  have hi_mono : Mono i := mono_of_isPullback_snd_mono hpb
  have hφ_reg : IsRegularEpi φ := isRegularEpi_of_isColimit_cokernelCofork hφ
  have hφHK_reg : IsRegularEpi φHK :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb
      ((MorphismProperty.regularEpi_iff φ).mpr hφ_reg)
  have hcomm₁ : i₁ ≫ φ = (e₁ ≫ leftIncl φH φK) ≫ t := by
    rw [Category.assoc, hl, hfac₁]
  have hcomm₂ : i₂ ≫ φ = (e₂ ≫ rightIncl φH φK) ≫ t := by
    rw [Category.assoc, hr, hfac₂]
  let i'₁ : H ⟶ S := hpb.lift i₁ (e₁ ≫ leftIncl φH φK) hcomm₁
  let i'₂ : K ⟶ S := hpb.lift i₂ (e₂ ≫ rightIncl φH φK) hcomm₂
  have hi'₁_i : i'₁ ≫ i = i₁ := hpb.lift_fst _ _ _
  have hi'₁_φ : i'₁ ≫ φHK = e₁ ≫ leftIncl φH φK := hpb.lift_snd _ _ _
  have hi'₂_i : i'₂ ≫ i = i₂ := hpb.lift_fst _ _ _
  have hi'₂_φ : i'₂ ≫ φHK = e₂ ≫ rightIncl φH φK := hpb.lift_snd _ _ _
  have huniq₁ : ∃! f : H ⟶ S, f ≫ i = i₁ ∧ f ≫ φHK = e₁ ≫ leftIncl φH φK :=
    ⟨i'₁, ⟨hi'₁_i, hi'₁_φ⟩, fun f ⟨hf, _⟩ ↦ (cancel_mono i).mp (hf.trans hi'₁_i.symm)⟩
  have huniq₂ : ∃! f : K ⟶ S, f ≫ i = i₂ ∧ f ≫ φHK = e₂ ≫ rightIncl φH φK :=
    ⟨i'₂, ⟨hi'₂_i, hi'₂_φ⟩, fun f ⟨hf, _⟩ ↦ (cancel_mono i).mp (hf.trans hi'₂_i.symm)⟩
  have : Mono i₁ := hi₁.mono
  have : Mono i₂ := hi₂.mono
  refine ⟨hi_mono, hφHK_reg, huniq₁, huniq₂, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · exact Subobject.mk_le_mk_of_comm i'₁ hi'₁_i
    · exact Subobject.mk_le_mk_of_comm i'₂ hi'₂_i
  · intro s hs
    have h₁s : Subobject.mk i₁ ≤ s := hs (Set.mem_insert _ _)
    have h₂s : Subobject.mk i₂ ≤ s := hs (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [← Subobject.mk_arrow s] at h₁s h₂s ⊢
    let u₁ : H ⟶ (s : C) := Subobject.ofMkLEMk i₁ s.arrow h₁s
    let u₂ : K ⟶ (s : C) := Subobject.ofMkLEMk i₂ s.arrow h₂s
    have hu₁ : u₁ ≫ s.arrow = i₁ := Subobject.ofMkLEMk_comp h₁s
    have hu₂ : u₂ ≫ s.arrow = i₂ := Subobject.ofMkLEMk_comp h₂s
    let e : pullback i s.arrow ⟶ S := pullback.fst i s.arrow
    let g : pullback i s.arrow ⟶ (s : C) := pullback.snd i s.arrow
    have he_mono : Mono e := pullback.fst_of_mono
    let a₁ : H ⟶ pullback i s.arrow := pullback.lift i'₁ u₁ (by rw [hi'₁_i, hu₁])
    let a₂ : K ⟶ pullback i s.arrow := pullback.lift i'₂ u₂ (by rw [hi'₂_i, hu₂])
    have ha₁_e : a₁ ≫ e = i'₁ := pullback.lift_fst _ _ _
    have ha₂_e : a₂ ≫ e = i'₂ := pullback.lift_fst _ _ _
    let q : pullback i s.arrow ⟶ image (e ≫ φHK) := factorThruImage (e ≫ φHK)
    let r : image (e ≫ φHK) ⟶ φH ⨯ φK := image.ι (e ≫ φHK)
    have hqr : q ≫ r = e ≫ φHK := image.fac (e ≫ φHK)
    have hq_reg : IsRegularEpi q := isRegularEpi_of_strongEpi q
    have : StrongEpi e₁ := (strongEpi_iff_isRegularEpi e₁).mpr inferInstance
    have : StrongEpi e₂ := (strongEpi_iff_isRegularEpi e₂).mpr inferInstance
    have hsq₁ : CommSq (a₁ ≫ q) e₁ r (leftIncl φH φK) :=
      ⟨by rw [Category.assoc, hqr, ← Category.assoc, ha₁_e, hi'₁_φ]⟩
    have hsq₂ : CommSq (a₂ ≫ q) e₂ r (rightIncl φH φK) :=
      ⟨by rw [Category.assoc, hqr, ← Category.assoc, ha₂_e, hi'₂_φ]⟩
    have hr_iso : IsIso r :=
      isIso_of_factors_leftIncl_rightIncl hC (l₁ := hsq₁.lift) (l₂ := hsq₂.lift)
        hsq₁.fac_right hsq₂.fac_right
    have hr_reg : IsRegularEpi r := isRegularEpi_of_splitEpi r (inv r) (IsIso.inv_hom_id r)
    have heφ_reg : IsRegularEpi (e ≫ φHK) := by
      rw [← hqr]
      exact isRegularEpi_comp q r
    have hj_norm : IsNormalMono (pullback.fst i₁ i₂ ≫ i₁) :=
      (intersection_isNormalMono hC hi₁ hi₂).2.2
    obtain ⟨hker_jφ⟩ :=
      nonempty_isLimit_kernel_of_isNormalMono_of_isColimit_cokernel hC hj_norm hφ
    let j' : pullback i₁ i₂ ⟶ S := hpb.lift (pullback.fst i₁ i₂ ≫ i₁) 0 (by simp [wφ])
    have hj'_w : j' ≫ φHK = 0 := hpb.lift_snd _ _ _
    have hj'_ker : IsLimit (KernelFork.ofι j' hj'_w) := hpb.isLimitKernelForkLift hker_jφ
    have hj'_eq : j' = pullback.fst i₁ i₂ ≫ i'₁ := by
      apply (cancel_mono i).mp
      rw [hpb.lift_fst, Category.assoc, hi'₁_i]
    let j'' : pullback i₁ i₂ ⟶ pullback i s.arrow := pullback.fst i₁ i₂ ≫ a₁
    have hj''_e : j'' ≫ e = j' := by
      rw [Category.assoc, ha₁_e, ← hj'_eq]
    have hj''_w : j'' ≫ (e ≫ φHK) = 0 := by
      rw [← Category.assoc, hj''_e, hj'_w]
    have hse₂ : IsShortExact j' φHK := ⟨hj'_w, ⟨hj'_ker⟩, hφHK_reg⟩
    have hj'_mono : Mono j' := hse₂.mono_k
    have hj''_mono : Mono j'' := by
      rw [← hj''_e] at hj'_mono
      exact mono_of_mono j'' e
    have hj''_ker : IsLimit (KernelFork.ofι j'' hj''_w) := by
      refine KernelFork.IsLimit.ofι _ _
        (fun {W} x hx ↦
          (KernelFork.IsLimit.lift' hj'_ker (x ≫ e) (by rw [Category.assoc, hx])).1)
        (fun {W} x hx ↦ by
          apply (cancel_mono e).mp
          rw [Category.assoc, hj''_e]
          exact (KernelFork.IsLimit.lift' hj'_ker (x ≫ e) (by rw [Category.assoc, hx])).2)
        (fun {W} x hx u hu ↦ by
          apply (cancel_mono j'').mp
          apply (cancel_mono e).mp
          let l : W ⟶ pullback i₁ i₂ :=
            (KernelFork.IsLimit.lift' hj'_ker (x ≫ e) (by rw [Category.assoc, hx])).1
          have hl' : l ≫ j' = x ≫ e :=
            (KernelFork.IsLimit.lift' hj'_ker (x ≫ e) (by rw [Category.assoc, hx])).2
          change (u ≫ j'') ≫ e = (l ≫ j'') ≫ e
          rw [hu, Category.assoc, hj''_e, hl'])
    have hse₁ : IsShortExact j'' (e ≫ φHK) := ⟨hj''_w, ⟨hj''_ker⟩, heφ_reg⟩
    have he_iso : IsIso e :=
      hse₁.isIso_mid_of_isProtomodular hC.isProtomodular hse₂ (𝟙 _) e (𝟙 _)
        (by rw [Category.id_comp, hj''_e]) (by rw [Category.comp_id])
    refine Subobject.mk_le_mk_of_comm (inv e ≫ g) ?_
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

/-- Proposition 3.2(c) (existence): in a homological category, any two normal
subobjects `i₁ : H ⟶ X` and `i₂ : K ⟶ X` admit a supremum in `Subobject X`. -/
theorem exists_normalSup (hC : IsHomological C) {X H K : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂) :
    ∃ (S : C) (i : S ⟶ X) (hi : Mono i),
      IsLUB {@Subobject.mk _ _ _ _ i₁ hi₁.mono, @Subobject.mk _ _ _ _ i₂ hi₂.mono}
        (@Subobject.mk _ _ _ _ i hi) := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  have hj_norm : IsNormalMono (pullback.fst i₁ i₂ ≫ i₁) :=
    (intersection_isNormalMono hC hi₁ hi₂).2.2
  obtain ⟨hcok_j, _, _⟩ := normalMono_hasCokernel_and_isKernel hC hj_norm
  let φ := @cokernel.π _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  have wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0 :=
    @cokernel.condition _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  let hφ : IsColimit (CokernelCofork.ofπ φ wφ) :=
    @cokernelIsCokernel _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  have he₁_reg : IsRegularEpi (factorThruImage (i₁ ≫ φ)) :=
    isRegularEpi_of_strongEpi (factorThruImage (i₁ ≫ φ))
  have he₂_reg : IsRegularEpi (factorThruImage (i₂ ≫ φ)) :=
    isRegularEpi_of_strongEpi (factorThruImage (i₂ ≫ φ))
  obtain ⟨hm₁, hm₂, hdisj⟩ :=
    image_quotient_isNormalMono_and_disjoint hC hi₁ hi₂ hφ (image.fac _) (image.fac _)
  obtain ⟨t, ⟨hl, hr⟩, _⟩ :=
    existsUnique_prod_desc_of_disjoint_normalMonos hC (image.ι (i₁ ≫ φ)) (image.ι (i₂ ≫ φ))
      hm₁ hm₂ hdisj
  obtain ⟨hi₀_mono, _, _, _, hsup₀⟩ :=
    normalSup_diagram_isLUB hC hi₁ hi₂ hφ (image.fac _) (image.fac _) hl hr
      (IsPullback.of_hasPullback φ t)
  exact ⟨pullback φ t, pullback.fst φ t, hi₀_mono, hsup₀⟩

end Proposition31

section Proposition32

/-- Proposition 3.3 (first part): in the supremum diagram of Proposition 3.2,
`φHK ≫ prod.fst : S ⟶ φH` is a cokernel of `i'₂ : K ⟶ S`, and `i'₂` is its kernel. -/
theorem cokernel_of_right_incl_in_normalSup (hC : IsHomological C) [HasBinaryProducts C]
    {X H K Q φH φK S : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} [HasPullback i₁ i₂]
    (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {φ : X ⟶ Q} {wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0}
    (hφ : IsColimit (CokernelCofork.ofπ φ wφ))
    {e₁ : H ⟶ φH} [IsRegularEpi e₁] {m₁ : φH ⟶ Q} [Mono m₁] (hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ)
    {e₂ : K ⟶ φK} [IsRegularEpi e₂] {m₂ : φK ⟶ Q} [Mono m₂] (hfac₂ : e₂ ≫ m₂ = i₂ ≫ φ)
    {t : φH ⨯ φK ⟶ Q} (hl : leftIncl φH φK ≫ t = m₁) (hr : rightIncl φH φK ≫ t = m₂)
    {i : S ⟶ X} {φHK : S ⟶ φH ⨯ φK} (hpb : IsPullback i φHK φ t)
    {i'₂ : K ⟶ S} (hi'₂_i : i'₂ ≫ i = i₂) (hi'₂_φ : i'₂ ≫ φHK = e₂ ≫ rightIncl φH φK) :
    ∃ w : i'₂ ≫ (φHK ≫ prod.fst) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (φHK ≫ prod.fst) w)) ∧
        Nonempty (IsLimit (KernelFork.ofι i'₂ w)) := by
  have := hC.regular
  have := hC.hasFiniteLimits
  obtain ⟨hi_mono, hφHK_reg, _, _, _⟩ :=
    normalSup_diagram_isLUB hC hi₁ hi₂ hφ hfac₁ hfac₂ hl hr hpb
  have : Mono i₂ := hi₂.mono
  have hi'₂_mono : Mono i'₂ := by
    rw [← hi'₂_i] at this
    exact mono_of_mono i'₂ i
  have hw : i'₂ ≫ (φHK ≫ prod.fst) = 0 := by
    rw [← Category.assoc, hi'₂_φ, Category.assoc, rightIncl_fst, comp_zero]
  have hfst_reg : IsRegularEpi (prod.fst : φH ⨯ φK ⟶ φH) :=
    isRegularEpi_of_splitEpi prod.fst (leftIncl φH φK) (leftIncl_fst φH φK)
  have hcomp_reg : IsRegularEpi (φHK ≫ prod.fst) := isRegularEpi_comp φHK prod.fst
  obtain ⟨hcok₂, ⟨hker₂⟩, _⟩ := normalMono_hasCokernel_and_isKernel hC hi₂
  obtain ⟨σ₂, hφσ₂, hm₂σ₂, _⟩ :=
    isLimit_image_quotient_kernel hC (pullback.condition (f := i₁) (g := i₂)).symm
      hφ hker₂ hfac₂
  have hker : IsLimit (KernelFork.ofι i'₂ hw) := by
    have hfac_aux : ∀ {W : C} (x : W ⟶ S), x ≫ (φHK ≫ prod.fst) = 0 →
        (x ≫ i) ≫ @cokernel.π _ _ _ _ _ i₂ hcok₂ = 0 := by
      intro W x hx
      have hxφ : x ≫ φHK = (x ≫ φHK ≫ prod.snd) ≫ rightIncl φH φK := by
        apply prod.hom_ext
        · rw [Category.assoc, hx, Category.assoc, rightIncl_fst, comp_zero]
        · rw [Category.assoc, Category.assoc, rightIncl_snd, Category.comp_id]
      calc (x ≫ i) ≫ @cokernel.π _ _ _ _ _ i₂ hcok₂
        _ = x ≫ (i ≫ φ) ≫ σ₂ := by rw [← hφσ₂, Category.assoc, Category.assoc]
        _ = (x ≫ φHK) ≫ t ≫ σ₂ := by rw [hpb.w, Category.assoc, Category.assoc]
        _ = ((x ≫ φHK ≫ prod.snd) ≫ rightIncl φH φK) ≫ t ≫ σ₂ := by rw [hxφ]
        _ = (x ≫ φHK ≫ prod.snd) ≫ m₂ ≫ σ₂ := by
          rw [Category.assoc, ← Category.assoc (rightIncl _ _), hr]
        _ = 0 := by rw [hm₂σ₂, comp_zero]
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} x hx ↦ (KernelFork.IsLimit.lift' hker₂ (x ≫ i) (hfac_aux x hx)).1)
      (fun {W} x hx ↦ by
        apply (cancel_mono i).mp
        rw [Category.assoc, hi'₂_i]
        exact (KernelFork.IsLimit.lift' hker₂ (x ≫ i) (hfac_aux x hx)).2)
      (fun {W} x hx u hu ↦ by
        apply (cancel_mono i'₂).mp
        apply (cancel_mono i).mp
        calc (u ≫ i'₂) ≫ i = x ≫ i := by rw [hu]
          _ = (KernelFork.IsLimit.lift' hker₂ (x ≫ i) (hfac_aux x hx)).1 ≫ i₂ :=
            (KernelFork.IsLimit.lift' hker₂ (x ≫ i) (hfac_aux x hx)).2.symm
          _ = ((KernelFork.IsLimit.lift' hker₂ (x ≫ i) (hfac_aux x hx)).1 ≫ i'₂) ≫ i := by
            rw [Category.assoc, hi'₂_i])
  exact ⟨hw, regularEpi_isCokernel_of_kernel hC hker, ⟨hker⟩⟩

/-- Proposition 3.3 (second part): in the supremum diagram of Proposition 3.2,
`φHK ≫ prod.snd : S ⟶ φK` is a cokernel of `i'₁ : H ⟶ S`, and `i'₁` is its kernel. -/
theorem cokernel_of_left_incl_in_normalSup (hC : IsHomological C) [HasBinaryProducts C]
    {X H K Q φH φK S : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} [HasPullback i₁ i₂]
    (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {φ : X ⟶ Q} {wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0}
    (hφ : IsColimit (CokernelCofork.ofπ φ wφ))
    {e₁ : H ⟶ φH} [IsRegularEpi e₁] {m₁ : φH ⟶ Q} [Mono m₁] (hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ)
    {e₂ : K ⟶ φK} [IsRegularEpi e₂] {m₂ : φK ⟶ Q} [Mono m₂] (hfac₂ : e₂ ≫ m₂ = i₂ ≫ φ)
    {t : φH ⨯ φK ⟶ Q} (hl : leftIncl φH φK ≫ t = m₁) (hr : rightIncl φH φK ≫ t = m₂)
    {i : S ⟶ X} {φHK : S ⟶ φH ⨯ φK} (hpb : IsPullback i φHK φ t)
    {i'₁ : H ⟶ S} (hi'₁_i : i'₁ ≫ i = i₁) (hi'₁_φ : i'₁ ≫ φHK = e₁ ≫ leftIncl φH φK) :
    ∃ w : i'₁ ≫ (φHK ≫ prod.snd) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (φHK ≫ prod.snd) w)) ∧
        Nonempty (IsLimit (KernelFork.ofι i'₁ w)) := by
  have := hC.regular
  have := hC.hasFiniteLimits
  obtain ⟨hi_mono, hφHK_reg, _, _, _⟩ :=
    normalSup_diagram_isLUB hC hi₁ hi₂ hφ hfac₁ hfac₂ hl hr hpb
  have : Mono i₁ := hi₁.mono
  have hi'₁_mono : Mono i'₁ := by
    rw [← hi'₁_i] at this
    exact mono_of_mono i'₁ i
  have hw : i'₁ ≫ (φHK ≫ prod.snd) = 0 := by
    rw [← Category.assoc, hi'₁_φ, Category.assoc, leftIncl_snd, comp_zero]
  have hsnd_reg : IsRegularEpi (prod.snd : φH ⨯ φK ⟶ φK) :=
    isRegularEpi_of_splitEpi prod.snd (rightIncl φH φK) (rightIncl_snd φH φK)
  have hcomp_reg : IsRegularEpi (φHK ≫ prod.snd) := isRegularEpi_comp φHK prod.snd
  obtain ⟨hcok₁, ⟨hker₁⟩, _⟩ := normalMono_hasCokernel_and_isKernel hC hi₁
  obtain ⟨σ₁, hφσ₁, hm₁σ₁, _⟩ :=
    isLimit_image_quotient_kernel hC (rfl : pullback.fst i₁ i₂ ≫ i₁ = pullback.fst i₁ i₂ ≫ i₁)
      hφ hker₁ hfac₁
  have hker : IsLimit (KernelFork.ofι i'₁ hw) := by
    have hfac_aux : ∀ {W : C} (x : W ⟶ S), x ≫ (φHK ≫ prod.snd) = 0 →
        (x ≫ i) ≫ @cokernel.π _ _ _ _ _ i₁ hcok₁ = 0 := by
      intro W x hx
      have hxφ : x ≫ φHK = (x ≫ φHK ≫ prod.fst) ≫ leftIncl φH φK := by
        apply prod.hom_ext
        · rw [Category.assoc, Category.assoc, leftIncl_fst, Category.comp_id]
        · rw [Category.assoc, hx, Category.assoc, leftIncl_snd, comp_zero]
      calc (x ≫ i) ≫ @cokernel.π _ _ _ _ _ i₁ hcok₁
        _ = x ≫ (i ≫ φ) ≫ σ₁ := by rw [← hφσ₁, Category.assoc, Category.assoc]
        _ = (x ≫ φHK) ≫ t ≫ σ₁ := by rw [hpb.w, Category.assoc, Category.assoc]
        _ = ((x ≫ φHK ≫ prod.fst) ≫ leftIncl φH φK) ≫ t ≫ σ₁ := by rw [hxφ]
        _ = (x ≫ φHK ≫ prod.fst) ≫ m₁ ≫ σ₁ := by
          rw [Category.assoc, ← Category.assoc (leftIncl _ _), hl]
        _ = 0 := by rw [hm₁σ₁, comp_zero]
    refine KernelFork.IsLimit.ofι _ _
      (fun {W} x hx ↦ (KernelFork.IsLimit.lift' hker₁ (x ≫ i) (hfac_aux x hx)).1)
      (fun {W} x hx ↦ by
        apply (cancel_mono i).mp
        rw [Category.assoc, hi'₁_i]
        exact (KernelFork.IsLimit.lift' hker₁ (x ≫ i) (hfac_aux x hx)).2)
      (fun {W} x hx u hu ↦ by
        apply (cancel_mono i'₁).mp
        apply (cancel_mono i).mp
        calc (u ≫ i'₁) ≫ i = x ≫ i := by rw [hu]
          _ = (KernelFork.IsLimit.lift' hker₁ (x ≫ i) (hfac_aux x hx)).1 ≫ i₁ :=
            (KernelFork.IsLimit.lift' hker₁ (x ≫ i) (hfac_aux x hx)).2.symm
          _ = ((KernelFork.IsLimit.lift' hker₁ (x ≫ i) (hfac_aux x hx)).1 ≫ i'₁) ≫ i := by
            rw [Category.assoc, hi'₁_i])
  exact ⟨hw, regularEpi_isCokernel_of_kernel hC hker, ⟨hker⟩⟩

end Proposition32

section Proposition33

omit [HasZeroMorphisms C] in
private lemma isIso_iff_of_mk_eq_mk {X S₁ S₂ : C} {i₁ : S₁ ⟶ X} {i₂ : S₂ ⟶ X}
    [Mono i₁] [Mono i₂] (h : Subobject.mk i₁ = Subobject.mk i₂) : IsIso i₁ ↔ IsIso i₂ := by
  let e : S₁ ≅ S₂ := Subobject.isoOfMkEqMk i₁ i₂ h
  have he : e.hom ≫ i₂ = i₁ := by
    rw [Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]
  constructor
  · intro hi₁
    have hcomp : IsIso (e.hom ≫ i₂) := by rw [he]; exact hi₁
    have : i₂ = e.inv ≫ (e.hom ≫ i₂) := by rw [Iso.inv_hom_id_assoc]
    rw [this]
    exact IsIso.comp_isIso
  · intro hi₂
    rw [← he]
    exact IsIso.comp_isIso

/-- Proposition 3.4 (core equivalence): for normal subobjects `i₁ : H ⟶ X` and
`i₂ : K ⟶ X` with cokernel `π₂ : X ⟶ Q₂` of `i₂` and supremum `i : S ⟶ X` in `Subobject X`,
the composite `i₁ ≫ π₂` is a regular epimorphism if and only if `i` is an isomorphism. -/
theorem isRegularEpi_comp_cokernel_iff_isIso_sup (hC : IsHomological C) {X H K Q₂ S : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {π₂ : X ⟶ Q₂} {w₂ : i₂ ≫ π₂ = 0} (hπ₂ : IsColimit (CokernelCofork.ofπ π₂ w₂))
    {i : S ⟶ X} [Mono i]
    (hsup : IsLUB {@Subobject.mk _ _ _ _ i₁ hi₁.mono, @Subobject.mk _ _ _ _ i₂ hi₂.mono}
      (Subobject.mk i)) :
    IsRegularEpi (i₁ ≫ π₂) ↔ IsIso i := by
  have := hC.hasZeroObject
  have := hC.regular
  have := hC.hasFiniteLimits
  have hj_norm : IsNormalMono (pullback.fst i₁ i₂ ≫ i₁) :=
    (intersection_isNormalMono hC hi₁ hi₂).2.2
  obtain ⟨hcok_j, _, _⟩ := normalMono_hasCokernel_and_isKernel hC hj_norm
  let φ : X ⟶ @cokernel _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j :=
    @cokernel.π _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  have wφ : (pullback.fst i₁ i₂ ≫ i₁) ≫ φ = 0 :=
    @cokernel.condition _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  let hφ : IsColimit (CokernelCofork.ofπ φ wφ) :=
    @cokernelIsCokernel _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j
  let e₁ : H ⟶ image (i₁ ≫ φ) := factorThruImage (i₁ ≫ φ)
  let m₁ : image (i₁ ≫ φ) ⟶ _ := image.ι (i₁ ≫ φ)
  have he₁_reg : IsRegularEpi e₁ := isRegularEpi_of_strongEpi e₁
  have hfac₁ : e₁ ≫ m₁ = i₁ ≫ φ := image.fac (i₁ ≫ φ)
  let e₂ : K ⟶ image (i₂ ≫ φ) := factorThruImage (i₂ ≫ φ)
  let m₂ : image (i₂ ≫ φ) ⟶ _ := image.ι (i₂ ≫ φ)
  have he₂_reg : IsRegularEpi e₂ := isRegularEpi_of_strongEpi e₂
  have hfac₂ : e₂ ≫ m₂ = i₂ ≫ φ := image.fac (i₂ ≫ φ)
  obtain ⟨hm₁, hm₂, hdisj⟩ :=
    image_quotient_isNormalMono_and_disjoint hC hi₁ hi₂ hφ hfac₁ hfac₂
  obtain ⟨t, ⟨hl, hr⟩, _⟩ :=
    existsUnique_prod_desc_of_disjoint_normalMonos hC m₁ m₂ hm₁ hm₂ hdisj
  let S₀ : C := pullback φ t
  let i₀ : S₀ ⟶ X := pullback.fst φ t
  let φHK : S₀ ⟶ image (i₁ ≫ φ) ⨯ image (i₂ ≫ φ) := pullback.snd φ t
  have hpb : IsPullback i₀ φHK φ t := IsPullback.of_hasPullback φ t
  obtain ⟨hi₀_mono, hφHK_reg, ⟨i'₁, ⟨hi'₁_i, hi'₁_φ⟩, _⟩, ⟨i'₂, ⟨hi'₂_i, hi'₂_φ⟩, _⟩, hsup₀⟩ :=
    normalSup_diagram_isLUB hC hi₁ hi₂ hφ hfac₁ hfac₂ hl hr hpb
  have hmk_eq : Subobject.mk i = @Subobject.mk _ _ _ _ i₀ hi₀_mono := hsup.unique hsup₀
  rw [isIso_iff_of_mk_eq_mk hmk_eq]
  have hjπ₂ : (pullback.fst i₁ i₂ ≫ i₁) ≫ π₂ = 0 := by
    rw [pullback.condition, Category.assoc, w₂, comp_zero]
  let σ : @cokernel _ _ _ _ _ (pullback.fst i₁ i₂ ≫ i₁) hcok_j ⟶ Q₂ :=
    hφ.desc (CokernelCofork.ofπ π₂ hjπ₂)
  have hφσ : φ ≫ σ = π₂ := hφ.fac (CokernelCofork.ofπ π₂ hjπ₂) WalkingParallelPair.one
  have hi₁π₂ : i₁ ≫ π₂ = e₁ ≫ (m₁ ≫ σ) :=
    calc i₁ ≫ π₂ = (i₁ ≫ φ) ≫ σ := by rw [← hφσ, Category.assoc]
      _ = (e₁ ≫ m₁) ≫ σ := congrArg (· ≫ σ) hfac₁.symm
      _ = e₁ ≫ (m₁ ≫ σ) := Category.assoc _ _ _
  have hiff_σm₁ : IsRegularEpi (i₁ ≫ π₂) ↔ IsRegularEpi (m₁ ≫ σ) := by
    rw [hi₁π₂]
    exact ⟨fun _ ↦ isRegularEpi_of_comp e₁ (m₁ ≫ σ), fun _ ↦ isRegularEpi_comp e₁ (m₁ ≫ σ)⟩
  rw [hiff_σm₁]
  obtain ⟨w_pH, ⟨hcok_pH⟩, ⟨hker_pH⟩⟩ :=
    cokernel_of_right_incl_in_normalSup hC hi₁ hi₂ hφ hfac₁ hfac₂ hl hr hpb hi'₂_i hi'₂_φ
  have hi'₁_pH : i'₁ ≫ (φHK ≫ prod.fst) = e₁ := by
    rw [← Category.assoc, hi'₁_φ, Category.assoc, leftIncl_fst, Category.comp_id]
  have hi'₂_i₀π₂ : i'₂ ≫ (i₀ ≫ π₂) = 0 := by
    rw [← Category.assoc, hi'₂_i, w₂]
  let ψ : image (i₁ ≫ φ) ⟶ Q₂ := hcok_pH.desc (CokernelCofork.ofπ (i₀ ≫ π₂) hi'₂_i₀π₂)
  have hψ : (φHK ≫ prod.fst) ≫ ψ = i₀ ≫ π₂ :=
    hcok_pH.fac (CokernelCofork.ofπ (i₀ ≫ π₂) hi'₂_i₀π₂) WalkingParallelPair.one
  have : Epi e₁ := (IsRegularEpi.getStruct e₁).epi
  have hψ_eq : ψ = m₁ ≫ σ := by
    apply (cancel_epi e₁).mp
    calc e₁ ≫ ψ = (i'₁ ≫ (φHK ≫ prod.fst)) ≫ ψ := by rw [hi'₁_pH]
      _ = i'₁ ≫ (φHK ≫ prod.fst) ≫ ψ := Category.assoc _ _ _
      _ = i'₁ ≫ i₀ ≫ π₂ := by rw [hψ]
      _ = (i'₁ ≫ i₀) ≫ π₂ := (Category.assoc _ _ _).symm
      _ = i₁ ≫ π₂ := by rw [hi'₁_i]
      _ = e₁ ≫ m₁ ≫ σ := hi₁π₂
  have hcomm_r : (φHK ≫ prod.fst) ≫ (m₁ ≫ σ) = i₀ ≫ π₂ := by
    rw [← hψ_eq, hψ]
  have hπ₂_reg : IsRegularEpi π₂ := isRegularEpi_of_isColimit_cokernelCofork hπ₂
  have hfst_reg : IsRegularEpi (prod.fst : image (i₁ ≫ φ) ⨯ image (i₂ ≫ φ) ⟶ image (i₁ ≫ φ)) :=
    isRegularEpi_of_splitEpi prod.fst (leftIncl _ _) (leftIncl_fst _ _)
  have hpH_reg : IsRegularEpi (φHK ≫ prod.fst) := isRegularEpi_comp φHK prod.fst
  constructor
  · intro hσm₁_reg
    obtain ⟨hker_i₂⟩ :=
      nonempty_isLimit_kernel_of_isNormalMono_of_isColimit_cokernel hC hi₂ hπ₂
    have hid_reg : IsRegularEpi (𝟙 K) := isRegularEpi_of_splitEpi (𝟙 K) (𝟙 K) (Category.id_comp _)
    have hi₀_reg : IsRegularEpi i₀ :=
      isRegularEpi_mid_of_isRegularEpi_outer hC hker_pH hker_i₂
        (by rw [hi'₂_i, Category.id_comp]) hcomm_r
    exact isIso_of_mono_of_isRegularEpi i₀
  · intro hi₀_iso
    have hi₀_reg : IsRegularEpi i₀ := isRegularEpi_of_splitEpi i₀ (inv i₀) (IsIso.inv_hom_id i₀)
    have hcomp_reg : IsRegularEpi ((φHK ≫ prod.fst) ≫ (m₁ ≫ σ)) := by
      rw [hcomm_r]
      exact isRegularEpi_comp i₀ π₂
    exact isRegularEpi_of_comp (φHK ≫ prod.fst) (m₁ ≫ σ)

/-- Proposition 3.4: for normal subobjects `i₁ : H ⟶ X` and `i₂ : K ⟶ X` with
cokernels `π₁ : X ⟶ Q₁` and `π₂ : X ⟶ Q₂` and supremum `i : S ⟶ X` in `Subobject X`, the
following are equivalent:
(i) `i₁ ≫ π₂` is a regular epimorphism;
(ii) `i` is an isomorphism;
(iii) `i₂ ≫ π₁` is a regular epimorphism. -/
theorem tfae_normalSup_isIso (hC : IsHomological C) {X H K Q₁ Q₂ S : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {π₁ : X ⟶ Q₁} {w₁ : i₁ ≫ π₁ = 0} (hπ₁ : IsColimit (CokernelCofork.ofπ π₁ w₁))
    {π₂ : X ⟶ Q₂} {w₂ : i₂ ≫ π₂ = 0} (hπ₂ : IsColimit (CokernelCofork.ofπ π₂ w₂))
    {i : S ⟶ X} [Mono i]
    (hsup : IsLUB {@Subobject.mk _ _ _ _ i₁ hi₁.mono, @Subobject.mk _ _ _ _ i₂ hi₂.mono}
      (Subobject.mk i)) :
    List.TFAE [IsRegularEpi (i₁ ≫ π₂), IsIso i, IsRegularEpi (i₂ ≫ π₁)] := by
  have h12 : IsRegularEpi (i₁ ≫ π₂) ↔ IsIso i :=
    isRegularEpi_comp_cokernel_iff_isIso_sup hC hi₁ hi₂ hπ₂ hsup
  have hsup' : IsLUB {@Subobject.mk _ _ _ _ i₂ hi₂.mono, @Subobject.mk _ _ _ _ i₁ hi₁.mono}
      (Subobject.mk i) := by
    simpa [Set.pair_comm] using hsup
  have h32 : IsRegularEpi (i₂ ≫ π₁) ↔ IsIso i :=
    isRegularEpi_comp_cokernel_iff_isIso_sup hC hi₂ hi₁ hπ₁ hsup'
  tfae_have 1 ↔ 2 := h12
  tfae_have 3 ↔ 2 := h32
  tfae_finish

/-- Proposition 3.4 (top-subobject corollary): for normal subobjects
`i₁ : H ⟶ X` and `i₂ : K ⟶ X` with cokernel `π₂ : X ⟶ Q₂` of `i₂`, the composite `i₁ ≫ π₂` is a
regular epimorphism if and only if the supremum of `i₁` and `i₂` in `Subobject X` is `⊤`. -/
theorem isRegularEpi_comp_cokernel_iff_sup_eq_top (hC : IsHomological C) {X H K Q₂ : C}
    {i₁ : H ⟶ X} {i₂ : K ⟶ X} (hi₁ : IsNormalMono i₁) (hi₂ : IsNormalMono i₂)
    {π₂ : X ⟶ Q₂} {w₂ : i₂ ≫ π₂ = 0} (hπ₂ : IsColimit (CokernelCofork.ofπ π₂ w₂)) :
    IsRegularEpi (i₁ ≫ π₂) ↔
      IsLUB {@Subobject.mk _ _ _ _ i₁ hi₁.mono, @Subobject.mk _ _ _ _ i₂ hi₂.mono} ⊤ := by
  have htop : (⊤ : Subobject X) = Subobject.mk (𝟙 X) := (Subobject.mk_eq_top_of_isIso (𝟙 X)).symm
  constructor
  · intro hreg
    obtain ⟨S₀, i₀, hi₀, hsup₀⟩ := exists_normalSup hC hi₁ hi₂
    have : IsIso i₀ := (isRegularEpi_comp_cokernel_iff_isIso_sup hC hi₁ hi₂ hπ₂ hsup₀).mp hreg
    have hmk_top : @Subobject.mk _ _ _ _ i₀ hi₀ = ⊤ := Subobject.mk_eq_top_of_isIso i₀
    rwa [hmk_top] at hsup₀
  · intro hsup
    rw [htop] at hsup
    exact (isRegularEpi_comp_cokernel_iff_isIso_sup hC hi₁ hi₂ hπ₂ hsup).mpr
      (inferInstanceAs (IsIso (𝟙 X)))

end Proposition33

end Papers.arxiv_2607_23105
