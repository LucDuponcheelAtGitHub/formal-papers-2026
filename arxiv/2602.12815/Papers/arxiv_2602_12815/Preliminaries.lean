module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinit Singh, "Subgroup measures and
   profinite rigidity in free groups", arXiv:2602.12815 (v2), https://arxiv.org/abs/2602.12815v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12815.Defs

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Word Measures, Subgroup Measures, Profinite Completions, and Algebraic Closure

Formalizes `arXiv:2602.12815v2` (Shrinit Singh), Section 1.2 (probability-ratio bridges,
`cor:word-cyclic`) and Section 2 (`lem:gj`, `prop:lerf`, `cor:orbit-intersection`,
`eq:measure-class-return`, `eq:MP-profinite`, `rmk:winverse`, `prop:uniform`, `lem:verbal-closure`,
`prop:verbal-invariant`, `def:acl`, `lem:acl-trans`, `lem:acl-freeprod`, `lem:smallest-factor`,
`lem:free-prof-prod`, and `lem:measure-stable`). Uses standard Lean axioms except the published
Parzanchevski--Puder (`[PP]`) theorem; `lem:smallest-factor` takes
the unrefereed Jaikin-Zapirain--Souza--Zalesski splitting statement (`hJSZ`) explicitly.
-/

public section
universe u v
namespace Papers.arxiv_2602_12815
open CategoryTheory
private abbrev Comp (G : Type u) [Group G] :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
private abbrev etaH (G : Type u) [Group G] :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
private abbrev etaF (G : Type u) [Group G] := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)

/-! ### 1. Probability-Ratio Bridges and `cor:word-cyclic` -/

/-- Equality of subgroup measure probabilities on all finite groups is equivalent to
`AreMeasureEquivalent` (`sec:two-notions`, `eq:meq`). -/
theorem subgroupMeasureProb_eq_iff_areMeasureEquivalent {G : Type*} [Group G] [Group.FG G]
    {H₁ H₂ : Subgroup G} (α : H₁ ≃* H₂) :
    (∀ (K : Type) [Group K] [Finite K] (h : H₂ →* K),
      subgroupMeasureProb H₂ K h = subgroupMeasureProb H₁ K (h.comp α.toMonoidHom)) ↔
      AreMeasureEquivalent α := by
  simp only [subgroupMeasureProb_def, PaperLib.Subgroup.sameSubgroupMeasures_iff]
  refine forall₃_congr fun K _ _ ↦ forall_congr' fun h ↦ ?_
  have : Finite (G →* K) := Group.finite_monoidHom_of_fg_of_finite G K
  have : Nonempty (G →* K) := ⟨1⟩
  rw [div_left_inj₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_inj]

/-- Equality of uniform subgroup measure probabilities on all finite groups is equivalent to
`PaperLib.Subgroup.HasUniformSubgroupMeasure` (`sec:two-notions`, `prop:uniform`). -/
theorem hasUniformSubgroupMeasure_iff_forall_subgroupMeasureProb_eq {G : Type*} [Group G]
    [Group.FG G] (H : Subgroup G) :
    PaperLib.Subgroup.HasUniformSubgroupMeasure H ↔
      ∀ (K : Type) [Group K] [Finite K] (h₁ h₂ : H →* K),
        subgroupMeasureProb H K h₁ = subgroupMeasureProb H K h₂ := by
  simp only [PaperLib.Subgroup.hasUniformSubgroupMeasure_iff, subgroupMeasureProb_def]
  refine forall₃_congr fun K _ _ ↦ forall₂_congr fun h₁ h₂ ↦ ?_
  have : Finite (G →* K) := Group.finite_monoidHom_of_fg_of_finite G K
  have : Nonempty (G →* K) := ⟨1⟩
  rw [div_left_inj₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_inj]

/-- Equality of word measure probabilities on all finite groups is equivalent to
`PaperLib.FreeGroup.SameWordMeasures` (`sec:words`). -/
theorem wordMeasureProb_eq_iff_sameWordMeasures {α : Type*} [Finite α] (u w : FreeGroup α) :
    (∀ (G : Type) [Group G] [Finite G] (g : G),
      wordMeasureProb u G g = wordMeasureProb w G g) ↔ PaperLib.FreeGroup.SameWordMeasures u w := by
  rw [PaperLib.FreeGroup.sameWordMeasures_iff_evalWord]; simp only [wordMeasureProb_def]
  refine forall₃_congr fun G _ _ ↦ forall_congr' fun g ↦ ?_
  have : Nonempty (α → G) := ⟨fun _ ↦ 1⟩
  rw [div_left_inj₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Nat.cast_inj]

/-- Intrinsic element profinite rigidity on `FreeGroup α` coincides with word profinite rigidity
(`def:word-rigid`). -/
theorem isElementProfinitelyRigid_freeGroup_iff {α : Type*} [Finite α] (w : FreeGroup α) :
    IsElementProfinitelyRigid w ↔ IsWordProfinitelyRigid w := by
  simp only [isElementProfinitelyRigid_iff, PaperLib.FreeGroup.isWordProfinitelyRigid_iff,
    PaperLib.FreeGroup.sameWordMeasures_iff]

private lemma zpowers_mk_zpow {G : Type*} [Group G] (x : G) (m : ℤ) :
    (⟨x ^ m, m, rfl⟩ : Subgroup.zpowers x) = ⟨x, Subgroup.mem_zpowers x⟩ ^ m := Subtype.ext rfl
private noncomputable def zpowersEquivInt {G : Type*} [Group G] [IsMulTorsionFree G]
    {x : G} (hx : x ≠ 1) : Multiplicative ℤ ≃* Subgroup.zpowers x := by
  let φ : Multiplicative ℤ →* Subgroup.zpowers x :=
    { toFun := fun k ↦ ⟨x ^ Multiplicative.toAdd k, Multiplicative.toAdd k, rfl⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp [zpow_add]) }
  refine MulEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun ⟨_, k, rfl⟩ ↦ ⟨Multiplicative.ofAdd k, rfl⟩⟩
  have hval : x ^ Multiplicative.toAdd a = x ^ Multiplicative.toAdd b := congrArg Subtype.val hab
  have h1 : x ^ (Multiplicative.toAdd a - Multiplicative.toAdd b) = 1 := by
    rw [zpow_sub, hval, mul_inv_cancel]
  exact Multiplicative.toAdd.injective
    (sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff_right hx).mp h1))
private noncomputable def zpowersIso {G : Type*} [Group G] [IsMulTorsionFree G]
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : Subgroup.zpowers x ≃* Subgroup.zpowers y :=
  (zpowersEquivInt hx).symm.trans (zpowersEquivInt hy)
private lemma zpowersIso_apply_gen {G : Type*} [Group G] [IsMulTorsionFree G]
    {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    zpowersIso hx hy ⟨x, Subgroup.mem_zpowers x⟩ = ⟨y, Subgroup.mem_zpowers y⟩ := by
  have h1 : zpowersEquivInt hx (Multiplicative.ofAdd (1 : ℤ)) = ⟨x, Subgroup.mem_zpowers x⟩ :=
    Subtype.ext (zpow_one x)
  rw [zpowersIso, MulEquiv.trans_apply, ← h1, MulEquiv.symm_apply_apply]
  exact Subtype.ext (zpow_one y)
private lemma areMeasureEquivalent_zpowersIso_iff {α : Type*} [Finite α]
    {w u : FreeGroup α} (hw : w ≠ 1) (hu : u ≠ 1) :
    AreMeasureEquivalent (zpowersIso hw hu) ↔ PaperLib.FreeGroup.SameWordMeasures u w := by
  have heq : ∀ (K : Type) [Group K] (x : FreeGroup α) (β : Subgroup.zpowers x →* K),
      Nat.card { f : FreeGroup α →* K // f.comp (Subgroup.zpowers x).subtype = β } =
        Nat.card { f : FreeGroup α →* K // f x = β ⟨x, Subgroup.mem_zpowers x⟩ } :=
    fun K _ x β ↦ Nat.card_congr (Equiv.subtypeEquivRight fun f ↦
      ⟨fun h ↦ DFunLike.congr_fun h ⟨x, Subgroup.mem_zpowers x⟩, fun hx ↦ MonoidHom.ext
        fun ⟨_, m, rfl⟩ ↦ by
          change f (x ^ m) = β ⟨x ^ m, m, rfl⟩; rw [zpowers_mk_zpow, map_zpow, map_zpow, hx]⟩)
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff, PaperLib.FreeGroup.sameWordMeasures_iff]
  refine ⟨fun h K _ _ g ↦ ?_, fun h K _ _ β ↦ ?_⟩
  · let β : Subgroup.zpowers u →* K := (zpowersHom K g).comp (zpowersEquivInt hu).symm.toMonoidHom
    have hβu : β ⟨u, Subgroup.mem_zpowers u⟩ = g := by
      have h1 : zpowersEquivInt hu (Multiplicative.ofAdd (1 : ℤ)) = ⟨u, Subgroup.mem_zpowers u⟩ :=
        Subtype.ext (zpow_one u)
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← h1, MulEquiv.symm_apply_apply]; simp
    have hβw : (β.comp (zpowersIso hw hu).toMonoidHom) ⟨w, Subgroup.mem_zpowers w⟩ = g := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersIso_apply_gen, hβu]
    have hc := h K β; rwa [heq K u β, heq K w _, hβu, hβw] at hc
  · have hβw : (β.comp (zpowersIso hw hu).toMonoidHom) ⟨w, Subgroup.mem_zpowers w⟩ =
        β ⟨u, Subgroup.mem_zpowers u⟩ := by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, zpowersIso_apply_gen]
    have hc := h K (β ⟨u, Subgroup.mem_zpowers u⟩); rwa [heq K u β, heq K w _, hβw]
private lemma areMeasureEquivalent_comp_subgroupCongr {G : Type*} [Group G]
    {H K₁ K₂ : Subgroup G} (α : H ≃* K₁) (hK : K₁ = K₂) :
    AreMeasureEquivalent (α.trans (MulEquiv.subgroupCongr hK)) ↔ AreMeasureEquivalent α := by
  subst hK; exact iff_of_eq (congrArg AreMeasureEquivalent (by ext x; rfl))

/-- **Corollary `cor:word-cyclic` (`main.tex:195-200`)**: `w ∈ F_n` is word profinitely rigid
iff `⟨w⟩` is profinitely rigid in `F_n`. -/
theorem isWordProfinitelyRigid_iff_isProfinitelyRigid_zpowers {n : ℕ} (w : FreeGroup (Fin n)) :
    IsWordProfinitelyRigid w ↔ IsProfinitelyRigid (Subgroup.zpowers w) := by
  by_cases hw : w = 1
  · subst hw; rw [Subgroup.zpowers_one_eq_bot, isProfinitelyRigid_iff]
    refine ⟨fun _ L _ α _ ↦ ?_, fun _ ↦ PaperLib.FreeGroup.isWordProfinitelyRigid_one (Fin n)⟩
    obtain rfl : L = ⊥ := (Subgroup.eq_bot_iff_forall L).mpr fun y hy ↦ by
      simpa using congrArg (fun z ↦ (α z).1) (Subsingleton.elim (α.symm ⟨y, hy⟩) 1)
    exact ⟨MulEquiv.refl _, Subgroup.map_id ⊥, fun h ↦ by simp [Subsingleton.elim h 1]⟩
  · simp only [isProfinitelyRigid_iff, PaperLib.FreeGroup.isWordProfinitelyRigid_iff]
    refine ⟨fun hwr L _ α hα ↦ ?_, fun hsr u hsame ↦ ?_⟩
    · let u : FreeGroup (Fin n) := (α ⟨w, Subgroup.mem_zpowers w⟩).1
      have hu : u ≠ 1 := fun hu1 ↦ by
        have h2 := congrArg α.symm (Subtype.ext hu1 : α ⟨w, Subgroup.mem_zpowers w⟩ = 1)
        rw [MulEquiv.symm_apply_apply, map_one] at h2; exact hw (congrArg Subtype.val h2)
      have hLu : L = Subgroup.zpowers u := le_antisymm (fun y hy ↦ by
        obtain ⟨⟨_, m, rfl⟩, hzm⟩ := α.surjective ⟨y, hy⟩
        rw [zpowers_mk_zpow, map_zpow] at hzm; exact ⟨m, congrArg Subtype.val hzm⟩)
        (Subgroup.zpowers_le.mpr (α ⟨w, _⟩).2)
      have hα_iso : α = (zpowersIso hw hu).trans (MulEquiv.subgroupCongr hLu.symm) := by
        ext ⟨_, m, rfl⟩; rw [zpowers_mk_zpow]
        simp only [MulEquiv.trans_apply, map_zpow, Subgroup.coe_zpow]
        congr 1; exact (zpowersIso_apply_gen hw hu).symm ▸ rfl
      rw [hα_iso, areMeasureEquivalent_comp_subgroupCongr] at hα
      obtain ⟨φ, hφ⟩ := hwr u ((areMeasureEquivalent_zpowersIso_iff hw hu).mp hα)
      refine ⟨φ, ?_, fun ⟨_, m, rfl⟩ ↦ ?_⟩
      · rw [hLu, Subgroup.zpowers_eq_closure w, MonoidHom.map_closure, Set.image_singleton,
          Subgroup.zpowers_eq_closure u]; exact congrArg (fun t ↦ Subgroup.closure {t}) hφ
      · change φ (w ^ m) = (α ⟨w ^ m, m, rfl⟩ : FreeGroup (Fin n))
        rw [zpowers_mk_zpow, map_zpow, map_zpow, Subgroup.coe_zpow, hφ]
    · have hu : u ≠ 1 := fun hu1 ↦ by
        subst hu1; have h1 := PaperLib.FreeGroup.isWordProfinitelyRigid_one (Fin n)
        rw [PaperLib.FreeGroup.isWordProfinitelyRigid_iff] at h1
        obtain ⟨φ, hφ⟩ := h1 w hsame.symm; rw [map_one] at hφ; exact hw hφ.symm
      have huFG : (Subgroup.zpowers u).FG := (Subgroup.fg_iff _).mpr
        ⟨{u}, (Subgroup.zpowers_eq_closure u).symm, Set.finite_singleton u⟩
      obtain ⟨φ, -, hφ⟩ := hsr (Subgroup.zpowers u) huFG (zpowersIso hw hu)
        ((areMeasureEquivalent_zpowersIso_iff hw hu).mpr hsame)
      exact ⟨φ, by simpa [zpowersIso_apply_gen hw hu] using hφ ⟨w, Subgroup.mem_zpowers w⟩⟩

/-! ### 2. Profinite Orbit Principle (`lem:gj`, `prop:lerf`, `cor:orbit-intersection`) -/

/-- **Lemma `lem:gj` (`main.tex:425-435`, Garrido--Jaikin-Zapirain [GJ, Prop. 3.2])**:
for a topologically f.g. profinite group `𝒢`, `α : ℋ₁ ≃ₜ* ℋ₂` extends to `𝒢 ≃ₜ* 𝒢` iff
it preserves all finite-group homomorphism extension counts. -/
theorem profiniteOrbitCriterion {𝒢 : Type u} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢]
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {ℋ₁ ℋ₂ : ClosedSubgroup 𝒢} (α : ↥ℋ₁ ≃ₜ* ↥ℋ₂) :
    (∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : ℋ₁, Θ h = α h) ↔
      (∀ (K : Type v) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
        (β : ↥ℋ₂ →ₜ* K),
        Nat.card { φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h) } =
          Nat.card { φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h }) :=
  ProfiniteGrp.continuousMulEquiv_extends_iff_measureEq.{u, v} hfg α

/-- **Proposition `prop:lerf` (`main.tex:440-452`, Profinite orbit principle)**:
in a f.g. LERF group `G`, `α : H₁ ≃* H₂` between f.g. subgroups is a measure equivalence iff
it extends to a continuous automorphism of `Ĝ`. -/
theorem areMeasureEquivalent_iff_exists_continuousMulEquiv_completion {G : Type u} [Group G]
    [Group.FG G] [Group.IsLERF G] {H₁ H₂ : Subgroup G} (hH₁ : H₁.FG) (hH₂ : H₂.FG)
    (α : H₁ ≃* H₂) :
    AreMeasureEquivalent α ↔
      ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
        ∀ h : H₁,
          Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1) =
            ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) (α h).1 := by
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff]
  refine Iff.trans ?_ (Group.measureEq_iff_exists_continuousMulEquiv_completion.{u, 0} hH₁ hH₂ α)
  exact forall₃_congr fun _ _ _ ↦ forall_congr' fun _ ↦ eq_comm

private lemma etaFn_injective_of_isLERF (G : Type u) [Group G] [Group.IsLERF G] :
    Function.Injective (etaH G) :=
  (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (G := GrpCat.of G)).2
    inferInstance
private noncomputable def etaSubgroupEquiv {G : Type u} [Group G] [Group.IsLERF G]
    {H : Subgroup G} (Θ : Comp G ≃ₜ* Comp G)
    (hsub : H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) ≤ (etaH G).range) :
    H ≃* (H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G))).comap (etaH G) :=
  let hη := etaFn_injective_of_isLERF G
  ((Subgroup.equivMapOfInjective H (Θ.toMulEquiv.toMonoidHom.comp (etaH G))
    (Θ.injective.comp hη)).trans
    (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self hsub).symm)).trans
    (Subgroup.equivMapOfInjective _ (etaH G) hη).symm
private lemma etaSubgroupEquiv_spec {G : Type u} [Group G] [Group.FG G] [Group.IsLERF G]
    {H : Subgroup G} (hH : H.FG) (Θ : Comp G ≃ₜ* Comp G)
    (hsub : H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) ≤ (etaH G).range) :
    ((H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G))).comap (etaH G)).FG ∧
    AreMeasureEquivalent (etaSubgroupEquiv Θ hsub) ∧
    ∀ h : H, etaF G (etaSubgroupEquiv Θ hsub h).1 = Θ (etaF G h.1) := by
  let hη := etaFn_injective_of_isLERF G
  have hval : ∀ h : H, etaH G (etaSubgroupEquiv Θ hsub h).1 = Θ (etaH G h.1) := fun h ↦ by
    let e := Subgroup.equivMapOfInjective
      ((H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G))).comap (etaH G)) (etaH G) hη
    change etaH G (e.symm _).1 = Θ (etaH G h.1)
    rw [← Subgroup.coe_equivMapOfInjective_apply _ (etaH G) hη (e.symm _), e.apply_symm_apply]; rfl
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  have hLfg := (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective
    (f := (etaSubgroupEquiv Θ hsub).toMonoidHom) (etaSubgroupEquiv Θ hsub).surjective)
  exact ⟨hLfg, (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hLfg
    (etaSubgroupEquiv Θ hsub)).mpr ⟨Θ, fun h ↦ (hval h).symm⟩, hval⟩
private lemma map_eta_eq_of_hΘ {G : Type u} [Group G] [Group.IsLERF G] {H L : Subgroup G}
    (α : H ≃* L) (Θ : Comp G ≃ₜ* Comp G) (hΘ : ∀ h : H, Θ (etaF G h.1) = etaF G (α h).1) :
    L.map (etaH G) = H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) ∧
    H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) ≤ (etaH G).range ∧
    (H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G))).comap (etaH G) = L := by
  have hmap : L.map (etaH G) = H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) := by
    ext y; refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun ⟨h, hh, hy⟩ ↦
      ⟨(α ⟨h, hh⟩).1, (α ⟨h, hh⟩).2, (hΘ ⟨h, hh⟩).symm.trans hy⟩⟩
    obtain ⟨h, hh⟩ := α.surjective ⟨x, hx⟩
    exact ⟨h.1, h.2, (hΘ h).trans ((congrArg (etaH G) (congrArg Subtype.val hh)).trans hy)⟩
  refine ⟨hmap, fun _ ⟨h, hh, hx⟩ ↦ ⟨(α ⟨h, hh⟩).1, hx ▸ (hΘ ⟨h, hh⟩).symm⟩, ?_⟩
  rw [← hmap, Subgroup.comap_map_eq_self_of_injective (etaFn_injective_of_isLERF G)]

/-- **Corollary `cor:orbit-intersection` (i) (`main.tex:472-481`)**: `H ≤ G` is profinitely
rigid iff every `Θ ∈ Aut(Ĝ)` with `Θ(H) ≤ G` agrees on `H` with some `φ ∈ Aut(G)`. -/
theorem isProfinitelyRigid_iff_completion_orbit {G : Type u} [Group G] [Group.FG G] [Group.IsLERF G]
    {H : Subgroup G} (hH : H.FG) :
    IsProfinitelyRigid H ↔
      ∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
        H.map (Θ.toMulEquiv.toMonoidHom.comp
          (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom) ≤
          (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom.range →
        ∃ φ : MulAut G, ∀ h : H,
          ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) (φ h.1) =
            Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1) := by
  rw [isProfinitelyRigid_iff]; refine ⟨fun hrig Θ hsub ↦ ?_, fun horb L hL α hα ↦ ?_⟩
  · obtain ⟨hLfg, hmeq, hval⟩ := etaSubgroupEquiv_spec hH Θ hsub
    obtain ⟨φ, -, hφ⟩ := hrig _ hLfg (etaSubgroupEquiv Θ hsub) hmeq
    exact ⟨φ, fun h ↦ by rw [hφ h]; exact hval h⟩
  · obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
    obtain ⟨φ, hφ⟩ := horb Θ (map_eta_eq_of_hΘ α Θ hΘ).2.1
    have hpt : ∀ h : H, (φ h.1 : G) = (α h).1 := fun h ↦
      etaFn_injective_of_isLERF G ((hφ h).trans (hΘ h))
    refine ⟨φ, Subgroup.ext fun x ↦ ⟨fun ⟨h, hh, hx⟩ ↦ hx ▸ hpt ⟨h, hh⟩ ▸ (α ⟨h, hh⟩).2,
      fun hx ↦ ?_⟩, hpt⟩
    obtain ⟨h, hh⟩ := α.surjective ⟨x, hx⟩
    exact ⟨h.1, h.2, (hpt h).trans (congrArg Subtype.val hh)⟩

/-- **Corollary `cor:orbit-intersection` (ii) (`main.tex:482-488`)**: `H ≤ G` is setwise
profinitely rigid iff every `Θ ∈ Aut(Ĝ)` with `Θ(H) ≤ G` sends `H` into the `Aut(G)`-orbit. -/
theorem isSetwiseProfinitelyRigid_iff_completion_orbit {G : Type u} [Group G] [Group.FG G]
    [Group.IsLERF G] {H : Subgroup G} (hH : H.FG) :
    IsSetwiseProfinitelyRigid H ↔
      ∀ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
        H.map (Θ.toMulEquiv.toMonoidHom.comp
          (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom) ≤
          (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom.range →
        ∃ φ : MulAut G,
          H.map φ.toMonoidHom =
            (H.map (Θ.toMulEquiv.toMonoidHom.comp
              (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom)).comap
              (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom := by
  rw [isSetwiseProfinitelyRigid_iff]; refine ⟨fun hrig Θ hsub ↦ ?_, fun horb L hL ⟨α, hα⟩ ↦ ?_⟩
  · obtain ⟨hLfg, hmeq, _⟩ := etaSubgroupEquiv_spec hH Θ hsub
    exact hrig _ hLfg ⟨etaSubgroupEquiv Θ hsub, hmeq⟩
  · obtain ⟨Θ, hΘ⟩ := (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hL α).mp hα
    have hm := map_eta_eq_of_hΘ α Θ hΘ; obtain ⟨φ, hφ⟩ := horb Θ hm.2.1; exact ⟨φ, hφ.trans hm.2.2⟩

/-- **Equation `eq:measure-class-return` (`main.tex:507-510`)**: the measure class of `H` in a
f.g. LERF group `G` equals the set of discrete returns of the `Aut(Ĝ)`-orbit of `H`. -/
theorem measureClass_eq_completion_returns {G : Type u} [Group G] [Group.FG G] [Group.IsLERF G]
    {H : Subgroup G} (hH : H.FG) :
    { L : Subgroup G | ∃ α : H ≃* L, AreMeasureEquivalent α } =
      { L : Subgroup G |
        ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
            ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
          L.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom =
            H.map (Θ.toMulEquiv.toMonoidHom.comp
              (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom) } := by
  ext L; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨α, hα⟩; have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    have hLfg := (Group.fg_iff_subgroup_fg L).mp
      (Group.fg_of_surjective (f := α.toMonoidHom) α.surjective)
    obtain ⟨Θ, hΘ⟩ :=
      (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hLfg α).mp hα
    exact ⟨Θ, (map_eta_eq_of_hΘ α Θ hΘ).1⟩
  · rintro ⟨Θ, hmap⟩
    have hsub : H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G)) ≤ (etaH G).range := by
      rw [← hmap]; rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    obtain rfl : L = (H.map (Θ.toMulEquiv.toMonoidHom.comp (etaH G))).comap (etaH G) := by
      rw [← hmap, Subgroup.comap_map_eq_self_of_injective (etaFn_injective_of_isLERF G)]
    exact ⟨etaSubgroupEquiv Θ hsub, (etaSubgroupEquiv_spec hH Θ hsub).2.1⟩

/-- **Equation `eq:MP-profinite` (`main.tex:518-521`)**: `γ ∈ MP_G(H)` iff its profinite
completion extends to a continuous automorphism of `Ĝ`. -/
theorem mem_mpSubgroup_iff_exists_completion_aut {G : Type u} [Group G] [Group.FG G]
    [Group.IsLERF G] {H : Subgroup G} (hH : H.FG) (γ : MulAut H) :
    γ ∈ mpSubgroup H ↔
      ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
        ∀ h : H,
          Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.1) =
            ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) (γ h).1 :=
  (mem_mpSubgroup).trans (areMeasureEquivalent_iff_exists_continuousMulEquiv_completion hH hH γ)

/-! ### 3. Remark `rmk:winverse` and Proposition `prop:uniform` -/

private def pow2Mod7 (b : ZMod 9) : ZMod 7 :=
  if b.val % 3 = 0 then 1 else if b.val % 3 = 1 then 2 else 4
private lemma pow2Mod7_zero : pow2Mod7 0 = 1 := by decide
private lemma pow2Mod7_add (b₁ b₂ : ZMod 9) :
    pow2Mod7 (b₁ + b₂) = pow2Mod7 b₁ * pow2Mod7 b₂ := by revert b₁ b₂; decide
private lemma pow2Mod7_mul_neg (b : ZMod 9) : pow2Mod7 b * pow2Mod7 (-b) = 1 := by
  rw [← pow2Mod7_add, add_neg_cancel, pow2Mod7_zero]
@[ext] private structure Semidirect63 where
  a : ZMod 7
  b : ZMod 9
  deriving DecidableEq
private instance : Fintype Semidirect63 := Fintype.ofEquiv (ZMod 7 × ZMod 9)
  ⟨fun p ↦ ⟨p.1, p.2⟩, fun g ↦ (g.a, g.b), fun _ ↦ rfl, fun _ ↦ rfl⟩
private def s63Mul (x y : Semidirect63) : Semidirect63 := ⟨x.a + pow2Mod7 x.b * y.a, x.b + y.b⟩
private def s63Inv (x : Semidirect63) : Semidirect63 := ⟨-(pow2Mod7 (-x.b) * x.a), -x.b⟩
private lemma s63Mul_assoc (x y z : Semidirect63) :
    s63Mul (s63Mul x y) z = s63Mul x (s63Mul y z) :=
  Semidirect63.ext (by dsimp only [s63Mul]; rw [pow2Mod7_add]; ring) (add_assoc x.b y.b z.b)
private lemma s63_one_mul (x : Semidirect63) : s63Mul ⟨0, 0⟩ x = x :=
  Semidirect63.ext (by dsimp only [s63Mul]; rw [pow2Mod7_zero]; ring) (zero_add x.b)
private lemma s63_mul_one (x : Semidirect63) : s63Mul x ⟨0, 0⟩ = x :=
  Semidirect63.ext (by dsimp only [s63Mul]; ring) (add_zero x.b)
private lemma s63_inv_mul (x : Semidirect63) : s63Mul (s63Inv x) x = ⟨0, 0⟩ :=
  Semidirect63.ext (by dsimp only [s63Mul, s63Inv]; ring) (neg_add_cancel x.b)
private instance : Group Semidirect63 :=
  { one := ⟨0, 0⟩, mul := s63Mul, inv := s63Inv, mul_assoc := s63Mul_assoc,
    one_mul := s63_one_mul, mul_one := s63_mul_one, inv_mul_cancel := s63_inv_mul }
@[simp] private lemma s63_mul_a (x y : Semidirect63) : (x * y).a = x.a + pow2Mod7 x.b * y.a := rfl
@[simp] private lemma s63_mul_b (x y : Semidirect63) : (x * y).b = x.b + y.b := rfl
@[simp] private lemma s63_inv_a (x : Semidirect63) : (x⁻¹).a = -(pow2Mod7 (-x.b) * x.a) := rfl
@[simp] private lemma s63_inv_b (x : Semidirect63) : (x⁻¹).b = -x.b := rfl
private lemma s63_inv_0_3 : (⟨0, 3⟩ : Semidirect63)⁻¹ = ⟨0, 6⟩ :=
  Semidirect63.ext (by simp) (by decide)
private def wWitness : FreeGroup (Fin 2) :=
  let x := FreeGroup.of (0 : Fin 2); let y := FreeGroup.of (1 : Fin 2)
  x * y * x * y ^ (2 : ℤ) * x * y ^ (-3 : ℤ)
private def coeff1 (b₁ b₂ : ZMod 9) : ZMod 7 := 1 + pow2Mod7 (b₁ + b₂) + pow2Mod7 (2 * b₁ + 3 * b₂)
private def coeff2 (b₁ b₂ : ZMod 9) : ZMod 7 :=
  pow2Mod7 b₁ + pow2Mod7 (2 * b₁ + b₂) + pow2Mod7 (2 * b₁ + 2 * b₂) -
    pow2Mod7 (3 * b₁ + 2 * b₂) - pow2Mod7 (3 * b₁ + b₂) - pow2Mod7 (3 * b₁)
private lemma evalWord_wWitness (a₁ a₂ : ZMod 7) (b₁ b₂ : ZMod 9) :
    FreeGroup.evalWord wWitness (![⟨a₁, b₁⟩, ⟨a₂, b₂⟩] : Fin 2 → Semidirect63) =
      ⟨coeff1 b₁ b₂ * a₁ + coeff2 b₁ b₂ * a₂, 3 * b₁⟩ := by
  have hy3 : (⟨a₂, b₂⟩ : Semidirect63) ^ (-3 : ℤ) =
      (⟨a₂, b₂⟩ : Semidirect63)⁻¹ * (⟨a₂, b₂⟩ : Semidirect63)⁻¹ * (⟨a₂, b₂⟩ : Semidirect63)⁻¹ := by
    rw [show (-3 : ℤ) = -1 + -1 + -1 by norm_num, zpow_add, zpow_add, zpow_neg_one]
  simp only [wWitness, FreeGroup.evalWord_mul, FreeGroup.evalWord_of, FreeGroup.evalWord_zpow,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_two, hy3]
  have hneg : pow2Mod7 b₂ * pow2Mod7 (-b₂) = 1 := pow2Mod7_mul_neg b₂
  have h3 : ∀ c : ZMod 9, 3 * c = c + c + c := fun c ↦ by ring
  apply Semidirect63.ext
  · simp only [s63_mul_a, s63_mul_b, s63_inv_a, s63_inv_b, coeff1, coeff2, two_mul, h3,
      add_assoc, pow2Mod7_add]
    have hre : (a₁ + (pow2Mod7 b₁ * a₂ + (pow2Mod7 b₁ * pow2Mod7 b₂ * a₁ + (pow2Mod7 b₁ *
        (pow2Mod7 b₂ * pow2Mod7 b₁) * (a₂ + pow2Mod7 b₂ * a₂) + (pow2Mod7 b₁ * (pow2Mod7 b₂ *
        (pow2Mod7 b₁ * (pow2Mod7 b₂ * pow2Mod7 b₂))) * a₁ + pow2Mod7 b₁ * (pow2Mod7 b₂ *
        (pow2Mod7 b₁ * (pow2Mod7 b₂ * (pow2Mod7 b₂ * pow2Mod7 b₁)))) * (-(pow2Mod7 (-b₂) * a₂) +
        (pow2Mod7 (-b₂) * -(pow2Mod7 (-b₂) * a₂) + pow2Mod7 (-b₂) * pow2Mod7 (-b₂) *
        -(pow2Mod7 (-b₂) * a₂)))))))) = (1 + (pow2Mod7 b₁ * pow2Mod7 b₂ + pow2Mod7 b₁ *
        (pow2Mod7 b₁ * (pow2Mod7 b₂ * (pow2Mod7 b₂ * pow2Mod7 b₂))))) * a₁ + (pow2Mod7 b₁ +
        (pow2Mod7 b₁ * (pow2Mod7 b₁ * pow2Mod7 b₂) + pow2Mod7 b₁ * (pow2Mod7 b₁ * (pow2Mod7 b₂ *
        pow2Mod7 b₂))) - pow2Mod7 b₁ * (pow2Mod7 b₁ * (pow2Mod7 b₁ * (pow2Mod7 b₂ * pow2Mod7 b₂))) *
        (pow2Mod7 b₂ * pow2Mod7 (-b₂)) - pow2Mod7 b₁ * (pow2Mod7 b₁ * (pow2Mod7 b₁ * pow2Mod7 b₂)) *
        (pow2Mod7 b₂ * pow2Mod7 (-b₂)) ^ 2 - pow2Mod7 b₁ * (pow2Mod7 b₁ * pow2Mod7 b₁) *
        (pow2Mod7 b₂ * pow2Mod7 (-b₂)) ^ 3) * a₂ := by ring
    rw [hre, hneg]; ring
  · simp only [s63_mul_b, s63_inv_b]; ring
private def zmod7Inv (c : ZMod 7) : ZMod 7 := c ^ 5
private lemma zmod7Inv_mul (c : ZMod 7) (hc : c ≠ 0) : zmod7Inv c * c = 1 := by revert c hc; decide
private lemma card_linear_zmod7 (c₁ c₂ : ZMod 7) :
    Fintype.card { p : ZMod 7 × ZMod 7 // c₁ * p.1 + c₂ * p.2 = 0 } =
      if c₁ = 0 ∧ c₂ = 0 then 49 else 7 := by
  by_cases hc1 : c₁ = 0
  · by_cases hc2 : c₂ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc1, hc2⟩ h,
        Fintype.card_congr (⟨Subtype.val, fun p ↦ ⟨p, by simp [hc1, hc2]⟩, fun _ ↦ rfl,
          fun _ ↦ rfl⟩ : _ ≃ ZMod 7 × ZMod 7), Fintype.card_prod, ZMod.card]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hc2,
        Fintype.card_congr (⟨fun p ↦ p.1.1, fun a₁ ↦ ⟨(a₁, 0), by simp [hc1]⟩, fun p ↦
          Subtype.ext (Prod.ext rfl (by
            have hp := p.2; simp only [hc1, zero_mul, zero_add] at hp
            change (0 : ZMod 7) = p.1.2
            exact ((one_mul p.1.2).symm.trans
              (by rw [← zmod7Inv_mul c₂ hc2, mul_assoc, hp, mul_zero])).symm)),
          fun _ ↦ rfl⟩ : { p : ZMod 7 × ZMod 7 // c₁ * p.1 + c₂ * p.2 = 0 } ≃ ZMod 7),
        ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hc1, Fintype.card_congr (⟨fun p ↦ p.1.2,
        fun a₂ ↦ ⟨(-(zmod7Inv c₁ * c₂ * a₂), a₂), by
          rw [show c₁ * -(zmod7Inv c₁ * c₂ * a₂) + c₂ * a₂ =
            -(zmod7Inv c₁ * c₁ * (c₂ * a₂)) + c₂ * a₂ by ring, zmod7Inv_mul c₁ hc1]; ring⟩,
        fun p ↦ Subtype.ext (Prod.ext (by
          have hp : c₁ * p.1.1 = -(c₂ * p.1.2) := eq_neg_of_add_eq_zero_left p.2
          change -(zmod7Inv c₁ * c₂ * p.1.2) = p.1.1
          rw [show -(zmod7Inv c₁ * c₂ * p.1.2) = zmod7Inv c₁ * -(c₂ * p.1.2) by ring, ← hp,
            ← mul_assoc, zmod7Inv_mul c₁ hc1, one_mul]) rfl),
        fun _ ↦ rfl⟩ : { p : ZMod 7 × ZMod 7 // c₁ * p.1 + c₂ * p.2 = 0 } ≃ ZMod 7),
      ZMod.card]
private def s63Term (b₀ b₁ b₂ : ZMod 9) : ℕ :=
  if 3 * b₁ = b₀ then (if coeff1 b₁ b₂ = 0 ∧ coeff2 b₁ b₂ = 0 then 49 else 7) else 0
private lemma zmod9_sum_eq (f : ZMod 9 → ℕ) :
    (∑ i : ZMod 9, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) :=
  Fin.sum_univ_succ _ |>.trans (by simp [Fin.sum_univ_succ, Fin.isValue]; rfl)
private lemma natCard_evalWord_wWitness (b₀ : ZMod 9) :
    Nat.card { f : Fin 2 → Semidirect63 // FreeGroup.evalWord wWitness f = ⟨0, b₀⟩ } =
      ∑ b₁ : ZMod 9, ∑ b₂ : ZMod 9, s63Term b₀ b₁ b₂ := by
  have hfun : ∀ f : Fin 2 → Semidirect63, f = ![⟨(f 0).a, (f 0).b⟩, ⟨(f 1).a, (f 1).b⟩] :=
    fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
  let e : { f : Fin 2 → Semidirect63 // FreeGroup.evalWord wWitness f = ⟨0, b₀⟩ } ≃
      Σ p : { p : ZMod 9 × ZMod 9 // 3 * p.1 = b₀ },
        { q : ZMod 7 × ZMod 7 // coeff1 p.1.1 p.1.2 * q.1 + coeff2 p.1.1 p.1.2 * q.2 = 0 } :=
    ⟨fun f ↦ ⟨⟨((f.1 0).b, (f.1 1).b), by
        have h := f.2; rw [hfun f.1, evalWord_wWitness] at h; exact congrArg Semidirect63.b h⟩,
       ⟨((f.1 0).a, (f.1 1).a), by
        have h := f.2; rw [hfun f.1, evalWord_wWitness] at h; exact congrArg Semidirect63.a h⟩⟩,
     fun s ↦ ⟨![⟨s.2.1.1, s.1.1.1⟩, ⟨s.2.1.2, s.1.1.2⟩], by
       rw [evalWord_wWitness]; exact Semidirect63.ext s.2.2 s.1.2⟩,
     fun f ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl),
     fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [fun p : { p : ZMod 9 × ZMod 9 // 3 * p.1 = b₀ } ↦
    card_linear_zmod7 (coeff1 p.1.1 p.1.2) (coeff2 p.1.1 p.1.2)]
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : ZMod 9 × ZMod 9 ↦ 3 * p.1 = b₀)
    (by simp) (fun p ↦ if coeff1 p.1 p.2 = 0 ∧ coeff2 p.1 p.2 = 0 then 49 else 7),
    Finset.sum_filter, Fintype.sum_prod_type]; rfl

/-- **Remark `rmk:winverse` (`main.tex:524-530`)**: a word `w ∈ F_2` and its inverse `w⁻¹` can
induce distinct word measures on `ZMod 7 ⋊ ZMod 9` of order `63`. -/
theorem exists_word_not_sameWordMeasures_inv :
    ∃ w : FreeGroup (Fin 2), ¬ PaperLib.FreeGroup.SameWordMeasures w w⁻¹ := by
  refine ⟨wWitness, fun h ↦ ?_⟩; rw [PaperLib.FreeGroup.sameWordMeasures_iff_evalWord] at h
  have hc := h Semidirect63 ⟨0, 3⟩
  have he : { f : Fin 2 → Semidirect63 // FreeGroup.evalWord wWitness⁻¹ f = ⟨0, 3⟩ } ≃
      { f : Fin 2 → Semidirect63 // FreeGroup.evalWord wWitness f = ⟨0, 6⟩ } :=
    Equiv.subtypeEquivRight fun f ↦ by
      rw [FreeGroup.evalWord_inv, inv_eq_iff_eq_inv, s63_inv_0_3]
  rw [Nat.card_congr he, natCard_evalWord_wWitness 3, natCard_evalWord_wWitness 6] at hc
  have h567 : (∑ b₁ : ZMod 9, ∑ b₂ : ZMod 9, s63Term 3 b₁ b₂) = 567 := by
    simp only [zmod9_sum_eq]; decide
  have h189 : (∑ b₁ : ZMod 9, ∑ b₂ : ZMod 9, s63Term 6 b₁ b₂) = 189 := by
    simp only [zmod9_sum_eq]; decide
  omega

/-- **Proposition `prop:uniform` (`main.tex:532-536`, Parzanchevski--Puder [PP])**: a f.g. subgroup
`H ≤ F` has uniform induced measures on all finite groups iff `H` is a free factor of `F`. -/
theorem hasUniformSubgroupMeasure_iff_isFreeFactorIn {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] {H : Subgroup F} (hH : H.FG) :
    PaperLib.Subgroup.HasUniformSubgroupMeasure H ↔ Group.IsFreeFactor _ H :=
  ⟨PaperLib.FreeGroup.parzanchevskiPuder_isFreeFactor_of_uniform_measure hH,
   PaperLib.Group.IsFreeFactor.hasUniformSubgroupMeasure⟩

/-! ### 4. Verbal Subgroups, Algebraic Closure, and Free Profinite Products -/
private lemma continuous_evalWord {α H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (v : FreeGroup α) :
    Continuous (FreeGroup.evalWord v : (α → H) → H) := by
  induction v using FreeGroup.induction_on with
  | one => rw [show (FreeGroup.evalWord (1 : FreeGroup α) : (α → H) → H) = fun _ ↦ 1 from
      funext FreeGroup.evalWord_one]; exact continuous_const
  | of a => rw [show (FreeGroup.evalWord (FreeGroup.of a) : (α → H) → H) = fun g ↦ g a from
      funext (FreeGroup.evalWord_of a)]; exact continuous_apply a
  | inv_of a _ =>
    rw [show (FreeGroup.evalWord (FreeGroup.of a)⁻¹ : (α → H) → H) = fun g ↦ (g a)⁻¹ from
      funext fun g ↦ by rw [FreeGroup.evalWord_inv, FreeGroup.evalWord_of]]
    exact (continuous_apply a).inv
  | mul u w hu hw => rw [show (FreeGroup.evalWord (u * w) : (α → H) → H) =
      fun g ↦ FreeGroup.evalWord u g * FreeGroup.evalWord w g from
      funext (FreeGroup.evalWord_mul u w)]; exact hu.mul hw

/-- **Lemma `lem:verbal-closure` (`main.tex:545-548`)**: the closed verbal subgroup `V(Ĝ)` equals
the closure `overline{V(G)}`. -/
theorem topologicalClosure_verbalSubgroup_eq {α : Type*} {G : Type u} [Group G]
    (V : Set (FreeGroup α)) :
    (Group.verbalSubgroup
      (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) V).topologicalClosure =
      (completionClosure (Group.verbalSubgroup G V)).toSubgroup := by
  rw [completionClosure_toSubgroup]
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _
    ((Group.map_verbalSubgroup_le (etaH G) V).trans (Subgroup.le_topologicalClosure _))
    (Subgroup.isClosed_topologicalClosure _))
  refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
  rw [Group.verbalSubgroup_eq_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨hv, rfl⟩, g, rfl⟩
  have hg : g ∈ closure (Set.range (Pi.map fun _ : α ↦ etaF G)) := by
    rw [(DenseRange.piMap fun _ ↦ ProfiniteGrp.ProfiniteCompletion.denseRange
      (G := GrpCat.of G)).closure_range]; trivial
  refine closure_mono ?_
    (image_closure_subset_closure_image (continuous_evalWord (H := Comp G) v) ⟨g, hg, rfl⟩)
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  exact ⟨FreeGroup.evalWord v f, Group.evalWord_mem_verbalSubgroup hv f,
    FreeGroup.map_evalWord (etaH G) v f⟩

/-- **Proposition `prop:verbal-invariant` (`main.tex:558-561`)**: `overline{V(G)}` is invariant
under every continuous automorphism of `Ĝ`. -/
theorem completionClosure_verbalSubgroup_map_aut {α : Type*} {G : Type u} [Group G]
    (V : Set (FreeGroup α))
    (Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :
    (completionClosure (Group.verbalSubgroup G V)).toSubgroup.map Θ.toMulEquiv.toMonoidHom =
      (completionClosure (Group.verbalSubgroup G V)).toSubgroup := by
  rw [← topologicalClosure_verbalSubgroup_eq V]; ext x
  have hset : Θ.toHomeomorph '' (Group.verbalSubgroup (Comp G) V : Set (Comp G)) =
      ((Group.verbalSubgroup (Comp G) V).map Θ.toMulEquiv.toMonoidHom : Set (Comp G)) := rfl
  change x ∈ Θ.toHomeomorph '' closure (Group.verbalSubgroup (Comp G) V : Set (Comp G)) ↔ _
  rw [Homeomorph.image_closure, hset,
    Group.map_verbalSubgroup_of_surjective Θ.toMulEquiv.toMonoidHom Θ.surjective V]; rfl

/-- The algebraic closure `acl_F(K)` is a free factor of `F` (`def:acl`). -/
theorem algClosure_isFreeFactorIn {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    (K : Subgroup F) :
    Group.IsFreeFactor _ (algClosure K) := IsFreeGroup.algebraicClosure_isFreeFactor K

/-- `K` is algebraic inside `acl_F(K)` (`def:acl`). -/
theorem isAlgebraic_algClosure {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    (K : Subgroup F) :
    IsAlgebraic (K.subgroupOf (algClosure K)) := IsFreeGroup.isAlgebraicIn_algebraicClosure K

/-- **Lemma `lem:acl-trans` (`main.tex:589-592`)**: if `P` is a free factor of `F` and `K ≤ P`,
then `acl_F(K)` coincides inside `P` with `acl_P(K)`. -/
theorem algClosure_subgroupOf_eq {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {K P : Subgroup F} (hKP : K ≤ P) (hP : Group.IsFreeFactor _ P) :
    (algClosure K).subgroupOf P = algClosure (K.subgroupOf P) :=
  IsFreeGroup.algebraicClosure_subgroupOf_eq hKP hP

/-- **Lemma `lem:acl-freeprod` (`main.tex:601-610`, supremum identity)**: along `F = ∏* A_i`
with `H_i ≤ A_i`, `acl_F(⨆ i, H_i) = ⨆ i, acl_F(H_i)`. -/
theorem algClosure_iSup_of_isInternal {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) (H : ι → Subgroup F)
    (hHA : ∀ i, H i ≤ A i) :
    algClosure (⨆ i, H i) = ⨆ i, algClosure (H i) :=
  IsFreeGroup.algebraicClosure_iSup_of_coprodI_bijective hA H hHA

/-- **Lemma `lem:acl-freeprod` (`main.tex:601-610`, internal free product)**: the closures
`acl_F(H_i)` form an internal free product decomposition of `acl_F(⨆ i, H_i)`. -/
theorem isInternal_algClosure_iSup_of_isInternal {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {ι : Type*} {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) (H : ι → Subgroup F)
    (hHA : ∀ i, H i ≤ A i) :
    IsInternalFreeProdI
      (fun i ↦ (algClosure (H i)).subgroupOf (algClosure (⨆ j, H j))) :=
  IsFreeGroup.bijective_coprodI_algebraicClosure_iSup hA H hHA

/-- **Lemma `lem:acl-freeprod` (`main.tex:608-610`, algebraicity criterion)**: `⨆ i, H_i` is
algebraic in `F` if and only if each `H_i` is algebraic in `A_i`. -/
theorem isAlgebraic_iSup_iff {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {ι : Type*}
    {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) (H : ι → Subgroup F)
    (hHA : ∀ i, H i ≤ A i) :
    IsAlgebraic (⨆ i, H i) ↔ ∀ i, IsAlgebraic ((H i).subgroupOf (A i)) := by
  classical
  change (⨆ i, H i).IsAlgebraicIn ↔ ∀ i, ((H i).subgroupOf (A i)).IsAlgebraicIn
  rw [← IsFreeGroup.algebraicClosure_eq_top_iff]
  rw [IsFreeGroup.algebraicClosure_iSup_of_coprodI_bijective hA H hHA]
  have hAi_iff (i : ι) :
      ((H i).subgroupOf (A i)).IsAlgebraicIn ↔ A i ≤ algClosure (H i) := by
    have hff := Group.IsFreeFactor.of_coprodI_bijective hA i
    have : Group.FG (A i) := hff.group_fg
    have : IsFreeGroup (A i) := hff.isFreeGroup
    rw [← IsFreeGroup.algebraicClosure_eq_top_iff,
      ← IsFreeGroup.algebraicClosure_subgroupOf_eq (hHA i) hff]
    exact (Subgroup.eq_top_iff' _).trans ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h ⟨x, hx⟩ ↦ h hx⟩
  simp_rw [hAi_iff]; refine ⟨fun htop i₀ ↦ ?_, fun hle ↦ ?_⟩
  · have hsplit := hA.splitSingle i₀
    let π : F →* A i₀ := Monoid.Coprod.fst.comp hsplit.mulEquiv.symm.toMonoidHom
    have hmap_top : (⨆ i, algClosure (H i)).map π = ⊤ := by
      rw [htop, Subgroup.map_top_of_surjective π fun a ↦ ⟨a.1, by
        change Monoid.Coprod.fst (hsplit.mulEquiv.symm (a : F)) = a
        rw [hsplit.mulEquiv_symm_apply_coe_left]; simp⟩]
    rw [Subgroup.map_iSup] at hmap_top
    have hkill : ∀ i ≠ i₀, (algClosure (H i)).map π = ⊥ := fun i hii ↦
      (Subgroup.eq_bot_iff_forall _).mpr <| by
        rintro _ ⟨x, hx, rfl⟩
        have hle := (Subgroup.algebraicClosure_le_of_isFreeFactor
          (Group.IsFreeFactor.of_coprodI_bijective hA i) (hHA i)).trans
          (le_iSup (fun j : { j : ι // j ≠ i₀ } ↦ A j.1) ⟨i, hii⟩)
        change Monoid.Coprod.fst (hsplit.mulEquiv.symm x) = 1
        rw [show x = ((⟨x, hle hx⟩ : ↥(⨆ j : { j : ι // j ≠ i₀ }, A j.1)) : F) from rfl,
          hsplit.mulEquiv_symm_apply_coe_right]; simp
    have hle_i₀ : (⨆ i, (algClosure (H i)).map π) ≤ (algClosure (H i₀)).map π :=
      iSup_le fun i ↦ if hi : i = i₀ then (by subst hi; exact le_rfl)
        else (hkill i hi).le.trans bot_le
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (top_unique (hmap_top.symm.trans_le hle_i₀) ▸ trivial :
      (⟨x, hx⟩ : A i₀) ∈ (algClosure (H i₀)).map π)
    have hyA := Subgroup.algebraicClosure_le_of_isFreeFactor
      (Group.IsFreeFactor.of_coprodI_bijective hA i₀) (hHA i₀) hy
    have hπy : π y = ⟨y, hyA⟩ := by
      change Monoid.Coprod.fst (hsplit.mulEquiv.symm ((⟨y, hyA⟩ : A i₀) : F)) = ⟨y, hyA⟩
      rw [hsplit.mulEquiv_symm_apply_coe_left]; simp
    exact (show y = x from congrArg Subtype.val (hπy.symm.trans hyx)) ▸ hy
  · have hEq : ∀ i, algClosure (H i) = A i := fun i ↦ le_antisymm
      (Subgroup.algebraicClosure_le_of_isFreeFactor
        (Group.IsFreeFactor.of_coprodI_bijective hA i) (hHA i)) (hle i)
    simp_rw [hEq]; exact hA.iSup_eq_top

private def etaSubgroupHom {F : Type u} [Group F] (S : Subgroup F) :
    S →* ProfiniteGrp.ofClosedSubgroup (completionClosure S) where
  toFun s := ⟨etaF F s.1, by
    rw [completionClosure_toSubgroup]; exact Subgroup.le_topologicalClosure _ ⟨s.1, s.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one (etaH F))
  map_mul' _ _ := Subtype.ext (map_mul (etaH F) _ _)
private lemma denseRange_etaSubgroupHom {F : Type u} [Group F] (S : Subgroup F) :
    DenseRange (etaSubgroupHom S) := by
  rw [DenseRange, dense_iff_inter_open]; rintro W ⟨U, hUopen, rfl⟩ ⟨⟨x, hxC⟩, hxU⟩
  rw [completionClosure_toSubgroup] at hxC
  obtain ⟨y, hyU, s, hs, rfl⟩ := mem_closure_iff.mp (hxC : x ∈ closure _) U hUopen hxU
  exact ⟨etaSubgroupHom S ⟨s, hs⟩, hyU, ⟨s, hs⟩, rfl⟩
private lemma completionClosure_incl_comp_eq {F : Type u} [Group F] {H : ProfiniteGrp.{u}}
    (S : Subgroup F) (φ : Comp F ⟶ H)
    (f : ProfiniteGrp.ofClosedSubgroup (completionClosure S) ⟶ H)
    (h : ∀ s : S, φ (etaF F s.1) = f (etaSubgroupHom S s)) :
    PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure S) ≫ φ = f := by
  ext x; refine congrFun (Continuous.ext_on (denseRange_etaSubgroupHom S)
    (PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure S) ≫ φ).hom.continuous_toFun
    f.hom.continuous_toFun ?_) x
  rintro _ ⟨s, rfl⟩
  change (ProfiniteGrp.Hom.hom (PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure S) ≫ φ))
    (etaSubgroupHom S s) = (ProfiniteGrp.Hom.hom f) (etaSubgroupHom S s)
  rw [ProfiniteGrp.comp_apply, PaperLib.ProfiniteGrp.closedSubgroupIncl_apply]; exact h s

/-- **Lemma `lem:free-prof-prod` (`main.tex:653-671`, explicit universal property)**:
for `F = ∏* A_i`, `F̂` satisfies the free profinite product universal property. -/
theorem existsUnique_hom_completion_of_isInternal {F : Type u} [Group F] {ι : Type*}
    {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) {H : ProfiniteGrp.{u}}
    (f : (i : ι) → (ProfiniteGrp.ofClosedSubgroup (completionClosure (A i)) ⟶ H)) :
    ∃! φ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F) ⟶ H,
      ∀ i, PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure (A i)) ≫ φ = f i := by
  let g : (i : ι) → (A i →* H) := fun i ↦ (f i).hom.toMonoidHom.comp (etaSubgroupHom (A i))
  let d : GrpCat.of F ⟶ ↧H :=
    GrpCat.ofHom ((Monoid.CoprodI.lift g).comp hA.mulEquiv.symm.toMonoidHom)
  let φ : Comp F ⟶ H := ProfiniteGrp.ProfiniteCompletion.lift d
  have hφ_eta : ∀ x : F, φ (etaF F x) = d x := fun x ↦
    congrArg (fun m : GrpCat.of F ⟶ ↧H ↦ m x) (ProfiniteGrp.ProfiniteCompletion.lift_eta d)
  refine ⟨φ, fun i ↦ completionClosure_incl_comp_eq (A i) φ (f i) fun a ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [hφ_eta a.1]; change Monoid.CoprodI.lift g (hA.mulEquiv.symm a.1) = g i a
    rw [hA.mulEquiv_symm_apply_coe, Monoid.CoprodI.lift_of]
  · refine ProfiniteGrp.ProfiniteCompletion.lift_unique _ _
      (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    have hloc : (⊤ : Subgroup F) ≤
        ((ψ.hom.toMonoidHom.comp (etaH F)).eqLocus (φ.hom.toMonoidHom.comp (etaH F))) := by
      rw [← hA.iSup_eq_top]; refine iSup_le fun i a ha ↦ ?_
      have h1 := congrArg (fun m : _ ⟶ H ↦ m (etaSubgroupHom (A i) ⟨a, ha⟩)) (hψ i)
      rw [ProfiniteGrp.comp_apply, PaperLib.ProfiniteGrp.closedSubgroupIncl_apply] at h1
      change ψ (etaF F a) = g i ⟨a, ha⟩ at h1; change ψ (etaF F a) = φ (etaF F a)
      rw [h1, hφ_eta a]
      change g i ⟨a, ha⟩ = Monoid.CoprodI.lift g (hA.mulEquiv.symm ((⟨a, ha⟩ : A i) : F))
      rw [hA.mulEquiv_symm_apply_coe, Monoid.CoprodI.lift_of]
    exact hloc trivial

/-- **Lemma `lem:free-prof-prod` (`main.tex:653-671`, family version)**:
for `F = ∏* A_i`, `F̂` is the free profinite product of the closures `overline{A_i}`. -/
theorem isFreeProCProductOfFamily_completionClosure_of_isInternal {F : Type u} [Group F]
    {ι : Type*} {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) :
    ProfiniteGrp.IsFreeProCProductOfFamily (fun _ : FiniteGrp.{u} ↦ True)
      (fun i ↦ ProfiniteGrp.ofClosedSubgroup (completionClosure (A i)))
      (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F)) :=
  ⟨fun _ ↦ trivial, fun i ↦ PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure (A i)),
   fun _ _ f ↦ existsUnique_hom_completion_of_isInternal hA f⟩

private lemma isInternal_bool_of_coprod {F : Type u} [Group F] {A B : Subgroup F}
    (hAB : IsInternalFreeProd A B) :
    IsInternalFreeProdI (fun b : Bool ↦ cond b A B) := by
  let P : Bool → Subgroup F := fun b ↦ cond b A B
  let toF : Monoid.Coprod A B →* Monoid.CoprodI (fun b : Bool ↦ ↥(P b)) :=
    Monoid.Coprod.lift (Monoid.CoprodI.of (M := fun b : Bool ↦ ↥(P b)) (i := true))
      (Monoid.CoprodI.of (M := fun b : Bool ↦ ↥(P b)) (i := false))
  let invF : Monoid.CoprodI (fun b : Bool ↦ ↥(P b)) →* Monoid.Coprod A B :=
    Monoid.CoprodI.lift fun b ↦ match b with
      | true => Monoid.Coprod.inl | false => Monoid.Coprod.inr
  let e : Monoid.Coprod A B ≃* Monoid.CoprodI (fun b : Bool ↦ ↥(P b)) :=
    ⟨⟨toF, invF, DFunLike.congr_fun (Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ rfl)
      (MonoidHom.ext fun _ ↦ rfl) : invF.comp toF = MonoidHom.id _), DFunLike.congr_fun
      (Monoid.CoprodI.ext_hom (toF.comp invF) (MonoidHom.id _) fun b ↦
        MonoidHom.ext fun _ ↦ by cases b <;> rfl)⟩, toF.map_mul'⟩
  refine IsInternalFreeProdI.of_mulEquiv_congr (e.symm.trans hAB.mulEquiv)
    (fun _ ↦ MulEquiv.refl _) fun b x ↦ ?_
  cases b <;> [exact hAB.mulEquiv_apply_inr x; exact hAB.mulEquiv_apply_inl x]

/-- **Lemma `lem:free-prof-prod` (`main.tex:653-671`, binary version)**: if `F = A ∗ B`, then `F̂`
is the binary free profinite product of `overline{A}` and `overline{B}`. -/
theorem isBinaryFreeProCProduct_completionClosure_of_isInternal {F : Type u} [Group F]
    {A B : Subgroup F} (hAB : IsInternalFreeProd A B) :
    ProfiniteGrp.IsBinaryFreeProCProduct (fun _ : FiniteGrp.{u} ↦ True)
      (ProfiniteGrp.ofClosedSubgroup (completionClosure A))
      (ProfiniteGrp.ofClosedSubgroup (completionClosure B))
      (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))
      (PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure A))
      (PaperLib.ProfiniteGrp.closedSubgroupIncl (completionClosure B)) := by
  refine ⟨fun _ ↦ trivial, fun H _ f₁ f₂ ↦ ?_⟩
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_hom_completion_of_isInternal
    (isInternal_bool_of_coprod hAB) (Bool.rec f₂ f₁)
  exact ⟨φ, ⟨hφ true, hφ false⟩, fun ψ ⟨h₁, h₂⟩ ↦ huniq ψ (Bool.rec h₂ h₁)⟩

/-- If `A` is a free factor of `F`, then `overline{A}` is a free profinite factor of `F̂`
(`lem:free-prof-prod`). -/
theorem isFreeProfiniteFactor_completionClosure_of_isFreeFactorIn {F : Type u} [Group F]
    {A : Subgroup F} (hA : Group.IsFreeFactor _ A) :
    IsFreeProfiniteFactor (completionClosure A) := by
  obtain ⟨B, hAB⟩ := (Group.isFreeFactor_iff (H := A)).mp hA
  exact (PaperLib.ProfiniteGrp.isFreeProfiniteFactor_iff _).mpr
    ⟨completionClosure B, isBinaryFreeProCProduct_completionClosure_of_isInternal hAB⟩

/-- **Lemma `lem:smallest-factor` (`main.tex:631-652`)**: assuming `hJSZ`, every free profinite
factor `L` of `F̂` containing `overline{K}` (`K ≠ ⊥` f.g.) contains `overline{acl_F(K)}`. -/
theorem completionClosure_algClosure_le_of_isFreeProfiniteFactor
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F] {K : Subgroup F} (hK : K.FG)
    (hne : K ≠ ⊥) {L : ClosedSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F))}
    (hL : IsFreeProfiniteFactor L) (hKL : (completionClosure K).toSubgroup ≤ L.toSubgroup) :
    (completionClosure (algClosure K)).toSubgroup ≤ L.toSubgroup := by
  have hη_inj : Function.Injective (etaH F) :=
    (ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite
      (G := GrpCat.of F)).2 (IsFreeGroup.residuallyFinite F)
  obtain ⟨M, hLM⟩ := (PaperLib.ProfiniteGrp.isFreeProfiniteFactor_iff L).mp hL
  rw [completionClosure_toSubgroup] at hKL ⊢
  have hKmapL : K.map (etaH F) ≤ L.toSubgroup :=
    (Subgroup.le_topologicalClosure (K.map (etaH F))).trans hKL
  rw [jaikinZapirainSouzaZalesskiSplittingHypothesis_iff] at hJSZ
  obtain ⟨F₁, hF₁, hKF₁, g, hconj⟩ := hJSZ hK L M hLM hKmapL
  have ⟨k, hkK, hk1⟩ : ∃ k ∈ K, k ≠ 1 := by
    by_contra hall; push Not at hall; exact hne ((Subgroup.eq_bot_iff_forall K).mpr hall)
  have hηk1 : etaH F k ≠ 1 := fun h ↦ hk1 (hη_inj (h.trans (map_one (etaH F)).symm))
  have hηkL : etaH F k ∈ L.toSubgroup := hKmapL ⟨k, hkK, rfl⟩
  have hηkF₁ : etaH F k ∈ (F₁.map (etaH F)).topologicalClosure :=
    Subgroup.le_topologicalClosure _ ⟨k, hKF₁ hkK, rfl⟩
  have hrange (S : ClosedSubgroup (Comp F)) :
      (PaperLib.ProfiniteGrp.closedSubgroupIncl S).hom.toMonoidHom.range = S.toSubgroup :=
    Subgroup.ext fun y ↦
      ⟨fun ⟨x, hx⟩ ↦ hx ▸ (PaperLib.ProfiniteGrp.closedSubgroupIncl_apply S x ▸ x.2),
       fun hy ↦ ⟨⟨y, hy⟩, PaperLib.ProfiniteGrp.closedSubgroupIncl_apply S ⟨y, hy⟩⟩⟩
  have hrz := PaperLib.ProfiniteGrp.IsBinaryFreeProCProduct.conj_inf_eq_bot_and_mem hLM g
  rw [hrange L, hrange M] at hrz
  have hF₁_le : (F₁.map (etaH F)).topologicalClosure ≤ L.toSubgroup := by
    rcases hconj with hLconj | hMconj
    · have hgL : g ∈ L.toSubgroup := hrz.2 fun hbot ↦ hηk1 ((MulAut.conj g).injective
        ((Subgroup.mem_bot.mp (hbot ▸ ⟨⟨etaH F k, hηkL, rfl⟩,
          hLconj ⟨etaH F k, hηkF₁, rfl⟩⟩)).trans (map_one _).symm))
      intro x hx; rw [show x = g⁻¹ * (g * x * g⁻¹) * g by group]
      exact L.toSubgroup.mul_mem (L.toSubgroup.mul_mem (L.toSubgroup.inv_mem hgL)
        (hLconj ⟨x, hx, rfl⟩)) hgL
    · exact absurd ((MulAut.conj g).injective ((Subgroup.mem_bot.mp (hrz.1 ▸
        ⟨⟨etaH F k, hηkL, rfl⟩, hMconj ⟨etaH F k, hηkF₁, rfl⟩⟩)).trans (map_one _).symm)) hηk1
  exact (Subgroup.topologicalClosure_mono
    (Subgroup.map_mono (Subgroup.algebraicClosure_le_of_isFreeFactor hF₁ hKF₁))).trans hF₁_le

/-- `overline{acl_F(K)}` is a free profinite factor of `F̂` containing `overline{K}`
(`lem:smallest-factor`). -/
theorem isFreeProfiniteFactor_completionClosure_algClosure {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] (K : Subgroup F) :
    IsFreeProfiniteFactor (completionClosure (algClosure K)) :=
  isFreeProfiniteFactor_completionClosure_of_isFreeFactorIn (algClosure_isFreeFactorIn K)

/-! ### 5. Stability of Subgroup Measures Under Free Extensions (`lem:measure-stable`) -/
private lemma areMeasureEquivalent_iff_of_factor {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {K₁ L₁ : Subgroup G₁} {K₂ L₂ : Subgroup G₂} (α₁ : K₁ ≃* L₁) (α₂ : K₂ ≃* L₂)
    (eK : K₁ ≃* K₂) (eL : L₁ ≃* L₂) (hα : ∀ k, eL (α₁ k) = α₂ (eK k))
    (hF : ∀ (Q : Type) [Group Q] [Finite Q], ∃ c : ℕ, 0 < c ∧
      (∀ h : K₁ →* Q, Nat.card { f : G₂ →* Q // f.comp K₂.subtype = h.comp eK.symm.toMonoidHom } =
        Nat.card { ψ : G₁ →* Q // ψ.comp K₁.subtype = h } * c) ∧
      (∀ h : L₁ →* Q, Nat.card { f : G₂ →* Q // f.comp L₂.subtype = h.comp eL.symm.toMonoidHom } =
        Nat.card { ψ : G₁ →* Q // ψ.comp L₁.subtype = h } * c)) :
    AreMeasureEquivalent α₂ ↔ AreMeasureEquivalent α₁ := by
  simp only [PaperLib.Subgroup.sameSubgroupMeasures_iff]
  refine forall₃_congr fun Q _ _ ↦ ?_; obtain ⟨c, hcpos, hFK, hFL⟩ := hF Q
  have hcomp (hL : L₁ →* Q) : (hL.comp eL.symm.toMonoidHom).comp α₂.toMonoidHom =
      (hL.comp α₁.toMonoidHom).comp eK.symm.toMonoidHom := by
    ext x; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have h1 := congrArg eL.symm (hα (eK.symm x))
    rw [eL.symm_apply_apply, eK.apply_symm_apply] at h1; rw [h1]
  refine ⟨fun h hL ↦ Nat.mul_right_cancel hcpos ?_, fun h hL' ↦ ?_⟩
  · have hc := h (hL.comp eL.symm.toMonoidHom); rwa [hcomp, hFL, hFK] at hc
  · let hL : L₁ →* Q := hL'.comp eL.toMonoidHom
    rw [show hL' = hL.comp eL.symm.toMonoidHom from by ext x; simp [hL], hcomp, hFL, hFK, h hL]
private def homCoprodEquiv {F P G : Type*} [Group F] [Group P] [Group G] :
    (Monoid.Coprod F P →* G) ≃ (F →* G) × (P →* G) :=
  ⟨fun f ↦ (f.comp Monoid.Coprod.inl, f.comp Monoid.Coprod.inr),
   fun p ↦ Monoid.Coprod.lift p.1 p.2,
   fun _ ↦ Monoid.Coprod.hom_ext (Monoid.Coprod.lift_comp_inl _ _)
     (Monoid.Coprod.lift_comp_inr _ _),
   fun _ ↦ Prod.ext (Monoid.Coprod.lift_comp_inl _ _) (Monoid.Coprod.lift_comp_inr _ _)⟩
private def homCoprodFiberEquiv (F P G : Type*) [Group F] [Group P] [Group G]
    (K : Subgroup F) (h : K →* G) :
    { f : Monoid.Coprod F P →* G //
      f.comp (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)).subtype =
        h.comp (Subgroup.equivMapOfInjective K (Monoid.Coprod.inl : F →* Monoid.Coprod F P)
          Monoid.Coprod.inl_injective).symm.toMonoidHom } ≃
      { ψ : F →* G // ψ.comp K.subtype = h } × (P →* G) :=
  ⟨fun f ↦ (⟨f.1.comp Monoid.Coprod.inl, by
      ext k; simpa using DFunLike.congr_fun f.2 (Subgroup.equivMapOfInjective K
        (Monoid.Coprod.inl : F →* Monoid.Coprod F P) Monoid.Coprod.inl_injective k)⟩,
      f.1.comp Monoid.Coprod.inr),
   fun p ↦ ⟨Monoid.Coprod.lift p.1.1 p.2, by
      ext ⟨_, k, hk, rfl⟩
      have hs : (Subgroup.equivMapOfInjective K (Monoid.Coprod.inl : F →* Monoid.Coprod F P)
          Monoid.Coprod.inl_injective).symm ⟨Monoid.Coprod.inl k, k, hk, rfl⟩ = ⟨k, hk⟩ :=
        (Subgroup.equivMapOfInjective K _ Monoid.Coprod.inl_injective).symm_apply_apply ⟨k, hk⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Monoid.Coprod.lift_apply_inl,
        MulEquiv.coe_toMonoidHom, hs]; exact DFunLike.congr_fun p.1.2 ⟨k, hk⟩⟩,
   fun f ↦ Subtype.ext (homCoprodEquiv.left_inv f.1),
   fun _ ↦ Prod.ext (Subtype.ext (Monoid.Coprod.lift_comp_inl _ _))
      (Monoid.Coprod.lift_comp_inr _ _)⟩

/-- **Lemma `lem:measure-stable` (`main.tex:672-691`, external free product)**:
adjoining a free factor `P` leaves the induced subgroup measure probabilities unchanged. -/
theorem subgroupMeasureProb_coprod_eq {F P G : Type*} [Group F]
    [Group P] [Group.FG P] [Group G] [Finite G] (K : Subgroup F) (h : K →* G) :
    subgroupMeasureProb (K.map (Monoid.Coprod.inl : F →* Monoid.Coprod F P)) G
        (h.comp (Subgroup.equivMapOfInjective K (Monoid.Coprod.inl : F →* Monoid.Coprod F P)
          Monoid.Coprod.inl_injective).symm.toMonoidHom) =
      subgroupMeasureProb K G h := by
  rw [subgroupMeasureProb_def, subgroupMeasureProb_def,
    Nat.card_congr (homCoprodFiberEquiv F P G K h),
    Nat.card_congr (homCoprodEquiv (F := F) (P := P) (G := G)), Nat.card_prod, Nat.card_prod]
  have : Finite (P →* G) := Group.finite_monoidHom_of_fg_of_finite P G
  have : Nonempty (P →* G) := ⟨1⟩
  push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Lemma `lem:measure-stable` (`main.tex:672-691`, measure equivalence invariance)**:
`K, L ≤ F` are measure equivalent in `F ∗ P` iff they are measure equivalent in `F`. -/
theorem areMeasureEquivalent_coprod_inl_iff {F P : Type*} [Group F]
    [Group P] [Group.FG P] {K L : Subgroup F} (α : K ≃* L) :
    AreMeasureEquivalent (((Subgroup.equivMapOfInjective K
        (Monoid.Coprod.inl : F →* Monoid.Coprod F P) Monoid.Coprod.inl_injective).symm.trans
        α).trans (Subgroup.equivMapOfInjective L (Monoid.Coprod.inl : F →* Monoid.Coprod F P)
        Monoid.Coprod.inl_injective)) ↔ AreMeasureEquivalent α :=
  areMeasureEquivalent_iff_of_factor α _
    (Subgroup.equivMapOfInjective K _ Monoid.Coprod.inl_injective)
    (Subgroup.equivMapOfInjective L _ Monoid.Coprod.inl_injective) (fun _ ↦ by simp) fun Q _ _ ↦ by
      have : Finite (P →* Q) := Group.finite_monoidHom_of_fg_of_finite P Q
      have : Nonempty (P →* Q) := ⟨1⟩
      exact ⟨Nat.card (P →* Q), Nat.card_pos,
        fun h ↦ by rw [Nat.card_congr (homCoprodFiberEquiv F P Q K h), Nat.card_prod],
        fun h ↦ by rw [Nat.card_congr (homCoprodFiberEquiv F P Q L h), Nat.card_prod]⟩

private lemma fg_left_right_of_isInternal {G : Type*} [Group G] [Group.FG G]
    {A C : Subgroup G} (hAC : IsInternalFreeProd A C) : Group.FG A ∧ Group.FG C :=
  ⟨Group.fg_of_surjective (f := Monoid.Coprod.fst.comp hAC.mulEquiv.symm.toMonoidHom)
      (fun a ↦ ⟨a, by rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        hAC.mulEquiv_symm_apply_coe_left]; simp⟩),
   Group.fg_of_surjective (f := Monoid.Coprod.snd.comp hAC.mulEquiv.symm.toMonoidHom)
      (fun c ↦ ⟨c, by rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        hAC.mulEquiv_symm_apply_coe_right]; simp⟩)⟩
private noncomputable def homInternalEquiv {G Q : Type*} [Group G] [Group Q]
    {A C : Subgroup G} (hAC : IsInternalFreeProd A C) : (G →* Q) ≃ (A →* Q) × (C →* Q) :=
  Equiv.trans ⟨fun f ↦ f.comp hAC.mulEquiv.toMonoidHom,
    fun g ↦ g.comp hAC.mulEquiv.symm.toMonoidHom, fun f ↦ by ext x; simp,
    fun _ ↦ Monoid.Coprod.hom_ext
      (MonoidHom.ext fun _ ↦ by simp) (MonoidHom.ext fun _ ↦ by simp)⟩ homCoprodEquiv
private noncomputable def homInternalFiberEquiv {G Q : Type*} [Group G] [Group Q]
    {A C K : Subgroup G} (hAC : IsInternalFreeProd A C) (hKA : K ≤ A) (h : K →* Q) :
    { f : G →* Q // f.comp K.subtype = h } ≃
      { ψ : A →* Q // ψ.comp (K.subgroupOf A).subtype =
        h.comp (Subgroup.subgroupOfEquivOfLe hKA).toMonoidHom } × (C →* Q) :=
  ⟨fun f ↦ (⟨f.1.comp A.subtype, by ext ⟨k, hk⟩; exact DFunLike.congr_fun f.2 ⟨k, hk⟩⟩,
      f.1.comp C.subtype),
   fun p ↦ ⟨(Monoid.Coprod.lift p.1.1 p.2).comp hAC.mulEquiv.symm.toMonoidHom, by
      ext ⟨k, hk⟩
      change Monoid.Coprod.lift p.1.1 p.2 (hAC.mulEquiv.symm ((⟨k, hKA hk⟩ : A) : G)) = h ⟨k, hk⟩
      rw [hAC.mulEquiv_symm_apply_coe_left, Monoid.Coprod.lift_apply_inl]
      exact DFunLike.congr_fun p.1.2 ⟨⟨k, hKA hk⟩, hk⟩⟩,
   fun f ↦ Subtype.ext (MonoidHom.ext fun x ↦ by
      obtain ⟨w, rfl⟩ := hAC.mulEquiv.surjective x
      have heq : Monoid.Coprod.lift (f.1.comp A.subtype) (f.1.comp C.subtype) =
          f.1.comp hAC.mulEquiv.toMonoidHom := Monoid.Coprod.hom_ext
        (MonoidHom.ext fun a ↦ by simp [hAC.mulEquiv_apply_inl])
        (MonoidHom.ext fun c ↦ by simp [hAC.mulEquiv_apply_inr])
      change Monoid.Coprod.lift _ _ (hAC.mulEquiv.symm (hAC.mulEquiv w)) = f.1 (hAC.mulEquiv w)
      rw [hAC.mulEquiv.symm_apply_apply, heq]; rfl),
   fun p ↦ Prod.ext (Subtype.ext (MonoidHom.ext fun a ↦ by
      change Monoid.Coprod.lift p.1.1 p.2 (hAC.mulEquiv.symm (a : G)) = p.1.1 a
      rw [hAC.mulEquiv_symm_apply_coe_left, Monoid.Coprod.lift_apply_inl]))
      (MonoidHom.ext fun c ↦ by
        change Monoid.Coprod.lift p.1.1 p.2 (hAC.mulEquiv.symm (c : G)) = p.2 c
        rw [hAC.mulEquiv_symm_apply_coe_right, Monoid.Coprod.lift_apply_inr])⟩

/-- **Lemma `lem:measure-stable` (`main.tex:672-691`, internal binary free product)**:
if `G = A ∗ C` and `K ≤ A`, subgroup measure probabilities of `K` in `G` match `K` in `A`. -/
theorem subgroupMeasureProb_eq_of_isInternal {G Q : Type*} [Group G] [Group.FG G]
    [Group Q] [Finite Q] {A C K : Subgroup G} (hAC : IsInternalFreeProd A C)
    (hKA : K ≤ A) (h : K →* Q) :
    subgroupMeasureProb K Q h =
      subgroupMeasureProb (K.subgroupOf A) Q
        (h.comp (Subgroup.subgroupOfEquivOfLe hKA).toMonoidHom) := by
  have ⟨_, _⟩ := fg_left_right_of_isInternal hAC
  rw [subgroupMeasureProb_def, subgroupMeasureProb_def,
    Nat.card_congr (homInternalFiberEquiv hAC hKA h),
    Nat.card_congr (homInternalEquiv hAC), Nat.card_prod, Nat.card_prod]
  have : Finite (C →* Q) := Group.finite_monoidHom_of_fg_of_finite C Q
  have : Nonempty (C →* Q) := ⟨1⟩
  push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **Lemma `lem:measure-stable` (`main.tex:672-691`, internal measure equivalence invariance)**:
two subgroups `K, L ≤ A` in `G = A ∗ C` are measure equivalent in `G` iff in `A`. -/
theorem areMeasureEquivalent_of_isInternal_iff {G : Type*} [Group G] [Group.FG G]
    {A C K L : Subgroup G} (hAC : IsInternalFreeProd A C) (hKA : K ≤ A) (hLA : L ≤ A)
    (α : K ≃* L) :
    AreMeasureEquivalent α ↔ AreMeasureEquivalent (((Subgroup.subgroupOfEquivOfLe hKA).trans
      α).trans (Subgroup.subgroupOfEquivOfLe hLA).symm) :=
  areMeasureEquivalent_iff_of_factor
    (((Subgroup.subgroupOfEquivOfLe hKA).trans α).trans (Subgroup.subgroupOfEquivOfLe hLA).symm)
    α (Subgroup.subgroupOfEquivOfLe hKA) (Subgroup.subgroupOfEquivOfLe hLA)
    (fun k ↦ by simp) fun Q _ _ ↦ by
      have ⟨_, _⟩ := fg_left_right_of_isInternal hAC
      have : Finite (C →* Q) := Group.finite_monoidHom_of_fg_of_finite C Q
      have : Nonempty (C →* Q) := ⟨1⟩
      have h_id : ∀ {S : Subgroup G} (hSA : S ≤ A) (h : S.subgroupOf A →* Q),
          (h.comp (Subgroup.subgroupOfEquivOfLe hSA).symm.toMonoidHom).comp
            (Subgroup.subgroupOfEquivOfLe hSA).toMonoidHom = h := fun _ h ↦ by ext x; simp
      refine ⟨Nat.card (C →* Q), Nat.card_pos,
        fun h ↦ by rw [Nat.card_congr (homInternalFiberEquiv hAC hKA _), Nat.card_prod, h_id hKA h],
        fun h ↦ by rw [Nat.card_congr (homInternalFiberEquiv hAC hLA _), Nat.card_prod, h_id hLA h]⟩

end Papers.arxiv_2602_12815
