module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.QuasiFrobenius.BilinearDuality
public import PaperLib.RingTheory.QuasiFrobenius.ChainRing
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

import PaperLib.RingTheory.LocalRing.Noncommutative
import PaperLib.RingTheory.QuasiFrobenius.FaithWalker
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import PaperLib.RingTheory.SimpleModule.Socle
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.Length

/-!
# Basics on Rings, Modules, Chain Rings, and Bilinear Pairings

This module formalizes Section 2.2 of `arXiv:2607.02377v4` under standard Lean axioms on
canonical shared carriers (`Submodule.spanFinrank`, `Module.length`, `Ring.IsQuasiFrobenius`,
`Ring.IsLeftChainRing`, `Ring.IsRightChainRing`, `Ring.IsChainRing`, `Ring.leftAnnihilator`,
`Ring.rightAnnihilator`, `Ring.IsBilinearPairing`, `Ring.IsNondegeneratePairing`,
`Ring.rightOrthogonal`, and `Ring.leftOrthogonal`).

## Main declarations

* Quasi-Frobenius characterization:
  `Papers.arxiv_2607_02377.IsQuasiFrobeniusPaper`,
  `Papers.arxiv_2607_02377.isQuasiFrobeniusPaper_iff_isQuasiFrobenius`,
  `Papers.arxiv_2607_02377.isQuasiFrobeniusPaper_of_isChainRing`.
* Generator-rank bounds, free hulls, and one-sided chain-ring counterexample:
  `Papers.arxiv_2607_02377.fg_and_spanFinrank_le_of_isPrincipalIdealRing`,
  `Papers.arxiv_2607_02377.exists_free_hull_spanFinrank`,
  `Papers.arxiv_2607_02377.SkewDual`,
  `Papers.arxiv_2607_02377.SkewDual.instIsLeftChainRing`,
  `Papers.arxiv_2607_02377.SkewDual.spanFinrank_fin_pi_top`,
  `Papers.arxiv_2607_02377.SkewDual.not_exists_free_hull_of_not_mem_range`,
  `Papers.arxiv_2607_02377.SkewDual.inf_eq_bot_of_free_rank_one`,
  `Papers.arxiv_2607_02377.SkewFieldCounterexample`,
  `Papers.arxiv_2607_02377.skewEndo`,
  `Papers.arxiv_2607_02377.skewElem`,
  `Papers.arxiv_2607_02377.skewElem_not_mem_range_skewEndo`,
  `Papers.arxiv_2607_02377.exists_leftChainRing_not_exists_free_hull`.
* Nondegenerate `(R, R)`-bilinear pairings and duality over quasi-Frobenius and chain rings:
  `Papers.arxiv_2607_02377.quasiFrobenius_orthogonal_duality`,
  `Papers.arxiv_2607_02377.moduleFree_rightOrthogonal`,
  `Papers.arxiv_2607_02377.moduleFree_leftOrthogonal`,
  `Papers.arxiv_2607_02377.spanFinrank_top_eq_of_isNondegeneratePairing`,
  `Papers.arxiv_2607_02377.spanFinrank_rightOrthogonal`,
  `Papers.arxiv_2607_02377.spanFinrank_leftOrthogonal`,
  `Papers.arxiv_2607_02377.spanFinrank_inf_leftOrthogonal_sub`,
  `Papers.arxiv_2607_02377.chainRing_orthogonal_duality`.

## Source correspondence

* Section 2.2, lines 301–306: `IsQuasiFrobeniusPaper`,
  `isQuasiFrobeniusPaper_iff_isQuasiFrobenius`, `isQuasiFrobeniusPaper_of_isChainRing`.
* Section 2.2, Lemma 2.4 (lines 310–312): `fg_and_spanFinrank_le_of_isPrincipalIdealRing`,
  `exists_free_hull_spanFinrank`, `SkewDual`, `exists_leftChainRing_not_exists_free_hull`.
* Section 2.2, lines 316–320 and Lemma 2.5 (lines 326–336):
  `leftOrthogonal_rightOrthogonal_eq`, `rightOrthogonal_leftOrthogonal_eq`,
  `toNat_length_rightOrthogonal_eq`, `toNat_length_leftOrthogonal_eq`,
  `toNat_length_inf_leftOrthogonal_sub_eq`, `quasiFrobenius_orthogonal_duality`,
  `moduleFree_rightOrthogonal`, `moduleFree_leftOrthogonal`,
  `spanFinrank_top_eq_of_isNondegeneratePairing`, `spanFinrank_rightOrthogonal`,
  `spanFinrank_leftOrthogonal`, `spanFinrank_inf_leftOrthogonal_sub`,
  `chainRing_orthogonal_duality`.

## Formalization Notes

* In Section 2.2, Lemma 2.4 (lines 310–312), `arXiv:2607.02377v4` states that over any left chain
  ring `R`, every submodule `B` of a finitely generated free left `R`-module `M` embeds into a
  free submodule `H` of the same minimal generator rank. While valid for finite rings (where left
  and right chain conditions coincide) and for general two-sided chain rings (`Ring.IsChainRing`,
  proved in `exists_free_hull_spanFinrank`), the one-sided left chain ring hypothesis alone does
  not suffice for infinite noncommutative rings: `exists_leftChainRing_not_exists_free_hull`
  constructs an explicit left chain ring `SkewDual SkewFieldCounterexample skewEndo` and a cyclic
  submodule `B` of `Fin 2 → R` of generator rank `1` admitting no rank-`1` free hull.
-/

public section

namespace Papers.arxiv_2607_02377

universe u v w

/-! ### 1. Quasi-Frobenius rings via composition length and double annihilators -/

section QuasiFrobeniusPaper

/-- Double-annihilator and left finite-length characterization of a quasi-Frobenius ring: `R` has
a composition series as a left `R`-module (`IsFiniteLength R R`), and double-annihilator closure
holds for all left ideals `A : Ideal R` and right ideals `B : Submodule Rᵐᵒᵖ R`. -/
structure IsQuasiFrobeniusPaper (R : Type u) [Ring R] : Prop where
  /-- `R` has a composition series as a left `R`-module. -/
  isFiniteLength_left : IsFiniteLength R R
  /-- Double-annihilator closure `${}^\dagger(A^\dagger) = A` for every left ideal `A`. -/
  leftAnn_rightAnn :
    ∀ A : Ideal R, Ring.leftAnnihilator (Ring.rightAnnihilator (A : Set R) : Set R) = A
  /-- Double-annihilator closure `$({}^\dagger B)^\dagger = B` for every right ideal `B`. -/
  rightAnn_leftAnn :
    ∀ B : Submodule Rᵐᵒᵖ R,
      Ring.rightAnnihilator (Ring.leftAnnihilator (B : Set R) : Set R) = B

/-- Explicit conjunction form of `IsQuasiFrobeniusPaper R`. -/
theorem isQuasiFrobeniusPaper_iff_finiteLength_and_doubleAnnihilator {R : Type u} [Ring R] :
    IsQuasiFrobeniusPaper R ↔
      IsFiniteLength R R ∧
        (∀ A : Ideal R,
          Ring.leftAnnihilator (Ring.rightAnnihilator (A : Set R) : Set R) = A) ∧
        (∀ B : Submodule Rᵐᵒᵖ R,
          Ring.rightAnnihilator (Ring.leftAnnihilator (B : Set R) : Set R) = B) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Equivalence between `IsQuasiFrobeniusPaper R` and the canonical `Ring.IsQuasiFrobenius R`
typeclass. -/
@[simp, grind =]
theorem isQuasiFrobeniusPaper_iff_isQuasiFrobenius {R : Type u} [Ring R] :
    IsQuasiFrobeniusPaper R ↔ Ring.IsQuasiFrobenius R := by
  constructor
  · rintro ⟨hfin, hl, hr⟩
    obtain ⟨hNoeth, hArt⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
    have : IsNoetherianRing R := hNoeth
    have : IsArtinianRing R := hArt
    let e := Ring.annihilatorOrderIso hl hr
    have : WellFoundedGT (Submodule Rᵐᵒᵖ R) := e.symm.toOrderEmbedding.wellFoundedLT
    have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_iff.mpr inferInstance
    have : IsNoetherianRing Rᵐᵒᵖ :=
      isNoetherian_of_linearEquiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ)
    exact Ring.IsQuasiFrobenius.of_isNoetherianRing_of_double_annihilator hl hr
  · intro _
    have : IsNoetherianRing R := Ring.IsQuasiFrobenius.isNoetherianRing R
    exact ⟨isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩,
      Ring.leftAnnihilator_rightAnnihilator, Ring.rightAnnihilator_leftAnnihilator⟩

/-- Every two-sided chain ring satisfies `IsQuasiFrobeniusPaper`. -/
theorem isQuasiFrobeniusPaper_of_isChainRing {R : Type u} [Ring R] [Ring.IsChainRing R] :
    IsQuasiFrobeniusPaper R :=
  isQuasiFrobeniusPaper_iff_isQuasiFrobenius.mpr inferInstance

end QuasiFrobeniusPaper

/-! ### 2. Submodule generator bounds, free hulls, and the one-sided `SkewDual` counterexample -/

section SubmoduleBoundsAndFreeHulls

/-- Over a principal left ideal ring `R`, every submodule `B` of a finitely generated left
`R`-module `M` is finitely generated and satisfies
`B.spanFinrank ≤ (⊤ : Submodule R M).spanFinrank`. -/
theorem fg_and_spanFinrank_le_of_isPrincipalIdealRing {R : Type u} {M : Type v}
    [Ring R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (B : Submodule R M) :
    B.FG ∧ B.spanFinrank ≤ (⊤ : Submodule R M).spanFinrank :=
  ⟨IsNoetherian.noetherian B, Submodule.spanFinrank_le_top B⟩

/-- Over a two-sided chain ring `R`, every submodule `B` of a finitely generated free left
`R`-module `M` embeds into a free submodule `H ≤ M` of the same minimal generator rank such that
`(B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank` for every submodule `V ≤ M`. -/
theorem exists_free_hull_spanFinrank {R : Type u} {M : Type v}
    [Ring R] [Ring.IsChainRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (B : Submodule R M) :
    ∃ H : Submodule R M, Module.Free R H ∧ B ≤ H ∧
      H.spanFinrank = B.spanFinrank ∧
      ∀ V : Submodule R M, (B ⊓ V).spanFinrank = (H ⊓ V).spanFinrank :=
  Submodule.exists_free_hull_of_isChainRing B

end SubmoduleBoundsAndFreeHulls

section SkewDualCounterexample

/-- The skew dual number ring `SkewDual K σ` over a field `K` with a ring endomorphism
`σ : K →+* K`, having underlying carrier `K × K` and multiplication
`(a, b) * (c, d) = (a * c, a * d + b * σ c)`. -/
@[ext]
structure SkewDual (K : Type u) [Field K] (σ : K →+* K) where
  /-- First coordinate in `K`. -/
  fst : K
  /-- Second (infinitesimal) coordinate in `K`. -/
  snd : K

namespace SkewDual

section RingStructure

variable {K : Type u} [Field K] {σ : K →+* K}

instance instZero : Zero (SkewDual K σ) := ⟨⟨0, 0⟩⟩
instance instOne : One (SkewDual K σ) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (SkewDual K σ) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (SkewDual K σ) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (SkewDual K σ) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instMul : Mul (SkewDual K σ) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * σ y.fst⟩⟩

@[simp, grind =] theorem zero_fst : (0 : SkewDual K σ).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : SkewDual K σ).snd = 0 := rfl
@[simp, grind =] theorem one_fst : (1 : SkewDual K σ).fst = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : SkewDual K σ).snd = 0 := rfl
@[simp, grind =] theorem add_fst (x y : SkewDual K σ) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd (x y : SkewDual K σ) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem neg_fst (x : SkewDual K σ) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd (x : SkewDual K σ) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem sub_fst (x y : SkewDual K σ) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd (x y : SkewDual K σ) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem mul_fst (x y : SkewDual K σ) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem mul_snd (x y : SkewDual K σ) :
    (x * y).snd = x.fst * y.snd + x.snd * σ y.fst := rfl

instance instAddCommGroup : AddCommGroup (SkewDual K σ) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRing : Ring (SkewDual K σ) where
  __ := instAddCommGroup
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

instance instNontrivial : Nontrivial (SkewDual K σ) :=
  ⟨0, 1, fun h ↦ zero_ne_one (congrArg SkewDual.fst h)⟩

/-- Ring homomorphism projecting `SkewDual K σ` onto its first coordinate in `K`. -/
def fstHom (σ : K →+* K) : SkewDual K σ →+* K where
  toFun := SkewDual.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional expansion of `SkewDual.fstHom`. -/
theorem fstHom_def (σ : K →+* K) :
    fstHom σ =
      { toFun := SkewDual.fst
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =]
theorem fstHom_apply (σ : K →+* K) (x : SkewDual K σ) : fstHom σ x = x.fst := by rfl

/-- For any field `K` and ring endomorphism `σ : K →+* K`, `SkewDual K σ` is a left chain ring
whose only left ideals are `⊥`, `Submodule.span (SkewDual K σ) {⟨0, 1⟩}`, and `⊤`. -/
instance instIsLeftChainRing (σ : K →+* K) : Ring.IsLeftChainRing (SkewDual K σ) := by
  let ε : SkewDual K σ := ⟨0, 1⟩
  have hclass : ∀ I : Ideal (SkewDual K σ),
      I = ⊥ ∨ I = Submodule.span (SkewDual K σ) {ε} ∨ I = ⊤ := fun I ↦ by
    by_cases h1 : ∃ x ∈ I, x.fst ≠ 0
    · obtain ⟨x, hxI, hxf⟩ := h1
      refine Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr ?_))
      let y : SkewDual K σ := ⟨(x.fst)⁻¹, -(x.fst)⁻¹ * x.snd * (σ x.fst)⁻¹⟩
      have hyx : y * x = 1 := by
        ext
        · exact inv_mul_cancel₀ hxf
        · have hσ : σ x.fst ≠ 0 := fun h0 ↦ hxf (σ.injective (h0.trans σ.map_zero.symm))
          dsimp [y]
          rw [mul_assoc (-(x.fst)⁻¹ * x.snd), inv_mul_cancel₀ hσ, mul_one]
          ring
      exact hyx ▸ I.mul_mem_left y hxI
    · have h1' : ∀ x ∈ I, x.fst = 0 := fun x hx ↦ not_ne_iff.mp fun h ↦ h1 ⟨x, hx, h⟩
      by_cases h2 : ∃ x ∈ I, x.snd ≠ 0
      · obtain ⟨x, hxI, hxs⟩ := h2
        refine Or.inr (Or.inl (le_antisymm (fun z hz ↦ ?_) ?_))
        · rw [Submodule.mem_span_singleton]
          refine ⟨⟨z.snd, 0⟩, ?_⟩
          ext <;> simp [smul_eq_mul, h1' z hz, ε]
        · rw [Submodule.span_singleton_le_iff_mem]
          have hε : (⟨(x.snd)⁻¹, 0⟩ : SkewDual K σ) * x = ε := by
            ext <;> simp [ε, h1' x hxI, inv_mul_cancel₀ hxs]
          exact hε ▸ I.mul_mem_left ⟨(x.snd)⁻¹, 0⟩ hxI
      · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_)
        ext
        · exact h1' x hx
        · exact not_ne_iff.mp fun h ↦ h2 ⟨x, hx, h⟩
  refine ⟨({⊥, Submodule.span (SkewDual K σ) {ε}, ⊤} : Set (Ideal (SkewDual K σ))).toFinite.subset
    fun I _ ↦ ?_, fun I₁ I₂ _ _ ↦ ?_⟩
  · rcases hclass I with rfl | rfl | rfl <;> simp
  · rcases hclass I₁ with rfl | rfl | rfl
    · exact Or.inl bot_le
    · rcases hclass I₂ with rfl | rfl | rfl
      · exact Or.inr bot_le
      · exact Or.inl le_rfl
      · exact Or.inl le_top
    · exact Or.inr le_top

/-- Over `SkewDual K σ`, the finite free module `Fin n → SkewDual K σ` has top-submodule
`spanFinrank` equal to `n`. -/
theorem spanFinrank_fin_pi_top (σ : K →+* K) (n : ℕ) :
    (⊤ : Submodule (SkewDual K σ) (Fin n → SkewDual K σ)).spanFinrank = n := by
  classical
  have hle : (⊤ : Submodule (SkewDual K σ) (Fin n → SkewDual K σ)).spanFinrank ≤ n := by
    have h1 : (⊤ : Submodule (SkewDual K σ) (SkewDual K σ)).spanFinrank ≤ 1 := by
      simpa using Submodule.spanFinrank_le_card_of_span_eq (S := {(1 : SkewDual K σ)})
        (by simp [Ideal.span_singleton_one])
    calc (⊤ : Submodule (SkewDual K σ) (Fin n → SkewDual K σ)).spanFinrank
        ≤ Fintype.card (Fin n) *
            (⊤ : Submodule (SkewDual K σ) (SkewDual K σ)).spanFinrank :=
          Submodule.spanFinrank_pi_top_le
      _ ≤ n * 1 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left n h1
      _ = n := Nat.mul_one n
  obtain ⟨S, hScard, hSspan⟩ :=
    (Module.Finite.fg_top (R := SkewDual K σ)
      (M := Fin n → SkewDual K σ)).exists_span_finset_card_eq_spanFinrank
  have : RingHomSurjective (fstHom σ) := ⟨fun c ↦ ⟨⟨c, 0⟩, rfl⟩⟩
  let π : (Fin n → SkewDual K σ) →ₛₗ[fstHom σ] (Fin n → K) :=
    { toFun := fun v i ↦ (v i).fst
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_surj : Function.Surjective π := fun u ↦ ⟨fun i ↦ ⟨u i, 0⟩, rfl⟩
  let T : Finset (Fin n → K) := S.image π
  have hTspan : Submodule.span K (T : Set (Fin n → K)) = ⊤ := by
    rw [Finset.coe_image, ← Submodule.map_span, hSspan, Submodule.map_top,
      LinearMap.range_eq_top.mpr hπ_surj]
  have hge : n ≤ S.card := by
    calc n = (⊤ : Submodule K (Fin n → K)).spanFinrank :=
          (Submodule.spanFinrank_fin_pi_of_isChainRing n).symm
      _ ≤ T.card := Submodule.spanFinrank_le_card_of_span_eq hTspan
      _ ≤ S.card := Finset.card_image_le
  exact le_antisymm hle (hScard ▸ hge)

/-- Whenever `σ : K →+* K` is not surjective (`t ∉ Set.range σ`), the cyclic submodule
`B = Submodule.span (SkewDual K σ) {![⟨0, 1⟩, ⟨0, t⟩]}` of `Fin 2 → SkewDual K σ` has
`B.spanFinrank = 1`, yet admits no free super-submodule `H` with `H.spanFinrank = 1`. -/
theorem not_exists_free_hull_of_not_mem_range (σ : K →+* K) {t : K}
    (ht : t ∉ Set.range σ) :
    (Submodule.span (SkewDual K σ)
        {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]}).spanFinrank = 1 ∧
      ¬ ∃ H : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ),
        Module.Free (SkewDual K σ) H ∧
        Submodule.span (SkewDual K σ)
          {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]} ≤ H ∧
        H.spanFinrank = 1 := by
  classical
  let b₀ : Fin 2 → SkewDual K σ := ![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]
  let B : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ) :=
    Submodule.span (SkewDual K σ) {b₀}
  have hb₀_ne : b₀ ≠ 0 := fun h ↦ one_ne_zero (α := K) (congrArg SkewDual.snd (congr_fun h 0))
  have hB1 : B.spanFinrank = 1 := by
    have hle : B.spanFinrank ≤ 1 := by
      simpa using Submodule.spanFinrank_le_card_of_span_eq (S := {b₀}) (p := B) (by simp [B])
    have hne : B.spanFinrank ≠ 0 := by
      rw [ne_eq, Submodule.spanFinrank_eq_zero_iff_eq_bot (Submodule.fg_span_singleton b₀),
        Submodule.eq_bot_iff]
      exact fun hbot ↦ hb₀_ne (hbot b₀ (Submodule.mem_span_singleton_self b₀))
    omega
  refine ⟨hB1, ?_⟩
  rintro ⟨H, _, hBH, hH1⟩
  have hH_fg : H.FG := IsNoetherian.noetherian H
  obtain ⟨S, hScard, hSspan⟩ := hH_fg.exists_span_finset_card_eq_spanFinrank
  rw [hH1, Finset.card_eq_one] at hScard
  obtain ⟨w, rfl⟩ := hScard
  rw [Finset.coe_singleton] at hSspan
  have hgen : ∀ y ∈ H, ∃ r : SkewDual K σ, r • w = y := fun y hy ↦
    Submodule.mem_span_singleton.mp (hSspan.symm ▸ hy)
  obtain ⟨r, hr⟩ := hgen b₀ (hBH (Submodule.mem_span_singleton_self b₀))
  have hr0 := congr_fun hr 0
  have hr1 := congr_fun hr 1
  have hrf0 : r.fst * (w 0).fst = 0 := congrArg SkewDual.fst hr0
  have hrf1 : r.fst * (w 1).fst = 0 := congrArg SkewDual.fst hr1
  have hrs0 : r.fst * (w 0).snd + r.snd * σ (w 0).fst = 1 := congrArg SkewDual.snd hr0
  have hrs1 : r.fst * (w 1).snd + r.snd * σ (w 1).fst = t := congrArg SkewDual.snd hr1
  have hwf : (w 0).fst = 0 ∧ (w 1).fst = 0 := by
    by_cases hrf : r.fst = 0
    · exfalso
      rw [hrf, zero_mul, zero_add] at hrs0 hrs1
      have hσ0 : σ (w 0).fst ≠ 0 := right_ne_zero_of_mul (hrs0.symm ▸ one_ne_zero)
      refine ht ⟨(w 0).fst⁻¹ * (w 1).fst, ?_⟩
      rw [map_mul, map_inv₀]
      calc (σ (w 0).fst)⁻¹ * σ (w 1).fst
          = (r.snd * σ (w 0).fst) * (σ (w 0).fst)⁻¹ * σ (w 1).fst := by rw [hrs0, one_mul]
        _ = r.snd * σ (w 1).fst := by rw [mul_assoc r.snd, mul_inv_cancel₀ hσ0, mul_one]
        _ = t := hrs1
    · exact ⟨(mul_eq_zero.mp hrf0).resolve_left hrf, (mul_eq_zero.mp hrf1).resolve_left hrf⟩
  let ε : SkewDual K σ := ⟨0, 1⟩
  have h0 : ∀ (c z : SkewDual K σ), c.fst = 0 → z.fst = 0 → c * z = 0 := fun c z hc hz ↦ by
    ext <;> simp [hc, hz]
  have hεy : ∀ y : H, ε • y = 0 := fun y ↦ by
    obtain ⟨s, hs⟩ := hgen y.1 y.2
    refine Subtype.ext ?_
    change ε • y.1 = 0
    rw [← hs, ← mul_smul]
    exact funext fun i ↦
      Fin.cases (h0 (ε * s) (w 0) (by simp [ε]) hwf.1)
        (fun j ↦ Fin.cases (h0 (ε * s) (w 1) (by simp [ε]) hwf.2) (fun k ↦ Fin.elim0 k) j) i
  have : Nontrivial H :=
    ⟨⟨0, H.zero_mem⟩, ⟨b₀, hBH (Submodule.mem_span_singleton_self b₀)⟩,
      fun h ↦ hb₀_ne (Subtype.ext_iff.mp h).symm⟩
  let b := Module.Free.chooseBasis (SkewDual K σ) H
  obtain ⟨i⟩ := (b.index_nonempty : Nonempty (Module.Free.ChooseBasisIndex (SkewDual K σ) H))
  have hbi := congrArg (fun y : H ↦ (b.repr y i).snd) (hεy (b i))
  simp [Module.Basis.repr_self, Finsupp.single_eq_same, ε] at hbi

/-- Whenever `σ : K →+* K` is not surjective, `SkewDual K σ` is not a two-sided chain ring. -/
theorem not_isChainRing_of_not_mem_range (σ : K →+* K) {t : K} (ht : t ∉ Set.range σ) :
    ¬ Ring.IsChainRing (SkewDual K σ) := fun h ↦ by
  obtain ⟨hB1, hno⟩ := not_exists_free_hull_of_not_mem_range σ ht
  obtain ⟨H, hHfree, hBH, hHrank, _⟩ :=
    @Submodule.exists_free_hull_of_isChainRing (SkewDual K σ) _ h (Fin 2 → SkewDual K σ) _ _ _ _
      (Submodule.span (SkewDual K σ)
        {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]})
  exact hno ⟨H, hHfree, hBH, hHrank.trans hB1⟩

/-- Whenever `σ : K →+* K` is not surjective, `SkewDual K σ` is not a right chain ring. -/
theorem not_isRightChainRing_of_not_mem_range (σ : K →+* K) {t : K} (ht : t ∉ Set.range σ) :
    ¬ Ring.IsRightChainRing (SkewDual K σ) := fun h ↦
  not_isChainRing_of_not_mem_range σ ht (Ring.isChainRing_iff.mpr ⟨inferInstance, h⟩)

/-- Whenever `t ∉ Set.range σ`, the cyclic submodule
`B = Submodule.span (SkewDual K σ) {![⟨0, 1⟩, ⟨0, t⟩]}` intersects every free submodule
`V : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ)` of `spanFinrank ≤ 1` trivially
(`B ⊓ V = ⊥`). -/
theorem inf_eq_bot_of_free_rank_one (σ : K →+* K) {t : K} (ht : t ∉ Set.range σ)
    (V : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ))
    [Module.Free (SkewDual K σ) V] (hV : V.spanFinrank ≤ 1) :
    Submodule.span (SkewDual K σ)
      {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]} ⊓ V = ⊥ := by
  let b₀ : Fin 2 → SkewDual K σ := ![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]
  let B : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ) :=
    Submodule.span (SkewDual K σ) {b₀}
  refine (Submodule.eq_bot_iff (B ⊓ V)).mpr fun x ⟨hxB, hxV⟩ ↦ ?_
  by_contra hx0
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxB
  have haf : a.fst ≠ 0 := fun h0 ↦ hx0 (funext fun i ↦
    Fin.cases (by ext <;> simp [b₀, Pi.smul_apply, smul_eq_mul, h0])
      (fun j ↦ Fin.cases (by ext <;> simp [b₀, Pi.smul_apply, smul_eq_mul, h0])
        (fun k ↦ Fin.elim0 k) j) i)
  have hb₀_eq : (⟨(a.fst)⁻¹, 0⟩ : SkewDual K σ) • (a • b₀) = b₀ := funext fun i ↦
    Fin.cases (by ext <;> simp [b₀, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ haf])
      (fun j ↦ Fin.cases
        (by ext <;> simp [b₀, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ haf])
        (fun k ↦ Fin.elim0 k) j) i
  have hb₀V : b₀ ∈ V := hb₀_eq ▸ V.smul_mem ⟨(a.fst)⁻¹, 0⟩ hxV
  have hBV : B ≤ V := (Submodule.span_singleton_le_iff_mem b₀ V).mpr hb₀V
  obtain ⟨hB1, hno⟩ := not_exists_free_hull_of_not_mem_range σ ht
  have hV_ge : 1 ≤ V.spanFinrank := hB1 ▸ Submodule.spanFinrank_mono hBV
  exact hno ⟨V, inferInstance, hBV, le_antisymm hV hV_ge⟩

/-- Under `t ∉ Set.range σ`, the intersection of
`Submodule.span (SkewDual K σ) {![⟨0, 1⟩, ⟨0, t⟩]}` with any free submodule `V` of
`spanFinrank ≤ 1` has `spanFinrank = 0`. -/
theorem spanFinrank_inf_eq_zero_of_free_rank_one (σ : K →+* K) {t : K}
    (ht : t ∉ Set.range σ)
    (V : Submodule (SkewDual K σ) (Fin 2 → SkewDual K σ))
    [Module.Free (SkewDual K σ) V] (hV : V.spanFinrank ≤ 1) :
    (Submodule.span (SkewDual K σ)
      {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]} ⊓ V).spanFinrank = 0 := by
  rw [inf_eq_bot_of_free_rank_one σ ht V hV, Submodule.spanFinrank_bot]

end RingStructure

/-- Packaging of `not_exists_free_hull_of_not_mem_range` as an existential witness over any field
`K` with a non-surjective endomorphism `σ : K →+* K`. -/
theorem exists_not_exists_free_hull {K : Type u} [Field K] (σ : K →+* K) {t : K}
    (ht : t ∉ Set.range σ) :
    ∃ (R : Type u) (_ : Ring R), Ring.IsLeftChainRing R ∧
      ∃ (B : Submodule R (Fin 2 → R)),
        B.spanFinrank = 1 ∧
        ¬ ∃ H : Submodule R (Fin 2 → R), Module.Free R H ∧ B ≤ H ∧ H.spanFinrank = 1 :=
  ⟨SkewDual K σ, inferInstance, inferInstance,
    Submodule.span (SkewDual K σ) {![(⟨0, 1⟩ : SkewDual K σ), (⟨0, t⟩ : SkewDual K σ)]},
    not_exists_free_hull_of_not_mem_range σ ht⟩

end SkewDual

/-- Rational function field in countably many variables over `ℚ`, serving as the base field for
the concrete one-sided left chain ring counterexample. -/
abbrev SkewFieldCounterexample : Type := FractionRing (MvPolynomial ℕ ℚ)

private theorem rename_succ_injective :
    Function.Injective ((MvPolynomial.rename Nat.succ).toRingHom :
      MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ) := by
  let π₀ : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ :=
    (MvPolynomial.aeval (fun n : ℕ ↦ Nat.casesOn n 0 MvPolynomial.X)).toRingHom
  refine Function.LeftInverse.injective (g := π₀) fun p ↦ ?_
  change (MvPolynomial.aeval _) (MvPolynomial.rename Nat.succ p) = p
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply p

/-- Non-surjective ring endomorphism of `SkewFieldCounterexample` induced by shifting variables
`X n ↦ X (n + 1)`. -/
noncomputable def skewEndo : SkewFieldCounterexample →+* SkewFieldCounterexample :=
  IsFractionRing.map (K := SkewFieldCounterexample) (L := SkewFieldCounterexample)
    rename_succ_injective

/-- Action of `skewEndo` on polynomial elements embedded in `SkewFieldCounterexample`. -/
@[simp, grind =]
theorem skewEndo_algebraMap (p : MvPolynomial ℕ ℚ) :
    skewEndo (algebraMap (MvPolynomial ℕ ℚ) SkewFieldCounterexample p) =
      algebraMap (MvPolynomial ℕ ℚ) SkewFieldCounterexample (MvPolynomial.rename Nat.succ p) :=
  IsLocalization.map_eq
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ rename_succ_injective) p

/-- Element `X 0` in `SkewFieldCounterexample` outside the range of `skewEndo`. -/
noncomputable def skewElem : SkewFieldCounterexample :=
  algebraMap (MvPolynomial ℕ ℚ) SkewFieldCounterexample (MvPolynomial.X 0)

/-- Definitional expansion of `skewElem`. -/
theorem skewElem_def :
    skewElem = algebraMap (MvPolynomial ℕ ℚ) SkewFieldCounterexample (MvPolynomial.X 0) := by
  rfl

/-- The element `skewElem` does not lie in `Set.range skewEndo`. -/
theorem skewElem_not_mem_range_skewEndo : skewElem ∉ Set.range skewEndo := by
  let A := MvPolynomial ℕ ℚ
  let f : A →+* A := (MvPolynomial.rename Nat.succ).toRingHom
  let π₀ : A →+* A := (MvPolynomial.aeval (fun n : ℕ ↦ Nat.casesOn n 0 MvPolynomial.X)).toRingHom
  let π₁ : A →+* A := (MvPolynomial.aeval (fun n : ℕ ↦ Nat.casesOn n 1 MvPolynomial.X)).toRingHom
  have hπ₀f : ∀ p : A, π₀ (f p) = p := fun p ↦ by
    change (MvPolynomial.aeval _) (MvPolynomial.rename Nat.succ p) = p
    rw [MvPolynomial.aeval_rename]; exact MvPolynomial.aeval_X_left_apply p
  have hπ₁f : ∀ p : A, π₁ (f p) = p := fun p ↦ by
    change (MvPolynomial.aeval _) (MvPolynomial.rename Nat.succ p) = p
    rw [MvPolynomial.aeval_rename]; exact MvPolynomial.aeval_X_left_apply p
  rintro ⟨z, hz⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) z
  have hσ := congrArg skewEndo hab
  rw [map_mul, hz, skewElem_def, skewEndo_algebraMap, skewEndo_algebraMap, ← map_mul] at hσ
  have hEq : MvPolynomial.X 0 * f b.1 = f a :=
    IsFractionRing.injective A SkewFieldCounterexample hσ
  have ha0 : a = 0 := by
    have h0 := congrArg π₀ hEq
    rw [map_mul, hπ₀f, hπ₀f] at h0
    have hX0 : π₀ (MvPolynomial.X 0) = 0 := MvPolynomial.aeval_X _ 0
    simpa [hX0] using h0.symm
  have hb0 : b.1 = 0 := by
    have h1 := congrArg π₁ hEq
    rw [map_mul, hπ₁f, hπ₁f, ha0] at h1
    have hX1 : π₁ (MvPolynomial.X 0) = 1 := MvPolynomial.aeval_X _ 0
    simp [hX1] at h1
  exact mem_nonZeroDivisors_iff_ne_zero.mp b.2 hb0

/-- Explicit one-sided left chain ring counterexample: there exists a left chain ring `R` and a
submodule `B` of the free left `R`-module `Fin 2 → R` with `B.spanFinrank = 1` that admits no
free super-submodule `H ≤ Fin 2 → R` of `H.spanFinrank = 1`. -/
theorem exists_leftChainRing_not_exists_free_hull :
    ∃ (R : Type) (_ : Ring R), Ring.IsLeftChainRing R ∧
      ∃ (B : Submodule R (Fin 2 → R)),
        B.spanFinrank = 1 ∧
        ¬ ∃ H : Submodule R (Fin 2 → R), Module.Free R H ∧ B ≤ H ∧ H.spanFinrank = 1 :=
  SkewDual.exists_not_exists_free_hull skewEndo skewElem_not_mem_range_skewEndo

end SkewDualCounterexample

/-! ### 3. Nondegenerate `(R, R)`-bilinear pairings and duality -/

section QuasiFrobeniusDuality

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [Ring.IsQuasiFrobenius R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

/-- Over a quasi-Frobenius ring, double-orthogonal closure `${}^\perp(A^\perp) = A` holds for
every left submodule `A : Submodule R M` under a nondegenerate pairing between finite-length
modules. -/
theorem leftOrthogonal_rightOrthogonal_eq (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    Ring.leftOrthogonal hf.isBilinearPairing
      (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) : Set N) = A :=
  Ring.leftOrthogonal_rightOrthogonal hf hM hN A

/-- Over a quasi-Frobenius ring, double-orthogonal closure `$({}^\perp B)^\perp = B` holds for
every right submodule `B : Submodule Rᵐᵒᵖ N` under a nondegenerate pairing between finite-length
modules. -/
theorem rightOrthogonal_leftOrthogonal_eq (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : Submodule Rᵐᵒᵖ N) :
    Ring.rightOrthogonal hf.isBilinearPairing
      (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N) : Set M) = B :=
  Ring.rightOrthogonal_leftOrthogonal hf hM hN B

/-- Over a quasi-Frobenius ring, the composition length of the right orthogonal complement
`A^\perp` equals `(Module.length R M).toNat - (Module.length R A).toNat`. -/
theorem toNat_length_rightOrthogonal_eq (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    (Module.length Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M))).toNat =
      (Module.length R M).toNat - (Module.length R A).toNat :=
  Ring.toNat_length_rightOrthogonal hf hM hN A

/-- Over a quasi-Frobenius ring, the composition length of the left orthogonal complement
`${}^\perp B` equals `(Module.length Rᵐᵒᵖ N).toNat - (Module.length Rᵐᵒᵖ B).toNat`. -/
theorem toNat_length_leftOrthogonal_eq (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : Submodule Rᵐᵒᵖ N) :
    (Module.length R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N))).toNat =
      (Module.length Rᵐᵒᵖ N).toNat - (Module.length Rᵐᵒᵖ B).toNat :=
  Ring.toNat_length_leftOrthogonal hf hM hN B

/-- Over a quasi-Frobenius ring, signed intersection composition-length balance holds:
`len_R(A ∩ ^⊥ B) - len_{R^op}(A^⊥ ∩ B) = len_R(A) - len_{R^op}(B)`. -/
theorem toNat_length_inf_leftOrthogonal_sub_eq (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N)
    (A : Submodule R M) (B : Submodule Rᵐᵒᵖ N) :
    ((Module.length R ↥(A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N))).toNat : ℤ) -
        ((Module.length Rᵐᵒᵖ
          ↥(Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B)).toNat : ℤ) =
      ((Module.length R A).toNat : ℤ) - ((Module.length Rᵐᵒᵖ B).toNat : ℤ) :=
  Ring.toNat_length_inf_leftOrthogonal_sub hf hM hN A B

/-- Combined orthogonal duality package for finite-length modules over a quasi-Frobenius ring:
double-orthogonal closure on both sides, right-orthogonal composition length, and signed
intersection length balance. -/
theorem quasiFrobenius_orthogonal_duality (hf : Ring.IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N)
    (A : Submodule R M) (B : Submodule Rᵐᵒᵖ N) :
    Ring.leftOrthogonal hf.isBilinearPairing
        (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) : Set N) = A ∧
      Ring.rightOrthogonal hf.isBilinearPairing
        (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N) : Set M) = B ∧
      (Module.length Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M))).toNat =
        (Module.length R M).toNat - (Module.length R A).toNat ∧
      ((Module.length R
          ↥(A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N))).toNat : ℤ) -
        ((Module.length Rᵐᵒᵖ
          ↥(Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B)).toNat : ℤ) =
        ((Module.length R A).toNat : ℤ) - ((Module.length Rᵐᵒᵖ B).toNat : ℤ) :=
  ⟨Ring.leftOrthogonal_rightOrthogonal hf hM hN A,
    Ring.rightOrthogonal_leftOrthogonal hf hM hN B,
    Ring.toNat_length_rightOrthogonal hf hM hN A,
    Ring.toNat_length_inf_leftOrthogonal_sub hf hM hN A B⟩

end QuasiFrobeniusDuality

section ChainRingDuality

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [Ring.IsChainRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N]
  {f : M → N → R}

private theorem moduleFree_of_subsingleton {S : Type*} {X : Type*} [Ring S]
    [AddCommGroup X] [Module S X] [Subsingleton X] : Module.Free S X := by
  let e : X ≃ₗ[S] (Fin 0 → S) :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun x ↦ Subsingleton.elim _ x
      right_inv := fun y ↦ Subsingleton.elim _ y }
  exact Module.Free.of_equiv e.symm

/-- Over a two-sided chain ring `R`, under a nondegenerate `(R, R)`-bilinear pairing between a
finitely generated left `R`-module `M` and a finitely generated free right `R`-module `N`, the
right orthogonal complement `A^\perp` of any free submodule `A ≤ M` is a free right `R`-module. -/
theorem moduleFree_rightOrthogonal [Module.Free Rᵐᵒᵖ N] (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R M) [Module.Free R A] :
    Module.Free Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) := by
  by_cases hnt : Nontrivial R
  · have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hBaerA : Module.Baer R A :=
      (Ring.IsQuasiFrobenius.moduleProjective_iff_moduleBaer (R := R) A).mp inferInstance
    obtain ⟨πA, hπA'⟩ := hBaerA.extension_property A.subtype A.injective_subtype LinearMap.id
    let p : N →ₗ[Rᵐᵒᵖ] (A →ₗ[R] R) :=
      (A.subtype.lcomp Rᵐᵒᵖ R) ∘ₗ hf.isBilinearPairing.toLeftDual
    let eN : N ≃ₗ[Rᵐᵒᵖ] (M →ₗ[R] R) :=
      LinearEquiv.ofBijective hf.isBilinearPairing.toLeftDual
        (hf.toLeftDual_bijective hM_len hN_len)
    let σA : (A →ₗ[R] R) →ₗ[Rᵐᵒᵖ] N := eN.symm.toLinearMap ∘ₗ (πA.lcomp Rᵐᵒᵖ R)
    have hpσ : ∀ φ : A →ₗ[R] R, p (σA φ) = φ := fun φ ↦ by
      have he : hf.isBilinearPairing.toLeftDual (eN.symm (φ ∘ₗ πA)) = φ ∘ₗ πA :=
        eN.apply_symm_apply (φ ∘ₗ πA)
      change (hf.isBilinearPairing.toLeftDual (eN.symm (φ ∘ₗ πA))) ∘ₗ A.subtype = φ
      rw [he, LinearMap.comp_assoc, hπA', LinearMap.comp_id]
    have hker : ∀ y : N, y - σA (p y) ∈ Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) :=
      fun y ↦ (Ring.mem_rightOrthogonal hf.isBilinearPairing).mpr fun x hx ↦ by
        have hpy : p (y - σA (p y)) ⟨x, hx⟩ = 0 := by simp [map_sub, hpσ]
        rw [hf.isBilinearPairing.sub_right]
        simpa [p] using hpy
    let q : N →ₗ[Rᵐᵒᵖ] Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) :=
      { toFun := fun y ↦ ⟨y - σA (p y), hker y⟩
        map_add' := fun y₁ y₂ ↦ by ext; simp [sub_add_sub_comm]
        map_smul' := fun r y ↦ by ext; simp [smul_sub] }
    have hq_split :
        q ∘ₗ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)).subtype = LinearMap.id := by
      ext y
      have hpy0 : p y.1 = 0 := LinearMap.ext fun a ↦ by
        simpa [p] using (Ring.mem_rightOrthogonal hf.isBilinearPairing).mp y.2 a.1 a.2
      simp [q, hpy0]
    have : Module.Projective Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) :=
      Module.Projective.of_split
        (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)).subtype q hq_split
    have hAd_len : IsFiniteLength Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨r, ⟨e⟩⟩ :=
      Module.exists_fin_pi_linearEquiv_of_projective (R := Rᵐᵒᵖ)
        (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) hAd_len
    exact Module.Free.of_equiv e.symm
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) :=
      Module.subsingleton Rᵐᵒᵖ _
    exact moduleFree_of_subsingleton

/-- Over a two-sided chain ring `R`, under a nondegenerate `(R, R)`-bilinear pairing between a
finitely generated free left `R`-module `M` and a finitely generated right `R`-module `N`, the
left orthogonal complement `${}^\perp B` of any free submodule `B ≤ N` is a free left `R`-module.
-/
theorem moduleFree_leftOrthogonal [Module.Free R M] (hf : Ring.IsNondegeneratePairing R f)
    (B : Submodule Rᵐᵒᵖ N) [Module.Free Rᵐᵒᵖ B] :
    Module.Free R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) := by
  by_cases hnt : Nontrivial R
  · have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hBaerB : Module.Baer Rᵐᵒᵖ B :=
      (Ring.IsQuasiFrobenius.moduleProjective_op_iff_moduleBaer (R := R) B).mp inferInstance
    obtain ⟨πB, hπB'⟩ := hBaerB.extension_property B.subtype B.injective_subtype LinearMap.id
    let p : M →ₗ[R] (B →ₗ[Rᵐᵒᵖ] R) :=
      (B.subtype.lcomp R R) ∘ₗ hf.isBilinearPairing.toRightDual
    let eM : M ≃ₗ[R] (N →ₗ[Rᵐᵒᵖ] R) :=
      LinearEquiv.ofBijective hf.isBilinearPairing.toRightDual
        (hf.toRightDual_bijective hM_len hN_len)
    let σB : (B →ₗ[Rᵐᵒᵖ] R) →ₗ[R] M := eM.symm.toLinearMap ∘ₗ (πB.lcomp R R)
    have hpσ : ∀ φ : B →ₗ[Rᵐᵒᵖ] R, p (σB φ) = φ := fun φ ↦ by
      have he : hf.isBilinearPairing.toRightDual (eM.symm (φ ∘ₗ πB)) = φ ∘ₗ πB :=
        eM.apply_symm_apply (φ ∘ₗ πB)
      change (hf.isBilinearPairing.toRightDual (eM.symm (φ ∘ₗ πB))) ∘ₗ B.subtype = φ
      rw [he, LinearMap.comp_assoc, hπB', LinearMap.comp_id]
    have hker : ∀ x : M, x - σB (p x) ∈ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N) :=
      fun x ↦ (Ring.mem_leftOrthogonal hf.isBilinearPairing).mpr fun y hy ↦ by
        have hpx : p (x - σB (p x)) ⟨y, hy⟩ = 0 := by simp [map_sub, hpσ]
        rw [hf.isBilinearPairing.sub_left]
        simpa [p] using hpx
    let q : M →ₗ[R] Ring.leftOrthogonal hf.isBilinearPairing (B : Set N) :=
      { toFun := fun x ↦ ⟨x - σB (p x), hker x⟩
        map_add' := fun x₁ x₂ ↦ by ext; simp [sub_add_sub_comm]
        map_smul' := fun r x ↦ by ext; simp [smul_sub] }
    have hq_split :
        q ∘ₗ (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).subtype = LinearMap.id := by
      ext x
      have hpx0 : p x.1 = 0 := LinearMap.ext fun b ↦ by
        simpa [p] using (Ring.mem_leftOrthogonal hf.isBilinearPairing).mp x.2 b.1 b.2
      simp [q, hpx0]
    have : Module.Projective R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) :=
      Module.Projective.of_split
        (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).subtype q hq_split
    have hBd_len : IsFiniteLength R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨r, ⟨e⟩⟩ :=
      Module.exists_fin_pi_linearEquiv_of_projective (R := R)
        (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) hBd_len
    exact Module.Free.of_equiv e.symm
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) :=
      Module.subsingleton R _
    exact moduleFree_of_subsingleton

variable [Module.Free R M] [Module.Free Rᵐᵒᵖ N]

private theorem toNat_length_op_self_eq :
    (Module.length Rᵐᵒᵖ Rᵐᵒᵖ).toNat = (Module.length R R).toNat := by
  rw [(MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.length_eq,
    ← Module.toNat_length_self_eq_toNat_length_op_self R]

/-- Under a nondegenerate `(R, R)`-bilinear pairing between finitely generated free modules `M`
and `N` over a two-sided chain ring `R`, the minimal generator ranks of `M` and `N` coincide. -/
theorem spanFinrank_top_eq_of_isNondegeneratePairing (hf : Ring.IsNondegeneratePairing R f) :
    (⊤ : Submodule R M).spanFinrank = (⊤ : Submodule Rᵐᵒᵖ N).spanFinrank := by
  by_cases hnt : Nontrivial R
  · have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hlenR : 0 < (Module.length R R).toNat :=
      ENat.toNat_pos (ne_of_gt Module.length_pos) Module.length_ne_top
    have hM_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective M hM_len).1
    have hN_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective (R := Rᵐᵒᵖ) N hN_len).1
    have hMN := hf.toNat_length_eq hM_len hN_len
    rw [hM_eq, hN_eq, toNat_length_op_self_eq] at hMN
    exact Nat.eq_of_mul_eq_mul_right hlenR hMN
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton Rᵐᵒᵖ N
    simp [Submodule.spanFinrank_subsingleton]

/-- Over a two-sided chain ring `R`, under a nondegenerate `(R, R)`-bilinear pairing between
finitely generated free modules `M` and `N`, the minimal generator rank of `A^\perp` for any free
submodule `A ≤ M` equals `(⊤ : Submodule R M).spanFinrank - A.spanFinrank`. -/
theorem spanFinrank_rightOrthogonal (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R M) [Module.Free R A] :
    (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)).spanFinrank =
      (⊤ : Submodule R M).spanFinrank - A.spanFinrank := by
  by_cases hnt : Nontrivial R
  · have : Module.Free Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) :=
      moduleFree_rightOrthogonal hf A
    have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hA_len : IsFiniteLength R A :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hAd_len : IsFiniteLength Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hlenR : 0 < (Module.length R R).toNat :=
      ENat.toNat_pos (ne_of_gt Module.length_pos) Module.length_ne_top
    have hM_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective M hM_len).1
    have hA_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective A hA_len).1
    have hAd_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective (R := Rᵐᵒᵖ)
      (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) hAd_len).1
    rw [Submodule.spanFinrank_top] at hA_eq hAd_eq
    have hdual := Ring.toNat_length_rightOrthogonal hf hM_len hN_len A
    rw [hAd_eq, toNat_length_op_self_eq, hM_eq, hA_eq, ← Nat.sub_mul] at hdual
    exact Nat.eq_of_mul_eq_mul_right hlenR hdual
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton Rᵐᵒᵖ N
    simp [Submodule.spanFinrank_subsingleton]

/-- Over a two-sided chain ring `R`, under a nondegenerate `(R, R)`-bilinear pairing between
finitely generated free modules `M` and `N`, the minimal generator rank of `${}^\perp B` for any
free submodule `B ≤ N` equals `(⊤ : Submodule Rᵐᵒᵖ N).spanFinrank - B.spanFinrank`. -/
theorem spanFinrank_leftOrthogonal (hf : Ring.IsNondegeneratePairing R f)
    (B : Submodule Rᵐᵒᵖ N) [Module.Free Rᵐᵒᵖ B] :
    (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).spanFinrank =
      (⊤ : Submodule Rᵐᵒᵖ N).spanFinrank - B.spanFinrank := by
  by_cases hnt : Nontrivial R
  · have : Module.Free R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) :=
      moduleFree_leftOrthogonal hf B
    have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hB_len : IsFiniteLength Rᵐᵒᵖ B :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hBd_len : IsFiniteLength R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hlenR : 0 < (Module.length R R).toNat :=
      ENat.toNat_pos (ne_of_gt Module.length_pos) Module.length_ne_top
    have hN_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective (R := Rᵐᵒᵖ) N hN_len).1
    have hB_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective (R := Rᵐᵒᵖ) B hB_len).1
    have hBd_eq := (Module.toNat_length_eq_spanFinrank_mul_of_projective
      (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) hBd_len).1
    rw [Submodule.spanFinrank_top] at hB_eq hBd_eq
    have hdual := Ring.toNat_length_leftOrthogonal hf hM_len hN_len B
    rw [hBd_eq, hN_eq, hB_eq, toNat_length_op_self_eq, ← Nat.sub_mul] at hdual
    exact Nat.eq_of_mul_eq_mul_right hlenR hdual
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton Rᵐᵒᵖ N
    simp [Submodule.spanFinrank_subsingleton]

private theorem toNat_length_eq_of_addEquiv_smul {S : Type*} {U V : Type*} [Ring S]
    [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    (g : U ≃+ V)
    (h₁ : ∀ (r : S) (u : U), ∃ r' : S, g (r • u) = r' • g u)
    (h₂ : ∀ (r : S) (v : V), ∃ r' : S, g.symm (r • v) = r' • g.symm v) :
    (Module.length S U).toNat = (Module.length S V).toNat := by
  let e : Submodule S U ≃o Submodule S V :=
    { toFun := fun P ↦
        { carrier := g '' (P : Set U)
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, P.add_mem ha hb, map_add g a b⟩
          zero_mem' := ⟨0, P.zero_mem, map_zero g⟩
          smul_mem' := by
            rintro r _ ⟨a, ha, rfl⟩
            obtain ⟨r', hr'⟩ := h₂ r (g a)
            refine ⟨r' • a, P.smul_mem r' ha, ?_⟩
            simpa using (congrArg g hr').symm }
      invFun := fun Q ↦
        { carrier := g.symm '' (Q : Set V)
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, Q.add_mem ha hb, map_add g.symm a b⟩
          zero_mem' := ⟨0, Q.zero_mem, map_zero g.symm⟩
          smul_mem' := by
            rintro r _ ⟨a, ha, rfl⟩
            obtain ⟨r', hr'⟩ := h₁ r (g.symm a)
            refine ⟨r' • a, Q.smul_mem r' ha, ?_⟩
            simpa using (congrArg g.symm hr').symm }
      left_inv := fun P ↦ SetLike.ext fun x ↦ by
        change x ∈ g.symm '' (g '' (P : Set U)) ↔ x ∈ P; simp
      right_inv := fun Q ↦ SetLike.ext fun x ↦ by
        change x ∈ g '' (g.symm '' (Q : Set V)) ↔ x ∈ Q; simp
      map_rel_iff' := fun {P₁ P₂} ↦ Set.image_subset_image_iff g.injective }
  have hlen : Module.length S U = Module.length S V :=
    WithBot.coe_injective (by rw [Module.coe_length, Module.coe_length,
      Order.krullDim_eq_of_orderIso e])
  exact congrArg ENat.toNat hlen

private theorem jacobson_smul_socle_eq_zero {S : Type*} [Ring S]
    {D : Type*} [AddCommGroup D] [Module S D] {x : D} (hx : x ∈ TauCeti.socle S D)
    {r : S} (hr : r ∈ Ring.jacobson S) : r • x = 0 := by
  let A : Submodule S D :=
    { carrier := {z : D | ∀ s ∈ Ring.jacobson S, s • z = 0}
      add_mem' := fun ha hb s hs ↦ by rw [smul_add, ha s hs, hb s hs, add_zero]
      zero_mem' := fun s _ ↦ smul_zero s
      smul_mem' := fun c {z} hz s hs ↦ by
        rw [← mul_smul]; exact hz (s * c) (Ideal.IsTwoSided.mul_mem_of_left c hs) }
  have hle : TauCeti.socle S D ≤ A := TauCeti.socle_le_iff.mpr fun T hT z hz s hs ↦ by
    have : IsSimpleModule S T := hT
    let φ : S →ₗ[S] T := LinearMap.toSpanSingleton S T ⟨z, hz⟩
    let K : Ideal S := LinearMap.ker φ
    have hker : Ring.jacobson S ≤ K := by
      rcases eq_bot_or_eq_top (LinearMap.range φ) with hbot | htop
      · have htop' : K = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp hbot)
        exact htop'.symm ▸ le_top
      · have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp htop
        have hS' : IsSimpleModule S (S ⧸ K) :=
          IsSimpleModule.congr (φ.quotKerEquivOfSurjective hsurj)
        have : K.IsMaximal := ⟨isSimpleModule_iff_isCoatom.mp hS'⟩
        exact Ring.jacobson_le_of_isMaximal K
    exact congrArg Subtype.val (hker hs)
  exact hle hx r hr

private theorem isSimpleModule_socle_self {S : Type*} [Ring S] [Ring.IsLeftChainRing S]
    [Nontrivial S] : IsSimpleModule S (TauCeti.socle S S) := by
  obtain ⟨S₀, hS₀, _⟩ := (eq_bot_or_exists_atom_le (⊤ : Ideal S)).resolve_left top_ne_bot
  have hS₀_sim : IsSimpleModule S S₀ := isSimpleModule_iff_isAtom.mpr hS₀
  have hEq : TauCeti.socle S S = S₀ := by
    refine le_antisymm (TauCeti.socle_le_iff.mpr fun T hT ↦ ?_) ?_
    · have hT_atom : IsAtom T := isSimpleModule_iff_isAtom.mp hT
      rcases Ring.IsLeftChainRing.le_total T S₀ with hle | hle
      · exact hle
      · exact ((hT_atom.le_iff.mp hle).resolve_left hS₀.1).ge
    · simpa only [Submodule.range_subtype] using
        TauCeti.range_le_socle_of_isSimpleModule S₀.subtype
  exact hEq ▸ hS₀_sim

private theorem span_left_eq_span_right {S : Type*} [Ring S] [Ring.IsChainRing S] (a : S) :
    (Submodule.span S {a} : Set S) = (Submodule.span Sᵐᵒᵖ {a} : Set S) := by
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.exists]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have : r * a ∈ Submodule.span Sᵐᵒᵖ {a} :=
      Ring.IsRightChainRing.mul_mem_left (Submodule.span Sᵐᵒᵖ {a}) r
        (Submodule.mem_span_singleton_self a)
    simpa [← hr, Submodule.mem_span_singleton, MulOpposite.smul_eq_mul_unop] using this
  · have : a * r ∈ Submodule.span S {a} :=
      Ideal.IsTwoSided.mul_mem_of_left r (Submodule.mem_span_singleton_self a)
    simpa [← hr, Submodule.mem_span_singleton, smul_eq_mul] using this

private theorem exists_socle_gen [Nontrivial R] :
    ∃ c : R,
      (TauCeti.socle R R : Set R) = (Submodule.span R {c} : Set R) ∧
      (TauCeti.socle Rᵐᵒᵖ R : Set R) = (Submodule.span Rᵐᵒᵖ {c} : Set R) ∧
      (∀ r : R, c * r = 0 ↔ r * c = 0) := by
  have : IsLocalRing R := Ring.IsLeftChainRing.isLocalRing (R := R)
  have : IsLocalRing Rᵐᵒᵖ := Ring.IsLeftChainRing.isLocalRing (R := Rᵐᵒᵖ)
  obtain ⟨c, hc⟩ := (IsPrincipalIdealRing.principal (TauCeti.socle R R)).principal
  have hc_mem : c ∈ TauCeti.socle R R := hc ▸ Submodule.mem_span_singleton_self c
  have hsim : IsSimpleModule R (TauCeti.socle R R) := isSimpleModule_socle_self
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hbot : TauCeti.socle R R = ⊥ := by rw [hc, h0, Submodule.span_zero_singleton]
    exact (isSimpleModule_iff_isAtom.mp hsim).1 hbot
  let φ : Ideal R ≃o Submodule Rᵐᵒᵖ R :=
    { toFun := fun I ↦
        { carrier := (I : Set R), add_mem' := I.add_mem, zero_mem' := I.zero_mem
          smul_mem' := fun r {_} hx ↦ Ideal.IsTwoSided.mul_mem_of_left r.unop hx }
      invFun := fun J ↦
        { carrier := (J : Set R), add_mem' := J.add_mem, zero_mem' := J.zero_mem
          smul_mem' := fun r {_} hx ↦ Ring.IsRightChainRing.mul_mem_left J r hx }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hsoc_op : φ (TauCeti.socle R R) = TauCeti.socle Rᵐᵒᵖ R := by
    apply le_antisymm
    · rw [← φ.le_symm_apply]
      refine TauCeti.socle_le fun I hI ↦ ?_
      have hAtom : IsAtom (φ I) := (OrderIso.isAtom_iff φ I).mpr (isSimpleModule_iff_isAtom.mp hI)
      exact φ.le_symm_apply.mpr (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hAtom))
    · refine TauCeti.socle_le fun J hJ ↦ ?_
      have hAtom : IsAtom (φ.symm J) :=
        (OrderIso.isAtom_iff φ.symm J).mpr (isSimpleModule_iff_isAtom.mp hJ)
      exact φ.symm_apply_le.mp (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hAtom))
  have hsoc_set : (TauCeti.socle Rᵐᵒᵖ R : Set R) = (Submodule.span Rᵐᵒᵖ {c} : Set R) := by
    rw [← hsoc_op]
    change (TauCeti.socle R R : Set R) = (Submodule.span Rᵐᵒᵖ {c} : Set R)
    rw [hc, span_left_eq_span_right]
  have hc_op_mem : c ∈ TauCeti.socle Rᵐᵒᵖ R := by
    rw [← SetLike.mem_coe, hsoc_set, SetLike.mem_coe]
    exact Submodule.mem_span_singleton_self c
  have hrc : ∀ r : R, r * c = 0 ↔ ¬ IsUnit r := fun r ↦ by
    refine ⟨fun h0 hu ↦ ?_, fun hnu ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := hu
      have : c = 0 := by
        calc c = ↑u⁻¹ * (↑u * c) := by simp
          _ = 0 := by rw [h0, mul_zero]
      exact hc_ne this
    · have hrJ : r ∈ Ring.jacobson R := by
        rw [← SetLike.mem_coe, IsLocalRing.coe_jacobson_eq_nonunits, mem_nonunits_iff]
        exact hnu
      exact jacobson_smul_socle_eq_zero hc_mem hrJ
  have hcr : ∀ r : R, c * r = 0 ↔ ¬ IsUnit r := fun r ↦ by
    refine ⟨fun h0 hu ↦ ?_, fun hnu ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := hu
      have : c = 0 := by
        calc c = (c * ↑u) * ↑u⁻¹ := by simp
          _ = 0 := by rw [h0, zero_mul]
      exact hc_ne this
    · have hrJ : MulOpposite.op r ∈ Ring.jacobson Rᵐᵒᵖ := by
        rw [← SetLike.mem_coe, IsLocalRing.coe_jacobson_eq_nonunits, mem_nonunits_iff]
        exact fun hu ↦ hnu hu.unop
      exact jacobson_smul_socle_eq_zero (S := Rᵐᵒᵖ) (D := R) hc_op_mem hrJ
  exact ⟨c, by rw [hc], hsoc_set, fun r ↦ (hcr r).trans (hrc r).symm⟩

private theorem mem_inf_socle_iff_exists_smul_of_free {S : Type*} {X : Type*}
    [Ring S] [Ring.IsChainRing S] [Nontrivial S]
    [AddCommGroup X] [Module S X] [Module.Finite S X]
    (A : Submodule S X) [Module.Free S A]
    {c : S} (hc : (TauCeti.socle S S : Set S) = (Submodule.span S {c} : Set S)) (x : X) :
    x ∈ A ⊓ TauCeti.socle S X ↔ ∃ a ∈ A, c • a = x := by
  rw [← TauCeti.map_subtype_socle A]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hA_len : IsFiniteLength S A :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨r, ⟨eA⟩⟩ := Module.exists_fin_pi_linearEquiv_of_projective A hA_len
    have hcoord : ∀ i : Fin r, ∃ w : S, c * w = (eA y) i := fun i ↦ by
      let πi : A →ₗ[S] S := (LinearMap.proj i) ∘ₗ eA.toLinearMap
      have hmem : (eA y) i ∈ (TauCeti.socle S S : Set S) :=
        TauCeti.map_socle_le πi ⟨y, hy, rfl⟩
      rw [hc, span_left_eq_span_right, SetLike.mem_coe, Submodule.mem_span_singleton] at hmem
      obtain ⟨w, hw⟩ := hmem
      exact ⟨w.unop, hw⟩
    choose w hw using hcoord
    refine ⟨(eA.symm w).1, (eA.symm w).2, ?_⟩
    have hey : eA (c • eA.symm w) = eA y := by ext i; simp [hw i]
    exact congrArg Subtype.val (eA.injective hey)
  · rintro ⟨a, ha, rfl⟩
    refine ⟨c • ⟨a, ha⟩, ?_, rfl⟩
    have hc_mem : c ∈ TauCeti.socle S S := by
      rw [← SetLike.mem_coe, hc, SetLike.mem_coe]
      exact Submodule.mem_span_singleton_self c
    exact TauCeti.map_socle_le (LinearMap.toSpanSingleton S A ⟨a, ha⟩)
      ⟨c, hc_mem, LinearMap.toSpanSingleton_apply S A ⟨a, ha⟩ c⟩

private theorem toNat_length_eq_add_quotient {S : Type*} {X : Type*} [Ring S]
    [AddCommGroup X] [Module S X] (hX : IsFiniteLength S X) (K : Submodule S X) :
    (Module.length S X).toNat =
      (Module.length S K).toNat + (Module.length S (X ⧸ K)).toNat := by
  have hK : IsFiniteLength S K := IsFiniteLength.of_injective hX K.injective_subtype
  have hQ : IsFiniteLength S (X ⧸ K) := IsFiniteLength.of_surjective hX K.mkQ_surjective
  have hexact : Module.length S X = Module.length S K + Module.length S (X ⧸ K) :=
    Module.length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype K.mkQ_surjective
      (LinearMap.exact_subtype_mkQ K)
  rw [hexact,
    ENat.toNat_add (Module.length_ne_top_iff.mpr hK) (Module.length_ne_top_iff.mpr hQ)]

/-- Over a two-sided chain ring `R`, under a nondegenerate `(R, R)`-bilinear pairing between
finitely generated free modules `M` and `N`, signed intersection generator-rank balance holds for
all free submodules `A ≤ M` and `B ≤ N`:
`(A ⊓ {}^\perp B).spanFinrank - (A^\perp ⊓ B).spanFinrank = A.spanFinrank - B.spanFinrank`. -/
theorem spanFinrank_inf_leftOrthogonal_sub (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R M) [Module.Free R A]
    (B : Submodule Rᵐᵒᵖ N) [Module.Free Rᵐᵒᵖ B] :
    ((A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).spanFinrank : ℤ) -
        ((Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B).spanFinrank : ℤ) =
      (A.spanFinrank : ℤ) - (B.spanFinrank : ℤ) := by
  by_cases hnt : Nontrivial R
  · have hM_len : IsFiniteLength R M :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hN_len : IsFiniteLength Rᵐᵒᵖ N :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    obtain ⟨c, hcL, hcR, hcr_iff⟩ := exists_socle_gen (R := R)
    let A₀ : Submodule R M := A ⊓ TauCeti.socle R M
    let B₀ : Submodule Rᵐᵒᵖ N := B ⊓ TauCeti.socle Rᵐᵒᵖ N
    have hA_rank : A.spanFinrank = (Module.length R A₀).toNat :=
      Submodule.spanFinrank_eq_socle_length_of_isChainRing A
    have hAB_rank :
        (A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).spanFinrank =
          (Module.length R
            ↥(A₀ ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N))).toNat := by
      rw [Submodule.spanFinrank_eq_socle_length_of_isChainRing
        (A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N))]
      have hEq : (A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) ⊓ TauCeti.socle R M =
          A₀ ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N) := by
        dsimp [A₀]; ac_rfl
      rw [hEq]
    have hB_rank : B.spanFinrank = (Module.length Rᵐᵒᵖ B₀).toNat :=
      Submodule.spanFinrank_eq_socle_length_of_isChainRing (R := Rᵐᵒᵖ) B
    have hBA_rank :
        (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B).spanFinrank =
          (Module.length Rᵐᵒᵖ
            ↥(Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B₀)).toNat := by
      rw [Submodule.spanFinrank_eq_socle_length_of_isChainRing (R := Rᵐᵒᵖ)
        (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B)]
      have hEq :
          (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B) ⊓ TauCeti.socle Rᵐᵒᵖ N =
            Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B₀ := by
        dsimp [B₀]; ac_rfl
      rw [hEq]
    have hA₀_mem : ∀ x : M, x ∈ A₀ ↔ ∃ a ∈ A, c • a = x :=
      mem_inf_socle_iff_exists_smul_of_free A hcL
    have hcR' : (TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ : Set Rᵐᵒᵖ) =
        (Submodule.span Rᵐᵒᵖ {MulOpposite.op c} : Set Rᵐᵒᵖ) := by
      let eOp : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
      ext z
      change z ∈ TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ ↔ z ∈ Submodule.span Rᵐᵒᵖ {MulOpposite.op c}
      have hz1 : z ∈ TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ ↔ z.unop ∈ TauCeti.socle Rᵐᵒᵖ R :=
        ⟨fun hz ↦ TauCeti.map_socle_le eOp.symm.toLinearMap ⟨z, hz, rfl⟩,
         fun hy ↦ TauCeti.map_socle_le eOp.toLinearMap ⟨z.unop, hy, rfl⟩⟩
      rw [hz1, ← SetLike.mem_coe, hcR, SetLike.mem_coe, Submodule.mem_span_singleton,
        Submodule.mem_span_singleton]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, congrArg MulOpposite.op hr⟩,
        fun ⟨r, hr⟩ ↦ ⟨r, congrArg MulOpposite.unop hr⟩⟩
    have hB₀_mem : ∀ y : N, y ∈ B₀ ↔ ∃ b ∈ B, MulOpposite.op c • b = y :=
      mem_inf_socle_iff_exists_smul_of_free (S := Rᵐᵒᵖ) B hcR'
    have hperp_iff : ∀ b ∈ B,
        b ∈ Ring.rightOrthogonal hf.isBilinearPairing (A₀ : Set M) ↔
          MulOpposite.op c • b ∈ Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) :=
      fun b _ ↦ by
        simp only [Ring.mem_rightOrthogonal, SetLike.mem_coe, hA₀_mem]
        refine ⟨fun h a ha ↦ ?_, fun h x ⟨a, ha, hax⟩ ↦ ?_⟩
        · have hca : f (c • a) b = 0 := h (c • a) ⟨a, ha, rfl⟩
          rw [hf.isBilinearPairing.smul_left] at hca
          rw [hf.isBilinearPairing.smul_right, MulOpposite.unop_op]
          exact (hcr_iff (f a b)).mp hca
        · rw [← hax, hf.isBilinearPairing.smul_left]
          have hac : f a (MulOpposite.op c • b) = 0 := h a ha
          rw [hf.isBilinearPairing.smul_right, MulOpposite.unop_op] at hac
          exact (hcr_iff (f a b)).mpr hac
    let K₁ : Submodule Rᵐᵒᵖ B :=
      (Ring.rightOrthogonal hf.isBilinearPairing (A₀ : Set M) ⊓ B).comap B.subtype
    let K₂ : Submodule Rᵐᵒᵖ B₀ :=
      (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B₀).comap B₀.subtype
    let μ : B →+ B₀ :=
      { toFun := fun b ↦ ⟨MulOpposite.op c • b.1, (hB₀_mem _).mpr ⟨b.1, b.2, rfl⟩⟩
        map_zero' := Subtype.ext (smul_zero _)
        map_add' := fun b₁ b₂ ↦ Subtype.ext (smul_add _ b₁.1 b₂.1) }
    have hμ_surj : Function.Surjective μ := fun y ↦ by
      obtain ⟨b, hb, hby⟩ := (hB₀_mem y.1).mp y.2
      exact ⟨⟨b, hb⟩, Subtype.ext hby⟩
    have hμ_ker : ∀ b : B, b ∈ K₁ ↔ μ b ∈ K₂ := fun b ↦ by
      change b.1 ∈ Ring.rightOrthogonal hf.isBilinearPairing (A₀ : Set M) ∧ b.1 ∈ B ↔
        MulOpposite.op c • b.1 ∈ Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ∧
          (μ b).1 ∈ B₀
      simp [b.2, (μ b).2, hperp_iff b.1 b.2]
    let π : B →+ (B₀ ⧸ K₂) := K₂.mkQ.toAddMonoidHom.comp μ
    have hπ_ker : ∀ b ∈ K₁.toAddSubgroup, π b = 0 := fun b hb ↦
      (Submodule.Quotient.mk_eq_zero K₂).mpr ((hμ_ker b).mp hb)
    let g_hom : (B ⧸ K₁) →+ (B₀ ⧸ K₂) := QuotientAddGroup.lift K₁.toAddSubgroup π hπ_ker
    have hg_inj : Function.Injective g_hom := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨b, rfl⟩ := K₁.mkQ_surjective q
      exact (Submodule.Quotient.mk_eq_zero K₁).mpr
        ((hμ_ker b).mpr ((Submodule.Quotient.mk_eq_zero K₂).mp hq))
    have hg_surj : Function.Surjective g_hom := fun q ↦ by
      obtain ⟨y, rfl⟩ := K₂.mkQ_surjective q
      obtain ⟨b, rfl⟩ := hμ_surj y
      exact ⟨K₁.mkQ b, rfl⟩
    let g : (B ⧸ K₁) ≃+ (B₀ ⧸ K₂) := AddEquiv.ofBijective g_hom ⟨hg_inj, hg_surj⟩
    have hcomm₁ : ∀ r : Rᵐᵒᵖ, ∃ r' : Rᵐᵒᵖ, MulOpposite.op c * r = r' * MulOpposite.op c :=
      fun r ↦ by
        have hmem : r.unop * c ∈ (Submodule.span Rᵐᵒᵖ {c} : Set R) := by
          rw [← span_left_eq_span_right]
          exact Submodule.mem_span_singleton.mpr ⟨r.unop, rfl⟩
        obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨r', MulOpposite.unop_injective hr'.symm⟩
    have hcomm₂ : ∀ r : Rᵐᵒᵖ, ∃ r' : Rᵐᵒᵖ, r * MulOpposite.op c = MulOpposite.op c * r' :=
      fun r ↦ by
        have hmem : c * r.unop ∈ (Submodule.span R {c} : Set R) := by
          rw [span_left_eq_span_right]
          exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
        obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.mp hmem
        exact ⟨MulOpposite.op r', MulOpposite.unop_injective hr'.symm⟩
    have hg_smul : ∀ (r : Rᵐᵒᵖ) (u : B ⧸ K₁), ∃ r' : Rᵐᵒᵖ, g (r • u) = r' • g u :=
      fun r u ↦ by
        obtain ⟨b, rfl⟩ := K₁.mkQ_surjective u
        obtain ⟨r', hr'⟩ := hcomm₁ r
        refine ⟨r', ?_⟩
        change K₂.mkQ (μ (r • b)) = r' • K₂.mkQ (μ b)
        rw [← K₂.mkQ.map_smul]
        refine congrArg K₂.mkQ (Subtype.ext ?_)
        change MulOpposite.op c • (r • b.1) = r' • (MulOpposite.op c • b.1)
        rw [← mul_smul, hr', mul_smul]
    have hgsymm_smul : ∀ (r : Rᵐᵒᵖ) (v : B₀ ⧸ K₂), ∃ r' : Rᵐᵒᵖ, g.symm (r • v) = r' • g.symm v :=
      fun r v ↦ by
        obtain ⟨u, rfl⟩ := g.surjective v
        obtain ⟨b, rfl⟩ := K₁.mkQ_surjective u
        obtain ⟨r', hr'⟩ := hcomm₂ r
        refine ⟨r', g.injective ?_⟩
        simp only [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
        change r • K₂.mkQ (μ b) = K₂.mkQ (μ (r' • b))
        rw [← K₂.mkQ.map_smul]
        refine congrArg K₂.mkQ (Subtype.ext ?_)
        change r • (MulOpposite.op c • b.1) = MulOpposite.op c • (r' • b.1)
        rw [← mul_smul, hr', mul_smul]
    have hquot_eq : (Module.length Rᵐᵒᵖ (B ⧸ K₁)).toNat = (Module.length Rᵐᵒᵖ (B₀ ⧸ K₂)).toNat :=
      toNat_length_eq_of_addEquiv_smul g hg_smul hgsymm_smul
    have hK₁_len : (Module.length Rᵐᵒᵖ K₁).toNat =
        (Module.length Rᵐᵒᵖ
          ↥(Ring.rightOrthogonal hf.isBilinearPairing (A₀ : Set M) ⊓ B)).toNat := by
      let e₁ : K₁ ≃ₗ[Rᵐᵒᵖ] ↥(Ring.rightOrthogonal hf.isBilinearPairing (A₀ : Set M) ⊓ B) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact congrArg ENat.toNat e₁.length_eq
    have hK₂_len : (Module.length Rᵐᵒᵖ K₂).toNat =
        (Module.length Rᵐᵒᵖ
          ↥(Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B₀)).toNat := by
      let e₂ : K₂ ≃ₗ[Rᵐᵒᵖ] ↥(Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B₀) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact congrArg ENat.toNat e₂.length_eq
    have hB_len : IsFiniteLength Rᵐᵒᵖ B := IsFiniteLength.of_injective hN_len B.injective_subtype
    have hB₀_len : IsFiniteLength Rᵐᵒᵖ B₀ :=
      IsFiniteLength.of_injective hN_len B₀.injective_subtype
    have hadd₁ := toNat_length_eq_add_quotient hB_len K₁
    have hadd₂ := toNat_length_eq_add_quotient hB₀_len K₂
    have hlem1 := Ring.toNat_length_inf_leftOrthogonal_sub hf hM_len hN_len A₀ B
    omega
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    have : Subsingleton M := Module.subsingleton R M
    have : Subsingleton N := Module.subsingleton Rᵐᵒᵖ N
    simp [Submodule.spanFinrank_subsingleton]

/-- Combined orthogonal duality package for finitely generated free modules of minimal generator
rank `m` over a two-sided chain ring `R`: freeness and generator ranks of `A^\perp` and
`${}^\perp B`, together with signed intersection generator-rank balance. -/
theorem chainRing_orthogonal_duality {m : ℕ}
    (hM : (⊤ : Submodule R M).spanFinrank = m)
    (hN : (⊤ : Submodule Rᵐᵒᵖ N).spanFinrank = m)
    (hf : Ring.IsNondegeneratePairing R f)
    (A : Submodule R M) [Module.Free R A]
    (B : Submodule Rᵐᵒᵖ N) [Module.Free Rᵐᵒᵖ B] :
    Module.Free Rᵐᵒᵖ (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)) ∧
      (Ring.rightOrthogonal hf.isBilinearPairing (A : Set M)).spanFinrank = m - A.spanFinrank ∧
      Module.Free R (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)) ∧
      (Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).spanFinrank = m - B.spanFinrank ∧
      ((A ⊓ Ring.leftOrthogonal hf.isBilinearPairing (B : Set N)).spanFinrank : ℤ) -
          ((Ring.rightOrthogonal hf.isBilinearPairing (A : Set M) ⊓ B).spanFinrank : ℤ) =
        (A.spanFinrank : ℤ) - (B.spanFinrank : ℤ) :=
  ⟨moduleFree_rightOrthogonal hf A,
    hM ▸ spanFinrank_rightOrthogonal hf A,
    moduleFree_leftOrthogonal hf B,
    hN ▸ spanFinrank_leftOrthogonal hf B,
    spanFinrank_inf_leftOrthogonal_sub hf A B⟩

end ChainRingDuality

end Papers.arxiv_2607_02377

end
