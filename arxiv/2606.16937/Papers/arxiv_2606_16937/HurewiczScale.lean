module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayelet Amsalem, Adi Jarden, Michał
   Pawlikowski, Piotr Szewczak, Boaz Tsaban, Lyubomyr Zdomskyy, "Combinatorial covering
   properties in an uncountable setting: canonical examples", arXiv:2606.16937 (v1),
   https://arxiv.org/abs/2606.16937. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Characterizations
public import Papers.arxiv_2606_16937.GalvinMiller

/-!
# $\mathfrak{b}_\kappa$-Scale Sets and the $\kappa$-Hurewicz Conjecture

Formalization (under standard Lean axioms) of Section 3 ("$\kappa$-Hurewicz Conjecture") of
`arXiv:2606.16937v1`:

1. **$\mathfrak{b}_\kappa$-scale sets**: `scaleSet κ X` ($X \cup \mathsf{Q}_\kappa$ as a subspace
   of `Topology.KappaPowerset κ`), with membership and subset API.
2. **Combinatorial characterizations and $\mathfrak{b}_\kappa$ uniformities**:
   - Proposition 3.1 (`isKappaHurewicz_iff_lindelof_and_bounded`),
   - Corollary 3.2 (`nonKappaProp_kappaHurewicz_eq_kappaBoundingNumber`),
   - Lemma 3.3 (`nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber`) and Remark 3.4
     (`exists_bound_gammaKappa_seq_below_kappaBoundingNumber`),
   - Corollary 3.5 (`isKappaHurewicz_iUnion_of_zeroDimensional_isPKappaSpace`).
3. **$\kappa$-Hurewicz property of $\mathfrak{b}_\kappa$-scale sets** (Theorem 3.6): for every
   strongly inaccessible cardinal `κ` and every $\mathfrak{b}_\kappa$-scale `X`, `scaleSet κ X`
   is $\kappa$-Hurewicz (`isKappaHurewicz_scaleSet`, together with the ZFC existence corollary
   `exists_isBoundingScale_scaleSet_isKappaHurewicz`).
4. **$\mathfrak{b}_\kappa$-concentration under weak compactness**:
   - Fact 3.7 (`compact_image_bounded_in_ord`),
   - Lemma 3.8 (`isLambdaConcentratedOn_scaleSet_of_isWeaklyCompactCardinal`): when `κ` is a
     weakly compact cardinal and `X` is a $\mathfrak{b}_\kappa$-scale, `scaleSet κ X` is
     $\mathfrak{b}_\kappa$-concentrated on `smallSubsetsSpace κ`.

## Main declarations

- `Papers.arxiv_2606_16937.scaleSet`, `Papers.arxiv_2606_16937.scaleSet_def`,
  `Papers.arxiv_2606_16937.mem_scaleSet_iff`,
  `Papers.arxiv_2606_16937.smallSubsetsSpace_subset_scaleSet`,
  `Papers.arxiv_2606_16937.image_subset_scaleSet`.
- `Papers.arxiv_2606_16937.isKappaHurewicz_iff_lindelof_and_bounded`,
  `Papers.arxiv_2606_16937.nonKappaProp_kappaHurewicz_eq_kappaBoundingNumber`,
  `Papers.arxiv_2606_16937.nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber`,
  `Papers.arxiv_2606_16937.exists_bound_gammaKappa_seq_below_kappaBoundingNumber`,
  `Papers.arxiv_2606_16937.isKappaHurewicz_iUnion_of_zeroDimensional_isPKappaSpace`.
- `Papers.arxiv_2606_16937.isKappaHurewicz_scaleSet`,
  `Papers.arxiv_2606_16937.exists_isBoundingScale_scaleSet_isKappaHurewicz`.
- `Papers.arxiv_2606_16937.compact_image_bounded_in_ord`,
  `Papers.arxiv_2606_16937.isLambdaConcentratedOn_scaleSet_of_isWeaklyCompactCardinal`.

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`), Section 3:
  - Definition of $\mathfrak{b}_\kappa$-scale set $X \cup \mathsf{Q}_\kappa$ (L365):
    `Papers.arxiv_2606_16937.scaleSet`.
  - Proposition 3.1 (L373–377):
    `Papers.arxiv_2606_16937.isKappaHurewicz_iff_lindelof_and_bounded`.
  - Corollary 3.2 $\mathrm{non}(\kappa\text{-Hurewicz}) = \mathfrak{b}_\kappa$ (L379–381):
    `Papers.arxiv_2606_16937.nonKappaProp_kappaHurewicz_eq_kappaBoundingNumber`.
  - Lemma 3.3 (L385–399):
    `Papers.arxiv_2606_16937.nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber`.
  - Remark 3.4 (L401–403):
    `Papers.arxiv_2606_16937.exists_bound_gammaKappa_seq_below_kappaBoundingNumber`.
  - Corollary 3.5 (L408–411):
    `Papers.arxiv_2606_16937.isKappaHurewicz_iUnion_of_zeroDimensional_isPKappaSpace`.
  - Theorem 3.6 (L416–483):
    `Papers.arxiv_2606_16937.isKappaHurewicz_scaleSet`,
    `Papers.arxiv_2606_16937.exists_isBoundingScale_scaleSet_isKappaHurewicz`.
  - Fact 3.7 (L490–494):
    `Papers.arxiv_2606_16937.compact_image_bounded_in_ord`.
  - Lemma 3.8 on $\mathfrak{b}_\kappa$-concentration (L496–532):
    `Papers.arxiv_2606_16937.isLambdaConcentratedOn_scaleSet_of_isWeaklyCompactCardinal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set Topology
open scoped Topology

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Definition of $\mathfrak{b}_\kappa$-Scale Sets and Basic Characterizations -/

section ScaleSetAndCharacterizations

/-- The $\mathfrak{b}_\kappa$-scale set $X \cup \mathsf{Q}_\kappa$ inside
`Topology.KappaPowerset κ` associated to a family `X : Set (Set κ.ord.ToType)`. -/
def scaleSet (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) : Set (KappaPowerset κ) :=
  (KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ

/-- Unfolding equation for `scaleSet`. -/
theorem scaleSet_def (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    scaleSet κ X = (KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ := by
  rfl

/-- Membership characterization for `scaleSet`. -/
@[simp, grind =]
theorem mem_scaleSet_iff {X : Set (Set κ.ord.ToType)} {z : KappaPowerset κ} :
    z ∈ scaleSet κ X ↔ z.toSet ∈ X ∨ z ∈ smallSubsetsSpace κ := by
  change z ∈ (KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ ↔
    z.toSet ∈ X ∨ z ∈ smallSubsetsSpace κ
  refine or_congr_left ⟨?_, fun hz ↦ ⟨z.toSet, hz, KappaPowerset.ofSet_toSet z⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact hs

/-- `smallSubsetsSpace κ` is contained in `scaleSet κ X`. -/
theorem smallSubsetsSpace_subset_scaleSet (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    smallSubsetsSpace κ ⊆ scaleSet κ X := by
  intro z hz
  exact mem_scaleSet_iff.mpr (Or.inr hz)

/-- `KappaPowerset.ofSet '' X` is contained in `scaleSet κ X`. -/
theorem image_subset_scaleSet (κ : Cardinal.{u}) (X : Set (Set κ.ord.ToType)) :
    KappaPowerset.ofSet '' X ⊆ scaleSet κ X := by
  rintro _ ⟨s, hs, rfl⟩
  exact mem_scaleSet_iff.mpr (Or.inl hs)

/-- Combinatorial characterization of $\kappa$-Hurewicz spaces: for regular `κ`, a zero-dimensional
$P_\kappa$-space `X` is $\kappa$-Hurewicz iff `X` is $\kappa$-Lindelöf and every continuous image
of `X` in `{x : KappaPowerset κ | #x.toSet = κ}` is bounded modulo `< κ`. -/
theorem isKappaHurewicz_iff_lindelof_and_bounded (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaHurewicz κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {x : KappaPowerset κ | #x.toSet = κ},
        Continuous f →
        Cardinal.IsBoundedLargeSubsets κ ((fun y ↦ y.1.toSet) '' Set.range f) :=
  Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded hκ

/-- For strongly inaccessible `κ`, the critical uniformity of $\kappa$-Hurewicz subspaces of
`KappaPowerset κ` equals `Cardinal.kappaBoundingNumber κ`. -/
theorem nonKappaProp_kappaHurewicz_eq_kappaBoundingNumber (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsKappaHurewicz κ S) = Cardinal.kappaBoundingNumber κ :=
  Topology.nonKappaProp_isKappaHurewicz_eq_kappaBoundingNumber hκ

/-- For strongly inaccessible `κ`, the critical uniformity of
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ on subspaces of `KappaPowerset κ` equals
`Cardinal.kappaBoundingNumber κ`. -/
theorem nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦
      HasKappaSingleSelection κ (gammaKappaCovers κ S) (gammaKappaCovers κ S)) =
      Cardinal.kappaBoundingNumber κ :=
  Topology.nonKappaProp_gammaSingleSelection_eq_kappaBoundingNumber hκ

/-- For regular `κ` and `#X < Cardinal.kappaBoundingNumber κ`, any $\kappa$-sequence of injectively
enumerated $\gamma_\kappa$-covers `U α` of `X` admits a bound `b` such that every function `c`
eventually dominating `b` modulo `< κ` selects a $\gamma_\kappa$-cover whenever injective. -/
theorem exists_bound_gammaKappa_seq_below_kappaBoundingNumber (hκ : κ.IsRegular)
    {X : Type u} (hX : #X < Cardinal.kappaBoundingNumber κ)
    (U : κ.ord.ToType → κ.ord.ToType → Set X) (hU_inj : ∀ α, Function.Injective (U α))
    (hU_gam : ∀ α, IsGammaKappaCover κ (Set.range (U α))) :
    ∃ b : κ.ord.ToType → κ.ord.ToType, ∀ c : κ.ord.ToType → κ.ord.ToType,
      Cardinal.LeModSmall κ b c →
      (∀ x : X, #{α : κ.ord.ToType | x ∉ U α (c α)} < κ) ∧
        (Function.Injective (fun α ↦ U α (c α)) →
          IsGammaKappaCover κ (Set.range fun α ↦ U α (c α))) :=
  Topology.exists_bound_gammaKappa_seq_of_card_lt_kappaBoundingNumber hκ hX U hU_inj hU_gam

/-- For regular `κ`, a zero-dimensional $P_\kappa$-space covered by `κ` many $\kappa$-Hurewicz
subspaces is $\kappa$-Hurewicz. -/
theorem isKappaHurewicz_iUnion_of_zeroDimensional_isPKappaSpace (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] {S : κ.ord.ToType → Set X}
    (hcov : ⋃ ξ, S ξ = Set.univ) (hS : ∀ ξ, IsKappaHurewicz κ (S ξ)) :
    IsKappaHurewicz κ X :=
  Topology.isKappaHurewicz_iUnion hκ hcov hS

end ScaleSetAndCharacterizations

/-! ### 2. Every $\mathfrak{b}_\kappa$-Scale Set is $\kappa$-Hurewicz -/

section ScaleSetHurewicz

private lemma exists_succ_card_ord_elem (hκ : κ.IsInaccessible) (ξ : κ.ord.ToType) :
    ∃ δξ : κ.ord.ToType, #(Set.Iio δξ) = Order.succ #(Set.Iio ξ) ∧ ξ < δξ := by
  have hlt : Order.succ #(Set.Iio ξ) < κ :=
    hκ.isSuccLimit.succ_lt (Cardinal.mk_Iio_lt_ord_toType ξ)
  obtain ⟨δξ, hδξ⟩ := Ordinal.typein_surj (· < · : κ.ord.ToType → κ.ord.ToType → Prop)
    (by rw [Ordinal.type_toType, Cardinal.ord_lt_ord]; exact hlt)
  have hcard : #(Set.Iio δξ) = Order.succ #(Set.Iio ξ) := by
    rw [← Cardinal.card_ord (Order.succ #(Set.Iio ξ)), ← hδξ, Ordinal.card_typein]; rfl
  refine ⟨δξ, hcard, ?_⟩
  by_contra! hle
  have hsub : Set.Iio δξ ⊆ Set.Iio ξ := fun η hη ↦ hη.trans_le hle
  exact (Order.lt_succ #(Set.Iio ξ)).not_ge (hcard ▸ Cardinal.mk_le_mk_of_subset hsub)

private lemma exists_disjoint_interval_of_lt_apply {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : StrictMono f)
    {a : κ.ord.ToType → κ.ord.ToType} (ha : Order.IsNormal a)
    (ha₀ : ∀ α₀, IsMin α₀ → a α₀ = α₀) {ξ δξ : κ.ord.ToType}
    (hcard : #(Set.Iio δξ) = Order.succ #(Set.Iio ξ))
    (hlt : a δξ < f ξ) :
    ∃ δ < δξ, Disjoint (Set.range f) (Set.Ico (a δ) (a (Order.succ δ))) := by
  classical
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  have hsub_img : Set.range f ∩ Set.Iio (a δξ) ⊆ f '' Set.Iio ξ := by
    rintro _ ⟨⟨η, rfl⟩, hηa⟩
    refine ⟨η, Set.mem_Iio.mpr ?_, rfl⟩
    by_contra! hξη
    exact (hηa.trans hlt).not_ge (hf.monotone hξη)
  have hcard_inter : #(Set.range f ∩ Set.Iio (a δξ) : Set κ.ord.ToType) < #(Set.Iio δξ) := by
    rw [hcard]
    exact ((Cardinal.mk_le_mk_of_subset hsub_img).trans Cardinal.mk_image_le).trans_lt
      (Order.lt_succ #(Set.Iio ξ))
  by_contra! hall
  choose y hy using fun δ : Set.Iio δξ ↦ Set.not_disjoint_iff.mp (hall δ.1 δ.2)
  have hpart : ⋃ δ ∈ Set.Iio δξ, Set.Ico (a δ) (a (Order.succ δ)) = Set.Iio (a δξ) :=
    biUnion_Iio_Ico_succ_eq_Iio_of_isNormal hκ ha isMin_bot (ha₀ ⊥ isMin_bot) δξ
  let ψ : Set.Iio δξ → (Set.range f ∩ Set.Iio (a δξ) : Set κ.ord.ToType) := fun δ ↦
    ⟨y δ, (hy δ).1, hpart ▸ Set.mem_biUnion δ.2 (hy δ).2⟩
  have hψ_inj : Injective ψ := fun δ₁ δ₂ heq ↦ by
    have hy_eq : y δ₁ = y δ₂ := congrArg Subtype.val heq
    rcases lt_trichotomy δ₁.1 δ₂.1 with h₁₂ | h_eq | h₂₁
    · have hle : a (Order.succ δ₁.1) ≤ a δ₂.1 := ha.monotone (Order.succ_le_of_lt h₁₂)
      exact False.elim (((hy δ₁).2.2.trans_le hle).not_ge (hy_eq ▸ (hy δ₂).2.1))
    · exact Subtype.ext h_eq
    · have hle : a (Order.succ δ₂.1) ≤ a δ₁.1 := ha.monotone (Order.succ_le_of_lt h₂₁)
      exact False.elim (((hy δ₂).2.2.trans_le hle).not_ge (hy_eq.symm ▸ (hy δ₁).2.1))
  exact hcard_inter.not_ge (Cardinal.mk_le_of_injective hψ_inj)

private lemma exists_cofinal_fiber_of_card_lt_local {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {α : Type u} {g : κ.ord.ToType → α} (hlt : #(Set.range g) < κ) :
    ∃ α₀ : κ.ord.ToType, IsCofinal {β : κ.ord.ToType | g β = g α₀} := by
  obtain ⟨W₀, hW₀⟩ := isCofinal_of_isCofinal_iUnion (s := fun W : Set.range g ↦ {β | g β = W.1})
    (by rw [show (⋃ W : Set.range g, {β | g β = W.1}) = Set.univ by
          ext β; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ⟨⟨g β, β, rfl⟩, rfl⟩]; exact IsCofinal.univ)
    (by rw [Ordinal.cof_toType, hκ.cof_ord]; exact hlt)
  obtain ⟨α₀, hα₀⟩ := W₀.2; exact ⟨α₀, hα₀ ▸ hW₀⟩

private lemma lift_no_small_openCover_to_ambient_gamma {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {S : Set (KappaPowerset κ)} {𝒰 : Set (Set S)} (h𝒰 : 𝒰.IsOpenCover)
    (hno : ¬ ∃ 𝒱₀ ⊆ 𝒰, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ) :
    ∃ (G : κ.ord.ToType → Set (KappaPowerset κ)) (F : κ.ord.ToType → Set (Set S)),
      (∀ β, IsOpen (G β)) ∧
      (∀ β, F β ⊆ 𝒰 ∧ #(F β) < κ ∧ Subtype.val ⁻¹' G β = ⋃₀ F β) ∧
      Function.Injective (fun β ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' G β) ∧
      IsGammaKappaCover κ (Set.range fun β ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' G β) ∧
      #(Set.range G) = κ ∧
      (∀ z : KappaPowerset κ, z ∈ S → #{W ∈ Set.range G | z ∉ W} < κ) := by
  classical
  have hreg := hκ.isRegular
  have hL : IsKappaLindelof κ S := KappaPowerset.subtype_isKappaLindelof hκ S
  obtain ⟨𝒰', h𝒰'sub, h𝒰'le, h𝒰'cov⟩ := hL 𝒰 h𝒰.1 h𝒰.2
  have h𝒰'card : #𝒰' = κ := le_antisymm h𝒰'le <| by
    by_contra! hlt; exact hno ⟨𝒰', h𝒰'sub, hlt, h𝒰'cov⟩
  let e : κ.ord.ToType ≃ 𝒰' :=
    Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType κ).trans h𝒰'card.symm))
  choose O hO_open hO_pre using fun η : κ.ord.ToType ↦
    isOpen_induced_iff.mp (h𝒰.1 (e η).1 (h𝒰'sub (e η).2))
  let H : κ.ord.ToType → Set (KappaPowerset κ) := fun β ↦ ⋃ η ∈ Set.Iio β, O η
  let F₀ : κ.ord.ToType → Set (Set S) := fun β ↦ (fun η ↦ (e η).1) '' Set.Iio β
  have hH_open : ∀ β, IsOpen (H β) := fun β ↦ isOpen_biUnion fun η _ ↦ hO_open η
  have hH_pre : ∀ β, Subtype.val ⁻¹' H β = ⋃₀ F₀ β := fun β ↦ by
    ext x; simp only [H, F₀, Set.mem_preimage, Set.mem_iUnion, Set.mem_Iio, exists_prop,
      Set.mem_sUnion, Set.mem_image]
    refine ⟨fun ⟨η, hη, hx⟩ ↦ ⟨(e η).1, ⟨η, hη, rfl⟩, ?_⟩,
      fun ⟨_, ⟨η, hη, rfl⟩, hx⟩ ↦ ⟨η, hη, ?_⟩⟩
    · rw [← hO_pre η]; exact hx
    · have hm : x ∈ Subtype.val ⁻¹' O η := by rw [hO_pre η]; exact hx
      exact hm
  have hF₀_prop : ∀ β, F₀ β ⊆ 𝒰 ∧ #(F₀ β) < κ := fun β ↦
    ⟨by rintro _ ⟨η, _, rfl⟩; exact h𝒰'sub (e η).2,
     Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType β)⟩
  let R : Set (Set S) := Set.range fun β ↦ Subtype.val ⁻¹' H β
  have hR_card : #R = κ := by
    refine le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)) ?_
    by_contra! hlt
    obtain ⟨β₀, hβ₀⟩ := exists_cofinal_fiber_of_card_lt_local hreg hlt
    have huniv : Subtype.val ⁻¹' H β₀ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰'cov.symm ▸ Set.mem_univ x)
      let η := e.symm ⟨U, hU⟩
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hreg
      obtain ⟨β₁, hηβ₁⟩ := exists_gt η
      obtain ⟨β, hβeq, hβ₁β⟩ := hβ₀ β₁
      have hxH : x ∈ Subtype.val ⁻¹' H β := by
        rw [hH_pre β]
        exact Set.mem_sUnion.mpr ⟨(e η).1, ⟨η, hηβ₁.trans_le hβ₁β, rfl⟩, by simpa [η] using hxU⟩
      rwa [hβeq] at hxH
    rw [hH_pre β₀] at huniv
    exact hno ⟨F₀ β₀, (hF₀_prop β₀).1, (hF₀_prop β₀).2, huniv⟩
  choose idx hidx using fun W : R ↦ W.2
  have hidx_inj : Injective idx := fun W₁ W₂ heq ↦
    Subtype.ext ((hidx W₁).symm.trans (by rw [heq]; exact hidx W₂))
  have hA_cof : IsCofinal (Set.range idx) := (Cardinal.isCofinal_iff_mk_eq_of_isRegular hreg).mpr
    (by rw [Cardinal.mk_range_eq idx hidx_inj, hR_card])
  have : IsRegularCardinalOrder κ.ord.ToType := Cardinal.isRegularCardinalOrder_ord_toType hreg
  let φ : κ.ord.ToType → κ.ord.ToType := Subtype.val ∘ Order.enum (Set.range idx) hA_cof
  have hφ_mono : StrictMono φ :=
    (Subtype.strictMono_coe _).comp (Order.enum (Set.range idx) hA_cof).strictMono
  have hpre_inj : Injective (fun β ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' H (φ β)) := by
    intro β₁ β₂ heq
    obtain ⟨W₁, hW₁⟩ := (Order.enum (Set.range idx) hA_cof β₁).2
    obtain ⟨W₂, hW₂⟩ := (Order.enum (Set.range idx) hA_cof β₂).2
    have h1 : Subtype.val ⁻¹' H (φ β₁) = W₁.1 := by
      change Subtype.val ⁻¹' H (Order.enum (Set.range idx) hA_cof β₁).1 = W₁.1
      rw [← hW₁]; exact hidx W₁
    have h2 : Subtype.val ⁻¹' H (φ β₂) = W₂.1 := by
      change Subtype.val ⁻¹' H (Order.enum (Set.range idx) hA_cof β₂).1 = W₂.1
      rw [← hW₂]; exact hidx W₂
    have hW_eq : W₁ = W₂ := Subtype.ext (h1.symm.trans (heq.trans h2))
    exact hφ_mono.injective (hW₁.symm.trans (by rw [hW_eq]; exact hW₂))
  have hG_inj : Injective (fun β ↦ H (φ β)) := fun β₁ β₂ heq ↦
    hpre_inj (congrArg (fun W ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' W) heq)
  have hmiss_idx : ∀ x : S, #{β : κ.ord.ToType | x.1 ∉ H (φ β)} < κ := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒰'cov.symm ▸ Set.mem_univ x)
    let η₀ := e.symm ⟨U, hU⟩
    have hxO : x.1 ∈ O η₀ := by
      have hm : x ∈ Subtype.val ⁻¹' O η₀ := by rw [hO_pre η₀]; simpa [η₀] using hxU
      exact hm
    have hsub : {β : κ.ord.ToType | x.1 ∉ H (φ β)} ⊆ Set.Iic η₀ := fun β hnot ↦ by
      rw [Set.mem_Iic]
      by_contra! hlt
      exact hnot (Set.mem_biUnion (hlt.trans_le (hφ_mono.id_le β)) hxO)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_Iic_lt_of_isRegular hreg η₀)
  refine ⟨fun β ↦ H (φ β), fun β ↦ F₀ (φ β), fun β ↦ hH_open (φ β),
    fun β ↦ ⟨(hF₀_prop (φ β)).1, (hF₀_prop (φ β)).2, hH_pre (φ β)⟩, hpre_inj, ?_,
    by rw [Cardinal.mk_range_eq _ hG_inj, Cardinal.mk_ord_toType], ?_⟩
  · refine (isGammaKappaCover_iff).mpr
      ⟨by rw [Cardinal.mk_range_eq _ hpre_inj, Cardinal.mk_ord_toType], fun x ↦ ?_⟩
    have hsub : {V ∈ Set.range (fun β ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' H (φ β)) |
        x ∉ V} ⊆ (fun β ↦ Subtype.val ⁻¹' H (φ β)) '' {β | x.1 ∉ H (φ β)} := by
      rintro _ ⟨⟨β, rfl⟩, hx⟩; exact ⟨β, hx, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      (Cardinal.mk_image_le.trans_lt (hmiss_idx x))
  · intro z hz
    have hsub : {W ∈ Set.range (fun β ↦ H (φ β)) | z ∉ W} ⊆
        (fun β ↦ H (φ β)) '' {β | (⟨z, hz⟩ : S).1 ∉ H (φ β)} := by
      rintro _ ⟨⟨β, rfl⟩, hzW⟩; exact ⟨β, hzW, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      (Cardinal.mk_image_le.trans_lt (hmiss_idx ⟨z, hz⟩))

/-- Every $\mathfrak{b}_\kappa$-scale set `scaleSet κ X` is $\kappa$-Hurewicz when `κ` is strongly
inaccessible. -/
theorem isKappaHurewicz_scaleSet (hκ : κ.IsInaccessible) {X : Set (Set κ.ord.ToType)}
    (hX : Cardinal.IsBoundingScale κ X) :
    IsKappaHurewicz κ (scaleSet κ X) := by
  classical
  have hreg := hκ.isRegular
  obtain ⟨x, hx_seq, rfl⟩ := Cardinal.isBoundingScale_iff.mp hX
  obtain ⟨hx_mono, hx_unbdd, hx_le⟩ := Cardinal.isBoundingScaleSeq_iff.mp hx_seq
  set S := scaleSet κ (Set.range fun α ↦ Set.range (x α))
  rw [isKappaHurewicz_iff, hasKappaUnionSmallSelection_iff]
  intro 𝒰 h𝒰
  by_cases hex : ∃ ξ₀ : κ.ord.ToType, ∃ 𝒱₀ ⊆ 𝒰 ξ₀, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ
  · obtain ⟨ξ₀, 𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩ := hex
    refine ⟨fun ξ ↦ if ξ = ξ₀ then 𝒱₀ else ∅, fun ξ ↦ ?_, Or.inr ⟨ξ₀, by simp [h𝒱₀cov]⟩⟩
    dsimp only; split_ifs with hξ
    · subst hξ; exact ⟨h𝒱₀sub, h𝒱₀card⟩
    · exact ⟨Set.empty_subset _, by simpa using hreg.pos⟩
  · have hno : ∀ ξ, ¬ ∃ 𝒱₀ ⊆ 𝒰 ξ, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ := fun ξ h ↦ hex ⟨ξ, h⟩
    choose G F hG_open hF_prop _ _ hG_card hG_miss using
      fun ξ ↦ lift_no_small_openCover_to_ambient_gamma hκ (h𝒰 ξ) (hno ξ)
    have hGM : ∀ ξ : κ.ord.ToType,
        ∃ (a : κ.ord.ToType → κ.ord.ToType) (W : κ.ord.ToType → Set (KappaPowerset κ)),
          Order.IsNormal a ∧ (∀ α₀, IsMin α₀ → a α₀ = α₀) ∧
          Injective W ∧ (∀ δ, W δ ∈ Set.range (G ξ)) ∧
          ∀ (z : KappaPowerset κ) (δ : κ.ord.ToType),
            Disjoint z.toSet (Set.Ico (a δ) (a (Order.succ δ))) → z ∈ W δ := fun ξ ↦
      galvinMiller_of_gammaKappaCover hκ (fun _ ⟨β, hβ⟩ ↦ hβ ▸ hG_open ξ β) (hG_card ξ)
        fun q hq ↦ hG_miss ξ q (smallSubsetsSpace_subset_scaleSet κ _ hq)
    choose a W ha_norm ha_bot hW_inj hW_mem hW_disj using hGM
    choose k hk using fun ξ δ ↦ hW_mem ξ δ
    choose δξ hδξ_card hξ_lt_δξ using fun ξ ↦ exists_succ_card_ord_elem hκ ξ
    let c : κ.ord.ToType → κ.ord.ToType := fun ξ ↦ a ξ (δξ ξ)
    have hnot_bdd : ¬ ∀ γ, Cardinal.LeModSmall κ (x γ) c :=
      fun hall ↦ hx_unbdd ⟨c, fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hall γ⟩
    push Not at hnot_bdd
    obtain ⟨α, hα_unbdd⟩ := hnot_bdd
    let I : Set κ.ord.ToType := {ξ : κ.ord.ToType | c ξ < x α ξ}
    have hI_card : #I = κ := Cardinal.not_leModSmall_iff_ltFreqLarge.mp hα_unbdd
    have hI_cof : IsCofinal I := (Cardinal.isCofinal_iff_mk_eq_of_isRegular hreg).mpr hI_card
    have : IsRegularCardinalOrder κ.ord.ToType := Cardinal.isRegularCardinalOrder_ord_toType hreg
    let eI : κ.ord.ToType ≃o I := Order.enum I hI_cof
    -- Initial segment `Y_α = {ofSet (range (x γ)) | γ < α}` inside `S` has cardinality `< 𝔟_κ`.
    let Yα : Set S := {z : S | ∃ γ < α, z.1 = KappaPowerset.ofSet (Set.range (x γ))}
    have hYα_card : #Yα < Cardinal.kappaBoundingNumber κ := by
      let ψ : Set.Iio α → S := fun γ ↦
        ⟨KappaPowerset.ofSet (Set.range (x γ.1)), mem_scaleSet_iff.mpr (Or.inl ⟨γ.1, rfl⟩)⟩
      have hsub : Yα ⊆ Set.range ψ := by
        rintro z ⟨γ, hγα, hzeq⟩
        exact ⟨⟨γ, hγα⟩, Subtype.ext hzeq.symm⟩
      exact ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le).trans_lt
        ((Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
          (Cardinal.mk_ord_toType (Cardinal.kappaBoundingNumber κ)))
    -- Apply Remark / Lemma 3.3 (`exists_bound_gammaKappa_seq_below_kappaBoundingNumber`) on `Yα`
    -- to the `I`-indexed sequence of `γ_κ`-covers `{z ∈ Yα | z.1 ∈ W (eI η) δ}`.
    have hpt_Yα : ∀ (y : Yα) (η : κ.ord.ToType),
        ∃ δ₀ : κ.ord.ToType, ∀ δ, δ₀ ≤ δ → y.1.1 ∈ W (eI η).1 δ := fun y η ↦ by
      let ξ := (eI η).1
      let g : {δ : κ.ord.ToType | y.1.1 ∉ W ξ δ} → {V ∈ Set.range (G ξ) | y.1.1 ∉ V} :=
        fun δ ↦ ⟨W ξ δ.1, hW_mem ξ δ.1, δ.2⟩
      have hg_inj : Injective g := fun _ _ heq ↦ Subtype.ext (hW_inj ξ (congrArg Subtype.val heq))
      obtain ⟨μ₀, hμ₀⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hreg).mpr
        ((Cardinal.mk_le_of_injective hg_inj).trans_lt (hG_miss ξ y.1.1 y.1.2))
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hreg
      obtain ⟨δ₀, hμ₀δ₀⟩ := exists_gt μ₀
      exact ⟨δ₀, fun δ hδ ↦ by_contra fun hnot ↦ (hμ₀δ₀.trans_le hδ).not_ge (hμ₀ hnot)⟩
    choose φY hφY using hpt_Yα
    obtain ⟨bI, hbI⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber
      (Cardinal.mk_range_le.trans_lt hYα_card : #(Set.range φY) < Cardinal.kappaBoundingNumber κ)
    let b : κ.ord.ToType → κ.ord.ToType := fun ξ ↦
      if h : ξ ∈ I then bI (eI.symm ⟨ξ, h⟩) else ξ
    -- Define `𝒱 ξ ⊆ 𝒰 ξ` of cardinality `< κ` matching the paper's selection.
    let 𝒱 : κ.ord.ToType → Set (Set S) := fun ξ ↦
      if ξ ∈ I then
        (⋃ δ : Set.Iic (δξ ξ), F ξ (k ξ δ.1)) ∪ F ξ (k ξ (b ξ))
      else ∅
    have h𝒱_prop : ∀ ξ, 𝒱 ξ ⊆ 𝒰 ξ ∧ #(𝒱 ξ) < κ := fun ξ ↦ by
      dsimp only [𝒱]
      split_ifs with hξ
      · refine ⟨Set.union_subset (Set.iUnion_subset fun δ ↦ (hF_prop ξ (k ξ δ.1)).1)
          (hF_prop ξ (k ξ (b ξ))).1, ?_⟩
        have hIic : #(Set.Iic (δξ ξ)) < κ := Cardinal.mk_Iic_lt_of_isRegular hreg (δξ ξ)
        have hU_lt : #(⋃ δ : Set.Iic (δξ ξ), F ξ (k ξ δ.1)) < κ :=
          (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hIic).mpr
            fun δ ↦ (hF_prop ξ (k ξ δ.1)).2.1
        exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt hreg.aleph0_le hU_lt (hF_prop ξ (k ξ (b ξ))).2.1)
      · exact ⟨Set.empty_subset _, by simpa using hreg.pos⟩
    have hW_sub_𝒱 : ∀ {ξ : κ.ord.ToType} (hξ : ξ ∈ I) {δ : κ.ord.ToType},
        (δ ≤ δξ ξ ∨ δ = b ξ) →
        ∀ z : S, z.1 ∈ W ξ δ → z ∈ ⋃₀ 𝒱 ξ := by
      intro ξ hξ δ hδ z hzW
      have hzG : z ∈ Subtype.val ⁻¹' G ξ (k ξ δ) := by
        change z.1 ∈ G ξ (k ξ δ); rwa [hk ξ δ]
      rw [(hF_prop ξ (k ξ δ)).2.2] at hzG
      obtain ⟨U, hUF, hzU⟩ := Set.mem_sUnion.mp hzG
      refine Set.mem_sUnion.mpr ⟨U, ?_, hzU⟩
      dsimp only [𝒱]; simp only [hξ, ↓reduceIte]
      rcases hδ with hle | rfl
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨δ, hle⟩, hUF⟩)
      · exact Or.inr hUF
    -- Every `z ∈ S` misses `⋃₀ 𝒱 ξ` for fewer than `κ` indices `ξ ∈ I`.
    have hz_miss_I : ∀ z : S, #{ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} < κ := fun z ↦ by
      rcases mem_scaleSet_iff.mp z.2 with ⟨β, hxβ⟩ | hz_small
      · dsimp only at hxβ
        rcases lt_or_ge β α with hβα | hαβ
        · -- Case `β < α`: covered by `W ξ (b ξ)` for all but `< κ` many `ξ ∈ I`.
          let y₀ : Yα := ⟨z, β, hβα, by rw [hxβ, KappaPowerset.ofSet_toSet]⟩
          have hle_bI := hbI (φY y₀) (Set.mem_range_self y₀)
          let g : {ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} →
              {η : κ.ord.ToType | bI η < φY y₀ η} := fun ξ ↦
            ⟨eI.symm ⟨ξ.1, ξ.2.1⟩, by
              change bI (eI.symm ⟨ξ.1, ξ.2.1⟩) < φY y₀ (eI.symm ⟨ξ.1, ξ.2.1⟩)
              by_contra! hle
              have hb_eq : b ξ.1 = bI (eI.symm ⟨ξ.1, ξ.2.1⟩) := by simp [b, ξ.2.1]
              have h_eI : (eI (eI.symm ⟨ξ.1, ξ.2.1⟩)).1 = ξ.1 :=
                congrArg Subtype.val (eI.apply_symm_apply ⟨ξ.1, ξ.2.1⟩)
              have hzW0 : z.1 ∈ W (eI (eI.symm ⟨ξ.1, ξ.2.1⟩)).1
                  (bI (eI.symm ⟨ξ.1, ξ.2.1⟩)) :=
                hφY y₀ (eI.symm ⟨ξ.1, ξ.2.1⟩) _ hle
              have hzW : z.1 ∈ W ξ.1 (b ξ.1) := by rwa [h_eI, ← hb_eq] at hzW0
              exact ξ.2.2 (hW_sub_𝒱 ξ.2.1 (Or.inr rfl) z hzW)⟩
          have hg_inj : Injective g := fun ξ₁ ξ₂ heq ↦ by
            have h0 : eI.symm ⟨ξ₁.1, ξ₁.2.1⟩ = eI.symm ⟨ξ₂.1, ξ₂.2.1⟩ :=
              congrArg (Subtype.val : {η : κ.ord.ToType | bI η < φY y₀ η} → _) heq
            have h1 : (⟨ξ₁.1, ξ₁.2.1⟩ : I) = ⟨ξ₂.1, ξ₂.2.1⟩ := eI.symm.injective h0
            exact Subtype.ext (congrArg (Subtype.val : I → _) h1)
          exact (Cardinal.mk_le_of_injective hg_inj).trans_lt
            (Cardinal.leModSmall_iff.mp hle_bI)
        · -- Case `α ≤ β`: `x α ≤*_κ x β`, and pigeonhole on `[0, a ξ (δξ ξ))` finds a disjoint
          -- block `[a ξ δ, a ξ (δ + 1))` with `δ < δξ ξ`.
          have hαβ_le : Cardinal.LeModSmall κ (x α) (x β) := by
            rcases eq_or_lt_of_le hαβ with rfl | hlt
            · exact Cardinal.leModSmall_refl hreg.pos (x α)
            · exact hx_le α β hlt
          have hsub : {ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} ⊆
              {ξ : κ.ord.ToType | x β ξ < x α ξ} := fun ξ ⟨hξI, hznot⟩ ↦ by
            change x β ξ < x α ξ
            by_contra! hle_αβ
            have hlt_a : a ξ (δξ ξ) < x β ξ := lt_of_lt_of_le hξI hle_αβ
            obtain ⟨δ, hδ_lt, hdisj⟩ := exists_disjoint_interval_of_lt_apply hreg (hx_mono β)
              (ha_norm ξ) (ha_bot ξ) (hδξ_card ξ) hlt_a
            have hz_disj : Disjoint z.1.toSet (Set.Ico (a ξ δ) (a ξ (Order.succ δ))) := by
              rwa [← hxβ]
            exact hznot (hW_sub_𝒱 hξI (Or.inl hδ_lt.le) z (hW_disj ξ z.1 δ hz_disj))
          exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
            (Cardinal.leModSmall_iff.mp hαβ_le)
      · -- Case `z ∈ smallSubsetsSpace κ`: `z.toSet` is bounded below some `γ₀ < κ`.
        obtain ⟨γ₀, hγ₀⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hreg).mpr
          (Cardinal.mem_smallSubsets_iff.mp (mem_smallSubsetsSpace_iff.mp hz_small))
        have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hreg
        obtain ⟨γ₁, hγ₀γ₁⟩ := exists_gt γ₀
        have hsub : {ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} ⊆ Set.Iio γ₁ := by
          intro ξ ⟨hξI, hznot⟩
          rw [Set.mem_Iio]
          by_contra! hγ₁ξ
          have hdisj : Disjoint z.1.toSet (Set.Ico (a ξ ξ) (a ξ (Order.succ ξ))) :=
            Set.disjoint_left.mpr fun t htz htIco ↦
              (((hγ₀ htz).trans_lt hγ₀γ₁).trans_le
                (hγ₁ξ.trans ((ha_norm ξ).strictMono.id_le ξ))).not_ge htIco.1
          exact hznot (hW_sub_𝒱 hξI (Or.inl (hξ_lt_δξ ξ).le) z (hW_disj ξ z.1 ξ hdisj))
        exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_Iio_lt_ord_toType γ₁)
    refine ⟨𝒱, h𝒱_prop, ?_⟩
    let gI : κ.ord.ToType → Set S := fun η ↦ ⋃₀ 𝒱 (eI η).1
    by_cases hcard : #(Set.range fun ξ ↦ ⋃₀ 𝒱 ξ) = κ
    · refine Or.inl ((mem_gammaKappaCovers_iff).mpr
        ⟨fun _ ⟨ξ, hEq⟩ ↦ hEq ▸ isOpen_sUnion fun U hU ↦ (h𝒰 ξ).1 U ((h𝒱_prop ξ).1 hU),
          (isGammaKappaCover_iff).mpr ⟨hcard, fun z ↦ ?_⟩⟩)
      have hsub : {V ∈ Set.range (fun ξ ↦ ⋃₀ 𝒱 ξ) | z ∉ V} ⊆
          insert (∅ : Set S) ((fun ξ ↦ ⋃₀ 𝒱 ξ) '' {ξ | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ}) := by
        rintro _ ⟨⟨ξ, rfl⟩, hz⟩
        dsimp only
        by_cases hξ : ξ ∈ I
        · exact Set.mem_insert_of_mem _ ⟨ξ, ⟨hξ, hz⟩, rfl⟩
        · have hemp : ⋃₀ 𝒱 ξ = ∅ := by simp [𝒱, hξ]
          rw [hemp]; exact Set.mem_insert _ _
      refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt ?_
      exact Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hreg.aleph0_le
        (Cardinal.mk_image_le.trans_lt (hz_miss_I z)) (one_lt_aleph0.trans_le hreg.aleph0_le))
    · refine Or.inr ?_
      have hgI_sub : Set.range gI ⊆ Set.range (fun ξ ↦ ⋃₀ 𝒱 ξ) := by
        rintro _ ⟨η, rfl⟩; exact ⟨(eI η).1, rfl⟩
      have hgI_lt : #(Set.range gI) < κ := (Cardinal.mk_le_mk_of_subset hgI_sub).trans_lt
        (lt_of_le_of_ne (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)) hcard)
      obtain ⟨η₀, hη₀⟩ := exists_cofinal_fiber_of_card_lt_local hreg hgI_lt
      refine ⟨(eI η₀).1, Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
      let M : Set κ.ord.ToType := {η : κ.ord.ToType | z ∉ gI η}
      have hM_lt : #M < κ := by
        let ψM : M → {ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} :=
          fun η ↦ ⟨(eI η.1).1, (eI η.1).2, η.2⟩
        have hψM_inj : Injective ψM := fun η₁ η₂ heq ↦ by
          have h1 : (eI η₁.1).1 = (eI η₂.1).1 :=
            congrArg (Subtype.val : {ξ : κ.ord.ToType | ξ ∈ I ∧ z ∉ ⋃₀ 𝒱 ξ} → _) heq
          exact Subtype.ext (eI.injective (Subtype.ext h1))
        exact (Cardinal.mk_le_of_injective hψM_inj).trans_lt (hz_miss_I z)
      obtain ⟨μ₀, hμ₀⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hreg).mpr hM_lt
      have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hreg
      obtain ⟨μ₁, hμ₀μ₁⟩ := exists_gt μ₀
      obtain ⟨η, hη_eq, hμ₁η⟩ := hη₀ μ₁
      have hzη : z ∈ gI η := by
        by_contra hnot
        exact (hμ₀μ₁.trans_le hμ₁η).not_ge (hμ₀ hnot)
      rwa [hη_eq] at hzη

/-- For every strongly inaccessible cardinal `κ`, there exists a $\mathfrak{b}_\kappa$-scale `X`
whose associated $\mathfrak{b}_\kappa$-scale set `scaleSet κ X` is $\kappa$-Hurewicz. -/
theorem exists_isBoundingScale_scaleSet_isKappaHurewicz (hκ : κ.IsInaccessible) :
    ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsBoundingScale κ X ∧ IsKappaHurewicz κ (scaleSet κ X) := by
  obtain ⟨X, hX⟩ := Cardinal.exists_isBoundingScale hκ.isRegular
  exact ⟨X, hX, isKappaHurewicz_scaleSet hκ hX⟩

end ScaleSetHurewicz

/-! ### 3. $\kappa$-Compact Images in $\kappa$ and $\mathfrak{b}_\kappa$-Concentration -/

section WeaklyCompactConcentration

/-- If `X` is $\kappa$-compact (`κ` regular) and `f : X → κ.ord.ToType` is continuous into the
order topology on `κ.ord.ToType`, then `Set.range f` is $\kappa$-compact in the order topology and
bounded strictly below some `α : κ.ord.ToType`. -/
theorem compact_image_bounded_in_ord (hκ : κ.IsRegular) {X : Type u} [TopologicalSpace X]
    (hX : IsKappaCompact κ X) {f : X → κ.ord.ToType}
    (hf : @Continuous X κ.ord.ToType _ (Preorder.topology κ.ord.ToType) f) :
    (let _ : TopologicalSpace κ.ord.ToType := Preorder.topology κ.ord.ToType
     IsKappaCompact κ (Set.range f)) ∧
      ∃ α : κ.ord.ToType, ∀ x : X, f x < α := by
  refine ⟨?_, hX.exists_forall_lt_of_continuous hκ hf⟩
  let _ : TopologicalSpace κ.ord.ToType := Preorder.topology κ.ord.ToType
  exact hX.image hf

/-- For a weakly compact cardinal `κ` and a $\mathfrak{b}_\kappa$-scale `X`, the
$\mathfrak{b}_\kappa$-scale set `scaleSet κ X` is $\mathfrak{b}_\kappa$-concentrated on
`smallSubsetsSpace κ`. -/
theorem isLambdaConcentratedOn_scaleSet_of_isWeaklyCompactCardinal
    (hκ : κ.IsWeaklyCompactCardinal) {X : Set (Set κ.ord.ToType)}
    (hX : Cardinal.IsBoundingScale κ X) :
    IsLambdaConcentratedOn (Cardinal.kappaBoundingNumber κ)
      (scaleSet κ X) (smallSubsetsSpace κ) := by
  classical
  have hinacc : κ.IsInaccessible := hκ.isInaccessible
  have hreg : κ.IsRegular := hinacc.isRegular
  have hP_comp : IsKappaCompact κ (KappaPowerset κ) := hκ.isKappaCompact_kappaPowerset
  obtain ⟨hX_unbdd, _⟩ := Cardinal.isLambdaUnbounded_of_isBoundingScale hreg hX
  obtain ⟨_, _, hX_lt⟩ := Cardinal.isLambdaUnboundedLarge_iff.mp hX_unbdd
  refine (isLambdaConcentratedOn_iff).mpr
    ⟨smallSubsetsSpace_subset_scaleSet κ X, fun U hUo hQU ↦ ?_⟩
  let K : Set (KappaPowerset κ) := Uᶜ
  have hK_comp : IsKappaCompact κ K := hP_comp.isClosed_subset hUo.isClosed_compl
  have hK_large : ∀ z : K, #z.1.toSet = κ := fun z ↦ by
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
    by_contra! hlt
    exact z.2 (hQU (mem_smallSubsetsSpace_iff.mpr (Cardinal.mem_smallSubsets_iff.mpr hlt)))
  let incl : K → {y : KappaPowerset κ | #y.toSet = κ} := fun z ↦ ⟨z.1, hK_large z⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let eB := largePowersetHomeomorphStrictMonoBaire hreg
  have hbound : ∀ α : κ.ord.ToType,
      ∃ βα : κ.ord.ToType, ∀ z : K, (eB (incl z)).1 α < βα := fun α ↦ by
    let _ : TopologicalSpace κ.ord.ToType := Preorder.topology κ.ord.ToType
    have heval_cont : Continuous (fun z : K ↦ (eB (incl z)).1 α) :=
      (continuous_eval_largePowerset_order hreg α).comp hincl_cont
    exact (compact_image_bounded_in_ord hreg hK_comp heval_cont).2
  choose βf hβf using hbound
  obtain ⟨b, _, hb_ge⟩ := Cardinal.exists_strictMono_ge hreg βf
  have hK_le_b : ∀ z : K, ∀ f : κ.ord.ToType → κ.ord.ToType,
      StrictMono f → Set.range f = z.1.toSet → Cardinal.LeModSmall κ f b := by
    intro z f hf_mono hf_range
    have hzL : z.1.toSet ∈ Cardinal.largeSubsets κ :=
      Cardinal.mem_largeSubsets_iff.mpr (hK_large z)
    have heq_f : f = (eB (incl z)).1.toFun := by
      have h1 := (Cardinal.enumLarge_eq_iff hreg hzL).mpr ⟨hf_mono, hf_range⟩
      have h2 := (Cardinal.enumLarge_eq_iff hreg hzL).mpr
        ⟨strictMono_largePowersetHomeomorphStrictMonoBaire hreg (incl z),
         range_largePowersetHomeomorphStrictMonoBaire hreg (incl z)⟩
      exact h1.symm.trans h2
    rw [heq_f]
    exact Cardinal.leModSmall_of_le hreg.pos fun α ↦ (hβf α z).le.trans (hb_ge α)
  let Wb : Set (Set κ.ord.ToType) :=
    {x ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
      StrictMono f → Set.range f = x → Cardinal.LeModSmall κ f b}
  have hsub_sdiff : scaleSet κ X \ U ⊆ KappaPowerset.ofSet '' Wb := by
    intro z ⟨hzS, hzU⟩
    rcases mem_scaleSet_iff.mp hzS with hzx | hzQ
    · refine ⟨z.toSet, ⟨hzx, fun f hf_mono hf_range ↦
        hK_le_b ⟨z, hzU⟩ f hf_mono hf_range⟩, KappaPowerset.ofSet_toSet z⟩
    · exact False.elim (hzU (hQU hzQ))
  exact ((Cardinal.mk_le_mk_of_subset hsub_sdiff).trans Cardinal.mk_image_le).trans_lt (hX_lt b)

end WeaklyCompactConcentration

end Papers.arxiv_2606_16937
