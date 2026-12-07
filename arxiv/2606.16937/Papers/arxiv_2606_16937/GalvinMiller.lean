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

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Combinatorics
public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Selections

/-!
# The Generalized Galvin–Miller Lemma

Formalization (under standard Lean axioms) of the generalized Galvin–Miller lemma and its
interval-partition and containment preliminaries for a strongly inaccessible cardinal
`κ : Cardinal.{u}` on `Topology.KappaPowerset κ` and `Cardinal.smallSubsets κ`, corresponding to
Section 2 of `arXiv:2606.16937v1`.

Strictly increasing, continuous, and normal functions on `κ.ord.ToType` are represented directly by
Mathlib's `StrictMono` and `Order.IsNormal`, and the containment fact for $\kappa$-covers is
reused from `Topology.IsKappaCover.card_containing_ge`.

## Main declarations

- `Papers.arxiv_2606_16937.iUnion_Ico_succ_eq_Ici_of_isNormal`: for a normal function `f` on
  `κ.ord.ToType` with regular `κ` and minimum element `α₀`,
  `⋃ α, Set.Ico (f α) (f (Order.succ α)) = Set.Ici (f α₀)`.
- `Papers.arxiv_2606_16937.biUnion_Iio_Ico_succ_eq_Ico_of_isNormal`: bounded initial-segment
  partition `⋃ α ∈ Set.Iio δ, Set.Ico (f α) (f (Order.succ α)) = Set.Ico (f α₀) (f δ)`.
- `Papers.arxiv_2606_16937.biUnion_Iio_Ico_succ_eq_Iio_of_isNormal`: when `f α₀ = α₀`,
  `⋃ α ∈ Set.Iio δ, Set.Ico (f α) (f (Order.succ α)) = Set.Iio (f δ)`.
- `Papers.arxiv_2606_16937.smallSubsetsSpace`: the subspace
  `Q_κ = {x : KappaPowerset κ | x.toSet ∈ smallSubsets κ}` of `Topology.KappaPowerset κ`, with
  `smallSubsetsSpace_def`, `mem_smallSubsetsSpace_iff`, `ofSet_mem_smallSubsetsSpace_iff`, and
  `mk_smallSubsetsSpace_eq`.
- `Papers.arxiv_2606_16937.card_containing_ge_of_small_cover`: containment fact for ambient
  families of subsets of `KappaPowerset κ` whose traces form a $\kappa$-cover of
  `smallSubsetsSpace κ`.
- `Papers.arxiv_2606_16937.galvinMiller_of_forall_small_card_containing`: general Galvin–Miller
  construction for any open family `𝒰` in `KappaPowerset κ` in which every `< κ`-sized subfamily
  of `smallSubsets κ` is contained in at least `κ`-many members of `𝒰`.
- `Papers.arxiv_2606_16937.galvinMiller_of_omegaKappaCover`: the Galvin–Miller lemma for open
  $\kappa$-covers of `smallSubsetsSpace κ` (including `Ω_κ(Q_κ)`).
- `Papers.arxiv_2606_16937.galvinMiller_of_gammaKappaCover`: the Galvin–Miller lemma for open
  $\gamma_\kappa$-covers covering `smallSubsetsSpace κ`.

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`), Section 2:
  - Strictly increasing, continuous, and normal functions on `κ`: Mathlib's `StrictMono` and
    `Order.IsNormal`.
  - Remark 2.2 (following the definition of normal functions):
    `Papers.arxiv_2606_16937.iUnion_Ico_succ_eq_Ici_of_isNormal`,
    `Papers.arxiv_2606_16937.biUnion_Iio_Ico_succ_eq_Ico_of_isNormal`,
    `Papers.arxiv_2606_16937.biUnion_Iio_Ico_succ_eq_Iio_of_isNormal`.
  - Definition $\mathsf{Q}_\kappa := [\kappa]^{<\kappa}$ as a subspace of $\mathcal{P}(\kappa)$:
    `Papers.arxiv_2606_16937.smallSubsetsSpace` (and `Cardinal.smallSubsets`).
  - Fact 2.4: `Topology.IsKappaCover.card_containing_ge` and ambient
    version `Papers.arxiv_2606_16937.card_containing_ge_of_small_cover`.
  - Lemma 2.3 (Galvin–Miller):
    `Papers.arxiv_2606_16937.galvinMiller_of_omegaKappaCover` (derived from
    `Papers.arxiv_2606_16937.galvinMiller_of_forall_small_card_containing`, together with the
    $\gamma_\kappa$-cover variant `Papers.arxiv_2606_16937.galvinMiller_of_gammaKappaCover`).
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set Topology
open scoped Topology

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Interval Partitions by Normal Functions -/

section NormalPartitions

/-- For regular `κ`, a normal function `f : κ.ord.ToType → κ.ord.ToType`, and the minimum element
`α₀` of `κ.ord.ToType`, the half-open intervals `[f α, f (Order.succ α))` partition `[f α₀, ∞)`. -/
theorem iUnion_Ico_succ_eq_Ici_of_isNormal (hκ : κ.IsRegular)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : Order.IsNormal f)
    {α₀ : κ.ord.ToType} (hα₀ : IsMin α₀) :
    ⋃ α : κ.ord.ToType, Set.Ico (f α) (f (Order.succ α)) = Set.Ici (f α₀) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  have hbot : α₀ = ⊥ := hα₀.eq_bot
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  refine ⟨fun ⟨α, hle, _⟩ ↦ ?_, fun hx ↦ hf.exists_map_le_lt_map_succ (hbot ▸ hx)⟩
  exact (hf.monotone (hbot ▸ bot_le)).trans hle

/-- For regular `κ`, a normal function `f : κ.ord.ToType → κ.ord.ToType`, the minimum element `α₀`
of `κ.ord.ToType`, and any `δ : κ.ord.ToType`, the intervals `[f α, f (Order.succ α))` for `α < δ`
partition `[f α₀, f δ)`. -/
theorem biUnion_Iio_Ico_succ_eq_Ico_of_isNormal (hκ : κ.IsRegular)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : Order.IsNormal f)
    {α₀ : κ.ord.ToType} (hα₀ : IsMin α₀) (δ : κ.ord.ToType) :
    ⋃ α ∈ Set.Iio δ, Set.Ico (f α) (f (Order.succ α)) = Set.Ico (f α₀) (f δ) := by
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  have hbot : α₀ = ⊥ := hα₀.eq_bot
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_Ico, exists_prop]
  refine ⟨fun ⟨α, hαδ, hle, hlt⟩ ↦ ?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · exact ⟨(hf.monotone (hbot ▸ bot_le)).trans hle,
      hlt.trans_le (hf.monotone (Order.succ_le_of_lt hαδ))⟩
  · obtain ⟨α, hαle, hαlt⟩ := hf.exists_map_le_lt_map_succ (hbot ▸ hle)
    refine ⟨α, ?_, hαle, hαlt⟩
    exact hf.strictMono.lt_iff_lt.mp (hαle.trans_lt hlt)

/-- For regular `κ`, a normal function `f : κ.ord.ToType → κ.ord.ToType` fixing the minimum element
`α₀` of `κ.ord.ToType`, and any `δ : κ.ord.ToType`, the intervals `[f α, f (Order.succ α))` for
`α < δ` partition `Set.Iio (f δ)`. -/
theorem biUnion_Iio_Ico_succ_eq_Iio_of_isNormal (hκ : κ.IsRegular)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : Order.IsNormal f)
    {α₀ : κ.ord.ToType} (hα₀ : IsMin α₀) (hf₀ : f α₀ = α₀) (δ : κ.ord.ToType) :
    ⋃ α ∈ Set.Iio δ, Set.Ico (f α) (f (Order.succ α)) = Set.Iio (f δ) := by
  rw [biUnion_Iio_Ico_succ_eq_Ico_of_isNormal hκ hf hα₀ δ, hf₀]
  ext x
  simp only [Set.mem_Ico, Set.mem_Iio, and_iff_right_iff_imp]
  exact fun _ ↦ le_of_not_gt hα₀.not_lt

end NormalPartitions

/-! ### 2. The Subspace `Q_κ` and Ambient Containment -/

section SmallSubsetsSpace

variable (κ) in
/-- The subspace `Q_κ = {x : KappaPowerset κ | x.toSet ∈ Cardinal.smallSubsets κ}` of
`KappaPowerset κ` consisting of subsets of `κ.ord.ToType` of cardinality `< κ`. -/
def smallSubsetsSpace : Set (KappaPowerset κ) :=
  {x : KappaPowerset κ | x.toSet ∈ Cardinal.smallSubsets κ}

/-- Unfolding equation for `smallSubsetsSpace`. -/
theorem smallSubsetsSpace_def (κ : Cardinal.{u}) :
    smallSubsetsSpace κ = {x : KappaPowerset κ | x.toSet ∈ Cardinal.smallSubsets κ} := by
  rfl

/-- Membership characterization for `smallSubsetsSpace`. -/
@[simp, grind =]
theorem mem_smallSubsetsSpace_iff {x : KappaPowerset κ} :
    x ∈ smallSubsetsSpace κ ↔ x.toSet ∈ Cardinal.smallSubsets κ := by
  rfl

/-- `KappaPowerset.ofSet s ∈ smallSubsetsSpace κ` iff `s ∈ Cardinal.smallSubsets κ`. -/
@[grind =]
theorem ofSet_mem_smallSubsetsSpace_iff {s : Set κ.ord.ToType} :
    KappaPowerset.ofSet s ∈ smallSubsetsSpace κ ↔ s ∈ Cardinal.smallSubsets κ := by
  rfl

/-- For strongly inaccessible `κ`, `#(smallSubsetsSpace κ) = κ`. -/
theorem mk_smallSubsetsSpace_eq (hκ : κ.IsInaccessible) :
    #(smallSubsetsSpace κ) = κ := by
  have hbij : #(smallSubsetsSpace κ) = #(Cardinal.smallSubsets κ) :=
    Cardinal.mk_congr
      { toFun := fun x ↦ ⟨x.1.toSet, x.2⟩
        invFun := fun s ↦ ⟨KappaPowerset.ofSet s.1, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hbij, Cardinal.mk_smallSubsets_eq hκ]

/-- Ambient containment fact: for regular `κ`, if `𝒰` is a family of subsets of `KappaPowerset κ`
whose traces on `smallSubsetsSpace κ` form a $\kappa$-cover of `smallSubsetsSpace κ`, then every
`A ⊆ Cardinal.smallSubsets κ` with `#A < κ` has `KappaPowerset.ofSet '' A` contained in at least
`κ`-many sets in `𝒰`. -/
theorem card_containing_ge_of_small_cover (hκ : κ.IsRegular)
    {𝒰 : Set (Set (KappaPowerset κ))}
    (hcov : IsKappaCover κ
      ((fun U : Set (KappaPowerset κ) ↦ (Subtype.val : smallSubsetsSpace κ → _) ⁻¹' U) '' 𝒰))
    {A : Set (Set κ.ord.ToType)} (hAsub : A ⊆ Cardinal.smallSubsets κ) (hAcard : #A < κ) :
    κ ≤ #{U ∈ 𝒰 | KappaPowerset.ofSet '' A ⊆ U} := by
  let A' : Set (smallSubsetsSpace κ) := {x : smallSubsetsSpace κ | x.1.toSet ∈ A}
  have hA'card : #A' < κ := by
    let ψ : A' → A := fun x ↦ ⟨x.1.1.toSet, x.2⟩
    have hψ : Injective ψ := fun x y hxy ↦ by
      apply Subtype.ext; apply Subtype.ext; apply KappaPowerset.ext
      intro α
      have hset : x.1.1.toSet = y.1.1.toSet := congrArg Subtype.val hxy
      exact Set.ext_iff.mp hset α
    exact (Cardinal.mk_le_of_injective hψ).trans_lt hAcard
  have htrace := hcov.card_containing_ge hκ hA'card
  let φ : {U ∈ 𝒰 | KappaPowerset.ofSet '' A ⊆ U} →
      {V ∈ (fun U : Set (KappaPowerset κ) ↦ Subtype.val ⁻¹' U) '' 𝒰 | A' ⊆ V} :=
    fun U ↦ ⟨Subtype.val ⁻¹' U.1, ⟨U.1, U.2.1, rfl⟩, fun x hx ↦ U.2.2 ⟨x.1.toSet, hx, rfl⟩⟩
  have hφ_surj : Surjective φ := by
    rintro ⟨V, ⟨U, hU, rfl⟩, hA'V⟩
    refine ⟨⟨U, hU, ?_⟩, Subtype.ext rfl⟩
    rintro _ ⟨s, hsA, rfl⟩
    exact hA'V (show (⟨KappaPowerset.ofSet s, hAsub hsA⟩ : smallSubsetsSpace κ) ∈ A' from hsA)
  exact htrace.trans (Cardinal.mk_le_of_surjective hφ_surj)

end SmallSubsetsSpace

/-! ### 3. The Generalized Galvin–Miller Lemma -/

section GalvinMiller

/-- Core generalized Galvin–Miller lemma: for strongly inaccessible `κ`, if `𝒰` is a family of open
subsets of `KappaPowerset κ` such that every `< κ`-sized subfamily `A ⊆ Cardinal.smallSubsets κ`
has `KappaPowerset.ofSet '' A` contained in at least `κ`-many elements of `𝒰`, then there exist a
normal function `a : κ.ord.ToType → κ.ord.ToType` fixing the minimum element and an injective
sequence `U : κ.ord.ToType → Set (KappaPowerset κ)` in `𝒰` such that for every
`x : KappaPowerset κ` and `α : κ.ord.ToType`, if
`Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α)))`, then `x ∈ U α`. -/
theorem galvinMiller_of_forall_small_card_containing (hκ : κ.IsInaccessible)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cont : ∀ A : Set (Set κ.ord.ToType), A ⊆ Cardinal.smallSubsets κ → #A < κ →
      κ ≤ #{U ∈ 𝒰 | KappaPowerset.ofSet '' A ⊆ U}) :
    ∃ (a : κ.ord.ToType → κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
      Order.IsNormal a ∧ (∀ α₀, IsMin α₀ → a α₀ = α₀) ∧
      Injective U ∧ (∀ α, U α ∈ 𝒰) ∧
      ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
        Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α))) → x ∈ U α := by
  classical
  have hreg : κ.IsRegular := hκ.isRegular
  have : NoMaxOrder κ.ord.ToType := noMaxOrder_ord_toType hreg
  have : Nonempty κ.ord.ToType := nonempty_ord_toType_of_isRegular hreg
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  let S (γ : κ.ord.ToType) : Set (Set κ.ord.ToType) := {s : Set κ.ord.ToType | s ⊆ Set.Iio γ}
  have hS_small : ∀ γ : κ.ord.ToType, S γ ⊆ Cardinal.smallSubsets κ := fun γ s hs ↦
    (Cardinal.mk_le_mk_of_subset hs).trans_lt (Cardinal.mk_Iio_lt_ord_toType γ)
  have hS_card : ∀ γ : κ.ord.ToType, #(S γ) < κ := fun γ ↦
    Cardinal.mk_setOf_subset_Iio_lt hκ γ
  -- Choose `U_γ` avoiding a `< κ`-sized forbidden family `F` and containing `ofSet '' S γ`.
  have hchooseU : ∀ (γ : κ.ord.ToType) (F : Set (Set (KappaPowerset κ))), #F < κ →
      ∃ V ∈ 𝒰, V ∉ F ∧ KappaPowerset.ofSet '' S γ ⊆ V := fun γ F hF ↦ by
    have hge := h𝒰_cont (S γ) (hS_small γ) (hS_card γ)
    by_contra! hall
    have hsub : {V ∈ 𝒰 | KappaPowerset.ofSet '' S γ ⊆ V} ⊆ F := fun V ⟨hV𝒰, hVsub⟩ ↦ by
      by_contra hVF
      exact hall V hV𝒰 hVF hVsub
    exact hge.not_gt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hF)
  -- Given `γ` and open `V` containing `ofSet '' S γ`, choose `γ' > γ` such that every `x`
  -- disjoint from `[γ, γ')` lies in `V`.
  have hchooseNext : ∀ (γ : κ.ord.ToType) (V : Set (KappaPowerset κ)),
      IsOpen V → KappaPowerset.ofSet '' S γ ⊆ V →
      ∃ γ' : κ.ord.ToType, γ < γ' ∧
        ∀ x : KappaPowerset κ, Disjoint x.toSet (Set.Ico γ γ') → x ∈ V := fun γ V hVo hVsub ↦ by
    have hex : ∀ s : S γ, ∃ α : κ.ord.ToType, γ < α ∧ powersetCyl s.1 α ⊆ V := fun s ↦
      exists_powersetCyl_subset_of_isOpen hreg hVo
        (hVsub ⟨s.1, s.2, rfl⟩) γ
    choose αs hγlt hcyl using hex
    have hne : (Set.range αs).Nonempty :=
      ⟨αs ⟨∅, Set.empty_subset _⟩, ⟨⟨∅, Set.empty_subset _⟩, rfl⟩⟩
    have hbdd : BddAbove (Set.range αs) :=
      (Cardinal.bddAbove_iff_mk_lt_of_isRegular hreg).mpr
        (Cardinal.mk_range_le.trans_lt (hS_card γ))
    refine ⟨sSup (Set.range αs), ?_, fun x hdisj ↦ ?_⟩
    · exact (hγlt ⟨∅, Set.empty_subset _⟩).trans_le
        (le_csSup hbdd ⟨⟨∅, Set.empty_subset _⟩, rfl⟩)
    · let s : S γ := ⟨x.toSet ∩ Set.Iio γ, Set.inter_subset_right⟩
      have hα_le : αs s ≤ sSup (Set.range αs) := le_csSup hbdd ⟨s, rfl⟩
      refine hcyl s ?_
      rw [mem_powersetCyl_iff]
      ext ξ
      simp only [s, Set.mem_inter_iff, Set.mem_Iio]
      refine ⟨fun ⟨hξx, hξα⟩ ↦ ⟨⟨hξx, ?_⟩, hξα⟩, fun ⟨⟨hξx, _⟩, hξα⟩ ↦ ⟨hξx, hξα⟩⟩
      by_contra! hγξ
      exact Set.disjoint_left.mp hdisj hξx ⟨hγξ, hξα.trans_le hα_le⟩
  -- Simultaneous transfinite recursion producing `(a α, next α, U α)`.
  let R := κ.ord.ToType × κ.ord.ToType × Set (KappaPowerset κ)
  let stepA : ∀ (α : κ.ord.ToType), (∀ β < α, R) → κ.ord.ToType := fun α ih ↦
    if IsMin α then ⊥
    else if h : ∃ β, Order.succ β = α then
      (ih h.choose (by
        have hlt := Order.lt_succ_of_not_isMax (not_isMax h.choose)
        rwa [h.choose_spec] at hlt)).2.1
    else sSup (Set.range fun β : Set.Iio α ↦ (ih β.1 β.2).1)
  let stepF : ∀ (α : κ.ord.ToType), (∀ β < α, R) → Set (Set (KappaPowerset κ)) := fun α ih ↦
    Set.range fun β : Set.Iio α ↦ (ih β.1 β.2).2.2
  have hstepF_card : ∀ (α : κ.ord.ToType) (ih : ∀ β < α, R), #(stepF α ih) < κ := fun α _ ↦
    Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α)
  let step : ∀ (α : κ.ord.ToType), (∀ β < α, R) → R := fun α ih ↦
    let hU := hchooseU (stepA α ih) (stepF α ih) (hstepF_card α ih)
    let hN := hchooseNext (stepA α ih) hU.choose (h𝒰_open hU.choose hU.choose_spec.1)
      hU.choose_spec.2.2
    (stepA α ih, hN.choose, hU.choose)
  let recFun : κ.ord.ToType → R := WellFoundedLT.fix step
  let a : κ.ord.ToType → κ.ord.ToType := fun α ↦ (recFun α).1
  let nextA : κ.ord.ToType → κ.ord.ToType := fun α ↦ (recFun α).2.1
  let U : κ.ord.ToType → Set (KappaPowerset κ) := fun α ↦ (recFun α).2.2
  have hrec : ∀ α, recFun α = step α (fun β _ ↦ recFun β) := fun α ↦ WellFoundedLT.fix_eq step α
  have ha_eq : ∀ α, a α = stepA α (fun β _ ↦ recFun β) := fun α ↦ congrArg Prod.fst (hrec α)
  have hU_eq : ∀ α, U α = (hchooseU (stepA α (fun β _ ↦ recFun β))
      (stepF α (fun β _ ↦ recFun β)) (hstepF_card α (fun β _ ↦ recFun β))).choose := fun α ↦
    congrArg (fun p : R ↦ p.2.2) (hrec α)
  have hnext_eq : ∀ α, nextA α = (hchooseNext (stepA α (fun β _ ↦ recFun β))
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose
      (h𝒰_open _ (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.1)
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.2.2).choose := fun α ↦
    congrArg (fun p : R ↦ p.2.1) (hrec α)
  have ha_bot : ∀ α₀, IsMin α₀ → a α₀ = α₀ := fun α₀ hα₀ ↦ by
    rw [ha_eq α₀]; dsimp only [stepA]; simp only [hα₀, ↓reduceIte]; exact hα₀.eq_bot.symm
  have ha_succ : ∀ β, a (Order.succ β) = nextA β := fun β ↦ by
    have hnmin : ¬ IsMin (Order.succ β) := fun hmin ↦
      (Order.lt_succ_of_not_isMax (not_isMax β)).not_ge (hmin (Order.le_succ β))
    have hex : ∃ γ, Order.succ γ = Order.succ β := ⟨β, rfl⟩
    rw [ha_eq (Order.succ β)]; dsimp only [stepA]; simp only [hnmin, ↓reduceIte, hex, ↓reduceDIte]
    have hch : hex.choose = β :=
      (strictMono_succ_ord_toType hreg.aleph0_le).injective hex.choose_spec
    exact congrArg nextA hch
  have ha_lt_next : ∀ α, a α < nextA α := fun α ↦ by
    rw [ha_eq α, hnext_eq α]
    exact (hchooseNext (stepA α (fun β _ ↦ recFun β))
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose
      (h𝒰_open _ (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.1)
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.2.2).choose_spec.1
  have hU_mem : ∀ α, U α ∈ 𝒰 := fun α ↦ by
    rw [hU_eq α]
    exact (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
      (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.1
  have hU_notMem : ∀ α β, β < α → U α ≠ U β := fun α β hβα heq ↦ by
    have hnot := (hchooseU (stepA α (fun γ _ ↦ recFun γ)) (stepF α (fun γ _ ↦ recFun γ))
      (hstepF_card α (fun γ _ ↦ recFun γ))).choose_spec.2.1
    rw [← hU_eq α] at hnot
    exact hnot ⟨⟨β, hβα⟩, heq.symm⟩
  have hU_inj : Injective U := fun α β heq ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (hU_notMem β α hlt heq.symm)
    · rfl
    · exact False.elim (hU_notMem α β hgt heq)
  have hdisj_mem : ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
      Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α))) → x ∈ U α := fun x α hdisj ↦ by
    rw [ha_succ α, ha_eq α, hnext_eq α] at hdisj
    rw [hU_eq α]
    exact (hchooseNext (stepA α (fun β _ ↦ recFun β))
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose
      (h𝒰_open _ (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.1)
      (hchooseU (stepA α (fun β _ ↦ recFun β)) (stepF α (fun β _ ↦ recFun β))
        (hstepF_card α (fun β _ ↦ recFun β))).choose_spec.2.2).choose_spec.2 x hdisj
  have ha_lim : ∀ {α : κ.ord.ToType}, Order.IsSuccLimit α → IsLUB (a '' Set.Iio α) (a α) := by
    intro α hlim
    have hnex : ¬ ∃ β, Order.succ β = α := fun ⟨β, hβ⟩ ↦
      Order.not_isSuccPrelimit_succ β (hβ.symm ▸ hlim.isSuccPrelimit)
    rw [ha_eq α]; dsimp only [stepA]; simp only [hlim.not_isMin, ↓reduceIte, hnex, ↓reduceDIte]
    have hrange : Set.range (fun β : Set.Iio α ↦ a β.1) = a '' Set.Iio α := by
      ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, Subtype.exists, exists_prop]
    rw [hrange]
    have hne : (a '' Set.Iio α).Nonempty := hlim.nonempty_Iio.image a
    have hbdd : BddAbove (a '' Set.Iio α) :=
      (Cardinal.bddAbove_iff_mk_lt_of_isRegular hreg).mpr
        (Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α))
    exact isLUB_csSup hne hbdd
  have ha_norm : Order.IsNormal a :=
    Order.IsNormal.of_succ_lt (fun α ↦ by rw [ha_succ α]; exact ha_lt_next α) ha_lim
  exact ⟨a, U, ha_norm, ha_bot, hU_inj, hU_mem, hdisj_mem⟩

/-- Generalized Galvin–Miller lemma for open $\kappa$-covers of `smallSubsetsSpace κ`:
if `κ` is strongly inaccessible and `𝒰` is a family of open subsets of `KappaPowerset κ` whose
traces on `smallSubsetsSpace κ` form a $\kappa$-cover of `smallSubsetsSpace κ`, then there exist a
normal function `a : κ.ord.ToType → κ.ord.ToType` fixing the minimum element and an injective
sequence `U : κ.ord.ToType → Set (KappaPowerset κ)` in `𝒰` such that for every
`x : KappaPowerset κ` and `α : κ.ord.ToType`, if
`Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α)))`, then `x ∈ U α`. -/
theorem galvinMiller_of_omegaKappaCover (hκ : κ.IsInaccessible)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : IsKappaCover κ
      ((fun U : Set (KappaPowerset κ) ↦ (Subtype.val : smallSubsetsSpace κ → _) ⁻¹' U) '' 𝒰)) :
    ∃ (a : κ.ord.ToType → κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
      Order.IsNormal a ∧ (∀ α₀, IsMin α₀ → a α₀ = α₀) ∧
      Injective U ∧ (∀ α, U α ∈ 𝒰) ∧
      ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
        Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α))) → x ∈ U α :=
  galvinMiller_of_forall_small_card_containing hκ h𝒰_open
    fun _ hAsub hAcard ↦ card_containing_ge_of_small_cover hκ.isRegular h𝒰_cov hAsub hAcard

/-- Generalized Galvin–Miller lemma for open $\gamma_\kappa$-covers of `smallSubsetsSpace κ`:
if `κ` is strongly inaccessible and `𝒰` is a family of open subsets of `KappaPowerset κ` with
`#𝒰 = κ` such that every `q ∈ smallSubsetsSpace κ` misses `< κ`-many sets in `𝒰`, then there
exist a normal function `a : κ.ord.ToType → κ.ord.ToType` fixing the minimum element and an
injective sequence `U : κ.ord.ToType → Set (KappaPowerset κ)` in `𝒰` such that for every
`x : KappaPowerset κ` and `α : κ.ord.ToType`, if
`Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α)))`, then `x ∈ U α`. -/
theorem galvinMiller_of_gammaKappaCover (hκ : κ.IsInaccessible)
    {𝒰 : Set (Set (KappaPowerset κ))} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_card : #𝒰 = κ)
    (h𝒰_gam : ∀ q ∈ smallSubsetsSpace κ, #{U ∈ 𝒰 | q ∉ U} < κ) :
    ∃ (a : κ.ord.ToType → κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
      Order.IsNormal a ∧ (∀ α₀, IsMin α₀ → a α₀ = α₀) ∧
      Injective U ∧ (∀ α, U α ∈ 𝒰) ∧
      ∀ (x : KappaPowerset κ) (α : κ.ord.ToType),
        Disjoint x.toSet (Set.Ico (a α) (a (Order.succ α))) → x ∈ U α := by
  refine galvinMiller_of_forall_small_card_containing hκ h𝒰_open fun A hAsub hAcard ↦ ?_
  have hmiss : #{U ∈ 𝒰 | ¬ (KappaPowerset.ofSet '' A ⊆ U)} < κ := by
    have hsub : {U ∈ 𝒰 | ¬ (KappaPowerset.ofSet '' A ⊆ U)} ⊆
        ⋃ s : A, {U ∈ 𝒰 | KappaPowerset.ofSet s.1 ∉ U} := by
      intro U ⟨hU𝒰, hnot⟩
      rw [Set.not_subset] at hnot
      obtain ⟨_, ⟨s, hsA, rfl⟩, hsU⟩ := hnot
      exact Set.mem_iUnion.mpr ⟨⟨s, hsA⟩, hU𝒰, hsU⟩
    refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt ?_
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ.isRegular hAcard).mpr
      fun s ↦ h𝒰_gam (KappaPowerset.ofSet s.1) (hAsub s.2)
  by_contra! hlt
  have hcov : 𝒰 ⊆ {U ∈ 𝒰 | KappaPowerset.ofSet '' A ⊆ U} ∪
      {U ∈ 𝒰 | ¬ (KappaPowerset.ofSet '' A ⊆ U)} := fun U hU ↦ by
    by_cases h : KappaPowerset.ofSet '' A ⊆ U
    · exact Or.inl ⟨hU, h⟩
    · exact Or.inr ⟨hU, h⟩
  have hlt𝒰 : #𝒰 < κ := (Cardinal.mk_le_mk_of_subset hcov).trans_lt
    ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ.isRegular.aleph0_le hlt hmiss))
  exact hlt𝒰.ne h𝒰_card

end GalvinMiller

end Papers.arxiv_2606_16937
