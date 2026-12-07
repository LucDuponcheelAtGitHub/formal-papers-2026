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

import Papers.arxiv_2606_16937.JumpingSets

/-!
# Solution of the $\kappa$-Hurewicz Problem and Refutation of the $\kappa$-Menger Conjecture

Complete formalization (under standard Lean axioms) of Sections 4 and 5 of `arXiv:2606.16937v1`
on `Topology.KappaPowerset κ` for weakly compact cardinals `κ : Cardinal.{u}`:

1. **Combinatorial characterization and critical cardinality of $\kappa$-Menger spaces**:
   `isKappaMenger_iff_isKappaLindelof_and_not_dominating` and
   `nonKappaProp_isKappaMenger_eq_kappaDominatingNumber`.
2. **Concentration from $\lambda$-unboundedness and the $\kappa$-Menger property**:
   for weakly compact `κ` and `IsLambdaUnboundedLarge κ lam X`,
   `(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` is `lam`-concentrated on
   `smallSubsetsSpace κ` (`isLambdaConcentratedOn_of_isLambdaUnboundedLarge`); for strongly
   inaccessible `κ`, any subspace `S ⊆ KappaPowerset κ` that is
   `kappaDominatingNumber κ`-concentrated on a `≤ κ`-sized subset `Q` is $\kappa$-Menger
   (`isKappaMenger_of_isLambdaConcentratedOn`), yielding
   `isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge`.
3. **Transfinite splitting construction and solution of the $\kappa$-Hurewicz Problem**:
   for any regular `κ`, transfinite recursion over `kappaDominatingNumber κ` produces a family
   `X ⊆ splitSubsets κ` that is `kappaDominatingNumber κ`-unbounded while `{xᶜ | x ∈ X}` is
   unbounded in `largeSubsets κ` (`exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded`).
   When `κ` is weakly compact, `(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` is
   $\kappa$-Menger (`IsKappaMenger`) yet its homeomorphic complement image in `largeSubsets κ` is
   unbounded, so it is not $\kappa$-Hurewicz (`exists_isKappaMenger_and_not_isKappaHurewicz`).
4. **The $\kappa$-Menger Conjecture (`KappaMengerConjecture`) and its refutation**:
   definition of the $\kappa$-Menger Conjecture on `KappaPowerset κ`, existence of a
   $\kappa$-Menger subspace that is not a $K_\kappa$-space
   (`exists_isKappaMenger_and_not_isKKappaSpace`), refutation `not_kappaMengerConjecture` for
   weakly compact `κ`, and the uncountable Bartoszyński–Tsaban $\mathfrak{d}_\kappa$-concentrated
   $\kappa$-Menger construction (`exists_lambdaUnboundedLarge_kappaDominatingNumber`,
   `exists_concentrated_isKappaMenger_subspace`).

## Main declarations

- `Papers.arxiv_2606_16937.isKappaMenger_iff_isKappaLindelof_and_not_dominating`,
  `Papers.arxiv_2606_16937.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber`
- `Papers.arxiv_2606_16937.isLambdaConcentratedOn_of_isLambdaUnboundedLarge`,
  `Papers.arxiv_2606_16937.isKappaMenger_of_isLambdaConcentratedOn`,
  `Papers.arxiv_2606_16937.isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge`
- `Papers.arxiv_2606_16937.exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded`,
  `Papers.arxiv_2606_16937.exists_lambdaUnboundedLarge_kappaDominatingNumber`,
  `Papers.arxiv_2606_16937.exists_isKappaMenger_and_not_isKappaHurewicz`
- `Papers.arxiv_2606_16937.KappaMengerConjecture`,
  `Papers.arxiv_2606_16937.kappaMengerConjecture_def`,
  `Papers.arxiv_2606_16937.kappaMengerConjecture_iff`,
  `Papers.arxiv_2606_16937.exists_isKappaMenger_and_not_isKKappaSpace`,
  `Papers.arxiv_2606_16937.not_kappaMengerConjecture`,
  `Papers.arxiv_2606_16937.exists_concentrated_isKappaMenger_subspace`

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`):
  - Section 4:
    - Proposition 4.2 (L576–580):
      `Papers.arxiv_2606_16937.isKappaMenger_iff_isKappaLindelof_and_not_dominating`.
    - Corollary 4.3 (L582–584):
      `Papers.arxiv_2606_16937.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber`.
    - Lemma 4.15 (L914–929):
      `Papers.arxiv_2606_16937.isLambdaConcentratedOn_of_isLambdaUnboundedLarge`.
    - Corollary 4.16 (L931–934):
      `Papers.arxiv_2606_16937.isKappaMenger_of_isLambdaConcentratedOn`,
      `Papers.arxiv_2606_16937.isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge`.
    - Theorem 4.4 (statement L589–592, proof L936–959):
      `Papers.arxiv_2606_16937.exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded`,
      `Papers.arxiv_2606_16937.exists_isKappaMenger_and_not_isKappaHurewicz`.
  - Section 5 (L961–984):
    - Conjecture 5.1 ($\kappa$-Menger Conjecture, L975–978):
      `Papers.arxiv_2606_16937.KappaMengerConjecture`,
      `Papers.arxiv_2606_16937.kappaMengerConjecture_def`,
      `Papers.arxiv_2606_16937.kappaMengerConjecture_iff`.
    - Refutation of the $\kappa$-Menger Conjecture (L982–983):
      `Papers.arxiv_2606_16937.exists_isKappaMenger_and_not_isKKappaSpace`,
      `Papers.arxiv_2606_16937.not_kappaMengerConjecture`.
    - Uncountable Bartoszyński–Tsaban $\mathfrak{d}_\kappa$-concentrated construction (L980–981):
      `Papers.arxiv_2606_16937.exists_lambdaUnboundedLarge_kappaDominatingNumber`,
      `Papers.arxiv_2606_16937.exists_concentrated_isKappaMenger_subspace`,
      `Papers.arxiv_2606_16937.exists_lambdaUnboundedLarge_kappaDominatingNumber_aleph0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set Topology
open scoped Cardinal Ordinal Topology

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. Characterization and Critical Cardinality of $\kappa$-Menger Spaces -/

section MengerCharacterization

/-- A zero-dimensional $P_\kappa$-space `X` for regular `κ` is $\kappa$-Menger if and only if `X`
is $\kappa$-Lindelöf and no continuous image of `X` into `{x : KappaPowerset κ | #x.toSet = κ}`
is dominating in `largeSubsets κ`. -/
theorem isKappaMenger_iff_isKappaLindelof_and_not_dominating (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] [ZeroDimensionalSpace X]
    [TopologicalSpace.IsPKappaSpace κ X] :
    IsKappaMenger κ X ↔
      IsKappaLindelof κ X ∧ ∀ f : X → {x : KappaPowerset κ | #x.toSet = κ},
        Continuous f →
        ¬ Cardinal.IsDominatingLargeSubsets κ ((fun y ↦ y.1.toSet) '' Set.range f) :=
  Topology.isKappaMenger_iff_isKappaLindelof_and_not_dominating hκ

/-- For strongly inaccessible `κ`, the minimal cardinality of a non-$\kappa$-Menger subspace of
`KappaPowerset κ` equals `Cardinal.kappaDominatingNumber κ` ($\mathfrak{d}_\kappa$). -/
theorem nonKappaProp_isKappaMenger_eq_kappaDominatingNumber (hκ : κ.IsInaccessible) :
    nonKappaProp κ (fun S ↦ IsKappaMenger κ S) = Cardinal.kappaDominatingNumber κ :=
  Topology.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber hκ

end MengerCharacterization

/-! ### 2. Concentration from $\lambda$-Unboundedness and $\kappa$-Menger Subspaces -/

section ConcentrationAndMenger

/-- For a weakly compact cardinal `κ` and a `lam`-unbounded family `X ⊆ largeSubsets κ`, the
subspace `(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` of `KappaPowerset κ` is
`lam`-concentrated on `smallSubsetsSpace κ`. -/
theorem isLambdaConcentratedOn_of_isLambdaUnboundedLarge (hκ : κ.IsWeaklyCompactCardinal)
    {lam : Cardinal.{u}} {X : Set (Set κ.ord.ToType)}
    (hX : Cardinal.IsLambdaUnboundedLarge κ lam X) :
    IsLambdaConcentratedOn lam
      ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ) (smallSubsetsSpace κ) := by
  have hreg : κ.IsRegular := hκ.isInaccessible.isRegular
  rw [isLambdaConcentratedOn_iff]
  refine ⟨Set.subset_union_right, fun U hU_open hQ_sub ↦ ?_⟩
  let F : Set (KappaPowerset κ) := Uᶜ
  have hF_compact : IsKappaCompact κ F :=
    hκ.isKappaCompact_kappaPowerset.isClosed_subset hU_open.isClosed_compl
  have hF_large : ∀ y : F, #y.1 = κ := fun y ↦ by
    have hnotQ : y.1 ∉ smallSubsetsSpace κ := fun hQ ↦ y.2 (hQ_sub hQ)
    rw [mem_smallSubsetsSpace_iff, mem_smallSubsets_iff, not_lt] at hnotQ
    exact le_antisymm ((Cardinal.mk_set_le y.1.toSet).trans_eq (Cardinal.mk_ord_toType κ)) hnotQ
  let φ : F → {z : KappaPowerset κ | #z = κ} := fun y ↦ ⟨y.1, hF_large y⟩
  have hφ_cont : Continuous φ := continuous_subtype_val.subtype_mk _
  have heval_cont : ∀ α : κ.ord.ToType,
      @Continuous F κ.ord.ToType _ (Preorder.topology κ.ord.ToType)
        (fun y ↦ (largePowersetHomeomorphStrictMonoBaire hreg (φ y)).1 α) := fun α ↦
    @Continuous.comp F {z : KappaPowerset κ | #z = κ} κ.ord.ToType _ _
      (Preorder.topology κ.ord.ToType) _ _
      (Topology.continuous_eval_largePowerset_order hreg α) hφ_cont
  choose β hβ using fun α ↦
    hF_compact.exists_forall_lt_of_continuous hreg (heval_cont α)
  obtain ⟨g, _, hg_ge⟩ := Cardinal.exists_strictMono_ge hreg β
  have hsub : (((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ) \ U : Set (KappaPowerset κ)) ⊆
      KappaPowerset.ofSet '' {s ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = s → Cardinal.LeModSmall κ f g} := by
    rintro p ⟨hp_mem, hp_notU⟩
    have hpX : p ∈ KappaPowerset.ofSet '' X :=
      hp_mem.resolve_right fun hpQ ↦ hp_notU (hQ_sub hpQ)
    obtain ⟨s, hsX, rfl⟩ := hpX
    refine ⟨s, ⟨hsX, fun f hf_mono hf_range ↦ ?_⟩, rfl⟩
    let y : F := ⟨KappaPowerset.ofSet s, hp_notU⟩
    let f₀ : κ.ord.ToType → κ.ord.ToType :=
      (largePowersetHomeomorphStrictMonoBaire hreg (φ y)).1
    have hf₀_mono : StrictMono f₀ :=
      Topology.strictMono_largePowersetHomeomorphStrictMonoBaire hreg (φ y)
    have hf₀_range : Set.range f₀ = s := by
      simp [f₀, φ, y, KappaPowerset.toSet_ofSet]
    have hfeq : f = f₀ :=
      (StrictMono.range_inj_of_wellFoundedLT hf_mono hf₀_mono).mp (hf_range.trans hf₀_range.symm)
    exact Cardinal.leModSmall_of_le hreg.pos fun α ↦
      hfeq ▸ ((hβ α y).le.trans (hg_ge α))
  calc #(((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ) \ U : Set (KappaPowerset κ))
      ≤ #(KappaPowerset.ofSet '' {s ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
          StrictMono f → Set.range f = s → Cardinal.LeModSmall κ f g}) :=
        Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #{s ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
          StrictMono f → Set.range f = s → Cardinal.LeModSmall κ f g} :=
        Cardinal.mk_image_le
    _ < lam := (Cardinal.isLambdaUnboundedLarge_iff.mp hX).2.2 g

/-- For strongly inaccessible `κ`, every subspace `S ⊆ KappaPowerset κ` that is
`kappaDominatingNumber κ`-concentrated on a subset `Q ⊆ S` with `#Q ≤ κ` is $\kappa$-Menger. -/
theorem isKappaMenger_of_isLambdaConcentratedOn (hκ : κ.IsInaccessible)
    {S Q : Set (KappaPowerset κ)} (hQcard : #Q ≤ κ)
    (hconc : IsLambdaConcentratedOn (Cardinal.kappaDominatingNumber κ) S Q) :
    IsKappaMenger κ S := by
  classical
  have hreg : κ.IsRegular := hκ.isRegular
  have hQS : Q ⊆ S := (isLambdaConcentratedOn_iff.mp hconc).1
  have hconc_open := (isLambdaConcentratedOn_iff.mp hconc).2
  have hMenger_lt : ∀ T : Set (KappaPowerset κ),
      #T < Cardinal.kappaDominatingNumber κ → IsKappaMenger κ T := fun T hT ↦
    Topology.forall_of_mk_lt_nonKappaProp (fun S ↦ IsKappaMenger κ S)
      ((Topology.nonKappaProp_isKappaMenger_eq_kappaDominatingNumber hκ).symm ▸ hT)
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · have hS_lt : #S < Cardinal.kappaDominatingNumber κ := by
      simpa using hconc_open ∅ isOpen_empty (Set.empty_subset _)
    exact hMenger_lt S hS_lt
  · rw [isKappaMenger_iff, hasKappaSmallSelection_iff]
    intro 𝒰 h𝒰
    have hsplit_card : #(κ.ord.ToType ⊕ κ.ord.ToType) = #(κ.ord.ToType) := by
      rw [mk_sum, mk_ord_toType, Cardinal.lift_id, Cardinal.add_eq_left hreg.aleph0_le le_rfl]
    let splitEquiv : κ.ord.ToType ⊕ κ.ord.ToType ≃ κ.ord.ToType :=
      Classical.choice (Cardinal.eq.mp hsplit_card)
    have hQ_le_ord : #Q ≤ #(κ.ord.ToType) := by rwa [mk_ord_toType]
    obtain ⟨embQ⟩ := (Cardinal.le_def _ _).mp hQ_le_ord
    have : Nonempty Q := hQne.to_subtype
    let q : κ.ord.ToType → Q := Function.invFun embQ
    have hq_surj : Surjective q := Function.invFun_surjective embQ.injective
    have hchooseV₀ : ∀ ξ : κ.ord.ToType,
        ∃ V ∈ 𝒰 (splitEquiv (Sum.inl ξ)), (⟨(q ξ).1, hQS (q ξ).2⟩ : S) ∈ V := fun ξ ↦ by
      have hcov := (Set.isOpenCover_iff.mp (h𝒰 (splitEquiv (Sum.inl ξ)))).2
      exact Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (⟨(q ξ).1, hQS (q ξ).2⟩ : S))
    choose V₀ hV₀_mem hV₀_q using hchooseV₀
    have hV₀_open : ∀ ξ, IsOpen (V₀ ξ) := fun ξ ↦
      (Set.isOpenCover_iff.mp (h𝒰 (splitEquiv (Sum.inl ξ)))).1 (V₀ ξ) (hV₀_mem ξ)
    choose W₀ hW₀_open hW₀_eq using fun ξ ↦ isOpen_induced_iff.mp (hV₀_open ξ)
    let W : Set (KappaPowerset κ) := ⋃ ξ : κ.ord.ToType, W₀ ξ
    have hW_open : IsOpen W := isOpen_iUnion hW₀_open
    have hQW : Q ⊆ W := fun x hx ↦ by
      obtain ⟨ξ, hξ⟩ := hq_surj ⟨x, hx⟩
      have hxV : (⟨x, hQS hx⟩ : S) ∈ V₀ ξ := by
        have hqeq : (q ξ).1 = x := congrArg Subtype.val hξ
        simpa [hqeq] using hV₀_q ξ
      rw [← hW₀_eq ξ] at hxV
      exact Set.mem_iUnion.mpr ⟨ξ, hxV⟩
    let T : Set (KappaPowerset κ) := S \ W
    have hTS : T ⊆ S := Set.sdiff_subset
    have hTMenger : IsKappaMenger κ T := hMenger_lt T (hconc_open W hW_open hQW)
    let ι : T → S := Set.inclusion hTS
    have hι_cont : Continuous ι := continuous_inclusion hTS
    let 𝒰T : κ.ord.ToType → Set (Set T) :=
      fun ξ ↦ (fun V : Set S ↦ ι ⁻¹' V) '' 𝒰 (splitEquiv (Sum.inr ξ))
    have h𝒰T : ∀ ξ, (𝒰T ξ).IsOpenCover := fun ξ ↦ by
      obtain ⟨hUo, hUcov⟩ := Set.isOpenCover_iff.mp (h𝒰 (splitEquiv (Sum.inr ξ)))
      refine Set.isOpenCover_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun t ↦ ?_⟩
      · rintro _ ⟨V, hV, rfl⟩; exact (hUo V hV).preimage hι_cont
      · obtain ⟨V, hV, htV⟩ := Set.mem_sUnion.mp (hUcov.symm ▸ Set.mem_univ (ι t))
        exact Set.mem_sUnion.mpr ⟨ι ⁻¹' V, ⟨V, hV, rfl⟩, htV⟩
    obtain ⟨𝒱T, h𝒱T_sub, h𝒱T_cov⟩ :=
      (hasKappaSmallSelection_iff.mp (isKappaMenger_iff.mp hTMenger)) 𝒰T h𝒰T
    have hlift : ∀ (ξ : κ.ord.ToType) (A : 𝒱T ξ),
        ∃ V ∈ 𝒰 (splitEquiv (Sum.inr ξ)), ι ⁻¹' V = A.1 := fun ξ A ↦
      (h𝒱T_sub ξ).1 A.2
    choose liftV hliftV_mem hliftV_eq using hlift
    let 𝒱₁ : κ.ord.ToType → Set (Set S) := fun ξ ↦ Set.range (liftV ξ)
    let 𝒱 : κ.ord.ToType → Set (Set S) := fun α ↦
      match splitEquiv.symm α with
      | Sum.inl ξ => {V₀ ξ}
      | Sum.inr ξ => 𝒱₁ ξ
    refine ⟨𝒱, fun α ↦ ?_, Set.isOpenCover_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩⟩
    · set s := splitEquiv.symm α
      have hs : splitEquiv s = α := splitEquiv.apply_symm_apply α
      rw [← hs]
      dsimp only [𝒱]
      rw [splitEquiv.symm_apply_apply]
      rcases s with ξ | ξ
      · exact ⟨Set.singleton_subset_iff.mpr (hV₀_mem ξ),
          by rw [mk_singleton]; exact one_lt_aleph0.trans_le hreg.aleph0_le⟩
      · exact ⟨Set.range_subset_iff.mpr (hliftV_mem ξ),
          Cardinal.mk_range_le.trans_lt (h𝒱T_sub ξ).2⟩
    · rintro V hV
      obtain ⟨α, hVα⟩ := Set.mem_iUnion.mp hV
      set s := splitEquiv.symm α
      have hs : splitEquiv s = α := splitEquiv.apply_symm_apply α
      rw [← hs] at hVα
      dsimp only [𝒱] at hVα
      rw [splitEquiv.symm_apply_apply] at hVα
      rcases s with ξ | ξ
      · rw [Set.mem_singleton_iff.mp hVα]; exact hV₀_open ξ
      · obtain ⟨A, rfl⟩ := hVα
        exact (Set.isOpenCover_iff.mp (h𝒰 (splitEquiv (Sum.inr ξ)))).1 _ (hliftV_mem ξ A)
    · by_cases hxW : x.1 ∈ W
      · obtain ⟨ξ, hxW₀⟩ := Set.mem_iUnion.mp hxW
        have hxV₀ : x ∈ V₀ ξ := by rw [← hW₀_eq ξ]; exact hxW₀
        refine Set.mem_sUnion.mpr ⟨V₀ ξ, Set.mem_iUnion.mpr ⟨splitEquiv (Sum.inl ξ), ?_⟩, hxV₀⟩
        dsimp only [𝒱]
        rw [splitEquiv.symm_apply_apply]
        exact Set.mem_singleton _
      · let t : T := ⟨x.1, ⟨x.2, hxW⟩⟩
        have ht_univ : t ∈ ⋃₀ (⋃ ξ, 𝒱T ξ) :=
          (Set.isOpenCover_iff.mp h𝒱T_cov).2.symm ▸ Set.mem_univ t
        obtain ⟨Aset, hAset, htA⟩ := Set.mem_sUnion.mp ht_univ
        obtain ⟨ξ, hAξ⟩ := Set.mem_iUnion.mp hAset
        let A : 𝒱T ξ := ⟨Aset, hAξ⟩
        have hx_lift : x ∈ liftV ξ A := by
          have ht' : t ∈ ι ⁻¹' liftV ξ A := by rwa [hliftV_eq ξ A]
          exact ht'
        refine Set.mem_sUnion.mpr
          ⟨liftV ξ A, Set.mem_iUnion.mpr ⟨splitEquiv (Sum.inr ξ), ?_⟩, hx_lift⟩
        dsimp only [𝒱]
        rw [splitEquiv.symm_apply_apply]
        exact Set.mem_range_self A

/-- For a weakly compact cardinal `κ` and a `kappaDominatingNumber κ`-unbounded family
`X ⊆ largeSubsets κ`, the subspace `(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` is both
`kappaDominatingNumber κ`-concentrated on `smallSubsetsSpace κ` and $\kappa$-Menger. -/
theorem isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge
    (hκ : κ.IsWeaklyCompactCardinal) {X : Set (Set κ.ord.ToType)}
    (hX : Cardinal.IsLambdaUnboundedLarge κ (Cardinal.kappaDominatingNumber κ) X) :
    IsLambdaConcentratedOn (Cardinal.kappaDominatingNumber κ)
        ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ) (smallSubsetsSpace κ) ∧
      IsKappaMenger κ
        ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  have hconc := isLambdaConcentratedOn_of_isLambdaUnboundedLarge hκ hX
  exact ⟨hconc, isKappaMenger_of_isLambdaConcentratedOn hκ.isInaccessible
    (mk_smallSubsetsSpace_eq hκ.isInaccessible).le hconc⟩

end ConcentrationAndMenger

/-! ### 3. Transfinite Splitting Construction and the $\kappa$-Hurewicz Problem -/

section HurewiczProblem

private lemma compl_mem_largeSubsets_of_mem_smallSubsets (hκ : κ.IsRegular)
    {s : Set κ.ord.ToType} (hs : s ∈ Cardinal.smallSubsets κ) :
    sᶜ ∈ Cardinal.largeSubsets κ := by
  rw [mem_largeSubsets_iff]
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
  by_contra! hlt
  have huniv : s ∪ sᶜ = (Set.univ : Set κ.ord.ToType) := Set.union_compl_self s
  have hcard : #(Set.univ : Set κ.ord.ToType) < κ := by
    rw [← huniv]
    exact (Cardinal.mk_union_le s sᶜ).trans_lt
      (Cardinal.add_lt_of_lt hκ.aleph0_le (mem_smallSubsets_iff.mp hs) hlt)
  rw [Cardinal.mk_univ, Cardinal.mk_ord_toType] at hcard
  exact hcard.false

/-- For any regular cardinal `κ`, transfinite recursion over `kappaDominatingNumber κ` produces a
family `X ⊆ splitSubsets κ` that is `kappaDominatingNumber κ`-unbounded in `largeSubsets κ` while
the family `{xᶜ | x ∈ X}` of complements is not bounded in `largeSubsets κ`. -/
theorem exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded (hκ : κ.IsRegular) :
    ∃ X : Set (Set κ.ord.ToType),
      X ⊆ Cardinal.splitSubsets κ ∧
      Cardinal.IsLambdaUnboundedLarge κ (Cardinal.kappaDominatingNumber κ) X ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ ((fun s : Set κ.ord.ToType ↦ sᶜ) '' X) := by
  classical
  let lam : Cardinal.{u} := Cardinal.kappaDominatingNumber κ
  have hκ_lt_lam : κ < lam :=
    (Cardinal.kappa_lt_kappaBoundingNumber hκ).trans_le
      (Cardinal.kappaBoundingNumber_le_kappaDominatingNumber hκ)
  have hlam_inf : ℵ₀ ≤ lam := hκ.aleph0_le.trans hκ_lt_lam.le
  obtain ⟨D, hDdom, hDcard⟩ := Cardinal.exists_isDominatingLargeSubsets_card_eq hκ
  have hDsub : D ⊆ Cardinal.largeSubsets κ := (Cardinal.isDominatingLargeSubsets_iff.mp hDdom).1
  let eD : lam.ord.ToType ≃ D :=
    Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hDcard]))
  let d : lam.ord.ToType → Set κ.ord.ToType := fun α ↦ (eD α).1
  have hd_large : ∀ α, d α ∈ Cardinal.largeSubsets κ := fun α ↦ hDsub (eD α).2
  have hIic_lt : ∀ α : lam.ord.ToType, #(Set.Iic α) < lam := fun α ↦ by
    have hlt := Cardinal.mk_Iic_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      (by rw [Cardinal.mk_ord_toType]; exact hlam_inf)
    rwa [Cardinal.mk_ord_toType] at hlt
  let Good := fun (α : lam.ord.ToType) (ih : ∀ β < α, Set κ.ord.ToType) ↦
    ∀ β (hβ : β < α), ih β hβ ∈ Cardinal.largeSubsets κ
  have hstep_aux : ∀ (α : lam.ord.ToType) (ih : ∀ β < α, Set κ.ord.ToType), Good α ih →
      ∃ (s : Set κ.ord.ToType) (hs : s ∈ Cardinal.splitSubsets κ),
        (∀ y, y ∈ (d '' Set.Iic α) ∪ Set.range (fun β : Set.Iio α ↦ ih β.1 β.2) →
          ∀ (hyl : y ∈ Cardinal.largeSubsets κ),
            ¬ Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hs.1) (Cardinal.enumLarge hκ hyl)) ∧
        ¬ Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hs.2)
          (Cardinal.enumLarge hκ (hd_large α)) := fun α ih hgood ↦ by
    let Yα : Set (Set κ.ord.ToType) :=
      (d '' Set.Iic α) ∪ Set.range (fun β : Set.Iio α ↦ ih β.1 β.2)
    have hYα_sub : Yα ⊆ Cardinal.largeSubsets κ := by
      rintro _ (⟨γ, _, rfl⟩ | ⟨⟨γ, hγ⟩, rfl⟩)
      · exact hd_large γ
      · exact hgood γ hγ
    have hYα_card : #Yα < lam := by
      have h1 : #(d '' Set.Iic α) < lam := Cardinal.mk_image_le.trans_lt (hIic_lt α)
      have h2 : #(Set.range (fun β : Set.Iio α ↦ ih β.1 β.2)) < lam :=
        Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α)
      exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hlam_inf h1 h2)
    obtain ⟨s, hs, hY, hc⟩ := exists_splitSubset_not_leModSmall hκ hYα_sub hYα_card (hd_large α)
    exact ⟨s, hs, fun y hy _ ↦ hY y hy, hc⟩
  let step : ∀ (α : lam.ord.ToType) (ih : ∀ β < α, Set κ.ord.ToType), Set κ.ord.ToType :=
    fun α ih ↦ if h : Good α ih then (hstep_aux α ih h).choose else Set.univ
  let x : lam.ord.ToType → Set κ.ord.ToType := WellFoundedLT.fix step
  have hx_prop : ∀ α : lam.ord.ToType,
      ∃ hx : x α ∈ Cardinal.splitSubsets κ,
        (∀ β ≤ α, ¬ Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx.1)
          (Cardinal.enumLarge hκ (hd_large β))) ∧
        (∀ β (hβ : β < α) (hβl : x β ∈ Cardinal.largeSubsets κ),
          ¬ Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx.1) (Cardinal.enumLarge hκ hβl)) ∧
        ¬ Cardinal.LeModSmall κ (Cardinal.enumLarge hκ hx.2)
          (Cardinal.enumLarge hκ (hd_large α)) := fun α ↦ by
    induction α using WellFoundedLT.induction with | ind α IH =>
    have hgood : Good α (fun β _ ↦ x β) := fun β hβ ↦ (IH β hβ).choose.1
    have hxeq : x α = (hstep_aux α (fun β _ ↦ x β) hgood).choose := by
      rw [show x α = step α (fun β _ ↦ x β) from WellFoundedLT.fix_eq step α]
      simp only [step, hgood, ↓reduceDIte]
    obtain ⟨hs, hY, hc⟩ := (hstep_aux α (fun β _ ↦ x β) hgood).choose_spec
    have hx : x α ∈ Cardinal.splitSubsets κ := hxeq.symm ▸ hs
    have he₁ : Cardinal.enumLarge hκ hx.1 = Cardinal.enumLarge hκ hs.1 :=
      (Cardinal.enumLarge_eq_iff hκ hx.1).mpr
        ⟨Cardinal.strictMono_enumLarge hκ hs.1,
          (Cardinal.range_enumLarge hκ hs.1).trans hxeq.symm⟩
    have he₂ : Cardinal.enumLarge hκ hx.2 = Cardinal.enumLarge hκ hs.2 :=
      (Cardinal.enumLarge_eq_iff hκ hx.2).mpr
        ⟨Cardinal.strictMono_enumLarge hκ hs.2,
          (Cardinal.range_enumLarge hκ hs.2).trans (congrArg compl hxeq.symm)⟩
    refine ⟨hx, fun β hβα ↦ ?_, fun β hβα hβl ↦ ?_, ?_⟩
    · rw [he₁]; exact hY (d β) (Or.inl ⟨β, hβα, rfl⟩) (hd_large β)
    · rw [he₁]; exact hY (x β) (Or.inr ⟨⟨β, hβα⟩, rfl⟩) hβl
    · rw [he₂]; exact hc
  have hx_split : ∀ α, x α ∈ Cardinal.splitSubsets κ := fun α ↦ (hx_prop α).choose
  have hx_inj : Injective x := fun α β heq ↦ by
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exfalso
      apply (hx_prop β).choose_spec.2.1 α hlt (hx_split α).1
      have henum : Cardinal.enumLarge hκ (hx_split β).1 = Cardinal.enumLarge hκ (hx_split α).1 := by
        apply (Cardinal.enumLarge_eq_iff hκ (hx_split β).1).mpr
        exact ⟨Cardinal.strictMono_enumLarge hκ (hx_split α).1,
          (Cardinal.range_enumLarge hκ (hx_split α).1).trans heq⟩
      rw [henum]
      exact Cardinal.leModSmall_refl hκ.pos _
    · rfl
    · exfalso
      apply (hx_prop α).choose_spec.2.1 β hgt (hx_split β).1
      have henum : Cardinal.enumLarge hκ (hx_split α).1 = Cardinal.enumLarge hκ (hx_split β).1 := by
        apply (Cardinal.enumLarge_eq_iff hκ (hx_split α).1).mpr
        exact ⟨Cardinal.strictMono_enumLarge hκ (hx_split β).1,
          (Cardinal.range_enumLarge hκ (hx_split β).1).trans heq.symm⟩
      rw [henum]
      exact Cardinal.leModSmall_refl hκ.pos _
  let X : Set (Set κ.ord.ToType) := Set.range x
  have hX_split : X ⊆ Cardinal.splitSubsets κ := by rintro _ ⟨α, rfl⟩; exact hx_split α
  have hX_large : X ⊆ Cardinal.largeSubsets κ :=
    hX_split.trans (Cardinal.splitSubsets_subset_largeSubsets κ)
  have hX_card : #X = lam := by
    rw [Cardinal.mk_range_eq x hx_inj, Cardinal.mk_ord_toType]
  refine ⟨X, hX_split, Cardinal.isLambdaUnboundedLarge_iff.mpr ⟨hX_large, hX_card.ge, fun g ↦ ?_⟩,
    fun hbdd ↦ ?_⟩
  · obtain ⟨s, hsD, hgs⟩ := (Cardinal.isDominatingLargeSubsets_iff.mp hDdom).2 g
    obtain ⟨α₀, hα₀⟩ := eD.surjective ⟨s, hsD⟩
    have hsd : d α₀ = s := congrArg Subtype.val hα₀
    have hgd : Cardinal.LeModSmall κ g (Cardinal.enumLarge hκ (hd_large α₀)) :=
      hgs _ (Cardinal.strictMono_enumLarge hκ (hd_large α₀))
        ((Cardinal.range_enumLarge hκ (hd_large α₀)).trans hsd)
    have hsub : {s' ∈ X | ∀ f : κ.ord.ToType → κ.ord.ToType,
        StrictMono f → Set.range f = s' → Cardinal.LeModSmall κ f g} ⊆ x '' Set.Iio α₀ := by
      rintro _ ⟨⟨β, rfl⟩, hβg⟩
      refine ⟨β, ?_, rfl⟩
      by_contra hnotlt
      have hle : Cardinal.LeModSmall κ (Cardinal.enumLarge hκ (hx_split β).1) g :=
        hβg _ (Cardinal.strictMono_enumLarge hκ (hx_split β).1)
          (Cardinal.range_enumLarge hκ (hx_split β).1)
      exact (hx_prop β).choose_spec.1 α₀ (not_lt.mp hnotlt)
        (Cardinal.leModSmall_trans hκ.aleph0_le hle hgd)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      (Cardinal.mk_image_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α₀))
  · obtain ⟨_, b, hb⟩ := Cardinal.isBoundedLargeSubsets_iff.mp hbdd
    obtain ⟨s, hsD, hbs⟩ := (Cardinal.isDominatingLargeSubsets_iff.mp hDdom).2 b
    obtain ⟨α₀, hα₀⟩ := eD.surjective ⟨s, hsD⟩
    have hsd : d α₀ = s := congrArg Subtype.val hα₀
    have hbd : Cardinal.LeModSmall κ b (Cardinal.enumLarge hκ (hd_large α₀)) :=
      hbs _ (Cardinal.strictMono_enumLarge hκ (hd_large α₀))
        ((Cardinal.range_enumLarge hκ (hd_large α₀)).trans hsd)
    have hcb : Cardinal.LeModSmall κ (Cardinal.enumLarge hκ (hx_split α₀).2) b :=
      hb ((x α₀)ᶜ) ⟨x α₀, ⟨α₀, rfl⟩, rfl⟩ _
        (Cardinal.strictMono_enumLarge hκ (hx_split α₀).2)
        (Cardinal.range_enumLarge hκ (hx_split α₀).2)
    exact (hx_prop α₀).choose_spec.2.2 (Cardinal.leModSmall_trans hκ.aleph0_le hcb hbd)

/-- Solution of the $\kappa$-Hurewicz Problem: for every weakly compact cardinal `κ`, there exists
a subspace `S : Set (KappaPowerset κ)` that is $\kappa$-Menger (`IsKappaMenger κ S`) and not
$\kappa$-Hurewicz (`¬ IsKappaHurewicz κ S`). -/
theorem exists_isKappaMenger_and_not_isKappaHurewicz (hκ : κ.IsWeaklyCompactCardinal) :
    ∃ S : Set (KappaPowerset κ), IsKappaMenger κ S ∧ ¬ IsKappaHurewicz κ S := by
  have hreg : κ.IsRegular := hκ.isInaccessible.isRegular
  obtain ⟨X, hX_split, hX_unb, hX_compl_unb⟩ :=
    exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded hreg
  let S : Set (KappaPowerset κ) := (KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ
  have hSMenger : IsKappaMenger κ S :=
    (isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge hκ hX_unb).2
  refine ⟨S, hSMenger, fun hSHur ↦ hX_compl_unb ?_⟩
  have := KappaPowerset.subtype_zeroDimensionalSpace hreg S
  have := KappaPowerset.subtype_isPKappaSpace hreg S
  let φ := kappaPowersetComplHomeomorph κ
  have hcompl_large : ∀ p : S, #(φ p.1).toSet = κ := by
    rintro ⟨p, hpX | hpQ⟩
    · obtain ⟨s, hsX, rfl⟩ := hpX
      rw [kappaPowersetComplHomeomorph_apply, KappaPowerset.toSet_compl, KappaPowerset.toSet_ofSet]
      exact (hX_split hsX).2
    · rw [kappaPowersetComplHomeomorph_apply, KappaPowerset.toSet_compl]
      exact compl_mem_largeSubsets_of_mem_smallSubsets hreg (mem_smallSubsetsSpace_iff.mp hpQ)
  let f : S → {z : KappaPowerset κ | #z.toSet = κ} := fun p ↦ ⟨φ p.1, hcompl_large p⟩
  have hf_cont : Continuous f := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  have hbdd_img :=
    ((Topology.isKappaHurewicz_iff_isKappaLindelof_and_bounded hreg).mp hSHur).2 f hf_cont
  obtain ⟨himg_large, b, hb⟩ := Cardinal.isBoundedLargeSubsets_iff.mp hbdd_img
  refine Cardinal.isBoundedLargeSubsets_iff.mpr ⟨?_, b, fun c hc g hg_mono hg_range ↦ ?_⟩
  · rintro _ ⟨s, hsX, rfl⟩; exact (hX_split hsX).2
  · obtain ⟨s, hsX, rfl⟩ := hc
    have hmem : sᶜ ∈ (fun y : {z : KappaPowerset κ | #z.toSet = κ} ↦ y.1.toSet) '' Set.range f := by
      refine ⟨f ⟨KappaPowerset.ofSet s, Or.inl ⟨s, hsX, rfl⟩⟩, Set.mem_range_self _, ?_⟩
      simp [f, φ, KappaPowerset.toSet_compl, KappaPowerset.toSet_ofSet]
    exact hb (sᶜ) hmem g hg_mono hg_range

end HurewiczProblem

/-! ### 4. The $\kappa$-Menger Conjecture and its Refutation -/

section MengerConjecture

/-- The $\kappa$-Menger Conjecture on `KappaPowerset κ`: a subspace of `KappaPowerset κ` is a
$K_\kappa$-space if and only if it is $\kappa$-Menger. -/
def KappaMengerConjecture (κ : Cardinal.{u}) : Prop :=
  ∀ S : Set (KappaPowerset κ), IsKKappaSpace κ S ↔ IsKappaMenger κ S

/-- Unfolding equation for `KappaMengerConjecture`. -/
theorem kappaMengerConjecture_def (κ : Cardinal.{u}) :
    KappaMengerConjecture κ =
      (∀ S : Set (KappaPowerset κ), IsKKappaSpace κ S ↔ IsKappaMenger κ S) := by
  rfl

/-- Equivalence characterization of `KappaMengerConjecture`. -/
@[simp, grind =]
theorem kappaMengerConjecture_iff :
    KappaMengerConjecture κ ↔
      ∀ S : Set (KappaPowerset κ), IsKKappaSpace κ S ↔ IsKappaMenger κ S := by
  rfl

/-- For every weakly compact cardinal `κ`, there exists a $\kappa$-Menger subspace of
`KappaPowerset κ` that is not a $K_\kappa$-space. -/
theorem exists_isKappaMenger_and_not_isKKappaSpace (hκ : κ.IsWeaklyCompactCardinal) :
    ∃ S : Set (KappaPowerset κ), IsKappaMenger κ S ∧ ¬ IsKKappaSpace κ S := by
  obtain ⟨S, hSM, hnotH⟩ := exists_isKappaMenger_and_not_isKappaHurewicz hκ
  exact ⟨S, hSM, fun hSK ↦ hnotH (hSK.isKappaHurewicz hκ.isInaccessible.isRegular)⟩

/-- Refutation of the $\kappa$-Menger Conjecture for every weakly compact cardinal `κ`. -/
theorem not_kappaMengerConjecture (hκ : κ.IsWeaklyCompactCardinal) :
    ¬ KappaMengerConjecture κ := by
  intro hconj
  obtain ⟨S, hSM, hnotK⟩ := exists_isKappaMenger_and_not_isKKappaSpace hκ
  exact hnotK ((kappaMengerConjecture_iff.mp hconj S).mpr hSM)

/-- For every regular cardinal `κ`, transfinite induction yields a
`kappaDominatingNumber κ`-unbounded family `X ⊆ splitSubsets κ` (the uncountable analogue of the
Bartoszyński–Tsaban family). -/
theorem exists_lambdaUnboundedLarge_kappaDominatingNumber (hκ : κ.IsRegular) :
    ∃ X : Set (Set κ.ord.ToType),
      X ⊆ Cardinal.splitSubsets κ ∧
      Cardinal.IsLambdaUnboundedLarge κ (Cardinal.kappaDominatingNumber κ) X := by
  obtain ⟨X, hX_split, hX_unb, _⟩ :=
    exists_splitSubsets_isLambdaUnboundedLarge_compl_unbounded hκ
  exact ⟨X, hX_split, hX_unb⟩

/-- Uncountable Bartoszyński–Tsaban construction: for every weakly compact cardinal `κ`, there
exists `X ⊆ splitSubsets κ` such that `(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` is
`kappaDominatingNumber κ`-concentrated on `smallSubsetsSpace κ` and $\kappa$-Menger. -/
theorem exists_concentrated_isKappaMenger_subspace (hκ : κ.IsWeaklyCompactCardinal) :
    ∃ X : Set (Set κ.ord.ToType),
      X ⊆ Cardinal.splitSubsets κ ∧
      IsLambdaConcentratedOn (Cardinal.kappaDominatingNumber κ)
        ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ) (smallSubsetsSpace κ) ∧
      IsKappaMenger κ
        ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  obtain ⟨X, hX_split, hX_unb⟩ :=
    exists_lambdaUnboundedLarge_kappaDominatingNumber hκ.isInaccessible.isRegular
  exact ⟨X, hX_split, isLambdaConcentratedOn_and_isKappaMenger_of_isLambdaUnboundedLarge hκ hX_unb⟩

/-- Concrete specialization at `κ = ℵ₀`: there exists a `kappaDominatingNumber ℵ₀`-unbounded
splitting family on `(ℵ₀).ord.ToType`. -/
theorem exists_lambdaUnboundedLarge_kappaDominatingNumber_aleph0 :
    ∃ X : Set (Set (ℵ₀ : Cardinal.{u}).ord.ToType),
      X ⊆ Cardinal.splitSubsets (ℵ₀ : Cardinal.{u}) ∧
      Cardinal.IsLambdaUnboundedLarge (ℵ₀ : Cardinal.{u})
        (Cardinal.kappaDominatingNumber (ℵ₀ : Cardinal.{u})) X :=
  exists_lambdaUnboundedLarge_kappaDominatingNumber Cardinal.isRegular_aleph0

end MengerConjecture

end Papers.arxiv_2606_16937
