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

import Papers.arxiv_2606_16937.GammaSpace

/-!
# Nontrivial Spaces with the $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ Property

Formalization (under standard Lean axioms) of Section 7 of `arXiv:2606.16937v1`, constructing
nontrivial subspaces of `Topology.KappaPowerset κ` satisfying the selection principle
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ from unbounded $\kappa$-towers indexed by
`(Cardinal.kappaBoundingNumber κ).ord`, proving the existence of such towers under
$\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$, and establishing the non-initial ordinal tower
counterexamples for both Section 6 and Section 7:

1. **Main $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ theorem**: for strongly inaccessible
   `κ` and every unbounded $\kappa$-tower sequence
   `x : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType`, the subspace
   `(KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ` satisfies
   `HasKappaSingleSelection κ (gammaKappaCovers κ _) (gammaKappaCovers κ _)`
   (`hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace`), together with its corollary
   when `Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ`
   (`exists_gammaSingleSelection_tower_of_t_eq_b`).
2. **Unbounded $\kappa$-towers from $\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$**: for uncountable
   regular `κ`, if `Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ`, then a
   $\mathfrak{b}_\kappa$-scale yields an unbounded $\kappa$-tower sequence of order type
   `(Cardinal.kappaBoundingNumber κ).ord` (`exists_unbounded_kappaTowerSeq_of_b_lt_d`,
   `exists_unbounded_kappaTower_of_b_lt_d`, and `exists_gammaSingleSelection_tower_of_b_lt_d`).
3. **Counterexamples for non-initial ordinal tower indexing**: whenever any unbounded
   $\kappa$-tower of cardinality $\mathfrak{b}_\kappa$ (resp. $\mathfrak{p}_\kappa$) exists for
   strongly inaccessible `κ`, concatenating a boundedly-padded tower copy over limit ordinals with
   an unbounded tower copy over successor ordinals along order type
   $\mathrm{ord}(\mathfrak{b}_\kappa) + \mathrm{ord}(\mathfrak{b}_\kappa)$ produces an unbounded
   $\kappa$-tower `W` of cardinality $\mathfrak{b}_\kappa$ (resp. $\mathfrak{p}_\kappa$) for which
   `(KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ` fails to be $\kappa$-Hurewicz, fails
   $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$, and fails to be a $\gamma_\kappa$-space
   (`exists_unbounded_kappaTower_not_isKappaHurewicz`,
   `exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace`).

## Main declarations

- `Papers.arxiv_2606_16937.hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace`,
  `Papers.arxiv_2606_16937.exists_gammaSingleSelection_tower_of_t_eq_b`
- `Papers.arxiv_2606_16937.exists_unbounded_kappaTowerSeq_of_b_lt_d`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_of_b_lt_d`,
  `Papers.arxiv_2606_16937.exists_gammaSingleSelection_tower_of_b_lt_d`
- `Papers.arxiv_2606_16937.exists_unbounded_kappaTowerSeq_of_exists_card_eq_b`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_not_isKappaHurewicz`,
  `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace`

## Source correspondence

- `HBS_v1.tex` (`arXiv:2606.16937v1`), Section 7:
  - Theorem 7.1 (L1327–1390):
    `Papers.arxiv_2606_16937.hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace`.
  - Remark following Theorem 7.1 (L1391–1392):
    `Papers.arxiv_2606_16937.exists_gammaSingleSelection_tower_of_t_eq_b`.
  - Lemma 7.2 (L1396–1420):
    `Papers.arxiv_2606_16937.exists_unbounded_kappaTowerSeq_of_b_lt_d`,
    `Papers.arxiv_2606_16937.exists_unbounded_kappaTower_of_b_lt_d`,
    `Papers.arxiv_2606_16937.exists_gammaSingleSelection_tower_of_b_lt_d`.

## Formalization Notes

- In `arXiv:2606.16937v1`, Section 7 (L1327–1333, parallel to Section 6 Theorem 6.3) states
  the main theorem for an unbounded $\kappa$-tower $X$ of size $\mathfrak{b}_\kappa$ while its
  proof writes $X = \{x_\alpha : \alpha < \mathfrak{b}_\kappa\}$ and uses $|X_\delta| <
  \mathfrak{b}_\kappa$ for every proper initial segment $X_\delta$. Theorem
  `hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace` states the result for towers
  indexed by `(Cardinal.kappaBoundingNumber κ).ord` (which Lemma 7.2 produces directly via
  `exists_unbounded_kappaTowerSeq_of_b_lt_d`), and
  `exists_unbounded_kappaTower_not_isKappaHurewicz` together with
  `exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace` show that if arbitrary ordinal
  tower indices $\lambda$ with $|X| = \mathfrak{b}_\kappa$ (resp. $|X| = \mathfrak{p}_\kappa$) are
  allowed, then $X \cup \mathsf{Q}_\kappa$ can fail to be $\kappa$-Hurewicz,
  $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$, and $\gamma_\kappa$; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_16937

open Cardinal Function Order Ordinal Set Topology
open scoped Cardinal Ordinal Topology

universe u

variable {κ : Cardinal.{u}}

/-! ### 1. The $\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$ Theorem for Unbounded Towers -/

section GammaSingleSelectionTower

/-- Main theorem of Section 7: for strongly inaccessible `κ` and any unbounded $\kappa$-tower
sequence `x : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType`, the subspace
`S = (KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ` of `KappaPowerset κ` satisfies
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$. -/
theorem hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace (hκ : κ.IsInaccessible)
    {x : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType}
    (hx : Cardinal.IsKappaTowerSeq κ x)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x)) :
    HasKappaSingleSelection κ
      (gammaKappaCovers κ
        ((KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)))
      (gammaKappaCovers κ
        ((KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ))) := by
  classical
  let B := Cardinal.kappaBoundingNumber κ
  obtain ⟨hB_reg, hκ_lt_B⟩ := Cardinal.isRegular_kappaBoundingNumber hκ.isRegular
  have : NoMaxOrder B.ord.ToType := Cardinal.noMaxOrder_ord_toType hB_reg
  have : Nonempty B.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hB_reg
  let := WellFoundedLT.toOrderBot B.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot B.ord.ToType
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ.isRegular
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ.isRegular
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let S : Set (KappaPowerset κ) := (KappaPowerset.ofSet '' Set.range x) ∪ smallSubsetsSpace κ
  rw [hasKappaSingleSelection_iff]
  intro 𝒰 h𝒰
  have hlift : ∀ (α : κ.ord.ToType) (W : 𝒰 α), ∃ V : Set (KappaPowerset κ),
      IsOpen V ∧ (Subtype.val : S → KappaPowerset κ) ⁻¹' V = W.1 := fun α W ↦
    isOpen_induced_iff.mp ((mem_gammaKappaCovers_iff.mp (h𝒰 α)).1 W.1 W.2)
  choose liftW hliftW_open hliftW_eq using hlift
  have hliftW_inj : ∀ α, Injective (liftW α) := fun α W₁ W₂ heq ↦ Subtype.ext <| by
    rw [← hliftW_eq α W₁, ← hliftW_eq α W₂, heq]
  let 𝒱 : κ.ord.ToType → Set (Set (KappaPowerset κ)) := fun α ↦ Set.range (liftW α)
  have h𝒱_gm : ∀ α : κ.ord.ToType,
      ∃ (a : κ.ord.ToType → κ.ord.ToType) (U : κ.ord.ToType → Set (KappaPowerset κ)),
        Order.IsNormal a ∧ Injective U ∧ (∀ ξ, U ξ ∈ 𝒱 α) ∧
        ∀ (y : KappaPowerset κ) (ξ : κ.ord.ToType),
          Disjoint y.toSet (Set.Ico (a ξ) (a (Order.succ ξ))) → y ∈ U ξ := fun α ↦ by
    have hopen : ∀ V ∈ 𝒱 α, IsOpen V := by rintro _ ⟨W, rfl⟩; exact hliftW_open α W
    have hcard : #(𝒱 α) = κ := by
      rw [Cardinal.mk_range_eq (liftW α) (hliftW_inj α)]
      exact (isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp (h𝒰 α)).2).1
    have hgam : ∀ q ∈ smallSubsetsSpace κ, #{V ∈ 𝒱 α | q ∉ V} < κ := fun q hq ↦ by
      let qS : S := ⟨q, Or.inr hq⟩
      let ψ : {V ∈ 𝒱 α | q ∉ V} → {W ∈ 𝒰 α | qS ∉ W} := fun V ↦ by
        let W := V.2.1.choose
        have hW : liftW α W = V.1 := V.2.1.choose_spec
        refine ⟨W.1, W.2, fun hqW ↦ V.2.2 ?_⟩
        have h1 : qS ∈ (Subtype.val : S → KappaPowerset κ) ⁻¹' liftW α W := by
          rwa [hliftW_eq α W]
        rwa [hW] at h1
      have hψ_inj : Injective ψ := fun V₁ V₂ h ↦ Subtype.ext <| by
        have hW_eq : V₁.2.1.choose = V₂.2.1.choose :=
          Subtype.ext (congrArg (fun p : {W ∈ 𝒰 α | qS ∉ W} ↦ p.1) h)
        rw [← V₁.2.1.choose_spec, ← V₂.2.1.choose_spec, hW_eq]
      exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt
        ((isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp (h𝒰 α)).2).2 qS)
    obtain ⟨a, U, ha_norm, _, hU_inj, hU_mem, hU_disj⟩ :=
      galvinMiller_of_gammaKappaCover hκ hopen hcard hgam
    exact ⟨a, U, ha_norm, hU_inj, hU_mem, hU_disj⟩
  choose a U ha_norm hU_inj hU_mem hU_disj using h𝒱_gm
  let U_sub : κ.ord.ToType → κ.ord.ToType → Set S :=
    fun α ξ ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' U α ξ
  have hU_sub_mem : ∀ α ξ, U_sub α ξ ∈ 𝒰 α := fun α ξ ↦ by
    obtain ⟨W, hW⟩ := hU_mem α ξ
    have heq : U_sub α ξ = W.1 := by dsimp only [U_sub]; rw [← hW, hliftW_eq α W]
    exact heq ▸ W.2
  have hU_sub_inj : ∀ α, Injective (U_sub α) := fun α ξ₁ ξ₂ heq ↦ by
    obtain ⟨W₁, hW₁⟩ := hU_mem α ξ₁
    obtain ⟨W₂, hW₂⟩ := hU_mem α ξ₂
    have hu₁ : U_sub α ξ₁ = W₁.1 := by dsimp only [U_sub]; rw [← hW₁, hliftW_eq α W₁]
    have hu₂ : U_sub α ξ₂ = W₂.1 := by dsimp only [U_sub]; rw [← hW₂, hliftW_eq α W₂]
    have hWW : W₁ = W₂ := Subtype.ext (hu₁.symm.trans (heq.trans hu₂))
    exact hU_inj α (hW₁.symm.trans ((congrArg (liftW α) hWW).trans hW₂))
  have hex_δ : ∀ α : κ.ord.ToType, ∃ δ_α : B.ord.ToType,
      #{ξ : κ.ord.ToType | Disjoint (x δ_α) (Set.Ico (a α ξ) (a α (Order.succ ξ)))} = κ :=
    fun α ↦ by
      obtain ⟨_, ⟨δ_α, rfl⟩, hcard⟩ :=
        exists_card_disjoint_Ico_eq_of_not_isBoundedLargeSubsets hκ.isRegular hx.2.2.1.1 hunb
          (ha_norm α).strictMono
      exact ⟨δ_α, hcard⟩
  choose δ_seq hδ_seq using hex_δ
  have hδ_bdd : BddAbove (Set.range δ_seq) :=
    (Cardinal.bddAbove_iff_mk_lt_of_isRegular hB_reg).mpr
      ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)).trans_lt hκ_lt_B)
  let δ : B.ord.ToType := Order.succ (sSup (Set.range δ_seq))
  have hδ_lt : ∀ α : κ.ord.ToType, δ_seq α < δ := fun α ↦
    (le_csSup hδ_bdd (Set.mem_range_self α)).trans_lt
      (Order.lt_succ_of_not_isMax (not_isMax _))
  let I : κ.ord.ToType → Set κ.ord.ToType := fun α ↦
    {ξ : κ.ord.ToType | Disjoint (x δ) (Set.Ico (a α ξ) (a α (Order.succ ξ)))}
  have hI_card : ∀ α : κ.ord.ToType, #(I α) = κ := fun α ↦ by
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
    obtain ⟨γ_α, hγ_α⟩ := (Cardinal.subsetModSmall_iff_exists_sdiff_Iio hκ.isRegular).mp
      (hx.2.1 (δ_seq α) δ (hδ_lt α))
    let I' : Set κ.ord.ToType :=
      {ξ : κ.ord.ToType | Disjoint (x (δ_seq α)) (Set.Ico (a α ξ) (a α (Order.succ ξ)))}
    have hsub : I' \ Set.Iio γ_α ⊆ I α := fun ξ ⟨hξI', hnlt⟩ ↦ by
      have hle : γ_α ≤ a α ξ := (not_lt.mp hnlt).trans ((ha_norm α).strictMono.id_le ξ)
      exact Set.disjoint_left.mpr fun t htx htI ↦
        Set.disjoint_left.mp hξI' (hγ_α ⟨htx, Set.notMem_Iio.mpr (hle.trans htI.1)⟩) htI
    have hcov : I' ⊆ (I' \ Set.Iio γ_α) ∪ Set.Iio γ_α := fun ξ hξ ↦
      by_cases (fun h : ξ ∈ Set.Iio γ_α ↦ Or.inr h) (fun h ↦ Or.inl ⟨hξ, h⟩)
    by_contra! hlt
    have hlt_I' : #I' < κ := (Cardinal.mk_le_mk_of_subset hcov).trans_lt
      ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
        ((Cardinal.mk_le_mk_of_subset hsub).trans_lt hlt) (Cardinal.mk_Iio_lt_ord_toType γ_α)))
    exact hlt_I'.ne (hδ_seq α)
  let X_δ_raw : Set (KappaPowerset κ) :=
    (KappaPowerset.ofSet '' (x '' Set.Iio δ)) ∪ smallSubsetsSpace κ
  let X_δ : Set S := {y : S | y.1 ∈ X_δ_raw}
  have hX_δ_card : #X_δ < B := by
    have hraw_lt : #X_δ_raw < B :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt
        (hκ.aleph0_lt.le.trans hκ_lt_B.le)
        ((Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
          (Cardinal.mk_Iio_lt_ord_toType δ))
        ((mk_smallSubsetsSpace_eq hκ).trans_lt hκ_lt_B))
    let emb : X_δ → X_δ_raw := fun y ↦ ⟨y.1.1, y.2⟩
    have hemb : Injective emb := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun p : X_δ_raw ↦ p.1) h))
    exact (Cardinal.mk_le_of_injective hemb).trans_lt hraw_lt
  have hex_φ : ∀ (y : X_δ) (α : κ.ord.ToType),
      ∃ ξ₀ : κ.ord.ToType, ∀ ξ, ξ₀ ≤ ξ → y.1 ∈ U_sub α ξ := fun y α ↦ by
    have hmiss : #{ξ : κ.ord.ToType | y.1 ∉ U_sub α ξ} < κ := by
      let ψ : {ξ : κ.ord.ToType | y.1 ∉ U_sub α ξ} → {W ∈ 𝒰 α | y.1 ∉ W} :=
        fun ξ ↦ ⟨U_sub α ξ.1, hU_sub_mem α ξ.1, ξ.2⟩
      have hψ_inj : Injective ψ := fun ξ₁ ξ₂ h ↦ Subtype.ext <|
        hU_sub_inj α (congrArg (fun p : {W ∈ 𝒰 α | y.1 ∉ W} ↦ p.1) h)
      exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt
        ((isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp (h𝒰 α)).2).2 y.1)
    obtain ⟨μ, hμ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ.isRegular).mpr hmiss
    exact ⟨Order.succ μ, fun ξ hξ ↦ by_contra fun hnot ↦
      ((Order.lt_succ_of_not_isMax (not_isMax μ)).trans_le hξ).not_ge (hμ hnot)⟩
  choose φ hφ using hex_φ
  obtain ⟨f₀, hf₀⟩ := Cardinal.isBoundedModSmall_of_card_lt_kappaBoundingNumber
    (Cardinal.mk_range_le.trans_lt hX_δ_card : #(Set.range φ) < B)
  obtain ⟨f, hf_mono, hf_ge⟩ := Cardinal.exists_strictMono_ge hκ.isRegular f₀
  have hstep_g : ∀ (α : κ.ord.ToType) (ih : ∀ β < α, κ.ord.ToType),
      ∃ ξ : κ.ord.ToType, ξ ∈ I α ∧ f α ≤ ξ ∧
        ∀ β (hβ : β < α), U_sub α ξ ≠ U_sub β (ih β hβ) := fun α ih ↦ by
    let Cand : Set κ.ord.ToType := I α ∩ Set.Ici (f α)
    have hCand_card : #Cand = κ := by
      refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
      by_contra! hlt
      have hcov : I α ⊆ Cand ∪ Set.Iio (f α) := fun ξ hξ ↦
        if hge : f α ≤ ξ then Or.inl ⟨hξ, hge⟩ else Or.inr (not_le.mp hge)
      have hlt_I : #(I α) < κ := (Cardinal.mk_le_mk_of_subset hcov).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_lt.le
          hlt (Cardinal.mk_Iio_lt_ord_toType (f α))))
      exact hlt_I.ne (hI_card α)
    let Forb : Set (Set S) := Set.range fun β : Set.Iio α ↦ U_sub β.1 (ih β.1 β.2)
    have himg_card : #(U_sub α '' Cand) = κ := by
      rw [Cardinal.mk_image_eq (hU_sub_inj α), hCand_card]
    have hne : ((U_sub α '' Cand) \ Forb).Nonempty := by
      by_contra hemp
      have hsub : U_sub α '' Cand ⊆ Forb := fun W hW ↦ by
        by_contra hnF; exact hemp ⟨W, hW, hnF⟩
      exact himg_card.not_lt ((Cardinal.mk_le_mk_of_subset hsub).trans_lt
        (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α)))
    obtain ⟨_, ⟨ξ, ⟨hξI, hξf⟩, rfl⟩, hnForb⟩ := hne
    exact ⟨ξ, hξI, hξf, fun β hβ heq ↦ hnForb ⟨⟨β, hβ⟩, heq.symm⟩⟩
  let g : κ.ord.ToType → κ.ord.ToType := WellFoundedLT.fix fun α ih ↦ (hstep_g α ih).choose
  have hg_spec : ∀ α, g α ∈ I α ∧ f α ≤ g α ∧ ∀ β < α, U_sub α (g α) ≠ U_sub β (g β) := fun α ↦ by
    rw [show g α = (hstep_g α (fun β _ ↦ g β)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep_g α (fun β _ ↦ g β)).choose_spec
  let u : κ.ord.ToType → Set S := fun α ↦ U_sub α (g α)
  have hu_mem : ∀ α, u α ∈ 𝒰 α := fun α ↦ hU_sub_mem α (g α)
  have hu_inj : Injective u := fun α₁ α₂ heq ↦ by
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · exact False.elim ((hg_spec α₂).2.2 α₁ hlt heq.symm)
    · rfl
    · exact False.elim ((hg_spec α₁).2.2 α₂ hgt heq)
  have hmiss_all : ∀ y : S, #{α : κ.ord.ToType | y ∉ u α} < κ := fun y ↦ by
    by_cases hy : y ∈ X_δ
    · let y' : X_δ := ⟨y, hy⟩
      have hle_φ : Cardinal.LeModSmall κ (φ y') f :=
        Cardinal.leModSmall_trans hκ.aleph0_lt.le (hf₀ _ (Set.mem_range_self y'))
          (Cardinal.leModSmall_of_le hκ.pos hf_ge)
      have hsub : {α : κ.ord.ToType | y ∉ u α} ⊆ {α : κ.ord.ToType | f α < φ y' α} :=
        fun α hnot ↦ by
          change f α < φ y' α
          by_contra! hle
          exact hnot (hφ y' α (g α) (hle.trans (hg_spec α).2.1))
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.leModSmall_iff.mp hle_φ)
    · have hy_tail : ∃ β : B.ord.ToType, δ ≤ β ∧ y.1 = KappaPowerset.ofSet (x β) := by
        rcases y.2 with ⟨_, ⟨β, rfl⟩, heq⟩ | hq
        · refine ⟨β, not_lt.mp fun hlt ↦ hy (Or.inl ⟨x β, ⟨β, hlt, rfl⟩, heq⟩), heq.symm⟩
        · exact False.elim (hy (Or.inr hq))
      obtain ⟨β, hδβ, hy_eq⟩ := hy_tail
      have hex_α₀ : ∃ α₀ : κ.ord.ToType, x β \ Set.Iio α₀ ⊆ x δ := by
        rcases eq_or_lt_of_le hδβ with rfl | hlt
        · exact ⟨⊥, Set.sdiff_subset⟩
        · exact (Cardinal.subsetModSmall_iff_exists_sdiff_Iio hκ.isRegular).mp (hx.2.1 δ β hlt)
      obtain ⟨α₀, hα₀⟩ := hex_α₀
      have hsub : {α : κ.ord.ToType | y ∉ u α} ⊆ Set.Iio α₀ := fun α hnot ↦ by
        change α < α₀
        by_contra! hge
        have hle_a : α₀ ≤ a α (g α) :=
          ((hge.trans (hf_mono.id_le α)).trans (hg_spec α).2.1).trans
            ((ha_norm α).strictMono.id_le (g α))
        have hdisj : Disjoint y.1.toSet (Set.Ico (a α (g α)) (a α (Order.succ (g α)))) := by
          rw [hy_eq, KappaPowerset.toSet_ofSet]
          exact Set.disjoint_left.mpr fun t htx htI ↦
            Set.disjoint_left.mp (hg_spec α).1
              (hα₀ ⟨htx, Set.notMem_Iio.mpr (hle_a.trans htI.1)⟩) htI
        exact hnot (hU_disj α y.1 (g α) hdisj)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.mk_Iio_lt_ord_toType α₀)
  refine ⟨u, hu_mem, (mem_gammaKappaCovers_iff).mpr
    ⟨by rintro _ ⟨α, rfl⟩; exact (mem_gammaKappaCovers_iff.mp (h𝒰 α)).1 _ (hu_mem α),
     (isGammaKappaCover_iff).mpr ⟨by rw [Cardinal.mk_range_eq u hu_inj, Cardinal.mk_ord_toType],
      fun y ↦ ?_⟩⟩⟩
  have hsub : {W ∈ Set.range u | y ∉ W} ⊆ u '' {α : κ.ord.ToType | y ∉ u α} := by
    rintro _ ⟨⟨α, rfl⟩, hy⟩; exact ⟨α, hy, rfl⟩
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    (Cardinal.mk_image_le.trans_lt (hmiss_all y))

/-- Whenever `Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ` for a strongly
inaccessible cardinal `κ`, there exists an unbounded $\kappa$-tower `X` of cardinality
`Cardinal.kappaBoundingNumber κ` such that
`(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` satisfies
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$. -/
theorem exists_gammaSingleSelection_tower_of_t_eq_b (hκ : κ.IsInaccessible)
    (heq : Cardinal.kappaTowerNumber κ = Cardinal.kappaBoundingNumber κ) :
    ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaBoundingNumber κ ∧
      HasKappaSingleSelection κ
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)))
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ))) := by
  have hex := exists_unbounded_kappaTowerSeq_of_t_eq_b hκ.isRegular hκ.aleph0_lt heq
  rw [heq] at hex
  obtain ⟨x, _, hseq, hunb, hcard⟩ := hex
  exact ⟨Set.range x, ⟨⟨_, x, rfl, hseq⟩, hunb⟩, hcard,
    hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace hκ hseq hunb⟩

end GammaSingleSelectionTower

/-! ### 2. Unbounded $\kappa$-Towers from $\mathfrak{b}_\kappa < \mathfrak{d}_\kappa$ -/

section UnboundedTowerFromBLtD

private lemma isKappaCentered_of_forall_small_has_lowerBound (hκ : κ.IsRegular)
    {W : Set (Set κ.ord.ToType)} (hW : W ⊆ Cardinal.largeSubsets κ)
    (hlow : ∀ F ⊆ W, F.Nonempty → #F < κ →
      ∃ c ∈ Cardinal.largeSubsets κ, ∀ s ∈ F, Cardinal.SubsetModSmall κ c s) :
    Cardinal.IsKappaCentered κ W := by
  refine Cardinal.isKappaCentered_iff.mpr ⟨hW, fun F hFW hFne hFlt ↦ ?_⟩
  obtain ⟨c, hc_large, hc_sub⟩ := hlow F hFW hFne hFlt
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ)) ?_
  by_contra! hlt
  have hcov : c ⊆ ⋂₀ F ∪ ⋃ s : F, (c \ s.1) := fun t htc ↦ by
    by_cases hall : ∀ s ∈ F, t ∈ s
    · exact Or.inl hall
    · push Not at hall
      obtain ⟨s, hsF, hnts⟩ := hall
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hsF⟩, htc, hnts⟩)
  have hunion_lt : #(⋃ s : F, (c \ s.1)) < κ :=
    Cardinal.mk_iUnion_le_sum_mk.trans_lt
      (Cardinal.sum_lt_lift_of_isRegular hκ (by rwa [Cardinal.lift_id])
        fun s ↦ Cardinal.subsetModSmall_iff.mp (hc_sub s.1 s.2))
  have hc_lt : #c < κ := (Cardinal.mk_le_mk_of_subset hcov).trans_lt
    ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le hlt hunion_lt))
  exact hc_lt.ne (Cardinal.mem_largeSubsets_iff.mp hc_large)

/-- For any regular cardinal `κ` with
`Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ`, a $\mathfrak{b}_\kappa$-scale
yields an unbounded $\kappa$-tower sequence of order type `(Cardinal.kappaBoundingNumber κ).ord`
whose range has cardinality `Cardinal.kappaBoundingNumber κ`. -/
theorem exists_unbounded_kappaTowerSeq_of_b_lt_d (hκ : κ.IsRegular)
    (hlt : Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ) :
    ∃ x : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType,
      Cardinal.IsKappaTowerSeq κ x ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x) ∧
      #(Set.range x) = Cardinal.kappaBoundingNumber κ := by
  classical
  let B := Cardinal.kappaBoundingNumber κ
  obtain ⟨hB_reg, hκ_lt_B⟩ := Cardinal.isRegular_kappaBoundingNumber hκ
  obtain ⟨X_sc, hX_sc⟩ := Cardinal.exists_isBoundingScale hκ
  obtain ⟨x', hx'_sc, _⟩ := Cardinal.isBoundingScale_iff.mp hX_sc
  obtain ⟨hx'_mono, hx'_unb, hx'_inc⟩ := Cardinal.isBoundingScaleSeq_iff.mp hx'_sc
  have hndom : ¬ Cardinal.IsDominatingModSmall κ (Set.range x') :=
    Cardinal.not_isDominatingModSmall_of_card_lt_kappaDominatingNumber
      ((Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType B)).trans_lt hlt)
  have hnot_all := (Cardinal.isDominatingModSmall_iff_forall_strictMono hκ).not.mp hndom
  push Not at hnot_all
  obtain ⟨g, hg_mono, hg_not⟩ := hnot_all
  let x : B.ord.ToType → Set κ.ord.ToType := fun α ↦ {ξ : κ.ord.ToType | x' α ξ ≤ g ξ}
  have hx_large : ∀ α, x α ∈ Cardinal.largeSubsets κ := fun α ↦
    Cardinal.mem_largeSubsets_iff.mpr (Cardinal.leFreqLarge_iff.mp
      (Cardinal.leFreqLarge_of_not_leModSmall (hg_not _ (Set.mem_range_self α))))
  have hx_dec : ∀ α β, α < β → Cardinal.SubsetModSmall κ (x β) (x α) := fun α β hαβ ↦ by
    have hsub : x β \ x α ⊆ {ξ : κ.ord.ToType | x' β ξ < x' α ξ} :=
      fun ξ ⟨hβ, hnα⟩ ↦ show x' β ξ < x' α ξ from lt_of_le_of_lt hβ (not_le.mp hnα)
    exact Cardinal.subsetModSmall_iff.mpr
      ((Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.leModSmall_iff.mp (hx'_inc α β hαβ)))
  have hx_cent : Cardinal.IsKappaCentered κ (Set.range x) :=
    isKappaCentered_of_forall_small_has_lowerBound hκ
      (by rintro _ ⟨α, rfl⟩; exact hx_large α) fun F hFW _ hFlt ↦ by
      choose idx hidx using fun s : F ↦ hFW s.2
      obtain ⟨γ, hγ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hB_reg).mpr
        ((Cardinal.mk_range_le.trans_lt hFlt).trans hκ_lt_B)
      refine ⟨x γ, hx_large γ, fun s hsF ↦ ?_⟩
      have hle : idx ⟨s, hsF⟩ ≤ γ := hγ (Set.mem_range_self (⟨s, hsF⟩ : F))
      have hs_eq : x (idx ⟨s, hsF⟩) = s := hidx ⟨s, hsF⟩
      rw [← hs_eq]
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]; exact Cardinal.subsetModSmall_refl hκ.pos _
      · exact hx_dec _ γ h
  have hunb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range x) := fun hbdd ↦ by
    obtain ⟨_, f, hf⟩ := Cardinal.isBoundedLargeSubsets_iff.mp hbdd
    refine hx'_unb (Cardinal.isBoundedModSmall_iff.mpr ⟨g ∘ f, ?_⟩)
    rintro _ ⟨α, rfl⟩
    let ea := Cardinal.enumLarge hκ (hx_large α)
    have hea_le : Cardinal.LeModSmall κ ea f :=
      hf (x α) (Set.mem_range_self α) ea (Cardinal.strictMono_enumLarge hκ (hx_large α))
        (Cardinal.range_enumLarge hκ (hx_large α))
    have hsub : {ξ : κ.ord.ToType | (g ∘ f) ξ < x' α ξ} ⊆ {ξ : κ.ord.ToType | f ξ < ea ξ} :=
      fun ξ hlt_gf ↦ by
        change f ξ < ea ξ
        by_contra! hle
        have h1 : x' α ξ ≤ x' α (ea ξ) :=
          (hx'_mono α).monotone (Cardinal.id_le_enumLarge hκ (hx_large α) ξ)
        have h2 : x' α (ea ξ) ≤ g (ea ξ) := Cardinal.enumLarge_mem hκ (hx_large α) ξ
        have h3 : g (ea ξ) ≤ g (f ξ) := hg_mono.monotone hle
        exact hlt_gf.not_ge ((h1.trans h2).trans h3)
    exact Cardinal.leModSmall_iff.mpr
      ((Cardinal.mk_le_mk_of_subset hsub).trans_lt (Cardinal.leModSmall_iff.mp hea_le))
  have hnpi : ¬ Cardinal.HasKappaPseudoIntersection κ (Set.range x) := fun hpi ↦
    hunb (isBoundedLargeSubsets_of_hasKappaPseudoIntersection hκ
      (by rintro _ ⟨α, rfl⟩; exact hx_large α) hpi)
  have hseq : Cardinal.IsKappaTowerSeq κ x :=
    Cardinal.isKappaTowerSeq_iff.mpr ⟨hx_large, hx_dec, hx_cent, hnpi⟩
  have hb_le : B ≤ #(Set.range x) :=
    (Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ).trans_le
      (csInf_le' ⟨Set.range x, by rintro _ ⟨α, rfl⟩; exact hx_large α, rfl, hunb⟩)
  exact ⟨x, hseq, hunb,
    le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType B)) hb_le⟩

/-- If `Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ` for a regular cardinal
`κ`, there exists an unbounded $\kappa$-tower of cardinality `Cardinal.kappaBoundingNumber κ`. -/
theorem exists_unbounded_kappaTower_of_b_lt_d (hκ : κ.IsRegular)
    (hlt : Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ) :
    ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaBoundingNumber κ := by
  obtain ⟨x, hseq, hunb, hcard⟩ := exists_unbounded_kappaTowerSeq_of_b_lt_d hκ hlt
  exact ⟨Set.range x, Cardinal.isUnboundedKappaTower_iff.mpr
    ⟨Cardinal.isKappaTower_iff.mpr ⟨_, x, rfl, hseq⟩, hunb⟩, hcard⟩

/-- If `Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ` for a strongly
inaccessible cardinal `κ`, there exists an unbounded $\kappa$-tower `X` of cardinality
`Cardinal.kappaBoundingNumber κ` such that
`(KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ` satisfies
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$. -/
theorem exists_gammaSingleSelection_tower_of_b_lt_d (hκ : κ.IsInaccessible)
    (hlt : Cardinal.kappaBoundingNumber κ < Cardinal.kappaDominatingNumber κ) :
    ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaBoundingNumber κ ∧
      HasKappaSingleSelection κ
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)))
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' X) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ))) := by
  obtain ⟨x, hseq, hunb, hcard⟩ := exists_unbounded_kappaTowerSeq_of_b_lt_d hκ.isRegular hlt
  exact ⟨Set.range x, Cardinal.isUnboundedKappaTower_iff.mpr
    ⟨Cardinal.isKappaTower_iff.mpr ⟨_, x, rfl, hseq⟩, hunb⟩, hcard,
    hasKappaSingleSelection_gamma_tower_union_smallSubsetsSpace hκ hseq hunb⟩

end UnboundedTowerFromBLtD

/-! ### 3. Counterexamples for Non-Initial Ordinal Tower Indexing -/

section NonInitialTowerCounterexamples

/-- Any unbounded $\kappa$-tower of cardinality `Cardinal.kappaBoundingNumber κ` can be thinned to
an unbounded $\kappa$-tower sequence indexed by the initial ordinal
`(Cardinal.kappaBoundingNumber κ).ord`. -/
theorem exists_unbounded_kappaTowerSeq_of_exists_card_eq_b (hκ : κ.IsRegular)
    (hex : ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaBoundingNumber κ) :
    ∃ z : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType,
      Cardinal.IsKappaTowerSeq κ z ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range z) ∧
      #(Set.range z) = Cardinal.kappaBoundingNumber κ := by
  classical
  let B := Cardinal.kappaBoundingNumber κ
  obtain ⟨hB_reg, hκ_lt_B⟩ := Cardinal.isRegular_kappaBoundingNumber hκ
  obtain ⟨X, hX_unb_t, hXcard⟩ := hex
  obtain ⟨hXt, hunb_X⟩ := Cardinal.isUnboundedKappaTower_iff.mp hX_unb_t
  obtain ⟨lam, x_raw, hrange_raw, hx_seq⟩ := Cardinal.isKappaTower_iff.mp hXt
  obtain ⟨hx_large, hx_dec, hx_cent, _⟩ := Cardinal.isKappaTowerSeq_iff.mp hx_seq
  have hnot_cof : ∀ S : Set lam.ToType, #S < B → ∃ δ : lam.ToType, ∀ s ∈ S, s < δ :=
    fun S hSlt ↦ by
      by_contra! hcof
      have hAS_bdd : Cardinal.IsBoundedLargeSubsets κ (x_raw '' S) := by
        by_contra hunb_S
        have hle : B ≤ #(x_raw '' S) :=
          (Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ).trans_le
            (csInf_le' ⟨x_raw '' S, fun _ ⟨s, _, hs⟩ ↦ hs ▸ hx_large s, rfl, hunb_S⟩)
        exact (Cardinal.mk_image_le.trans_lt hSlt).not_ge hle
      obtain ⟨g, _, hg_bound⟩ := exists_bound_of_isBoundedLargeSubsets_subsetModSmall hκ hAS_bdd
      refine hunb_X (Cardinal.isBoundedLargeSubsets_iff.mpr
        ⟨hrange_raw ▸ fun _ ⟨δ, hδ⟩ ↦ hδ ▸ hx_large δ, g, fun a haX f hf hrf ↦ ?_⟩)
      obtain ⟨δ, rfl⟩ := hrange_raw ▸ haX
      obtain ⟨s, hsS, hδs⟩ := hcof δ
      have hsub_s : Cardinal.SubsetModSmall κ (x_raw s) (x_raw δ) := by
        rcases eq_or_lt_of_le hδs with rfl | hlt
        · exact Cardinal.subsetModSmall_refl hκ.pos _
        · exact hx_dec δ s hlt
      have hfeq : f = Cardinal.enumLarge hκ (hx_large δ) :=
        ((Cardinal.enumLarge_eq_iff hκ (hx_large δ)).mpr ⟨hf, hrf⟩).symm
      rw [hfeq]
      exact hg_bound (x_raw δ) (hx_large δ) ⟨x_raw s, ⟨s, hsS, rfl⟩, hsub_s⟩
  let e : B.ord.ToType ≃ X :=
    Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType, hXcard]))
  have hex_ψ : ∀ α : B.ord.ToType, ∃ δ : lam.ToType, x_raw δ = (e α).1 :=
    fun α ↦ hrange_raw ▸ (e α).2
  choose ψ hψ using hex_ψ
  have hstep_φ : ∀ (α : B.ord.ToType) (ih : ∀ β < α, lam.ToType),
      ∃ δ : lam.ToType, ψ α < δ ∧ ∀ β (hβ : β < α), ih β hβ < δ := fun α ih ↦ by
    let S : Set lam.ToType := insert (ψ α) (Set.range fun β : Set.Iio α ↦ ih β.1 β.2)
    have hS_lt : #S < B := Cardinal.mk_insert_le.trans_lt <|
      Cardinal.add_lt_of_lt (hκ.aleph0_le.trans hκ_lt_B.le)
        (Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt_ord_toType α))
        ((one_lt_aleph0.trans_le hκ.aleph0_le).trans hκ_lt_B)
    obtain ⟨δ, hδ⟩ := hnot_cof S hS_lt
    exact ⟨δ, hδ _ (Set.mem_insert _ _),
      fun β hβ ↦ hδ _ (Set.mem_insert_of_mem _ ⟨⟨β, hβ⟩, rfl⟩)⟩
  let φ : B.ord.ToType → lam.ToType := WellFoundedLT.fix fun α ih ↦ (hstep_φ α ih).choose
  have hφ_spec : ∀ α, ψ α < φ α ∧ ∀ β < α, φ β < φ α := fun α ↦ by
    rw [show φ α = (hstep_φ α (fun β _ ↦ φ β)).choose from WellFoundedLT.fix_eq _ α]
    exact (hstep_φ α (fun β _ ↦ φ β)).choose_spec
  let z : B.ord.ToType → Set κ.ord.ToType := fun α ↦ x_raw (φ α)
  have hz_large : ∀ α, z α ∈ Cardinal.largeSubsets κ := fun α ↦ hx_large (φ α)
  have hz_dec : ∀ α β, α < β → Cardinal.SubsetModSmall κ (z β) (z α) :=
    fun α β hαβ ↦ hx_dec (φ α) (φ β) ((hφ_spec β).2 α hαβ)
  have hz_cent : Cardinal.IsKappaCentered κ (Set.range z) := by
    obtain ⟨_, hcent⟩ := Cardinal.isKappaCentered_iff.mp hx_cent
    exact Cardinal.isKappaCentered_iff.mpr ⟨by rintro _ ⟨α, rfl⟩; exact hz_large α,
      fun F hFZ hFne hFlt ↦ hcent F (hFZ.trans fun _ ⟨α, hα⟩ ↦ ⟨φ α, hα⟩) hFne hFlt⟩
  have hz_unb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range z) := fun hbdd ↦ by
    obtain ⟨g, _, hg_bound⟩ := exists_bound_of_isBoundedLargeSubsets_subsetModSmall hκ hbdd
    refine hunb_X (Cardinal.isBoundedLargeSubsets_iff.mpr
      ⟨hrange_raw ▸ fun _ ⟨δ, hδ⟩ ↦ hδ ▸ hx_large δ, g, fun a haX f hf hrf ↦ ?_⟩)
    let α := e.symm ⟨a, haX⟩
    have hea : (e α).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, haX⟩)
    have ha_large : a ∈ Cardinal.largeSubsets κ := by
      rw [← hea, ← hψ α]; exact hx_large (ψ α)
    have hsub_z : Cardinal.SubsetModSmall κ (z α) a := by
      rw [← hea, ← hψ α]; exact hx_dec (ψ α) (φ α) (hφ_spec α).1
    have hfeq : f = Cardinal.enumLarge hκ ha_large :=
      ((Cardinal.enumLarge_eq_iff hκ ha_large).mpr ⟨hf, hrf⟩).symm
    rw [hfeq]
    exact hg_bound a ha_large ⟨z α, Set.mem_range_self α, hsub_z⟩
  have hz_npi : ¬ Cardinal.HasKappaPseudoIntersection κ (Set.range z) := fun hpi ↦
    hz_unb (isBoundedLargeSubsets_of_hasKappaPseudoIntersection hκ
      (by rintro _ ⟨α, rfl⟩; exact hz_large α) hpi)
  have hb_le : B ≤ #(Set.range z) :=
    (Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ).trans_le
      (csInf_le' ⟨Set.range z, by rintro _ ⟨α, rfl⟩; exact hz_large α, rfl, hz_unb⟩)
  exact ⟨z, Cardinal.isKappaTowerSeq_iff.mpr ⟨hz_large, hz_dec, hz_cent, hz_npi⟩, hz_unb,
    le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType B)) hb_le⟩

private lemma push_unbounded_kappaTowerSeq (hκ : κ.IsRegular)
    {z : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType}
    (hz : Cardinal.IsKappaTowerSeq κ z)
    (hunb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range z))
    {s : Set κ.ord.ToType} (hs : s ∈ Cardinal.largeSubsets κ) :
    let es := Cardinal.enumLarge hκ hs
    let zs : (Cardinal.kappaBoundingNumber κ).ord.ToType → Set κ.ord.ToType :=
      fun α ↦ es '' z α
    (∀ α, zs α ⊆ s) ∧ Cardinal.IsKappaTowerSeq κ zs ∧
      ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range zs) ∧
      #(Set.range zs) = Cardinal.kappaBoundingNumber κ := by
  classical
  intro es zs
  let B := Cardinal.kappaBoundingNumber κ
  obtain ⟨hB_reg, hκ_lt_B⟩ := Cardinal.isRegular_kappaBoundingNumber hκ
  obtain ⟨hz_large, hz_dec, _, _⟩ := Cardinal.isKappaTowerSeq_iff.mp hz
  have hes_mono : StrictMono es := Cardinal.strictMono_enumLarge hκ hs
  have hzs_sub : ∀ α, zs α ⊆ s := fun α ↦ by
    rintro _ ⟨ξ, _, rfl⟩; exact Cardinal.enumLarge_mem hκ hs ξ
  have hzs_large : ∀ α, zs α ∈ Cardinal.largeSubsets κ := fun α ↦ by
    rw [Cardinal.mem_largeSubsets_iff]
    change #(es '' z α) = κ
    rw [Cardinal.mk_image_eq hes_mono.injective]
    exact Cardinal.mem_largeSubsets_iff.mp (hz_large α)
  have hzs_dec : ∀ α β, α < β → Cardinal.SubsetModSmall κ (zs β) (zs α) := fun α β hαβ ↦ by
    have hdiff : zs β \ zs α ⊆ es '' (z β \ z α) := by
      rintro _ ⟨⟨ξ, hξβ, rfl⟩, hnα⟩
      exact ⟨ξ, ⟨hξβ, fun hξα ↦ hnα ⟨ξ, hξα, rfl⟩⟩, rfl⟩
    exact Cardinal.subsetModSmall_iff.mpr <|
      (Cardinal.mk_le_mk_of_subset hdiff).trans_lt
        (Cardinal.mk_image_le.trans_lt (Cardinal.subsetModSmall_iff.mp (hz_dec α β hαβ)))
  have hzs_cent : Cardinal.IsKappaCentered κ (Set.range zs) :=
    isKappaCentered_of_forall_small_has_lowerBound hκ
      (by rintro _ ⟨α, rfl⟩; exact hzs_large α) fun F hFW _ hFlt ↦ by
      choose idx hidx using fun a : F ↦ hFW a.2
      obtain ⟨γ, hγ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hB_reg).mpr
        ((Cardinal.mk_range_le.trans_lt hFlt).trans hκ_lt_B)
      refine ⟨zs γ, hzs_large γ, fun a haF ↦ ?_⟩
      have hle : idx ⟨a, haF⟩ ≤ γ := hγ (Set.mem_range_self (⟨a, haF⟩ : F))
      have ha_eq : zs (idx ⟨a, haF⟩) = a := hidx ⟨a, haF⟩
      rw [← ha_eq]
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]; exact Cardinal.subsetModSmall_refl hκ.pos _
      · exact hzs_dec _ γ h
  have hzs_unb : ¬ Cardinal.IsBoundedLargeSubsets κ (Set.range zs) := fun hbdd ↦ by
    obtain ⟨_, b, hb⟩ := Cardinal.isBoundedLargeSubsets_iff.mp hbdd
    refine hunb (Cardinal.isBoundedLargeSubsets_iff.mpr
      ⟨by rintro _ ⟨α, rfl⟩; exact hz_large α, b, fun a ha f hf hrf ↦ ?_⟩)
    obtain ⟨α, rfl⟩ := ha
    have hcomp_mono : StrictMono (es ∘ f) := hes_mono.comp hf
    have hcomp_range : Set.range (es ∘ f) = zs α := by
      rw [Set.range_comp, hrf]
    have hle_comp : Cardinal.LeModSmall κ (es ∘ f) b :=
      hb (zs α) (Set.mem_range_self α) (es ∘ f) hcomp_mono hcomp_range
    exact Cardinal.leModSmall_trans hκ.aleph0_le
      (Cardinal.leModSmall_of_le hκ.pos fun ξ ↦ hes_mono.id_le (f ξ)) hle_comp
  have hzs_npi : ¬ Cardinal.HasKappaPseudoIntersection κ (Set.range zs) := fun hpi ↦
    hzs_unb (isBoundedLargeSubsets_of_hasKappaPseudoIntersection hκ
      (by rintro _ ⟨α, rfl⟩; exact hzs_large α) hpi)
  have hb_le : B ≤ #(Set.range zs) :=
    (Cardinal.kappaBoundingNumber_eq_sInf_largeSubsets hκ).trans_le
      (csInf_le' ⟨Set.range zs, by rintro _ ⟨α, rfl⟩; exact hzs_large α, rfl, hzs_unb⟩)
  exact ⟨hzs_sub, Cardinal.isKappaTowerSeq_iff.mpr ⟨hzs_large, hzs_dec, hzs_cent, hzs_npi⟩,
    hzs_unb, le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType B)) hb_le⟩

private lemma isSuccLimitSet_mem_largeSubsets (hκ : κ.IsRegular) (hκ0 : ℵ₀ < κ) :
    {l : κ.ord.ToType | Order.IsSuccLimit l} ∈ Cardinal.largeSubsets κ := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot κ.ord.ToType
  refine (Cardinal.isCofinal_iff_mk_eq_of_isRegular hκ).mp fun a ↦ ?_
  let g : ℕ → κ.ord.ToType := fun k ↦ Order.succ^[k] a
  have hgmono : StrictMono g := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [g]; rw [Function.iterate_succ_apply']
    exact Order.lt_succ_of_not_isMax (not_isMax _)
  have hrg : #(Set.range g) ≤ ℵ₀ := by
    let g' : ULift.{u} ℕ → κ.ord.ToType := fun k ↦ g k.down
    have heq : Set.range g = Set.range g' := by ext x; simp [g']
    rw [heq]; exact Cardinal.mk_range_le.trans_eq (by simp)
  have hlub : IsLUB (Set.range g) (sSup (Set.range g)) := isLUB_csSup (Set.range_nonempty g)
    ((Cardinal.bddAbove_iff_mk_lt_of_isRegular hκ).mpr (hrg.trans_lt hκ0))
  refine ⟨sSup (Set.range g), ⟨not_isMin_iff.mpr ⟨g 0, (hgmono Nat.zero_lt_one).trans_le
    (hlub.1 ⟨1, rfl⟩)⟩, fun b hb ↦ ?_⟩, hlub.1 ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨k, rfl⟩, hbk, _⟩ := hlub.exists_between hb.lt
  exact (Order.succ_le_of_lt hbk).trans_lt
    ((hgmono (Nat.lt_succ_self k)).trans_le (hlub.1 ⟨k + 1, rfl⟩)) |>.ne hb.succ_eq

private lemma isClosed_superset_setOf (hκ : κ.IsRegular) (A : Set κ.ord.ToType) :
    IsClosed {x : KappaPowerset κ | A ⊆ x.toSet} := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder_ord_toType hκ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨γ, hγA, hγx⟩ := Set.not_subset.mp hx
  let α := Order.succ γ
  refine ⟨powersetCyl x.toSet α, fun y hy hAy ↦ ?_, (isClopen_powersetCyl _ _).isOpen, ?_⟩
  · have hlt : γ < α := Order.lt_succ_of_not_isMax (not_isMax γ)
    have hm : γ ∈ y.toSet ∩ Set.Iio α ↔ γ ∈ x.toSet ∩ Set.Iio α := by
      rw [mem_powersetCyl_iff.mp hy]
    exact hγx ((hm.mp ⟨hAy hγA, hlt⟩).1)
  · rw [← KappaPowerset.ofSet_toSet x]; exact self_mem_powersetCyl _ _

private lemma continuous_inter_ofSet (hκ : κ.IsRegular) (B_set : Set κ.ord.ToType) :
    Continuous (fun x : KappaPowerset κ ↦ KappaPowerset.ofSet (x.toSet ∩ B_set)) := by
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ
  let β₀ : κ.ord.ToType := Classical.arbitrary _
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨α, _, hcyl⟩ := exists_powersetCyl_subset_of_isOpen hκ hU hx β₀
  refine ⟨powersetCyl x.toSet α, fun y hy ↦ hcyl ?_, (isClopen_powersetCyl _ _).isOpen, ?_⟩
  · rw [mem_powersetCyl_iff, KappaPowerset.toSet_ofSet, KappaPowerset.toSet_ofSet]
    calc y.toSet ∩ B_set ∩ Set.Iio α = y.toSet ∩ Set.Iio α ∩ B_set := by ac_rfl
      _ = x.toSet ∩ Set.Iio α ∩ B_set := by rw [mem_powersetCyl_iff.mp hy]
      _ = x.toSet ∩ B_set ∩ Set.Iio α := by ac_rfl
  · rw [← KappaPowerset.ofSet_toSet x]; exact self_mem_powersetCyl _ _

private lemma isKappaHurewicz_inter_of_isClosed (hκ : κ.IsRegular)
    {S F : Set (KappaPowerset κ)} (hF : IsClosed F) (hH : IsKappaHurewicz κ S) :
    IsKappaHurewicz κ (S ∩ F : Set (KappaPowerset κ)) := by
  classical
  let S₁ : Set (KappaPowerset κ) := S ∩ F
  let inc : S₁ → S := Set.inclusion Set.inter_subset_left
  let Kc_sub : Set S := (Subtype.val : S → KappaPowerset κ) ⁻¹' Fᶜ
  have hKc_open : IsOpen Kc_sub := hF.isOpen_compl.preimage continuous_subtype_val
  rw [isKappaHurewicz_iff, hasKappaUnionSmallSelection_iff]
  intro 𝒰 h𝒰
  have hlift : ∀ (α : κ.ord.ToType) (W : 𝒰 α), ∃ U : Set (KappaPowerset κ),
      IsOpen U ∧ (Subtype.val : S₁ → KappaPowerset κ) ⁻¹' U = W.1 := fun α W ↦
    isOpen_induced_iff.mp ((Set.isOpenCover_iff.mp (h𝒰 α)).1 W.1 W.2)
  choose liftU hliftU_open hliftU_eq using hlift
  let liftK : ∀ α, 𝒰 α → Set S := fun α W ↦
    (Subtype.val : S → KappaPowerset κ) ⁻¹' (liftU α W ∪ Fᶜ)
  have hliftK_pre : ∀ α (W : 𝒰 α), inc ⁻¹' liftK α W = W.1 := fun α W ↦ by
    ext y
    have hyF : y.1 ∉ Fᶜ := fun h ↦ h y.2.2
    change y.1 ∈ liftU α W ∪ Fᶜ ↔ y ∈ W.1
    rw [Set.mem_union, or_iff_left hyF, ← hliftU_eq α W]; rfl
  let 𝒰' : κ.ord.ToType → Set (Set S) := fun α ↦ insert Kc_sub (Set.range (liftK α))
  have h𝒰'_cov : ∀ α, (𝒰' α).IsOpenCover := fun α ↦ by
    refine Set.isOpenCover_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro _ (rfl | ⟨W, rfl⟩)
      · exact hKc_open
      · exact ((hliftU_open α W).union hF.isOpen_compl).preimage continuous_subtype_val
    · by_cases hyF : y.1 ∈ F
      · let y₁ : S₁ := ⟨y.1, y.2, hyF⟩
        obtain ⟨W, hW, hyW⟩ :=
          Set.mem_sUnion.mp ((Set.isOpenCover_iff.mp (h𝒰 α)).2 ▸ Set.mem_univ y₁)
        exact Set.mem_sUnion.mpr ⟨liftK α ⟨W, hW⟩, Set.mem_insert_of_mem _ ⟨⟨W, hW⟩, rfl⟩,
          Or.inl (by have h := hliftU_eq α ⟨W, hW⟩; exact (Set.ext_iff.mp h y₁).mpr hyW)⟩
      · exact Set.mem_sUnion.mpr ⟨Kc_sub, Set.mem_insert _ _, hyF⟩
  obtain ⟨𝒱', h𝒱', hres'⟩ :=
    (hasKappaUnionSmallSelection_iff.mp (isKappaHurewicz_iff.mp hH)) 𝒰' h𝒰'_cov
  let 𝒱 : κ.ord.ToType → Set (Set S₁) := fun α ↦
    {W ∈ 𝒰 α | ∃ hW : W ∈ 𝒰 α, liftK α ⟨W, hW⟩ ∈ 𝒱' α}
  have h𝒱_sub : ∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ := fun α ↦ by
    refine ⟨fun _ h ↦ h.1, ?_⟩
    let ψ : 𝒱 α → 𝒱' α := fun W ↦ ⟨liftK α ⟨W.1, W.2.1⟩, W.2.2.choose_spec⟩
    have hψ_inj : Injective ψ := fun W₁ W₂ h ↦ Subtype.ext <| by
      have h1 : liftK α ⟨W₁.1, W₁.2.1⟩ = liftK α ⟨W₂.1, W₂.2.1⟩ :=
        congrArg (fun p : 𝒱' α ↦ p.1) h
      rw [← hliftK_pre α ⟨W₁.1, W₁.2.1⟩, ← hliftK_pre α ⟨W₂.1, W₂.2.1⟩, h1]
    exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt (h𝒱' α).2
  have hsUnion_pre : ∀ α, inc ⁻¹' (⋃₀ (𝒱' α)) = ⋃₀ (𝒱 α) := fun α ↦ by
    ext y
    simp only [Set.mem_preimage, Set.mem_sUnion]
    refine ⟨fun ⟨V, hV, hyV⟩ ↦ ?_, fun ⟨W, ⟨hW, _, hlift_mem⟩, hyW⟩ ↦ ?_⟩
    · rcases (h𝒱' α).1 hV with rfl | ⟨W, rfl⟩
      · exact False.elim (hyV y.2.2)
      · exact ⟨W.1, ⟨W.2, W.2, hV⟩, (Set.ext_iff.mp (hliftK_pre α W) y).mp hyV⟩
    · exact ⟨liftK α ⟨W, hW⟩, hlift_mem, (Set.ext_iff.mp (hliftK_pre α ⟨W, hW⟩) y).mpr hyW⟩
  have hsUnion_rec : ∀ α, (𝒱' α).Nonempty →
      ⋃₀ (𝒱' α) = Kc_sub ∪ (inc '' ⋃₀ (𝒱 α)) := fun α ⟨V₀, hV₀⟩ ↦ by
    have hKc_le : Kc_sub ⊆ V₀ := by
      rcases (h𝒱' α).1 hV₀ with rfl | ⟨W, rfl⟩
      · exact Subset.rfl
      · exact fun y hy ↦ Or.inr hy
    ext y
    by_cases hyF : y.1 ∈ F
    · let y₁ : S₁ := ⟨y.1, y.2, hyF⟩
      have hnyK : y ∉ Kc_sub := fun h ↦ h hyF
      have hmem_im : y ∈ inc '' ⋃₀ (𝒱 α) ↔ y₁ ∈ ⋃₀ (𝒱 α) :=
        ⟨fun ⟨z, hz, hzy⟩ ↦ by
           have hz_eq : z = y₁ := Subtype.ext (congrArg (fun p : S ↦ p.1) hzy)
           rwa [← hz_eq],
         fun hy₁ ↦ ⟨y₁, hy₁, Subtype.ext rfl⟩⟩
      rw [Set.mem_union, or_iff_right hnyK, hmem_im, ← hsUnion_pre α]; rfl
    · exact iff_of_true (Set.mem_sUnion.mpr ⟨V₀, hV₀, hKc_le hyF⟩) (Or.inl hyF)
  refine ⟨𝒱, h𝒱_sub, hres'.imp (fun hgam' ↦ ?_) (fun ⟨α, huniv⟩ ↦
    ⟨α, by rw [← hsUnion_pre α, huniv, Set.preimage_univ]⟩)⟩
  let R' : Set (Set S) := Set.range fun α ↦ ⋃₀ (𝒱' α)
  let R : Set (Set S₁) := Set.range fun α ↦ ⋃₀ (𝒱 α)
  have hR'_gam : IsGammaKappaCover κ R' := (mem_gammaKappaCovers_iff.mp hgam').2
  refine mem_gammaKappaCovers_iff.mpr ⟨?_, isGammaKappaCover_iff.mpr ⟨?_, fun y ↦ ?_⟩⟩
  · rintro _ ⟨α, rfl⟩
    exact isOpen_sUnion fun W hW ↦ (Set.isOpenCover_iff.mp (h𝒰 α)).1 W ((h𝒱_sub α).1 hW)
  · refine le_antisymm (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)) ?_
    let R'_ne : Set (Set S) := R' \ {∅}
    have hR'_ne_card : #R'_ne = κ := by
      by_contra! hlt
      have hlt_le : #R'_ne < κ := hlt.lt_of_le
        ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq
          (isGammaKappaCover_iff.mp hR'_gam).1)
      have hcov : R' ⊆ R'_ne ∪ {∅} := fun V hV ↦
        if h : V = ∅ then Or.inr h else Or.inl ⟨hV, h⟩
      have hR'_lt : #R' < κ := (Cardinal.mk_le_mk_of_subset hcov).trans_lt
        ((Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le hlt_le
          (by simpa using one_lt_aleph0.trans_le hκ.aleph0_le)))
      exact hR'_lt.ne (isGammaKappaCover_iff.mp hR'_gam).1
    let π : R'_ne → R := fun V ↦ ⟨inc ⁻¹' V.1, by
      obtain ⟨α, hα⟩ := V.2.1
      dsimp only at hα
      exact ⟨α, by dsimp only; rw [← hsUnion_pre α, hα]⟩⟩
    have hπ_inj : Injective π := fun V₁ V₂ h ↦ Subtype.ext <| by
      obtain ⟨α₁, hα₁⟩ := V₁.2.1
      obtain ⟨α₂, hα₂⟩ := V₂.2.1
      dsimp only at hα₁ hα₂
      have hne₁ : (𝒱' α₁).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact V₁.2.2 (by rw [← hα₁, hemp, Set.sUnion_empty]; rfl)
      have hne₂ : (𝒱' α₂).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact V₂.2.2 (by rw [← hα₂, hemp, Set.sUnion_empty]; rfl)
      have hpre_eq : ⋃₀ (𝒱 α₁) = ⋃₀ (𝒱 α₂) := by
        rw [← hsUnion_pre α₁, ← hsUnion_pre α₂, hα₁, hα₂]
        exact congrArg (fun p : R ↦ p.1) h
      rw [← hα₁, ← hα₂, hsUnion_rec α₁ hne₁, hsUnion_rec α₂ hne₂, hpre_eq]
    exact hR'_ne_card.symm.trans_le (Cardinal.mk_le_of_injective hπ_inj)
  · choose idxR hidxR using fun U : R ↦ U.2
    have hidxR_eq : ∀ U : R, ⋃₀ (𝒱 (idxR U)) = U.1 := fun U ↦ hidxR U
    let ψ : {U ∈ R | y ∉ U} → {V ∈ R' | inc y ∉ V} := fun U ↦
      ⟨⋃₀ (𝒱' (idxR ⟨U.1, U.2.1⟩)), Set.mem_range_self _, fun hyV ↦ U.2.2 <| by
        rw [← hidxR_eq ⟨U.1, U.2.1⟩, ← hsUnion_pre]; exact hyV⟩
    have hψ_inj : Injective ψ := fun U₁ U₂ h ↦ Subtype.ext <| by
      have hV_eq : ⋃₀ (𝒱' (idxR ⟨U₁.1, U₁.2.1⟩)) = ⋃₀ (𝒱' (idxR ⟨U₂.1, U₂.2.1⟩)) :=
        congrArg (fun p : {V ∈ R' | inc y ∉ V} ↦ p.1) h
      rw [← hidxR_eq ⟨U₁.1, U₁.2.1⟩, ← hidxR_eq ⟨U₂.1, U₂.2.1⟩, ← hsUnion_pre, ← hsUnion_pre,
        hV_eq]
    exact (Cardinal.mk_le_of_injective hψ_inj).trans_lt
      ((isGammaKappaCover_iff.mp hR'_gam).2 (inc y))

private lemma isGammaKappaSpace_inter_of_isClosed
    {S F : Set (KappaPowerset κ)} (hF : IsClosed F) (hG : IsGammaKappaSpace κ S) :
    IsGammaKappaSpace κ (S ∩ F : Set (KappaPowerset κ)) := by
  classical
  let S₁ : Set (KappaPowerset κ) := S ∩ F
  let inc : S₁ → S := Set.inclusion Set.inter_subset_left
  let Kc_sub : Set S := (Subtype.val : S → KappaPowerset κ) ⁻¹' Fᶜ
  rw [isGammaKappaSpace_iff]
  intro 𝒰 h𝒰
  obtain ⟨h𝒰_open, h𝒰_cov⟩ := mem_omegaKappaCoversAll_iff.mp h𝒰
  obtain ⟨hnuniv, hcov_small⟩ := isKappaCover_iff.mp h𝒰_cov
  have hlift : ∀ W : 𝒰, ∃ U : Set (KappaPowerset κ),
      IsOpen U ∧ (Subtype.val : S₁ → KappaPowerset κ) ⁻¹' U = W.1 := fun W ↦
    isOpen_induced_iff.mp (h𝒰_open W.1 W.2)
  choose liftU hliftU_open hliftU_eq using hlift
  let liftK : 𝒰 → Set S := fun W ↦ (Subtype.val : S → KappaPowerset κ) ⁻¹' (liftU W ∪ Fᶜ)
  have hliftK_pre : ∀ W : 𝒰, inc ⁻¹' liftK W = W.1 := fun W ↦ by
    ext y
    have hyF : y.1 ∉ Fᶜ := fun h ↦ h y.2.2
    change y.1 ∈ liftU W ∪ Fᶜ ↔ y ∈ W.1
    rw [Set.mem_union, or_iff_left hyF, ← hliftU_eq W]; rfl
  have hliftK_rec : ∀ W : 𝒰, liftK W = Kc_sub ∪ (inc '' W.1) := fun W ↦ by
    ext y
    by_cases hyF : y.1 ∈ F
    · let y₁ : S₁ := ⟨y.1, y.2, hyF⟩
      have hnyK : y ∉ Kc_sub := fun h ↦ h hyF
      have hmem_im : y ∈ inc '' W.1 ↔ y₁ ∈ W.1 :=
        ⟨fun ⟨z, hz, hzy⟩ ↦ by
           have hz_eq : z = y₁ := Subtype.ext (congrArg (fun p : S ↦ p.1) hzy)
           rwa [← hz_eq],
         fun hy₁ ↦ ⟨y₁, hy₁, Subtype.ext rfl⟩⟩
      rw [Set.mem_union, or_iff_right hnyK, hmem_im, ← hliftK_pre W]; rfl
    · exact iff_of_true (Or.inr hyF) (Or.inl hyF)
  have hrange_cov : Set.range liftK ∈ omegaKappaCoversAll κ S := by
    refine mem_omegaKappaCoversAll_iff.mpr
      ⟨by rintro _ ⟨W, rfl⟩
          exact ((hliftU_open W).union hF.isOpen_compl).preimage continuous_subtype_val,
       isKappaCover_iff.mpr ⟨?_, fun A hA ↦ ?_⟩⟩
    · rintro ⟨W, huniv⟩
      exact hnuniv (by
        have hW : W.1 = Set.univ := by rw [← hliftK_pre W, huniv, Set.preimage_univ]
        exact hW ▸ W.2)
    · let A₁ : Set S₁ := inc ⁻¹' A
      have hA₁ : #A₁ < κ := (Cardinal.mk_preimage_of_injective _ _
        (Set.inclusion_injective Set.inter_subset_left)).trans_lt hA
      obtain ⟨W, hW, hAW⟩ := hcov_small A₁ hA₁
      refine ⟨liftK ⟨W, hW⟩, Set.mem_range_self (⟨W, hW⟩ : 𝒰), fun y hyA ↦ ?_⟩
      by_cases hyF : y.1 ∈ F
      · let y₁ : S₁ := ⟨y.1, y.2, hyF⟩
        have hy₁W : y₁ ∈ W := hAW hyA
        exact (Set.ext_iff.mp (hliftK_pre ⟨W, hW⟩) y₁).mpr hy₁W
      · exact Or.inr hyF
  obtain ⟨𝒱', h𝒱'_sub, h𝒱'_gam⟩ := (isGammaKappaSpace_iff.mp hG) _ hrange_cov
  let 𝒱 : Set (Set S₁) := (fun V ↦ inc ⁻¹' V) '' 𝒱'
  have h𝒱_sub : 𝒱 ⊆ 𝒰 := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨W, rfl⟩ := h𝒱'_sub hV
    dsimp only; rw [hliftK_pre W]; exact W.2
  have hpre_inj : ∀ {V₁ V₂}, V₁ ∈ 𝒱' → V₂ ∈ 𝒱' → inc ⁻¹' V₁ = inc ⁻¹' V₂ → V₁ = V₂ := by
    intro V₁ V₂ hV₁ hV₂ heq
    obtain ⟨W₁, rfl⟩ := h𝒱'_sub hV₁
    obtain ⟨W₂, rfl⟩ := h𝒱'_sub hV₂
    rw [hliftK_pre W₁, hliftK_pre W₂] at heq
    rw [hliftK_rec W₁, hliftK_rec W₂, heq]
  refine ⟨𝒱, h𝒱_sub, mem_gammaKappaCovers_iff.mpr
    ⟨fun W hW ↦ h𝒰_open W (h𝒱_sub hW), isGammaKappaCover_iff.mpr ⟨?_, fun y ↦ ?_⟩⟩⟩
  · have hbij : Set.InjOn (fun V : Set S ↦ inc ⁻¹' V) 𝒱' :=
      fun _ h₁ _ h₂ heq ↦ hpre_inj h₁ h₂ heq
    rw [Cardinal.mk_image_eq_of_injOn _ _ hbij]
    exact (isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp h𝒱'_gam).2).1
  · have hsub : {W ∈ 𝒱 | y ∉ W} ⊆ (fun V ↦ inc ⁻¹' V) '' {V ∈ 𝒱' | inc y ∉ V} := by
      rintro _ ⟨⟨V, hV, rfl⟩, hy⟩; exact ⟨V, ⟨hV, hy⟩, rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt <|
      Cardinal.mk_image_le.trans_lt
        ((isGammaKappaCover_iff.mp (mem_gammaKappaCovers_iff.mp h𝒱'_gam).2).2 (inc y))

/-- Counterexample for non-initial ordinal tower indexing: whenever any unbounded $\kappa$-tower
of cardinality `Cardinal.kappaBoundingNumber κ` exists for a strongly inaccessible cardinal `κ`,
there exists an unbounded $\kappa$-tower `W` of cardinality `Cardinal.kappaBoundingNumber κ`
(indexed by `(Cardinal.kappaBoundingNumber κ).ord + (Cardinal.kappaBoundingNumber κ).ord`) such
that `S = (KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ` fails to be $\kappa$-Hurewicz, fails
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$, and fails to be a $\gamma_\kappa$-space. -/
theorem exists_unbounded_kappaTower_not_isKappaHurewicz (hκ : κ.IsInaccessible)
    (hex : ∃ X : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ X ∧ #X = Cardinal.kappaBoundingNumber κ) :
    ∃ W : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ W ∧ #W = Cardinal.kappaBoundingNumber κ ∧
      ¬ IsKappaHurewicz κ
        ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) ∧
      ¬ HasKappaSingleSelection κ
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)))
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ))) ∧
      ¬ IsGammaKappaSpace κ
        ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  classical
  let B := Cardinal.kappaBoundingNumber κ
  obtain ⟨hB_reg, hκ_lt_B⟩ := Cardinal.isRegular_kappaBoundingNumber hκ.isRegular
  have : NoMaxOrder B.ord.ToType := Cardinal.noMaxOrder_ord_toType hB_reg
  have : Nonempty B.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hB_reg
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType_of_isRegular hκ.isRegular
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  obtain ⟨z, hz_seq, hz_unb, _⟩ :=
    exists_unbounded_kappaTowerSeq_of_exists_card_eq_b hκ.isRegular hex
  let B_set : Set κ.ord.ToType := Cardinal.succOrdSet κ
  let A : Set κ.ord.ToType := B_setᶜ
  let A' : Set κ.ord.ToType := {l : κ.ord.ToType | Order.IsSuccLimit l}
  have hB_large : B_set ∈ Cardinal.largeSubsets κ :=
    Cardinal.mem_largeSubsets_iff.mpr (Cardinal.mk_succOrdSet_eq hκ.isRegular)
  have hA'_large : A' ∈ Cardinal.largeSubsets κ :=
    isSuccLimitSet_mem_largeSubsets hκ.isRegular hκ.aleph0_lt
  have hA'_sub_A : A' ⊆ A := fun l hl hmem ↦
    (Cardinal.mem_succOrdSet_iff.mp hmem) hl.isSuccPrelimit
  have hbot_A : (⊥ : κ.ord.ToType) ∈ A := fun hmem ↦
    (Cardinal.mem_succOrdSet_iff.mp hmem) isMin_bot.isSuccPrelimit
  have hbot_nA' : (⊥ : κ.ord.ToType) ∉ A' := fun hl ↦ hl.1 isMin_bot
  have hA_card : #A = κ := le_antisymm
    ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ))
    ((Cardinal.mem_largeSubsets_iff.mp hA'_large).symm.trans_le
      (Cardinal.mk_le_mk_of_subset hA'_sub_A))
  obtain ⟨hzB_sub, hzB_seq, hzB_unb, _⟩ :=
    push_unbounded_kappaTowerSeq hκ.isRegular hz_seq hz_unb hB_large
  obtain ⟨haA_sub, haA_seq, haA_unb, haA_card⟩ :=
    push_unbounded_kappaTowerSeq hκ.isRegular hz_seq hz_unb hA'_large
  let zB : B.ord.ToType → Set κ.ord.ToType :=
    fun α ↦ Cardinal.enumLarge hκ.isRegular hB_large '' z α
  let aA : B.ord.ToType → Set κ.ord.ToType :=
    fun β ↦ Cardinal.enumLarge hκ.isRegular hA'_large '' z β
  obtain ⟨hzB_large, hzB_dec, hzB_cent, hzB_npi⟩ := Cardinal.isKappaTowerSeq_iff.mp hzB_seq
  obtain ⟨haA_large, haA_dec, _, haA_npi⟩ := Cardinal.isKappaTowerSeq_iff.mp haA_seq
  let Idx := B.ord.ToType ⊕ₗ B.ord.ToType
  let w : Idx → Set κ.ord.ToType := fun i ↦ match ofLex i with
    | Sum.inl α => A ∪ zB α
    | Sum.inr β => aA β
  have hw_large : ∀ i, w i ∈ Cardinal.largeSubsets κ := fun i ↦ by
    cases h : ofLex i with
    | inl α =>
      have hi : i = toLex (Sum.inl α) := by rw [← h, toLex_ofLex]
      rw [hi, Cardinal.mem_largeSubsets_iff]
      exact le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType κ))
        (hA_card.symm.trans_le (Cardinal.mk_le_mk_of_subset Set.subset_union_left))
    | inr β =>
      have hi : i = toLex (Sum.inr β) := by rw [← h, toLex_ofLex]
      rw [hi]; exact haA_large β
  have hw_dec : ∀ i j, i < j → Cardinal.SubsetModSmall κ (w j) (w i) := fun i j hij ↦ by
    rcases h₁ : ofLex i with α₁ | β₁ <;> rcases h₂ : ofLex j with α₂ | β₂
    · have hi : i = toLex (Sum.inl α₁) := by rw [← h₁, toLex_ofLex]
      have hj : j = toLex (Sum.inl α₂) := by rw [← h₂, toLex_ofLex]
      rw [hi, hj] at hij ⊢
      have hlt : α₁ < α₂ := Sum.Lex.inl_lt_inl_iff.mp hij
      have hdiff : (A ∪ zB α₂) \ (A ∪ zB α₁) ⊆ zB α₂ \ zB α₁ :=
        fun t ⟨ht₂, hnt₁⟩ ↦ ⟨ht₂.resolve_left fun htA ↦ hnt₁ (Or.inl htA),
          fun htz₁ ↦ hnt₁ (Or.inr htz₁)⟩
      exact Cardinal.subsetModSmall_iff.mpr <|
        (Cardinal.mk_le_mk_of_subset hdiff).trans_lt
          (Cardinal.subsetModSmall_iff.mp (hzB_dec α₁ α₂ hlt))
    · have hi : i = toLex (Sum.inl α₁) := by rw [← h₁, toLex_ofLex]
      have hj : j = toLex (Sum.inr β₂) := by rw [← h₂, toLex_ofLex]
      rw [hi, hj]
      exact Cardinal.subsetModSmall_of_subset hκ.pos
        ((haA_sub β₂).trans (hA'_sub_A.trans Set.subset_union_left))
    · have hi : i = toLex (Sum.inr β₁) := by rw [← h₁, toLex_ofLex]
      have hj : j = toLex (Sum.inl α₂) := by rw [← h₂, toLex_ofLex]
      rw [hi, hj] at hij
      exact False.elim (hij.not_gt (Sum.Lex.inl_lt_inr α₂ β₁))
    · have hi : i = toLex (Sum.inr β₁) := by rw [← h₁, toLex_ofLex]
      have hj : j = toLex (Sum.inr β₂) := by rw [← h₂, toLex_ofLex]
      rw [hi, hj] at hij ⊢
      exact haA_dec β₁ β₂ (Sum.Lex.inr_lt_inr_iff.mp hij)
  let W : Set (Set κ.ord.ToType) := Set.range w
  have hW_cent : Cardinal.IsKappaCentered κ W :=
    isKappaCentered_of_forall_small_has_lowerBound hκ.isRegular
      (by rintro _ ⟨i, rfl⟩; exact hw_large i) fun F hFW _ hFlt ↦ by
      choose idx hidx using fun s : F ↦ hFW s.2
      let rightIdx : F → B.ord.ToType := fun s ↦ match ofLex (idx s) with
        | Sum.inl _ => Classical.arbitrary B.ord.ToType
        | Sum.inr β => β
      obtain ⟨γ, hγ⟩ := (Cardinal.bddAbove_iff_mk_lt_of_isRegular hB_reg).mpr
        ((Cardinal.mk_range_le.trans_lt hFlt).trans hκ_lt_B)
      let i_top : Idx := toLex (Sum.inr (Order.succ γ))
      refine ⟨w i_top, hw_large i_top, fun s hsF ↦ ?_⟩
      have hs_eq : w (idx ⟨s, hsF⟩) = s := hidx ⟨s, hsF⟩
      rw [← hs_eq]
      refine hw_dec (idx ⟨s, hsF⟩) i_top ?_
      rcases h : ofLex (idx ⟨s, hsF⟩) with α | β
      · rw [show idx ⟨s, hsF⟩ = toLex (Sum.inl α) by rw [← h, toLex_ofLex]]
        exact Sum.Lex.inl_lt_inr _ _
      · rw [show idx ⟨s, hsF⟩ = toLex (Sum.inr β) by rw [← h, toLex_ofLex]]
        refine Sum.Lex.inr_lt_inr_iff.mpr ?_
        have hle : β ≤ γ := by
          have hr : rightIdx ⟨s, hsF⟩ = β := by simp [rightIdx, h]
          rw [← hr]; exact hγ (Set.mem_range_self (⟨s, hsF⟩ : F))
        exact hle.trans_lt (Order.lt_succ_of_not_isMax (not_isMax γ))
  have haA_sub_W : Set.range aA ⊆ W := by rintro _ ⟨β, rfl⟩; exact ⟨toLex (Sum.inr β), rfl⟩
  have hW_unb : ¬ Cardinal.IsBoundedLargeSubsets κ W := fun hbdd ↦ by
    obtain ⟨_, b, hb⟩ := Cardinal.isBoundedLargeSubsets_iff.mp hbdd
    exact haA_unb (Cardinal.isBoundedLargeSubsets_iff.mpr
      ⟨by rintro _ ⟨β, rfl⟩; exact haA_large β, b,
       fun s hs f hf hrf ↦ hb s (haA_sub_W hs) f hf hrf⟩)
  have hW_npi : ¬ Cardinal.HasKappaPseudoIntersection κ W := fun hpi ↦ by
    obtain ⟨b, hb⟩ := Cardinal.hasKappaPseudoIntersection_iff.mp hpi
    obtain ⟨hb_large, hb_sub⟩ := Cardinal.isKappaPseudoIntersection_iff.mp hb
    exact haA_npi (Cardinal.hasKappaPseudoIntersection_iff.mpr
      ⟨b, Cardinal.isKappaPseudoIntersection_iff.mpr
        ⟨hb_large, fun s hs ↦ hb_sub s (haA_sub_W hs)⟩⟩)
  let lam_W : Ordinal.{u} := Ordinal.type ((· < ·) : Idx → Idx → Prop)
  let iso_W : lam_W.ToType ≃o Idx :=
    OrderIso.ofRelIsoLT (Ordinal.type_eq.mp (Ordinal.type_toType lam_W)).some
  let w_ord : lam_W.ToType → Set κ.ord.ToType := fun j ↦ w (iso_W j)
  have hrange_ord : Set.range w_ord = W := by
    ext s; exact ⟨fun ⟨j, hj⟩ ↦ ⟨iso_W j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨iso_W.symm i, by simp [w_ord, hi]⟩⟩
  have hW_tower : Cardinal.IsUnboundedKappaTower κ W :=
    Cardinal.isUnboundedKappaTower_iff.mpr ⟨Cardinal.isKappaTower_iff.mpr
      ⟨lam_W, w_ord, hrange_ord, Cardinal.isKappaTowerSeq_iff.mpr
        ⟨fun j ↦ hw_large (iso_W j), fun j₁ j₂ hj ↦ hw_dec _ _ (iso_W.strictMono hj),
         hrange_ord.symm ▸ hW_cent, hrange_ord.symm ▸ hW_npi⟩⟩, hW_unb⟩
  have hIdx_card : #Idx = B := by
    rw [Cardinal.mk_congr toLex.symm, Cardinal.mk_sum, Cardinal.lift_id,
      Cardinal.mk_ord_toType, Cardinal.add_eq_self (hκ.aleph0_lt.le.trans hκ_lt_B.le)]
  have hW_card : #W = B := le_antisymm
    (Cardinal.mk_range_le.trans_eq hIdx_card)
    (haA_card.symm.trans_le (Cardinal.mk_le_mk_of_subset haA_sub_W))
  let S : Set (KappaPowerset κ) := (KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ
  let F : Set (KappaPowerset κ) := {x : KappaPowerset κ | A ⊆ x.toSet}
  have hF_closed : IsClosed F := isClosed_superset_setOf hκ.isRegular A
  let S₁ : Set (KappaPowerset κ) := S ∩ F
  have hS₁_eq : ∀ y : S₁, ∃ α : B.ord.ToType, y.1 = KappaPowerset.ofSet (A ∪ zB α) := fun y ↦ by
    rcases y.2.1 with ⟨_, ⟨i, rfl⟩, hy_eq⟩ | hq
    · rcases h : ofLex i with α | β
      · refine ⟨α, ?_⟩
        rw [← hy_eq, show i = toLex (Sum.inl α) by rw [← h, toLex_ofLex]]; rfl
      · exfalso
        have hi : i = toLex (Sum.inr β) := by rw [← h, toLex_ofLex]
        have hAy : A ⊆ aA β := by
          have h1 : A ⊆ y.1.toSet := y.2.2
          rwa [← hy_eq, hi, KappaPowerset.toSet_ofSet] at h1
        exact hbot_nA' (haA_sub β (hAy hbot_A))
    · exfalso
      have hlt : #y.1.toSet < κ :=
        Cardinal.mem_smallSubsets_iff.mp (mem_smallSubsetsSpace_iff.mp hq)
      exact hA_card.not_lt ((Cardinal.mk_le_mk_of_subset y.2.2).trans_lt hlt)
  have hinter_eq : ∀ α : B.ord.ToType, (A ∪ zB α) ∩ B_set = zB α := fun α ↦ by
    ext t; simp only [Set.mem_inter_iff, Set.mem_union]
    exact ⟨fun ⟨ht, htB⟩ ↦ ht.resolve_left fun htA ↦ htA htB,
      fun htz ↦ ⟨Or.inr htz, hzB_sub α htz⟩⟩
  have hf_mem : ∀ y : S₁, #(KappaPowerset.ofSet (y.1.toSet ∩ B_set)).toSet = κ := fun y ↦ by
    obtain ⟨α, hy_eq⟩ := hS₁_eq y
    rw [KappaPowerset.toSet_ofSet, hy_eq, KappaPowerset.toSet_ofSet, hinter_eq α]
    exact Cardinal.mem_largeSubsets_iff.mp (hzB_large α)
  let f : S₁ → {x : KappaPowerset κ | #x.toSet = κ} :=
    fun y ↦ ⟨KappaPowerset.ofSet (y.1.toSet ∩ B_set), hf_mem y⟩
  have hf_cont : Continuous f :=
    ((continuous_inter_ofSet hκ.isRegular B_set).comp continuous_subtype_val).subtype_mk hf_mem
  have hf_range : (fun p : {x : KappaPowerset κ | #x.toSet = κ} ↦ p.1.toSet) '' Set.range f =
      Set.range zB := by
    ext t
    simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨α, hy_eq⟩ := hS₁_eq y
      refine ⟨α, Eq.symm ?_⟩
      change (KappaPowerset.ofSet (y.1.toSet ∩ B_set)).toSet = zB α
      rw [KappaPowerset.toSet_ofSet, hy_eq, KappaPowerset.toSet_ofSet, hinter_eq α]
    · let xα := KappaPowerset.ofSet (A ∪ zB α)
      have hxα_S₁ : xα ∈ S₁ := ⟨Or.inl ⟨A ∪ zB α, ⟨toLex (Sum.inl α), rfl⟩, rfl⟩, by
        change A ⊆ (KappaPowerset.ofSet (A ∪ zB α)).toSet
        rw [KappaPowerset.toSet_ofSet]
        exact Set.subset_union_left⟩
      refine ⟨f ⟨xα, hxα_S₁⟩, ⟨⟨xα, hxα_S₁⟩, rfl⟩, ?_⟩
      rw [← hα]
      change (KappaPowerset.ofSet (xα.toSet ∩ B_set)).toSet = zB α
      rw [KappaPowerset.toSet_ofSet, KappaPowerset.toSet_ofSet, hinter_eq α]
  have hnH_S₁ : ¬ IsKappaHurewicz κ S₁ := fun hH₁ ↦ by
    have : ZeroDimensionalSpace S₁ := KappaPowerset.subtype_zeroDimensionalSpace hκ.isRegular S₁
    have : TopologicalSpace.IsPKappaSpace κ S₁ :=
      KappaPowerset.subtype_isPKappaSpace hκ.isRegular S₁
    have hbdd := ((isKappaHurewicz_iff_isKappaLindelof_and_bounded hκ.isRegular).mp hH₁).2 f hf_cont
    rw [hf_range] at hbdd
    exact hzB_unb hbdd
  have hnH_S : ¬ IsKappaHurewicz κ S := fun hH ↦
    hnH_S₁ (isKappaHurewicz_inter_of_isClosed hκ.isRegular hF_closed hH)
  have hnS1_S : ¬ HasKappaSingleSelection κ (gammaKappaCovers κ S) (gammaKappaCovers κ S) :=
    fun hS1 ↦ hnH_S (hasKappaSingleSelection_gamma_implies_isKappaHurewicz hκ.isRegular
      (KappaPowerset.subtype_isKappaLindelof hκ S) hS1)
  have hnG_S₁ : ¬ IsGammaKappaSpace κ S₁ := fun hG₁ ↦ by
    have hpi := (isGammaKappaSpace_iff_forall_continuous_centered hκ S₁).mp hG₁ f hf_cont
      (hf_range ▸ hzB_cent)
    rw [hf_range] at hpi
    exact hzB_npi hpi
  have hnG_S : ¬ IsGammaKappaSpace κ S := fun hG ↦
    hnG_S₁ (isGammaKappaSpace_inter_of_isClosed hF_closed hG)
  exact ⟨W, hW_tower, hW_card, hnH_S, hnS1_S, hnG_S⟩

/-- Counterexample for Section 6 under `Cardinal.kappaPseudoIntersectionNumber κ =
Cardinal.kappaBoundingNumber κ`: for strongly inaccessible `κ`, there exists an unbounded
$\kappa$-tower `W` of cardinality `Cardinal.kappaPseudoIntersectionNumber κ` such that
`(KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ` is neither $\kappa$-Hurewicz, nor
$\mathsf{S}_1^\kappa(\Gamma_\kappa, \Gamma_\kappa)$, nor a $\gamma_\kappa$-space. -/
theorem exists_unbounded_kappaTower_card_eq_p_not_isGammaKappaSpace (hκ : κ.IsInaccessible)
    (heq : Cardinal.kappaPseudoIntersectionNumber κ = Cardinal.kappaBoundingNumber κ) :
    ∃ W : Set (Set κ.ord.ToType),
      Cardinal.IsUnboundedKappaTower κ W ∧ #W = Cardinal.kappaPseudoIntersectionNumber κ ∧
      ¬ IsKappaHurewicz κ
        ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) ∧
      ¬ HasKappaSingleSelection κ
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)))
        (gammaKappaCovers κ
          ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ))) ∧
      ¬ IsGammaKappaSpace κ
        ((KappaPowerset.ofSet '' W) ∪ smallSubsetsSpace κ : Set (KappaPowerset κ)) := by
  obtain ⟨X₀, hX₀_t, hX₀_card⟩ :=
    (exists_unbounded_kappaTower_card_eq_p_iff hκ.isRegular hκ.aleph0_lt).mpr heq
  rw [heq] at hX₀_card
  obtain ⟨W, hW_t, hW_card, hnH, hnS1, hnG⟩ :=
    exists_unbounded_kappaTower_not_isKappaHurewicz hκ ⟨X₀, hX₀_t, hX₀_card⟩
  rw [← heq] at hW_card
  exact ⟨W, hW_t, hW_card, hnH, hnS1, hnG⟩

end NonInitialTowerCounterexamples

end Papers.arxiv_2606_16937
