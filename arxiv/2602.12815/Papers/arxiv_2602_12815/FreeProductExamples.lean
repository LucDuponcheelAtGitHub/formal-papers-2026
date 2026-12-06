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

public import Papers.arxiv_2602_12815.FreeProducts
public import TauCeti.GroupTheory.SurfaceGroup.Basic

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases

/-!
# Free-Product Applications, Examples, and Conditional Surface Words

Formalizes `arXiv:2602.12815v2` (Shrinit Singh), Sections 5.3 and 5.4 (second part): the
assembly principle for profinitely rigid words in free factors (`cor:assembly`), concrete rigid
free-product families (`cor:examples`, `cor:powers-basis`, `cor:powers`), profinitely rigid
infinite-index subgroups of arbitrary rank with full algebraic closure (`cor:ranks`), and
conditional word rigidity for products of commutator powers and powers (`cor:conditional-surface`).
Uses standard Lean axioms except the published Parzanchevski--Puder (`[PP]`),
Hanany--Meiri--Puder (`[HMP]`), and Wilton (`[Wilton2]`) theorems; results depending on
unrefereed preprints (`hJSZ`, `hAF`) or open questions (`hQ`) take them explicitly as hypotheses.
-/

public section

universe u

namespace Papers.arxiv_2602_12815

open scoped commutatorElement

/-! ### 1. Assembly Principle and Concrete Families (`cor:assembly`, `cor:examples`,
`cor:powers-basis`, `cor:powers`) -/

private lemma isProfinitelyRigid_zpowers_of_freeWord {F : Type*} [Group F] [IsFreeGroup F]
    [Group.FG F] {w : F} (hw : PaperLib.FreeGroup.IsFreeWordProfinitelyRigid w) :
    IsProfinitelyRigid (Subgroup.zpowers w) := by
  obtain ⟨e⟩ := IsFreeGroup.nonempty_mulEquiv_of_rank_eq
    (G := F) (H := FreeGroup (Fin (Group.rank F))) (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  have hrig := (isWordProfinitelyRigid_iff_isProfinitelyRigid_zpowers (e w)).mp <|
    (PaperLib.FreeGroup.isFreeWordProfinitelyRigid_iff_isWordProfinitelyRigid (e w)).mp
      ((PaperLib.FreeGroup.isFreeWordProfinitelyRigid_map_mulEquiv_iff e w).mpr hw)
  have hmap : (Subgroup.zpowers w).map e.toMonoidHom = Subgroup.zpowers (e w) := by
    rw [Subgroup.zpowers_eq_closure, MonoidHom.map_closure, Set.image_singleton,
      Subgroup.zpowers_eq_closure]
    rfl
  exact (isProfinitelyRigid_map_mulEquiv_iff e _).mp (hmap ▸ hrig)

private lemma isProfinitelyRigid_subgroupOf_iff_of_isFreeFactorIn
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {A H : Subgroup F} (hA : Group.IsFreeFactor _ A) (hHA : H ≤ A) (hH : H.FG) :
    IsProfinitelyRigid (H.subgroupOf A) ↔ IsProfinitelyRigid H := by
  obtain ⟨C, hAC⟩ := (Group.isFreeFactor_iff (H := A)).mp hA
  have hAC : IsInternalFreeProd A C := hAC
  have _ : IsFreeGroup A := hA.isFreeGroup
  have _ : Group.FG A := hA.group_fg
  have hC : Group.IsFreeFactor _ C := (Group.isFreeFactor_iff (H := C)).mpr ⟨A, hAC.comm⟩
  have _ : IsFreeGroup C := hC.isFreeGroup
  have _ : Group.FG C := hC.group_fg
  have hmap : ((H.subgroupOf A).map (Monoid.Coprod.inl : A →* Monoid.Coprod A C)).map
      hAC.mulEquiv.toMonoidHom = H := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨a, _⟩, haH, rfl⟩, rfl⟩
      simpa [hAC.mulEquiv_apply_inl] using (Subgroup.mem_subgroupOf.mp haH)
    · intro hx
      exact ⟨Monoid.Coprod.inl ⟨x, hHA hx⟩, ⟨⟨x, hHA hx⟩, hx, rfl⟩, hAC.mulEquiv_apply_inl _⟩
  rw [isProfinitelyRigid_coprod_inl_iff (P := C) hJSZ (subgroupOf_fg_of_fg hH hHA),
    ← isProfinitelyRigid_map_mulEquiv_iff hAC.mulEquiv, hmap]

/-- **Corollary `cor:assembly` (`main.tex:1728-1756`)**: choosing profinitely rigid words
`w_i ∈ A_i` in distinct free factors of `F = A_1 ∗ ⋯ ∗ A_k ∗ C` produces a universally profinitely
rigid subgroup `H = ⟨w_1, …, w_k⟩` whose algebraic closure is the free product of
`acl_{A_i}(⟨w_i⟩)` (holds also without assuming `w_i ≠ 1`). -/
theorem isProfinitelyRigid_zpowers_word_assembly
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {k : ℕ} {A : Fin k → Subgroup F} {C : Subgroup F}
    (hAC : IsInternalFreeProdI (Sum.elim A (fun _ : Unit ↦ C))) (w : ∀ i : Fin k, A i)
    (hw_rig : ∀ i,
      have _ : IsFreeGroup (A i) :=
        (Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)).isFreeGroup
      have _ : Group.FG (A i) :=
        (Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)).group_fg
      PaperLib.FreeGroup.IsFreeWordProfinitelyRigid (w i)) :
    let H : Subgroup F := ⨆ i : Fin k, Subgroup.zpowers (w i : F)
    IsProfinitelyRigid H ∧ IsUniversallyProfinitelyRigid H ∧
    algClosure H = ⨆ i : Fin k, (algClosure (Subgroup.zpowers (w i))).map (A i).subtype ∧
    ((∀ i, IsAlgebraic (Subgroup.zpowers (w i))) → algClosure H = ⨆ i : Fin k, A i) ∧
    ((∀ i, IsAlgebraic (Subgroup.zpowers (w i))) → C = ⊥ → IsAlgebraic H) := by
  intro H
  let H_fac : Fin k ⊕ Unit → Subgroup F :=
    Sum.elim (fun i ↦ Subgroup.zpowers (w i : F)) (fun _ ↦ ⊥)
  have hH_eq : (⨆ s, H_fac s) = H := le_antisymm
    (iSup_le fun s ↦ by
      rcases s with i | _
      · exact le_iSup (fun j : Fin k ↦ Subgroup.zpowers (w j : F)) i
      · exact bot_le)
    (iSup_le fun i ↦ le_iSup H_fac (.inl i))
  have hHA : ∀ s, H_fac s ≤ Sum.elim A (fun _ : Unit ↦ C) s := fun s ↦ by
    rcases s with i | _
    · exact Subgroup.zpowers_le.mpr (w i).2
    · exact bot_le
  have hfg : ∀ s, (H_fac s).FG := fun s ↦ by
    rcases s with i | _
    · exact fg_zpowers (w i : F)
    · exact (Subgroup.fg_iff _).mpr ⟨∅, by simp [H_fac], Set.finite_empty⟩
  have hsub_zpow : ∀ i : Fin k,
      (Subgroup.zpowers (w i : F)).subgroupOf (A i) = Subgroup.zpowers (w i) := fun i ↦ by
    ext _
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_iff, Subtype.ext_iff]
  have hrig : ∀ s, IsProfinitelyRigid (H_fac s) := fun s ↦ by
    rcases s with i | _
    · have hAiff : Group.IsFreeFactor _ (A i) :=
        Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)
      have _ : IsFreeGroup (A i) := hAiff.isFreeGroup
      have _ : Group.FG (A i) := hAiff.group_fg
      change IsProfinitelyRigid (Subgroup.zpowers (w i : F))
      rw [← isProfinitelyRigid_subgroupOf_iff_of_isFreeFactorIn hJSZ hAiff
        (Subgroup.zpowers_le.mpr (w i).2) (fg_zpowers _), hsub_zpow i]
      exact isProfinitelyRigid_zpowers_of_freeWord (hw_rig i)
    · exact isProfinitelyRigid_bot
  have hacl_eq : algClosure H =
      ⨆ i : Fin k, (algClosure (Subgroup.zpowers (w i))).map (A i).subtype := by
    rw [← hH_eq, algClosure_iSup_of_isInternal hAC H_fac hHA]
    have hfac_eq : ∀ i : Fin k, algClosure (Subgroup.zpowers (w i : F)) =
        (algClosure (Subgroup.zpowers (w i))).map (A i).subtype := fun i ↦ by
      have hAiff : Group.IsFreeFactor _ (A i) :=
        Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)
      have h1 := algClosure_subgroupOf_eq (Subgroup.zpowers_le.mpr (w i).2) hAiff
      rw [hsub_zpow i] at h1
      rw [← h1]
      exact (Subgroup.map_subgroupOf_eq_of_le
        (Subgroup.algebraicClosure_le_of_isFreeFactor hAiff
          (Subgroup.zpowers_le.mpr (w i).2))).symm
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun i ↦ (hfac_eq i).symm.le.trans (le_iSup (fun s ↦ algClosure (H_fac s)) (.inl i)))
    rcases s with i | _
    · exact (hfac_eq i).le.trans
        (le_iSup (fun j : Fin k ↦ (algClosure (Subgroup.zpowers (w j))).map (A j).subtype) i)
    · change Subgroup.algebraicClosure (⊥ : Subgroup F) ≤ _
      rw [Subgroup.algebraicClosure_eq_self_of_isFreeFactor (Group.isFreeFactor_bot _)]
      exact bot_le
  have halg_part : (∀ i, IsAlgebraic (Subgroup.zpowers (w i))) → algClosure H = ⨆ i : Fin k, A i :=
    fun halg ↦ by
      rw [hacl_eq]
      refine iSup_congr fun i ↦ ?_
      have _ : Group.FG (A i) :=
        (Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)).group_fg
      have halg_top : Subgroup.algebraicClosure (Subgroup.zpowers (w i)) = ⊤ :=
        (IsFreeGroup.algebraicClosure_eq_top_iff _).mpr (halg i)
      change (Subgroup.algebraicClosure (Subgroup.zpowers (w i))).map (A i).subtype = A i
      rw [halg_top, Subgroup.map_top, Subgroup.range_subtype]
  refine ⟨hH_eq ▸ (isProfinitelyRigid_iSup_of_isInternal_iff hJSZ hAC hHA hfg).mpr hrig,
    hH_eq ▸ isUniversallyProfinitelyRigid_iSup_of_isInternal hJSZ hAC hHA hfg hrig,
    hacl_eq, halg_part, fun halg hC ↦ ?_⟩
  change H.IsAlgebraicIn
  rw [← IsFreeGroup.algebraicClosure_eq_top_iff]
  change algClosure H = ⊤
  rw [halg_part halg, eq_top_iff, ← hAC.iSup_eq_top]
  exact iSup_le fun s ↦ by
    rcases s with i | _
    · exact le_iSup A i
    · change C ≤ _
      rw [hC]
      exact bot_le

/-- The five rigid-factor types of Corollary `cor:examples` (`main.tex:1763-1780`). -/
inductive RigidFactorType {F : Type u} [Group F] (A H : Subgroup F) : Prop
  | full (h : H = A)
  | rankOnePow (e : A ≃* FreeGroup (Fin 1)) (m : ℤ) (hm : m ≠ 0)
      (h : H = (Subgroup.zpowers (e.symm (FreeGroup.of 0 ^ m))).map A.subtype)
  | rankTwoCommutatorPow (e : A ≃* FreeGroup (Fin 2)) (d : ℤ) (hd : d ≠ 0)
      (h : H = (Subgroup.zpowers (e.symm (FreeGroup.commutatorWord ^ d))).map A.subtype)
  | orientableSurface (g : ℕ) (hg : 1 ≤ g) (e : A ≃* FreeGroup (Fin g ⊕ Fin g))
      (h : H = (Subgroup.zpowers (e.symm (TauCeti.SurfaceGroup.orientableWord
        (fun i ↦ FreeGroup.of (.inl i)) (fun i ↦ FreeGroup.of (.inr i)) Fin.elim0))).map A.subtype)
  | nonorientableSurface (c : ℕ) (hc : 1 ≤ c) (e : A ≃* FreeGroup (Fin c))
      (h : H = (Subgroup.zpowers (e.symm (TauCeti.SurfaceGroup.nonorientableWord
        (fun i ↦ FreeGroup.of i) Fin.elim0))).map A.subtype)

private lemma isProfinitelyRigid_zpowers_of_wordEquiv
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {A : Subgroup F} (hA : Group.IsFreeFactor _ A) {α : Type} [Finite α]
    (e : A ≃* FreeGroup α) {w : FreeGroup α} (hw : IsWordProfinitelyRigid w) :
    IsProfinitelyRigid ((Subgroup.zpowers (e.symm w)).map A.subtype) := by
  have _ : IsFreeGroup A := hA.isFreeGroup
  have _ : Group.FG A := hA.group_fg
  rw [← isProfinitelyRigid_subgroupOf_iff_of_isFreeFactorIn hJSZ hA (Subgroup.map_subtype_le _)
    (fg_map A.subtype (fg_zpowers _)), Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective A.subtype_injective]
  refine isProfinitelyRigid_zpowers_of_freeWord ?_
  rw [← PaperLib.FreeGroup.isFreeWordProfinitelyRigid_map_mulEquiv_iff e, e.apply_symm_apply]
  exact (PaperLib.FreeGroup.isFreeWordProfinitelyRigid_iff_isWordProfinitelyRigid w).mpr hw

/-- **Corollary `cor:examples` (`main.tex:1763-1796`)**: assuming `hJSZ` and `hAF` (plus `[PP]`,
`[HMP]`, `[Wilton2]`), any internal free product of factors of types (a)--(e) is
profinitely rigid and universally profinitely rigid. -/
theorem isProfinitelyRigid_of_rigidFactorType
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{u})
    (hAF : AscariFruchterNonorientableWordRigidityHypothesis)
    {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {k : ℕ} {A H_fac : Fin k → Subgroup F} {C : Subgroup F}
    (hAC : IsInternalFreeProdI (Sum.elim A (fun _ : Unit ↦ C)))
    (htype : ∀ i, RigidFactorType (A i) (H_fac i)) :
    IsProfinitelyRigid (⨆ i, H_fac i) ∧ IsUniversallyProfinitelyRigid (⨆ i, H_fac i) := by
  let H_ext : Fin k ⊕ Unit → Subgroup F := Sum.elim H_fac (fun _ ↦ ⊥)
  have hH_eq : (⨆ s, H_ext s) = ⨆ i, H_fac i := le_antisymm
    (iSup_le fun s ↦ by
      rcases s with i | _
      · exact le_iSup H_fac i
      · exact bot_le)
    (iSup_le fun i ↦ le_iSup H_ext (.inl i))
  have hHA : ∀ s, H_ext s ≤ Sum.elim A (fun _ : Unit ↦ C) s := fun s ↦ by
    rcases s with i | _
    · change H_fac i ≤ A i
      rcases htype i with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · exact h.le
      all_goals rw [h]; exact Subgroup.map_subtype_le _
    · exact bot_le
  have hfg : ∀ s, (H_ext s).FG := fun s ↦ by
    rcases s with i | _
    · change (H_fac i).FG
      rcases htype i with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · exact h ▸ (Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)).fg
      all_goals rw [h]; exact fg_map (A i).subtype (fg_zpowers _)
    · exact (Subgroup.fg_iff _).mpr ⟨∅, by simp [H_ext], Set.finite_empty⟩
  have hrig : ∀ s, IsProfinitelyRigid (H_ext s) := fun s ↦ by
    rcases s with i | _
    · have hAiff : Group.IsFreeFactor _ (A i) :=
        Group.IsFreeFactor.of_coprodI_bijective hAC (.inl i)
      change IsProfinitelyRigid (H_fac i)
      rcases htype i with h | ⟨e, m, _, h⟩ | ⟨e, d, hd, h⟩ | ⟨g, hg, e, h⟩ | ⟨c, hc, e, h⟩
      · exact h ▸ isProfinitelyRigid_of_isFreeFactorIn hAiff
      · rw [h]
        exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff e
          (PaperLib.FreeGroup.isWordProfinitelyRigid_of_pow m)
      · rw [h]
        exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff e
          (PaperLib.FreeGroup.hananyMeiriPuder_commutatorPow_wordProfinitelyRigid d hd)
      · rw [h]
        exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff e
          (PaperLib.FreeGroup.wilton_orientableSurfaceWord_wordProfinitelyRigid hg)
      · rw [h]
        exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff e
          ((ascariFruchterNonorientableWordRigidityHypothesis_iff).mp hAF c hc)
    · exact isProfinitelyRigid_bot
  exact ⟨hH_eq ▸ (isProfinitelyRigid_iSup_of_isInternal_iff hJSZ hAC hHA hfg).mpr hrig,
    hH_eq ▸ isUniversallyProfinitelyRigid_iSup_of_isInternal hJSZ hAC hHA hfg hrig⟩

private noncomputable def zpowersOfEquivFreeGroupOne {α : Type*} (a : α) :
    Subgroup.zpowers (FreeGroup.of a) ≃* FreeGroup (Fin 1) := by
  let f : FreeGroup (Fin 1) →* Subgroup.zpowers (FreeGroup.of a) :=
    FreeGroup.lift fun _ ↦ ⟨FreeGroup.of a, Subgroup.mem_zpowers _⟩
  let g : Subgroup.zpowers (FreeGroup.of a) →* FreeGroup (Fin 1) :=
    (FreeGroup.lift fun b ↦ @ite _ (b = a) (Classical.propDecidable _) (FreeGroup.of 0) 1).comp
      (Subgroup.zpowers (FreeGroup.of a)).subtype
  exact (MonoidHom.toMulEquiv f g
    (FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i; simp [f, g])
    (MonoidHom.ext fun ⟨x, m, hm⟩ ↦ by
      rw [show (⟨x, m, hm⟩ : Subgroup.zpowers (FreeGroup.of a)) =
        ⟨FreeGroup.of a, Subgroup.mem_zpowers _⟩ ^ m from Subtype.ext hm.symm]
      simp [f, g])).symm

private lemma isProfinitelyRigid_zpowers_of_pow_single
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {n : ℕ} (i : Fin n) (k : ℤ) :
    IsProfinitelyRigid (Subgroup.zpowers (FreeGroup.of i ^ k)) := by
  have hAiff :=
    Group.IsFreeFactor.of_coprodI_bijective (isInternal_zpowers_freeGroup_of (Fin n)) i
  have hmap : (Subgroup.zpowers ((zpowersOfEquivFreeGroupOne i).symm (FreeGroup.of 0 ^ k))).map
      (Subgroup.zpowers (FreeGroup.of i)).subtype = Subgroup.zpowers (FreeGroup.of i ^ k) := by
    ext _
    simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff, Subgroup.coe_subtype]
    have hgen : ((zpowersOfEquivFreeGroupOne i).symm (FreeGroup.of 0 ^ k) : FreeGroup (Fin n)) =
        FreeGroup.of i ^ k := by simp [zpowersOfEquivFreeGroupOne]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, h⟩ ↦ ⟨t, by rw [← h, Subgroup.coe_zpow, hgen]⟩,
      fun ⟨t, h⟩ ↦ ⟨_, ⟨t, rfl⟩, by rw [Subgroup.coe_zpow, hgen, h]⟩⟩
  rw [← hmap]
  exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff (zpowersOfEquivFreeGroupOne i)
    (PaperLib.FreeGroup.isWordProfinitelyRigid_of_pow k)

/-- **Corollary `cor:powers` (`main.tex:345-350, 1811-1816`)**: assuming `hJSZ` only, for `r ≤ n`
and integers `m_1, …, m_r`, `⟨x_1^{m_1}, …, x_r^{m_r}⟩` is profinitely rigid and universally
profinitely rigid in `F_n` (holds also without assuming `m_i ≠ 0`). -/
theorem isProfinitelyRigid_zpowers_fin_pow
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {r n : ℕ} (hrn : r ≤ n) (m : Fin r → ℤ) :
    let H : Subgroup (FreeGroup (Fin n)) :=
      ⨆ i : Fin r, Subgroup.zpowers (FreeGroup.of (Fin.castLE hrn i) ^ m i)
    IsProfinitelyRigid H ∧ IsUniversallyProfinitelyRigid H := by
  intro H
  have hA := isInternal_zpowers_freeGroup_of (Fin n)
  let H_fac : Fin n → Subgroup (FreeGroup (Fin n)) := fun i ↦
    if h : i.1 < r then Subgroup.zpowers (FreeGroup.of i ^ m ⟨i.1, h⟩) else ⊥
  have hH_eq : (⨆ i : Fin n, H_fac i) = H := le_antisymm
    (iSup_le fun i ↦ by
      by_cases hi : i.1 < r
      · simpa [H_fac, hi] using le_iSup
          (fun j : Fin r ↦ Subgroup.zpowers (FreeGroup.of (Fin.castLE hrn j) ^ m j)) ⟨i.1, hi⟩
      · simp [H_fac, hi])
    (iSup_le fun i ↦ by
      have hcast : H_fac (Fin.castLE hrn i) =
          Subgroup.zpowers (FreeGroup.of (Fin.castLE hrn i) ^ m i) := by
        simp [H_fac]
      rw [← hcast]
      exact le_iSup H_fac (Fin.castLE hrn i))
  have hHA : ∀ i, H_fac i ≤ Subgroup.zpowers (FreeGroup.of i) := fun i ↦ by
    by_cases hi : i.1 < r
    · simp only [H_fac, hi, dite_true]
      exact Subgroup.zpowers_le.mpr ⟨m ⟨i.1, hi⟩, rfl⟩
    · simp [H_fac, hi]
  have hfg : ∀ i, (H_fac i).FG := fun i ↦ by
    by_cases hi : i.1 < r
    · simp only [H_fac, hi, dite_true]
      exact fg_zpowers _
    · simp only [H_fac, hi, dite_false]
      exact (Subgroup.fg_iff _).mpr ⟨∅, by simp, Set.finite_empty⟩
  have hrig : ∀ i, IsProfinitelyRigid (H_fac i) := fun i ↦ by
    by_cases hi : i.1 < r
    · simp only [H_fac, hi, dite_true]
      exact isProfinitelyRigid_zpowers_of_pow_single hJSZ i _
    · simp only [H_fac, hi, dite_false]
      exact isProfinitelyRigid_bot
  exact ⟨hH_eq ▸ (isProfinitelyRigid_iSup_of_isInternal_iff hJSZ hA hHA hfg).mpr hrig,
    hH_eq ▸ isUniversallyProfinitelyRigid_iSup_of_isInternal hJSZ hA hHA hfg hrig⟩

/-- **Corollary `cor:powers-basis` (`main.tex:1799-1809`)**: assuming `hJSZ` only (without `hAF`
or `[HMP]`), `⟨x_1^{a_1}, …, x_n^{a_n}⟩` is profinitely rigid and universally profinitely rigid
in `F_n` (holds also without assuming `a_i ≠ 0`). -/
theorem isProfinitelyRigid_zpowers_basis_pow
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {n : ℕ} (a : Fin n → ℤ) :
    let H : Subgroup (FreeGroup (Fin n)) := ⨆ i : Fin n, Subgroup.zpowers (FreeGroup.of i ^ a i)
    IsProfinitelyRigid H ∧ IsUniversallyProfinitelyRigid H :=
  isProfinitelyRigid_zpowers_fin_pow hJSZ le_rfl a

/-! ### 2. Rigid Subgroups of Arbitrary Rank with Full Algebraic Closure (`cor:ranks`) -/

private def freeGroupSigmaEquivCoprodI {ι : Type*} (J : ι → Type*) :
    FreeGroup (Σ i, J i) ≃* Monoid.CoprodI (fun i ↦ FreeGroup (J i)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun p ↦
      Monoid.CoprodI.of (M := fun i ↦ FreeGroup (J i)) (i := p.1) (FreeGroup.of p.2))
    (Monoid.CoprodI.lift fun i ↦ FreeGroup.lift fun j ↦ FreeGroup.of ⟨i, j⟩)
    (FreeGroup.ext_hom _ _ fun _ ↦ by simp)
    (Monoid.CoprodI.ext_hom _ _ fun _ ↦ FreeGroup.ext_hom _ _ fun _ ↦ by simp)

private def sigmaFactorSubgroup {ι α : Type*} {J : ι → Type*} (e : (Σ i, J i) ≃ α) (i : ι) :
    Subgroup (FreeGroup α) :=
  (Monoid.CoprodI.of (M := fun j ↦ FreeGroup (J j)) (i := i)).range.map
    ((freeGroupSigmaEquivCoprodI J).symm.trans (FreeGroup.freeGroupCongr e)).toMonoidHom

private lemma isInternal_sigmaFactorSubgroup {ι α : Type*} {J : ι → Type*} (e : (Σ i, J i) ≃ α) :
    IsInternalFreeProdI (sigmaFactorSubgroup e) :=
  isInternalFreeProdI_range_of.map_mulEquiv
    ((freeGroupSigmaEquivCoprodI J).symm.trans (FreeGroup.freeGroupCongr e))

private noncomputable def sigmaFactorEquiv {ι α : Type*} {J : ι → Type*} (e : (Σ i, J i) ≃ α)
    (i : ι) : sigmaFactorSubgroup e i ≃* FreeGroup (J i) :=
  let eF := (freeGroupSigmaEquivCoprodI J).symm.trans (FreeGroup.freeGroupCongr e)
  let hof := Monoid.CoprodI.of (M := fun j ↦ FreeGroup (J j)) (i := i)
  ((Subgroup.equivMapOfInjective hof.range eF.toMonoidHom (fun _ _ h ↦ eF.injective h)).symm).trans
    (MulEquiv.ofBijective hof.rangeRestrict
      ⟨fun _ _ h ↦ Monoid.CoprodI.of_injective (M := fun j ↦ FreeGroup (J j)) i
          (congrArg Subtype.val h),
       hof.rangeRestrict_surjective⟩).symm

private lemma coe_sigmaFactorEquiv_symm {ι α : Type*} {J : ι → Type*} (e : (Σ i, J i) ≃ α)
    (i : ι) (x : FreeGroup (J i)) :
    ((sigmaFactorEquiv e i).symm x : FreeGroup α) =
      FreeGroup.freeGroupCongr e ((freeGroupSigmaEquivCoprodI J).symm
        (Monoid.CoprodI.of (M := fun j ↦ FreeGroup (J j)) (i := i) x)) := rfl

private noncomputable def freeGroupOneEquivZpowers {G : Type*} [Group G] [IsMulTorsionFree G]
    {x : G} (hx : x ≠ 1) : FreeGroup (Fin 1) ≃* Subgroup.zpowers x :=
  MulEquiv.ofBijective (FreeGroup.lift fun _ : Fin 1 ↦ (⟨x, Subgroup.mem_zpowers x⟩ :
      Subgroup.zpowers x))
    ⟨fun u v huv ↦ by
      have hpow : ∀ z : FreeGroup (Fin 1), ∃ t : ℤ, z = FreeGroup.of 0 ^ t := fun z ↦ by
        induction z using FreeGroup.induction_on with
        | one => exact ⟨0, by simp⟩
        | of k => fin_cases k; exact ⟨1, by simp⟩
        | inv_of k _ => fin_cases k; exact ⟨-1, by simp⟩
        | mul _ _ hu hv =>
          obtain ⟨t₁, rfl⟩ := hu
          obtain ⟨t₂, rfl⟩ := hv
          exact ⟨t₁ + t₂, by rw [zpow_add]⟩
      obtain ⟨t₁, rfl⟩ := hpow u
      obtain ⟨t₂, rfl⟩ := hpow v
      have hv' : x ^ t₁ = x ^ t₂ := by
        have := congrArg Subtype.val huv
        simpa using this
      have ht : t₁ = t₂ := sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff_right hx).mp
        (by rw [zpow_sub, hv', mul_inv_cancel]))
      rw [ht],
     fun ⟨_, t, ht⟩ ↦ ⟨FreeGroup.of 0 ^ t, Subtype.ext (by simpa using ht)⟩⟩

private lemma freeGroupOneEquivZpowers_of {G : Type*} [Group G] [IsMulTorsionFree G]
    {x : G} (hx : x ≠ 1) :
    freeGroupOneEquivZpowers hx (FreeGroup.of 0) = ⟨x, Subgroup.mem_zpowers x⟩ := by
  change FreeGroup.lift (fun _ : Fin 1 ↦ (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x))
    (FreeGroup.of 0) = _
  exact FreeGroup.lift_apply_of

private lemma map_zpowers_subtype {G : Type*} [Group G] (A : Subgroup G) (x : A) :
    (Subgroup.zpowers x).map A.subtype = Subgroup.zpowers (x : G) := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff, Subgroup.coe_subtype]
  exact ⟨fun ⟨_, ⟨t, rfl⟩, htx⟩ ↦ ⟨t, by rw [← Subgroup.coe_zpow]; exact htx⟩,
    fun ⟨t, ht⟩ ↦ ⟨x ^ t, ⟨t, rfl⟩, by rw [Subgroup.coe_zpow, ht]⟩⟩

private lemma isInternal_sum_elim_bot {F : Type*} [Group F] {ι : Type*}
    {A : ι → Subgroup F} (hA : IsInternalFreeProdI A) :
    IsInternalFreeProdI (Sum.elim A (fun _ : Unit ↦ (⊥ : Subgroup F))) := by
  let eL : ∀ i : ι, ↥(Sum.elim A (fun _ : Unit ↦ (⊥ : Subgroup F)) (.inl i)) ≃* ↥(A i) :=
    fun _ ↦ MulEquiv.refl _
  let toF : Monoid.CoprodI (fun s : ι ⊕ Unit ↦ ↥(Sum.elim A (fun _ ↦ (⊥ : Subgroup F)) s)) →*
      Monoid.CoprodI (fun i : ι ↦ ↥(A i)) :=
    Monoid.CoprodI.lift fun s ↦ match s with
      | .inl i => (Monoid.CoprodI.of (M := fun j ↦ ↥(A j)) (i := i)).comp (eL i).toMonoidHom
      | .inr () => 1
  let invF : Monoid.CoprodI (fun i : ι ↦ ↥(A i)) →*
      Monoid.CoprodI (fun s : ι ⊕ Unit ↦ ↥(Sum.elim A (fun _ ↦ (⊥ : Subgroup F)) s)) :=
    Monoid.CoprodI.lift fun i ↦
      (Monoid.CoprodI.of (M := fun s ↦ ↥(Sum.elim A (fun _ ↦ (⊥ : Subgroup F)) s))
        (i := .inl i)).comp (eL i).symm.toMonoidHom
  refine IsInternalFreeProdI.of_mulEquiv ((MonoidHom.toMulEquiv toF invF
    (Monoid.CoprodI.ext_hom _ _ fun s ↦ match s with
      | .inl i => MonoidHom.ext fun x ↦ by
          dsimp only [toF, invF, MonoidHom.comp_apply, MonoidHom.id_apply]
          rw [Monoid.CoprodI.lift_of]
          dsimp only [MonoidHom.comp_apply]
          rw [Monoid.CoprodI.lift_of]
          exact congrArg (Monoid.CoprodI.of (i := Sum.inl i)) ((eL i).symm_apply_apply x)
      | .inr () => MonoidHom.ext fun x ↦ by
          have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
          subst hx
          simp only [map_one])
    (Monoid.CoprodI.ext_hom _ _ fun i ↦ MonoidHom.ext fun x ↦ by
      dsimp only [toF, invF, MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [Monoid.CoprodI.lift_of]
      dsimp only [MonoidHom.comp_apply]
      rw [Monoid.CoprodI.lift_of]
      exact congrArg (Monoid.CoprodI.of (i := i)) ((eL i).apply_symm_apply x))).trans
    hA.mulEquiv) fun s x ↦ ?_
  rcases s with i | ⟨⟩
  · change hA.mulEquiv (toF (Monoid.CoprodI.of x)) = (x : F)
    dsimp only [toF]
    rw [Monoid.CoprodI.lift_of]
    exact hA.mulEquiv_apply_of (eL i x)
  · have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
    subst hx
    simp only [map_one]
    rfl

private lemma nonorientableWord_ne_one {c : ℕ} (hc : 1 ≤ c) :
    TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0 ≠ 1 := by
  intro h
  let φ : FreeGroup (Fin c) →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have h1 := congrArg φ h
  rw [map_one, TauCeti.SurfaceGroup.map_nonorientableWord,
    TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one] at h1
  have hfn : (fun i : Fin c ↦ φ (FreeGroup.of i) ^ 2) = fun _ ↦ Multiplicative.ofAdd (2 : ℤ) :=
    funext fun _ ↦ by simp [φ, sq, ← ofAdd_add]
  rw [hfn, List.ofFn_const, List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm] at h1
  have hz : (2 * (c : ℤ)) = 0 := Multiplicative.ofAdd.injective h1
  omega

private lemma map_nonorientableWord_zmod2 {c : ℕ}
    (f : FreeGroup (Fin c) →* Multiplicative (ZMod 2)) :
    f (TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0) = 1 := by
  rw [TauCeti.SurfaceGroup.map_nonorientableWord, TauCeti.SurfaceGroup.nonorientableWord_def,
    List.ofFn_zero, List.prod_nil, mul_one]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Multiplicative.toAdd.injective (by
    have hz : ∀ z : ZMod 2, z + z = 0 := by decide
    simpa [sq] using hz (Multiplicative.toAdd (f (FreeGroup.of i))))

private lemma isAlgebraic_nonorientableWord {c : ℕ} (_hc : 1 ≤ c) :
    IsAlgebraic (Subgroup.zpowers
      (TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0)) := by
  let w := TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i) Fin.elim0
  change (Subgroup.zpowers w).IsAlgebraicIn
  rw [Subgroup.isAlgebraicIn_iff]
  intro B hB hwB
  have hw_mem : w ∈ B := hwB (Subgroup.mem_zpowers w)
  by_contra hBne
  obtain ⟨D, hBD⟩ := (Group.isFreeFactor_iff (H := B)).mp hB
  have hBD : IsInternalFreeProd B D := hBD
  have hDff : Group.IsFreeFactor _ D := Group.isFreeFactor_iff.mpr ⟨B, hBD.comm⟩
  have _ : Group.FG D := hDff.group_fg
  have _ : IsFreeGroup D := hDff.isFreeGroup
  have hDne : D ≠ ⊥ := fun hDb ↦ hBne (by simpa [hDb] using hBD.sup_eq_top)
  have hDrk : 1 ≤ Group.rank D := by
    by_contra hlt
    push Not at hlt
    obtain ⟨eD⟩ := IsFreeGroup.nonempty_mulEquiv_of_rank_eq (G := D) (H := FreeGroup (Fin 0))
      (by rw [Nat.lt_one_iff.mp hlt, FreeGroup.rank_eq_card, Nat.card_fin])
    have hsub : ∀ z : FreeGroup (Fin 0), z = 1 := fun z ↦ by
      induction z using FreeGroup.induction_on with
      | one => rfl
      | of i => exact Fin.elim0 i
      | inv_of i _ => exact Fin.elim0 i
      | mul _ _ hu hv => rw [hu, hv, mul_one]
    exact hDne ((Subgroup.eq_bot_iff_forall D).mpr fun x hx ↦
      congrArg Subtype.val
        (eD.injective ((hsub _).trans (map_one eD).symm) : (⟨x, hx⟩ : D) = 1))
  obtain ⟨eD⟩ := IsFreeGroup.nonempty_mulEquiv_of_rank_eq (G := D)
    (H := FreeGroup (Fin (Group.rank D))) (by rw [FreeGroup.rank_eq_card, Nat.card_fin])
  -- Choose `a : F_c →* ZMod 2` vanishing on `B` and nontrivial on `D`.
  let aD : D →* Multiplicative (ZMod 2) :=
    (FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)).comp eD.toMonoidHom
  let a : FreeGroup (Fin c) →* Multiplicative (ZMod 2) :=
    (Monoid.Coprod.lift 1 aD).comp hBD.mulEquiv.symm.toMonoidHom
  have ha_B : ∀ x : B, a x = 1 := fun x ↦ by
    change Monoid.Coprod.lift (1 : B →* _) aD (hBD.mulEquiv.symm (x : FreeGroup (Fin c))) = 1
    rw [hBD.mulEquiv_symm_apply_coe_left, Monoid.Coprod.lift_apply_inl]; rfl
  have ha_D : ∀ y : D, a y = aD y := fun y ↦ by
    change Monoid.Coprod.lift (1 : B →* _) aD (hBD.mulEquiv.symm (y : FreeGroup (Fin c))) = aD y
    rw [hBD.mulEquiv_symm_apply_coe_right, Monoid.Coprod.lift_apply_inr]
  have ha_ne : ∃ k : Fin c, Multiplicative.toAdd (a (FreeGroup.of k)) = 1 := by
    by_contra hall
    push Not at hall
    have hz2 : ∀ v : ZMod 2, v ≠ 1 → v = 0 := by decide
    have ha1 : a = 1 := FreeGroup.ext_hom _ _ fun i ↦
      Multiplicative.toAdd.injective (hz2 _ (hall i))
    let d₀ : D := eD.symm (FreeGroup.of ⟨0, hDrk⟩)
    have h0 : a d₀.1 = 1 := DFunLike.congr_fun ha1 d₀.1
    rw [ha_D d₀] at h0
    simp only [aD, d₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      FreeGroup.lift_apply_of] at h0
    exact absurd (Multiplicative.ofAdd.injective h0) (by decide)
  obtain ⟨k₀, hk₀⟩ := ha_ne
  -- Choose `b : F_c →* ZMod 2` dual to `FreeGroup.of k₀`.
  let b : FreeGroup (Fin c) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun i ↦ if i = k₀ then Multiplicative.ofAdd (1 : ZMod 2) else 1
  -- Two `ZMod 2` projections on `DihedralGroup 4` whose product controls squaring.
  let π₁ : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ match x with
        | .r i => Multiplicative.ofAdd (i.val : ZMod 2)
        | .sr i => Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod 2)
      map_one' := by decide
      map_mul' := by decide }
  let π₂ : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ match x with
        | .r i => Multiplicative.ofAdd (i.val : ZMod 2)
        | .sr i => Multiplicative.ofAdd (i.val : ZMod 2)
      map_one' := by decide
      map_mul' := by decide }
  have hsq : ∀ x : DihedralGroup 4,
      x ^ 2 = if Multiplicative.toAdd (π₁ x) * Multiplicative.toAdd (π₂ x) = 1
        then DihedralGroup.r 2 else 1 := by decide
  let embB : Multiplicative (ZMod 2) →* DihedralGroup 4 :=
    { toFun := fun t ↦ if Multiplicative.toAdd t = 0 then DihedralGroup.r 0 else DihedralGroup.sr 1
      map_one' := by decide
      map_mul' := by
        intro x y
        change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then _ else _) = _
        have hmul : ∀ u v : ZMod 2,
            (if u + v = 0 then (DihedralGroup.r 0 : DihedralGroup 4) else DihedralGroup.sr 1) =
            (if u = 0 then (DihedralGroup.r 0 : DihedralGroup 4) else DihedralGroup.sr 1) *
            (if v = 0 then (DihedralGroup.r 0 : DihedralGroup 4) else DihedralGroup.sr 1) := by
          decide
        exact hmul (Multiplicative.toAdd x) (Multiplicative.toAdd y) }
  let liftPair : ZMod 2 → ZMod 2 → DihedralGroup 4 := fun u v ↦
    if u = 0 then (if v = 0 then DihedralGroup.r 0 else DihedralGroup.sr 1)
    else (if v = 0 then DihedralGroup.sr 0 else DihedralGroup.r 1)
  let ΦB : B →* DihedralGroup 4 := embB.comp (b.comp B.subtype)
  let ΦD : D →* DihedralGroup 4 :=
    (FreeGroup.lift fun j ↦ liftPair
      (Multiplicative.toAdd (a (eD.symm (FreeGroup.of j))))
      (Multiplicative.toAdd (b (eD.symm (FreeGroup.of j))))).comp eD.toMonoidHom
  let Φ : FreeGroup (Fin c) →* DihedralGroup 4 :=
    (Monoid.Coprod.lift ΦB ΦD).comp hBD.mulEquiv.symm.toMonoidHom
  have hΦ_B : ∀ x : B, Φ x = ΦB x := fun x ↦ by
    change Monoid.Coprod.lift ΦB ΦD (hBD.mulEquiv.symm (x : FreeGroup (Fin c))) = ΦB x
    rw [hBD.mulEquiv_symm_apply_coe_left, Monoid.Coprod.lift_apply_inl]
  have hΦ_D : ∀ y : D, Φ y = ΦD y := fun y ↦ by
    change Monoid.Coprod.lift ΦB ΦD (hBD.mulEquiv.symm (y : FreeGroup (Fin c))) = ΦD y
    rw [hBD.mulEquiv_symm_apply_coe_right, Monoid.Coprod.lift_apply_inr]
  have hπ₁_lp : ∀ u v : ZMod 2, Multiplicative.toAdd (π₁ (liftPair u v)) = u := by decide
  have hπ₂_lp : ∀ u v : ZMod 2, Multiplicative.toAdd (π₂ (liftPair u v)) = v := by decide
  have hπ₁_emb : ∀ t : Multiplicative (ZMod 2), π₁ (embB t) = 1 := by
    have h : ∀ u : ZMod 2,
        π₁ (if u = 0 then DihedralGroup.r 0 else DihedralGroup.sr 1) = 1 := by decide
    exact fun t ↦ h (Multiplicative.toAdd t)
  have hπ₂_emb : ∀ t : Multiplicative (ZMod 2), π₂ (embB t) = t := by
    have h : ∀ u : ZMod 2,
        Multiplicative.toAdd (π₂ (if u = 0 then DihedralGroup.r 0 else DihedralGroup.sr 1)) =
          u := by decide
    exact fun t ↦ Multiplicative.toAdd.injective (h (Multiplicative.toAdd t))
  have hπ₁Φ : π₁.comp Φ = a := by
    have hcomp : (π₁.comp Φ).comp hBD.mulEquiv.toMonoidHom = a.comp hBD.mulEquiv.toMonoidHom := by
      apply Monoid.Coprod.hom_ext
      · ext x
        change π₁ (Φ x) = a x
        rw [hΦ_B, ha_B]; exact hπ₁_emb _
      · apply MonoidHom.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := eD.symm.surjective y
        have hDhom : ((π₁.comp Φ).comp D.subtype).comp eD.symm.toMonoidHom =
            (a.comp D.subtype).comp eD.symm.toMonoidHom := by
          apply FreeGroup.ext_hom; intro j
          change π₁ (Φ (eD.symm (FreeGroup.of j))) = a (eD.symm (FreeGroup.of j))
          rw [hΦ_D]
          simp only [ΦD, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
            FreeGroup.lift_apply_of]
          exact Multiplicative.toAdd.injective (hπ₁_lp _ _)
        exact DFunLike.congr_fun hDhom z
    exact MonoidHom.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := hBD.mulEquiv.surjective x
      exact DFunLike.congr_fun hcomp z
  have hπ₂Φ : π₂.comp Φ = b := by
    have hcomp : (π₂.comp Φ).comp hBD.mulEquiv.toMonoidHom = b.comp hBD.mulEquiv.toMonoidHom := by
      apply Monoid.Coprod.hom_ext
      · ext x
        change π₂ (Φ x) = b x
        rw [hΦ_B]; exact hπ₂_emb _
      · apply MonoidHom.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := eD.symm.surjective y
        have hDhom : ((π₂.comp Φ).comp D.subtype).comp eD.symm.toMonoidHom =
            (b.comp D.subtype).comp eD.symm.toMonoidHom := by
          apply FreeGroup.ext_hom; intro j
          change π₂ (Φ (eD.symm (FreeGroup.of j))) = b (eD.symm (FreeGroup.of j))
          rw [hΦ_D]
          simp only [ΦD, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
            FreeGroup.lift_apply_of]
          exact Multiplicative.toAdd.injective (hπ₂_lp _ _)
        exact DFunLike.congr_fun hDhom z
    exact MonoidHom.ext fun x ↦ by
      obtain ⟨z, rfl⟩ := hBD.mulEquiv.surjective x
      exact DFunLike.congr_fun hcomp z
  -- Compute `Φ w` directly: only the `k₀`-th factor contributes `DihedralGroup.r 2`.
  have hlist_single : ∀ (n : ℕ) (k : Fin n) (x : DihedralGroup 4),
      (List.ofFn fun i : Fin n ↦ if i = k then x else 1).prod = x := by
    intro n
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k x
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp only [↓reduceIte, Fin.succ_ne_zero]
        have hones : ∀ m : ℕ, (List.ofFn fun _ : Fin m ↦ (1 : DihedralGroup 4)).prod = 1 := by
          intro m; induction m with
          | zero => simp
          | succ m ihm => rw [List.ofFn_succ, List.prod_cons, one_mul, ihm]
        rw [hones, mul_one]
      · simp only [(Fin.succ_ne_zero k').symm, ↓reduceIte, one_mul, Fin.succ_inj]
        exact ih k' x
  have hΦw_eq : Φ w = DihedralGroup.r 2 := by
    rw [show w = TauCeti.SurfaceGroup.nonorientableWord (fun i : Fin c ↦ FreeGroup.of i)
        Fin.elim0 from rfl, TauCeti.SurfaceGroup.map_nonorientableWord,
      TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    have hterm : ∀ i : Fin c,
        (Φ (FreeGroup.of i)) ^ 2 = if i = k₀ then DihedralGroup.r 2 else 1 := fun i ↦ by
      rw [hsq]
      have h1 : π₁ (Φ (FreeGroup.of i)) = a (FreeGroup.of i) :=
        DFunLike.congr_fun hπ₁Φ (FreeGroup.of i)
      have h2 : π₂ (Φ (FreeGroup.of i)) = b (FreeGroup.of i) :=
        DFunLike.congr_fun hπ₂Φ (FreeGroup.of i)
      rw [h1, h2]
      by_cases hi : i = k₀
      · subst hi
        simp only [b, FreeGroup.lift_apply_of, ↓reduceIte, toAdd_ofAdd, hk₀, mul_one]
      · simp only [b, FreeGroup.lift_apply_of, hi, ↓reduceIte, toAdd_one, mul_zero,
          zero_ne_one]
    simp_rw [hterm]
    exact hlist_single c k₀ (DihedralGroup.r 2)
  -- On the other hand `w ∈ B`, so `Φ w = embB (b w) ∈ {r 0, sr 1}`, contradiction.
  have hΦw_B : Φ w = embB (b w) := hΦ_B ⟨w, hw_mem⟩
  rw [hΦw_eq] at hΦw_B
  have hcontra : ∀ t : ZMod 2,
      (DihedralGroup.r 2 : DihedralGroup 4) ≠
        (if t = 0 then DihedralGroup.r 0 else DihedralGroup.sr 1) := by decide
  exact hcontra (Multiplicative.toAdd (b w)) hΦw_B

/-- **Corollary `cor:ranks` (`main.tex:1819-1875`)**: assuming `hJSZ` and `hAF`, for every
`n ≥ 2` and `1 ≤ r ≤ n`, `F_n` contains a finitely generated, universally profinitely rigid
proper infinite-index subgroup `H` of rank `r` with `acl_{F_n}(H) = F_n`. -/
theorem exists_isProfinitelyRigid_rank_algClosure_eq_top_infiniteIndex
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    (hAF : AscariFruchterNonorientableWordRigidityHypothesis)
    {n r : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (H : Subgroup (FreeGroup (Fin n))) (hH : H.FG),
      IsProfinitelyRigid H ∧ IsUniversallyProfinitelyRigid H ∧
      (have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH; Group.rank H = r) ∧
      algClosure H = ⊤ ∧ H ≠ ⊤ ∧ ¬ H.FiniteIndex := by
  let sz : Fin r → ℕ := fun i ↦ if i.1 = 0 then n - r + 1 else 1
  have hsz_pos : ∀ i : Fin r, 1 ≤ sz i := fun i ↦ by dsimp [sz]; split_ifs <;> omega
  have hcard : Fintype.card (Σ i : Fin r, Fin (sz i)) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hi0 : (⟨0, hr1⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hi0]
    have hrest : ∑ i ∈ Finset.univ.erase (⟨0, hr1⟩ : Fin r), sz i = r - 1 := by
      have h1 : ∀ i ∈ Finset.univ.erase (⟨0, hr1⟩ : Fin r), sz i = 1 := fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
        simp [sz, hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hi0, Finset.card_univ, Fintype.card_fin]
    have h0 : sz ⟨0, hr1⟩ = n - r + 1 := by simp [sz]
    omega
  let eIdx : (Σ i : Fin r, Fin (sz i)) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let A : Fin r → Subgroup (FreeGroup (Fin n)) := sigmaFactorSubgroup eIdx
  have hA : IsInternalFreeProdI A := isInternal_sigmaFactorSubgroup eIdx
  let eA : ∀ i : Fin r, A i ≃* FreeGroup (Fin (sz i)) := sigmaFactorEquiv eIdx
  let w : ∀ i : Fin r, FreeGroup (Fin (sz i)) := fun i ↦
    TauCeti.SurfaceGroup.nonorientableWord (fun j : Fin (sz i) ↦ FreeGroup.of j) Fin.elim0
  let H_fac : Fin r → Subgroup (FreeGroup (Fin n)) := fun i ↦
    (Subgroup.zpowers ((eA i).symm (w i))).map (A i).subtype
  let H : Subgroup (FreeGroup (Fin n)) := ⨆ i : Fin r, H_fac i
  have hHA : ∀ i : Fin r, H_fac i ≤ A i := fun i ↦ Subgroup.map_subtype_le _
  have hHfg : H.FG := fg_iSup_of_finite fun i ↦ fg_map (A i).subtype (fg_zpowers _)
  have ⟨hHrig, hHuniv⟩ := isProfinitelyRigid_of_rigidFactorType hJSZ hAF
    (isInternal_sum_elim_bot hA) fun i ↦
    RigidFactorType.nonorientableSurface (sz i) (hsz_pos i) (eA i) rfl
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hHfg
  have hHrank : Group.rank H = r := by
    have hHint := isInternal_iSup_of_le hA hHA
    have heFac : ∀ i : Fin r, ↥((H_fac i).subgroupOf H) ≃* FreeGroup (Fin 1) := fun i ↦ by
      have hne : ((eA i).symm (w i) : FreeGroup (Fin n)) ≠ 1 := fun h1 ↦
        nonorientableWord_ne_one (hsz_pos i)
          ((eA i).symm.injective (Subtype.ext h1 |>.trans (map_one (eA i).symm).symm))
      exact ((Subgroup.subgroupOfEquivOfLe (le_iSup H_fac i)).trans
        (MulEquiv.subgroupCongr (map_zpowers_subtype (A i) _))).trans
        (freeGroupOneEquivZpowers hne).symm
    let mapH : Monoid.CoprodI (fun i : Fin r ↦ ↥((H_fac i).subgroupOf H)) ≃*
        Monoid.CoprodI (fun _ : Fin r ↦ FreeGroup (Fin 1)) :=
      MulEquiv.coprodICongr heFac
    let eH : H ≃* FreeGroup (Fin r) := (hHint.mulEquiv.symm.trans mapH).trans
      ((freeGroupSigmaEquivCoprodI (fun _ : Fin r ↦ Fin 1)).symm.trans
        (FreeGroup.freeGroupCongr ⟨fun p ↦ p.1, fun i ↦ ⟨i, 0⟩, fun ⟨_, j⟩ ↦ by fin_cases j; rfl,
          fun _ ↦ rfl⟩))
    rw [Group.rank_congr eH, FreeGroup.rank_eq_card, Nat.card_fin]
  have hHacl : algClosure H = ⊤ := by
    change Subgroup.algebraicClosure H = ⊤
    rw [IsFreeGroup.algebraicClosure_eq_top_iff]
    exact (isAlgebraic_iSup_iff hA H_fac hHA).mpr fun i ↦ by
      rw [show (H_fac i).subgroupOf (A i) = Subgroup.zpowers ((eA i).symm (w i)) from
        Subgroup.comap_map_eq_self_of_injective (A i).subtype_injective _]
      change (Subgroup.zpowers ((eA i).symm (w i))).IsAlgebraicIn
      have _ : Group.FG (A i) := (Group.IsFreeFactor.of_coprodI_bijective hA i).group_fg
      rw [← IsFreeGroup.algebraicClosure_eq_top_iff]
      have hmap : (Subgroup.zpowers ((eA i).symm (w i))).map
          (eA i : A i →* FreeGroup (Fin (sz i))) = Subgroup.zpowers (w i) := by
        ext x
        simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
        exact ⟨fun h ↦ by rcases h with ⟨_, ⟨t, rfl⟩, htx⟩; exact ⟨t, by simpa using htx⟩,
          fun h ↦ by
            rcases h with ⟨t, ht⟩
            exact ⟨(eA i).symm (w i) ^ t, ⟨t, rfl⟩, by simpa using ht⟩⟩
      have h1 := Subgroup.algebraicClosure_map_mulEquiv (eA i)
        (Subgroup.zpowers ((eA i).symm (w i)))
      rw [hmap, (IsFreeGroup.algebraicClosure_eq_top_iff _).mpr
        (isAlgebraic_nonorientableWord (hsz_pos i))] at h1
      exact eq_top_iff.mpr fun a _ ↦ by
        obtain ⟨b, hb, hba⟩ := h1.symm ▸ (trivial : eA i a ∈ ⊤)
        exact ((eA i).injective hba) ▸ hb
  have hHne : H ≠ ⊤ := by
    let ψ : FreeGroup (Fin n) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    have hHle : H ≤ ψ.ker := iSup_le fun i _ ⟨a, ha, hax⟩ ↦ by
      obtain ⟨t, rfl⟩ := ha
      change ψ _ = 1
      have hw1 : ψ ((eA i).symm (w i) : FreeGroup (Fin n)) = 1 :=
        map_nonorientableWord_zmod2 (ψ.comp ((A i).subtype.comp (eA i).symm.toMonoidHom))
      rw [← hax, Subgroup.coe_subtype, Subgroup.coe_zpow, map_zpow, hw1, one_zpow]
    intro htop
    have h0 : ψ (FreeGroup.of ⟨0, by omega⟩) = 1 := hHle (htop ▸ trivial)
    simp only [ψ, FreeGroup.lift_apply_of] at h0
    exact absurd (Multiplicative.ofAdd.injective h0) (by decide)
  have hHnfi : ¬ H.FiniteIndex := fun hfi ↦ by
    have hsch := IsFreeGroup.rank_subgroup_add_index_eq H
    rw [hHrank, FreeGroup.rank_eq_card, Nat.card_fin] at hsch
    have hidx_pos : 1 ≤ H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact hHne (Subgroup.index_eq_one.mp (by nlinarith : H.index = 1))
  exact ⟨H, hHfg, hHrig, hHuniv, hHrank, hHacl, hHne, hHnfi⟩

/-! ### 3. Conditional Word Rigidity (`cor:conditional-surface`) -/

private lemma isFreeFactorIn_zpowers_list_prod {α : Type*} {l : List α}
    (hnd : l.Nodup) (hne : l ≠ []) :
    Group.IsFreeFactor _ (Subgroup.zpowers (l.map FreeGroup.of).prod) := by
  classical
  cases l with
  | nil => exact absurd rfl hne
  | cons s₀ t =>
    obtain ⟨hs₀t, _⟩ := List.nodup_cons.mp hnd
    let tail : FreeGroup α := (t.map FreeGroup.of).prod
    let f : FreeGroup α →* FreeGroup α :=
      FreeGroup.lift fun s ↦ if s = s₀ then FreeGroup.of s₀ * tail else FreeGroup.of s
    let g : FreeGroup α →* FreeGroup α :=
      FreeGroup.lift fun s ↦ if s = s₀ then FreeGroup.of s₀ * tail⁻¹ else FreeGroup.of s
    have hfix : ∀ (φ : FreeGroup α →* FreeGroup α),
        (∀ s ∈ t, φ (FreeGroup.of s) = FreeGroup.of s) → φ tail = tail := fun φ hφ ↦ by
      dsimp only [tail]
      rw [map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left fun s hs ↦ hφ s hs
    have hft : f tail = tail := hfix f fun s hs ↦ by
      have hns : s ≠ s₀ := fun h ↦ hs₀t (h ▸ hs)
      simp [f, hns]
    have hgt : g tail = tail := hfix g fun s hs ↦ by
      have hns : s ≠ s₀ := fun h ↦ hs₀t (h ▸ hs)
      simp [g, hns]
    let ν : MulAut (FreeGroup α) := MonoidHom.toMulEquiv f g
      (FreeGroup.ext_hom _ _ fun s ↦ by
        by_cases hs : s = s₀
        · subst hs
          simp [f, g, hgt]
        · simp [f, g, hs])
      (FreeGroup.ext_hom _ _ fun s ↦ by
        by_cases hs : s = s₀
        · subst hs
          simp [f, g, hft]
        · simp [f, g, hs])
    have hmap : (Subgroup.zpowers (FreeGroup.of s₀)).map ν.toMonoidHom =
        Subgroup.zpowers ((s₀ :: t).map FreeGroup.of).prod := by
      rw [Subgroup.zpowers_eq_closure, MonoidHom.map_closure, Set.image_singleton,
        Subgroup.zpowers_eq_closure]
      congr 1
      simp [ν, f, tail]
    exact hmap ▸ (Group.IsFreeFactor.of_coprodI_bijective
      (isInternal_zpowers_freeGroup_of α) s₀).map_mulEquiv ν

private lemma commutatorWord_ne_one : FreeGroup.commutatorWord ≠ 1 := by
  intro h
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h1 := congrArg (FreeGroup.lift (![σ, τ] : Fin 2 → Equiv.Perm (Fin 3))) h
  rw [map_one, ← FreeGroup.evalWord_def, FreeGroup.evalWord_commutatorWord] at h1
  exact absurd (show (σ * τ * σ⁻¹ * τ⁻¹) 0 = 0 by simpa using Equiv.congr_fun h1 0) (by decide)

private abbrev condJ (a b : ℕ) : Fin a ⊕ Fin b → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

/-- **Corollary `cor:conditional-surface` (`main.tex:1923-1951`)**: assuming transitivity of
marked profinite rigidity (`q:transitivity`) and `hJSZ` (plus `[PP]`, `[HMP]`), every
word `[x_1, y_1]^{d_1} ⋯ [x_a, y_a]^{d_a} z_1^{m_1} ⋯ z_b^{m_b}` with `a + b ≥ 1` and nonzero
exponents is profinitely rigid in `F_{2a+b}`. -/
theorem isWordProfinitelyRigid_commutatorPow_mul_pow_of_transitivity
    (hQ : WordRigidTransitivity)
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {a b : ℕ} (hab : 1 ≤ a + b)
    (d : Fin a → ℤ) (hd : ∀ i, d i ≠ 0) (m : Fin b → ℤ) (hm : ∀ j, m j ≠ 0) :
    IsWordProfinitelyRigid
      ((List.ofFn fun i : Fin a ↦
        ⁅FreeGroup.of (Sum.inl (Sum.inl i) : (Fin a ⊕ Fin a) ⊕ Fin b),
          FreeGroup.of (Sum.inl (Sum.inr i) : (Fin a ⊕ Fin a) ⊕ Fin b)⁆ ^ d i).prod *
        (List.ofFn fun j : Fin b ↦
          FreeGroup.of (Sum.inr j : (Fin a ⊕ Fin a) ⊕ Fin b) ^ m j).prod) := by
  let α := (Fin a ⊕ Fin a) ⊕ Fin b
  let ι := Fin a ⊕ Fin b
  let eIdx : (Σ s : ι, condJ a b s) ≃ α :=
    { toFun := fun ⟨s, j⟩ ↦ match s, j with
        | .inl i, ⟨0, _⟩ => .inl (.inl i)
        | .inl i, ⟨1, _⟩ => .inl (.inr i)
        | .inr k, _ => .inr k
      invFun := fun x ↦ match x with
        | .inl (.inl i) => ⟨.inl i, (0 : Fin 2)⟩
        | .inl (.inr i) => ⟨.inl i, (1 : Fin 2)⟩
        | .inr k => ⟨.inr k, (0 : Fin 1)⟩
      left_inv := fun ⟨s, j⟩ ↦ by rcases s with i | k <;> fin_cases j <;> rfl
      right_inv := fun x ↦ by rcases x with (i | i) | k <;> rfl }
  let A : ι → Subgroup (FreeGroup α) := sigmaFactorSubgroup eIdx
  have hA : IsInternalFreeProdI A := isInternal_sigmaFactorSubgroup eIdx
  let eA : ∀ s : ι, A s ≃* FreeGroup (condJ a b s) := sigmaFactorEquiv eIdx
  let gWord : ∀ s : ι, FreeGroup (condJ a b s) := fun s ↦ match s with
    | .inl i => FreeGroup.commutatorWord ^ d i
    | .inr j => FreeGroup.of (0 : Fin 1) ^ m j
  let g : ι → FreeGroup α := fun s ↦ ((eA s).symm (gWord s) : FreeGroup α)
  have hg_inl : ∀ i : Fin a, g (.inl i) =
      ⁅FreeGroup.of (Sum.inl (Sum.inl i) : α), FreeGroup.of (Sum.inl (Sum.inr i) : α)⁆ ^ d i :=
    fun i ↦ by
      rw [show g (.inl i) = ((sigmaFactorEquiv eIdx (.inl i)).symm
        (FreeGroup.commutatorWord ^ d i) : FreeGroup α) from rfl, coe_sigmaFactorEquiv_symm]
      simp [FreeGroup.commutatorWord_def, commutatorElement_def, freeGroupSigmaEquivCoprodI, eIdx]
  have hg_inr : ∀ j : Fin b, g (.inr j) = FreeGroup.of (Sum.inr j : α) ^ m j := fun j ↦ by
    rw [show g (.inr j) = ((sigmaFactorEquiv eIdx (.inr j)).symm
      (FreeGroup.of (0 : Fin 1) ^ m j) : FreeGroup α) from rfl, coe_sigmaFactorEquiv_symm]
    simp [freeGroupSigmaEquivCoprodI, eIdx]
  let H_fac : ι → Subgroup (FreeGroup α) := fun s ↦ Subgroup.zpowers (g s)
  let H : Subgroup (FreeGroup α) := ⨆ s : ι, H_fac s
  have hHA : ∀ s : ι, H_fac s ≤ A s := fun s ↦ Subgroup.zpowers_le.mpr ((eA s).symm (gWord s)).2
  have hfg_fac : ∀ s : ι, (H_fac s).FG := fun _ ↦ fg_zpowers _
  have hrig_fac : ∀ s : ι, IsProfinitelyRigid (H_fac s) := fun s ↦ by
    have hAiff := Group.IsFreeFactor.of_coprodI_bijective hA s
    change IsProfinitelyRigid (Subgroup.zpowers ((eA s).symm (gWord s) : FreeGroup α))
    rw [← map_zpowers_subtype (A s) ((eA s).symm (gWord s))]
    rcases s with i | j
    · exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff (eA (.inl i))
        (PaperLib.FreeGroup.hananyMeiriPuder_commutatorPow_wordProfinitelyRigid (d i) (hd i))
    · exact isProfinitelyRigid_zpowers_of_wordEquiv hJSZ hAiff (eA (.inr j))
        (PaperLib.FreeGroup.isWordProfinitelyRigid_of_pow (m j))
  have hHrig : IsProfinitelyRigid H :=
    (isProfinitelyRigid_iSup_of_isInternal_iff hJSZ hA hHA hfg_fac).mpr hrig_fac
  have hg_ne : ∀ s : ι, g s ≠ 1 := fun s h1 ↦ by
    have hw1 : gWord s = 1 :=
      (eA s).symm.injective (Subtype.ext h1 |>.trans (map_one (eA s).symm).symm)
    rcases s with i | j
    · exact hd i ((IsMulTorsionFree.zpow_eq_one_iff_right commutatorWord_ne_one).mp hw1)
    · have hof1 : FreeGroup.of (0 : Fin 1) ≠ 1 := fun h ↦ by
        have := congrArg (FreeGroup.lift fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ℤ)) h
        simp at this
      exact hm j ((IsMulTorsionFree.zpow_eq_one_iff_right hof1).mp hw1)
  have hHint := isInternal_iSup_of_le hA hHA
  let eH : FreeGroup ι ≃* H := by
    let f : FreeGroup ι →* H :=
      FreeGroup.lift fun s ↦ ⟨g s, le_iSup H_fac s (Subgroup.mem_zpowers _)⟩
    let eFac : ∀ s : ι, ↥((H_fac s).subgroupOf H) ≃* FreeGroup (Fin 1) := fun s ↦
      (Subgroup.subgroupOfEquivOfLe (le_iSup H_fac s)).trans
        (freeGroupOneEquivZpowers (hg_ne s)).symm
    let eFin : Monoid.CoprodI (fun _ : ι ↦ FreeGroup (Fin 1)) ≃* FreeGroup ι :=
      (freeGroupSigmaEquivCoprodI (fun _ : ι ↦ Fin 1)).symm.trans
        (FreeGroup.freeGroupCongr
          ⟨fun p ↦ p.1, fun s ↦ ⟨s, 0⟩, fun ⟨_, j⟩ ↦ by fin_cases j; rfl, fun _ ↦ rfl⟩)
    let inv : H →* FreeGroup ι :=
      (eFin.toMonoidHom.comp (MulEquiv.coprodICongr eFac).toMonoidHom).comp
        hHint.mulEquiv.symm.toMonoidHom
    have h1 : inv.comp f = MonoidHom.id (FreeGroup ι) := FreeGroup.ext_hom _ _ fun s ↦ by
      let xs : ↥((H_fac s).subgroupOf H) :=
        ⟨⟨g s, le_iSup H_fac s (Subgroup.mem_zpowers _)⟩, Subgroup.mem_zpowers _⟩
      have h2 := hHint.mulEquiv_symm_apply_coe xs
      have h3 : eFac s xs = FreeGroup.of 0 := (freeGroupOneEquivZpowers (hg_ne s)).injective (by
        simp only [eFac, xs, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
          freeGroupOneEquivZpowers_of]
        rfl)
      dsimp only [inv, f, MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
      rw [FreeGroup.lift_apply_of]
      change eFin (MulEquiv.coprodICongr eFac
        (hHint.mulEquiv.symm (xs : H))) = FreeGroup.of s
      rw [h2, MulEquiv.coprodICongr_apply_of]
      simp [h3, eFin, freeGroupSigmaEquivCoprodI]
    have h2 : f.comp inv = MonoidHom.id H := by
      have hsurj : Function.Surjective f := fun x ↦ by
        have hle : (⊤ : Subgroup H) ≤ f.range := by
          rw [← hHint.iSup_eq_top]
          refine iSup_le fun s _ ⟨t, ht⟩ ↦
            ⟨FreeGroup.of s ^ t, Subtype.ext (by simpa [f] using ht)⟩
        exact hle trivial
      refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨u, rfl⟩ := hsurj x
      change f ((inv.comp f) u) = f u
      rw [h1]
      rfl
    exact MonoidHom.toMulEquiv f inv h1 h2
  let l : List ι := (List.ofFn fun i : Fin a ↦ Sum.inl i) ++ (List.ofFn fun j : Fin b ↦ Sum.inr j)
  have hl_nd : l.Nodup := List.nodup_append.mpr
    ⟨List.nodup_ofFn.mpr fun _ _ h ↦ Sum.inl.inj h, List.nodup_ofFn.mpr fun _ _ h ↦ Sum.inr.inj h,
     fun _ hx _ hy hxy ↦ by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hy
      exact Sum.inl_ne_inr hxy⟩
  have hl_ne : l ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h
    simp [l] at hlen
    omega
  let wι : FreeGroup ι := (l.map FreeGroup.of).prod
  let w : FreeGroup α :=
    (List.ofFn fun i : Fin a ↦
      ⁅FreeGroup.of (Sum.inl (Sum.inl i) : α),
        FreeGroup.of (Sum.inl (Sum.inr i) : α)⁆ ^ d i).prod *
      (List.ofFn fun j : Fin b ↦ FreeGroup.of (Sum.inr j : α) ^ m j).prod
  have heH_wι : (eH wι : FreeGroup α) = w := by
    have hsub : H.subtype.comp eH.toMonoidHom = FreeGroup.lift g :=
      FreeGroup.ext_hom _ _ fun s ↦ by simp [eH]
    change (H.subtype.comp eH.toMonoidHom) wι = w
    rw [hsub]
    simp only [wι, l, List.map_append, List.prod_append, map_mul, map_list_prod, List.map_ofFn, w]
    congr 1
    · exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp [hg_inl]))
    · exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ by simp [hg_inr]))
  let K : Subgroup (FreeGroup α) := Subgroup.zpowers w
  have hKH : K ≤ H := Subgroup.zpowers_le.mpr (heH_wι ▸ (eH wι).2)
  have hKsub : (Subgroup.zpowers wι).map eH.toMonoidHom = K.subgroupOf H := by
    ext ⟨x, hx⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, K, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, htx⟩
      refine ⟨t, ?_⟩
      have hval : ((eH (wι ^ t) : H) : FreeGroup α) = x := congrArg Subtype.val htx
      rw [map_zpow, Subgroup.coe_zpow, heH_wι] at hval
      exact hval
    · rintro ⟨t, ht⟩
      refine ⟨wι ^ t, ⟨t, rfl⟩, Subtype.ext ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, map_zpow, Subgroup.coe_zpow, heH_wι, ht]
  have hHfg : H.FG := fg_iSup_of_finite hfg_fac
  have _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hHfg
  have hKrig : IsProfinitelyRigid K := (wordRigidTransitivity_iff.mp hQ) hKH (fg_zpowers w) hHfg
    (isProfinitelyRigid_of_isFreeFactorIn
      (hKsub ▸ (isFreeFactorIn_zpowers_list_prod hl_nd hl_ne).map_mulEquiv eH)) hHrig
  let eFG : FreeGroup α ≃* FreeGroup (Fin (Fintype.card α)) :=
    FreeGroup.freeGroupCongr (Fintype.equivFin α)
  have hmapK : K.map eFG.toMonoidHom = Subgroup.zpowers (eFG w) := by
    change (Subgroup.zpowers w).map eFG.toMonoidHom = _
    rw [Subgroup.zpowers_eq_closure, MonoidHom.map_closure, Set.image_singleton,
      Subgroup.zpowers_eq_closure]
    rfl
  exact (PaperLib.FreeGroup.isWordProfinitelyRigid_map_mulEquiv_iff eFG w).mp <|
    (isWordProfinitelyRigid_iff_isProfinitelyRigid_zpowers (eFG w)).mpr
      (hmapK ▸ (isProfinitelyRigid_map_mulEquiv_iff eFG K).mpr hKrig)

/-- **Corollary `cor:conditional-surface` (`main.tex:1930-1932`, power-product case `a = 0`)**:
assuming `hQ` and `hJSZ`, every word `x_1^{m_1} ⋯ x_b^{m_b}` with `b ≥ 1` and nonzero exponents
is profinitely rigid in `F_b`. -/
theorem isWordProfinitelyRigid_prod_pow_of_transitivity
    (hQ : WordRigidTransitivity)
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {b : ℕ} (hb : 1 ≤ b) (m : Fin b → ℤ) (hm : ∀ j, m j ≠ 0) :
    IsWordProfinitelyRigid (List.ofFn fun j : Fin b ↦ FreeGroup.of j ^ m j).prod := by
  have h0 := isWordProfinitelyRigid_commutatorPow_mul_pow_of_transitivity hQ hJSZ
    (a := 0) (b := b) (by omega) Fin.elim0 (fun i ↦ Fin.elim0 i) m hm
  let e : ((Fin 0 ⊕ Fin 0) ⊕ Fin b) ≃ Fin b :=
    ⟨fun | .inl (.inl i) | .inl (.inr i) => Fin.elim0 i | .inr j => j, Sum.inr,
     fun | .inl (.inl i) | .inl (.inr i) => Fin.elim0 i | .inr _ => rfl, fun _ ↦ rfl⟩
  have hmap : FreeGroup.freeGroupCongr e
      ((List.ofFn fun i : Fin 0 ↦
        ⁅FreeGroup.of (Sum.inl (Sum.inl i) : (Fin 0 ⊕ Fin 0) ⊕ Fin b),
          FreeGroup.of (Sum.inl (Sum.inr i) : (Fin 0 ⊕ Fin 0) ⊕ Fin b)⁆ ^ Fin.elim0 i).prod *
        (List.ofFn fun j : Fin b ↦
          FreeGroup.of (Sum.inr j : (Fin 0 ⊕ Fin 0) ⊕ Fin b) ^ m j).prod) =
      (List.ofFn fun j : Fin b ↦ FreeGroup.of j ^ m j).prod := by
    simp only [List.ofFn_zero, List.prod_nil, one_mul, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j ↦ by simp [e]))
  rw [← hmap]
  exact (PaperLib.FreeGroup.isWordProfinitelyRigid_map_mulEquiv_iff
    (FreeGroup.freeGroupCongr e) _).mpr h0

/-- **Corollary `cor:conditional-surface` (`main.tex:1931-1933`, commutator-power case `b = 0`)**:
assuming `hQ` and `hJSZ`, every word `[x_1, y_1]^{d_1} ⋯ [x_a, y_a]^{d_a}` with `a ≥ 1` and
nonzero exponents is profinitely rigid in `F_{2a}`. -/
theorem isWordProfinitelyRigid_prod_commutatorPow_of_transitivity
    (hQ : WordRigidTransitivity)
    (hJSZ : JaikinZapirainSouzaZalesskiSplittingHypothesis.{0})
    {a : ℕ} (ha : 1 ≤ a) (d : Fin a → ℤ) (hd : ∀ i, d i ≠ 0) :
    IsWordProfinitelyRigid
      (List.ofFn fun i : Fin a ↦
        ⁅FreeGroup.of (Sum.inl i : Fin a ⊕ Fin a),
          FreeGroup.of (Sum.inr i : Fin a ⊕ Fin a)⁆ ^ d i).prod := by
  have h0 := isWordProfinitelyRigid_commutatorPow_mul_pow_of_transitivity hQ hJSZ
    (a := a) (b := 0) (by omega) d hd Fin.elim0 (fun j ↦ Fin.elim0 j)
  let e : ((Fin a ⊕ Fin a) ⊕ Fin 0) ≃ (Fin a ⊕ Fin a) :=
    ⟨fun | .inl x => x | .inr j => Fin.elim0 j, Sum.inl,
     fun | .inl _ => rfl | .inr j => Fin.elim0 j, fun _ ↦ rfl⟩
  have hmap : FreeGroup.freeGroupCongr e
      ((List.ofFn fun i : Fin a ↦
        ⁅FreeGroup.of (Sum.inl (Sum.inl i) : (Fin a ⊕ Fin a) ⊕ Fin 0),
          FreeGroup.of (Sum.inl (Sum.inr i) : (Fin a ⊕ Fin a) ⊕ Fin 0)⁆ ^ d i).prod *
        (List.ofFn fun j : Fin 0 ↦
          FreeGroup.of (Sum.inr j : (Fin a ⊕ Fin a) ⊕ Fin 0) ^ Fin.elim0 j).prod) =
      (List.ofFn fun i : Fin a ↦
        ⁅FreeGroup.of (Sum.inl i : Fin a ⊕ Fin a),
          FreeGroup.of (Sum.inr i : Fin a ⊕ Fin a)⁆ ^ d i).prod := by
    simp only [List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp [commutatorElement_def,
      e]))
  rw [← hmap]
  exact (PaperLib.FreeGroup.isWordProfinitelyRigid_map_mulEquiv_iff
    (FreeGroup.freeGroupCongr e) _).mpr h0

/-! ### 4. Non-Vacuity Witness -/

/-- Unconditional non-vacuity witness: all five `RigidFactorType` constructors are inhabited
by genuine subgroups of `FreeGroup` (standard Lean axioms only). -/
theorem witness_rigidFactorType_all_five :
    RigidFactorType (⊤ : Subgroup (FreeGroup (Fin 2))) ⊤ ∧
    RigidFactorType (⊤ : Subgroup (FreeGroup (Fin 1)))
      ((Subgroup.zpowers ((Subgroup.topEquiv (G := FreeGroup (Fin 1))).symm
        (FreeGroup.of 0 ^ (2 : ℤ)))).map (⊤ : Subgroup (FreeGroup (Fin 1))).subtype) ∧
    RigidFactorType (⊤ : Subgroup (FreeGroup (Fin 2)))
      ((Subgroup.zpowers ((Subgroup.topEquiv (G := FreeGroup (Fin 2))).symm
        (FreeGroup.commutatorWord ^ (2 : ℤ)))).map (⊤ : Subgroup (FreeGroup (Fin 2))).subtype) ∧
    RigidFactorType (⊤ : Subgroup (FreeGroup (Fin 1 ⊕ Fin 1)))
      ((Subgroup.zpowers ((Subgroup.topEquiv (G := FreeGroup (Fin 1 ⊕ Fin 1))).symm
        (TauCeti.SurfaceGroup.orientableWord (fun i ↦ FreeGroup.of (.inl i))
          (fun i ↦ FreeGroup.of (.inr i)) Fin.elim0))).map
        (⊤ : Subgroup (FreeGroup (Fin 1 ⊕ Fin 1))).subtype) ∧
    RigidFactorType (⊤ : Subgroup (FreeGroup (Fin 2)))
      ((Subgroup.zpowers ((Subgroup.topEquiv (G := FreeGroup (Fin 2))).symm
        (TauCeti.SurfaceGroup.nonorientableWord (fun i ↦ FreeGroup.of i) Fin.elim0))).map
        (⊤ : Subgroup (FreeGroup (Fin 2))).subtype) :=
  ⟨RigidFactorType.full rfl,
   RigidFactorType.rankOnePow Subgroup.topEquiv 2 (by decide) rfl,
   RigidFactorType.rankTwoCommutatorPow Subgroup.topEquiv 2 (by decide) rfl,
   RigidFactorType.orientableSurface 1 le_rfl Subgroup.topEquiv rfl,
   RigidFactorType.nonorientableSurface 2 (by decide) Subgroup.topEquiv rfl⟩

end Papers.arxiv_2602_12815
