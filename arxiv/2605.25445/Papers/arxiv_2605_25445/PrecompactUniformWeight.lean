module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445, https://arxiv.org/abs/2605.25445. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RevInclusionDedekind
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.UniformSpace.UniformCharacter

import PaperLib.Order.Filter.Tukey.Additivity
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.UrysohnsLemma

/-!
# Precompact Uniform Spaces and the Feng–Gartside Theorem

This module formalizes the precompactness and uniform-weight results (`Lemma \ref{FG}` and
`Corollary \ref{compact}`, `CofTypeTopG_revised.tex:1040–1054`) of Gong and Peng
(`arXiv:2605.25445` v2):

1. **Precompactness (`IsPrecompactUniformSpace`)**: equivalence with `TotallyBounded Set.univ`
   and automatic precompactness of compact uniform spaces.
2. **Compact Uniform Weight (`uniformCharacter_eq_topologicalWeight_of_compact_t2`)**: for every
   infinite compact Hausdorff uniform space $(X, \mathcal{U})$, $w(\mathcal{U}) = w(X)$.
3. **Feng–Gartside Lemma (`\label{FG}`, `uniformity_tukeyEquiv_finset_of_precompact`)**: for
   every infinite $T_0$ precompact uniform space $(X, \mathcal{U})$ of uniform weight $\tau$,
   $(\mathcal{U}, \supseteq) =_T [\tau]^{<\omega}$.

## Main declarations

- `Papers.arxiv_2605_25445.IsPrecompactUniformSpace`,
  `Papers.arxiv_2605_25445.isPrecompactUniformSpace_iff_totallyBounded_univ`,
  `Papers.arxiv_2605_25445.IsPrecompactUniformSpace.of_compactSpace`
- `Papers.arxiv_2605_25445.uniformCharacter_eq_topologicalWeight_of_compact_t2`
- `Papers.arxiv_2605_25445.uniformity_tukeyEquiv_finset_of_precompact`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2):

- Precompactness and Lemma `FG` (`\label{FG}`, `CofTypeTopG_revised.tex:1040`):
  `IsPrecompactUniformSpace`, `isPrecompactUniformSpace_iff_totallyBounded_univ`,
  `uniformity_tukeyEquiv_finset_of_precompact`.
- Corollary `compact` weight equality (`\label{compact}`, `CofTypeTopG_revised.tex:1043–1054`):
  `uniformCharacter_eq_topologicalWeight_of_compact_t2`.

## Formalization notes

None. Note that `CofTypeTopG_revised.tex:277` includes $\bigcap \mathcal{U} = \Delta$
(`[T0Space X]`) in its standing definition of a uniformity and follows Engelking's Hausdorff
convention (`[T2Space X]`) for compact spaces (`CofTypeTopG_revised.tex:1043–1054`), which are
stated explicitly as typeclass binders in Lean.
-/

@[expose] public section

open Filter Order PaperLib PaperLib.Order Set Topology
open scoped Cardinal Ordinal SetRel Uniformity

namespace Papers.arxiv_2605_25445

universe u

/-! ### Precompactness and Feng–Gartside Lemma `FG` (`\label{FG}`) -/

section PrecompactAndWeight

/-- A uniform space `(X, 𝒰)` is *precompact* if for every entourage `U ∈ 𝒰`, `X` is covered by
finitely many `U`-balls `{y : X | (a, y) ∈ U}`. -/
def IsPrecompactUniformSpace (X : Type u) [UniformSpace X] : Prop :=
  ∀ U ∈ uniformity X, ∃ s : Finset X, (⋃ a ∈ s, {y : X | (a, y) ∈ U}) = Set.univ

/-- Definitional unfolding of `IsPrecompactUniformSpace`. -/
lemma isPrecompactUniformSpace_def (X : Type u) [UniformSpace X] :
    IsPrecompactUniformSpace X =
      ∀ U ∈ uniformity X, ∃ s : Finset X, (⋃ a ∈ s, {y : X | (a, y) ∈ U}) = Set.univ := rfl

/-- `IsPrecompactUniformSpace X` is equivalent to total boundedness `TotallyBounded Set.univ`. -/
theorem isPrecompactUniformSpace_iff_totallyBounded_univ (X : Type u) [UniformSpace X] :
    IsPrecompactUniformSpace X ↔ TotallyBounded (Set.univ : Set X) := by
  classical
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h (SetRel.symmetrize U) (symmetrize_mem_uniformity hU) with ⟨s, hs⟩
    refine ⟨(s : Set X), s.finite_toSet, fun x _ ↦ ?_⟩
    have hx : x ∈ ⋃ a ∈ s, {y : X | (a, y) ∈ SetRel.symmetrize U} := hs.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hx with ⟨a, has, hax⟩
    exact Set.mem_iUnion₂.mpr ⟨a, has, hax.2⟩
  · rcases h (SetRel.symmetrize U) (symmetrize_mem_uniformity hU) with ⟨t, ht_fin, ht_cov⟩
    refine ⟨ht_fin.toFinset, Set.eq_univ_of_forall fun x ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x)) with ⟨a, ha, hxa⟩
    exact Set.mem_iUnion₂.mpr
      ⟨a, ht_fin.mem_toFinset.mpr ha, hxa.2⟩

/-- Every compact uniform space is precompact. -/
theorem IsPrecompactUniformSpace.of_compactSpace (X : Type u) [UniformSpace X] [CompactSpace X] :
    IsPrecompactUniformSpace X :=
  (isPrecompactUniformSpace_iff_totallyBounded_univ X).mpr isCompact_univ.totallyBounded

private lemma finite_of_t2_isTopologicalBasis_finite {X : Type u} [TopologicalSpace X] [T2Space X]
    {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ) (hfin : Finite ℬ) :
    Finite X := by
  have : Finite ℬ := hfin
  refine Finite.of_injective (f := fun x : X ↦ {B : ℬ | x ∈ B.1}) fun x y hxy ↦ ?_
  by_contra hne
  rcases t2_separation hne with ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩
  rcases hℬ.exists_subset_of_mem_open hxU hUo with ⟨B, hB, hxB, hBU⟩
  have hyB : y ∈ B := by
    have hmem : (⟨B, hB⟩ : ℬ) ∈ {B : ℬ | y ∈ B.1} := by
      rw [← congrArg (fun S : Set ℬ ↦ (⟨B, hB⟩ : ℬ) ∈ S) hxy]
      exact hxB
    exact hmem
  exact Set.disjoint_left.mp hdisj (hBU hyB) hyV

/-- Uniform weight equals topological weight on infinite compact Hausdorff spaces: for every
infinite compact Hausdorff uniform space `(X, 𝒰)`, $w(\mathcal{U}) = w(X)$. -/
theorem uniformCharacter_eq_topologicalWeight_of_compact_t2 (X : Type u) [UniformSpace X]
    [CompactSpace X] [T2Space X] [Infinite X] :
    QuasiUniformity.uniformCharacter (uniformity X).sets =
      TopologicalSpace.topologicalWeight X := by
  classical
  apply le_antisymm
  · rcases TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight X with
      ⟨ℬ, hℬ, hℬ_card⟩
    have hℬ_inf : Infinite ℬ := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have : Finite X := finite_of_t2_isTopologicalBasis_finite hℬ hfin
      exact _root_.not_finite X
    let ℱ : Set (Finset ℬ) := {G : Finset ℬ | (⋃ B ∈ G, B.1) = Set.univ}
    let ℬ_unif : Set (Set (X × X)) :=
      {W : Set (X × X) | ∃ G ∈ ℱ, W = ⋃ B ∈ G, (B.1 ×ˢ B.1)}
    have hbase : QuasiUniformity.IsQuasiUniformityBase (uniformity X).sets ℬ_unif := by
      refine ⟨?_, ?_⟩
      · rintro W ⟨G, hG, rfl⟩
        change (⋃ B ∈ G, B.1 ×ˢ B.1) ∈ uniformity X
        rw [← nhdsSet_diagonal_eq_uniformity, IsOpen.mem_nhdsSet]
        · rintro ⟨x, y⟩ (rfl : x = y)
          have hx : x ∈ ⋃ B ∈ G, B.1 := hG.symm ▸ Set.mem_univ x
          rcases Set.mem_iUnion₂.mp hx with ⟨B, hBG, hxB⟩
          exact Set.mem_iUnion₂.mpr ⟨B, hBG, ⟨hxB, hxB⟩⟩
        · exact isOpen_biUnion fun (B : ℬ) _ ↦ (hℬ.isOpen B.2).prod (hℬ.isOpen B.2)
      · intro U hU
        rcases comp_mem_uniformity_sets hU with ⟨V₁, hV₁, hV₁_sub⟩
        let V := SetRel.symmetrize V₁
        have hV_mem : V ∈ uniformity X := symmetrize_mem_uniformity hV₁
        have hopen_ball : ∀ x : X, ∃ B : ℬ, x ∈ B.1 ∧ B.1 ⊆ {y : X | (x, y) ∈ V} := by
          intro x
          have hnhds : {y : X | (x, y) ∈ V} ∈ nhds x :=
            UniformSpace.mem_nhds_iff.mpr ⟨V, hV_mem, fun _ h ↦ ⟨h.2, h.1⟩⟩
          rcases mem_nhds_iff.mp hnhds with ⟨O, hOV, hOo, hxO⟩
          rcases hℬ.exists_subset_of_mem_open hxO hOo with ⟨B, hB, hxB, hBO⟩
          exact ⟨⟨B, hB⟩, hxB, hBO.trans hOV⟩
        choose B_of hB_mem hB_sub using hopen_ball
        rcases isCompact_univ.elim_finite_subcover (fun x : X ↦ (B_of x).1)
          (fun x ↦ hℬ.isOpen (B_of x).2)
          (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hB_mem x⟩) with ⟨s, hs_cov⟩
        let G : Finset ℬ := s.image B_of
        have hG : G ∈ ℱ := by
          refine Set.eq_univ_of_forall fun x ↦ ?_
          rcases Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ x)) with ⟨a, has, hxa⟩
          exact Set.mem_iUnion₂.mpr ⟨B_of a, Finset.mem_image_of_mem B_of has, hxa⟩
        refine ⟨⋃ B ∈ G, (B.1 ×ˢ B.1), ⟨G, hG, rfl⟩, ?_⟩
        rintro ⟨y, z⟩ hyz
        rcases Set.mem_iUnion₂.mp hyz with ⟨B, hBG, hyB, hzB⟩
        rcases Finset.mem_image.mp hBG with ⟨a, _, rfl⟩
        have hay : (a, y) ∈ V := hB_sub a hyB
        have haz : (a, z) ∈ V := hB_sub a hzB
        exact hV₁_sub ⟨a, hay.2, haz.1⟩
    have hcard_le : #ℬ_unif ≤ #ℱ := by
      refine Cardinal.mk_le_of_surjective
        (f := fun G : ℱ ↦
          (⟨⋃ B ∈ G.1, (B.1 ×ˢ B.1), ⟨G.1, G.2, rfl⟩⟩ : ℬ_unif)) ?_
      rintro ⟨W, G, hG, rfl⟩
      exact ⟨⟨G, hG⟩, rfl⟩
    calc QuasiUniformity.uniformCharacter (uniformity X).sets
        ≤ #ℬ_unif := QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hbase
      _ ≤ #ℱ := hcard_le
      _ ≤ #(Finset ℬ) := Cardinal.mk_subtype_le _
      _ = #ℬ := Cardinal.mk_finset_of_infinite ℬ
      _ = TopologicalSpace.topologicalWeight X := hℬ_card
  · rcases QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter
      (uniformity X).sets with ⟨ℬ, hℬ, hℬ_card⟩
    have hpre := IsPrecompactUniformSpace.of_compactSpace X
    have hℬ_inf : Infinite ℬ := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have : Finite ℬ := hfin
      have hB0_mem : (⋂ B : ℬ, B.1) ∈ uniformity X :=
        Filter.iInter_mem.mpr fun B ↦ hℬ.subset B.2
      have hB0_diag : (⋂ B : ℬ, B.1) = Set.diagonal X := by
        apply le_antisymm
        · rintro ⟨x, y⟩ hxy
          change x = y
          rw [← inseparable_iff_eq,
            (Filter.basis_sets (uniformity X)).inseparable_iff_uniformity]
          intro U hU
          rcases hℬ.exists_subset hU with ⟨B, hB, hBU⟩
          exact hBU (Set.mem_iInter.mp hxy ⟨B, hB⟩)
        · rintro ⟨x, y⟩ (rfl : x = y)
          exact Set.mem_iInter.mpr fun B ↦ refl_mem_uniformity (hℬ.subset B.2)
      rcases hpre _ hB0_mem with ⟨s, hs⟩
      have huniv_fin : (Set.univ : Set X).Finite := by
        rw [← hs]
        refine s.finite_toSet.biUnion fun a _ ↦ (Set.finite_singleton a).subset ?_
        intro y hy
        rw [hB0_diag] at hy
        exact Set.mem_singleton_iff.mpr hy.symm
      exact Set.infinite_univ huniv_fin
    have hopenV : ∀ B : ℬ, ∃ V : Set (X × X),
        V ∈ uniformity X ∧ IsOpen V ∧ SetRel.IsSymm V ∧ V ○ V ⊆ B.1 := by
      intro B
      rcases comp_mem_uniformity_sets (hℬ.subset B.2) with ⟨W, hW, hW_sub⟩
      rcases uniformity_hasBasis_open_symmetric.mem_iff.mp hW with
        ⟨V, ⟨hV_mem, hV_open, hV_symm⟩, hVW⟩
      refine ⟨V, hV_mem, hV_open, hV_symm, fun ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ ?_⟩
      exact hW_sub ⟨y, hVW hxy, hVW hyz⟩
    choose V_of hV_mem hV_open hV_symm hV_comp using hopenV
    choose F_of hF_cov using fun B : ℬ ↦ hpre (V_of B) (hV_mem B)
    let C_idx : (B : ℬ) × (F_of B) → Set X := fun p ↦ {y : X | (p.2.1, y) ∈ V_of p.1}
    let 𝒞 : Set (Set X) := Set.range C_idx
    let 𝒞_base : Set (Set X) := {O : Set X | ∃ G : Finset 𝒞, O = ⋂ C ∈ G, C.1}
    have hC_open : ∀ C : 𝒞, IsOpen C.1 := by
      rintro ⟨_, ⟨B, a⟩, rfl⟩
      exact (hV_open B).preimage (continuous_const.prodMk continuous_id)
    have hbase_top : TopologicalSpace.IsTopologicalBasis 𝒞_base := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨G, rfl⟩
        exact isOpen_biInter_finset fun C _ ↦ hC_open C
      · intro x O hxO hOo
        rcases mem_nhds_iff.mp (hOo.mem_nhds hxO) with ⟨U, hUO, hUo, hxU⟩
        rcases UniformSpace.mem_nhds_iff.mp (hUo.mem_nhds hxU) with ⟨E, hE_mem, hEU⟩
        rcases hℬ.exists_subset hE_mem with ⟨B, hB, hBE⟩
        let B' : ℬ := ⟨B, hB⟩
        have hx_cov : x ∈ ⋃ a ∈ F_of B', {y : X | (a, y) ∈ V_of B'} :=
          (hF_cov B').symm ▸ Set.mem_univ x
        rcases Set.mem_iUnion₂.mp hx_cov with ⟨a, haF, hax⟩
        let C : 𝒞 := ⟨C_idx ⟨B', ⟨a, haF⟩⟩, ⟨⟨B', ⟨a, haF⟩⟩, rfl⟩⟩
        refine ⟨C.1, ⟨{C}, by simp⟩, hax, fun y hyC ↦ hUO (hEU (hBE (hV_comp B' ?_)))⟩
        exact ⟨a, (hV_symm B').1 a y hyC, hax⟩
    have h𝒞_inf : Infinite 𝒞 := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have : Finite 𝒞 := hfin
      let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
      have : Finite 𝒞_base := Finite.of_surjective
        (f := fun G : Finset 𝒞 ↦ (⟨⋂ C ∈ G, C.1, G, rfl⟩ : 𝒞_base))
        fun ⟨_, G, rfl⟩ ↦ ⟨G, rfl⟩
      have hw_fin : TopologicalSpace.topologicalWeight X < ℵ₀ :=
        (TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hbase_top).trans_lt
          (Cardinal.lt_aleph0_of_finite 𝒞_base)
      rcases TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight X with
        ⟨ℬ', hℬ', hℬ'_card⟩
      have hℬ'_fin : Finite ℬ' := Cardinal.lt_aleph0_iff_finite.mp (hℬ'_card.symm ▸ hw_fin)
      have : Finite X := finite_of_t2_isTopologicalBasis_finite hℬ' hℬ'_fin
      exact _root_.not_finite X
    have h𝒞_le : #𝒞 ≤ #ℬ := by
      let _ : ∀ B : ℬ, Fintype (F_of B) := fun B ↦ Fintype.ofFinite (F_of B)
      calc #𝒞 ≤ #((B : ℬ) × (F_of B)) := Cardinal.mk_range_le
        _ = Cardinal.sum fun B : ℬ ↦ #(F_of B) := Cardinal.mk_sigma (fun B : ℬ ↦ F_of B)
        _ ≤ Cardinal.sum fun _ : ℬ ↦ (ℵ₀ : Cardinal.{u}) :=
            Cardinal.sum_le_sum _ _ fun B ↦ (Cardinal.lt_aleph0_of_finite (F_of B)).le
        _ = #ℬ * ℵ₀ := (Cardinal.sum_const ℬ (ℵ₀ : Cardinal.{u})).trans (by simp)
        _ = #ℬ := Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk ℬ)
    have hbase_le : #𝒞_base ≤ #(Finset 𝒞) :=
      Cardinal.mk_le_of_surjective
        (f := fun G : Finset 𝒞 ↦ (⟨⋂ C ∈ G, C.1, G, rfl⟩ : 𝒞_base))
        fun ⟨_, G, rfl⟩ ↦ ⟨G, rfl⟩
    calc TopologicalSpace.topologicalWeight X
        ≤ #𝒞_base := TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hbase_top
      _ ≤ #(Finset 𝒞) := hbase_le
      _ = #𝒞 := Cardinal.mk_finset_of_infinite 𝒞
      _ ≤ #ℬ := h𝒞_le
      _ = QuasiUniformity.uniformCharacter (uniformity X).sets := hℬ_card

private lemma tukeyGe_uniformity_finset_of_compact_t2_infinite (K : Type u) [UniformSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    Order.TukeyGe (uniformity K).RevInclusionPoset
      (Finset (QuasiUniformity.uniformCharacter (uniformity K).sets).ord.ToType) := by
  classical
  let τ : Cardinal.{u} := QuasiUniformity.uniformCharacter (uniformity K).sets
  have hw_eq : τ = TopologicalSpace.topologicalWeight K :=
    uniformCharacter_eq_topologicalWeight_of_compact_t2 K
  have hτ_inf : ℵ₀ ≤ τ := by
    rw [hw_eq]
    by_contra! hlt
    rcases TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight K with
      ⟨ℬ_top, hℬ_top, hℬ_card⟩
    have hℬ_fin : Finite ℬ_top := Cardinal.lt_aleph0_iff_finite.mp (hℬ_card.symm ▸ hlt)
    have : Finite K := finite_of_t2_isTopologicalBasis_finite hℬ_top hℬ_fin
    exact _root_.not_finite K
  rcases eq_or_lt_of_le hτ_inf with hτ_eq | hτ_gt
  · have hcount_base : ∃ ℬ_cnt : Set (Set (K × K)),
        QuasiUniformity.IsQuasiUniformityBase (uniformity K).sets ℬ_cnt ∧ ℬ_cnt.Countable :=
      QuasiUniformity.uniformCharacter_le_aleph0_iff_exists_countable_base.mp hτ_eq.symm.le
    rcases hcount_base with ⟨ℬ_cnt, hℬ_cnt, hℬ_countable⟩
    have hℬ_ne : ℬ_cnt.Nonempty :=
      (hℬ_cnt.isPreUniformityBase (isPreUniformity_uniformity K)).nonempty
    rcases hℬ_countable.exists_eq_range hℬ_ne with ⟨B_raw, rfl⟩
    let stepB : ∀ (n : ℕ) (prev : Set.range B_raw),
        {next : Set.range B_raw // next.1 ⊆ B_raw (n + 1) ∩ prev.1} := fun n prev ↦
      let h := hℬ_cnt.exists_subset
        (Filter.inter_mem (hℬ_cnt.subset ⟨n + 1, rfl⟩) (hℬ_cnt.subset prev.2))
      ⟨⟨h.choose, h.choose_spec.1⟩, h.choose_spec.2⟩
    let recB : ℕ → Set.range B_raw :=
      Nat.rec ⟨B_raw 0, ⟨0, rfl⟩⟩ fun n prev ↦ (stepB n prev).1
    let B_dec : ℕ → Set (K × K) := fun n ↦ (recB n).1
    have hB_anti : Antitone B_dec := antitone_nat_of_succ_le fun n ↦
      (stepB n (recB n)).2.trans Set.inter_subset_right
    have hB_base : ∀ U ∈ uniformity K, ∃ n : ℕ, B_dec n ⊆ U := by
      intro U hU
      rcases hℬ_cnt.exists_subset hU with ⟨_, ⟨n, rfl⟩, hBU⟩
      cases n with
      | zero => exact ⟨0, hBU⟩
      | succ k => exact ⟨k + 1, ((stepB k (recB k)).2.trans Set.inter_subset_left).trans hBU⟩
    have hB_mem : ∀ n : ℕ, B_dec n ∈ uniformity K := fun n ↦ hℬ_cnt.subset (recB n).2
    have hnot_ev_const : ∀ n : ℕ, ∃ m > n, B_dec m ⊂ B_dec n := by
      intro n
      by_contra! hall
      have hconst : ∀ m ≥ n, B_dec m = B_dec n := fun m hm ↦
        le_antisymm (hB_anti hm) (by
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact le_rfl
          · by_contra hnot
            exact hall m hlt (ssubset_iff_subset_ne.mpr ⟨hB_anti hm, fun h ↦ hnot h.ge⟩))
      have h1base : QuasiUniformity.IsQuasiUniformityBase (uniformity K).sets {B_dec n} := by
        refine ⟨Set.singleton_subset_iff.mpr (hB_mem n), fun U hU ↦ ?_⟩
        rcases hB_base U hU with ⟨m, hmU⟩
        refine ⟨B_dec n, Set.mem_singleton _, ?_⟩
        rw [← hconst (max m n) (le_max_right m n)]
        exact (hB_anti (le_max_left m n)).trans hmU
      have hτ_le1 : τ ≤ 1 := by
        simpa using QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase h1base
      exact (Cardinal.one_lt_aleph0.trans_le hτ_inf).not_ge hτ_le1
    let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hnot_ev_const prev).choose
    have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
      (hnot_ev_const (idx n)).choose_spec.1
    have hW_ssub : ∀ {m n : ℕ}, m < n → B_dec (idx n) ⊂ B_dec (idx m) := by
      intro m n hmn
      induction hmn with
      | refl => exact (hnot_ev_const (idx m)).choose_spec.2
      | @step k _ ih => exact (hnot_ev_const (idx k)).choose_spec.2.trans ih
    have he : Nonempty (τ.ord.ToType ≃ ℕ) := by
      have hmk : #τ.ord.ToType = #(ULift.{u} ℕ) := by
        rw [Cardinal.mk_ord_toType, ← hτ_eq, Cardinal.mk_uLift, Cardinal.mk_denumerable,
          Cardinal.lift_aleph0]
      rcases Quotient.exact hmk with ⟨e⟩
      exact ⟨e.trans Equiv.ulift⟩
    rcases he with ⟨e⟩
    rw [Order.tukeyGe_finset_iff_exists_finite_setOf_le]
    refine ⟨fun i ↦ Filter.RevInclusionPoset.ofMem (B_dec (idx (e i))) (hB_mem (idx (e i))),
      fun U ↦ ?_⟩
    rcases hB_base U.elem.1 U.elem.2 with ⟨n₀, hn₀⟩
    have hsub_fin : {i : τ.ord.ToType |
        Filter.RevInclusionPoset.ofMem (B_dec (idx (e i))) (hB_mem (idx (e i))) ≤ U} ⊆
        e ⁻¹' ((Finset.range (n₀ + 1) : Finset ℕ) : Set ℕ) := by
      intro i hi
      simp only [Set.mem_ofPred_eq, Filter.RevInclusionPoset.le_iff,
        Filter.RevInclusionPoset.elem_val_ofMem] at hi
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      have hssub : B_dec (idx (e i)) ⊂ B_dec n₀ :=
        (hW_ssub hge).trans_subset (hB_anti (hidx_strict.id_le n₀))
      exact hssub.not_subset (hn₀.trans hi)
    exact ((Finset.range (n₀ + 1)).finite_toSet.preimage e.injective.injOn).subset hsub_fin
  · let I := τ.ord.ToType
    let Elem (α : I) := {p : (K × K) × C(K, ℝ) // p.1.1 ≠ p.1.2 ∧ p.2 p.1.1 = 0 ∧ p.2 p.1.2 = 1}
    let stepFn : ∀ (α : I) (ih : ∀ β : I, β < α → Elem β),
        {p : Elem α //
          ∀ (β : I) (hβα : β < α), (ih β hβα).1.2 p.1.1.1 = (ih β hβα).1.2 p.1.1.2} := by
      intro α ih
      let Φ : K → (Set.Iio α → ℝ) := fun x β ↦ (ih β.1 β.2).1.2 x
      have hΦ_cont : Continuous Φ := continuous_pi fun β ↦ (ih β.1 β.2).1.2.continuous
      have hnot_inj : ¬ Function.Injective Φ := by
        intro hinj
        have hemb : IsEmbedding Φ := (hΦ_cont.isClosedEmbedding hinj).isEmbedding
        have hw_le : TopologicalSpace.topologicalWeight K ≤
            TopologicalSpace.topologicalWeight (Set.Iio α → ℝ) :=
          TopologicalSpace.topologicalWeight_le_of_isEmbedding hemb
        have hpi_le : TopologicalSpace.topologicalWeight (Set.Iio α → ℝ) ≤
            max ℵ₀ #(Set.Iio α) :=
          TopologicalSpace.topologicalWeight_pi_real_le_max_aleph0 (Set.Iio α)
        have hIio_lt : #(Set.Iio α) < τ := by
          have hlt := Cardinal.mk_Iio_lt α (by
            change (#I).ord = Ordinal.type (α := τ.ord.ToType) (· < ·)
            rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
          rwa [Cardinal.mk_ord_toType] at hlt
        have hlt_τ : TopologicalSpace.topologicalWeight K < τ :=
          hw_le.trans_lt (hpi_le.trans_lt (max_lt hτ_gt hIio_lt))
        exact hlt_τ.ne hw_eq.symm
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      let x := hnot_inj.choose
      let y := hnot_inj.choose_spec.choose
      have hΦ_eq : Φ x = Φ y := hnot_inj.choose_spec.choose_spec.1
      have hxy_ne : x ≠ y := hnot_inj.choose_spec.choose_spec.2
      have hdisj : Disjoint ({x} : Set K) ({y} : Set K) := Set.disjoint_singleton.mpr hxy_ne
      have hury :=
        exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
      exact ⟨⟨((x, y), hury.choose), hxy_ne, hury.choose_spec.1 (Set.mem_singleton x),
        hury.choose_spec.2.1 (Set.mem_singleton y)⟩, fun β hβα ↦ congrFun hΦ_eq ⟨β, hβα⟩⟩
    let data : ∀ α : I, Elem α :=
      (wellFounded_lt : WellFounded (α := I) (· < ·)).fix fun α ih ↦ (stepFn α ih).1
    have hdata_spec : ∀ {β α : I}, β < α →
        (data β).1.2 (data α).1.1.1 = (data β).1.2 (data α).1.1.2 := by
      intro β α hβα
      have hfix : data α = (stepFn α (fun γ _ ↦ data γ)).1 :=
        WellFounded.fix_eq (wellFounded_lt : WellFounded (α := I) (· < ·))
          (fun α ih ↦ (stepFn α ih).1) α
      have hprop := (stepFn α (fun γ _ ↦ data γ)).2 β hβα
      have h1 : (data α).1.1.1 = (stepFn α (fun γ _ ↦ data γ)).1.1.1.1 :=
        congrArg (fun q ↦ q.1.1.1) hfix
      have h2 : (data α).1.1.2 = (stepFn α (fun γ _ ↦ data γ)).1.1.1.2 :=
        congrArg (fun q ↦ q.1.1.2) hfix
      rw [h1, h2]
      exact hprop
    let W : I → Set (K × K) := fun α ↦ {p : K × K | |(data α).1.2 p.1 - (data α).1.2 p.2| < 1 / 2}
    have hW_mem : ∀ α : I, W α ∈ uniformity K := by
      intro α
      rw [← nhdsSet_diagonal_eq_uniformity]
      refine (IsOpen.mem_nhdsSet (isOpen_lt
          (((data α).1.2.continuous.comp continuous_fst).sub
            ((data α).1.2.continuous.comp continuous_snd)).abs continuous_const)).mpr ?_
      rintro ⟨x, y⟩ (rfl : x = y)
      simp
    rw [Order.tukeyGe_finset_iff_exists_finite_setOf_le]
    refine ⟨fun α ↦ Filter.RevInclusionPoset.ofMem (W α) (hW_mem α), fun U ↦ ?_⟩
    rcases comp_mem_uniformity_sets U.elem.2 with ⟨V₁, hV₁, hV₁_sub⟩
    let V := SetRel.symmetrize V₁
    have hV_mem : V ∈ uniformity K := symmetrize_mem_uniformity hV₁
    rcases IsPrecompactUniformSpace.of_compactSpace K V hV_mem with ⟨F, hF_cov⟩
    let S := {α : I | Filter.RevInclusionPoset.ofMem (W α) (hW_mem α) ≤ U}
    have hpick : ∀ α : S, ∃ p : F × F,
        (p.1.1, (data α.1).1.1.1) ∈ V ∧ (p.2.1, (data α.1).1.1.2) ∈ V := by
      intro α
      have hx_cov : (data α.1).1.1.1 ∈ ⋃ a ∈ F, {y : K | (a, y) ∈ V} :=
        hF_cov.symm ▸ Set.mem_univ _
      have hy_cov : (data α.1).1.1.2 ∈ ⋃ b ∈ F, {y : K | (b, y) ∈ V} :=
        hF_cov.symm ▸ Set.mem_univ _
      rcases Set.mem_iUnion₂.mp hx_cov with ⟨a, haF, hax⟩
      rcases Set.mem_iUnion₂.mp hy_cov with ⟨b, hbF, hby⟩
      exact ⟨(⟨a, haF⟩, ⟨b, hbF⟩), hax, hby⟩
    choose tag htag using hpick
    have htag_inj : Function.Injective tag := by
      intro α₁ α₂ htag_eq
      by_contra hne
      have hne_val : α₁.1 ≠ α₂.1 := fun h ↦ hne (Subtype.ext h)
      have hpair_contra : ∀ {β γ : S}, β.1 < γ.1 → tag β = tag γ → False := by
        intro β γ hlt hteq
        have hax₁ : ((tag β).1.1, (data β.1).1.1.1) ∈ V := (htag β).1
        have hax₂ : ((tag β).1.1, (data γ.1).1.1.1) ∈ V := hteq ▸ (htag γ).1
        have hby₁ : ((tag β).2.1, (data β.1).1.1.2) ∈ V := (htag β).2
        have hby₂ : ((tag β).2.1, (data γ.1).1.1.2) ∈ V := hteq ▸ (htag γ).2
        have hx12_U : ((data β.1).1.1.1, (data γ.1).1.1.1) ∈ U.elem.1 :=
          hV₁_sub ⟨(tag β).1.1, hax₁.2, hax₂.1⟩
        have hy12_U : ((data β.1).1.1.2, (data γ.1).1.1.2) ∈ U.elem.1 :=
          hV₁_sub ⟨(tag β).2.1, hby₁.2, hby₂.1⟩
        have hx12_W : ((data β.1).1.1.1, (data γ.1).1.1.1) ∈ W β.1 := β.2 hx12_U
        have hy12_W : ((data β.1).1.1.2, (data γ.1).1.1.2) ∈ W β.1 := β.2 hy12_U
        have hf0 : (data β.1).1.2 (data β.1).1.1.1 = 0 := (data β.1).2.2.1
        have hf1 : (data β.1).1.2 (data β.1).1.1.2 = 1 := (data β.1).2.2.2
        have hfeq : (data β.1).1.2 (data γ.1).1.1.1 = (data β.1).1.2 (data γ.1).1.1.2 :=
          hdata_spec hlt
        simp only [W, Set.mem_ofPred_eq, hf0, hf1, hfeq, abs_lt] at hx12_W hy12_W
        linarith
      rcases lt_trichotomy α₁.1 α₂.1 with hlt | heq | hgt
      · exact hpair_contra hlt htag_eq
      · exact hne_val heq
      · exact hpair_contra hgt htag_eq.symm
    have : Finite S := Finite.of_injective tag htag_inj
    exact Set.toFinite S

/-- Feng–Gartside theorem for precompact uniform spaces: for every infinite $T_0$ precompact
uniform space `(X, 𝒰)` of uniform weight $\tau = w(\mathcal{U})$,
$(\mathcal{U}, \supseteq) =_T [\tau]^{<\omega}$. -/
theorem uniformity_tukeyEquiv_finset_of_precompact (X : Type u) [UniformSpace X] [T0Space X]
    [Infinite X] (hpre : IsPrecompactUniformSpace X) :
    Order.TukeyEquiv (uniformity X).RevInclusionPoset
      (Finset (QuasiUniformity.uniformCharacter (uniformity X).sets).ord.ToType) := by
  let K := UniformSpace.Completion X
  let ι : X → K := (↑)
  let ι₂ : X × X → K × K := fun p ↦ (ι p.1, ι p.2)
  have htb_univ : TotallyBounded (Set.univ : Set X) :=
    (isPrecompactUniformSpace_iff_totallyBounded_univ X).mp hpre
  have htb_range : TotallyBounded (Set.range ι) := by
    rw [← Set.image_univ]
    exact htb_univ.image (UniformSpace.Completion.uniformContinuous_coe X)
  have htb_K : TotallyBounded (Set.univ : Set K) := by
    rw [← (UniformSpace.Completion.denseRange_coe (α := X)).closure_range]
    exact htb_range.closure
  have : CompactSpace K :=
    ⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨htb_K, isComplete_univ⟩⟩
  have : Infinite K := Infinite.of_injective ι (UniformSpace.Completion.coe_injective X)
  have hcomap : Filter.comap ι₂ (uniformity K) = uniformity X :=
    UniformSpace.Completion.comap_coe_eq_uniformity X
  have hclosure_mem : ∀ U ∈ uniformity X, closure (ι₂ '' U) ∈ uniformity K := by
    intro U hU
    rw [← hcomap, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rcases uniformity_hasBasis_open.mem_iff.mp hV with ⟨W, ⟨hW_mem, hW_open⟩, hWV⟩
    refine Filter.mem_of_superset hW_mem ?_
    have hsub_cl : W ⊆ closure (W ∩ Set.range ι₂) := fun z hz ↦
      mem_closure_iff.mpr fun O hOo hzO ↦ by
        rcases (UniformSpace.Completion.denseRange_coe₂ (α := X) (β := X)).inter_open_nonempty
          (O ∩ W) (hOo.inter hW_open) ⟨z, hzO, hz⟩ with ⟨w, hwOW, p, rfl⟩
        exact ⟨ι₂ p, hwOW.1, hwOW.2, ⟨p, rfl⟩⟩
    refine hsub_cl.trans (closure_mono ?_)
    rintro _ ⟨hzW, ⟨p, rfl⟩⟩
    exact ⟨p, hVU (hWV hzW), rfl⟩
  have hXK_tukey : Order.TukeyEquiv (uniformity X).RevInclusionPoset
      (uniformity K).RevInclusionPoset := by
    rw [Order.tukeyEquiv_iff_tukeyGe]
    refine ⟨?_, ?_⟩
    · rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
      refine ⟨fun U ↦ Filter.RevInclusionPoset.ofMem (closure (ι₂ '' U.elem.1))
          (hclosure_mem U.elem.1 U.elem.2),
        fun U₁ U₂ hle ↦ closure_mono (Set.image_mono hle), fun V ↦ ?_⟩
      rcases uniformity_hasBasis_closed.mem_iff.mp V.elem.2 with ⟨C, ⟨hC_mem, hC_closed⟩, hCV⟩
      let U : (uniformity X).RevInclusionPoset :=
        Filter.RevInclusionPoset.ofMem (ι₂ ⁻¹' C) (hcomap ▸ Filter.preimage_mem_comap hC_mem)
      refine ⟨Filter.RevInclusionPoset.ofMem (closure (ι₂ '' U.elem.1))
          (hclosure_mem U.elem.1 U.elem.2), Set.mem_range_self U, ?_⟩
      exact (hC_closed.closure_subset_iff.mpr (Set.image_preimage_subset ι₂ C)).trans hCV
    · rw [Filter.tukeyGe_revInclusionPoset_iff_exists_monotone]
      refine ⟨fun V ↦ Filter.RevInclusionPoset.ofMem (ι₂ ⁻¹' V.elem.1)
          (hcomap ▸ Filter.preimage_mem_comap V.elem.2),
        fun V₁ V₂ hle ↦ Set.preimage_mono hle, fun U ↦ ?_⟩
      have hU' : U.elem.1 ∈ Filter.comap ι₂ (uniformity K) := hcomap.symm ▸ U.elem.2
      rcases Filter.mem_comap.mp hU' with ⟨V, hV, hVU⟩
      let V' : (uniformity K).RevInclusionPoset := Filter.RevInclusionPoset.ofMem V hV
      exact ⟨Filter.RevInclusionPoset.ofMem (ι₂ ⁻¹' V'.elem.1)
        (hcomap ▸ Filter.preimage_mem_comap V'.elem.2), Set.mem_range_self V', hVU⟩
  have hchar_eq : QuasiUniformity.uniformCharacter (uniformity X).sets =
      QuasiUniformity.uniformCharacter (uniformity K).sets := by
    apply le_antisymm
    · rcases QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter
        (uniformity K).sets with ⟨ℬK, hℬK, hℬK_card⟩
      have hbaseX : QuasiUniformity.IsQuasiUniformityBase (uniformity X).sets
          ((fun B : Set (K × K) ↦ ι₂ ⁻¹' B) '' ℬK) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨B, hB, rfl⟩
          exact hcomap ▸ Filter.preimage_mem_comap (hℬK.subset hB)
        · intro U hU
          have hU' : U ∈ Filter.comap ι₂ (uniformity K) := hcomap.symm ▸ hU
          rcases Filter.mem_comap.mp hU' with ⟨V, hV, hVU⟩
          rcases hℬK.exists_subset hV with ⟨B, hB, hBV⟩
          exact ⟨ι₂ ⁻¹' B, ⟨B, hB, rfl⟩, (Set.preimage_mono hBV).trans hVU⟩
      exact (QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hbaseX).trans
        (Cardinal.mk_image_le.trans hℬK_card.le)
    · rcases QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter
        (uniformity X).sets with ⟨ℬX, hℬX, hℬX_card⟩
      have hbaseK : QuasiUniformity.IsQuasiUniformityBase (uniformity K).sets
          ((fun B : Set (X × X) ↦ closure (ι₂ '' B)) '' ℬX) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨B, hB, rfl⟩
          exact hclosure_mem B (hℬX.subset hB)
        · intro V hV
          rcases uniformity_hasBasis_closed.mem_iff.mp hV with ⟨C, ⟨hC_mem, hC_closed⟩, hCV⟩
          rcases hℬX.exists_subset (hcomap ▸ Filter.preimage_mem_comap hC_mem) with ⟨B, hB, hBC⟩
          refine ⟨closure (ι₂ '' B), ⟨B, hB, rfl⟩, ?_⟩
          have himg : ι₂ '' B ⊆ C := Set.image_subset_iff.mpr hBC
          exact (hC_closed.closure_subset_iff.mpr himg).trans hCV
      exact (QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hbaseK).trans
        (Cardinal.mk_image_le.trans hℬX_card.le)
  let τX := QuasiUniformity.uniformCharacter (uniformity X).sets
  let τK := QuasiUniformity.uniformCharacter (uniformity K).sets
  have hcof_le : Order.cof (uniformity K).RevInclusionPoset ≤ τK := by
    rcases QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter
      (uniformity K).sets with ⟨ℬK, hℬK, hℬK_card⟩
    let C : Set (uniformity K).RevInclusionPoset := {A | A.elem.1 ∈ ℬK}
    have hC_cof : IsCofinal C := fun A ↦ by
      rcases hℬK.exists_subset A.elem.2 with ⟨B, hB, hBA⟩
      exact ⟨Filter.RevInclusionPoset.ofMem B (hℬK.subset hB), hB, hBA⟩
    have hC_le : #C ≤ #ℬK := Cardinal.mk_le_of_injective
      (f := fun A : C ↦ (⟨A.1.elem.1, A.2⟩ : ℬK)) fun A₁ A₂ h ↦
        Subtype.ext (Filter.RevInclusionPoset.ext (congrArg (fun x : ℬK ↦ x.1) h))
    exact (Order.cof_le hC_cof).trans (hC_le.trans hℬK_card.le)
  have hK_equiv : Order.TukeyEquiv (uniformity K).RevInclusionPoset (Finset τK.ord.ToType) :=
    ⟨tukeyGe_uniformity_finset_of_compact_t2_infinite K, Order.tukeyGe_finset_of_cof_le hcof_le⟩
  have hfin_equiv : Order.TukeyEquiv (Finset τK.ord.ToType) (Finset τX.ord.ToType) := by
    have hcard : #τK.ord.ToType = #τX.ord.ToType := by
      rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
      exact hchar_eq.symm
    exact Order.tukeyEquiv_finset_of_cardinal_eq hcard
  exact hXK_tukey.trans (hK_equiv.trans hfin_equiv)

end PrecompactAndWeight

end Papers.arxiv_2605_25445
