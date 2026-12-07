module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445v2, https://arxiv.org/abs/2605.25445v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RevInclusionDedekind
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.Additivity
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Algebra.Group.Defs
public import Papers.arxiv_2605_25445.FinenessIndex

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.FilterBasis

/-!
# Tukey Calculus, $P$-Bases, and Character Spectrum of Topological Groups

This module formalizes Section 1.1 (Example 1.1) and the topological-group theory of
Section 2 ($P$-base, Theorem 2.7, Proposition 2.8, Proposition 2.9, Proposition 2.11, and the
character spectrum $\mathrm{Sp}_\chi(P)$) of Gong and Peng (`arXiv:2605.25445v2`,
`CofTypeTopG_revised.tex`):

1. **Tukey Calculus Examples (Example 1.1)**: countable cofinal types, cofinality/additivity
   reductions, cofinal order embeddings and cofinal-subset Tukey equivalence, products as Tukey
   least upper bounds, universal embeddings into $[\kappa]^{<\omega}$, and power invariance below
   additivity.
2. **Topological Groups with a $P$-Base and Character Spectrum (Theorem 2.7, Proposition 2.8,
   Proposition 2.9, Question 2.10, Proposition 2.11, Question 2.12)**: equivalence between
   admitting an order-preserving cofinal map $P \to \mathcal{N}_1(G)$ and
   $P \ge_T \mathcal{N}_1(G)$, character and pseudocharacter bounds $\chi(G), \psi(G) \in
   \{1, \aleph_0\} \cup [\mathfrak{fi}(P), \mathrm{cof}(P)]$, the Boolean group realization
   $([P]^{<\omega}, \triangle)$ satisfying $\forall g \in G,\; g^2 = 1$, $\mathcal{N}_1(G) =_T P$,
   and $\psi(G) = \mathrm{add}(P)$, regular-cardinal and $\mathfrak{b}$-character realizations for
   $\omega^\omega$-bases, and characterizations of the character spectrum $\mathrm{Sp}_\chi(P)$
   (including equivalence of $\mathfrak{fi}(P) \in \mathrm{Sp}_\chi(P)$ with
   $\mathfrak{fi}(P) \le_T P$).

## Main declarations

- `Papers.arxiv_2605_25445.tukey_calculus_examples`,
  `Papers.arxiv_2605_25445.tukeyEquiv_of_isCofinal`
- `Papers.arxiv_2605_25445.HasPBase`, `Papers.arxiv_2605_25445.HasAddPBase`,
  `Papers.arxiv_2605_25445.hasPBase_iff_tukeyGe`,
  `Papers.arxiv_2605_25445.hasAddPBase_iff_tukeyGe`
- `Papers.arxiv_2605_25445.character_bounds_of_hasPBase`,
  `Papers.arxiv_2605_25445.pseudocharacter_bounds_of_hasPBase`,
  `Papers.arxiv_2605_25445.pseudocharacter_bounds_of_hasPBase_of_t0Space`
- `Papers.arxiv_2605_25445.exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter`,
  `Papers.arxiv_2605_25445.exists_group_nhds_tukeyEquiv_of_isRegular`,
  `Papers.arxiv_2605_25445.exists_omega_omega_base_group_character_eq_boundingNumber`
- `Papers.arxiv_2605_25445.CharacterSpectrum`,
  `Papers.arxiv_2605_25445.characterSpectrum_subset_Icc`,
  `Papers.arxiv_2605_25445.mem_characterSpectrum_iff_exists_tukeyLe`,
  `Papers.arxiv_2605_25445.tukeyGe_cof_of_mem_characterSpectrum`,
  `Papers.arxiv_2605_25445.mem_characterSpectrum_iff_tukeyLe_of_isRegular`,
  `Papers.arxiv_2605_25445.mem_characterSpectrum_iff_tukeyLe_cof_of_isRegular`,
  `Papers.arxiv_2605_25445.characterSpectrum_singular_counterexample`,
  `Papers.arxiv_2605_25445.finenessIndex_mem_characterSpectrum_iff`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445v2`):

- Example 1.1 (lines 224–252): `tukey_calculus_examples`, `tukeyEquiv_of_isCofinal`
- `$P$-base` equivalence (line 305): `HasPBase`, `hasPBase_iff_tukeyGe`, `HasAddPBase`,
  `hasAddPBase_iff_tukeyGe`
- Theorem 2.7 (lines 424–429): `character_bounds_of_hasPBase`
- Proposition 2.8 (lines 459–464): `pseudocharacter_bounds_of_hasPBase`,
  `pseudocharacter_bounds_of_hasPBase_of_t0Space`
- Character spectrum $\mathrm{Sp}_\chi(P)$ (lines 487–494): `CharacterSpectrum`,
  `characterSpectrum_subset_Icc`
- Proposition 2.9 (Leiderman–Pestov–Tomita, Proposition 2.6, lines 499–510):
  `exists_group_nhds_tukeyEquiv_of_isRegular`,
  `exists_omega_omega_base_group_character_eq_boundingNumber`
- Proposition 2.11 (lines 520–577):
  `exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter`
- Characterizations of $\mathrm{Sp}_\chi(P)$ and Question 2.10 $\leftrightarrow$ Question 2.12
  (lines 579–594): `mem_characterSpectrum_iff_exists_tukeyLe`,
  `tukeyGe_cof_of_mem_characterSpectrum`, `mem_characterSpectrum_iff_tukeyLe_of_isRegular`,
  `mem_characterSpectrum_iff_tukeyLe_cof_of_isRegular`,
  `characterSpectrum_singular_counterexample`, `finenessIndex_mem_characterSpectrum_iff`

## Formalization notes

None for the definitions and theorems of `CofTypeTopG_revised.tex` (`arXiv:2605.25445v2`).
The theorem `characterSpectrum_singular_counterexample` is included as a concrete ZFC witness
illustrating the remark at `CofTypeTopG_revised.tex:583–584` that the converse
$\kappa \le_T P \implies \kappa \in \mathrm{Sp}_\chi(P)$ requires $\kappa$ to be regular.
-/

public section

open Filter Order PaperLib PaperLib.Order Set Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2605_25445

universe u v

/-! ### Tukey calculus examples -/

section TukeyExamples

/-- Six fundamental Tukey-order properties for preorders:
(i) countable directed preorders are Tukey equivalent to `Unit` or `ℕ`;
(ii) `(Order.cof P).ord.cof.ord.ToType =_T (Order.cof P).ord.ToType ≤_T P` and
`(Order.additivity P).ord.ToType ≤_T P`;
(iii) `P =_T Q` iff both embed as cofinal subsets of a common directed preorder;
(iv) `P × Q` is the Tukey least upper bound of `P` and `Q`;
(v) `Order.cof P ≤ κ → Finset κ.ord.ToType ≥_T P`;
(vi) `#ι < Order.additivity P → (ι → P) =_T P`. -/
theorem tukey_calculus_examples :
    (∀ (P : Type u) [Preorder P] [Countable P] [Nonempty P] [IsDirectedOrder P],
      TukeyEquiv P Unit ∨ TukeyEquiv P ℕ) ∧
    (∀ (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P],
      TukeyEquiv (Order.cof P).ord.ToType (Order.cof P).ord.cof.ord.ToType ∧
      TukeyGe P (Order.cof P).ord.ToType ∧
      TukeyGe P (additivity P).ord.ToType) ∧
    (∀ (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] [IsDirectedOrder P] [IsDirectedOrder Q],
      TukeyEquiv P Q ↔ ∃ (R : Type (max u v)) (_ : Preorder R) (_ : IsDirectedOrder R)
        (eP : P ↪o R) (eQ : Q ↪o R), IsCofinal (Set.range eP) ∧ IsCofinal (Set.range eQ)) ∧
    (∀ (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q],
      TukeyGe (P × Q) P ∧ TukeyGe (P × Q) Q ∧
      ∀ (R : Type*) [Preorder R] [IsDirectedOrder R],
        TukeyGe R P → TukeyGe R Q → TukeyGe R (P × Q)) ∧
    (∀ (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P] {κ : Cardinal.{u}},
      Order.cof P ≤ κ → TukeyGe (Finset κ.ord.ToType) P) ∧
    (∀ (ι P : Type u) [Preorder P] [Nonempty ι],
      #ι < additivity P → TukeyEquiv (ι → P) P) :=
  ⟨fun P _ _ _ _ ↦ tukeyEquiv_countable_directed P,
   fun P _ _ _ ↦ ⟨tukeyEquiv_ord_toType_cof_ord (Order.cof P),
     tukeyGe_ord_toType_cof P, tukeyGe_ord_toType_additivity P⟩,
   fun P Q _ _ _ _ ↦ tukeyEquiv_iff_exists_cofinal_orderEmbedding P Q,
   fun P Q _ _ _ _ ↦ ⟨TukeyGe.fst P Q, TukeyGe.snd P Q,
     fun _ _ _ hRP hRQ ↦ tukeyGe_prod_of_tukeyGe hRP hRQ⟩,
   fun _ _ _ _ _ hcof ↦ tukeyGe_finset_of_cof_le hcof,
   fun _ _ _ _ hι ↦ tukeyEquiv_pi_const_of_lt_additivity hι⟩

/-- Every cofinal subset of a preordered set, endowed with the induced preorder, is Tukey
equivalent to the ambient preordered set. -/
theorem tukeyEquiv_of_isCofinal {P : Type u} [Preorder P] {S : Set P} (hS : IsCofinal S) :
    TukeyEquiv S P :=
  hS.tukeyEquiv_subtype

end TukeyExamples

/-! ### Topological groups with a $P$-base and character spectrum -/

section PBase

/-- A topological group `G` has a **`P`-base** if there exists a monotone map from `P` into the
reverse-inclusion neighborhood filter `(nhds (1 : G)).RevInclusionPoset` with cofinal range. -/
def HasPBase (P : Type u) [Preorder P] (G : Type v) [Group G] [TopologicalSpace G] : Prop :=
  ∃ φ : P → (nhds (1 : G)).RevInclusionPoset, Monotone φ ∧ IsCofinal (Set.range φ)

/-- Definitional unfolding of `HasPBase`. -/
lemma hasPBase_def (P : Type u) [Preorder P] (G : Type v) [Group G] [TopologicalSpace G] :
    HasPBase P G =
      (∃ φ : P → (nhds (1 : G)).RevInclusionPoset, Monotone φ ∧ IsCofinal (Set.range φ)) := by
  rfl

/-- Since `(nhds (1 : G)).RevInclusionPoset` is Dedekind complete, admitting a `P`-base is
equivalent to the Tukey reduction `P ≥_T (nhds (1 : G)).RevInclusionPoset`. -/
theorem hasPBase_iff_tukeyGe {P : Type u} [Preorder P] {G : Type v} [Group G] [TopologicalSpace G] :
    HasPBase P G ↔ TukeyGe P (nhds (1 : G)).RevInclusionPoset := by
  exact Filter.tukeyGe_revInclusionPoset_iff_exists_monotone.symm

/-- Additive counterpart: a topological additive group `A` has a **`P`-base** if there exists a
monotone map from `P` into `(nhds (0 : A)).RevInclusionPoset` with cofinal range. -/
def HasAddPBase (P : Type u) [Preorder P] (A : Type v) [AddGroup A] [TopologicalSpace A] : Prop :=
  ∃ φ : P → (nhds (0 : A)).RevInclusionPoset, Monotone φ ∧ IsCofinal (Set.range φ)

/-- Definitional unfolding of `HasAddPBase`. -/
lemma hasAddPBase_def (P : Type u) [Preorder P] (A : Type v) [AddGroup A] [TopologicalSpace A] :
    HasAddPBase P A =
      (∃ φ : P → (nhds (0 : A)).RevInclusionPoset, Monotone φ ∧ IsCofinal (Set.range φ)) := by
  rfl

/-- Since `(nhds (0 : A)).RevInclusionPoset` is Dedekind complete, `HasAddPBase P A` is equivalent
to `P ≥_T (nhds (0 : A)).RevInclusionPoset`. -/
theorem hasAddPBase_iff_tukeyGe {P : Type u} [Preorder P] {A : Type v}
    [AddGroup A] [TopologicalSpace A] :
    HasAddPBase P A ↔ TukeyGe P (nhds (0 : A)).RevInclusionPoset := by
  exact Filter.tukeyGe_revInclusionPoset_iff_exists_monotone.symm

private lemma pointCharacter_one_eq_cof_nhds (G : Type v) [Group G] [TopologicalSpace G] :
    TopologicalSpace.pointCharacter (1 : G) =
      Order.cof (nhds (1 : G)).RevInclusionPoset := by
  apply le_antisymm
  · rcases Order.exists_cof_eq (nhds (1 : G)).RevInclusionPoset with ⟨C, hC_cof, hC_mk⟩
    have hopen : ∀ c : C, ∃ U : Set G, (IsOpen U ∧ (1 : G) ∈ U) ∧ U ⊆ c.1.elem.1 := by
      intro c
      rcases mem_nhds_iff.mp c.1.elem.2 with ⟨U, hU_sub, hUo, h1U⟩
      exact ⟨U, ⟨hUo, h1U⟩, hU_sub⟩
    choose U hU_open hU_sub using hopen
    refine (TopologicalSpace.pointCharacter_le_of_isBase
      (ℬ := Set.range U) (Set.range_subset_iff.mpr hU_open) fun V hV ↦ ?_).trans
      (Cardinal.mk_range_le.trans hC_mk.le)
    rcases hC_cof (Filter.RevInclusionPoset.ofMem V (hV.1.mem_nhds hV.2)) with ⟨c, hcC, hle⟩
    exact ⟨U ⟨c, hcC⟩, Set.mem_range_self _, (hU_sub ⟨c, hcC⟩).trans hle⟩
  · rcases TopologicalSpace.exists_eq_pointCharacter (1 : G) with ⟨ℬ, ⟨hℬ_sub, hℬ_base⟩, hℬ_mk⟩
    have hcof : IsCofinal ((fun U : ℬ ↦ Filter.RevInclusionPoset.ofMem U.1
        ((hℬ_sub U.2).1.mem_nhds (hℬ_sub U.2).2)) '' Set.univ) := by
      intro W
      rcases mem_nhds_iff.mp W.elem.2 with ⟨V, hVW, hV_open, h1V⟩
      rcases hℬ_base V ⟨hV_open, h1V⟩ with ⟨B, hBℬ, hBV⟩
      exact ⟨Filter.RevInclusionPoset.ofMem B ((hℬ_sub hBℬ).1.mem_nhds (hℬ_sub hBℬ).2),
        ⟨⟨B, hBℬ⟩, Set.mem_univ _, rfl⟩, hBV.trans hVW⟩
    exact (Order.cof_le hcof).trans ((Cardinal.mk_image_le.trans (by simp)).trans hℬ_mk.le)

/-- Every topological group `G` admitting a `P`-base satisfies
$\chi(G) \in \{1, \aleph_0\} \cup [\mathfrak{fi}(P), \mathrm{cof}(P)]$ (with universe lifts
aligning the universes of `P` and `G`). -/
theorem character_bounds_of_hasPBase {P : Type u} [Preorder P] {G : Type v}
    [Group G] [TopologicalSpace G] (hP : HasPBase P G) :
    let χ := TopologicalSpace.pointCharacter (1 : G)
    χ = 1 ∨ χ = ℵ₀ ∨
      (Cardinal.lift.{v} (finenessIndex P) ≤ Cardinal.lift.{u} χ ∧
       Cardinal.lift.{u} χ ≤ Cardinal.lift.{v} (Order.cof P)) := by
  intro χ
  have hge : TukeyGe P (nhds (1 : G)).RevInclusionPoset := hasPBase_iff_tukeyGe.mp hP
  have hχ_eq : χ = Order.cof (nhds (1 : G)).RevInclusionPoset := pointCharacter_one_eq_cof_nhds G
  rcases cof_eq_one_or_aleph0_le_of_isDirectedOrder (nhds (1 : G)).RevInclusionPoset with
    hcof1 | hcof_inf
  · exact Or.inl (hχ_eq.trans hcof1)
  · rcases eq_or_lt_of_le hcof_inf with hcof_eq | hcof_gt
    · exact Or.inr (Or.inl (hχ_eq.trans hcof_eq.symm))
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · have h1 : Cardinal.lift.{v} (finenessIndex P) ≤
            Cardinal.lift.{u} (finenessIndex (nhds (1 : G)).RevInclusionPoset) :=
          finenessIndex_lift_le_of_tukeyGe hge hcof_gt
        have h2 : finenessIndex (nhds (1 : G)).RevInclusionPoset ≤ χ := by
          rw [hχ_eq]
          exact finenessIndex_le_cof hcof_gt
        exact h1.trans (Cardinal.lift_le.mpr h2)
      · rw [hχ_eq]
        exact hge.cof_le_lift

/-- Every topological group `G` admitting a `P`-base satisfies $\psi(G) \le 1$ or
$\psi(G) = \aleph_0$ or $\psi(G) \in [\mathfrak{fi}(P), \mathrm{cof}(P)]$ (where $\psi(G) = 0$ on
indiscrete groups and $\psi(G) = 1$ on non-indiscrete first-countable or discrete groups). -/
theorem pseudocharacter_bounds_of_hasPBase {P : Type u} [Preorder P] {G : Type v}
    [Group G] [TopologicalSpace G] (hP : HasPBase P G) :
    let ψ := TopologicalSpace.pointPseudocharacter (1 : G)
    ψ ≤ 1 ∨ ψ = ℵ₀ ∨
      (Cardinal.lift.{v} (finenessIndex P) ≤ Cardinal.lift.{u} ψ ∧
       Cardinal.lift.{u} ψ ≤ Cardinal.lift.{v} (Order.cof P)) := by
  intro ψ
  have hge : TukeyGe P (nhds (1 : G)).RevInclusionPoset := hasPBase_iff_tukeyGe.mp hP
  have hψ_le_χ : ψ ≤ TopologicalSpace.pointCharacter (1 : G) :=
    TopologicalSpace.pointPseudocharacter_le_pointCharacter (1 : G)
  have hfin_le_one : ∀ hlt : ψ < ℵ₀, ψ ≤ 1 := by
    intro hlt
    dsimp only [ψ] at hlt ⊢
    rw [TopologicalSpace.pointPseudocharacter_def] at hlt ⊢
    rcases (csInf_lt_iff (TopologicalSpace.bddBelow_pointPseudocharacter_set (1 : G))
      (TopologicalSpace.nonempty_pointPseudocharacter_set (1 : G))).mp hlt with
      ⟨_, ⟨𝒰, ⟨h𝒰_sub, h𝒰_eq⟩, rfl⟩, h𝒰_lt⟩
    have h𝒰_fin : 𝒰.Finite := Cardinal.lt_aleph0_iff_set_finite.mp h𝒰_lt
    have hopen_inter : IsOpen (⋂ U ∈ 𝒰, U) := h𝒰_fin.isOpen_biInter fun U hU ↦ (h𝒰_sub hU).1
    have h1_inter : (1 : G) ∈ ⋂ U ∈ 𝒰, U := Set.mem_iInter₂.mpr fun U hU ↦ (h𝒰_sub hU).2
    refine (csInf_le (TopologicalSpace.bddBelow_pointPseudocharacter_set (1 : G))
      ⟨{⋂ U ∈ 𝒰, U}, ⟨Set.singleton_subset_iff.mpr ⟨hopen_inter, h1_inter⟩, ?_⟩, rfl⟩).trans
      (by simp)
    rw [Set.biInter_singleton, h𝒰_eq]
  rcases character_bounds_of_hasPBase hP with hχ1 | hχω | ⟨_, hχ_le_cof⟩
  · exact Or.inl (hψ_le_χ.trans hχ1.le)
  · rcases lt_or_eq_of_le (hψ_le_χ.trans hχω.le) with hlt | heq
    · exact Or.inl (hfin_le_one hlt)
    · exact Or.inr (Or.inl heq)
  · rcases lt_or_ge ℵ₀ ψ with hψ_gt | hψ_le
    · refine Or.inr (Or.inr ⟨?_, (Cardinal.lift_le.mpr hψ_le_χ).trans hχ_le_cof⟩)
      by_contra! hlt
      have hψ_le_cof : Cardinal.lift.{u} ψ ≤ Cardinal.lift.{v} (Order.cof P) :=
        (Cardinal.lift_le.mpr hψ_le_χ).trans hχ_le_cof
      rcases Cardinal.mem_range_lift_of_le hψ_le_cof with ⟨μ, hμ⟩
      have hμ_lt : μ < finenessIndex P := by
        rw [← Cardinal.lift_lt.{u, v}, hμ]
        exact hlt
      have hfine_nhds : IsKappaFine ψ (nhds (1 : G)).RevInclusionPoset :=
        IsKappaFine.of_tukeyGe_lift hμ.ge hge (isKappaFine_of_lt_finenessIndex hμ_lt)
      rcases csInf_mem (TopologicalSpace.nonempty_pointPseudocharacter_set (1 : G)) with
        ⟨𝒰, ⟨h𝒰_sub, h𝒰_eq⟩, h𝒰_mk⟩
      let f𝒰 : 𝒰 → (nhds (1 : G)).RevInclusionPoset := fun U ↦
        Filter.RevInclusionPoset.ofMem U.1 ((h𝒰_sub U.2).1.mem_nhds (h𝒰_sub U.2).2)
      have hrange_le : #(Set.range f𝒰) ≤ ψ := by
        calc #(Set.range f𝒰) ≤ #𝒰 := Cardinal.mk_range_le
          _ = ψ := h𝒰_mk
      rcases isKappaFine_iff.mp hfine_nhds (Set.range f𝒰) hrange_le with ⟨𝒱, h𝒱_cnt, h𝒱_dom⟩
      have hW_ex : ∀ V : 𝒱, ∃ W ∈ TopologicalSpace.openNhds (1 : G), W ⊆ V.1.elem.1 := fun V ↦ by
        rcases mem_nhds_iff.mp V.1.elem.2 with ⟨W, hWV, hWo, h1W⟩
        exact ⟨W, ⟨hWo, h1W⟩, hWV⟩
      choose W hW_open hW_sub using hW_ex
      have : Countable 𝒱 := h𝒱_cnt.to_subtype
      have h𝒲_cnt : (Set.range W).Countable := Set.countable_range W
      have h𝒲_sub : Set.range W ⊆ TopologicalSpace.openNhds (1 : G) := by
        rintro _ ⟨V, rfl⟩
        exact hW_open V
      have h𝒲_eq : (⋂ U ∈ Set.range W, U) =
          ⋂ U ∈ TopologicalSpace.openNhds (1 : G), U := by
        apply le_antisymm
        · intro x hx
          rw [← h𝒰_eq]
          refine Set.mem_iInter₂.mpr fun U hU ↦ ?_
          let uSub : 𝒰 := ⟨U, hU⟩
          rcases h𝒱_dom (f𝒰 uSub) (Set.mem_range_self uSub) with ⟨V, hV𝒱, hVU⟩
          let vSub : 𝒱 := ⟨V, hV𝒱⟩
          exact hVU (hW_sub vSub (Set.mem_iInter₂.mp hx (W vSub) (Set.mem_range_self vSub)))
        · exact Set.biInter_mono h𝒲_sub fun _ _ ↦ Set.Subset.rfl
      have hψ_le_ω : ψ ≤ ℵ₀ := by
        have hle : ψ ≤ #(Set.range W) := by
          dsimp only [ψ]
          rw [TopologicalSpace.pointPseudocharacter_def]
          exact csInf_le (TopologicalSpace.bddBelow_pointPseudocharacter_set (1 : G))
            ⟨Set.range W, ⟨h𝒲_sub, h𝒲_eq⟩, rfl⟩
        exact hle.trans (Cardinal.le_aleph0_iff_set_countable.mpr h𝒲_cnt)
      exact hψ_gt.not_ge hψ_le_ω
    · rcases lt_or_eq_of_le hψ_le with hlt | heq
      · exact Or.inl (hfin_le_one hlt)
      · exact Or.inr (Or.inl heq)

/-- For every nontrivial $T_0$ topological group `G` admitting a `P`-base,
$\psi(G) \in \{1, \aleph_0\} \cup [\mathfrak{fi}(P), \mathrm{cof}(P)]$. -/
theorem pseudocharacter_bounds_of_hasPBase_of_t0Space {P : Type u} [Preorder P] {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] [Nontrivial G]
    (hP : HasPBase P G) :
    let ψ := TopologicalSpace.pointPseudocharacter (1 : G)
    ψ = 1 ∨ ψ = ℵ₀ ∨
      (Cardinal.lift.{v} (finenessIndex P) ≤ Cardinal.lift.{u} ψ ∧
       Cardinal.lift.{u} ψ ≤ Cardinal.lift.{v} (Order.cof P)) := by
  intro ψ
  rcases pseudocharacter_bounds_of_hasPBase hP with hle1 | hχω | hrange
  · left
    apply le_antisymm hle1
    rw [TopologicalSpace.pointPseudocharacter_def]
    refine le_csInf (TopologicalSpace.nonempty_pointPseudocharacter_set (1 : G)) ?_
    rintro _ ⟨𝒱, ⟨_, h𝒱_eq⟩, rfl⟩
    rcases 𝒱.eq_empty_or_nonempty with rfl | hne
    · exfalso
      rcases exists_ne (1 : G) with ⟨x, hx1⟩
      rcases t2_separation hx1 with ⟨U, V, _, hVo, hxU, h1V, hdisj⟩
      have hxV : x ∉ V := Set.disjoint_left.mp hdisj hxU
      have hmem : x ∈ ⋂ W ∈ TopologicalSpace.openNhds (1 : G), W := by
        rw [← h𝒱_eq]
        simp
      exact hxV (Set.mem_iInter₂.mp hmem V ⟨hVo, h1V⟩)
    · exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hne.to_subtype)
  · exact Or.inr (Or.inl hχω)
  · exact Or.inr (Or.inr hrange)

private abbrev PosetBoolGroup (P : Type u) := Multiplicative (P →₀ ZMod 2)

private def posetBoolSubgroup {P : Type u} [Preorder P] (p : P) : Subgroup (PosetBoolGroup P) where
  carrier := { f : PosetBoolGroup P | ∀ q ∈ f.toAdd.support, p ≤ q }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb q hq
    rw [toAdd_mul, Finsupp.mem_support_iff] at hq
    by_cases hqa : a.toAdd q = 0
    · apply hb q
      rw [Finsupp.mem_support_iff]
      intro hqb
      exact hq (by simp [hqa, hqb])
    · exact ha q (Finsupp.mem_support_iff.mpr hqa)
  inv_mem' := by
    intro a ha q hq
    rw [toAdd_inv, Finsupp.support_neg] at hq
    exact ha q hq

private structure PosetBoolSpace (P : Type u) where
  top : TopologicalSpace (PosetBoolGroup P)
  isTopGrp : @IsTopologicalGroup (PosetBoolGroup P) top _

private noncomputable def mkPosetBoolSpace (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : PosetBoolSpace P :=
  let B := groupFilterBasisOfComm
    (Set.range fun p : P ↦ (posetBoolSubgroup p : Set (PosetBoolGroup P)))
    ⟨(posetBoolSubgroup (Classical.arbitrary P) : Set (PosetBoolGroup P)),
      ⟨Classical.arbitrary P, rfl⟩⟩
    (by
      rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
      rcases directed_of (· ≤ ·) p₁ p₂ with ⟨p₃, hp₁, hp₂⟩
      exact ⟨(posetBoolSubgroup p₃ : Set (PosetBoolGroup P)), ⟨p₃, rfl⟩,
        fun x hx ↦ ⟨fun q hq ↦ hp₁.trans (hx q hq), fun q hq ↦ hp₂.trans (hx q hq)⟩⟩)
    (by rintro _ ⟨p, rfl⟩; exact (posetBoolSubgroup p).one_mem)
    (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(posetBoolSubgroup p : Set (PosetBoolGroup P)), ⟨p, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (posetBoolSubgroup p).mul_mem ha hb)
    (by
      rintro _ ⟨p, rfl⟩
      refine ⟨(posetBoolSubgroup p : Set (PosetBoolGroup P)), ⟨p, rfl⟩, ?_⟩
      rintro x hx
      exact (posetBoolSubgroup p).inv_mem hx)
  ⟨B.topology, B.isTopologicalGroup⟩

private lemma posetBoolSubgroup_mem_nhds (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (p : P) :
    (posetBoolSubgroup p : Set (PosetBoolGroup P)) ∈
      @nhds (PosetBoolGroup P) (mkPosetBoolSpace P).top 1 := by
  rw [mkPosetBoolSpace, GroupFilterBasis.nhds_one_eq]
  exact FilterBasis.mem_filter_of_mem _ ⟨p, rfl⟩

private lemma posetBool_mem_nhds_iff (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] (S : Set (PosetBoolGroup P)) :
    S ∈ @nhds (PosetBoolGroup P) (mkPosetBoolSpace P).top 1 ↔
      ∃ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P)) ⊆ S := by
  rw [mkPosetBoolSpace, GroupFilterBasis.nhds_one_eq, FilterBasis.mem_filter_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, hpS⟩
    exact ⟨p, hpS⟩
  · rintro ⟨p, hpS⟩
    exact ⟨(posetBoolSubgroup p : Set (PosetBoolGroup P)), ⟨p, rfl⟩, hpS⟩

private lemma exists_boolean_group_of_cof_eq_one
    (P : Type u) [Preorder P] [Nonempty P] (hcof1 : Order.cof P = 1) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (ℬ : Set (Subgroup G)),
      (∀ g : G, g * g = 1) ∧
      (∀ H ∈ ℬ, IsOpen (H : Set G)) ∧
      (∀ U ∈ nhds (1 : G), ∃ H ∈ ℬ, (H : Set G) ⊆ U) ∧
      TukeyEquiv (nhds (1 : G)).RevInclusionPoset P ∧
      TopologicalSpace.pointPseudocharacter (1 : G) = additivity P := by
  let G₀ := ULift.{u} (Multiplicative (ZMod 2))
  let tDisc : TopologicalSpace G₀ := ⊥
  have hDisc : @DiscreteTopology G₀ tDisc := ⟨rfl⟩
  have hTopGrp : @IsTopologicalGroup G₀ tDisc _ :=
    @IsTopologicalGroup.mk G₀ tDisc _
      ⟨{ isOpen_preimage := fun _ _ ↦
        @isOpen_discrete (G₀ × G₀) (@instTopologicalSpaceProd G₀ G₀ tDisc tDisc)
          (@instDiscreteTopologyProd G₀ G₀ tDisc tDisc hDisc hDisc) _ }⟩
      ⟨{ isOpen_preimage := fun _ _ ↦ @isOpen_discrete G₀ tDisc hDisc _ }⟩
  have hT2 : @T2Space G₀ tDisc :=
    @DiscreteTopology.toT2Space G₀ tDisc hDisc
  have hnhds1 : @nhds G₀ tDisc 1 = pure 1 :=
    congrFun (@nhds_discrete G₀ tDisc hDisc) 1
  refine ⟨G₀, inferInstance, tDisc, hTopGrp, hT2, {⊥}, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g⟩
    change (⟨g * g⟩ : G₀) = ⟨1⟩
    congr 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) g.toAdd
  · intro _ _
    exact @isOpen_discrete G₀ tDisc hDisc _
  · intro U hU
    refine ⟨⊥, Set.mem_singleton _, ?_⟩
    rintro x (hx : x = (1 : G₀))
    subst hx
    exact @mem_of_mem_nhds G₀ tDisc _ _ hU
  · have hunit : TukeyEquiv (@nhds G₀ tDisc 1).RevInclusionPoset Unit := by
      have hsing : ({1} : Set G₀) ∈ @nhds G₀ tDisc 1 := by
        rw [hnhds1]
        exact Filter.mem_pure.mpr rfl
      let topElem : (@nhds G₀ tDisc 1).RevInclusionPoset :=
        @Filter.RevInclusionPoset.ofMem G₀ _ {1} hsing
      refine ⟨tukeyGe_of_orderTop _ _,
        @TukeyGe.of_monotone_isCofinal Unit _ _ _ (fun _ ↦ topElem)
          (fun _ _ _ ↦ le_rfl) fun U ↦ ?_⟩
      have h1U : (1 : G₀) ∈ U.elem.1 := @mem_of_mem_nhds G₀ tDisc _ _ U.elem.2
      exact ⟨topElem, ⟨(), rfl⟩, Set.singleton_subset_iff.mpr h1U⟩
    have hP : TukeyEquiv Unit P := by
      rcases Order.cof_eq_one_iff.mp hcof1 with ⟨t, ht⟩
      have hmem_t : t ∈ Set.range (fun _ : Unit ↦ t) := ⟨(), rfl⟩
      exact ⟨@TukeyGe.of_monotone_isCofinal Unit P _ _ (fun _ ↦ t)
        (fun _ _ _ ↦ le_rfl) fun p ↦ ⟨t, hmem_t, ht p⟩, tukeyGe_of_orderTop P Unit⟩
    exact hunit.trans hP
  · rw [(additivity_eq_one_iff P).mpr (Order.cof_eq_one_iff.mp hcof1)]
    apply le_antisymm
    · refine csInf_le (@TopologicalSpace.bddBelow_pointPseudocharacter_set G₀ tDisc 1) ?_
      refine ⟨{({1} : Set G₀)}, ⟨Set.singleton_subset_iff.mpr
        ⟨@isOpen_discrete G₀ tDisc hDisc _, Set.mem_singleton _⟩, ?_⟩, by simp⟩
      ext x
      simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left,
        TopologicalSpace.mem_openNhds_iff, isOpen_discrete, true_and, Set.mem_iInter]
      exact ⟨fun h1 i hi ↦ h1 ▸ hi, fun hx ↦ hx {1} rfl⟩
    · refine le_csInf (@TopologicalSpace.nonempty_pointPseudocharacter_set G₀ tDisc 1) ?_
      rintro _ ⟨𝒱, ⟨_, h𝒱_eq⟩, rfl⟩
      rcases 𝒱.eq_empty_or_nonempty with rfl | hne
      · exfalso
        simp only [Set.mem_empty_iff_false, Set.iInter_of_empty, Set.iInter_univ] at h𝒱_eq
        have hsing : ({1} : Set G₀) ∈ @TopologicalSpace.openNhds G₀ tDisc 1 :=
          ⟨@isOpen_discrete G₀ tDisc hDisc _, Set.mem_singleton _⟩
        have hsub : Set.univ ⊆ ({1} : Set G₀) := h𝒱_eq.symm ▸ Set.biInter_subset_of_mem hsing
        have hne01 : (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ : G₀) ≠ 1 := by
          intro h
          have h0 := congrArg (fun g : G₀ ↦ g.down.toAdd) h
          simp at h0
        exact hne01 (Set.mem_singleton_iff.mp (hsub (Set.mem_univ _)))
      · exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hne.to_subtype)

private lemma posetBoolSpace_open_and_t2
    (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P] [NoTopOrder P] :
    (∀ p : P, @IsOpen (PosetBoolGroup P) (mkPosetBoolSpace P).top
      ((posetBoolSubgroup p : Subgroup (PosetBoolGroup P)) : Set (PosetBoolGroup P))) ∧
    (⋂ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P))) = {1} ∧
    @T2Space (PosetBoolGroup P) (mkPosetBoolSpace P).top := by
  let S := mkPosetBoolSpace P
  let tG : TopologicalSpace (PosetBoolGroup P) := S.top
  have hTopGrp : @IsTopologicalGroup (PosetBoolGroup P) tG _ := S.isTopGrp
  have hsubgrp_mem_nhds : ∀ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P)) ∈
      @nhds (PosetBoolGroup P) tG 1 := posetBoolSubgroup_mem_nhds P
  have hcont_div : @Continuous (PosetBoolGroup P × PosetBoolGroup P) (PosetBoolGroup P)
      (@instTopologicalSpaceProd (PosetBoolGroup P) (PosetBoolGroup P) tG tG) tG
      (fun z : PosetBoolGroup P × PosetBoolGroup P ↦ z.1⁻¹ * z.2) := by
    let _ := tG
    let _ := hTopGrp
    exact continuous_fst.inv.mul continuous_snd
  have hcont_lmul : ∀ a : PosetBoolGroup P,
      @Continuous (PosetBoolGroup P) (PosetBoolGroup P) tG tG
        (fun y : PosetBoolGroup P ↦ a * y) := by
    intro a
    let _ := tG
    let _ := hTopGrp
    exact continuous_const.mul continuous_id
  have hsubgrp_open : ∀ p : P,
      @IsOpen (PosetBoolGroup P) tG ((posetBoolSubgroup p : Subgroup (PosetBoolGroup P)) :
        Set (PosetBoolGroup P)) := by
    intro p
    rw [@isOpen_iff_mem_nhds (PosetBoolGroup P) tG]
    intro x hx
    have hpre : (fun y : PosetBoolGroup P ↦ x⁻¹ * y) ⁻¹'
        (posetBoolSubgroup p : Set (PosetBoolGroup P)) ∈ @nhds (PosetBoolGroup P) tG x := by
      refine ((hcont_lmul x⁻¹).tendsto x) ?_
      rw [inv_mul_cancel x]
      exact hsubgrp_mem_nhds p
    refine Filter.mem_of_superset hpre fun y hy ↦ ?_
    have hmul : x * (x⁻¹ * y) ∈ (posetBoolSubgroup p : Set (PosetBoolGroup P)) :=
      (posetBoolSubgroup p).mul_mem hx hy
    rwa [mul_inv_cancel_left x y] at hmul
  have hInter_eq_one : (⋂ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P))) = {1} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hf ↦ ?_, fun h1 p ↦ h1 ▸ (posetBoolSubgroup p).one_mem⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    ext q
    by_contra hq0
    rcases exists_not_le q with ⟨p, hpq⟩
    exact hpq (hf p q (Finsupp.mem_support_iff.mpr hq0))
  refine ⟨hsubgrp_open, hInter_eq_one, ?_⟩
  rw [@t2Space_iff_nhds (PosetBoolGroup P) tG]
  intro x y hxy
  have hne1 : x⁻¹ * y ≠ 1 := fun h ↦ hxy (inv_mul_eq_one.mp h)
  have hnot_mem : x⁻¹ * y ∉ ⋂ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P)) := by
    rw [hInter_eq_one]; exact hne1
  rw [Set.mem_iInter, not_forall] at hnot_mem
  rcases hnot_mem with ⟨p, hp⟩
  let d : PosetBoolGroup P := x⁻¹ * y
  have hcoset_nhds : (fun z : PosetBoolGroup P ↦ d⁻¹ * z) ⁻¹'
      (posetBoolSubgroup p : Set (PosetBoolGroup P)) ∈ @nhds (PosetBoolGroup P) tG d := by
    refine ((hcont_lmul d⁻¹).tendsto d) ?_
    rw [inv_mul_cancel d]
    exact hsubgrp_mem_nhds p
  have hpre_prod : (fun z : PosetBoolGroup P × PosetBoolGroup P ↦ z.1⁻¹ * z.2) ⁻¹'
      ((fun z : PosetBoolGroup P ↦ d⁻¹ * z) ⁻¹'
        (posetBoolSubgroup p : Set (PosetBoolGroup P))) ∈
      @nhds (PosetBoolGroup P × PosetBoolGroup P)
        (@instTopologicalSpaceProd (PosetBoolGroup P) (PosetBoolGroup P) tG tG) (x, y) :=
    (hcont_div.tendsto (x, y)) hcoset_nhds
  have hmem_prod : (fun z : PosetBoolGroup P × PosetBoolGroup P ↦ z.1⁻¹ * z.2) ⁻¹'
      ((fun z : PosetBoolGroup P ↦ d⁻¹ * z) ⁻¹'
        (posetBoolSubgroup p : Set (PosetBoolGroup P))) ∈
      @nhds (PosetBoolGroup P) tG x ×ˢ @nhds (PosetBoolGroup P) tG y := by
    let _ := tG
    rwa [nhds_prod_eq] at hpre_prod
  rw [Filter.mem_prod_iff] at hmem_prod
  rcases hmem_prod with ⟨U, hUx, V, hVy, hUV⟩
  refine ⟨U, hUx, V, hVy, Set.disjoint_left.mpr fun z hzU hzV ↦ hp ?_⟩
  have hzz := hUV (Set.mk_mem_prod hzU hzV)
  simp only [Set.mem_preimage] at hzz
  rw [inv_mul_cancel z, mul_one d⁻¹] at hzz
  have hd : (d⁻¹)⁻¹ ∈ (posetBoolSubgroup p : Set (PosetBoolGroup P)) :=
    (posetBoolSubgroup p).inv_mem hzz
  rwa [inv_inv d] at hd

private lemma exists_boolean_group_of_noTopOrder
    (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P] [NoTopOrder P] :
    ∃ (G : Type u) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (ℬ : Set (Subgroup G)),
      (∀ g : G, g * g = 1) ∧
      (∀ H ∈ ℬ, IsOpen (H : Set G)) ∧
      (∀ U ∈ nhds (1 : G), ∃ H ∈ ℬ, (H : Set G) ⊆ U) ∧
      TukeyEquiv (nhds (1 : G)).RevInclusionPoset P ∧
      TopologicalSpace.pointPseudocharacter (1 : G) = additivity P := by
  classical
  let S := mkPosetBoolSpace P
  let tG : TopologicalSpace (PosetBoolGroup P) := S.top
  have hTopGrp : @IsTopologicalGroup (PosetBoolGroup P) tG _ := S.isTopGrp
  have hsubgrp_mem_nhds : ∀ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P)) ∈
      @nhds (PosetBoolGroup P) tG 1 := posetBoolSubgroup_mem_nhds P
  rcases posetBoolSpace_open_and_t2 P with ⟨hsubgrp_open, hInter_eq_one, hT2⟩
  let emb : P → (@nhds (PosetBoolGroup P) tG 1).RevInclusionPoset := fun p ↦
    Filter.RevInclusionPoset.ofMem (posetBoolSubgroup p : Set (PosetBoolGroup P))
      (hsubgrp_mem_nhds p)
  have hemb_iff : ∀ p q : P, emb p ≤ emb q ↔ p ≤ q := by
    intro p q
    refine ⟨fun hpq ↦ ?_, fun hpq f hf r hr ↦ hpq.trans (hf r hr)⟩
    have hmem : Multiplicative.ofAdd (Finsupp.single q (1 : ZMod 2)) ∈
        (posetBoolSubgroup p : Set (PosetBoolGroup P)) :=
      hpq (fun r hr ↦ by
        rw [toAdd_ofAdd, Finsupp.mem_support_iff, Finsupp.single_apply] at hr
        split_ifs at hr with hqr
        · subst hqr; exact le_rfl
        · exact absurd rfl hr)
    apply hmem q
    rw [toAdd_ofAdd, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    decide
  have hemb_cof : IsCofinal (Set.range emb) := by
    intro U
    rcases (posetBool_mem_nhds_iff P U.elem.1).mp U.elem.2 with ⟨p, hpU⟩
    exact ⟨emb p, Set.mem_range_self p, hpU⟩
  have hex_emb : ∀ U : (@nhds (PosetBoolGroup P) tG 1).RevInclusionPoset, ∃ p : P, U ≤ emb p := by
    intro U
    rcases hemb_cof U with ⟨_, ⟨p, rfl⟩, hpU⟩
    exact ⟨p, hpU⟩
  choose φ hφ using hex_emb
  refine ⟨PosetBoolGroup P, inferInstance, tG, hTopGrp, hT2,
    Set.range posetBoolSubgroup, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_one]
    ext q
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) (g.toAdd q)
  · rintro _ ⟨p, rfl⟩
    exact hsubgrp_open p
  · intro U hU
    rcases hemb_cof (Filter.RevInclusionPoset.ofMem U hU) with ⟨_, ⟨p, rfl⟩, hpU⟩
    exact ⟨posetBoolSubgroup p, Set.mem_range_self p, hpU⟩
  · refine ⟨⟨φ, ?_⟩,
      TukeyGe.of_monotone_isCofinal (fun p q h ↦ (hemb_iff p q).mpr h) hemb_cof⟩
    intro S hS p _
    rcases hS (Set.mem_univ (emb p)) with ⟨U, hUS, hpU⟩
    refine ⟨φ U, ?_⟩
    exact ⟨Set.mem_image_of_mem φ hUS, (hemb_iff p (φ U)).mp (hpU.trans (hφ U))⟩
  · have hopenInter : (⋂ U ∈ @TopologicalSpace.openNhds (PosetBoolGroup P) tG 1, U) = {1} := by
      apply le_antisymm
      · intro x hx
        rw [← hInter_eq_one, Set.mem_iInter]
        intro p
        exact Set.mem_iInter₂.mp hx _ ⟨hsubgrp_open p, (posetBoolSubgroup p).one_mem⟩
      · exact Set.subset_iInter₂ fun _ hU ↦ Set.singleton_subset_iff.mpr hU.2
    apply le_antisymm
    · rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA_unb, hA_mk⟩
      rw [← hA_mk]
      refine (csInf_le (@TopologicalSpace.bddBelow_pointPseudocharacter_set
        (PosetBoolGroup P) tG 1)
        ⟨(fun p : P ↦ (posetBoolSubgroup p : Set (PosetBoolGroup P))) '' A,
          ⟨?_, ?_⟩, rfl⟩).trans Cardinal.mk_image_le
      · rintro _ ⟨p, _, rfl⟩
        exact ⟨hsubgrp_open p, (posetBoolSubgroup p).one_mem⟩
      · rw [hopenInter]
        ext f
        simp only [Set.mem_iInter, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Set.mem_singleton_iff]
        refine ⟨fun hf ↦ ?_, fun h1 p _ ↦ h1 ▸ (posetBoolSubgroup p).one_mem⟩
        apply Multiplicative.toAdd.injective
        rw [toAdd_one]
        ext q
        by_contra hq0
        exact hA_unb ⟨q, fun p hpA ↦ hf p hpA q (Finsupp.mem_support_iff.mpr hq0)⟩
    · refine le_csInf (@TopologicalSpace.nonempty_pointPseudocharacter_set
        (PosetBoolGroup P) tG 1) ?_
      rintro _ ⟨𝒰, ⟨h𝒰_sub, h𝒰_eq⟩, rfl⟩
      by_contra! hlt
      have hp_ex : ∀ U : 𝒰, ∃ p : P, (posetBoolSubgroup p : Set (PosetBoolGroup P)) ⊆ U.1 := by
        intro U
        rcases hemb_cof (Filter.RevInclusionPoset.ofMem U.1
          ((h𝒰_sub U.2).1.mem_nhds (h𝒰_sub U.2).2)) with ⟨_, ⟨p, rfl⟩, hpU⟩
        exact ⟨p, hpU⟩
      choose p hpU using hp_ex
      rcases bddAbove_of_cardinal_lt_additivity (Cardinal.mk_range_le.trans_lt hlt) with ⟨q, hq⟩
      let y : PosetBoolGroup P := Multiplicative.ofAdd (Finsupp.single q (1 : ZMod 2))
      have hy_mem : y ∈ ⋂ U ∈ 𝒰, U := by
        refine Set.mem_iInter₂.mpr fun U hU ↦ ?_
        let uSub : 𝒰 := ⟨U, hU⟩
        refine hpU uSub fun r hr ↦ ?_
        rw [toAdd_ofAdd, Finsupp.mem_support_iff, Finsupp.single_apply] at hr
        split_ifs at hr with hqr
        · subst hqr; exact hq (Set.mem_range_self uSub)
        · exact absurd rfl hr
      rw [h𝒰_eq, hopenInter, Set.mem_singleton_iff] at hy_mem
      have h0 := congrArg (fun f : PosetBoolGroup P ↦ f.toAdd q) hy_mem
      simp [y] at h0

/-- For every nonempty directed preorder $P$, there exists a Hausdorff Boolean topological group
$G$ (`CommGroup G` with `∀ g : G, g * g = 1`) admitting an open subgroup base at the identity such
that $\mathcal{N}_1(G) =_T P$ and $\psi(G) = \mathrm{add}(P)$. -/
theorem exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter
    (P : Type u) [Preorder P] [Nonempty P] [IsDirectedOrder P] :
    ∃ (G : Type u) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (ℬ : Set (Subgroup G)),
      (∀ g : G, g * g = 1) ∧
      (∀ H ∈ ℬ, IsOpen (H : Set G)) ∧
      (∀ U ∈ nhds (1 : G), ∃ H ∈ ℬ, (H : Set G) ⊆ U) ∧
      TukeyEquiv (nhds (1 : G)).RevInclusionPoset P ∧
      TopologicalSpace.pointPseudocharacter (1 : G) = additivity P := by
  by_cases hcof1 : Order.cof P = 1
  · exact exists_boolean_group_of_cof_eq_one P hcof1
  · have : NoTopOrder P := Order.cof_ne_one_iff.mp hcof1
    exact exists_boolean_group_of_noTopOrder P

/-- For every regular cardinal $\kappa$ Tukey below $\omega^\omega$, there exists a Hausdorff
topological group $G$ admitting an $\omega^\omega$-base whose identity neighborhood filter is
Tukey equivalent to $\kappa$ and whose character equals $\kappa$. -/
theorem exists_group_nhds_tukeyEquiv_of_isRegular {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hκ_le : TukeyGe (ℕ → ℕ) κ.ord.ToType) :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G),
      HasPBase (ℕ → ℕ) G ∧
      TukeyEquiv (nhds (1 : G)).RevInclusionPoset κ.ord.ToType ∧
      TopologicalSpace.pointCharacter (1 : G) = κ := by
  have hne : Nonempty κ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact hκ.pos.ne'
  rcases exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter κ.ord.ToType with
    ⟨G, hG, tG, hTG, hT2, _, _, _, _, hTukey, _⟩
  let _ := hG; let _ := tG
  refine ⟨G, inferInstance, tG, hTG, hT2, hasPBase_iff_tukeyGe.mpr (hκ_le.trans hTukey.2),
    hTukey, ?_⟩
  rw [pointCharacter_one_eq_cof_nhds G, hTukey.cof_congr, Ordinal.cof_toType, hκ.cof_ord]

/-- There exists a Hausdorff topological group admitting an $\omega^\omega$-base whose identity
neighborhood filter is Tukey equivalent to the initial ordinal of $\mathfrak{b}$ and whose
character equals $\mathfrak{b}$. -/
theorem exists_omega_omega_base_group_character_eq_boundingNumber :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G),
      HasPBase (ℕ → ℕ) G ∧
      TukeyEquiv (nhds (1 : G)).RevInclusionPoset
        (Cardinal.lift.{u} boundingNumber).ord.ToType ∧
      TopologicalSpace.pointCharacter (1 : G) = Cardinal.lift.{u} boundingNumber := by
  have h1 : TukeyGe (ℕ → ℕ) ModFiniteNatSeq := tukeyGe_fun_nat_modFiniteNatSeq
  have h2 : TukeyGe ModFiniteNatSeq boundingNumber.ord.ToType :=
    boundingNumber_def ▸ tukeyGe_ord_toType_additivity ModFiniteNatSeq
  have htype : Ordinal.lift.{u, 0} (typeLT boundingNumber.ord.ToType) =
      Ordinal.lift.{0, u} (typeLT (Cardinal.lift.{u} boundingNumber).ord.ToType) := by
    rw [Ordinal.type_toType, Ordinal.type_toType, Cardinal.lift_ord, Ordinal.lift_uzero]
  rcases Ordinal.lift_type_eq.{0, u, 0}.mp htype with ⟨r⟩
  exact exists_group_nhds_tukeyEquiv_of_isRegular isRegular_boundingNumber.lift
    ((h1.trans h2).trans (OrderIso.ofRelIsoLT r).tukeyGe)

/-- The **character spectrum** $\mathrm{Sp}_\chi(P)$ of a preorder $P$ is the set of characters
$\chi(G)$ of non-metrizable Hausdorff topological groups $G$ admitting a $P$-base. -/
def CharacterSpectrum (P : Type u) [Preorder P] : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G)
    (_ : IsTopologicalGroup G) (_ : T2Space G),
    ¬ TopologicalSpace.MetrizableSpace G ∧ HasPBase P G ∧
      TopologicalSpace.pointCharacter (1 : G) = κ}

/-- Definitional unfolding of `CharacterSpectrum`. -/
lemma characterSpectrum_def (P : Type u) [Preorder P] :
    CharacterSpectrum P =
      {κ : Cardinal.{u} | ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G)
        (_ : IsTopologicalGroup G) (_ : T2Space G),
        ¬ TopologicalSpace.MetrizableSpace G ∧ HasPBase P G ∧
          TopologicalSpace.pointCharacter (1 : G) = κ} := by
  rfl

/-- Membership characterization for `CharacterSpectrum`. -/
@[simp]
theorem mem_characterSpectrum_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    κ ∈ CharacterSpectrum P ↔
      ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G)
        (_ : IsTopologicalGroup G) (_ : T2Space G),
        ¬ TopologicalSpace.MetrizableSpace G ∧ HasPBase P G ∧
          TopologicalSpace.pointCharacter (1 : G) = κ := by
  rfl

private lemma not_metrizableSpace_iff_aleph0_lt_pointCharacter {G : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] :
    ¬ TopologicalSpace.MetrizableSpace G ↔ ℵ₀ < TopologicalSpace.pointCharacter (1 : G) := by
  have hbk : TopologicalSpace.MetrizableSpace G ↔ (nhds (1 : G)).IsCountablyGenerated :=
    (TopologicalGroup.birkhoff_kakutani_tfae G).out 3 2
  have hcg : (nhds (1 : G)).IsCountablyGenerated ↔
      TopologicalSpace.pointCharacter (1 : G) ≤ ℵ₀ := by
    rw [pointCharacter_one_eq_cof_nhds G]
    refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
    · rcases Filter.isCountablyGenerated_iff_exists_antitone_basis.mp h with ⟨B, hB⟩
      have hcof : IsCofinal
          (Set.range fun n : ℕ ↦ Filter.RevInclusionPoset.ofMem (B n) (hB.mem n)) := fun U ↦
        let ⟨n, _, hnU⟩ := hB.toHasBasis.mem_iff.mp U.elem.2
        ⟨Filter.RevInclusionPoset.ofMem (B n) (hB.mem n), ⟨n, rfl⟩, hnU⟩
      exact (Order.cof_le hcof).trans
        (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _))
    · rcases Order.exists_cof_eq (nhds (1 : G)).RevInclusionPoset with ⟨C, hC_cof, hC_mk⟩
      have : Countable C :=
        (Cardinal.le_aleph0_iff_set_countable.mp (hC_mk.trans_le hle)).to_subtype
      exact (Filter.HasBasis.mk (ι := C) (p := fun _ ↦ True) (s := fun c ↦ c.1.elem.1) fun U ↦
        ⟨fun hU ↦ let ⟨c, hcC, hleU⟩ := hC_cof (Filter.RevInclusionPoset.ofMem U hU)
          ⟨⟨c, hcC⟩, trivial, hleU⟩,
         fun ⟨c, _, hcU⟩ ↦ Filter.mem_of_superset c.1.elem.2 hcU⟩).isCountablyGenerated
  rw [hbk, hcg, not_le]

/-- For every preorder $P$, the character spectrum $\mathrm{Sp}_\chi(P)$ is contained in the
closed cardinal interval $[\mathfrak{fi}(P), \mathrm{cof}(P)]$. -/
theorem characterSpectrum_subset_Icc (P : Type u) [Preorder P] :
    CharacterSpectrum P ⊆ Set.Icc (finenessIndex P) (Order.cof P) := by
  rintro κ hκ
  rcases mem_characterSpectrum_iff.mp hκ with ⟨G, hG, tG, hTG, hT2, hnotMetr, hPBase, rfl⟩
  let _ := hG; let _ := tG
  have hgt : ℵ₀ < TopologicalSpace.pointCharacter (1 : G) :=
    not_metrizableSpace_iff_aleph0_lt_pointCharacter.mp hnotMetr
  rcases character_bounds_of_hasPBase hPBase with h1 | hω | ⟨hle1, hle2⟩
  · exact absurd h1 (Cardinal.one_lt_aleph0.trans hgt).ne'
  · exact absurd hω hgt.ne'
  · exact Set.mem_Icc.mpr (by simpa only [Cardinal.lift_id] using And.intro hle1 hle2)

/-- A cardinal $\kappa$ belongs to $\mathrm{Sp}_\chi(P)$ for a preorder $P$ if and only if
$\kappa$ is uncountable and $\kappa = \mathrm{cof}(Q)$ for some nonempty directed preorder $Q$
Tukey below $P$. -/
theorem mem_characterSpectrum_iff_exists_tukeyLe {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    κ ∈ CharacterSpectrum P ↔
      ℵ₀ < κ ∧ ∃ (Q : Type u) (_ : Preorder Q) (_ : Nonempty Q) (_ : IsDirectedOrder Q),
        TukeyGe P Q ∧ Order.cof Q = κ := by
  rw [mem_characterSpectrum_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, tG, hTG, hT2, hnotMetr, hPBase, rfl⟩
    let _ := hG; let _ := tG
    exact ⟨not_metrizableSpace_iff_aleph0_lt_pointCharacter.mp hnotMetr,
      (nhds (1 : G)).RevInclusionPoset, inferInstance, inferInstance, inferInstance,
      hasPBase_iff_tukeyGe.mp hPBase, (pointCharacter_one_eq_cof_nhds G).symm⟩
  · rintro ⟨hκ_gt, Q, hQ_pre, hQ_ne, hQ_dir, hPQ, hcofQ⟩
    let _ := hQ_pre
    rcases exists_boolean_group_nhds_tukeyEquiv_and_pseudocharacter Q with
      ⟨G, hG, tG, hTG, hT2, _, _, _, _, hTukey, _⟩
    let _ := hG; let _ := tG
    have hχ : TopologicalSpace.pointCharacter (1 : G) = κ :=
      (pointCharacter_one_eq_cof_nhds G).trans (hTukey.cof_congr.trans hcofQ)
    exact ⟨G, inferInstance, tG, hTG, hT2,
      not_metrizableSpace_iff_aleph0_lt_pointCharacter.mpr (hχ.symm ▸ hκ_gt),
      hasPBase_iff_tukeyGe.mpr (hPQ.trans hTukey.2), hχ⟩

/-- Every cardinal $\kappa \in \mathrm{Sp}_\chi(P)$ is uncountable and satisfies both
$P \ge_T \kappa.\mathrm{ord}.\mathrm{ToType}$ and
$P \ge_T \kappa.\mathrm{ord}.\mathrm{cof}.\mathrm{ord}.\mathrm{ToType}$. -/
theorem tukeyGe_cof_of_mem_characterSpectrum {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : κ ∈ CharacterSpectrum P) :
    ℵ₀ < κ ∧ TukeyGe P κ.ord.ToType ∧ TukeyGe P κ.ord.cof.ord.ToType := by
  rcases mem_characterSpectrum_iff.mp h with ⟨G, hG, tG, hTG, hT2, hnotMetr, hPBase, rfl⟩
  let _ := hG; let _ := tG
  have hPκ : TukeyGe P (TopologicalSpace.pointCharacter (1 : G)).ord.ToType := by
    rw [pointCharacter_one_eq_cof_nhds G]
    exact (hasPBase_iff_tukeyGe.mp hPBase).trans
      (tukeyGe_ord_toType_cof (nhds (1 : G)).RevInclusionPoset)
  exact ⟨not_metrizableSpace_iff_aleph0_lt_pointCharacter.mp hnotMetr, hPκ,
    hPκ.trans (tukeyEquiv_ord_toType_cof_ord _).1⟩

/-- For a regular cardinal $\kappa$ and a preorder $P$, $\kappa \in \mathrm{Sp}_\chi(P)$ holds if
and only if $\kappa$ is uncountable and $P \ge_T \kappa.\mathrm{ord}.\mathrm{ToType}$. -/
theorem mem_characterSpectrum_iff_tukeyLe_of_isRegular {P : Type u} [Preorder P]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    κ ∈ CharacterSpectrum P ↔ ℵ₀ < κ ∧ TukeyGe P κ.ord.ToType := by
  refine ⟨fun h ↦ ⟨(tukeyGe_cof_of_mem_characterSpectrum h).1,
      (tukeyGe_cof_of_mem_characterSpectrum h).2.1⟩, fun ⟨hκ_gt, hPκ⟩ ↦ ?_⟩
  have hne : Nonempty κ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]; exact hκ.pos.ne'
  exact mem_characterSpectrum_iff_exists_tukeyLe.mpr
    ⟨hκ_gt, κ.ord.ToType, inferInstance, hne, inferInstance, hPκ,
      (Ordinal.cof_toType κ.ord).trans hκ.cof_ord⟩

/-- Equivalent formulation for a regular cardinal $\kappa$: $\kappa \in \mathrm{Sp}_\chi(P)$ holds
if and only if $\kappa$ is uncountable and
$P \ge_T \kappa.\mathrm{ord}.\mathrm{cof}.\mathrm{ord}.\mathrm{ToType}$. -/
theorem mem_characterSpectrum_iff_tukeyLe_cof_of_isRegular {P : Type u} [Preorder P]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    κ ∈ CharacterSpectrum P ↔ ℵ₀ < κ ∧ TukeyGe P κ.ord.cof.ord.ToType := by
  rw [mem_characterSpectrum_iff_tukeyLe_of_isRegular hκ, hκ.cof_ord]

/-- Sharpness witness showing that regularity of $\kappa$ cannot be dropped from the converse of
`tukeyGe_cof_of_mem_characterSpectrum`: for
$P = \mathrm{Finset}\ (\aleph_1.\mathrm{ord}.\mathrm{ToType})$ and $\kappa = \aleph_\omega$,
$P$ is directed of uncountable cofinality $\aleph_1$, $\kappa > \aleph_0$, and both
$P \ge_T \kappa.\mathrm{ord}.\mathrm{cof}.\mathrm{ord}.\mathrm{ToType}$ and
$P \ge_T \kappa.\mathrm{ord}.\mathrm{ToType}$ hold, yet $\kappa \notin \mathrm{Sp}_\chi(P)$. -/
theorem characterSpectrum_singular_counterexample :
    let P := Finset (ℵ₁ : Cardinal.{u}).ord.ToType
    let κ := Cardinal.aleph (ω : Ordinal.{u})
    IsDirectedOrder P ∧ ℵ₀ < Order.cof P ∧ ℵ₀ < κ ∧
      TukeyGe P κ.ord.cof.ord.ToType ∧ TukeyGe P κ.ord.ToType ∧
      κ ∉ CharacterSpectrum P := by
  intro P κ
  have hinf : Infinite (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]; exact Cardinal.aleph0_lt_aleph_one.le
  have hcofP : Order.cof P = ℵ₁ :=
    (cof_finset_of_infinite _).trans (Cardinal.mk_ord_toType _)
  have hcofP_gt : ℵ₀ < Order.cof P := by rw [hcofP]; exact Cardinal.aleph0_lt_aleph_one
  have hκ_gt : ℵ₀ < κ := by
    rw [← Cardinal.aleph_zero, Cardinal.aleph_lt_aleph]; exact Ordinal.omega0_pos
  have hcof_κ : κ.ord.cof = ℵ₀ := by
    rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  have hnoTop : NoTopOrder P :=
    Order.cof_ne_one_iff.mp (Cardinal.one_lt_aleph0.trans hcofP_gt).ne'
  have haddP : additivity P = ℵ₀ := by
    apply le_antisymm _ (aleph0_le_additivity_of_noTopOrder P)
    let e := Infinite.natEmbedding (ℵ₁ : Cardinal.{u}).ord.ToType
    let A : Set P := Set.range fun n : ℕ ↦ ({e n} : P)
    have hA_unb : ¬ BddAbove A := fun ⟨F, hF⟩ ↦
      (Set.infinite_range_of_injective e.injective) (F.finite_toSet.subset (by
        rintro _ ⟨n, rfl⟩; exact Finset.singleton_subset_iff.mp (hF ⟨n, rfl⟩)))
    have hleA : additivity P ≤ #A :=
      not_lt.mp fun hlt ↦ hA_unb (bddAbove_of_cardinal_lt_additivity hlt)
    exact hleA.trans (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _))
  have hge_cof : TukeyGe P κ.ord.cof.ord.ToType := by
    have h := tukeyGe_ord_toType_additivity P; rwa [haddP, ← hcof_κ] at h
  refine ⟨inferInstance, hcofP_gt, hκ_gt, hge_cof,
    hge_cof.trans (tukeyEquiv_ord_toType_cof_ord κ).2, fun hmem ↦ ?_⟩
  have hle : κ ≤ Order.cof P := (characterSpectrum_subset_Icc P hmem).2
  rw [hcofP] at hle
  exact (Cardinal.aleph_lt_aleph.mpr Ordinal.one_lt_omega0).not_ge hle

/-- For a preorder $P$ of uncountable cofinality, the fineness index $\mathfrak{fi}(P)$ belongs to
the character spectrum $\mathrm{Sp}_\chi(P)$ if and only if
$P \ge_T (\mathfrak{fi}(P)).\mathrm{ord}.\mathrm{ToType}$. -/
theorem finenessIndex_mem_characterSpectrum_iff {P : Type u} [Preorder P]
    (hcof : ℵ₀ < Order.cof P) :
    finenessIndex P ∈ CharacterSpectrum P ↔ TukeyGe P (finenessIndex P).ord.ToType := by
  rw [mem_characterSpectrum_iff_tukeyLe_of_isRegular (isRegular_finenessIndex hcof),
    and_iff_right (aleph0_lt_finenessIndex_of_aleph0_lt_cof hcof)]

end PBase

end Papers.arxiv_2605_25445
