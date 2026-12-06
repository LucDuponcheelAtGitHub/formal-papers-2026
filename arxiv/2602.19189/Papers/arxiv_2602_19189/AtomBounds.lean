module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.Algorithms

/-!
# Leimer's Atom Output Size Bounds

This module formalizes Leimer's classical atom output size bounds
(`|{A | IsAtom G A}| ≤ |V|` and `∑ A, |A| ≤ |V| + |E|`) and their corollaries for the Recursive
Decomposition Algorithm (Algorithm 2, RDA) from Section 3 (lines 338–343) of
Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
graphs* (`arXiv:2602.19189v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_19189.nonCliqueEdges`, `Papers.arxiv_2602_19189.nonCliqueEdges_def`
- `Papers.arxiv_2602_19189.card_atoms_induce_le`,
  `Papers.arxiv_2602_19189.sum_ncard_atoms_induce_le`
- `Papers.arxiv_2602_19189.card_atoms_le`, `Papers.arxiv_2602_19189.sum_atom_ncard_le`
- `Papers.arxiv_2602_19189.card_rdaAtoms_le`, `Papers.arxiv_2602_19189.sum_rdaAtoms_ncard_le`

## Source correspondence

- `main.tex`, Section 3 (lines 338–343):
  Leimer's atom count and total atom-size bounds applied to RDA output.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

/-! ### Leimer's Atom Output Size Bounds -/

section LeimerAtomBounds

variable {V : Type*} {G : SimpleGraph V}

/-- The set of edges of `G` inside `U` that have at least one endpoint outside `K`. -/
@[nolint defsWithUnderscore]
def nonCliqueEdges (G : SimpleGraph V) (U K : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | (∀ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∈ U \ K}

lemma nonCliqueEdges_def (G : SimpleGraph V) (U K : Set V) :
    nonCliqueEdges G U K = {e ∈ G.edgeSet | (∀ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∈ U \ K} := by rfl

private lemma prime_subset_of_sep [Finite V] {U : Set V} {X₀ Y₀ S₀ : Set U}
    (hcov : ∀ w : U, w ∈ X₀ ∨ w ∈ Y₀ ∨ w ∈ S₀) (hS₀cl : (G.induce U).IsClique S₀)
    (hanti : (G.induce U).IsAntiCompleteBetween X₀ Y₀)
    (hXS : Disjoint X₀ S₀) (hYS : Disjoint Y₀ S₀) (hXY : Disjoint X₀ Y₀)
    {B : Set V} (hBU : B ⊆ U) (hB : IsPrimeSubgraph G B) :
    B ⊆ Subtype.val '' (X₀ ∪ S₀) ∨ B ⊆ Subtype.val '' (Y₀ ∪ S₀) := by
  by_contra hnot; push Not at hnot; obtain ⟨hnotX, hnotY⟩ := hnot
  rw [Set.not_subset] at hnotX hnotY
  obtain ⟨y, hyB, hy_notX⟩ := hnotX; obtain ⟨x, hxB, hx_notY⟩ := hnotY
  have hyY₀ : (⟨y, hBU hyB⟩ : U) ∈ Y₀ := by
    rcases hcov ⟨y, hBU hyB⟩ with h | h | h
    · exact (hy_notX ⟨_, Or.inl h, rfl⟩).elim
    · exact h
    · exact (hy_notX ⟨_, Or.inr h, rfl⟩).elim
  have hxX₀ : (⟨x, hBU hxB⟩ : U) ∈ X₀ := by
    rcases hcov ⟨x, hBU hxB⟩ with h | h | h
    · exact h
    · exact (hx_notY ⟨_, Or.inl h, rfl⟩).elim
    · exact (hx_notY ⟨_, Or.inr h, rfl⟩).elim
  have hsep : (G.induce U).IsVertexSep ⟨x, hBU hxB⟩ ⟨y, hBU hyB⟩ S₀ := by
    refine SimpleGraph.isVertexSep_iff.mpr
      ⟨Set.disjoint_left.mp hXS hxX₀, Set.disjoint_left.mp hYS hyY₀, fun p ↦ ?_⟩
    by_contra! hp
    have hanti' : (G.induce U).IsAntiCompleteBetween X₀ (S₀ᶜ \ X₀) := fun a ha b hb hadj ↦ by
      rcases hcov b with hbX | hbY | hbS
      · exact hb.2 hbX
      · exact hanti ha hbY hadj
      · exact hb.1 hbS
    exact Set.disjoint_left.mp hXY (walk_mem_of_isAntiCompleteBetween hanti' p hxX₀ hp) hyY₀
  exact hB.not_isVertexSep_induce_of_isClique hBU hS₀cl hxB hyB hsep

private lemma not_isAtom_of_subset_fullComponent_sep [Finite V] {U : Set V} {X₀ S₀ M₀ : Set U}
    (hM₀X : M₀ ⊆ X₀) (hM₀ : (G.induce U).IsFullComponentOf S₀ M₀)
    (hS₀cl : (G.induce U).IsClique S₀) (hXS : Disjoint X₀ S₀)
    {K : Set V} (hKS : K ⊆ Subtype.val '' S₀) :
    ¬ IsAtom (G.induce (Subtype.val '' (X₀ ∪ S₀))) (Subtype.val ⁻¹' K) := by
  intro hKatom; let U₁ : Set V := Subtype.val '' (X₀ ∪ S₀)
  have hKcl : (G.induce U₁).IsClique (Subtype.val ⁻¹' K) := by
    intro a ha b hb hab; obtain ⟨a', ha'S, ha'eq⟩ := hKS ha; obtain ⟨b', hb'S, hb'eq⟩ := hKS hb
    have hne : a' ≠ b' := fun h ↦
      hab (Subtype.ext (ha'eq.symm.trans ((congrArg Subtype.val h).trans hb'eq)))
    change G.Adj a.1 b.1; rw [← ha'eq, ← hb'eq]; exact hS₀cl ha'S hb'S hne
  let M' : Set U₁ := Subtype.val ⁻¹' (Subtype.val '' M₀)
  have hM'Kc : M' ⊆ (Subtype.val ⁻¹' K)ᶜ := by
    intro z ⟨m, hmM, hmz⟩ hzK; obtain ⟨s, hsS, hsz⟩ := hKS hzK
    exact Set.disjoint_left.mp hXS (hM₀X hmM) ((Subtype.ext (hmz.trans hsz.symm) : m = s) ▸ hsS)
  obtain ⟨m₀, hm₀⟩ := hM₀.nonempty
  have hm₀U₁ : m₀.1 ∈ U₁ := ⟨m₀, Or.inl (hM₀X hm₀), rfl⟩
  have hM'ne : M'.Nonempty := ⟨⟨m₀.1, hm₀U₁⟩, ⟨m₀, hm₀, rfl⟩⟩
  have hM'conn : ((G.induce U₁).induce M').Connected := by
    let g : (G.induce U).induce M₀ →g (G.induce U₁).induce M' :=
      { toFun := fun x ↦ ⟨⟨x.1.1, ⟨x.1, Or.inl (hM₀X x.2), rfl⟩⟩, ⟨x.1, x.2, rfl⟩⟩
        map_rel' := fun h ↦ h }
    rw [connected_iff]; refine ⟨fun a b ↦ ?_, ⟨⟨⟨m₀.1, hm₀U₁⟩, ⟨m₀, hm₀, rfl⟩⟩⟩⟩
    obtain ⟨ma, hma, haeq⟩ := a.2; obtain ⟨mb, hmb, hbeq⟩ := b.2
    have hreach := (hM₀.2.1.preconnected ⟨ma, hma⟩ ⟨mb, hmb⟩).map g
    have ha_eq : g ⟨ma, hma⟩ = a := Subtype.ext (Subtype.ext haeq)
    have hb_eq : g ⟨mb, hmb⟩ = b := Subtype.ext (Subtype.ext hbeq)
    rwa [ha_eq, hb_eq] at hreach
  have hK_ext : Subtype.val ⁻¹' K ⊆ (G.induce U₁).externalNeighborSet M' := by
    intro z hzK; obtain ⟨s, hsS, hsz⟩ := hKS hzK; obtain ⟨_, m, hmM, hadj⟩ := hM₀.2.2.2 hsS
    refine ⟨fun hzM ↦ hM'Kc hzM hzK, ⟨m.1, ⟨m, Or.inl (hM₀X hmM), rfl⟩⟩, ⟨m, hmM, rfl⟩, ?_⟩
    change G.Adj m.1 z.1; rw [← hsz]; exact hadj
  exact hKatom.not_subset_externalNeighborSet_of_isClique hKcl hM'Kc hM'ne hM'conn hK_ext

private lemma prime_clique_ncard_le_nonCliqueEdges [Finite V] {U K : Set V}
    (hU : IsPrimeSubgraph G U) (hK : G.IsClique K) (hKU : K ⊆ U) (hne : (U \ K).Nonempty) :
    K.ncard ≤ (nonCliqueEdges G U K).ncard := by
  classical
  obtain ⟨w₀, hw₀U, hw₀K⟩ := hne
  have hex : ∀ v ∈ K, ∃ u ∈ U \ K, G.Adj v u := by
    intro v hvK; by_contra hno; push Not at hno
    let S₀ : Set U := Subtype.val ⁻¹' (K \ {v})
    have hS₀cl : (G.induce U).IsClique S₀ := fun a ha b hb hab ↦
      hK ha.1 hb.1 (Subtype.coe_ne_coe.mpr hab)
    have hsep : (G.induce U).IsVertexSep ⟨v, hKU hvK⟩ ⟨w₀, hw₀U⟩ S₀ := by
      refine SimpleGraph.isVertexSep_iff.mpr ⟨fun h ↦ h.2 rfl, fun h ↦ hw₀K h.1, fun p ↦ ?_⟩
      cases p with
      | nil => exact (hw₀K hvK).elim
      | @cons _ z _ hadj _ =>
        refine ⟨z, by simp, ?_, Subtype.coe_ne_coe.mpr hadj.ne'⟩
        by_contra hzK; exact hno z.1 ⟨z.2, hzK⟩ hadj
    exact hU.not_isVertexSep_induce_of_isClique Set.Subset.rfl hS₀cl (hKU hvK) hw₀U hsep
  let f : K → Sym2 V := fun v ↦ s(v.1, (hex v.1 v.2).choose)
  have hf_inj : Function.Injective f := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h1, _⟩
    · rfl
    · exact ((hex v₂ hv₂).choose_spec.1.2 (h1 ▸ hv₁)).elim
  have hf_sub : Set.range f ⊆ nonCliqueEdges G U K := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩; have hspec := (hex v hv).choose_spec
    refine ⟨hspec.2, fun z hz ↦ ?_, (hex v hv).choose, by simp [f], hspec.1⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact hKU hv; exact hspec.1.1]
  calc
    K.ncard = Nat.card K := (Nat.card_coe_set_eq K).symm
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective hf_inj).symm
    _ ≤ (nonCliqueEdges G U K).ncard := Set.ncard_le_ncard hf_sub (Set.toFinite _)

private lemma combine_atom_bounds [Finite V] {S S₁ S₂ : Set (Set V)}
    {V₀ V₁ V₂ : Set V} {E₀ E₁ E₂ : Set (Sym2 V)}
    (hS : S ⊆ S₁ ∪ S₂) (hVdisj : Disjoint V₁ V₂) (hVun : V₁ ∪ V₂ = V₀)
    (hEdisj : Disjoint E₁ E₂) (hEsub : E₁ ∪ E₂ ⊆ E₀)
    (h₁ : S₁.ncard ≤ V₁.ncard ∧
      ∑ A ∈ (Set.toFinite S₁).toFinset, A.ncard ≤ V₁.ncard + E₁.ncard)
    (h₂ : S₂.ncard ≤ V₂.ncard ∧
      ∑ A ∈ (Set.toFinite S₂).toFinset, A.ncard ≤ V₂.ncard + E₂.ncard) :
    S.ncard ≤ V₀.ncard ∧
      ∑ A ∈ (Set.toFinite S).toFinset, A.ncard ≤ V₀.ncard + E₀.ncard := by
  classical
  have hVcard : V₁.ncard + V₂.ncard = V₀.ncard := by
    rw [← hVun, Set.ncard_union_eq hVdisj (Set.toFinite _) (Set.toFinite _)]
  have hEcard : E₁.ncard + E₂.ncard ≤ E₀.ncard := by
    rw [← Set.ncard_union_eq hEdisj (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hEsub (Set.toFinite _)
  refine ⟨?_, ?_⟩
  · have hSc := (Set.ncard_le_ncard hS (Set.toFinite _)).trans (Set.ncard_union_le S₁ S₂)
    omega
  · have hsub_fin : (Set.toFinite S).toFinset ⊆
        (Set.toFinite S₁).toFinset ∪ (Set.toFinite S₂).toFinset := fun A hA ↦ by
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hS ((Set.Finite.mem_toFinset _).mp hA)
    have hsum₁ := Finset.sum_le_sum_of_subset (f := Set.ncard) hsub_fin
    have hsum₂ := Finset.sum_union_inter (s₁ := (Set.toFinite S₁).toFinset)
      (s₂ := (Set.toFinite S₂).toFinset) (f := Set.ncard)
    omega

private lemma atoms_induce_bounds_aux [Finite V] :
    ∀ (n : ℕ) {U K : Set V}, U.ncard ≤ n → G.IsClique K → K ⊆ U →
      ¬ IsAtom (G.induce U) (Subtype.val ⁻¹' K) →
      ({A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}.ncard ≤ (U \ K).ncard) ∧
      (∑ A ∈ (Set.toFinite
          {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}).toFinset, A.ncard ≤
        (U \ K).ncard + (nonCliqueEdges G U K).ncard) := by
  classical
  intro n; induction n with
  | zero =>
    intro U K hU0 _ _ _
    have hUemp : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp (Nat.le_zero.mp hU0)
    have hAemp : {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)} = ∅ := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hA; obtain ⟨⟨x, hx⟩, -⟩ := hA.nonempty; exact (hUemp ▸ hx).elim
    simp [hAemp]
  | succ n ih =>
    intro U K hUn hKcl hKU hKnot
    by_cases hUne : U.Nonempty
    · by_cases hconn : (G.induce U).Connected
      · by_cases hsep : HasCliqueMinimalSeparatorIn G U
        · obtain ⟨S₀, hS₀⟩ := hasCliqueMinimalSeparatorIn_iff.mp hsep
          obtain ⟨A₀, B₀, hdec⟩ := hS₀.exists_isCliqueSepDecomp
          have hstep : ∀ (X₀ Y₀ : Set U),
              (∀ w : U, w ∈ X₀ ∨ w ∈ Y₀ ∨ w ∈ S₀) →
              (G.induce U).IsAntiCompleteBetween X₀ Y₀ →
              Disjoint X₀ S₀ → Disjoint Y₀ S₀ → Disjoint X₀ Y₀ →
              (∃ M₁ ⊆ X₀, (G.induce U).IsFullComponentOf S₀ M₁) →
              (∃ M₂ ⊆ Y₀, (G.induce U).IsFullComponentOf S₀ M₂) →
              K ⊆ Subtype.val '' (X₀ ∪ S₀) →
              ({A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}.ncard ≤
                (U \ K).ncard) ∧
              (∑ A ∈ (Set.toFinite
                  {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}).toFinset,
                  A.ncard ≤
                (U \ K).ncard + (nonCliqueEdges G U K).ncard) := by
            intro X₀ Y₀ hcov hanti hXS hYS hXY ⟨M₁, hM₁X, hM₁⟩ ⟨M₂, hM₂Y, hM₂⟩ hKU₁
            let U₁ : Set V := Subtype.val '' (X₀ ∪ S₀)
            let U₂ : Set V := Subtype.val '' (Y₀ ∪ S₀)
            let S : Set V := Subtype.val '' S₀
            have hU₁U : U₁ ⊆ U := by rintro _ ⟨w, -, rfl⟩; exact w.2
            have hU₂U : U₂ ⊆ U := by rintro _ ⟨w, -, rfl⟩; exact w.2
            have hSU₂ : S ⊆ U₂ := Set.image_mono Set.subset_union_right
            have hScl : G.IsClique S := by
              rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
              exact hdec.isClique ha hb (Subtype.coe_ne_coe.mp hne)
            have hU₁lt : U₁.ncard < U.ncard := by
              obtain ⟨m₂, hm₂⟩ := hM₂.nonempty
              refine Set.ncard_lt_ncard ⟨hU₁U, fun hsub ↦ ?_⟩ (Set.toFinite U)
              obtain ⟨w, hw, hwm⟩ := hsub m₂.2
              exact (Subtype.ext hwm ▸ hw).elim (fun h ↦ Set.disjoint_left.mp hXY h (hM₂Y hm₂))
                (fun h ↦ Set.disjoint_left.mp hYS (hM₂Y hm₂) h)
            have hU₂lt : U₂.ncard < U.ncard := by
              obtain ⟨m₁, hm₁⟩ := hM₁.nonempty
              refine Set.ncard_lt_ncard ⟨hU₂U, fun hsub ↦ ?_⟩ (Set.toFinite U)
              obtain ⟨w, hw, hwm⟩ := hsub m₁.2
              exact (Subtype.ext hwm ▸ hw).elim (fun h ↦ Set.disjoint_left.mp hXY (hM₁X hm₁) h)
                (fun h ↦ Set.disjoint_left.mp hXS (hM₁X hm₁) h)
            have hSnot₂ : ¬ IsAtom (G.induce U₂) (Subtype.val ⁻¹' S) :=
              not_isAtom_of_subset_fullComponent_sep hM₂Y hM₂ hdec.isClique hYS Set.Subset.rfl
            have hKnot₁ : ¬ IsAtom (G.induce U₁) (Subtype.val ⁻¹' K) := by
              by_cases hKS : K ⊆ S
              · exact not_isAtom_of_subset_fullComponent_sep hM₁X hM₁ hdec.isClique hXS hKS
              · intro hKatom₁; rw [Set.not_subset] at hKS; obtain ⟨k₀, hk₀K, hk₀S⟩ := hKS
                have hk₀X₀ : (⟨k₀, hKU hk₀K⟩ : U) ∈ X₀ := by
                  obtain ⟨w, hw, hwk⟩ := hKU₁ hk₀K
                  have hweq : w = ⟨k₀, hKU hk₀K⟩ := Subtype.ext hwk
                  rw [hweq] at hw
                  exact hw.resolve_right fun hS ↦ hk₀S ⟨_, hS, rfl⟩
                apply hKnot; rw [isAtom_induce_preimage_iff hKU]
                rw [isAtom_induce_preimage_iff hKU₁] at hKatom₁
                refine ⟨hKatom₁.1, fun B' hB'U hB' hKB' ↦ hKatom₁.2 B' ?_ hB' hKB'⟩
                rcases prime_subset_of_sep hcov hdec.isClique hanti hXS hYS hXY hB'U hB'
                  with hsub₁ | hsub₂
                · exact hsub₁
                · exfalso; obtain ⟨w, hw, hwk⟩ := hsub₂ (hKB' hk₀K)
                  have hweq : w = ⟨k₀, hKU hk₀K⟩ := Subtype.ext hwk
                  rw [hweq] at hw
                  exact hw.elim (fun h ↦ Set.disjoint_left.mp hXY hk₀X₀ h)
                    (fun h ↦ Set.disjoint_left.mp hXS hk₀X₀ h)
            have hAsub :
                {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)} ⊆
                  {A : Set V | A ⊆ U₁ ∧ IsAtom (G.induce U₁) (Subtype.val ⁻¹' A)} ∪
                    {A : Set V | A ⊆ U₂ ∧ IsAtom (G.induce U₂) (Subtype.val ⁻¹' A)} := by
              rintro A ⟨hAU, hA⟩
              have hAprime : IsPrimeSubgraph G A := (isAtom_induce_preimage_iff hAU).mp hA |>.1
              rcases prime_subset_of_sep hcov hdec.isClique hanti hXS hYS hXY hAU hAprime
                with hAU₁ | hAU₂
              · exact Or.inl ⟨hAU₁, (isAtom_induce_preimage_iff hAU₁).mpr ⟨hAprime,
                  fun B' hB'U₁ hB' hAB' ↦
                    ((isAtom_induce_preimage_iff hAU).mp hA).2 B' (hB'U₁.trans hU₁U) hB' hAB'⟩⟩
              · exact Or.inr ⟨hAU₂, (isAtom_induce_preimage_iff hAU₂).mpr ⟨hAprime,
                  fun B' hB'U₂ hB' hAB' ↦
                    ((isAtom_induce_preimage_iff hAU).mp hA).2 B' (hB'U₂.trans hU₂U) hB' hAB'⟩⟩
            have hU₂S_eq : U₂ \ S = Subtype.val '' Y₀ := by
              ext z; refine ⟨fun ⟨⟨w, hw, hzw⟩, hzS⟩ ↦ ⟨w, hw.resolve_right fun h ↦
                hzS ⟨w, h, hzw⟩, hzw⟩, fun ⟨w, hwY, hzw⟩ ↦ ⟨⟨w, Or.inl hwY, hzw⟩,
                fun ⟨s, hsS, hsw⟩ ↦ Set.disjoint_left.mp hYS hwY
                  (Subtype.ext (hsw.trans hzw.symm) ▸ hsS)⟩⟩
            have hdisj_V : Disjoint (U₁ \ K) (U₂ \ S) := by
              rw [hU₂S_eq, Set.disjoint_left]
              rintro _ ⟨⟨w, hw, rfl⟩, -⟩ ⟨y, hyY, hyw⟩
              exact (Subtype.ext hyw.symm ▸ hw).elim (fun h ↦ Set.disjoint_left.mp hXY h hyY)
                (fun h ↦ Set.disjoint_left.mp hYS hyY h)
            have hunion_V : (U₁ \ K) ∪ (U₂ \ S) = U \ K := by
              rw [hU₂S_eq]; ext z; refine ⟨?_, fun ⟨hzU, hzK⟩ ↦ ?_⟩
              · rintro (⟨hzU₁, hzK⟩ | ⟨y, hyY, rfl⟩)
                · exact ⟨hU₁U hzU₁, hzK⟩
                · refine ⟨y.2, fun hyK ↦ ?_⟩; obtain ⟨w, hw, hwy⟩ := hKU₁ hyK
                  exact (Subtype.ext hwy ▸ hw).elim (fun h ↦ Set.disjoint_left.mp hXY h hyY)
                    (fun h ↦ Set.disjoint_left.mp hYS hyY h)
              · rcases hcov ⟨z, hzU⟩ with h | h | h
                · exact Or.inl ⟨⟨_, Or.inl h, rfl⟩, hzK⟩
                · exact Or.inr ⟨_, h, rfl⟩
                · exact Or.inl ⟨⟨_, Or.inr h, rfl⟩, hzK⟩
            have hEsub : nonCliqueEdges G U₁ K ∪ nonCliqueEdges G U₂ S ⊆ nonCliqueEdges G U K := by
              rintro e (⟨he, hall, v, hv, hv₁, hvK⟩ | ⟨he, hall, v, hv, hv₂⟩)
              · exact ⟨he, fun x hx ↦ hU₁U (hall x hx), v, hv, hU₁U hv₁, hvK⟩
              · refine ⟨he, fun x hx ↦ hU₂U (hall x hx), v, hv, ?_⟩
                rw [← hunion_V]; exact Or.inr hv₂
            have hEdisj : Disjoint (nonCliqueEdges G U₁ K) (nonCliqueEdges G U₂ S) := by
              rw [Set.disjoint_left]
              rintro e ⟨_, hall₁, -⟩ ⟨_, _, v, hv, hv₂⟩
              rw [hU₂S_eq] at hv₂; obtain ⟨y, hyY, rfl⟩ := hv₂
              obtain ⟨w, hw, hwy⟩ := hall₁ y.1 hv
              exact (Subtype.ext hwy ▸ hw).elim (fun h ↦ Set.disjoint_left.mp hXY h hyY)
                (fun h ↦ Set.disjoint_left.mp hYS hyY h)
            exact combine_atom_bounds hAsub hdisj_V hunion_V hEdisj hEsub
              (ih (by omega : U₁.ncard ≤ n) hKcl hKU₁ hKnot₁)
              (ih (by omega : U₂.ncard ≤ n) hScl hSU₂ hSnot₂)
          have hcovAB : ∀ w : U, w ∈ A₀ ∨ w ∈ B₀ ∨ w ∈ S₀ := fun w ↦ by
            have hw : w ∈ A₀ ∪ B₀ ∪ S₀ := hdec.union_eq_univ ▸ Set.mem_univ w
            rcases hw with (h | h) | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
              exact Or.inr (Or.inr h)]
          have hKside : K ⊆ Subtype.val '' (A₀ ∪ S₀) ∨ K ⊆ Subtype.val '' (B₀ ∪ S₀) := by
            by_cases hKne : K.Nonempty
            · exact prime_subset_of_sep hcovAB hdec.isClique hdec.isAntiCompleteBetween
                hdec.disjoint_left_sep hdec.disjoint_right_sep hdec.disjoint_left_right hKU
                (isPrimeSubgraph_of_isClique hKcl hKne)
            · left; rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact Set.empty_subset _
          obtain ⟨A₀', hA₀'full, hA₀'B⟩ := hdec.exists_fullComponent_subset_right
          rcases hKside with hKA | hKB
          · exact hstep A₀ B₀ hcovAB hdec.isAntiCompleteBetween hdec.disjoint_left_sep
              hdec.disjoint_right_sep hdec.disjoint_left_right
              ⟨A₀, Set.Subset.rfl, hdec.isFullComponentOf⟩ ⟨A₀', hA₀'B, hA₀'full⟩ hKA
          · exact hstep B₀ A₀ (fun w ↦ by rcases hcovAB w with h | h | h <;> tauto)
              (fun a ha b hb hadj ↦ hdec.isAntiCompleteBetween hb ha hadj.symm)
              hdec.disjoint_right_sep hdec.disjoint_left_sep hdec.disjoint_left_right.symm
              ⟨A₀', hA₀'B, hA₀'full⟩ ⟨A₀, Set.Subset.rfl, hdec.isFullComponentOf⟩ hKB
        · have hUprime : IsPrimeSubgraph G U := isPrimeSubgraph_iff.mpr ⟨hconn, hsep⟩
          have hAtoms_eq : {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)} = {U} := by
            ext A; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            refine ⟨fun ⟨hAU, hA⟩ ↦
              (((isAtom_induce_preimage_iff hAU).mp hA).2 U Set.Subset.rfl hUprime hAU).symm, ?_⟩
            rintro rfl; exact ⟨Set.Subset.rfl, (isAtom_induce_preimage_iff Set.Subset.rfl).mpr
              ⟨hUprime, fun B' hB'U _ hUB' ↦ Set.Subset.antisymm hB'U hUB'⟩⟩
          have hUK_ne : (U \ K).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
            have hUatom : IsAtom (G.induce U) (Subtype.val ⁻¹' U) := by
              have hmem : U ∈ ({U} : Set (Set V)) := rfl; rw [← hAtoms_eq] at hmem; exact hmem.2
            exact hKnot ((Set.Subset.antisymm hKU hemp) ▸ hUatom)
          have hUcard : (U \ K).ncard + K.ncard = U.ncard :=
            Set.ncard_sdiff_add_ncard_of_subset hKU (Set.toFinite U)
          refine ⟨?_, ?_⟩
          · rw [hAtoms_eq, Set.ncard_singleton]
            exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hUK_ne)
          · have hfin : (Set.toFinite {A : Set V | A ⊆ U ∧
                IsAtom (G.induce U) (Subtype.val ⁻¹' A)}).toFinset = {U} := by
              ext A; simp [hAtoms_eq]
            rw [hfin, Finset.sum_singleton, ← hUcard]
            exact Nat.add_le_add_left (prime_clique_ncard_le_nonCliqueEdges hUprime hKcl hKU hUK_ne)
              _
      · have hx₀_ex : ∃ x₀ ∈ U, K.Nonempty → x₀ ∈ K := by
          by_cases hKne : K.Nonempty
          · obtain ⟨k, hk⟩ := hKne; exact ⟨k, hKU hk, fun _ ↦ hk⟩
          · obtain ⟨x, hx⟩ := hUne; exact ⟨x, hx, fun h ↦ (hKne h).elim⟩
        obtain ⟨x₀, hx₀U, hx₀K⟩ := hx₀_ex
        let C : Set V := connectedComponentOf G U x₀ hx₀U; let D : Set V := U \ C
        have hC : IsConnectedComponentOf G U C :=
          isConnectedComponentOf_connectedComponentOf G U hx₀U
        have hx₀C : x₀ ∈ C := self_mem_connectedComponentOf G U hx₀U
        have hDne : D.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
          exact hconn ((Set.Subset.antisymm hC.subset hemp) ▸ hC.connected)
        have hClt : C.ncard < U.ncard := by
          obtain ⟨d, hdU, hdC⟩ := hDne
          exact Set.ncard_lt_ncard ⟨hC.subset, fun hsub ↦ hdC (hsub hdU)⟩ (Set.toFinite U)
        have hDlt : D.ncard < U.ncard :=
          Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub hx₀U).2 hx₀C⟩ (Set.toFinite U)
        have hKC : K ⊆ C := by
          by_cases hKne : K.Nonempty
          · exact hC.subset_of_connected (isPrimeSubgraph_of_isClique hKcl hKne).connected hKU
              ⟨x₀, hx₀C, hx₀K hKne⟩
          · rw [Set.not_nonempty_iff_eq_empty.mp hKne]; exact Set.empty_subset _
        have hKnotC : ¬ IsAtom (G.induce C) (Subtype.val ⁻¹' K) := by
          intro hKatom; apply hKnot; rw [isAtom_induce_preimage_iff hKU]
          rw [isAtom_induce_preimage_iff hKC] at hKatom
          refine ⟨hKatom.1, fun B' hB'U hB' hKB' ↦ ?_⟩; obtain ⟨k, hk⟩ := hKatom.1.nonempty
          exact hKatom.2 B'
            (hC.subset_of_connected hB'.connected hB'U ⟨k, hKC hk, hKB' hk⟩) hB' hKB'
        have hempNotD : ¬ IsAtom (G.induce D) (Subtype.val ⁻¹' ∅) := by
          intro h; obtain ⟨x, hx⟩ := h.nonempty; exact hx
        have hAsub :
            {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)} ⊆
              {A : Set V | A ⊆ C ∧ IsAtom (G.induce C) (Subtype.val ⁻¹' A)} ∪
                {A : Set V | A ⊆ D ∧ IsAtom (G.induce D) (Subtype.val ⁻¹' A)} := by
          rintro A ⟨hAU, hA⟩
          have hAprime : IsPrimeSubgraph G A := (isAtom_induce_preimage_iff hAU).mp hA |>.1
          obtain ⟨a, haA⟩ := hAprime.nonempty
          by_cases haC : a ∈ C
          · have hAC : A ⊆ C := hC.subset_of_connected hAprime.connected hAU ⟨a, haC, haA⟩
            exact Or.inl ⟨hAC, (isAtom_induce_preimage_iff hAC).mpr ⟨hAprime,
              fun B' hB'C hB' hAB' ↦
                ((isAtom_induce_preimage_iff hAU).mp hA).2 B' (hB'C.trans hC.subset) hB' hAB'⟩⟩
          · have hAD : A ⊆ D := fun b hbA ↦ ⟨hAU hbA, fun hbC ↦
              haC (hC.subset_of_connected hAprime.connected hAU ⟨b, hbC, hbA⟩ haA)⟩
            exact Or.inr ⟨hAD, (isAtom_induce_preimage_iff hAD).mpr ⟨hAprime,
              fun B' hB'D hB' hAB' ↦ ((isAtom_induce_preimage_iff hAU).mp hA).2 B'
                (hB'D.trans Set.sdiff_subset) hB' hAB'⟩⟩
        have hdisj_V : Disjoint (C \ K) (D \ ∅) := by
          rw [Set.sdiff_empty, Set.disjoint_left]; intro _ hxC hxD; exact hxD.2 hxC.1
        have hunion_V : (C \ K) ∪ (D \ ∅) = U \ K := by
          rw [Set.sdiff_empty]; ext x; refine ⟨?_, fun ⟨hxU, hxK⟩ ↦ ?_⟩
          · rintro (⟨hxC, hxK⟩ | ⟨hxU, hxC⟩)
            · exact ⟨hC.subset hxC, hxK⟩
            · exact ⟨hxU, fun hxK ↦ hxC (hKC hxK)⟩
          · by_cases hxC : x ∈ C <;> [exact Or.inl ⟨hxC, hxK⟩; exact Or.inr ⟨hxU, hxC⟩]
        have hEsub : nonCliqueEdges G C K ∪ nonCliqueEdges G D ∅ ⊆ nonCliqueEdges G U K := by
          rintro e (⟨he, hall, v, hv, hvC, hvK⟩ | ⟨he, hall, v, hv, hvD, _⟩)
          · exact ⟨he, fun x hx ↦ hC.subset (hall x hx), v, hv, hC.subset hvC, hvK⟩
          · exact ⟨he, fun x hx ↦ (hall x hx).1, v, hv, hvD.1, fun hvK ↦ hvD.2 (hKC hvK)⟩
        have hEdisj : Disjoint (nonCliqueEdges G C K) (nonCliqueEdges G D ∅) := by
          rw [Set.disjoint_left]; rintro e ⟨_, hallC, -⟩ ⟨_, _, v, hv, hvD, _⟩
          exact hvD.2 (hallC v hv)
        exact combine_atom_bounds hAsub hdisj_V hunion_V hEdisj hEsub
          (ih (by omega : C.ncard ≤ n) hKcl hKC hKnotC)
          (ih (by omega : D.ncard ≤ n) (by simp [SimpleGraph.IsClique])
            (Set.empty_subset D) hempNotD)
    · have hUemp : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
      have hAemp : {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)} = ∅ := by
        ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hA; obtain ⟨⟨x, hx⟩, -⟩ := hA.nonempty; exact (hUemp ▸ hx).elim
      simp [hAemp]

/-- **Leimer's induced atom count bound**: For any finite induced subgraph `G.induce U` and any
clique `K ⊆ U` that is not an atom of `G.induce U`, the number of atoms of `G.induce U` is at most
`|U \ K|`. -/
theorem card_atoms_induce_le [Finite V] {U K : Set V}
    (hK : G.IsClique K) (hKU : K ⊆ U) (hKnot : ¬ IsAtom (G.induce U) (Subtype.val ⁻¹' K)) :
    {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}.ncard ≤ (U \ K).ncard :=
  (atoms_induce_bounds_aux U.ncard le_rfl hK hKU hKnot).1

/-- **Leimer's induced atom total-size bound**: For any finite induced subgraph `G.induce U` and
any clique `K ⊆ U` that is not an atom of `G.induce U`, the sum of vertex counts of all atoms of
`G.induce U` is at most `|U \ K| + |nonCliqueEdges G U K|`. -/
theorem sum_ncard_atoms_induce_le [Finite V] {U K : Set V}
    (hK : G.IsClique K) (hKU : K ⊆ U) (hKnot : ¬ IsAtom (G.induce U) (Subtype.val ⁻¹' K)) :
    ∑ A ∈ (Set.toFinite
        {A : Set V | A ⊆ U ∧ IsAtom (G.induce U) (Subtype.val ⁻¹' A)}).toFinset, A.ncard ≤
      (U \ K).ncard + (nonCliqueEdges G U K).ncard :=
  (atoms_induce_bounds_aux U.ncard le_rfl hK hKU hKnot).2

private lemma atoms_induce_univ_eq :
    {A : Set V | A ⊆ Set.univ ∧ IsAtom (G.induce Set.univ) (Subtype.val ⁻¹' A)} =
      {A : Set V | IsAtom G A} := by
  ext A; simp only [Set.mem_ofPred_eq, Set.subset_univ, true_and]
  rw [isAtom_induce_preimage_iff (Set.subset_univ A), isAtom_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun B' hB' hAB' ↦ h2 B' (Set.subset_univ B') hB' hAB'⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun B' _ hB' hAB' ↦ h2 B' hB' hAB'⟩⟩

private lemma nonCliqueEdges_univ_empty : nonCliqueEdges G Set.univ ∅ = G.edgeSet := by
  rw [nonCliqueEdges_def]; ext e
  simp only [Set.mem_ofPred_eq, Set.mem_univ, implies_true, Set.sdiff_empty, true_and,
    and_iff_left_iff_imp]
  intro _; induction e using Sym2.ind with | _ x y => exact ⟨x, by simp, trivial⟩

/-- **Leimer's atom count bound**: A finite graph `G` has at most `|V|` atoms. -/
theorem card_atoms_le [Fintype V] : {A : Set V | IsAtom G A}.ncard ≤ Fintype.card V := by
  have hemp : ¬ IsAtom (G.induce (Set.univ : Set V)) (Subtype.val ⁻¹' ∅) := by
    intro h; obtain ⟨x, hx⟩ := h.nonempty; exact hx
  have h := card_atoms_induce_le (G := G) (U := Set.univ) (K := ∅)
    (by simp [SimpleGraph.IsClique]) (Set.empty_subset _) hemp
  rwa [atoms_induce_univ_eq, Set.sdiff_empty, Set.ncard_univ, Nat.card_eq_fintype_card] at h

/-- **Leimer's atom output-size bound**: The sum of vertex counts over all atoms of a finite graph
`G` is at most `|V| + |E|`. -/
theorem sum_atom_ncard_le [Fintype V] :
    ∑ A ∈ (Set.toFinite {A : Set V | IsAtom G A}).toFinset, A.ncard ≤
      Fintype.card V + G.edgeSet.ncard := by
  have hemp : ¬ IsAtom (G.induce (Set.univ : Set V)) (Subtype.val ⁻¹' ∅) := by
    intro h; obtain ⟨x, hx⟩ := h.nonempty; exact hx
  have h := sum_ncard_atoms_induce_le (G := G) (U := Set.univ) (K := ∅)
    (by simp [SimpleGraph.IsClique]) (Set.empty_subset _) hemp
  simpa only [atoms_induce_univ_eq, Set.sdiff_empty, Set.ncard_univ, Nat.card_eq_fintype_card,
    nonCliqueEdges_univ_empty] using h

/-- Corollary for RDA: the number of atoms returned by RDA is at most `|V|`. -/
theorem card_rdaAtoms_le [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    (rdaAtoms G α).ncard ≤ Fintype.card V := by
  rw [rdaAtoms_eq_setOf_isAtom hα]; exact card_atoms_le

/-- Corollary for RDA: the sum of vertex counts of all atoms returned by RDA is at most
`|V| + |E|`. -/
theorem sum_rdaAtoms_ncard_le [Fintype V] {α : V → ℕ} (hα : IsMCSOrdering G α) :
    ∑ A ∈ (Set.toFinite (rdaAtoms G α)).toFinset, A.ncard ≤ Fintype.card V + G.edgeSet.ncard := by
  simpa only [rdaAtoms_eq_setOf_isAtom hα] using sum_atom_ncard_le (G := G)

end LeimerAtomBounds

end Papers.arxiv_2602_19189
