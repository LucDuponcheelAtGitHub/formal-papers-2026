module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor N. Schvöllner, Adrián Pastine,
   Daniel A. Jaume, "2-switch: transition and stability on forests and pseudoforests",
   arXiv:2603.07439 (v1), https://arxiv.org/abs/2603.07439. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import Papers.arxiv_2603_07439.Defs

import Papers.arxiv_2603_07439.BergeTaylor
import Papers.arxiv_2603_07439.Forests
import Papers.arxiv_2603_07439.PSwitchCharacterization
import Papers.arxiv_2603_07439.PSwitches
import Papers.arxiv_2603_07439.UnicyclicSwitches

/-!
# Pseudoforest Invariants and the Pseudoforest Transition Theorem

This module formalizes Section 6 of `arXiv:2603.07439v3` (*2-switch:
transition and stability on forests and pseudoforests* by Victor N. Schvöllner, Adrián Pastine,
and Daniel A. Jaume) on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- **Size-component-cycle identity and invariant `ζ`**: `pseudosize`, `zeta`, `zeta_def`,
  `zeta_nonneg`, `zeta_eq_card_sub_ncard_edgeSet`, `zeta_constant`, `coro_ciclos`,
  `cycleCount_lt_componentCount_iff`.
- **Component-merging reductions**: `pseudo_to_unic`, `pseudo_to_forest` (`IsIsolateFree`).
- **Pseudoforest Transition Theorem**: `exists_pSwitchSeq`,
  `pseudoforestRealizationGraph_preconnected`, `pseudoforestRealizationGraph_connected`, and
  unconditional `pseudoTransition`.

## Source correspondence

- Section 6 (`\label{sec-pesudoforest}`, L700–783): Lemma `\label{pseudosize}`,
  Proposition `\label{zeta_constant}`, Corollary `\label{coro_ciclos}`,
  Lemma `\label{pseudo>>>unic}`, Lemma `\label{pseudo>>>forest}`, and
  Theorem `\label{pseudoTransition}`.

## Formalization Notes

Lemma `\label{pseudo>>>forest}` (L763–767) requires `G.IsIsolateFree`: $K_3 \sqcup K_1$ on `Fin 4`
satisfies `cycleCount = 1 < 2 = componentCount` while its degree sequence `![2, 2, 2, 0]` admits no
acyclic realization. Theorem `pseudoTransition` isolates vertices of degree `0` first and holds
unconditionally for every finite vertex type `V` and degree sequence `d`.
-/

public section

namespace Papers.arxiv_2603_07439

open SimpleGraph

/-! ### 1. Counting Identity, `zeta`, and `coro_ciclos` -/

section PseudoforestCounting

variable {V : Type*}

private lemma cycleCount_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [instCC : Fintype G.ConnectedComponent] :
    cycleCount G = ∑ D : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce D.supp)) := by
  classical
  let _ : Fintype (SimpleCycle G) := Fintype.ofFinite _
  let _ (D : G.ConnectedComponent) : Fintype (SimpleCycle (G.induce D.supp)) := Fintype.ofFinite _
  let mapEdges (D : G.ConnectedComponent) : Sym2 D.supp ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let toFun : (Σ D : G.ConnectedComponent, SimpleCycle (G.induce D.supp)) → SimpleCycle G :=
    fun ⟨D, γ⟩ ↦ ⟨γ.edges.map (mapEdges D), (G.isSimpleCycleEdgeSet_iff _).mpr <| by
      obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      refine ⟨u.1, c.map (Embedding.induce D.supp).toHom, hc.map Subtype.val_injective, fun e ↦ ?_⟩
      simp only [Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff, mapEdges,
        Function.Embedding.coeFn_mk]
      have hm := congrArg (e ∈ ·) (Walk.edges_map (Embedding.induce D.supp).toHom c)
      rw [List.mem_map] at hm
      exact (iff_of_eq hm).symm⟩
  have hinj : Function.Injective toFun := by
    rintro ⟨D₁, γ₁⟩ ⟨D₂, γ₂⟩ h
    have heq : γ₁.edges.map (mapEdges D₁) = γ₂.edges.map (mapEdges D₂) :=
      congrArg SimpleCycle.edges h
    obtain ⟨e₁, he₁⟩ : γ₁.edges.Nonempty :=
      Finset.card_pos.mp (by have := γ₁.three_le_length; rw [← SimpleCycle.length_def]; omega)
    have he₁_in : mapEdges D₁ e₁ ∈ γ₂.edges.map (mapEdges D₂) :=
      heq ▸ Finset.mem_map_of_mem _ he₁
    rcases Finset.mem_map.mp he₁_in with ⟨e₂, _, he₂_eq⟩
    have hD : D₁ = D₂ := by
      revert he₂_eq
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
          intro he₂_eq
          have hmem : a₁.1 ∈ s(a₂.1, b₂.1) := by
            have := congrArg (a₁.1 ∈ ·) he₂_eq
            simpa [mapEdges] using this
          rcases Sym2.mem_iff.mp hmem with h1 | h1
          · exact ((ConnectedComponent.mem_supp_iff D₁ a₁.1).mp a₁.2).symm.trans
              (h1 ▸ (ConnectedComponent.mem_supp_iff D₂ a₂.1).mp a₂.2)
          · exact ((ConnectedComponent.mem_supp_iff D₁ a₁.1).mp a₁.2).symm.trans
              (h1 ▸ (ConnectedComponent.mem_supp_iff D₂ b₂.1).mp b₂.2)
    subst hD
    have hγ : γ₁ = γ₂ := SimpleCycle.ext (Finset.map_injective (mapEdges D₁) heq)
    simp [hγ]
  have hsurj : Function.Surjective toFun := fun γ ↦ by
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    let D := G.connectedComponentMk u
    have hsupp : ∀ z ∈ c.support, z ∈ D.supp := fun z hz ↦
      (ConnectedComponent.mem_supp_iff D z).mpr
        (ConnectedComponent.sound (c.takeUntil z hz).reachable.symm)
    let cD := (c.induce D.supp hsupp).copy rfl (Subtype.ext rfl)
    have hcD : cD.IsCycle :=
      ((Walk.isCycle_map_iff_of_injective (f := (Embedding.induce D.supp).toHom)
        Subtype.val_injective).mp (by simpa [cD, Walk.map_induce] using hc))
    have hcD_map : cD.map (Embedding.induce D.supp).toHom = c := by
      simp [cD]
    have hcD_edges : (cD.map (Embedding.induce D.supp).toHom).edges = c.edges :=
      congrArg Walk.edges hcD_map
    rw [Walk.edges_map] at hcD_edges
    refine ⟨⟨D, SimpleCycle.ofWalk cD hcD⟩, SimpleCycle.ext ?_⟩
    ext e
    simp only [toFun, SimpleCycle.edges_mk, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff,
      mapEdges, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      rw [← hcD_edges, List.mem_map]
      exact ⟨e₀, he₀, rfl⟩
    · intro he
      rw [← hcD_edges, List.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      exact ⟨e₀, he₀, rfl⟩
  have heq_card : Nat.card (SimpleCycle G) =
      Nat.card (Σ D : G.ConnectedComponent, SimpleCycle (G.induce D.supp)) :=
    (Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩)).symm
  rw [cycleCount_eq_natCard, heq_card, Nat.card_eq_fintype_card,
    @Fintype.card_sigma _ _ instCC _]
  convert Finset.sum_congr rfl fun D _ ↦ (Nat.card_eq_fintype_card).symm

private lemma ncard_edgeSet_eq_sum_connectedComponent [Finite V] (G : SimpleGraph V)
    [instCC : Fintype G.ConnectedComponent] :
    G.edgeSet.ncard = ∑ D : G.ConnectedComponent, (G.induce D.supp).edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Img (D : G.ConnectedComponent) : Set (Sym2 V) :=
    Sym2.map Subtype.val '' (G.induce D.supp).edgeSet
  have hImg_card (D : G.ConnectedComponent) : (G.induce D.supp).edgeSet.ncard = (Img D).ncard :=
    (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  have hunion : G.edgeSet = ⋃ D ∈ (@Finset.univ G.ConnectedComponent instCC), Img D := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [Img, edgeSet_induce_image_val, Set.mem_iUnion, Finset.mem_univ,
        exists_true_left, Set.mem_sep_iff, mem_edgeSet]
      refine ⟨fun huv ↦ ⟨G.connectedComponentMk u, huv, fun z hz ↦ ?_⟩,
        fun ⟨_, huv, _⟩ ↦ huv⟩
      rcases Sym2.mem_iff.mp hz with hzu | hzv
      · exact hzu ▸ ConnectedComponent.connectedComponentMk_mem
      · exact hzv ▸ (ConnectedComponent.mem_supp_iff _ v).mpr
          (ConnectedComponent.sound huv.symm.reachable)
  have hdisj :
      ((@Finset.univ G.ConnectedComponent instCC : Set G.ConnectedComponent)).PairwiseDisjoint
        Img := fun D₁ _ D₂ _ hne ↦
    Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with | _ u v =>
        dsimp only [Img] at he₁ he₂
        rw [edgeSet_induce_image_val] at he₁ he₂
        exact hne (((ConnectedComponent.mem_supp_iff D₁ u).mp
          (he₁.2 u (Sym2.mem_mk_left _ _))).symm.trans
          ((ConnectedComponent.mem_supp_iff D₂ u).mp (he₂.2 u (Sym2.mem_mk_left _ _))))
  let ImgFin (D : G.ConnectedComponent) : Finset (Sym2 V) := Finset.univ.filter (· ∈ Img D)
  have hImgFin_coe (D : G.ConnectedComponent) : (ImgFin D : Set (Sym2 V)) = Img D := by
    ext e; simp [ImgFin]
  have hbi : (⋃ D ∈ (@Finset.univ G.ConnectedComponent instCC), Img D) =
      (((@Finset.univ G.ConnectedComponent instCC).biUnion ImgFin : Finset (Sym2 V)) :
        Set (Sym2 V)) := by
    rw [Finset.coe_biUnion]; ext e; simp [hImgFin_coe]
  rw [hunion, hbi, Set.ncard_coe_finset, Finset.card_biUnion fun D₁ h₁ D₂ h₂ hne ↦
    Finset.disjoint_coe.mp (by rw [hImgFin_coe, hImgFin_coe]; exact hdisj h₁ h₂ hne)]
  convert Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← Set.ncard_coe_finset, hImgFin_coe, hImg_card]

private lemma card_verts_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [instCC : Fintype G.ConnectedComponent] :
    Fintype.card V = ∑ D : G.ConnectedComponent, D.supp.ncard := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
    (t := (@Finset.univ G.ConnectedComponent instCC)) (fun _ _ ↦ Finset.mem_univ _)]
  convert Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← Set.ncard_coe_finset]
  congr 1; ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
    ConnectedComponent.mem_supp_iff]

/-- **Lemma `\label{pseudosize}`** (Section 6, L704–712): for every finite pseudoforest `G`,
`|E(G)| + κ(G) = |V(G)| + cyc(G)`. -/
theorem pseudosize [Fintype V] {G : SimpleGraph V} (hG : G.IsPseudoforest) :
    G.edgeSet.ncard + componentCount G = Fintype.card V + cycleCount G := by
  classical
  have hcomp_sum : componentCount G = ∑ _D : G.ConnectedComponent, (1 : ℕ) := by
    rw [componentCount_def, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [ncard_edgeSet_eq_sum_connectedComponent G, hcomp_sum,
    card_verts_eq_sum_connectedComponent G, cycleCount_eq_sum_connectedComponent G,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have hD := ncard_edgeSet_induce_of_isAcyclic_or_isUnicyclic hG (D := D)
  let _ : Fintype D.supp := Fintype.ofFinite _
  let _ : Fintype (SimpleCycle (G.induce D.supp)) := Fintype.ofFinite _
  rcases isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic.mp hG D with
    hacyc | huni
  · simp only [hacyc, ↓reduceIte] at hD
    have hemp : IsEmpty (SimpleCycle (G.induce D.supp)) :=
      ⟨fun γ ↦ by obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq; exact hacyc c hc⟩
    rw [Nat.card_of_isEmpty, add_zero]
    exact hD
  · have hnot : ¬ (G.induce D.supp).IsAcyclic := huni.not_isAcyclic
    simp only [hnot, ↓reduceIte, add_zero] at hD
    have hcyc1 : Nat.card (SimpleCycle (G.induce D.supp)) = 1 := by
      have : Subsingleton (SimpleCycle (G.induce D.supp)) := isPseudoforest_iff.mp hG D
      obtain ⟨γ, _, _⟩ := huni.existsUnique_simpleCycle
      have : Unique (SimpleCycle (G.induce D.supp)) := ⟨⟨γ⟩, fun x ↦ Subsingleton.elim x γ⟩
      rw [Nat.card_unique]
    rw [hD, hcyc1]

/-- The pseudoforest invariant $\zeta(G) = \kappa(G) - \mathrm{cyc}(G) \in \mathbb{Z}$
(Proposition `\label{zeta_constant}`, Section 6, L714–719). -/
noncomputable def zeta [Fintype V] (G : SimpleGraph V) : ℤ :=
  (componentCount G : ℤ) - (cycleCount G : ℤ)

lemma zeta_def [Fintype V] (G : SimpleGraph V) :
    zeta G = (componentCount G : ℤ) - (cycleCount G : ℤ) := by rfl

/-- For every finite pseudoforest `G`, $\zeta(G) \ge 0$
(i.e., `cycleCount G ≤ componentCount G`). -/
theorem zeta_nonneg [Fintype V] {G : SimpleGraph V} (hG : G.IsPseudoforest) :
    0 ≤ zeta G := by
  classical
  rw [zeta_def, sub_nonneg, Int.ofNat_le, cycleCount_eq_sum_connectedComponent, componentCount_def,
    Nat.card_eq_fintype_card]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun D _ ↦ ?_).trans_eq (by simp)
  let _ : Fintype (SimpleCycle (G.induce D.supp)) := Fintype.ofFinite _
  have : Subsingleton (SimpleCycle (G.induce D.supp)) := isPseudoforest_iff.mp hG D
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr this

/-- On any finite pseudoforest `G`, $\zeta(G) = |V(G)| - |E(G)|$. -/
theorem zeta_eq_card_sub_ncard_edgeSet [Fintype V] {G : SimpleGraph V} (hG : G.IsPseudoforest) :
    zeta G = (Fintype.card V : ℤ) - (G.edgeSet.ncard : ℤ) := by
  have h := pseudosize hG
  rw [zeta_def]
  omega

/-- **Proposition `\label{zeta_constant}`** (Section 6, L714–723): the invariant `zeta` is
non-negative and constant on $V(\mathcal{P}(d))$. -/
theorem zeta_constant [Fintype V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : G.IsPseudoforest) (hH : H.IsPseudoforest)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) :
    0 ≤ zeta G ∧ zeta G = zeta H := by
  refine ⟨zeta_nonneg hG, ?_⟩
  rw [zeta_eq_card_sub_ncard_edgeSet hG, zeta_eq_card_sub_ncard_edgeSet hH,
    ncard_edgeSet_eq_of_hasDegreeSeq hdG hdH]

/-- **Corollary `\label{coro_ciclos}`** (Section 6, L727–733): for any two pseudoforests `G, H`
realizing the same degree sequence `d`, `cycleCount G = componentCount G` if and only if
`cycleCount H = componentCount H`. -/
theorem coro_ciclos [Fintype V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : G.IsPseudoforest) (hH : H.IsPseudoforest)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) :
    cycleCount G = componentCount G ↔ cycleCount H = componentCount H := by
  have hc := (zeta_constant hG hH hdG hdH).2
  rw [zeta_def, zeta_def] at hc
  omega

/-- For any two pseudoforests `G, H` realizing the same degree sequence `d`,
`cycleCount G < componentCount G` if and only if `cycleCount H < componentCount H`. -/
theorem cycleCount_lt_componentCount_iff [Fintype V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : G.IsPseudoforest) (hH : H.IsPseudoforest)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) :
    cycleCount G < componentCount G ↔ cycleCount H < componentCount H := by
  have hc := (zeta_constant hG hH hdG hdH).2
  rw [zeta_def, zeta_def] at hc
  omega

end PseudoforestCounting

/-! ### 2. Component-Merging Reductions and Theorem `\label{pseudoTransition}` -/

section PseudoforestTransition

variable {V : Type*}

private lemma componentCount_apply_lt_of_mem_cyclesSpanning [Finite V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) {τ : TwoSwitch V} (hτ : τ.IsValid G)
    (hab : s(τ.a, τ.b) ∈ (cyclesSpanning G).edgeSet)
    (hne : G.connectedComponentMk τ.a ≠ G.connectedComponentMk τ.c) :
    componentCount (τ.apply G) < componentCount G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := G.deleteEdges {s(τ.a, τ.b), s(τ.c, τ.d)}
  have hreach_ab_G' : G'.Reachable τ.a τ.b := by
    obtain ⟨_, hT⟩ :=
      pseudoforest_comp_isUnicyclic_and_deleteEdge_isTree_of_mem_cyclesSpanning hG hab
    let C := G.connectedComponentMk τ.a
    have haC : τ.a ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
    have habG : G.Adj τ.a τ.b := ((τ.isValid_iff G).mp hτ).2.2.2.2.2.2.1
    have hbC : τ.b ∈ C.supp :=
      (ConnectedComponent.mem_supp_iff C τ.b).mpr (ConnectedComponent.sound habG.symm.reachable)
    obtain ⟨w⟩ := hT.connected ⟨τ.a, haC⟩ ⟨τ.b, hbC⟩
    let wDel := w.map (Embedding.induce C.supp).toHom
    refine ⟨wDel.transfer G' fun e he ↦ ?_⟩
    simp only [wDel, Walk.edges_map, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with | _ x y =>
      have hadj_del : (G.deleteEdges {s(τ.a, τ.b)}).Adj x.1 y.1 := w.adj_of_mem_edges he₀
      rw [deleteEdges_adj] at hadj_del
      rw [Sym2.map_mk, mem_edgeSet, deleteEdges_adj]
      refine ⟨hadj_del.1, fun hmem ↦ ?_⟩
      rcases hmem with h1 | h2
      · exact hadj_del.2 h1
      · have hcx : τ.c ∈ s(x.1, y.1) := h2 ▸ Sym2.mem_mk_left τ.c τ.d
        rcases Sym2.mem_iff.mp hcx with hcx | hcy
        · exact hne (hcx ▸ (ConnectedComponent.mem_supp_iff C x.1).mp x.2).symm
        · exact hne (hcy ▸ (ConnectedComponent.mem_supp_iff C y.1).mp y.2).symm
  have hreach_ab : (τ.apply G).Reachable τ.a τ.b := hreach_ab_G'.mono (deleteEdges_le_apply hτ)
  have hac : (τ.apply G).Adj τ.a τ.c := by simp [τ.adj_apply_of_isValid hτ]
  have hbd : (τ.apply G).Adj τ.b τ.d := by simp [τ.adj_apply_of_isValid hτ]
  have hreach_cd : (τ.apply G).Reachable τ.c τ.d :=
    (hac.symm.reachable.trans hreach_ab).trans hbd.reachable
  have hstep : ∀ {u v : V}, G.Adj u v → (τ.apply G).Reachable u v := by
    intro u v huv
    by_cases h1 : s(u, v) = s(τ.a, τ.b)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_ab
      · exact hreach_ab.symm
    · by_cases h2 : s(u, v) = s(τ.c, τ.d)
      · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_cd
        · exact hreach_cd.symm
      · exact (deleteEdges_le_apply hτ
          (deleteEdges_adj.mpr ⟨huv, fun hm ↦ hm.elim h1 h2⟩)).reachable
  have hreach_walk : ∀ {u v : V}, G.Walk u v → (τ.apply G).Reachable u v := by
    intro u v w
    induction w with
    | nil => exact .rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hreach_all : ∀ {u v : V}, G.Reachable u v → (τ.apply G).Reachable u v :=
    fun h ↦ hreach_walk h.some
  let φ : G.ConnectedComponent → (τ.apply G).ConnectedComponent :=
    Quot.lift (τ.apply G).connectedComponentMk fun _ _ h ↦ ConnectedComponent.sound (hreach_all h)
  have hsurj : Function.Surjective φ := fun D ↦ ⟨G.connectedComponentMk D.out, by
    change (τ.apply G).connectedComponentMk D.out = D
    exact D.out_eq⟩
  have hnot_inj : ¬ Function.Injective φ := fun hinj ↦
    hne (hinj (ConnectedComponent.sound hac.reachable))
  rw [componentCount_def, componentCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hex : ∃ D₁ D₂ : G.ConnectedComponent, D₁ ≠ D₂ ∧ φ D₁ = φ D₂ := by
    by_contra hno
    push Not at hno
    exact hnot_inj fun D₁ D₂ h ↦ by_contra fun hne ↦ hno D₁ D₂ hne h
  obtain ⟨D₁, D₂, hDne, hDeq⟩ := hex
  let S_er : Finset G.ConnectedComponent := Finset.univ.erase D₁
  let ψ : S_er → (τ.apply G).ConnectedComponent := fun D ↦ φ D.1
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨D, rfl⟩ := hsurj y
    by_cases hD : D = D₁
    · exact ⟨⟨D₂, Finset.mem_erase.mpr ⟨hDne.symm, Finset.mem_univ _⟩⟩, hD ▸ hDeq.symm⟩
    · exact ⟨⟨D, Finset.mem_erase.mpr ⟨hD, Finset.mem_univ _⟩⟩, rfl⟩
  have hcard_le := Fintype.card_le_of_surjective ψ hψ_surj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
  have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨D₁⟩
  omega

private lemma exists_cycle_edge_of_not_isAcyclic {G : SimpleGraph V}
    {C : G.ConnectedComponent} (hnot : ¬ (G.induce C.supp).IsAcyclic) :
    ∃ a b : V, a ∈ C.supp ∧ b ∈ C.supp ∧ s(a, b) ∈ (cyclesSpanning G).edgeSet := by
  rw [not_isAcyclic_iff_exists_isCycle] at hnot
  obtain ⟨u, c, hc⟩ := hnot
  cases hc_case : c with
  | nil =>
    have h3 := hc.three_le_length
    rw [hc_case, Walk.length_nil] at h3
    omega
  | @cons _ w _ hadj rest =>
    have hc' : (Walk.cons hadj rest).IsCycle := hc_case ▸ hc
    have hcycG : ((Walk.cons hadj rest).map (Embedding.induce C.supp).toHom).IsCycle :=
      hc'.map Subtype.val_injective
    have he_mem :
        s(u.1, w.1) ∈ ((Walk.cons hadj rest).map (Embedding.induce C.supp).toHom).edges := by
      rw [Walk.edges_map, List.mem_map]
      exact ⟨s(u, w), by simp, rfl⟩
    exact ⟨u.1, w.1, u.2, w.2, mem_edgeSet_cyclesSpanning_of_isCycle hcycG he_mem⟩

private lemma isValid_across_components {G : SimpleGraph V} {D₁ D₂ : G.ConnectedComponent}
    (hne : D₁ ≠ D₂) {a b c d : V}
    (ha : a ∈ D₁.supp) (hb : b ∈ D₁.supp) (hc : c ∈ D₂.supp) (hd : d ∈ D₂.supp)
    (hab : G.Adj a b) (hcd : G.Adj c d) :
    (⟨a, b, c, d⟩ : TwoSwitch V).IsValid G := by
  have hnot : ∀ x ∈ D₁.supp, ∀ y ∈ D₂.supp, x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy ↦
    ⟨fun h ↦ hne (((ConnectedComponent.mem_supp_iff D₁ x).mp hx).symm.trans
        (h ▸ (ConnectedComponent.mem_supp_iff D₂ y).mp hy)),
      fun hadj ↦ hne (((ConnectedComponent.mem_supp_iff D₁ x).mp hx).symm.trans
        ((ConnectedComponent.sound hadj.reachable).trans
          ((ConnectedComponent.mem_supp_iff D₂ y).mp hy)))⟩
  rw [TwoSwitch.isValid_iff]
  exact ⟨hab.ne, (hnot a ha c hc).1, (hnot a ha d hd).1, (hnot b hb c hc).1, (hnot b hb d hd).1,
    hcd.ne, hab, hcd, (hnot a ha c hc).2, (hnot b hb d hd).2⟩

/-- **Lemma `\label{pseudo>>>unic}`** (Section 6, L753–757): every finite pseudoforest `G` on
a nonempty vertex type satisfying `cycleCount G = componentCount G` can be transformed into a
unicyclic graph by a sequence of p-switches. -/
theorem pseudo_to_unic [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) (heq : cycleCount G = componentCount G) :
    ∃ U : SimpleGraph V, (by classical exact U.IsUnicyclic) ∧
      ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest G U θ := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ G : SimpleGraph V, componentCount G = k →
      G.IsPseudoforest → cycleCount G = componentCount G →
      ∃ U : SimpleGraph V, (by classical exact U.IsUnicyclic) ∧
        ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest G U θ from
    hmain (componentCount G) G rfl hG heq
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hk hG heq
    have hpos : 0 < componentCount G := by
      rw [componentCount_def, Nat.card_pos_iff]
      exact ⟨⟨G.connectedComponentMk (Classical.arbitrary V)⟩, inferInstance⟩
    by_cases hk1 : k = 1
    · have hsub : Subsingleton G.ConnectedComponent := by
        rw [← Fintype.card_le_one_iff_subsingleton, ← Nat.card_eq_fintype_card,
          ← componentCount_def]
        omega
      have hconn : G.Connected := ⟨fun u v ↦ ConnectedComponent.exact (Subsingleton.elim _ _)⟩
      have hps := pseudosize hG
      have hcard : G.edgeFinset.card = Fintype.card V := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]; omega
      exact ⟨G, (SimpleGraph.isUnicyclic_iff).mpr ⟨hconn, hcard⟩, [],
        (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, rfl⟩⟩
    · have hk2 : 1 < Fintype.card G.ConnectedComponent := by
        rw [← Nat.card_eq_fintype_card, ← componentCount_def]; omega
      obtain ⟨D₁, D₂, hD₁₂⟩ := Fintype.one_lt_card_iff.mp hk2
      have hsum_all : ∀ D : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce D.supp)) = 1 := by
        have hsum_eq : ∑ D : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce D.supp)) =
            ∑ _D : G.ConnectedComponent, (1 : ℕ) := by
          rw [← cycleCount_eq_sum_connectedComponent, heq, componentCount_def,
            Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        have hle : ∀ D ∈ (Finset.univ : Finset G.ConnectedComponent),
            Nat.card (SimpleCycle (G.induce D.supp)) ≤ 1 := fun D _ ↦ by
          let _ : Fintype (SimpleCycle (G.induce D.supp)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
          exact isPseudoforest_iff.mp hG D
        exact fun D ↦ (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq D (Finset.mem_univ D)
      have hnot1 : ¬ (G.induce D₁.supp).IsAcyclic := fun hacyc ↦ by
        have : IsEmpty (SimpleCycle (G.induce D₁.supp)) :=
          ⟨fun γ ↦ by obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq; exact hacyc c hc⟩
        have h1 := hsum_all D₁
        rw [Nat.card_of_isEmpty] at h1
        omega
      have hnot2 : ¬ (G.induce D₂.supp).IsAcyclic := fun hacyc ↦ by
        have : IsEmpty (SimpleCycle (G.induce D₂.supp)) :=
          ⟨fun γ ↦ by obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq; exact hacyc c hc⟩
        have h2 := hsum_all D₂
        rw [Nat.card_of_isEmpty] at h2
        omega
      obtain ⟨a, b, ha, hb, hab_cyc⟩ := exists_cycle_edge_of_not_isAcyclic hnot1
      obtain ⟨c, d, hc, hd, hcd_cyc⟩ := exists_cycle_edge_of_not_isAcyclic hnot2
      have hτ : (⟨a, b, c, d⟩ : TwoSwitch V).IsValid G :=
        isValid_across_components hD₁₂ ha hb hc hd (cyclesSpanning_le G hab_cyc)
          (cyclesSpanning_le G hcd_cyc)
      let τ : TwoSwitch V := ⟨a, b, c, d⟩
      have hp : IsPSwitch τ G := lema2switchpswitch hG hτ (Or.inr ⟨hab_cyc, hcd_cyc⟩)
      have hG'_pf : (τ.apply G).IsPseudoforest := ((isPSwitch_iff _ _).mp hp).2.2
      have hne_ac : G.connectedComponentMk a ≠ G.connectedComponentMk c := fun h ↦
        hD₁₂ (((ConnectedComponent.mem_supp_iff D₁ a).mp ha).symm.trans
          (h.trans ((ConnectedComponent.mem_supp_iff D₂ c).mp hc)))
      have hlt : componentCount (τ.apply G) < k :=
        hk ▸ componentCount_apply_lt_of_mem_cyclesSpanning hG hτ hab_cyc hne_ac
      have hd_eq : HasDegreeSeq (fun v ↦ (G.neighborSet v).ncard) (τ.apply G) :=
        τ.hasDegreeSeq_apply ((hasDegreeSeq_iff _ G).mpr fun _ ↦ rfl)
      have heq' : cycleCount (τ.apply G) = componentCount (τ.apply G) :=
        (coro_ciclos hG hG'_pf ((hasDegreeSeq_iff _ G).mpr fun _ ↦ rfl) hd_eq).mp heq
      obtain ⟨U, hU, θ, hθ⟩ := ih _ hlt (τ.apply G) rfl hG'_pf heq'
      exact ⟨U, hU, τ :: θ, (isConstrainedSwitchSeq_cons _ _ _ τ θ).mpr ⟨hG, hτ, hθ⟩⟩

/-- **Lemma `\label{pseudo>>>forest}`** (Section 6, L763–767, `IsIsolateFree` form): every
finite isolate-free pseudoforest `G` satisfying `cycleCount G < componentCount G` can be transformed
into a forest by a sequence of p-switches. -/
theorem pseudo_to_forest [Fintype V] {G : SimpleGraph V}
    (hG : G.IsPseudoforest) (hiso : G.IsIsolateFree)
    (hlt : cycleCount G < componentCount G) :
    ∃ F : SimpleGraph V, F.IsAcyclic ∧
      ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest G F θ := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ G : SimpleGraph V, cycleCount G = m →
      G.IsPseudoforest → G.IsIsolateFree → cycleCount G < componentCount G →
      ∃ F : SimpleGraph V, F.IsAcyclic ∧
        ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest G F θ from
    hmain (cycleCount G) G rfl hG hiso hlt
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hG hiso hlt
    by_cases hm0 : m = 0
    · have hcard0 : Nat.card (SimpleCycle G) = 0 := by rw [← cycleCount_eq_natCard, hm, hm0]
      have hemp : IsEmpty (SimpleCycle G) := by
        let _ : Fintype (SimpleCycle G) := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hcard0
        exact hcard0
      have hF : G.IsAcyclic := fun u c hc ↦ hemp.false (SimpleCycle.ofWalk c hc)
      exact ⟨G, hF, [], (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, rfl⟩⟩
    · have hpos : 0 < Nat.card (SimpleCycle G) := by rw [← cycleCount_eq_natCard, hm]; omega
      obtain ⟨γ⟩ := Nat.card_pos_iff.mp hpos |>.1
      obtain ⟨u, w, hc, _⟩ := γ.exists_ofWalk_eq
      cases hc_case : w with
      | nil =>
        have h3 := hc.three_le_length
        rw [hc_case, Walk.length_nil] at h3
        omega
      | @cons _ b _ hadj rest =>
        have hc' : (Walk.cons hadj rest).IsCycle := hc_case ▸ hc
        have hab_cyc : s(u, b) ∈ (cyclesSpanning G).edgeSet :=
          mem_edgeSet_cyclesSpanning_of_isCycle hc' (by simp)
        let U := G.connectedComponentMk u
        have huU : u ∈ U.supp := ConnectedComponent.connectedComponentMk_mem
        have hbU : b ∈ U.supp :=
          (ConnectedComponent.mem_supp_iff U b).mpr (ConnectedComponent.sound hadj.symm.reachable)
        have hlt_sum : ∑ D : G.ConnectedComponent, Nat.card (SimpleCycle (G.induce D.supp)) <
            ∑ _D : G.ConnectedComponent, (1 : ℕ) := by
          rw [← cycleCount_eq_sum_connectedComponent, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, ← componentCount_def]
          exact hlt
        obtain ⟨C, _, hC_lt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
        have hC_zero : Nat.card (SimpleCycle (G.induce C.supp)) = 0 := by omega
        have hC_acyc : (G.induce C.supp).IsAcyclic := fun v c' hc' ↦ by
          have hemp : IsEmpty (SimpleCycle (G.induce C.supp)) := by
            let _ : Fintype (SimpleCycle (G.induce C.supp)) := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at hC_zero
            exact hC_zero
          exact hemp.false (SimpleCycle.ofWalk c' hc')
        have hUC : U ≠ C := fun h ↦ by
          have hu_cyc : u ∈ cycleVerts G :=
            (mem_cycleVerts G u).mpr ⟨u, w, hc, Walk.start_mem_support _⟩
          have hu_sub := mem_cycleVerts_induce_of_mem (h ▸ huU) hu_cyc
          obtain ⟨_, c'', hc'', _⟩ := (mem_cycleVerts _ _).mp hu_sub
          exact hC_acyc c'' hc''
        obtain ⟨c, hcC⟩ := C.nonempty_supp
        obtain ⟨d, hcd⟩ := (isIsolateFree_iff G).mp hiso c
        have hdC : d ∈ C.supp :=
          (ConnectedComponent.mem_supp_iff C d).mpr
            ((ConnectedComponent.sound hcd.symm.reachable).trans
              ((ConnectedComponent.mem_supp_iff C c).mp hcC))
        let τ : TwoSwitch V := ⟨u, b, c, d⟩
        have hτ : τ.IsValid G := isValid_across_components hUC huU hbU hcC hdC hadj hcd
        have hp : IsPSwitch τ G := pswitchcaract_part3_of_cycle hG hτ (Or.inl hab_cyc)
        have hG'_pf : (τ.apply G).IsPseudoforest := ((isPSwitch_iff _ _).mp hp).2.2
        have hne_ac : G.connectedComponentMk u ≠ G.connectedComponentMk c := fun h ↦
          hUC (h.trans ((ConnectedComponent.mem_supp_iff C c).mp hcC))
        have hcomp_lt : componentCount (τ.apply G) < componentCount G :=
          componentCount_apply_lt_of_mem_cyclesSpanning hG hτ hab_cyc hne_ac
        have hd_eq : HasDegreeSeq (fun v ↦ (G.neighborSet v).ncard) (τ.apply G) :=
          τ.hasDegreeSeq_apply ((hasDegreeSeq_iff _ G).mpr fun _ ↦ rfl)
        have hzeta := (zeta_constant hG hG'_pf ((hasDegreeSeq_iff _ G).mpr fun _ ↦ rfl) hd_eq).2
        rw [zeta_def, zeta_def] at hzeta
        have hm_lt : cycleCount (τ.apply G) < m := by omega
        have hlt' : cycleCount (τ.apply G) < componentCount (τ.apply G) := by omega
        have hiso' : (τ.apply G).IsIsolateFree := by
          rw [isIsolateFree_iff]
          intro v
          have hvpos : 0 < ((τ.apply G).neighborSet v).ncard := by
            rw [(hasDegreeSeq_iff _ _).mp hd_eq v]
            exact (Set.ncard_pos (Set.toFinite _)).mpr ((isIsolateFree_iff G).mp hiso v)
          exact (Set.ncard_pos (Set.toFinite _)).mp hvpos
        obtain ⟨F, hF, θ, hθ⟩ := ih _ hm_lt (τ.apply G) rfl hG'_pf hiso' hlt'
        exact ⟨F, hF, τ :: θ, (isConstrainedSwitchSeq_cons _ _ _ τ θ).mpr ⟨hG, hτ, hθ⟩⟩

private def liftSubgraph (S : Set V) (H : SimpleGraph S) : SimpleGraph V where
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ ↦ hadj.ne rfl⟩

private lemma liftSubgraph_isPseudoforest [Finite V] {S : Set V} {H : SimpleGraph S}
    (hH : H.IsPseudoforest) : (liftSubgraph S H).IsPseudoforest := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype S := Fintype.ofFinite S
  rw [isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le]
  intro T
  let TS : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ T
  have hle_card : TS.card ≤ T.card := by
    let ι : TS → T := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hinj : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun t : T ↦ t.1) h))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective ι hinj
  have hH_le := isPseudoforest_iff_forall_finset_ncard_edgeSet_induce_le.mp hH TS
  rw [← ((liftSubgraph S H).induce (T : Set V)).coe_edgeFinset, Set.ncard_coe_finset]
  rw [← (H.induce (TS : Set S)).coe_edgeFinset, Set.ncard_coe_finset] at hH_le
  by_cases hTS : TS.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hTS
    let gFun : T → TS := fun v ↦
      if hv : v.1 ∈ S then ⟨⟨v.1, hv⟩, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)⟩ else ⟨x₀, hx₀⟩
    have hedge_le : ((liftSubgraph S H).induce (T : Set V)).edgeFinset.card ≤
        (H.induce (TS : Set S)).edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (Sym2.map gFun) ?_ ?_
      · intro e he
        induction e using Sym2.ind with | _ u v =>
          have he' : ∃ (huS : u.1 ∈ S) (hvS : v.1 ∈ S), H.Adj ⟨u.1, huS⟩ ⟨v.1, hvS⟩ :=
            mem_edgeFinset.mp he
          rcases he' with ⟨huS, hvS, hadj⟩
          rw [Finset.mem_coe, mem_edgeFinset, Sym2.map_mk, mem_edgeSet]
          change H.Adj (gFun u).1 (gFun v).1
          simp only [gFun, huS, hvS, ↓reduceDIte]
          exact hadj
      · intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with | _ u₂ v₂ =>
            rcases mem_edgeFinset.mp he₁ with ⟨hu₁, hv₁, _⟩
            rcases mem_edgeFinset.mp he₂ with ⟨hu₂, hv₂, _⟩
            have hu₁' : u₁.1 ∈ S := hu₁
            have hv₁' : v₁.1 ∈ S := hv₁
            have hu₂' : u₂.1 ∈ S := hu₂
            have hv₂' : v₂.1 ∈ S := hv₂
            rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
            simp only [gFun, hu₁', hv₁', hu₂', hv₂', ↓reduceDIte, Subtype.ext_iff] at heq
            rw [Sym2.eq_iff]
            exact heq.imp (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext h1, Subtype.ext h2⟩)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hTS
    have hemp : ((liftSubgraph S H).induce (T : Set V)).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ u v =>
        rcases mem_edgeFinset.mp he with ⟨huS, _, _⟩
        have hmem : (⟨u.1, huS⟩ : S) ∈ TS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
        rw [hTS] at hmem
        exact Finset.notMem_empty _ hmem
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma liftSubgraph_induce_eq {S : Set V} {G : SimpleGraph V}
    (hiso : ∀ v : V, v ∉ S → ∀ w : V, ¬ G.Adj v w) :
    liftSubgraph S (G.induce S) = G := by
  ext u v
  refine ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ?_⟩
  have hu : u ∈ S := by_contra fun hn ↦ hiso u hn v hadj
  have hv : v ∈ S := by_contra fun hn ↦ hiso v hn u hadj.symm
  exact ⟨hu, hv, hadj⟩

private lemma liftSubgraph_switch {S : Set V} {H : SimpleGraph S} {τ : TwoSwitch S}
    (hτ : τ.IsValid H) :
    let τV : TwoSwitch V := ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩
    τV.IsValid (liftSubgraph S H) ∧ τV.apply (liftSubgraph S H) = liftSubgraph S (τ.apply H) := by
  intro τV
  rcases (τ.isValid_iff H).mp hτ with ⟨h1, h2, h3, h4, h5, h6, e1, e2, n1, n2⟩
  have hτV : τV.IsValid (liftSubgraph S H) := by
    rw [TwoSwitch.isValid_iff]
    refine ⟨Subtype.coe_ne_coe.mpr h1, Subtype.coe_ne_coe.mpr h2, Subtype.coe_ne_coe.mpr h3,
      Subtype.coe_ne_coe.mpr h4, Subtype.coe_ne_coe.mpr h5, Subtype.coe_ne_coe.mpr h6,
      ⟨τ.a.2, τ.b.2, e1⟩, ⟨τ.c.2, τ.d.2, e2⟩, ?_, ?_⟩
    · rintro ⟨_, _, hadj⟩; exact n1 hadj
    · rintro ⟨_, _, hadj⟩; exact n2 hadj
  refine ⟨hτV, ?_⟩
  ext u v
  rw [τV.adj_apply_of_isValid hτV]
  constructor
  · rintro (⟨⟨hu, hv, huv⟩, hne1, hne2⟩ | h | h)
    · refine ⟨hu, hv, (τ.adj_apply_of_isValid hτ _ _).mpr (Or.inl ⟨huv, ?_, ?_⟩)⟩
      · intro heq; apply hne1
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)
      · intro heq; apply hne2
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨τ.a.2, τ.c.2, (τ.adj_apply_of_isValid hτ _ _).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨τ.c.2, τ.a.2, (τ.adj_apply_of_isValid hτ _ _).mpr (Or.inr (Or.inl Sym2.eq_swap))⟩
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨τ.b.2, τ.d.2, (τ.adj_apply_of_isValid hτ _ _).mpr (Or.inr (Or.inr rfl))⟩
      · exact ⟨τ.d.2, τ.b.2, (τ.adj_apply_of_isValid hτ _ _).mpr (Or.inr (Or.inr Sym2.eq_swap))⟩
  · rintro ⟨hu, hv, hadj⟩
    rw [τ.adj_apply_of_isValid hτ] at hadj
    rcases hadj with ⟨huv, hne1, hne2⟩ | h | h
    · refine Or.inl ⟨⟨hu, hv, huv⟩, ?_, ?_⟩
      · intro heq; apply hne1
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)
      · intro heq; apply hne2
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)
    · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine Or.inr (Or.inl (Sym2.eq_iff.mpr (Or.inl
          ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)))
      · refine Or.inr (Or.inl (Sym2.eq_iff.mpr (Or.inr
          ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)))
    · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine Or.inr (Or.inr (Sym2.eq_iff.mpr (Or.inl
          ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)))
      · refine Or.inr (Or.inr (Sym2.eq_iff.mpr (Or.inr
          ⟨congrArg Subtype.val hx, congrArg Subtype.val hy⟩)))

private lemma liftSubgraph_switchSeq [Finite V] {S : Set V} {H₁ H₂ : SimpleGraph S}
    {θ : List (TwoSwitch S)}
    (hθ : IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest H₁ H₂ θ) :
    IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest
      (liftSubgraph S H₁) (liftSubgraph S H₂)
      (θ.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩) := by
  induction θ generalizing H₁ with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil _ _ _).mp hθ with ⟨hpf, rfl⟩
    exact (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨liftSubgraph_isPseudoforest hpf, rfl⟩
  | cons τ θ ih =>
    rcases (isConstrainedSwitchSeq_cons _ _ _ τ θ).mp hθ with ⟨hpf, hτ, hrest⟩
    obtain ⟨hτV, happly⟩ := liftSubgraph_switch hτ
    rw [List.map_cons, isConstrainedSwitchSeq_cons]
    refine ⟨liftSubgraph_isPseudoforest hpf, hτV, ?_⟩
    rw [happly]
    exact ih hrest

private lemma isConstrainedSwitchSeq_mono {W : Type*} {P Q : SimpleGraph W → Prop}
    (hPQ : ∀ G, P G → Q G) {G H : SimpleGraph W} {θ : List (TwoSwitch W)}
    (hθ : IsConstrainedSwitchSeq P G H θ) : IsConstrainedSwitchSeq Q G H θ := by
  induction θ generalizing G with
  | nil =>
    rcases (isConstrainedSwitchSeq_nil _ _ _).mp hθ with ⟨hP, rfl⟩
    exact (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hPQ G hP, rfl⟩
  | cons τ θ ih =>
    rcases (isConstrainedSwitchSeq_cons _ _ _ τ θ).mp hθ with ⟨hP, hτ, hrest⟩
    exact (isConstrainedSwitchSeq_cons _ _ _ τ θ).mpr ⟨hPQ G hP, hτ, ih hrest⟩

private lemma isSwitchSeq_hasDegreeSeq {W : Type*} [Finite W] {d : W → ℕ}
    {G H : SimpleGraph W} {θ : List (TwoSwitch W)}
    (hθ : IsSwitchSeq G H θ) (hd : HasDegreeSeq d G) : HasDegreeSeq d H := by
  induction θ generalizing G with
  | nil => exact (isSwitchSeq_nil G H).mp hθ ▸ hd
  | cons τ θ ih =>
    exact ih ((isSwitchSeq_cons G H τ θ).mp hθ).2 (τ.hasDegreeSeq_apply hd)

/-- **Pseudoforest 2-Switch Transition Existence** (`\label{pseudoTransition}`, Section 6,
L773–783): any two finite pseudoforests `G` and `H` with the same degree sequence `d` can be
transformed into one another by a sequence of p-switches. -/
theorem exists_pSwitchSeq [Finite V] {d : V → ℕ} {G H : SimpleGraph V}
    (hG : G.IsPseudoforest) (hH : H.IsPseudoforest)
    (hdG : HasDegreeSeq d G) (hdH : HasDegreeSeq d H) :
    ∃ θ : List (TwoSwitch V), IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest G H θ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set V := {v : V | 0 < d v}
  let _ : Fintype S := Fintype.ofFinite S
  have hiso_zero : ∀ K : SimpleGraph V, HasDegreeSeq d K →
      ∀ v : V, v ∉ S → ∀ w : V, ¬ K.Adj v w := fun K hdK v hv w hvw ↦ by
    have hv0 : d v = 0 := by simpa [S] using hv
    have hnc : (K.neighborSet v).ncard = 0 := ((hasDegreeSeq_iff d K).mp hdK v).trans hv0
    have hpos := (Set.ncard_pos (K.neighborSet v).toFinite).mpr ⟨w, hvw⟩
    omega
  by_cases hSne : Nonempty S
  · let GS := G.induce S
    let HS := H.induce S
    let dS : S → ℕ := fun v ↦ d v.1
    have hdGS : HasDegreeSeq dS GS := (hasDegreeSeq_iff dS GS).mpr fun v ↦ by
      let f : GS.neighborSet v → G.neighborSet v.1 := fun w ↦ ⟨w.1.1, w.2⟩
      have hinj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet v.1 ↦ z.1) h))
      have hsurj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
        have hwS : w ∈ S := by
          by_contra hnot
          exact hiso_zero G hdG w hnot v.1 hw.symm
        exact ⟨⟨⟨w, hwS⟩, hw⟩, rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
        Nat.card_coe_set_eq, (hasDegreeSeq_iff d G).mp hdG v.1]
    have hdHS : HasDegreeSeq dS HS := (hasDegreeSeq_iff dS HS).mpr fun v ↦ by
      let f : HS.neighborSet v → H.neighborSet v.1 := fun w ↦ ⟨w.1.1, w.2⟩
      have hinj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : H.neighborSet v.1 ↦ z.1) h))
      have hsurj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
        have hwS : w ∈ S := by
          by_contra hnot
          exact hiso_zero H hdH w hnot v.1 hw.symm
        exact ⟨⟨⟨w, hwS⟩, hw⟩, rfl⟩
      rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
        Nat.card_coe_set_eq, (hasDegreeSeq_iff d H).mp hdH v.1]
    have hGS_pf : GS.IsPseudoforest := hG.induce S
    have hHS_pf : HS.IsPseudoforest := hH.induce S
    have hGS_iso : GS.IsIsolateFree := by
      rw [isIsolateFree_iff]
      intro v
      have hpos : 0 < (GS.neighborSet v).ncard := by
        rw [(hasDegreeSeq_iff dS GS).mp hdGS v]
        exact v.2
      exact (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hseqS : ∃ θ : List (TwoSwitch S),
        IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest GS HS θ := by
      have hz := zeta_nonneg hGS_pf
      rw [zeta_def] at hz
      rcases eq_or_lt_of_le (Int.ofNat_le.mp (sub_nonneg.mp hz)) with heq_cyc | hlt_cyc
      · have heq_cyc' : cycleCount HS = componentCount HS :=
          (coro_ciclos hGS_pf hHS_pf hdGS hdHS).mp heq_cyc
        obtain ⟨U, hU, θ₁, hθ₁⟩ := pseudo_to_unic hGS_pf heq_cyc
        obtain ⟨U', hU', θ₂, hθ₂⟩ := pseudo_to_unic hHS_pf heq_cyc'
        have hdU : HasDegreeSeq dS U := isSwitchSeq_hasDegreeSeq hθ₁.isSwitchSeq hdGS
        have hdU' : HasDegreeSeq dS U' := isSwitchSeq_hasDegreeSeq hθ₂.isSwitchSeq hdHS
        obtain ⟨θ_mid, hθ_mid⟩ := exists_uSwitchSeq hU hU' hdU hdU'
        have hθ_mid' : IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest U U' θ_mid :=
          isConstrainedSwitchSeq_mono (fun K hK ↦ hK.isPseudoforest) hθ_mid
        exact ⟨θ₁ ++ θ_mid ++ θ₂.reverse.map TwoSwitch.inv,
          (hθ₁.append hθ_mid').append hθ₂.reverse⟩
      · have hlt_cyc' : cycleCount HS < componentCount HS :=
          (cycleCount_lt_componentCount_iff hGS_pf hHS_pf hdGS hdHS).mp hlt_cyc
        have hHS_iso : HS.IsIsolateFree := by
          rw [isIsolateFree_iff]
          intro v
          have hpos : 0 < (HS.neighborSet v).ncard := by
            rw [(hasDegreeSeq_iff dS HS).mp hdHS v]
            exact v.2
          exact (Set.ncard_pos (Set.toFinite _)).mp hpos
        obtain ⟨F, hF, θ₁, hθ₁⟩ := pseudo_to_forest hGS_pf hGS_iso hlt_cyc
        obtain ⟨F', hF', θ₂, hθ₂⟩ := pseudo_to_forest hHS_pf hHS_iso hlt_cyc'
        have hdF : HasDegreeSeq dS F := isSwitchSeq_hasDegreeSeq hθ₁.isSwitchSeq hdGS
        have hdF' : HasDegreeSeq dS F' := isSwitchSeq_hasDegreeSeq hθ₂.isSwitchSeq hdHS
        obtain ⟨θ_mid, hθ_mid⟩ := exists_fSwitchSeq hF hF' hdF hdF'
        have hθ_mid' : IsConstrainedSwitchSeq SimpleGraph.IsPseudoforest F F' θ_mid :=
          isConstrainedSwitchSeq_mono (fun _ hK ↦ hK.isPseudoforest) hθ_mid
        exact ⟨θ₁ ++ θ_mid ++ θ₂.reverse.map TwoSwitch.inv,
          (hθ₁.append hθ_mid').append hθ₂.reverse⟩
    obtain ⟨θS, hθS⟩ := hseqS
    refine ⟨θS.map fun τ ↦ ⟨τ.a.1, τ.b.1, τ.c.1, τ.d.1⟩, ?_⟩
    have hlifted := liftSubgraph_switchSeq hθS
    rwa [liftSubgraph_induce_eq (hiso_zero G hdG), liftSubgraph_induce_eq (hiso_zero H hdH)]
      at hlifted
  · rw [not_nonempty_iff] at hSne
    have hG_bot : G = ⊥ := by
      ext u v
      exact ⟨fun h ↦ False.elim (hiso_zero G hdG u (fun hu ↦ hSne.false ⟨u, hu⟩) v h),
        False.elim⟩
    have hH_bot : H = ⊥ := by
      ext u v
      exact ⟨fun h ↦ False.elim (hiso_zero H hdH u (fun hu ↦ hSne.false ⟨u, hu⟩) v h),
        False.elim⟩
    subst hG_bot; subst hH_bot
    exact ⟨[], (isConstrainedSwitchSeq_nil _ _ _).mpr ⟨hG, rfl⟩⟩

/-- Unconditional preconnectedness of the pseudoforest realization graph $\mathcal{P}(d)$ for
every degree sequence `d` on a finite vertex type `V`. -/
theorem pseudoforestRealizationGraph_preconnected [Finite V] (d : V → ℕ) :
    (pseudoforestRealizationGraph d).Preconnected := fun G H ↦
  (exists_pSwitchSeq G.2 H.2 G.1.2 H.1.2).choose_spec.reachable_constrainedRealizationGraph

/-- **Theorem `\label{pseudoTransition}`** (Section 6, L773–783): whenever `d` has at least one
pseudoforest realization, the pseudoforest realization graph $\mathcal{P}(d)$ is connected. -/
theorem pseudoforestRealizationGraph_connected [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.IsPseudoforest)] :
    (pseudoforestRealizationGraph d).Connected :=
  ⟨pseudoforestRealizationGraph_preconnected d⟩

/-- Paper-label alias for Theorem `\label{pseudoTransition}`. -/
theorem pseudoTransition [Finite V] (d : V → ℕ)
    [Nonempty (ConstrainedRealization d SimpleGraph.IsPseudoforest)] :
    (pseudoforestRealizationGraph d).Connected :=
  pseudoforestRealizationGraph_connected d

end PseudoforestTransition

end Papers.arxiv_2603_07439
