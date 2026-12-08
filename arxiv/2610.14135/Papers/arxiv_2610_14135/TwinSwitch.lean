module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Twin Pairs and Component Switches for Two-Token Graphs

Formalization under standard Lean axioms of Section 4 ("Twin pairs and component switches") of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

- `\label{def:component-switch}`: `IsTwinTwoCut`, `twinTwoCuts`, `CutComponentPair`, transport
  (`mapTwinTwoCut`, `mapComponent`, `mapCutComponentPair`), and `componentSwitch` (`\tau_{S, C}`).
- `\label{cor:component-switches}`: `componentSwitch_image_tokenEdgeSet`,
  `componentSwitch_mem_tokenEdgeSet_iff`, `componentSwitch_image_tokenEdgeStar`
  (`\eqref{eq:outside-star-invariance}`), `componentSwitch_conj`, and `componentSwitch_mul_conj`
  (`\eqref{eq:switch-conjugation}`).
- `\label{lem:cut-compatibility}`: `disjoint_of_isTwinTwoCut_ne`,
  `cycleGraph_four_of_separates_twinTwoCut`, `same_component_of_ne_of_five_le_card`, and
  `componentSwitch_commute`.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Twin 2-Cuts, Cut-Component Pairs, and Isomorphism Transport -/

section TwinTwoCuts

variable {V W K : Type*}

private lemma twoToken_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (P : {s : Finset V // s.card = 2}) :
    (σ.twoToken P).1 = P.1.map σ.toEquiv.toEmbedding :=
  Iso.tokenGraph_apply_val σ 2 P

private lemma mem_twoToken_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    {P : {s : Finset V // s.card = 2}} {w : W} :
    w ∈ (σ.twoToken P).1 ↔ ∃ v ∈ P.1, σ v = w := by
  rw [twoToken_apply_val σ P]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]

private lemma twoToken_tokenPair {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    {x y : V} (hxy : x ≠ y) : σ.twoToken (tokenPair hxy) = tokenPair (σ.injective.ne hxy) :=
  tokenGraph_two_apply_tokenPair σ hxy

private lemma isTwins_adj_iff {G : SimpleGraph V} {a b z : V} (h : G.IsTwin a b)
    (hza : z ≠ a) (hzb : z ≠ b) : G.Adj a z ↔ G.Adj b z :=
  ((isTwin_iff_forall_adj_of_ne G a b).mp h).2 z hza hzb

/-- A `2`-element vertex subset `S` is a **twin `2`-cut** of `G` when its two vertices are twins
and deleting `S` yields a graph with at least two connected components. -/
def IsTwinTwoCut (G : SimpleGraph V) (S : {s : Finset V // s.card = 2}) : Prop :=
  ∃ (a b : V) (hab : a ≠ b), S = tokenPair hab ∧ G.IsTwin a b ∧
    Nontrivial (G.induce (S.1 : Set V)ᶜ).ConnectedComponent

/-- Definitional unfolding of `IsTwinTwoCut`. -/
theorem isTwinTwoCut_def (G : SimpleGraph V) :
    IsTwinTwoCut G = fun S ↦ ∃ (a b : V) (hab : a ≠ b), S = tokenPair hab ∧ G.IsTwin a b ∧
      Nontrivial (G.induce (S.1 : Set V)ᶜ).ConnectedComponent := by rfl

/-- Characterization of `IsTwinTwoCut G S`. -/
theorem isTwinTwoCut_iff (G : SimpleGraph V) (S : {s : Finset V // s.card = 2}) :
    IsTwinTwoCut G S ↔ ∃ (a b : V) (hab : a ≠ b), S = tokenPair hab ∧ G.IsTwin a b ∧
      Nontrivial (G.induce (S.1 : Set V)ᶜ).ConnectedComponent := by rfl

/-- Every twin `2`-cut has the form `tokenPair hab` for twin vertices `a ≠ b`. -/
theorem IsTwinTwoCut.exists_tokenPair_eq {G : SimpleGraph V} {S : {s : Finset V // s.card = 2}}
    (hS : IsTwinTwoCut G S) :
    ∃ (a b : V) (hab : a ≠ b), S = tokenPair hab ∧ G.IsTwin a b := by
  obtain ⟨a, b, hab, h1, h2, _⟩ := hS; exact ⟨a, b, hab, h1, h2⟩

/-- Deleting a twin `2`-cut leaves at least two connected components. -/
theorem IsTwinTwoCut.nontrivial {G : SimpleGraph V} {S : {s : Finset V // s.card = 2}}
    (hS : IsTwinTwoCut G S) : Nontrivial (G.induce (S.1 : Set V)ᶜ).ConnectedComponent := by
  obtain ⟨_, _, _, _, _, h⟩ := hS; exact h

/-- Any ordered representation `S = tokenPair hab` of a twin `2`-cut yields `G.IsTwin a b`. -/
theorem IsTwinTwoCut.isTwins_of_eq_tokenPair {G : SimpleGraph V}
    {S : {s : Finset V // s.card = 2}} (hS : IsTwinTwoCut G S)
    {a b : V} (hab : a ≠ b) (h : S = tokenPair hab) : G.IsTwin a b := by
  obtain ⟨c, d, hcd, hSc, htw, _⟩ := hS
  have heq : tokenPair hab = tokenPair hcd := h.symm.trans hSc
  rw [tokenPair_eq_iff hab hcd] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [htw, htw.symm]

/-- Any two distinct vertices of a twin `2`-cut `S` satisfy `S = tokenPair huv` and
`G.IsTwin u v`. -/
theorem IsTwinTwoCut.isTwins_of_mem {G : SimpleGraph V} {S : {s : Finset V // s.card = 2}}
    (hS : IsTwinTwoCut G S) {u v : V} (hu : u ∈ S.1) (hv : v ∈ S.1) (huv : u ≠ v) :
    S = tokenPair huv ∧ G.IsTwin u v := by
  classical
  have hsub : ({u, v} : Finset V) ⊆ S.1 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hS_eq : S = tokenPair huv := Subtype.ext <| by
    rw [val_tokenPair huv]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, S.2])).symm
  exact ⟨hS_eq, hS.isTwins_of_eq_tokenPair huv hS_eq⟩

private noncomputable def swapPairFun (a b x : V) : V :=
  let _ := Classical.propDecidable; if x = a then b else if x = b then a else x

private lemma swapPairFun_left (a b : V) : swapPairFun a b a = b := by
  classical simp [swapPairFun]
private lemma swapPairFun_right {a b : V} (hab : a ≠ b) : swapPairFun a b b = a := by
  classical simp [swapPairFun, hab.symm]
private lemma swapPairFun_of_ne {a b x : V} (hxa : x ≠ a) (hxb : x ≠ b) :
    swapPairFun a b x = x := by classical simp [swapPairFun, hxa, hxb]
private lemma swapPairFun_comm (a b x : V) : swapPairFun a b x = swapPairFun b a x := by
  classical simp only [swapPairFun]; split_ifs <;> simp_all
private lemma swapPairFun_involutive (a b : V) : Function.Involutive (swapPairFun a b) := by
  intro x; classical simp only [swapPairFun]; split_ifs <;> simp_all

/-- Swapping a twin pair `a, b` induces an automorphism `G ≃g G`. -/
noncomputable def twinPairSwapIso {G : SimpleGraph V} {a b : V} (h : G.IsTwin a b) : G ≃g G where
  toFun := swapPairFun a b
  invFun := swapPairFun a b
  left_inv := swapPairFun_involutive a b
  right_inv := swapPairFun_involutive a b
  map_rel_iff' := by
    suffices imp : ∀ {x y : V}, G.Adj x y → G.Adj (swapPairFun a b x) (swapPairFun a b y) by
      intro x y; refine ⟨fun h' ↦ ?_, imp⟩
      change G.Adj (swapPairFun a b x) (swapPairFun a b y) at h'
      have h'' := imp h'; rwa [swapPairFun_involutive a b x, swapPairFun_involutive a b y] at h''
    intro x y hxy
    by_cases hxa : x = a
    · rw [hxa, swapPairFun_left]
      by_cases hyb : y = b
      · rw [hyb, swapPairFun_right h.ne]; exact (hxa ▸ hyb ▸ hxy).symm
      · have hya : y ≠ a := fun e ↦ G.loopless.irrefl x ((e.trans hxa.symm) ▸ hxy)
        rw [swapPairFun_of_ne hya hyb]; exact (isTwins_adj_iff h hya hyb).mp (hxa ▸ hxy)
    · by_cases hxb : x = b
      · rw [hxb, swapPairFun_right h.ne]
        by_cases hya : y = a
        · rw [hya, swapPairFun_left]; exact (hxb ▸ hya ▸ hxy).symm
        · have hyb : y ≠ b := fun e ↦ G.loopless.irrefl x ((e.trans hxb.symm) ▸ hxy)
          rw [swapPairFun_of_ne hya hyb]; exact (isTwins_adj_iff h hya hyb).mpr (hxb ▸ hxy)
      · rw [swapPairFun_of_ne hxa hxb]
        by_cases hya : y = a
        · rw [hya, swapPairFun_left]; exact ((isTwins_adj_iff h hxa hxb).mp (hya ▸ hxy).symm).symm
        · by_cases hyb : y = b
          · rw [hyb, swapPairFun_right h.ne]
            exact ((isTwins_adj_iff h hxa hxb).mpr (hyb ▸ hxy).symm).symm
          · rw [swapPairFun_of_ne hya hyb]; exact hxy

@[simp] theorem twinPairSwapIso_apply_left {G : SimpleGraph V} {a b : V} (h : G.IsTwin a b) :
    twinPairSwapIso h a = b := swapPairFun_left a b

@[simp] theorem twinPairSwapIso_apply_right {G : SimpleGraph V} {a b : V} (h : G.IsTwin a b) :
    twinPairSwapIso h b = a := swapPairFun_right h.ne

/-- `twinPairSwapIso` fixes vertices outside `{a, b}`. -/
theorem twinPairSwapIso_apply_of_ne {G : SimpleGraph V} {a b x : V} (h : G.IsTwin a b)
    (hxa : x ≠ a) (hxb : x ≠ b) : twinPairSwapIso h x = x := swapPairFun_of_ne hxa hxb

/-- The set `Q₂(G)` of unordered twin `2`-cuts of `G`. -/
def twinTwoCuts (G : SimpleGraph V) : Set {s : Finset V // s.card = 2} := {S | IsTwinTwoCut G S}

/-- Definitional unfolding of `twinTwoCuts`. -/
theorem twinTwoCuts_def (G : SimpleGraph V) : twinTwoCuts G = {S | IsTwinTwoCut G S} := by rfl

@[simp] theorem mem_twinTwoCuts_iff (G : SimpleGraph V) (S : {s : Finset V // s.card = 2}) :
    S ∈ twinTwoCuts G ↔ IsTwinTwoCut G S := by rfl

/-- The index set `I_G = {(S, C) : S ∈ Q₂(G), C ∈ π₀(G - S)}` of cut-component pairs. -/
abbrev CutComponentPair (G : SimpleGraph V) :=
  Σ S : twinTwoCuts G, (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent

/-- A graph isomorphism `σ : G ≃g H` maps `(S.1 : Set V)ᶜ` bijectively onto
`((σ.twoToken S).1 : Set W)ᶜ`. -/
theorem bijOn_compl_twoToken {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : {s : Finset V // s.card = 2}) :
    Set.BijOn σ (S.1 : Set V)ᶜ ((σ.twoToken S).1 : Set W)ᶜ :=
  ⟨fun _ hx hm ↦ hx (by
    obtain ⟨_, hz, hzx⟩ := (mem_twoToken_iff σ).mp hm; exact σ.injective hzx ▸ hz),
    σ.injective.injOn, fun y hy ↦
    ⟨σ.symm y, fun hm ↦ hy ((mem_twoToken_iff σ).mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩),
      σ.apply_symm_apply y⟩⟩

private lemma isTwins_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) {a b : V} :
    H.IsTwin (σ a) (σ b) ↔ G.IsTwin a b :=
  σ.isTwin_iff a b

/-- Graph isomorphisms preserve and reflect twin `2`-cuts via `Iso.twoToken`. -/
theorem isTwinTwoCut_twoToken_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : {s : Finset V // s.card = 2}) :
    IsTwinTwoCut H (σ.twoToken S) ↔ IsTwinTwoCut G S := by
  constructor
  · rintro ⟨a', b', hab', hS', htw', hnt'⟩
    let e := (σ.induce (bijOn_compl_twoToken σ S)).connectedComponentEquiv
    obtain ⟨c₁, c₂, hne⟩ := @exists_pair_ne _ hnt'
    refine ⟨σ.symm a', σ.symm b', σ.symm.injective.ne hab', ?_, ?_,
      ⟨⟨e.symm c₁, e.symm c₂, e.symm.injective.ne hne⟩⟩⟩
    · apply σ.twoToken.injective; rw [hS', twoToken_tokenPair]
      exact Subtype.ext <| by ext w; simp [mem_tokenPair_iff, σ.apply_symm_apply]
    · rw [← isTwins_map_iff σ]; simpa [σ.apply_symm_apply] using htw'
  · rintro ⟨a, b, hab, rfl, htw, hnt⟩
    let e := (σ.induce (bijOn_compl_twoToken σ (tokenPair hab))).connectedComponentEquiv
    obtain ⟨c₁, c₂, hne⟩ := @exists_pair_ne _ hnt
    exact ⟨σ a, σ b, σ.injective.ne hab, twoToken_tokenPair σ hab,
      (isTwins_map_iff σ).mpr htw, ⟨⟨e c₁, e c₂, e.injective.ne hne⟩⟩⟩

/-- Equivalence `twinTwoCuts G ≃ twinTwoCuts H` induced by a graph isomorphism `σ : G ≃g H`. -/
def mapTwinTwoCut {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) :
    twinTwoCuts G ≃ twinTwoCuts H where
  toFun S := ⟨σ.twoToken S.1, (isTwinTwoCut_twoToken_iff σ S.1).mpr S.2⟩
  invFun T := ⟨σ.twoToken.symm T.1, by
    have hs : σ.symm.twoToken = σ.twoToken.symm := Iso.tokenGraph_symm σ 2
    rw [← hs]; exact (isTwinTwoCut_twoToken_iff σ.symm T.1).mpr T.2⟩
  left_inv S := Subtype.ext (σ.twoToken.symm_apply_apply S.1)
  right_inv T := Subtype.ext (σ.twoToken.apply_symm_apply T.1)

@[simp] theorem mapTwinTwoCut_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) : (mapTwinTwoCut σ S).1 = σ.twoToken S.1 := by rfl

@[simp] theorem mapTwinTwoCut_symm {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) :
    (mapTwinTwoCut σ).symm = mapTwinTwoCut σ.symm :=
  Equiv.ext fun T ↦ Subtype.ext (congrArg (fun f ↦ f T.1) (Iso.tokenGraph_symm σ 2).symm)

@[simp] theorem mapTwinTwoCut_refl (G : SimpleGraph V) :
    mapTwinTwoCut (Iso.refl : G ≃g G) = Equiv.refl (twinTwoCuts G) :=
  Equiv.ext fun S ↦ Subtype.ext (congrArg (fun f ↦ f S.1) (Iso.tokenGraph_refl G 2))

@[simp] theorem mapTwinTwoCut_trans {G : SimpleGraph V} {H : SimpleGraph W} {M : SimpleGraph K}
    (σ : G ≃g H) (τ : H ≃g M) :
    mapTwinTwoCut (σ.trans τ) = (mapTwinTwoCut σ).trans (mapTwinTwoCut τ) :=
  Equiv.ext fun S ↦ Subtype.ext (congrArg (fun f ↦ f S.1) (Iso.tokenGraph_trans σ τ 2))

/-- Membership in `((mapTwinTwoCut σ S).1.1 : Set W)ᶜ` for `σ x`. -/
theorem mem_compl_mapTwinTwoCut_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (x : V) :
    σ x ∈ ((mapTwinTwoCut σ S).1.1 : Set W)ᶜ ↔ x ∈ (S.1.1 : Set V)ᶜ := by
  simp only [Set.mem_compl_iff, Finset.mem_coe, mapTwinTwoCut_apply_val, mem_twoToken_iff]
  exact not_congr ⟨fun ⟨z, hz, hzx⟩ ↦ σ.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Equivalence between connected components of `G - S` and `H - σ(S)` induced by `σ : G ≃g H`.
-/
def mapComponentEquiv {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) (S : twinTwoCuts G) :
    (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent ≃
      (H.induce ((mapTwinTwoCut σ S).1.1 : Set W)ᶜ).ConnectedComponent :=
  (σ.induce (bijOn_compl_twoToken σ S.1)).connectedComponentEquiv

/-- Action of a graph isomorphism `σ : G ≃g H` on components of `G - S`. -/
def mapComponent {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    (H.induce ((mapTwinTwoCut σ S).1.1 : Set W)ᶜ).ConnectedComponent :=
  mapComponentEquiv σ S C

@[simp] theorem mapComponentEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    mapComponentEquiv σ S C = mapComponent σ S C := by rfl

@[simp] theorem mapComponent_mk {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) {x : V} (hx : x ∉ S.1.1) :
    mapComponent σ S ((G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hx⟩) =
      (H.induce ((mapTwinTwoCut σ S).1.1 : Set W)ᶜ).connectedComponentMk
        ⟨σ x, (mem_compl_mapTwinTwoCut_iff σ S x).mpr hx⟩ := by rfl

private lemma cutComponentPair_eq {G : SimpleGraph V} {S₁ S₂ : twinTwoCuts G} (hS : S₁ = S₂)
    {x : V} (hx₁ : x ∉ S₁.1.1) (hx₂ : x ∉ S₂.1.1) :
    (⟨S₁, (G.induce (S₁.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hx₁⟩⟩ : CutComponentPair G) =
      ⟨S₂, (G.induce (S₂.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hx₂⟩⟩ := by subst hS; rfl

private lemma mapCutComponentPair_inv_self {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (p : CutComponentPair G) :
    (⟨mapTwinTwoCut σ.symm (mapTwinTwoCut σ p.1),
      mapComponent σ.symm (mapTwinTwoCut σ p.1) (mapComponent σ p.1 p.2)⟩ :
        CutComponentPair G) = p := by
  rcases p with ⟨S, C⟩; refine C.ind fun ⟨x, hx⟩ ↦ ?_
  have hS : mapTwinTwoCut σ.symm (mapTwinTwoCut σ S) = S := by
    rw [← mapTwinTwoCut_symm]; exact (mapTwinTwoCut σ).symm_apply_apply S
  have hx' := (mem_compl_mapTwinTwoCut_iff σ S x).mpr hx
  have hx'' := (mem_compl_mapTwinTwoCut_iff σ.symm _ (σ x)).mpr hx'
  rw [mapComponent_mk σ S hx, mapComponent_mk σ.symm _ hx']
  have hmem : x ∉ (mapTwinTwoCut σ.symm (mapTwinTwoCut σ S)).1.1 := σ.symm_apply_apply x ▸ hx''
  rw [show (⟨σ.symm (σ x), hx''⟩ :
      ↥((mapTwinTwoCut σ.symm (mapTwinTwoCut σ S)).1.1 : Set V)ᶜ) = ⟨x, hmem⟩ from
    Subtype.ext (σ.symm_apply_apply x)]
  exact cutComponentPair_eq hS hmem hx

/-- Equivalence `CutComponentPair G ≃ CutComponentPair H` induced by `σ : G ≃g H`. -/
def mapCutComponentPair {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) :
    CutComponentPair G ≃ CutComponentPair H where
  toFun p := ⟨mapTwinTwoCut σ p.1, mapComponent σ p.1 p.2⟩
  invFun q := ⟨mapTwinTwoCut σ.symm q.1, mapComponent σ.symm q.1 q.2⟩
  left_inv := mapCutComponentPair_inv_self σ
  right_inv := mapCutComponentPair_inv_self σ.symm

@[simp] theorem mapCutComponentPair_apply {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    mapCutComponentPair σ ⟨S, C⟩ = ⟨mapTwinTwoCut σ S, mapComponent σ S C⟩ := by rfl

@[simp] theorem mapCutComponentPair_symm {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H) :
    (mapCutComponentPair σ).symm = mapCutComponentPair σ.symm := Equiv.ext fun _ ↦ rfl

@[simp] theorem mapCutComponentPair_refl (G : SimpleGraph V) :
    mapCutComponentPair (Iso.refl : G ≃g G) = Equiv.refl (CutComponentPair G) := by
  refine Equiv.ext fun ⟨S, C⟩ ↦ C.ind fun ⟨x, hx⟩ ↦ ?_
  rw [mapCutComponentPair_apply, mapComponent_mk (Iso.refl : G ≃g G) S hx]
  exact cutComponentPair_eq (by simp) _ hx

@[simp] theorem mapCutComponentPair_trans {G : SimpleGraph V} {H : SimpleGraph W}
    {M : SimpleGraph K} (σ : G ≃g H) (τ : H ≃g M) :
    mapCutComponentPair (σ.trans τ) =
      (mapCutComponentPair σ).trans (mapCutComponentPair τ) := by
  refine Equiv.ext fun ⟨S, C⟩ ↦ C.ind fun ⟨x, hx⟩ ↦ ?_
  have hx1 := (mem_compl_mapTwinTwoCut_iff σ S x).mpr hx
  rw [Equiv.trans_apply, mapCutComponentPair_apply, mapCutComponentPair_apply,
    mapCutComponentPair_apply, mapComponent_mk (σ.trans τ) S hx,
    mapComponent_mk σ S hx, mapComponent_mk τ (mapTwinTwoCut σ S) hx1]
  exact cutComponentPair_eq (by simp) _ _

end TwinTwoCuts

/-! ### 2. Component Switches -/

section ComponentSwitch

variable {V W : Type*}

/-- Canonical graph automorphism of `G` swapping the two vertices of a twin `2`-cut `S` and
fixing every vertex outside `S`. -/
noncomputable def cutSwapIso {G : SimpleGraph V} (S : twinTwoCuts G) : G ≃g G :=
  twinPairSwapIso (S.2.choose_spec.choose_spec.choose_spec.2.1 : G.IsTwin _ _)

private lemma swapIso_eq_swapPairFun {G : SimpleGraph V} {x y a b : V} (hxy : x ≠ y) (hab : a ≠ b)
    (heq : tokenPair hxy = tokenPair hab) (htw : G.IsTwin x y) (v : V) :
    twinPairSwapIso htw v = swapPairFun a b v := by
  rw [tokenPair_eq_iff hxy hab] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, swapPairFun_comm x y v]

private theorem cutSwapIso_eq_swapFun {G : SimpleGraph V} (S : twinTwoCuts G) {a b : V}
    (hab : a ≠ b) (hS : S.1 = tokenPair hab) (v : V) : cutSwapIso S v = swapPairFun a b v :=
  swapIso_eq_swapPairFun S.2.choose_spec.choose_spec.choose hab
    (S.2.choose_spec.choose_spec.choose_spec.1.symm.trans hS)
    S.2.choose_spec.choose_spec.choose_spec.2.1 v

/-- `cutSwapIso S` fixes every vertex outside `S`. -/
theorem cutSwapIso_apply_of_notMem {G : SimpleGraph V} (S : twinTwoCuts G) {v : V}
    (hv : v ∉ S.1.1) : cutSwapIso S v = v := by
  obtain ⟨a, b, hab, hS, _⟩ := S.2.exists_tokenPair_eq
  rw [cutSwapIso_eq_swapFun S hab hS]
  exact swapPairFun_of_ne (fun h ↦ hv (hS ▸ (mem_tokenPair_iff hab).mpr (.inl h)))
    (fun h ↦ hv (hS ▸ (mem_tokenPair_iff hab).mpr (.inr h)))

/-- `cutSwapIso S` preserves membership in `S.1.1`. -/
theorem IsTwinTwoCut.mem_cut_swap_equiv {G : SimpleGraph V} (S : twinTwoCuts G) (v : V) :
    cutSwapIso S v ∈ S.1.1 ↔ v ∈ S.1.1 := by
  obtain ⟨a, b, hab, hS, _⟩ := S.2.exists_tokenPair_eq
  rw [cutSwapIso_eq_swapFun S hab hS, hS]
  rcases eq_or_ne v a with rfl | hva
  · simp [swapPairFun_left]
  · rcases eq_or_ne v b with rfl | hvb
    · simp [swapPairFun_right hab]
    · simp [swapPairFun_of_ne hva hvb]

/-- `cutSwapIso S` is an involution. -/
theorem cutSwapIso_involutive {G : SimpleGraph V} (S : twinTwoCuts G) :
    Function.Involutive (cutSwapIso S) := fun v ↦ by
  obtain ⟨a, b, hab, hS, _⟩ := S.2.exists_tokenPair_eq
  simp only [cutSwapIso_eq_swapFun S hab hS]; exact swapPairFun_involutive a b v

@[simp] theorem cutSwapIso_symm {G : SimpleGraph V} (S : twinTwoCuts G) :
    (cutSwapIso S).symm = cutSwapIso S := by
  ext v; exact (cutSwapIso S).symm_apply_eq.mpr (cutSwapIso_involutive S v).symm

@[simp] theorem cutSwapIso_twoToken_apply_apply {G : SimpleGraph V} (S : twinTwoCuts G)
    (P : {s : Finset V // s.card = 2}) :
    (cutSwapIso S).twoToken ((cutSwapIso S).twoToken P) = P := by
  have h : (cutSwapIso S).trans (cutSwapIso S) = Iso.refl := by
    ext v; exact cutSwapIso_involutive S v
  exact congrArg (fun f ↦ f P)
    ((Iso.tokenGraph_trans (cutSwapIso S) (cutSwapIso S) 2).symm.trans
      (h ▸ Iso.tokenGraph_refl G 2))

/-- Conjugation of `cutSwapIso` by a graph isomorphism `σ : G ≃g H`. -/
theorem cutSwapIso_map_apply {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (v : V) :
    σ (cutSwapIso S v) = cutSwapIso (mapTwinTwoCut σ S) (σ v) := by
  classical
  obtain ⟨a, b, hab, hS, _⟩ := S.2.exists_tokenPair_eq
  have hS' : (mapTwinTwoCut σ S).1 = tokenPair (σ.injective.ne hab) := by
    rw [mapTwinTwoCut_apply_val, hS, twoToken_tokenPair]
  rw [cutSwapIso_eq_swapFun S hab hS, cutSwapIso_eq_swapFun (mapTwinTwoCut σ S) _ hS']
  simp only [swapPairFun, σ.injective.eq_iff]; split_ifs <;> rfl

private lemma cutSwapIso_pair_mem {G : SimpleGraph V} (S : twinTwoCuts G) {u : V}
    (huS : u ∈ S.1.1) :
    ∃ huv : u ≠ cutSwapIso S u,
      cutSwapIso S u ∈ S.1.1 ∧ S.1 = tokenPair huv ∧ G.IsTwin u (cutSwapIso S u) := by
  obtain ⟨a, b, hab, hS, _⟩ := S.2.exists_tokenPair_eq
  have hvS := (IsTwinTwoCut.mem_cut_swap_equiv S u).mpr huS
  have huv : u ≠ cutSwapIso S u := by
    have hu : u = a ∨ u = b := by rwa [hS, mem_tokenPair_iff] at huS
    rcases hu with rfl | rfl <;> rw [cutSwapIso_eq_swapFun S hab hS]
    · simp [swapPairFun_left, hab]
    · simp [swapPairFun_right hab, hab.symm]
  exact ⟨huv, hvS, S.2.isTwins_of_mem huS hvS huv⟩

private def SwitchActsOn (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    (P : {s : Finset V // s.card = 2}) : Prop :=
  ∃ (u x : V) (hux : u ≠ x), u ∈ S.1.1 ∧ ∃ (hxS : x ∉ S.1.1),
    (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩ = C ∧ P = tokenPair hux

private lemma switchActsOn_twoToken_cutSwap_iff {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2}) :
    SwitchActsOn G S C ((cutSwapIso S).twoToken P) ↔ SwitchActsOn G S C P := by
  suffices h : ∀ Q, SwitchActsOn G S C Q → SwitchActsOn G S C ((cutSwapIso S).twoToken Q) from
    ⟨fun hQ ↦ cutSwapIso_twoToken_apply_apply S P ▸ h ((cutSwapIso S).twoToken P) hQ, h P⟩
  rintro Q ⟨u, x, hux, huS, hxS, hC, rfl⟩
  have hsx := cutSwapIso_apply_of_notMem S hxS
  refine ⟨cutSwapIso S u, x, by simpa [hsx] using (cutSwapIso S).injective.ne hux,
    (IsTwinTwoCut.mem_cut_swap_equiv S u).mpr huS, hxS, hC, ?_⟩
  rw [twoToken_tokenPair]; simp [hsx]

private noncomputable def componentSwitchFun (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    (P : {s : Finset V // s.card = 2}) : {s : Finset V // s.card = 2} :=
  let _ := Classical.propDecidable
  if SwitchActsOn G S C P then (cutSwapIso S).twoToken P else P

private lemma componentSwitchFun_involutive (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    Function.Involutive (componentSwitchFun G S C) := fun P ↦ by
  classical
  by_cases h1 : SwitchActsOn G S C P
  · simp [componentSwitchFun, h1, (switchActsOn_twoToken_cutSwap_iff S C P).mpr h1]
  · simp [componentSwitchFun, h1]

private lemma componentSwitchFun_adj_imp_aux {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    {P Q : {s : Finset V // s.card = 2}} (hadj : G.twoTokenGraph.Adj P Q)
    (hP : SwitchActsOn G S C P) (hQ : ¬ SwitchActsOn G S C Q) :
    G.twoTokenGraph.Adj ((cutSwapIso S).twoToken P) Q := by
  classical
  obtain ⟨u, x, hux, huS, hxS, hC, rfl⟩ := hP
  obtain ⟨huv, hvS, hS_pair, htw_uv⟩ := cutSwapIso_pair_mem S huS
  let v := cutSwapIso S u
  have hvx : v ≠ x := fun h ↦ hxS (h ▸ hvS)
  have hswapP : (cutSwapIso S).twoToken (tokenPair hux) = tokenPair hvx := by
    rw [twoToken_tokenPair]; simp [v, cutSwapIso_apply_of_notMem S hxS]
  rw [hswapP]
  obtain ⟨w, y, z, hwy, hwz, hyz, hP_w, rfl⟩ := (twoTokenGraph_adj_iff G).mp hadj
  rw [tokenPair_eq_iff hux hwy] at hP_w
  rcases hP_w with ⟨rfl, rfl⟩ | ⟨rfl, hxw⟩
  · by_cases hzS : z ∈ S.1.1
    · have hzv : z = v := (hS_pair ▸ mem_tokenPair_iff huv).mp hzS |>.resolve_left hwz.symm
      subst hzv; rw [tokenPair_comm hwz]
      exact (tokenGraph_two_adj_tokenPair_left G hvx hwz.symm).mpr
        ((isTwins_adj_iff htw_uv.symm hvx.symm hux.symm).mp hyz.symm).symm
    · exfalso; refine hQ ⟨u, z, hwz, huS, hzS, ?_, rfl⟩
      rw [← hC]; exact ConnectedComponent.sound (Adj.reachable (by simpa using hyz.symm))
  · subst hxw
    by_cases hzS : z ∈ S.1.1
    · exfalso; exact hQ ⟨z, x, hwz.symm, hzS, hxS, hC, tokenPair_comm hwz⟩
    · rw [tokenPair_comm hvx]
      exact (tokenGraph_two_adj_tokenPair_left G hvx.symm hwz).mpr
        ((isTwins_adj_iff (z := z) htw_uv (fun h ↦ hzS (h ▸ huS)) (fun h ↦ hzS (h ▸ hvS))).mp hyz)

private lemma componentSwitchFun_adj_imp {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    {P Q : {s : Finset V // s.card = 2}} (hadj : G.twoTokenGraph.Adj P Q) :
    G.twoTokenGraph.Adj (componentSwitchFun G S C P) (componentSwitchFun G S C Q) := by
  classical
  by_cases hP : SwitchActsOn G S C P <;> by_cases hQ : SwitchActsOn G S C Q <;>
    simp only [componentSwitchFun, hP, hQ, ↓reduceIte]
  · exact ((cutSwapIso S).twoToken.map_adj_iff).mpr hadj
  · exact componentSwitchFun_adj_imp_aux S C hadj hP hQ
  · exact (componentSwitchFun_adj_imp_aux S C hadj.symm hQ hP).symm
  · exact hadj

/-- The **component switch** `τ_{S, C} : F₂(G) ≃g F₂(G)` associated to a twin `2`-cut `S` and
a connected component `C` of `G - S`: exchanges `ax` and `bx` for `x ∈ V(C)` and fixes every other
two-token configuration. -/
noncomputable def componentSwitch (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    G.twoTokenGraph ≃g G.twoTokenGraph where
  toFun := componentSwitchFun G S C
  invFun := componentSwitchFun G S C
  left_inv := componentSwitchFun_involutive G S C
  right_inv := componentSwitchFun_involutive G S C
  map_rel_iff' {P Q} :=
    ⟨fun h ↦ by
        rw [← componentSwitchFun_involutive G S C P, ← componentSwitchFun_involutive G S C Q]
        exact componentSwitchFun_adj_imp S C h,
      componentSwitchFun_adj_imp S C⟩

/-- Pointwise characterization of `componentSwitch G S C P`. -/
theorem componentSwitch_apply_def (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2}) :
    componentSwitch G S C P =
      (let _ := Classical.propDecidable
       if ∃ (u x : V) (hux : u ≠ x), u ∈ S.1.1 ∧ ∃ (hxS : x ∉ S.1.1),
           (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩ = C ∧ P = tokenPair hux
       then (cutSwapIso S).twoToken P else P) := by rfl

/-- `componentSwitch G S C` is an involution. -/
theorem componentSwitch_involutive (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    Function.Involutive (componentSwitch G S C) := componentSwitchFun_involutive G S C

@[simp] theorem componentSwitch_apply_apply (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2}) :
    componentSwitch G S C (componentSwitch G S C P) = P := componentSwitch_involutive G S C P

@[simp] theorem componentSwitch_symm (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    (componentSwitch G S C).symm = componentSwitch G S C := by rfl

@[simp] theorem componentSwitch_inv (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    (componentSwitch G S C)⁻¹ = componentSwitch G S C := by rfl

@[simp] theorem componentSwitch_sq_eq_one (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    componentSwitch G S C * componentSwitch G S C = 1 := by
  ext P; simp [RelIso.mul_apply]

/-- `componentSwitch G S C` exchanges `ax` and `bx` when `S = {a, b}` and `x ∈ V(C)`. -/
theorem componentSwitch_apply_tokenPair_mem {G : SimpleGraph V} {S : twinTwoCuts G}
    {C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent} {a b x : V} (hab : a ≠ b)
    (hS : S.1 = tokenPair hab) (hxS : x ∉ S.1.1)
    (hxC : (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩ = C)
    (hax : a ≠ x) (hbx : b ≠ x) :
    componentSwitch G S C (tokenPair hax) = tokenPair hbx := by
  classical
  have haS : a ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl)
  change componentSwitchFun G S C (tokenPair hax) = tokenPair hbx
  have hact : SwitchActsOn G S C (tokenPair hax) := ⟨a, x, hax, haS, hxS, hxC, rfl⟩
  rw [componentSwitchFun, ite_eq_left_iff.mpr (fun hn ↦ (hn hact).elim), twoToken_tokenPair]
  have h_sw : cutSwapIso S a = b := by
    rw [cutSwapIso_eq_swapFun S hab hS]; exact swapPairFun_left a b
  apply Subtype.ext; ext w; simp only [mem_tokenPair_iff, h_sw, cutSwapIso_apply_of_notMem S hxS]

private lemma componentSwitch_eq_self_of_not_actsOn {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) {P : {s : Finset V // s.card = 2}}
    (hnot : ¬ SwitchActsOn G S C P) : componentSwitch G S C P = P := by
  classical
  change componentSwitchFun G S C P = P
  simp [componentSwitchFun, hnot]

/-- `componentSwitch G S C` fixes configurations disjoint from `S` (contained in `(S.1.1)ᶜ`). -/
theorem componentSwitch_apply_of_subset_compl {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) {P : {s : Finset V // s.card = 2}}
    (hsub : (P.1 : Set V) ⊆ (S.1.1 : Set V)ᶜ) : componentSwitch G S C P = P :=
  componentSwitch_eq_self_of_not_actsOn S C fun ⟨_, _, hux, huS, _, _, hP⟩ ↦
    hsub (hP ▸ (mem_tokenPair_iff hux).mpr (.inl rfl)) huS

/-- `componentSwitch G S C` fixes configurations disjoint from `S.1`. -/
theorem componentSwitch_apply_of_disjoint {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) {P : {s : Finset V // s.card = 2}}
    (hdisj : Disjoint P.1 S.1.1) : componentSwitch G S C P = P :=
  componentSwitch_apply_of_subset_compl S C fun _ hx hxS ↦ Finset.disjoint_left.mp hdisj hx hxS

@[simp] theorem componentSwitch_apply_self (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    componentSwitch G S C S.1 = S.1 :=
  componentSwitch_eq_self_of_not_actsOn S C fun ⟨_, _, hux, _, hxS, _, hP⟩ ↦
    hxS (hP ▸ (mem_tokenPair_iff hux).mpr (.inr rfl))

/-- `componentSwitch G S C` fixes configurations containing a vertex outside `S` whose component
in `G - S` differs from `C`. -/
theorem componentSwitch_apply_of_mem_not_component {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) {P : {s : Finset V // s.card = 2}}
    {x : V} (hxP : x ∈ P.1) (hxS : x ∉ S.1.1)
    (hxC : (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩ ≠ C) :
    componentSwitch G S C P = P :=
  componentSwitch_eq_self_of_not_actsOn S C fun ⟨_, _, _, huS, _, hyC, hP⟩ ↦ by
    rw [hP, mem_tokenPair_iff] at hxP; rcases hxP with rfl | rfl; exacts [hxS huS, hxC hyC]

/-- For every vertex `u ∉ S`, membership `u ∈ P` is invariant under `componentSwitch G S C`. -/
theorem mem_componentSwitch_iff_of_notMem {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2})
    {u : V} (huS : u ∉ S.1.1) :
    u ∈ (componentSwitch G S C P).1 ↔ u ∈ P.1 := by
  classical
  change u ∈ (componentSwitchFun G S C P).1 ↔ u ∈ P.1
  simp only [componentSwitchFun]
  split_ifs
  · rw [mem_twoToken_iff]
    refine ⟨fun ⟨v, hvP, hvu⟩ ↦ ?_, fun huP ↦ ⟨u, huP, cutSwapIso_apply_of_notMem S huS⟩⟩
    have hvS : v ∉ S.1.1 :=
      fun hvS ↦ huS (hvu ▸ (IsTwinTwoCut.mem_cut_swap_equiv S v).mpr hvS)
    rw [cutSwapIso_apply_of_notMem S hvS] at hvu; exact hvu ▸ hvP
  · rfl

end ComponentSwitch

/-! ### 3. Edge Preservation, Outside-Star Invariance, and Conjugation -/

section ComponentSwitchProperties

variable {V W : Type*}

@[simp] theorem componentSwitch_mem_tokenEdgeSet_iff (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2}) :
    componentSwitch G S C P ∈ G.tokenEdgeSet ↔ P ∈ G.tokenEdgeSet := by
  classical
  change componentSwitchFun G S C P ∈ G.tokenEdgeSet ↔ P ∈ G.tokenEdgeSet
  simp only [componentSwitchFun]
  split_ifs
  · obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq P
    rw [twoToken_tokenPair, tokenPair_mem_tokenEdgeSet_iff, tokenPair_mem_tokenEdgeSet_iff,
      (cutSwapIso S).map_adj_iff]
  · rfl

/-- Every component switch preserves `G.tokenEdgeSet` setwise. -/
theorem componentSwitch_image_tokenEdgeSet (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    componentSwitch G S C '' G.tokenEdgeSet = G.tokenEdgeSet := by
  ext P; refine ⟨?_, fun hP ↦ ⟨componentSwitch G S C P, ?_, componentSwitch_apply_apply G S C P⟩⟩
  · rintro ⟨Q, hQ, rfl⟩; exact (componentSwitch_mem_tokenEdgeSet_iff G S C Q).mpr hQ
  · exact (componentSwitch_mem_tokenEdgeSet_iff G S C P).mpr hP

/-- For `u ∉ S`, `componentSwitch G S C` preserves membership in `G.tokenEdgeStar u`. -/
theorem componentSwitch_mem_tokenEdgeStar_iff {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (P : {s : Finset V // s.card = 2})
    {u : V} (huS : u ∉ S.1.1) :
    componentSwitch G S C P ∈ G.tokenEdgeStar u ↔ P ∈ G.tokenEdgeStar u := by
  rw [mem_tokenEdgeStar_iff, mem_tokenEdgeStar_iff,
    mem_componentSwitch_iff_of_notMem S C P huS, componentSwitch_mem_tokenEdgeSet_iff]

/-- Outside-star invariance (`\eqref{eq:outside-star-invariance}`): for `u ∉ S`,
`τ_{S, C}(δ_G(u)) = δ_G(u)`. -/
theorem componentSwitch_image_tokenEdgeStar {G : SimpleGraph V} (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) {u : V} (huS : u ∉ S.1.1) :
    componentSwitch G S C '' G.tokenEdgeStar u = G.tokenEdgeStar u := by
  ext P; refine ⟨?_, fun hP ↦ ⟨componentSwitch G S C P, ?_, componentSwitch_apply_apply G S C P⟩⟩
  · rintro ⟨Q, hQ, rfl⟩; exact (componentSwitch_mem_tokenEdgeStar_iff S C Q huS).mpr hQ
  · exact (componentSwitch_mem_tokenEdgeStar_iff S C P huS).mpr hP

private lemma switchActsOn_twoToken_iff {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    (P : {s : Finset V // s.card = 2}) :
    SwitchActsOn H (mapTwinTwoCut σ S) (mapComponent σ S C) (σ.twoToken P) ↔
      SwitchActsOn G S C P := by
  constructor
  · rintro ⟨u', x', hu'x', hu'S, hx'S, hC', hQ⟩
    have huS : σ.symm u' ∈ S.1.1 := by
      rw [mapTwinTwoCut_apply_val, mem_twoToken_iff] at hu'S
      obtain ⟨z, hz, rfl⟩ := hu'S; simpa [σ.symm_apply_apply] using hz
    have hxS : σ.symm x' ∉ S.1.1 := fun hm ↦ hx'S <| by
      rw [mapTwinTwoCut_apply_val, mem_twoToken_iff]
      exact ⟨σ.symm x', hm, σ.apply_symm_apply x'⟩
    refine ⟨σ.symm u', σ.symm x', σ.symm.injective.ne hu'x', huS, hxS, ?_, ?_⟩
    · change (G.induce _).connectedComponentMk
        ((σ.induce (bijOn_compl_twoToken σ S.1)).symm ⟨x', hx'S⟩) = C
      exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hC'
    · apply σ.twoToken.injective; rw [hQ, twoToken_tokenPair]; simp [RelIso.apply_symm_apply]
  · rintro ⟨u, x, hux, huS, hxS, rfl, rfl⟩
    have hu'S : σ u ∈ (mapTwinTwoCut σ S).1.1 := (mem_twoToken_iff σ).mpr ⟨u, huS, rfl⟩
    have hx'S : σ x ∉ (mapTwinTwoCut σ S).1.1 := (bijOn_compl_twoToken σ S.1).mapsTo hxS
    exact ⟨σ u, σ x, σ.injective.ne hux, hu'S, hx'S, (mapComponent_mk σ S hxS).symm,
      twoToken_tokenPair σ hux⟩

/-- Switch conjugation (`\eqref{eq:switch-conjugation}`): a graph isomorphism `σ : G ≃g H`
conjugates `τ_{S, C}` to `τ_{σ(S), σ(C)}`. -/
theorem componentSwitch_conj {G : SimpleGraph V} {H : SimpleGraph W} (σ : G ≃g H)
    (S : twinTwoCuts G) (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    σ.twoToken.symm.trans ((componentSwitch G S C).trans σ.twoToken) =
      componentSwitch H (mapTwinTwoCut σ S) (mapComponent σ S C) := by
  refine RelIso.ext fun Q ↦ ?_
  let P := σ.twoToken.symm Q
  have hQ : Q = σ.twoToken P := (σ.twoToken.apply_symm_apply Q).symm
  rw [RelIso.trans_apply, RelIso.trans_apply]
  change σ.twoToken (componentSwitchFun G S C P) =
    componentSwitchFun H (mapTwinTwoCut σ S) (mapComponent σ S C) Q
  classical
  simp only [componentSwitchFun]
  rw [hQ, switchActsOn_twoToken_iff σ S C P]
  split_ifs
  · apply Subtype.ext; ext w; simp only [mem_twoToken_iff]
    constructor
    · rintro ⟨y, ⟨z, hzP, rfl⟩, rfl⟩
      exact ⟨σ z, ⟨z, hzP, rfl⟩, (cutSwapIso_map_apply σ S z).symm⟩
    · rintro ⟨y, ⟨z, hzP, rfl⟩, rfl⟩
      exact ⟨cutSwapIso S z, ⟨z, hzP, rfl⟩, cutSwapIso_map_apply σ S z⟩
  · rfl

/-- Multiplicative form of switch conjugation for `σ : G ≃g G`. -/
theorem componentSwitch_mul_conj {G : SimpleGraph V} (σ : G ≃g G) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    σ.twoToken * componentSwitch G S C * (σ.twoToken)⁻¹ =
      componentSwitch G (mapTwinTwoCut σ S) (mapComponent σ S C) := by
  rw [RelIso.mul_def, RelIso.mul_def]; exact componentSwitch_conj σ S C

end ComponentSwitchProperties

/-! ### 4. Cut Compatibility and Commutation -/

section CutCompatibility

variable {V : Type*}

private lemma walk_adj_twin_of_notMem {G : SimpleGraph V} {a b : V} (hab : a ≠ b) :
    ∀ {u : V} (_ : G.Walk u a) (hu : u ∉ (tokenPair hab).1),
      ∃ (z : V) (hz : z ∉ (tokenPair hab).1),
        (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨z, hz⟩ =
          (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩ ∧
        ∃ s ∈ (tokenPair hab).1, G.Adj z s
  | _, .nil, hu => (hu ((mem_tokenPair_iff hab).mpr (.inl rfl))).elim
  | u, .cons (v := y) huy q, hu => by
    by_cases hy : y ∈ (tokenPair hab).1
    · exact ⟨u, hu, rfl, y, hy, huy⟩
    · obtain ⟨z, hz, hmk, s, hs, hzs⟩ := walk_adj_twin_of_notMem hab q hy
      have hcomp : (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩ =
          (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨y, hy⟩ :=
        ConnectedComponent.sound (Adj.reachable (by simpa using huy))
      exact ⟨z, hz, hmk.trans hcomp.symm, s, hs, hzs⟩

private lemma exists_adj_both_of_isTwinTwoCut {G : SimpleGraph V} (hG : G.Connected)
    {a b : V} (hab : a ≠ b) (htw : G.IsTwin a b)
    (C : (G.induce ((tokenPair hab).1 : Set V)ᶜ).ConnectedComponent) :
    ∃ (z : V) (hz : z ∉ (tokenPair hab).1),
      (G.induce ((tokenPair hab).1 : Set V)ᶜ).connectedComponentMk ⟨z, hz⟩ = C ∧
        G.Adj z a ∧ G.Adj z b := by
  obtain ⟨⟨w, hw⟩, hCw⟩ := C.exists_rep; obtain ⟨p⟩ := hG w a
  obtain ⟨z, hz, hmk, s, hs, hzs⟩ := walk_adj_twin_of_notMem hab p hw
  have hza : z ≠ a := fun h ↦ hz ((mem_tokenPair_iff hab).mpr (.inl h))
  have hzb : z ≠ b := fun h ↦ hz ((mem_tokenPair_iff hab).mpr (.inr h))
  rw [mem_tokenPair_iff] at hs; refine ⟨z, hz, hmk.trans hCw, ?_⟩
  rcases hs with rfl | rfl
  exacts [⟨hzs, ((isTwins_adj_iff htw hza hzb).mp hzs.symm).symm⟩,
    ⟨((isTwins_adj_iff htw hza hzb).mpr hzs.symm).symm, hzs⟩]

/-- Distinct twin `2`-cuts in a connected graph are disjoint. -/
theorem disjoint_of_isTwinTwoCut_ne {G : SimpleGraph V} (hG : G.Connected)
    {S₁ S₂ : twinTwoCuts G} (hne : S₁ ≠ S₂) : Disjoint S₁.1.1 S₂.1.1 := by
  classical
  by_contra hnot
  obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp hnot
  obtain ⟨a, ha1⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv1, S₁.1.2])
  have hva : v ≠ a := (Finset.mem_erase.mp (ha1 ▸ Finset.mem_singleton_self a)).1.symm
  obtain ⟨hS₁_eq, htw₁⟩ := S₁.2.isTwins_of_mem hv1
    (Finset.mem_erase.mp (ha1 ▸ Finset.mem_singleton_self a)).2 hva
  obtain ⟨b, hb2⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hv2, S₂.1.2])
  have hvb : v ≠ b := (Finset.mem_erase.mp (hb2 ▸ Finset.mem_singleton_self b)).1.symm
  obtain ⟨hS₂_eq, htw₂⟩ := S₂.2.isTwins_of_mem hv2
    (Finset.mem_erase.mp (hb2 ▸ Finset.mem_singleton_self b)).2 hvb
  have hab : a ≠ b := fun h ↦ hne (Subtype.ext (by subst h; rw [hS₁_eq, hS₂_eq]))
  have hb_tp : b ∉ (tokenPair hva).1 := by
    rw [← hS₁_eq, hS₁_eq, mem_tokenPair_iff]; rintro (rfl | rfl); exacts [hvb rfl, hab rfl]
  have hnt := S₁.2.nontrivial; rw [hS₁_eq] at hnt
  obtain ⟨C, hC⟩ :=
    exists_ne ((G.induce ((tokenPair hva).1 : Set V)ᶜ).connectedComponentMk ⟨b, hb_tp⟩)
  obtain ⟨z, hz, hzC, hzv, _⟩ := exists_adj_both_of_isTwinTwoCut hG hva htw₁ C
  have hzb : z ≠ b := fun h ↦ hC (by subst h; simpa using hzC.symm)
  have hzv_ne : z ≠ v := fun h ↦ hz ((mem_tokenPair_iff hva).mpr (.inl h))
  have hzb_adj : G.Adj z b := ((isTwins_adj_iff htw₂ hzv_ne hzb).mp hzv.symm).symm
  exact hC (hzC.symm.trans (ConnectedComponent.sound (Adj.reachable (by simpa using hzb_adj))))

/-- If `S ≠ R` are twin `2`-cuts in a connected graph `G`, then elements of `R` lie outside `S`.
-/
theorem notMem_of_ne_twinTwoCuts {G : SimpleGraph V} (hG : G.Connected)
    {S R : twinTwoCuts G} (hne : S ≠ R) {x : V} (hx : x ∈ R.1.1) : x ∉ S.1.1 :=
  Finset.disjoint_right.mp (disjoint_of_isTwinTwoCut_ne hG hne) hx

/-- Separation exception: if `G` is connected and the two
endpoints `c, d` of a twin `2`-cut `R` lie in distinct connected components of `G - S` for
another twin `2`-cut `S ≠ R`, then `G ≃g cycleGraph 4`. -/
theorem cycleGraph_four_of_separates_twinTwoCut {G : SimpleGraph V} (hG : G.Connected)
    {S R : twinTwoCuts G} (hne : S ≠ R) {c d : V} (hcd : c ≠ d) (hR : R.1 = tokenPair hcd)
    (hsep : (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk
        ⟨c, notMem_of_ne_twinTwoCuts hG hne (hR ▸ (mem_tokenPair_iff hcd).mpr (.inl rfl))⟩ ≠
      (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk
        ⟨d, notMem_of_ne_twinTwoCuts hG hne (hR ▸ (mem_tokenPair_iff hcd).mpr (.inr rfl))⟩) :
    Nonempty (G ≃g cycleGraph 4) := by
  have hcS := notMem_of_ne_twinTwoCuts hG hne (hR ▸ (mem_tokenPair_iff hcd).mpr (.inl rfl))
  have hdS := notMem_of_ne_twinTwoCuts hG hne (hR ▸ (mem_tokenPair_iff hcd).mpr (.inr rfl))
  obtain ⟨a, b, hab, hS, htwS⟩ := S.2.exists_tokenPair_eq
  have htwR := R.2.isTwins_of_eq_tokenPair hcd hR
  have haS : a ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl)
  have hbS : b ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl)
  have hac : a ≠ c := fun h ↦ hcS (h ▸ haS)
  have hbc : b ≠ c := fun h ↦ hcS (h ▸ hbS)
  have had : a ≠ d := fun h ↦ hdS (h ▸ haS)
  have hbd : b ≠ d := fun h ↦ hdS (h ▸ hbS)
  have hn_cd : ¬ G.Adj c d := fun h ↦ hsep (ConnectedComponent.sound (Adj.reachable h))
  have hN_c : ∀ x : V, G.Adj c x → x ∈ S.1.1 := fun x hcx ↦ by
    by_contra hxS
    have hdx := (isTwins_adj_iff htwR hcx.ne.symm (fun h ↦ hn_cd (h ▸ hcx))).mp hcx
    exact hsep ((ConnectedComponent.sound (Adj.reachable (show
      (G.induce (S.1.1 : Set V)ᶜ).Adj ⟨c, hcS⟩ ⟨x, hxS⟩ from hcx))).trans
      (ConnectedComponent.sound (Adj.reachable (show
        (G.induce (S.1.1 : Set V)ᶜ).Adj ⟨x, hxS⟩ ⟨d, hdS⟩ from hdx.symm))))
  have hca : G.Adj c a := by
    obtain ⟨p⟩ := hG c a; cases p with
    | nil => exact (hac rfl).elim
    | @cons _ x _ hcx _ =>
      have hxS := hN_c x hcx; rw [hS, mem_tokenPair_iff] at hxS
      rcases hxS with rfl | rfl
      exacts [hcx, ((isTwins_adj_iff htwS hac.symm hbc.symm).mpr hcx.symm).symm]
  have hcb : G.Adj c b := ((isTwins_adj_iff htwS hac.symm hbc.symm).mp hca.symm).symm
  have hda : G.Adj d a := (isTwins_adj_iff htwR hac had).mp hca
  have hdb : G.Adj d b := (isTwins_adj_iff htwR hbc hbd).mp hcb
  have hnotR : ∀ {z : V}, z ≠ c → z ≠ d → z ∉ (tokenPair hcd).1 := fun hzc hzd hm ↦ by
    rw [mem_tokenPair_iff] at hm; rcases hm with rfl | rfl; exacts [hzc rfl, hzd rfl]
  have haR := hnotR (z := a) hac had; have hbR := hnotR (z := b) hbc hbd
  have hcomp_R : ∀ w : V, ∀ hw : w ∉ (tokenPair hcd).1,
      (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨w, hw⟩ =
        (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨a, haR⟩ ∨
      (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨w, hw⟩ =
        (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨b, hbR⟩ := fun w hw ↦ by
    obtain ⟨z, _, hzC, hzc, _⟩ := exists_adj_both_of_isTwinTwoCut hG hcd htwR
      ((G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨w, hw⟩)
    have hzS := hN_c z hzc.symm; rw [hS, mem_tokenPair_iff] at hzS
    rcases hzS with rfl | rfl; exacts [Or.inl hzC.symm, Or.inr hzC.symm]
  have hab_R : (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨a, haR⟩ ≠
      (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨b, hbR⟩ := fun h ↦ by
    have hsub : Subsingleton (G.induce ((tokenPair hcd).1 : Set V)ᶜ).ConnectedComponent :=
      ⟨fun C₁ C₂ ↦ C₁.ind fun ⟨w₁, hw₁⟩ ↦ C₂.ind fun ⟨w₂, hw₂⟩ ↦ by
        rcases hcomp_R w₁ hw₁ with h1 | h1 <;> rcases hcomp_R w₂ hw₂ with h2 | h2
        exacts [h1.trans h2.symm, h1.trans (h.trans h2.symm), h1.trans (h.symm.trans h2.symm),
          h1.trans h2.symm]⟩
    have hnt := R.2.nontrivial; rw [hR] at hnt; exact absurd hsub (not_subsingleton _)
  have hn_ab : ¬ G.Adj a b := fun h ↦ hab_R (ConnectedComponent.sound (Adj.reachable h))
  have hmem_four : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d := fun v ↦ by
    by_contra hv; push Not at hv; obtain ⟨hva, hvb, hvc, hvd⟩ := hv
    have hvR := hnotR hvc hvd
    have hstep : ∀ {p : V} (hp : p = a ∨ p = b) (hpR : p ∉ (tokenPair hcd).1),
        (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨p, hpR⟩ =
          (G.induce ((tokenPair hcd).1 : Set V)ᶜ).connectedComponentMk ⟨v, hvR⟩ → False := by
      intro p hp hpR hpv; obtain ⟨w⟩ := ConnectedComponent.exact hpv
      cases w with
      | nil => rcases hp with hpa | hpb; exacts [hva hpa, hvb hpb]
      | @cons _ z _ hpz _ =>
        have hpz' : G.Adj p z.1 := hpz
        have hza : z.1 ≠ a := fun h ↦ by
          rcases hp with rfl | rfl
          exacts [G.loopless.irrefl z.1 (h ▸ hpz'), hn_ab (h ▸ hpz'.symm)]
        have hzb : z.1 ≠ b := fun h ↦ by
          rcases hp with rfl | rfl
          exacts [hn_ab (h ▸ hpz'), G.loopless.irrefl z.1 (h ▸ hpz')]
        have hsame : G.Adj a z.1 ∧ G.Adj b z.1 := by
          rcases hp with rfl | rfl
          exacts [⟨hpz', (isTwins_adj_iff htwS hza hzb).mp hpz'⟩,
            ⟨(isTwins_adj_iff htwS hza hzb).mpr hpz', hpz'⟩]
        exact hab_R ((ConnectedComponent.sound (Adj.reachable (show
          (G.induce _).Adj ⟨a, haR⟩ z from hsame.1))).trans
          (ConnectedComponent.sound (Adj.reachable (show
            (G.induce _).Adj ⟨b, hbR⟩ z from hsame.2))).symm)
    rcases hcomp_R v hvR with h1 | h1
    exacts [hstep (Or.inl rfl) haR h1.symm, hstep (Or.inr rfl) hbR h1.symm]
  let f : Fin 4 → V | 0 => a | 1 => c | 2 => b | 3 => d
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
        first | exact absurd hij hac | exact absurd hij hab | exact absurd hij had |
          exact absurd hij.symm hac | exact absurd hij hbc.symm | exact absurd hij hcd |
          exact absurd hij.symm hab | exact absurd hij hbc | exact absurd hij hbd |
          exact absurd hij.symm had | exact absurd hij.symm hcd | exact absurd hij.symm hbd,
     fun v ↦ by
       rcases hmem_four v with rfl | rfl | rfl | rfl
       exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]⟩
  refine ⟨RelIso.symm ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩⟩
  have hba : ¬ G.Adj b a := fun h ↦ hn_ab h.symm
  have hdc : ¬ G.Adj d c := fun h ↦ hn_cd h.symm
  fin_cases i <;> fin_cases j <;> simp only [Equiv.ofBijective_apply, f] <;>
    first
    | exact iff_of_false (G.loopless.irrefl _) (by decide)
    | exact iff_of_true (by assumption) (by decide)
    | exact iff_of_true (by symm; assumption) (by decide)
    | exact iff_of_false (by assumption) (by decide)

/-- For connected graphs of order at least `5` and distinct twin `2`-cuts `S ≠ R`, both
endpoints of `R` lie in the same connected component of `G - S`. -/
theorem same_component_of_ne_of_five_le_card {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) {S R : twinTwoCuts G} (hne : S ≠ R)
    {c d : V} (hcd : c ≠ d) (hR : R.1 = tokenPair hcd) (hcS : c ∉ S.1.1) (hdS : d ∉ S.1.1) :
    (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨c, hcS⟩ =
      (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨d, hdS⟩ := by
  by_contra hsep
  obtain ⟨e⟩ := cycleGraph_four_of_separates_twinTwoCut hG hne hcd hR hsep
  have hc4 : Nat.card V = 4 := (Nat.card_congr e.toEquiv).trans (Nat.card_fin 4)
  omega

/-- Two component switches based at the same twin `2`-cut commute. -/
theorem componentSwitch_commute_of_eq (G : SimpleGraph V) (S : twinTwoCuts G)
    (C₁ C₂ : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    Commute (componentSwitch G S C₁) (componentSwitch G S C₂) := by
  by_cases hC : C₁ = C₂
  · subst hC; rfl
  · refine RelIso.ext fun P ↦ ?_; simp only [RelIso.mul_apply]
    classical
    change componentSwitchFun G S C₁ (componentSwitchFun G S C₂ P) =
      componentSwitchFun G S C₂ (componentSwitchFun G S C₁ P)
    by_cases h1 : SwitchActsOn G S C₁ P <;> by_cases h2 : SwitchActsOn G S C₂ P
    · obtain ⟨u₁, x₁, hux₁, hu₁S, hx₁S, hx₁C, rfl⟩ := h1
      obtain ⟨u₂, x₂, hux₂, hu₂S, hx₂S, hx₂C, heq⟩ := h2
      rw [tokenPair_eq_iff hux₁ hux₂] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hC (hx₁C.symm.trans hx₂C)).elim, (hx₁S hu₂S).elim]
    · simp [componentSwitchFun, h1, h2, (switchActsOn_twoToken_cutSwap_iff S C₂ P).not.mpr h2]
    · simp [componentSwitchFun, h1, h2, (switchActsOn_twoToken_cutSwap_iff S C₁ P).not.mpr h1]
    · simp [componentSwitchFun, h1, h2]

private lemma switchActsOn_preserves_other {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) {S₁ S₂ : twinTwoCuts G} (hne : S₁ ≠ S₂)
    (C₁ : (G.induce (S₁.1.1 : Set V)ᶜ).ConnectedComponent)
    (C₂ : (G.induce (S₂.1.1 : Set V)ᶜ).ConnectedComponent)
    (P : {s : Finset V // s.card = 2}) :
    SwitchActsOn G S₂ C₂ (componentSwitch G S₁ C₁ P) ↔ SwitchActsOn G S₂ C₂ P := by
  classical
  change SwitchActsOn G S₂ C₂ (componentSwitchFun G S₁ C₁ P) ↔ SwitchActsOn G S₂ C₂ P
  by_cases h1 : SwitchActsOn G S₁ C₁ P
  · rw [componentSwitchFun, ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim)]
    obtain ⟨u₁, x, hux₁, hu₁S₁, hxS₁, _, rfl⟩ := h1
    have hdisj := disjoint_of_isTwinTwoCut_ne hG hne
    obtain ⟨huv₁, hv₁S₁, hS₁_eq, _⟩ := cutSwapIso_pair_mem S₁ hu₁S₁
    let v₁ := cutSwapIso S₁ u₁
    have hv₁x : v₁ ≠ x := fun h ↦ hxS₁ (h ▸ hv₁S₁)
    have hswap : (cutSwapIso S₁).twoToken (tokenPair hux₁) = tokenPair hv₁x := by
      rw [twoToken_tokenPair]; simp [v₁, cutSwapIso_apply_of_notMem S₁ hxS₁]
    rw [hswap]
    have hu₁_not : u₁ ∉ S₂.1.1 := Finset.disjoint_left.mp hdisj hu₁S₁
    have hv₁_not : v₁ ∉ S₂.1.1 := Finset.disjoint_left.mp hdisj hv₁S₁
    have hsame :=
      same_component_of_ne_of_five_le_card hG hcard hne.symm huv₁ hS₁_eq hu₁_not hv₁_not
    by_cases hxS₂ : x ∈ S₂.1.1
    · constructor <;> rintro ⟨u₂, y₂, huy₂, hu₂S₂, hy₂S₂, hy₂C, heq⟩
      · rw [tokenPair_eq_iff hv₁x huy₂] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [(hy₂S₂ hxS₂).elim,
          ⟨x, u₁, hux₁.symm, hxS₂, hu₁_not, hsame.trans hy₂C, tokenPair_comm hux₁⟩]
      · rw [tokenPair_eq_iff hux₁ huy₂] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [(hy₂S₂ hxS₂).elim,
          ⟨x, v₁, hv₁x.symm, hxS₂, hv₁_not, hsame.symm.trans hy₂C, tokenPair_comm hv₁x⟩]
    · constructor <;> rintro ⟨u₂, y₂, huy₂, hu₂S₂, _, _, heq⟩
      · rw [tokenPair_eq_iff hv₁x huy₂] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [(hv₁_not hu₂S₂).elim, (hxS₂ hu₂S₂).elim]
      · rw [tokenPair_eq_iff hux₁ huy₂] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [(hu₁_not hu₂S₂).elim, (hxS₂ hu₂S₂).elim]
  · simp [componentSwitchFun, h1]

/-- Component switch commutation: for a connected graph `G`
of order at least `5`, all component switches commute. -/
theorem componentSwitch_commute {G : SimpleGraph V} (hG : G.Connected) (hcard : 5 ≤ Nat.card V)
    (S₁ S₂ : twinTwoCuts G) (C₁ : (G.induce (S₁.1.1 : Set V)ᶜ).ConnectedComponent)
    (C₂ : (G.induce (S₂.1.1 : Set V)ᶜ).ConnectedComponent) :
    Commute (componentSwitch G S₁ C₁) (componentSwitch G S₂ C₂) := by
  by_cases hne : S₁ = S₂
  · subst hne; exact componentSwitch_commute_of_eq G S₁ C₁ C₂
  · have hdisj := disjoint_of_isTwinTwoCut_ne hG hne
    have hcomm_swap : ∀ v : V,
        cutSwapIso S₁ (cutSwapIso S₂ v) = cutSwapIso S₂ (cutSwapIso S₁ v) := fun v ↦ by
      by_cases hv1 : v ∈ S₁.1.1
      · have hv2 : v ∉ S₂.1.1 := Finset.disjoint_left.mp hdisj hv1
        have hsw1_not : cutSwapIso S₁ v ∉ S₂.1.1 :=
          Finset.disjoint_left.mp hdisj ((IsTwinTwoCut.mem_cut_swap_equiv S₁ v).mpr hv1)
        rw [cutSwapIso_apply_of_notMem S₂ hv2, cutSwapIso_apply_of_notMem S₂ hsw1_not]
      · by_cases hv2 : v ∈ S₂.1.1
        · have hsw2_not : cutSwapIso S₂ v ∉ S₁.1.1 :=
            Finset.disjoint_right.mp hdisj ((IsTwinTwoCut.mem_cut_swap_equiv S₂ v).mpr hv2)
          rw [cutSwapIso_apply_of_notMem S₁ hv1, cutSwapIso_apply_of_notMem S₁ hsw2_not]
        · simp [cutSwapIso_apply_of_notMem S₁ hv1, cutSwapIso_apply_of_notMem S₂ hv2]
    refine RelIso.ext fun P ↦ ?_; simp only [RelIso.mul_apply]
    classical
    have hp1 : SwitchActsOn G S₁ C₁ (componentSwitchFun G S₂ C₂ P) ↔ SwitchActsOn G S₁ C₁ P :=
      switchActsOn_preserves_other hG hcard (Ne.symm hne) C₂ C₁ P
    have hp2 : SwitchActsOn G S₂ C₂ (componentSwitchFun G S₁ C₁ P) ↔ SwitchActsOn G S₂ C₂ P :=
      switchActsOn_preserves_other hG hcard hne C₁ C₂ P
    change componentSwitchFun G S₁ C₁ (componentSwitchFun G S₂ C₂ P) =
      componentSwitchFun G S₂ C₂ (componentSwitchFun G S₁ C₁ P)
    conv_lhs => rw [componentSwitchFun]
    conv_rhs => rw [componentSwitchFun]
    rw [hp1, hp2]; simp only [componentSwitchFun]
    split_ifs
    · apply Subtype.ext; ext w; simp only [mem_twoToken_iff]
      constructor
      · rintro ⟨y, ⟨z, hzP, rfl⟩, rfl⟩
        exact ⟨cutSwapIso S₁ z, ⟨z, hzP, rfl⟩, (hcomm_swap z).symm⟩
      · rintro ⟨y, ⟨z, hzP, rfl⟩, rfl⟩
        exact ⟨cutSwapIso S₂ z, ⟨z, hzP, rfl⟩, hcomm_swap z⟩
    · rfl
    · rfl
    · rfl

end CutCompatibility

end Papers.arxiv_2610_14135
