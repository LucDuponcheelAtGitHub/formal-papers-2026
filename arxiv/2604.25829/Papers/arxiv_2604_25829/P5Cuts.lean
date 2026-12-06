module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski

/-!
# Separating 3-Sets in $P_5^{\mathrm{ind}}$-Free Planar Graphs

Formalizes the cut-set Observations 1–6 of Section 4 (`main.tex:985-1030`) of `arXiv:2604.25829`
under standard Lean axioms:

* **Observations 1–6** (`main.tex:985-1030`): `HasInducedPathInto` and
  `obs1_cut_mem_exists_adj_component` through `obs6_exists_indPathThree_of_nonadj_component`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 4):
* Lines 985–1030 (`obs1`–`obs6`): `HasInducedPathInto`,
  `obs1_cut_mem_exists_adj_component`, `obs2_ncard_components_eq_two_of_planar_cut`,
  `obs3_ncard_commonNeighbors_in_component_le_one`, `obs4_no_indPathFour_from_cut`,
  `obs5_not_indPathThree_both_components`, `obs6_exists_indPathThree_of_nonadj_component`.
-/

public section

namespace Papers.arxiv_2604_25829

open SimpleGraph

/-! ### 2. Cut-Set Observations 1–6 (`main.tex:985-1030`) -/

section Observations

variable {V : Type*}

/-- An induced path $P_l$ (`1 ≤ l`) starting at `v` whose remaining vertices all lie in component
`H` of `G.induce Xᶜ` (`main.tex:985`). -/
def HasInducedPathInto (G : SimpleGraph V) (X : Set V) (v : V)
    (H : (G.induce Xᶜ).ConnectedComponent) (l : ℕ) : Prop :=
  ∃ h : 0 < l, ∃ f : pathGraph l ↪g G,
    f ⟨0, h⟩ = v ∧
    ∀ i : Fin l, 0 < i.1 →
      ∃ hi : f i ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨f i, hi⟩ = H

/-- Definitional expansion of `HasInducedPathInto`. -/
theorem hasInducedPathInto_def (G : SimpleGraph V) (X : Set V) (v : V)
    (H : (G.induce Xᶜ).ConnectedComponent) (l : ℕ) :
    HasInducedPathInto G X v H l =
      (∃ h : 0 < l, ∃ f : pathGraph l ↪g G,
        f ⟨0, h⟩ = v ∧
        ∀ i : Fin l, 0 < i.1 →
          ∃ hi : f i ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨f i, hi⟩ = H) := by
  unfold HasInducedPathInto
  rfl

@[simp]
theorem hasInducedPathInto_iff {G : SimpleGraph V} {X : Set V} {v : V}
    {H : (G.induce Xᶜ).ConnectedComponent} {l : ℕ} :
    HasInducedPathInto G X v H l ↔
      ∃ h : 0 < l, ∃ f : pathGraph l ↪g G,
        f ⟨0, h⟩ = v ∧
        ∀ i : Fin l, 0 < i.1 →
          ∃ hi : f i ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨f i, hi⟩ = H := by
  rw [hasInducedPathInto_def]

private lemma exists_other_component {G : SimpleGraph V} {X : Set V}
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent) :
    ∃ H' : (G.induce Xᶜ).ConnectedComponent, H' ≠ H := by
  obtain ⟨a₀, _⟩ := H.exists_rep
  let _ : Nonempty (Xᶜ : Set V) := ⟨a₀⟩
  have hnp : ¬ (G.induce Xᶜ).Preconnected := fun hp ↦ hnc ⟨hp⟩
  simp only [Preconnected, not_forall] at hnp
  obtain ⟨a, b, hnr⟩ := hnp
  by_cases ha : (G.induce Xᶜ).connectedComponentMk a = H
  · exact ⟨(G.induce Xᶜ).connectedComponentMk b,
      fun hb ↦ hnr (ConnectedComponent.exact (ha.trans hb.symm))⟩
  · exact ⟨(G.induce Xᶜ).connectedComponentMk a, ha⟩

private def liftInduceWalk {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) : G.Walk u.1 v.1 :=
  p.map (Embedding.induce T).toHom

private lemma liftInduceWalk_mem {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) : x ∈ T := by
  have hsup : (liftInduceWalk p).support = p.support.map Subtype.val := Walk.support_map _ p
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

private lemma liftInduceWalk_comp {G : SimpleGraph V} {T : Set V} {u v : T}
    (p : (G.induce T).Walk u v) {x : V} (hx : x ∈ (liftInduceWalk p).support) :
    (G.induce T).connectedComponentMk ⟨x, liftInduceWalk_mem p hx⟩ =
      (G.induce T).connectedComponentMk u := by
  classical
  have hsup : (liftInduceWalk p).support = p.support.map Subtype.val := Walk.support_map _ p
  rw [hsup, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ConnectedComponent.sound (p.takeUntil y hy).reachable.symm

private lemma exists_walk_first_hit_in_compl {G : SimpleGraph V} {T : Set V} {u v : V}
    (p : G.Walk u v) (hv : v ∈ T) :
    ∃ (w : V) (q : G.Walk u w), w ∈ T ∧
      (∀ x ∈ q.support.dropLast, x ∉ T) ∧
      (∀ x ∈ q.support, x ∈ p.support) := by
  classical
  induction p with
  | nil => exact ⟨_, Walk.nil, hv, by simp, fun _ hx ↦ hx⟩
  | @cons a b c hab r ih =>
    by_cases ha : a ∈ T
    · exact ⟨a, Walk.nil, ha, by simp, fun x hx ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hx
        rw [hx]; exact Walk.start_mem_support _⟩
    · obtain ⟨w, q, hwT, hdrop, hsub⟩ := ih hv
      refine ⟨w, Walk.cons hab q, hwT, ?_, ?_⟩
      · intro x hx
        rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q),
          List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact ha
        · exact hdrop x hx'
      · intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx ⊢
        exact hx.imp id (hsub x)

private lemma walk_drop_step {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), k ≤ p.length →
      ∃ (z : V) (q_pref : G.Walk a z) (q_suff : G.Walk z b),
        z = p.getVert k ∧
        q_pref.length = k ∧ q_pref.length + q_suff.length = p.length ∧
        (∀ x ∈ q_pref.support, x ∈ p.support) ∧
        (∀ x ∈ q_suff.support, x ∈ p.support) ∧
        (∀ x ∈ q_suff.support.tail, x ∈ p.support.tail)
  | a, _, .nil, 0, _ => ⟨a, .nil, .nil, rfl, rfl, rfl, fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
  | a, b, .cons hab p', 0, _ =>
    ⟨a, .nil, .cons hab p', rfl, rfl, Nat.zero_add _,
      fun x hx ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hx
        rw [hx]; exact Walk.start_mem_support _,
      fun _ h ↦ h, fun _ h ↦ h⟩
  | a, b, .cons hab p', k + 1, hk => by
    have hk' : k ≤ p'.length := Nat.le_of_succ_le_succ hk
    obtain ⟨z, qp, qs, hz, hqp, hsum, hsubp, hsubs, _⟩ := walk_drop_step p' k hk'
    refine ⟨z, .cons hab qp, qs, hz.trans (Walk.getVert_cons_succ p' hab).symm,
      by simp [hqp], by simp [Walk.length_cons]; omega, ?_, ?_, ?_⟩
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx ⊢
      exact hx.imp id (hsubp x)
    · intro x hx
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr (hsubs x hx)
    · intro x hx
      simp only [Walk.support_cons, List.tail_cons]
      exact hsubs x (List.mem_of_mem_tail hx)

private lemma walk_append_bridge {G : SimpleGraph V} {w a b u : V}
    (qp : G.Walk w a) (qs : G.Walk b u) (h : a = b) :
    ∃ p' : G.Walk w u, p'.length = qp.length + qs.length := by
  cases h
  exact ⟨qp.append qs, Walk.length_append qp qs⟩

/-- **Observation 1 (`obs1`, `main.tex:988-994`)**: if `G` is `k`-vertex-connected (`1 ≤ k`),
`X.ncard = k`, and `G.induce Xᶜ` is disconnected, then every `v ∈ X` has a neighbor in every
component `H` of `G.induce Xᶜ`. -/
theorem obs1_cut_mem_exists_adj_component {G : SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected k) (hk : 1 ≤ k) {X : Set V} (hX : X.ncard = k)
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent)
    {v : V} (hv : v ∈ X) :
    ∃ w : (Xᶜ : Set V), (G.induce Xᶜ).connectedComponentMk w = H ∧ G.Adj v w.1 := by
  classical
  have hXfin : X.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨H', hH'⟩ := exists_other_component hnc H
  obtain ⟨u₁, hu₁⟩ := H.exists_rep
  obtain ⟨u₂, hu₂⟩ := H'.exists_rep
  let S : Set V := X \ {v}
  have hS_encard : S.encard < (k : ℕ∞) := by
    have h1 : S.ncard + 1 = X.ncard := Set.ncard_sdiff_singleton_add_one hv hXfin
    have hSfin : S.Finite := hXfin.sdiff
    rw [← hSfin.cast_ncard_eq]
    exact_mod_cast (by omega : S.ncard < k)
  have hu₁S : u₁.1 ∉ S := fun h ↦ u₁.2 h.1
  have hu₂S : u₂.1 ∉ S := fun h ↦ u₂.2 h.1
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp
    (hconn.isVertexReachable u₁.1 u₂.1) hS_encard hu₁S hu₂S
  have hex_hit : ∃ x ∈ p.support, x ∈ X := by
    by_contra hnone
    push Not at hnone
    let p_ind : (G.induce Xᶜ).Walk u₁ u₂ := p.induce Xᶜ fun x hx ↦ hnone x hx
    exact hH' ((hu₁.symm.trans ((ConnectedComponent.sound p_ind.reachable).trans hu₂)).symm)
  obtain ⟨x, hx_mem, hx_X⟩ := hex_hit
  let p₁ := p.takeUntil x hx_mem
  obtain ⟨w, q, hwX, hq_drop, hq_sub⟩ := exists_walk_first_hit_in_compl p₁ hx_X
  have hwS : w ∉ S := fun h ↦
    hp w (p.support_takeUntil_subset_support hx_mem (hq_sub w (Walk.end_mem_support q))) h
  have hwv : w = v := by
    by_contra hne
    exact hwS ⟨hwX, hne⟩
  have hq_ne : q.darts ≠ [] := by
    intro hnil
    have heq := Walk.eq_of_length_eq_zero (by simpa using congrArg List.length hnil)
    exact u₁.2 (heq ▸ hwX)
  cases hqr : q.reverse with
  | nil =>
    have : q.darts = [] := by
      have hlen : q.reverse.length = 0 := by rw [hqr]; rfl
      rw [Walk.length_reverse] at hlen
      exact List.length_eq_zero_iff.mp (by rw [Walk.length_darts]; exact hlen)
    exact (hq_ne this).elim
  | @cons _ z _ hwz q' =>
    have hz_mem : z ∈ q.support.dropLast := by
      have hsup : q.reverse.support = w :: q'.support := by rw [hqr]; rfl
      have hztail : z ∈ q.reverse.support.tail := by
        rw [hsup, List.tail_cons]
        exact Walk.start_mem_support q'
      rw [Walk.support_reverse, List.tail_reverse] at hztail
      exact List.mem_reverse.mp hztail
    have hz_compl : z ∈ Xᶜ := hq_drop z hz_mem
    have hq'_stay : ∀ y ∈ q'.support, y ∈ Xᶜ := fun y hy ↦ by
      have hy_tail : y ∈ q.reverse.support.tail := by
        rw [hqr, Walk.support_cons, List.tail_cons]; exact hy
      rw [Walk.support_reverse, List.tail_reverse, List.mem_reverse] at hy_tail
      exact hq_drop y hy_tail
    let q'_ind : (G.induce Xᶜ).Walk ⟨z, hz_compl⟩ u₁ := q'.induce Xᶜ hq'_stay
    exact ⟨⟨z, hz_compl⟩, (ConnectedComponent.sound q'_ind.reachable).trans hu₁, hwv ▸ hwz⟩

/-- **Observation 2 (`obs2`, `main.tex:998-1003`)**: if `G` is finite, topologically planar, and
`k`-vertex-connected (`3 ≤ k`), and `X` is a cut-set of size `k`, then `G \ X` has exactly two
connected components. -/
theorem obs2_ncard_components_eq_two_of_planar_cut [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected k) (hk : 3 ≤ k)
    {X : Set V} (hX : X.ncard = k) (hnc : ¬ (G.induce Xᶜ).Connected) :
    Nat.card (G.induce Xᶜ).ConnectedComponent = 2 := by
  classical
  have hXfin : X.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hcard_V : k + 1 ≤ Nat.card V := hconn.add_one_le_natCard
  have hXc_ne : (Xᶜ : Set V).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    rw [hemp, Set.ncard_univ] at hX
    omega
  have hne_cc : Nonempty (G.induce Xᶜ).ConnectedComponent :=
    ⟨(G.induce Xᶜ).connectedComponentMk ⟨hXc_ne.some, hXc_ne.some_mem⟩⟩
  have hnt_cc : Nontrivial (G.induce Xᶜ).ConnectedComponent := by
    obtain ⟨H₁⟩ := hne_cc
    obtain ⟨H₂, hne⟩ := exists_other_component hnc H₁
    exact ⟨⟨H₂, H₁, hne⟩⟩
  have hge2 : 2 ≤ Nat.card (G.induce Xᶜ).ConnectedComponent :=
    Finite.one_lt_card_iff_nontrivial.mpr hnt_cc
  by_contra hne2
  have hge3 : 3 ≤ Nat.card (G.induce Xᶜ).ConnectedComponent := by omega
  obtain ⟨S_X, hSX_sub, hSX_card⟩ :=
    Set.exists_subset_card_eq (show 3 ≤ X.ncard by omega)
  let _ : Fintype S_X := Fintype.ofFinite S_X
  have hSX_fin : Fintype.card S_X = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hSX_card]
  let eX : Fin 3 ≃ S_X := (Fintype.equivFinOfCardEq hSX_fin).symm
  let x : Fin 3 → V := fun i ↦ (eX i).1
  have hx_mem : ∀ i, x i ∈ X := fun i ↦ hSX_sub (eX i).2
  have hx_inj : Function.Injective x := fun i j h ↦ eX.injective (Subtype.ext h)
  have hC_card : (Set.univ : Set (G.induce Xᶜ).ConnectedComponent).ncard ≥ 3 := by
    simpa [Set.ncard_univ] using hge3
  obtain ⟨S_C, _, hSC_card⟩ := Set.exists_subset_card_eq hC_card
  let _ : Fintype S_C := Fintype.ofFinite S_C
  have hSC_fin : Fintype.card S_C = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hSC_card]
  let eC : Fin 3 ≃ S_C := (Fintype.equivFinOfCardEq hSC_fin).symm
  let C : Fin 3 → (G.induce Xᶜ).ConnectedComponent := fun j ↦ (eC j).1
  have hC_inj : Function.Injective C := fun i j h ↦ eC.injective (Subtype.ext h)
  let B : Fin 3 ⊕ Fin 3 → Set V := fun
    | .inl i => {x i}
    | .inr j => {w : V | ∃ hw : w ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩ = C j}
  apply hpl.not_isMinor_completeBipartiteGraph_fin3
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact ⟨x i, rfl⟩
    · obtain ⟨⟨w, hw⟩, hrep⟩ := (C j).exists_rep
      exact ⟨w, hw, hrep⟩
  · rintro (i | j)
    · rw [connected_iff]
      exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨x i, rfl⟩⟩⟩
    · rw [connected_iff]
      refine ⟨fun ⟨w₁, hw₁, hc₁⟩ ⟨w₂, hw₂, hc₂⟩ ↦ ?_, ?_⟩
      · obtain ⟨p⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
        refine ⟨(liftInduceWalk p).induce (B (.inr j)) fun z hz ↦
          ⟨liftInduceWalk_mem p hz, (liftInduceWalk_comp p hz).trans hc₁⟩⟩
      · obtain ⟨⟨w, hw⟩, hrep⟩ := (C j).exists_rep
        exact ⟨⟨w, hw, hrep⟩⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · rw [Set.disjoint_left]; dsimp only [B]
      rintro _ rfl h2
      exact hne (congrArg Sum.inl (hx_inj h2))
    · rw [Set.disjoint_left]; dsimp only [B]
      rintro _ rfl ⟨hw, _⟩
      exact hw (hx_mem i₁)
    · rw [Set.disjoint_left]; dsimp only [B]
      rintro _ ⟨hw, _⟩ rfl
      exact hw (hx_mem i₂)
    · rw [Set.disjoint_left]; dsimp only [B]
      rintro _ ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (congrArg Sum.inr (hC_inj (h1.symm.trans h2)))
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp at hadj
    · obtain ⟨w, hw, hadjw⟩ :=
        obs1_cut_mem_exists_adj_component hconn (by omega) hX hnc (C j₂) (hx_mem i₁)
      exact ⟨x i₁, rfl, w.1, ⟨w.2, hw⟩, hadjw⟩
    · obtain ⟨w, hw, hadjw⟩ :=
        obs1_cut_mem_exists_adj_component hconn (by omega) hX hnc (C j₁) (hx_mem i₂)
      exact ⟨w.1, ⟨w.2, hw⟩, x i₂, rfl, hadjw.symm⟩
    · simp at hadj

/-- **Observation 3 (`obs3`, `main.tex:1006-1010`)**: under the hypotheses of Observation 2,
the vertices of `X` have at most one common neighbor inside each component `H` of `G \ X`. -/
theorem obs3_ncard_commonNeighbors_in_component_le_one [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hpl : G.IsTopologicallyPlanar) (hconn : G.IsVertexConnected k) (hk : 3 ≤ k)
    {X : Set V} (hX : X.ncard = k) (hnc : ¬ (G.induce Xᶜ).Connected)
    (H : (G.induce Xᶜ).ConnectedComponent) :
    ({w : V | ∃ hw : w ∈ Xᶜ,
      (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩ = H ∧ ∀ v ∈ X, G.Adj v w}).ncard ≤ 1 := by
  classical
  by_contra hgt
  have hge2 : 2 ≤ ({w : V | ∃ hw : w ∈ Xᶜ,
      (G.induce Xᶜ).connectedComponentMk ⟨w, hw⟩ = H ∧ ∀ v ∈ X, G.Adj v w}).ncard := by omega
  obtain ⟨S_W, hSW_sub, hSW_card⟩ := Set.exists_subset_card_eq hge2
  obtain ⟨w₀, w₁, hw₀₁, hSW_eq⟩ := Set.ncard_eq_two.mp hSW_card
  have hw₀_mem : w₀ ∈ _ := hSW_sub (hSW_eq ▸ by simp)
  have hw₁_mem : w₁ ∈ _ := hSW_sub (hSW_eq ▸ by simp)
  obtain ⟨hw₀c, hw₀H, hw₀_adj⟩ := hw₀_mem
  obtain ⟨hw₁c, hw₁H, hw₁_adj⟩ := hw₁_mem
  obtain ⟨H', hH'⟩ := exists_other_component hnc H
  obtain ⟨S_X, hSX_sub, hSX_card⟩ := Set.exists_subset_card_eq (show 3 ≤ X.ncard by omega)
  let _ : Fintype S_X := Fintype.ofFinite S_X
  have hSX_fin : Fintype.card S_X = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hSX_card]
  let eX : Fin 3 ≃ S_X := (Fintype.equivFinOfCardEq hSX_fin).symm
  let x : Fin 3 → V := fun i ↦ (eX i).1
  have hx_mem : ∀ i, x i ∈ X := fun i ↦ hSX_sub (eX i).2
  have hx_inj : Function.Injective x := fun i j h ↦ eX.injective (Subtype.ext h)
  let B : Fin 3 ⊕ Fin 3 → Set V := fun
    | .inl i => {x i}
    | .inr 0 => {w₀}
    | .inr 1 => {w₁}
    | .inr 2 => {u : V | ∃ hu : u ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨u, hu⟩ = H'}
  apply hpl.not_isMinor_completeBipartiteGraph_fin3
  rw [isMinor_iff]
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact ⟨x i, rfl⟩
    · fin_cases j
      · exact ⟨w₀, rfl⟩
      · exact ⟨w₁, rfl⟩
      · obtain ⟨⟨u, hu⟩, hrep⟩ := H'.exists_rep; exact ⟨u, hu, hrep⟩
  · rintro (i | j)
    · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨x i, rfl⟩⟩⟩
    · fin_cases j
      · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨w₀, rfl⟩⟩⟩
      · rw [connected_iff]; exact ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by simp_all [B], ⟨⟨w₁, rfl⟩⟩⟩
      · rw [connected_iff]
        refine ⟨fun ⟨u₁, hu₁, hc₁⟩ ⟨u₂, hu₂, hc₂⟩ ↦ ?_, ?_⟩
        · obtain ⟨p⟩ := ConnectedComponent.exact (hc₁.trans hc₂.symm)
          refine ⟨(liftInduceWalk p).induce (B (.inr 2)) fun z hz ↦
            ⟨liftInduceWalk_mem p hz, (liftInduceWalk_comp p hz).trans hc₁⟩⟩
        · obtain ⟨⟨u, hu⟩, hrep⟩ := H'.exists_rep; exact ⟨⟨u, hu, hrep⟩⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · rw [Set.disjoint_left]; dsimp only [B]
      rintro _ rfl h2; exact hne (congrArg Sum.inl (hx_inj h2))
    · rw [Set.disjoint_left]
      fin_cases j₂ <;> dsimp only [B]
      · rintro _ rfl h2; exact hw₀c (h2 ▸ hx_mem i₁)
      · rintro _ rfl h2; exact hw₁c (h2 ▸ hx_mem i₁)
      · rintro _ rfl ⟨hu, _⟩; exact hu (hx_mem i₁)
    · rw [Set.disjoint_left]
      fin_cases j₁ <;> dsimp only [B]
      · rintro _ rfl h2; exact hw₀c (h2.symm ▸ hx_mem i₂)
      · rintro _ rfl h2; exact hw₁c (h2.symm ▸ hx_mem i₂)
      · rintro _ ⟨hu, _⟩ rfl; exact hu (hx_mem i₂)
    · rw [Set.disjoint_left]
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only [B]
      · exact (hne rfl).elim
      · rintro _ rfl h2; exact hw₀₁ h2
      · rintro _ rfl ⟨_, hrep⟩; exact hH' (hrep.symm.trans hw₀H)
      · rintro _ rfl h2; exact hw₀₁ h2.symm
      · exact (hne rfl).elim
      · rintro _ rfl ⟨_, hrep⟩; exact hH' (hrep.symm.trans hw₁H)
      · rintro _ ⟨_, hrep⟩ rfl; exact hH' (hrep.symm.trans hw₀H)
      · rintro _ ⟨_, hrep⟩ rfl; exact hH' (hrep.symm.trans hw₁H)
      · exact (hne rfl).elim
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp at hadj
    · fin_cases j₂
      · exact ⟨x i₁, rfl, w₀, rfl, hw₀_adj (x i₁) (hx_mem i₁)⟩
      · exact ⟨x i₁, rfl, w₁, rfl, hw₁_adj (x i₁) (hx_mem i₁)⟩
      · obtain ⟨u, hu, hadju⟩ :=
          obs1_cut_mem_exists_adj_component hconn (by omega) hX hnc H' (hx_mem i₁)
        exact ⟨x i₁, rfl, u.1, ⟨u.2, hu⟩, hadju⟩
    · fin_cases j₁
      · exact ⟨w₀, rfl, x i₂, rfl, (hw₀_adj (x i₂) (hx_mem i₂)).symm⟩
      · exact ⟨w₁, rfl, x i₂, rfl, (hw₁_adj (x i₂) (hx_mem i₂)).symm⟩
      · obtain ⟨u, hu, hadju⟩ :=
          obs1_cut_mem_exists_adj_component hconn (by omega) hX hnc H' (hx_mem i₂)
        exact ⟨u.1, ⟨u.2, hu⟩, x i₂, rfl, hadju.symm⟩
    · simp at hadj

private lemma not_adj_of_ne_component {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    {u v : V} (hu : ∃ h : u ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨u, h⟩ = H₁)
    (hv : ∃ h : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, h⟩ = H₂) :
    ¬ G.Adj u v := by
  intro hadj
  obtain ⟨huc, huH⟩ := hu
  obtain ⟨hvc, hvH⟩ := hv
  have hadj' : (G.induce Xᶜ).Adj ⟨u, huc⟩ ⟨v, hvc⟩ := hadj
  exact hH (huH.symm.trans ((ConnectedComponent.sound hadj'.reachable).trans hvH))

private lemma ne_of_ne_component {G : SimpleGraph V} {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂)
    {u v : V} (hu : ∃ h : u ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨u, h⟩ = H₁)
    (hv : ∃ h : v ∈ Xᶜ, (G.induce Xᶜ).connectedComponentMk ⟨v, h⟩ = H₂) :
    u ≠ v := by
  intro h
  subst h
  obtain ⟨huc, huH⟩ := hu
  obtain ⟨hvc, hvH⟩ := hv
  exact hH (huH.symm.trans hvH)

/-- **Observation 4 (`obs4`, `main.tex:1014-1018`)**: if `G` is `P_5^ind`-free, `k`-connected
(`1 ≤ k`), `X.ncard = k`, and `G \ X` is disconnected, then there is no induced `P_4` from any
`v ∈ X` into any component `H` of `G \ X`. -/
theorem obs4_no_indPathFour_from_cut {G : SimpleGraph V} {k : ℕ}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    (hconn : G.IsVertexConnected k) (hk : 1 ≤ k) {X : Set V} (hX : X.ncard = k)
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent)
    {v : V} (hv : v ∈ X) :
    ¬ HasInducedPathInto G X v H 4 := by
  rintro ⟨hpos, f, hf0, hf_compl⟩
  have hf0' : f 0 = v := hf0
  obtain ⟨H', hH'⟩ := exists_other_component hnc H
  obtain ⟨w, hwH', hvw⟩ := obs1_cut_mem_exists_adj_component hconn hk hX hnc H' hv
  let g : Fin 5 → V
    | 0 => w.1
    | 1 => f 0
    | 2 => f 1
    | 3 => f 2
    | 4 => f 3
  have hw_ne_v : w.1 ≠ v := fun h ↦ w.2 (h ▸ hv)
  have hw_ne : ∀ i : Fin 4, 0 < i.1 → w.1 ≠ f i := fun i hi ↦
    ne_of_ne_component hH' ⟨w.2, hwH'⟩ (hf_compl i hi)
  have hw_nadj : ∀ i : Fin 4, 0 < i.1 → ¬ G.Adj w.1 (f i) := fun i hi ↦
    not_adj_of_ne_component hH' ⟨w.2, hwH'⟩ (hf_compl i hi)
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [g] at hab
    · rfl
    · exact (hw_ne_v (hab.trans hf0')).elim
    · exact (hw_ne 1 (by decide) hab).elim
    · exact (hw_ne 2 (by decide) hab).elim
    · exact (hw_ne 3 (by decide) hab).elim
    · exact (hw_ne_v (hab.symm.trans hf0')).elim
    · rfl
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · exact (hw_ne 1 (by decide) hab.symm).elim
    · exact absurd (f.injective hab) (by decide)
    · rfl
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · exact (hw_ne 2 (by decide) hab.symm).elim
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · rfl
    · exact absurd (f.injective hab) (by decide)
    · exact (hw_ne 3 (by decide) hab.symm).elim
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · exact absurd (f.injective hab) (by decide)
    · rfl
  refine hfree ⟨⟨⟨g, hginj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (g a) (g b) ↔ (pathGraph 5).Adj a b
  fin_cases a <;> fin_cases b <;> dsimp only [g]
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (hf0'.symm ▸ hvw.symm) (by decide)
  · exact iff_of_false (hw_nadj 1 (by decide)) (by decide)
  · exact iff_of_false (hw_nadj 2 (by decide)) (by decide)
  · exact iff_of_false (hw_nadj 3 (by decide)) (by decide)
  · exact iff_of_true (hf0'.symm ▸ hvw) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ hw_nadj 1 (by decide) h.symm) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ hw_nadj 2 (by decide) h.symm) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ hw_nadj 3 (by decide) h.symm) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- **Observation 5 (`obs5`, `main.tex:1020-1024`)**: if `G` is `P_5^ind`-free and `H₁ ≠ H₂` are
two distinct components of `G \ X`, no `v ∈ X` starts induced `P_3`s into both `H₁` and `H₂`. -/
theorem obs5_not_indPathThree_both_components {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5)) {X : Set V}
    {H₁ H₂ : (G.induce Xᶜ).ConnectedComponent} (hH : H₁ ≠ H₂) {v : V} (_hv : v ∈ X) :
    ¬ (HasInducedPathInto G X v H₁ 3 ∧ HasInducedPathInto G X v H₂ 3) := by
  rintro ⟨⟨hpos₁, f₁, hf₁0, hf₁c⟩, ⟨hpos₂, f₂, hf₂0, hf₂c⟩⟩
  have hf₁0' : f₁ 0 = v := hf₁0
  have hf₂0' : f₂ 0 = v := hf₂0
  let g : Fin 5 → V
    | 0 => f₁ 2
    | 1 => f₁ 1
    | 2 => f₁ 0
    | 3 => f₂ 1
    | 4 => f₂ 2
  have hne12 : ∀ (i j : Fin 3), 0 < i.1 → 0 < j.1 → f₁ i ≠ f₂ j := fun i j hi hj ↦
    ne_of_ne_component hH (hf₁c i hi) (hf₂c j hj)
  have hnadj12 : ∀ (i j : Fin 3), 0 < i.1 → 0 < j.1 → ¬ G.Adj (f₁ i) (f₂ j) := fun i j hi hj ↦
    not_adj_of_ne_component hH (hf₁c i hi) (hf₂c j hj)
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [g] at hab
    · rfl
    · exact absurd (f₁.injective hab) (by decide)
    · exact absurd (f₁.injective hab) (by decide)
    · exact (hne12 2 1 (by decide) (by decide) hab).elim
    · exact (hne12 2 2 (by decide) (by decide) hab).elim
    · exact absurd (f₁.injective hab) (by decide)
    · rfl
    · exact absurd (f₁.injective hab) (by decide)
    · exact (hne12 1 1 (by decide) (by decide) hab).elim
    · exact (hne12 1 2 (by decide) (by decide) hab).elim
    · exact absurd (f₁.injective hab) (by decide)
    · exact absurd (f₁.injective hab) (by decide)
    · rfl
    · exact absurd (f₂.injective (hf₁0'.trans hf₂0'.symm ▸ hab)) (by decide)
    · exact absurd (f₂.injective (hf₁0'.trans hf₂0'.symm ▸ hab)) (by decide)
    · exact (hne12 2 1 (by decide) (by decide) hab.symm).elim
    · exact (hne12 1 1 (by decide) (by decide) hab.symm).elim
    · exact absurd (f₂.injective (hf₁0'.trans hf₂0'.symm ▸ hab.symm)) (by decide)
    · rfl
    · exact absurd (f₂.injective hab) (by decide)
    · exact (hne12 2 2 (by decide) (by decide) hab.symm).elim
    · exact (hne12 1 2 (by decide) (by decide) hab.symm).elim
    · exact absurd (f₂.injective (hf₁0'.trans hf₂0'.symm ▸ hab.symm)) (by decide)
    · exact absurd (f₂.injective hab) (by decide)
    · rfl
  refine hfree ⟨⟨⟨g, hginj⟩, fun {a b} ↦ ?_⟩⟩
  change G.Adj (g a) (g b) ↔ (pathGraph 5).Adj a b
  fin_cases a <;> fin_cases b <;> dsimp only [g]
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f₁.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f₁.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (hnadj12 2 1 (by decide) (by decide)) (by decide)
  · exact iff_of_false (hnadj12 2 2 (by decide) (by decide)) (by decide)
  · exact iff_of_true (f₁.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f₁.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (hnadj12 1 1 (by decide) (by decide)) (by decide)
  · exact iff_of_false (hnadj12 1 2 (by decide) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ absurd (f₁.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_true (f₁.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (by rw [hf₁0', ← hf₂0']; exact f₂.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false
      (by rw [hf₁0', ← hf₂0']; exact fun h ↦ absurd (f₂.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ hnadj12 2 1 (by decide) (by decide) h.symm) (by decide)
  · exact iff_of_false (fun h ↦ hnadj12 1 1 (by decide) (by decide) h.symm) (by decide)
  · exact iff_of_true (by rw [hf₁0', ← hf₂0']; exact f₂.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)
  · exact iff_of_true (f₂.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (fun h ↦ hnadj12 2 2 (by decide) (by decide) h.symm) (by decide)
  · exact iff_of_false (fun h ↦ hnadj12 1 2 (by decide) (by decide) h.symm) (by decide)
  · exact iff_of_false
      (by rw [hf₁0', ← hf₂0']; exact fun h ↦ absurd (f₂.map_rel_iff.mp h) (by decide)) (by decide)
  · exact iff_of_true (f₂.map_rel_iff.mpr (by decide)) (by decide)
  · exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- **Observation 6 (`obs6`, `main.tex:1026-1029`)**: if `G` is `P_5^ind`-free, `k`-connected
(`1 ≤ k`), `X.ncard = k`, and `G \ X` is disconnected, then for any `v ∈ X` and any non-neighbor
`u` of `v` in component `H` of `G \ X`, there is an induced `P_3` from `v` into `H`. -/
theorem obs6_exists_indPathThree_of_nonadj_component {G : SimpleGraph V} {k : ℕ}
    (hfree : G.IsInducedSubgraphFree (pathGraph 5))
    (hconn : G.IsVertexConnected k) (hk : 1 ≤ k) {X : Set V} (hX : X.ncard = k)
    (hnc : ¬ (G.induce Xᶜ).Connected) (H : (G.induce Xᶜ).ConnectedComponent)
    {v : V} (hv : v ∈ X) {u : (Xᶜ : Set V)}
    (huH : (G.induce Xᶜ).connectedComponentMk u = H) (hnadj : ¬ G.Adj v u.1) :
    HasInducedPathInto G X v H 3 := by
  classical
  let P_len : ℕ → Prop := fun n ↦
    ∃ w : (Xᶜ : Set V), (G.induce Xᶜ).connectedComponentMk w = H ∧
      G.Adj v w.1 ∧ ∃ p : (G.induce Xᶜ).Walk w u, p.length = n
  have hex_len : ∃ n, P_len n := by
    obtain ⟨w, hwH, hvw⟩ := obs1_cut_mem_exists_adj_component hconn hk hX hnc H hv
    obtain ⟨p⟩ := ConnectedComponent.exact (hwH.trans huH.symm)
    exact ⟨p.length, w, hwH, hvw, p, rfl⟩
  let n := Nat.find hex_len
  obtain ⟨w, hwH, hvw, p, hplen⟩ := Nat.find_spec hex_len
  have hmin : ∀ {w' : (Xᶜ : Set V)} (p' : (G.induce Xᶜ).Walk w' u),
      (G.induce Xᶜ).connectedComponentMk w' = H → G.Adj v w'.1 → n ≤ p'.length :=
    fun p' hw' hvw' ↦ Nat.find_min' hex_len ⟨_, hw', hvw', p', rfl⟩
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hwu : w = u := Walk.eq_of_length_eq_zero (hplen.trans hn0)
    exact hnadj (hwu ▸ hvw)
  have hno_shortcut : ∀ {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length),
      i < j → p.getVert i ≠ p.getVert j := by
    intro i j hi hj hij heq
    obtain ⟨z₁, qp, -, hz₁, hqp, -, -, -, -⟩ := walk_drop_step p i hi
    obtain ⟨z₂, qp₂, qs, hz₂, hqp₂, hsum2, -, -, -⟩ := walk_drop_step p j hj
    obtain ⟨p', hp'⟩ := walk_append_bridge qp qs (hz₁.trans (heq.trans hz₂.symm))
    have hlt : p'.length < n := by omega
    exact Nat.not_lt.mpr (hmin p' hwH hvw) hlt
  have hno_chord : ∀ {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length),
      i + 1 < j → ¬ (G.induce Xᶜ).Adj (p.getVert i) (p.getVert j) := by
    intro i j hi hj hij hadj
    obtain ⟨z₁, qp, -, hz₁, hqp, -, -, -, -⟩ := walk_drop_step p i hi
    obtain ⟨z₂, qp₂, qs, hz₂, hqp₂, hsum2, -, -, -⟩ := walk_drop_step p j hj
    have hadj' : (G.induce Xᶜ).Adj z₁ z₂ := by rw [hz₁, hz₂]; exact hadj
    let p' : (G.induce Xᶜ).Walk w u := qp.append (.cons hadj' qs)
    have hlt : p'.length < n := by simp [p', Walk.length_append]; omega
    exact Nat.not_lt.mpr (hmin p' hwH hvw) hlt
  have hno_v_adj : ∀ {i : ℕ}, 1 ≤ i → i ≤ p.length → ¬ G.Adj v (p.getVert i).1 := by
    intro i hi1 hip hadj
    obtain ⟨z, qp, qs, hz, hqp, hsum, -, -, -⟩ := walk_drop_step p i hip
    have hcomp : (G.induce Xᶜ).connectedComponentMk z = H :=
      (ConnectedComponent.sound qp.reachable.symm).trans hwH
    have hadj' : G.Adj v z.1 := by rw [hz]; exact hadj
    exact Nat.not_lt.mpr (hmin qs hcomp hadj') (by omega)
  by_cases hn1 : n = 1
  · have hplen1 : p.length = 1 := hplen.trans hn1
    have hwu : (G.induce Xᶜ).Adj w u := by
      cases p with
      | nil => simp at hplen1
      | @cons _ b _ hwb q =>
        cases q with
        | nil => exact hwb
        | cons _ _ => simp at hplen1
    let f : Fin 3 → V
      | 0 => v
      | 1 => w.1
      | 2 => u.1
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [f] at hab
      · rfl
      · exact (w.2 (hab ▸ hv)).elim
      · exact (u.2 (hab ▸ hv)).elim
      · exact (w.2 (hab.symm ▸ hv)).elim
      · rfl
      · exact (hwu.ne (Subtype.ext hab)).elim
      · exact (u.2 (hab.symm ▸ hv)).elim
      · exact (hwu.ne (Subtype.ext hab.symm)).elim
      · rfl
    refine ⟨by decide, ⟨⟨f, hfinj⟩, fun {a b} ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp only [f]
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
      · exact iff_of_true hvw (by decide)
      · exact iff_of_false hnadj (by decide)
      · exact iff_of_true hvw.symm (by decide)
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
      · exact iff_of_true hwu (by decide)
      · exact iff_of_false (fun h ↦ hnadj h.symm) (by decide)
      · exact iff_of_true hwu.symm (by decide)
      · exact iff_of_false (G.loopless.irrefl _) (by decide)
    · fin_cases i
      · exact (by decide : ¬ (0 < (0 : Fin 3).1)) hi |>.elim
      · exact ⟨w.2, hwH⟩
      · exact ⟨u.2, huH⟩
  · have hplen2 : 2 ≤ p.length := by omega
    let x₁ := p.getVert 0
    let x₂ := p.getVert 1
    let x₃ := p.getVert 2
    have hx₁_eq : x₁ = w := Walk.getVert_zero p
    have hx₁_adj : G.Adj v x₁.1 := by rw [congrArg Subtype.val hx₁_eq]; exact hvw
    have hx₁_H : (G.induce Xᶜ).connectedComponentMk x₁ = H :=
      (congrArg (G.induce Xᶜ).connectedComponentMk hx₁_eq).trans hwH
    have hadj_01 : (G.induce Xᶜ).Adj x₁ x₂ := p.adj_getVert_succ (by omega)
    have hadj_12 : (G.induce Xᶜ).Adj x₂ x₃ := p.adj_getVert_succ (by omega)
    let f4 : Fin 4 → V
      | 0 => v
      | 1 => x₁.1
      | 2 => x₂.1
      | 3 => x₃.1
    have hne_01 : x₁ ≠ x₂ := hno_shortcut (by omega) (by omega) (by decide)
    have hne_02 : x₁ ≠ x₃ := hno_shortcut (by omega) (by omega) (by decide)
    have hne_12 : x₂ ≠ x₃ := hno_shortcut (by omega) (by omega) (by decide)
    have hf4_inj : Function.Injective f4 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [f4] at hab
      · rfl
      · exact (x₁.2 (hab ▸ hv)).elim
      · exact (x₂.2 (hab ▸ hv)).elim
      · exact (x₃.2 (hab ▸ hv)).elim
      · exact (x₁.2 (hab.symm ▸ hv)).elim
      · rfl
      · exact (hne_01 (Subtype.ext hab)).elim
      · exact (hne_02 (Subtype.ext hab)).elim
      · exact (x₂.2 (hab.symm ▸ hv)).elim
      · exact (hne_01 (Subtype.ext hab.symm)).elim
      · rfl
      · exact (hne_12 (Subtype.ext hab)).elim
      · exact (x₃.2 (hab.symm ▸ hv)).elim
      · exact (hne_02 (Subtype.ext hab.symm)).elim
      · exact (hne_12 (Subtype.ext hab.symm)).elim
      · rfl
    have h4 : HasInducedPathInto G X v H 4 := by
      refine ⟨by decide, ⟨⟨f4, hf4_inj⟩, fun {a b} ↦ ?_⟩, rfl, fun i hi ↦ ?_⟩
      · fin_cases a <;> fin_cases b <;> simp only [f4]
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hx₁_adj (by decide)
        · exact iff_of_false (hno_v_adj (by decide) (by omega)) (by decide)
        · exact iff_of_false (hno_v_adj (by decide) (by omega)) (by decide)
        · exact iff_of_true hx₁_adj.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hadj_01 (by decide)
        · exact iff_of_false (hno_chord (by omega) (by omega) (by decide)) (by decide)
        · exact iff_of_false (fun h ↦ hno_v_adj (by decide) (by omega) h.symm) (by decide)
        · exact iff_of_true hadj_01.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
        · exact iff_of_true hadj_12 (by decide)
        · exact iff_of_false (fun h ↦ hno_v_adj (by decide) (by omega) h.symm) (by decide)
        · exact iff_of_false (fun h ↦ hno_chord (by omega) (by omega) (by decide) h.symm)
            (by decide)
        · exact iff_of_true hadj_12.symm (by decide)
        · exact iff_of_false (G.loopless.irrefl _) (by decide)
      · fin_cases i
        · exact ((by decide : ¬ (0 < (0 : Fin 4).1)) hi).elim
        · exact ⟨x₁.2, hx₁_H⟩
        · exact ⟨x₂.2, (ConnectedComponent.sound hadj_01.reachable.symm).trans hx₁_H⟩
        · exact ⟨x₃.2, (ConnectedComponent.sound hadj_12.reachable.symm).trans
            ((ConnectedComponent.sound hadj_01.reachable.symm).trans hx₁_H)⟩
    exact (obs4_no_indPathFour_from_cut hfree hconn hk hX hnc H hv h4).elim

end Observations

end Papers.arxiv_2604_25829
