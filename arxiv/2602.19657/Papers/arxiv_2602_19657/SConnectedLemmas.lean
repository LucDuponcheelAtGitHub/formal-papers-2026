module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, Paul G Spirakis,
   "Exploration of Always $S$-Connected Temporal Graphs", arXiv:2602.19657v1,
   https://arxiv.org/abs/2602.19657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19657.Tools
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Lemmas for Always $S$-Connected Exploration (Section 3)

This module formalizes Section 3 (`sec:big_generalisations`) of Duncan Adamson and Paul G.
Spirakis, *Exploration of Always $S$-Connected Temporal Graphs* (`arXiv:2602.19657v1`), including
the main exploration theorem (`thm:exploring_S_always_connected`), its full-graph corollary
(`col:total_exploration_m_agents`), and verified counterexamples + sharp repairs for three
intermediate lemmas (`lem:small_set_big_impact`, `lem:path_length`, and
`lem:spliting_X_by_go_and_return`) whose literal statements omit dependence on `m = |S|` or an
exact lifetime factor.

## Main results

- `Papers.arxiv_2602_19657.exists_temporalWalk_in_subset`:
  Lemma `lem:subset_point_to_point` (`main.tex:274-310`).
- `Papers.arxiv_2602_19657.counterexample_small_set_big_impact` and
  `Papers.arxiv_2602_19657.exists_small_dominating_subset`:
  Counterexample to the literal `2 k log |X|` bound of `lem:small_set_big_impact`
  (`main.tex:312-315`) and sharp repaired bound `(k + m - 1) * (Nat.log 2 |X| + 1)`.
- `Papers.arxiv_2602_19657.counterexample_path_length` and
  `Papers.arxiv_2602_19657.exists_long_temporalWalk_sqrt`:
  Counterexample to the literal `lem:path_length` (`main.tex:331-334`) and sharp repaired version
  under `m^2 * (Nat.log 2 |X| + 1) ≤ |X|`.
- `Papers.arxiv_2602_19657.counterexample_splitting_X_by_go_and_return` and
  `Papers.arxiv_2602_19657.exists_go_and_return_subset`:
  Counterexample to the literal `T = 2 n m^2` bound of `lem:spliting_X_by_go_and_return`
  (`main.tex:342-345`) and sharp repaired version for `T ≥ (2 m + 1) * B` with `B ≥ m * n`.
- `Papers.arxiv_2602_19657.exploring_S_always_connected_sharp`,
  `Papers.arxiv_2602_19657.exploring_S_always_connected`, and
  `Papers.arxiv_2602_19657.total_exploration_m_agents`:
  Theorem 1 (`thm:exploring_S_always_connected`, `main.tex:124-128`, `353-368`) and Corollary
  (`col:total_exploration_m_agents`, `main.tex:370-375`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section SliceHelpers

variable {V : Type u}

/-- Extending a walk on `[0, t)` by one edge `(x, w)` active at snapshot `t` reaches `w` within
`[0, t + 1)`. -/
private lemma hasTemporalWalk_prefix_succ {T : ℕ} {G : TemporalGraph V T} {t : Fin T} {v x w : V}
    (hx : (G.slice 0 t.val (by omega)).HasTemporalWalk v x) (hadj : (G t).Adj x w) :
    (G.slice 0 (t.val + 1) (by omega)).HasTemporalWalk v w := by
  rw [TemporalGraph.hasTemporalWalk_iff] at hx ⊢
  obtain ⟨w₁, hs₁, hf₁⟩ := hx
  let w₁' : TemporalWalk ((G.slice 0 (t.val + 1) (by omega)).slice 0 t.val (by omega)) :=
    TemporalWalk.mapLe (fun i ↦ by simp [TemporalGraph.slice_apply]) w₁
  let stepW : TemporalWalk ((G.slice 0 (t.val + 1) (by omega)).slice t.val 1 (by omega)) :=
    { pos := fun i ↦ if i.val = 0 then x else w
      step := fun s ↦ by
        have hs0 : s = 0 := Fin.ext (by omega)
        subst hs0
        have hG : (G.slice 0 (t.val + 1) (by omega)).slice t.val 1 (by omega) 0 = G t := by
          simp only [TemporalGraph.slice_apply]
          congr 1; exact Fin.ext (by simp)
        rw [hG]
        exact Or.inr hadj }
  have hm : w₁'.finish = stepW.start := (TemporalWalk.mapLe_finish _ w₁).trans hf₁
  refine ⟨TemporalWalk.append w₁' stepW hm, ?_, ?_⟩
  · exact (TemporalWalk.append_start w₁' stepW hm).trans
      ((TemporalWalk.mapLe_start _ w₁).trans hs₁)
  · exact TemporalWalk.append_finish w₁' stepW hm

/-- Prepending one edge `(w, x)` active at snapshot `t` before a walk from `x` to `v` on
`[t + 1, T)` reaches `v` from `w` on `[t, T)`. -/
private lemma hasTemporalWalk_suffix_pred {T : ℕ} {G : TemporalGraph V T} {t : Fin T} {v x w : V}
    (hx : (G.slice (t.val + 1) (T - (t.val + 1)) (by omega)).HasTemporalWalk x v)
    (hadj : (G t).Adj w x) :
    (G.slice t.val (T - t.val) (by omega)).HasTemporalWalk w v := by
  rw [TemporalGraph.hasTemporalWalk_iff] at hx ⊢
  obtain ⟨w₂, hs₂, hf₂⟩ := hx
  have hlen : 1 + (T - (t.val + 1)) = T - t.val := by omega
  let Gsub := G.slice t.val (1 + (T - (t.val + 1))) (by omega)
  let stepW : TemporalWalk (Gsub.slice 0 1 (by omega)) :=
    { pos := fun i ↦ if i.val = 0 then w else x
      step := fun s ↦ by
        have hs0 : s = 0 := Fin.ext (by omega)
        subst hs0
        have hG : Gsub.slice 0 1 (by omega) 0 = G t := by
          simp only [Gsub, TemporalGraph.slice_apply]
          exact congrArg G (Fin.ext (by simp))
        rw [hG]
        exact Or.inr hadj }
  let w₂' : TemporalWalk (Gsub.slice 1 (T - (t.val + 1)) (by omega)) :=
    TemporalWalk.mapLe (fun i ↦ by
      simp only [Gsub, TemporalGraph.slice_apply]
      have heq : (⟨t.val + (1 + i.val), by omega⟩ : Fin T) = ⟨t.val + 1 + i.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]) w₂
  have hm : stepW.finish = w₂'.start := by
    exact hs₂.symm.trans (TemporalWalk.mapLe_start _ w₂).symm
  let wfull := TemporalWalk.append stepW w₂' hm
  have hcast : ∀ {L₁ L₂ : ℕ} (h₁ : t.val + L₁ ≤ T) (h₂ : t.val + L₂ ≤ T) (hL : L₁ = L₂)
      (w0 : TemporalWalk (G.slice t.val L₁ h₁)),
      ∃ w1 : TemporalWalk (G.slice t.val L₂ h₂), w1.start = w0.start ∧ w1.finish = w0.finish := by
    intro L₁ L₂ h₁ h₂ hL w0
    subst hL
    exact ⟨w0, rfl, rfl⟩
  obtain ⟨wres, hres_s, hres_f⟩ := hcast (by omega) (by omega) hlen wfull
  refine ⟨wres, ?_, ?_⟩
  · rw [hres_s, TemporalWalk.append_start]; rfl
  · rw [hres_f, TemporalWalk.append_finish, TemporalWalk.mapLe_finish, hf₂]

/-- Monotonicity of prefix reachability in the cut point `a ≤ b ≤ T`. -/
private lemma hasTemporalWalk_prefix_mono {T a b : ℕ} {G : TemporalGraph V T}
    (hab : a ≤ b) (hb : b ≤ T) {u v : V}
    (h : (G.slice 0 a (by omega)).HasTemporalWalk u v) :
    (G.slice 0 b (by omega)).HasTemporalWalk u v := by
  have hsub : (G.slice 0 b (by omega)).slice 0 a (by omega) = G.slice 0 a (by omega) := by
    funext i; simp [TemporalGraph.slice_apply]
  have h' : ((G.slice 0 b (by omega)).slice 0 a (by omega)).HasTemporalWalk u v := by
    rwa [hsub]
  exact TemporalGraph.hasTemporalWalk_of_slice (by omega : 0 + a ≤ b) h'

/-- Monotonicity of suffix reachability in the start point `a ≤ b ≤ T`. -/
private lemma hasTemporalWalk_suffix_mono {T a b : ℕ} {G : TemporalGraph V T}
    (hab : a ≤ b) (hb : b ≤ T) {u v : V}
    (h : (G.slice b (T - b) (by omega)).HasTemporalWalk u v) :
    (G.slice a (T - a) (by omega)).HasTemporalWalk u v := by
  have hsub : (G.slice a (T - a) (by omega)).slice (b - a) (T - b) (by omega) =
      G.slice b (T - b) (by omega) := by
    funext i
    simp only [TemporalGraph.slice_apply]
    congr 1; exact Fin.ext (by simp; omega)
  have h' : ((G.slice a (T - a) (by omega)).slice (b - a) (T - b) (by omega)).HasTemporalWalk u v :=
    by rwa [hsub]
  exact TemporalGraph.hasTemporalWalk_of_slice (by omega : (b - a) + (T - b) ≤ T - a) h'

/-- Concatenating a prefix walk on `[0, a)` with a suffix walk on `[b, T)` when `a ≤ b`. -/
private lemma hasTemporalWalk_of_prefix_suffix {T a b : ℕ} {G : TemporalGraph V T}
    (hab : a ≤ b) (hb : b ≤ T) {u x v : V}
    (h1 : (G.slice 0 a (by omega)).HasTemporalWalk u x)
    (h2 : (G.slice b (T - b) (by omega)).HasTemporalWalk x v) :
    G.HasTemporalWalk u v := by
  have h2' := hasTemporalWalk_suffix_mono hab hb h2
  have hsum : a + (T - a) = T := by omega
  have h1' : ((G.slice 0 (a + (T - a)) (by omega)).slice 0 a (by omega)).HasTemporalWalk u x := by
    have heq : (G.slice 0 (a + (T - a)) (by omega)).slice 0 a (by omega) =
        G.slice 0 a (by omega) := by
      funext i; simp [TemporalGraph.slice_apply]
    rwa [heq]
  have h2'' : ((G.slice 0 (a + (T - a)) (by omega)).slice a (T - a) (by omega)).HasTemporalWalk
      x v := by
    have heq : (G.slice 0 (a + (T - a)) (by omega)).slice a (T - a) (by omega) =
        G.slice a (T - a) (by omega) := by
      funext i; simp [TemporalGraph.slice_apply]
    rwa [heq]
  have hcomb := TemporalGraph.hasTemporalWalk_append h1' h2''
  exact TemporalGraph.hasTemporalWalk_of_slice (by omega : 0 + (a + (T - a)) ≤ T) hcomb

end SliceHelpers

section SubsetPointToPoint

variable {V : Type u} [Fintype V]

/-- Exact integer form of Lemma `lem:subset_point_to_point` (`main.tex:274-310`):
if `G` is always `S`-connected, `|X| ≥ |S| + 1`, and
`2 * (∑ v, deg_{U(G)}(v)) < T * (|X| - (|S| - 1))`, then there exist distinct `v, u ∈ X` with a
temporal walk from `v` to `u`. -/
theorem exists_temporalWalk_in_subset_nat {T : ℕ} (G : TemporalGraph V T)
    [DecidableRel G.underlying.Adj] {S X : Finset V}
    (hconn : G.IsAlwaysSConnected (S : Set V))
    (hX : S.card + 1 ≤ X.card)
    (hT : 2 * (∑ v : V, G.underlying.degree v) < T * (X.card - (S.card - 1))) :
    ∃ v ∈ X, ∃ u ∈ X, v ≠ u ∧ G.HasTemporalWalk v u := by
  classical
  rw [TemporalGraph.isAlwaysSConnected_iff] at hconn
  by_contra hno
  push Not at hno
  -- Forward/backward reachable sets and their intersection `A v t`.
  let F : V → Fin T → Set V := fun v t ↦
    {w : V | (G.slice 0 t.val (by omega)).HasTemporalWalk v w}
  let B : V → Fin T → Set V := fun v t ↦
    {w : V | (G.slice (t.val + 1) (T - (t.val + 1)) (by omega)).HasTemporalWalk w v}
  let A : V → Fin T → Set V := fun v t ↦ F v t ∩ B v t
  have hv_mem_A : ∀ v t, v ∈ A v t := fun v t ↦
    ⟨TemporalGraph.hasTemporalWalk_refl _ v, TemporalGraph.hasTemporalWalk_refl _ v⟩
  let Active : Finset (V × Fin T) :=
    (X ×ˢ Finset.univ).filter fun p ↦
      ∃ x ∈ A p.1 p.2, ∃ w ∉ A p.1 p.2, (G p.2).Adj x w
  -- Claim 1: at each snapshot `t`, at most `S.card - 1` vertices of `X` are inactive.
  have hActive_per_t : ∀ t : Fin T,
      X.card - (S.card - 1) ≤ (X.filter fun v ↦ (v, t) ∈ Active).card := by
    intro t
    let Inactive : Finset V := X.filter fun v ↦ (v, t) ∉ Active
    have hsplit : (X.filter fun v ↦ (v, t) ∈ Active).card + Inactive.card = X.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp [Inactive]; tauto
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    suffices hInact_le : Inactive.card ≤ S.card - 1 by omega
    -- Every `v ∈ Inactive` has its entire `G t`-component contained in `A v t`.
    have hcomp_sub : ∀ v ∈ Inactive, ∀ u : V, (G t).Reachable v u → u ∈ A v t := by
      intro v hv u hreach
      simp only [Inactive, Active, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true, not_and, not_exists] at hv
      have hno_out : ∀ x ∈ A v t, ∀ w ∉ A v t, ¬ (G t).Adj x w := fun x hx w hw ↦
        hv.2 hv.1 x hx w hw
      obtain ⟨p⟩ := hreach
      have hwalk_closed : ∀ {a b : V}, a ∈ A v t → (G t).Walk a b → b ∈ A v t := by
        intro a b ha p
        induction p with
        | nil => exact ha
        | @cons x y z hxy _ ih =>
          have hy : y ∈ A v t := by
            by_contra hy_not
            exact hno_out x ha y hy_not hxy
          exact ih hy
      exact hwalk_closed (hv_mem_A v t) p
    -- Every `v ∈ Inactive` is the unique vertex of `X` in its `G t`-component.
    have huniq : ∀ v ∈ Inactive, ∀ u ∈ X, (G t).Reachable v u → u = v := by
      intro v hv u hu hreach
      by_contra hne
      have huA : u ∈ A v t := hcomp_sub v hv u hreach
      have huF : (G.slice 0 t.val (by omega)).HasTemporalWalk v u := huA.1
      have hwalk : G.HasTemporalWalk v u :=
        TemporalGraph.hasTemporalWalk_of_slice (by omega : 0 + t.val ≤ T) huF
      have hvX : v ∈ X := (Finset.mem_filter.mp hv).1
      exact hno v hvX u hu (Ne.symm hne) hwalk
    -- Map `Inactive` injectively into `S.image (G t).connectedComponentMk`.
    let C_S : Finset (G t).ConnectedComponent := S.image (G t).connectedComponentMk
    have hmaps : ∀ v ∈ Inactive, (G t).connectedComponentMk v ∈ C_S := by
      intro v _
      obtain ⟨s, hs, hreach⟩ := hconn t v
      refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach
    have hinj : Set.InjOn (G t).connectedComponentMk (Inactive : Set V) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hreach : (G t).Reachable v₁ v₂ := SimpleGraph.ConnectedComponent.eq.mp heq
      have hv₂X : v₂ ∈ X := (Finset.mem_filter.mp hv₂).1
      exact (huniq v₁ hv₁ v₂ hv₂X hreach).symm
    have hle_CS : Inactive.card ≤ C_S.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hCS_le : C_S.card ≤ S.card := Finset.card_image_le
    -- Moreover, `Inactive.card < S.card` (otherwise `Inactive` hits all components of `G t`,
    -- leaving no component for any vertex in `X \ Inactive`).
    have hlt_S : Inactive.card < S.card := by
      by_contra hge
      have heq_card : Inactive.card = C_S.card := by omega
      have himg_eq : Inactive.image (G t).connectedComponentMk = C_S := by
        apply Finset.eq_of_subset_of_card_le
        · intro c hc
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
          exact hmaps v hv
        · rw [Finset.card_image_of_injOn hinj, heq_card]
      have hInact_lt_X : Inactive.card < X.card := by omega
      obtain ⟨u, huX, huNot⟩ : ∃ u ∈ X, u ∉ Inactive := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card (show X ⊆ Inactive from hall)
        omega
      obtain ⟨s, hs, hsu⟩ := hconn t u
      have hcu : (G t).connectedComponentMk u ∈ C_S := by
        refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
        exact SimpleGraph.ConnectedComponent.eq.mpr hsu
      rw [← himg_eq] at hcu
      obtain ⟨v, hvI, hcv⟩ := Finset.mem_image.mp hcu
      have hreach : (G t).Reachable v u := SimpleGraph.ConnectedComponent.eq.mp hcv
      have huv : u = v := huniq v hvI u huX hreach
      exact huNot (huv ▸ hvI)
    omega
  -- Lower bound on `Active.card`.
  have hActive_lb : T * (X.card - (S.card - 1)) ≤ Active.card := by
    have hsum_eq : Active.card =
        ∑ t : Fin T, (X.filter fun v ↦ (v, t) ∈ Active).card := by
      rw [Finset.card_eq_sum_ones]
      have hbij : Active.card =
          ∑ t : Fin T, (Active.filter fun p ↦ p.2 = t).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨v, t⟩; simp
        · intro t₁ _ t₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
          exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
      rw [← Finset.card_eq_sum_ones, hbij]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨v, t'⟩ hp
        simp only [Finset.mem_filter] at hp ⊢
        have hvX : v ∈ X := (Finset.mem_product.mp (Finset.mem_filter.mp hp.1).1).1
        exact ⟨hvX, hp.2 ▸ hp.1⟩
      · intro ⟨v₁, t₁⟩ h1 ⟨v₂, t₂⟩ h2 heq
        simp only [Finset.mem_filter] at h1 h2
        exact Prod.ext heq (h1.2.trans h2.2.symm)
      · intro v hv
        simp only [Finset.mem_filter] at hv
        exact ⟨(v, t), Finset.mem_filter.mpr ⟨hv.2, rfl⟩, rfl⟩
    rw [hsum_eq]
    calc T * (X.card - (S.card - 1))
        = ∑ _t : Fin T, (X.card - (S.card - 1)) := by simp
      _ ≤ ∑ t : Fin T, (X.filter fun v ↦ (v, t) ∈ Active).card :=
          Finset.sum_le_sum fun t _ ↦ hActive_per_t t
  -- Claim 2: assign each `(v, t) ∈ Active` an oriented edge `(x, w)` of `U(G)`; each oriented
  -- edge has fiber of size at most 2.
  let D : Finset (V × V) := Finset.univ.filter fun e ↦ G.underlying.Adj e.1 e.2
  have hD_card : D.card = ∑ v : V, G.underlying.degree v := by
    have hpart : D = Finset.univ.biUnion fun v : V ↦
        (G.underlying.neighborFinset v).map
          ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨v, w⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ ⟨v, w, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, heq⟩ := hp₂
      exact (Prod.mk.inj heq).1.symm
  have hchoose_ex : ∀ p : V × Fin T, p ∈ Active →
      ∃ e : V × V, e ∈ D ∧ e.1 ∈ A p.1 p.2 ∧ e.2 ∉ A p.1 p.2 ∧ (G p.2).Adj e.1 e.2 := by
    intro p hp
    simp only [Active, Finset.mem_filter] at hp
    obtain ⟨x, hx, w, hw, hadj⟩ := hp.2
    refine ⟨(x, w), ?_, hx, hw, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.le_underlying p.2 hadj⟩
  let φ : V × Fin T → V × V := fun p ↦
    if hp : p ∈ Active then (hchoose_ex p hp).choose else (Classical.choice (by
      have : X.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨this.choose⟩), Classical.choice (by
      have : X.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨this.choose⟩))
  have hφ_spec : ∀ p ∈ Active,
      φ p ∈ D ∧ (φ p).1 ∈ A p.1 p.2 ∧ (φ p).2 ∉ A p.1 p.2 ∧ (G p.2).Adj (φ p).1 (φ p).2 := by
    intro p hp
    simp only [φ, hp, dite_true]
    exact (hchoose_ex p hp).choose_spec
  -- Subclaim 2a: any two active pairs mapped to the same oriented edge have the same vertex `v`.
  have hsame_v : ∀ p₁ ∈ Active, ∀ p₂ ∈ Active, φ p₁ = φ p₂ → p₁.1 = p₂.1 := by
    intro ⟨v₁, t₁⟩ hp₁ ⟨v₂, t₂⟩ hp₂ hφeq
    by_contra hne
    have hv₁X : v₁ ∈ X := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have hv₂X : v₂ ∈ X := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    obtain ⟨_, hx₁, _, _⟩ := hφ_spec (v₁, t₁) hp₁
    obtain ⟨_, hx₂, _, _⟩ := hφ_spec (v₂, t₂) hp₂
    rw [← hφeq] at hx₂
    by_cases hle : t₁.val ≤ t₂.val
    · have hwalk := hasTemporalWalk_of_prefix_suffix (by omega : t₁.val ≤ t₂.val + 1)
        (by omega : t₂.val + 1 ≤ T) hx₁.1 hx₂.2
      exact hno v₁ hv₁X v₂ hv₂X hne hwalk
    · have hwalk := hasTemporalWalk_of_prefix_suffix (by omega : t₂.val ≤ t₁.val + 1)
        (by omega : t₁.val + 1 ≤ T) hx₂.1 hx₁.2
      exact hno v₂ hv₂X v₁ hv₁X (Ne.symm hne) hwalk
  -- Subclaim 2b: no three active pairs with distinct times map to the same oriented edge.
  have hfiber_le : ∀ e ∈ D, (Active.filter fun p ↦ φ p = e).card ≤ 2 := by
    intro e _
    by_contra hgt
    push Not at hgt
    let Fib := Active.filter fun p ↦ φ p = e
    have h3 : 3 ≤ Fib.card := hgt
    -- Extract 3 distinct elements from `Fib`; since they all share `p.1`, their times are distinct.
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
        ∃ a ∈ Fib, ∃ b ∈ Fib, ∃ c ∈ Fib, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Fib.card)
      have hcard1 : 2 ≤ (Fib.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (Fib.erase a).card)
      have hba : b ≠ a := (Finset.mem_erase.mp hb').1
      have hb : b ∈ Fib := (Finset.mem_erase.mp hb').2
      have hcard2 : 1 ≤ ((Fib.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb']; omega
      obtain ⟨c, hc'⟩ := Finset.card_pos.mp hcard2
      have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1
      have hc : c ∈ Fib := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
      exact ⟨a, ha, b, hb, c, hc, hba.symm, hca.symm, hcb.symm⟩
    have htriple_contra : ∀ p₁ ∈ Fib, ∀ p₂ ∈ Fib, ∀ p₃ ∈ Fib,
        p₁.2 < p₂.2 → p₂.2 < p₃.2 → False := by
      intro p₁ h1 p₂ h2 p₃ h3 h12 h23
      have h1A := (Finset.mem_filter.mp h1).1
      have h2A := (Finset.mem_filter.mp h2).1
      have h3A := (Finset.mem_filter.mp h3).1
      have hφ1 := (Finset.mem_filter.mp h1).2
      have hφ2 := (Finset.mem_filter.mp h2).2
      have hφ3 := (Finset.mem_filter.mp h3).2
      have hv12 : p₁.1 = p₂.1 := hsame_v p₁ h1A p₂ h2A (hφ1.trans hφ2.symm)
      have hv32 : p₃.1 = p₂.1 := hsame_v p₃ h3A p₂ h2A (hφ3.trans hφ2.symm)
      obtain ⟨_, hx1, _, hadj1⟩ := hφ_spec p₁ h1A
      obtain ⟨_, _, hw2, _⟩ := hφ_spec p₂ h2A
      obtain ⟨_, hx3, _, hadj3⟩ := hφ_spec p₃ h3A
      rw [hφ1] at hx1 hadj1
      rw [hφ2] at hw2
      rw [hφ3] at hx3 hadj3
      rw [hv12] at hx1
      rw [hv32] at hx3
      have hwF : e.2 ∈ F p₂.1 p₂.2 :=
        hasTemporalWalk_prefix_mono (by omega : p₁.2.val + 1 ≤ p₂.2.val) (by omega)
          (hasTemporalWalk_prefix_succ hx1.1 hadj1)
      have hwB : e.2 ∈ B p₂.1 p₂.2 :=
        hasTemporalWalk_suffix_mono (by omega : p₂.2.val + 1 ≤ p₃.2.val) (by omega)
          (hasTemporalWalk_suffix_pred hx3.2 hadj3.symm)
      exact hw2 ⟨hwF, hwB⟩
    have hvab : a.1 = b.1 :=
      hsame_v a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hvac : a.1 = c.1 :=
      hsame_v a (Finset.mem_filter.mp ha).1 c (Finset.mem_filter.mp hc).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
    have htab : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext hvab h)
    have htac : a.2 ≠ c.2 := fun h ↦ hac (Prod.ext hvac h)
    have htbc : b.2 ≠ c.2 := fun h ↦ hbc (Prod.ext (hvab.symm.trans hvac) h)
    rcases lt_or_gt_of_ne htab with h1 | h1
    · rcases lt_or_gt_of_ne htbc with h2 | h2
      · exact htriple_contra a ha b hb c hc h1 h2
      · rcases lt_or_gt_of_ne htac with h3 | h3
        · exact htriple_contra a ha c hc b hb h3 h2
        · exact htriple_contra c hc a ha b hb h3 h1
    · rcases lt_or_gt_of_ne htac with h2 | h2
      · exact htriple_contra b hb a ha c hc h1 h2
      · rcases lt_or_gt_of_ne htbc with h3 | h3
        · exact htriple_contra b hb c hc a ha h3 h2
        · exact htriple_contra c hc b hb a ha h3 h1
  have hActive_ub : Active.card ≤ 2 * D.card := by
    have hpart : Active.card = ∑ e ∈ D, (Active.filter fun p ↦ φ p = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hp
          exact ⟨φ p, (hφ_spec p hp).1, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩
          exact hp
      · intro e₁ _ e₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
        exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    rw [hpart]
    calc ∑ e ∈ D, (Active.filter fun p ↦ φ p = e).card
        ≤ ∑ _e ∈ D, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * D.card := by simp [mul_comm]
  rw [hD_card] at hActive_ub
  omega

/-- Lemma `lem:subset_point_to_point` (`main.tex:274-310`), real-valued statement matching the
paper: if `G` is always `S`-connected with average degree `Δ`, `|X| ≥ |S| + 1`, and
`T ≥ 2 * Δ * n / (|X| - (|S| - 1)) + 1`, then there exist distinct `v, u ∈ X` with a temporal walk
from `v` to `u`. -/
theorem exists_temporalWalk_in_subset {T : ℕ} (G : TemporalGraph V T) {S X : Finset V}
    (hconn : G.IsAlwaysSConnected (S : Set V)) (hX : S.card + 1 ≤ X.card)
    (hT : 2 * G.avgDegree * (Fintype.card V : ℝ) / ((X.card - (S.card - 1) : ℕ) : ℝ) + 1 ≤
      (T : ℝ)) :
    ∃ v ∈ X, ∃ u ∈ X, v ≠ u ∧ G.HasTemporalWalk v u := by
  classical
  have hne : Nonempty V := by
    have : 0 < X.card := by omega
    obtain ⟨v, _⟩ := Finset.card_pos.mp this
    exact ⟨v⟩
  have hden_pos : (0 : ℝ) < ((X.card - (S.card - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hstrict : 2 * (∑ v : V, (G.underlying.degree v : ℝ)) <
      (T : ℝ) * ((X.card - (S.card - 1) : ℕ) : ℝ) := by
    rw [TemporalGraph.sum_degree_underlying_eq G]
    have hlt : 2 * G.avgDegree * (Fintype.card V : ℝ) / ((X.card - (S.card - 1) : ℕ) : ℝ) <
        (T : ℝ) := by linarith
    have hmul := (div_lt_iff₀ hden_pos).mp hlt
    linarith
  have hnat : 2 * (∑ v : V, G.underlying.degree v) < T * (X.card - (S.card - 1)) := by
    have hcast : ((2 * (∑ v : V, G.underlying.degree v) : ℕ) : ℝ) <
        ((T * (X.card - (S.card - 1)) : ℕ) : ℝ) := by
      push_cast
      exact hstrict
    exact_mod_cast hcast
  exact exists_temporalWalk_in_subset_nat G hconn hX hnat

end SubsetPointToPoint

section SmallSetBigImpact

variable {V : Type u} [Fintype V]

/-- Public counterexample to the literal `2 k log |X|` bound of Lemma `lem:small_set_big_impact`
(`main.tex:312-315`): on `m = 20` disjoint triangles (`n = 60`, `Δ = 2`, `k = 1`, `T = 241`,
`X = V` with `|X| = 60 ≥ 2 m + 2`), every subset `X' ⊆ X` reaching all of `X` has
`|X'| ≥ 20`, exceeding both `2 * k * Real.log |X|` and `2 * k * Real.logb 2 |X|`. -/
theorem counterexample_small_set_big_impact :
    ∃ (G : TemporalGraph (Fin 20 × Fin 3) 241) (S X : Finset (Fin 20 × Fin 3)),
      G.IsAlwaysSConnected (S : Set (Fin 20 × Fin 3)) ∧
      S.card = 20 ∧
      G.avgDegree = 2 ∧
      2 * S.card + 2 ≤ X.card ∧
      (2 * G.avgDegree * (Fintype.card (Fin 20 × Fin 3) : ℝ) / (1 : ℝ) + 1 = (241 : ℝ)) ∧
      ∀ X' ⊆ X, (∀ v ∈ X, ∃ u ∈ X', G.HasTemporalWalk u v) →
        2 * (1 : ℝ) * Real.log (X.card : ℝ) < (X'.card : ℝ) ∧
        2 * (1 : ℝ) * Real.logb 2 (X.card : ℝ) < (X'.card : ℝ) := by
  let H : SimpleGraph (Fin 20 × Fin 3) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  let G : TemporalGraph (Fin 20 × Fin 3) 241 := fun _ ↦ H
  let S : Finset (Fin 20 × Fin 3) := Finset.univ.image fun i : Fin 20 ↦ (i, (0 : Fin 3))
  let X : Finset (Fin 20 × Fin 3) := Finset.univ
  have hU : G.underlying = H := by
    ext p q
    simp [TemporalGraph.underlying_adj_iff, G]
  have hS_conn : G.IsAlwaysSConnected (S : Set (Fin 20 × Fin 3)) := by
    rw [TemporalGraph.isAlwaysSConnected_iff]
    intro t ⟨i, j⟩
    refine ⟨(i, 0), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
    by_cases hj : j = 0
    · subst hj; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨rfl, Ne.symm hj⟩
  have hS_card : S.card = 20 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    simp
  have havg : G.avgDegree = 2 := by
    classical
    have hdeg : ∀ v : Fin 20 × Fin 3, G.underlying.degree v = 2 := by
      intro ⟨i, j⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : G.underlying.neighborFinset (i, j) =
          (Finset.univ.erase j).map ⟨fun r ↦ (i, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨i', j'⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_erase,
          Finset.mem_univ, and_true, hU, H]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j', Ne.symm h2, Prod.ext h1 rfl⟩,
          fun ⟨_, hr, heq⟩ ↦ ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2 ▸ hr.symm⟩⟩
      rw [hnf, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    have hsum_eq := TemporalGraph.sum_degree_underlying_eq G
    have hsum : ∑ v : Fin 20 × Fin 3, (G.underlying.degree v : ℝ) = 120 := by
      simp [hdeg]
      norm_num
    rw [hsum] at hsum_eq
    simp only [Fintype.card_prod, Fintype.card_fin] at hsum_eq
    norm_num at hsum_eq
    linarith
  have hX_card : X.card = 60 := by simp [X]
  refine ⟨G, S, X, hS_conn, hS_card, havg, by omega, by rw [havg]; norm_num, ?_⟩
  intro X' _ hdom
  -- Every component `i : Fin 20` must contain at least one element of `X'`.
  have hhit : ∀ i : Fin 20, ∃ u ∈ X', u.1 = i := by
    intro i
    obtain ⟨u, huX', hw⟩ := hdom (i, 0) (Finset.mem_univ _)
    rw [TemporalGraph.hasTemporalWalk_iff] at hw
    obtain ⟨w, hs, hf⟩ := hw
    have hreach : G.underlying.Reachable u (i, 0) := by
      rw [← hs, ← hf]
      exact w.reachable_underlying_of_mem_visited w.finish_mem_visited
    rw [hU] at hreach
    obtain ⟨p⟩ := hreach
    have hfirst_eq : ∀ {a b : Fin 20 × Fin 3}, H.Walk a b → a.1 = b.1 := by
      intro a b p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact hadj.1.trans ih
    exact ⟨u, huX', hfirst_eq p⟩
  have h20 : 20 ≤ X'.card := by
    have hsub : (Finset.univ : Finset (Fin 20)) ⊆ X'.image Prod.fst := by
      intro i _
      obtain ⟨u, hu, rfl⟩ := hhit i
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    calc 20 = (Finset.univ : Finset (Fin 20)).card := by simp
      _ ≤ (X'.image Prod.fst).card := Finset.card_le_card hsub
      _ ≤ X'.card := Finset.card_image_le
  have h20r : (20 : ℝ) ≤ (X'.card : ℝ) := by exact_mod_cast h20
  have hlog_lt : Real.log (60 : ℝ) < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (60 : ℝ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog2_lt : Real.logb 2 (60 : ℝ) < 10 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hX_card]
  norm_num
  constructor <;> linarith

/-- One-phase greedy halving on an arbitrary finite directed reachability relation: given a bound
`A` on the independence number of the underlying undirected reachability graph on `Y`, there exists
an independent set `I ⊆ Y` (hence `|I| ≤ A`) whose forward reach covers at least half of `Y`. -/
private lemma exists_half_dominating_of_indep_le {α : Type*}
    (R : α → α → Prop) [DecidableRel R] (hrefl : ∀ x, R x x) (A : ℕ)
    (hindep : ∀ I : Finset α, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ R u v) → I.card ≤ A) :
    ∀ Y : Finset α, ∃ I ⊆ Y, I.card ≤ A ∧
      Y.card ≤ 2 * (Y.filter fun v ↦ ∃ u ∈ I, R u v).card := by
  classical
  -- Stronger inductive statement returning an actual independent set `I ⊆ Y`.
  suffices hstrong : ∀ (n : ℕ) (Y : Finset α), Y.card ≤ n →
      ∃ I ⊆ Y, (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ R u v) ∧
        Y.card ≤ 2 * (Y.filter fun v ↦ ∃ u ∈ I, R u v).card by
    intro Y
    obtain ⟨I, hIY, hI_ind, hcov⟩ := hstrong Y.card Y le_rfl
    exact ⟨I, hIY, hindep I hI_ind, hcov⟩
  intro n
  induction n with
  | zero =>
    intro Y hY
    have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hYe
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ n ih =>
    intro Y hY
    by_cases hYe : Y = ∅
    · subst hYe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYe
      -- Double counting: `∑ u ∈ Y, |F_Y u| = ∑ u ∈ Y, |B_Y u|`.
      have hsum_eq :
          (∑ u ∈ Y, (Y.filter fun v ↦ R u v).card) =
          (∑ v ∈ Y, (Y.filter fun u ↦ R u v).card) := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      -- Hence some `v₀ ∈ Y` satisfies `|B_Y v₀| ≤ |F_Y v₀|`.
      obtain ⟨v₀, hv₀Y, hv₀_ge⟩ :
          ∃ v₀ ∈ Y, (Y.filter fun u ↦ R u v₀).card ≤ (Y.filter fun v ↦ R v₀ v).card := by
        by_contra hall
        push Not at hall
        have hlt : (∑ u ∈ Y, (Y.filter fun v ↦ R u v).card) <
            (∑ v ∈ Y, (Y.filter fun u ↦ R u v).card) :=
          Finset.sum_lt_sum_of_nonempty hYne fun u hu ↦ hall u hu
        omega
      let F₀ : Finset α := Y.filter fun v ↦ R v₀ v
      let B₀ : Finset α := Y.filter fun u ↦ R u v₀
      let Y' : Finset α := Y \ (F₀ ∪ B₀)
      have hv₀_mem : v₀ ∈ F₀ ∪ B₀ :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv₀Y, hrefl v₀⟩)
      have hY'_card' : Y'.card ≤ n := by
        have hsub : Y' ⊆ Y.erase v₀ := by
          intro x hx
          simp only [Y', Finset.mem_sdiff, Finset.mem_erase] at hx ⊢
          exact ⟨fun heq ↦ hx.2 (heq ▸ hv₀_mem), hx.1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv₀Y] at hle
        omega
      obtain ⟨I', hI'sub, hI'ind, hI'cov⟩ := ih Y' hY'_card'
      have hv₀_not_I' : v₀ ∉ I' := fun h ↦
        (Finset.mem_sdiff.mp (hI'sub h)).2 hv₀_mem
      refine ⟨insert v₀ I', Finset.insert_subset_iff.mpr ⟨hv₀Y, hI'sub.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · intro u hu v hv hne
        simp only [Finset.mem_insert] at hu hv
        rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
        · exact absurd rfl hne
        · intro hR
          have hmem := hI'sub hv'
          exact (Finset.mem_sdiff.mp hmem).2
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hR⟩))
        · intro hR
          have hmem := hI'sub hu'
          exact (Finset.mem_sdiff.mp hmem).2
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmem).1, hR⟩))
        · exact hI'ind u hu' v hv' hne
      · let Cov' : Finset α := Y'.filter fun v ↦ ∃ u ∈ I', R u v
        have hdisj : Disjoint F₀ Cov' := by
          refine Finset.disjoint_left.mpr fun x hxF hxC ↦ ?_
          have hxY' : x ∈ Y' := (Finset.mem_filter.mp hxC).1
          exact (Finset.mem_sdiff.mp hxY').2 (Finset.mem_union_left _ hxF)
        have hcov_sub : F₀ ∪ Cov' ⊆ Y.filter fun v ↦ ∃ u ∈ insert v₀ I', R u v := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxF | hxC
          · simp only [F₀, Finset.mem_filter] at hxF ⊢
            exact ⟨hxF.1, v₀, Finset.mem_insert_self _ _, hxF.2⟩
          · simp only [Cov', Finset.mem_filter] at hxC ⊢
            obtain ⟨u, hu, hR⟩ := hxC.2
            exact ⟨(Finset.mem_sdiff.mp hxC.1).1, u, Finset.mem_insert_of_mem hu, hR⟩
        have hFB_sub : F₀ ∪ B₀ ⊆ Y :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hY_split : Y.card = (F₀ ∪ B₀).card + Y'.card := by
          have h := Finset.card_sdiff_add_card_eq_card hFB_sub
          change Y'.card + (F₀ ∪ B₀).card = Y.card at h
          omega
        have hFB_le : (F₀ ∪ B₀).card ≤ 2 * F₀.card := by
          have hu := Finset.card_union_le F₀ B₀
          have hBF : B₀.card ≤ F₀.card := hv₀_ge
          omega
        have hI'cov' : Y'.card ≤ 2 * Cov'.card := hI'cov
        have hcard_le := Finset.card_le_card hcov_sub
        rw [Finset.card_union_of_disjoint hdisj] at hcard_le
        omega

/-- Sharp repaired Lemma `lem:small_set_big_impact` (`main.tex:312-329`):
if `G` is always `S`-connected and `2 * (∑ v, deg_{U(G)}(v)) < T * k` (with `k ≥ 1`), then for
every subset `X ⊆ V` there exists a dominating subset `X' ⊆ X` of size at most
`(k + |S| - 1) * (Nat.log 2 |X| + 1)` such that every vertex in `X` is reachable from some vertex
in `X'`. When `k ≥ |S|` (in particular `|S| = 1`), this recovers `O(k log |X|)`. -/
theorem exists_small_dominating_subset {T k : ℕ} (hk : 1 ≤ k) (G : TemporalGraph V T)
    [DecidableRel G.underlying.Adj] {S X : Finset V}
    (hconn : G.IsAlwaysSConnected (S : Set V))
    (hT : 2 * (∑ v : V, G.underlying.degree v) < T * k) :
    ∃ X' ⊆ X, X'.card ≤ (k + S.card - 1) * (Nat.log 2 X.card + 1) ∧
      ∀ v ∈ X, ∃ u ∈ X', G.HasTemporalWalk u v := by
  classical
  let A := k + S.card - 1
  have hindep : ∀ I : Finset V,
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.HasTemporalWalk u v) → I.card ≤ A := by
    intro I hI
    by_contra hgt
    have hI_ge : S.card + 1 ≤ I.card := by omega
    have hmul : T * k ≤ T * (I.card - (S.card - 1)) := Nat.mul_le_mul_left T (by omega)
    obtain ⟨v, hv, u, hu, hne, hwalk⟩ :=
      exists_temporalWalk_in_subset_nat G hconn hI_ge (lt_of_lt_of_le hT hmul)
    exact hI v hv u hu hne hwalk
  -- Iterate the 1-phase halving lemma by strong induction on `|Y|`.
  suffices hiter : ∀ (n : ℕ) (Y : Finset V), Y.card ≤ n →
      ∃ R ⊆ Y, R.card ≤ A * (if Y.card = 0 then 0 else Nat.log 2 Y.card + 1) ∧
        ∀ v ∈ Y, ∃ u ∈ R, G.HasTemporalWalk u v by
    obtain ⟨R, hRX, hRcard, hRcov⟩ := hiter X.card X le_rfl
    refine ⟨R, hRX, ?_, hRcov⟩
    split_ifs at hRcard
    · exact hRcard.trans (Nat.zero_le _)
    · exact hRcard
  intro n
  induction n with
  | zero =>
    intro Y hY
    have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hYe
    exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | succ n ih =>
    intro Y hY
    by_cases hY0 : Y.card = 0
    · have hYe : Y = ∅ := Finset.card_eq_zero.mp hY0
      subst hYe
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · obtain ⟨I, hIY, hIcard, hIcov⟩ :=
        exists_half_dominating_of_indep_le G.HasTemporalWalk G.hasTemporalWalk_refl A hindep Y
      let Cov : Finset V := Y.filter fun v ↦ ∃ u ∈ I, G.HasTemporalWalk u v
      let Y' : Finset V := Y \ Cov
      have hCov_sub : Cov ⊆ Y := Finset.filter_subset _ _
      have hY'_card_add : Y'.card + Cov.card = Y.card := Finset.card_sdiff_add_card_eq_card hCov_sub
      have hIcov' : Y.card ≤ 2 * Cov.card := hIcov
      have hY'_half : 2 * Y'.card ≤ Y.card := by omega
      have hY'_lt : Y'.card < Y.card := by omega
      obtain ⟨R', hR'sub, hR'card, hR'cov⟩ := ih Y' (by omega)
      refine ⟨I ∪ R', Finset.union_subset hIY (hR'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · have hlog_step : (if Y'.card = 0 then 0 else Nat.log 2 Y'.card + 1) + 1 ≤
            Nat.log 2 Y.card + 1 := by
          split_ifs with h0
          · omega
          · have h2le : 2 * Y'.card ≤ Y.card := hY'_half
            have hle_div : Y'.card ≤ Y.card / 2 := by omega
            have hlog_le : Nat.log 2 Y'.card ≤ Nat.log 2 (Y.card / 2) :=
              Nat.log_mono_right hle_div
            have hdiv : Nat.log 2 (Y.card / 2) + 1 = Nat.log 2 Y.card := by
              have h2 : 2 ≤ Y.card := by omega
              rw [Nat.log_of_one_lt_of_le (by omega) h2]
            omega
        simp only [hY0, ite_false]
        calc (I ∪ R').card ≤ I.card + R'.card := Finset.card_union_le I R'
          _ ≤ A + A * (if Y'.card = 0 then 0 else Nat.log 2 Y'.card + 1) :=
              Nat.add_le_add hIcard hR'card
          _ = A * ((if Y'.card = 0 then 0 else Nat.log 2 Y'.card + 1) + 1) := by ring
          _ ≤ A * (Nat.log 2 Y.card + 1) := Nat.mul_le_mul_left A hlog_step
      · intro v hv
        by_cases hvC : v ∈ Cov
        · obtain ⟨u, huI, hw⟩ := (Finset.mem_filter.mp hvC).2
          exact ⟨u, Finset.mem_union_left _ huI, hw⟩
        · obtain ⟨u, huR', hw⟩ := hR'cov v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
          exact ⟨u, Finset.mem_union_right _ huR', hw⟩

end SmallSetBigImpact

section PathLength

variable {V : Type u} [Fintype V]

/-- Public counterexample to the literal statement of Lemma `lem:path_length` (`main.tex:331-334`):
on `m = 10000` disjoint edges (`n = 20000`, `Δ = 1`, `T = m * n = 200000000`, `X = V`), every
temporal walk visits at most `2` vertices, whereas `√(|X| / (Δ * log |X|)) / 16 > 2` for both
natural logarithm and base-2 logarithm. -/
theorem counterexample_path_length :
    ∃ (G : TemporalGraph (Fin 10000 × Fin 2) 200000000) (S X : Finset (Fin 10000 × Fin 2)),
      G.IsAlwaysSConnected (S : Set (Fin 10000 × Fin 2)) ∧
      S.card = 10000 ∧
      Fintype.card (Fin 10000 × Fin 2) * S.card = 200000000 ∧
      G.avgDegree = 1 ∧
      ∀ w : TemporalWalk G,
        ((w.visited ∩ (X : Set (Fin 10000 × Fin 2))).ncard : ℝ) <
          Real.sqrt ((X.card : ℝ) / (G.avgDegree * Real.log (X.card : ℝ))) / 16 ∧
        ((w.visited ∩ (X : Set (Fin 10000 × Fin 2))).ncard : ℝ) <
          Real.sqrt ((X.card : ℝ) / (G.avgDegree * Real.logb 2 (X.card : ℝ))) / 16 := by
  let H : SimpleGraph (Fin 10000 × Fin 2) :=
    { Adj := fun p q ↦ p.1 = q.1 ∧ p.2 ≠ q.2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.2 rfl⟩ }
  let G : TemporalGraph (Fin 10000 × Fin 2) 200000000 := fun _ ↦ H
  let S : Finset (Fin 10000 × Fin 2) := Finset.univ.image fun i : Fin 10000 ↦ (i, (0 : Fin 2))
  let X : Finset (Fin 10000 × Fin 2) := Finset.univ
  have hU : G.underlying = H := by
    ext p q; simp [TemporalGraph.underlying_adj_iff, G]
  have hS_conn : G.IsAlwaysSConnected (S : Set (Fin 10000 × Fin 2)) := by
    rw [TemporalGraph.isAlwaysSConnected_iff]
    intro _ ⟨i, j⟩
    refine ⟨(i, 0), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), ?_⟩
    by_cases hj : j = 0
    · subst hj; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨rfl, Ne.symm hj⟩
  have hS_card : S.card = 10000 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    simp
  have havg : G.avgDegree = 1 := by
    classical
    have hdeg : ∀ v : Fin 10000 × Fin 2, G.underlying.degree v = 1 := by
      intro ⟨i, j⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : G.underlying.neighborFinset (i, j) =
          (Finset.univ.erase j).map ⟨fun r ↦ (i, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨i', j'⟩
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_erase,
          Finset.mem_univ, and_true, hU, H]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j', Ne.symm h2, Prod.ext h1 rfl⟩,
          fun ⟨_, hr, heq⟩ ↦ ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2 ▸ hr.symm⟩⟩
      rw [hnf, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    have hsum_eq := TemporalGraph.sum_degree_underlying_eq G
    have hsum : ∑ v : Fin 10000 × Fin 2, (G.underlying.degree v : ℝ) = 20000 := by
      simp [hdeg]
    rw [hsum] at hsum_eq
    simp only [Fintype.card_prod, Fintype.card_fin] at hsum_eq
    norm_num at hsum_eq
    linarith
  have hX_card : X.card = 20000 := by simp [X]
  refine ⟨G, S, X, hS_conn, hS_card, by rw [hS_card]; simp, havg, ?_⟩
  intro w
  -- Every temporal walk stays in one `K_2` component, hence visits at most 2 vertices.
  have hvis_le : (w.visited ∩ (X : Set (Fin 10000 × Fin 2))).ncard ≤ 2 := by
    have hsub : w.visited ∩ (X : Set (Fin 10000 × Fin 2)) ⊆
        ({(w.start.1, 0), (w.start.1, 1)} : Set (Fin 10000 × Fin 2)) := by
      intro v hv
      have hreach : H.Reachable w.start v := by
        rw [← hU]; exact w.reachable_underlying_of_mem_visited hv.1
      obtain ⟨p⟩ := hreach
      have hf : ∀ {a b : Fin 10000 × Fin 2}, H.Walk a b → a.1 = b.1 := by
        intro a b p; induction p with | nil => rfl | cons h _ ih => exact h.1.trans ih
      have h1 : v.1 = w.start.1 := (hf p).symm
      match hv2 : v.2 with
      | ⟨0, _⟩ => left; exact Prod.ext h1 hv2
      | ⟨1, _⟩ => right; exact Prod.ext h1 hv2
    calc (w.visited ∩ (X : Set (Fin 10000 × Fin 2))).ncard
        ≤ ({(w.start.1, (0 : Fin 2)), (w.start.1, (1 : Fin 2))} : Set _).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 2 := by
          refine (Set.ncard_insert_le _ _).trans ?_
          simp
  have hvis_r : ((w.visited ∩ (X : Set (Fin 10000 × Fin 2))).ncard : ℝ) ≤ 2 := by
    exact_mod_cast hvis_le
  have hlog_pos : 0 < Real.log (20000 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (20000 : ℝ) < 15 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (20000 : ℝ) < (2 : ℝ) ^ (15 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (15 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 15
      _ = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog2_pos : 0 < Real.logb 2 (20000 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hlog2_lt : Real.logb 2 (20000 : ℝ) < 15 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have hgt_ln : (2 : ℝ) < Real.sqrt ((20000 : ℝ) / (1 * Real.log (20000 : ℝ))) / 16 := by
    have hsq : (32 : ℝ) ^ 2 < (20000 : ℝ) / (1 * Real.log (20000 : ℝ)) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith [hlog_lt]
    have hlt32 : (32 : ℝ) < Real.sqrt ((20000 : ℝ) / (1 * Real.log (20000 : ℝ))) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  have hgt_log2 : (2 : ℝ) < Real.sqrt ((20000 : ℝ) / (1 * Real.logb 2 (20000 : ℝ))) / 16 := by
    have hsq : (32 : ℝ) ^ 2 < (20000 : ℝ) / (1 * Real.logb 2 (20000 : ℝ)) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith [hlog2_lt]
    have hlt32 : (32 : ℝ) < Real.sqrt ((20000 : ℝ) / (1 * Real.logb 2 (20000 : ℝ))) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
      exact Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith
  rw [hX_card, havg, Nat.cast_ofNat]
  exact ⟨lt_of_le_of_lt hvis_r hgt_ln, lt_of_le_of_lt hvis_r hgt_log2⟩

/-- Core epoch-chaining construction for `lem:path_length`: given `q ≥ 1` and `k ≥ 1` with epoch
length `P` satisfying `(q - 1) * P ≤ T`, `2 * ∑ deg < P * k`, and
`(q - 1) * (k + |S| - 1) * (Nat.log 2 |X| + 1) < |X|`, there is a temporal walk starting and ending
in `X` that visits at least `q` distinct vertices of `X`. -/
theorem exists_long_temporalWalk_core {T q k P : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (G : TemporalGraph V T) [DecidableRel G.underlying.Adj] {S X : Finset V}
    (hconn : G.IsAlwaysSConnected (S : Set V))
    (hP_deg : 2 * (∑ v : V, G.underlying.degree v) < P * k)
    (hT : (q - 1) * P ≤ T)
    (hcov : (q - 1) * ((k + S.card - 1) * (Nat.log 2 X.card + 1)) < X.card) :
    ∃ w : TemporalWalk G, w.start ∈ X ∧ w.finish ∈ X ∧
      q ≤ (w.visited ∩ (X : Set V)).ncard := by
  classical
  -- Induct on `r = q - 1` generalizing `T` and `G`.
  have hchain : ∀ (r : ℕ) {T' : ℕ} (G' : TemporalGraph V T')
      [DecidableRel G'.underlying.Adj],
      G'.IsAlwaysSConnected (S : Set V) →
      2 * (∑ v : V, G'.underlying.degree v) < P * k →
      (hr : r * P ≤ T') →
      ∀ U : Finset V,
      r * ((k + S.card - 1) * (Nat.log 2 U.card + 1)) < U.card →
      ∃ (w : TemporalWalk G') (Vis : Finset V),
        Vis ⊆ U ∧ w.start ∈ Vis ∧ w.finish ∈ Vis ∧
        (∀ x ∈ Vis, x ∈ w.visited) ∧ r + 1 ≤ Vis.card := by
    intro r
    induction r with
    | zero =>
      intro T' G' _ _ _ _ U hU
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      refine ⟨TemporalWalk.stay G' v₀, {v₀}, Finset.singleton_subset_iff.mpr hv₀,
        by simp [TemporalWalk.stay_start], by simp [TemporalWalk.stay_finish],
        fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx]
          have h := TemporalWalk.start_mem_visited (TemporalWalk.stay G' v₀)
          rwa [TemporalWalk.stay_start] at h,
        by simp⟩
    | succ r ih =>
      intro T' G' _ hconn' hdeg' hr' U hU
      have hP_le : P ≤ T' := by nlinarith
      let G₁ := G'.slice 0 P (by omega)
      have hdeg1 : 2 * (∑ v : V, G₁.underlying.degree v) < P * k := by
        have hsum_le : ∑ v : V, G₁.underlying.degree v ≤ ∑ v : V, G'.underlying.degree v :=
          Finset.sum_le_sum fun v _ ↦ SimpleGraph.degree_le_of_le (G'.underlying_slice_le 0 P _)
        omega
      obtain ⟨R, hRU, hRcard, hRcov⟩ :=
        exists_small_dominating_subset hk G₁ (hconn'.slice 0 P (by omega)) hdeg1 (X := U)
      let U' : Finset V := U \ R
      have hU'_card : U'.card + R.card = U.card := Finset.card_sdiff_add_card_eq_card hRU
      have hlog_le : Nat.log 2 U'.card ≤ Nat.log 2 U.card :=
        Nat.log_mono_right (Finset.card_le_card Finset.sdiff_subset)
      have hU'_cov : r * ((k + S.card - 1) * (Nat.log 2 U'.card + 1)) < U'.card := by
        have h1 : r * ((k + S.card - 1) * (Nat.log 2 U'.card + 1)) ≤
            r * ((k + S.card - 1) * (Nat.log 2 U.card + 1)) :=
          Nat.mul_le_mul_left r (Nat.mul_le_mul_left _ (by omega))
        have h2 : (r + 1) * ((k + S.card - 1) * (Nat.log 2 U.card + 1)) =
            r * ((k + S.card - 1) * (Nat.log 2 U.card + 1)) +
              (k + S.card - 1) * (Nat.log 2 U.card + 1) := by ring
        omega
      let G₂ := G'.slice P (T' - P) (by omega)
      have hdeg2 : 2 * (∑ v : V, G₂.underlying.degree v) < P * k := by
        have hsum_le : ∑ v : V, G₂.underlying.degree v ≤ ∑ v : V, G'.underlying.degree v :=
          Finset.sum_le_sum fun v _ ↦ SimpleGraph.degree_le_of_le (G'.underlying_slice_le P _ _)
        omega
      have hr2 : r * P ≤ T' - P := by
        have : (r + 1) * P = r * P + P := by ring
        omega
      obtain ⟨w₂, Vis', hVis'U', hw₂s, hw₂f, hw₂v, hVis'card⟩ :=
        ih G₂ (hconn'.slice P (T' - P) (by omega)) hdeg2 hr2 U' hU'_cov
      have hw₂s_U : w₂.start ∈ U := Finset.sdiff_subset (hVis'U' hw₂s)
      obtain ⟨u₀, hu₀R, hw₁⟩ := hRcov w₂.start hw₂s_U
      rw [TemporalGraph.hasTemporalWalk_iff] at hw₁
      obtain ⟨w₁, hw₁s, hw₁f⟩ := hw₁
      have hsumT : P + (T' - P) = T' := by omega
      have hle₁ : ∀ i : Fin P,
          G₁ i ≤ (G'.slice 0 (P + (T' - P)) (by omega)).slice 0 P (by omega) i := fun i ↦ by
        simp [G₁, TemporalGraph.slice_apply]
      have hle₂ : ∀ i : Fin (T' - P),
          G₂ i ≤ (G'.slice 0 (P + (T' - P)) (by omega)).slice P (T' - P) (by omega) i :=
        fun i ↦ by simp [G₂, TemporalGraph.slice_apply]
      let w₁' : TemporalWalk ((G'.slice 0 (P + (T' - P)) (by omega)).slice 0 P (by omega)) :=
        TemporalWalk.mapLe hle₁ w₁
      let w₂' : TemporalWalk ((G'.slice 0 (P + (T' - P)) (by omega)).slice P (T' - P)
          (by omega)) :=
        TemporalWalk.mapLe hle₂ w₂
      have hm : w₁'.finish = w₂'.start :=
        (TemporalWalk.mapLe_finish _ w₁).trans (hw₁f.trans (TemporalWalk.mapLe_start _ w₂).symm)
      let wcomb := TemporalWalk.append w₁' w₂' hm
      let wfull := TemporalWalk.liftSlice (by omega : 0 + (P + (T' - P)) ≤ T') wcomb
      have hu₀_not : u₀ ∉ Vis' := fun h ↦ (Finset.mem_sdiff.mp (hVis'U' h)).2 hu₀R
      refine ⟨wfull, insert u₀ Vis', Finset.insert_subset_iff.mpr
        ⟨hRU hu₀R, hVis'U'.trans Finset.sdiff_subset⟩, ?_, ?_, ?_, ?_⟩
      · rw [TemporalWalk.liftSlice_start, TemporalWalk.append_start, TemporalWalk.mapLe_start, hw₁s]
        exact Finset.mem_insert_self u₀ Vis'
      · rw [TemporalWalk.liftSlice_finish, TemporalWalk.append_finish]
        dsimp only [w₂']
        rw [TemporalWalk.mapLe_finish]
        exact Finset.mem_insert_of_mem hw₂f
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [← hw₁s]
          apply TemporalWalk.visited_subset_liftSlice _ wcomb
          have hsub := TemporalWalk.visited_left_subset_append w₁' w₂' hm
          apply hsub
          dsimp only [w₁']
          rw [TemporalWalk.mapLe_visited]
          exact w₁.start_mem_visited
        · apply TemporalWalk.visited_subset_liftSlice _ wcomb
          have hsub := TemporalWalk.visited_right_subset_append w₁' w₂' hm
          apply hsub
          dsimp only [w₂']
          rw [TemporalWalk.mapLe_visited]
          exact hw₂v x hx'
      · rw [Finset.card_insert_of_notMem hu₀_not]
        omega
  obtain ⟨w, Vis, hVisX, hst, hfn, hvis, hcard⟩ :=
    hchain (q - 1) G hconn hP_deg hT X hcov
  refine ⟨w, hVisX hst, hVisX hfn, ?_⟩
  have hsub : (Vis : Set V) ⊆ w.visited ∩ (X : Set V) := fun x hx ↦ ⟨hvis x hx, hVisX hx⟩
  calc q = (q - 1) + 1 := by omega
    _ ≤ Vis.card := hcard
    _ = (Vis : Set V).ncard := (Set.ncard_coe_finset Vis).symm
    _ ≤ (w.visited ∩ (X : Set V)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Sharp repaired Lemma `lem:path_length` (`main.tex:331-340`):
if `G` is always `S`-connected with `|S| = m`, lifetime `T ≥ n` (in particular `T ≥ m * n`),
`X` is nonempty, and `m^2 * (Nat.log 2 |X| + 1) ≤ |X|`, then there exists a temporal walk
starting and ending in `X` that visits at least
`√(|X| / (max 1 Δ * (Nat.log 2 |X| + 1))) / 16` vertices of `X`. -/
theorem exists_long_temporalWalk_sqrt {T : ℕ} (G : TemporalGraph V T) {S X : Finset V}
    (hconn : G.IsAlwaysSConnected (S : Set V)) (hX : X.Nonempty)
    (hX_big : S.card ^ 2 * (Nat.log 2 X.card + 1) ≤ X.card)
    (hT : Fintype.card V ≤ T) :
    ∃ w : TemporalWalk G, w.start ∈ X ∧ w.finish ∈ X ∧
      Real.sqrt ((X.card : ℝ) / (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / 16 ≤
        ((w.visited ∩ (X : Set V)).ncard : ℝ) := by
  classical
  set n := Fintype.card V
  set m := S.card
  set L := Nat.log 2 X.card + 1
  set D : ℝ := max 1 G.avgDegree
  set target : ℝ := Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) / 16
  have hD_ge1 : (1 : ℝ) ≤ D := le_max_left 1 G.avgDegree
  have hD_pos : (0 : ℝ) < D := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hX_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hn_ge_X : X.card ≤ n := Finset.card_le_univ X
  have hne : Nonempty V := ⟨hX.choose⟩
  by_cases ht1 : target ≤ 1
  · obtain ⟨v₀, hv₀⟩ := hX
    refine ⟨TemporalWalk.stay G v₀, by simpa [TemporalWalk.stay_start] using hv₀,
      by simpa [TemporalWalk.stay_finish] using hv₀, ?_⟩
    have h1 : (1 : ℕ) ≤ ((TemporalWalk.stay G v₀).visited ∩ (X : Set V)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, by
        have h := TemporalWalk.start_mem_visited (TemporalWalk.stay G v₀)
        rwa [TemporalWalk.stay_start] at h, hv₀⟩
    have h1r : (1 : ℝ) ≤ (((TemporalWalk.stay G v₀).visited ∩ (X : Set V)).ncard : ℝ) := by
      exact_mod_cast h1
    linarith
  · push Not at ht1
    -- Here `target > 1`, so `√(X / (D * L)) > 16`, hence `X > 256 * D * L`.
    set q : ℕ := Nat.ceil target
    have hq_ge2 : 2 ≤ q := by
      have : 1 < q := Nat.lt_ceil.mpr (by simpa using ht1)
      omega
    have hq_le : (q : ℝ) ≤ 2 * target := by
      have hceil : (q : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hsqrt_gt : (16 : ℝ) < Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) := by
      dsimp [target] at ht1; linarith
    have hX_gt_256 : 256 * (D * (L : ℝ)) < (X.card : ℝ) := by
      have hsq : (16 : ℝ) ^ 2 < (X.card : ℝ) / (D * (L : ℝ)) := by
        have h1 : (16 : ℝ) ^ 2 < (Real.sqrt ((X.card : ℝ) / (D * (L : ℝ)))) ^ 2 :=
          sq_lt_sq' (by linarith) hsqrt_gt
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hdl : 0 < D * (L : ℝ) := by positivity
      have hmul := (lt_div_iff₀ hdl).mp hsq
      linarith
    set kReal : ℝ := Real.sqrt (D * (X.card : ℝ) / (L : ℝ))
    have hkReal_ge1 : (1 : ℝ) ≤ kReal := by
      have hge1 : (1 : ℝ) ≤ D * (X.card : ℝ) / (L : ℝ) := by
        rw [one_le_div hL_pos]
        nlinarith
      exact Real.one_le_sqrt.mpr hge1
    set k : ℕ := Nat.ceil kReal
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : kReal ≤ (k : ℝ) := Nat.le_ceil kReal
      rw [h0, Nat.cast_zero] at hle
      linarith)
    have hk_ge : kReal ≤ (k : ℝ) := Nat.le_ceil kReal
    have hk_le : (k : ℝ) ≤ 2 * kReal := by
      have hlt : (k : ℝ) < kReal + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    set P : ℕ := 2 * (∑ v : V, G.underlying.degree v) / k + 1
    have hP_deg : 2 * (∑ v : V, G.underlying.degree v) < P * k := by
      have hmod := Nat.div_add_mod (2 * (∑ v : V, G.underlying.degree v)) k
      have hlt := Nat.mod_lt (2 * (∑ v : V, G.underlying.degree v)) (by omega : 0 < k)
      have hmul : P * k = k * (2 * (∑ v : V, G.underlying.degree v) / k) + k := by
        dsimp [P]; ring
      omega
    -- Check epoch budget `(q - 1) * P ≤ n ≤ T`.
    have hsum_le_Dn : (∑ v : V, (G.underlying.degree v : ℝ)) ≤ D * (n : ℝ) := by
      rw [TemporalGraph.sum_degree_underlying_eq G]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 G.avgDegree) (Nat.cast_nonneg _)
    have hP_real : (P : ℝ) ≤ 2 * D * (n : ℝ) / kReal + 1 := by
      have hdiv_le : ((2 * (∑ v : V, G.underlying.degree v) / k : ℕ) : ℝ) ≤
          2 * D * (n : ℝ) / kReal := by
        have h1 : ((2 * (∑ v : V, G.underlying.degree v) / k : ℕ) : ℝ) ≤
            (2 * (∑ v : V, (G.underlying.degree v : ℝ))) / (k : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
          have hnat : (2 * (∑ v : V, G.underlying.degree v) / k) * k ≤
              2 * (∑ v : V, G.underlying.degree v) := Nat.div_mul_le_self _ _
          exact_mod_cast hnat
        have h2 : (2 * (∑ v : V, (G.underlying.degree v : ℝ))) / (k : ℝ) ≤
            (2 * D * (n : ℝ)) / kReal := by
          apply div_le_div₀ (by positivity) (by linarith) (by linarith) hk_ge
        exact h1.trans h2
      dsimp [P]
      push_cast
      linarith
    have hprod_sqrt : Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) / kReal = 1 / D := by
      have h1 : kReal = Real.sqrt (D * (X.card : ℝ) / (L : ℝ)) := rfl
      rw [h1, ← Real.sqrt_div (by positivity)]
      have hsimp : (X.card : ℝ) / (D * (L : ℝ)) / (D * (X.card : ℝ) / (L : ℝ)) = (1 / D) ^ 2 := by
        field_simp
      rw [hsimp, Real.sqrt_sq (by positivity)]
    have hq_le_n8 : (q : ℝ) ≤ (n : ℝ) / 8 := by
      have hsqrt_le : Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) ≤ (X.card : ℝ) := by
        have hle1 : (X.card : ℝ) / (D * (L : ℝ)) ≤ (X.card : ℝ) ^ 2 := by
          have hdl1 : (1 : ℝ) ≤ D * (L : ℝ) := by
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_pos _)
            nlinarith
          have h1 : (X.card : ℝ) / (D * (L : ℝ)) ≤ (X.card : ℝ) :=
            div_le_self (le_of_lt hX_pos) hdl1
          have h2 : (X.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
            have hX1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hX)
            nlinarith
          exact h1.trans h2
        calc Real.sqrt ((X.card : ℝ) / (D * (L : ℝ)))
            ≤ Real.sqrt ((X.card : ℝ) ^ 2) := Real.sqrt_le_sqrt hle1
          _ = (X.card : ℝ) := Real.sqrt_sq (le_of_lt hX_pos)
      have hXn : (X.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_X
      calc (q : ℝ) ≤ 2 * target := hq_le
        _ = Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) / 8 := by dsimp [target]; ring
        _ ≤ (n : ℝ) / 8 := by linarith
    have hT_budget : (q - 1) * P ≤ T := by
      suffices hle_n : (((q - 1) * P : ℕ) : ℝ) ≤ (n : ℝ) by
        have hnat : (q - 1) * P ≤ n := by exact_mod_cast hle_n
        omega
      have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast Nat.sub_le q 1
      calc (((q - 1) * P : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) * (P : ℝ) := by push_cast; rfl
        _ ≤ (q : ℝ) * (2 * D * (n : ℝ) / kReal + 1) :=
            mul_le_mul hq1_le hP_real (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = (q : ℝ) * (2 * D * (n : ℝ) / kReal) + (q : ℝ) := by ring
        _ ≤ (2 * target) * (2 * D * (n : ℝ) / kReal) + (n : ℝ) / 8 := by
            apply add_le_add _ hq_le_n8
            exact mul_le_mul_of_nonneg_right hq_le (by positivity)
        _ = (Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) / kReal) * (D * (n : ℝ) / 4) +
              (n : ℝ) / 8 := by
            dsimp [target]; ring
        _ = (1 / D) * (D * (n : ℝ) / 4) + (n : ℝ) / 8 := by rw [hprod_sqrt]
        _ = (n : ℝ) / 4 + (n : ℝ) / 8 := by field_simp
        _ ≤ (n : ℝ) := by linarith
    -- Check covering budget `(q - 1) * ((k + m - 1) * L) < X.card`.
    have hcov_budget : (q - 1) * ((k + m - 1) * L) < X.card := by
      suffices hreal : (((q - 1) * ((k + m - 1) * L) : ℕ) : ℝ) < (X.card : ℝ) by
        exact_mod_cast hreal
      have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ 2 * target :=
        (Nat.cast_le.mpr (Nat.sub_le q 1)).trans hq_le
      have hkm_le : ((k + m - 1 : ℕ) : ℝ) ≤ 2 * kReal + (m : ℝ) := by
        have h1 : k + m - 1 ≤ k + m := Nat.sub_le _ 1
        have h1r : ((k + m - 1 : ℕ) : ℝ) ≤ (k : ℝ) + (m : ℝ) := by exact_mod_cast h1
        linarith
      have hprod_k : Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) * kReal * (L : ℝ) = (X.card : ℝ) := by
        dsimp [kReal]
        rw [← Real.sqrt_mul (by positivity)]
        have hsimp : (X.card : ℝ) / (D * (L : ℝ)) * (D * (X.card : ℝ) / (L : ℝ)) =
            ((X.card : ℝ) / (L : ℝ)) ^ 2 := by
          field_simp
        rw [hsimp, Real.sqrt_sq (by positivity)]
        field_simp
      have hprod_m :
          Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) * (m : ℝ) * (L : ℝ) ≤ (X.card : ℝ) := by
        have hXbig_r : (m : ℝ) ^ 2 * (L : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX_big
        have hle_D : (X.card : ℝ) / (D * (L : ℝ)) ≤ (X.card : ℝ) / (L : ℝ) := by
          apply div_le_div_of_nonneg_left (le_of_lt hX_pos) hL_pos
          nlinarith
        have hsq : (Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) * (m : ℝ) * (L : ℝ)) ^ 2 ≤
            (X.card : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          calc (X.card : ℝ) / (D * (L : ℝ)) * (m : ℝ) ^ 2 * (L : ℝ) ^ 2
              ≤ (X.card : ℝ) / (L : ℝ) * (m : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
                gcongr
            _ = (X.card : ℝ) * ((m : ℝ) ^ 2 * (L : ℝ)) := by field_simp
            _ ≤ (X.card : ℝ) * (X.card : ℝ) := by gcongr
            _ = (X.card : ℝ) ^ 2 := by ring
        nlinarith [Real.sqrt_nonneg ((X.card : ℝ) / (D * (L : ℝ)))]
      calc (((q - 1) * ((k + m - 1) * L) : ℕ) : ℝ)
          = ((q - 1 : ℕ) : ℝ) * (((k + m - 1 : ℕ) : ℝ) * (L : ℝ)) := by push_cast; rfl
        _ ≤ (2 * target) * ((2 * kReal + (m : ℝ)) * (L : ℝ)) := by
            apply mul_le_mul hq1_le _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hkm_le (le_of_lt hL_pos)
        _ = (Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) * kReal * (L : ℝ)) / 4 +
              (Real.sqrt ((X.card : ℝ) / (D * (L : ℝ))) * (m : ℝ) * (L : ℝ)) / 8 := by
            dsimp [target]; ring
        _ ≤ (X.card : ℝ) / 4 + (X.card : ℝ) / 8 := by
            rw [hprod_k]; linarith
        _ < (X.card : ℝ) := by linarith
    obtain ⟨w, hst, hfn, hcard⟩ :=
      exists_long_temporalWalk_core (by omega : 1 ≤ q) hk_pos G hconn hP_deg hT_budget hcov_budget
    refine ⟨w, hst, hfn, ?_⟩
    have hq_real : target ≤ (q : ℝ) := Nat.le_ceil target
    have hcard_r : (q : ℝ) ≤ ((w.visited ∩ (X : Set V)).ncard : ℝ) := by exact_mod_cast hcard
    exact hq_real.trans hcard_r

end PathLength

section SplittingByGoAndReturn

variable {V : Type u} [Fintype V]

/-- Public counterexample to the literal `T = 2 n m^2` bound of Lemma
`lem:spliting_X_by_go_and_return` (`main.tex:342-345`): on the static path `P_6` (`n = 6`,
`S = {0}`, `m = 1`, `T = 2 * 6 * 1^2 = 12`, `X = {5}`), the first of `2 m + 1 = 3` blocks has
length `T / 3 = 4 < 5 = dist(0, 5)`, so no temporal walk from `0` to `5` exists in the first
block (for the only interior index `t = 2 ∈ [2, 2 m]`, prefix length `(t - 1) * (T / 3) = 4`). -/
theorem counterexample_splitting_X_by_go_and_return :
    ∃ (G : TemporalGraph (Fin 6) 12) (S X : Finset (Fin 6)),
      G.IsAlwaysSConnected (S : Set (Fin 6)) ∧
      S.card = 1 ∧
      2 * Fintype.card (Fin 6) * S.card ^ 2 = 12 ∧
      X.Nonempty ∧
      ∀ v ∈ S, ∀ u ∈ X,
        ¬ (G.slice 0 (12 / (2 * S.card + 1))
            (by rw [zero_add]; exact Nat.div_le_self 12 _)).HasTemporalWalk v u := by
  let P6 : SimpleGraph (Fin 6) :=
    { Adj := fun a b ↦ a.val + 1 = b.val ∨ b.val + 1 = a.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  let G : TemporalGraph (Fin 6) 12 := fun _ ↦ P6
  let S : Finset (Fin 6) := {0}
  let X : Finset (Fin 6) := {5}
  have hS_conn : G.IsAlwaysSConnected (S : Set (Fin 6)) := by
    rw [TemporalGraph.isAlwaysSConnected_iff]
    intro _ v
    refine ⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0), ?_⟩
    obtain ⟨k, hk⟩ := v
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hprev := ih (by omega)
      have hadj : P6.Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact hprev.trans hadj.reachable
  refine ⟨G, S, X, hS_conn, by simp [S], by simp [S], ⟨5, Finset.mem_singleton_self 5⟩, ?_⟩
  intro v hv u hu hw
  rw [Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hu] at hw
  rw [TemporalGraph.hasTemporalWalk_iff] at hw
  obtain ⟨w, hs, hf⟩ := hw
  -- Along any walk in `P6`, the coordinate increases by at most `1` per snapshot.
  have hbound : ∀ i : Fin (12 / (2 * S.card + 1) + 1), (w.pos i).val ≤ i.val := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      have h0 : w.pos ⟨0, hk⟩ = 0 := hs
      rw [h0]
      simp
    | succ k ih =>
      have hprev : (w.pos ⟨k, by omega⟩).val ≤ k := ih (by omega)
      have hstep := w.step ⟨k, by omega⟩
      have hc : (⟨k, by omega⟩ : Fin (12 / (2 * S.card + 1))).castSucc = ⟨k, by omega⟩ :=
        Fin.ext rfl
      have hsc : (⟨k, by omega⟩ : Fin (12 / (2 * S.card + 1))).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
      rw [hc, hsc] at hstep
      dsimp only
      rcases hstep with heq | hadj
      · rw [heq]; omega
      · simp only [TemporalGraph.slice_apply, G, P6] at hadj
        omega
  have hlast := hbound (Fin.last (12 / (2 * S.card + 1)))
  change w.pos (Fin.last _) = 5 at hf
  rw [hf] at hlast
  simp [S] at hlast

/-- Sharp repaired Lemma `lem:spliting_X_by_go_and_return` (`main.tex:342-349`):
if `G` is always `S`-connected (`S` nonempty, `m = |S|`), `B ≥ m * n`, and `(2 m + 1) * B ≤ T`,
then for any subset `X ⊆ V` there exist a block index `j : Fin m`, a vertex `v ∈ S`, and a subset
`X' ⊆ X` with `|X| ≤ m^2 * |X'|` (hence `|X'| ≥ |X| / m^2 ≥ |X| / (2 m^2)`) such that for every
`u ∈ X'`, `v` reaches `u` within prefix `[0, (2 j + 1) * B)` and `u` returns to `v` within suffix
`[(2 j + 2) * B, T)`. -/
theorem exists_go_and_return_subset {T B : ℕ} (G : TemporalGraph V T) {S X : Finset V}
    (hS : S.Nonempty) (hconn : G.IsAlwaysSConnected (S : Set V))
    (hB : S.card * Fintype.card V ≤ B)
    (hT : (2 * S.card + 1) * B ≤ T) :
    ∃ (j : Fin S.card) (v : V) (_ : v ∈ S) (X' : Finset V),
      X' ⊆ X ∧ X.card ≤ S.card ^ 2 * X'.card ∧
      (∀ u ∈ X', (G.slice 0 ((2 * j.val + 1) * B) (by
        have hj := j.isLt; nlinarith)).HasTemporalWalk v u) ∧
      (∀ u ∈ X', (G.slice ((2 * j.val + 2) * B) (T - (2 * j.val + 2) * B) (by
        have hj := j.isLt
        have : (2 * j.val + 2) * B ≤ T := by nlinarith
        omega)).HasTemporalWalk u v) := by
  classical
  rw [TemporalGraph.isAlwaysSConnected_iff] at hconn
  set n := Fintype.card V
  set m := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hS
  -- Helper: in any slice of length `B ≥ m * n`, for each `u` there is `s ∈ S` with walks both
  -- `s ⇝ u` and `u ⇝ s` inside that slice.
  have hblock_reach : ∀ (a : ℕ) (ha : a + B ≤ T) (u : V),
      ∃ s ∈ S, (G.slice a B ha).HasTemporalWalk s u ∧ (G.slice a B ha).HasTemporalWalk u s := by
    intro a ha u
    have hsum : B ≤ ∑ s ∈ S,
        (Finset.univ.filter fun t : Fin B ↦ (G.slice a B ha t).Reachable s u).card := by
      have hsub : (Finset.univ : Finset (Fin B)) ⊆
          S.biUnion fun s ↦ Finset.univ.filter fun t : Fin B ↦
            (G.slice a B ha t).Reachable s u := by
        intro t _
        obtain ⟨s, hs, hreach⟩ := hconn ⟨a + t.val, by omega⟩ u
        exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hreach⟩⟩
      calc B = (Finset.univ : Finset (Fin B)).card := (Fintype.card_fin B).symm
        _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    obtain ⟨s, hsS, hsmax⟩ := Finset.exists_max_image S
      (fun s ↦ (Finset.univ.filter fun t : Fin B ↦ (G.slice a B ha t).Reachable s u).card) hS
    let A := Finset.univ.filter fun t : Fin B ↦ (G.slice a B ha t).Reachable s u
    have hA_card : n ≤ A.card := by
      have hle : B ≤ m * A.card := by
        calc B ≤ _ := hsum
          _ ≤ ∑ _x ∈ S, A.card := Finset.sum_le_sum fun x hx ↦ hsmax x hx
          _ = m * A.card := by simp [m]
      exact Nat.le_of_mul_le_mul_left (by nlinarith) hm_pos
    obtain ⟨idx, hmono, hmem⟩ := exists_strictMono_of_le_card_finset hA_card
    refine ⟨s, hsS, ?_, ?_⟩
    · refine exists_temporalWalk_of_connected_snapshots (G.slice a B ha) s u hmono fun i ↦ ?_
      exact (Finset.mem_filter.mp (hmem i)).2
    · refine exists_temporalWalk_of_connected_snapshots (G.slice a B ha) u s hmono fun i ↦ ?_
      exact (Finset.mem_filter.mp (hmem i)).2.symm
  -- For each `u ∈ V`, look at the `m + 1` even-indexed blocks `2 * r * B` (`r : Fin (m + 1)`).
  have hex_pair : ∀ u : V, ∃ (j : Fin S.card) (s : {x // x ∈ S}),
      (G.slice 0 ((2 * j.val + 1) * B) (by have := j.isLt; nlinarith)).HasTemporalWalk s.val u ∧
      (G.slice ((2 * j.val + 2) * B) (T - (2 * j.val + 2) * B)
        (by
          have := j.isLt
          have : (2 * j.val + 2) * B ≤ T := by nlinarith
          omega)).HasTemporalWalk u s.val := by
    intro u
    let pick : Fin (m + 1) → {x // x ∈ S} := fun r ↦
      have hle : 2 * r.val * B + B ≤ T := by have := r.isLt; nlinarith
      let ex := hblock_reach (2 * r.val * B) hle u
      ⟨ex.choose, ex.choose_spec.1⟩
    have hcard_lt : Fintype.card {x // x ∈ S} < Fintype.card (Fin (m + 1)) := by
      simp [m]
    obtain ⟨r₁, r₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard_lt
    -- Ensure `r₁ < r₂`.
    obtain ⟨a, b, hab, hpeq'⟩ : ∃ a b : Fin (m + 1), a < b ∧ pick a = pick b := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨r₁, r₂, h, hpeq⟩
      · exact ⟨r₂, r₁, h, hpeq.symm⟩
    let j : Fin S.card := ⟨a.val, by have := b.isLt; omega⟩
    let s := pick a
    have ha_le : 2 * a.val * B + B ≤ T := by have := a.isLt; nlinarith
    have hb_le : 2 * b.val * B + B ≤ T := by have := b.isLt; nlinarith
    have hwalk_a : (G.slice (2 * a.val * B) B ha_le).HasTemporalWalk s.val u :=
      (hblock_reach (2 * a.val * B) ha_le u).choose_spec.2.1
    have hwalk_b : (G.slice (2 * b.val * B) B hb_le).HasTemporalWalk u s.val := by
      have hb_spec := (hblock_reach (2 * b.val * B) hb_le u).choose_spec.2.2
      have hseq : (hblock_reach (2 * b.val * B) hb_le u).choose = s.val :=
        congrArg Subtype.val hpeq'.symm
      rwa [hseq] at hb_spec
    refine ⟨j, s, ?_, ?_⟩
    · have hsub : (G.slice 0 ((2 * j.val + 1) * B) (by have := j.isLt; nlinarith)).slice
          (2 * a.val * B) B (by dsimp [j]; nlinarith) = G.slice (2 * a.val * B) B ha_le := by
        funext i; simp [TemporalGraph.slice_apply]
      have h' : ((G.slice 0 ((2 * j.val + 1) * B) (by have := j.isLt; nlinarith)).slice
          (2 * a.val * B) B (by dsimp [j]; nlinarith)).HasTemporalWalk s.val u := by
        rwa [hsub]
      exact TemporalGraph.hasTemporalWalk_of_slice (by dsimp [j]; nlinarith) h'
    · have h2j : (2 * j.val + 2) * B ≤ T := by have := j.isLt; nlinarith
      have hge : (2 * j.val + 2) * B ≤ 2 * b.val * B := by
        have hab' : a.val + 1 ≤ b.val := hab
        dsimp [j]; nlinarith
      have hsub : (G.slice ((2 * j.val + 2) * B) (T - (2 * j.val + 2) * B) (by omega)).slice
          (2 * b.val * B - (2 * j.val + 2) * B) B (by omega) =
          G.slice (2 * b.val * B) B hb_le := by
        funext i
        simp only [TemporalGraph.slice_apply]
        congr 1; exact Fin.ext (by simp; omega)
      have h' : ((G.slice ((2 * j.val + 2) * B) (T - (2 * j.val + 2) * B) (by omega)).slice
          (2 * b.val * B - (2 * j.val + 2) * B) B (by omega)).HasTemporalWalk u s.val := by
        rwa [hsub]
      exact TemporalGraph.hasTemporalWalk_of_slice (by omega) h'
  -- Pigeonhole over `(Fin S.card × {x // x ∈ S})` of cardinality `m^2`.
  let assign : V → Fin S.card × {x // x ∈ S} := fun u ↦
    ((hex_pair u).choose, (hex_pair u).choose_spec.choose)
  have hdom_ne : (Finset.univ : Finset (Fin S.card × {x // x ∈ S})).Nonempty := by
    obtain ⟨s₀, hs₀⟩ := hS
    exact ⟨(⟨0, hm_pos⟩, ⟨s₀, hs₀⟩), Finset.mem_univ _⟩
  obtain ⟨⟨j, s⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin S.card × {x // x ∈ S} ↦ (X.filter fun u ↦ assign u = p).card) hdom_ne
  let X' : Finset V := X.filter fun u ↦ assign u = (j, s)
  have hX'_card : X.card ≤ m ^ 2 * X'.card := by
    have hsum : X.card =
        ∑ p : Fin S.card × {x // x ∈ S}, (X.filter fun u ↦ assign u = p).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext u; simp
      · intro p₁ _ p₂ _ hne
        refine Finset.disjoint_left.mpr fun u h1 h2 ↦ hne ?_
        exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    calc X.card =
          ∑ p : Fin S.card × {x // x ∈ S}, (X.filter fun u ↦ assign u = p).card := hsum
      _ ≤ ∑ _p : Fin S.card × {x // x ∈ S}, X'.card :=
          Finset.sum_le_sum fun p _ ↦ hmax p (Finset.mem_univ p)
      _ = (Fintype.card (Fin S.card × {x // x ∈ S})) * X'.card := by simp
      _ = m ^ 2 * X'.card := by
          simp [Fintype.card_prod, m, sq]
  have htr : ∀ (u : V) (j₁ j₂ : Fin S.card) (s₁ s₂ : {x // x ∈ S}),
      j₁ = j₂ → s₁ = s₂ →
      ((G.slice 0 ((2 * j₁.val + 1) * B) (by have := j₁.isLt; nlinarith)).HasTemporalWalk
          s₁.val u ∧
        (G.slice ((2 * j₁.val + 2) * B) (T - (2 * j₁.val + 2) * B)
          (by have := j₁.isLt; have : (2 * j₁.val + 2) * B ≤ T := (by nlinarith); omega)
        ).HasTemporalWalk u s₁.val) →
      ((G.slice 0 ((2 * j₂.val + 1) * B) (by have := j₂.isLt; nlinarith)).HasTemporalWalk
          s₂.val u ∧
        (G.slice ((2 * j₂.val + 2) * B) (T - (2 * j₂.val + 2) * B)
          (by have := j₂.isLt; have : (2 * j₂.val + 2) * B ≤ T := (by nlinarith); omega)
        ).HasTemporalWalk u s₂.val) := by
    rintro u j₁ _ s₁ _ rfl rfl h; exact h
  refine ⟨j, s.val, s.property, X', Finset.filter_subset _ _, hX'_card, ?_, ?_⟩
  · intro u hu
    have hassign : assign u = (j, s) := (Finset.mem_filter.mp hu).2
    exact (htr u _ j _ s (Prod.mk.inj hassign).1 (Prod.mk.inj hassign).2
      (hex_pair u).choose_spec.choose_spec).1
  · intro u hu
    have hassign : assign u = (j, s) := (Finset.mem_filter.mp hu).2
    exact (htr u _ j _ s (Prod.mk.inj hassign).1 (Prod.mk.inj hassign).2
      (hex_pair u).choose_spec.choose_spec).2

end SplittingByGoAndReturn


end Papers.arxiv_2602_19657
end
