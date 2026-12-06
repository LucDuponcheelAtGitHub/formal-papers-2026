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

public import Papers.arxiv_2602_19657.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reachability, Multi-to-Single Agent Reduction, and Round-Trip Tools

This module formalizes the foundational tools from Section 2.1, Section 2.2, and the opening of
Section 3 of Duncan Adamson and Paul G. Spirakis, *Exploration of Always $S$-Connected Temporal
Graphs* (`arXiv:2602.19657v1`):

## Main results

- `Papers.arxiv_2602_19657.exists_temporalWalk_of_connected_snapshots`:
  Reachability Lemma (`lem:connection_lemma`, Lemma 2.1 in Erlebach et al. 2021,
  `main.tex:231-234`).
- `Papers.arxiv_2602_19657.single_agent_of_multi_agent_exploration` and
  `Papers.arxiv_2602_19657.single_agent_of_multi_agent_exploration_asymp`:
  Multi-to-single agent exploration (`lem:multi_agent_to_single_agent`, Lemma 2.2 in Erlebach et al.
  2021, `main.tex:236-239`).
- `Papers.arxiv_2602_19657.exists_agent_reach_and_return` and
  `Papers.arxiv_2602_19657.isExplorableReturning_by_there_and_back`:
  Round-trip reachability in `2 * n * m` snapshots (`lem:there_and_back_again`, `main.tex:263-270`)
  and iterative `O(n^2 m)` cleanup (`main.tex:272`).
- `Papers.arxiv_2602_19657.appendIsolated`,
  `Papers.arxiv_2602_19657.isAlwaysSConnected_appendIsolated`, and
  `Papers.arxiv_2602_19657.not_isExplorableFrom_appendIsolated`:
  Lifting always-connected lower bounds to always `S`-connected graphs by appending `|S| - 1`
  isolated vertices (`main.tex:241-250`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section ConnectionLemma

variable {V : Type u}

/-- Every static walk from `a ∈ A` to `b ∉ A` must cross an edge leaving `A`. -/
private lemma exists_adj_leaving {G : SimpleGraph V} {A : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∉ A) (p : G.Walk a b) :
    ∃ x ∈ A, ∃ y ∉ A, G.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ A
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hxy⟩

/-- Extending a walk of length `k` by one snapshot step (waiting or traversing an active edge). -/
private lemma hasTemporalWalk_slice_succ_of_adj {T : ℕ} {G : TemporalGraph V T} {k : ℕ}
    (hk : k < T) {v x y : V}
    (hx : (G.slice 0 k (by omega)).HasTemporalWalk v x)
    (hxy : x = y ∨ (G ⟨k, hk⟩).Adj x y) :
    (G.slice 0 (k + 1) (by omega)).HasTemporalWalk v y := by
  rw [TemporalGraph.hasTemporalWalk_iff] at hx ⊢
  obtain ⟨w, hstart, hfinish⟩ := hx
  let stepWalk : TemporalWalk ((G.slice 0 (k + 1) (by omega)).slice k 1 (by omega)) :=
    { pos := fun i ↦ if i.val = 0 then x else y
      step := fun t ↦ by
        have ht : t = 0 := Fin.ext (by omega)
        subst ht
        have hG : (G.slice 0 (k + 1) (by omega)).slice k 1 (by omega) 0 = G ⟨k, hk⟩ := by
          simp [TemporalGraph.slice_apply]
        rw [hG]
        rcases hxy with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr hadj }
  let w' : TemporalWalk ((G.slice 0 (k + 1) (by omega)).slice 0 k (by omega)) :=
    TemporalWalk.mapLe (fun i ↦ by simp [TemporalGraph.slice_apply]) w
  have hmatch : w'.finish = stepWalk.start := by
    rw [TemporalWalk.mapLe_finish]
    exact hfinish
  refine ⟨TemporalWalk.append w' stepWalk hmatch, ?_, ?_⟩
  · rw [TemporalWalk.append_start, TemporalWalk.mapLe_start]
    exact hstart
  · rw [TemporalWalk.append_finish]
    rfl

/-- Sharp reachability lemma: `|V| - 1` snapshots in which `v` and `u` are connected suffice
for a temporal walk from `v` to `u`. -/
theorem exists_temporalWalk_of_connected_snapshots_sharp [Fintype V] {T : ℕ}
    (G : TemporalGraph V T) (v u : V) {idx : Fin (Fintype.card V - 1) → Fin T}
    (hmono : StrictMono idx)
    (hconn : ∀ i : Fin (Fintype.card V - 1), (G (idx i)).Reachable v u) :
    G.HasTemporalWalk v u := by
  classical
  let H : TemporalGraph V (Fintype.card V - 1) := G.subseq idx
  suffices hH : H.HasTemporalWalk v u by
    rw [TemporalGraph.hasTemporalWalk_iff] at hH ⊢
    obtain ⟨w, hs, hf⟩ := hH
    exact ⟨TemporalWalk.liftSubseq hmono w,
      (TemporalWalk.liftSubseq_start hmono w).trans hs,
      (TemporalWalk.liftSubseq_finish hmono w).trans hf⟩
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let R : ∀ k : ℕ, k ≤ Fintype.card V - 1 → Finset V := fun k hk ↦
    Finset.univ.filter fun w ↦ (H.slice 0 k (by omega)).HasTemporalWalk v w
  have hgrow : ∀ k (hk : k ≤ Fintype.card V - 1),
      u ∈ R k hk ∨ k + 1 ≤ (R k hk).card := by
    intro k
    induction k with
    | zero =>
      intro hk
      right
      exact Finset.one_le_card.mpr ⟨v, by simp [R, TemporalGraph.hasTemporalWalk_refl]⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ Fintype.card V - 1 := by omega
      have hsub : R k hk' ⊆ R (k + 1) hk := by
        intro w hw
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hasTemporalWalk_slice_succ_of_adj (by omega) hw (Or.inl rfl)
      rcases ih hk' with hu | hcard
      · exact Or.inl (hsub hu)
      · by_cases hu' : u ∈ R k hk'
        · exact Or.inl (hsub hu')
        · right
          have hv : v ∈ R k hk' := by
            simp [R, TemporalGraph.hasTemporalWalk_refl]
          obtain ⟨p⟩ := hconn ⟨k, by omega⟩
          obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_leaving hv hu' p
          have hy_next : y ∈ R (k + 1) hk := by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hasTemporalWalk_slice_succ_of_adj (by omega) hx (Or.inr hxy)
          have hins : insert y (R k hk') ⊆ R (k + 1) hk :=
            Finset.insert_subset_iff.mpr ⟨hy_next, hsub⟩
          have hle := Finset.card_le_card hins
          rw [Finset.card_insert_of_notMem hy] at hle
          omega
  have hfinal := hgrow (Fintype.card V - 1) le_rfl
  have hu_mem : u ∈ R (Fintype.card V - 1) le_rfl := by
    rcases hfinal with hu | hcard
    · exact hu
    · have hall : R (Fintype.card V - 1) le_rfl = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ (R (Fintype.card V - 1) le_rfl)
        omega
      rw [hall]
      exact Finset.mem_univ u
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
  have hslice_eq : H.slice 0 (Fintype.card V - 1) (by omega) = H := by
    funext i
    simp [TemporalGraph.slice_apply]
  rwa [hslice_eq] at hu_mem

/-- Lemma 2.1 (`lem:connection_lemma`, Reachability, Lemma 2.1 in Erlebach et al. 2021,
`main.tex:231-234`): if there is a strictly increasing sequence of `|V|` snapshots in which `v` and
`u` are connected, then there is a temporal walk from `v` to `u`. -/
theorem exists_temporalWalk_of_connected_snapshots [Fintype V] {T : ℕ} (G : TemporalGraph V T)
    (v u : V) {idx : Fin (Fintype.card V) → Fin T} (hmono : StrictMono idx)
    (hconn : ∀ i : Fin (Fintype.card V), (G (idx i)).Reachable v u) :
    G.HasTemporalWalk v u := by
  let idx' : Fin (Fintype.card V - 1) → Fin T := fun i ↦ idx ⟨i.val, by omega⟩
  have hmono' : StrictMono idx' := fun a b hab ↦ hmono (Fin.lt_def.mpr hab)
  exact exists_temporalWalk_of_connected_snapshots_sharp G v u hmono' fun i ↦
    hconn ⟨i.val, by omega⟩

/-- In an always-connected temporal graph of lifetime at least `|V| - 1`, every vertex can reach
every other vertex via a temporal walk. -/
theorem TemporalGraph.IsAlwaysConnected.hasTemporalWalk_of_le [Fintype V] {T : ℕ}
    {G : TemporalGraph V T} (hG : G.IsAlwaysConnected) (hT : Fintype.card V - 1 ≤ T) (v u : V) :
    G.HasTemporalWalk v u := by
  rw [TemporalGraph.isAlwaysConnected_iff] at hG
  let idx : Fin (Fintype.card V - 1) → Fin T := fun i ↦ ⟨i.val, by omega⟩
  have hmono : StrictMono idx := fun a b hab ↦ hab
  exact exists_temporalWalk_of_connected_snapshots_sharp G v u hmono fun i ↦ (hG (idx i)) v u

end ConnectionLemma

section MultiToSingleAgent

variable {V : Type u}

/-- Pigeonhole on `k ≥ 1` walks covering `U`: at least one walk visits at least `|U| / k` vertices
of `U`. -/
private lemma exists_walk_covering_fraction {T k : ℕ} (hk : 1 ≤ k) {G : TemporalGraph V T}
    (walks : Fin k → TemporalWalk G) (U : Finset V)
    (hcov : ∀ v ∈ U, ∃ i : Fin k, v ∈ (walks i).visited) :
    ∃ i : Fin k,
      let _ := Classical.decPred (fun v : V ↦ v ∈ (walks i).visited)
      U.card ≤ k * (U.filter fun v ↦ v ∈ (walks i).visited).card := by
  classical
  have hsum_ge : U.card ≤ ∑ i : Fin k, (U.filter fun v ↦ v ∈ (walks i).visited).card := by
    have hsub : U ⊆ Finset.univ.biUnion fun i : Fin k ↦
        U.filter fun v ↦ v ∈ (walks i).visited := by
      intro v hv
      obtain ⟨i, hi⟩ := hcov v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpos : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin k ↦ (U.filter fun v ↦ v ∈ (walks j).visited).card) hpos
  refine ⟨i, ?_⟩
  calc U.card ≤ ∑ j : Fin k, (U.filter fun v ↦ v ∈ (walks j).visited).card := hsum_ge
    _ ≤ ∑ _j : Fin k, (U.filter fun v ↦ v ∈ (walks i).visited).card :=
        Finset.sum_le_sum fun j _ ↦ hi j (Finset.mem_univ j)
    _ = k * (U.filter fun v ↦ v ∈ (walks i).visited).card := by simp

/-- Helper: appending two consecutive slices `[0, A)` and `[A, A + B)` into `[0, A + B)`. -/
private lemma slice_concat_walk {T A B : ℕ} {G : TemporalGraph V T} (hAB : A + B ≤ T)
    (w₁ : TemporalWalk (G.slice 0 A (by omega)))
    (w₂ : TemporalWalk (G.slice A B hAB))
    (hmatch : w₁.finish = w₂.start) :
    ∃ w : TemporalWalk (G.slice 0 (A + B) (by omega)),
      w.start = w₁.start ∧ w.finish = w₂.finish ∧
      w₁.visited ⊆ w.visited ∧ w₂.visited ⊆ w.visited := by
  let w₁' : TemporalWalk ((G.slice 0 (A + B) (by omega)).slice 0 A (by omega)) :=
    TemporalWalk.mapLe (fun i ↦ by simp [TemporalGraph.slice_apply]) w₁
  let w₂' : TemporalWalk ((G.slice 0 (A + B) (by omega)).slice A B (by omega)) :=
    TemporalWalk.mapLe (fun i ↦ by simp [TemporalGraph.slice_apply]) w₂
  have hmatch' : w₁'.finish = w₂'.start :=
    (TemporalWalk.mapLe_finish _ w₁).trans (hmatch.trans (TemporalWalk.mapLe_start _ w₂).symm)
  let w := TemporalWalk.append w₁' w₂' hmatch'
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact (TemporalWalk.append_start w₁' w₂' hmatch').trans (TemporalWalk.mapLe_start _ w₁)
  · exact (TemporalWalk.append_finish w₁' w₂' hmatch').trans (TemporalWalk.mapLe_finish _ w₂)
  · rw [← TemporalWalk.mapLe_visited (G₂ := (G.slice 0 (A + B) (by omega)).slice 0 A (by omega))
      (fun i ↦ by simp [TemporalGraph.slice_apply]) w₁]
    exact TemporalWalk.visited_left_subset_append w₁' w₂' hmatch'
  · rw [← TemporalWalk.mapLe_visited (G₂ := (G.slice 0 (A + B) (by omega)).slice A B (by omega))
      (fun i ↦ by simp [TemporalGraph.slice_apply]) w₂]
    exact TemporalWalk.visited_right_subset_append w₁' w₂' hmatch'

/-- Reindexing a temporal walk on a slice when two lengths are equal. -/
private def walkSliceCast {T a L₁ L₂ : ℕ} {G : TemporalGraph V T} (h₁ : a + L₁ ≤ T)
    (h₂ : a + L₂ ≤ T) (hL : L₁ = L₂) (w : TemporalWalk (G.slice a L₁ h₁)) :
    TemporalWalk (G.slice a L₂ h₂) := by
  subst hL
  exact w

private lemma walkSliceCast_start {T a L₁ L₂ : ℕ} {G : TemporalGraph V T} (h₁ : a + L₁ ≤ T)
    (h₂ : a + L₂ ≤ T) (hL : L₁ = L₂) (w : TemporalWalk (G.slice a L₁ h₁)) :
    (walkSliceCast h₁ h₂ hL w).start = w.start := by
  subst hL; rfl

private lemma walkSliceCast_visited {T a L₁ L₂ : ℕ} {G : TemporalGraph V T} (h₁ : a + L₁ ≤ T)
    (h₂ : a + L₂ ≤ T) (hL : L₁ = L₂) (w : TemporalWalk (G.slice a L₁ h₁)) :
    (walkSliceCast h₁ h₂ hL w).visited = w.visited := by
  subst hL; rfl

/-- Iterative shrinkage lemma for Lemma 2.2: after `r` rounds of `n + L` snapshots, a single agent
leaves at most `|V| * (1 - 1 / k)^r` vertices unvisited. -/
private lemma multi_to_single_rounds [Fintype V] {T k L : ℕ} (hk : 1 ≤ k) {G : TemporalGraph V T}
    (hconn : G.IsAlwaysConnected)
    (hexp : ∀ (a : ℕ) (ha : a + L ≤ T), (G.slice a L ha).IsExplorableBy k)
    (v₀ : V) :
    ∀ r : ℕ, (hr : r * (Fintype.card V + L) ≤ T) →
      ∃ w : TemporalWalk (G.slice 0 (r * (Fintype.card V + L)) (by omega)),
        w.start = v₀ ∧
        ((Set.univ \ w.visited).ncard : ℝ) ≤
          (Fintype.card V : ℝ) * (1 - 1 / (k : ℝ)) ^ r := by
  classical
  intro r
  induction r with
  | zero =>
    intro hr
    refine ⟨TemporalWalk.stay _ v₀, TemporalWalk.stay_start _ v₀, ?_⟩
    simp only [pow_zero, mul_one]
    have hle : (Set.univ \ (TemporalWalk.stay (G.slice 0 (0 * (Fintype.card V + L)) (by omega))
        v₀).visited).ncard ≤ Fintype.card V :=
      (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    exact Nat.cast_le.mpr hle
  | succ r ih =>
    intro hr
    have hr_prev : r * (Fintype.card V + L) ≤ T := by nlinarith
    obtain ⟨w₁, hs₁, hcard₁⟩ := ih hr_prev
    let U₁ : Finset V := Finset.univ.filter fun v : V ↦ v ∉ w₁.visited
    have hU₁_eq : (U₁.card : ℝ) = ((Set.univ \ w₁.visited).ncard : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [U₁]
    have hblock_le : r * (Fintype.card V + L) + Fintype.card V + L ≤ T := by
      have : (r + 1) * (Fintype.card V + L) = r * (Fintype.card V + L) + Fintype.card V + L := by
        ring
      omega
    have hexp_blk := hexp (r * (Fintype.card V + L) + Fintype.card V) hblock_le
    rw [TemporalGraph.isExplorableBy_iff] at hexp_blk
    obtain ⟨walks, hcov⟩ := hexp_blk
    obtain ⟨istar, histar⟩ := exists_walk_covering_fraction hk walks U₁ fun v _ ↦ hcov v
    let w_step := walks istar
    have hmove_le : r * (Fintype.card V + L) + Fintype.card V ≤ T := by omega
    have hmove_conn : (G.slice (r * (Fintype.card V + L)) (Fintype.card V)
        hmove_le).IsAlwaysConnected :=
      hconn.slice (r * (Fintype.card V + L)) (Fintype.card V) hmove_le
    have hmove_walk := hmove_conn.hasTemporalWalk_of_le (by omega) w₁.finish w_step.start
    rw [TemporalGraph.hasTemporalWalk_iff] at hmove_walk
    obtain ⟨w_move, hms, hmf⟩ := hmove_walk
    obtain ⟨w_mid, hmid_s, hmid_f, hmid_v1, _⟩ :=
      slice_concat_walk hmove_le w₁ w_move hms.symm
    have hlen_eq : r * (Fintype.card V + L) + Fintype.card V + L =
        (r + 1) * (Fintype.card V + L) := by ring
    obtain ⟨w_fin', hfin_s, _, hfin_vmid, hfin_vstep⟩ :=
      slice_concat_walk hblock_le w_mid w_step (hmid_f.trans hmf)
    let w_fin : TemporalWalk (G.slice 0 ((r + 1) * (Fintype.card V + L)) (by omega)) :=
      walkSliceCast (by omega) (by omega) hlen_eq w_fin'
    have hw_start : w_fin.start = v₀ := by
      rw [walkSliceCast_start, hfin_s, hmid_s, hs₁]
    have hw_vis1 : w₁.visited ⊆ w_fin.visited := by
      rw [walkSliceCast_visited]
      exact hmid_v1.trans hfin_vmid
    have hw_vis2 : w_step.visited ⊆ w_fin.visited := by
      rw [walkSliceCast_visited]
      exact hfin_vstep
    refine ⟨w_fin, hw_start, ?_⟩
    let U₂ : Finset V := Finset.univ.filter fun v : V ↦ v ∉ w_fin.visited
    have hU₂_eq : (U₂.card : ℝ) = ((Set.univ \ w_fin.visited).ncard : ℝ) := by
      congr 1
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [U₂]
    let Hit : Finset V := U₁.filter fun v : V ↦ v ∈ w_step.visited
    have hU₂_sub : U₂ ⊆ U₁ \ Hit := by
      intro v hv
      simp only [U₂, U₁, Hit, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv ⊢
      refine ⟨fun h ↦ hv (hw_vis1 h), fun ⟨_, h⟩ ↦ hv (hw_vis2 h)⟩
    have hHit_sub : Hit ⊆ U₁ := Finset.filter_subset _ _
    have hcard_U₂ : U₂.card + Hit.card ≤ U₁.card := by
      have h1 := Finset.card_le_card hU₂_sub
      rw [Finset.card_sdiff_of_subset hHit_sub] at h1
      have h2 := Finset.card_le_card hHit_sub
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hHit_real : (U₁.card : ℝ) / (k : ℝ) ≤ (Hit.card : ℝ) := by
      rw [div_le_iff₀ hk_pos]
      have hnat : (U₁.card : ℝ) ≤ (k : ℝ) * (Hit.card : ℝ) := by exact_mod_cast histar
      linarith
    have hU₂_real : (U₂.card : ℝ) ≤ (U₁.card : ℝ) * (1 - 1 / (k : ℝ)) := by
      have hadd : (U₂.card : ℝ) + (Hit.card : ℝ) ≤ (U₁.card : ℝ) := by exact_mod_cast hcard_U₂
      have h1 : (U₂.card : ℝ) ≤ (U₁.card : ℝ) - (U₁.card : ℝ) / (k : ℝ) := by linarith
      calc (U₂.card : ℝ) ≤ (U₁.card : ℝ) - (U₁.card : ℝ) / (k : ℝ) := h1
        _ = (U₁.card : ℝ) * (1 - 1 / (k : ℝ)) := by ring
    have hfac_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk1
      linarith
    rw [← hU₂_eq]
    rw [← hU₁_eq] at hcard₁
    calc (U₂.card : ℝ) ≤ (U₁.card : ℝ) * (1 - 1 / (k : ℝ)) := hU₂_real
      _ ≤ ((Fintype.card V : ℝ) * (1 - 1 / (k : ℝ)) ^ r) * (1 - 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard₁ hfac_nonneg
      _ = (Fintype.card V : ℝ) * (1 - 1 / (k : ℝ)) ^ (r + 1) := by rw [pow_succ]; ring

/-- Lemma 2.2 (`lem:multi_agent_to_single_agent`, Multi to Single Agent Exploration, Lemma 2.2 in
Erlebach et al. 2021, `main.tex:236-239`): explicit bound form. If every length-`L` slice of an
always-connected temporal graph `G` is explorable by `k ≥ 1` agents, then `G` is explorable by a
single agent (from every starting vertex) whenever `(⌊k * log n⌋ + 1) * (n + L) ≤ T`. -/
theorem single_agent_of_multi_agent_exploration [Fintype V] {T k L : ℕ} (hk : 1 ≤ k)
    {G : TemporalGraph V T} (hconn : G.IsAlwaysConnected)
    (hexp : ∀ (a : ℕ) (ha : a + L ≤ T), (G.slice a L ha).IsExplorableBy k)
    (hT : (Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) + 1) *
      (Fintype.card V + L) ≤ T) :
    G.IsSingleAgentExplorable := by
  classical
  set n := Fintype.card V
  set R := Nat.floor ((k : ℝ) * Real.log (n : ℝ)) + 1
  rw [TemporalGraph.isSingleAgentExplorable_iff]
  intro v₀
  rw [TemporalGraph.isSingleAgentExplorableFrom_iff]
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨w, hstart, hcard⟩ := multi_to_single_rounds hk hconn hexp v₀ R hT
  have h1sub : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  have h1sub_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_rpos).mpr hk1
    linarith
  have hpow : (1 - 1 / (k : ℝ)) ^ R ≤ Real.exp (-(R : ℝ) / (k : ℝ)) := by
    calc (1 - 1 / (k : ℝ)) ^ R
        ≤ (Real.exp (-(1 / (k : ℝ)))) ^ R := pow_le_pow_left₀ h1sub_nonneg h1sub R
      _ = Real.exp ((R : ℝ) * (-(1 / (k : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(R : ℝ) / (k : ℝ)) := by ring_nf
  have hR_gt : (k : ℝ) * Real.log (n : ℝ) < (R : ℝ) := by
    simpa [R] using Nat.lt_floor_add_one ((k : ℝ) * Real.log (n : ℝ))
  have hexp_lt : Real.exp (-(R : ℝ) / (k : ℝ)) < (n : ℝ)⁻¹ := by
    have hlt : -(R : ℝ) / (k : ℝ) < -Real.log (n : ℝ) := by
      rw [div_lt_iff₀ hk_rpos]
      linarith
    calc Real.exp (-(R : ℝ) / (k : ℝ))
        < Real.exp (-Real.log (n : ℝ)) := Real.exp_lt_exp.mpr hlt
      _ = (Real.exp (Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_log hn_rpos]
  have hcard_lt_one : ((Set.univ \ w.visited).ncard : ℝ) < 1 := by
    calc ((Set.univ \ w.visited).ncard : ℝ)
        ≤ (n : ℝ) * (1 - 1 / (k : ℝ)) ^ R := hcard
      _ ≤ (n : ℝ) * Real.exp (-(R : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hn_rpos)
      _ < (n : ℝ) * (n : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hn_rpos
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hn_rpos)
  have hcard_zero : (Set.univ \ w.visited).ncard = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((Set.univ \ w.visited).ncard : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    linarith
  have hall : ∀ v : V, v ∈ w.visited := by
    intro v
    by_contra hv
    have hpos : 0 < (Set.univ \ w.visited).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, Set.mem_univ v, hv⟩
    omega
  refine ⟨TemporalWalk.liftSlice (by omega : 0 + R * (n + L) ≤ T) w, ?_, fun v ↦ ?_⟩
  · rw [TemporalWalk.liftSlice_start, hstart]
  · exact TemporalWalk.visited_subset_liftSlice _ w (hall v)

/-- Lemma 2.2 (`lem:multi_agent_to_single_agent`, `main.tex:236-239`), asymptotic
`O((L + n) k log n)` form: for `n ≥ 2` and `k ≥ 1`, `3 * (L + n) * k * log n` snapshots suffice
for single-agent exploration. -/
theorem single_agent_of_multi_agent_exploration_asymp [Fintype V] {T k L : ℕ} (hk : 1 ≤ k)
    (hn : 2 ≤ Fintype.card V) {G : TemporalGraph V T} (hconn : G.IsAlwaysConnected)
    (hexp : ∀ (a : ℕ) (ha : a + L ≤ T), (G.slice a L ha).IsExplorableBy k)
    (hT : 3 * ((L : ℝ) + (Fintype.card V : ℝ)) * (k : ℝ) * Real.log (Fintype.card V : ℝ) ≤
      (T : ℝ)) :
    G.IsSingleAgentExplorable := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hle : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) h2
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    linarith
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfloor_le : ((Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) + 1 : ℕ) : ℝ) ≤
      3 * (k : ℝ) * Real.log (Fintype.card V : ℝ) := by
    have h1 : (Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) : ℝ) ≤
        (k : ℝ) * Real.log (Fintype.card V : ℝ) :=
      Nat.floor_le (by nlinarith)
    have h2 : (1 : ℝ) ≤ 2 * (k : ℝ) * Real.log (Fintype.card V : ℝ) := by nlinarith
    push_cast
    linarith
  have hT_nat : (Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) + 1) *
      (Fintype.card V + L) ≤ T := by
    suffices hreal : ((Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) + 1 : ℕ) : ℝ) *
        ((Fintype.card V + L : ℕ) : ℝ) ≤ (T : ℝ) by
      exact_mod_cast hreal
    have hsum_nonneg : (0 : ℝ) ≤ ((Fintype.card V + L : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((Nat.floor ((k : ℝ) * Real.log (Fintype.card V : ℝ)) + 1 : ℕ) : ℝ) *
          ((Fintype.card V + L : ℕ) : ℝ)
        ≤ (3 * (k : ℝ) * Real.log (Fintype.card V : ℝ)) * ((Fintype.card V + L : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hfloor_le hsum_nonneg
      _ = 3 * ((L : ℝ) + (Fintype.card V : ℝ)) * (k : ℝ) * Real.log (Fintype.card V : ℝ) := by
          push_cast; ring
      _ ≤ (T : ℝ) := hT
  exact single_agent_of_multi_agent_exploration hk hconn hexp hT_nat

end MultiToSingleAgent

section ThereAndBackAgain

variable {V : Type u} [Fintype V]

/-- Extracting a strictly increasing `Fin k → Fin T` from any finset `A : Finset (Fin T)` of size
at least `k`. -/
theorem exists_strictMono_of_le_card_finset {T k : ℕ} {A : Finset (Fin T)} (hk : k ≤ A.card) :
    ∃ idx : Fin k → Fin T, StrictMono idx ∧ ∀ i : Fin k, idx i ∈ A := by
  let emb : Fin A.card ↪o Fin T := A.orderEmbOfFin rfl
  refine ⟨fun i ↦ emb ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_, fun i ↦ ?_⟩
  · intro a b hab
    exact emb.strictMono (Fin.lt_def.mpr hab)
  · exact A.orderEmbOfFin_mem rfl ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- Lemma (`lem:there_and_back_again`, `main.tex:263-270`): in an always `S`-connected temporal
graph with nonempty `S` (`|S| = m`) and lifetime `T ≥ 2 * n * m`, for any vertex `v ∈ V` there
exists an agent starting at some `u ∈ S` that reaches `v` and returns to `u`. -/
theorem exists_agent_reach_and_return {T : ℕ} {G : TemporalGraph V T} {S : Finset V}
    (hS : S.Nonempty) (hconn : G.IsAlwaysSConnected (S : Set V)) (v : V)
    (hT : 2 * Fintype.card V * S.card ≤ T) :
    ∃ u ∈ S, ∃ w : TemporalWalk G, w.start = u ∧ w.finish = u ∧ v ∈ w.visited := by
  classical
  rw [TemporalGraph.isAlwaysSConnected_iff] at hconn
  set n := Fintype.card V
  set m := S.card
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
  have hm_pos : 0 < m := Finset.card_pos.mpr hS
  have hsum : T ≤ ∑ u ∈ S, (Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v).card := by
    have hsub : (Finset.univ : Finset (Fin T)) ⊆
        S.biUnion fun u ↦ Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v := by
      intro t _
      obtain ⟨u, hu, hreach⟩ := hconn t v
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hreach⟩⟩
    calc T = (Finset.univ : Finset (Fin T)).card := (Fintype.card_fin T).symm
      _ ≤ (S.biUnion fun u ↦ Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S, (Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v).card :=
          Finset.card_biUnion_le
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S
    (fun u ↦ (Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v).card) hS
  let A : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ (G t).Reachable u v
  have hA_card : 2 * n ≤ A.card := by
    have hle : T ≤ m * A.card := by
      calc T ≤ ∑ x ∈ S, (Finset.univ.filter fun t : Fin T ↦ (G t).Reachable x v).card := hsum
        _ ≤ ∑ _x ∈ S, A.card := Finset.sum_le_sum fun x hx ↦ humax x hx
        _ = m * A.card := by simp [m]
    have hmul : m * (2 * n) ≤ m * A.card := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hm_pos
  obtain ⟨idx, hmono, hmem⟩ := exists_strictMono_of_le_card_finset hA_card
  let tmid : ℕ := (idx ⟨n - 1, by omega⟩).val + 1
  have htmid_le : tmid ≤ T := (idx ⟨n - 1, by omega⟩).isLt
  have hprefix_walk : (G.slice 0 tmid (by omega)).HasTemporalWalk u v := by
    let idx₁ : Fin n → Fin tmid := fun i ↦
      ⟨(idx ⟨i.val, by omega⟩).val, by
        have hle : idx ⟨i.val, by omega⟩ ≤ idx ⟨n - 1, by omega⟩ :=
          hmono.monotone (Fin.le_def.mpr (by dsimp; omega))
        have hval : (idx ⟨i.val, by omega⟩).val ≤ (idx ⟨n - 1, by omega⟩).val := hle
        dsimp [tmid]
        omega⟩
    have hmono₁ : StrictMono idx₁ := fun a b hab ↦ hmono (Fin.lt_def.mpr hab)
    refine exists_temporalWalk_of_connected_snapshots (G.slice 0 tmid (by omega)) u v hmono₁ ?_
    intro i
    have hi := hmem ⟨i.val, by omega⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simpa [TemporalGraph.slice_apply, idx₁] using hi
  have hsuffix_walk : (G.slice tmid (T - tmid) (by omega)).HasTemporalWalk v u := by
    let idx₂ : Fin n → Fin (T - tmid) := fun i ↦
      ⟨(idx ⟨n + i.val, by omega⟩).val - tmid, by
        have hlt : idx ⟨n - 1, by omega⟩ < idx ⟨n + i.val, by omega⟩ :=
          hmono (Fin.lt_def.mpr (by dsimp; omega))
        have hval : (idx ⟨n - 1, by omega⟩).val < (idx ⟨n + i.val, by omega⟩).val := hlt
        have hltT : (idx ⟨n + i.val, by omega⟩).val < T := (idx ⟨n + i.val, by omega⟩).isLt
        dsimp [tmid]
        omega⟩
    have hmono₂ : StrictMono idx₂ := by
      intro a b hab
      have hlt_prev : idx ⟨n - 1, by omega⟩ < idx ⟨n + a.val, by omega⟩ :=
        hmono (Fin.lt_def.mpr (by dsimp; omega))
      have hlt_ab : idx ⟨n + a.val, by omega⟩ < idx ⟨n + b.val, by omega⟩ :=
        hmono (Fin.lt_def.mpr (by dsimp; omega))
      have hv1 : (idx ⟨n - 1, by omega⟩).val < (idx ⟨n + a.val, by omega⟩).val := hlt_prev
      have hv2 : (idx ⟨n + a.val, by omega⟩).val < (idx ⟨n + b.val, by omega⟩).val := hlt_ab
      change (idx₂ a).val < (idx₂ b).val
      dsimp [idx₂, tmid]
      omega
    refine exists_temporalWalk_of_connected_snapshots
      (G.slice tmid (T - tmid) (by omega)) v u hmono₂ ?_
    intro i
    have hi := hmem ⟨n + i.val, by omega⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt_prev : idx ⟨n - 1, by omega⟩ < idx ⟨n + i.val, by omega⟩ :=
      hmono (Fin.lt_def.mpr (by dsimp; omega))
    have hv1 : (idx ⟨n - 1, by omega⟩).val < (idx ⟨n + i.val, by omega⟩).val := hlt_prev
    have heq : (⟨tmid + (idx₂ i).val, by omega⟩ : Fin T) = idx ⟨n + i.val, by omega⟩ := by
      apply Fin.ext
      dsimp [idx₂, tmid]
      omega
    have hGeq : G.slice tmid (T - tmid) (by omega) (idx₂ i) = G (idx ⟨n + i.val, by omega⟩) := by
      simp only [TemporalGraph.slice_apply, heq]
    rw [hGeq]
    exact hi.symm
  rw [TemporalGraph.hasTemporalWalk_iff] at hprefix_walk hsuffix_walk
  obtain ⟨w₁, hs₁, hf₁⟩ := hprefix_walk
  obtain ⟨w₂, hs₂, hf₂⟩ := hsuffix_walk
  obtain ⟨w, hws, hwf, hwv1, _⟩ := slice_concat_walk (by omega : tmid + (T - tmid) ≤ T)
    w₁ w₂ (hf₁.trans hs₂.symm)
  let w_full : TemporalWalk G := TemporalWalk.liftSlice (by omega : 0 + (tmid + (T - tmid)) ≤ T) w
  refine ⟨u, huS, w_full, ?_, ?_, ?_⟩
  · rw [TemporalWalk.liftSlice_start, hws, hs₁]
  · rw [TemporalWalk.liftSlice_finish, hwf, hf₂]
  · apply TemporalWalk.visited_subset_liftSlice _ w
    apply hwv1
    rw [← hf₁]
    exact w₁.finish_mem_visited

/-- Iterative application of Lemma `lem:there_and_back_again` (`main.tex:272`):
in an always `S`-connected temporal graph with `|S| = m`, any subset `X ⊆ V` can be explored
(with all agents returning to their starting vertices in `S`) in `2 * n * m * |X|` snapshots. -/
theorem isExplorableReturning_by_there_and_back {T : ℕ} {G : TemporalGraph V T} {S X : Finset V}
    (hS : S.Nonempty) (hconn : G.IsAlwaysSConnected (S : Set V))
    (hT : 2 * Fintype.card V * S.card * X.card ≤ T) :
    G.IsExplorableReturning (S : Set V) (X : Set V) := by
  classical
  induction X using Finset.induction generalizing T with
  | empty =>
    exact (G.isExplorableReturning_subset_start (S : Set V)).mono_target (by simp)
  | @insert v X' hv ih =>
    have hcard : (insert v X').card = X'.card + 1 := Finset.card_insert_of_notMem hv
    rw [hcard] at hT
    set L₁ := 2 * Fintype.card V * S.card * X'.card
    set L₂ := 2 * Fintype.card V * S.card
    have hL : L₁ + L₂ ≤ T := by
      have : 2 * Fintype.card V * S.card * (X'.card + 1) = L₁ + L₂ := by ring
      omega
    have h1 : (G.slice 0 L₁ (by omega)).IsExplorableReturning (S : Set V) (X' : Set V) :=
      ih (hconn.slice 0 L₁ (by omega)) le_rfl
    have h2 : (G.slice L₁ L₂ hL).IsExplorableReturning (S : Set V) {v} := by
      rw [TemporalGraph.isExplorableReturning_iff]
      obtain ⟨u, huS, w, hws, hwf, hwv⟩ :=
        exists_agent_reach_and_return hS (hconn.slice L₁ L₂ hL) v le_rfl
      refine ⟨fun s ↦ if hs : s.val = u then w else TemporalWalk.stay _ s.val,
        fun s ↦ ?_, fun x hx ↦ ?_⟩
      · by_cases hs : s.val = u
        · simp only [hs, dite_true]
          exact ⟨hws, hwf⟩
        · simp [hs]
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨⟨u, huS⟩, ?_⟩
        simpa using hwv
    have h1' : ((G.slice 0 (L₁ + L₂) (by omega)).slice 0 L₁ (by omega)).IsExplorableReturning
        (S : Set V) (X' : Set V) := by
      have heq : (G.slice 0 (L₁ + L₂) (by omega)).slice 0 L₁ (by omega) =
          G.slice 0 L₁ (by omega) := by
        funext i; simp [TemporalGraph.slice_apply]
      rwa [heq]
    have h2' : ((G.slice 0 (L₁ + L₂) (by omega)).slice L₁ L₂ (by omega)).IsExplorableReturning
        (S : Set V) {v} := by
      have heq : (G.slice 0 (L₁ + L₂) (by omega)).slice L₁ L₂ (by omega) = G.slice L₁ L₂ hL := by
        funext i; simp [TemporalGraph.slice_apply]
      rwa [heq]
    have hcomb := TemporalGraph.isExplorableReturning_append h1' h2'
    have hlift := TemporalGraph.isExplorableReturning_of_slice (a := 0) (L := L₁ + L₂)
      (by omega) hcomb
    refine hlift.mono_target ?_
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hx'
    · exact Or.inr rfl
    · exact Or.inl hx'

end ThereAndBackAgain

section LowerBoundLifting

variable {V : Type u}

/-- Appending `k` isolated vertices to a temporal graph `G : TemporalGraph V T` (Section 2.2,
`main.tex:241-250`): edges exist only within `Sum.inl '' V`. -/
@[nolint defsWithUnderscore]
def appendIsolated {T : ℕ} (G : TemporalGraph V T) (k : ℕ) : TemporalGraph (V ⊕ Fin k) T :=
  fun t ↦
    { Adj := fun a b ↦
        match a, b with
        | Sum.inl u, Sum.inl v => (G t).Adj u v
        | _, _ => False
      symm := ⟨by
        intro a b hab
        cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]⟩
      loopless := ⟨by
        intro a ha
        cases a <;> simp_all⟩ }

/-- Appending `k` isolated vertices to an always-connected temporal graph yields an always
`S`-connected temporal graph with `S = {inl v₀} ∪ {inr i | i : Fin k}` of size `k + 1`. -/
theorem isAlwaysSConnected_appendIsolated {T : ℕ} {G : TemporalGraph V T}
    (hconn : G.IsAlwaysConnected) (v₀ : V) (k : ℕ) :
    (appendIsolated G k).IsAlwaysSConnected ({Sum.inl v₀} ∪ Set.range Sum.inr) := by
  rw [TemporalGraph.isAlwaysConnected_iff] at hconn
  rw [TemporalGraph.isAlwaysSConnected_iff]
  intro t x
  cases x with
  | inl v =>
    refine ⟨Sum.inl v₀, Or.inl rfl, ?_⟩
    obtain ⟨p⟩ := (hconn t) v₀ v
    exact ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
  | inr i =>
    exact ⟨Sum.inr i, Or.inr ⟨i, rfl⟩, SimpleGraph.Reachable.refl _⟩

/-- Section 2.2 (`main.tex:241-250`): any exploration of `appendIsolated G k` from
`S = {inl v₀} ∪ range inr` restricts to a single-agent exploration of `G` from `v₀`. Hence every
single-agent lower bound for always-connected graphs on `n + 1 - |S|` vertices lifts directly to
an `|S|`-agent lower bound for always `S`-connected graphs on `n` vertices. -/
theorem not_isExplorableFrom_appendIsolated {T : ℕ} {G : TemporalGraph V T}
    {v₀ : V} {k : ℕ}
    (hno : ¬ G.IsSingleAgentExplorableFrom v₀) :
    ¬ (appendIsolated G k).IsExplorableFrom ({Sum.inl v₀} ∪ Set.range Sum.inr) Set.univ := by
  rw [TemporalGraph.isExplorableFrom_iff]
  rintro ⟨walks, hstart, hcov⟩
  apply hno
  rw [TemporalGraph.isSingleAgentExplorableFrom_iff]
  let s₀ : ({Sum.inl v₀} ∪ Set.range Sum.inr : Set (V ⊕ Fin k)) := ⟨Sum.inl v₀, Or.inl rfl⟩
  let w₀ := walks s₀
  have hstay_inl : ∀ i : Fin (T + 1), ∃ v : V, w₀.pos i = Sum.inl v := by
    intro ⟨m, hm⟩
    induction m with
    | zero => exact ⟨v₀, hstart s₀⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih (by omega)
      have hst := w₀.step ⟨m, by omega⟩
      have hc : (⟨m, by omega⟩ : Fin T).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have hs : (⟨m, by omega⟩ : Fin T).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      rw [hc, hs, hv] at hst
      rcases hst with heq | hadj
      · exact ⟨v, heq⟩
      · cases hpos : w₀.pos ⟨m + 1, hm⟩ with
        | inl u => exact ⟨u, rfl⟩
        | inr j =>
          rw [hpos] at hadj
          simp [appendIsolated] at hadj
  have hinr_fixed : ∀ (j : Fin k) (s : ({Sum.inl v₀} ∪ Set.range Sum.inr : Set (V ⊕ Fin k))),
      s.val = Sum.inr j → ∀ i : Fin (T + 1), (walks s).pos i = Sum.inr j := by
    intro j s hs ⟨m, hm⟩
    induction m with
    | zero => exact (hstart s).trans hs
    | succ m ih =>
      have hprev := ih (by omega)
      have hst := (walks s).step ⟨m, by omega⟩
      have hc : (⟨m, by omega⟩ : Fin T).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have hs' : (⟨m, by omega⟩ : Fin T).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
      rw [hc, hs', hprev] at hst
      rcases hst with heq | hadj
      · exact heq
      · cases hpos : (walks s).pos ⟨m + 1, hm⟩ with
        | inl u => rw [hpos] at hadj; simp [appendIsolated] at hadj
        | inr j' => rw [hpos] at hadj; simp [appendIsolated] at hadj
  let w : TemporalWalk G :=
    { pos := fun i ↦ (hstay_inl i).choose
      step := fun t ↦ by
        have h1 := (hstay_inl t.castSucc).choose_spec
        have h2 := (hstay_inl t.succ).choose_spec
        have hst := w₀.step t
        rw [h1, h2] at hst
        rcases hst with heq | hadj
        · exact Or.inl (Sum.inl.inj heq)
        · exact Or.inr hadj }
  refine ⟨w, ?_, fun v ↦ ?_⟩
  · have h0 := (hstay_inl 0).choose_spec
    have hs0 : w₀.pos 0 = Sum.inl v₀ := hstart s₀
    exact Sum.inl.inj (h0.symm.trans hs0)
  · obtain ⟨s, i, hi⟩ := hcov (Sum.inl v) (Set.mem_univ _)
    rcases s.property with hs_eq | ⟨j, hj⟩
    · have hs_s0 : s = s₀ := Subtype.ext hs_eq
      subst hs_s0
      refine ⟨i, ?_⟩
      have hspec := (hstay_inl i).choose_spec
      exact Sum.inl.inj (hspec.symm.trans hi)
    · have hfix := hinr_fixed j s hj.symm i
      rw [hfix] at hi
      exact absurd hi (by simp)

end LowerBoundLifting

end Papers.arxiv_2602_19657
end
