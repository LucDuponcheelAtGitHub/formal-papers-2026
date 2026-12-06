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

public import Papers.arxiv_2602_19657.SConnectedLemmas

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Exploration Theorem for Always $S$-Connected Temporal Graphs (Theorem 1)

This module proves Theorem 1 (`thm:exploring_S_always_connected`, `main.tex:124-128`, `353-368`)
and its full-graph corollary (`col:total_exploration_m_agents`, `main.tex:370-375`) of Duncan
Adamson and Paul G. Spirakis, *Exploration of Always $S$-Connected Temporal Graphs*
(`arXiv:2602.19657v1`).

## Main results

- `Papers.arxiv_2602_19657.exploring_S_always_connected_sharp`:
  Sharper returning exploration bound `100 * n * m^3 * √(max 1 Δ * |X| * (Nat.log 2 |X| + 1))`.
- `Papers.arxiv_2602_19657.exploring_S_always_connected`:
  Theorem 1 (`thm:exploring_S_always_connected`, `main.tex:124-128`, `353-368`).
- `Papers.arxiv_2602_19657.total_exploration_m_agents`:
  Corollary (`col:total_exploration_m_agents`, `main.tex:370-375`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_19657

universe u

section MainTheorem

variable {V : Type u} [Fintype V]

/-- Single-epoch progress lemma: in `P = (2 m + 1) * (m * n)` snapshots, if
`2 * m^4 * (Nat.log 2 |X| + 1) ≤ |X|`, then one agent starting at some `v ∈ S` can explore a
subset `χ ⊆ X` of size at least `√(|X| / (max 1 Δ * (Nat.log 2 |X| + 1))) / (16 * m)` and return
to `v` (all other agents staying on `S`). -/
private lemma exists_epoch_progress {T : ℕ} (G : TemporalGraph V T) {S X : Finset V}
    (hS : S.Nonempty) (hconn : G.IsAlwaysSConnected (S : Set V))
    (hX_big : 2 * S.card ^ 4 * (Nat.log 2 X.card + 1) ≤ X.card)
    (hT : (2 * S.card + 1) * (S.card * Fintype.card V) ≤ T) :
    ∃ χ : Finset V, χ ⊆ X ∧
      Real.sqrt ((X.card : ℝ) / (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) /
        (16 * (S.card : ℝ)) ≤ (χ.card : ℝ) ∧
      G.IsExplorableReturning (S : Set V) (χ : Set V) := by
  classical
  set n := Fintype.card V
  set m := S.card
  set B := m * n
  have hm_pos : 0 < m := Finset.card_pos.mpr hS
  obtain ⟨j, v, hvS, X', hX'X, hX'card, hgo, hret⟩ :=
    exists_go_and_return_subset G hS hconn (X := X) (le_refl B) hT
  have hX'_ne : X'.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hzero : X'.card = 0 := by omega
    rw [hzero, mul_zero] at hX'card
    have hpos : 0 < 2 * m ^ 4 * (Nat.log 2 X.card + 1) := by positivity
    omega
  have hX'_big : m ^ 2 * (Nat.log 2 X'.card + 1) ≤ X'.card := by
    have hlog_le : Nat.log 2 X'.card ≤ Nat.log 2 X.card :=
      Nat.log_mono_right (Finset.card_le_card hX'X)
    have hmul : m ^ 2 * (m ^ 2 * (Nat.log 2 X'.card + 1)) ≤ m ^ 2 * X'.card := by
      calc m ^ 2 * (m ^ 2 * (Nat.log 2 X'.card + 1))
          = m ^ 4 * (Nat.log 2 X'.card + 1) := by ring
        _ ≤ m ^ 4 * (Nat.log 2 X.card + 1) := by gcongr
        _ ≤ 2 * m ^ 4 * (Nat.log 2 X.card + 1) := by
            have : 1 * (m ^ 4 * (Nat.log 2 X.card + 1)) ≤ 2 * (m ^ 4 * (Nat.log 2 X.card + 1)) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
        _ ≤ X.card := hX_big
        _ ≤ m ^ 2 * X'.card := hX'card
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  let t₁ := (2 * j.val + 1) * B
  let t₂ := (2 * j.val + 2) * B
  have ht₁_le : t₁ + B = t₂ := by dsimp [t₁, t₂]; ring
  have ht₂_le : t₂ ≤ T := by have := j.isLt; dsimp [t₂]; nlinarith
  let Gmid := G.slice t₁ B (by omega)
  have hn_le_B : n ≤ B := by
    calc n = 1 * n := (one_mul n).symm
      _ ≤ m * n := Nat.mul_le_mul_right n hm_pos
  obtain ⟨wmid, hms, hmf, hmcard⟩ :=
    exists_long_temporalWalk_sqrt Gmid (hconn.slice t₁ B (by omega)) hX'_ne hX'_big hn_le_B
  -- Concatenate `v ⇝ wmid.start` in `[0, t₁)`, `wmid` in `[t₁, t₂)`, and `wmid.finish ⇝ v` in
  -- `[t₂, T)`.
  have hgo_u := hgo wmid.start hms
  have hret_u := hret wmid.finish hmf
  rw [TemporalGraph.hasTemporalWalk_iff] at hgo_u hret_u
  obtain ⟨wgo, hwgo_s, hwgo_f⟩ := hgo_u
  obtain ⟨wret, hwret_s, hwret_f⟩ := hret_u
  -- Combine `wgo` (`[0, t₁)`) and `wmid` (`[t₁, t₁ + B)`) into `[0, t₂)`.
  have hle_go : ∀ i : Fin t₁, G.slice 0 t₁ (by omega) i ≤
      (G.slice 0 (t₁ + B) (by omega)).slice 0 t₁ (by omega) i := fun i ↦ by
    simp [TemporalGraph.slice_apply]
  have hle_mid : ∀ i : Fin B, Gmid i ≤
      (G.slice 0 (t₁ + B) (by omega)).slice t₁ B (by omega) i := fun i ↦ by
    simp [Gmid, TemporalGraph.slice_apply]
  let wgo' : TemporalWalk ((G.slice 0 (t₁ + B) (by omega)).slice 0 t₁ (by omega)) :=
    TemporalWalk.mapLe hle_go wgo
  let wmid' : TemporalWalk ((G.slice 0 (t₁ + B) (by omega)).slice t₁ B (by omega)) :=
    TemporalWalk.mapLe hle_mid wmid
  have hm1 : wgo'.finish = wmid'.start :=
    (TemporalWalk.mapLe_finish _ wgo).trans (hwgo_f.trans (TemporalWalk.mapLe_start _ wmid).symm)
  let w12 := TemporalWalk.append wgo' wmid' hm1
  -- Combine `w12` (`[0, t₁ + B)`) and `wret` (`[t₂, T)`) into `[0, (t₁ + B) + (T - t₂))`.
  have hle_12 : ∀ i : Fin (t₁ + B), G.slice 0 (t₁ + B) (by omega) i ≤
      (G.slice 0 ((t₁ + B) + (T - t₂)) (by omega)).slice 0 (t₁ + B) (by omega) i := fun i ↦ by
    simp [TemporalGraph.slice_apply]
  have hle_ret : ∀ i : Fin (T - t₂), G.slice t₂ (T - t₂) (by omega) i ≤
      (G.slice 0 ((t₁ + B) + (T - t₂)) (by omega)).slice (t₁ + B) (T - t₂) (by omega) i := by
    intro i
    simp only [TemporalGraph.slice_apply]
    have heq : (⟨0 + (t₁ + B + i.val), by omega⟩ : Fin T) = ⟨t₂ + i.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq]
  let w12' : TemporalWalk ((G.slice 0 ((t₁ + B) + (T - t₂)) (by omega)).slice 0 (t₁ + B)
      (by omega)) :=
    TemporalWalk.mapLe hle_12 w12
  let wret' : TemporalWalk ((G.slice 0 ((t₁ + B) + (T - t₂)) (by omega)).slice (t₁ + B) (T - t₂)
      (by omega)) :=
    TemporalWalk.mapLe hle_ret wret
  have hm2 : w12'.finish = wret'.start := by
    rw [TemporalWalk.mapLe_finish, TemporalWalk.append_finish, TemporalWalk.mapLe_finish,
      TemporalWalk.mapLe_start, hwret_s]
  let w123 := TemporalWalk.append w12' wret' hm2
  let wfull := TemporalWalk.liftSlice (by omega : 0 + ((t₁ + B) + (T - t₂)) ≤ T) w123
  let χ : Finset V := X'.filter fun x ↦ x ∈ wmid.visited
  have hχ_sub_X : χ ⊆ X := (Finset.filter_subset _ _).trans hX'X
  have hχ_card_eq : (χ.card : ℝ) = ((wmid.visited ∩ (X' : Set V)).ncard : ℝ) := by
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [χ, and_comm]
  have hD_mono : max 1 Gmid.avgDegree ≤ max 1 G.avgDegree :=
    max_le_max_left 1 (G.avgDegree_slice_le t₁ B (by omega))
  have hL_mono : ((Nat.log 2 X'.card + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X.card + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Finset.card_le_card hX'X))
  have hχ_lb :
      Real.sqrt ((X.card : ℝ) / (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) /
        (16 * (m : ℝ)) ≤ (χ.card : ℝ) := by
    rw [hχ_card_eq]
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hX'_r : (X.card : ℝ) / (m : ℝ) ^ 2 ≤ (X'.card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : (X.card : ℝ) ≤ (m : ℝ) ^ 2 * (X'.card : ℝ) := by exact_mod_cast hX'card
      linarith
    have hDmid_pos : (0 : ℝ) < max 1 Gmid.avgDegree := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hL'_pos : (0 : ℝ) < ((Nat.log 2 X'.card + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have hfrac : (X.card : ℝ) / (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ)) /
        (m : ℝ) ^ 2 ≤
        (X'.card : ℝ) / (max 1 Gmid.avgDegree * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ)) := by
      have h1 : (X.card : ℝ) / (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ)) /
          (m : ℝ) ^ 2 =
          ((X.card : ℝ) / (m : ℝ) ^ 2) /
            (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ)) := by ring
      rw [h1]
      apply div_le_div₀ (by positivity) hX'_r (by positivity)
      exact mul_le_mul hD_mono hL_mono (le_of_lt hL'_pos) (by positivity)
    have hsqrt : Real.sqrt ((X.card : ℝ) /
          (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / (m : ℝ) ≤
        Real.sqrt ((X'.card : ℝ) /
          (max 1 Gmid.avgDegree * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ))) := by
      calc Real.sqrt ((X.card : ℝ) /
              (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / (m : ℝ)
          = Real.sqrt ((X.card : ℝ) /
              (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ)) / (m : ℝ) ^ 2) := by
            symm
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hm_rpos)]
        _ ≤ _ := Real.sqrt_le_sqrt hfrac
    have h16 : Real.sqrt ((X.card : ℝ) /
          (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / (16 * (m : ℝ)) ≤
        Real.sqrt ((X'.card : ℝ) /
          (max 1 Gmid.avgDegree * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ))) / 16 := by
      have : Real.sqrt ((X.card : ℝ) /
            (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / (16 * (m : ℝ)) =
          (Real.sqrt ((X.card : ℝ) /
            (max 1 G.avgDegree * ((Nat.log 2 X.card + 1 : ℕ) : ℝ))) / (m : ℝ)) / 16 := by ring
      rw [this]
      linarith
    exact h16.trans hmcard
  refine ⟨χ, hχ_sub_X, hχ_lb, ?_⟩
  rw [TemporalGraph.isExplorableReturning_iff]
  refine ⟨fun s ↦ if s.val = v then wfull else TemporalWalk.stay G s.val, fun s ↦ ?_,
    fun x hx ↦ ?_⟩
  · by_cases hsv : s.val = v
    · simp only [hsv, ite_true]
      constructor
      · rw [TemporalWalk.liftSlice_start, TemporalWalk.append_start, TemporalWalk.mapLe_start,
          TemporalWalk.append_start, TemporalWalk.mapLe_start, hwgo_s]
      · rw [TemporalWalk.liftSlice_finish, TemporalWalk.append_finish, TemporalWalk.mapLe_finish,
          hwret_f]
    · simp [hsv]
  · refine ⟨⟨v, hvS⟩, ?_⟩
    simp only [ite_true]
    have hx_mid : x ∈ wmid.visited := (Finset.mem_filter.mp hx).2
    apply TemporalWalk.visited_subset_liftSlice _ w123
    apply TemporalWalk.visited_left_subset_append w12' wret' hm2
    rw [TemporalWalk.mapLe_visited]
    apply TemporalWalk.visited_right_subset_append wgo' wmid' hm1
    rw [TemporalWalk.mapLe_visited]
    exact hx_mid

/-- Sharper returning exploration theorem for always `S`-connected temporal graphs using
`D = max 1 G.avgDegree`: explores any `X ⊆ V` (returning all agents to `S`) in
`100 * n * m^3 * √(max 1 Δ * |X| * (Nat.log 2 |X| + 1))` snapshots. -/
theorem exploring_S_always_connected_sharp {T : ℕ} (G : TemporalGraph V T) {S X : Finset V}
    (hS : S.Nonempty) (hconn : G.IsAlwaysSConnected (S : Set V))
    (hT : 100 * (Fintype.card V : ℝ) * (S.card : ℝ) ^ 3 *
      Real.sqrt (max 1 G.avgDegree * (X.card : ℝ) * ((Nat.log 2 X.card + 1 : ℕ) : ℝ)) ≤
      (T : ℝ)) :
    G.IsExplorableReturning (S : Set V) (X : Set V) := by
  classical
  set n := Fintype.card V
  set m := S.card
  set P := (2 * m + 1) * (m * n)
  set D : ℝ := max 1 G.avgDegree
  set L := Nat.log 2 X.card + 1
  have hm_pos : 0 < m := Finset.card_pos.mpr hS
  have hD_ge1 : (1 : ℝ) ≤ D := le_max_left 1 G.avgDegree
  have hD_pos : (0 : ℝ) < D := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hP_le : (P : ℝ) ≤ 3 * (m : ℝ) ^ 2 * (n : ℝ) := by
    have hnat : P ≤ 3 * m ^ 2 * n := by
      have : 2 * m + 1 ≤ 3 * m := by omega
      dsimp [P]
      calc (2 * m + 1) * (m * n) ≤ (3 * m) * (m * n) := Nat.mul_le_mul_right _ this
        _ = 3 * m ^ 2 * n := by ring
    exact_mod_cast hnat
  -- Phase 1: inductively shrink any subset `Y ⊆ X` down to size `≤ 2 * m^4 * L` using at most
  -- `⌊32 * m * √(D * |Y| * L)⌋` epochs of length `P`, then finish with `there_and_back_again`.
  have hloop : ∀ (c : ℕ) (Y : Finset V), Y.card ≤ c → Y ⊆ X →
      ∀ {T' : ℕ} (G' : TemporalGraph V T'),
      G'.IsAlwaysSConnected (S : Set V) →
      G'.underlying ≤ G.underlying →
      Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) * P +
        2 * n * m * min Y.card (2 * m ^ 4 * L) ≤ T' →
      G'.IsExplorableReturning (S : Set V) (Y : Set V) := by
    intro c
    induction c with
    | zero =>
      intro Y hY _ T' G' _ _ _
      have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hYe
      exact (G'.isExplorableReturning_subset_start (S : Set V)).mono_target (by simp)
    | succ c ih =>
      intro Y hY hYX T' G' hconn' hsub' hT'
      by_cases hsmall : Y.card < 2 * m ^ 4 * (Nat.log 2 Y.card + 1)
      · -- Cleanup directly via `isExplorableReturning_by_there_and_back`.
        have hlogY : Nat.log 2 Y.card + 1 ≤ L :=
          Nat.succ_le_succ (Nat.log_mono_right (Finset.card_le_card hYX))
        have hY_le_bound : Y.card ≤ 2 * m ^ 4 * L := by
          have : 2 * m ^ 4 * (Nat.log 2 Y.card + 1) ≤ 2 * m ^ 4 * L :=
            Nat.mul_le_mul_left _ hlogY
          omega
        have hmin_eq : min Y.card (2 * m ^ 4 * L) = Y.card := Nat.min_eq_left hY_le_bound
        rw [hmin_eq] at hT'
        have hT_tb : 2 * Fintype.card V * S.card * Y.card ≤ T' := by
          dsimp [n, m] at hT'
          omega
        exact isExplorableReturning_by_there_and_back hS hconn' hT_tb
      · push Not at hsmall
        -- Run one epoch of length `P`, reducing `Y` to `Y' = Y \ χ`.
        have hY_pos : 0 < Y.card := by
          have : 0 < 2 * m ^ 4 * (Nat.log 2 Y.card + 1) := by positivity
          omega
        have hY_rpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY_pos
        have hA_pos : (0 : ℝ) < 16 * (m : ℝ) * Real.sqrt (D * (L : ℝ)) := by positivity
        have hfloor_ge1 :
            1 ≤ Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro h0
          have hlt1 : 32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ)) < 1 :=
            (Nat.floor_eq_zero.mp h0)
          have hge1 : (1 : ℝ) ≤ Real.sqrt (D * (Y.card : ℝ) * (L : ℝ)) := by
            apply Real.one_le_sqrt.mpr
            have hY1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY_pos
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_pos _)
            calc (1 : ℝ) = 1 * 1 * 1 := by ring
              _ ≤ D * (Y.card : ℝ) * (L : ℝ) := by gcongr
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          nlinarith
        have hP_le_T' : P ≤ T' := by
          have : 1 * P ≤ Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) * P :=
            Nat.mul_le_mul_right P hfloor_ge1
          omega
        let G₁ := G'.slice 0 P (by omega)
        obtain ⟨χ, hχY, hχcard, hχexp⟩ :=
          exists_epoch_progress G₁ hS (hconn'.slice 0 P (by omega)) hsmall le_rfl
        have hD1_le : max 1 G₁.avgDegree ≤ D :=
          max_le_max_left 1
            ((G'.avgDegree_slice_le 0 P (by omega)).trans (TemporalGraph.avgDegree_mono hsub'))
        have hLY_le : ((Nat.log 2 Y.card + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Finset.card_le_card hYX))
        have hχ_lb : Real.sqrt (Y.card : ℝ) / (16 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) ≤
            (χ.card : ℝ) := by
          have hden : max 1 G₁.avgDegree * ((Nat.log 2 Y.card + 1 : ℕ) : ℝ) ≤ D * (L : ℝ) :=
            mul_le_mul hD1_le hLY_le (Nat.cast_nonneg _) (le_of_lt hD_pos)
          have h1 : Real.sqrt ((Y.card : ℝ) / (D * (L : ℝ))) ≤
              Real.sqrt ((Y.card : ℝ) / (max 1 G₁.avgDegree * ((Nat.log 2 Y.card + 1 : ℕ) : ℝ))) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (le_of_lt hY_rpos)
              (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
                (Nat.cast_pos.mpr (Nat.succ_pos _))) hden)
          have h2 : Real.sqrt (Y.card : ℝ) / (16 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) =
              Real.sqrt ((Y.card : ℝ) / (D * (L : ℝ))) / (16 * (m : ℝ)) := by
            rw [Real.sqrt_div (le_of_lt hY_rpos)]
            ring
          rw [h2]
          exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hχcard
        have hχ_pos : 0 < χ.card := by
          by_contra h0
          have hz : (χ.card : ℝ) = 0 := by simp [show χ.card = 0 by omega]
          rw [hz] at hχ_lb
          have hpos : 0 < Real.sqrt (Y.card : ℝ) / (16 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) := by
            positivity
          linarith
        let Y' : Finset V := Y \ χ
        have hY'_card_add : Y'.card + χ.card = Y.card := Finset.card_sdiff_add_card_eq_card hχY
        have hY'_le_c : Y'.card ≤ c := by omega
        -- Telescoping bound: `⌊32 m √(D |Y'| L)⌋ + 1 ≤ ⌊32 m √(D |Y| L)⌋`.
        have htele_real : 32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ)) + 1 ≤
            32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ)) := by
          have hdiff : (Y.card : ℝ) - (Y'.card : ℝ) = (χ.card : ℝ) := by
            have : (Y'.card : ℝ) + (χ.card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hY'_card_add
            linarith
          have hsq_diff : (Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ)) *
              (Real.sqrt (Y.card : ℝ) + Real.sqrt (Y'.card : ℝ)) = (χ.card : ℝ) := by
            rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (Nat.cast_nonneg _),
              Real.sq_sqrt (Nat.cast_nonneg _), hdiff]
          have hsum_le : Real.sqrt (Y.card : ℝ) + Real.sqrt (Y'.card : ℝ) ≤
              2 * Real.sqrt (Y.card : ℝ) := by
            have : Real.sqrt (Y'.card : ℝ) ≤ Real.sqrt (Y.card : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (show Y'.card ≤ Y.card by omega))
            linarith
          have hsub_nonneg : 0 ≤ Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ) := by
            have : Real.sqrt (Y'.card : ℝ) ≤ Real.sqrt (Y.card : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast (show Y'.card ≤ Y.card by omega))
            linarith
          have h2sqrt : Real.sqrt (Y.card : ℝ) / (16 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) ≤
              (Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ)) *
                (2 * Real.sqrt (Y.card : ℝ)) := by
            calc _ ≤ (χ.card : ℝ) := hχ_lb
              _ = (Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ)) *
                    (Real.sqrt (Y.card : ℝ) + Real.sqrt (Y'.card : ℝ)) := hsq_diff.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le hsub_nonneg
          have hsqrtY_pos : 0 < Real.sqrt (Y.card : ℝ) := Real.sqrt_pos.mpr hY_rpos
          have hcancel : 1 / (32 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) ≤
              Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ) := by
            have h1 : Real.sqrt (Y.card : ℝ) * (1 / (32 * (m : ℝ) * Real.sqrt (D * (L : ℝ)))) ≤
                Real.sqrt (Y.card : ℝ) * (Real.sqrt (Y.card : ℝ) - Real.sqrt (Y'.card : ℝ)) := by
              have : Real.sqrt (Y.card : ℝ) / (16 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) =
                  2 * (Real.sqrt (Y.card : ℝ) *
                    (1 / (32 * (m : ℝ) * Real.sqrt (D * (L : ℝ))))) := by
                ring
              linarith
            exact le_of_mul_le_mul_left h1 hsqrtY_pos
          have hmul := mul_le_mul_of_nonneg_left hcancel
            (show (0 : ℝ) ≤ 32 * (m : ℝ) * Real.sqrt (D * (L : ℝ)) by positivity)
          have h32_pos : (32 * (m : ℝ) * Real.sqrt (D * (L : ℝ))) ≠ 0 := by positivity
          have h1eq : 32 * (m : ℝ) * Real.sqrt (D * (L : ℝ)) *
              (1 / (32 * (m : ℝ) * Real.sqrt (D * (L : ℝ)))) = 1 := by
            field_simp
          rw [h1eq] at hmul
          have hfacY : Real.sqrt (D * (Y.card : ℝ) * (L : ℝ)) =
              Real.sqrt (D * (L : ℝ)) * Real.sqrt (Y.card : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          have hfacY' : Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ)) =
              Real.sqrt (D * (L : ℝ)) * Real.sqrt (Y'.card : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          rw [hfacY, hfacY']
          linarith
        have htele_nat :
            Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ))) + 1 ≤
            Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) := by
          have h1 : Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ)) + 1) ≤
              Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) :=
            Nat.floor_mono htele_real
          rwa [Nat.floor_add_one (by positivity)] at h1
        let G₂ := G'.slice P (T' - P) (by omega)
        have hT₂ : Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ))) * P +
            2 * n * m * min Y'.card (2 * m ^ 4 * L) ≤ T' - P := by
          have hmin_le : min Y'.card (2 * m ^ 4 * L) ≤ min Y.card (2 * m ^ 4 * L) :=
            min_le_min_right _ (by omega)
          have hmul_le : (Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ))) + 1) *
              P ≤ Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y.card : ℝ) * (L : ℝ))) * P :=
            Nat.mul_le_mul_right P htele_nat
          have hexp : (Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ))) + 1) * P =
              Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (Y'.card : ℝ) * (L : ℝ))) * P + P := by
            ring
          have h2le : 2 * n * m * min Y'.card (2 * m ^ 4 * L) ≤
              2 * n * m * min Y.card (2 * m ^ 4 * L) := Nat.mul_le_mul_left _ hmin_le
          omega
        have hrest := ih Y' hY'_le_c (Finset.sdiff_subset.trans hYX) G₂
          (hconn'.slice P (T' - P) (by omega))
          ((G'.underlying_slice_le P (T' - P) (by omega)).trans hsub') hT₂
        -- Compose `hχexp` on `[0, P)` and `hrest` on `[P, T')`.
        have h1' : ((G'.slice 0 (P + (T' - P)) (by omega)).slice 0 P
            (by omega)).IsExplorableReturning (S : Set V) (χ : Set V) := by
          have heq : (G'.slice 0 (P + (T' - P)) (by omega)).slice 0 P (by omega) = G₁ := by
            funext i; simp [G₁, TemporalGraph.slice_apply]
          rwa [heq]
        have h2' : ((G'.slice 0 (P + (T' - P)) (by omega)).slice P (T' - P)
            (by omega)).IsExplorableReturning (S : Set V) (Y' : Set V) := by
          have heq : (G'.slice 0 (P + (T' - P)) (by omega)).slice P (T' - P) (by omega) = G₂ := by
            funext i; simp [G₂, TemporalGraph.slice_apply]
          rwa [heq]
        have hcomb := TemporalGraph.isExplorableReturning_append h1' h2'
        have hlift := TemporalGraph.isExplorableReturning_of_slice
          (by omega : 0 + (P + (T' - P)) ≤ T') hcomb
        refine hlift.mono_target ?_
        intro x hx
        by_cases hxχ : x ∈ χ
        · exact Or.inl hxχ
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, hxχ⟩)
  -- Verify `hT` suffices for the loop budget on `Y = X`.
  have hbudget : Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) * P +
      2 * n * m * min X.card (2 * m ^ 4 * L) ≤ T := by
    suffices hreal : ((Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) * P +
        2 * n * m * min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) ≤ (T : ℝ) by
      exact_mod_cast hreal
    have hterm1 :
        ((Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) * P : ℕ) : ℝ) ≤
        96 * (n : ℝ) * (m : ℝ) ^ 3 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by
      rw [Nat.cast_mul]
      have hf : (Nat.floor (32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) : ℝ) ≤
          32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) :=
        Nat.floor_le (by positivity)
      calc _ ≤ (32 * (m : ℝ) * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) *
              (3 * (m : ℝ) ^ 2 * (n : ℝ)) :=
            mul_le_mul hf hP_le (Nat.cast_nonneg _) (by positivity)
        _ = 96 * (n : ℝ) * (m : ℝ) ^ 3 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by ring
    have hmin_sqrt : ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) ≤
        2 * (m : ℝ) ^ 2 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by
      have hsq : (((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ)) ^ 2 ≤
          (2 * (m : ℝ) ^ 2 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hle1 : ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) ≤ (X.card : ℝ) := by
          exact_mod_cast Nat.min_le_left _ _
        have hle2 : ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 4 * (L : ℝ) := by
          have : min X.card (2 * m ^ 4 * L) ≤ 2 * m ^ 4 * L := Nat.min_le_right _ _
          exact_mod_cast this
        calc (((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ)) ^ 2
            = ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) *
                ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) := sq _
          _ ≤ (X.card : ℝ) * (2 * (m : ℝ) ^ 4 * (L : ℝ)) :=
              mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = 2 * (m : ℝ) ^ 4 * (1 * (X.card : ℝ) * (L : ℝ)) := by ring
          _ ≤ 2 * (m : ℝ) ^ 4 * (D * (X.card : ℝ) * (L : ℝ)) := by gcongr
          _ ≤ 4 * (m : ℝ) ^ 4 * (D * (X.card : ℝ) * (L : ℝ)) := by
              have hnn : 0 ≤ (m : ℝ) ^ 4 * (D * (X.card : ℝ) * (L : ℝ)) := by positivity
              linarith
          _ = 2 ^ 2 * ((m : ℝ) ^ 2) ^ 2 * (D * (X.card : ℝ) * (L : ℝ)) := by ring
      by_contra hlt
      push Not at hlt
      have hnn : 0 ≤ 2 * (m : ℝ) ^ 2 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by positivity
      exact absurd (sq_lt_sq' (by linarith) hlt) (not_lt.mpr hsq)
    have hterm2 : ((2 * n * m * min X.card (2 * m ^ 4 * L) : ℕ) : ℝ) ≤
        4 * (n : ℝ) * (m : ℝ) ^ 3 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (n : ℝ) * (m : ℝ) * ((min X.card (2 * m ^ 4 * L) : ℕ) : ℝ)
          ≤ 2 * (n : ℝ) * (m : ℝ) *
              (2 * (m : ℝ) ^ 2 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hmin_sqrt (by positivity)
        _ = 4 * (n : ℝ) * (m : ℝ) ^ 3 * Real.sqrt (D * (X.card : ℝ) * (L : ℝ)) := by ring
    rw [Nat.cast_add]
    linarith
  exact hloop X.card X le_rfl (Finset.Subset.refl X) G hconn le_rfl hbudget

/-- Helper bound comparing `Nat.log 2 x + 1` with `Real.log x` for `x ≥ 2`:
`Nat.log 2 x + 1 ≤ 4 * Real.log x`. -/
private lemma natLog_add_one_le_four_mul_log {x : ℕ} (hx : 2 ≤ x) :
    ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 4 * Real.log (x : ℝ) := by
  have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog_pow : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 x) hpow_r
    rwa [Real.log_pow] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogx : (1 / 2 : ℝ) ≤ Real.log (x : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hx))
  have hnatlog : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) := by nlinarith
  push_cast
  linarith

/-- Theorem 1 (`thm:exploring_S_always_connected`, `main.tex:124-128` and `main.tex:353-368`):
there exists an absolute constant `C > 0` (in fact `C = 800`) such that for every always
`S`-connected temporal graph `G` with lifetime `T ≥ 1`, `m = |S| ≥ 1`, average degree `Δ`, and
`T ≥ C * n * m^3 * Δ^(3/2) * √(|X| * log(m * |X|)) * log |X|`, any subset `X ⊆ V` with `|X| ≥ 2`
can be explored by `m` agents starting on `S` (and returning to `S`). -/
theorem exploring_S_always_connected :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T : ℕ} (G : TemporalGraph V T) {S X : Finset V},
        1 ≤ T →
        S.Nonempty →
        G.IsAlwaysSConnected (S : Set V) →
        2 ≤ X.card →
        C * (Fintype.card V : ℝ) * (S.card : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
          Real.sqrt ((X.card : ℝ) * Real.log ((S.card : ℝ) * (X.card : ℝ))) *
          Real.log (X.card : ℝ) ≤ (T : ℝ) →
        G.IsExplorableReturning (S : Set V) (X : Set V) := by
  refine ⟨800, by norm_num, ?_⟩
  intro V _ T G S X hT_pos hS hconn hX2 hT
  classical
  -- Partition `V` into non-isolated vertices `A` and isolated vertices `V \ A ⊆ S`.
  let A : Set V := {v : V | ∃ w : V, G.underlying.Adj v w}
  by_cases hA_empty : ¬ A.Nonempty
  · have hX_sub_S : (X : Set V) ⊆ (S : Set V) := by
      intro v _
      apply hconn.mem_of_forall_not_adj (by omega)
      intro w hadj
      exact hA_empty ⟨v, w, hadj⟩
    exact (G.isExplorableReturning_subset_start (S : Set V)).mono_target hX_sub_S
  · push Not at hA_empty
    -- Restrict to `A`: every vertex in `A` has degree `≥ 1`, so `G' := G.induce A` has `Δ' ≥ 1`.
    let G' : TemporalGraph A T := G.induce A
    let S' : Finset A := Finset.univ.filter fun a : A ↦ a.val ∈ S
    let X' : Finset A := Finset.univ.filter fun a : A ↦ a.val ∈ X
    have hconn' : G'.IsAlwaysSConnected (S' : Set A) := by
      rw [TemporalGraph.isAlwaysSConnected_iff] at hconn ⊢
      intro t ⟨v, hv⟩
      obtain ⟨u, huS, hreach⟩ := hconn t v
      have huA : u ∈ A := by
        by_cases huv : u = v
        · exact huv ▸ hv
        · obtain ⟨p⟩ := hreach
          cases p with
          | nil => exact absurd rfl huv
          | cons hadj _ => exact ⟨_, G.le_underlying t hadj⟩
      refine ⟨⟨u, huA⟩, by simp [S', Finset.mem_coe.mp huS], ?_⟩
      obtain ⟨p⟩ := hreach
      -- Every vertex along any walk starting in `A` lies in `A`.
      have hwalk_A : ∀ {x y : V} (q : (G t).Walk x y) (hx : x ∈ A) (hy : y ∈ A),
          (G' t).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          intro hx hz
          have hy : y ∈ A := ⟨x, (G.le_underlying t hxy).symm⟩
          have hadj' : (G' t).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
          exact hadj'.reachable.trans (ih hy hz)
      exact hwalk_A p huA hv
    have hS'_ne : S'.Nonempty := by
      obtain ⟨v, hv⟩ := hA_empty
      have hconn_v := hconn'
      rw [TemporalGraph.isAlwaysSConnected_iff] at hconn_v
      obtain ⟨u, hu, _⟩ := hconn_v ⟨0, by omega⟩ ⟨v, hv⟩
      exact ⟨u, hu⟩
    set n := Fintype.card V
    set n' := Fintype.card A
    set m := S.card
    set m' := S'.card
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨hA_empty.choose⟩
    have hn'_pos : 0 < n' := Fintype.card_pos_iff.mpr ⟨⟨hA_empty.choose, hA_empty.choose_spec⟩⟩
    have hn'_le_n : n' ≤ n := Fintype.card_subtype_le (p := fun v : V ↦ v ∈ A)
    have hm'_le_m : m' ≤ m := by
      have hinj : (S'.image Subtype.val) ⊆ S := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp ha).2
      calc m' = (S'.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ m := Finset.card_le_card hinj
    have hm'_le_n' : m' ≤ n' := Finset.card_le_univ S'
    have hX'_le_X : X'.card ≤ X.card := by
      have hinj : (X'.image Subtype.val) ⊆ X := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp ha).2
      calc X'.card = (X'.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ X.card := Finset.card_le_card hinj
    -- Isolated vertices lie in `S \ (A ∩ S)`, giving `n - n' + m' ≤ m`.
    have hiso_in_S : n - n' + m' ≤ m := by
      let Iso : Finset V := Finset.univ.filter fun v : V ↦ v ∉ A
      let S_A : Finset V := S'.image Subtype.val
      have hdisj : Disjoint Iso S_A := by
        refine Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_filter.mp h1).2 a.property
      have hsub : Iso ∪ S_A ⊆ S := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · apply hconn.mem_of_forall_not_adj (by omega)
          intro w hadj
          exact (Finset.mem_filter.mp h1).2 ⟨w, hadj⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
          exact (Finset.mem_filter.mp ha).2
      have hIso_card : Iso.card + n' = n := by
        have h1 : (Finset.univ.filter fun v : V ↦ v ∈ A).card = n' := by
          simp [n']
        have h2 : (Finset.univ.filter fun v : V ↦ v ∈ A).card + Iso.card = n := by
          rw [← Finset.card_union_of_disjoint]
          · simpa [n] using congrArg Finset.card (by
              ext v; simp [Iso]; tauto :
                (Finset.univ.filter fun v : V ↦ v ∈ A) ∪ Iso = Finset.univ)
          · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        omega
      have hSA_card : S_A.card = m' := Finset.card_image_of_injective _ Subtype.val_injective
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hSA_card] at hle
      omega
    -- Sum of degrees on `G'` equals sum of degrees on `G`, and every `a : A` has degree `≥ 1`.
    have hdeg_eq : (∑ a : A, (G'.underlying.degree a : ℝ)) =
        ∑ v : V, (G.underlying.degree v : ℝ) := by
      have hdeg_a : ∀ a : A, G'.underlying.degree a = G.underlying.degree a.val := by
        intro ⟨v, hv⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.val) ?_ ?_ ?_
        · intro ⟨w, hw⟩ hmem
          rw [SimpleGraph.mem_neighborFinset] at hmem ⊢
          rw [TemporalGraph.underlying_induce] at hmem
          exact hmem
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          have hwA : w ∈ A := ⟨v, hw.symm⟩
          refine ⟨⟨w, hwA⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset, TemporalGraph.underlying_induce]
          exact hw
      have hdeg_iso : ∀ v : V, v ∉ A → G.underlying.degree v = 0 := by
        intro v hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact hv ⟨w, hw⟩
      have hnat : ∑ a : A, G'.underlying.degree a = ∑ v : V, G.underlying.degree v := by
        trans ∑ a : A, G.underlying.degree a.val
        · exact Finset.sum_congr rfl fun a _ ↦ hdeg_a a
        · trans ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ∈ A), G.underlying.degree v
          · refine Finset.sum_bij (fun a _ ↦ a.val) ?_ ?_ ?_ ?_
            · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          · refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
            have hvnot : v ∉ A := by simpa using hv
            exact hdeg_iso v hvnot
      exact_mod_cast hnat
    have havg'_ge1 : 1 ≤ G'.avgDegree := by
      have hpos' : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'_pos
      have hsum_ge : (n' : ℝ) ≤ ∑ a : A, (G'.underlying.degree a : ℝ) := by
        have h1 : ∀ a : A, (1 : ℝ) ≤ (G'.underlying.degree a : ℝ) := by
          intro ⟨v, ⟨w, hvw⟩⟩
          have hwA : w ∈ A := ⟨v, hvw.symm⟩
          have hmem : (⟨w, hwA⟩ : A) ∈ G'.underlying.neighborFinset ⟨v, ⟨w, hvw⟩⟩ := by
            rw [SimpleGraph.mem_neighborFinset, TemporalGraph.underlying_induce]
            exact hvw
          have hcard : 1 ≤ G'.underlying.degree ⟨v, ⟨w, hvw⟩⟩ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.one_le_card.mpr ⟨_, hmem⟩
          exact_mod_cast hcard
        calc (n' : ℝ) = ∑ _a : A, (1 : ℝ) := by simp [n']
          _ ≤ ∑ a : A, (G'.underlying.degree a : ℝ) := Finset.sum_le_sum fun a _ ↦ h1 a
      have : Nonempty A := ⟨⟨hA_empty.choose, hA_empty.choose_spec⟩⟩
      rw [TemporalGraph.sum_degree_underlying_eq G'] at hsum_ge
      nlinarith
    have havg'_eq : G'.avgDegree * (n' : ℝ) = G.avgDegree * (n : ℝ) := by
      have : Nonempty A := ⟨⟨hA_empty.choose, hA_empty.choose_spec⟩⟩
      have : Nonempty V := ⟨hA_empty.choose⟩
      rw [← TemporalGraph.sum_degree_underlying_eq G', ← TemporalGraph.sum_degree_underlying_eq G]
      exact hdeg_eq
    have hΔ_ge : (n' : ℝ) / (n : ℝ) ≤ G.avgDegree := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
      nlinarith
    -- Key algebraic comparison: `n' * m'^3 * √Δ' ≤ 2 * n * m^3 * Δ^(3/2)`.
    have hkey : (n' : ℝ) * (m' : ℝ) ^ 3 * Real.sqrt G'.avgDegree ≤
        2 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) := by
      have hΔ_pos : 0 < G.avgDegree := lt_of_lt_of_le (by positivity) hΔ_ge
      have hpow32 : G.avgDegree ^ ((3 : ℝ) / 2) = G.avgDegree * Real.sqrt G.avgDegree := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hΔ_pos) (by norm_num)]
        congr 1; norm_num
      rw [hpow32]
      have hLHS_eq : (n' : ℝ) * (m' : ℝ) ^ 3 * Real.sqrt G'.avgDegree =
          Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3 * Real.sqrt G.avgDegree := by
        have h1 : (n' : ℝ) * Real.sqrt G'.avgDegree =
            Real.sqrt ((n' : ℝ) * (n : ℝ)) * Real.sqrt G.avgDegree := by
          calc (n' : ℝ) * Real.sqrt G'.avgDegree
              = Real.sqrt ((n' : ℝ) ^ 2) * Real.sqrt G'.avgDegree := by
                  rw [Real.sqrt_sq (Nat.cast_nonneg n')]
            _ = Real.sqrt ((n' : ℝ) ^ 2 * G'.avgDegree) :=
                  (Real.sqrt_mul (by positivity) _).symm
            _ = Real.sqrt ((n' : ℝ) * (n : ℝ) * G.avgDegree) := by
                  congr 1
                  calc (n' : ℝ) ^ 2 * G'.avgDegree = (n' : ℝ) * (G'.avgDegree * (n' : ℝ)) := by ring
                    _ = (n' : ℝ) * (G.avgDegree * (n : ℝ)) := by rw [havg'_eq]
                    _ = (n' : ℝ) * (n : ℝ) * G.avgDegree := by ring
            _ = Real.sqrt ((n' : ℝ) * (n : ℝ)) * Real.sqrt G.avgDegree :=
                  Real.sqrt_mul (by positivity) _
        calc (n' : ℝ) * (m' : ℝ) ^ 3 * Real.sqrt G'.avgDegree
            = (m' : ℝ) ^ 3 * ((n' : ℝ) * Real.sqrt G'.avgDegree) := by ring
          _ = (m' : ℝ) ^ 3 * (Real.sqrt ((n' : ℝ) * (n : ℝ)) * Real.sqrt G.avgDegree) := by
              rw [h1]
          _ = Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3 * Real.sqrt G.avgDegree := by ring
      rw [hLHS_eq]
      have hsqrtΔ_nn : 0 ≤ Real.sqrt G.avgDegree := Real.sqrt_nonneg _
      suffices hcore : Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3 ≤
          2 * (n : ℝ) * (m : ℝ) ^ 3 * G.avgDegree by
        calc Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3 * Real.sqrt G.avgDegree
            ≤ (2 * (n : ℝ) * (m : ℝ) ^ 3 * G.avgDegree) * Real.sqrt G.avgDegree :=
              mul_le_mul_of_nonneg_right hcore hsqrtΔ_nn
          _ = 2 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree * Real.sqrt G.avgDegree) := by ring
      by_cases hhalf : (n : ℝ) ≤ 2 * (n' : ℝ)
      · have hΔhalf : (1 / 2 : ℝ) ≤ G.avgDegree := by
          have : (1 / 2 : ℝ) ≤ (n' : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hn_pos)]
            linarith
          linarith
        have hsqrt_le : Real.sqrt ((n' : ℝ) * (n : ℝ)) ≤ (n : ℝ) := by
          have hn'n : (n' : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            have : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le_n
            nlinarith
          exact (Real.sqrt_le_sqrt hn'n).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))
        have hm3 : (m' : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm'_le_m) 3
        calc Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3
            ≤ (n : ℝ) * (m : ℝ) ^ 3 :=
              mul_le_mul hsqrt_le hm3 (by positivity) (Nat.cast_nonneg _)
          _ = 2 * (n : ℝ) * (m : ℝ) ^ 3 * (1 / 2 : ℝ) := by ring
          _ ≤ 2 * (n : ℝ) * (m : ℝ) ^ 3 * G.avgDegree := by gcongr
      · push Not at hhalf
        have hm_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
          have h1 : ((n - n' + m' : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hiso_in_S
          have h2 : (n : ℝ) - (n' : ℝ) ≤ ((n - n' : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn'_le_n]
          have h3 : ((n - n' : ℕ) : ℝ) ≤ ((n - n' + m' : ℕ) : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m']
          linarith
        have hΔn_ge : (n' : ℝ) ≤ (n : ℝ) * G.avgDegree := by
          have := (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hΔ_ge
          linarith
        have hm'_le_n'r : (m' : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hm'_le_n'
        -- Show `√(n' n) * m'^3 ≤ 2 * n' * m^3 ≤ 2 * (n * Δ) * m^3` by squaring!
        have hsq_step : Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3 ≤
            2 * (n' : ℝ) * (m : ℝ) ^ 3 := by
          have hsq : (Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3) ^ 2 ≤
              (2 * (n' : ℝ) * (m : ℝ) ^ 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hn'5 : (n' : ℝ) ^ 5 ≤ ((n : ℝ) / 2) ^ 5 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 5
            have hm6 : ((n : ℝ) / 2) ^ 6 ≤ (m : ℝ) ^ 6 :=
              pow_le_pow_left₀ (by positivity) hm_half 6
            have hm'6 : (m' : ℝ) ^ 6 ≤ (n' : ℝ) ^ 6 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hm'_le_n'r 6
            calc (n' : ℝ) * (n : ℝ) * ((m' : ℝ) ^ 3) ^ 2
                = (n' : ℝ) * (n : ℝ) * (m' : ℝ) ^ 6 := by ring
              _ ≤ (n' : ℝ) * (n : ℝ) * (n' : ℝ) ^ 6 := by gcongr
              _ = (n' : ℝ) ^ 2 * ((n : ℝ) * (n' : ℝ) ^ 5) := by ring
              _ ≤ (n' : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) / 2) ^ 5) := by gcongr
              _ = 2 * (n' : ℝ) ^ 2 * ((n : ℝ) / 2) ^ 6 := by ring
              _ ≤ 2 * (n' : ℝ) ^ 2 * (m : ℝ) ^ 6 := by gcongr
              _ ≤ 4 * (n' : ℝ) ^ 2 * (m : ℝ) ^ 6 := by
                  have hnn : 0 ≤ (n' : ℝ) ^ 2 * (m : ℝ) ^ 6 := by positivity
                  linarith
              _ = (2 * (n' : ℝ) * (m : ℝ) ^ 3) ^ 2 := by ring
          by_contra hlt
          push Not at hlt
          have hnn : 0 ≤ 2 * (n' : ℝ) * (m : ℝ) ^ 3 := by positivity
          exact absurd (sq_lt_sq' (by linarith) hlt) (not_lt.mpr hsq)
        calc Real.sqrt ((n' : ℝ) * (n : ℝ)) * (m' : ℝ) ^ 3
            ≤ 2 * (n' : ℝ) * (m : ℝ) ^ 3 := hsq_step
          _ ≤ 2 * ((n : ℝ) * G.avgDegree) * (m : ℝ) ^ 3 := by
              have : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by positivity
              nlinarith
          _ = 2 * (n : ℝ) * (m : ℝ) ^ 3 * G.avgDegree := by ring
    -- Now verify the budget for `exploring_S_always_connected_sharp` on `G'`, `S'`, `X'`.
    have hT' : 100 * (n' : ℝ) * (m' : ℝ) ^ 3 *
        Real.sqrt (max 1 G'.avgDegree * (X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) := by
      rw [max_eq_right havg'_ge1]
      have hlogX_ge : (1 / 2 : ℝ) ≤ Real.log (X.card : ℝ) := by
        have h2 : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX2
        have h12 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at h; exact h
        exact h12.trans (Real.log_le_log (by norm_num) h2)
      have hlog_mono : Real.log (X.card : ℝ) ≤ Real.log ((m : ℝ) * (X.card : ℝ)) := by
        apply Real.log_le_log (by positivity)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hS)
        nlinarith
      have hL'_le : ((Nat.log 2 X'.card + 1 : ℕ) : ℝ) ≤
          4 * Real.log ((m : ℝ) * (X.card : ℝ)) := by
        have h1 : ((Nat.log 2 X'.card + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 X.card + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hX'_le_X)
        exact h1.trans ((natLog_add_one_le_four_mul_log hX2).trans (by linarith))
      have hsqrt_split :
          Real.sqrt (G'.avgDegree * (X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ)) ≤
          Real.sqrt G'.avgDegree *
            (2 * Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ)))) := by
        rw [mul_assoc, Real.sqrt_mul (by linarith)]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        have hprod : (X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ) ≤
            4 * ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by
          have hX'r : (X'.card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX'_le_X
          calc (X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ)
              ≤ (X.card : ℝ) * (4 * Real.log ((m : ℝ) * (X.card : ℝ))) :=
                mul_le_mul hX'r hL'_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            _ = 4 * ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by ring
        calc Real.sqrt ((X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ))
            ≤ Real.sqrt (4 * ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ)))) :=
              Real.sqrt_le_sqrt hprod
          _ = Real.sqrt 4 * Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) :=
              Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc 100 * (n' : ℝ) * (m' : ℝ) ^ 3 *
            Real.sqrt (G'.avgDegree * (X'.card : ℝ) * ((Nat.log 2 X'.card + 1 : ℕ) : ℝ))
          ≤ 100 * (n' : ℝ) * (m' : ℝ) ^ 3 *
              (Real.sqrt G'.avgDegree *
                (2 * Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))))) :=
            mul_le_mul_of_nonneg_left hsqrt_split (by positivity)
        _ = 200 * ((n' : ℝ) * (m' : ℝ) ^ 3 * Real.sqrt G'.avgDegree) *
              Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by ring
        _ ≤ 200 * (2 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2))) *
              Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_left hkey (by norm_num)
        _ = 800 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
              Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) * (1 / 2 : ℝ) := by ring
        _ ≤ 800 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
              Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) *
              Real.log (X.card : ℝ) := by
            have hnn : 0 ≤ 800 * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
                Real.sqrt ((X.card : ℝ) * Real.log ((m : ℝ) * (X.card : ℝ))) := by
              have hΔnn := G.avgDegree_nonneg
              positivity
            exact mul_le_mul_of_nonneg_left hlogX_ge hnn
        _ ≤ (T : ℝ) := hT
    -- Apply `exploring_S_always_connected_sharp` to `G'`, then lift back to `G` (keeping agents on
    -- isolated vertices stationary).
    have hexp' := exploring_S_always_connected_sharp G' hS'_ne hconn' hT'
    rw [TemporalGraph.isExplorableReturning_iff] at hexp' ⊢
    obtain ⟨walks', hsf', hcov'⟩ := hexp'
    refine ⟨fun s ↦
        if hs : s.val ∈ A then
          TemporalWalk.liftInduce (walks' ⟨⟨s.val, hs⟩, by simp [S', Finset.mem_coe.mp s.property]⟩)
        else
          TemporalWalk.stay G s.val,
      fun s ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hs : s.val ∈ A
      · simp only [hs, dite_true]
        have h := hsf' ⟨⟨s.val, hs⟩, by simp [S', Finset.mem_coe.mp s.property]⟩
        exact ⟨(TemporalWalk.liftInduce_start _).trans (congrArg Subtype.val h.1),
          (TemporalWalk.liftInduce_finish _).trans (congrArg Subtype.val h.2)⟩
      · simp [hs, TemporalWalk.stay_start, TemporalWalk.stay_finish]
    · by_cases hvA : v ∈ A
      · have hvX' : (⟨v, hvA⟩ : A) ∈ (X' : Set A) := by simp [X', Finset.mem_coe.mp hv]
        obtain ⟨s', hs'⟩ := hcov' ⟨v, hvA⟩ hvX'
        have hs'S : s'.val.val ∈ (S : Set V) := (Finset.mem_filter.mp s'.property).2
        refine ⟨⟨s'.val.val, hs'S⟩, ?_⟩
        simp only [s'.val.property, dite_true]
        rw [TemporalWalk.mem_visited_liftInduce_iff]
        exact ⟨hvA, hs'⟩
      · have hvS : v ∈ (S : Set V) := by
          apply hconn.mem_of_forall_not_adj (by omega)
          intro w hadj
          exact hvA ⟨w, hadj⟩
        refine ⟨⟨v, hvS⟩, ?_⟩
        simp only [hvA, dite_false]
        have h := TemporalWalk.start_mem_visited (TemporalWalk.stay G v)
        rwa [TemporalWalk.stay_start] at h

/-- Corollary (`col:total_exploration_m_agents`, `main.tex:370-375`):
there exists an absolute constant `C > 0` such that every always `S`-connected temporal graph
with `n = |V| ≥ 2`, `m = |S| ≥ 1`, average degree `Δ`, and lifetime
`T ≥ max 1 (C * n^(3/2) * m^3 * Δ^(3/2) * (log n)^(3/2))` can be completely explored by `m`
agents starting on `S` (and returning to `S`). -/
theorem total_exploration_m_agents :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] {T : ℕ} (G : TemporalGraph V T) {S : Finset V},
        1 ≤ T →
        2 ≤ Fintype.card V →
        S.Nonempty →
        G.IsAlwaysSConnected (S : Set V) →
        C * ((Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) * (S.card : ℝ) ^ 3 *
          (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) ≤
          (T : ℝ) →
        G.IsExplorableReturning (S : Set V) Set.univ := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := exploring_S_always_connected.{u}
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro V _ T G S hT_pos hn2 hS hconn hT
  set n := Fintype.card V
  set m := S.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hlog_mn : Real.log ((m : ℝ) * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : (m : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    have h1 : Real.log ((m : ℝ) * (n : ℝ)) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by positivity) hle
    simpa [Real.log_pow] using h1
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log ((m : ℝ) * (n : ℝ))) ≤
      2 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    have h1 : (n : ℝ) * Real.log ((m : ℝ) * (n : ℝ)) ≤ 4 * ((n : ℝ) * Real.log (n : ℝ)) := by
      nlinarith
    calc Real.sqrt ((n : ℝ) * Real.log ((m : ℝ) * (n : ℝ)))
        ≤ Real.sqrt (4 * ((n : ℝ) * Real.log (n : ℝ))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_mul (le_of_lt hn_pos)]
  have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hn_pos) (by norm_num)]
    congr 1; norm_num
  have hlog32 : Real.log (n : ℝ) ^ ((3 : ℝ) / 2) =
      Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' (le_of_lt hlogn_pos) (by norm_num)]
    congr 1; norm_num
  have hX2 : 2 ≤ (Finset.univ : Finset V).card := by simpa [n] using hn2
  have hT_main : C₀ * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
      Real.sqrt (((Finset.univ : Finset V).card : ℝ) *
        Real.log ((m : ℝ) * ((Finset.univ : Finset V).card : ℝ))) *
      Real.log ((Finset.univ : Finset V).card : ℝ) ≤ (T : ℝ) := by
    simp only [Finset.card_univ]
    have hΔnn : 0 ≤ G.avgDegree ^ ((3 : ℝ) / 2) := Real.rpow_nonneg G.avgDegree_nonneg _
    calc C₀ * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
          Real.sqrt ((n : ℝ) * Real.log ((m : ℝ) * (n : ℝ))) * Real.log (n : ℝ)
        ≤ C₀ * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) *
            (2 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) * Real.log (n : ℝ) := by
          have hpref : 0 ≤ C₀ * (n : ℝ) * (m : ℝ) ^ 3 * (G.avgDegree ^ ((3 : ℝ) / 2)) := by
            positivity
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le hpref
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlogn_pos)
      _ = 2 * C₀ * ((n : ℝ) * Real.sqrt (n : ℝ)) * (m : ℝ) ^ 3 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) := by
          ring
      _ = 2 * C₀ * ((n : ℝ) ^ ((3 : ℝ) / 2)) * (m : ℝ) ^ 3 *
            (G.avgDegree ^ ((3 : ℝ) / 2)) * (Real.log (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [hn32, hlog32]
      _ ≤ (T : ℝ) := hT
  simpa using hmain G hT_pos hS hconn hX2 hT_main

end MainTheorem

end Papers.arxiv_2602_19657
end
