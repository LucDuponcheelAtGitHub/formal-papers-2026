module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_2604_04296.Basic
import Papers.arxiv_2604_04296.Auxiliary
import Papers.arxiv_2604_04296.ThomassenK33PL
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Basic

/-!
# Piecewise-Linear Reduction and Non-Existence for $K_{3,3}$-Configurations (Claim 3)

Formalization of Claim 3 from Section 2 of Martin Klazar's *"Thomassen's proof and Filippov's
proof of the Weak Jordan Theorem"* (`arXiv:2604.04296v4`), under standard Lean axioms:

- Given any $K_{3,3}$-configuration $(U, V, f)$ on $[a, b]$, reparametrize the nine arcs onto
  $[0, 1]$, isolate the six vertices in pairwise disjoint closed balls $B_l = \overline{B}(u_l, r)$
  that avoid non-incident arcs, and trim each arc via `lastExitTime` and `firstEnterTime` to a
  sub-arc $g_{i,j}$ connecting $\alpha_{i,j} \in \partial B_i$ to $\beta_{i,j} \in \partial B_j$
  whose open interior avoids all six balls.
- Cover each compact trace $g_{i,j}[[0, 1]]$ by a chain of $\delta$-balls along a uniform
  partition of $[0, 1]$, obtaining an open connected neighborhood $U_{i,j}$ (via
  `isConnected_iUnion_of_connected_intersectionGraph` and `isConnected_ball_plane`) and a PL arc
  $h_{i,j}$ joining $\alpha_{i,j}$ to $\beta_{i,j}$ inside $U_{i,j}$.
- Take the first intersections of the radial segments $u_i \alpha_{i,j}$ and $u_j \beta_{i,j}$
  with $h_{i,j}[[0, 1]]$ (`firstEnterTime`) and splice the two radial PL segments with the
  sub-PL-arc of $h_{i,j}$ between them to obtain a PL $K_{3,3}$-configuration with the same
  vertex sets $(U, V)$ on $[0, 1]$ (`exists_plK33Config_unitInterval_of_isK33Config`) and on
  $[a, b]$ (`exists_plK33Config_of_isK33Config`), yielding `not_isK33Config` via
  `not_isPLK33Config`, and the elementary non-planarity bridge
  `not_isTopologicallyPlanar_completeBipartiteGraph_fin3_elementary`.

## Main declarations

- `Papers.arxiv_2604_04296.exists_plK33Config_unitInterval_of_isK33Config`
- `Papers.arxiv_2604_04296.exists_plK33Config_of_isK33Config`
- `Papers.arxiv_2604_04296.not_isK33Config`
- `Papers.arxiv_2604_04296.not_isTopologicallyPlanar_completeBipartiteGraph_fin3_elementary`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, Claim 3, lines
  724–776):
  - Reduction from an arbitrary $K_{3,3}$-configuration to a PL $K_{3,3}$-configuration:
    `exists_plK33Config_unitInterval_of_isK33Config`, `exists_plK33Config_of_isK33Config`.
  - Non-existence of $K_{3,3}$-configurations: `not_isK33Config`,
    `not_isTopologicallyPlanar_completeBipartiteGraph_fin3_elementary`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

/-! ### Finite Positivity, Vertex Enumeration, and Radial Segment Helpers -/

private lemma exists_pos_lt_forall {ι : Type*} [Finite ι] (P : ι → ℝ) (hP : ∀ x, 0 < P x) :
    ∃ r > 0, ∀ x, r < P x := by
  classical
  cases nonempty_fintype ι
  let S : Finset ℝ := Finset.univ.image P
  by_cases hS : S.Nonempty
  · have hmin_pos : 0 < S.min' hS := by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      exact hy ▸ hP y
    refine ⟨S.min' hS / 2, half_pos hmin_pos, fun x ↦ ?_⟩
    exact lt_of_lt_of_le (half_lt_self hmin_pos)
      (Finset.min'_le S (P x) (Finset.mem_image_of_mem P (Finset.mem_univ x)))
  · exact ⟨1, zero_lt_one, fun x ↦
      (hS ⟨P x, Finset.mem_image_of_mem P (Finset.mem_univ x)⟩).elim⟩

private lemma exists_fin3_of_ncard_eq_three {S : Set Plane} (hS : S.ncard = 3) :
    ∃ p : Fin 3 → Plane, Function.Injective p ∧ range p = S := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hS
  let p : Fin 3 → Plane := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  refine ⟨p, fun i j hEq ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [p] at hEq
    all_goals first
      | rfl
      | exact absurd hEq hab
      | exact absurd hEq.symm hab
      | exact absurd hEq hac
      | exact absurd hEq.symm hac
      | exact absurd hEq hbc
      | exact absurd hEq.symm hbc
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> dsimp [p] <;> simp
    · intro hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

private def segArc (u v : Plane) (t : ℝ) : Plane :=
  (1 - t) • u + t • v

private lemma segArc_zero (u v : Plane) : segArc u v 0 = u := by
  simp [segArc]

private lemma segArc_one (u v : Plane) : segArc u v 1 = v := by
  simp [segArc]

private lemma intervalImage_segArc_eq_segment (u v : Plane) :
    intervalImage (segArc u v) 0 1 = segment ℝ u v := by
  rw [intervalImage_def, segment_eq_image]
  rfl

private lemma isCompact_segment_plane (u v : Plane) : IsCompact (segment ℝ u v) := by
  rw [← intervalImage_segArc_eq_segment]
  have hcont : Continuous (segArc u v) := by
    change Continuous (fun t : ℝ ↦ (1 - t) • u + t • v)
    fun_prop
  exact isCompact_Icc.image hcont

private lemma dist_segArc_left (u v : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist (segArc u v t) u = t * dist v u := by
  have hsub : segArc u v t - u = t • (v - u) := by
    dsimp [segArc]
    module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, dist_eq_norm]

private lemma eq_right_of_mem_segment_dist_eq {u α z : Plane} {r : ℝ} (hr : 0 < r)
    (hα : dist α u = r) (hz_seg : z ∈ segment ℝ u α) (hz_dist : dist z u = r) :
    z = α := by
  rw [← intervalImage_segArc_eq_segment] at hz_seg
  obtain ⟨t, ht, rfl⟩ := hz_seg
  rw [dist_segArc_left u α ht.1, hα] at hz_dist
  have ht1 : t = 1 := mul_right_cancel₀ hr.ne' (hz_dist.trans (one_mul r).symm)
  rw [ht1, segArc_one]

private lemma disjoint_segment_sdiff_left {u α₁ α₂ : Plane} {r : ℝ} (hr : 0 < r)
    (hα₁ : dist α₁ u = r) (hα₂ : dist α₂ u = r) (hne : α₁ ≠ α₂) :
    Disjoint (segment ℝ u α₁ \ {u}) (segment ℝ u α₂ \ {u}) := by
  rw [disjoint_left]
  rintro z ⟨hz₁, hzu⟩ ⟨hz₂, _⟩
  rw [← intervalImage_segArc_eq_segment] at hz₁ hz₂
  obtain ⟨t₁, ht₁, rfl⟩ := hz₁
  obtain ⟨t₂, ht₂, hEq⟩ := hz₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun h0 ↦
    hzu (by simp [← h0, segArc_zero])
  have hdist : t₁ * r = t₂ * r := by
    calc t₁ * r
        = t₁ * dist α₁ u := by rw [hα₁]
      _ = dist (segArc u α₁ t₁) u := (dist_segArc_left u α₁ ht₁.1).symm
      _ = dist (segArc u α₂ t₂) u := by rw [hEq]
      _ = t₂ * dist α₂ u := dist_segArc_left u α₂ ht₂.1
      _ = t₂ * r := by rw [hα₂]
  have ht_eq : t₁ = t₂ := mul_right_cancel₀ hr.ne' hdist
  have hsmul : t₁ • (α₁ - u) = t₁ • (α₂ - u) := by
    calc t₁ • (α₁ - u)
        = segArc u α₁ t₁ - u := by dsimp [segArc]; module
      _ = segArc u α₂ t₂ - u := by rw [hEq]
      _ = t₂ • (α₂ - u) := by dsimp [segArc]; module
      _ = t₁ • (α₂ - u) := by rw [ht_eq]
  have hsub : α₁ - u = α₂ - u := by
    rw [← one_smul ℝ (α₁ - u), ← inv_mul_cancel₀ ht₁_pos.ne', mul_smul, hsmul,
      ← mul_smul, inv_mul_cancel₀ ht₁_pos.ne', one_smul]
  exact hne (sub_left_inj.mp hsub)

private lemma isArc_restrict_Icc {f : ℝ → Plane} {a b c d : ℝ}
    (hf : IsArc f a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsArc f c d :=
  ⟨hcd, hf.continuousOn.mono (Icc_subset_Icc hac hdb), hf.injOn.mono (Icc_subset_Icc hac hdb)⟩

/-! ### Exit and Entry Times on Closed Balls -/

private lemma lastExitTime_closedBall_sphere {f : ℝ → Plane} {p : Plane} {r : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 ∈ Metric.ball p r) (hf1 : f 1 ∉ Metric.closedBall p r) :
    let t₁ := lastExitTime f 0 1 (Metric.closedBall p r)
    t₁ ∈ Ioo (0 : ℝ) 1 ∧ dist (f t₁) p = r ∧
      ∀ t ∈ Ioc t₁ 1, f t ∉ Metric.closedBall p r := by
  intro t₁
  have hne : (intervalImage f 0 1 ∩ Metric.closedBall p r).Nonempty :=
    ⟨f 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩, Metric.ball_subset_closedBall hf0⟩
  have ht₁ : t₁ ∈ Icc 0 1 ∩ f ⁻¹' Metric.closedBall p r :=
    lastExitTime_mem Metric.isClosed_closedBall hf_cont hne
  have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁.1.2 fun h1 ↦ hf1 (h1 ▸ ht₁.2)
  have hdist_eq : dist (f t₁) p = r := by
    refine le_antisymm (Metric.mem_closedBall.mp ht₁.2) ?_
    by_contra! hlt
    have hnhds : f ⁻¹' Metric.ball p r ∈ 𝓝[Icc 0 1] t₁ :=
      (hf_cont t₁ ht₁.1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt))
    obtain ⟨δ, hδ, hball_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let t' : ℝ := min 1 (t₁ + δ / 2)
    have ht₁_lt_t' : t₁ < t' := lt_min ht₁_lt1 (by linarith)
    have ht'_Icc : t' ∈ Icc 0 1 := ⟨ht₁.1.1.trans ht₁_lt_t'.le, min_le_left _ _⟩
    have ht'_ball : t' ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_lt_t')]
      linarith [min_le_right (1 : ℝ) (t₁ + δ / 2)]
    have hft' : f t' ∈ Metric.closedBall p r :=
      Metric.ball_subset_closedBall (hball_nhds ⟨ht'_ball, ht'_Icc⟩)
    exact notMem_of_lastExitTime_lt ht₁_lt_t' ⟨ht'_Icc, hft'⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1.1 fun h0 ↦ by
    have h0' : dist (f 0) p = r := h0 ▸ hdist_eq
    linarith [Metric.mem_ball.mp hf0]
  refine ⟨⟨ht₁_pos, ht₁_lt1⟩, hdist_eq, fun t ht hmem ↦ ?_⟩
  exact notMem_of_lastExitTime_lt ht.1 ⟨⟨ht₁.1.1.trans ht.1.le, ht.2⟩, hmem⟩

private lemma firstEnterTime_closedBall_sphere {f : ℝ → Plane} {q : Plane} {a r : ℝ}
    (ha1 : a < 1) (hf_cont : ContinuousOn f (Icc a 1))
    (hfa : f a ∉ Metric.closedBall q r) (hf1 : f 1 ∈ Metric.ball q r) :
    let t₂ := firstEnterTime f a 1 (Metric.closedBall q r)
    t₂ ∈ Ioo a 1 ∧ dist (f t₂) q = r ∧
      ∀ t ∈ Ico a t₂, f t ∉ Metric.closedBall q r := by
  intro t₂
  have hne : (intervalImage f a 1 ∩ Metric.closedBall q r).Nonempty :=
    ⟨f 1, ⟨1, right_mem_Icc.mpr ha1.le, rfl⟩, Metric.ball_subset_closedBall hf1⟩
  have ht₂ : t₂ ∈ Icc a 1 ∩ f ⁻¹' Metric.closedBall q r :=
    firstEnterTime_mem Metric.isClosed_closedBall hf_cont hne
  have ha_lt_t₂ : a < t₂ := lt_of_le_of_ne ht₂.1.1 fun ha_eq ↦ hfa (ha_eq ▸ ht₂.2)
  have hdist_eq : dist (f t₂) q = r := by
    refine le_antisymm (Metric.mem_closedBall.mp ht₂.2) ?_
    by_contra! hlt
    have hnhds : f ⁻¹' Metric.ball q r ∈ 𝓝[Icc a 1] t₂ :=
      (hf_cont t₂ ht₂.1) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hlt))
    obtain ⟨δ, hδ, hball_nhds⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let t' : ℝ := max a (t₂ - δ / 2)
    have ht'_lt_t₂ : t' < t₂ := max_lt ha_lt_t₂ (by linarith)
    have ht'_Icc : t' ∈ Icc a 1 := ⟨le_max_left _ _, ht'_lt_t₂.le.trans ht₂.1.2⟩
    have ht'_ball : t' ∈ Metric.ball t₂ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt_t₂)]
      linarith [le_max_right a (t₂ - δ / 2)]
    have hft' : f t' ∈ Metric.closedBall q r :=
      Metric.ball_subset_closedBall (hball_nhds ⟨ht'_ball, ht'_Icc⟩)
    exact notMem_of_lt_firstEnterTime ht'_lt_t₂ ⟨ht'_Icc, hft'⟩
  have ht₂_lt1 : t₂ < 1 := lt_of_le_of_ne ht₂.1.2 fun h1 ↦ by
    have h1' : dist (f 1) q = r := h1 ▸ hdist_eq
    linarith [Metric.mem_ball.mp hf1]
  refine ⟨⟨ha_lt_t₂, ht₂_lt1⟩, hdist_eq, fun t ht hmem ↦ ?_⟩
  exact notMem_of_lt_firstEnterTime ht.2 ⟨⟨ht.1, ht.2.le.trans ht₂.1.2⟩, hmem⟩

/-! ### Uniform $\delta$-Ball Cover and PL Arc Extraction -/

private lemma exists_plArc_in_deltaNeighborhood {g : ℝ → Plane} {δ : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 1)) (hδ : 0 < δ) (hg_ne : g 0 ≠ g 1) :
    ∃ h : ℝ → Plane, IsPLArc h 0 1 ∧ h 0 = g 0 ∧ h 1 = g 1 ∧
      ∀ w ∈ intervalImage h 0 1, ∃ y ∈ intervalImage g 0 1, dist w y < δ := by
  have huc : UniformContinuousOn g (Icc 0 1) :=
    uniformContinuousOn_Icc_of_continuousOn hg_cont
  obtain ⟨η, hη, huc_spec⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hη
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N₀)
  have hstep_lt : 1 / (N : ℝ) < η := by simpa [N] using hN₀
  let a : Fin (N + 1) → ℝ := fun l ↦ (l : ℝ) / (N : ℝ)
  have ha_mem : ∀ l : Fin (N + 1), a l ∈ Icc (0 : ℝ) 1 := fun l ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ l.isLt
  have ha0 : a 0 = 0 := by simp [a]
  have haLast : a (Fin.last N) = 1 := by
    simp [a, hN_pos.ne']
  let X : Fin (N + 1) → Set Plane := fun l ↦ Metric.ball (g (a l)) δ
  have hadj : ∀ k : Fin N, (intersectionGraph X).Adj k.castSucc k.succ := by
    intro k
    refine ⟨Fin.ne_of_lt k.castSucc_lt_succ, g (a k.castSucc),
      Metric.mem_ball_self hδ, ?_⟩
    rw [Metric.mem_ball]
    refine huc_spec (a k.castSucc) (ha_mem k.castSucc) (a k.succ) (ha_mem k.succ) ?_
    have hdiff : a k.succ - a k.castSucc = 1 / (N : ℝ) := by
      dsimp [a]
      push_cast
      ring
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by rw [hdiff]; exact one_div_pos.mpr hN_pos),
      hdiff]
    exact hstep_lt
  have hreach0 : ∀ l : Fin (N + 1), (intersectionGraph X).Reachable 0 l := by
    intro l
    induction l using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ k ih => exact ih.trans (hadj k).reachable
  have hG_conn : (intersectionGraph X).Connected :=
    ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  let U : Set Plane := ⋃ l : Fin (N + 1), X l
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hU_conn : IsConnected U :=
    isConnected_iUnion_of_connected_intersectionGraph X
      (fun _ ↦ isConnected_ball_plane _ hδ) hG_conn
  have hg0_U : g 0 ∈ U :=
    mem_iUnion.mpr ⟨0, by rw [← ha0]; exact Metric.mem_ball_self hδ⟩
  have hg1_U : g 1 ∈ U :=
    mem_iUnion.mpr ⟨Fin.last N, by rw [← haLast]; exact Metric.mem_ball_self hδ⟩
  obtain ⟨h, hh, hJoin⟩ := exists_plArc_joinsIn_of_isOpen_isConnected hU_open hU_conn
    hg0_U hg1_U hg_ne
  refine ⟨h, hh, hJoin.2.1, hJoin.2.2.1, fun w hw ↦ ?_⟩
  have hwU : w ∈ U := hJoin.2.2.2 hw
  rw [mem_iUnion] at hwU
  obtain ⟨l, hwl⟩ := hwU
  exact ⟨g (a l), ⟨a l, ha_mem l, rfl⟩, Metric.mem_ball.mp hwl⟩

/-! ### Radial-Segment Splicing Lemma -/

private lemma exists_spliced_plArc {u v α β : Plane} {Bu Bv : Set Plane} {h : ℝ → Plane}
    (hBu_sub : segment ℝ u α ⊆ Bu) (hBv_sub : segment ℝ v β ⊆ Bv)
    (hdisj_B : Disjoint Bu Bv) (huα : u ≠ α) (hvβ : v ≠ β)
    (hh : IsPLArc h 0 1) (hh0 : h 0 = α) (hh1 : h 1 = β)
    (hu_not : u ∉ intervalImage h 0 1) (hv_not : v ∉ intervalImage h 0 1) :
    ∃ p : ℝ → Plane, IsPLArc p 0 1 ∧ p 0 = u ∧ p 1 = v ∧
      openImage p 0 1 ⊆
        (segment ℝ u α \ {u}) ∪ intervalImage h 0 1 ∪ (segment ℝ v β \ {v}) := by
  let H : Set Plane := intervalImage h 0 1
  have hH_cl : IsClosed H := (isCompact_intervalImage hh.2.continuousOn).isClosed
  let s₁ : ℝ → Plane := segArc u α
  have hs₁ : IsPLArc s₁ 0 1 := isPLArc_lineMap huα
  have hne₁ : (intervalImage s₁ 0 1 ∩ H).Nonempty :=
    ⟨α, ⟨1, right_mem_Icc.mpr zero_le_one, segArc_one u α⟩,
      ⟨0, left_mem_Icc.mpr zero_le_one, hh0⟩⟩
  let τ₁ : ℝ := firstEnterTime s₁ 0 1 H
  have hτ₁ : τ₁ ∈ Icc 0 1 ∩ s₁ ⁻¹' H :=
    firstEnterTime_mem hH_cl hs₁.2.continuousOn hne₁
  have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁.1.1 fun h0 ↦ by
    have hs0 : s₁ τ₁ = u := by rw [← h0]; exact segArc_zero u α
    exact hu_not (hs0 ▸ hτ₁.2)
  let q₁ : Plane := s₁ τ₁
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := hτ₁.2
  have hq₁_seg : q₁ ∈ segment ℝ u α := by
    rw [← intervalImage_segArc_eq_segment]
    exact ⟨τ₁, hτ₁.1, rfl⟩
  have hq₁_Bu : q₁ ∈ Bu := hBu_sub hq₁_seg
  let s₂ : ℝ → Plane := segArc v β
  have hs₂ : IsPLArc s₂ 0 1 := isPLArc_lineMap hvβ
  have hne₂ : (intervalImage s₂ 0 1 ∩ H).Nonempty :=
    ⟨β, ⟨1, right_mem_Icc.mpr zero_le_one, segArc_one v β⟩,
      ⟨1, right_mem_Icc.mpr zero_le_one, hh1⟩⟩
  let τ₂ : ℝ := firstEnterTime s₂ 0 1 H
  have hτ₂ : τ₂ ∈ Icc 0 1 ∩ s₂ ⁻¹' H :=
    firstEnterTime_mem hH_cl hs₂.2.continuousOn hne₂
  have hτ₂_pos : 0 < τ₂ := lt_of_le_of_ne hτ₂.1.1 fun h0 ↦ by
    have hs0 : s₂ τ₂ = v := by rw [← h0]; exact segArc_zero v β
    exact hv_not (hs0 ▸ hτ₂.2)
  let q₂ : Plane := s₂ τ₂
  obtain ⟨t₂, ht₂, ht₂_eq⟩ := hτ₂.2
  have hq₂_seg : q₂ ∈ segment ℝ v β := by
    rw [← intervalImage_segArc_eq_segment]
    exact ⟨τ₂, hτ₂.1, rfl⟩
  have hq₂_Bv : q₂ ∈ Bv := hBv_sub hq₂_seg
  have hq₁₂ : q₁ ≠ q₂ := fun hEq ↦ Set.disjoint_left.mp hdisj_B hq₁_Bu (hEq ▸ hq₂_Bv)
  have ht₁₂ : t₁ ≠ t₂ := fun hEq ↦ hq₁₂ (by dsimp [q₁, q₂]; rw [← ht₁_eq, ← ht₂_eq, hEq])
  let p₁ : ℝ → Plane := reparam s₁ 0 τ₁ 0 1
  have hp₁_sub : IsPLArc s₁ 0 τ₁ := isPLArc_restrict_Icc hs₁ le_rfl hτ₁_pos hτ₁.1.2
  have hp₁ : IsPLArc p₁ 0 1 := ⟨hp₁_sub.1.reparam zero_lt_one, hp₁_sub.2.reparam zero_lt_one⟩
  have hp₁_0 : p₁ 0 = u := by
    change reparam s₁ 0 τ₁ 0 1 0 = u
    rw [reparam_left]
    dsimp [s₁]
    rw [segArc_zero]
  have hp₁_1 : p₁ 1 = q₁ := by
    change reparam s₁ 0 τ₁ 0 1 1 = s₁ τ₁
    rw [reparam_right s₁ 0 τ₁ 0 zero_lt_one]
  have hp₁_img : intervalImage p₁ 0 1 = s₁ '' Icc 0 τ₁ :=
    intervalImage_reparam s₁ hτ₁_pos zero_lt_one
  have hp₁_open : openImage p₁ 0 1 = s₁ '' Ioo 0 τ₁ :=
    openImage_reparam s₁ hτ₁_pos zero_lt_one
  have hp₂_ex : ∃ p₂ : ℝ → Plane, IsPLArc p₂ 0 1 ∧ p₂ 0 = q₁ ∧ p₂ 1 = q₂ ∧
      intervalImage p₂ 0 1 ⊆ H ∧ q₁ ∉ p₂ '' Ioc 0 1 := by
    rcases lt_or_gt_of_ne ht₁₂ with hlt | hgt
    · let p₂ : ℝ → Plane := reparam h t₁ t₂ 0 1
      have hsub : IsPLArc h t₁ t₂ := isPLArc_restrict_Icc hh ht₁.1 hlt ht₂.2
      refine ⟨p₂, ⟨hsub.1.reparam zero_lt_one, hsub.2.reparam zero_lt_one⟩, ?_, ?_, ?_, ?_⟩
      · change reparam h t₁ t₂ 0 1 0 = q₁
        rw [reparam_left, ht₁_eq]
      · change reparam h t₁ t₂ 0 1 1 = q₂
        rw [reparam_right h t₁ t₂ 0 zero_lt_one, ht₂_eq]
      · rw [intervalImage_reparam h hlt zero_lt_one]
        exact image_mono (Icc_subset_Icc ht₁.1 ht₂.2)
      · rintro ⟨x, hx, hEq⟩
        let s : ℝ := (t₂ - t₁) / (1 - 0) * (x - 0) + t₁
        have hs_Ioc : s ∈ Ioc t₁ t₂ := by
          have hmul_pos : 0 < (t₂ - t₁) * x := mul_pos (sub_pos.mpr hlt) hx.1
          have hmul_le : (t₂ - t₁) * x ≤ t₂ - t₁ :=
            mul_le_of_le_one_right (sub_pos.mpr hlt).le hx.2
          refine ⟨?_, ?_⟩
          · dsimp [s]; linarith
          · dsimp [s]; linarith
        have hs_Icc : s ∈ Icc (0 : ℝ) 1 :=
          ⟨ht₁.1.trans hs_Ioc.1.le, hs_Ioc.2.trans ht₂.2⟩
        have hEq' : h s = h t₁ := by
          change reparam h t₁ t₂ 0 1 x = q₁ at hEq
          rw [reparam_apply] at hEq
          exact hEq.trans ht₁_eq.symm
        exact hs_Ioc.1.ne' (hh.2.injOn hs_Icc ht₁ hEq')
    · let q₂₁ : ℝ → Plane := reparam h t₂ t₁ 0 1
      let p₂ : ℝ → Plane := reverseCurve q₂₁ 0 1
      have hsub : IsPLArc h t₂ t₁ := isPLArc_restrict_Icc hh ht₂.1 hgt ht₁.2
      have hq₂₁ : IsPLArc q₂₁ 0 1 := ⟨hsub.1.reparam zero_lt_one, hsub.2.reparam zero_lt_one⟩
      refine ⟨p₂, ⟨hq₂₁.1.reverseCurve, hq₂₁.2.reverseCurve⟩, ?_, ?_, ?_, ?_⟩
      · change reverseCurve q₂₁ 0 1 0 = q₁
        rw [reverseCurve_left]
        change reparam h t₂ t₁ 0 1 1 = q₁
        rw [reparam_right h t₂ t₁ 0 zero_lt_one, ht₁_eq]
      · change reverseCurve q₂₁ 0 1 1 = q₂
        rw [reverseCurve_right]
        change reparam h t₂ t₁ 0 1 0 = q₂
        rw [reparam_left, ht₂_eq]
      · change intervalImage (reverseCurve q₂₁ 0 1) 0 1 ⊆ H
        rw [intervalImage_reverseCurve, intervalImage_reparam h hgt zero_lt_one]
        exact image_mono (Icc_subset_Icc ht₂.1 ht₁.2)
      · rintro ⟨x, hx, hEq⟩
        let s : ℝ := (t₁ - t₂) / (1 - 0) * ((1 - x) - 0) + t₂
        have hs_Ico : s ∈ Ico t₂ t₁ := by
          have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
          have h1x1 : 1 - x < 1 := by linarith [hx.1]
          have hmul_nonneg : 0 ≤ (t₁ - t₂) * (1 - x) := mul_nonneg (sub_pos.mpr hgt).le h1x0
          have hmul_lt : (t₁ - t₂) * (1 - x) < t₁ - t₂ :=
            (mul_lt_iff_lt_one_right (sub_pos.mpr hgt)).mpr h1x1
          refine ⟨?_, ?_⟩
          · dsimp [s]; linarith
          · dsimp [s]; linarith
        have hs_Icc : s ∈ Icc (0 : ℝ) 1 :=
          ⟨ht₂.1.trans hs_Ico.1, hs_Ico.2.le.trans ht₁.2⟩
        have hEq' : h s = h t₁ := by
          change reverseCurve (reparam h t₂ t₁ 0 1) 0 1 x = q₁ at hEq
          rw [reverseCurve_apply, zero_add, reparam_apply] at hEq
          exact hEq.trans ht₁_eq.symm
        exact hs_Ico.2.ne (hh.2.injOn hs_Icc ht₁ hEq')
  obtain ⟨p₂, hp₂, hp₂_0, hp₂_1, hp₂_sub, hq₁_not_p₂⟩ := hp₂_ex
  let p₁₂ : ℝ → Plane := concat p₁ p₂ 0 1
  have hp₁₂_join : p₁ 1 = p₂ 0 := hp₁_1.trans hp₂_0.symm
  have hdisj₁₂ : Disjoint (intervalImage p₁ 0 1) (p₂ '' Ioc 0 1) := by
    rw [hp₁_img, disjoint_left]
    rintro z ⟨s, hs, rfl⟩ hz₂
    have hzH : s₁ s ∈ H := hp₂_sub (image_mono Ioc_subset_Icc_self hz₂)
    have hs_ge : τ₁ ≤ s := firstEnterTime_le ⟨⟨hs.1, hs.2.trans hτ₁.1.2⟩, hzH⟩
    have hs_eq : s = τ₁ := le_antisymm hs.2 hs_ge
    exact hq₁_not_p₂ (by dsimp [q₁]; rwa [← hs_eq])
  have hp₁₂ : IsPLArc p₁₂ 0 1 :=
    ⟨hp₁.1.concat hp₂.1 hp₁₂_join, hp₁.2.concat hp₂.2 hp₁₂_join hdisj₁₂⟩
  have hp₁₂_img : intervalImage p₁₂ 0 1 = intervalImage p₁ 0 1 ∪ intervalImage p₂ 0 1 :=
    intervalImage_concat p₁ p₂ zero_lt_one hp₁₂_join
  let p₃_fwd : ℝ → Plane := reparam s₂ 0 τ₂ 0 1
  have hp₃_fwd_sub : IsPLArc s₂ 0 τ₂ := isPLArc_restrict_Icc hs₂ le_rfl hτ₂_pos hτ₂.1.2
  have hp₃_fwd : IsPLArc p₃_fwd 0 1 :=
    ⟨hp₃_fwd_sub.1.reparam zero_lt_one, hp₃_fwd_sub.2.reparam zero_lt_one⟩
  let p₃ : ℝ → Plane := reverseCurve p₃_fwd 0 1
  have hp₃ : IsPLArc p₃ 0 1 := ⟨hp₃_fwd.1.reverseCurve, hp₃_fwd.2.reverseCurve⟩
  have hp₃_0 : p₃ 0 = q₂ := by
    change reverseCurve (reparam s₂ 0 τ₂ 0 1) 0 1 0 = s₂ τ₂
    rw [reverseCurve_left, reparam_right s₂ 0 τ₂ 0 zero_lt_one]
  have hp₃_1 : p₃ 1 = v := by
    change reverseCurve (reparam s₂ 0 τ₂ 0 1) 0 1 1 = v
    rw [reverseCurve_right, reparam_left]
    dsimp [s₂]
    rw [segArc_zero]
  have hp₃_open : openImage p₃ 0 1 = s₂ '' Ioo 0 τ₂ := by
    change openImage (reverseCurve p₃_fwd 0 1) 0 1 = s₂ '' Ioo 0 τ₂
    rw [openImage_reverseCurve]
    exact openImage_reparam s₂ hτ₂_pos zero_lt_one
  let p : ℝ → Plane := concat p₁₂ p₃ 0 1
  have hp₁₂_1 : p₁₂ 1 = q₂ := by
    change concat p₁ p₂ 0 1 1 = q₂
    rw [concat_right p₁ p₂ zero_lt_one, hp₂_1]
  have hp₂₃_join : p₁₂ 1 = p₃ 0 := hp₁₂_1.trans hp₃_0.symm
  have hdisj₁₂₃ : Disjoint (intervalImage p₁₂ 0 1) (p₃ '' Ioc 0 1) := by
    rw [hp₁₂_img, disjoint_left]
    rintro z hz₁₂ ⟨x, hx, rfl⟩
    let s : ℝ := (τ₂ - 0) / (1 - 0) * ((1 - x) - 0) + 0
    have hs_Ico : s ∈ Ico 0 τ₂ := by
      have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      have h1x1 : 1 - x < 1 := by linarith [hx.1]
      refine ⟨?_, ?_⟩
      · dsimp [s]; nlinarith [hτ₂_pos.le]
      · dsimp [s]; nlinarith [hτ₂_pos]
    have hEq_s : p₃ x = s₂ s := by
      change reverseCurve (reparam s₂ 0 τ₂ 0 1) 0 1 x = s₂ s
      rw [reverseCurve_apply, zero_add, reparam_apply]
    have hz_Bv : p₃ x ∈ Bv := by
      rw [hEq_s]
      refine hBv_sub ?_
      rw [← intervalImage_segArc_eq_segment]
      exact ⟨s, ⟨hs_Ico.1, hs_Ico.2.le.trans hτ₂.1.2⟩, rfl⟩
    have hz_notH : p₃ x ∉ H := by
      rw [hEq_s]
      intro hsH
      exact notMem_of_lt_firstEnterTime hs_Ico.2
        ⟨⟨hs_Ico.1, hs_Ico.2.le.trans hτ₂.1.2⟩, hsH⟩
    rcases hz₁₂ with hz₁ | hz₂
    · rw [hp₁_img] at hz₁
      obtain ⟨t, ht, htz⟩ := hz₁
      have hz_Bu : p₃ x ∈ Bu := by
        rw [← htz]
        refine hBu_sub ?_
        rw [← intervalImage_segArc_eq_segment]
        exact ⟨t, ⟨ht.1, ht.2.trans hτ₁.1.2⟩, rfl⟩
      exact Set.disjoint_left.mp hdisj_B hz_Bu hz_Bv
    · exact hz_notH (hp₂_sub hz₂)
  have hp : IsPLArc p 0 1 :=
    ⟨hp₁₂.1.concat hp₃.1 hp₂₃_join, hp₁₂.2.concat hp₃.2 hp₂₃_join hdisj₁₂₃⟩
  have hp_0 : p 0 = u := by
    change concat p₁₂ p₃ 0 1 0 = u
    rw [concat_left p₁₂ p₃ zero_le_one]
    change concat p₁ p₂ 0 1 0 = u
    rw [concat_left p₁ p₂ zero_le_one, hp₁_0]
  have hp_1 : p 1 = v := by
    change concat p₁₂ p₃ 0 1 1 = v
    rw [concat_right p₁₂ p₃ zero_lt_one, hp₃_1]
  refine ⟨p, hp, hp_0, hp_1, ?_⟩
  have hopen : openImage p 0 1 =
      (openImage p₁ 0 1 ∪ {q₁} ∪ openImage p₂ 0 1) ∪ {q₂} ∪ openImage p₃ 0 1 := by
    change openImage (concat p₁₂ p₃ 0 1) 0 1 = _
    rw [openImage_concat p₁₂ p₃ zero_lt_one, hp₁₂_1]
    change (openImage (concat p₁ p₂ 0 1) 0 1) ∪ {q₂} ∪ _ = _
    rw [openImage_concat p₁ p₂ zero_lt_one, hp₁_1]
  rw [hopen]
  rintro z ((((hz₁ | rfl) | hz₂) | rfl) | hz₃)
  · left; left
    rw [hp₁_open] at hz₁
    obtain ⟨t, ht, rfl⟩ := hz₁
    have ht01 : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hτ₁.1.2⟩
    refine ⟨?_, fun hEq ↦ ht.1.ne' ?_⟩
    · rw [← intervalImage_segArc_eq_segment]
      exact ⟨t, ht01, rfl⟩
    · exact hs₁.2.injOn ht01 (left_mem_Icc.mpr zero_le_one) (hEq.trans (segArc_zero u α).symm)
  · left; right
    exact hτ₁.2
  · left; right
    exact hp₂_sub (openImage_subset_intervalImage p₂ 0 1 hz₂)
  · left; right
    exact hτ₂.2
  · right
    rw [hp₃_open] at hz₃
    obtain ⟨t, ht, rfl⟩ := hz₃
    have ht01 : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le.trans hτ₂.1.2⟩
    refine ⟨?_, fun hEq ↦ ht.1.ne' ?_⟩
    · rw [← intervalImage_segArc_eq_segment]
      exact ⟨t, ht01, rfl⟩
    · exact hs₂.2.injOn ht01 (left_mem_Icc.mpr zero_le_one) (hEq.trans (segArc_zero v β).symm)

/-! ### Assembly of the PL $K_{3,3}$-Configuration (Claim 3) -/

private lemma isPLK33Config_of_fin3 {uVec vVec : Fin 3 → Plane}
    {arcMat : Fin 3 → Fin 3 → ℝ → Plane} {F : Plane → Plane → ℝ → Plane}
    (hu_inj : Function.Injective uVec) (hv_inj : Function.Injective vVec)
    (huv_disj : ∀ i j, uVec i ≠ vVec j)
    (hF : ∀ i j, F (uVec i) (vVec j) = arcMat i j)
    (harcs : ∀ i j, IsPLArc (arcMat i j) 0 1 ∧ arcMat i j 0 = uVec i ∧ arcMat i j 1 = vVec j)
    (hdisj_uv : ∀ i j k,
      uVec k ∉ openImage (arcMat i j) 0 1 ∧ vVec k ∉ openImage (arcMat i j) 0 1)
    (hdisj_pair : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (openImage (arcMat i j) 0 1) (openImage (arcMat i' j') 0 1)) :
    IsPLK33Config (range uVec) (range vVec) F 0 1 := by
  refine ⟨⟨zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
  · rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
  · rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
    exact huv_disj i j hEq.symm
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hF i j]
    exact ⟨(harcs i j).1.2, (harcs i j).2⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hF i j, disjoint_left]
    rintro z hz (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact (hdisj_uv i j k).1 hz
    · exact (hdisj_uv i j k).2 hz
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨i', rfl⟩ _ ⟨j', rfl⟩ hne
    rw [hF i j, hF i' j']
    exact hdisj_pair i j i' j' fun h ↦ hne (by cases h; rfl)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hF i j]
    exact (harcs i j).1.1

/-- From any $K_{3,3}$-configuration $(U, V, f)$ on $[a, b]$, Thomassen's Claim 3 reduction
constructs a piecewise-linear $K_{3,3}$-configuration with the same vertex sets $(U, V)$ on
$[0, 1]$. -/
theorem exists_plK33Config_unitInterval_of_isK33Config {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (h : IsK33Config U V f a b) :
    ∃ F' : Plane → Plane → ℝ → Plane, IsPLK33Config U V F' 0 1 := by
  classical
  rcases h with ⟨hab, hU_card, hV_card, hUV_disj, hf_arcs, hf_uv, hf_pair⟩
  obtain ⟨uVec, hu_inj, hu_range⟩ := exists_fin3_of_ncard_eq_three hU_card
  obtain ⟨vVec, hv_inj, hv_range⟩ := exists_fin3_of_ncard_eq_three hV_card
  have hu_mem : ∀ i : Fin 3, uVec i ∈ U := fun i ↦ hu_range ▸ mem_range_self i
  have hv_mem : ∀ j : Fin 3, vVec j ∈ V := fun j ↦ hv_range ▸ mem_range_self j
  have huv_disj : ∀ i j : Fin 3, uVec i ≠ vVec j := fun i j hEq ↦
    Set.disjoint_left.mp hUV_disj (hu_mem i) (hEq ▸ hv_mem j)
  let allPts : Fin 3 ⊕ Fin 3 → Plane := Sum.elim uVec vVec
  have hall_inj : Function.Injective allPts := by
    rintro (i₁ | j₁) (i₂ | j₂) hEq
    · exact congrArg Sum.inl (hu_inj hEq)
    · exact absurd hEq (huv_disj i₁ j₂)
    · exact absurd hEq.symm (huv_disj i₂ j₁)
    · exact congrArg Sum.inr (hv_inj hEq)
  have hall_mem : ∀ l : Fin 3 ⊕ Fin 3, allPts l ∈ U ∪ V := by
    rintro (i | j)
    · exact Or.inl (hu_mem i)
    · exact Or.inr (hv_mem j)
  -- Step 1: Reparametrize each arc onto `[0, 1]`.
  let f01 : Fin 3 → Fin 3 → ℝ → Plane := fun i j ↦ reparam (f (uVec i) (vVec j)) a b 0 1
  have hf01_arc : ∀ i j, IsArc (f01 i j) 0 1 := fun i j ↦
    (hf_arcs (uVec i) (hu_mem i) (vVec j) (hv_mem j)).1.reparam zero_lt_one
  have hf01_0 : ∀ i j, f01 i j 0 = uVec i := fun i j ↦
    (reparam_left _ a b 0 1).trans (hf_arcs (uVec i) (hu_mem i) (vVec j) (hv_mem j)).2.1
  have hf01_1 : ∀ i j, f01 i j 1 = vVec j := fun i j ↦
    (reparam_right _ a b 0 zero_lt_one).trans
      (hf_arcs (uVec i) (hu_mem i) (vVec j) (hv_mem j)).2.2
  have hf01_open : ∀ i j, openImage (f01 i j) 0 1 = openImage (f (uVec i) (vVec j)) a b :=
    fun i j ↦ openImage_reparam _ hab zero_lt_one
  have hf01_uv : ∀ i j, Disjoint (openImage (f01 i j) 0 1) (U ∪ V) := fun i j ↦ by
    rw [hf01_open]
    exact hf_uv (uVec i) (hu_mem i) (vVec j) (hv_mem j)
  have hf01_pair : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (openImage (f01 i j) 0 1) (openImage (f01 i' j') 0 1) := by
    intro i j i' j' hne
    rw [hf01_open, hf01_open]
    refine hf_pair (uVec i) (hu_mem i) (vVec j) (hv_mem j)
      (uVec i') (hu_mem i') (vVec j') (hv_mem j') fun hEq ↦ hne ?_
    have hi : uVec i = uVec i' := congrArg Prod.fst hEq
    have hj : vVec j = vVec j' := congrArg Prod.snd hEq
    exact Prod.ext (hu_inj hi) (hv_inj hj)
  have hnot_noninc : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3),
      l ≠ Sum.inl i → l ≠ Sum.inr j → allPts l ∉ intervalImage (f01 i j) 0 1 := by
    intro i j l hli hlj ⟨t, ht, hEq⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hf01_0] at hEq
      exact hli (hall_inj hEq.symm)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [hf01_1] at hEq
        exact hlj (hall_inj hEq.symm)
      · exact Set.disjoint_left.mp (hf01_uv i j) ⟨t, ⟨ht0, ht1⟩, hEq⟩ (hall_mem l)
  -- Step 2: Choose `r > 0` isolating the six vertices in disjoint closed balls.
  let PairIdx := {p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) // p.1 ≠ p.2}
  let NonIncIdx :=
    {q : (Fin 3 × Fin 3) × (Fin 3 ⊕ Fin 3) // q.2 ≠ Sum.inl q.1.1 ∧ q.2 ≠ Sum.inr q.1.2}
  let RBound : PairIdx ⊕ NonIncIdx → ℝ := Sum.elim
    (fun p ↦ dist (allPts p.1.1) (allPts p.1.2) / 2)
    (fun q ↦ setDist {allPts q.1.2} (intervalImage (f01 q.1.1.1 q.1.1.2) 0 1))
  have hRBound_pos : ∀ x, 0 < RBound x := by
    rintro (⟨⟨l₁, l₂⟩, hne⟩ | ⟨⟨⟨i, j⟩, l⟩, hli, hlj⟩)
    · exact half_pos (dist_pos.mpr (hall_inj.ne hne))
    · refine pos_setDist_of_isCompact_isCompact isCompact_singleton
        (isCompact_intervalImage (hf01_arc i j).continuousOn) (singleton_nonempty _)
        ⟨uVec i, 0, left_mem_Icc.mpr zero_le_one, hf01_0 i j⟩ ?_
      rw [disjoint_singleton_left]
      exact hnot_noninc i j l hli hlj
  obtain ⟨r, hr, hr_lt⟩ := exists_pos_lt_forall RBound hRBound_pos
  have hr_pair : ∀ l₁ l₂ : Fin 3 ⊕ Fin 3, l₁ ≠ l₂ →
      2 * r < dist (allPts l₁) (allPts l₂) := fun l₁ l₂ hne ↦ by
    have hlt := hr_lt (Sum.inl ⟨(l₁, l₂), hne⟩)
    dsimp [RBound] at hlt
    linarith
  have hr_noninc : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3),
      l ≠ Sum.inl i → l ≠ Sum.inr j →
      r < setDist {allPts l} (intervalImage (f01 i j) 0 1) := fun i j l hli hlj ↦
    hr_lt (Sum.inr ⟨((i, j), l), hli, hlj⟩)
  let B : Fin 3 ⊕ Fin 3 → Set Plane := fun l ↦ Metric.closedBall (allPts l) r
  have hB_disj : ∀ l₁ l₂ : Fin 3 ⊕ Fin 3, l₁ ≠ l₂ → Disjoint (B l₁) (B l₂) := by
    intro l₁ l₂ hne
    rw [disjoint_left]
    intro z hz₁ hz₂
    have h1 : dist (allPts l₁) z ≤ r := Metric.mem_closedBall'.mp hz₁
    have h2 : dist z (allPts l₂) ≤ r := Metric.mem_closedBall.mp hz₂
    linarith [dist_triangle (allPts l₁) z (allPts l₂), hr_pair l₁ l₂ hne]
  have hB_noninc : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3),
      l ≠ Sum.inl i → l ≠ Sum.inr j → Disjoint (B l) (intervalImage (f01 i j) 0 1) := by
    intro i j l hli hlj
    rw [disjoint_left]
    intro z hzB hzf
    have hle1 : setDist {allPts l} (intervalImage (f01 i j) 0 1) ≤ dist (allPts l) z :=
      setDist_le_dist (mem_singleton _) hzf
    have hle2 : dist (allPts l) z ≤ r := Metric.mem_closedBall'.mp hzB
    linarith [hr_noninc i j l hli hlj]
  -- Step 3: Trim each arc `f01 i j` to `g i j` from `∂B_i` to `∂B_j`.
  let tExit : Fin 3 → Fin 3 → ℝ := fun i j ↦ lastExitTime (f01 i j) 0 1 (B (Sum.inl i))
  have htExit_spec : ∀ i j,
      tExit i j ∈ Ioo (0 : ℝ) 1 ∧ dist (f01 i j (tExit i j)) (uVec i) = r ∧
        ∀ t ∈ Ioc (tExit i j) 1, f01 i j t ∉ B (Sum.inl i) := by
    intro i j
    have hf0_ball : f01 i j 0 ∈ Metric.ball (uVec i) r := by
      rw [hf01_0]
      exact Metric.mem_ball_self hr
    have hf1_not : f01 i j 1 ∉ Metric.closedBall (uVec i) r := by
      rw [hf01_1]
      intro hmem
      exact Set.disjoint_left.mp (hB_disj (Sum.inl i) (Sum.inr j) (by simp))
        hmem (Metric.mem_closedBall_self hr.le)
    exact lastExitTime_closedBall_sphere (hf01_arc i j).continuousOn hf0_ball hf1_not
  let tEnter : Fin 3 → Fin 3 → ℝ := fun i j ↦
    firstEnterTime (f01 i j) (tExit i j) 1 (B (Sum.inr j))
  have htEnter_spec : ∀ i j,
      tEnter i j ∈ Ioo (tExit i j) 1 ∧ dist (f01 i j (tEnter i j)) (vVec j) = r ∧
        ∀ t ∈ Ico (tExit i j) (tEnter i j), f01 i j t ∉ B (Sum.inr j) := by
    intro i j
    have hxt1 : tExit i j < 1 := (htExit_spec i j).1.2
    have hnot : f01 i j (tExit i j) ∉ Metric.closedBall (vVec j) r := by
      have hmem_Bi : f01 i j (tExit i j) ∈ B (Sum.inl i) := by
        change dist (f01 i j (tExit i j)) (uVec i) ≤ r
        exact (htExit_spec i j).2.1.le
      exact Set.disjoint_left.mp (hB_disj (Sum.inl i) (Sum.inr j) (by simp)) hmem_Bi
    have hf1_ball : f01 i j 1 ∈ Metric.ball (vVec j) r := by
      rw [hf01_1]
      exact Metric.mem_ball_self hr
    exact firstEnterTime_closedBall_sphere hxt1
      ((hf01_arc i j).continuousOn.mono (Icc_subset_Icc_left (htExit_spec i j).1.1.le))
      hnot hf1_ball
  let α : Fin 3 → Fin 3 → Plane := fun i j ↦ f01 i j (tExit i j)
  let β : Fin 3 → Fin 3 → Plane := fun i j ↦ f01 i j (tEnter i j)
  let g : Fin 3 → Fin 3 → ℝ → Plane := fun i j ↦ reparam (f01 i j) (tExit i j) (tEnter i j) 0 1
  have hα_dist : ∀ i j, dist (α i j) (uVec i) = r := fun i j ↦ (htExit_spec i j).2.1
  have hβ_dist : ∀ i j, dist (β i j) (vVec j) = r := fun i j ↦ (htEnter_spec i j).2.1
  have hg_arc : ∀ i j, IsArc (g i j) 0 1 := fun i j ↦
    (isArc_restrict_Icc (hf01_arc i j) (htExit_spec i j).1.1.le
      (htEnter_spec i j).1.1 (htEnter_spec i j).1.2.le).reparam zero_lt_one
  have hg_0 : ∀ i j, g i j 0 = α i j := fun i j ↦ reparam_left _ _ _ 0 1
  have hg_1 : ∀ i j, g i j 1 = β i j := fun i j ↦
    reparam_right _ _ _ 0 zero_lt_one
  have hg_img : ∀ i j, intervalImage (g i j) 0 1 = f01 i j '' Icc (tExit i j) (tEnter i j) :=
    fun i j ↦ intervalImage_reparam _ (htEnter_spec i j).1.1 zero_lt_one
  have hg_open : ∀ i j, openImage (g i j) 0 1 = f01 i j '' Ioo (tExit i j) (tEnter i j) :=
    fun i j ↦ openImage_reparam _ (htEnter_spec i j).1.1 zero_lt_one
  have hg_sub_open : ∀ i j, intervalImage (g i j) 0 1 ⊆ openImage (f01 i j) 0 1 := by
    intro i j
    rw [hg_img, openImage_def]
    exact image_mono (Icc_subset_Ioo (htExit_spec i j).1.1 (htEnter_spec i j).1.2)
  have hg_sub_img : ∀ i j, intervalImage (g i j) 0 1 ⊆ intervalImage (f01 i j) 0 1 := fun i j ↦
    (hg_sub_open i j).trans (openImage_subset_intervalImage _ 0 1)
  have hg_pair_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (intervalImage (g i j) 0 1) (intervalImage (g i' j') 0 1) := fun i j i' j' hne ↦
    (hf01_pair i j i' j' hne).mono (hg_sub_open i j) (hg_sub_open i' j')
  have hα_ne : ∀ i j i' j', (i, j) ≠ (i', j') → α i j ≠ α i' j' := by
    intro i j i' j' hne hEq
    have h1 : α i j ∈ intervalImage (g i j) 0 1 := by
      rw [← hg_0]
      exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have h2 : α i' j' ∈ intervalImage (g i' j') 0 1 := by
      rw [← hg_0]
      exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    exact Set.disjoint_left.mp (hg_pair_disj i j i' j' hne) h1 (hEq ▸ h2)
  have hβ_ne : ∀ i j i' j', (i, j) ≠ (i', j') → β i j ≠ β i' j' := by
    intro i j i' j' hne hEq
    have h1 : β i j ∈ intervalImage (g i j) 0 1 := by
      rw [← hg_1]
      exact ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    have h2 : β i' j' ∈ intervalImage (g i' j') 0 1 := by
      rw [← hg_1]
      exact ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    exact Set.disjoint_left.mp (hg_pair_disj i j i' j' hne) h1 (hEq ▸ h2)
  have hg_open_notB : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3),
      Disjoint (openImage (g i j) 0 1) (B l) := by
    intro i j l
    rw [hg_open, disjoint_left]
    rintro z ⟨t, ht, rfl⟩ hzB
    by_cases hli : l = Sum.inl i
    · subst hli
      exact (htExit_spec i j).2.2 t ⟨ht.1, ht.2.le.trans (htEnter_spec i j).1.2.le⟩ hzB
    · by_cases hlj : l = Sum.inr j
      · subst hlj
        exact (htEnter_spec i j).2.2 t ⟨ht.1.le, ht.2⟩ hzB
      · exact Set.disjoint_left.mp (hB_noninc i j l hli hlj) hzB
          ⟨t, ⟨(htExit_spec i j).1.1.le.trans ht.1.le,
            ht.2.le.trans (htEnter_spec i j).1.2.le⟩, rfl⟩
  have hg_dist_ge : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3)
      (y : Plane), y ∈ intervalImage (g i j) 0 1 → r ≤ dist (allPts l) y := by
    intro i j l y hy
    by_cases hli : l = Sum.inl i
    · subst hli
      rw [hg_img] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact (hα_dist i j).symm.le.trans (dist_comm _ _).le
      · have hnot : f01 i j t ∉ B (Sum.inl i) :=
          (htExit_spec i j).2.2 t ⟨ht0, ht.2.trans (htEnter_spec i j).1.2.le⟩
        rw [Metric.mem_closedBall, not_le, dist_comm] at hnot
        exact hnot.le
    · by_cases hlj : l = Sum.inr j
      · subst hlj
        rw [hg_img] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · exact (hβ_dist i j).symm.le.trans (dist_comm _ _).le
        · have hnot : f01 i j t ∉ B (Sum.inr j) :=
            (htEnter_spec i j).2.2 t ⟨ht.1, ht1⟩
          rw [Metric.mem_closedBall, not_le, dist_comm] at hnot
          exact hnot.le
      · have hyf : y ∈ intervalImage (f01 i j) 0 1 := hg_sub_img i j hy
        exact (hr_noninc i j l hli hlj).le.trans (setDist_le_dist (mem_singleton _) hyf)
  have hseg1_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (uVec i) (α i j)) (intervalImage (g i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro z hz_seg hz_g
    have hz_Bi : z ∈ B (Sum.inl i) :=
      (convex_closedBall (uVec i) r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hα_dist i j).le) hz_seg
    by_cases hii : i = i'
    · subst hii
      have hz_ne_open : z ∉ openImage (g i j') 0 1 := fun hmem ↦
        Set.disjoint_left.mp (hg_open_notB i j' (Sum.inl i)) hmem hz_Bi
      have hz_ne_β : z ≠ β i j' := fun hEq ↦
        Set.disjoint_left.mp (hB_disj (Sum.inl i) (Sum.inr j') (by simp)) hz_Bi
          (hEq ▸ Metric.mem_closedBall.mpr (hβ_dist i j').le)
      have hz_eq_α : z = α i j' := by
        rw [hg_img] at hz_g
        obtain ⟨t, ht, rfl⟩ := hz_g
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rfl
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · exact absurd rfl hz_ne_β
          · exact absurd (by rw [hg_open]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩) hz_ne_open
      have hdist_r : dist z (uVec i) = r := hz_eq_α ▸ hα_dist i j'
      have hz_α : z = α i j := eq_right_of_mem_segment_dist_eq hr (hα_dist i j) hz_seg hdist_r
      exact hα_ne i j i j' hne (hz_α.symm.trans hz_eq_α)
    · exact Set.disjoint_left.mp (hB_noninc i' j' (Sum.inl i) (by simp [hii]) (by simp))
        hz_Bi (hg_sub_img i' j' hz_g)
  have hseg2_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (vVec j) (β i j)) (intervalImage (g i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro z hz_seg hz_g
    have hz_Bj : z ∈ B (Sum.inr j) :=
      (convex_closedBall (vVec j) r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hβ_dist i j).le) hz_seg
    by_cases hjj : j = j'
    · subst hjj
      have hz_ne_open : z ∉ openImage (g i' j) 0 1 := fun hmem ↦
        Set.disjoint_left.mp (hg_open_notB i' j (Sum.inr j)) hmem hz_Bj
      have hz_ne_α : z ≠ α i' j := fun hEq ↦
        Set.disjoint_left.mp (hB_disj (Sum.inr j) (Sum.inl i') (by simp)) hz_Bj
          (hEq ▸ Metric.mem_closedBall.mpr (hα_dist i' j).le)
      have hz_eq_β : z = β i' j := by
        rw [hg_img] at hz_g
        obtain ⟨t, ht, rfl⟩ := hz_g
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rfl
        · rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · exact absurd rfl hz_ne_α
          · exact absurd (by rw [hg_open]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩) hz_ne_open
      have hdist_r : dist z (vVec j) = r := hz_eq_β ▸ hβ_dist i' j
      have hz_β : z = β i j := eq_right_of_mem_segment_dist_eq hr (hβ_dist i j) hz_seg hdist_r
      exact hβ_ne i j i' j hne (hz_β.symm.trans hz_eq_β)
    · exact Set.disjoint_left.mp (hB_noninc i' j' (Sum.inr j) (by simp) (by simp [hjj]))
        hz_Bj (hg_sub_img i' j' hz_g)
  -- Step 4: Choose `δ > 0` separating all neighborhoods from other arcs and radial segments.
  let EdgePair := {p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) // p.1 ≠ p.2}
  let DBound : Unit ⊕ EdgePair ⊕ EdgePair ⊕ EdgePair → ℝ :=
    Sum.elim (fun _ ↦ r / 2)
      (Sum.elim
        (fun p ↦ setDist (intervalImage (g p.1.1.1 p.1.1.2) 0 1)
          (intervalImage (g p.1.2.1 p.1.2.2) 0 1) / 2)
        (Sum.elim
          (fun p ↦ setDist (segment ℝ (uVec p.1.1.1) (α p.1.1.1 p.1.1.2))
            (intervalImage (g p.1.2.1 p.1.2.2) 0 1))
          (fun p ↦ setDist (segment ℝ (vVec p.1.1.2) (β p.1.1.1 p.1.1.2))
            (intervalImage (g p.1.2.1 p.1.2.2) 0 1))))
  have hg_ne_set : ∀ i j, (intervalImage (g i j) 0 1).Nonempty := fun i j ↦
    ⟨α i j, 0, left_mem_Icc.mpr zero_le_one, hg_0 i j⟩
  have hDBound_pos : ∀ x, 0 < DBound x := by
    rintro (_ | ⟨⟨⟨⟨i, j⟩, ⟨i', j'⟩⟩, hne⟩⟩ |
      ⟨⟨⟨⟨i, j⟩, ⟨i', j'⟩⟩, hne⟩⟩ | ⟨⟨⟨⟨i, j⟩, ⟨i', j'⟩⟩, hne⟩⟩)
    · exact half_pos hr
    · exact half_pos (pos_setDist_of_isCompact_isCompact
        (isCompact_intervalImage (hg_arc i j).continuousOn)
        (isCompact_intervalImage (hg_arc i' j').continuousOn)
        (hg_ne_set i j) (hg_ne_set i' j') (hg_pair_disj i j i' j' hne))
    · exact pos_setDist_of_isCompact_isCompact
        (isCompact_segment_plane (uVec i) (α i j))
        (isCompact_intervalImage (hg_arc i' j').continuousOn)
        ⟨uVec i, left_mem_segment ℝ _ _⟩ (hg_ne_set i' j') (hseg1_disj i j i' j' hne)
    · exact pos_setDist_of_isCompact_isCompact
        (isCompact_segment_plane (vVec j) (β i j))
        (isCompact_intervalImage (hg_arc i' j').continuousOn)
        ⟨vVec j, left_mem_segment ℝ _ _⟩ (hg_ne_set i' j') (hseg2_disj i j i' j' hne)
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_pos_lt_forall DBound hDBound_pos
  have hδ_r : δ < r := by
    have hlt := hδ_lt (Sum.inl ())
    dsimp [DBound] at hlt
    linarith
  have hδ_pair : ∀ i j i' j', (i, j) ≠ (i', j') →
      2 * δ < setDist (intervalImage (g i j) 0 1) (intervalImage (g i' j') 0 1) := by
    intro i j i' j' hne
    have hlt := hδ_lt (Sum.inr (Sum.inl ⟨((i, j), (i', j')), hne⟩))
    dsimp [DBound] at hlt
    linarith
  have hδ_seg1 : ∀ i j i' j', (i, j) ≠ (i', j') →
      δ < setDist (segment ℝ (uVec i) (α i j)) (intervalImage (g i' j') 0 1) :=
    fun i j i' j' hne ↦ hδ_lt (Sum.inr (Sum.inr (Sum.inl ⟨((i, j), (i', j')), hne⟩)))
  have hδ_seg2 : ∀ i j i' j', (i, j) ≠ (i', j') →
      δ < setDist (segment ℝ (vVec j) (β i j)) (intervalImage (g i' j') 0 1) :=
    fun i j i' j' hne ↦ hδ_lt (Sum.inr (Sum.inr (Sum.inr ⟨((i, j), (i', j')), hne⟩)))
  -- Step 5 & 6: Construct PL arcs `h i j` inside δ-neighborhoods of `g i j`.
  have hh_ex : ∀ i j : Fin 3, ∃ h : ℝ → Plane, IsPLArc h 0 1 ∧
      h 0 = α i j ∧ h 1 = β i j ∧
      ∀ w ∈ intervalImage h 0 1, ∃ y ∈ intervalImage (g i j) 0 1, dist w y < δ := by
    intro i j
    have hg_ne01 : g i j 0 ≠ g i j 1 := by
      rw [hg_0, hg_1]
      intro hEq
      exact Set.disjoint_left.mp (hB_disj (Sum.inl i) (Sum.inr j) (by simp))
        (Metric.mem_closedBall.mpr (hα_dist i j).le)
        (hEq ▸ Metric.mem_closedBall.mpr (hβ_dist i j).le)
    obtain ⟨h, hh, hh0, hh1, hdelta⟩ :=
      exists_plArc_in_deltaNeighborhood (hg_arc i j).continuousOn hδ hg_ne01
    exact ⟨h, hh, hh0.trans (hg_0 i j), hh1.trans (hg_1 i j), hdelta⟩
  choose h hh_arc hh0 hh1 hh_delta using hh_ex
  have hpts_not_H : ∀ (i j : Fin 3) (l : Fin 3 ⊕ Fin 3),
      allPts l ∉ intervalImage (h i j) 0 1 := by
    intro i j l hlH
    obtain ⟨y, hyG, hdist⟩ := hh_delta i j (allPts l) hlH
    linarith [hg_dist_ge i j l y hyG, hδ_r]
  -- Step 7: Splice radial segments with sub-PL-arcs of `h i j`.
  have hp_ex : ∀ i j : Fin 3, ∃ p : ℝ → Plane, IsPLArc p 0 1 ∧
      p 0 = uVec i ∧ p 1 = vVec j ∧
      openImage p 0 1 ⊆
        (segment ℝ (uVec i) (α i j) \ {uVec i}) ∪ intervalImage (h i j) 0 1 ∪
          (segment ℝ (vVec j) (β i j) \ {vVec j}) := by
    intro i j
    have hBu_sub : segment ℝ (uVec i) (α i j) ⊆ B (Sum.inl i) :=
      (convex_closedBall (uVec i) r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hα_dist i j).le)
    have hBv_sub : segment ℝ (vVec j) (β i j) ⊆ B (Sum.inr j) :=
      (convex_closedBall (vVec j) r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hβ_dist i j).le)
    have huα : uVec i ≠ α i j := fun hEq ↦ by
      have h0 : dist (α i j) (uVec i) = 0 := by rw [← hEq, dist_self]
      linarith [hα_dist i j]
    have hvβ : vVec j ≠ β i j := fun hEq ↦ by
      have h0 : dist (β i j) (vVec j) = 0 := by rw [← hEq, dist_self]
      linarith [hβ_dist i j]
    exact exists_spliced_plArc hBu_sub hBv_sub (hB_disj (Sum.inl i) (Sum.inr j) (by simp))
      huα hvβ (hh_arc i j) (hh0 i j) (hh1 i j)
      (hpts_not_H i j (Sum.inl i)) (hpts_not_H i j (Sum.inr j))
  choose arcMat harc_pl harc0 harc1 harc_sub using hp_ex
  let F' : Plane → Plane → ℝ → Plane := fun u v ↦
    if hex : ∃ i j : Fin 3, u = uVec i ∧ v = vVec j then
      arcMat (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
    else fun _ ↦ 0
  have hF' : ∀ i j : Fin 3, F' (uVec i) (vVec j) = arcMat i j := by
    intro i j
    have hex : ∃ i' j' : Fin 3, uVec i = uVec i' ∧ vVec j = vVec j' := ⟨i, j, rfl, rfl⟩
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hi : Classical.choose hex = i := (hu_inj hspec.1).symm
    have hj : Classical.choose (Classical.choose_spec hex) = j := (hv_inj hspec.2).symm
    dsimp [F']
    exact (dite_eq_left hex).trans (congrArg₂ arcMat hi hj)
  have hH_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (intervalImage (h i j) 0 1) (intervalImage (h i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨y₁, hy₁, hd₁⟩ := hh_delta i j w hw₁
    obtain ⟨y₂, hy₂, hd₂⟩ := hh_delta i' j' w hw₂
    have h12 : setDist (intervalImage (g i j) 0 1) (intervalImage (g i' j') 0 1) ≤ dist y₁ y₂ :=
      setDist_le_dist hy₁ hy₂
    linarith [dist_triangle_left y₁ y₂ w, hδ_pair i j i' j' hne]
  have hR1_H_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (uVec i) (α i j)) (intervalImage (h i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro z hz_seg hz_H
    obtain ⟨y, hyG, hdist⟩ := hh_delta i' j' z hz_H
    linarith [setDist_le_dist hz_seg hyG, hδ_seg1 i j i' j' hne]
  have hR2_H_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (vVec j) (β i j)) (intervalImage (h i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro z hz_seg hz_H
    obtain ⟨y, hyG, hdist⟩ := hh_delta i' j' z hz_H
    linarith [setDist_le_dist hz_seg hyG, hδ_seg2 i j i' j' hne]
  have hR1_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (uVec i) (α i j) \ {uVec i})
        (segment ℝ (uVec i') (α i' j') \ {uVec i'}) := by
    intro i j i' j' hne
    by_cases hii : i = i'
    · subst hii
      exact disjoint_segment_sdiff_left hr (hα_dist i j) (hα_dist i j') (hα_ne i j i j' hne)
    · refine (hB_disj (Sum.inl i) (Sum.inl i') (by simp [hii])).mono ?_ ?_
      · exact sdiff_subset.trans ((convex_closedBall (uVec i) r).segment_subset
          (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hα_dist i j).le))
      · exact sdiff_subset.trans ((convex_closedBall (uVec i') r).segment_subset
          (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hα_dist i' j').le))
  have hR2_disj : ∀ i j i' j', (i, j) ≠ (i', j') →
      Disjoint (segment ℝ (vVec j) (β i j) \ {vVec j})
        (segment ℝ (vVec j') (β i' j') \ {vVec j'}) := by
    intro i j i' j' hne
    by_cases hjj : j = j'
    · subst hjj
      exact disjoint_segment_sdiff_left hr (hβ_dist i j) (hβ_dist i' j) (hβ_ne i j i' j hne)
    · refine (hB_disj (Sum.inr j) (Sum.inr j') (by simp [hjj])).mono ?_ ?_
      · exact sdiff_subset.trans ((convex_closedBall (vVec j) r).segment_subset
          (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hβ_dist i j).le))
      · exact sdiff_subset.trans ((convex_closedBall (vVec j') r).segment_subset
          (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hβ_dist i' j').le))
  have hR1_R2_disj : ∀ i j i' j',
      Disjoint (segment ℝ (uVec i) (α i j) \ {uVec i})
        (segment ℝ (vVec j') (β i' j') \ {vVec j'}) := by
    intro i j i' j'
    refine (hB_disj (Sum.inl i) (Sum.inr j') (by simp)).mono ?_ ?_
    · exact sdiff_subset.trans ((convex_closedBall (uVec i) r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hα_dist i j).le))
    · exact sdiff_subset.trans ((convex_closedBall (vVec j') r).segment_subset
        (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall.mpr (hβ_dist i' j').le))
  have hnot_in_piece : ∀ i j (l : Fin 3 ⊕ Fin 3),
      allPts l ∉ (segment ℝ (uVec i) (α i j) \ {uVec i}) ∪ intervalImage (h i j) 0 1 ∪
        (segment ℝ (vVec j) (β i j) \ {vVec j}) := by
    intro i j l
    rintro ((⟨hzR1, hzne⟩ | hzH) | ⟨hzR2, hzne⟩)
    · by_cases hli : l = Sum.inl i
      · subst hli; exact hzne rfl
      · exact Set.disjoint_left.mp (hB_disj l (Sum.inl i) hli)
          (Metric.mem_closedBall_self hr.le)
          ((convex_closedBall (uVec i) r).segment_subset
            (Metric.mem_closedBall_self hr.le)
            (Metric.mem_closedBall.mpr (hα_dist i j).le) hzR1)
    · exact hpts_not_H i j l hzH
    · by_cases hlj : l = Sum.inr j
      · subst hlj; exact hzne rfl
      · exact Set.disjoint_left.mp (hB_disj l (Sum.inr j) hlj)
          (Metric.mem_closedBall_self hr.le)
          ((convex_closedBall (vVec j) r).segment_subset
            (Metric.mem_closedBall_self hr.le)
            (Metric.mem_closedBall.mpr (hβ_dist i j).le) hzR2)
  have hdisj_uv : ∀ i j k : Fin 3,
      uVec k ∉ openImage (arcMat i j) 0 1 ∧ vVec k ∉ openImage (arcMat i j) 0 1 := fun i j k ↦
    ⟨fun hk ↦ hnot_in_piece i j (Sum.inl k) (harc_sub i j hk),
     fun hk ↦ hnot_in_piece i j (Sum.inr k) (harc_sub i j hk)⟩
  have hdisj_pair : ∀ i j i' j' : Fin 3, (i, j) ≠ (i', j') →
      Disjoint (openImage (arcMat i j) 0 1) (openImage (arcMat i' j') 0 1) := by
    intro i j i' j' hne
    rw [disjoint_left]
    intro z hz₁ hz₂
    rcases harc_sub i j hz₁ with (h1 | h1) | h1 <;>
      rcases harc_sub i' j' hz₂ with (h2 | h2) | h2
    · exact Set.disjoint_left.mp (hR1_disj i j i' j' hne) h1 h2
    · exact Set.disjoint_left.mp (hR1_H_disj i j i' j' hne) h1.1 h2
    · exact Set.disjoint_left.mp (hR1_R2_disj i j i' j') h1 h2
    · exact Set.disjoint_left.mp (hR1_H_disj i' j' i j hne.symm) h2.1 h1
    · exact Set.disjoint_left.mp (hH_disj i j i' j' hne) h1 h2
    · exact Set.disjoint_left.mp (hR2_H_disj i' j' i j hne.symm) h2.1 h1
    · exact Set.disjoint_left.mp (hR1_R2_disj i' j' i j) h2 h1
    · exact Set.disjoint_left.mp (hR2_H_disj i j i' j' hne) h1.1 h2
    · exact Set.disjoint_left.mp (hR2_disj i j i' j' hne) h1 h2
  refine ⟨F', ?_⟩
  rw [← hu_range, ← hv_range]
  exact isPLK33Config_of_fin3 hu_inj hv_inj huv_disj hF'
    (fun i j ↦ ⟨harc_pl i j, harc0 i j, harc1 i j⟩) hdisj_uv hdisj_pair

/-- From any $K_{3,3}$-configuration $(U, V, f)$ on $[a, b]$, Thomassen's Claim 3 reduction
constructs a piecewise-linear $K_{3,3}$-configuration with the same vertex sets $(U, V)$ and
parameter interval $[a, b]$. -/
theorem exists_plK33Config_of_isK33Config {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (h : IsK33Config U V f a b) :
    ∃ F' : Plane → Plane → ℝ → Plane, IsPLK33Config U V F' a b := by
  have hab : a < b := h.1
  obtain ⟨F₀, hK₀, hPL₀⟩ := exists_plK33Config_unitInterval_of_isK33Config h
  rcases hK₀ with ⟨_, hU_card, hV_card, hUV_disj, hF₀_arcs, hF₀_uv, hF₀_pair⟩
  refine ⟨fun u v ↦ reparam (F₀ u v) 0 1 a b,
    ⟨hab, hU_card, hV_card, hUV_disj, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu v hv
    obtain ⟨harc, h0, h1⟩ := hF₀_arcs u hu v hv
    exact ⟨harc.reparam hab,
      (reparam_left (F₀ u v) 0 1 a b).trans h0,
      (reparam_right (F₀ u v) 0 1 a hab).trans h1⟩
  · intro u hu v hv
    rw [openImage_reparam (F₀ u v) zero_lt_one hab]
    exact hF₀_uv u hu v hv
  · intro u hu v hv u' hu' v' hv' hne
    rw [openImage_reparam (F₀ u v) zero_lt_one hab,
      openImage_reparam (F₀ u' v') zero_lt_one hab]
    exact hF₀_pair u hu v hv u' hu' v' hv' hne
  · intro u hu v hv
    exact (hPL₀ u hu v hv).reparam hab

/-- **$K_{3,3}$-configurations do not exist** (Claim 3): no arbitrary topological
$K_{3,3}$-configuration exists in `Plane`. -/
theorem not_isK33Config {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ} :
    ¬ IsK33Config U V f a b := fun h ↦ by
  obtain ⟨F', hPL⟩ := exists_plK33Config_of_isK33Config h
  exact not_isPLK33Config hPL

/-- Elementary non-planarity of $K_{3,3}$ deduced directly from `not_isK33Config`. -/
theorem not_isTopologicallyPlanar_completeBipartiteGraph_fin3_elementary :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsTopologicallyPlanar := by
  classical
  intro hP
  obtain ⟨ν, γ, hD⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp hP
  let uVec : Fin 3 → Plane := fun i ↦ planeHomeoComplex.symm (ν (.inl i))
  let vVec : Fin 3 → Plane := fun j ↦ planeHomeoComplex.symm (ν (.inr j))
  have hu_inj : Function.Injective uVec := fun i₁ i₂ hEq ↦
    Sum.inl.inj (hD.injective_vertex (planeHomeoComplex.symm.injective hEq))
  have hv_inj : Function.Injective vVec := fun j₁ j₂ hEq ↦
    Sum.inr.inj (hD.injective_vertex (planeHomeoComplex.symm.injective hEq))
  have huv_disj : ∀ i j : Fin 3, uVec i ≠ vVec j := fun i j hEq ↦ by
    have h := hD.injective_vertex (planeHomeoComplex.symm.injective hEq)
    cases h
  let hadj : ∀ i j : Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) :=
    fun _ _ ↦ by simp
  let arcMat : Fin 3 → Fin 3 → ℝ → Plane := fun i j t ↦
    planeHomeoComplex.symm (γ (hadj i j) (Set.projIcc (0 : ℝ) 1 zero_le_one t))
  let f : Plane → Plane → ℝ → Plane := fun u v ↦
    if hex : ∃ i j : Fin 3, u = uVec i ∧ v = vVec j then
      arcMat (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
    else fun _ ↦ 0
  have hf : ∀ i j : Fin 3, f (uVec i) (vVec j) = arcMat i j := by
    intro i j
    have hex : ∃ i' j' : Fin 3, uVec i = uVec i' ∧ vVec j = vVec j' := ⟨i, j, rfl, rfl⟩
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hi : Classical.choose hex = i := (hu_inj hspec.1).symm
    have hj : Classical.choose (Classical.choose_spec hex) = j := (hv_inj hspec.2).symm
    dsimp [f]
    exact (dite_eq_left hex).trans (congrArg₂ arcMat hi hj)
  have hopen_mem : ∀ (i j : Fin 3) (z : Plane),
      z ∈ openImage (arcMat i j) 0 1 ↔
        planeHomeoComplex z ∈ γ (hadj i j) '' Ioo (0 : unitInterval) 1 := by
    intro i j z
    simp only [mem_openImage_iff, mem_image, arcMat]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      refine ⟨⟨t, ht_icc⟩, ⟨ht.1, ht.2⟩, ?_⟩
      rw [Set.projIcc_of_mem zero_le_one ht_icc, Homeomorph.apply_symm_apply]
    · rintro ⟨s, hs, hEq⟩
      refine ⟨(s : ℝ), ⟨hs.1, hs.2⟩, ?_⟩
      have hs_eq : Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s :=
        Set.projIcc_of_mem zero_le_one s.2
      rw [hs_eq, hEq, Homeomorph.symm_apply_apply]
  have hconfig : IsK33Config (range uVec) (range vVec) f 0 1 := by
    refine ⟨zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.ncard_range_of_injective hu_inj, Nat.card_fin]
    · rw [Set.ncard_range_of_injective hv_inj, Nat.card_fin]
    · rw [disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
      exact huv_disj i j hEq.symm
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [hf i j]
      refine ⟨⟨zero_lt_one, ?_, ?_⟩, ?_, ?_⟩
      · exact (planeHomeoComplex.symm.continuous.comp
          ((γ (hadj i j)).continuous.comp continuous_projIcc)).continuousOn
      · intro t₁ ht₁ t₂ ht₂ hEq
        have hγ_eq := (hD.injective_arc (hadj i j)) (planeHomeoComplex.symm.injective hEq)
        have hv_eq := congrArg Subtype.val hγ_eq
        simpa [Set.projIcc_of_mem zero_le_one ht₁, Set.projIcc_of_mem zero_le_one ht₂] using hv_eq
      · simp [arcMat, uVec]
      · simp [arcMat, vVec]
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [hf i j, disjoint_left]
      rintro z hz (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · have hz' := (hopen_mem i j (uVec k)).mp hz
        simp only [uVec, Homeomorph.apply_symm_apply] at hz'
        exact hD.vertex_notMem_image_Ioo (hadj i j) (.inl k) hz'
      · have hz' := (hopen_mem i j (vVec k)).mp hz
        simp only [vVec, Homeomorph.apply_symm_apply] at hz'
        exact hD.vertex_notMem_image_Ioo (hadj i j) (.inr k) hz'
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨i', rfl⟩ _ ⟨j', rfl⟩ hne
      rw [hf i j, hf i' j', disjoint_left]
      intro z hz₁ hz₂
      have hne_pair : (i, j) ≠ (i', j') := fun h ↦ hne (by cases h; rfl)
      have hne_edge : s(Sum.inl i, Sum.inr j) ≠ s(Sum.inl i', Sum.inr j') := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact hne_pair (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
        · cases h1
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo (hadj i j) (hadj i' j') hne_edge)
        ((hopen_mem i j z).mp hz₁) ((hopen_mem i' j' z).mp hz₂)
  exact not_isK33Config hconfig

end Papers.arxiv_2604_04296
