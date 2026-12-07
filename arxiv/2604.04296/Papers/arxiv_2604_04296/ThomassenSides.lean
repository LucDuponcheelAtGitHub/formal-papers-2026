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

public import Papers.arxiv_2604_04296.Basic
public import Papers.arxiv_2604_04296.ThomassenCollar
public import Papers.arxiv_2604_04296.ThomassenCorners
public import Papers.arxiv_2604_04296.ThomassenPL

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Papers.arxiv_2604_04296.Auxiliary

/-!
# Connectedness, Disjointness, Intermediate Jordan Theorem, and Local-Side Transfer

Completion of the elementary proof of Claim 1 and the local-side orientation transfer lemmas for
Claim 2 in Martin Klazar's *"Thomassen's proof and Filippov's proof of the Weak Jordan Theorem"*
(`arXiv:2604.04296v4`, Section 2, lines 623–721), under standard Lean axioms:

- Connectedness and nonemptiness of `LeftRegion` and `RightRegion` via the miter-offset collar
  `exists_miter_collar_left`.
- Disjointness `disjoint_leftRegion_rightRegion` via `not_isConnected_compl_plCircuit`, yielding
  the elementary Intermediate Jordan Theorem `intermediate_jt_pl_circuit_elementary` and
  `intermediate_jt_pl_circuit`.
- Local-side transfer lemmas relating initial and terminal one-sided velocities of a PL curve
  meeting a PL circuit to membership of its open interior in `LeftRegion` or `RightRegion`.

## Main declarations

- `Papers.arxiv_2604_04296.isConnected_leftRegion`,
  `Papers.arxiv_2604_04296.isConnected_rightRegion`
- `Papers.arxiv_2604_04296.nonempty_leftRegion`,
  `Papers.arxiv_2604_04296.nonempty_rightRegion`
- `Papers.arxiv_2604_04296.disjoint_leftRegion_rightRegion`
- `Papers.arxiv_2604_04296.intermediate_jt_pl_circuit_elementary`,
  `Papers.arxiv_2604_04296.intermediate_jt_pl_circuit`
- `Papers.arxiv_2604_04296.openImage_subset_leftRegion_of_isLeftVel`,
  `Papers.arxiv_2604_04296.openImage_subset_rightRegion_of_isLeftVel`,
  `Papers.arxiv_2604_04296.openImage_subset_leftRegion_of_isRightVel`,
  `Papers.arxiv_2604_04296.openImage_subset_rightRegion_of_isRightVel`
- `Papers.arxiv_2604_04296.onLeftAtVertex_of_openImage_subset_leftRegion`,
  `Papers.arxiv_2604_04296.onRightAtVertex_of_openImage_subset_rightRegion`,
  `Papers.arxiv_2604_04296.onLeftAtVertex_of_openImage_subset_leftRegion_end`,
  `Papers.arxiv_2604_04296.onRightAtVertex_of_openImage_subset_rightRegion_end`,
  `Papers.arxiv_2604_04296.openImage_subset_left_or_rightRegion`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, lines 623–721):
  Claim 1 ($D = L(f) \cup R(f)$ connectedness and disjointness via the collar $C(\delta)$) and
  local-side transfer at corners for Claim 2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Set

/-! ### Connectedness, Nonemptiness, and Elementary Intermediate Jordan Theorem -/

private lemma isConnected_segment_plane (x y : Plane) :
    IsConnected (segment ℝ x y) :=
  (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩

private lemma isPLMap_restrict_right {g : ℝ → Plane} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hg : IsPLMap g 0 1) : IsPLMap g s 1 := by
  obtain ⟨_, m, q_sub, hq_sub, hseg_sub_g⟩ := hg
  obtain ⟨i₀, hi₀, -⟩ := hq_sub.isIntervalSubdivision.existsUnique_mem_Ico ⟨hs.1.le, hs.2⟩
  let d_rem : ℕ := m - i₀.1
  let q' : Fin (d_rem + 2) → ℝ := fun idx ↦
    if h : (idx : ℕ) = 0 then s else q_sub ⟨i₀.1 + (idx : ℕ), by omega⟩
  have hq' : Order.IsStrictIntervalSubdivision q' s 1 := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun j₁ j₂ hj ↦ ?_, ?_, ?_⟩
    · dsimp [q']
      split_ifs with h1 h2
      · omega
      · exact hi₀.2.trans_le (hq_sub.strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
      · omega
      · exact hq_sub.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · simp [q']
    · have hlast_idx : (⟨i₀.1 + (d_rem + 1), by omega⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := by ext; simp [d_rem]; omega
      dsimp [q']; rw [hlast_idx]; exact hq_sub.isIntervalSubdivision.apply_last
  refine ⟨hs.2, d_rem, q', hq', fun j ↦ ?_⟩
  let j' : Fin (m + 1) := ⟨i₀.1 + j.1, by omega⟩
  obtain ⟨u₀, v₀, hv₀, hft₀⟩ := hseg_sub_g j'
  refine ⟨u₀, v₀, hv₀, fun x hx ↦ hft₀ x ⟨?_, ?_⟩⟩
  · by_cases hj0 : (j : ℕ) = 0
    · have hj_z : j = 0 := Fin.ext hj0
      have hq0 : q' j.castSucc = s := by simp [q', hj_z]
      have hj' : j' = i₀ := by ext; simp [j', hj0]
      rw [hj']; exact hi₀.1.trans (hq0 ▸ hx.1)
    · have hqcs : q' j.castSucc = q_sub j'.castSucc := by
        dsimp [q']; split
        · contradiction
        · exact congrArg q_sub (Fin.ext (by simp [j']))
      linarith [hx.1]
  · have hqsc : q' j.succ = q_sub j'.succ := by
      dsimp [q']; exact congrArg q_sub (Fin.ext (by simp [j']; omega))
    linarith [hx.2]

private lemma openImage_left_witness_subset_leftRegion {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hg : IsPLMap g 0 1) (hg1 : g 1 = f t)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsLeftVel g 0 1 v_g)
    (hL : OnLeftAtVertex v_in v_out (-v_g)) :
    openImage g 0 1 ⊆ LeftRegion f a b := by
  rintro q ⟨s, hs, rfl⟩
  let g' : ℝ → Plane := reparam g s 1 0 1
  have hg'_open : openImage g' 0 1 ⊆ (intervalImage f a b)ᶜ := by
    rw [openImage_reparam g hs.2 zero_lt_one]
    exact (image_mono (Ioo_subset_Ioo_left hs.1.le)).trans hopen
  have hvel_s : IsLeftVel g s 1 v_g := by
    rw [isLeftVel_def] at hvel ⊢
    obtain ⟨hv, ε, hε, _, hgv⟩ := hvel
    exact ⟨hv, min ε (1 - s), lt_min hε (sub_pos.mpr hs.2),
      by linarith [min_le_right ε (1 - s)],
      fun x hx ↦ hgv x ⟨by linarith [hx.1, min_le_left ε (1 - s)], hx.2⟩⟩
  have h1s : 0 < (1 - s) / (1 - 0) :=
    div_pos (sub_pos.mpr hs.2) (sub_pos.mpr zero_lt_one)
  rw [leftRegion_def]
  refine ⟨hopen ⟨s, hs, rfl⟩, g', t, v_in, v_out, ((1 - s) / (1 - 0)) • v_g,
    (isPLMap_restrict_right hs hg).reparam zero_lt_one, by simp [g'],
    by change reparam g s 1 0 1 1 = f t; rw [reparam_right g s 1 0 zero_lt_one, hg1],
    hg'_open, hdir, IsLeftVel.reparam hs.2 zero_lt_one hvel_s, ?_⟩
  rw [← smul_neg]
  have hres := (onLeftAtVertex_smul_iff zero_lt_one zero_lt_one h1s).mpr hL
  rw [one_smul, one_smul] at hres
  exact hres

/-- `LeftRegion f a b` is connected for every PL circuit `f`. -/
theorem isConnected_leftRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    IsConnected (LeftRegion f a b) := by
  obtain ⟨k, p, hp⟩ := hf.1.exists_isPLSubdiv
  obtain ⟨δ₀, c_off, hδ₀, haffine0, hseg_sub, hinter⟩ := exists_miter_collar_left hf k p hp
  have hcol_conn : ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      IsConnected (⋃ j : Fin (k + 1),
        segment ℝ (c_off δ j) (c_off δ (subdiv_nextIdx j))) := by
    intro δ _
    let X : Fin (k + 1) → Set Plane := fun j ↦
      segment ℝ (c_off δ j) (c_off δ (subdiv_nextIdx j))
    refine isConnected_iUnion_of_connected_intersectionGraph X
      (fun j ↦ isConnected_segment_plane _ _) ⟨fun u v ↦ ?_⟩
    suffices h0 : ∀ w : Fin (k + 1), (intersectionGraph X).Reachable 0 w from
      (h0 u).symm.trans (h0 v)
    intro w
    induction hw : (w : ℕ) using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · exact (Fin.ext hw : w = 0).symm ▸
          (SimpleGraph.Reachable.refl 0 : (intersectionGraph X).Reachable 0 0)
      · have hw_lt : n < k + 1 := hw ▸ w.isLt
        let w_prev : Fin (k + 1) := ⟨n - 1, by omega⟩
        have hnext : subdiv_nextIdx w_prev = w := by
          ext; rw [val_subdiv_nextIdx]; dsimp [w_prev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hadj : (intersectionGraph X).Adj w_prev w :=
          (intersectionGraph_adj X).mpr
            ⟨fun h ↦ by have h1 := congrArg Fin.val h; dsimp [w_prev] at h1; omega,
              c_off δ w, hnext ▸ right_mem_segment _ _ _, left_mem_segment _ _ _⟩
        exact (ih (n - 1) (by omega) w_prev rfl).trans hadj.reachable
  have hc0_mem : c_off δ₀ 0 ∈ LeftRegion f a b :=
    hseg_sub δ₀ ⟨hδ₀, le_rfl⟩ 0 (left_mem_segment _ _ _)
  have hbridge : ∀ δ₁ ∈ Ioc (0 : ℝ) δ₀,
      segment ℝ (c_off δ₁ 0) (c_off δ₀ 0) ⊆ LeftRegion f a b := by
    intro δ₁ hδ₁ q hq
    rw [segment_eq_image] at hq; obtain ⟨s, hs, rfl⟩ := hq
    set δ' : ℝ := (1 - s) * δ₁ + s * δ₀
    have hδ' : δ' ∈ Ioc (0 : ℝ) δ₀ := by
      refine ⟨?_, by nlinarith [hδ₁.2, hs.1, hs.2]⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · dsimp [δ']; linarith [hδ₁.1]
      · nlinarith [sub_nonneg.mpr hs.2, hδ₁.1, mul_pos hs0 hδ₀]
    have hq_eq : (1 - s) • c_off δ₁ 0 + s • c_off δ₀ 0 = c_off δ' 0 := by
      rw [haffine0 δ₁, haffine0 δ₀, haffine0 δ']; module
    change (1 - s) • c_off δ₁ 0 + s • c_off δ₀ 0 ∈ LeftRegion f a b
    rw [hq_eq]
    exact hseg_sub δ' hδ' 0 (left_mem_segment _ _ _)
  have hreach_c0 : ∀ d ∈ LeftRegion f a b,
      ∃ C_d : Set Plane,
        IsConnected C_d ∧ d ∈ C_d ∧ c_off δ₀ 0 ∈ C_d ∧ C_d ⊆ LeftRegion f a b := by
    intro d hd_mem
    have hd := hd_mem
    rw [leftRegion_def] at hd
    obtain ⟨_, g, t, v_in, v_out, v_g, hg, hg0, hg1, hopen, hdir, hvel, hL⟩ := hd
    obtain ⟨δ₁, hδ₁, hinter_d⟩ :=
      hinter δ₀ ⟨hδ₀, le_rfl⟩ g t v_in v_out v_g hg hg1 hopen hdir hvel hL
    obtain ⟨j₀, q₀, hq₀1, hq₀2⟩ := hinter_d δ₁ ⟨hδ₁.1, le_rfl⟩
    let S₁ : Set Plane := {d} ∪ openImage g 0 1
    let S₂ : Set Plane :=
      ⋃ j : Fin (k + 1), segment ℝ (c_off δ₁ j) (c_off δ₁ (subdiv_nextIdx j))
    let S₃ : Set Plane := segment ℝ (c_off δ₁ 0) (c_off δ₀ 0)
    have hS₁_conn : IsConnected S₁ := by
      have himg_eq : S₁ = g '' Ico (0 : ℝ) 1 := by
        ext x; simp only [S₁, openImage_def, mem_union, mem_singleton_iff, mem_image, mem_Ico]
        constructor
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, hg0⟩
          · exact ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
        · rintro ⟨s, hs, rfl⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · exact Or.inl hg0
          · exact Or.inr ⟨s, ⟨hs0, hs.2⟩, rfl⟩
      rw [himg_eq]
      exact (isConnected_Ico zero_lt_one).image g (hg.continuousOn.mono Ico_subset_Icc_self)
    have h12 : (S₁ ∩ S₂).Nonempty := ⟨q₀, Or.inr hq₀1, mem_iUnion.mpr ⟨j₀, hq₀2⟩⟩
    have h12_3 : ((S₁ ∪ S₂) ∩ S₃).Nonempty :=
      ⟨c_off δ₁ 0, Or.inr (mem_iUnion.mpr ⟨0, left_mem_segment _ _ _⟩), left_mem_segment _ _ _⟩
    refine ⟨(S₁ ∪ S₂) ∪ S₃, (hS₁_conn.union h12 (hcol_conn δ₁ hδ₁)).union h12_3
        (isConnected_segment_plane _ _),
      Or.inl (Or.inl (Or.inl rfl)), Or.inr (right_mem_segment _ _ _),
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hd_mem)
        (openImage_left_witness_subset_leftRegion hg hg1 hopen hdir hvel hL))
        (iUnion_subset fun j ↦ hseg_sub δ₁ hδ₁ j)) (hbridge δ₁ hδ₁)⟩
  choose C_of hC_conn hC_mem hC_c0 hC_sub using
    fun (v : {d : Plane // d ∈ LeftRegion f a b}) ↦ hreach_c0 v.1 v.2
  have : Nonempty {d : Plane // d ∈ LeftRegion f a b} := ⟨⟨c_off δ₀ 0, hc0_mem⟩⟩
  rw [← Subset.antisymm (iUnion_subset fun v ↦ hC_sub v)
    fun d hd ↦ mem_iUnion.mpr ⟨⟨d, hd⟩, hC_mem ⟨d, hd⟩⟩]
  refine isConnected_iUnion_of_connected_intersectionGraph C_of hC_conn ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | huv
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable ⟨huv, c_off δ₀ 0, hC_c0 u, hC_c0 v⟩

/-- `RightRegion f a b` is connected for every PL circuit `f`. -/
theorem isConnected_rightRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    IsConnected (RightRegion f a b) := by
  rw [rightRegion_eq_leftRegion_reverseCurve hf.2.isClosedCurve]
  exact isConnected_leftRegion ⟨hf.1.reverseCurve, hf.2.reverseCurve⟩

/-- `LeftRegion f a b` is nonempty for every PL circuit `f`. -/
theorem nonempty_leftRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    (LeftRegion f a b).Nonempty :=
  (isConnected_leftRegion hf).nonempty

/-- `RightRegion f a b` is nonempty for every PL circuit `f`. -/
theorem nonempty_rightRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    (RightRegion f a b).Nonempty :=
  (isConnected_rightRegion hf).nonempty

/-- `LeftRegion f a b` and `RightRegion f a b` are disjoint for every PL circuit `f`, proved
elementarily by contradiction with `not_isConnected_compl_plCircuit`. -/
theorem disjoint_leftRegion_rightRegion {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    Disjoint (LeftRegion f a b) (RightRegion f a b) := by
  rw [disjoint_left]
  intro c hcL hcR
  have hconn : IsConnected (intervalImage f a b)ᶜ := by
    rw [← leftRegion_union_rightRegion hf]
    exact (isConnected_leftRegion hf).union ⟨c, hcL, hcR⟩ (isConnected_rightRegion hf)
  exact not_isConnected_compl_plCircuit hf hconn

/-- **Elementary Intermediate Jordan Theorem for PL circuits**: the complement of the trace of any
PL circuit `f` on `[a, b]` decomposes into the two nonempty, open, connected, disjoint regions
`LeftRegion f a b` and `RightRegion f a b`. -/
theorem intermediate_jt_pl_circuit_elementary {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    IsOpen (LeftRegion f a b) ∧ IsOpen (RightRegion f a b) ∧
      (LeftRegion f a b).Nonempty ∧ (RightRegion f a b).Nonempty ∧
      IsConnected (LeftRegion f a b) ∧ IsConnected (RightRegion f a b) ∧
      Disjoint (LeftRegion f a b) (RightRegion f a b) ∧
      LeftRegion f a b ∪ RightRegion f a b = (intervalImage f a b)ᶜ :=
  ⟨isOpen_leftRegion hf, isOpen_rightRegion hf, nonempty_leftRegion hf, nonempty_rightRegion hf,
    isConnected_leftRegion hf, isConnected_rightRegion hf, disjoint_leftRegion_rightRegion hf,
    leftRegion_union_rightRegion hf⟩

/-- **Intermediate Jordan Theorem for PL circuits**: the complement of the trace of any PL circuit
`f` on `[a, b]` splits into two nonempty, open, connected, disjoint regions whose union is
`(intervalImage f a b)ᶜ`. -/
theorem intermediate_jt_pl_circuit {f : ℝ → Plane} {a b : ℝ} (hf : IsPLCircuit f a b) :
    ∃ A B : Set Plane, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ A ∪ B = (intervalImage f a b)ᶜ :=
  ⟨LeftRegion f a b, RightRegion f a b, intermediate_jt_pl_circuit_elementary hf⟩

/-! ### Local-Side Transfer Lemmas for PL Arcs Meeting a PL Circuit -/

private lemma openImage_subset_left_or_right_of_disj {f g : ℝ → Plane} {a b c d : ℝ}
    (hf : IsPLCircuit f a b) (hcd : c < d) (hg_cont : ContinuousOn g (Icc c d))
    (hdisj : openImage g c d ⊆ (intervalImage f a b)ᶜ) :
    openImage g c d ⊆ LeftRegion f a b ∨ openImage g c d ⊆ RightRegion f a b := by
  have hconn : IsPreconnected (openImage g c d) :=
    ((isConnected_Ioo hcd).image g (hg_cont.mono Ioo_subset_Icc_self)).isPreconnected
  have hcov : openImage g c d ⊆ LeftRegion f a b ∪ RightRegion f a b := by
    rw [leftRegion_union_rightRegion hf]; exact hdisj
  by_cases hL : (openImage g c d ∩ LeftRegion f a b).Nonempty
  · refine Or.inl fun z hz ↦ ?_
    rcases hcov hz with hzL | hzR
    · exact hzL
    · exfalso
      have hR : (openImage g c d ∩ RightRegion f a b).Nonempty := ⟨z, hz, hzR⟩
      obtain ⟨w, _, hwL, hwR⟩ := hconn (LeftRegion f a b) (RightRegion f a b)
        (isOpen_leftRegion hf) (isOpen_rightRegion hf) hcov hL hR
      exact Set.disjoint_left.mp (disjoint_leftRegion_rightRegion hf) hwL hwR
  · refine Or.inr fun z hz ↦ ?_
    rcases hcov hz with hzL | hzR
    · exact absurd ⟨z, hz, hzL⟩ hL
    · exact hzR

/-- If `g` is a PL map on `[0, 1]` approaching `f t` from the left at `g 1` with `openImage g 0 1`
disjoint from `f[[a, b]]`, then `openImage g 0 1 ⊆ LeftRegion f a b`. -/
theorem openImage_subset_leftRegion_of_isLeftVel {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hg : IsPLMap g 0 1) (hg1 : g 1 = f t)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsLeftVel g 0 1 v_g)
    (hL : OnLeftAtVertex v_in v_out (-v_g)) :
    openImage g 0 1 ⊆ LeftRegion f a b :=
  openImage_left_witness_subset_leftRegion hg hg1 hopen hdir hvel hL

/-- Symmetric statement at `g 1` for `RightRegion f a b`. -/
theorem openImage_subset_rightRegion_of_isLeftVel {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg1 : g 1 = f t)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsLeftVel g 0 1 v_g)
    (hR : OnRightAtVertex v_in v_out (-v_g)) :
    openImage g 0 1 ⊆ RightRegion f a b := by
  obtain ⟨t', _, hft', hdir'⟩ := hdir.of_reverseCurve hf.2.isClosedCurve
  rw [rightRegion_eq_leftRegion_reverseCurve hf.2.isClosedCurve]
  exact openImage_subset_leftRegion_of_isLeftVel hg (hg1.trans hft'.symm)
    (by rwa [intervalImage_reverseCurve]) hdir' hvel
    ((onLeftAtVertex_reverse_iff v_in v_out (-v_g)).mpr hR)

/-- If `g` is a PL map on `[0, 1]` leaving `f t` at `g 0` into the left side (`OnLeftAtVertex`)
with `openImage g 0 1 ⊆ (intervalImage f a b)ᶜ`, then `openImage g 0 1 ⊆ LeftRegion f a b`. -/
theorem openImage_subset_leftRegion_of_isRightVel {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hg : IsPLMap g 0 1) (hg0 : g 0 = f t)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsRightVel g 1 0 v_g)
    (hL : OnLeftAtVertex v_in v_out v_g) :
    openImage g 0 1 ⊆ LeftRegion f a b := by
  have hg' : IsPLMap (reverseCurve g 0 1) 0 1 := hg.reverseCurve
  have hg1' : reverseCurve g 0 1 1 = f t := by simp [hg0]
  have hopen' : openImage (reverseCurve g 0 1) 0 1 ⊆ (intervalImage f a b)ᶜ := by
    rwa [openImage_reverseCurve]
  have hvel' : IsLeftVel (reverseCurve g 0 1) 0 1 (-v_g) := by
    simpa using hvel.of_reverseCurve (a := 0)
  have hsub := openImage_subset_leftRegion_of_isLeftVel hg' hg1' hopen' hdir hvel'
    (by simpa using hL)
  rwa [openImage_reverseCurve] at hsub

/-- Symmetric statement at `g 0` for `RightRegion f a b`. -/
theorem openImage_subset_rightRegion_of_isRightVel {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg0 : g 0 = f t)
    (hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsRightVel g 1 0 v_g)
    (hR : OnRightAtVertex v_in v_out v_g) :
    openImage g 0 1 ⊆ RightRegion f a b := by
  obtain ⟨t', _, hft', hdir'⟩ := hdir.of_reverseCurve hf.2.isClosedCurve
  rw [rightRegion_eq_leftRegion_reverseCurve hf.2.isClosedCurve]
  exact openImage_subset_leftRegion_of_isRightVel hg (hg0.trans hft'.symm)
    (by rwa [intervalImage_reverseCurve]) hdir' hvel
    ((onLeftAtVertex_reverse_iff v_in v_out v_g).mpr hR)

/-- Converse at `g 0`: if `openImage g 0 1 ⊆ LeftRegion f a b`, then the initial velocity `v_g`
at `g 0 = f t` satisfies `OnLeftAtVertex v_in v_out v_g`. -/
theorem onLeftAtVertex_of_openImage_subset_leftRegion {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg0 : g 0 = f t)
    (hopenL : openImage g 0 1 ⊆ LeftRegion f a b)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsRightVel g 1 0 v_g) :
    OnLeftAtVertex v_in v_out v_g := by
  have hopen : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ :=
    hopenL.trans (leftRegion_subset_compl f a b)
  have hg' : IsPLMap (reverseCurve g 0 1) 0 1 := hg.reverseCurve
  have hg1' : reverseCurve g 0 1 1 = f t := by simp [hg0]
  have hopen' : openImage (reverseCurve g 0 1) 0 1 ⊆ (intervalImage f a b)ᶜ := by
    rwa [openImage_reverseCurve]
  have hvel' : IsLeftVel (reverseCurve g 0 1) 0 1 (-v_g) := by
    simpa using hvel.of_reverseCurve (a := 0)
  have hvg_ne : v_g ≠ 0 := by rw [isRightVel_def] at hvel; exact hvel.1
  obtain ⟨hnot_in, hnot_out⟩ :=
    not_exists_ray_of_openImage_disj hf.2.isClosedCurve hdir hopen' hg1' hvel'
  have hvg_eq : -(-v_g) = v_g := neg_neg v_g
  rw [hvg_eq] at hnot_in hnot_out
  rcases onLeftAtVertex_or_onRightAtVertex hdir.v_in_ne_zero hdir.v_out_ne_zero hvg_ne
      (hdir.no_backtrack hf.2) hnot_in hnot_out with hL | hR
  · exact hL
  · exfalso
    have hsubR := openImage_subset_rightRegion_of_isRightVel hf hg hg0 hopen hdir hvel hR
    have hpt : g (1 / 2) ∈ openImage g 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    exact Set.disjoint_left.mp (disjoint_leftRegion_rightRegion hf) (hopenL hpt) (hsubR hpt)

/-- Converse at `g 0`: if `openImage g 0 1 ⊆ RightRegion f a b`, then
`OnRightAtVertex v_in v_out v_g`. -/
theorem onRightAtVertex_of_openImage_subset_rightRegion {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg0 : g 0 = f t)
    (hopenR : openImage g 0 1 ⊆ RightRegion f a b)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsRightVel g 1 0 v_g) :
    OnRightAtVertex v_in v_out v_g := by
  obtain ⟨t', _, hft', hdir'⟩ := hdir.of_reverseCurve hf.2.isClosedCurve
  rw [rightRegion_eq_leftRegion_reverseCurve hf.2.isClosedCurve] at hopenR
  rw [← onLeftAtVertex_reverse_iff]
  exact onLeftAtVertex_of_openImage_subset_leftRegion ⟨hf.1.reverseCurve, hf.2.reverseCurve⟩
    hg (hg0.trans hft'.symm) hopenR hdir' hvel

/-- Converse at `g 1`: if `openImage g 0 1 ⊆ LeftRegion f a b`, then
`OnLeftAtVertex v_in v_out (-v_g)`. -/
theorem onLeftAtVertex_of_openImage_subset_leftRegion_end {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg1 : g 1 = f t)
    (hopenL : openImage g 0 1 ⊆ LeftRegion f a b)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsLeftVel g 0 1 v_g) :
    OnLeftAtVertex v_in v_out (-v_g) := by
  have hopenL' : openImage (reverseCurve g 0 1) 0 1 ⊆ LeftRegion f a b := by
    rwa [openImage_reverseCurve]
  exact onLeftAtVertex_of_openImage_subset_leftRegion hf hg.reverseCurve (by simp [hg1])
    hopenL' hdir (by simpa using hvel.of_reverseCurve (b := 1))

/-- Converse at `g 1`: if `openImage g 0 1 ⊆ RightRegion f a b`, then
`OnRightAtVertex v_in v_out (-v_g)`. -/
theorem onRightAtVertex_of_openImage_subset_rightRegion_end {f g : ℝ → Plane} {a b t : ℝ}
    {v_in v_out v_g : Plane} (hf : IsPLCircuit f a b) (hg : IsPLMap g 0 1) (hg1 : g 1 = f t)
    (hopenR : openImage g 0 1 ⊆ RightRegion f a b)
    (hdir : IsCircuitDirsAt f a b t v_in v_out) (hvel : IsLeftVel g 0 1 v_g) :
    OnRightAtVertex v_in v_out (-v_g) := by
  have hopenR' : openImage (reverseCurve g 0 1) 0 1 ⊆ RightRegion f a b := by
    rwa [openImage_reverseCurve]
  exact onRightAtVertex_of_openImage_subset_rightRegion hf hg.reverseCurve (by simp [hg1])
    hopenR' hdir (by simpa using hvel.of_reverseCurve (b := 1))

/-- For any continuous curve `g` on `[0, 1]` whose interior avoids `f[[a, b]]`, `openImage g 0 1`
lies entirely in `LeftRegion f a b` or entirely in `RightRegion f a b`. -/
theorem openImage_subset_left_or_rightRegion {f g : ℝ → Plane} {a b : ℝ}
    (hf : IsPLCircuit f a b) (hg : ContinuousOn g (Icc 0 1))
    (hdisj : openImage g 0 1 ⊆ (intervalImage f a b)ᶜ) :
    openImage g 0 1 ⊆ LeftRegion f a b ∨ openImage g 0 1 ⊆ RightRegion f a b :=
  openImage_subset_left_or_right_of_disj hf zero_lt_one hg hdisj

end Papers.arxiv_2604_04296
