module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "The stacking number of
   a tree", arXiv:2609.31811 (v1), https://arxiv.org/abs/2609.31811. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31811.UpperLocal

/-!
# Local Charges, Global Defect Cancellation, Consolidation, and the Upper Bound

This module formalizes Section 5.3 (Local charges and global defect cancellation), Section 5.4
(Removing leaf weights), and Section 5.5 (Consolidation to one ambient root) of John Fairfax-Ball,
*"The stacking number of a tree"* (`arXiv:2609.31811v2`, `sections/upper.tex:177–432`).

## Main definitions and results

- Local charges and global defect cancellation (Section 5.3):
  - `edgeMessageWeight` ($E_{uv}$), `IsDefectiveRetainedEdge`, `retainedCharge`
    ($Q_{uv}^{\mathrm{ret}}$), and `emptyCharge` ($Q_{uv}^{\mathrm{emp}}$);
  - `edgeMessageWeight_le_of_isRetainedEdge` (Lemma 5.4, `lem:upper-retained-charge`);
  - `edgeMessageWeight_eq_of_not_isBranchOccupied` and
    `emptyCharge_eq_of_not_isBranchOccupied` (Lemma 5.5, `lem:upper-empty-charge`);
  - `edgeMessageWeight_le_add_charges` and `edgeMessageWeight_le_add_owner_budget`;
  - `weighted_mass_eq_edge_sum_sub_defect` (Equation (23)) and
    `weighted_mass_le_sum_degree_mul_auxWeight` (Proposition 5.6, `prop:upper-weighted`,
    Equation (22)).
- Removing leaf weights (Section 5.4):
  - `pos_of_degree_eq_one_of_one_lt_auxWeight`, `auxWeight_sub_one_le_mul_of_degree_eq_one`, and
    `pebblingSize_le_totalLeafCount_add_sum_auxHeight` (Lemma 5.7, `lem:upper-leaf-slack`,
    Equation (24)).
- Consolidation to one ambient root and the upper bound (Section 5.5):
  - `IsTreeConnectedSet`, `auxPred`, `auxSource`, `auxSourceFibre`;
  - `auxHeight_eq_dist_auxSource`, `auxHeight_auxSource_eq_zero`, and
    `isTreeConnectedSet_auxSourceFibre` (Lemma 5.8, `lem:upper-source-partition`);
  - `dist_eq_of_isTreeConnectedSet_of_adj` (Equation (25)),
    `IsTreeConnectedSet.union_of_adj`, and `exists_root_le_dist_union`
    (Lemma 5.9, `lem:upper-merge`);
  - `exists_root_auxHeight_le_dist` (Proposition 5.10, `prop:upper-consolidation`, Equation (26));
  - `pebblingSize_le_estim_sub_one_of_rootScore_nonpos` (Theorem 5.11, `thm:mass-bound`).
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Section 5.3: Local charges and global defect cancellation -/

/-- The weighted message contribution of an edge $uv$ (`sections/upper.tex:179–183`):
$$E_{uv} = -\bigl(A_v \bar d_{u \to v} + A_u \bar d_{v \to u}\bigr).$$ -/
noncomputable def edgeMessageWeight [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (o u v : V) : ℤ :=
  -((auxWeight G C o v : ℤ) * branchMessageContrib G C u v +
    (auxWeight G C o u : ℤ) * branchMessageContrib G C v u)

lemma edgeMessageWeight_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) :
    edgeMessageWeight G C o u v =
      -((auxWeight G C o v : ℤ) * branchMessageContrib G C u v +
        (auxWeight G C o u : ℤ) * branchMessageContrib G C v u) := by rfl

theorem edgeMessageWeight_comm [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) :
    edgeMessageWeight G C o u v = edgeMessageWeight G C o v u := by
  rw [edgeMessageWeight_def, edgeMessageWeight_def, add_comm]

theorem edgeMessageWeight_of_isRetainedEdge [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (o : V) {u v : V} (hret : IsRetainedEdge G C u v) :
    edgeMessageWeight G C o u v =
      -((auxWeight G C o v : ℤ) * branchMessageInt G C u v +
        (auxWeight G C o u : ℤ) * branchMessageInt G C v u) := by
  rw [edgeMessageWeight_def, branchMessageContrib_of_occupied hret.occupied_left,
    branchMessageContrib_of_occupied hret.occupied_right]

/-- A retained edge $uv$ is *defective* if its local state is a defective oriented state in either
direction or a defective two-negative state (`sections/upper.tex:129–132, 186–190`). -/
def IsDefectiveRetainedEdge [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (u v : V) : Prop :=
  IsRetainedEdge G C u v ∧
    (IsDefectiveOrientedEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
        (defect G C u) (defect G C v) ∨
      IsDefectiveOrientedEdgeState (branchMessageInt G C v u) (branchMessageInt G C u v)
        (defect G C v) (defect G C u) ∨
      IsDefectiveTwoNegativeEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
        (defect G C u) (defect G C v))

lemma isDefectiveRetainedEdge_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (u v : V) :
    IsDefectiveRetainedEdge G C u v =
      (IsRetainedEdge G C u v ∧
        (IsDefectiveOrientedEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
            (defect G C u) (defect G C v) ∨
          IsDefectiveOrientedEdgeState (branchMessageInt G C v u) (branchMessageInt G C u v)
            (defect G C v) (defect G C u) ∨
          IsDefectiveTwoNegativeEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
            (defect G C u) (defect G C v))) := by rfl

theorem IsDefectiveRetainedEdge.isRetainedEdge [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    {u v : V} (h : IsDefectiveRetainedEdge G C u v) :
    IsRetainedEdge G C u v :=
  h.1

theorem IsDefectiveRetainedEdge.symm [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    {u v : V} (h : IsDefectiveRetainedEdge G C u v) :
    IsDefectiveRetainedEdge G C v u := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h1 | h2 | h3
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · rw [isDefectiveTwoNegativeEdgeState_def] at h3 ⊢
    rcases h3 with ⟨r, q, hrq, ha, hb, hδu, hδv⟩
    exact Or.inr (Or.inr ⟨q, r, by omega, hb, ha, hδv, hδu⟩)

theorem isDefectiveRetainedEdge_comm [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V} :
    IsDefectiveRetainedEdge G C u v ↔ IsDefectiveRetainedEdge G C v u :=
  ⟨IsDefectiveRetainedEdge.symm, IsDefectiveRetainedEdge.symm⟩

/-- The retained-edge charge $Q_{uv}^{\mathrm{ret}}$ (`sections/upper.tex:186–190`):
equal to $A_{\omega(uv)} \delta_{\omega(uv)}$ if $uv$ is retained and defective, and $0$
otherwise. -/
noncomputable def retainedCharge [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (o u v : V) : ℤ := by
  classical
  exact if IsDefectiveRetainedEdge G C u v then
    (auxWeight G C o (fartherEndpoint G o u v) : ℤ) * defect G C (fartherEndpoint G o u v)
  else 0

lemma retainedCharge_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) :
    retainedCharge G C o u v = by
      classical
      exact if IsDefectiveRetainedEdge G C u v then
        (auxWeight G C o (fartherEndpoint G o u v) : ℤ) * defect G C (fartherEndpoint G o u v)
      else 0 := by rfl

/-- The empty-side (nonretained) edge charge $Q_{uv}^{\mathrm{emp}}$
(`sections/upper.tex:191–195`): equal to $A_{\omega(uv)} \delta_{\omega(uv)}$ if $uv$ is
nonretained, and $0$ otherwise. -/
noncomputable def emptyCharge [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (o u v : V) : ℤ := by
  classical
  exact if ¬ IsRetainedEdge G C u v then
    (auxWeight G C o (fartherEndpoint G o u v) : ℤ) * defect G C (fartherEndpoint G o u v)
  else 0

lemma emptyCharge_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o u v : V) :
    emptyCharge G C o u v = by
      classical
      exact if ¬ IsRetainedEdge G C u v then
        (auxWeight G C o (fartherEndpoint G o u v) : ℤ) * defect G C (fartherEndpoint G o u v)
      else 0 := by rfl

theorem retainedCharge_comm [Fintype V] {G : SimpleGraph V} (hT : G.IsTree) (C : V → ℕ)
    (o : V) {u v : V} (hadj : G.Adj u v) :
    retainedCharge G C o u v = retainedCharge G C o v u := by
  classical
  rw [retainedCharge_def, retainedCharge_def, fartherEndpoint_comm hT o hadj]
  exact if_ctx_congr isDefectiveRetainedEdge_comm (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem emptyCharge_comm [Fintype V] {G : SimpleGraph V} (hT : G.IsTree) (C : V → ℕ)
    (o : V) {u v : V} (hadj : G.Adj u v) :
    emptyCharge G C o u v = emptyCharge G C o v u := by
  classical
  rw [emptyCharge_def, emptyCharge_def, fartherEndpoint_comm hT o hadj]
  exact if_ctx_congr (not_congr isRetainedEdge_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem retainedCharge_nonneg [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (hδ : ∀ w : V, 0 ≤ defect G C w) (o u v : V) :
    0 ≤ retainedCharge G C o u v := by
  classical
  rw [retainedCharge_def]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (hδ _)
  · exact le_rfl

theorem emptyCharge_nonneg [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (hδ : ∀ w : V, 0 ≤ defect G C w) (o u v : V) :
    0 ≤ emptyCharge G C o u v := by
  classical
  rw [emptyCharge_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (hδ _)

theorem emptyCharge_of_isRetainedEdge [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (o : V) {u v : V} (hret : IsRetainedEdge G C u v) :
    emptyCharge G C o u v = 0 := by
  classical
  rw [emptyCharge_def, ite_eq_right_iff.mpr (fun h ↦ (h hret).elim)]

theorem retainedCharge_of_not_isRetainedEdge [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (o : V) {u v : V} (hnot : ¬ IsRetainedEdge G C u v) :
    retainedCharge G C o u v = 0 := by
  classical
  rw [retainedCharge_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hnot h.isRetainedEdge).elim

/-- Because $Q_e^{\mathrm{ret}}$ and $Q_e^{\mathrm{emp}}$ have disjoint conditions of application
and the owner budget is nonnegative, their sum never exceeds $A_{\omega(e)} \delta_{\omega(e)}$
(`sections/upper.tex:184, 269–270`). -/
theorem retainedCharge_add_emptyCharge_le [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    (hδ : ∀ w : V, 0 ≤ defect G C w) (o u v : V) :
    retainedCharge G C o u v + emptyCharge G C o u v ≤
      (auxWeight G C o (fartherEndpoint G o u v) : ℤ) * defect G C (fartherEndpoint G o u v) := by
  classical
  by_cases hret : IsRetainedEdge G C u v
  · rw [emptyCharge_of_isRetainedEdge o hret, add_zero, retainedCharge_def]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (hδ _)
  · rw [retainedCharge_of_not_isRetainedEdge o hret, zero_add, emptyCharge_def,
      ite_eq_left_iff.mpr (fun h ↦ (h hret).elim)]

/-! ### Lemma 5.4 (`lem:upper-retained-charge`): Retained-edge charge -/

private theorem edgeMessageWeight_le_of_isOrientedEdgeState [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w)
    (o : V) {u v : V} (hret : IsRetainedEdge G C u v)
    (hor : IsOrientedEdgeState (branchMessageInt G C u v) (branchMessageInt G C v u)
      (defect G C u) (defect G C v)) :
    edgeMessageWeight G C o u v ≤
      (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) + retainedCharge G C o u v := by
  classical
  have hor' := hor
  rw [isOrientedEdgeState_iff] at hor'
  rcases hor' with ⟨ha_nonneg, hb_eq, hδ_rel⟩
  have harrow : AuxArrow G C o u v := AuxArrow.of_nonneg hret ha_nonneg
  have hdouble : 2 * (auxWeight G C o u : ℤ) ≤ (auxWeight G C o v : ℤ) := by
    exact_mod_cast two_mul_auxWeight_le hG hδ harrow
  have hAu_pos : (1 : ℤ) ≤ (auxWeight G C o u : ℤ) := by
    exact_mod_cast one_le_auxWeight G C o u
  have hδv_nonneg : 0 ≤ defect G C v := hδ v
  have hE :
      edgeMessageWeight G C o u v =
        3 * (auxWeight G C o u : ℤ) +
          branchMessageInt G C u v * (2 * (auxWeight G C o u : ℤ) - (auxWeight G C o v : ℤ)) +
          2 * (auxWeight G C o u : ℤ) * defect G C v := by
    rw [edgeMessageWeight_of_isRetainedEdge o hret, hb_eq]
    ring
  have hterm1 :
      3 * (auxWeight G C o u : ℤ) +
        branchMessageInt G C u v * (2 * (auxWeight G C o u : ℤ) - (auxWeight G C o v : ℤ)) ≤
      (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) := by
    nlinarith
  by_cases hδv_pos : 0 < defect G C v
  · have hdef : IsDefectiveRetainedEdge G C u v := by
      refine ⟨hret, Or.inl ?_⟩
      rw [isDefectiveOrientedEdgeState_def]
      exact ⟨hor, hδv_pos⟩
    have hQ :
        retainedCharge G C o u v =
          (auxWeight G C o (fartherEndpoint G o u v) : ℤ) *
            defect G C (fartherEndpoint G o u v) := by
      rw [retainedCharge_def, ite_eq_left_iff.mpr (fun h ↦ (h hdef).elim)]
    have hexcess : 2 * (auxWeight G C o u : ℤ) * defect G C v ≤ retainedCharge G C o u v := by
      rw [hQ, fartherEndpoint_def]
      split_ifs
      · nlinarith
      · rcases hδ_rel with h1 | ⟨h1, -⟩ <;> nlinarith
    linarith
  · have hδv_zero : defect G C v = 0 := by omega
    have hQ_nonneg : 0 ≤ retainedCharge G C o u v := retainedCharge_nonneg hδ o u v
    rw [hδv_zero] at hE
    linarith

/-- Retained-edge charge inequality (`sections/upper.tex:198–231`, Lemma 5.4):
for every retained edge $uv$ in a finite tree with nonnegative defects,
$$E_{uv} \le A_u + A_v + Q_{uv}^{\mathrm{ret}}.$$ -/
theorem edgeMessageWeight_le_of_isRetainedEdge [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w)
    (o : V) {u v : V} (hret : IsRetainedEdge G C u v) :
    edgeMessageWeight G C o u v ≤
      (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) + retainedCharge G C o u v := by
  classical
  rcases retained_edge_classification hT.isAcyclic hret (hδ u) (hδ v) with hor | hor_symm | hneg
  · exact edgeMessageWeight_le_of_isOrientedEdgeState hT.isAcyclic hδ o hret hor
  · have h := edgeMessageWeight_le_of_isOrientedEdgeState hT.isAcyclic hδ o hret.symm hor_symm
    rw [edgeMessageWeight_comm G C o v u, retainedCharge_comm hT C o hret.adj.symm] at h
    linarith
  · rcases isTwoNegativeEdgeState_iff_defective_or_neutral.mp hneg with hdef_neg | hneut
    · have hdef : IsDefectiveRetainedEdge G C u v := ⟨hret, Or.inr (Or.inr hdef_neg)⟩
      have hQ :
          retainedCharge G C o u v =
            (auxWeight G C o (fartherEndpoint G o u v) : ℤ) *
              defect G C (fartherEndpoint G o u v) := by
        rw [retainedCharge_def, ite_eq_left_iff.mpr (fun h ↦ (h hdef).elim)]
      rw [isDefectiveTwoNegativeEdgeState_def] at hdef_neg
      rcases hdef_neg with ⟨r, q, hrq, ha, hb, hδu, hδv⟩
      have ha_lt : branchMessageInt G C u v < 0 := by omega
      have hb_lt : branchMessageInt G C v u < 0 := by omega
      have hδ_pos : 0 < defect G C u ∨ 0 < defect G C v := by omega
      have hE :
          edgeMessageWeight G C o u v =
            (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) +
              2 * (auxWeight G C o v : ℤ) * (r : ℤ) +
              2 * (auxWeight G C o u : ℤ) * (q : ℤ) := by
        rw [edgeMessageWeight_of_isRetainedEdge o hret, ha, hb]
        ring
      rw [hE, hQ, fartherEndpoint_def]
      split_ifs with hdist
      · have harrow : AuxArrow G C o u v :=
          AuxArrow.of_two_negative hret ha_lt hb_lt hδ_pos hdist
        have hdouble : 2 * (auxWeight G C o u : ℤ) ≤ (auxWeight G C o v : ℤ) := by
          exact_mod_cast two_mul_auxWeight_le hT.isAcyclic hδ harrow
        rw [hδv]
        nlinarith
      · have hne : G.dist o u ≠ G.dist o v := hT.dist_ne_of_adj o hret.adj
        have hdist' : G.dist o v < G.dist o u := by omega
        have harrow : AuxArrow G C o v u :=
          AuxArrow.of_two_negative hret.symm hb_lt ha_lt hδ_pos.symm hdist'
        have hdouble : 2 * (auxWeight G C o v : ℤ) ≤ (auxWeight G C o u : ℤ) := by
          exact_mod_cast two_mul_auxWeight_le hT.isAcyclic hδ harrow
        rw [hδu]
        nlinarith
    · rw [isNeutralEdgeState_def] at hneut
      rcases hneut with ⟨ha, hb, hδu, hδv⟩
      have hE :
          edgeMessageWeight G C o u v = (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) := by
        rw [edgeMessageWeight_of_isRetainedEdge o hret, ha, hb]
        ring
      have hQ_nonneg : 0 ≤ retainedCharge G C o u v := retainedCharge_nonneg hδ o u v
      linarith

/-! ### Lemma 5.5 (`lem:upper-empty-charge`): Empty-side cancellation -/

/-- If $T_{v \mid u}$ is empty, then $C(v) = 0$ and every branch $T_{w \mid v}$ ($w \ne u$) is
empty, so $S_v(C) = \bar d_{u \to v}$ (`sections/upper.tex:241–246`, Lemma 5.5). -/
theorem rootScore_eq_branchMessageContrib_of_not_isBranchOccupied [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {C : V → ℕ} {u v : V}
    (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    rootScore G C v = branchMessageContrib G C u v := by
  classical
  have hCv : C v = 0 :=
    not_isBranchOccupied_iff.mp hemp v (G.self_mem_edgeSide v u)
  rw [rootScore_def, hCv, Nat.cast_zero, zero_add]
  have hu_mem : u ∈ Finset.univ.filter (fun w : V ↦ G.Adj v w) := by
    simp [hadj.symm]
  rw [← Finset.add_sum_erase _ _ hu_mem]
  suffices hzero :
      ∑ w ∈ (Finset.univ.filter (fun w : V ↦ G.Adj v w)).erase u,
        branchMessageContrib G C w v = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rcases hw with ⟨hwu, hvw⟩
  have hnot_occ : ¬ IsBranchOccupied G C w v := by
    intro hocc
    have hret : IsRetainedEdge G C v w := by
      rcases isBranchOccupied_iff.mp hocc with ⟨x, hx_wv, hx_pos⟩
      have hsub := edgeSide_ssubset_of_isAcyclic hG hvw hwu
      exact (hemp (isBranchOccupied_iff.mpr ⟨x, hsub.subset hx_wv, hx_pos⟩)).elim
    exact not_isRetainedEdge_of_not_isBranchOccupied hG hadj hemp w hret
  exact branchMessageContrib_of_empty hnot_occ

/-- If $T_{v \mid u}$ is empty, then $\bar d_{u \to v} = -\delta_v$
(`sections/upper.tex:246`, Lemma 5.5). -/
theorem branchMessageContrib_eq_neg_defect_of_not_isBranchOccupied [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {C : V → ℕ} {u v : V}
    (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    branchMessageContrib G C u v = -defect G C v := by
  rw [← rootScore_eq_neg_defect,
    rootScore_eq_branchMessageContrib_of_not_isBranchOccupied hG hadj hemp]

/-- First equality of Lemma 5.5 (`lem:upper-empty-charge`, `sections/upper.tex:233–250`):
if $T_{v \mid u}$ is empty, then $E_{uv} = A_v \delta_v$. -/
theorem edgeMessageWeight_eq_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (o : V) {u v : V}
    (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    edgeMessageWeight G C o u v = (auxWeight G C o v : ℤ) * defect G C v := by
  rw [edgeMessageWeight_def,
    branchMessageContrib_eq_neg_defect_of_not_isBranchOccupied hG hadj hemp,
    branchMessageContrib_of_empty hemp]
  ring

/-- Second equality of Lemma 5.5 (`lem:upper-empty-charge`, `sections/upper.tex:233–250`):
if $C(o) > 0$ and $T_{v \mid u}$ is empty in a tree, then $A_v \delta_v = Q_{uv}^{\mathrm{emp}}$. -/
theorem emptyCharge_eq_of_not_isBranchOccupied [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o u v : V} (ho : 0 < C o)
    (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    emptyCharge G C o u v = (auxWeight G C o v : ℤ) * defect G C v := by
  classical
  have hnot_ret : ¬ IsRetainedEdge G C u v := fun h ↦ hemp h.occupied_right
  rw [emptyCharge_def, ite_eq_left_iff.mpr (fun h ↦ (h hnot_ret).elim),
    fartherEndpoint_eq_right_of_not_isBranchOccupied hT ho hadj hemp]

/-- Combined statement of Lemma 5.5 (`lem:upper-empty-charge`, `sections/upper.tex:233–250`):
if $C(o) > 0$ and $T_{v \mid u}$ is empty in a tree, then
$E_{uv} = A_v \delta_v = Q_{uv}^{\mathrm{emp}}$ (and $A_v = 1$). -/
theorem edgeMessageWeight_eq_emptyCharge_of_not_isBranchOccupied [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) {C : V → ℕ} {o u v : V} (ho : 0 < C o)
    (hadj : G.Adj u v) (hemp : ¬ IsBranchOccupied G C v u) :
    edgeMessageWeight G C o u v = (auxWeight G C o v : ℤ) * defect G C v ∧
      (auxWeight G C o v : ℤ) * defect G C v = emptyCharge G C o u v :=
  ⟨edgeMessageWeight_eq_of_not_isBranchOccupied hT.isAcyclic o hadj hemp,
    (emptyCharge_eq_of_not_isBranchOccupied hT ho hadj hemp).symm⟩

/-- Uniform local charge bound across all edges of a tree (`sections/upper.tex:264–268`):
for every edge $uv$ in a tree with $C(o) > 0$ and nonnegative defects,
$$E_{uv} \le A_u + A_v + Q_{uv}^{\mathrm{ret}} + Q_{uv}^{\mathrm{emp}}.$$ -/
theorem edgeMessageWeight_le_add_charges [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o)
    (hδ : ∀ w : V, 0 ≤ defect G C w) {u v : V} (hadj : G.Adj u v) :
    edgeMessageWeight G C o u v ≤
      (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) +
        retainedCharge G C o u v + emptyCharge G C o u v := by
  by_cases hret : IsRetainedEdge G C u v
  · rw [emptyCharge_of_isRetainedEdge o hret, add_zero]
    exact edgeMessageWeight_le_of_isRetainedEdge hT hδ o hret
  · rw [retainedCharge_of_not_isRetainedEdge o hret, add_zero]
    have hAu : (0 : ℤ) ≤ (auxWeight G C o u : ℤ) := Nat.cast_nonneg _
    have hAv : (0 : ℤ) ≤ (auxWeight G C o v : ℤ) := Nat.cast_nonneg _
    rcases nonretained_edge_exact_one_occupied_of_isTree hT ho hadj hret with
      ⟨-, hemp_v⟩ | ⟨hemp_u, -⟩
    · rw [edgeMessageWeight_eq_of_not_isBranchOccupied hT.isAcyclic o hadj hemp_v,
        emptyCharge_eq_of_not_isBranchOccupied hT ho hadj hemp_v]
      linarith
    · rw [edgeMessageWeight_comm G C o u v, emptyCharge_comm hT C o hadj,
        edgeMessageWeight_eq_of_not_isBranchOccupied hT.isAcyclic o hadj.symm hemp_u,
        emptyCharge_eq_of_not_isBranchOccupied hT ho hadj.symm hemp_u]
      linarith

/-- Uniform owner-budget inequality across all edges of a tree (`sections/upper.tex:267–270`):
for every edge $uv$ in a tree with $C(o) > 0$ and nonnegative defects,
$$E_{uv} \le A_u + A_v + A_{\omega(uv)} \delta_{\omega(uv)}.$$ -/
theorem edgeMessageWeight_le_add_owner_budget [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o)
    (hδ : ∀ w : V, 0 ≤ defect G C w) {u v : V} (hadj : G.Adj u v) :
    edgeMessageWeight G C o u v ≤
      (auxWeight G C o u : ℤ) + (auxWeight G C o v : ℤ) +
        (auxWeight G C o (fartherEndpoint G o u v) : ℤ) *
          defect G C (fartherEndpoint G o u v) := by
  have h1 := edgeMessageWeight_le_add_charges hT ho hδ hadj
  have h2 := retainedCharge_add_emptyCharge_le hδ o u v
  linarith

/-! ### Proposition 5.6 (`prop:upper-weighted`): Weighted cancellation -/

/-- The canonical set of undirected edges of $T$, oriented away from $o$ as pairs $(u, v)$ with
$u \sim v$ and $\mathrm{d}_T(o, u) < \mathrm{d}_T(o, v)$ (`sections/upper.tex:137–151, 260–263`). -/
noncomputable def parentOrientedEdges [Fintype V] (G : SimpleGraph V) (o : V) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2 ∧ G.dist o e.1 < G.dist o e.2

lemma parentOrientedEdges_def [Fintype V] (G : SimpleGraph V) (o : V) :
    parentOrientedEdges G o = by
      classical
      exact Finset.univ.filter fun e : V × V ↦
        G.Adj e.1 e.2 ∧ G.dist o e.1 < G.dist o e.2 := by rfl

@[simp]
theorem mem_parentOrientedEdges [Fintype V] {G : SimpleGraph V} {o : V} {e : V × V} :
    e ∈ parentOrientedEdges G o ↔ G.Adj e.1 e.2 ∧ G.dist o e.1 < G.dist o e.2 := by
  classical
  simp [parentOrientedEdges_def]

private theorem sum_adj_eq_sum_parentOrientedEdges [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (o : V) (f : V → V → ℤ) :
    (by classical exact ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u), f u v) =
      ∑ e ∈ parentOrientedEdges G o, (f e.1 e.2 + f e.2 e.1) := by
  classical
  have hsplit :
      (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2) =
        parentOrientedEdges G o ∪
          (parentOrientedEdges G o).image Prod.swap := by
    ext ⟨v, u⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_union, mem_parentOrientedEdges, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro hadj
      rcases lt_or_gt_of_ne (hT.dist_ne_of_adj o hadj) with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨u, v, ⟨hadj.symm, hgt⟩, rfl, rfl⟩
    · rintro (⟨hadj, -⟩ | ⟨a, b, ⟨hadj, -⟩, rfl, rfl⟩)
      · exact hadj
      · exact hadj.symm
  have hdisj :
      Disjoint (parentOrientedEdges G o) ((parentOrientedEdges G o).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ h1 h2
    rw [mem_parentOrientedEdges] at h1
    simp only [Finset.mem_image, mem_parentOrientedEdges, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at h2
    rcases h2 with ⟨a, b, ⟨-, hlt⟩, rfl, rfl⟩
    dsimp only at h1
    omega
  have hprod :
      (∑ p ∈ Finset.univ ×ˢ Finset.univ, if G.Adj p.1 p.2 then f p.2 p.1 else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
          f p.2 p.1 := by
    rw [Finset.sum_filter]
  have hlhs :
      (∑ v : V, ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u), f u v) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
          f p.2 p.1 := by
    rw [← hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hlhs, hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun x _ y _ hxy ↦ Prod.swap_injective hxy)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
  simp [add_comm]

/-- Weighted score decomposition identity (`sections/upper.tex:260–263`, Equation (23)):
$$\sum_{v \in V} A_v C(v) = \sum_{e \in E(T)} E_e - \sum_{v \in V} A_v \delta_v.$$ -/
theorem weighted_mass_eq_edge_sum_sub_defect [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (C : V → ℕ) (o : V) :
    ∑ v : V, (auxWeight G C o v : ℤ) * (C v : ℤ) =
      (∑ e ∈ parentOrientedEdges G o, edgeMessageWeight G C o e.1 e.2) -
        ∑ v : V, (auxWeight G C o v : ℤ) * defect G C v := by
  classical
  have h1 :
      ∑ v : V, (auxWeight G C o v : ℤ) * (C v : ℤ) =
        -(∑ v : V, (auxWeight G C o v : ℤ) * defect G C v) -
          ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u),
            (auxWeight G C o v : ℤ) * branchMessageContrib G C u v := by
    trans ∑ v : V,
        (-(auxWeight G C o v : ℤ) * defect G C v -
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u),
            (auxWeight G C o v : ℤ) * branchMessageContrib G C u v)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [config_eq_neg_defect_sub_sum_filter_contrib G C v, mul_sub, Finset.mul_sum]
      ring
    · rw [Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [h1,
    sum_adj_eq_sum_parentOrientedEdges hT o
      (fun u v ↦ (auxWeight G C o v : ℤ) * branchMessageContrib G C u v)]
  have h2 :
      (∑ e ∈ parentOrientedEdges G o,
          ((auxWeight G C o e.2 : ℤ) * branchMessageContrib G C e.1 e.2 +
            (auxWeight G C o e.1 : ℤ) * branchMessageContrib G C e.2 e.1)) =
        -∑ e ∈ parentOrientedEdges G o, edgeMessageWeight G C o e.1 e.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeMessageWeight_def, neg_neg]
  linarith

private theorem sum_parentOrientedEdges_owner_le [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (o : V) {f : V → ℤ} (hf : ∀ v : V, 0 ≤ f v) :
    ∑ e ∈ parentOrientedEdges G o, f (fartherEndpoint G o e.1 e.2) ≤ ∑ v : V, f v := by
  classical
  have hrewrite :
      ∑ e ∈ parentOrientedEdges G o, f (fartherEndpoint G o e.1 e.2) =
        ∑ e ∈ parentOrientedEdges G o, f e.2 := by
    refine Finset.sum_congr rfl fun ⟨u, v⟩ he ↦ ?_
    rw [mem_parentOrientedEdges] at he
    rw [fartherEndpoint_def, ite_eq_left_iff.mpr (fun h ↦ (h he.2).elim)]
  rw [hrewrite]
  have hinj :
      ∀ e₁ ∈ parentOrientedEdges G o, ∀ e₂ ∈ parentOrientedEdges G o,
        e₁.2 = e₂.2 → e₁ = e₂ := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ ( hv : v₁ = v₂ )
    subst hv
    rw [mem_parentOrientedEdges] at h₁ h₂
    have ho₁ : o ∈ G.edgeSide u₁ v₁ := (dist_lt_iff_mem_edgeSide hT h₁.1).mp h₁.2
    have ho₂ : o ∈ G.edgeSide u₂ v₁ := (dist_lt_iff_mem_edgeSide hT h₂.1).mp h₂.2
    have hu : u₁ = u₂ := eq_of_adj_of_mem_edgeSide hT h₁.1 h₂.1 ho₁ ho₂
    subst hu
    rfl
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private theorem sum_parentOrientedEdges_endpoints_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (o : V) (f : V → ℤ) :
    ∑ e ∈ parentOrientedEdges G o, (f e.1 + f e.2) =
      ∑ v : V, (G.degree v : ℤ) * f v := by
  classical
  have h := sum_adj_eq_sum_parentOrientedEdges hT o (fun _ v ↦ f v)
  have hswap :
      ∑ e ∈ parentOrientedEdges G o, (f e.1 + f e.2) =
        ∑ e ∈ parentOrientedEdges G o, (f e.2 + f e.1) :=
    Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  rw [hswap, ← h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  calc
    ∑ u ∈ _, f v = ∑ _ ∈ G.neighborFinset v, f v :=
      Finset.sum_congr (by ext u; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    _ = (G.degree v : ℤ) * f v := by
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]

/-- Weighted cancellation inequality in $\mathbb{Z}$ (`sections/upper.tex:252–280`,
Proposition 5.6, Equation (22)):
$$\sum_{v \in V} A_v C(v) \le \sum_{v \in V} \deg_T(v) A_v.$$ -/
theorem weighted_mass_le_sum_degree_mul_auxWeight_int [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o)
    (hscore : ∀ w : V, rootScore G C w ≤ 0) :
    ∑ v : V, (auxWeight G C o v : ℤ) * (C v : ℤ) ≤
      ∑ v : V, (G.degree v : ℤ) * (auxWeight G C o v : ℤ) := by
  have hδ : ∀ w : V, 0 ≤ defect G C w :=
    fun w ↦ defect_nonneg_of_rootScore_nonpos (hscore w)
  rw [weighted_mass_eq_edge_sum_sub_defect hT C o]
  have hedge_le :
      ∑ e ∈ parentOrientedEdges G o, edgeMessageWeight G C o e.1 e.2 ≤
        (∑ e ∈ parentOrientedEdges G o,
            ((auxWeight G C o e.1 : ℤ) + (auxWeight G C o e.2 : ℤ))) +
          ∑ e ∈ parentOrientedEdges G o,
            (auxWeight G C o (fartherEndpoint G o e.1 e.2) : ℤ) *
              defect G C (fartherEndpoint G o e.1 e.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ⟨u, v⟩ he ↦ ?_
    rw [mem_parentOrientedEdges] at he
    exact edgeMessageWeight_le_add_owner_budget hT ho hδ he.1
  have howner_le :
      ∑ e ∈ parentOrientedEdges G o,
          (auxWeight G C o (fartherEndpoint G o e.1 e.2) : ℤ) *
            defect G C (fartherEndpoint G o e.1 e.2) ≤
        ∑ v : V, (auxWeight G C o v : ℤ) * defect G C v :=
    sum_parentOrientedEdges_owner_le hT o (fun v ↦ mul_nonneg (Nat.cast_nonneg _) (hδ v))
  have hends :
      ∑ e ∈ parentOrientedEdges G o,
          ((auxWeight G C o e.1 : ℤ) + (auxWeight G C o e.2 : ℤ)) =
        ∑ v : V, (G.degree v : ℤ) * (auxWeight G C o v : ℤ) :=
    sum_parentOrientedEdges_endpoints_eq hT o (fun v ↦ (auxWeight G C o v : ℤ))
  linarith

/-- Weighted cancellation inequality in $\mathbb{N}$ (`sections/upper.tex:252–280`,
Proposition 5.6, Equation (22)):
$$\sum_{v \in V} A_v C(v) \le \sum_{v \in V} \deg_T(v) A_v.$$ -/
theorem weighted_mass_le_sum_degree_mul_auxWeight [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o)
    (hscore : ∀ w : V, rootScore G C w ≤ 0) :
    ∑ v : V, auxWeight G C o v * C v ≤
      ∑ v : V, G.degree v * auxWeight G C o v := by
  have h := weighted_mass_le_sum_degree_mul_auxWeight_int hT ho hscore
  exact_mod_cast h

/-! ## Section 5.4: Removing leaf weights -/

/-- Every degree-one vertex $v$ with $A_v > 1$ is occupied (`sections/upper.tex:286–297`,
Lemma 5.7). -/
theorem pos_of_degree_eq_one_of_one_lt_auxWeight [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {C : V → ℕ} {o v : V}
    (hscore : ∀ w : V, rootScore G C w ≤ 0)
    (hdeg : G.degree v = 1) (hA : 1 < auxWeight G C o v) :
    0 < C v := by
  have hδ : ∀ w : V, 0 ≤ defect G C w :=
    fun w ↦ defect_nonneg_of_rootScore_nonpos (hscore w)
  have hh_pos : 0 < auxHeight G C o v := by
    by_contra hnot
    have hz : auxHeight G C o v = 0 := by omega
    rw [auxWeight_def, hz, pow_zero] at hA
    omega
  obtain ⟨u, harrow⟩ := (auxHeight_pos_iff_exists_auxArrow hT.isAcyclic hδ).mp hh_pos
  have hret : IsRetainedEdge G C v u := harrow.isRetainedEdge.symm
  refine pos_of_isRetainedEdge_of_unique_incident hT hret fun w hret_w ↦ ?_
  have hcard : #(G.neighborFinset v) ≤ 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  exact Finset.card_le_one.mp hcard w
    ((G.mem_neighborFinset v w).mpr hret_w.adj) u
    ((G.mem_neighborFinset v u).mpr hret.adj)

/-- For every degree-one vertex $v$, $A_v - 1 \le (A_v - 1) C(v)$
(`sections/upper.tex:297–301`, Lemma 5.7). -/
theorem auxWeight_sub_one_le_mul_of_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {C : V → ℕ} {o v : V}
    (hscore : ∀ w : V, rootScore G C w ≤ 0) (hdeg : G.degree v = 1) :
    auxWeight G C o v - 1 ≤ (auxWeight G C o v - 1) * C v := by
  have hle : 1 ≤ auxWeight G C o v := one_le_auxWeight G C o v
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq]
    simp
  · have hpos : 0 < C v := pos_of_degree_eq_one_of_one_lt_auxWeight hT hscore hdeg hlt
    exact Nat.le_mul_of_pos_right _ hpos

/-- Ambient leaf slack bound (`sections/upper.tex:286–315`, Lemma 5.7, Equation (24)):
$$\mathrm{pebblingSize}(C) \le L + \sum_{\deg_T(v) > 1} \deg_T(v) 2^{h(v)}.$$ -/
theorem pebblingSize_le_totalLeafCount_add_sum_auxHeight [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) {C : V → ℕ} {o : V} (ho : 0 < C o)
    (hscore : ∀ w : V, rootScore G C w ≤ 0) :
    pebblingSize C ≤
      totalLeafCount G +
        (by classical
          exact ∑ v : V with 1 < G.degree v, G.degree v * 2 ^ auxHeight G C o v) := by
  classical
  have hweighted := weighted_mass_le_sum_degree_mul_auxWeight hT ho hscore
  have hmass_split :
      pebblingSize C + ∑ v : V, (auxWeight G C o v - 1) * C v =
        ∑ v : V, auxWeight G C o v * C v := by
    rw [pebblingSize_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : 1 ≤ auxWeight G C o v := one_le_auxWeight G C o v
    zify [h1]
    ring
  have hleaf_slack :
      ∑ v : V with G.degree v = 1, (auxWeight G C o v - 1) ≤
        ∑ v : V, (auxWeight G C o v - 1) * C v := by
    calc
      ∑ v : V with G.degree v = 1, (auxWeight G C o v - 1) ≤
          ∑ v : V with G.degree v = 1, (auxWeight G C o v - 1) * C v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact auxWeight_sub_one_le_mul_of_degree_eq_one hT hscore hv
      _ ≤ ∑ v : V, (auxWeight G C o v - 1) * C v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have huniv_union :
      (Finset.univ : Finset V) =
        Finset.univ.filter (fun v : V ↦ G.degree v = 1) ∪
          Finset.univ.filter (fun v : V ↦ 1 < G.degree v) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    have hdeg : 1 ≤ G.degree v := one_le_degree_of_connected hT.connected v
    omega
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun v : V ↦ G.degree v = 1))
        (Finset.univ.filter (fun v : V ↦ 1 < G.degree v)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  have hdeg_split :
      ∑ v : V, G.degree v * auxWeight G C o v =
        totalLeafCount G +
          (∑ v : V with G.degree v = 1, (auxWeight G C o v - 1)) +
          ∑ v : V with 1 < G.degree v, G.degree v * 2 ^ auxHeight G C o v := by
    conv_lhs => rw [huniv_union]
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [totalLeafCount_def, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h1 : 1 ≤ auxWeight G C o v := one_le_auxWeight G C o v
      rw [hv]
      omega
    · refine Finset.sum_congr rfl fun v _ ↦ by rw [auxWeight_def]
  omega

/-! ## Section 5.5: Consolidation to one ambient root -/

/-- A vertex subset $S$ is *tree-connected* in $G$ if every simple path in $G$ between two
vertices of $S$ stays inside $S$ (`sections/upper.tex:320–322`). -/
def IsTreeConnectedSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ p : G.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S

lemma isTreeConnectedSet_def (G : SimpleGraph V) (S : Finset V) :
    IsTreeConnectedSet G S =
      (∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ p : G.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S) := by rfl

theorem isTreeConnectedSet_iff {G : SimpleGraph V} {S : Finset V} :
    IsTreeConnectedSet G S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S →
        ∀ p : G.Walk u v, p.IsPath → ∀ w ∈ p.support, w ∈ S := by rfl

/-! ### Lemma 5.8 (`lem:upper-source-partition`): Source partition -/

/-- The chosen auxiliary predecessor $p(v)$ of $v$ (`sections/upper.tex:333–338`):
when $h(v) > 0$, chooses a vertex $u$ with an auxiliary arrow $u \to v$ and $h(u) + 1 = h(v)$;
otherwise returns $v$. -/
noncomputable def auxPred [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) : V := by
  classical
  exact if h : ∃ u : V, AuxArrow G C o u v ∧ auxHeight G C o u + 1 = auxHeight G C o v
    then h.choose
    else v

lemma auxPred_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    auxPred G C o v = by
      classical
      exact if h : ∃ u : V, AuxArrow G C o u v ∧ auxHeight G C o u + 1 = auxHeight G C o v
        then h.choose
        else v := by rfl

theorem auxArrow_auxPred_and_auxHeight_add_one [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V}
    (hpos : 0 < auxHeight G C o v) :
    AuxArrow G C o (auxPred G C o v) v ∧
      auxHeight G C o (auxPred G C o v) + 1 = auxHeight G C o v := by
  classical
  have hex := exists_auxArrow_auxHeight_add_one_eq hG hδ hpos
  rw [auxPred_def, dite_eq_left hex]
  exact hex.choose_spec

theorem auxArrow_auxPred [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V}
    (hpos : 0 < auxHeight G C o v) :
    AuxArrow G C o (auxPred G C o v) v :=
  (auxArrow_auxPred_and_auxHeight_add_one hG hδ hpos).1

theorem auxHeight_auxPred_add_one [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V}
    (hpos : 0 < auxHeight G C o v) :
    auxHeight G C o (auxPred G C o v) + 1 = auxHeight G C o v :=
  (auxArrow_auxPred_and_auxHeight_add_one hG hδ hpos).2

/-- The terminal source $s(v)$ obtained by iterating the chosen auxiliary predecessor $p$ for
$h(v)$ steps (`sections/upper.tex:339–340`). -/
noncomputable def auxSource [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) : V :=
  (auxPred G C o)^[auxHeight G C o v] v

lemma auxSource_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    auxSource G C o v = (auxPred G C o)^[auxHeight G C o v] v := by rfl

theorem auxSource_of_auxHeight_eq_zero [Fintype V] {G : SimpleGraph V} {C : V → ℕ}
    {o v : V} (hz : auxHeight G C o v = 0) :
    auxSource G C o v = v := by
  rw [auxSource_def, hz, Function.iterate_zero_apply]

theorem auxSource_auxPred [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o v : V}
    (hpos : 0 < auxHeight G C o v) :
    auxSource G C o (auxPred G C o v) = auxSource G C o v := by
  have hstep := auxHeight_auxPred_add_one hG hδ hpos
  rw [auxSource_def, auxSource_def, ← hstep, Function.iterate_succ_apply]

private theorem hasAuxPathOfLength_auxSource_aux [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o : V) :
    ∀ (k : ℕ) (v : V), auxHeight G C o v = k →
      HasAuxPathOfLength G C o k (auxSource G C o v) v ∧
        auxHeight G C o (auxSource G C o v) = 0 ∧
        ∃ p : G.Walk (auxSource G C o v) v,
          ∀ w ∈ p.support, auxSource G C o w = auxSource G C o v
  | 0, v, hk => by
    have hsrc : auxSource G C o v = v := auxSource_of_auxHeight_eq_zero hk
    refine ⟨?_, ?_, ?_⟩
    · rw [hasAuxPathOfLength_zero, hsrc]
    · rw [hsrc, hk]
    · rw [hsrc]
      refine ⟨Walk.nil, fun w hw ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      rw [hw, hsrc]
  | k + 1, v, hk => by
    have hpos : 0 < auxHeight G C o v := by omega
    have hstep := auxHeight_auxPred_add_one hG hδ hpos
    have harrow := auxArrow_auxPred hG hδ hpos
    have hu_height : auxHeight G C o (auxPred G C o v) = k := by omega
    have hsrc_eq : auxSource G C o (auxPred G C o v) = auxSource G C o v :=
      auxSource_auxPred hG hδ hpos
    obtain ⟨hpath, hzero, p, hp⟩ :=
      hasAuxPathOfLength_auxSource_aux hG hδ o k (auxPred G C o v) hu_height
    rw [hsrc_eq] at hpath hzero
    refine ⟨(hasAuxPathOfLength_succ G C o k (auxSource G C o v) v).mpr
        ⟨auxPred G C o v, hpath, harrow⟩,
      hzero, (p.copy hsrc_eq rfl).concat harrow.adj, fun w hw ↦ ?_⟩
    rw [Walk.support_concat, Walk.support_copy, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw_p | rfl
    · rw [hp w hw_p, hsrc_eq]
    · rfl

/-- Iterating $p$ for $h(v)$ steps yields a directed auxiliary path of length $h(v)$ from
$s(v)$ to $v$ (`sections/upper.tex:339–342`, Lemma 5.8). -/
theorem hasAuxPathOfLength_auxSource [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    HasAuxPathOfLength G C o (auxHeight G C o v) (auxSource G C o v) v :=
  (hasAuxPathOfLength_auxSource_aux hG hδ o (auxHeight G C o v) v rfl).1

/-- The terminal source $s(v)$ has auxiliary height zero (`sections/upper.tex:339–340`,
Lemma 5.8). -/
theorem auxHeight_auxSource_eq_zero [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    auxHeight G C o (auxSource G C o v) = 0 :=
  (hasAuxPathOfLength_auxSource_aux hG hδ o (auxHeight G C o v) v rfl).2.1

/-- `auxSource` is idempotent: $s(s(v)) = s(v)$ (`sections/upper.tex:343–345`, Lemma 5.8). -/
theorem auxSource_auxSource [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    auxSource G C o (auxSource G C o v) = auxSource G C o v :=
  auxSource_of_auxHeight_eq_zero (auxHeight_auxSource_eq_zero hG hδ o v)

/-- The auxiliary height of every vertex equals its tree distance from its terminal source:
$h(v) = \mathrm{d}_T(s(v), v)$ (`sections/upper.tex:327–329, 341–342`, Lemma 5.8). -/
theorem auxHeight_eq_dist_auxSource [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    auxHeight G C o v = G.dist (auxSource G C o v) v :=
  (hasAuxPathOfLength_auxSource hG hδ o v).eq_dist hG hδ

/-- For every vertex $v$, there is a walk from $s(v)$ to $v$ all of whose vertices have the same
terminal source $s(v)$ (`sections/upper.tex:342–345`, Lemma 5.8). -/
theorem exists_walk_from_auxSource [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    ∃ p : G.Walk (auxSource G C o v) v,
      ∀ w ∈ p.support, auxSource G C o w = auxSource G C o v :=
  (hasAuxPathOfLength_auxSource_aux hG hδ o (auxHeight G C o v) v rfl).2.2

/-- The source-partition fibre $P_s = \{v \in V : s(v) = s\}$ (`sections/upper.tex:343–347`). -/
noncomputable def auxSourceFibre [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (o s : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ auxSource G C o v = s

lemma auxSourceFibre_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o s : V) :
    auxSourceFibre G C o s = by
      classical
      exact Finset.univ.filter fun v : V ↦ auxSource G C o v = s := by rfl

@[simp]
theorem mem_auxSourceFibre [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {o s v : V} :
    v ∈ auxSourceFibre G C o s ↔ auxSource G C o v = s := by
  classical
  simp [auxSourceFibre_def]

theorem self_mem_auxSourceFibre [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (o v : V) :
    v ∈ auxSourceFibre G C o (auxSource G C o v) := by
  rw [mem_auxSourceFibre]

theorem auxSource_mem_auxSourceFibre [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o v : V) :
    auxSource G C o v ∈ auxSourceFibre G C o (auxSource G C o v) := by
  rw [mem_auxSourceFibre]
  exact auxSource_auxSource hG hδ o v

/-- Every fibre $P_s$ of `auxSource` is tree-connected and satisfies $h(v) = \mathrm{d}_T(s, v)$
for all $v \in P_s$ (`sections/upper.tex:324–348`, Lemma 5.8). -/
theorem isTreeConnectedSet_auxSourceFibre [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o s : V) :
    IsTreeConnectedSet G (auxSourceFibre G C o s) := by
  classical
  intro u v hu hv p hp w hw
  rw [mem_auxSourceFibre] at hu hv ⊢
  obtain ⟨pu, hpu⟩ := exists_walk_from_auxSource hG hδ o u
  obtain ⟨pv, hpv⟩ := exists_walk_from_auxSource hG hδ o v
  have hpu' : ∀ z ∈ (pu.copy hu rfl).support, auxSource G C o z = s := by
    intro z hz
    rw [Walk.support_copy] at hz
    rw [hpu z hz, hu]
  have hpv' : ∀ z ∈ (pv.copy hv rfl).support, auxSource G C o z = s := by
    intro z hz
    rw [Walk.support_copy] at hz
    rw [hpv z hz, hv]
  let q : G.Walk u v := (pu.copy hu rfl).reverse.append (pv.copy hv rfl)
  have hq_supp : ∀ z ∈ q.support, auxSource G C o z = s := by
    intro z hz
    rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with h1 | h2
    · exact hpu' z h1
    · exact hpv' z (List.mem_of_mem_tail h2)
  have hp_eq : p = q.toPath :=
    Subtype.ext_iff.mp ((isAcyclic_iff_subsingleton_path.mp hG u v).elim ⟨p, hp⟩ q.toPath)
  rw [hp_eq] at hw
  exact hq_supp w (Walk.support_toPath_subset_support q hw)

theorem auxHeight_eq_dist_of_mem_auxSourceFibre [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) {o s v : V}
    (hv : v ∈ auxSourceFibre G C o s) :
    auxHeight G C o v = G.dist s v := by
  rw [mem_auxSourceFibre] at hv
  rw [← hv, auxHeight_eq_dist_auxSource hG hδ o v]

/-! ### Lemma 5.9 (`lem:upper-merge`): Merging height-dominated parts -/

private theorem exists_isPath_across_of_isTreeConnectedSet {G : SimpleGraph V}
    (hT : G.IsTree) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsTreeConnectedSet G A) (hB : IsTreeConnectedSet G B)
    {x y z w : V} (hadj : G.Adj x y) (hx : x ∈ A) (hy : y ∈ B)
    (hz : z ∈ A) (hw : w ∈ B) :
    ∃ p : G.Walk z w,
      p.IsPath ∧
      p.length = G.dist z x + 1 + G.dist y w ∧
      ∀ u ∈ p.support, u ∈ A ∨ u ∈ B := by
  obtain ⟨p₁, hp₁, -⟩ := hT.existsUnique_path z x
  obtain ⟨p₂, hp₂, -⟩ := hT.existsUnique_path y w
  let p : G.Walk z w := p₁.append (Walk.cons hadj p₂)
  have hp_supp : p.support = p₁.support ++ p₂.support := by
    simp [p, Walk.support_append]
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, hp_supp, List.nodup_append]
    refine ⟨hp₁.support_nodup, hp₂.support_nodup, fun a ha b hb hab ↦ ?_⟩
    subst hab
    exact Finset.disjoint_left.mp hdisj (hA hz hx p₁ hp₁ a ha) (hB hy hw p₂ hp₂ a hb)
  have hp_len : p.length = G.dist z x + 1 + G.dist y w := by
    simp only [p, Walk.length_append, Walk.length_cons,
      ← dist_eq_length_of_isPath hT.isAcyclic hp₁,
      ← dist_eq_length_of_isPath hT.isAcyclic hp₂]
    omega
  refine ⟨p, hp_path, hp_len, fun u hu ↦ ?_⟩
  rw [hp_supp, List.mem_append] at hu
  rcases hu with hu₁ | hu₂
  · exact Or.inl (hA hz hx p₁ hp₁ u hu₁)
  · exact Or.inr (hB hy hw p₂ hp₂ u hu₂)

/-- Boundary distance identity across an edge $xy$ joining two disjoint tree-connected sets $A$
and $B$ (`sections/upper.tex:364–369`, Lemma 5.9, Equation (25)):
for every $z \in A$ and $w \in B$,
$$\mathrm{d}_T(z, w) = \mathrm{d}_T(z, x) + 1 + \mathrm{d}_T(y, w).$$ -/
theorem dist_eq_of_isTreeConnectedSet_of_adj {G : SimpleGraph V}
    (hT : G.IsTree) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsTreeConnectedSet G A) (hB : IsTreeConnectedSet G B)
    {x y z w : V} (hadj : G.Adj x y) (hx : x ∈ A) (hy : y ∈ B)
    (hz : z ∈ A) (hw : w ∈ B) :
    G.dist z w = G.dist z x + 1 + G.dist y w := by
  obtain ⟨p, hp_path, hp_len, -⟩ :=
    exists_isPath_across_of_isTreeConnectedSet hT hdisj hA hB hadj hx hy hz hw
  rw [dist_eq_length_of_isPath hT.isAcyclic hp_path, hp_len]

/-- If $A$ and $B$ are disjoint tree-connected sets joined by an edge $xy$ with $x \in A$ and
$y \in B$, then $A \cup B$ is tree-connected (`sections/upper.tex:350–369`, Lemma 5.9). -/
theorem IsTreeConnectedSet.union_of_adj [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsTreeConnectedSet G A) (hB : IsTreeConnectedSet G B)
    {x y : V} (hadj : G.Adj x y) (hx : x ∈ A) (hy : y ∈ B) :
    IsTreeConnectedSet G (A ∪ B) := by
  intro u v hu hv p hp w hw
  rw [Finset.mem_union] at hu hv ⊢
  rcases hu with huA | huB <;> rcases hv with hvA | hvB
  · exact Or.inl (hA huA hvA p hp w hw)
  · obtain ⟨q, hq_path, -, hq_mem⟩ :=
      exists_isPath_across_of_isTreeConnectedSet hT hdisj hA hB hadj hx hy huA hvB
    have hpq : p = q :=
      Subtype.ext_iff.mp
        ((isAcyclic_iff_subsingleton_path.mp hT.isAcyclic u v).elim ⟨p, hp⟩ ⟨q, hq_path⟩)
    rw [hpq] at hw
    exact hq_mem w hw
  · obtain ⟨q, hq_path, -, hq_mem⟩ :=
      exists_isPath_across_of_isTreeConnectedSet hT hdisj hA hB hadj hx hy hvA huB
    have hpq : p.reverse = q :=
      Subtype.ext_iff.mp
        ((isAcyclic_iff_subsingleton_path.mp hT.isAcyclic v u).elim
          ⟨p.reverse, hp.reverse⟩ ⟨q, hq_path⟩)
    have hw_rev : w ∈ p.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hw
    rw [hpq] at hw_rev
    exact hq_mem w hw_rev
  · exact Or.inr (hB huB hvB p hp w hw)

/-- Merging height-dominated parts (`sections/upper.tex:350–381`, Lemma 5.9):
if $A$ and $B$ are disjoint tree-connected sets joined by an edge $xy$ ($x \in A$, $y \in B$),
and $a \in A$, $b \in B$ dominate $g : V \to \mathbb{N}$ on $A$ and $B$ respectively, then one of
$a, b$ dominates $g$ on all of $A \cup B$. -/
theorem exists_root_le_dist_union [DecidableEq V] {G : SimpleGraph V}
    (hT : G.IsTree) {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsTreeConnectedSet G A) (hB : IsTreeConnectedSet G B)
    {x y a b : V} (hadj : G.Adj x y) (hx : x ∈ A) (hy : y ∈ B)
    (ha : a ∈ A) (hb : b ∈ B) {g : V → ℕ}
    (ha_dom : ∀ v ∈ A, g v ≤ G.dist a v) (hb_dom : ∀ v ∈ B, g v ≤ G.dist b v) :
    ∃ r ∈ A ∪ B, (r = a ∨ r = b) ∧ ∀ v ∈ A ∪ B, g v ≤ G.dist r v := by
  by_cases hle : G.dist b y ≤ G.dist a x + 1
  · refine ⟨a, Finset.mem_union_left B ha, Or.inl rfl, fun v hv ↦ ?_⟩
    rw [Finset.mem_union] at hv
    rcases hv with hvA | hvB
    · exact ha_dom v hvA
    · have hgv : g v ≤ G.dist b v := hb_dom v hvB
      have htri : G.dist b v ≤ G.dist b y + G.dist y v := hT.connected.dist_triangle
      have hbd := dist_eq_of_isTreeConnectedSet_of_adj hT hdisj hA hB hadj hx hy ha hvB
      omega
  · refine ⟨b, Finset.mem_union_right A hb, Or.inr rfl, fun v hv ↦ ?_⟩
    rw [Finset.mem_union] at hv
    rcases hv with hvA | hvB
    · have hgv : g v ≤ G.dist a v := ha_dom v hvA
      have htri : G.dist a v ≤ G.dist a x + G.dist x v := hT.connected.dist_triangle
      have hbd := dist_eq_of_isTreeConnectedSet_of_adj hT hdisj hA hB hadj hx hy hvA hb
      have hc1 : G.dist v b = G.dist b v := G.dist_comm
      have hc2 : G.dist v x = G.dist x v := G.dist_comm
      have hc3 : G.dist y b = G.dist b y := G.dist_comm
      omega
    · exact hb_dom v hvB

/-! ### Proposition 5.10 (`prop:upper-consolidation`): Height-dominating root -/

private theorem exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {A : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x y : V, G.Adj x y ∧ x ∈ A ∧ y ∉ A := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hadj q ih =>
    by_cases hb : b ∈ A
    · exact ih hb hv
    · exact ⟨a, b, hadj, hu, hb⟩

private theorem exists_root_auxHeight_le_dist_of_closed [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} (hδ : ∀ w : V, 0 ≤ defect G C w) (o : V) :
    ∀ (k : ℕ) (A : Finset V),
      Fintype.card V - #A ≤ k →
      IsTreeConnectedSet G A →
      (∀ z ∈ A, ∀ w : V, auxSource G C o w = auxSource G C o z → w ∈ A) →
      (∃ r ∈ A, ∀ v ∈ A, auxHeight G C o v ≤ G.dist r v) →
      ∃ r : V, ∀ v : V, auxHeight G C o v ≤ G.dist r v
  | 0, A, hk, _, _, ⟨r, _, hr_dom⟩ => by
    have hcard : #A = Fintype.card V := by
      have hle : #A ≤ Fintype.card V := Finset.card_le_univ A
      omega
    have huniv : A = Finset.univ := Finset.eq_univ_of_card A hcard
    exact ⟨r, fun v ↦ hr_dom v (huniv ▸ Finset.mem_univ v)⟩
  | k + 1, A, hk, hA_conn, hA_closed, ⟨r, hr_mem, hr_dom⟩ => by
    classical
    by_cases huniv : A = Finset.univ
    · exact ⟨r, fun v ↦ hr_dom v (huniv ▸ Finset.mem_univ v)⟩
    · obtain ⟨u, hu_notMem⟩ : ∃ u : V, u ∉ A := by
        by_contra h
        push Not at h
        exact huniv (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨p⟩ := hT.connected r u
      obtain ⟨x, y, hadj, hxA, hy_notA⟩ := exists_adj_mem_notMem_of_walk p hr_mem hu_notMem
      let s := auxSource G C o y
      let B := auxSourceFibre G C o s
      have hyB : y ∈ B := self_mem_auxSourceFibre G C o y
      have hsB : s ∈ B := auxSource_mem_auxSourceFibre hT.isAcyclic hδ o y
      have hB_conn : IsTreeConnectedSet G B :=
        isTreeConnectedSet_auxSourceFibre hT.isAcyclic hδ o s
      have hB_dom : ∀ v ∈ B, auxHeight G C o v ≤ G.dist s v :=
        fun v hv ↦ (auxHeight_eq_dist_of_mem_auxSourceFibre hT.isAcyclic hδ hv).le
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rw [mem_auxSourceFibre] at hzB
        exact hy_notA (hA_closed z hzA y hzB.symm)
      have hAB_conn : IsTreeConnectedSet G (A ∪ B) :=
        hA_conn.union_of_adj hT hdisj hB_conn hadj hxA hyB
      obtain ⟨r', hr'_mem, -, hr'_dom⟩ :=
        exists_root_le_dist_union hT hdisj hA_conn hB_conn hadj hxA hyB
          hr_mem hsB hr_dom hB_dom
      have hAB_closed :
          ∀ z ∈ A ∪ B, ∀ w : V, auxSource G C o w = auxSource G C o z → w ∈ A ∪ B := by
        intro z hz w hw
        rw [Finset.mem_union] at hz ⊢
        rcases hz with hzA | hzB
        · exact Or.inl (hA_closed z hzA w hw)
        · rw [mem_auxSourceFibre] at hzB ⊢
          exact Or.inr (hw.trans hzB)
      have hcard_lt : #A < #(A ∪ B) := by
        refine Finset.card_lt_card ⟨Finset.subset_union_left, ?_⟩
        intro hsub
        exact hy_notA (hsub (Finset.mem_union_right A hyB))
      have hk' : Fintype.card V - #(A ∪ B) ≤ k := by omega
      exact exists_root_auxHeight_le_dist_of_closed hT hδ o k (A ∪ B)
        hk' hAB_conn hAB_closed ⟨r', hr'_mem, hr'_dom⟩

/-- Height-dominating root (`sections/upper.tex:383–401`, Proposition 5.10, Equation (26)):
in a finite tree with nonnegative defects (i.e., $S_w(C) \le 0$ for all $w$), there exists an
ambient vertex $r \in V(T)$ such that $h(v) \le \mathrm{d}_T(r, v)$ for all $v \in V(T)$. -/
theorem exists_root_auxHeight_le_dist [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hT : G.IsTree) {C : V → ℕ} (hscore : ∀ w : V, rootScore G C w ≤ 0) (o : V) :
    ∃ r : V, ∀ v : V, auxHeight G C o v ≤ G.dist r v := by
  have hδ : ∀ w : V, 0 ≤ defect G C w :=
    fun w ↦ defect_nonneg_of_rootScore_nonpos (hscore w)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let s₀ := auxSource G C o v₀
  let A₀ := auxSourceFibre G C o s₀
  have hs₀ : s₀ ∈ A₀ := auxSource_mem_auxSourceFibre hT.isAcyclic hδ o v₀
  have hA₀_conn : IsTreeConnectedSet G A₀ :=
    isTreeConnectedSet_auxSourceFibre hT.isAcyclic hδ o s₀
  have hA₀_closed :
      ∀ z ∈ A₀, ∀ w : V, auxSource G C o w = auxSource G C o z → w ∈ A₀ := by
    intro z hz w hw
    rw [mem_auxSourceFibre] at hz ⊢
    exact hw.trans hz
  have hA₀_dom : ∀ v ∈ A₀, auxHeight G C o v ≤ G.dist s₀ v :=
    fun v hv ↦ (auxHeight_eq_dist_of_mem_auxSourceFibre hT.isAcyclic hδ hv).le
  exact exists_root_auxHeight_le_dist_of_closed hT hδ o (Fintype.card V - #A₀) A₀
    le_rfl hA₀_conn hA₀_closed ⟨s₀, hs₀, hA₀_dom⟩

/-! ### Theorem 5.11 (`thm:mass-bound`): Arbitrary-defect upper bound -/

/-- Arbitrary-defect upper bound (`sections/upper.tex:403–427`, Theorem 5.11, `thm:mass-bound`):
for every configuration $C$ on a finite tree $T$ with at least two vertices,
$$(\forall v \in V(T),\ S_v(C) \le 0) \implies \mathrm{pebblingSize}(C) \le \mathrm{estim}(T) - 1.$$
-/
theorem pebblingSize_le_estim_sub_one_of_rootScore_nonpos [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) {C : V → ℕ}
    (hscore : ∀ v : V, rootScore G C v ≤ 0) :
    pebblingSize C ≤ estim G - 1 := by
  classical
  by_cases hex : ∃ o : V, 0 < C o
  · rcases hex with ⟨o, ho⟩
    obtain ⟨r, hr⟩ := exists_root_auxHeight_le_dist hT hscore o
    calc
      pebblingSize C ≤
          totalLeafCount G +
            ∑ v : V with 1 < G.degree v, G.degree v * 2 ^ auxHeight G C o v :=
        pebblingSize_le_totalLeafCount_add_sum_auxHeight hT ho hscore
      _ ≤ totalLeafCount G +
            ∑ v : V with 1 < G.degree v, G.degree v * 2 ^ G.dist r v := by
        gcongr with v
        exact hr v
      _ = rootedEstimator G r - 1 :=
        (rootedEstimator_sub_one_eq hT.connected r).symm
      _ ≤ estim G - 1 :=
        Nat.sub_le_sub_right (rootedEstimator_le_estim G r) 1
  · push Not at hex
    have hzero : pebblingSize C = 0 := by
      rw [pebblingSize_def]
      exact Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero (hex v)
    rw [hzero]
    exact Nat.zero_le _

end Papers.arxiv_2609_31811
