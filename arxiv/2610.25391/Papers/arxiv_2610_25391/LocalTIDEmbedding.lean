module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.LocalTID
public import Papers.arxiv_2610_25391.LocalTIDScales
public import Papers.arxiv_2610_25391.RandomGraphDefs
public import Papers.arxiv_2610_25391.RefinedTreeSSM
public import Papers.arxiv_2610_25391.TreePaths
public import Papers.arxiv_2610_25391.TreeSSMTID

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Total Influence Decay Embedding (`cor:local-TID-on-tree`)

Global-to-local tree embedding and proof of local total influence decay on tree-like
neighborhoods (`local_tid_on_tree`, `local_tid_on_tree_fin`, `cor_local_tid_on_tree`) for
`arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

* `Papers.arxiv_2610_25391.card_sphereFinset_ball_le`,
  `Papers.arxiv_2610_25391.local_tid_on_tree`,
  `Papers.arxiv_2610_25391.local_tid_on_tree_fin`,
  `Papers.arxiv_2610_25391.cor_local_tid_on_tree`.

## Source correspondence

`section/coupling-independence.tex`, lines 79–238.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

section LocalEmbedding

private lemma local_tid_ball_ssm_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q D r : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ)) (hr3 : 3 ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D)
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    (hπ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ π)
    (x : Fin q) (hx : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v x) :
    let GΦ := G.induce (Φ.verts : Set V)
    let S_r := sphereFinset GΦ v r \ Λ
    ∀ σ τ : S_r → Fin q,
      IsFeasiblePinning GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) →
      IsFeasiblePinning GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) →
      |listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) v x -
        listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x| ≤
        listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x *
          (localConstC η D * Real.exp (-(r : ℝ) * η / 16)) := by
  intro GΦ S_r σ τ hσ hτ
  have hr_pos : 1 ≤ r := by omega
  let B : Set Φ.verts := (closedBall GΦ v r : Set Φ.verts)
  let TΦ := GΦ.induce B
  let v_T : B := ⟨v, mem_closedBall_self GΦ v r⟩
  let L_T : B → Finset (Fin q) := fun z ↦ Φ.lists z.1
  have hTΦ : TΦ.IsTree := isTree_induce_closedBall_sub v r hT
  have hΔ_T : ∀ z : B, TΦ.degree z ≤ D := fun z ↦
    (degree_induce_le_inst B z).trans ((degree_induce_le_inst (Φ.verts : Set V) z.1).trans
      (hdeg z.1.1 (mem_closedBall_of_mem_induce z.2)))
  have hDq : D ≤ q := by
    have h0 : 0 < d := by
      have : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_lb
      have : 0 < 1 + η / 3 := by linarith
      nlinarith
    have : (D : ℝ) ≤ (q : ℝ) := hD_ub.trans (by nlinarith)
    exact_mod_cast this
  have hL_T : ∀ z : B, TΦ.degree z + (q - D) ≤ (L_T z).card := fun z ↦ by
    have h1 := Φ.slack z.1
    have h2 : TΦ.degree z ≤ (G.induce (Φ.verts : Set V)).degree z.1 := degree_induce_le_inst B z
    have h3 : G.degree z.1.1 ≤ D := hdeg z.1.1 (mem_closedBall_of_mem_induce z.2)
    dsimp only [L_T]
    omega
  obtain ⟨_, hSr_iff⟩ := local_tid_sphere_eq le_rfl Φ v hTΦ
  have hvSr : v ∉ S_r := fun h ↦ by
    have h1 := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp h).1
    rw [SimpleGraph.edist_self] at h1
    exact absurd (Nat.cast_injective (R := ℕ∞) h1.symm) (by omega)
  have hv_nUS : v ∉ Λ ∪ S_r := Finset.notMem_union.mpr ⟨hvΛ, hvSr⟩
  have hv_ball : v ∈ closedBall GΦ v (r - 1) := mem_closedBall_self GΦ v (r - 1)
  have hsph_sub : sphereFinset GΦ v r ⊆ Λ ∪ S_r := fun z hz ↦
    if h : z ∈ Λ then Finset.mem_union_left _ h
    else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
  let Λ_T : Finset B := Finset.univ.filter fun z : B ↦ z.1 ∈ Λ
  let π_T : Λ_T → Fin q := fun z ↦ π ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
  let S_rT : Finset B := sphereFinset TΦ v_T r \ Λ_T
  have hdom : ∀ z : B, z.1 ∈ Λ ∪ S_r ↔ z ∈ Λ_T ∪ S_rT := fun z ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Λ_T, S_rT, S_r]
    exact or_congr Iff.rfl (and_congr (hSr_iff z).symm Iff.rfl)
  let mk_T (ρ : S_r → Fin q) : S_rT → Fin q := fun z ↦ ρ ⟨z.1.1, Finset.mem_sdiff.mpr
    ⟨(hSr_iff z.1).mp (Finset.mem_sdiff.mp z.2).1,
      fun h ↦ (Finset.mem_sdiff.mp z.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
  have hval : ∀ (ρ : S_r → Fin q) (z : ↥(Λ_T ∪ S_rT)),
      mergePin Λ_T S_rT π_T (mk_T ρ) z =
        mergePin Λ S_r π ρ ⟨z.1.1, (hdom z.1).mpr z.2⟩ := fun ρ ⟨z, hz⟩ ↦ by
    by_cases hzΛ : z.1 ∈ Λ
    · have hzΛT : z ∈ Λ_T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzΛ⟩
      rw [mergePin_apply_mem _ _ _ _ hz hzΛT, mergePin_apply_mem _ _ _ _ _ hzΛ]
    · have hzΛT : z ∉ Λ_T := fun h ↦ hzΛ (Finset.mem_filter.mp h).2
      rw [mergePin_apply_not_mem _ _ _ _ hz hzΛT, mergePin_apply_not_mem _ _ _ _ _ hzΛ]
  obtain ⟨hσ_T, hσ_eq⟩ := local_ball_marginal_restrict hr_pos Φ v hsph_sub hσ
    (mergePin Λ_T S_rT π_T (mk_T σ)) hdom (hval σ) hv_ball hv_nUS
  obtain ⟨hτ_T, hτ_eq⟩ := local_ball_marginal_restrict hr_pos Φ v hsph_sub hτ
    (mergePin Λ_T S_rT π_T (mk_T τ)) hdom (hval τ) hv_ball hv_nUS
  have hπ_T : IsFeasiblePinning TΦ L_T Λ_T π_T := by
    obtain ⟨f, hf, hfπ⟩ := hπ
    exact ⟨fun z ↦ f z.1, ⟨fun z ↦ hf.1 z.1, fun _ _ h ↦ hf.2 _ _ h⟩,
      fun z ↦ hfπ ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩⟩
  have hx_T : IsFeasibleColor TΦ L_T Λ_T π_T v_T x := by
    obtain ⟨f, hf, hfπ, hfv⟩ := hx
    exact ⟨fun z ↦ f z.1, ⟨fun z ↦ hf.1 z.1, fun _ _ h ↦ hf.2 _ _ h⟩,
      fun z ↦ hfπ ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩, hfv⟩
  have hvΛ_T : v_T ∉ Λ_T := fun h ↦ hvΛ (Finset.mem_filter.mp h).2
  have hssm := tree_refined_ssm hTΦ hη₀ hη₁ hD_lb hD_ub hq L_T hΔ_T hL_T
  obtain ⟨_, h2, hbd⟩ := hssm.2 r (by omega) Λ_T π_T hπ_T v_T hvΛ_T x hx_T
    (mk_T σ) (mk_T τ) hσ_T hτ_T
  have hσ_c : listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) v x =
      listColoringMarginal TΦ L_T (Λ_T ∪ S_rT) (mergePin Λ_T S_rT π_T (mk_T σ)) v_T x :=
    congrFun hσ_eq x
  have hτ_c : listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x =
      listColoringMarginal TΦ L_T (Λ_T ∪ S_rT) (mergePin Λ_T S_rT π_T (mk_T τ)) v_T x :=
    congrFun hτ_eq x
  dsimp only [S_rT] at hσ_c hτ_c
  rw [← hτ_c] at h2 hbd
  rw [← hσ_c] at hbd
  rw [show listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) v x -
      listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x =
    listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x *
      (listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) v x /
        listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π τ) v x - 1) by
    field_simp [h2.ne'], abs_mul, abs_of_pos h2]
  refine mul_le_mul_of_nonneg_left (hbd.trans_eq ?_) h2.le
  rw [← Real.exp_nat_mul, show (r : ℝ) * (-η / 16) = -(r : ℝ) * η / 16 by ring]

private lemma local_tid_boundary_tv_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q D r : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ)) (hr3 : 3 ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D)
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    (hπ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ π)
    {a b : Fin q}
    (ha : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v a)
    (hb : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v b) :
    let GΦ := G.induce (Φ.verts : Set V)
    let S_r := sphereFinset GΦ v r \ Λ
    let ν_x : Fin q → (S_r → Fin q) → ℝ := fun x σ ↦
      ((pinExtensions GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x)).card : ℝ) /
      ((pinExtensions GΦ Φ.lists (insert v Λ) (insertPin Λ π v x)).card : ℝ)
    tvDistVec (ν_x a) (ν_x b) ≤ localConstC η D * Real.exp (-(r : ℝ) * η / 16) := by
  classical
  intro GΦ S_r ν_x
  let C := localConstC η D
  have hvSr : v ∉ S_r := fun h ↦ by
    have h1 := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp h).1
    rw [SimpleGraph.edist_self] at h1
    exact absurd (Nat.cast_injective (R := ℕ∞) h1.symm) (by omega)
  have hdisj_Sr : Disjoint Λ S_r := disjoint_sdiff_self_right
  let ν : (S_r → Fin q) → ℝ := fun σ ↦
    ((pinExtensions GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ)).card : ℝ) /
    ((pinExtensions GΦ Φ.lists Λ π).card : ℝ)
  let m₀ : Fin q → ℝ := fun x ↦ listColoringMarginal GΦ Φ.lists Λ π v x
  let m_σ : (S_r → Fin q) → Fin q → ℝ := fun σ x ↦
    listColoringMarginal GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π σ) v x
  have hν_tv : ∀ x, IsFeasibleColor GΦ Φ.lists Λ π v x →
      tvDistVec (ν_x x) ν ≤ (C / 2) * Real.exp (-(r : ℝ) * η / 16) := fun x hx ↦ by
    obtain ⟨hν_nn, hν_sum, _, hνx_sum, hm₀_pos, hbayes, _⟩ :=
      listColoringMarginal_insert_mixture GΦ Φ.lists hdisj_Sr hvΛ hvSr π hπ x hx
    have hm₀_sum : ∑ σ : S_r → Fin q, ν σ * m_σ σ x = m₀ x := by
      dsimp only [ν, m_σ, m₀]
      simp_rw [hbayes]
      rw [← Finset.mul_sum, hνx_sum, mul_one]
    have hpt : ∀ σ, |ν_x x σ - ν σ| ≤ ν σ * (C * Real.exp (-(r : ℝ) * η / 16)) := fun σ ↦ by
      rcases eq_or_lt_of_le (hν_nn σ) with h0 | hpos
      · have h0' : ν σ = 0 := h0.symm
        have hx0 : ν_x x σ = 0 := by
          have hbσ := hbayes σ; dsimp only [ν, ν_x] at hbσ h0' ⊢
          rw [h0', zero_mul] at hbσ
          exact (mul_eq_zero.mp hbσ.symm).resolve_left hm₀_pos.ne'
        rw [h0', hx0, sub_zero, abs_zero, zero_mul]
      · have hpin : ∀ ρ : S_r → Fin q, 0 < ν ρ →
            IsFeasiblePinning GΦ Φ.lists (Λ ∪ S_r) (mergePin Λ S_r π ρ) := fun ρ hρ ↦ by
          rw [isFeasiblePinning_iff_nonempty_pinExtensions, Finset.nonempty_iff_ne_empty]
          intro h0; simp [ν, h0] at hρ
        have hdiff : |m_σ σ x - m₀ x| ≤ m₀ x * (C * Real.exp (-(r : ℝ) * η / 16)) := by
          have heq : m_σ σ x - m₀ x = ∑ τ, ν τ * (m_σ σ x - m_σ τ x) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [← Finset.sum_mul, hν_sum, one_mul, hm₀_sum]
          rw [heq]
          calc |∑ τ, ν τ * (m_σ σ x - m_σ τ x)|
              ≤ ∑ τ, |ν τ * (m_σ σ x - m_σ τ x)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ τ, ν τ * |m_σ σ x - m_σ τ x| := Finset.sum_congr rfl fun τ _ ↦ by
                rw [abs_mul, abs_of_nonneg (hν_nn τ)]
            _ ≤ ∑ τ, ν τ * (m_σ τ x * (C * Real.exp (-(r : ℝ) * η / 16))) := by
                refine Finset.sum_le_sum fun τ _ ↦ ?_
                rcases eq_or_lt_of_le (hν_nn τ) with hτ0 | hτpos
                · change 0 = ν τ at hτ0; rw [← hτ0, zero_mul, zero_mul]
                · exact mul_le_mul_of_nonneg_left
                    (local_tid_ball_ssm_bound hη₀ hη₁ hD_lb hD_ub hq hr3 Φ v hT hdeg Λ hvΛ π
                      hπ x hx σ τ (hpin σ hpos) (hpin τ hτpos)) (hν_nn τ)
            _ = (∑ τ, ν τ * m_σ τ x) * (C * Real.exp (-(r : ℝ) * η / 16)) := by
                simp_rw [← mul_assoc, ← Finset.sum_mul]
            _ = m₀ x * (C * Real.exp (-(r : ℝ) * η / 16)) := by rw [hm₀_sum]
        have heq_mul : m₀ x * (ν_x x σ - ν σ) = ν σ * (m_σ σ x - m₀ x) := by
          dsimp only [m₀, ν_x, ν, m_σ]
          rw [mul_sub, ← hbayes σ]; ring
        have hmul : m₀ x * |ν_x x σ - ν σ| ≤
            m₀ x * (ν σ * (C * Real.exp (-(r : ℝ) * η / 16))) := by
          calc m₀ x * |ν_x x σ - ν σ|
              = |m₀ x * (ν_x x σ - ν σ)| := by rw [abs_mul, abs_of_pos hm₀_pos]
            _ = |ν σ * (m_σ σ x - m₀ x)| := by rw [heq_mul]
            _ = ν σ * |m_σ σ x - m₀ x| := by rw [abs_mul, abs_of_nonneg (hν_nn σ)]
            _ ≤ ν σ * (m₀ x * (C * Real.exp (-(r : ℝ) * η / 16))) :=
                mul_le_mul_of_nonneg_left hdiff (hν_nn σ)
            _ = m₀ x * (ν σ * (C * Real.exp (-(r : ℝ) * η / 16))) := by ring
        exact le_of_mul_le_mul_left hmul hm₀_pos
    rw [tvDistVec_apply]
    calc (1 / 2 : ℝ) * ∑ σ, |ν_x x σ - ν σ|
        ≤ (1 / 2 : ℝ) * ∑ σ, ν σ * (C * Real.exp (-(r : ℝ) * η / 16)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hpt σ) (by norm_num)
      _ = (C / 2) * Real.exp (-(r : ℝ) * η / 16) := by
          rw [← Finset.sum_mul, hν_sum, one_mul]; ring
  calc tvDistVec (ν_x a) (ν_x b)
      ≤ tvDistVec (ν_x a) ν + tvDistVec ν (ν_x b) := tvDistVec_triangle _ _ _
    _ = tvDistVec (ν_x a) ν + tvDistVec (ν_x b) ν := by rw [tvDistVec_comm ν (ν_x b)]
    _ ≤ (C / 2) * Real.exp (-(r : ℝ) * η / 16) + (C / 2) * Real.exp (-(r : ℝ) * η / 16) :=
        add_le_add (hν_tv a ha) (hν_tv b hb)
    _ = C * Real.exp (-(r : ℝ) * η / 16) := by ring

private lemma local_tid_ball_diag_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q D R r : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (hR1 : 1 ≤ R) (hRr : R + 1 ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D)
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    {a b : Fin q} (σ : ↥(sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ) → Fin q)
    (ha_ext : (pinExtensions (G.induce (Φ.verts : Set V)) Φ.lists
      (insert v (Λ ∪ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ)))
      (insertPin (Λ ∪ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ))
        (mergePin Λ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ) π σ)
        v a)).Nonempty)
    (hb_ext : (pinExtensions (G.induce (Φ.verts : Set V)) Φ.lists
      (insert v (Λ ∪ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ)))
      (insertPin (Λ ∪ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ))
        (mergePin Λ (sphereFinset (G.induce (Φ.verts : Set V)) v r \ Λ) π σ)
        v b)).Nonempty) :
    let GΦ := G.induce (Φ.verts : Set V)
    let S_r := sphereFinset GΦ v r \ Λ
    let S_R := sphereFinset GΦ v R \ Λ
    ∑ u ∈ S_R,
      tvDistVec
        (listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
          (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v a) u)
        (listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
          (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v b) u) ≤
      localConstC η D * Real.exp (-(R : ℝ) * η / 16) := by
  intro GΦ S_r S_R
  have hr_pos : 1 ≤ r := by omega
  let Bfin := closedBall GΦ v r
  let B : Set Φ.verts := (Bfin : Set Φ.verts)
  let TΦ := GΦ.induce B
  let v_T : B := ⟨v, mem_closedBall_self GΦ v r⟩
  let L_T : B → Finset (Fin q) := fun x ↦ Φ.lists x.1
  have hTΦ : TΦ.IsTree := isTree_induce_closedBall_sub v r hT
  have hΔ_T : ∀ x : B, TΦ.degree x ≤ D := fun x ↦
    (degree_induce_le_inst B x).trans ((degree_induce_le_inst (Φ.verts : Set V) x.1).trans
      (hdeg x.1.1 (mem_closedBall_of_mem_induce x.2)))
  have hDq : D ≤ q := by
    have h0 : 0 < d := by
      have : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (by positivity) hD_lb
      have : 0 < 1 + η / 3 := by linarith
      nlinarith
    have : (D : ℝ) ≤ (q : ℝ) := hD_ub.trans (by nlinarith)
    exact_mod_cast this
  have hL_T : ∀ x : B, TΦ.degree x + (q - D) ≤ (L_T x).card := fun x ↦ by
    have h1 := Φ.slack x.1
    have h2 : TΦ.degree x ≤ (G.induce (Φ.verts : Set V)).degree x.1 := degree_induce_le_inst B x
    have h3 : G.degree x.1.1 ≤ D := hdeg x.1.1 (mem_closedBall_of_mem_induce x.2)
    dsimp only [L_T]
    omega
  obtain ⟨_, hSr_iff⟩ := local_tid_sphere_eq le_rfl Φ v hTΦ
  obtain ⟨hBR_sub, hSR_iff⟩ := local_tid_sphere_eq (by omega : R ≤ r) Φ v hTΦ
  have hvSr : v ∉ S_r := fun h ↦ by
    have h1 := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp h).1
    rw [SimpleGraph.edist_self] at h1
    exact absurd (Nat.cast_injective (R := ℕ∞) h1.symm) (by omega)
  let Λ_T : Finset B := Finset.univ.filter fun z : B ↦ z.1 ∈ Λ
  let π_T : Λ_T → Fin q := fun z ↦ π ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
  let S_rT : Finset B := sphereFinset TΦ v_T r \ Λ_T
  let Λσ_T := Λ_T ∪ S_rT
  let σ_T : S_rT → Fin q := fun z ↦ σ ⟨z.1.1, Finset.mem_sdiff.mpr
    ⟨(hSr_iff z.1).mp (Finset.mem_sdiff.mp z.2).1,
      fun h ↦ (Finset.mem_sdiff.mp z.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩
  let πσ_T := mergePin Λ_T S_rT π_T σ_T
  have hv_nT : v_T ∉ Λσ_T := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hvΛ (Finset.mem_filter.mp h1).2
    · exact hvSr (Finset.mem_sdiff.mpr ⟨(hSr_iff v_T).mp (Finset.mem_sdiff.mp h2).1, hvΛ⟩)
  have hdom_ins : ∀ z : B, z.1 ∈ insert v (Λ ∪ S_r) ↔ z ∈ insert v_T Λσ_T := fun z ↦ by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Λσ_T, Λ_T, S_rT, S_r, Subtype.ext_iff]
    refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr (hSr_iff z).symm Iff.rfl))
  have hval_ins : ∀ (x : Fin q) (z : ↥(insert v_T Λσ_T)),
      insertPin Λσ_T πσ_T v_T x z =
        insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x ⟨z.1.1, (hdom_ins z.1).mpr z.2⟩ :=
    fun x ⟨z, hz⟩ ↦ by
      by_cases hzv : z = v_T
      · subst hzv; rw [insertPin_apply_self, insertPin_apply_self]
      · have hzv1 : z.1 ≠ v := fun h ↦ hzv (Subtype.ext h)
        rw [insertPin_apply_ne _ _ _ _ hz hzv, insertPin_apply_ne _ _ _ _ _ hzv1]
        by_cases hzΛ : z.1 ∈ Λ
        · have hzΛT : z ∈ Λ_T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzΛ⟩
          dsimp only [πσ_T]
          rw [mergePin_apply_mem _ _ _ _ _ hzΛT, mergePin_apply_mem _ _ _ _ _ hzΛ]
        · have hzΛT : z ∉ Λ_T := fun h ↦ hzΛ (Finset.mem_filter.mp h).2
          dsimp only [πσ_T]
          rw [mergePin_apply_not_mem _ _ _ _ _ hzΛT, mergePin_apply_not_mem _ _ _ _ _ hzΛ]
  have hpin_T : ∀ {x : Fin q},
      (pinExtensions GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x)).Nonempty →
      IsFeasiblePinning GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x) ∧
      IsFeasiblePinning TΦ L_T Λσ_T πσ_T ∧
      IsFeasibleColor TΦ L_T Λσ_T πσ_T v_T x := by
    intro x ⟨f, hf⟩
    rw [pinExtensions_eq_filter, Finset.mem_filter, mem_properListColorings] at hf
    refine ⟨⟨f, hf.1, hf.2⟩, ⟨fun z ↦ f z.1, ⟨fun z ↦ hf.1.1 z.1, fun _ _ h ↦ hf.1.2 _ _ h⟩,
      fun ⟨z, hz⟩ ↦ ?_⟩, ⟨fun z ↦ f z.1, ⟨fun z ↦ hf.1.1 z.1, fun _ _ h ↦ hf.1.2 _ _ h⟩,
      fun ⟨z, hz⟩ ↦ ?_, ?_⟩⟩
    · have hz_ins : z ∈ insert v_T Λσ_T := Finset.mem_insert_of_mem hz
      have hzv : z ≠ v_T := fun h ↦ hv_nT (h ▸ hz)
      exact (hf.2 ⟨z.1, (hdom_ins z).mpr hz_ins⟩).trans
        ((hval_ins x ⟨z, hz_ins⟩).symm.trans (insertPin_apply_ne _ _ _ _ hz_ins hzv))
    · have hz_ins : z ∈ insert v_T Λσ_T := Finset.mem_insert_of_mem hz
      have hzv : z ≠ v_T := fun h ↦ hv_nT (h ▸ hz)
      exact (hf.2 ⟨z.1, (hdom_ins z).mpr hz_ins⟩).trans
        ((hval_ins x ⟨z, hz_ins⟩).symm.trans (insertPin_apply_ne _ _ _ _ hz_ins hzv))
    · exact (hf.2 ⟨v, Finset.mem_insert_self _ _⟩).trans (insertPin_apply_self _ _ _ _ _)
  obtain ⟨ha_G, hπ_T, ha_T⟩ := hpin_T ha_ext
  obtain ⟨hb_G, _, hb_T⟩ := hpin_T hb_ext
  have htid := (tree_refined_tid hTΦ hη₀ hη₁ hD_lb hD_ub hq L_T hΔ_T hL_T).2
    R hR1 Λσ_T πσ_T hπ_T v_T hv_nT a b ha_T hb_T
  let ι : Φ.verts → B := fun u ↦ if hu : u ∈ Bfin then ⟨u, hu⟩ else v_T
  have hι_inj : Set.InjOn ι S_R := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hb₁ : u₁ ∈ Bfin := hBR_sub u₁ (Finset.mem_sdiff.mp hu₁).1
    have hb₂ : u₂ ∈ Bfin := hBR_sub u₂ (Finset.mem_sdiff.mp hu₂).1
    dsimp only [ι] at heq
    simp only [hb₁, hb₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq
  have hι_sub : S_R.image ι ⊆ sphereFinset TΦ v_T R \ Λσ_T := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨huR, huΛ⟩ := Finset.mem_sdiff.mp hu
    have huB : u ∈ Bfin := hBR_sub u huR
    dsimp only [ι]; simp only [huB, ↓reduceDIte, Finset.mem_sdiff]
    refine ⟨(hSR_iff ⟨u, huB⟩).mpr huR, fun hmem ↦ ?_⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact huΛ (Finset.mem_filter.mp h1).2
    · have hedR := mem_sphereFinset_iff.mp huR
      have hedr := mem_sphereFinset_iff.mp ((hSr_iff ⟨u, huB⟩).mp (Finset.mem_sdiff.mp h2).1)
      rw [hedR] at hedr; exact absurd (Nat.cast_injective (R := ℕ∞) hedr) (by omega)
  have hsph_sub : sphereFinset GΦ v r ⊆ insert v (Λ ∪ S_r) := fun z hz ↦
    Finset.mem_insert_of_mem (if h : z ∈ Λ then Finset.mem_union_left _ h
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩))
  have hF_eq : ∀ {x : Fin q},
      IsFeasiblePinning GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x) →
      ∀ u ∈ S_R,
        listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
          (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x) u =
        listColoringMarginal TΦ L_T (insert v_T Λσ_T) (insertPin Λσ_T πσ_T v_T x) (ι u) := by
    intro x hx_pin u hu
    obtain ⟨huR, huΛ⟩ := Finset.mem_sdiff.mp hu
    have huB : u ∈ Bfin := hBR_sub u huR
    have hu_ed := mem_sphereFinset_iff.mp huR
    have hu_ne_v : u ≠ v := fun h ↦ by
      subst h; rw [SimpleGraph.edist_self] at hu_ed
      exact absurd (Nat.cast_injective (R := ℕ∞) hu_ed.symm) (by omega)
    have hu_nSr : u ∉ S_r := fun h ↦ by
      have hed2 := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp h).1
      rw [hu_ed] at hed2; exact absurd (Nat.cast_injective (R := ℕ∞) hed2) (by omega)
    have hu_nins : u ∉ insert v (Λ ∪ S_r) := fun h ↦
      (Finset.mem_insert.mp h).elim hu_ne_v (fun h' ↦ (Finset.mem_union.mp h').elim huΛ hu_nSr)
    have hu_ball : u ∈ closedBall GΦ v (r - 1) := by
      have hreach := SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hu_ed]; simp)
      have hdist : GΦ.dist v u = R := Nat.cast_injective (R := ℕ∞)
        (hreach.coe_dist_eq_edist.trans hu_ed)
      exact mem_closedBall.mpr ⟨hreach, by omega⟩
    rw [show ι u = ⟨u, huB⟩ by dsimp only [ι]; simp only [huB, ↓reduceDIte]]
    exact (local_ball_marginal_restrict hr_pos Φ v hsph_sub hx_pin
      (insertPin Λσ_T πσ_T v_T x) hdom_ins (hval_ins x) hu_ball hu_nins).2
  have hsum_le : ∑ u ∈ S_R, tvDistVec (listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v a) u)
        (listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
          (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v b) u) ≤
      ∑ z ∈ sphereFinset TΦ v_T R \ Λσ_T,
        tvDistVec (listColoringMarginal TΦ L_T (insert v_T Λσ_T) (insertPin Λσ_T πσ_T v_T a) z)
          (listColoringMarginal TΦ L_T (insert v_T Λσ_T) (insertPin Λσ_T πσ_T v_T b) z) := by
    let g_T : B → ℝ := fun z ↦ tvDistVec
      (listColoringMarginal TΦ L_T (insert v_T Λσ_T) (insertPin Λσ_T πσ_T v_T a) z)
      (listColoringMarginal TΦ L_T (insert v_T Λσ_T) (insertPin Λσ_T πσ_T v_T b) z)
    calc ∑ u ∈ S_R, tvDistVec _ _
        = ∑ u ∈ S_R, g_T (ι u) :=
          Finset.sum_congr rfl fun u hu ↦ by dsimp only [g_T]; rw [hF_eq ha_G u hu, hF_eq hb_G u hu]
      _ = ∑ z ∈ S_R.image ι, g_T z :=
          (Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ hι_inj hu₁ hu₂ heq)).symm
      _ ≤ ∑ z ∈ sphereFinset TΦ v_T R \ Λσ_T, g_T z :=
          Finset.sum_le_sum_of_subset_of_nonneg hι_sub fun _ _ _ ↦ tvDistVec_nonneg _ _
  refine hsum_le.trans (htid.trans_eq ?_)
  rw [← Real.exp_nat_mul, show (R : ℝ) * (-η / 16) = -(R : ℝ) * η / 16 by ring]

private lemma card_sphereFinset_ball_aux {W : Type*} [Fintype W]
    {GΦ : SimpleGraph W} [DecidableRel GΦ.Adj] {D k r : ℕ} (hk : k ≤ r) (v : W)
    (B : Set W) [Fintype B]
    (hB : ∀ x, x ∈ B ↔ x ∈ closedBall GΦ v r)
    (hTΦ : (GΦ.induce B).IsTree) (hΔ_T : ∀ x : B, (GΦ.induce B).degree x ≤ D) :
    (sphereFinset GΦ v k).card ≤ D ^ k := by
  classical
  let TΦ := GΦ.induce B
  let v_T : B := ⟨v, (hB v).mpr (mem_closedBall_self GΦ v r)⟩
  have hB_sub : ∀ z : W, z ∈ sphereFinset GΦ v k → z ∈ B := fun z hz ↦ by
    have hed := mem_sphereFinset_iff.mp hz
    have hreach := SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    have hdist : GΦ.dist v z = k :=
      Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans hed)
    exact (hB z).mpr (mem_closedBall.mpr ⟨hreach, hdist.le.trans hk⟩)
  have hdist_eq : ∀ z : B, TΦ.dist v_T z = GΦ.dist v z.1 := fun z ↦ by
    obtain ⟨hx_r, hx_d⟩ := mem_closedBall.mp ((hB z.1).mp z.2)
    have h1 : GΦ.dist v z.1 ≤ TΦ.dist v_T z := by
      let pT := treePath hTΦ v_T z
      rw [← length_treePath hTΦ v_T z, ← Walk.length_map (Embedding.induce B).toHom pT]
      exact SimpleGraph.dist_le (pT.map (Embedding.induce B).toHom)
    have h2 : TΦ.dist v_T z ≤ GΦ.dist v z.1 := by
      obtain ⟨p, hp⟩ := hx_r.exists_walk_length_eq_dist
      let p_ind := p.induce B fun u hu ↦ (hB u).mpr (mem_closedBall.mpr ⟨⟨p.takeUntil u hu⟩,
        (SimpleGraph.dist_le _).trans ((Walk.length_takeUntil_le_length p hu).trans (hp ▸ hx_d))⟩)
      have hlen : p_ind.length = GΦ.dist v z.1 := by
        have hm := Walk.length_map (Embedding.induce B).toHom p_ind
        rw [Walk.map_induce] at hm; exact hm.symm.trans hp
      exact (SimpleGraph.dist_le p_ind).trans_eq hlen
    exact le_antisymm h2 h1
  let ι : W → B := fun u ↦ if hu : u ∈ B then ⟨u, hu⟩ else v_T
  have hι_eq : ∀ {u} (hu : u ∈ sphereFinset GΦ v k), ι u = ⟨u, hB_sub u hu⟩ := fun hu ↦ by
    dsimp only [ι]; simp only [hB_sub _ hu, ↓reduceDIte]
  have hι_inj : Set.InjOn ι (sphereFinset GΦ v k) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    rw [hι_eq hu₁, hι_eq hu₂] at heq; exact congrArg Subtype.val heq
  have hι_sub : (sphereFinset GΦ v k).image ι ⊆ sphere TΦ v_T k := fun z hz ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    rw [hι_eq hu, mem_sphere]
    have hed := mem_sphereFinset_iff.mp hu
    have hreach := SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    have hdist : GΦ.dist v u = k :=
      Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans hed)
    exact ⟨⟨treePath hTΦ v_T _⟩, by rw [hdist_eq]; exact hdist⟩
  calc (sphereFinset GΦ v k).card
      = ((sphereFinset GΦ v k).image ι).card := (Finset.card_image_of_injOn hι_inj).symm
    _ ≤ (sphere TΦ v_T k).card := Finset.card_le_card hι_sub
    _ ≤ D ^ k := card_sphere_le_pow hΔ_T v_T k

/-- Cardinality of `sphereFinset GΦ v k` is at most `D ^ k` inside a degree-`D` tree ball. -/
lemma card_sphereFinset_ball_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q D k r : ℕ} (hk : k ≤ r)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D) :
    (sphereFinset (G.induce (Φ.verts : Set V)) v k).card ≤ D ^ k := by
  let GΦ := G.induce (Φ.verts : Set V)
  let B : Set Φ.verts := (closedBall GΦ v r : Set Φ.verts)
  exact card_sphereFinset_ball_aux hk v B (fun _ ↦ Iff.rfl) (isTree_induce_closedBall_sub v r hT)
    fun x ↦ (degree_induce_le_inst B x).trans ((degree_induce_le_inst (Φ.verts : Set V) x.1).trans
      (hdeg x.1.1 (mem_closedBall_of_mem_induce x.2)))

private lemma local_tid_on_tree_of_params {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q D R r : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hD_lb : 112 / η ^ 2 ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ (1 + η / 3) * d) (hq : (1 + η) * d ≤ (q : ℝ))
    (hR4 : 4 ≤ R) (hRr : R + 3 ≤ r)
    (hC_bd : localConstC η D * Real.exp (-(R : ℝ) * η / 16) ≤
      (1 / 2 : ℝ) * Real.exp (-localKappa η * (R : ℝ)))
    (hDr_bd : (D : ℝ) ^ R * localConstC η D * Real.exp (-(r : ℝ) * η / 16) ≤
      (1 / 2 : ℝ) * Real.exp (-localKappa η * (R : ℝ)))
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 r : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 r, G.degree x ≤ D)
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    (hπ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ π)
    {a b : Fin q}
    (ha : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v a)
    (hb : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v b) :
    ∑ u ∈ sphereFinset (G.induce (Φ.verts : Set V)) v R \ Λ,
      tvDistVec
        (listColoringMarginal (G.induce (Φ.verts : Set V)) Φ.lists (insert v Λ)
          (insertPin Λ π v a) u)
        (listColoringMarginal (G.induce (Φ.verts : Set V)) Φ.lists (insert v Λ)
          (insertPin Λ π v b) u) ≤
      Real.exp (-localKappa η * (R : ℝ)) := by
  classical
  let GΦ := G.induce (Φ.verts : Set V)
  let C := localConstC η D
  let S_r := sphereFinset GΦ v r \ Λ
  let S_R := sphereFinset GΦ v R \ Λ
  have hr3 : 3 ≤ r := by omega
  have hD_pos : 0 < D := by
    have : (112 : ℝ) < 112 / η ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hη₀)]; nlinarith [sq_nonneg η]
    exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
  have hvSr : v ∉ S_r := fun h ↦ by
    have h1 := mem_sphereFinset_iff.mp (Finset.mem_sdiff.mp h).1
    rw [SimpleGraph.edist_self] at h1
    exact absurd (Nat.cast_injective (R := ℕ∞) h1.symm) (by omega)
  have hdisj_Sr : Disjoint Λ S_r := disjoint_sdiff_self_right
  obtain ⟨_, _, hνa_nn, hνa_sum, _, _, hmix_a⟩ :=
    listColoringMarginal_insert_mixture GΦ Φ.lists hdisj_Sr hvΛ hvSr π hπ a ha
  obtain ⟨_, _, hνb_nn, hνb_sum, _, _, hmix_b⟩ :=
    listColoringMarginal_insert_mixture GΦ Φ.lists hdisj_Sr hvΛ hvSr π hπ b hb
  have htv_ab := local_tid_boundary_tv_le hη₀ hη₁ hD_lb hD_ub hq hr3 Φ v hT hdeg Λ hvΛ π hπ ha hb
  let ν_x : Fin q → (S_r → Fin q) → ℝ := fun x σ ↦
    ((pinExtensions GΦ Φ.lists (insert v (Λ ∪ S_r))
      (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x)).card : ℝ) /
    ((pinExtensions GΦ Φ.lists (insert v Λ) (insertPin Λ π v x)).card : ℝ)
  let F : Fin q → (S_r → Fin q) → Φ.verts → Fin q → ℝ := fun x σ u c ↦
    listColoringMarginal GΦ Φ.lists (insert v (Λ ∪ S_r))
      (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x) u c
  have hcol_σ : ∀ x σ, 0 < ν_x x σ →
      (pinExtensions GΦ Φ.lists (insert v (Λ ∪ S_r))
        (insertPin (Λ ∪ S_r) (mergePin Λ S_r π σ) v x)).Nonempty := fun x σ hxσ ↦ by
    rw [← Finset.card_pos]; by_contra h0
    simp only [ν_x, Nat.le_zero.mp (not_lt.mp h0), Nat.cast_zero, zero_div,
      lt_self_iff_false] at hxσ
  have hSR_card : (S_R.card : ℝ) ≤ (D : ℝ) ^ R := by
    have h1 : S_R.card ≤ (sphereFinset GΦ v R).card := Finset.card_le_card Finset.sdiff_subset
    exact_mod_cast h1.trans (card_sphereFinset_ball_le (by omega : R ≤ r) Φ v hT hdeg)
  have hoff : ∀ σ₁ σ₂ : S_r → Fin q, 0 < ν_x a σ₁ → 0 < ν_x b σ₂ →
      ∑ u ∈ S_R, tvDistVec (F a σ₁ u) (F b σ₂ u) ≤ (D : ℝ) ^ R := fun σ₁ σ₂ h1 h2 ↦ by
    have hpt : ∀ u ∈ S_R, tvDistVec (F a σ₁ u) (F b σ₂ u) ≤ 1 := fun u _ ↦
      tvDistVec_le_one (isProbDist_listColoringMarginal _ _ _ (hcol_σ a σ₁ h1) u)
        (isProbDist_listColoringMarginal _ _ _ (hcol_σ b σ₂ h2) u)
    calc ∑ u ∈ S_R, tvDistVec (F a σ₁ u) (F b σ₂ u)
        ≤ ∑ _u ∈ S_R, (1 : ℝ) := Finset.sum_le_sum hpt
      _ = (S_R.card : ℝ) := by simp
      _ ≤ (D : ℝ) ^ R := hSR_card
  have hdiag : ∀ σ : S_r → Fin q, 0 < min (ν_x a σ) (ν_x b σ) →
      ∑ u ∈ S_R, tvDistVec (F a σ u) (F b σ u) ≤ C * Real.exp (-(R : ℝ) * η / 16) :=
    fun σ hmin ↦ local_tid_ball_diag_sum hη₀ hη₁ hD_lb hD_ub hq (by omega) (by omega)
      Φ v hT hdeg Λ hvΛ π σ
      (hcol_σ a σ (lt_of_lt_of_le hmin (min_le_left _ _)))
      (hcol_σ b σ (lt_of_lt_of_le hmin (min_le_right _ _)))
  have hmix_bd := sum_tvDistVec_mixture_le (U := S_R) (F₁ := F a) (F₂ := F b)
    hνa_nn hνa_sum hνb_nn hνb_sum (M_diag := C * Real.exp (-(R : ℝ) * η / 16))
    (M_off := (D : ℝ) ^ R)
    (mul_nonneg (localConstC_pos hη₀ hD_pos).le (Real.exp_pos _).le) hdiag hoff
  calc ∑ u ∈ S_R,
        tvDistVec (listColoringMarginal GΦ Φ.lists (insert v Λ) (insertPin Λ π v a) u)
          (listColoringMarginal GΦ Φ.lists (insert v Λ) (insertPin Λ π v b) u)
      = ∑ u ∈ S_R, tvDistVec (fun c ↦ ∑ σ, ν_x a σ * F a σ u c)
          (fun c ↦ ∑ σ, ν_x b σ * F b σ u c) := Finset.sum_congr rfl fun u _ ↦ by
            congr 1 <;> ext c <;> [exact hmix_a u c; exact hmix_b u c]
    _ ≤ C * Real.exp (-(R : ℝ) * η / 16) + tvDistVec (ν_x a) (ν_x b) * (D : ℝ) ^ R := hmix_bd
    _ ≤ C * Real.exp (-(R : ℝ) * η / 16) + (C * Real.exp (-(r : ℝ) * η / 16)) * (D : ℝ) ^ R := by
        gcongr
    _ ≤ (1 / 2 : ℝ) * Real.exp (-localKappa η * (R : ℝ)) +
          (1 / 2 : ℝ) * Real.exp (-localKappa η * (R : ℝ)) := by linarith [hC_bd, hDr_bd]
    _ = Real.exp (-localKappa η * (R : ℝ)) := by ring

/-- Local total influence decay on a tree-like neighborhood (`cor:local-TID-on-tree` for fixed
scales `localScaleR η d`, `localScaler η d`, and arbitrary finite vertex type `V`). -/
theorem local_tid_on_tree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ)) (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 (localScaler η d) : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 (localScaler η d), G.degree x ≤ erCutoffD η d)
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    (hπ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ π)
    {a b : Fin q}
    (ha : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v a)
    (hb : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists Λ π v b) :
    ∑ u ∈ sphereFinset (G.induce (Φ.verts : Set V)) v (localScaleR η d) \ Λ,
      tvDistVec
        (listColoringMarginal (G.induce (Φ.verts : Set V)) Φ.lists (insert v Λ)
          (insertPin Λ π v a) u)
        (listColoringMarginal (G.induce (Φ.verts : Set V)) Φ.lists (insert v Λ)
          (insertPin Λ π v b) u) ≤
      Real.exp (-localKappa η * (localScaleR η d : ℝ)) := by
  obtain ⟨hD_lb, hD_ub, _, _, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  obtain ⟨hR4, hRr, hC_bd, hDr_bd, _⟩ := localScaleR_bounds hη₀ hη₁ hd
  exact local_tid_on_tree_of_params hη₀ hη₁ hD_lb hD_ub hq hR4 hRr hC_bd hDr_bd
    Φ v hT hdeg Λ hvΛ π hπ ha hb

/-- Specialization of `local_tid_on_tree` to graphs on `Fin n` avoiding `highDegVerts`. -/
theorem local_tid_on_tree_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {η d : ℝ} {q : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ)) (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 (localScaler η d) : Set (Fin n))).IsTree)
    (hHD : Disjoint (closedBall G v.1 (localScaler η d)) (highDegVerts G (erCutoffD η d)))
    (Λ : Finset Φ.verts) (hvΛ : v ∉ Λ) (π : Λ → Fin q)
    (hπ : IsFeasiblePinning (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π)
    {a b : Fin q}
    (ha : IsFeasibleColor (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π v a)
    (hb : IsFeasibleColor (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π v b) :
    ∑ u ∈ sphereFinset (G.induce (Φ.verts : Set (Fin n))) v (localScaleR η d) \ Λ,
      tvDistVec
        (listColoringMarginal (G.induce (Φ.verts : Set (Fin n))) Φ.lists (insert v Λ)
          (insertPin Λ π v a) u)
        (listColoringMarginal (G.induce (Φ.verts : Set (Fin n))) Φ.lists (insert v Λ)
          (insertPin Λ π v b) u) ≤
      Real.exp (-localKappa η * (localScaleR η d : ℝ)) :=
  local_tid_on_tree hη₀ hη₁ hd hq Φ v hT
    (fun _ hx ↦ not_lt.mp fun hlt ↦ Finset.disjoint_left.mp hHD hx
      (mem_highDegVerts_degree.mpr hlt))
    Λ hvΛ π hπ ha hb

/-- Local total influence decay on tree-like neighborhoods (`cor:local-TID-on-tree`):
for every `η ∈ (0, 1)`, there exist `κ > 0`, `ρ ∈ (0, 1)`, `C_R, C_r > 0`, and `d₀ > 1` such that
for all `d ≥ d₀`, scales `R ≤ C_R ln d` and `r ≤ C_r (ln d)²` satisfy `eq:local-decay-parameter`
and the local TID bound on every list-coloring instance whose `r`-ball is a tree disjoint from
`highDegVerts G (erCutoffD η d)`. -/
theorem cor_local_tid_on_tree {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ κ ρ C_R C_r d₀ : ℝ, 0 < κ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C_R ∧ 0 < C_r ∧ 1 < d₀ ∧
      ∀ d : ℝ, d₀ ≤ d →
        ∃ R r : ℕ, 4 ≤ R ∧ R + 3 ≤ r ∧
          (R : ℝ) ≤ C_R * Real.log d ∧ (r : ℝ) ≤ C_r * (Real.log d) ^ 2 ∧
          4 * (R : ℝ) * Real.exp (-κ * (R : ℝ)) * ρ ^ (-(R : ℝ)) *
            harmonicReal ((erCutoffD η d) ^ R) ≤ 1 ∧
          ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {q : ℕ},
            (1 + η) * d ≤ (q : ℝ) → ∀ (Φ : FeasibleListInstance G q) (v : Φ.verts),
              (G.induce (closedBall G v.1 r : Set (Fin n))).IsTree →
              Disjoint (closedBall G v.1 r) (highDegVerts G (erCutoffD η d)) →
              ∀ (Λ : Finset Φ.verts), v ∉ Λ → ∀ (π : Λ → Fin q),
                IsFeasiblePinning (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π →
                ∀ {a b : Fin q},
                  IsFeasibleColor (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π v a →
                  IsFeasibleColor (G.induce (Φ.verts : Set (Fin n))) Φ.lists Λ π v b →
                  ∑ u ∈ sphereFinset (G.induce (Φ.verts : Set (Fin n))) v R \ Λ,
                    tvDistVec
                      (listColoringMarginal (G.induce (Φ.verts : Set (Fin n))) Φ.lists
                        (insert v Λ) (insertPin Λ π v a) u)
                      (listColoringMarginal (G.induce (Φ.verts : Set (Fin n))) Φ.lists
                        (insert v Λ) (insertPin Λ π v b) u) ≤
                    Real.exp (-κ * (R : ℝ)) := by
  obtain ⟨C_R, C_r, hCR, hCr, hscales⟩ := localScales_log_bounds hη₀ hη₁
  refine ⟨localKappa η, localRho η, C_R, C_r, localThresholdD η, localKappa_pos hη₀,
    localRho_pos η, localRho_lt_one hη₀, hCR, hCr, localThresholdD_gt_one hη₀ hη₁,
    fun d hd ↦ ?_⟩
  obtain ⟨hR_le, hr_le⟩ := hscales d hd
  exact ⟨localScaleR η d, localScaler η d, four_le_localScaleR η d,
    localScaleR_add_three_le_localScaler η d, hR_le, hr_le,
    local_decay_parameter_le hη₀ hη₁ hd,
    fun _ _ _ _ hq Φ v hT hHD Λ hvΛ π hπ _ _ ha hb ↦
      local_tid_on_tree_fin hη₀ hη₁ hd hq Φ v hT hHD Λ hvΛ π hπ ha hb⟩

end LocalEmbedding

end Papers.arxiv_2610_25391
