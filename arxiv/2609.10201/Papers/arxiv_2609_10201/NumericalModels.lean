module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2609_10201.KLConvergence

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Numerical Models and 12-Bus Radial Feeder Case Studies

Formalizes Section VI.A–C (`subsec:num_setup`, `subsec:exp_discrete`, `rem:num_scope_disc`,
`subsec:exp_smooth`) and Appendix H.1–H.4, H.6 (`app:numerical_details`,
`app:tracking_calculations`) of `arXiv:2609.10201v2` under standard Lean axioms.

## Main declarations

- **12-bus radial feeder & communication graph (`subsec:num_setup`, Appendix H.1)**:
  `feederEdges12`, `feederGraph12`, `feederGraph12_edgeFinset_card`, `controllableBuses`,
  `feederHopDist`, `feederGraph12_connected`, `feederGraph12_dist_eq_feederHopDist`, `commGraph4`,
  `commGraph4_adj_iff_dist`, `commGraph4_connected`, `commGraph4_edgeFinset_card`,
  `commGraph4_lapMatrix_eigenvalues_le_four`, `commGraph4_dliContractionFactor_lt_one`,
  `commGraph4_dliContractionFactor_le`.
- **Experiment A (`subsec:exp_discrete`, `rem:num_scope_disc`, Appendix H.2, H.6)**:
  `expAPartition`, `expACosts`, `expAShortfall`, `expAObjective`, `expAPureMixingInit`,
  `expAPureMixingStep`, `expAPureMixingFixedPoint`, `expAPureMixingInit_mean`,
  `expAPureMixingStep_sum`, `expAPureMixing_fixed_point`, `expAPureMixing_infeasible`,
  `expARepairStep`, `expAOptimalSol`, `expARepairStep_zero`,
  `expAOptimalSol_feasible_and_objective`, `expARepairStep_fixed_point`, `expA_tracking_bound`,
  `expA_finite_horizon_tracking`.
- **Experiment B (`subsec:exp_smooth`, Appendix H.3–H.4, H.6)**:
  `expBPartition`, `expBPartition_def`, `expBPartition_blockDim`, `expBPartition_idx`, `expBX`,
  `expBX_def`, `expBX_apply`, `expBX_pos`, `expBXCLM`, `expBV0`, `expBV0_def`, `expBGamma`,
  `expBGamma_def`, `expBVoltage`, `expBResidual`, `expBObjective`, `expBObjective_def`,
  `expBGrad`, `expBBlockGrad`, `expBUBlock`, `expBU`, `expBLBound`, `expBLBound_def`,
  `expBX_opNorm_sq_le`, `expBLBound_le`, `norm_expBX_transpose_mulVec_le`,
  `expBGrad_lipschitz`, `expBBlockGrad_lipschitz`, `expBUBlock_properties`,
  `expBU_isSemialgebraic`, `expBObjective_contDiff_and_grad`,
  `expBObjective_isSemialgebraicMap`, `expB_theorem2_small_gain`, `expB_descent_margins`,
  `expB_small_gain_trajectory`, `expB_theorem4_kl_convergence`, `expB_cor3_summed_absorption`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  Section VI.A–C (`subsec:num_setup`, `subsec:exp_discrete`, `rem:num_scope_disc`,
  `subsec:exp_smooth`) and Appendix H.1–H.4, H.6 (`app:numerical_details`,
  `app:tracking_calculations`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix InnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_10201

/-! ### Section VI.A & Appendix H.1: 12-bus radial feeder and communication graph -/

/-- The 11 undirected edges of the 12-bus radial feeder (0-indexed on `Fin 12`), corresponding
to `(1,2),(2,3),(3,4),(4,5),(3,6),(6,7),(4,8),(5,9),(9,10),(2,11),(11,12)`. -/
def feederEdges12 : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (5, 6), (3, 7), (4, 8), (8, 9), (1, 10), (10, 11)]

/-- The 12-bus radial physical feeder graph (`subsec:num_setup`, Appendix H.1). -/
def feederGraph12 : SimpleGraph (Fin 12) where
  Adj u v := (u, v) ∈ feederEdges12 ∨ (v, u) ∈ feederEdges12
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFeederGraph12Adj : DecidableRel feederGraph12.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ feederEdges12 ∨ (v, u) ∈ feederEdges12))

/-- Number of edges in the 12-bus radial feeder tree (`11`). -/
theorem feederGraph12_edgeFinset_card : feederGraph12.edgeFinset.card = 11 := by
  decide

/-- The four controllable actuator buses `(b_1, b_2, b_3, b_4) = (3, 6, 9, 12)` in 0-indexed
`Fin 12` coordinates: `![2, 5, 8, 11]`. -/
def controllableBuses : Fin 4 → Fin 12 := ![2, 5, 8, 11]

/-- Exact shortest-path hop distance table on the 12-bus radial feeder tree. -/
def feederHopDist : Fin 12 → Fin 12 → ℕ :=
  ![![0, 1, 2, 3, 4, 3, 4, 4, 5, 6, 2, 3],
    ![1, 0, 1, 2, 3, 2, 3, 3, 4, 5, 1, 2],
    ![2, 1, 0, 1, 2, 1, 2, 2, 3, 4, 2, 3],
    ![3, 2, 1, 0, 1, 2, 3, 1, 2, 3, 3, 4],
    ![4, 3, 2, 1, 0, 3, 4, 2, 1, 2, 4, 5],
    ![3, 2, 1, 2, 3, 0, 1, 3, 4, 5, 3, 4],
    ![4, 3, 2, 3, 4, 1, 0, 4, 5, 6, 4, 5],
    ![4, 3, 2, 1, 2, 3, 4, 0, 3, 4, 4, 5],
    ![5, 4, 3, 2, 1, 4, 5, 3, 0, 1, 5, 6],
    ![6, 5, 4, 3, 2, 5, 6, 4, 1, 0, 6, 7],
    ![2, 1, 2, 3, 4, 3, 4, 4, 5, 6, 0, 1],
    ![3, 2, 3, 4, 5, 4, 5, 5, 6, 7, 1, 0]]

private lemma feederHopDist_le_walk_length {u v : Fin 12} (p : feederGraph12.Walk u v) :
    feederHopDist u v ≤ p.length := by
  induction p with
  | nil =>
    have h0 : ∀ x : Fin 12, feederHopDist x x = 0 := by decide
    simp [h0]
  | @cons a b c hab _ ih =>
    have hstep : ∀ x y z : Fin 12, feederGraph12.Adj x y →
        feederHopDist x z ≤ feederHopDist y z + 1 := by decide
    exact (hstep a b c hab).trans (Nat.add_le_add_right ih 1)

private lemma feederGraph12_dist_le_of_eq (d : ℕ) :
    ∀ u v : Fin 12, feederHopDist u v = d →
      feederGraph12.Reachable u v ∧ feederGraph12.dist u v ≤ d := by
  induction d with
  | zero =>
    intro u v h0
    have huv : u = v := by
      revert u v h0
      decide
    subst huv
    exact ⟨SimpleGraph.Reachable.refl u, by simp⟩
  | succ d ih =>
    intro u v hd
    have hstep : ∀ x y : Fin 12, feederHopDist x y = d + 1 →
        ∃ w : Fin 12, feederHopDist x w = d ∧ feederGraph12.Adj w y := by
      intro x y hxy
      have hex : ∀ a b : Fin 12, 0 < feederHopDist a b →
          ∃ w : Fin 12, feederHopDist a w + 1 = feederHopDist a b ∧ feederGraph12.Adj w b := by
        decide
      obtain ⟨w, hw1, hw2⟩ := hex x y (by omega)
      exact ⟨w, by omega, hw2⟩
    obtain ⟨w, hwd, hwy⟩ := hstep u v hd
    obtain ⟨hreach, hdist⟩ := ih u w hwd
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    refine ⟨hreach.trans hwy.reachable, ?_⟩
    exact (SimpleGraph.dist_le (p.append (SimpleGraph.Walk.cons hwy .nil))).trans
      (by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]; omega)

/-- The 12-bus radial feeder `feederGraph12` is connected. -/
theorem feederGraph12_connected : feederGraph12.Connected where
  preconnected u v := (feederGraph12_dist_le_of_eq (feederHopDist u v) u v rfl).1
  nonempty := ⟨0⟩

/-- Graph shortest-path distance on `feederGraph12` coincides with `feederHopDist`. -/
theorem feederGraph12_dist_eq_feederHopDist (u v : Fin 12) :
    feederGraph12.dist u v = feederHopDist u v := by
  obtain ⟨hreach, hle⟩ := feederGraph12_dist_le_of_eq (feederHopDist u v) u v rfl
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  exact feederHopDist_le_walk_length p

/-- Communication graph $\mathcal G_c$ on `Fin 4` connecting distinct controllable buses within
feeder hop distance $h_c = 4$, forming the diamond graph $K_4 - e$ with 5 edges
`(0,1), (0,2), (0,3), (1,2), (1,3)`. -/
def commGraph4 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ feederHopDist (controllableBuses i) (controllableBuses j) ≤ 4
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    have hsym : ∀ a b : Fin 4,
        feederHopDist (controllableBuses a) (controllableBuses b) =
          feederHopDist (controllableBuses b) (controllableBuses a) := by decide
    rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelCommGraph4Adj : DecidableRel commGraph4.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ feederHopDist (controllableBuses i) (controllableBuses j) ≤ 4))

/-- Characterization of `commGraph4.Adj` in terms of `feederGraph12.dist` (`h_c = 4`). -/
theorem commGraph4_adj_iff_dist (i j : Fin 4) :
    commGraph4.Adj i j ↔
      i ≠ j ∧ feederGraph12.dist (controllableBuses i) (controllableBuses j) ≤ 4 := by
  rw [feederGraph12_dist_eq_feederHopDist]
  rfl

/-- The communication graph `commGraph4` is connected. -/
theorem commGraph4_connected : commGraph4.Connected where
  preconnected i j := by
    have hadj0 : ∀ a : Fin 4, a ≠ 0 → commGraph4.Adj 0 a := by decide
    have hr0 : ∀ a : Fin 4, commGraph4.Reachable 0 a := fun a ↦ by
      by_cases ha : a = 0
      · subst ha; exact SimpleGraph.Reachable.refl 0
      · exact (hadj0 a ha).reachable
    exact (hr0 i).symm.trans (hr0 j)
  nonempty := ⟨0⟩

/-- The communication graph `commGraph4` has $|\mathcal E_c| = 5$ edges. -/
theorem commGraph4_edgeFinset_card : commGraph4.edgeFinset.card = 5 := by
  decide

private lemma commGraph4_lapMatrix_mulVec (x : Fin 4 → ℝ) :
    commGraph4.lapMatrix ℝ *ᵥ x =
      ![3 * x 0 - x 1 - x 2 - x 3,
        3 * x 1 - x 0 - x 2 - x 3,
        2 * x 2 - x 0 - x 1,
        2 * x 3 - x 0 - x 1] := by
  ext i
  rw [SimpleGraph.lapMatrix_mulVec_apply']
  have hn0 : commGraph4.neighborFinset 0 = {1, 2, 3} := by decide
  have hn1 : commGraph4.neighborFinset 1 = {0, 2, 3} := by decide
  have hn2 : commGraph4.neighborFinset 2 = {0, 1} := by decide
  have hn3 : commGraph4.neighborFinset 3 = {0, 1} := by decide
  fin_cases i <;> simp [hn0, hn1, hn2, hn3] <;> ring

private lemma commGraph4_four_sub_lapMatrix_quad_nonneg (x : Fin 4 → ℝ) :
    0 ≤ x ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - commGraph4.lapMatrix ℝ) *ᵥ x) := by
  have hquad :
      x ⬝ᵥ (((4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - commGraph4.lapMatrix ℝ) *ᵥ x) =
        (x 0 + x 1 + x 2 + x 3) ^ 2 + (x 2 - x 3) ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, commGraph4_lapMatrix_mulVec]
    simp only [dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hquad]
  positivity

/-- Every eigenvalue of the communication graph Laplacian $L_c$ satisfies $\lambda_i(L_c) \le 4$
($\lambda_{\max}(L_c) = 4$, Appendix H.1). -/
theorem commGraph4_lapMatrix_eigenvalues_le_four (i : Fin 4) :
    (lapMatrix_isHermitian commGraph4).eigenvalues i ≤ 4 := by
  let hL := lapMatrix_isHermitian commGraph4
  let v : EuclideanSpace ℝ (Fin 4) := hL.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hL.eigenvectorBasis.orthonormal.1 i
  have hv_sq : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← inner_toEucl]
    change ⟪v, v⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hLv : commGraph4.lapMatrix ℝ *ᵥ v.ofLp = hL.eigenvalues i • v.ofLp :=
    hL.mulVec_eigenvectorBasis i
  have hnonneg := commGraph4_four_sub_lapMatrix_quad_nonneg v.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, hLv, dotProduct_smul, hv_sq, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    at hnonneg
  linarith

/-- With inner diffusion gain $\alpha = 0.249$, $\alpha \lambda_i(L_c) < 1$ for every $i$, so
Lemma 1 yields strict contraction $\sigma = \|\mathbf A_{\mathrm{sys}}\|_2 < 1$ for any selector
partition of dimension $d$. -/
theorem commGraph4_dliContractionFactor_lt_one {d : ℕ} (P : SelectorPartition 4 d) :
    dliContractionFactor commGraph4 P 0.249 < 1 := by
  refine dliContractionFactor_lt_one (by omega) commGraph4_connected P (by norm_num) fun i ↦ ?_
  have hle := commGraph4_lapMatrix_eigenvalues_le_four i
  linarith

private lemma groundedDiffusionMat_commGraph4_mulVec (i : Fin 4) (x : Fin 4 → ℝ) :
    groundedDiffusionMat commGraph4 0.249 i *ᵥ x =
      fun a ↦ x a - 0.249 * (commGraph4.lapMatrix ℝ *ᵥ x) a - if i = a then x i else 0 := by
  ext a
  rw [groundedDiffusionMat_def, diffusionMat_def, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
  by_cases hia : i = a
  · subst hia
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp [hia]

private lemma groundedDiffusionMat_commGraph4_quad_zero (x : Fin 4 → ℝ) :
    ∑ a : Fin 4, ((groundedDiffusionMat commGraph4 0.249 0 *ᵥ x) a) ^ 2 ≤
      (0.902 : ℝ) ^ 2 * ∑ a : Fin 4, (x a) ^ 2 := by
  rw [groundedDiffusionMat_commGraph4_mulVec, commGraph4_lapMatrix_mulVec]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, zero_ne_one, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsos :
      0 ≤ (1 / 16 : ℝ) * (x 0 - (1 / 64 : ℝ) * (x 1 + x 2 + x 3)) ^ 2 +
        (1 / 2 : ℝ) * (x 1 - (1 / 2 : ℝ) * (x 2 + x 3)) ^ 2 +
        (1 / 4 : ℝ) * (x 2 - x 3) ^ 2 +
        (1 / 20 : ℝ) * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
    positivity
  have h1 : 0 ≤ (x 0 - (x 1 + x 2 + x 3)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 1 - (x 2 + x 3)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (x 2 + x 3) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  have h5 : 0 ≤ x 1 ^ 2 := sq_nonneg _
  have h6 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have h7 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  ring_nf at hsos h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith

private lemma groundedDiffusionMat_commGraph4_quad_one (x : Fin 4 → ℝ) :
    ∑ a : Fin 4, ((groundedDiffusionMat commGraph4 0.249 1 *ᵥ x) a) ^ 2 ≤
      (0.902 : ℝ) ^ 2 * ∑ a : Fin 4, (x a) ^ 2 := by
  have hswap := groundedDiffusionMat_commGraph4_quad_zero ![x 1, x 0, x 2, x 3]
  rw [groundedDiffusionMat_commGraph4_mulVec, commGraph4_lapMatrix_mulVec] at hswap ⊢
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hswap ⊢
  linarith

private lemma groundedDiffusionMat_commGraph4_quad_two (x : Fin 4 → ℝ) :
    ∑ a : Fin 4, ((groundedDiffusionMat commGraph4 0.249 2 *ᵥ x) a) ^ 2 ≤
      (0.902 : ℝ) ^ 2 * ∑ a : Fin 4, (x a) ^ 2 := by
  rw [groundedDiffusionMat_commGraph4_mulVec, commGraph4_lapMatrix_mulVec]
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsos :
      0 ≤ (1 / 4 : ℝ) * (x 0 - x 1) ^ 2 +
        (5 / 16 : ℝ) * (x 0 - (4 / 5 : ℝ) * x 3) ^ 2 +
        (5 / 16 : ℝ) * (x 1 - (4 / 5 : ℝ) * x 3) ^ 2 +
        (43 / 100 : ℝ) * (x 2 - (7 / 25 : ℝ) * x 3) ^ 2 := by
    positivity
  have h0 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
  have h1a : 0 ≤ (x 0 - x 2) ^ 2 := sq_nonneg _
  have h1b : 0 ≤ (x 1 - x 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 0 + x 3) ^ 2 := sq_nonneg _
  have h2' : 0 ≤ (x 1 + x 3) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ x 2 ^ 2 := sq_nonneg _
  have h4 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  have h5 : 0 ≤ (x 2 - x 3) ^ 2 := sq_nonneg _
  ring_nf at hsos h0 h1a h1b h2 h2' h3 h4 h5 ⊢
  linarith

private lemma groundedDiffusionMat_commGraph4_quad_three (x : Fin 4 → ℝ) :
    ∑ a : Fin 4, ((groundedDiffusionMat commGraph4 0.249 3 *ᵥ x) a) ^ 2 ≤
      (0.902 : ℝ) ^ 2 * ∑ a : Fin 4, (x a) ^ 2 := by
  have hswap := groundedDiffusionMat_commGraph4_quad_two ![x 0, x 1, x 3, x 2]
  rw [groundedDiffusionMat_commGraph4_mulVec, commGraph4_lapMatrix_mulVec] at hswap ⊢
  simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hswap ⊢
  linarith

private lemma groundedDiffusionMat_commGraph4_norm_le (i : Fin 4) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i)‖ ≤ 0.902 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i) x‖ ^ 2 ≤
        (0.902 * ‖x‖) ^ 2 := by
    have hlhs :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i) x‖ ^ 2 =
          ∑ a : Fin 4, ((groundedDiffusionMat commGraph4 0.249 i *ᵥ x.ofLp) a) ^ 2 := by
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i) x =
          toEucl (groundedDiffusionMat commGraph4 0.249 i *ᵥ x.ofLp) := rfl
      rw [h1, norm_toEucl_sq]
    have hrhs : (0.902 * ‖x‖) ^ 2 = (0.902 : ℝ) ^ 2 * ∑ a : Fin 4, (x.ofLp a) ^ 2 := by
      have hx : ‖x‖ ^ 2 = ∑ a : Fin 4, (x.ofLp a) ^ 2 := norm_toEucl_sq x.ofLp
      rw [mul_pow, hx]
    rw [hlhs, hrhs]
    fin_cases i
    · exact groundedDiffusionMat_commGraph4_quad_zero x.ofLp
    · exact groundedDiffusionMat_commGraph4_quad_one x.ofLp
    · exact groundedDiffusionMat_commGraph4_quad_two x.ofLp
    · exact groundedDiffusionMat_commGraph4_quad_three x.ofLp
  have h1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i) x‖ :=
    norm_nonneg _
  have h2 : 0 ≤ 0.902 * ‖x‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith

/-- Quantitative upper bound $\sigma = \|\mathbf A_{\mathrm{sys}}\|_2 \le 0.902$ on `commGraph4`
with $\alpha = 0.249$ for any selector partition `P` (`subsec:num_setup`, Remark 3). -/
theorem commGraph4_dliContractionFactor_le {d : ℕ} (P : SelectorPartition 4 d) :
    dliContractionFactor commGraph4 P 0.249 ≤ 0.902 := by
  rw [dliContractionFactor_eq_sup_grounded]
  have hle :
      (Finset.univ.filter fun i : Fin 4 ↦ 0 < P.blockDim i).sup
        (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (groundedDiffusionMat commGraph4 0.249 i)‖₊) ≤
      ⟨0.902, by norm_num⟩ :=
    Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (groundedDiffusionMat_commGraph4_norm_le i)
  exact NNReal.coe_le_coe.mpr hle

/-! ### Section VI.B & Appendix H.2, H.6: Experiment A (Binary demand satisfaction) -/

/-- Selector partition for Experiment A (`M = 4` scalar binary decisions, `d = 4`). -/
def expAPartition : SelectorPartition 4 4 :=
  SelectorPartition.ofBlockDim (![1, 1, 1, 1] : Fin 4 → ℕ)

/-- Activation costs $\kappa = [1, 2, 6, 12]$ in Experiment A (`subsec:exp_discrete`). -/
def expACosts : Fin 4 → ℝ := ![1, 2, 6, 12]

/-- Demand shortfall $h(u) := D - \mathbf 1^\top u$ with $D = 3$ in Experiment A. -/
def expAShortfall (u : Fin 4 → ℝ) : ℝ :=
  3 - ∑ i : Fin 4, u i

/-- Diagnostic objective $J(u) := \sum_{i=1}^4 \kappa_i u_i + \lambda_c [h(u)]_+^2$ with
$\lambda_c = 50$ in Experiment A (`subsec:exp_discrete`). -/
def expAObjective (u : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, expACosts i * u i) + 50 * max (expAShortfall u) 0 ^ 2

/-- Pure-mixing baseline initialization $x^0 = [1, 0.7, 0.1, 0.088]^\top$ (Appendix H.2). -/
def expAPureMixingInit : Fin 4 → ℝ := ![1, 0.7, 0.1, 0.088]

/-- Pure-mixing baseline step $x^{k+1} = W x^k$ with $W = I_4 - 0.249 L_c$ without
selector-partitioned source innovations. -/
def expAPureMixingStep (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  diffusionMat commGraph4 0.249 *ᵥ x

/-- Fractional mean-field fixed point $x^\infty = 0.472\,\mathbf 1$ of the pure-mixing baseline
(`subsec:exp_discrete`). -/
def expAPureMixingFixedPoint : Fin 4 → ℝ := fun _ ↦ 0.472

/-- The pure-mixing initialization `expAPureMixingInit` has coordinate mean `0.472`. -/
theorem expAPureMixingInit_mean : (∑ i : Fin 4, expAPureMixingInit i) / 4 = 0.472 := by
  simp [expAPureMixingInit, Fin.sum_univ_four]
  norm_num

/-- The pure-mixing operator preserves the sum of coordinates (doubly stochastic mixing). -/
theorem expAPureMixingStep_sum (x : Fin 4 → ℝ) :
    ∑ i : Fin 4, expAPureMixingStep x i = ∑ i : Fin 4, x i := by
  rw [expAPureMixingStep, diffusionMat_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, commGraph4_lapMatrix_mulVec]
  simp only [Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `expAPureMixingFixedPoint` ($0.472\,\mathbf 1$) is a fixed point of `expAPureMixingStep`. -/
theorem expAPureMixing_fixed_point :
    expAPureMixingStep expAPureMixingFixedPoint = expAPureMixingFixedPoint := by
  ext i
  rw [expAPureMixingStep, diffusionMat_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, commGraph4_lapMatrix_mulVec]
  fin_cases i <;> simp [expAPureMixingFixedPoint] <;> norm_num

/-- The pure-mixing fixed point $x^\infty = 0.472\,\mathbf 1$ violates the demand constraint with
$[h(x^\infty)]_+ = 1.112 > 0$. -/
theorem expAPureMixing_infeasible :
    0 < expAShortfall expAPureMixingFixedPoint ∧
      max (expAShortfall expAPureMixingFixedPoint) 0 = 1.112 := by
  have hshort : expAShortfall expAPureMixingFixedPoint = 1.112 := by
    simp only [expAShortfall, expAPureMixingFixedPoint, Fin.sum_univ_four]
    norm_num
  rw [hshort]
  exact ⟨by norm_num, max_eq_left (by norm_num)⟩

/-- Simultaneous write-authority-constrained greedy binary repair step (`eq:binary_repair`,
Appendix H.2). -/
noncomputable def expARepairStep (u : Fin 4 → ℝ) (s : Fin 4 × Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  let hatU : Fin 4 → ℕ := fun j ↦
    if j = i then (if (1 / 2 : ℝ) ≤ u i then 1 else 0)
    else (if (1 / 2 : ℝ) ≤ s (i, j) then 1 else 0)
  let shortfall : ℕ := 3 - ∑ j : Fin 4, hatU j
  let betterCount : ℕ :=
    (Finset.univ.filter fun l : Fin 4 ↦
      hatU l = 0 ∧ (expACosts l < expACosts i ∨ (expACosts l = expACosts i ∧ l < i))).card
  if u i = 1 ∨ (hatU i = 0 ∧ betterCount < shortfall) then 1 else 0

/-- Optimal feasible binary solution $u^\star = [1, 1, 1, 0]^\top$ in Experiment A. -/
def expAOptimalSol : Fin 4 → ℝ := ![1, 1, 1, 0]

/-- From $u^0 = \mathbf 0$ and $\mathbf s^{0,T} = \mathbf 0$, one application of `expARepairStep`
recovers $u^1 = [1, 1, 1, 0]^\top$. -/
theorem expARepairStep_zero : expARepairStep 0 0 = expAOptimalSol := by
  ext i
  rw [expARepairStep, expAOptimalSol]
  fin_cases i <;>
    simp only [Finset.card_filter, Fin.sum_univ_four, Pi.zero_apply] <;>
    norm_num [expACosts]

/-- `expAOptimalSol` is feasible ($h(u^\star) = 0$ and $[h(u^\star)]_+ = 0$) with objective
$J(u^\star) = 9$. -/
theorem expAOptimalSol_feasible_and_objective :
    expAShortfall expAOptimalSol = 0 ∧
      max (expAShortfall expAOptimalSol) 0 = 0 ∧
      expAObjective expAOptimalSol = 9 := by
  have hshort : expAShortfall expAOptimalSol = 0 := by
    simp [expAShortfall, expAOptimalSol, Fin.sum_univ_four]
    norm_num
  refine ⟨hshort, ?_, ?_⟩
  · rw [hshort]; exact max_eq_left le_rfl
  · simp [expAObjective, expAShortfall, expACosts, expAOptimalSol, Fin.sum_univ_four]
    norm_num

/-- `expAOptimalSol` is a fixed point of `expARepairStep` once consensus
$\mathbf 1_4 \otimes u^\star$ is assembled. -/
theorem expARepairStep_fixed_point :
    expARepairStep expAOptimalSol (consensusStack 4 expAOptimalSol) = expAOptimalSol := by
  ext i
  rw [expARepairStep, expAOptimalSol, consensusStack_def]
  fin_cases i <;>
    simp only [Finset.card_filter, Fin.sum_univ_four] <;>
    norm_num [expACosts]

/-- **Experiment A asymptotic tracking bound (`rem:num_scope_disc`, Corollary 1)**: For any
outer sequence $u^k$ with $\|\Delta u^k\|_2 \le \bar\Delta = \sqrt 4 = 2$, Corollary 1 with
$T = 25$ and $\alpha = 0.249$ gives $\limsup_{k\to\infty}\|\mathbf e^{k,25}\|_2 \le 0.329$. -/
theorem expA_tracking_bound (u : ℕ → ∀ i : Fin 4, Fin (expAPartition.blockDim i) → ℝ)
    (s₀ : Fin 4 × Fin 4 → ℝ)
    (hu : ∀ k : ℕ, ‖toEucl (assembleVec expAPartition (u (k + 1)) -
      assembleVec expAPartition (u k))‖ ≤ 2) :
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun commGraph4 expAPartition 0.249 25 (u k)
          (dliOuterRun commGraph4 expAPartition 0.249 25 u s₀ k) -
        consensusStack 4 (assembleVec expAPartition (u k)))‖
    Filter.limsup eT Filter.atTop ≤ 0.329 := by
  intro eT
  let σ := dliContractionFactor commGraph4 expAPartition 0.249
  have hcor := tracking_bound_of_bounded_variation commGraph4 expAPartition 0.249
    (commGraph4_dliContractionFactor_lt_one expAPartition)
    (by omega : 1 ≤ 25) u s₀ (by norm_num : (0 : ℝ) ≤ 2) hu
  dsimp only at hcor
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_le : σ ^ 25 ≤ (0.902 : ℝ) ^ 25 :=
    pow_le_pow_left₀ (dliContractionFactor_nonneg _ _ _)
      (commGraph4_dliContractionFactor_le expAPartition) 25
  have hden_pos : 0 < 1 - (0.902 : ℝ) ^ 25 := by norm_num
  have hdiv_le :
      Real.sqrt (4 : ℝ) * σ ^ 25 * 2 / (1 - σ ^ 25) ≤
        4 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) := by
    rw [hsqrt4]
    exact div_le_div₀ (by positivity) (by nlinarith) hden_pos (by linarith)
  have hnum_eval : 4 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) ≤ 0.329 := by
    rw [div_le_iff₀ hden_pos]; norm_num
  exact hcor.2.2.2.2.2.2.2.trans (hdiv_le.trans hnum_eval)

/-- **Experiment A finite-horizon tracking bound (Appendix H.6)**: Starting from $u^0 = \mathbf 0$
and $\mathbf s^{0,0} = \mathbf 0$ with $K = 80$, $T = 25$, and
$\max_{0 \le j < 80} \|\Delta u^j\|_2 \le \sqrt 3$, every step $k < 80$ satisfies
$\|\mathbf e^{k,25}\|_2 \le 0.285$. -/
theorem expA_finite_horizon_tracking (u : ℕ → ∀ i : Fin 4, Fin (expAPartition.blockDim i) → ℝ)
    (hu0 : assembleVec expAPartition (u 0) = 0)
    (hdu : ∀ j < 80, ‖toEucl (assembleVec expAPartition (u (j + 1)) -
      assembleVec expAPartition (u j))‖ ≤ Real.sqrt 3)
    {k : ℕ} (hk : k < 80) :
    ‖toEucl (dliInnerRun commGraph4 expAPartition 0.249 25 (u k)
        (dliOuterRun commGraph4 expAPartition 0.249 25 u 0 k) -
      consensusStack 4 (assembleVec expAPartition (u k)))‖ ≤ 0.285 := by
  let σ := dliContractionFactor commGraph4 expAPartition 0.249
  let s := dliOuterRun commGraph4 expAPartition 0.249 25 u 0
  let e₀ : ℕ → ℝ := fun m ↦ ‖toEucl (s m - consensusStack 4 (assembleVec expAPartition (u m)))‖
  let eT : ℕ → ℝ := fun m ↦
    ‖toEucl (dliInnerRun commGraph4 expAPartition 0.249 25 (u m) (s m) -
      consensusStack 4 (assembleVec expAPartition (u m)))‖
  let du : ℕ → ℝ := fun m ↦
    ‖toEucl (assembleVec expAPartition (u (m + 1)) - assembleVec expAPartition (u m))‖
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg _ _ _
  have hσ_lt1 : σ < 1 := commGraph4_dliContractionFactor_lt_one expAPartition
  have hcs0 : consensusStack 4 (0 : Fin 4 → ℝ) = 0 := by ext ⟨a, b⟩; rfl
  have he0_zero : e₀ 0 = 0 := by
    simp only [e₀, s, dliOuterRun_zero, hu0, hcs0, sub_self, toEucl_zero, norm_zero]
  have hfin := (finite_horizon_tracking_of_zero_init (pow_nonneg hσ_nonneg 25)
    (pow_lt_one₀ hσ_nonneg hσ_lt1 (by omega)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) he0_zero
    (fun m ↦ outer_step_iss commGraph4 expAPartition 0.249 25 (u m)
      (assembleVec expAPartition (u (m + 1))) (s m))
    (fun m ↦ inner_contraction_T commGraph4 expAPartition 0.249 25 (u m) (s m)) hdu hk).2
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_le : σ ^ 25 ≤ (0.902 : ℝ) ^ 25 :=
    pow_le_pow_left₀ hσ_nonneg (commGraph4_dliContractionFactor_le expAPartition) 25
  have hden_pos : 0 < 1 - (0.902 : ℝ) ^ 25 := by norm_num
  have hdiv_le :
      Real.sqrt (4 : ℝ) * σ ^ 25 / (1 - σ ^ 25) * Real.sqrt 3 ≤
        2 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) * Real.sqrt 3 := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [hsqrt4]
    exact div_le_div₀ (by positivity) (by nlinarith) hden_pos (by linarith)
  have hsqrt3_le : Real.sqrt 3 ≤ 1.733 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnum_eval : 2 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) * 1.733 ≤ 0.285 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; norm_num
  have hmul_le :
      2 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) * Real.sqrt 3 ≤
        2 * (0.902 : ℝ) ^ 25 / (1 - (0.902 : ℝ) ^ 25) * 1.733 :=
    mul_le_mul_of_nonneg_left hsqrt3_le (by positivity)
  exact hfin.trans (hdiv_le.trans (hmul_le.trans hnum_eval))

/-! ### Section VI.C & Appendix H.3–H.4, H.6: Experiment B (Smooth voltage regulation) -/

/-- Selector partition for Experiment B (`M = 4` scalar controls, `d = 4`). -/
def expBPartition : SelectorPartition 4 4 :=
  SelectorPartition.ofBlockDim (![1, 1, 1, 1] : Fin 4 → ℕ)

/-- Defining equation for `expBPartition`. -/
theorem expBPartition_def :
    expBPartition = SelectorPartition.ofBlockDim (![1, 1, 1, 1] : Fin 4 → ℕ) := rfl

/-- Each agent controls a scalar decision (`blockDim i = 1`) in Experiment B. -/
@[simp]
theorem expBPartition_blockDim (i : Fin 4) : expBPartition.blockDim i = 1 := by
  fin_cases i <;> rfl

/-- Coordinate embedding identity `expBPartition.idx i r = i` in Experiment B. -/
theorem expBPartition_idx (i : Fin 4) (r : Fin (expBPartition.blockDim i)) :
    expBPartition.idx i r = i := by
  have hr : r = Fin.cast (expBPartition_blockDim i).symm 0 := by
    ext
    simp only [Fin.val_cast, Fin.val_zero]
    have hlt : (r : ℕ) < 1 := lt_of_lt_of_eq r.isLt (expBPartition_blockDim i)
    omega
  subst hr
  fin_cases i <;> decide

/-- Feeder voltage-sensitivity matrix $X_{ji} = 0.4 e^{-\dist(j, b_i)/1.5}$ on `Fin 12 × Fin 4`
(`subsec:exp_smooth`). -/
noncomputable def expBX : Matrix (Fin 12) (Fin 4) ℝ :=
  fun j i ↦ (2 / 5 : ℝ) * Real.exp (-(feederHopDist j (controllableBuses i) : ℝ) / (3 / 2 : ℝ))

/-- Defining equation for `expBX`. -/
theorem expBX_def :
    expBX = fun j i ↦
      (2 / 5 : ℝ) * Real.exp (-(feederHopDist j (controllableBuses i) : ℝ) / (3 / 2 : ℝ)) := rfl

/-- Entry formula for `expBX`. -/
theorem expBX_apply (j : Fin 12) (i : Fin 4) :
    expBX j i =
      (2 / 5 : ℝ) * Real.exp (-(feederHopDist j (controllableBuses i) : ℝ) / (3 / 2 : ℝ)) := rfl

/-- Strict positivity of every entry `expBX j i > 0`. -/
theorem expBX_pos (j : Fin 12) (i : Fin 4) : 0 < expBX j i := by
  rw [expBX_apply]
  positivity

/-- Bounded linear operator $u \mapsto X u$ induced by `expBX` between Euclidean spaces. -/
noncomputable def expBXCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ toEucl (expBX *ᵥ u.ofLp)
      map_add' := fun u v ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext j; simp [Matrix.mulVec_smul] }

/-- Stressed base voltage profile $V_0 \in \mathbb R^{12}$: $1.12$ p.u. at buses
$\{3, 5, 8, 10, 12\}$ (indices `{2, 4, 7, 9, 11}`) and $1.02$ p.u. elsewhere. -/
def expBV0 : Fin 12 → ℝ :=
  fun j ↦ if j ∈ ({2, 4, 7, 9, 11} : Finset (Fin 12)) then 1.12 else 1.02

/-- Defining equation for `expBV0`. -/
theorem expBV0_def :
    expBV0 = fun j ↦ if j ∈ ({2, 4, 7, 9, 11} : Finset (Fin 12)) then 1.12 else 1.02 := rfl

/-- Control regularization weights $\gamma = [1.0, 1.5, 0.8, 1.2]$ in Experiment B. -/
def expBGamma : Fin 4 → ℝ := ![1.0, 1.5, 0.8, 1.2]

/-- Defining equation for `expBGamma`. -/
theorem expBGamma_def : expBGamma = ![1.0, 1.5, 0.8, 1.2] := rfl

/-- Linearized bus voltage $V(u) = V_0 + X u \in \mathbb R^{12}$. -/
noncomputable def expBVoltage (u : EuclideanSpace ℝ (Fin 4)) : Fin 12 → ℝ :=
  fun j ↦ expBV0 j + (expBX *ᵥ u.ofLp) j

/-- Overvoltage residual $c_V(u) = V(u) - V_{\max}\mathbf 1$ with $V_{\max} = 1.05$ p.u. -/
noncomputable def expBResidual (u : EuclideanSpace ℝ (Fin 4)) : Fin 12 → ℝ :=
  fun j ↦ expBVoltage u j - 1.05

/-- Smooth voltage-regulation objective
$J(u) = \frac{1}{2}\sum_{i=1}^4 \gamma_i u_i^2 + \lambda \|[c_V(u)]_+\|_2^2$ with $\lambda = 80$
(`subsec:exp_smooth`). -/
noncomputable def expBObjective (u : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin 4, expBGamma i * (u.ofLp i) ^ 2) +
    80 * ∑ j : Fin 12, max (expBResidual u j) 0 ^ 2

/-- Defining equation for `expBObjective`. -/
theorem expBObjective_def (u : EuclideanSpace ℝ (Fin 4)) :
    expBObjective u =
      (1 / 2 : ℝ) * (∑ i : Fin 4, expBGamma i * (u.ofLp i) ^ 2) +
        80 * ∑ j : Fin 12, max (expBResidual u j) 0 ^ 2 := rfl

/-- Exact gradient $g(u) = \nabla J(u) = D_\gamma u + 2\lambda X^\top [c_V(u)]_+$
(`subsec:exp_smooth`). -/
noncomputable def expBGrad (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  toEucl fun i ↦
    expBGamma i * u.ofLp i + 160 * ∑ j : Fin 12, expBX j i * max (expBResidual u j) 0

/-- Agent $i$'s scalar coordinate gradient $g_i(u) = \mathbf E_i^\top g(u)$ in Experiment B. -/
noncomputable def expBBlockGrad (i : Fin 4) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin (expBPartition.blockDim i)) :=
  toEucl fun _ ↦ (expBGrad u).ofLp i

/-- Local feasible interval $\mathcal U_i = [-1, 1]$ for agent $i$ in Experiment B. -/
def expBUBlock (i : Fin 4) : Set (EuclideanSpace ℝ (Fin (expBPartition.blockDim i))) :=
  {x | ∀ r, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1}

/-- Joint feasible box $\mathcal U = [-1, 1]^4$ in Experiment B. -/
def expBU : Set (EuclideanSpace ℝ (Fin 4)) :=
  jointFeasibleSet expBPartition expBUBlock

/-- Global Lipschitz bound $L_{\mathrm{bound}} = \|D_\gamma\|_2 + 2\lambda \|X\|_2^2 =
1.5 + 160 \|X\|_2^2$ (Appendix H.4). -/
noncomputable def expBLBound : ℝ :=
  1.5 + 160 * ‖expBXCLM‖ ^ 2

/-- Defining equation for `expBLBound`. -/
theorem expBLBound_def : expBLBound = 1.5 + 160 * ‖expBXCLM‖ ^ 2 := rfl

private lemma expBX_entry_nonneg (j : Fin 12) (i : Fin 4) : 0 ≤ expBX j i := by
  rw [expBX]
  positivity

private noncomputable def expBXRatEntry (d : ℕ) : ℝ :=
  (2 / 5 : ℝ) * ((12 : ℝ) / (12 + (d : ℝ))) ^ 8

private lemma expBX_entry_le_rat (j : Fin 12) (i : Fin 4) :
    expBX j i ≤ expBXRatEntry (feederHopDist j (controllableBuses i)) := by
  rw [expBX, expBXRatEntry]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set d : ℝ := (feederHopDist j (controllableBuses i) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hbase_pos : 0 < 1 + d / 12 := by positivity
  have hexp_le : 1 + d / 12 ≤ Real.exp (d / 12) := by
    have h1 := Real.add_one_le_exp (d / 12)
    linarith
  have hpow_le : (1 + d / 12) ^ 8 ≤ Real.exp (2 * d / 3) := by
    calc
      (1 + d / 12) ^ 8 ≤ (Real.exp (d / 12)) ^ 8 :=
        pow_le_pow_left₀ hbase_pos.le hexp_le 8
      _ = Real.exp ((8 : ℕ) * (d / 12)) := (Real.exp_nat_mul (d / 12) 8).symm
      _ = Real.exp (2 * d / 3) := by ring_nf
  have hinv_le : (Real.exp (2 * d / 3))⁻¹ ≤ ((1 + d / 12) ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos hbase_pos 8) hpow_le
  have hneg : -d / (3 / 2 : ℝ) = -(2 * d / 3) := by ring
  have hrat : ((1 + d / 12) ^ 8)⁻¹ = ((12 : ℝ) / (12 + d)) ^ 8 := by
    rw [← inv_pow]
    congr 1
    field_simp
  rw [hneg, Real.exp_neg, ← hrat]
  exact hinv_le

/-- Certified spectral-norm upper bound $\|X\|_2^2 \le 0.79$ for the 12-bus sensitivity matrix. -/
theorem expBX_opNorm_sq_le : ‖expBXCLM‖ ^ 2 ≤ 0.79 := by
  have hop : ‖expBXCLM‖ ≤ Real.sqrt 0.79 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    have hsq : ‖expBXCLM u‖ ^ 2 ≤ (Real.sqrt 0.79 * ‖u‖) ^ 2 := by
      have hlhs : ‖expBXCLM u‖ ^ 2 = ∑ j : Fin 12, ((expBX *ᵥ u.ofLp) j) ^ 2 :=
        norm_toEucl_sq (expBX *ᵥ u.ofLp)
      have hrhs : (Real.sqrt 0.79 * ‖u‖) ^ 2 = 0.79 * ∑ i : Fin 4, (u.ofLp i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hlhs, hrhs]
      let B : Fin 12 → Fin 4 → ℝ :=
        fun j i ↦ expBXRatEntry (feederHopDist j (controllableBuses i))
      let w : Fin 4 → ℝ := ![1.30, 1.15, 0.80, 0.75]
      have hw_pos : ∀ i : Fin 4, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
      have hterm : ∀ j : Fin 12,
          ((expBX *ᵥ u.ofLp) j) ^ 2 ≤
            (∑ k : Fin 4, B j k * w k) * (∑ i : Fin 4, (B j i / w i) * (u.ofLp i) ^ 2) := by
        intro j
        have habs_le : |(expBX *ᵥ u.ofLp) j| ≤ ∑ i : Fin 4, B j i * |u.ofLp i| := by
          rw [Matrix.mulVec, dotProduct]
          calc
            |∑ i : Fin 4, expBX j i * u.ofLp i| ≤
                ∑ i : Fin 4, |expBX j i * u.ofLp i| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : Fin 4, expBX j i * |u.ofLp i| :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [abs_mul, abs_of_nonneg (expBX_entry_nonneg j i)]
            _ ≤ ∑ i : Fin 4, B j i * |u.ofLp i| :=
                Finset.sum_le_sum fun i _ ↦
                  mul_le_mul_of_nonneg_right (expBX_entry_le_rat j i) (abs_nonneg _)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
          (fun i ↦ Real.sqrt (B j i * w i))
          (fun i ↦ Real.sqrt (B j i / w i) * |u.ofLp i|)
        have hB_nonneg : ∀ i, 0 ≤ B j i := fun i ↦
          (expBX_entry_nonneg j i).trans (expBX_entry_le_rat j i)
        have hprod_id :
            ∑ i : Fin 4, Real.sqrt (B j i * w i) * (Real.sqrt (B j i / w i) * |u.ofLp i|) =
              ∑ i : Fin 4, B j i * |u.ofLp i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hwi := hw_pos i
          have hsq_eq : Real.sqrt (B j i * w i) * Real.sqrt (B j i / w i) = B j i := by
            rw [← Real.sqrt_mul (mul_nonneg (hB_nonneg i) hwi.le)]
            have hmul : (B j i * w i) * (B j i / w i) = (B j i) ^ 2 := by
              field_simp [hwi.ne']
            rw [hmul, Real.sqrt_sq (hB_nonneg i)]
          calc
            Real.sqrt (B j i * w i) * (Real.sqrt (B j i / w i) * |u.ofLp i|) =
                (Real.sqrt (B j i * w i) * Real.sqrt (B j i / w i)) * |u.ofLp i| := by ring
            _ = B j i * |u.ofLp i| := by rw [hsq_eq]
        have hsq1 : ∑ i : Fin 4, Real.sqrt (B j i * w i) ^ 2 = ∑ i : Fin 4, B j i * w i :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (mul_nonneg (hB_nonneg i) (hw_pos i).le)
        have hsq2 :
            ∑ i : Fin 4, (Real.sqrt (B j i / w i) * |u.ofLp i|) ^ 2 =
              ∑ i : Fin 4, (B j i / w i) * (u.ofLp i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hB_nonneg i) (hw_pos i).le), sq_abs]
        rw [hprod_id, hsq1, hsq2] at hcs
        calc
          ((expBX *ᵥ u.ofLp) j) ^ 2 = |(expBX *ᵥ u.ofLp) j| ^ 2 := (sq_abs _).symm
          _ ≤ (∑ i : Fin 4, B j i * |u.ofLp i|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ ≤ (∑ k : Fin 4, B j k * w k) * (∑ i : Fin 4, (B j i / w i) * (u.ofLp i) ^ 2) := hcs
      have hsum_swap :
          ∑ j : Fin 12,
              (∑ k : Fin 4, B j k * w k) * (∑ i : Fin 4, (B j i / w i) * (u.ofLp i) ^ 2) =
            ∑ i : Fin 4,
              ((∑ j : Fin 12, (∑ k : Fin 4, B j k * w k) * B j i) / w i) * (u.ofLp i) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hd : ∀ (j : Fin 12) (i : Fin 4),
          feederHopDist j (controllableBuses i) =
            (![![2, 3, 5, 3], ![1, 2, 4, 2], ![0, 1, 3, 3], ![1, 2, 2, 4],
               ![2, 3, 1, 5], ![1, 0, 4, 4], ![2, 1, 5, 5], ![2, 3, 3, 5],
               ![3, 4, 0, 6], ![4, 5, 1, 7], ![2, 3, 5, 1], ![3, 4, 6, 0]] :
              Fin 12 → Fin 4 → ℕ) j i := by decide
      have hcol_le : ∀ i : Fin 4,
          (∑ j : Fin 12, (∑ k : Fin 4, B j k * w k) * B j i) / w i ≤ 0.79 := by
        intro i
        rw [div_le_iff₀ (hw_pos i)]
        fin_cases i <;>
          simp only [B, hd, expBXRatEntry, w, Fin.sum_univ_succ, Fin.sum_univ_zero,
            Matrix.cons_val_zero] <;>
          norm_num
      calc
        ∑ j : Fin 12, ((expBX *ᵥ u.ofLp) j) ^ 2 ≤
            ∑ j : Fin 12,
              (∑ k : Fin 4, B j k * w k) * (∑ i : Fin 4, (B j i / w i) * (u.ofLp i) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ i : Fin 4,
              ((∑ j : Fin 12, (∑ k : Fin 4, B j k * w k) * B j i) / w i) * (u.ofLp i) ^ 2 :=
          hsum_swap
        _ ≤ ∑ i : Fin 4, 0.79 * (u.ofLp i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcol_le i) (sq_nonneg _)
        _ = 0.79 * ∑ i : Fin 4, (u.ofLp i) ^ 2 := (Finset.mul_sum _ _ _).symm
    nlinarith [norm_nonneg (expBXCLM u), mul_nonneg (Real.sqrt_nonneg 0.79) (norm_nonneg u)]
  calc
    ‖expBXCLM‖ ^ 2 ≤ (Real.sqrt 0.79) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = 0.79 := Real.sq_sqrt (by norm_num)

/-- Certified numerical upper bound $L_{\mathrm{bound}} \le 127.9$ in Experiment B. -/
theorem expBLBound_le : expBLBound ≤ 127.9 := by
  rw [expBLBound]; linarith [expBX_opNorm_sq_le]

/-- Transpose operator-norm bound $\|X^\top r\|_2 \le \|X\|_2 \|r\|_2$ for the feeder sensitivity
matrix `expBX`. -/
theorem norm_expBX_transpose_mulVec_le (r : Fin 12 → ℝ) :
    ‖toEucl (expBXᵀ *ᵥ r)‖ ≤ ‖expBXCLM‖ * ‖toEucl r‖ := by
  have hsq : ‖toEucl (expBXᵀ *ᵥ r)‖ ^ 2 ≤ (‖expBXCLM‖ * ‖toEucl r‖) ^ 2 := by
    have hinner : ‖toEucl (expBXᵀ *ᵥ r)‖ ^ 2 = ⟪toEucl r, expBXCLM (toEucl (expBXᵀ *ᵥ r))⟫_ℝ := by
      change ‖toEucl (expBXᵀ *ᵥ r)‖ ^ 2 =
        ⟪toEucl r, toEucl (expBX *ᵥ (toEucl (expBXᵀ *ᵥ r)).ofLp)⟫_ℝ
      rw [← real_inner_self_eq_norm_sq, inner_toEucl, inner_toEucl]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      change ∑ i : Fin 4, (∑ j : Fin 12, expBX j i * r j) * (expBXᵀ *ᵥ r) i =
        ∑ j : Fin 12, r j * ∑ i : Fin 4, expBX j i * (expBXᵀ *ᵥ r) i
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := real_inner_le_norm (toEucl r) (expBXCLM (toEucl (expBXᵀ *ᵥ r)))
    have hop := expBXCLM.le_opNorm (toEucl (expBXᵀ *ᵥ r))
    have hle : ‖toEucl (expBXᵀ *ᵥ r)‖ ^ 2 ≤
        ‖toEucl r‖ * (‖expBXCLM‖ * ‖toEucl (expBXᵀ *ᵥ r)‖) := by
      calc
        ‖toEucl (expBXᵀ *ᵥ r)‖ ^ 2 = ⟪toEucl r, expBXCLM (toEucl (expBXᵀ *ᵥ r))⟫_ℝ := hinner
        _ ≤ ‖toEucl r‖ * ‖expBXCLM (toEucl (expBXᵀ *ᵥ r))‖ := hcs
        _ ≤ ‖toEucl r‖ * (‖expBXCLM‖ * ‖toEucl (expBXᵀ *ᵥ r)‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
    nlinarith [norm_nonneg (toEucl (expBXᵀ *ᵥ r)), norm_nonneg (toEucl r), norm_nonneg expBXCLM]
  nlinarith [norm_nonneg (toEucl (expBXᵀ *ᵥ r)),
    mul_nonneg (norm_nonneg expBXCLM) (norm_nonneg (toEucl r))]

/-- Global Lipschitz continuity of $g = \nabla J$ with constant $L_{\mathrm{bound}}$
(Appendix H.4). -/
theorem expBGrad_lipschitz (u v : EuclideanSpace ℝ (Fin 4)) :
    ‖expBGrad u - expBGrad v‖ ≤ expBLBound * ‖u - v‖ := by
  let d1 : EuclideanSpace ℝ (Fin 4) := toEucl fun i ↦ expBGamma i * (u.ofLp i - v.ofLp i)
  let r : Fin 12 → ℝ := fun j ↦ max (expBResidual u j) 0 - max (expBResidual v j) 0
  let d2 : EuclideanSpace ℝ (Fin 4) := (160 : ℝ) • toEucl (expBXᵀ *ᵥ r)
  have hsplit : expBGrad u - expBGrad v = d1 + d2 := by
    ext i
    simp only [expBGrad, d1, d2, r, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      toEucl_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hsum :
        160 * ∑ x : Fin 12, expBX x i * max (expBResidual u x) 0 -
          160 * ∑ x : Fin 12, expBX x i * max (expBResidual v x) 0 =
        160 * ∑ x : Fin 12, expBX x i * (max (expBResidual u x) 0 - max (expBResidual v x) 0) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (160 * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    linarith
  have hd1_le : ‖d1‖ ≤ 1.5 * ‖u - v‖ := by
    have hsq : ‖d1‖ ^ 2 ≤ (1.5 * ‖u - v‖) ^ 2 := by
      change ‖toEucl fun i ↦ expBGamma i * (u.ofLp i - v.ofLp i)‖ ^ 2 ≤ _
      rw [norm_toEucl_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hg_sq : (expBGamma i) ^ 2 ≤ (1.5 : ℝ) ^ 2 := by
        fin_cases i <;> simp [expBGamma] <;> norm_num
      have hmul : (expBGamma i * (u.ofLp i - v.ofLp i)) ^ 2 =
          (expBGamma i) ^ 2 * (u.ofLp i - v.ofLp i) ^ 2 := by ring
      rw [hmul]; exact mul_le_mul_of_nonneg_right hg_sq (sq_nonneg _)
    nlinarith [norm_nonneg d1, mul_nonneg (show (0 : ℝ) ≤ 1.5 by norm_num) (norm_nonneg (u - v))]
  have hr_le : ‖toEucl r‖ ≤ ‖expBXCLM‖ * ‖u - v‖ := by
    have h1 : ‖toEucl r‖ ≤ ‖expBXCLM (u - v)‖ := by
      have hsq : ‖toEucl r‖ ^ 2 ≤ ‖expBXCLM (u - v)‖ ^ 2 := by
        change ‖toEucl r‖ ^ 2 ≤ ‖toEucl (expBX *ᵥ (u - v).ofLp)‖ ^ 2
        rw [norm_toEucl_sq, norm_toEucl_sq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpos_lip : |r j| ≤ |(expBX *ᵥ (u - v).ofLp) j| := by
          have hdiff : expBResidual u j - expBResidual v j = (expBX *ᵥ (u - v).ofLp) j := by
            simp only [expBResidual, expBVoltage, WithLp.ofLp_sub, Matrix.mulVec_sub,
              Pi.sub_apply]
            ring
          rw [← hdiff]
          dsimp only [r]
          by_cases hu : 0 ≤ expBResidual u j <;> by_cases hv : 0 ≤ expBResidual v j
          · rw [max_eq_left hu, max_eq_left hv]
          · rw [max_eq_left hu, max_eq_right (le_of_not_ge hv), sub_zero, abs_of_nonneg hu,
              abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_right (le_of_not_ge hu), max_eq_left hv, zero_sub, abs_neg,
              abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_right (le_of_not_ge hu), max_eq_right (le_of_not_ge hv), sub_self, abs_zero]
            exact abs_nonneg _
        calc
          (r j) ^ 2 = |r j| ^ 2 := (sq_abs _).symm
          _ ≤ |(expBX *ᵥ (u - v).ofLp) j| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpos_lip 2
          _ = ((expBX *ᵥ (u - v).ofLp) j) ^ 2 := sq_abs _
      nlinarith [norm_nonneg (toEucl r), norm_nonneg (expBXCLM (u - v))]
    exact h1.trans (expBXCLM.le_opNorm (u - v))
  have hd2_le : ‖d2‖ ≤ (160 * ‖expBXCLM‖ ^ 2) * ‖u - v‖ := by
    calc
      ‖d2‖ = 160 * ‖toEucl (expBXᵀ *ᵥ r)‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 160 * (‖expBXCLM‖ * ‖toEucl r‖) :=
        mul_le_mul_of_nonneg_left (norm_expBX_transpose_mulVec_le r) (by norm_num)
      _ ≤ 160 * (‖expBXCLM‖ * (‖expBXCLM‖ * ‖u - v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le (norm_nonneg _)) (by norm_num)
      _ = (160 * ‖expBXCLM‖ ^ 2) * ‖u - v‖ := by ring
  rw [hsplit, expBLBound]
  calc
    ‖d1 + d2‖ ≤ ‖d1‖ + ‖d2‖ := norm_add_le d1 d2
    _ ≤ 1.5 * ‖u - v‖ + (160 * ‖expBXCLM‖ ^ 2) * ‖u - v‖ := add_le_add hd1_le hd2_le
    _ = (1.5 + 160 * ‖expBXCLM‖ ^ 2) * ‖u - v‖ := by ring

/-- Blockwise Lipschitz continuity of $g_i = \mathbf E_i^\top g$ with constant $L_{\mathrm{bound}}$
(Appendix H.4). -/
theorem expBBlockGrad_lipschitz (i : Fin 4) (u v : EuclideanSpace ℝ (Fin 4)) :
    ‖expBBlockGrad i u - expBBlockGrad i v‖ ≤ expBLBound * ‖u - v‖ := by
  have hnorm : ‖expBBlockGrad i u - expBBlockGrad i v‖ ≤ ‖expBGrad u - expBGrad v‖ := by
    have hsq : ‖expBBlockGrad i u - expBBlockGrad i v‖ ^ 2 ≤ ‖expBGrad u - expBGrad v‖ ^ 2 := by
      change ‖toEucl fun _ : Fin (expBPartition.blockDim i) ↦
        (expBGrad u).ofLp i - (expBGrad v).ofLp i‖ ^ 2 ≤ ‖expBGrad u - expBGrad v‖ ^ 2
      rw [norm_toEucl_sq, PiLp.norm_sq_eq_of_L2]
      have hcard : Fintype.card (Fin (expBPartition.blockDim i)) = 1 := by simp
      rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      exact Finset.single_le_sum (fun a _ ↦ sq_nonneg ((expBGrad u).ofLp a - (expBGrad v).ofLp a))
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (expBBlockGrad i u - expBBlockGrad i v),
      norm_nonneg (expBGrad u - expBGrad v)]
  exact hnorm.trans (expBGrad_lipschitz u v)

/-- `expBUBlock i` is nonempty, compact, and convex for every agent $i \in \{0, 1, 2, 3\}$. -/
theorem expBUBlock_properties (i : Fin 4) :
    (expBUBlock i).Nonempty ∧ IsCompact (expBUBlock i) ∧ Convex ℝ (expBUBlock i) := by
  have hdim : expBPartition.blockDim i = 1 := expBPartition_blockDim i
  let r0 : Fin (expBPartition.blockDim i) := Fin.cast hdim.symm 0
  let e : EuclideanSpace ℝ (Fin (expBPartition.blockDim i)) ≃L[ℝ] ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ x.ofLp r0, invFun := fun t ↦ toEucl fun _ ↦ t,
        left_inv := fun x ↦ by
          ext r
          have hr : r = r0 := Fin.ext (by have := r.isLt; have := r0.isLt; omega)
          rw [hr]; rfl
        right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hpre : expBUBlock i = e ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [expBUBlock, Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq]
    change (∀ r, -1 ≤ x.ofLp r ∧ x.ofLp r ≤ 1) ↔ -1 ≤ x.ofLp r0 ∧ x.ofLp r0 ≤ 1
    refine ⟨fun h ↦ h r0, fun h r ↦ ?_⟩
    have hr : r = r0 := Fin.ext (by have := r.isLt; have := r0.isLt; omega)
    rw [hr]; exact h
  rw [hpre]
  refine ⟨⟨e.symm 0, by simp [e]⟩, ?_, (convex_Icc (-1 : ℝ) 1).linear_preimage e.toLinearMap⟩
  rw [← e.image_symm_eq_preimage]
  exact isCompact_Icc.image e.symm.continuous

/-- `expBU` ($[-1, 1]^4$) is semialgebraic (`subsec:exp_smooth`). -/
theorem expBU_isSemialgebraic :
    TauCeti.IsSemialgebraic {x : Fin 4 → ℝ | toEucl x ∈ expBU} := by
  have heq :
      {x : Fin 4 → ℝ | toEucl x ∈ expBU} =
        ⋂ i : Fin 4,
          ({x : Fin 4 → ℝ | MvPolynomial.eval x (MvPolynomial.C (-1)) ≤
              MvPolynomial.eval x (MvPolynomial.X i)} ∩
            {x : Fin 4 → ℝ | MvPolynomial.eval x (MvPolynomial.X i) ≤
              MvPolynomial.eval x (MvPolynomial.C 1)}) := by
    ext x
    simp only [expBU, jointFeasibleSet_def, expBUBlock, toBlockEucl_def,
      Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hcoord : ∀ (i : Fin 4) (r : Fin (expBPartition.blockDim i)),
        (toEucl ((selectorMat expBPartition i)ᵀ *ᵥ (toEucl x).ofLp)).ofLp r = x i := by
      intro i r
      change toBlockEucl expBPartition i (toEucl x) r = x i
      rw [toBlockEucl_apply, toEucl_apply, expBPartition_idx]
    constructor
    · intro h i
      have h0 := h i (Fin.cast (expBPartition_blockDim i).symm 0)
      rw [hcoord] at h0
      exact h0
    · intro h i r
      rw [hcoord]
      exact h i
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun i ↦
    (TauCeti.isSemialgebraic_eval_le _ _).inter (TauCeti.isSemialgebraic_eval_le _ _)

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ max s 0 ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds ht] with s hs; simp [max_eq_right hs.le]
    simpa [max_eq_right ht.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope]
    have hslope :
        slope (fun s : ℝ ↦ max s 0 ^ 2) 0 =ᶠ[𝓝[≠] 0] fun s : ℝ ↦ if 0 ≤ s then s else 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := hs
      rw [slope_def_field]
      by_cases hpos : 0 ≤ s
      · simp only [sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          max_eq_left hpos, hpos, ↓reduceIte]
        field_simp [hs0]
      · simp [max_eq_right (le_of_not_ge hpos), hpos]
    have hlim : Tendsto (fun s : ℝ ↦ if 0 ≤ s then s else 0) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      rw [Real.dist_eq, sub_zero]; split_ifs
      · exact hs
      · simpa using hε
    simpa using hlim.congr' hslope.symm
  · have hev : (fun s : ℝ ↦ max s 0 ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs; simp [max_eq_left hs.le]
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have hmul := (hasDerivAt_id t).mul (hasDerivAt_id t)
      convert hmul using 1
      · ext s; simp [sq]
      · simp [two_mul]
    simpa [max_eq_left ht.le] using h2.congr_of_eventuallyEq hev

/-- `expBObjective` is $C^1$ with exact gradient `expBGrad` everywhere on
`EuclideanSpace ℝ (Fin 4)` (`subsec:exp_smooth`). -/
theorem expBObjective_contDiff_and_grad :
    ContDiff ℝ 1 expBObjective ∧ ∀ u : EuclideanSpace ℝ (Fin 4),
      HasGradientAt expBObjective (expBGrad u) u := by
  let proj : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearMap
  have hproj_apply : ∀ (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4)), proj i v = v.ofLp i :=
    fun _ _ ↦ rfl
  let resLin : Fin 12 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ ∑ i : Fin 4, expBX j i • proj i
  have hres_eq : ∀ j u, expBResidual u j = resLin j u + (expBV0 j - 1.05) := by
    intro j u
    simp only [expBResidual, expBVoltage, resLin, proj, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    change expBV0 j + ∑ i : Fin 4, expBX j i * u.ofLp i - 1.05 =
      (∑ i : Fin 4, expBX j i * u.ofLp i) + (expBV0 j - 1.05)
    ring
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 4), HasGradientAt expBObjective (expBGrad u) u := by
    intro u
    have hq_grad :
        HasGradientAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
            (1 / 2 : ℝ) * ∑ i : Fin 4, expBGamma i * (v.ofLp i) ^ 2)
          (toEucl fun i ↦ expBGamma i * u.ofLp i) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd :
          HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
              (1 / 2 : ℝ) * ∑ i : Fin 4, expBGamma i * (v.ofLp i) ^ 2)
            ((1 / 2 : ℝ) • ∑ i : Fin 4,
              expBGamma i • (proj i u • proj i + proj i u • proj i)) u := by
        have hsum :
            HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
                ∑ i : Fin 4, expBGamma i * (v.ofLp i) ^ 2)
              (∑ i : Fin 4, expBGamma i • (proj i u • proj i + proj i u • proj i)) u := by
          have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
              HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ expBGamma i * (v.ofLp i) ^ 2)
                (expBGamma i • (proj i u • proj i + proj i u • proj i)) u := by
            intro i _
            have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp i * v.ofLp i)
                (proj i u • proj i + proj i u • proj i) u :=
              (proj i).hasFDerivAt.mul (proj i).hasFDerivAt
            convert hsq.const_mul (expBGamma i) using 1
            ext v; ring
          convert HasFDerivAt.sum hterm using 1
          ext v; simp
        simpa [Finset.smul_sum] using hsum.const_mul (1 / 2 : ℝ)
      convert hfd using 1
      ext v
      change ⟪toEucl fun i ↦ expBGamma i * u.ofLp i, toEucl v.ofLp⟫_ℝ = _
      rw [inner_toEucl]
      simp only [dotProduct, smul_apply, sum_apply, add_apply, hproj_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hp_grad :
        HasGradientAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
            80 * ∑ j : Fin 12, max (expBResidual v j) 0 ^ 2)
          (toEucl fun i ↦ 160 * ∑ j : Fin 12, expBX j i * max (expBResidual u j) 0) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd :
          HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
              80 * ∑ j : Fin 12, max (expBResidual v j) 0 ^ 2)
            ((80 : ℝ) • ∑ j : Fin 12, (2 * max (expBResidual u j) 0) • resLin j) u := by
        have hsum :
            HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦
                ∑ j : Fin 12, max (expBResidual v j) 0 ^ 2)
              (∑ j : Fin 12, (2 * max (expBResidual u j) 0) • resLin j) u := by
          have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 12)),
              HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ max (expBResidual v j) 0 ^ 2)
                ((2 * max (expBResidual u j) 0) • resLin j) u := by
            intro j _
            have hres_fd : HasFDerivAt (fun v ↦ expBResidual v j) (resLin j) u := by
              have hfn : (fun v ↦ expBResidual v j) = fun v ↦ resLin j v + (expBV0 j - 1.05) :=
                funext (hres_eq j)
              rw [hfn]; simpa using (resLin j).hasFDerivAt.add_const (expBV0 j - 1.05)
            exact (hasDerivAt_max_zero_sq (expBResidual u j)).comp_hasFDerivAt u hres_fd
          convert HasFDerivAt.sum hterm using 1
          ext v; simp
        simpa [Finset.smul_sum] using hsum.const_mul (80 : ℝ)
      convert hfd using 1
      ext v
      change ⟪toEucl fun i ↦ 160 * ∑ j : Fin 12, expBX j i * max (expBResidual u j) 0,
        toEucl v.ofLp⟫_ℝ = _
      rw [inner_toEucl]
      simp only [dotProduct, smul_apply, sum_apply, resLin, hproj_apply, smul_eq_mul,
        Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hgeq :
        (toEucl fun i ↦ expBGamma i * u.ofLp i) +
          (toEucl fun i ↦ 160 * ∑ j : Fin 12, expBX j i * max (expBResidual u j) 0) =
        expBGrad u := by
      ext i; simp [expBGrad]
    rw [hasGradientAt_iff_hasFDerivAt, ← hgeq, map_add]
    exact hq_grad.hasFDerivAt.add hp_grad.hasFDerivAt
  refine ⟨?_, hgrad⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hgrad u).hasFDerivAt.differentiableAt, ?_⟩
  have hfderiv_eq :
      fderiv ℝ expBObjective =
        fun u ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))) (expBGrad u) :=
    funext fun u ↦ (hgrad u).hasFDerivAt.fderiv
  rw [hfderiv_eq]
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound]; positivity
  have hgrad_cont : Continuous expBGrad :=
    (LipschitzWith.of_dist_le_mul (K := ⟨expBLBound, hL_nonneg⟩) (fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact expBGrad_lipschitz u v)).continuous
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).continuous.comp hgrad_cont

/-- `expBObjective` is semialgebraic (`subsec:exp_smooth`, Assumption 3). -/
theorem expBObjective_isSemialgebraicMap :
    TauCeti.IsSemialgebraicMap
      (fun x : Fin 4 → ℝ ↦ (![expBObjective (toEucl x)] : Fin 1 → ℝ)) := by
  rw [TauCeti.isSemialgebraicMap_def]
  let polyRes : Fin 12 → MvPolynomial (Fin 4 ⊕ Fin 1) ℝ := fun j ↦
    MvPolynomial.C (expBV0 j - 1.05) +
      ∑ i : Fin 4, MvPolynomial.C (expBX j i) * MvPolynomial.X (Sum.inl i)
  let polyObj : Finset (Fin 12) → MvPolynomial (Fin 4 ⊕ Fin 1) ℝ := fun S ↦
    MvPolynomial.C (1 / 2 : ℝ) *
        (∑ i : Fin 4, MvPolynomial.C (expBGamma i) * (MvPolynomial.X (Sum.inl i)) ^ 2) +
      MvPolynomial.C (80 : ℝ) * ∑ j ∈ S, (polyRes j) ^ 2
  let cell : Finset (Fin 12) → Set (Fin 4 ⊕ Fin 1 → ℝ) := fun S ↦
    (⋂ p : {j : Fin 12 // j ∈ S}, {z | 0 ≤ MvPolynomial.eval z (polyRes p.1)}) ∩
      (⋂ p : {j : Fin 12 // j ∈ (Finset.univ : Finset (Fin 12)) \ S},
        {z | MvPolynomial.eval z (polyRes p.1) < 0})
  have hres_eval : ∀ (z : Fin 4 ⊕ Fin 1 → ℝ) (j : Fin 12),
      MvPolynomial.eval z (polyRes j) = expBResidual (toEucl (z ∘ Sum.inl)) j := by
    intro z j
    simp only [polyRes, expBResidual, expBVoltage, map_add, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.mulVec, dotProduct]
    change expBV0 j - 1.05 + ∑ i : Fin 4, expBX j i * z (Sum.inl i) =
      expBV0 j + (∑ i : Fin 4, expBX j i * z (Sum.inl i)) - 1.05
    ring
  have hgraph_eq :
      (⇑(Equiv.sumArrowEquivProdArrow (Fin 4) (Fin 1) ℝ) ⁻¹'
          graphOn (fun x : Fin 4 → ℝ ↦ (![expBObjective (toEucl x)] : Fin 1 → ℝ))
            Set.univ) =
        ⋃ S : Finset (Fin 12),
          cell S ∩ {z | MvPolynomial.eval z (polyObj S) =
            MvPolynomial.eval z (MvPolynomial.X (Sum.inr 0))} := by
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_inter_iff, MvPolynomial.eval_X]
    constructor
    · intro hfun
      let S : Finset (Fin 12) := Finset.univ.filter fun j : Fin 12 ↦
        0 ≤ expBResidual (toEucl (z ∘ Sum.inl)) j
      refine ⟨S, ⟨?_, ?_⟩, ?_⟩
      · simp only [Set.mem_iInter, hres_eval]
        intro p; exact (Finset.mem_filter.mp p.2).2
      · simp only [Set.mem_iInter, hres_eval]
        intro p; exact lt_of_not_ge (by simpa [S] using (Finset.mem_sdiff.mp p.2).2)
      · have hval0 := congrFun hfun 0
        change expBObjective (toEucl (z ∘ Sum.inl)) = z (Sum.inr 0) at hval0
        change MvPolynomial.eval z (polyObj S) = z (Sum.inr 0)
        rw [← hval0, expBObjective]
        simp only [polyObj, map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hres_eval]
        congr 2
        dsimp only [S]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 ≤ expBResidual (toEucl (z ∘ Sum.inl)) j
        · simp [hj]
        · simp [hj, max_eq_right (le_of_not_ge hj)]
    · rintro ⟨S, ⟨hS_pos, hS_neg⟩, hobj⟩
      ext idx
      fin_cases idx
      change expBObjective (toEucl (z ∘ Sum.inl)) = z (Sum.inr 0)
      change MvPolynomial.eval z (polyObj S) = z (Sum.inr 0) at hobj
      rw [← hobj, expBObjective]
      simp only [polyObj, map_add, map_mul, map_sum, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, hres_eval]
      congr 2
      rw [(Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)]
      have hs1 :
          ∑ j ∈ S, max (expBResidual (toEucl (z ∘ Sum.inl)) j) 0 ^ 2 =
            ∑ j ∈ S, expBResidual (toEucl (z ∘ Sum.inl)) j ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hge : 0 ≤ expBResidual (toEucl (z ∘ Sum.inl)) j := by
          simpa [hres_eval] using Set.mem_iInter.mp hS_pos ⟨j, hj⟩
        rw [max_eq_left hge]
      have hs2 :
          ∑ j ∈ (Finset.univ : Finset (Fin 12)) \ S,
              max (expBResidual (toEucl (z ∘ Sum.inl)) j) 0 ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : expBResidual (toEucl (z ∘ Sum.inl)) j < 0 := by
          simpa [hres_eval] using Set.mem_iInter.mp hS_neg ⟨j, hj⟩
        simp [max_eq_right hlt.le]
      rw [hs1, hs2, add_zero]
  rw [hgraph_eq]
  refine TauCeti.IsSemialgebraic.iUnion fun S ↦ ?_
  exact ((TauCeti.IsSemialgebraic.iInter fun p ↦ TauCeti.isSemialgebraic_eval_nonneg _).inter
    (TauCeti.IsSemialgebraic.iInter fun p ↦ TauCeti.isSemialgebraic_eval_neg _)).inter
    (TauCeti.isSemialgebraic_eval_eq _ _)

/-- **Experiment B Theorem 2 instantiation (`subsec:exp_smooth`, Appendix H.6)**: With $T = 10$,
$\eta = 0.003$, and $L_i = L_{\mathrm{bound}}$, the self-consistent small-gain factor satisfies
$q_{10} < 1$, so `small_gain_2ts` holds. -/
theorem expB_theorem2_small_gain :
    let L_blk : Fin 4 → ℝ := fun _ ↦ expBLBound
    let σ := dliContractionFactor commGraph4 expBPartition 0.249
    smallGainFactor 4 10 σ 0.003 (maxBlockLip L_blk) < 1 := by
  intro L_blk σ
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg _ _ _
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound]; positivity
  have hmaxL : maxBlockLip L_blk = expBLBound :=
    le_antisymm ((maxBlockLip_le_iff hL_nonneg).mpr fun _ ↦ le_rfl)
      (le_maxBlockLip (fun _ ↦ hL_nonneg) 0)
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [smallGainFactor_def, hmaxL, hsqrt4]
  have hpow : σ ^ 10 ≤ (0.902 : ℝ) ^ 10 :=
    pow_le_pow_left₀ hσ_nonneg (commGraph4_dliContractionFactor_le expBPartition) 10
  have hL_le : expBLBound ≤ 127.9 := expBLBound_le
  nlinarith [pow_nonneg hσ_nonneg 10]

private lemma expB_globalCoordMap_eq :
    globalCoordMap expBPartition expBBlockGrad = expBGrad := by
  ext u l
  rw [globalCoordMap_def]
  have hblk : ∀ i : Fin 4, expBBlockGrad i u = toBlockEucl expBPartition i (expBGrad u) := by
    intro i
    ext r
    rw [toBlockEucl_apply, expBPartition_idx]
    rfl
  simp_rw [hblk]
  rw [assembleEucl_toBlockEucl]

private lemma expB_zero_mem_expBU : (0 : EuclideanSpace ℝ (Fin 4)) ∈ expBU := by
  rw [expBU, jointFeasibleSet_def]
  intro i r
  simp [toBlockEucl_def]

/-- Certified positive descent margins ($\tilde c_u > 0$, $c_s^+(15) > 0$) and summed
absorption round budget $T_{\min}^{\mathrm{abs}}(1) \le 15$ for Experiment B at $T = 15$,
$\eta = 0.003$, $\varepsilon = 0.005$, $\tau = 0.5$, $\kappa_s = 10$ (Appendix H.4). -/
theorem expB_descent_margins :
    let L_blk : Fin 4 → ℝ := fun _ ↦ expBLBound
    let σ := dliContractionFactor commGraph4 expBPartition 0.249
    0 < descentTildeCu 4 0.003 expBLBound 0.005 0.5 10 ∧
      0 < pointwiseCsPlus 15 σ 0.005 (maxBlockLip L_blk) 0.5 10 ∧
      minAbsorptionRounds 4 σ 1 (descentTildeCe 0.005 (maxBlockLip L_blk) 0.5 10)
        (descentTildeCu 4 0.003 expBLBound 0.005 0.5 10) ≤ 15 := by
  intro L_blk σ
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg _ _ _
  have hσ_lt1 : σ < 1 := commGraph4_dliContractionFactor_lt_one expBPartition
  have hσ_le : σ ≤ 0.902 := commGraph4_dliContractionFactor_le expBPartition
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound_def]; positivity
  have hL_le : expBLBound ≤ 127.9 := expBLBound_le
  have hmaxL : maxBlockLip L_blk = expBLBound :=
    le_antisymm ((maxBlockLip_le_iff hL_nonneg).mpr fun _ ↦ le_rfl)
      (le_maxBlockLip (fun _ ↦ hL_nonneg) 0)
  have hcu : 0 < descentTildeCu 4 0.003 expBLBound 0.005 0.5 10 := by
    rw [descentTildeCu_def, descentCu_def]; linarith
  have ha_le : σ ^ 15 ≤ (0.902 : ℝ) ^ 15 := pow_le_pow_left₀ hσ_nonneg hσ_le 15
  have ha_nonneg : 0 ≤ σ ^ 15 := pow_nonneg hσ_nonneg 15
  have ha_lt1 : (0.902 : ℝ) ^ 15 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hcs_ge :
      (5 : ℝ) * ((1 - (0.902 : ℝ) ^ 15) / (1 + (0.902 : ℝ) ^ 15)) ≤ descentCs 15 σ 10 := by
    rw [descentCs_def]
    have hdiv : (1 - (0.902 : ℝ) ^ 15) / (1 + (0.902 : ℝ) ^ 15) ≤ (1 - σ ^ 15) / (1 + σ ^ 15) :=
      div_le_div₀ (by linarith : 0 ≤ 1 - σ ^ 15)
        (by linarith : 1 - (0.902 : ℝ) ^ 15 ≤ 1 - σ ^ 15)
        (by linarith : 0 < 1 + σ ^ 15) (by linarith : 1 + σ ^ 15 ≤ 1 + (0.902 : ℝ) ^ 15)
    linarith
  have hce_pos : 0 < descentTildeCe 0.005 (maxBlockLip L_blk) 0.5 10 := by
    rw [hmaxL, descentTildeCe_def, descentCe_def]; nlinarith
  have hce_le : descentTildeCe 0.005 (maxBlockLip L_blk) 0.5 10 ≤ 43.4 := by
    rw [hmaxL, descentTildeCe_def, descentCe_def]; nlinarith
  have hratio_sq_le :
      (σ ^ 15 / (1 - σ ^ 15)) ^ 2 ≤ ((0.902 : ℝ) ^ 15 / (1 - (0.902 : ℝ) ^ 15)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg ha_nonneg (by linarith))
      (div_le_div₀ (by positivity) ha_le (by linarith) (by linarith)) 2
  have hcs_plus : 0 < pointwiseCsPlus 15 σ 0.005 (maxBlockLip L_blk) 0.5 10 := by
    rw [pointwiseCsPlus_def]
    have hpen := mul_le_mul hce_le hratio_sq_le (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 43.4)
    have hnum_pos :
        0 < (5 : ℝ) * ((1 - (0.902 : ℝ) ^ 15) / (1 + (0.902 : ℝ) ^ 15)) -
          43.4 * ((0.902 : ℝ) ^ 15 / (1 - (0.902 : ℝ) ^ 15)) ^ 2 := by
      rw [sub_pos, div_pow, mul_div_assoc', mul_div_assoc',
        div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
      norm_num
    linarith
  have hcu_ge : 109 < descentTildeCu 4 0.003 expBLBound 0.005 0.5 10 := by
    rw [descentTildeCu_def, descentCu_def]; linarith
  have hmin_rounds : minAbsorptionRounds 4 σ 1 (descentTildeCe 0.005 (maxBlockLip L_blk) 0.5 10)
      (descentTildeCu 4 0.003 expBLBound 0.005 0.5 10) ≤ 15 := by
    rw [minAbsorptionRounds_def]; split_ifs with hσ0
    · norm_num
    · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ0)
      let rad := (1 + (1 : ℝ)⁻¹) * (4 : ℝ) * descentTildeCe 0.005 (maxBlockLip L_blk) 0.5 10 /
        descentTildeCu 4 0.003 expBLBound 0.005 0.5 10
      have hrad_lt : rad < 4 := by dsimp [rad]; rw [div_lt_iff₀ hcu]; nlinarith
      have hsqrt_lt : Real.sqrt rad < 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hlog_den_pos : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ_pos hσ_lt1)
      have hpow_gt : (3 : ℝ) < (1 / σ) ^ 15 := by
        have h1 : (1 / (0.902 : ℝ)) ^ 15 ≤ (1 / σ) ^ 15 :=
          pow_le_pow_left₀ (by norm_num) (one_div_le_one_div_of_le hσ_pos hσ_le) 15
        linarith [show (3 : ℝ) < (1 / (0.902 : ℝ)) ^ 15 by norm_num]
      have hlog_lt : Real.log (1 + Real.sqrt rad) / Real.log (1 / σ) < ((15 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hlog_den_pos, ← Real.log_pow]
        exact Real.log_lt_log (by positivity) (by linarith)
      have hfl : Nat.floor (Real.log (1 + Real.sqrt rad) / Real.log (1 / σ)) < 15 :=
        (Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith [Real.sqrt_nonneg rad]))
          hlog_den_pos.le)).mpr hlog_lt
      exact Nat.succ_le_of_lt hfl
  exact ⟨hcu, hcs_plus, hmin_rounds⟩

/-- **Experiment B small-gain trajectory instantiation (`subsec:exp_smooth`, Appendix H.6)**:
With $T = 10$, $\eta = 0.003$, $\alpha = 0.249$, and zero initialization $u^0 = \mathbf 0$,
$\mathbf s^{0,0} = \mathbf 0$, the exact local block substitution trajectory
(`exactLocalCoupledIterate`) satisfies the contractive error recursion, finite-step bounds,
and asymptotic `limsup` tracking bounds of Theorem 2 (`small_gain_2ts_exactLocalSub`). -/
theorem expB_small_gain_trajectory :
    let σ := dliContractionFactor commGraph4 expBPartition 0.249
    let L_blk := maxBlockLip (fun _ : Fin 4 ↦ expBLBound)
    let G_max := maxCoordMapNorm expBU expBGrad
    let q_T := smallGainFactor 4 10 σ 0.003 L_blk
    let traj := exactLocalCoupledIterate commGraph4 expBPartition expBUBlock
      expBBlockGrad 0.249 0.003 10 0 0
    let e₀ : ℕ → ℝ := fun k ↦ ‖toEucl ((traj k).2 - consensusStack 4 (traj k).1.ofLp)‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun commGraph4 expBPartition 0.249 10
          (fun i ↦ (toBlockEucl expBPartition i (traj k).1).ofLp) (traj k).2 -
        consensusStack 4 (traj k).1.ofLp)‖
    σ < 1 ∧ σ ^ 10 < 1 ∧
      (∀ k : ℕ, e₀ (k + 1) ≤ q_T * e₀ k + Real.sqrt (4 : ℝ) * 0.003 * G_max) ∧
      (∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 +
        Real.sqrt (4 : ℝ) * 0.003 * G_max * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (4 : ℝ) * 0.003 * G_max / (1 - q_T) ∧
      (∀ k : ℕ, eT k ≤ σ ^ 10 * q_T ^ k * e₀ 0 +
        Real.sqrt (4 : ℝ) * 0.003 * G_max * σ ^ 10 * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (4 : ℝ) * 0.003 * G_max * σ ^ 10 / (1 - q_T) := by
  intro σ L_blk G_max q_T traj e₀ eT
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound_def]; positivity
  have hsg := small_gain_2ts_exactLocalSub (by omega : 2 ≤ 4) commGraph4_connected
    expBPartition (by norm_num : (0 : ℝ) < 0.249)
    (fun i ↦ by have := commGraph4_lapMatrix_eigenvalues_le_four i; linarith)
    (by omega : 1 ≤ 10) (by norm_num : (0 : ℝ) < 0.003)
    (fun i ↦ (expBUBlock_properties i).1) (fun i ↦ (expBUBlock_properties i).2.1)
    (fun i ↦ (expBUBlock_properties i).2.2) expBBlockGrad (fun _ ↦ expBLBound)
    (fun _ ↦ hL_nonneg) (fun i x _ y _ ↦ expBBlockGrad_lipschitz i x y)
    expB_zero_mem_expBU 0 expB_theorem2_small_gain
  dsimp only at hsg
  rw [expB_globalCoordMap_eq] at hsg
  exact hsg

/-- **Experiment B Theorem 4 instantiation (`subsec:exp_smooth`, Appendix H.3–H.4)**:
At $T = 15$, $\eta = 0.003$, $\varepsilon = 0.005$, $\tau = 0.5$, $\kappa_s = 10$ starting from
$u^0 = \mathbf 0$ and $\mathbf s^{0,0} = \mathbf 0$, the exact local substitution trajectory
(`exactLocalCoupledIterate`) satisfies finite-length convergence
$\sum_{k=0}^\infty \|\xi^{k+1} - \xi^k\| < \infty$ to a critical point $\xi^\star = (u^\star,
\mathbf s^\star)$ with $-g(u^\star) \in N_{\mathcal U}(u^\star)$ and
$\mathbf s^\star = \mathbf 1_4 \otimes u^\star$. -/
theorem expB_theorem4_kl_convergence :
    let U := expBU
    let traj := exactLocalCoupledIterate commGraph4 expBPartition expBUBlock expBBlockGrad
      0.249 0.003 15 0 0
    let ξ : ℕ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4 × Fin 4) :=
      fun k ↦ ((traj k).1, toEucl (traj k).2)
    Summable (fun k ↦ ‖ξ (k + 1) - ξ k‖) ∧
      ∃ ξ_star : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4 × Fin 4),
        Tendsto ξ atTop (𝓝 ξ_star) ∧
        (0 : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4 × Fin 4)) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (lyapunovPsi U expBObjective 10) ξ_star ∧
        -expBGrad ξ_star.1 ∈ Optimization.normalCone U ξ_star.1 ∧
        ξ_star.2 = toEucl (consensusStack 4 ξ_star.1.ofLp) := by
  intro U traj ξ
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound_def]; positivity
  obtain ⟨hcu, hcs_plus, _⟩ := expB_descent_margins
  have hkl := kl_convergence_potential_exactLocalSub expBPartition
    (commGraph4_dliContractionFactor_lt_one expBPartition) (fun i ↦ (expBUBlock_properties i).1)
    (fun i ↦ (expBUBlock_properties i).2.1) (fun i ↦ (expBUBlock_properties i).2.2)
    expBBlockGrad (fun _ ↦ expBLBound) (fun _ ↦ hL_nonneg)
    (fun i x _ y _ ↦ expBBlockGrad_lipschitz i x y) expBObjective_contDiff_and_grad.1
    (fun u _ ↦ by
      rw [(expBObjective_contDiff_and_grad.2 u).gradient, expB_globalCoordMap_eq])
    (fun x _ y _ ↦ by
      rw [(expBObjective_contDiff_and_grad.2 x).gradient,
        (expBObjective_contDiff_and_grad.2 y).gradient]
      exact expBGrad_lipschitz x y)
    expBObjective_isSemialgebraicMap expBU_isSemialgebraic
    (by omega : 1 ≤ 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hcu hcs_plus expB_zero_mem_expBU 0
  dsimp only at hkl; rw [expB_globalCoordMap_eq] at hkl; exact hkl

/-- **Experiment B Corollary 3 instantiation (`subsec:exp_smooth`, Appendix H.4)**: At
$T = 15$, $\nu = 1$, $\eta = 0.003$, $\varepsilon = 0.005$, $\tau = 0.5$, $\kappa_s = 10$
starting from $u^0 = \mathbf 0$ and $\mathbf s^{0,0} = \mathbf 0$, the round-budget threshold
$T_{\min}^{\mathrm{abs}}(1) \le 15$ yields strictly positive summed-absorption coefficients and
the finite-horizon summed descent inequality of `cor:absorption`. -/
theorem expB_cor3_summed_absorption :
    let σ := dliContractionFactor commGraph4 expBPartition 0.249
    let L_blk := maxBlockLip (fun _ : Fin 4 ↦ expBLBound)
    let cTildeU := descentTildeCu 4 0.003 expBLBound 0.005 0.5 10
    let cs := descentCs 15 σ 10
    let cTildeE := descentTildeCe 0.005 L_blk 0.5 10
    let traj := exactLocalCoupledIterate commGraph4 expBPartition expBUBlock
      expBBlockGrad 0.249 0.003 15 0 0
    let u : ℕ → EuclideanSpace ℝ (Fin 4) := fun k ↦ (traj k).1
    let s : ℕ → EuclideanSpace ℝ (Fin 4 × Fin 4) := fun k ↦ toEucl (traj k).2
    0 < cTildeU - cTildeE * estimatorL2Gain 4 15 σ 1 ∧ 0 < cs ∧
      ∀ K : ℕ,
        ∑ k ∈ Finset.range K,
            ((cTildeU - cTildeE * estimatorL2Gain 4 15 σ 1) * ‖u (k + 1) - u k‖ ^ 2 +
              cs * ‖s (k + 1) - s k‖ ^ 2) ≤
          lyapunovPsiReal expBObjective 10 (u 0) (s 0) -
            lyapunovPsiReal expBObjective 10 (u K) (s K) := by
  intro σ L_blk cTildeU cs cTildeE traj u s
  have hL_nonneg : 0 ≤ expBLBound := by rw [expBLBound_def]; positivity
  obtain ⟨hcu, _, hmin⟩ := expB_descent_margins
  obtain ⟨hc1, hc2⟩ := summed_absorption_of_ge_minAbsorptionRounds (by omega : 1 ≤ 4)
    expBPartition (commGraph4_dliContractionFactor_lt_one expBPartition)
    (fun _ ↦ expBLBound) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcu hmin
  refine ⟨hc1, hc2, fun K ↦ ?_⟩
  have hsum := summed_absorption_bound_exactLocalSub expBPartition
    (commGraph4_dliContractionFactor_lt_one expBPartition)
    (fun i ↦ (expBUBlock_properties i).1) (fun i ↦ (expBUBlock_properties i).2.1)
    (fun i ↦ (expBUBlock_properties i).2.2) expBBlockGrad (fun _ ↦ expBLBound)
    (fun _ ↦ hL_nonneg) (fun i x _ y _ ↦ expBBlockGrad_lipschitz i x y)
    (fun u _ ↦ (expBObjective_contDiff_and_grad.2 u).hasFDerivAt.differentiableAt)
    (fun u _ ↦ by
      rw [(expBObjective_contDiff_and_grad.2 u).gradient, expB_globalCoordMap_eq])
    (fun x _ y _ ↦ by
      rw [(expBObjective_contDiff_and_grad.2 x).gradient,
        (expBObjective_contDiff_and_grad.2 y).gradient]
      exact expBGrad_lipschitz x y)
    (by omega : 1 ≤ 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcu
    expB_zero_mem_expBU 0 (by norm_num : (0 : ℝ) < 1) K
  dsimp only at hsum
  have hcs0 : consensusStack 4 (0 : EuclideanSpace ℝ (Fin 4)).ofLp = 0 := by
    ext ⟨i, l⟩; rfl
  have he0 : ‖toEucl ((0 : Fin 4 × Fin 4 → ℝ) -
      consensusStack 4 (0 : EuclideanSpace ℝ (Fin 4)).ofLp)‖ = 0 := by
    rw [hcs0, sub_self, toEucl_zero, norm_zero]
  rw [he0, zero_pow (by omega), mul_zero, add_zero] at hsum
  exact hsum

end Papers.arxiv_2609_10201
