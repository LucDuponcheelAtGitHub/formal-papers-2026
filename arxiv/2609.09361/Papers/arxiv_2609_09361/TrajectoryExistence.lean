module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Shuangqing Wei, Truong X.
   Nghiem, "Communication-efficient ADMM over Hierarchical Networks", arXiv:2609.09361 (v2),
   https://arxiv.org/abs/2609.09361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09361.Convergence

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Forward-Pass Subproblem Solvability and hADMM Trajectory Existence

Proves strong convexity of every level subproblem in the forward pass of Hierarchical ADMM
(`hADMM`), existence and uniqueness of each forward step (`IsForwardStep` and
`IsDistributedForwardStep`), and existence and uniqueness of complete recursive hADMM trajectories
(`IsHADMMTrajectory`) from arbitrary initial iterates `(x₀, y₀)` under Scenarios 1, 2, and 3,
using standard Lean axioms only.

## Main declarations

- **Level subproblem strong convexity**:
  `HierOptProblem.strongConvexOn_augLagrangian_update_of_isScenario1`,
  `HierOptProblem.strongConvexOn_augLagrangian_update_of_isScenario2`.
- **Forward-pass solvability & uniqueness**:
  `HierOptProblem.existsUnique_isForwardStep_of_strongConvex`,
  `HierOptProblem.existsUnique_isForwardStep_of_isScenario1`,
  `HierOptProblem.exists_isForwardStep_of_isScenario1`,
  `HierOptProblem.existsUnique_isForwardStep_of_isScenario2`,
  `HierOptProblem.exists_isForwardStep_of_isScenario2`,
  `HierOptProblem.existsUnique_isForwardStep`, `HierOptProblem.exists_isForwardStep`,
  `HierOptProblem.exists_isDistributedForwardStep`.
- **Recursive hADMM trajectory existence & uniqueness**:
  `HierOptProblem.exists_isHADMMTrajectory_of_step`,
  `HierOptProblem.existsUnique_isHADMMTrajectory_of_uniqueStep`,
  `HierOptProblem.existsUnique_isHADMMTrajectory_of_isScenario1`,
  `HierOptProblem.exists_isHADMMTrajectory_of_isScenario1`,
  `HierOptProblem.existsUnique_isHADMMTrajectory_of_isScenario2`,
  `HierOptProblem.exists_isHADMMTrajectory_of_isScenario2`,
  `HierOptProblem.existsUnique_isHADMMTrajectory_of_isScenario3`,
  `HierOptProblem.exists_isHADMMTrajectory_of_isScenario3`,
  `HierOptProblem.existsUnique_isHADMMTrajectory`, `HierOptProblem.exists_isHADMMTrajectory`.
- **Constructive-trajectory convergence theorems (Theorems 1 & 2)**:
  `HierOptProblem.theorem_converge_from_init`,
  `HierOptProblem.theorem_converge_singleton_from_init`,
  `HierOptProblem.theorem_convergence_strcon_from_init`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.09361v2`), Sections
`\ref{sec:hADMM-algorithm}` and `\ref{sec:convergence}` (`\eqref{eq:forward}`,
`\eqref{eq:backward}`, `\ref{scn:convex_rank}`, `\ref{scn:str_convex}`, and `\ref{ass:Lipschitz}`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_09361

namespace HierOptProblem

/-! ### 1. Strongly Convex Global Minimization and Quadratic Penalty Helpers -/

section ConvexHelpers

private lemma existsUnique_isMin_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ}
    (hF : StrongConvexOn Set.univ μ F) :
    ∃! zStar : E, ∀ z : E, F zStar ≤ F z := by
  have hconv : ConvexOn ℝ Set.univ F := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    have h := hF.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have hnn : 0 ≤ a * b * (μ / 2 * ‖x - y‖ ^ 2) := by positivity
    linarith⟩
  have hcont : Continuous F := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  obtain ⟨u₀, _, hmin₁⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  let m : ℝ := F u₀
  have hm : ∀ u : E, ‖u‖ ≤ 1 → m ≤ F u := fun u hu ↦
    hmin₁ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)
  have hquad : ∀ z : E, 1 < ‖z‖ →
      (μ / 2) * ‖z‖ ^ 2 - (F 0 - m + μ / 2) * ‖z‖ + F 0 ≤ F z := by
    intro z hz
    let r : ℝ := ‖z‖
    have hr_pos : 0 < r := zero_lt_one.trans hz
    let t : ℝ := 1 / r
    have ht_pos : 0 < t := one_div_pos.mpr hr_pos
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hr_pos).mpr hz.le)
    have hcomb := hF.2 (Set.mem_univ z) (Set.mem_univ (0 : E)) ht_pos.le h1t_nn (by ring)
    simp only [smul_eq_mul, smul_zero, add_zero, sub_zero] at hcomb
    have hnorm_tz : ‖t • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      change (1 / r) * r ≤ 1
      rw [one_div_mul_cancel hr_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left ((hm (t • z) hnorm_tz).trans hcomb) hr_pos.le
    have h1 : r * (t * F z) = F z := by dsimp only [t]; field_simp [hr_pos.ne']
    have h2 : r * ((1 - t) * F 0) = (r - 1) * F 0 := by dsimp only [t]; field_simp [hr_pos.ne']
    have h3 : r * (t * (1 - t) * (μ / 2 * r ^ 2)) = (μ / 2) * r ^ 2 - (μ / 2) * r := by
      dsimp only [t]; field_simp [hr_pos.ne']
    linarith
  let R : ℝ := (|F 0 - m + μ / 2| + 1) / (μ / 2) + 1
  have hμ2_pos : 0 < μ / 2 := half_pos hμ
  have hR_gt_one : 1 < R := by
    dsimp only [R]
    have : 0 < (|F 0 - m + μ / 2| + 1) / (μ / 2) := by positivity
    linarith
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  have hout : ∀ z : E, R < ‖z‖ → F 0 < F z := by
    intro z hz
    have hz1 : 1 < ‖z‖ := hR_gt_one.trans hz
    have hq := hquad z hz1
    have hstep1 : (|F 0 - m + μ / 2| + 1) / (μ / 2) < ‖z‖ := by dsimp only [R] at hz; linarith
    have hstep2 : |F 0 - m + μ / 2| + 1 < (μ / 2) * ‖z‖ := by
      have := (div_lt_iff₀ hμ2_pos).mp hstep1; linarith
    have hprod : 0 < ‖z‖ * ((μ / 2) * ‖z‖ - (F 0 - m + μ / 2)) :=
      mul_pos (zero_lt_one.trans hz1) (by linarith [le_abs_self (F 0 - m + μ / 2)])
    nlinarith
  obtain ⟨zStar, _, hminR⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  have hzStar_min : ∀ z : E, F zStar ≤ F z := fun z ↦ by
    by_cases hball : ‖z‖ ≤ R
    · exact hminR (by simpa only [Metric.mem_closedBall, dist_zero_right] using hball)
    · exact (hminR (Metric.mem_closedBall_self hR_pos.le)).trans (hout z (not_le.mp hball)).le
  refine ⟨zStar, hzStar_min, fun z hz ↦ ?_⟩
  by_contra hne
  have hcomb := hF.2 (Set.mem_univ z) (Set.mem_univ zStar)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcomb
  have hstrict : 0 < (1 / 2 : ℝ) * (1 / 2 : ℝ) * (μ / 2 * ‖z - zStar‖ ^ 2) :=
    mul_pos (by norm_num)
      (mul_pos hμ2_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
  linarith [hz ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar),
    hzStar_min ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • zStar)]

private lemma affine_quad_convex_identity {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (v y₀ : F) (ρ : ℝ)
    (z₁ z₂ : E) {a b : ℝ} (hab : a + b = 1) :
    (⟪y₀, L (a • z₁ + b • z₂) + v⟫_ℝ + (ρ / 2) * ‖L (a • z₁ + b • z₂) + v‖ ^ 2) =
      a * (⟪y₀, L z₁ + v⟫_ℝ + (ρ / 2) * ‖L z₁ + v‖ ^ 2) +
        b * (⟪y₀, L z₂ + v⟫_ℝ + (ρ / 2) * ‖L z₂ + v‖ ^ 2) -
        a * b * ((ρ / 2) * ‖L (z₁ - z₂)‖ ^ 2) := by
  let p₁ : F := L z₁ + v
  let p₂ : F := L z₂ + v
  have hcomb : L (a • z₁ + b • z₂) + v = a • p₁ + b • p₂ := by
    have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
    calc
      L (a • z₁ + b • z₂) + v = a • L z₁ + b • L z₂ + (a • v + b • v) := by
        rw [map_add, map_smul, map_smul, hv]
      _ = a • p₁ + b • p₂ := by simp only [p₁, p₂, smul_add]; abel
  have hsub : p₁ - p₂ = L (z₁ - z₂) := by simp only [p₁, p₂, map_sub]; abel
  have hlin : ⟪y₀, a • p₁ + b • p₂⟫_ℝ = a * ⟪y₀, p₁⟫_ℝ + b * ⟪y₀, p₂⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hnorm_comb : ‖a • p₁ + b • p₂‖ ^ 2 =
      a ^ 2 * ‖p₁‖ ^ 2 + 2 * a * b * ⟪p₁, p₂⟫_ℝ + b ^ 2 * ‖p₂‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, real_inner_comm p₂ p₁]
    ring
  have hb : b = 1 - a := by linarith
  rw [hcomb, ← hsub, hlin, hnorm_comb, norm_sub_sq_real p₁ p₂, hb]
  ring

private lemma convexOn_inner_add_half_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (v y₀ : F) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (fun z ↦ ⟪y₀, L z + v⟫_ℝ + (ρ / 2) * ‖L z + v‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [affine_quad_convex_identity L v y₀ ρ z₁ z₂ hab]
  have hnn : 0 ≤ a * b * ((ρ / 2) * ‖L (z₁ - z₂)‖ ^ 2) := by positivity
  linarith

private lemma strongConvexOn_inner_add_half_mul_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →ₗ[ℝ] F) (v y₀ : F) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hcoerc : ∀ z : E, c * ‖z‖ ≤ ‖L z‖) :
    StrongConvexOn Set.univ (ρ * c ^ 2)
      (fun z ↦ ⟪y₀, L z + v⟫_ℝ + (ρ / 2) * ‖L z + v‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [affine_quad_convex_identity L v y₀ ρ z₁ z₂ hab]
  have hsq : c ^ 2 * ‖z₁ - z₂‖ ^ 2 ≤ ‖L (z₁ - z₂)‖ ^ 2 := by
    have h1 := hcoerc (z₁ - z₂)
    have hnn : 0 ≤ c * ‖z₁ - z₂‖ := mul_nonneg hc.le (norm_nonneg _)
    nlinarith [sq_nonneg (‖L (z₁ - z₂)‖ - c * ‖z₁ - z₂‖)]
  have hcoeff : 0 ≤ a * b * (ρ / 2) := by positivity
  nlinarith

private lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {f g : E → ℝ} (hf : StrongConvexOn Set.univ μ f) (hg : ConvexOn ℝ Set.univ g) :
    StrongConvexOn Set.univ μ (fun z ↦ f z + g z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma convexOn_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [smul_eq_mul] using (hf i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

end ConvexHelpers

/-! ### 2. Level Subproblem Strong Convexity under Scenarios 1 and 2 -/

section SubproblemStrongConvexity

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root)

private lemma totalObj_update_eq (s : P.PrimalVec) (d : Fin (treeDepth G root))
    (z : LevelSpace P.nodeDim G root d) :
    P.totalObj (Function.update s d z) =
      P.levelCost d z + ∑ d' ∈ Finset.univ.erase d, P.levelCost d' (s d') := by
  rw [P.totalObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ d), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun d' hd' ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hd')]

variable [DecidableEq V]

private lemma layerResidual_update_castSucc (s : P.PrimalVec) (k : Fin (treeDepth G root - 1))
    (z : LevelSpace P.nodeDim G root k.castSucc) :
    P.layerResidual k (Function.update s k.castSucc z) =
      (P.levelMatrixA k).toEuclideanLin z +
        ((P.levelMatrixB k).toEuclideanLin (s k.succ) - P.levelVectorC k) := by
  rw [P.layerResidual_def]
  have h1 : Function.update s k.castSucc z k.castSucc = z := Function.update_self _ _ _
  have hne : (k.succ : Fin (treeDepth G root)) ≠ k.castSucc := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have h2 : Function.update s k.castSucc z k.succ = s k.succ := Function.update_of_ne hne _ _
  rw [h1, h2, add_sub_assoc]

private lemma layerResidual_update_succ (s : P.PrimalVec) (k : Fin (treeDepth G root - 1))
    (z : LevelSpace P.nodeDim G root k.succ) :
    P.layerResidual k (Function.update s k.succ z) =
      (P.levelMatrixB k).toEuclideanLin z +
        ((P.levelMatrixA k).toEuclideanLin (s k.castSucc) - P.levelVectorC k) := by
  rw [P.layerResidual_def]
  have h1 : Function.update s k.succ z k.succ = z := Function.update_self _ _ _
  have hne : (k.castSucc : Fin (treeDepth G root)) ≠ k.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have h2 : Function.update s k.succ z k.castSucc = s k.castSucc := Function.update_of_ne hne _ _
  rw [h1, h2]
  abel

private lemma layerResidual_update_of_ne (s : P.PrimalVec) {d : Fin (treeDepth G root)}
    {k : Fin (treeDepth G root - 1)} (hA : (k.castSucc : Fin (treeDepth G root)) ≠ d)
    (hB : (k.succ : Fin (treeDepth G root)) ≠ d) (z : LevelSpace P.nodeDim G root d) :
    P.layerResidual k (Function.update s d z) = P.layerResidual k s := by
  rw [P.layerResidual_def, P.layerResidual_def]
  have h1 : Function.update s d z k.castSucc = s k.castSucc := Function.update_of_ne hA _ _
  have h2 : Function.update s d z k.succ = s k.succ := Function.update_of_ne hB _ _
  rw [h1, h2]

private lemma convexOn_layerPenalty_update {ρ : ℝ} (hρ : 0 ≤ ρ) (s : P.PrimalVec)
    (y : P.DualVec) (d : Fin (treeDepth G root)) (k : Fin (treeDepth G root - 1)) :
    ConvexOn ℝ Set.univ (fun z ↦
      ⟪y k, P.layerResidual k (Function.update s d z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update s d z)‖ ^ 2) := by
  by_cases hA : (k.castSucc : Fin (treeDepth G root)) = d
  · subst hA
    simpa only [P.layerResidual_update_castSucc s k] using
      convexOn_inner_add_half_mul_norm_sq (P.levelMatrixA k).toEuclideanLin
        ((P.levelMatrixB k).toEuclideanLin (s k.succ) - P.levelVectorC k) (y k) hρ
  · by_cases hB : (k.succ : Fin (treeDepth G root)) = d
    · subst hB
      simpa only [P.layerResidual_update_succ s k] using
        convexOn_inner_add_half_mul_norm_sq (P.levelMatrixB k).toEuclideanLin
          ((P.levelMatrixA k).toEuclideanLin (s k.castSucc) - P.levelVectorC k) (y k) hρ
    · simpa only [P.layerResidual_update_of_ne s hA hB] using
        convexOn_const (⟪y k, P.layerResidual k s⟫_ℝ + (ρ / 2) * ‖P.layerResidual k s‖ ^ 2)
          convex_univ

private lemma strongConvexOn_layerPenalty_castSucc {ρ : ℝ} (hρ : 0 < ρ) (s : P.PrimalVec)
    (y : P.DualVec) (k : Fin (treeDepth G root - 1)) (hA : (P.levelMatrixA k)ᵀ.HasFullRowRank) :
    ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (fun z ↦
      ⟪y k, P.layerResidual k (Function.update s k.castSucc z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update s k.castSucc z)‖ ^ 2) := by
  obtain ⟨c, hc, hcoerc⟩ :=
    exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose hA
  refine ⟨ρ * c ^ 2, by positivity, ?_⟩
  simpa only [P.layerResidual_update_castSucc s k] using
    strongConvexOn_inner_add_half_mul_norm_sq (P.levelMatrixA k).toEuclideanLin
      ((P.levelMatrixB k).toEuclideanLin (s k.succ) - P.levelVectorC k) (y k) hρ hc hcoerc

private lemma strongConvexOn_layerPenalty_succ {ρ : ℝ} (hρ : 0 < ρ) (s : P.PrimalVec)
    (y : P.DualVec) (k : Fin (treeDepth G root - 1)) (hB : (P.levelMatrixB k)ᵀ.HasFullRowRank) :
    ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn Set.univ μ (fun z ↦
      ⟪y k, P.layerResidual k (Function.update s k.succ z)⟫_ℝ +
        (ρ / 2) * ‖P.layerResidual k (Function.update s k.succ z)‖ ^ 2) := by
  obtain ⟨c, hc, hcoerc⟩ :=
    exists_pos_mul_norm_le_norm_toEuclideanLin_of_hasFullRowRank_transpose hB
  refine ⟨ρ * c ^ 2, by positivity, ?_⟩
  simpa only [P.layerResidual_update_succ s k] using
    strongConvexOn_inner_add_half_mul_norm_sq (P.levelMatrixB k).toEuclideanLin
      ((P.levelMatrixA k).toEuclideanLin (s k.castSucc) - P.levelVectorC k) (y k) hρ hc hcoerc

/-- Under Scenario 1 with `ρ > 0`, every single-level augmented Lagrangian update subproblem is
strongly convex on `Set.univ`. -/
theorem strongConvexOn_augLagrangian_update_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (s : P.PrimalVec) (y : P.DualVec) (d : Fin (treeDepth G root)) :
    ∃ μ : ℝ, 0 < μ ∧
      StrongConvexOn Set.univ μ (fun z ↦ P.augLagrangian ρ (Function.update s d z) y) := by
  have hS1' := P.isScenario1_def.mp hS1
  have hpen_str : ∃ (k₀ : Fin (treeDepth G root - 1)) (μ : ℝ), 0 < μ ∧
      StrongConvexOn Set.univ μ (fun z ↦
        ⟪y k₀, P.layerResidual k₀ (Function.update s d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k₀ (Function.update s d z)‖ ^ 2) := by
    by_cases hd0 : d.1 = 0
    · obtain ⟨k₀, hk₀_eq, hk₀⟩ : ∃ k₀ : Fin (treeDepth G root - 1),
          k₀ = ⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩ ∧
          (k₀.castSucc : Fin (treeDepth G root)) = d :=
        ⟨⟨0, Nat.lt_pred_iff.mpr (two_le_treeDepth hG root)⟩, rfl, Fin.ext (by simp [hd0])⟩
      have hA : (P.levelMatrixA k₀)ᵀ.HasFullRowRank := hk₀_eq ▸ hS1'.1
      subst hk₀
      obtain ⟨μ, hμ, hstr⟩ := P.strongConvexOn_layerPenalty_castSucc hρ s y k₀ hA
      exact ⟨k₀, μ, hμ, hstr⟩
    · have hdpos : 0 < d.1 := Nat.pos_of_ne_zero hd0
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (treeDepth G root - 1),
          (k₀.succ : Fin (treeDepth G root)) = d :=
        ⟨⟨d.1 - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hdpos) d.isLt⟩, Fin.ext (by simp; omega)⟩
      subst hk₀
      obtain ⟨μ, hμ, hstr⟩ := P.strongConvexOn_layerPenalty_succ hρ s y k₀ (hS1'.2 k₀)
      exact ⟨k₀, μ, hμ, hstr⟩
  obtain ⟨k₀, μ, hμ, hstr_k₀⟩ := hpen_str
  refine ⟨μ, hμ, ?_⟩
  have htot_conv : ConvexOn ℝ Set.univ (fun z ↦ P.totalObj (Function.update s d z)) := by
    have hfun : (fun z ↦ P.totalObj (Function.update s d z)) =
        P.levelCost d + fun _ ↦ ∑ d' ∈ Finset.univ.erase d, P.levelCost d' (s d') :=
      funext (P.totalObj_update_eq s d)
    rw [hfun]
    exact (P.convexOn_levelCost d).add (convexOn_const _ convex_univ)
  have hrest_conv : ConvexOn ℝ Set.univ (fun z ↦
      ∑ k ∈ Finset.univ.erase k₀,
        (⟪y k, P.layerResidual k (Function.update s d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k (Function.update s d z)‖ ^ 2)) :=
    convexOn_finset_sum (Finset.univ.erase k₀) _
      fun k _ ↦ P.convexOn_layerPenalty_update hρ.le s y d k
  have hfun : (fun z ↦ P.augLagrangian ρ (Function.update s d z) y) =
      fun z ↦
        (⟪y k₀, P.layerResidual k₀ (Function.update s d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k₀ (Function.update s d z)‖ ^ 2) +
        (P.totalObj (Function.update s d z) +
          ∑ k ∈ Finset.univ.erase k₀,
            (⟪y k, P.layerResidual k (Function.update s d z)⟫_ℝ +
              (ρ / 2) * ‖P.layerResidual k (Function.update s d z)‖ ^ 2)) := by
    funext z
    rw [P.augLagrangian_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    ring
  rw [hfun]
  exact strongConvexOn_add_convexOn hstr_k₀ (htot_conv.add hrest_conv)

/-- Under Scenario 2 with `ρ > 0`, every single-level augmented Lagrangian update subproblem at
depth `d` is strongly convex with modulus `2 * α d`. -/
theorem strongConvexOn_augLagrangian_update_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ) (s : P.PrimalVec) (y : P.DualVec)
    (d : Fin (treeDepth G root)) :
    StrongConvexOn Set.univ (2 * α d)
      (fun z ↦ P.augLagrangian ρ (Function.update s d z) y) := by
  have hS2d := ((P.isScenario2_def α).mp hS2) d
  have hpen_conv : ConvexOn ℝ Set.univ (fun z ↦
      ∑ k : Fin (treeDepth G root - 1),
        (⟪y k, P.layerResidual k (Function.update s d z)⟫_ℝ +
          (ρ / 2) * ‖P.layerResidual k (Function.update s d z)‖ ^ 2)) :=
    convexOn_finset_sum Finset.univ _ fun k _ ↦ P.convexOn_layerPenalty_update hρ.le s y d k
  have hfun : (fun z ↦ P.augLagrangian ρ (Function.update s d z) y) =
      fun z ↦ P.levelCost d z +
        ((∑ d' ∈ Finset.univ.erase d, P.levelCost d' (s d')) +
          ∑ k : Fin (treeDepth G root - 1),
            (⟪y k, P.layerResidual k (Function.update s d z)⟫_ℝ +
              (ρ / 2) * ‖P.layerResidual k (Function.update s d z)‖ ^ 2)) := by
    funext z
    rw [P.augLagrangian_def, P.totalObj_update_eq s d z]
    ring
  rw [hfun]
  exact strongConvexOn_add_convexOn hS2d.2.2 ((convexOn_const _ convex_univ).add hpen_conv)

end SubproblemStrongConvexity

/-! ### 3. Forward-Pass Solvability and Uniqueness -/

section ForwardStepExistence

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root)

private lemma forwardPrefix_congr {x w₁ w₂ : P.PrimalVec} {d : Fin (treeDepth G root)}
    (h : ∀ d' : Fin (treeDepth G root), d'.1 < d.1 → w₁ d' = w₂ d') :
    P.forwardPrefix x w₁ d = P.forwardPrefix x w₂ d := by
  funext d'
  by_cases hlt : d'.1 < d.1
  · rw [P.forwardPrefix_lt x w₁ d d' hlt, P.forwardPrefix_lt x w₂ d d' hlt, h d' hlt]
  · rw [P.forwardPrefix_ge x w₁ d d' (not_lt.mp hlt), P.forwardPrefix_ge x w₂ d d' (not_lt.mp hlt)]

variable [DecidableEq V]

/-- Existence and uniqueness of a forward-pass step whenever every single-level augmented
Lagrangian update subproblem is strongly convex. -/
theorem existsUnique_isForwardStep_of_strongConvex {ρ : ℝ}
    (hstr : ∀ (d : Fin (treeDepth G root)) (s : P.PrimalVec) (y : P.DualVec),
      ∃ μ : ℝ, 0 < μ ∧
        StrongConvexOn Set.univ μ (fun z ↦ P.augLagrangian ρ (Function.update s d z) y))
    (x : P.PrimalVec) (y : P.DualVec) :
    ∃! xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y := by
  have hbuild : ∀ n : ℕ, n ≤ treeDepth G root →
      ∃ w : P.PrimalVec, ∀ (d : Fin (treeDepth G root)), d.1 < n →
        ∀ z : LevelSpace P.nodeDim G root d,
          P.augLagrangian ρ (Function.update (P.forwardPrefix x w d) d (w d)) y ≤
            P.augLagrangian ρ (Function.update (P.forwardPrefix x w d) d z) y := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨x, fun d hd ↦ absurd hd (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hn)
      let d₀ : Fin (treeDepth G root) := ⟨n, hn⟩
      obtain ⟨μ, hμ, hstr₀⟩ := hstr d₀ (P.forwardPrefix x w d₀) y
      obtain ⟨zStar, hzStar, _⟩ := existsUnique_isMin_of_strongConvexOn hμ hstr₀
      refine ⟨Function.update w d₀ zStar, fun d hd z ↦ ?_⟩
      have hagree : ∀ d' : Fin (treeDepth G root), d'.1 < d.1 →
          Function.update w d₀ zStar d' = w d' := fun d' hd' ↦
        Function.update_of_ne (fun h ↦ by have : d'.1 = n := congrArg Fin.val h; omega) zStar w
      rw [P.forwardPrefix_congr hagree]
      by_cases hlt : d.1 < n
      · rw [Function.update_of_ne (fun h ↦ by have : d.1 = n := congrArg Fin.val h; omega)]
        exact hw d hlt z
      · have heq : d = d₀ := Fin.ext (by simp [d₀]; omega)
        subst heq
        rw [Function.update_self]
        exact hzStar z
  obtain ⟨xNext, hxNext⟩ := hbuild (treeDepth G root) le_rfl
  refine ⟨xNext, (P.isForwardStep_def ρ x xNext y).mpr (fun d z ↦ hxNext d d.isLt z), ?_⟩
  intro x' hx'
  have heq_nat : ∀ n : ℕ, ∀ d : Fin (treeDepth G root), d.1 = n → x' d = xNext d := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hd
      have hpref : P.forwardPrefix x x' d = P.forwardPrefix x xNext d :=
        P.forwardPrefix_congr fun d' hd' ↦ ih d'.1 (hd ▸ hd') d' rfl
      obtain ⟨μ, hμ, hstr_d⟩ := hstr d (P.forwardPrefix x xNext d) y
      obtain ⟨zStar, _, hzUniq⟩ := existsUnique_isMin_of_strongConvexOn hμ hstr_d
      have h1 : x' d = zStar := hzUniq (x' d) fun z ↦ by
        simpa only [hpref] using ((P.isForwardStep_def ρ x x' y).mp hx') d z
      have h2 : xNext d = zStar := hzUniq (xNext d) fun z ↦ hxNext d d.isLt z
      exact h1.trans h2.symm
  exact funext fun d ↦ heq_nat d.1 d rfl

/-- Existence and uniqueness of the forward-pass step under Scenario 1 with `ρ > 0`. -/
theorem existsUnique_isForwardStep_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (x : P.PrimalVec) (y : P.DualVec) :
    ∃! xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y :=
  P.existsUnique_isForwardStep_of_strongConvex
    (fun d s y' ↦ P.strongConvexOn_augLagrangian_update_of_isScenario1 hρ hS1 s y' d) x y

/-- Existence of a forward-pass step under Scenario 1 with `ρ > 0`. -/
theorem exists_isForwardStep_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (x : P.PrimalVec) (y : P.DualVec) :
    ∃ xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y :=
  (P.existsUnique_isForwardStep_of_isScenario1 hρ hS1 x y).exists

/-- Existence and uniqueness of the forward-pass step under Scenario 2 with `ρ > 0`. -/
theorem existsUnique_isForwardStep_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ) (x : P.PrimalVec) (y : P.DualVec) :
    ∃! xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y :=
  P.existsUnique_isForwardStep_of_strongConvex
    (fun d s y' ↦
      ⟨2 * α d, mul_pos two_pos (((P.isScenario2_def α).mp hS2) d).1,
        P.strongConvexOn_augLagrangian_update_of_isScenario2 hS2 hρ s y' d⟩) x y

/-- Existence of a forward-pass step under Scenario 2 with `ρ > 0`. -/
theorem exists_isForwardStep_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ) (x : P.PrimalVec) (y : P.DualVec) :
    ∃ xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y :=
  (P.existsUnique_isForwardStep_of_isScenario2 hS2 hρ x y).exists

/-- Combined existence and uniqueness of the forward-pass step under Scenario 1 or Scenario 2. -/
theorem existsUnique_isForwardStep {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (∃ _ : Nontrivial V, P.IsScenario1) ∨ ∃ α, P.IsScenario2 α)
    (x : P.PrimalVec) (y : P.DualVec) :
    ∃! xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y := by
  rcases hS with ⟨_, hS1⟩ | ⟨α, hS2⟩
  · exact P.existsUnique_isForwardStep_of_isScenario1 hρ hS1 x y
  · exact P.existsUnique_isForwardStep_of_isScenario2 hS2 hρ x y

/-- Combined existence of a forward-pass step under Scenario 1 or Scenario 2. -/
theorem exists_isForwardStep {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (∃ _ : Nontrivial V, P.IsScenario1) ∨ ∃ α, P.IsScenario2 α)
    (x : P.PrimalVec) (y : P.DualVec) :
    ∃ xNext : P.PrimalVec, P.IsForwardStep ρ x xNext y :=
  (P.existsUnique_isForwardStep hρ hS x y).exists

/-- Combined existence of a distributed nodewise forward-pass step under Scenario 1 or
Scenario 2. -/
theorem exists_isDistributedForwardStep {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (∃ _ : Nontrivial V, P.IsScenario1) ∨ ∃ α, P.IsScenario2 α)
    (x : P.PrimalVec) (y : P.DualVec) :
    ∃ xNext : P.PrimalVec, P.IsDistributedForwardStep ρ x xNext y := by
  obtain ⟨xNext, hxNext⟩ := P.exists_isForwardStep hρ hS x y
  exact ⟨xNext, (P.isForwardStep_iff_isDistributedForwardStep hρ.ne' x xNext y).mp hxNext⟩

end ForwardStepExistence

/-! ### 4. Recursive hADMM Trajectory Existence and Uniqueness -/

section TrajectoryExistence

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree} {root : V}
  (P : HierOptProblem V G hG root) [DecidableEq V]

/-- Recursive construction of a complete hADMM trajectory from any forward-step existence rule. -/
theorem exists_isHADMMTrajectory_of_step {ρ : ℝ}
    (hstep : ∀ x y, ∃ xNext, P.IsForwardStep ρ x xNext y)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  let nextX : P.PrimalVec → P.DualVec → P.PrimalVec := fun x y ↦ Classical.choose (hstep x y)
  let seq : ℕ → P.PrimalVec × P.DualVec :=
    Nat.rec (x₀, y₀) fun _ cur ↦
      let xNext := nextX cur.1 cur.2
      (xNext, P.backwardDualUpdate ρ xNext cur.2)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, ?_⟩
  rw [P.isHADMMTrajectory_def]
  exact fun k ↦ ⟨Classical.choose_spec (hstep (seq k).1 (seq k).2), rfl⟩

/-- Existence and uniqueness of the complete hADMM trajectory from any initial iterate `(x₀, y₀)`
whenever each forward step is uniquely solvable. -/
theorem existsUnique_isHADMMTrajectory_of_uniqueStep {ρ : ℝ}
    (huniq : ∀ x y, ∃! xNext, P.IsForwardStep ρ x xNext y)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃! traj : (ℕ → P.PrimalVec) × (ℕ → P.DualVec),
      traj.1 0 = x₀ ∧ traj.2 0 = y₀ ∧ P.IsHADMMTrajectory ρ traj.1 traj.2 := by
  obtain ⟨xSeq, ySeq, hx0, hy0, htraj⟩ :=
    P.exists_isHADMMTrajectory_of_step (fun x y ↦ (huniq x y).exists) x₀ y₀
  refine ⟨(xSeq, ySeq), ⟨hx0, hy0, htraj⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx'0, hy'0, htraj'⟩
  have hpoint : ∀ k : ℕ, x' k = xSeq k ∧ y' k = ySeq k := fun k ↦ by
    induction k with
    | zero => exact ⟨hx'0.trans hx0.symm, hy'0.trans hy0.symm⟩
    | succ k ih =>
      obtain ⟨hxk, hyk⟩ := ih
      have hstep1 := ((P.isHADMMTrajectory_def ρ x' y').mp htraj') k
      have hstep2 := ((P.isHADMMTrajectory_def ρ xSeq ySeq).mp htraj) k
      have hstep1' : P.IsForwardStep ρ (xSeq k) (x' (k + 1)) (ySeq k) := by
        simpa only [hxk, hyk] using hstep1.1
      have hxsucc : x' (k + 1) = xSeq (k + 1) :=
        (huniq (xSeq k) (ySeq k)).unique hstep1' hstep2.1
      exact ⟨hxsucc, by rw [hstep1.2, hstep2.2, hxsucc, hyk]⟩
  exact Prod.ext (funext fun k ↦ (hpoint k).1) (funext fun k ↦ (hpoint k).2)

/-- Existence and uniqueness of the hADMM trajectory under Scenario 1 with `ρ > 0`. -/
theorem existsUnique_isHADMMTrajectory_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃! traj : (ℕ → P.PrimalVec) × (ℕ → P.DualVec),
      traj.1 0 = x₀ ∧ traj.2 0 = y₀ ∧ P.IsHADMMTrajectory ρ traj.1 traj.2 :=
  P.existsUnique_isHADMMTrajectory_of_uniqueStep
    (fun x y ↦ P.existsUnique_isForwardStep_of_isScenario1 hρ hS1 x y) x₀ y₀

/-- Existence of an hADMM trajectory under Scenario 1 with `ρ > 0`. -/
theorem exists_isHADMMTrajectory_of_isScenario1 [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  obtain ⟨⟨xSeq, ySeq⟩, h⟩ :=
    (P.existsUnique_isHADMMTrajectory_of_isScenario1 hρ hS1 x₀ y₀).exists
  exact ⟨xSeq, ySeq, h⟩

/-- Existence and uniqueness of the hADMM trajectory under Scenario 2 with `ρ > 0`. -/
theorem existsUnique_isHADMMTrajectory_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃! traj : (ℕ → P.PrimalVec) × (ℕ → P.DualVec),
      traj.1 0 = x₀ ∧ traj.2 0 = y₀ ∧ P.IsHADMMTrajectory ρ traj.1 traj.2 :=
  P.existsUnique_isHADMMTrajectory_of_uniqueStep
    (fun x y ↦ P.existsUnique_isForwardStep_of_isScenario2 hS2 hρ x y) x₀ y₀

/-- Existence of an hADMM trajectory under Scenario 2 with `ρ > 0`. -/
theorem exists_isHADMMTrajectory_of_isScenario2 {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  obtain ⟨⟨xSeq, ySeq⟩, h⟩ :=
    (P.existsUnique_isHADMMTrajectory_of_isScenario2 hS2 hρ x₀ y₀).exists
  exact ⟨xSeq, ySeq, h⟩

/-- Existence and uniqueness of the hADMM trajectory under Scenario 3 with `ρ > 0`. -/
theorem existsUnique_isHADMMTrajectory_of_isScenario3 {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃! traj : (ℕ → P.PrimalVec) × (ℕ → P.DualVec),
      traj.1 0 = x₀ ∧ traj.2 0 = y₀ ∧ P.IsHADMMTrajectory ρ traj.1 traj.2 :=
  P.existsUnique_isHADMMTrajectory_of_isScenario2 ((P.isScenario3_def α l).mp hS3).1 hρ x₀ y₀

/-- Existence of an hADMM trajectory under Scenario 3 with `ρ > 0`. -/
theorem exists_isHADMMTrajectory_of_isScenario3 {α l : Fin (treeDepth G root) → ℝ}
    (hS3 : P.IsScenario3 α l) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  obtain ⟨⟨xSeq, ySeq⟩, h⟩ :=
    (P.existsUnique_isHADMMTrajectory_of_isScenario3 hS3 hρ x₀ y₀).exists
  exact ⟨xSeq, ySeq, h⟩

/-- Combined existence and uniqueness of the hADMM trajectory under Scenario 1 or Scenario 2. -/
theorem existsUnique_isHADMMTrajectory {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (∃ _ : Nontrivial V, P.IsScenario1) ∨ ∃ α, P.IsScenario2 α)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃! traj : (ℕ → P.PrimalVec) × (ℕ → P.DualVec),
      traj.1 0 = x₀ ∧ traj.2 0 = y₀ ∧ P.IsHADMMTrajectory ρ traj.1 traj.2 :=
  P.existsUnique_isHADMMTrajectory_of_uniqueStep
    (fun x y ↦ P.existsUnique_isForwardStep hρ hS x y) x₀ y₀

/-- Combined existence of an hADMM trajectory under Scenario 1 or Scenario 2. -/
theorem exists_isHADMMTrajectory {ρ : ℝ} (hρ : 0 < ρ)
    (hS : (∃ _ : Nontrivial V, P.IsScenario1) ∨ ∃ α, P.IsScenario2 α)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq := by
  obtain ⟨⟨xSeq, ySeq⟩, h⟩ := (P.existsUnique_isHADMMTrajectory hρ hS x₀ y₀).exists
  exact ⟨xSeq, ySeq, h⟩

/-- **Theorem 1 (`\ref{thm:converge}`, constructive trajectory form, `main.tex:692-695`)**:
Under Scenario 1 (`\ref{scn:convex_rank}`), if `\mathcal{O}^\star` is nonempty and `ρ > 0`, then
from any initial iterate `(x₀, y₀)` there exists a unique hADMM trajectory `(xSeq, ySeq)` starting
at `(x₀, y₀)`, and it is bounded, has vanishing primal residuals `layerResidual k (xSeq n) → 0`,
has at least one cluster point in `\mathcal{O}^\star`, and has every cluster point in
`\mathcal{O}^\star`. -/
theorem theorem_converge_from_init [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) (hOStar : P.OStar.Nonempty)
    (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq ∧
      Bornology.IsBounded (Set.range fun n ↦ (xSeq n, ySeq n)) ∧
      (∀ k : Fin (treeDepth G root - 1),
        Tendsto (fun n ↦ P.layerResidual k (xSeq n)) atTop (𝓝 0)) ∧
      (∃ pBar ∈ P.OStar, MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n))) ∧
      (∀ pBar : P.PrimalVec × P.DualVec,
        MapClusterPt pBar atTop (fun n ↦ (xSeq n, ySeq n)) → pBar ∈ P.OStar) := by
  obtain ⟨xSeq, ySeq, hx0, hy0, htraj⟩ := P.exists_isHADMMTrajectory_of_isScenario1 hρ hS1 x₀ y₀
  exact ⟨xSeq, ySeq, hx0, hy0, htraj, P.theorem_converge hρ hS1 hOStar htraj⟩

/-- **Theorem 1 (`\ref{thm:converge}`, singleton constructive trajectory form)**:
Under Scenario 1 (`\ref{scn:convex_rank}`), if `\mathcal{O}^\star = {pStar}` is a singleton and
`ρ > 0`, then from any initial iterate `(x₀, y₀)` the unique hADMM trajectory `(xSeq, ySeq)`
exists and converges to `pStar`. -/
theorem theorem_converge_singleton_from_init [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ)
    (hS1 : P.IsScenario1) {pStar : P.PrimalVec × P.DualVec}
    (hSing : P.OStar = {pStar}) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
      xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq ∧
      Tendsto (fun n ↦ (xSeq n, ySeq n)) atTop (𝓝 pStar) := by
  obtain ⟨xSeq, ySeq, hx0, hy0, htraj⟩ := P.exists_isHADMMTrajectory_of_isScenario1 hρ hS1 x₀ y₀
  exact ⟨xSeq, ySeq, hx0, hy0, htraj, P.theorem_converge_singleton hρ hS1 hSing htraj⟩

/-- **Theorem 2 (`\ref{thm:convergence_strcon}`, constructive trajectory form,
`main.tex:705-708`)**:
Under Scenario 2 (`\ref{scn:str_convex}`) and feasibility (`∃ x_feas, P.IsLevelFeasible x_feas`),
`\eqref{prob:chain_mul_block_opt}` admits a unique minimizer `xStar`, and for every `ρ > 0` and
arbitrary initial iterate `(x₀, y₀)`, there exists a unique hADMM trajectory `(xSeq, ySeq)` starting
at `(x₀, y₀)` whose primal sequence `xSeq n` converges to `xStar`. -/
theorem theorem_convergence_strcon_from_init {α : Fin (treeDepth G root) → ℝ}
    (hS2 : P.IsScenario2 α) (hfeas : ∃ x_feas : P.PrimalVec, P.IsLevelFeasible x_feas)
    {ρ : ℝ} (hρ : 0 < ρ) (x₀ : P.PrimalVec) (y₀ : P.DualVec) :
    ∃ xStar : P.PrimalVec, P.IsOptimal xStar ∧
      (∀ x' : P.PrimalVec, P.IsOptimal x' → x' = xStar) ∧
      ∃ (xSeq : ℕ → P.PrimalVec) (ySeq : ℕ → P.DualVec),
        xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧ P.IsHADMMTrajectory ρ xSeq ySeq ∧
        Tendsto xSeq atTop (𝓝 xStar) := by
  obtain ⟨xSeq, ySeq, hx0, hy0, htraj⟩ := P.exists_isHADMMTrajectory_of_isScenario2 hS2 hρ x₀ y₀
  obtain ⟨xStar, hopt, huniq, hconv⟩ := P.theorem_convergence_strcon hS2 hfeas hρ htraj
  exact ⟨xStar, hopt, huniq, xSeq, ySeq, hx0, hy0, htraj, hconv⟩

end TrajectoryExistence

end HierOptProblem

end Papers.arxiv_2609_09361
