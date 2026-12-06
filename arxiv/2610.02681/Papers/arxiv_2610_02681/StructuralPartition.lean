module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v2), https://arxiv.org/abs/2610.02681v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02681.GraphDefs
public import Papers.arxiv_2610_02681.MatrixDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Obstruction and Low-Rank Equipartition Lemmas

This module formalizes the spectral obstruction and low-rank positive-semidefinite equipartition
lemmas from Section 3.1 of Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far from Turán
graphs* (`arXiv:2610.02681v2`), proved under standard Lean axioms:

* `not_exists_deltaFull_deltaFull_deltaEmpty_of_leastEigenvalue_ge`: Rayleigh-quotient obstruction
  ruling out three equal-sized pairwise disjoint vertex subsets `X, Y, Z` of size `> 6 s` with
  `(X, Y)` and `(Y, Z)` `δ`-full and `(X, Z)` `δ`-empty when `graphLeastEigenvalue G ≥ -s`
  (Lemma 3.1).
* `deltaExceptionalPairs`: finite set of ordered index pairs `(i, j)` with `i < j` whose blocks
  form a `δ`-exceptional pair in `G`.
* `exists_equipartition_few_exceptional_of_lowRank_posSemidef_approx`: Gram-vector Euclidean grid
  equipartition of a graph whose adjacency matrix is approximated in Frobenius norm by a low-rank
  positive semidefinite matrix of bounded operator norm, producing equal-sized parts `V₁, …, V_K`
  and a small remainder `V₀` with at most `δ K²` `δ`-exceptional pairs
  (Lemma 3.4).
-/

public section

namespace Papers.arxiv_2610_02681

open scoped BigOperators Finset Matrix Real

/-! ### 1. Indicator Quadratic Forms and the Spectral Obstruction -/

/-- Real indicator vector of a finite vertex subset `S`. -/
private def finsetInd {V : Type*} [DecidableEq V] (S : Finset V) : V → ℝ :=
  fun u ↦ if u ∈ S then 1 else 0

private theorem finsetInd_dotProduct_self {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : finsetInd S ⬝ᵥ finsetInd S = (#S : ℝ) := by
  simp only [dotProduct, finsetInd, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_univ_mem]; simp

private theorem finsetInd_dotProduct_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {S T : Finset V} (h : Disjoint S T) : finsetInd S ⬝ᵥ finsetInd T = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ S <;> simp [finsetInd, hu, Finset.disjoint_left.mp h]

private theorem sum_adjMatrix_eq_pairEdgeCount {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v = (pairEdgeCount G S T : ℝ) := by
  rw [pairEdgeCount_eq_card_filter, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    simp [SimpleGraph.adjMatrix_apply]

private theorem finsetInd_quadForm_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    finsetInd S ⬝ᵥ (G.adjMatrix ℝ *ᵥ finsetInd T) = (pairEdgeCount G S T : ℝ) := by
  rw [← sum_adjMatrix_eq_pairEdgeCount]
  have hmul (u : V) : (G.adjMatrix ℝ *ᵥ finsetInd T) u = ∑ v ∈ T, (G.adjMatrix ℝ) u v := by
    simp only [Matrix.mulVec, dotProduct, finsetInd, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  simp only [dotProduct, hmul, finsetInd, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

/-- Spectral obstruction ruling out three equal-sized pairwise disjoint vertex subsets of size
strictly exceeding `6 s` with two `δ`-full pairs and one `δ`-empty pair when
`graphLeastEigenvalue G ≥ -s`. -/
theorem not_exists_deltaFull_deltaFull_deltaEmpty_of_leastEigenvalue_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) (hs : 0 ≤ s)
    (hlam : -s ≤ graphLeastEigenvalue G)
    (X Y Z : Finset V) (hXY : Disjoint X Y) (hYZ : Disjoint Y Z) (hXZ : Disjoint X Z)
    (hcardXY : #X = #Y) (hcardYZ : #Y = #Z) (hcard_gt : 6 * s < (#X : ℝ))
    (hfullXY : IsDeltaFull G δ X Y) (hfullYZ : IsDeltaFull G δ Y Z)
    (hemptyXZ : IsDeltaEmpty G δ X Z) : False := by
  classical
  let t : ℝ := (#X : ℝ)
  have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (by norm_num) hs) hcard_gt
  have hY_eq : (#Y : ℝ) = t := by simp [t, hcardXY]
  have hZ_eq : (#Z : ℝ) = t := by simp [t, hcardXY, hcardYZ]
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ht_pos)
  let x : V → ℝ := finsetInd X - (2 : ℝ) • finsetInd Y + finsetInd Z
  have hx_ne : x ≠ 0 := by
    intro h0
    have hx_u₀ : x u₀ = 1 := by
      simp [x, finsetInd, hu₀, Finset.disjoint_left.mp hXY hu₀, Finset.disjoint_left.mp hXZ hu₀]
    have hx0 : x u₀ = 0 := by simp [h0]
    linarith
  have hx_norm : x ⬝ᵥ x = 6 * t := by
    simp only [x, add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, finsetInd_dotProduct_self,
      finsetInd_dotProduct_of_disjoint hXY, finsetInd_dotProduct_of_disjoint hXY.symm,
      finsetInd_dotProduct_of_disjoint hYZ, finsetInd_dotProduct_of_disjoint hYZ.symm,
      finsetInd_dotProduct_of_disjoint hXZ, finsetInd_dotProduct_of_disjoint hXZ.symm,
      hY_eq, hZ_eq]
    ring
  have hXX : (pairEdgeCount G X X : ℝ) ≤ t ^ 2 := by
    simpa [t, sq] using (by exact_mod_cast pairEdgeCount_le_mul_card G X X :
      (pairEdgeCount G X X : ℝ) ≤ (#X : ℝ) * (#X : ℝ))
  have hYY : (pairEdgeCount G Y Y : ℝ) ≤ t ^ 2 := by
    simpa [hY_eq, sq] using (by exact_mod_cast pairEdgeCount_le_mul_card G Y Y :
      (pairEdgeCount G Y Y : ℝ) ≤ (#Y : ℝ) * (#Y : ℝ))
  have hZZ : (pairEdgeCount G Z Z : ℝ) ≤ t ^ 2 := by
    simpa [hZ_eq, sq] using (by exact_mod_cast pairEdgeCount_le_mul_card G Z Z :
      (pairEdgeCount G Z Z : ℝ) ≤ (#Z : ℝ) * (#Z : ℝ))
  have hXY_ge : (1 - δ) * t ^ 2 ≤ (pairEdgeCount G X Y : ℝ) := by
    simpa [t, hY_eq, sq] using hfullXY.le_pairEdgeCount
  have hYZ_ge : (1 - δ) * t ^ 2 ≤ (pairEdgeCount G Y Z : ℝ) := by
    simpa [hY_eq, hZ_eq, sq] using hfullYZ.le_pairEdgeCount
  have hXZ_le : (pairEdgeCount G X Z : ℝ) ≤ δ * t ^ 2 := by
    simpa [t, hZ_eq, sq] using hemptyXZ.pairEdgeCount_le
  have hx_quad_eq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      (pairEdgeCount G X X : ℝ) + 4 * (pairEdgeCount G Y Y : ℝ) + (pairEdgeCount G Z Z : ℝ) -
        4 * (pairEdgeCount G X Y : ℝ) - 4 * (pairEdgeCount G Y Z : ℝ) +
        2 * (pairEdgeCount G X Z : ℝ) := by
    simp only [x, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, finsetInd_quadForm_adjMatrix]
    rw [pairEdgeCount_comm G Y X, pairEdgeCount_comm G Z X, pairEdgeCount_comm G Z Y]
    ring
  have hx_quad_le : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ (-2 + 10 * δ) * t ^ 2 := by
    rw [hx_quad_eq]
    linarith
  have h10δ : 10 * δ < 1 :=
    calc 10 * δ < 16 * δ := mul_lt_mul_of_pos_right (by norm_num) hδ0
      _ < 16 * (1 / 16) := mul_lt_mul_of_pos_left hδ1 (by norm_num)
      _ = 1 := by norm_num
  have hx_quad_lt : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) < -t ^ 2 := by
    have hstrict : (-2 + 10 * δ) * t ^ 2 < (-1) * t ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos ht_pos)
    linarith
  have hray : graphLeastEigenvalue G ≤ (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) := by
    rw [graphLeastEigenvalue_def]
    exact leastEigenvalue_le_rayleigh G.isSymm_adjMatrix hx_ne
  have h6t_pos : 0 < 6 * t := mul_pos (by norm_num) ht_pos
  have hquot_lt : (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) / (x ⬝ᵥ x) < -s := by
    rw [hx_norm, div_lt_iff₀ h6t_pos]
    have h6st : 6 * s * t < t ^ 2 := by
      simpa [sq] using mul_lt_mul_of_pos_right hcard_gt ht_pos
    linarith
  linarith

/-! ### 2. Euclidean Grid Discretization for Bounded-Norm Vectors -/

/-- Coordinate grid index in `Fin L` partitioning `[-M, M]` into `L` subintervals of width
`2 M / L`. -/
private noncomputable def gridIdx (M : ℝ) (L : ℕ) (hL : 0 < L) (x : ℝ) : Fin L :=
  ⟨min (L - 1) ⌊(x + M) / (2 * M / (L : ℝ))⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hL Nat.one_pos)⟩

/-- Midpoint of the `k`-th subinterval of `[-M, M]` of width `2 M / L`. -/
private noncomputable def gridCenterCoord (M : ℝ) (L : ℕ) (k : Fin L) : ℝ :=
  -M + ((k : ℝ) + 1 / 2) * (2 * M / (L : ℝ))

private theorem abs_gridCenterCoord_le {M : ℝ} {L : ℕ} (hM : 0 < M) (hL : 0 < L) (k : Fin L) :
    |gridCenterCoord M L k| ≤ M := by
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep_pos : 0 < 2 * M / (L : ℝ) := by positivity
  have hk_le : (k : ℝ) + 1 / 2 ≤ (L : ℝ) := by
    have hk1_real : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k.isLt
    linarith
  have hprod_nonneg : 0 ≤ ((k : ℝ) + 1 / 2) * (2 * M / (L : ℝ)) :=
    mul_nonneg (by positivity) hstep_pos.le
  have hprod_le : ((k : ℝ) + 1 / 2) * (2 * M / (L : ℝ)) ≤ 2 * M := by
    calc ((k : ℝ) + 1 / 2) * (2 * M / (L : ℝ))
        ≤ (L : ℝ) * (2 * M / (L : ℝ)) := mul_le_mul_of_nonneg_right hk_le hstep_pos.le
      _ = 2 * M := mul_div_cancel₀ _ hL_real.ne'
  rw [abs_le, gridCenterCoord]
  constructor <;> linarith

private theorem abs_sub_gridCenterCoord_gridIdx_le {M : ℝ} {L : ℕ} (hM : 0 < M) (hL : 0 < L)
    {x : ℝ} (hx : |x| ≤ M) :
    |x - gridCenterCoord M L (gridIdx M L hL x)| ≤ M / (L : ℝ) := by
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let step : ℝ := 2 * M / (L : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hstep_mul : (L : ℝ) * step = 2 * M := mul_div_cancel₀ _ hL_real.ne'
  have hx_bounds := abs_le.mp hx
  let y : ℝ := (x + M) / step
  have hy_nonneg : 0 ≤ y := div_nonneg (by linarith) hstep_pos.le
  have hy_mul : y * step = x + M := div_mul_cancel₀ _ hstep_pos.ne'
  have hy_le : y ≤ (L : ℝ) := (div_le_iff₀ hstep_pos).mpr (by linarith)
  let q : ℕ := ⌊y⌋₊
  by_cases hq : q ≤ L - 1
  · have hidx : ((gridIdx M L hL x : ℕ) : ℝ) = (q : ℝ) :=
      congrArg Nat.cast (Nat.min_eq_right hq)
    have hlow : (q : ℝ) * step ≤ x + M := by
      calc (q : ℝ) * step ≤ y * step :=
            mul_le_mul_of_nonneg_right (Nat.floor_le hy_nonneg) hstep_pos.le
        _ = x + M := hy_mul
    have hhigh : x + M ≤ ((q : ℝ) + 1) * step := by
      calc x + M = y * step := hy_mul.symm
        _ ≤ ((q : ℝ) + 1) * step :=
            mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le hstep_pos.le
    have hhalf : step / 2 = M / (L : ℝ) := by simp only [step]; ring
    rw [abs_le, gridCenterCoord, hidx]
    change -(M / (L : ℝ)) ≤ x - (-M + ((q : ℝ) + 1 / 2) * step) ∧
      x - (-M + ((q : ℝ) + 1 / 2) * step) ≤ M / (L : ℝ)
    constructor <;> linarith
  · have hLq_real : (L : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : L ≤ q)
    have hy_eq : y = (L : ℝ) := le_antisymm hy_le (hLq_real.trans (Nat.floor_le hy_nonneg))
    have hx_eq : x = M := by
      have : x + M = 2 * M := by rw [← hy_mul, hy_eq, hstep_mul]
      linarith
    have hidx : ((gridIdx M L hL x : ℕ) : ℝ) = (L : ℝ) - 1 := by
      have hidx_nat : (gridIdx M L hL x : ℕ) = L - 1 :=
        Nat.min_eq_left (Nat.le_of_lt (Nat.not_le.mp hq))
      rw [hidx_nat, Nat.cast_sub hL]; simp
    have hdiff : x - gridCenterCoord M L (gridIdx M L hL x) = M / (L : ℝ) := by
      rw [gridCenterCoord, hidx, hx_eq]
      change M - (-M + ((L : ℝ) - 1 + 1 / 2) * step) = M / (L : ℝ)
      have hhalf : step / 2 = M / (L : ℝ) := by simp only [step]; ring
      linarith
    rw [hdiff, abs_of_pos (div_pos hM hL_real)]

/-- Center vector in `EuclideanSpace ℝ (Fin r)` associated to a grid cell `a : Fin r → Fin L`. -/
private noncomputable def gridCenterVec {r L : ℕ} (M : ℝ) (a : Fin r → Fin L) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun t ↦ gridCenterCoord M L (a t)

/-- Grid cell index of a vector `w ∈ EuclideanSpace ℝ (Fin r)`. -/
private noncomputable def gridCellOf {r L : ℕ} (M : ℝ) (hL : 0 < L)
    (w : EuclideanSpace ℝ (Fin r)) : Fin r → Fin L :=
  fun t ↦ gridIdx M L hL (w.ofLp t)

private theorem abs_ofLp_le_norm {r : ℕ} (w : EuclideanSpace ℝ (Fin r)) (t : Fin r) :
    |w.ofLp t| ≤ ‖w‖ := by
  have hsq : (|w.ofLp t|) ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    calc (w.ofLp t) ^ 2 = ‖w.ofLp t‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ s : Fin r, ‖w.ofLp s‖ ^ 2 :=
          Finset.single_le_sum (f := fun s : Fin r ↦ ‖w.ofLp s‖ ^ 2)
            (fun s _ ↦ sq_nonneg _) (Finset.mem_univ t)
  have ha : 0 ≤ |w.ofLp t| := abs_nonneg _
  have hb : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith

private theorem norm_gridCenterVec_le {r L : ℕ} {M : ℝ} (hM : 0 < M) (hL : 0 < L)
    (a : Fin r → Fin L) : ‖gridCenterVec M a‖ ≤ √(r : ℝ) * M := by
  have hsq : ‖gridCenterVec M a‖ ^ 2 ≤ (√(r : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ t : Fin r, ‖(gridCenterVec M a).ofLp t‖ ^ 2
        ≤ ∑ _ : Fin r, M ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hbounds := abs_le.mp (abs_gridCenterCoord_le hM hL (a t))
          change (gridCenterCoord M L (a t)) ^ 2 ≤ M ^ 2
          nlinarith
      _ = (r : ℝ) * M ^ 2 := by simp
      _ = (√(r : ℝ) * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have ha : 0 ≤ ‖gridCenterVec M a‖ := norm_nonneg _
  have hb : 0 ≤ √(r : ℝ) * M := by positivity
  nlinarith

private theorem norm_sub_gridCenterVec_le {r L : ℕ} {M : ℝ} (hM : 0 < M) (hL : 0 < L)
    {w : EuclideanSpace ℝ (Fin r)} (hw : ‖w‖ ≤ M) :
    ‖w - gridCenterVec M (gridCellOf M hL w)‖ ≤ √(r : ℝ) * (M / (L : ℝ)) := by
  have hsq : ‖w - gridCenterVec M (gridCellOf M hL w)‖ ^ 2 ≤
      (√(r : ℝ) * (M / (L : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ t : Fin r, ‖(w - gridCenterVec M (gridCellOf M hL w)).ofLp t‖ ^ 2
        ≤ ∑ _ : Fin r, (M / (L : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have hcoord : |w.ofLp t| ≤ M := (abs_ofLp_le_norm w t).trans hw
          have hbounds := abs_le.mp (abs_sub_gridCenterCoord_gridIdx_le hM hL hcoord)
          change (w.ofLp t - gridCenterCoord M L (gridIdx M L hL (w.ofLp t))) ^ 2 ≤
            (M / (L : ℝ)) ^ 2
          nlinarith
      _ = (r : ℝ) * (M / (L : ℝ)) ^ 2 := by simp
      _ = (√(r : ℝ) * (M / (L : ℝ))) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have ha : 0 ≤ ‖w - gridCenterVec M (gridCellOf M hL w)‖ := norm_nonneg _
  have hb : 0 ≤ √(r : ℝ) * (M / (L : ℝ)) := by positivity
  nlinarith

private theorem abs_inner_sub_inner_gridCenterVec_le {r L : ℕ} (hr : 1 ≤ r)
    {M : ℝ} (hM : 0 < M) (hL : 0 < L)
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    |inner ℝ u v -
      inner ℝ (gridCenterVec M (gridCellOf M hL u)) (gridCenterVec M (gridCellOf M hL v))| ≤
      2 * (r : ℝ) * M ^ 2 / (L : ℝ) := by
  let cu := gridCenterVec M (gridCellOf M hL u)
  let cv := gridCenterVec M (gridCellOf M hL v)
  have hdecomp : inner ℝ u v - inner ℝ cu cv = inner ℝ (u - cu) v + inner ℝ cu (v - cv) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  have hdu : ‖u - cu‖ ≤ √(r : ℝ) * (M / (L : ℝ)) := norm_sub_gridCenterVec_le hM hL hu
  have hdv : ‖v - cv‖ ≤ √(r : ℝ) * (M / (L : ℝ)) := norm_sub_gridCenterVec_le hM hL hv
  have hcu : ‖cu‖ ≤ √(r : ℝ) * M := norm_gridCenterVec_le hM hL _
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqr_le_r : √(r : ℝ) ≤ (r : ℝ) := by
    calc √(r : ℝ) = 1 * √(r : ℝ) := (one_mul _).symm
      _ ≤ √(r : ℝ) * √(r : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hr1) (Real.sqrt_nonneg _)
      _ = (r : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg r)
  have hML_nn : 0 ≤ M ^ 2 / (L : ℝ) := by positivity
  rw [hdecomp]
  calc |inner ℝ (u - cu) v + inner ℝ cu (v - cv)|
      ≤ |inner ℝ (u - cu) v| + |inner ℝ cu (v - cv)| := abs_add_le _ _
    _ ≤ ‖u - cu‖ * ‖v‖ + ‖cu‖ * ‖v - cv‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (√(r : ℝ) * (M / (L : ℝ))) * M + (√(r : ℝ) * M) * (√(r : ℝ) * (M / (L : ℝ))) :=
        add_le_add (mul_le_mul hdu hv (norm_nonneg _) (by positivity))
          (mul_le_mul hcu hdv (norm_nonneg _) (by positivity))
    _ = (√(r : ℝ) + √(r : ℝ) * √(r : ℝ)) * (M ^ 2 / (L : ℝ)) := by ring
    _ = (√(r : ℝ) + (r : ℝ)) * (M ^ 2 / (L : ℝ)) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]
    _ ≤ (2 * (r : ℝ)) * (M ^ 2 / (L : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hML_nn
    _ = 2 * (r : ℝ) * M ^ 2 / (L : ℝ) := by ring

/-! ### 3. Equal-Sized Slicing of Finite Sets and Exceptional-Pair Energy -/

/-- The `s`-th pairwise disjoint `m`-element slice of a finite set `S`. -/
private noncomputable def finsetSlice {V : Type*} (S : Finset V) (m : ℕ)
    (s : Fin (#S / m)) : Finset V :=
  have hlt : ∀ j : Fin m, m * s.1 + j.1 < #S := fun j ↦ by
    have hmul : m * (#S / m) ≤ #S := by
      simpa [mul_comm] using Nat.div_mul_le_self #S m
    calc m * s.1 + j.1 < m * s.1 + m := Nat.add_lt_add_left j.2 _
      _ = m * (s.1 + 1) := by ring
      _ ≤ m * (#S / m) := Nat.mul_le_mul_left m s.2
      _ ≤ #S := hmul
  (Finset.univ : Finset (Fin m)).map
    ⟨fun j ↦ (S.equivFin.symm ⟨m * s.1 + j.1, hlt j⟩).1, by
      intro j₁ j₂ hj
      have heq := S.equivFin.symm.injective (Subtype.ext hj)
      exact Fin.ext (Nat.add_left_cancel (Fin.mk.inj heq))⟩

private theorem card_finsetSlice {V : Type*} (S : Finset V) (m : ℕ) (s : Fin (#S / m)) :
    #(finsetSlice S m s) = m := by
  simp [finsetSlice]

private theorem finsetSlice_subset {V : Type*} (S : Finset V) (m : ℕ) (s : Fin (#S / m)) :
    finsetSlice S m s ⊆ S := by
  intro v hv
  simp only [finsetSlice, Finset.mem_map, Finset.mem_univ, true_and] at hv
  rcases hv with ⟨_, rfl⟩
  exact (S.equivFin.symm _).2

private theorem disjoint_finsetSlice {V : Type*} (S : Finset V) {m : ℕ} (hm : 0 < m)
    {s₁ s₂ : Fin (#S / m)} (hne : s₁ ≠ s₂) :
    Disjoint (finsetSlice S m s₁) (finsetSlice S m s₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  simp only [finsetSlice, Finset.mem_map, Finset.mem_univ, true_and] at hv₁ hv₂
  rcases hv₁ with ⟨j₁, rfl⟩
  rcases hv₂ with ⟨j₂, hj₂⟩
  have heq := S.equivFin.symm.injective (Subtype.ext hj₂.symm)
  have hval : m * s₁.1 + j₁.1 = m * s₂.1 + j₂.1 := Fin.mk.inj heq
  have hdiv₁ : (m * s₁.1 + j₁.1) / m = s₁.1 := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j₁.2, add_zero]
  have hdiv₂ : (m * s₂.1 + j₂.1) / m = s₂.1 := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j₂.2, add_zero]
  exact hne (Fin.ext (by rw [← hdiv₁, hval, hdiv₂]))

private theorem sum_adjMatrix_sub_const_sq_ge_of_isDeltaExceptional {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} {m : ℕ}
    {S T : Finset V} (hS : #S = m) (hT : #T = m) (hexc : IsDeltaExceptional G δ S T)
    (d : ℝ) :
    δ * (1 - δ) * (m : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v - d) ^ 2 := by
  rcases isDeltaExceptional_iff.mp hexc with ⟨_, hS_ne, hT_ne, hp_gt, hp_lt⟩
  let p : ℝ := pairEdgeDensity G S T
  have hadj_sq : ∀ u v : V, ((G.adjMatrix ℝ) u v - d) ^ 2 =
      (G.adjMatrix ℝ) u v * (1 - 2 * d) + d ^ 2 := by
    intro u v
    by_cases hadj : G.Adj u v
    · simp [SimpleGraph.adjMatrix_apply, hadj]
      ring
    · simp [SimpleGraph.adjMatrix_apply, hadj]
  have hsum_adj : ∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v = p * (m : ℝ) ^ 2 := by
    rw [sum_adjMatrix_eq_pairEdgeCount, ← pairEdgeDensity_mul_card G hS_ne hT_ne, hS, hT]
    ring
  have hsum_lin : ∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v * (1 - 2 * d) =
      (∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v) * (1 - 2 * d) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
  have hsum_eq : ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v - d) ^ 2 =
      (m : ℝ) ^ 2 * (p * (1 - p) + (d - p) ^ 2) := by
    calc ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v - d) ^ 2
        = ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v * (1 - 2 * d) + d ^ 2) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hadj_sq u v
      _ = (∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v * (1 - 2 * d)) +
          ∑ _ ∈ S, ∑ _ ∈ T, d ^ 2 := by simp only [Finset.sum_add_distrib]
      _ = (∑ u ∈ S, ∑ v ∈ T, (G.adjMatrix ℝ) u v) * (1 - 2 * d) +
          (#S : ℝ) * ((#T : ℝ) * d ^ 2) := by rw [hsum_lin]; simp
      _ = (p * (m : ℝ) ^ 2) * (1 - 2 * d) + (m : ℝ) * ((m : ℝ) * d ^ 2) := by
          rw [hsum_adj, hS, hT]
      _ = (m : ℝ) ^ 2 * (p * (1 - p) + (d - p) ^ 2) := by ring
  have hp_var : δ * (1 - δ) ≤ p * (1 - p) + (d - p) ^ 2 := by
    have hprod_pos : 0 < (p - δ) * (1 - δ - p) := mul_pos (by linarith) (by linarith)
    have hsq_nn : 0 ≤ (d - p) ^ 2 := sq_nonneg _
    nlinarith
  rw [hsum_eq, mul_comm (δ * (1 - δ))]
  exact mul_le_mul_of_nonneg_left hp_var (sq_nonneg _)

private theorem rect_frob_lower_of_isDeltaExceptional {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    {m : ℕ} {S T : Finset V} (hS : #S = m) (hT : #T = m)
    (hexc : IsDeltaExceptional G δ S T) (B : Matrix V V ℝ) (d : ℝ)
    (happrox : ∀ u ∈ S, ∀ v ∈ T, |B u v - d| ≤ √δ / 4) :
    (δ / 4) * (m : ℝ) ^ 2 ≤ ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ - B) u v) ^ 2 := by
  have hlow := sum_adjMatrix_sub_const_sq_ge_of_isDeltaExceptional G hS hT hexc d
  have hpt : ∀ u ∈ S, ∀ v ∈ T,
      ((G.adjMatrix ℝ) u v - d) ^ 2 ≤ 2 * ((G.adjMatrix ℝ - B) u v) ^ 2 + δ / 8 := by
    intro u hu v hv
    have hbounds := abs_le.mp (happrox u hu v hv)
    have hsq_sqrt : (√δ / 4) ^ 2 = δ / 16 := by
      rw [div_pow, Real.sq_sqrt hδ0.le]
      norm_num
    have hbd_sq : (B u v - d) ^ 2 ≤ δ / 16 := by nlinarith
    have hquad : ((G.adjMatrix ℝ) u v - d) ^ 2 ≤
        2 * ((G.adjMatrix ℝ) u v - B u v) ^ 2 + 2 * (B u v - d) ^ 2 := by
      have : 0 ≤ (((G.adjMatrix ℝ) u v - B u v) - (B u v - d)) ^ 2 := sq_nonneg _
      linarith
    simp only [Matrix.sub_apply]
    linarith
  have hupp : ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v - d) ^ 2 ≤
      2 * (∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ - B) u v) ^ 2) + (δ / 8) * (m : ℝ) ^ 2 := by
    calc ∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ) u v - d) ^ 2
        ≤ ∑ u ∈ S, ∑ v ∈ T, (2 * ((G.adjMatrix ℝ - B) u v) ^ 2 + δ / 8) :=
          Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hpt u hu v hv
      _ = 2 * (∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ - B) u v) ^ 2) +
          (#S : ℝ) * ((#T : ℝ) * (δ / 8)) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (∑ u ∈ S, ∑ v ∈ T, ((G.adjMatrix ℝ - B) u v) ^ 2) + (δ / 8) * (m : ℝ) ^ 2 := by
          rw [hS, hT]; ring
  have hδ_gap : δ / 2 ≤ δ * (1 - δ) - δ / 8 := by
    have : 0 < δ * (3 / 8 - δ) := mul_pos hδ0 (by linarith)
    linarith
  have hgap_m : (δ / 2) * (m : ℝ) ^ 2 ≤ (δ * (1 - δ) - δ / 8) * (m : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hδ_gap (sq_nonneg _)
  linarith

/-! ### 4. Low-Rank Positive-Semidefinite Equipartition -/

/-- Finite set of ordered index pairs `(i, j)` with `i < j` such that `(parts i, parts j)` is
`δ`-exceptional in `G`. -/
noncomputable def deltaExceptionalPairs {V : Type*} (G : SimpleGraph V) (δ : ℝ) {K : ℕ}
    (parts : Fin K → Finset V) : Finset (Fin K × Fin K) :=
  @Finset.filter (Fin K × Fin K)
    (fun p ↦ p.1 < p.2 ∧ IsDeltaExceptional G δ (parts p.1) (parts p.2))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `deltaExceptionalPairs`. -/
theorem deltaExceptionalPairs_def {V : Type*} (G : SimpleGraph V) (δ : ℝ) {K : ℕ}
    (parts : Fin K → Finset V) :
    deltaExceptionalPairs G δ parts =
      @Finset.filter (Fin K × Fin K)
        (fun p ↦ p.1 < p.2 ∧ IsDeltaExceptional G δ (parts p.1) (parts p.2))
        (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization of `deltaExceptionalPairs`. -/
@[simp]
theorem mem_deltaExceptionalPairs {V : Type*} {G : SimpleGraph V} {δ : ℝ} {K : ℕ}
    {parts : Fin K → Finset V} {p : Fin K × Fin K} :
    p ∈ deltaExceptionalPairs G δ parts ↔
      p.1 < p.2 ∧ IsDeltaExceptional G δ (parts p.1) (parts p.2) := by
  simp [deltaExceptionalPairs]

/-- Compatibility of `deltaExceptionalPairs` with any `DecidablePred` instance. -/
theorem deltaExceptionalPairs_eq_filter {V : Type*} (G : SimpleGraph V) (δ : ℝ) {K : ℕ}
    (parts : Fin K → Finset V)
    [DecidablePred fun p : Fin K × Fin K ↦
      p.1 < p.2 ∧ IsDeltaExceptional G δ (parts p.1) (parts p.2)] :
    deltaExceptionalPairs G δ parts =
      Finset.univ.filter fun p : Fin K × Fin K ↦
        p.1 < p.2 ∧ IsDeltaExceptional G δ (parts p.1) (parts p.2) := by
  ext p
  simp

/-- Equipartition lemma for graphs whose adjacency matrix admits a low-rank positive semidefinite
Frobenius approximation of bounded operator norm: there is a threshold `K_{r, δ}` depending only
on `(r, δ)` such that every sufficiently large graph admits equal-sized parts `parts` and a small
remainder `V₀` with at most `δ K²` `δ`-exceptional pairs. -/
theorem exists_equipartition_few_exceptional_of_lowRank_posSemidef_approx
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16) :
    ∃ K_rd : ℕ, 1 ≤ K_rd ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (B : Matrix V V ℝ),
        K_rd ≤ Fintype.card V →
        B.PosSemidef →
        B.rank ≤ r →
        Matrix.l2OpNorm B ≤ 2 * (Fintype.card V : ℝ) →
        PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2 ≤
          (δ ^ 2 / 100) * (Fintype.card V : ℝ) ^ 2 →
        ∃ (K m : ℕ) (V₀ : Finset V) (parts : Fin K → Finset V),
          1 / δ ≤ (K : ℝ) ∧ K ≤ K_rd ∧
          (Fintype.card V : ℝ) / (K_rd : ℝ) ≤ (m : ℝ) ∧
          (∀ i : Fin K, #(parts i) = m) ∧
          (#V₀ : ℝ) ≤ δ * (Fintype.card V : ℝ) ∧
          (∀ i : Fin K, Disjoint V₀ (parts i)) ∧
          (∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j)) ∧
          (V₀ ∪ Finset.univ.biUnion parts = Finset.univ) ∧
          (#(deltaExceptionalPairs G δ parts) : ℝ) ≤ δ * (K : ℝ) ^ 2 := by
  classical
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hr
  have hsqrt_δ_pos : 0 < √δ := Real.sqrt_pos.mpr hδ0
  let M : ℝ := √(8 * (r : ℝ) / δ)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 8 * (r : ℝ) / δ := Real.sq_sqrt (by positivity)
  let L : ℕ := ⌈64 * (r : ℝ) ^ 2 / (δ * √δ)⌉₊ + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_ge : 64 * (r : ℝ) ^ 2 / (δ * √δ) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈64 * (r : ℝ) ^ 2 / (δ * √δ)⌉₊ ≤ L))
  have hgrid_err : 2 * (r : ℝ) * M ^ 2 / (L : ℝ) ≤ √δ / 4 := by
    rw [hM_sq, div_le_iff₀ hL_real_pos]
    have h64 : 64 * (r : ℝ) ^ 2 ≤ (L : ℝ) * (δ * √δ) :=
      (div_le_iff₀ (mul_pos hδ0 hsqrt_δ_pos)).mp hL_ge
    have h16 : 2 * (r : ℝ) * (8 * (r : ℝ) / δ) = 16 * (r : ℝ) ^ 2 / δ := by ring
    rw [h16, div_le_iff₀ hδ0]
    linarith
  let N_grid : ℕ := L ^ r
  let K₀ : ℕ := ⌈4 * (N_grid : ℝ) / δ⌉₊ + ⌈2 / δ⌉₊ + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  have hK₀_real_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  have hK₀_grid : 4 * (N_grid : ℝ) / δ ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * (N_grid : ℝ) / δ⌉₊ ≤ K₀))
  have hK₀_inv : 2 / δ ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / δ⌉₊ ≤ K₀))
  let K_rd : ℕ := 2 * K₀
  refine ⟨K_rd, by omega, ?_⟩
  intro V _ _ G _ B hn_ge hB_psd hB_rank hB_op hB_frob
  let n : ℕ := Fintype.card V
  let m : ℕ := n / K₀
  have hm_ge2 : 2 ≤ m := (Nat.le_div_iff_mul_le hK₀_pos).mpr hn_ge
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_lt_Krd_m : n < K_rd * m := by
    have hmod : n % K₀ < K₀ := Nat.mod_lt n hK₀_pos
    have hdiv : K₀ * m + n % K₀ = n := Nat.div_add_mod n K₀
    have hK₀_le_Km : K₀ ≤ K₀ * m := Nat.le_mul_of_pos_right K₀ hm_pos
    change n < (2 * K₀) * m
    nlinarith
  have hm_ge_div : (n : ℝ) / (K_rd : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_rd : ℝ)), mul_comm]
    exact_mod_cast hn_lt_Krd_m.le
  have hm_mul_K₀_le : (m : ℝ) * (K₀ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n K₀
  obtain ⟨z, hz_gram, hz_norm_sum⟩ := exists_gram_vectors_of_posSemidef_rank_le hB_psd hB_rank
  have hsum_z_le : ∑ v : V, ‖z v‖ ^ 2 ≤ 2 * (r : ℝ) * (n : ℝ) := by
    rw [hz_norm_sum]
    calc B.trace ≤ (B.rank : ℝ) * Matrix.l2OpNorm B :=
          trace_le_rank_mul_l2OpNorm_of_posSemidef hB_psd
      _ ≤ (r : ℝ) * (2 * (n : ℝ)) :=
          mul_le_mul (by exact_mod_cast hB_rank) hB_op
            (Matrix.l2OpNorm_nonneg B) (Nat.cast_nonneg r)
      _ = 2 * (r : ℝ) * (n : ℝ) := by ring
  let W_out : Finset V := Finset.univ.filter fun v : V ↦ M ^ 2 < ‖z v‖ ^ 2
  let S_in : Finset V := Finset.univ \ W_out
  have hW_out_le : (#W_out : ℝ) ≤ (δ / 4) * (n : ℝ) := by
    have hmarkov : M ^ 2 * (#W_out : ℝ) ≤ 2 * (r : ℝ) * (n : ℝ) := by
      calc M ^ 2 * (#W_out : ℝ) = ∑ _ ∈ W_out, M ^ 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ W_out, ‖z v‖ ^ 2 :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, ‖z v‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun v ↦ sq_nonneg _
        _ ≤ 2 * (r : ℝ) * (n : ℝ) := hsum_z_le
    rw [hM_sq] at hmarkov
    have hclear := mul_le_mul_of_nonneg_left hmarkov hδ0.le
    have hlhs : δ * (8 * (r : ℝ) / δ * (#W_out : ℝ)) = 8 * (r : ℝ) * (#W_out : ℝ) := by
      field_simp [hδ0.ne']
    have hcancel : (8 * (r : ℝ)) * (#W_out : ℝ) ≤ (8 * (r : ℝ)) * ((δ / 4) * (n : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hcancel (by positivity)
  have hz_in_norm : ∀ v ∈ S_in, ‖z v‖ ≤ M := by
    intro v hv
    have hsq_le : ‖z v‖ ^ 2 ≤ M ^ 2 := not_lt.mp (by simpa [S_in, W_out] using hv)
    have ha : 0 ≤ ‖z v‖ := norm_nonneg _
    nlinarith
  let C : (Fin r → Fin L) → Finset V := fun a ↦ S_in.filter fun v ↦ gridCellOf M hL_pos (z v) = a
  have hC_disj : ∀ a₁ a₂ : Fin r → Fin L, a₁ ≠ a₂ → Disjoint (C a₁) (C a₂) := fun a₁ a₂ hne ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
  have hC_biUnion : Finset.univ.biUnion C = S_in := by ext v; simp [C]
  let BlockIdx := Σ a : Fin r → Fin L, Fin (#(C a) / m)
  let K : ℕ := Fintype.card BlockIdx
  let eK : Fin K ≃ BlockIdx := (Fintype.equivFin BlockIdx).symm
  let parts : Fin K → Finset V := fun i ↦ finsetSlice (C (eK i).1) m (eK i).2
  let V₀ : Finset V := Finset.univ \ Finset.univ.biUnion parts
  have hparts_card : ∀ i : Fin K, #(parts i) = m := fun i ↦ card_finsetSlice _ _ _
  have hparts_disj : ∀ i j : Fin K, i ≠ j → Disjoint (parts i) (parts j) := by
    intro i j hij
    have heK_ne : eK i ≠ eK j := fun h ↦ hij (eK.injective h)
    change Disjoint (finsetSlice (C (eK i).1) m (eK i).2)
      (finsetSlice (C (eK j).1) m (eK j).2)
    rcases hi : eK i with ⟨a, s₁⟩
    rcases hj : eK j with ⟨b, s₂⟩
    dsimp only
    by_cases hab : a = b
    · subst hab
      exact disjoint_finsetSlice (C a) hm_pos fun hs ↦ heK_ne (by rw [hi, hj, hs])
    · exact Disjoint.mono (finsetSlice_subset _ _ _) (finsetSlice_subset _ _ _) (hC_disj a b hab)
  have hV₀_disj : ∀ i : Fin K, Disjoint V₀ (parts i) := fun i ↦
    Disjoint.mono_right (Finset.subset_biUnion_of_mem parts (Finset.mem_univ i))
      Finset.sdiff_disjoint
  have hV₀_union : V₀ ∪ Finset.univ.biUnion parts = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hV₀_add_Km : #V₀ + K * m = n := by
    have hbiUnion_card : #(Finset.univ.biUnion parts) = K * m := by
      rw [Finset.card_biUnion (fun i _ j _ hij ↦ hparts_disj i j hij)]
      simp [hparts_card]
    rw [← hbiUnion_card, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      hV₀_union, Finset.card_univ]
  have hK_eq_sum : K = ∑ a : Fin r → Fin L, (#(C a) / m) := by
    simp [K, BlockIdx, Fintype.card_sigma]
  have hV₀_nat_le : #V₀ ≤ #W_out + N_grid * m := by
    have hW_S : #W_out + #S_in = n := by
      have hunion : W_out ∪ S_in = Finset.univ := by
        simp [S_in, Finset.union_sdiff_of_subset (Finset.subset_univ W_out)]
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, hunion, Finset.card_univ]
    have hSin_eq : #S_in = ∑ a : Fin r → Fin L, #(C a) := by
      rw [← hC_biUnion, Finset.card_biUnion (fun a₁ _ a₂ _ hne ↦ hC_disj a₁ a₂ hne)]
    have hSin_le : #S_in ≤ K * m + N_grid * m := by
      have hcard_grid : Fintype.card (Fin r → Fin L) = N_grid := by simp [N_grid]
      calc #S_in = ∑ a : Fin r → Fin L, #(C a) := hSin_eq
        _ ≤ ∑ a : Fin r → Fin L, ((#(C a) / m) * m + m) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hdiv := Nat.div_add_mod #(C a) m
            have hmod : #(C a) % m < m := Nat.mod_lt #(C a) hm_pos
            have hqm : (#(C a) / m) * m = m * (#(C a) / m) := mul_comm _ _
            omega
        _ = (∑ a : Fin r → Fin L, (#(C a) / m)) * m +
            Fintype.card (Fin r → Fin L) * m := by simp [Finset.sum_add_distrib, Finset.sum_mul]
        _ = K * m + N_grid * m := by rw [← hK_eq_sum, hcard_grid]
    exact Nat.le_of_add_le_add_right (by omega : #V₀ + K * m ≤ (#W_out + N_grid * m) + K * m)
  have hNgrid_m_le : (N_grid : ℝ) * (m : ℝ) ≤ (δ / 4) * (n : ℝ) := by
    have hN_le : 4 * (N_grid : ℝ) ≤ δ * (K₀ : ℝ) := by
      have := (div_le_iff₀ hδ0).mp hK₀_grid; linarith
    have h1 : 4 * ((N_grid : ℝ) * (m : ℝ)) * (K₀ : ℝ) ≤ δ * (K₀ : ℝ) * (n : ℝ) := by
      calc 4 * ((N_grid : ℝ) * (m : ℝ)) * (K₀ : ℝ)
          = (4 * (N_grid : ℝ)) * ((m : ℝ) * (K₀ : ℝ)) := by ring
        _ ≤ (δ * (K₀ : ℝ)) * (n : ℝ) :=
            mul_le_mul hN_le hm_mul_K₀_le (by positivity) (by positivity)
        _ = δ * (K₀ : ℝ) * (n : ℝ) := by ring
    have h2 : (4 * (K₀ : ℝ)) * ((N_grid : ℝ) * (m : ℝ)) ≤
        (4 * (K₀ : ℝ)) * ((δ / 4) * (n : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hV₀_half_le : (#V₀ : ℝ) ≤ (δ / 2) * (n : ℝ) := by
    have hcast : (#V₀ : ℝ) ≤ (#W_out : ℝ) + (N_grid : ℝ) * (m : ℝ) := by exact_mod_cast hV₀_nat_le
    linarith
  have hV₀_le : (#V₀ : ℝ) ≤ δ * (n : ℝ) :=
    hV₀_half_le.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hKm_ge_half_n : (1 / 2) * (n : ℝ) ≤ (K : ℝ) * (m : ℝ) := by
    have hcast : (#V₀ : ℝ) + (K : ℝ) * (m : ℝ) = (n : ℝ) := by exact_mod_cast hV₀_add_Km
    have hδ_half : (δ / 2) * (n : ℝ) ≤ (1 / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  have hK_ge_inv : 1 / δ ≤ (K : ℝ) := by
    have hK₀_half : (K₀ : ℝ) / 2 ≤ (K : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hm_real_pos
      calc (m : ℝ) * ((K₀ : ℝ) / 2) = (1 / 2) * ((m : ℝ) * (K₀ : ℝ)) := by ring
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hm_mul_K₀_le (by norm_num)
        _ ≤ (K : ℝ) * (m : ℝ) := hKm_ge_half_n
        _ = (m : ℝ) * (K : ℝ) := mul_comm _ _
    have h2div : 2 / δ = 2 * (1 / δ) := by ring
    exact (by linarith : 1 / δ ≤ (K₀ : ℝ) / 2).trans hK₀_half
  have hK_le_Krd : K ≤ K_rd :=
    (Nat.lt_of_mul_lt_mul_right
      ((Nat.le_add_left _ _).trans_lt (hV₀_add_Km.trans_lt hn_lt_Krd_m))).le
  let Exc : Finset (Fin K × Fin K) := deltaExceptionalPairs G δ parts
  have hexc_bound : (#Exc : ℝ) ≤ δ * (K : ℝ) ^ 2 := by
    let rect : Fin K × Fin K → Finset (V × V) := fun p ↦ parts p.1 ×ˢ parts p.2
    have hrect_disj : ∀ p q : Fin K × Fin K, p ≠ q → Disjoint (rect p) (rect q) := by
      intro p q hpq
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_product.mp hx₁ with ⟨hx₁l, hx₁r⟩
      rcases Finset.mem_product.mp hx₂ with ⟨hx₂l, hx₂r⟩
      have h1 : p.1 = q.1 := by
        by_contra hne1; exact Finset.disjoint_left.mp (hparts_disj p.1 q.1 hne1) hx₁l hx₂l
      have h2 : p.2 = q.2 := by
        by_contra hne2; exact Finset.disjoint_left.mp (hparts_disj p.2 q.2 hne2) hx₁r hx₂r
      exact hpq (Prod.ext h1 h2)
    have hrect_lower : ∀ p ∈ Exc,
        (δ / 4) * (m : ℝ) ^ 2 ≤ ∑ x ∈ rect p, ((G.adjMatrix ℝ - B) x.1 x.2) ^ 2 := by
      intro p hp
      have hexc_p := (mem_deltaExceptionalPairs.mp hp).2
      let d : ℝ := inner ℝ (gridCenterVec M (eK p.1).1) (gridCenterVec M (eK p.2).1)
      have happrox : ∀ u ∈ parts p.1, ∀ v ∈ parts p.2, |B u v - d| ≤ √δ / 4 := by
        intro u hu v hv
        have huC := finsetSlice_subset _ _ _ hu
        have hvC := finsetSlice_subset _ _ _ hv
        rw [hz_gram u v]
        simpa [d, (Finset.mem_filter.mp huC).2, (Finset.mem_filter.mp hvC).2] using
          (abs_inner_sub_inner_gridCenterVec_le hr hM_pos hL_pos
            (hz_in_norm u (Finset.mem_filter.mp huC).1)
            (hz_in_norm v (Finset.mem_filter.mp hvC).1)).trans hgrid_err
      rw [Finset.sum_product]
      exact rect_frob_lower_of_isDeltaExceptional G hδ0 hδ1
        (hparts_card p.1) (hparts_card p.2) hexc_p B d happrox
    have hsum_exc_le_frob : (#Exc : ℝ) * ((δ / 4) * (m : ℝ) ^ 2) ≤
        PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2 := by
      calc (#Exc : ℝ) * ((δ / 4) * (m : ℝ) ^ 2)
          = ∑ _ ∈ Exc, (δ / 4) * (m : ℝ) ^ 2 := by simp
        _ ≤ ∑ p ∈ Exc, ∑ x ∈ rect p, ((G.adjMatrix ℝ - B) x.1 x.2) ^ 2 :=
            Finset.sum_le_sum hrect_lower
        _ = ∑ x ∈ Exc.biUnion rect, ((G.adjMatrix ℝ - B) x.1 x.2) ^ 2 :=
            (Finset.sum_biUnion fun p _ q _ hpq ↦ hrect_disj p q hpq).symm
        _ ≤ ∑ x : V × V, ((G.adjMatrix ℝ - B) x.1 x.2) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
        _ = ∑ u : V, ∑ v : V, ((G.adjMatrix ℝ - B) u v) ^ 2 := Fintype.sum_prod_type _
        _ = PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2 :=
            (PaperLib.Matrix.frobNorm_sq_eq_sum_sq _).symm
    have hn_le_2Km : (n : ℝ) ≤ 2 * ((K : ℝ) * (m : ℝ)) := by
      calc (n : ℝ) = 2 * ((1 / 2) * (n : ℝ)) := by ring
        _ ≤ 2 * ((K : ℝ) * (m : ℝ)) := mul_le_mul_of_nonneg_left hKm_ge_half_n (by norm_num)
    have hn_sq_le : (n : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq _
        _ ≤ (2 * ((K : ℝ) * (m : ℝ))) * (2 * ((K : ℝ) * (m : ℝ))) :=
            mul_self_le_mul_self (Nat.cast_nonneg n) hn_le_2Km
        _ = 4 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hcomb : (#Exc : ℝ) * ((δ / 4) * (m : ℝ) ^ 2) ≤
        ((4 / 25) * δ * (K : ℝ) ^ 2) * ((δ / 4) * (m : ℝ) ^ 2) := by
      calc (#Exc : ℝ) * ((δ / 4) * (m : ℝ) ^ 2)
          ≤ PaperLib.Matrix.frobNorm (G.adjMatrix ℝ - B) ^ 2 := hsum_exc_le_frob
        _ ≤ (δ ^ 2 / 100) * (n : ℝ) ^ 2 := hB_frob
        _ ≤ (δ ^ 2 / 100) * (4 * (K : ℝ) ^ 2 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hn_sq_le (by positivity)
        _ = ((4 / 25) * δ * (K : ℝ) ^ 2) * ((δ / 4) * (m : ℝ) ^ 2) := by ring
    have hexc_4_25 : (#Exc : ℝ) ≤ (4 / 25) * δ * (K : ℝ) ^ 2 :=
      le_of_mul_le_mul_right hcomb (by positivity)
    calc (#Exc : ℝ) ≤ (4 / 25) * (δ * (K : ℝ) ^ 2) := by linarith
      _ ≤ 1 * (δ * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = δ * (K : ℝ) ^ 2 := one_mul _
  exact ⟨K, m, V₀, parts, hK_ge_inv, hK_le_Krd, hm_ge_div, hparts_card, hV₀_le,
    hV₀_disj, hparts_disj, hV₀_union, hexc_bound⟩

end Papers.arxiv_2610_02681
