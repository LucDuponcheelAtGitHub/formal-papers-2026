module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.CoisometryExperiment

import Papers.arxiv_2609_23558.MatrixBilin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Direction Net and Query-Block Accumulation for Coisometries

This module establishes the unit-sphere direction net and finite query-block accumulation bounds
used in Section 2 (`sec:information`) of `arXiv:2609.23558v2`:

1. **Unit-sphere direction net (`exists_unit_direction_net`)**: extracts an explicit finite family
   of unit vectors $x_1, \dots, x_K \in S^{r-1}$ with $K \le (1 + 32/\delta)^r$ detecting any
   contraction difference $U_i - M$ of operator norm at least $\delta/2$ with witness norm at
   least $\delta/4$.
2. **Query-block accumulation (`queryBlockOp_*`)**: proves Shannon progress, active-query
   continuation tail bounds, entropy-potential submartingale monotonicity, and Frobenius variance
   progress across `Q` sequential Gaussian queries along a fixed direction `x`.
3. **Convex mixture identities**: proves discrete convexity of `weightedEntropyPotential` and
   data-processing / chain-rule subadditivity of `posteriorCondEnt`.

## Main declarations

- `Papers.arxiv_2609_23558.exists_unit_direction_net`
- `Papers.arxiv_2609_23558.queryBlockOp_shannon_progress`
- `Papers.arxiv_2609_23558.mul_queryBlockOp_activeInd_le`
- `Papers.arxiv_2609_23558.queryBlockOp_ent_potential_submartingale`
- `Papers.arxiv_2609_23558.queryBlockOp_var_progress`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:information}`:
  - `\label{eq:direction-alphabet}`, `\label{eq:direction-witness}`:
    `exists_unit_direction_net`.
  - `\label{eq:query-count}`, `\label{eq:local-information-charge}`:
    `mul_queryBlockOp_activeInd_le`, `queryBlockOp_var_progress`,
    `queryBlockOp_ent_potential_submartingale`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

/-! ### 1. Unit-Sphere Direction Net -/

section DirectionNet

private lemma exists_cover_direction_witness {δ : ℝ} (hδ : 0 < δ) {r n : ℕ}
    (N : Set (EuclideanSpace ℝ (Fin r))) (hNsub : N ⊆ Metric.closedBall 0 1)
    (hcover : Metric.IsCover (⟨δ / 16, by positivity⟩ : ℝ≥0) (Metric.closedBall 0 1) N)
    (normalize : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin r), z ≠ 0 → normalize z = ‖z‖⁻¹ • z)
    (A : Matrix (Fin r) (Fin n) ℝ) (hA2 : ‖A‖ ≤ 2) (hAδ : δ / 2 ≤ ‖A‖) :
    ∃ z ∈ N, δ / 4 ≤ ‖Aᵀ.toEuclideanLin (normalize z)‖ := by
  have hAtr : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A, Matrix.l2_opNorm_conjTranspose]
  have hex_u : ∃ u : EuclideanSpace ℝ (Fin r),
      ‖u‖ = 1 ∧ δ / 2 - δ / 16 < ‖Aᵀ.toEuclideanLin u‖ := by
    by_contra hall; push Not at hall
    have hbound : ‖Aᵀ‖ ≤ δ / 2 - δ / 16 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      by_cases hv : v = 0
      · subst hv; simp
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hu1 : ‖‖v‖⁻¹ • v‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hvpos.le, inv_mul_cancel₀ hvpos.ne']
        have h1 := hall (‖v‖⁻¹ • v) hu1
        rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hvpos.le,
          inv_mul_le_iff₀ hvpos, mul_comm] at h1
        exact h1
    linarith [hAtr ▸ hAδ]
  obtain ⟨u, hu1, huA⟩ := hex_u
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hu1]
  obtain ⟨z, hz_mem, huz⟩ := hcover hu_mem
  have huz_norm : ‖u - z‖ ≤ δ / 16 := by
    rw [← dist_eq_norm]
    have h1 := edist_le_coe.mp huz
    exact_mod_cast h1
  have hz_ball : ‖z‖ ≤ 1 := by
    have hb := hNsub hz_mem; rwa [Metric.mem_closedBall, dist_zero_right] at hb
  have hAz_ge : δ / 4 < ‖Aᵀ.toEuclideanLin z‖ := by
    have htri : ‖Aᵀ.toEuclideanLin u‖ ≤
        ‖Aᵀ.toEuclideanLin z‖ + ‖Aᵀ.toEuclideanLin (u - z)‖ := by
      have : u = z + (u - z) := by abel
      calc ‖Aᵀ.toEuclideanLin u‖ = ‖Aᵀ.toEuclideanLin (z + (u - z))‖ := by rw [← this]
        _ = ‖Aᵀ.toEuclideanLin z + Aᵀ.toEuclideanLin (u - z)‖ := by rw [map_add]
        _ ≤ ‖Aᵀ.toEuclideanLin z‖ + ‖Aᵀ.toEuclideanLin (u - z)‖ := norm_add_le _ _
    have hAtr2 : ‖Aᵀ‖ ≤ 2 := by rw [hAtr]; exact hA2
    have hdiff : ‖Aᵀ.toEuclideanLin (u - z)‖ ≤ 2 * (δ / 16) := by
      calc ‖Aᵀ.toEuclideanLin (u - z)‖ ≤ ‖Aᵀ‖ * ‖u - z‖ := Matrix.l2_opNorm_mulVec Aᵀ (u - z)
        _ ≤ 2 * (δ / 16) := mul_le_mul hAtr2 huz_norm (norm_nonneg _) zero_le_two
    linarith
  have hz_ne : z ≠ 0 := by
    intro hz0; subst hz0; simp at hAz_ge; linarith
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  refine ⟨z, hz_mem, ?_⟩
  rw [hnorm_eq z hz_ne, map_smul, norm_smul, norm_inv, Real.norm_of_nonneg hz_pos.le,
    le_inv_mul_iff₀ hz_pos]
  calc ‖z‖ * (δ / 4) ≤ 1 * (δ / 4) := mul_le_mul_of_nonneg_right hz_ball (by positivity)
    _ = δ / 4 := one_mul _
    _ ≤ ‖Aᵀ.toEuclideanLin z‖ := hAz_ge.le

/-- **Unit-sphere direction net**: for every `0 < δ` and `1 ≤ r`, there exists a finite family of
unit vectors `x : Fin K → EuclideanSpace ℝ (Fin r)` (`‖x k‖ = 1`) with `1 ≤ K` and
`(K : ℝ) ≤ (1 + 32 / δ) ^ r` such that every matrix `A : Matrix (Fin r) (Fin n) ℝ` with
`‖A‖ ≤ 2` and `δ / 2 ≤ ‖A‖` has some `k : Fin K` satisfying `δ / 4 ≤ ‖Aᵀ.toEuclideanLin (x k)‖`. -/
theorem exists_unit_direction_net {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (K : ℕ) (x : Fin K → EuclideanSpace ℝ (Fin r)),
      1 ≤ K ∧ (K : ℝ) ≤ (1 + 32 / δ) ^ r ∧ (∀ k, ‖x k‖ = 1) ∧
      ∀ (n : ℕ) (A : Matrix (Fin r) (Fin n) ℝ),
        ‖A‖ ≤ 2 → δ / 2 ≤ ‖A‖ → ∃ k : Fin K, δ / 4 ≤ ‖Aᵀ.toEuclideanLin (x k)‖ := by
  let ε₀ : ℝ≥0 := ⟨δ / 16, by positivity⟩
  have hε₀ : ε₀ ≠ 0 := by
    intro h
    have hval : (ε₀ : ℝ) = 0 := congrArg NNReal.toReal h
    change δ / 16 = 0 at hval
    linarith
  obtain ⟨N, hNne, hNsub, hcover, hcard⟩ :=
    exists_finset_isCover_closedBall_card_le r (ε := ε₀) hε₀
  have hcard' : (N.card : ℝ) ≤ (1 + 32 / δ) ^ r := by
    have hε : (1 + 2 / (ε₀ : ℝ)) = 1 + 32 / δ := by
      change 1 + 2 / (δ / 16) = 1 + 32 / δ
      ring
    rwa [hε] at hcard
  let e₀ : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let normalize : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun z ↦ if z = 0 then e₀ else ‖z‖⁻¹ • z
  have hnorm_unit : ∀ z, ‖normalize z‖ = 1 := fun z ↦ by
    dsimp [normalize]; split_ifs with hz
    · exact he₀
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg z),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let equivN := N.equivFin
  refine ⟨N.card, fun k ↦ normalize (equivN.symm k).1, hNne.card_pos, hcard',
    fun k ↦ hnorm_unit _, fun n A hA2 hAδ ↦ ?_⟩
  obtain ⟨z, hz_mem, hz_wit⟩ := exists_cover_direction_witness hδ (N : Set _) hNsub hcover
    normalize (fun z hz ↦ ite_eq_right hz) A hA2 hAδ
  have hz_fin : z ∈ N := Finset.mem_coe.mp hz_mem
  refine ⟨equivN ⟨z, hz_fin⟩, ?_⟩
  dsimp only
  have hsub_eq : (equivN.symm (equivN ⟨z, hz_fin⟩)).1 = z := by simp
  rwa [hsub_eq]

end DirectionNet

/-! ### 2. Query-Block Accumulation along `queryBlockOp` -/

section QueryBlockAccumulation

private lemma posteriorMeanMat_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) :
    posteriorMeanMat U ν = ∑ i : Fin m, ν i • U i := rfl

private lemma posteriorMatVar_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) :
    posteriorMatVar U ν = (r : ℝ) - Matrix.matrixFrobNorm (posteriorMeanMat U ν) ^ 2 := rfl

private lemma posteriorCondEnt_eq {m : ℕ} (W : Fin m → Fin m → ℝ) (ν : Fin m → ℝ) :
    posteriorCondEnt W ν =
      ∑ j : Fin m, ∑ i : Fin m,
        (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j)) := rfl

private lemma weightedEntropyPotential_eq {m : ℕ} (lam ν : Fin m → ℝ) :
    weightedEntropyPotential lam ν = ∑ i : Fin m, ν i * lam i * Real.log (1 / ν i) := rfl

private lemma posteriorShannon_eq {m : ℕ} (ν : Fin m → ℝ) :
    posteriorShannon ν = weightedEntropyPotential (fun _ ↦ 1) ν := rfl

private lemma densityBayesUpdate_eq {m : ℕ} {E : Type*} (ν : Fin m → ℝ)
    (g : Fin m → E → ℝ) (y : E) :
    densityBayesUpdate ν g y =
      let gν := ∑ i : Fin m, ν i * g i y
      if gν = 0 then ν else fun i ↦ (ν i * g i y) / gν := rfl

private lemma queryBlockOp_zero {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) (F : (Fin m → ℝ) → ℝ) (ν : Fin m → ℝ) :
    queryBlockOp U κ x 0 F ν = F ν := rfl

private lemma queryBlockOp_succ {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) (q : ℕ) (F : (Fin m → ℝ) → ℝ) (ν : Fin m → ℝ) :
    queryBlockOp U κ x (q + 1) F ν =
      if 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2 ≤ κ then F ν
      else
        ∫ y, queryBlockOp U κ x q F (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ i : Fin m, ν i * queryDirDensity U x i y) ∂volume := rfl

private lemma l2_opNorm_le_matrixFrobNorm {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    ‖B‖ ≤ Matrix.matrixFrobNorm B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.matrixFrobNorm_nonneg B) fun v ↦ ?_
  change ‖B.toEuclideanLin v‖ ≤ Matrix.matrixFrobNorm B * ‖v‖
  have hsq : ‖B.toEuclideanLin v‖ ^ 2 ≤ (Matrix.matrixFrobNorm B * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq (B.toEuclideanLin v), EuclideanSpace.norm_sq_eq v,
      Matrix.matrixFrobNorm_sq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrow : ∀ i : Fin r, (B.toEuclideanLin v i) ^ 2 ≤
        (∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (v j) ^ 2 := fun i ↦ by
      have hev : B.toEuclideanLin v i = ∑ j : Fin n, B i j * v j := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hev]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ v j)
    calc ∑ i : Fin r, (B.toEuclideanLin v i) ^ 2
        ≤ ∑ i : Fin r, (∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (v j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin r, ∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (v j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  have h1 : 0 ≤ ‖B.toEuclideanLin v‖ := norm_nonneg _
  have h2 : 0 ≤ Matrix.matrixFrobNorm B * ‖v‖ :=
    mul_nonneg (Matrix.matrixFrobNorm_nonneg B) (norm_nonneg v)
  nlinarith

/-- Indicator `1_{v(ν) > κ}` of whether a Gaussian query is active at posterior `ν`. -/
def queryActiveInd {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) (ν : Fin m → ℝ) : ℝ :=
  if 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2 ≤ κ then 0 else 1

theorem measurable_queryActiveInd {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) : Measurable (queryActiveInd U κ x) := by
  have hcont : Continuous (fun ν : Fin m → ℝ ↦
      1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2) := by
    have hlin : Continuous (fun ν : Fin m → ℝ ↦
        (posteriorMeanMat U ν)ᵀ.toEuclideanLin x) := by
      simp only [posteriorMeanMat_eq, Matrix.transpose_sum, Matrix.transpose_smul, map_sum,
        LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      fun_prop
    exact continuous_const.sub ((continuous_norm.comp hlin).pow 2)
  exact Measurable.ite (isClosed_le hcont continuous_const).measurableSet
    measurable_const measurable_const

theorem abs_queryActiveInd_le_one {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) (ν : Fin m → ℝ) :
    |queryActiveInd U κ x ν| ≤ 1 := by
  dsimp [queryActiveInd]; split_ifs <;> norm_num

/-- Unweighted Shannon entropy progress across `q` Gaussian queries. -/
theorem queryBlockOp_shannon_progress {r n m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {κ : ℝ} (hκ0 : 0 < κ) {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1) :
    ∀ (q : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      queryBlockOp U κ x q posteriorShannon ν +
        (κ ^ 2 / 16) * ∑ t ∈ Finset.range q, queryBlockOp U κ x t (queryActiveInd U κ x) ν ≤
        posteriorShannon ν
  | 0, ν, _ => by simp [queryBlockOp_zero]
  | q + 1, ν, hν => by
    rw [Finset.sum_range_succ', queryBlockOp_succ]
    split_ifs with hstop
    · have hzero : ∀ k ∈ Finset.range q,
          queryBlockOp U κ x (k + 1) (queryActiveInd U κ x) ν = 0 := fun k _ ↦ by
        simp [queryBlockOp_succ, queryActiveInd, hstop]
      have hact0 : queryActiveInd U κ x ν = 0 := by simp [queryActiveInd, hstop]
      rw [queryBlockOp_zero, hact0, add_zero, Finset.sum_eq_zero hzero, mul_zero, add_zero]
    · push Not at hstop
      let g := queryDirDensity U x
      have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
      have hB_S : ∀ ν', IsProbVec ν' → |posteriorShannon ν'| ≤ Real.log m := fun ν' hν' ↦ by
        rw [abs_of_nonneg (posteriorShannon_nonneg hν')]; exact posteriorShannon_le_log hm hν'
      have hB_I : ∀ ν', IsProbVec ν' → |queryActiveInd U κ x ν'| ≤ 1 :=
        fun ν' _ ↦ abs_queryActiveInd_le_one U κ x ν'
      have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
      have hmeas_S : Measurable (posteriorShannon (m := m)) :=
        measurable_weightedEntropyPotential _
      have hmeas_I : Measurable (queryActiveInd U κ x) := measurable_queryActiveInd U κ x
      have hstep : ∀ y,
          queryBlockOp U κ x q posteriorShannon (densityBayesUpdate ν g y) +
            (κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
              queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y) ≤
            posteriorShannon (densityBayesUpdate ν g y) := fun y ↦
        queryBlockOp_shannon_progress hm hU hκ0 hx q (isProbVec_densityBayesUpdate hν hg_pos y)
      have hint1 := queryBlockOp_integrable U κ x q hlog_nn hmeas_S hB_S hν
      have hint_each : ∀ t ∈ Finset.range q,
          Integrable (fun y ↦ (κ ^ 2 / 16) *
            queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y) *
            (∑ i : Fin m, ν i * g i y)) volume := fun t _ ↦ by
        have hi := (queryBlockOp_integrable U κ x t zero_le_one hmeas_I hB_I hν).const_mul
          (κ ^ 2 / 16)
        exact hi.congr (ae_of_all _ fun y ↦ by ring)
      have hint_sum : Integrable (fun y ↦ ((κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
          queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y)) *
          (∑ i : Fin m, ν i * g i y)) volume := by
        have hrew : (fun y ↦ ((κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
            queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y)) =
            fun y ↦ ∑ t ∈ Finset.range q, (κ ^ 2 / 16) *
              queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y) *
              (∑ i : Fin m, ν i * g i y) := by
          ext y; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hrew]
        exact integrable_finsetSum (Finset.range q) hint_each
      have hint_S : Integrable (fun y ↦
          posteriorShannon (densityBayesUpdate ν g y) * (∑ i : Fin m, ν i * g i y)) volume :=
        queryBlockOp_integrable U κ x 0 hlog_nn hmeas_S hB_S hν
      have hmono := integral_mono (hint1.add hint_sum) hint_S fun y ↦ by
        simp only [Pi.add_apply]
        dsimp only [g]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (hstep y)
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hg_pos i y).le)
      simp only [Pi.add_apply] at hmono
      rw [integral_add hint1 hint_sum] at hmono
      have hsum_eq : (∫ y, ((κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
          queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y)) *
          (∑ i : Fin m, ν i * g i y) ∂volume) =
          (κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
            ∫ y, queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y) *
              (∑ i : Fin m, ν i * g i y) ∂volume := by
        have hrew : (fun y ↦ ((κ ^ 2 / 16) * ∑ t ∈ Finset.range q,
            queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y)) =
            fun y ↦ ∑ t ∈ Finset.range q, (κ ^ 2 / 16) *
              (queryBlockOp U κ x t (queryActiveInd U κ x) (densityBayesUpdate ν g y) *
                (∑ i : Fin m, ν i * g i y)) := by
          ext y; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [hrew, integral_finsetSum (Finset.range q) fun t _ ↦
          (queryBlockOp_integrable U κ x t zero_le_one hmeas_I hB_I hν).const_mul
            (κ ^ 2 / 16)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul (κ ^ 2 / 16) _
      have hdrop := queryStep_shannon_drop hU hx hν hκ0 hstop
      rw [queryBlockOp_zero]
      dsimp only [queryActiveInd]
      rw [ite_eq_right (not_le_of_gt hstop)]
      simp_rw [queryBlockOp_succ, ite_eq_right (not_le_of_gt hstop)]
      linarith [hmono, hsum_eq, hdrop]

/-- Monotonicity of `queryBlockOp U κ x t (queryActiveInd U κ x) ν` in `t`. -/
private lemma queryBlockOp_activeInd_succ_le {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    ∀ (t : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      queryBlockOp U κ x (t + 1) (queryActiveInd U κ x) ν ≤
        queryBlockOp U κ x t (queryActiveInd U κ x) ν
  | 0, ν, hν => by
    rw [queryBlockOp_succ, queryBlockOp_zero]
    dsimp only [queryActiveInd]
    split_ifs with hstop
    · exact le_rfl
    · let g := queryDirDensity U x
      have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
      have hg_int : ∀ i, Integrable (g i) volume :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
      have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
      have hmeas_I : Measurable (queryActiveInd U κ x) := measurable_queryActiveInd U κ x
      have hB_I : ∀ ν', IsProbVec ν' → |queryActiveInd U κ x ν'| ≤ 1 :=
        fun ν' _ ↦ abs_queryActiveInd_le_one U κ x ν'
      have hint1 := queryBlockOp_integrable U κ x 0 zero_le_one hmeas_I hB_I hν
      have hint2 : Integrable (fun y ↦ (1 : ℝ) * (∑ i : Fin m, ν i * g i y)) volume := by
        simpa using integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)
      calc ∫ y, (if 1 - ‖(posteriorMeanMat U (densityBayesUpdate ν g y))ᵀ.toEuclideanLin x‖ ^ 2 ≤ κ
              then (0 : ℝ) else 1) * (∑ i : Fin m, ν i * g i y) ∂volume
          ≤ ∫ y, (1 : ℝ) * (∑ i : Fin m, ν i * g i y) ∂volume := by
            refine integral_mono hint1 hint2 fun y ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hg_pos i y).le)
            split_ifs <;> norm_num
        _ = 1 := by
            simp_rw [one_mul]
            rw [integral_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν i)]
            simp_rw [integral_const_mul, hg_mass, mul_one, hν.2]
  | t + 1, ν, hν => by
    rw [queryBlockOp_succ, queryBlockOp_succ]
    split_ifs with hstop
    · exact le_rfl
    · let g := queryDirDensity U x
      have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
      have hmeas_I : Measurable (queryActiveInd U κ x) := measurable_queryActiveInd U κ x
      have hB_I : ∀ ν', IsProbVec ν' → |queryActiveInd U κ x ν'| ≤ 1 :=
        fun ν' _ ↦ abs_queryActiveInd_le_one U κ x ν'
      refine integral_mono (queryBlockOp_integrable U κ x (t + 1) zero_le_one hmeas_I hB_I hν)
        (queryBlockOp_integrable U κ x t zero_le_one hmeas_I hB_I hν) fun y ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (queryBlockOp_activeInd_succ_le U κ x t (isProbVec_densityBayesUpdate hν hg_pos y))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hg_pos i y).le)

private lemma queryBlockOp_activeInd_le_of_le {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r))
    {t q : ℕ} (htq : t ≤ q) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    queryBlockOp U κ x q (queryActiveInd U κ x) ν ≤
      queryBlockOp U κ x t (queryActiveInd U κ x) ν := by
  induction htq with
  | refl => exact le_rfl
  | step _ ih => exact (queryBlockOp_activeInd_succ_le U κ x _ hν).trans ih

/-- Continuation probability bound after `q` queries:
`q * B_{x,q}(1_{v > κ})(ν) ≤ (16/κ²) log m`. -/
theorem mul_queryBlockOp_activeInd_le {r n m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {κ : ℝ} (hκ0 : 0 < κ) {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    (q : ℕ) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    (q : ℝ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν ≤
      (16 / κ ^ 2) * Real.log m := by
  have hprog := queryBlockOp_shannon_progress hm hU hκ0 hx q hν
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hB_S : ∀ ν', IsProbVec ν' → |posteriorShannon ν'| ≤ Real.log m := fun ν' hν' ↦ by
    rw [abs_of_nonneg (posteriorShannon_nonneg hν')]; exact posteriorShannon_le_log hm hν'
  have hnonneg : 0 ≤ queryBlockOp U κ x q posteriorShannon ν := by
    have h1 := queryBlockOp_mono U κ x q hlog_nn
      measurable_const (measurable_weightedEntropyPotential _)
      (fun _ _ ↦ by simp [hlog_nn]) hB_S
      (fun ν' hν' ↦ posteriorShannon_nonneg hν') ν hν
    rwa [queryBlockOp_const U κ x 0 q ν hν] at h1
  have hsum_ge : (q : ℝ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν ≤
      ∑ t ∈ Finset.range q, queryBlockOp U κ x t (queryActiveInd U κ x) ν := by
    calc (q : ℝ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν
        = ∑ _t ∈ Finset.range q, queryBlockOp U κ x q (queryActiveInd U κ x) ν := by simp
      _ ≤ ∑ t ∈ Finset.range q, queryBlockOp U κ x t (queryActiveInd U κ x) ν :=
          Finset.sum_le_sum fun t ht ↦
            queryBlockOp_activeInd_le_of_le U κ x (Finset.mem_range.mp ht).le hν
  have hS_le : posteriorShannon ν ≤ Real.log m := posteriorShannon_le_log hm hν
  have hκ2 : 0 < κ ^ 2 / 16 := by positivity
  have h1 : (κ ^ 2 / 16) * ((q : ℝ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν) ≤
      Real.log m := by
    have := mul_le_mul_of_nonneg_left hsum_ge hκ2.le
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hκ0)]
  linarith

/-- Submartingale property of `H_W(ν) - (16/κ²) φ(ν)` along `queryBlockOp`. -/
theorem queryBlockOp_ent_potential_submartingale {r n m : ℕ} (hm : 1 ≤ m)
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {κ : ℝ} (hκ0 : 0 < κ) {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    {W : Fin m → Fin m → ℝ} (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1)
    {lam : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam2 : ∀ i, lam i ≤ 2)
    (hW_lam : ∀ i, ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ ≤ lam i) :
    ∀ (q : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      posteriorCondEnt W ν - (16 / κ ^ 2) * weightedEntropyPotential lam ν ≤
        queryBlockOp U κ x q
          (fun ν' ↦ posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν') ν
  | 0, ν, _ => le_rfl
  | q + 1, ν, hν => by
    rw [queryBlockOp_succ]
    split_ifs with hstop
    · exact le_rfl
    · push Not at hstop
      let g := queryDirDensity U x
      have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
      have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
      let B : ℝ := Real.log m + (16 / κ ^ 2) * (2 * Real.log m)
      have hB0 : 0 ≤ B := by positivity
      have hmeas_F : Measurable (fun ν' : Fin m → ℝ ↦
          posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν') :=
        (measurable_posteriorCondEnt W).sub
          (measurable_const.mul (measurable_weightedEntropyPotential lam))
      have hP_le : ∀ ν', IsProbVec ν' → weightedEntropyPotential lam ν' ≤ 2 * Real.log m := by
        intro ν' hν'
        calc weightedEntropyPotential lam ν'
            ≤ 2 * posteriorShannon ν' := by
              rw [posteriorShannon_eq, weightedEntropyPotential_eq, weightedEntropyPotential_eq,
                Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rcases (hν'.1 i).eq_or_lt with h0 | hpos
              · simp [← h0]
              · have hlog1 : 0 ≤ Real.log (1 / ν' i) :=
                  Real.log_nonneg ((le_div_iff₀' hpos).mpr (by linarith [isProbVec_le_one hν' i]))
                have hlam2' : lam i ≤ 2 := hlam2 i
                simp only [mul_one]
                calc ν' i * lam i * Real.log (1 / ν' i)
                    = lam i * (ν' i * Real.log (1 / ν' i)) := by ring
                  _ ≤ 2 * (ν' i * Real.log (1 / ν' i)) :=
                      mul_le_mul_of_nonneg_right hlam2' (mul_nonneg hpos.le hlog1)
          _ ≤ 2 * Real.log m :=
              mul_le_mul_of_nonneg_left (posteriorShannon_le_log hm hν') zero_le_two
      have hB_F : ∀ ν', IsProbVec ν' →
          |posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν'| ≤ B := by
        intro ν' hν'
        have hH1 := posteriorCondEnt_nonneg hW0 hν'
        have hH2 := posteriorCondEnt_le_log hm hW0 hW1 hν'
        have hP1 := weightedEntropyPotential_nonneg hlam0 hν'.1 (isProbVec_le_one hν')
        have hP2 := hP_le ν' hν'
        have hH_abs : |posteriorCondEnt W ν'| ≤ Real.log m := by
          rw [abs_of_nonneg hH1]; exact hH2
        have hP_abs : |weightedEntropyPotential lam ν'| ≤ 2 * Real.log m := by
          rw [abs_of_nonneg hP1]; exact hP2
        calc |posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν'|
            ≤ |posteriorCondEnt W ν'| + |(16 / κ ^ 2) * weightedEntropyPotential lam ν'| :=
              abs_sub _ _
          _ = |posteriorCondEnt W ν'| + (16 / κ ^ 2) * |weightedEntropyPotential lam ν'| := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 16 / κ ^ 2)]
          _ ≤ B := by dsimp [B]; gcongr
      have hstep1 : posteriorCondEnt W ν - (16 / κ ^ 2) * weightedEntropyPotential lam ν ≤
          ∫ y, (posteriorCondEnt W (densityBayesUpdate ν g y) -
            (16 / κ ^ 2) * weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y) ∂volume := by
        have hintH := queryBlockOp_integrable U κ x 0 hlog_nn (measurable_posteriorCondEnt W)
          (fun ν' hν' ↦ by
            rw [abs_of_nonneg (posteriorCondEnt_nonneg hW0 hν')]
            exact posteriorCondEnt_le_log hm hW0 hW1 hν') hν
        have hintP := queryBlockOp_integrable U κ x 0 (by positivity : 0 ≤ 2 * Real.log m)
          (measurable_weightedEntropyPotential lam)
          (fun ν' hν' ↦ by
            rw [abs_of_nonneg (weightedEntropyPotential_nonneg hlam0 hν'.1 (isProbVec_le_one hν'))]
            exact hP_le ν' hν') hν
        simp only [queryBlockOp_zero] at hintH hintP
        have hintP' : Integrable (fun y ↦ ((16 / κ ^ 2) *
            weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y)) volume :=
          (hintP.const_mul (16 / κ ^ 2)).congr (ae_of_all _ fun y ↦ by ring)
        have hrew : (fun y ↦ (posteriorCondEnt W (densityBayesUpdate ν g y) -
            (16 / κ ^ 2) * weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y)) =
            fun y ↦ posteriorCondEnt W (densityBayesUpdate ν g y) * (∑ i : Fin m, ν i * g i y) -
              ((16 / κ ^ 2) * weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
                (∑ i : Fin m, ν i * g i y) := by ext y; ring
        rw [hrew, integral_sub hintH hintP']
        have hmul_eq : (∫ y, ((16 / κ ^ 2) *
            weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
            (∑ i : Fin m, ν i * g i y) ∂volume) =
            (16 / κ ^ 2) * ∫ y, weightedEntropyPotential lam (densityBayesUpdate ν g y) *
              (∑ i : Fin m, ν i * g i y) ∂volume := by
          have : (fun y ↦ ((16 / κ ^ 2) *
              weightedEntropyPotential lam (densityBayesUpdate ν g y)) *
              (∑ i : Fin m, ν i * g i y)) =
              fun y ↦ (16 / κ ^ 2) * (weightedEntropyPotential lam (densityBayesUpdate ν g y) *
                (∑ i : Fin m, ν i * g i y)) := by ext y; ring
          rw [this, integral_const_mul]
        rw [hmul_eq]
        dsimp only [g]
        have hHdrop := queryStep_condEnt_drop_le U hx hW0 hW1 hν
        have hPdrop := queryStep_potential_drop hU hx hlam0 hν hκ0 hstop
        have hκ_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ0
        have hPmul : (16 / κ ^ 2) * ((κ ^ 2 / 16) * ∑ i : Fin m, ν i * lam i) =
            ∑ i : Fin m, ν i * lam i := by field_simp [hκ_pos.ne']
        have hW_sum_le : ∑ i : Fin m, ν i *
            ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ ≤
            ∑ i : Fin m, ν i * lam i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hW_lam i) (hν.1 i)
        have hPscaled := mul_le_mul_of_nonneg_left hPdrop (by positivity : 0 ≤ 16 / κ ^ 2)
        linarith
      have hint_lhs := queryBlockOp_integrable U κ x 0 hB0 hmeas_F hB_F hν
      have hint_rhs := queryBlockOp_integrable U κ x q hB0 hmeas_F hB_F hν
      refine hstep1.trans (integral_mono hint_lhs hint_rhs fun y ↦ ?_)
      dsimp only [g]
      exact mul_le_mul_of_nonneg_right
        (queryBlockOp_ent_potential_submartingale hm hU hκ0 hx hW0 hW1 hlam0 hlam2 hW_lam q
          (isProbVec_densityBayesUpdate hν hg_pos y))
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hν.1 i) (hg_pos i y).le)

/-- Exact Frobenius second-moment conservation along `queryBlockOp`. -/
private lemma queryBlockOp_frob_moment_invariant {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin r)) (M₀ : Matrix (Fin r) (Fin n) ℝ) :
    ∀ (q : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      queryBlockOp U κ x q
        (fun ν' ↦ posteriorMatVar U ν' + Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ^ 2) ν =
        posteriorMatVar U ν + Matrix.matrixFrobNorm (posteriorMeanMat U ν - M₀) ^ 2
  | 0, _, _ => rfl
  | q + 1, ν, hν => by
    rw [queryBlockOp_succ]
    split_ifs with hstop
    · rfl
    · let g := queryDirDensity U x
      have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
      have hg_int : ∀ i, Integrable (g i) volume :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
      have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
        fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
      have hcongr : ∀ y, queryBlockOp U κ x q
          (fun ν' ↦ posteriorMatVar U ν' + Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ^ 2)
          (densityBayesUpdate ν g y) * (∑ i : Fin m, ν i * g i y) =
          ∑ i : Fin m, (ν i * Matrix.matrixFrobNorm (U i - M₀) ^ 2) * g i y := fun y ↦ by
        rw [queryBlockOp_frob_moment_invariant hU κ x M₀ q
              (isProbVec_densityBayesUpdate hν hg_pos y),
          ← sum_frob_sub_sq_eq_posteriorMatVar_add hU (isProbVec_densityBayesUpdate hν hg_pos y) M₀,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hgν_pos : 0 < ∑ j : Fin m, ν j * g j y := by
          obtain ⟨i₀, hi₀⟩ := exists_pos_of_isProbVec hν
          exact lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
            (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hν.1 j) (hg_pos j y).le)
              (Finset.mem_univ i₀))
        rw [densityBayesUpdate_eq]; dsimp only
        rw [ite_eq_right hgν_pos.ne']
        field_simp [hgν_pos.ne']
      refine (integral_congr_ae (ae_of_all _ hcongr)).trans ?_
      rw [integral_finsetSum Finset.univ fun i _ ↦
        (hg_int i).const_mul (ν i * Matrix.matrixFrobNorm (U i - M₀) ^ 2)]
      simp_rw [integral_const_mul, hg_mass, mul_one]
      exact sum_frob_sub_sq_eq_posteriorMatVar_add hU hν M₀

/-- Support preservation under `queryBlockOp`. -/
private lemma queryBlockOp_support_zero {r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ) (κ : ℝ) (x : EuclideanSpace ℝ (Fin r))
    (S : Finset (Fin m)) :
    ∀ (q : ℕ) {F G : (Fin m → ℝ) → ℝ},
      (∀ ν, IsProbVec ν → (∀ i, i ∉ S → ν i = 0) → F ν = G ν) →
      ∀ ν, IsProbVec ν → (∀ i, i ∉ S → ν i = 0) →
        queryBlockOp U κ x q F ν = queryBlockOp U κ x q G ν
  | 0, _, _, hFG, ν, hν, hS => hFG ν hν hS
  | q + 1, F, G, hFG, ν, hν, hS => by
    rw [queryBlockOp_succ, queryBlockOp_succ]
    split_ifs with hstop
    · exact hFG ν hν hS
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hS' : ∀ i, i ∉ S → densityBayesUpdate ν (queryDirDensity U x) y i = 0 := fun i hi ↦ by
        rw [densityBayesUpdate_eq]; dsimp only; split_ifs
        · exact hS i hi
        · simp [hS i hi]
      rw [queryBlockOp_support_zero U κ x S q hFG _
        (isProbVec_densityBayesUpdate hν (queryDirDensity_pos U x) y) hS']

/-- Variance drop across `q` Gaussian queries when all supported hypotheses satisfy
`b ≤ ‖(U i - M₀)ᵀ x‖` with `b ^ 2 = 2 * κ`. -/
theorem queryBlockOp_var_progress {r n m : ℕ}
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hU : ∀ i, U i * (U i)ᵀ = 1)
    {κ b : ℝ} (hκ0 : 0 < κ) (hb0 : 0 ≤ b) (hb : b ^ 2 = 2 * κ)
    {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    (M₀ : Matrix (Fin r) (Fin n) ℝ) (S : Finset (Fin m))
    (hS_witness : ∀ i ∈ S, b ≤ ‖(U i - M₀)ᵀ.toEuclideanLin x‖)
    (q : ℕ) {ν : Fin m → ℝ} (hν : IsProbVec ν) (hνS : ∀ i, i ∉ S → ν i = 0) :
    κ - ((r : ℝ) + κ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν ≤
      posteriorMatVar U ν - queryBlockOp U κ x q (posteriorMatVar U) ν +
        Matrix.matrixFrobNorm (posteriorMeanMat U ν - M₀) ^ 2 := by
  have hinv := queryBlockOp_frob_moment_invariant hU κ x M₀ q hν
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  let B_all : ℝ := 4 * (r : ℝ) + 2 * κ + 2 * Matrix.matrixFrobNorm M₀ ^ 2
  have hB_all0 : 0 ≤ B_all := by positivity
  let F_lhs : (Fin m → ℝ) → ℝ := fun ν' ↦
    κ - ((r : ℝ) + κ) * queryActiveInd U κ x ν'
  let F_rhs : (Fin m → ℝ) → ℝ := fun ν' ↦
    Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ^ 2
  have hB_lhs : ∀ ν', IsProbVec ν' → |F_lhs ν'| ≤ B_all := fun ν' _ ↦ by
    dsimp [F_lhs, queryActiveInd, B_all]; split_ifs <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (Matrix.matrixFrobNorm M₀)]
  have hB_rhs : ∀ ν', IsProbVec ν' → |F_rhs ν'| ≤ B_all := by
    intro ν' hν'
    have htri : Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ≤
        Matrix.matrixFrobNorm (posteriorMeanMat U ν') + Matrix.matrixFrobNorm M₀ := by
      rw [sub_eq_add_neg]
      exact (Matrix.matrixFrobNorm_add_le _ _).trans (by rw [Matrix.matrixFrobNorm_neg])
    have hM2 := matrixFrobNorm_posteriorMeanMat_le hU hν'
    have h1 := Matrix.matrixFrobNorm_nonneg (posteriorMeanMat U ν')
    have h2 := Matrix.matrixFrobNorm_nonneg M₀
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq1 : Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ^ 2 ≤
        (Matrix.matrixFrobNorm (posteriorMeanMat U ν') + Matrix.matrixFrobNorm M₀) ^ 2 :=
      pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) htri 2
    have hsq2 : (Matrix.matrixFrobNorm (posteriorMeanMat U ν') + Matrix.matrixFrobNorm M₀) ^ 2 ≤
        2 * Matrix.matrixFrobNorm (posteriorMeanMat U ν') ^ 2 +
          2 * Matrix.matrixFrobNorm M₀ ^ 2 := by
      nlinarith
        [sq_nonneg (Matrix.matrixFrobNorm (posteriorMeanMat U ν') - Matrix.matrixFrobNorm M₀)]
    dsimp [B_all]; linarith
  have hpt : ∀ ν', IsProbVec ν' → (∀ i, i ∉ S → ν' i = 0) → F_lhs ν' ≤ F_rhs ν' := by
    intro ν' hν' hν'S
    have hdir : ‖(posteriorMeanMat U ν' - M₀)ᵀ.toEuclideanLin x‖ ^ 2 ≤ F_rhs ν' := by
      dsimp [F_rhs]
      have hmul := (posteriorMeanMat U ν' - M₀)ᵀ.l2_opNorm_mulVec x
      have hop := l2_opNorm_le_matrixFrobNorm (posteriorMeanMat U ν' - M₀)ᵀ
      have htr : Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀)ᵀ =
          Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.matrixFrobNorm_conjTranspose]
      rw [hx, mul_one] at hmul
      rw [htr] at hop
      exact pow_le_pow_left₀ (norm_nonneg _) (hmul.trans hop) 2
    have ha : ∀ i : Fin m, ‖(U i)ᵀ.toEuclideanLin x‖ = 1 := fun i ↦ by
      rw [norm_transpose_toEuclideanLin_of_coisometry (hU i), hx]
    have hbv := sum_norm_sub_sq_unit_eq ha hν' (M₀ᵀ.toEuclideanLin x)
    have hmean_eq : ∑ i : Fin m, ν' i • (U i)ᵀ.toEuclideanLin x =
        (posteriorMeanMat U ν')ᵀ.toEuclideanLin x := by
      simp only [posteriorMeanMat_eq, Matrix.transpose_sum, Matrix.transpose_smul, map_sum,
        LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    have hdiff' : (posteriorMeanMat U ν')ᵀ.toEuclideanLin x - M₀ᵀ.toEuclideanLin x =
        (posteriorMeanMat U ν' - M₀)ᵀ.toEuclideanLin x := by
      rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]
    rw [hmean_eq, hdiff'] at hbv
    have hsum_ge : 2 * κ ≤
        ∑ i : Fin m, ν' i * ‖(U i)ᵀ.toEuclideanLin x - M₀ᵀ.toEuclideanLin x‖ ^ 2 := by
      calc 2 * κ = ∑ i : Fin m, ν' i * (2 * κ) := by rw [← Finset.sum_mul, hν'.2, one_mul]
        _ ≤ ∑ i : Fin m, ν' i * ‖(U i)ᵀ.toEuclideanLin x - M₀ᵀ.toEuclideanLin x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hiS : i ∈ S
            · refine mul_le_mul_of_nonneg_left ?_ (hν'.1 i)
              have hsub : (U i)ᵀ.toEuclideanLin x - M₀ᵀ.toEuclideanLin x =
                  (U i - M₀)ᵀ.toEuclideanLin x := by
                rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]
              rw [hsub, ← hb]
              exact pow_le_pow_left₀ hb0 (hS_witness i hiS) 2
            · simp [hν'S i hiS]
    dsimp [F_lhs, queryActiveInd]
    split_ifs with hstop
    · linarith
    · dsimp [F_rhs] at hdir
      linarith [hr0, sq_nonneg (Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀))]
  let F_lhs' : (Fin m → ℝ) → ℝ := fun ν' ↦ if ∀ i, i ∉ S → ν' i = 0 then F_lhs ν' else -B_all
  have hmeas_lhs' : Measurable F_lhs' := by
    classical
    have hset : MeasurableSet {ν' : Fin m → ℝ | ∀ i, i ∉ S → ν' i = 0} := by
      have heq : {ν' : Fin m → ℝ | ∀ i, i ∉ S → ν' i = 0} =
          ⋂ i ∈ Finset.univ.filter (· ∉ S), {ν' : Fin m → ℝ | ν' i = 0} := by
        ext ν'; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    exact Measurable.ite hset
      (measurable_const.sub (measurable_const.mul (measurable_queryActiveInd U κ x)))
      measurable_const
  have hB_lhs' : ∀ ν', IsProbVec ν' → |F_lhs' ν'| ≤ B_all := fun ν' hν' ↦ by
    dsimp [F_lhs']; split_ifs
    · exact hB_lhs ν' hν'
    · rw [abs_neg, abs_of_nonneg hB_all0]
  have hmeas_rhs : Measurable F_rhs := by
    dsimp [F_rhs]
    have hcont : Continuous (fun ν' : Fin m → ℝ ↦
        Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀) ^ 2) := by
      have hM_cont : Continuous (posteriorMeanMat U) := by
        have heq : posteriorMeanMat U = fun ν' : Fin m → ℝ ↦ ∑ i : Fin m, ν' i • U i := rfl
        rw [heq]; fun_prop
      exact (Matrix.continuous_matrixFrobNorm.comp (hM_cont.sub continuous_const)).pow 2
    exact hcont.measurable
  have hmono := queryBlockOp_mono U κ x q hB_all0 hmeas_lhs' hmeas_rhs hB_lhs' hB_rhs
    (fun ν' hν' ↦ by
      dsimp [F_lhs']; split_ifs with hS'
      · exact hpt ν' hν' hS'
      · dsimp [F_rhs, B_all]
        nlinarith [sq_nonneg (Matrix.matrixFrobNorm (posteriorMeanMat U ν' - M₀)),
          sq_nonneg (Matrix.matrixFrobNorm M₀)])
    ν hν
  have heq_lhs : queryBlockOp U κ x q F_lhs' ν =
      κ - ((r : ℝ) + κ) * queryBlockOp U κ x q (queryActiveInd U κ x) ν := by
    have h1 := queryBlockOp_support_zero U κ x S q (F := F_lhs') (G := F_lhs)
      (fun ν' _ hS' ↦ by dsimp [F_lhs']; split_ifs; rfl)
      ν hν hνS
    have hlin : ∀ (q' : ℕ) {ν' : Fin m → ℝ}, IsProbVec ν' →
        queryBlockOp U κ x q' F_lhs ν' =
          κ - ((r : ℝ) + κ) * queryBlockOp U κ x q' (queryActiveInd U κ x) ν' := by
      intro q'
      induction q' with
      | zero => intro ν' _; rfl
      | succ q' ih =>
        intro ν' hν'
        rw [queryBlockOp_succ, queryBlockOp_succ]
        split_ifs with hstop
        · rfl
        · let g := queryDirDensity U x
          have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
          have hg_int : ∀ i, Integrable (g i) volume :=
            fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one
              ((U i)ᵀ.toEuclideanLin x)).1
          have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
            fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one
              ((U i)ᵀ.toEuclideanLin x)).2
          have hcongr : ∀ y, queryBlockOp U κ x q' F_lhs (densityBayesUpdate ν' g y) *
              (∑ i : Fin m, ν' i * g i y) =
              κ * (∑ i : Fin m, ν' i * g i y) - ((r : ℝ) + κ) *
                (queryBlockOp U κ x q' (queryActiveInd U κ x) (densityBayesUpdate ν' g y) *
                  (∑ i : Fin m, ν' i * g i y)) := fun y ↦ by
            rw [ih (isProbVec_densityBayesUpdate hν' hg_pos y)]; ring
          have hintA : Integrable (fun y ↦ κ * (∑ i : Fin m, ν' i * g i y)) volume :=
            (integrable_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν' i)).const_mul κ
          have hintB : Integrable (fun y ↦ ((r : ℝ) + κ) *
              (queryBlockOp U κ x q' (queryActiveInd U κ x) (densityBayesUpdate ν' g y) *
                (∑ i : Fin m, ν' i * g i y))) volume :=
            (queryBlockOp_integrable U κ x q' zero_le_one
              (measurable_queryActiveInd U κ x)
              (fun ν'' _ ↦ abs_queryActiveInd_le_one U κ x ν'') hν').const_mul ((r : ℝ) + κ)
          refine (integral_congr_ae (ae_of_all _ hcongr)).trans ?_
          rw [integral_sub hintA hintB, integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun i _ ↦ (hg_int i).const_mul (ν' i)]
          simp_rw [integral_const_mul, hg_mass, mul_one, hν'.2, mul_one]
          rfl
    exact h1.trans (hlin q hν)
  have heq_rhs : queryBlockOp U κ x q (posteriorMatVar U) ν +
      queryBlockOp U κ x q F_rhs ν =
      posteriorMatVar U ν + Matrix.matrixFrobNorm (posteriorMeanMat U ν - M₀) ^ 2 := by
    rw [← hinv]
    clear hinv hmono heq_lhs
    induction q generalizing ν with
    | zero => rfl
    | succ q ih =>
      rw [queryBlockOp_succ, queryBlockOp_succ, queryBlockOp_succ]
      split_ifs with hstop
      · rfl
      · let g := queryDirDensity U x
        have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
        have hintV := queryBlockOp_integrable U κ x q hr0 (measurable_posteriorMatVar U)
          (fun ν' hν' ↦ by
            rw [abs_of_nonneg (posteriorMatVar_bounds hU hν').1]
            exact (posteriorMatVar_bounds hU hν').2) hν
        have hintF := queryBlockOp_integrable U κ x q hB_all0 hmeas_rhs hB_rhs hν
        rw [← integral_add hintV hintF]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have hνS' : ∀ i, i ∉ S → densityBayesUpdate ν g y i = 0 := fun i hi ↦ by
          rw [densityBayesUpdate_eq]; dsimp only; split_ifs
          · exact hνS i hi
          · simp [hνS i hi]
        dsimp only [g]
        rw [← add_mul, ih (isProbVec_densityBayesUpdate hν hg_pos y) hνS']
  rw [heq_lhs] at hmono
  linarith [hmono, heq_rhs]

end QueryBlockAccumulation

/-! ### 3. Discrete Convexity and Chain-Rule Identities -/

section DiscreteMixtureIdentities

/-- Exact Frobenius variance decomposition under finite convex mixtures:
`V(ν) = ∑_a p_a V(ν_a) + ∑_a p_a ‖M(ν_a) - M(ν)‖_F^2`. -/
theorem posteriorMatVar_decomp_convex_comb {ι r n m : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    {p : Fin ι → ℝ} (hp1 : ∑ a, p a = 1)
    {νa : Fin ι → Fin m → ℝ} {ν : Fin m → ℝ}
    (hν_eq : ∀ i, ν i = ∑ a, p a * νa a i) :
    (∑ a : Fin ι, p a * posteriorMatVar U (νa a)) +
      (∑ a : Fin ι, p a *
        Matrix.matrixFrobNorm (posteriorMeanMat U (νa a) - posteriorMeanMat U ν) ^ 2) =
      posteriorMatVar U ν := by
  let M : Matrix (Fin r) (Fin n) ℝ := posteriorMeanMat U ν
  let Ma : Fin ι → Matrix (Fin r) (Fin n) ℝ := fun a ↦ posteriorMeanMat U (νa a)
  have hM_eq : ∀ j l, M j l = ∑ a : Fin ι, p a * Ma a j l := fun j l ↦ by
    simp only [M, Ma, posteriorMeanMat_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      hν_eq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_assoc (p a) (νa a i) (U i j l)
  have hshift : ∑ a : Fin ι, p a * Matrix.matrixFrobNorm (Ma a - M) ^ 2 =
      (∑ a : Fin ι, p a * Matrix.matrixFrobNorm (Ma a) ^ 2) - Matrix.matrixFrobNorm M ^ 2 := by
    simp only [Matrix.matrixFrobNorm_sq, Real.norm_eq_abs, sq_abs, Matrix.sub_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hinner : ∀ j : Fin r, (∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l - M j l) ^ 2) =
        (∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l) ^ 2) - ∑ l : Fin n, (M j l) ^ 2 := by
      intro j
      have hjl : ∀ l : Fin n, (∑ a : Fin ι, p a * (Ma a j l - M j l) ^ 2) =
          (∑ a : Fin ι, p a * (Ma a j l) ^ 2) - (M j l) ^ 2 := fun l ↦ by
        calc ∑ a : Fin ι, p a * (Ma a j l - M j l) ^ 2
            = ∑ a : Fin ι, (p a * (Ma a j l) ^ 2 - 2 * M j l * (p a * Ma a j l) +
                p a * (M j l) ^ 2) :=
              Finset.sum_congr rfl fun a _ ↦ by ring
          _ = (∑ a : Fin ι, p a * (Ma a j l) ^ 2) -
                2 * M j l * (∑ a : Fin ι, p a * Ma a j l) +
                (∑ a : Fin ι, p a) * (M j l) ^ 2 := by
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul]
          _ = (∑ a : Fin ι, p a * (Ma a j l) ^ 2) - (M j l) ^ 2 := by
              rw [← hM_eq j l, hp1, one_mul]; ring
      calc ∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l - M j l) ^ 2
          = ∑ l : Fin n, ∑ a : Fin ι, p a * (Ma a j l - M j l) ^ 2 := Finset.sum_comm
        _ = ∑ l : Fin n, ((∑ a : Fin ι, p a * (Ma a j l) ^ 2) - (M j l) ^ 2) :=
            Finset.sum_congr rfl fun l _ ↦ hjl l
        _ = (∑ l : Fin n, ∑ a : Fin ι, p a * (Ma a j l) ^ 2) - ∑ l : Fin n, (M j l) ^ 2 := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l) ^ 2) - ∑ l : Fin n, (M j l) ^ 2 := by
            congr 1; exact Finset.sum_comm
    calc ∑ j : Fin r, ∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l - M j l) ^ 2
        = ∑ j : Fin r, ((∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l) ^ 2) -
            ∑ l : Fin n, (M j l) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ hinner j
      _ = (∑ j : Fin r, ∑ a : Fin ι, ∑ l : Fin n, p a * (Ma a j l) ^ 2) -
            ∑ j : Fin r, ∑ l : Fin n, (M j l) ^ 2 := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ a : Fin ι, ∑ j : Fin r, ∑ l : Fin n, p a * (Ma a j l) ^ 2) -
            ∑ j : Fin r, ∑ l : Fin n, (M j l) ^ 2 := by
          congr 1; exact Finset.sum_comm
  rw [hshift]
  simp only [posteriorMatVar_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
  change ((r : ℝ) - ∑ a : Fin ι, p a * Matrix.matrixFrobNorm (Ma a) ^ 2) +
      ((∑ a : Fin ι, p a * Matrix.matrixFrobNorm (Ma a) ^ 2) - Matrix.matrixFrobNorm M ^ 2) =
    (r : ℝ) - Matrix.matrixFrobNorm M ^ 2
  ring

/-- Point-mass evaluation of `weightedEntropyPotential`. -/
theorem weightedEntropyPotential_single {m : ℕ} (lam : Fin m → ℝ) (i₀ : Fin m) :
    weightedEntropyPotential lam (fun i : Fin m ↦ if i = i₀ then (1 : ℝ) else 0) = 0 := by
  rw [weightedEntropyPotential_eq]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- Discrete convexity of `weightedEntropyPotential` under finite convex mixtures. -/
theorem weightedEntropyPotential_sub_convex_comb {ι m : ℕ}
    {p : Fin ι → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {νa : Fin ι → Fin m → ℝ} (hνa0 : ∀ a i, 0 ≤ νa a i)
    {ν : Fin m → ℝ} (hν_eq : ∀ i, ν i = ∑ a, p a * νa a i)
    {lam : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) :
    ∑ a : Fin ι, p a * weightedEntropyPotential lam (νa a) ≤
      weightedEntropyPotential lam ν := by
  have hrew : weightedEntropyPotential lam ν -
      ∑ a : Fin ι, p a * weightedEntropyPotential lam (νa a) =
      ∑ i : Fin m, lam i * (ν i * Real.log (1 / ν i) -
        ∑ a : Fin ι, p a * νa a i * Real.log (1 / νa a i)) := by
    simp only [weightedEntropyPotential_eq, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ν i * lam i * Real.log (1 / ν i) -
          ∑ a : Fin ι, p a * (νa a i * lam i * Real.log (1 / νa a i))
        = lam i * (ν i * Real.log (1 / ν i)) -
            ∑ a : Fin ι, lam i * (p a * νa a i * Real.log (1 / νa a i)) := by
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = lam i * (ν i * Real.log (1 / ν i) -
            ∑ a : Fin ι, p a * νa a i * Real.log (1 / νa a i)) := by
          rw [← Finset.mul_sum, ← mul_sub]
  have hnonneg : 0 ≤ ∑ i : Fin m, lam i * (ν i * Real.log (1 / ν i) -
      ∑ a : Fin ι, p a * νa a i * Real.log (1 / νa a i)) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam0 i) ?_
    have hνi0 : 0 ≤ ν i := by
      rw [hν_eq i]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp0 a) (hνa0 a i)
    rcases hνi0.eq_or_lt with h0 | hpos
    · have hall : ∀ a, p a * νa a i = 0 := fun a ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ mul_nonneg (hp0 a') (hνa0 a' i)).mp
          (hν_eq i ▸ h0.symm) a (Finset.mem_univ a)
      simp [← h0, hall]
    · have hsplit : ν i * Real.log (1 / ν i) -
          ∑ a : Fin ι, p a * νa a i * Real.log (1 / νa a i) =
          ∑ a : Fin ι, (p a * νa a i * Real.log (1 / ν i) -
            p a * νa a i * Real.log (1 / νa a i)) := by
        rw [hν_eq i, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hsplit]
      have hterm : ∀ a : Fin ι, p a * νa a i - p a * ν i ≤
          p a * νa a i * Real.log (1 / ν i) - p a * νa a i * Real.log (1 / νa a i) := fun a ↦ by
        rcases (mul_nonneg (hp0 a) (hνa0 a i)).eq_or_lt with ha0 | hapos
        · simp only [← ha0, zero_mul, sub_self, zero_sub, Left.neg_nonpos_iff]
          exact mul_nonneg (hp0 a) hpos.le
        · have hνai_pos : 0 < νa a i := pos_of_mul_pos_right hapos (hp0 a)
          have hlog : Real.log (1 / ν i) - Real.log (1 / νa a i) =
              -Real.log (ν i / νa a i) := by
            rw [one_div, one_div, Real.log_inv, Real.log_inv,
              Real.log_div hpos.ne' hνai_pos.ne']; ring
          have hbound := Real.log_le_sub_one_of_pos (div_pos hpos hνai_pos)
          have hmul := mul_le_mul_of_nonneg_left hbound hapos.le
          rw [mul_sub, show p a * νa a i * (ν i / νa a i) = p a * ν i by field_simp [hνai_pos.ne'],
            mul_one] at hmul
          calc p a * νa a i - p a * ν i ≤ -(p a * νa a i * Real.log (ν i / νa a i)) := by linarith
            _ = p a * νa a i * Real.log (1 / ν i) - p a * νa a i * Real.log (1 / νa a i) := by
                rw [← mul_sub, hlog]; ring
      calc (0 : ℝ) = ∑ a : Fin ι, (p a * νa a i - p a * ν i) := by
            rw [Finset.sum_sub_distrib, ← hν_eq i, ← Finset.sum_mul, hp1, one_mul, sub_self]
        _ ≤ ∑ a : Fin ι, (p a * νa a i * Real.log (1 / ν i) -
              p a * νa a i * Real.log (1 / νa a i)) :=
            Finset.sum_le_sum fun a _ ↦ hterm a
  linarith

/-- Discrete chain rule / data-processing bound for `posteriorCondEnt`:
`H_W(ν) - ∑_a p_a H_W(ν_a) ≤ S(p)`. -/
theorem posteriorCondEnt_sub_convex_comb {ι m : ℕ}
    {p : Fin ι → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {νa : Fin ι → Fin m → ℝ} (hνa : ∀ a, p a ≠ 0 → IsProbVec (νa a))
    {ν : Fin m → ℝ} (hν_eq : ∀ i, ν i = ∑ a, p a * νa a i)
    {W : Fin m → Fin m → ℝ} (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1) :
    posteriorCondEnt W ν - ∑ a : Fin ι, p a * posteriorCondEnt W (νa a) ≤
      posteriorShannon p := by
  let u : Fin ι → Fin m → Fin m → ℝ := fun a i j ↦ p a * νa a i * W i j
  let v : Fin ι → Fin m → ℝ := fun a j ↦ ∑ i : Fin m, u a i j
  let A : Fin m → Fin m → ℝ := fun i j ↦ ν i * W i j
  let B : Fin m → ℝ := fun j ↦ ∑ i : Fin m, A i j
  have hu0 : ∀ a i j, 0 ≤ u a i j := fun a i j ↦ by
    rcases (hp0 a).eq_or_lt with h0 | hpos
    · simp [u, ← h0]
    · exact mul_nonneg (mul_nonneg hpos.le ((hνa a hpos.ne').1 i)) (hW0 i j)
  have hv0 : ∀ a j, 0 ≤ v a j := fun a j ↦ Finset.sum_nonneg fun i _ ↦ hu0 a i j
  have hu_sum : ∀ i j, ∑ a : Fin ι, u a i j = A i j := fun i j ↦ by
    simp only [u, A, hν_eq i, Finset.sum_mul]
  have hv_sum : ∀ j, ∑ a : Fin ι, v a j = B j := fun j ↦ by
    simp only [v, B]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ hu_sum i j
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rw [← hu_sum i j]; exact Finset.sum_nonneg fun a _ ↦ hu0 a i j
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hA0 i j
  have hB_tot : ∑ j : Fin m, B j = 1 := by
    calc ∑ j : Fin m, B j = ∑ j : Fin m, ∑ a : Fin ι, v a j :=
          Finset.sum_congr rfl fun j _ ↦ (hv_sum j).symm
      _ = ∑ a : Fin ι, ∑ j : Fin m, v a j := Finset.sum_comm
      _ = ∑ a : Fin ι, p a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases (hp0 a).eq_or_lt with h0 | hpos
          · simp [v, u, ← h0]
          · calc ∑ j : Fin m, v a j
                = ∑ i : Fin m, ∑ j : Fin m, p a * νa a i * W i j := Finset.sum_comm
              _ = ∑ i : Fin m, (p a * νa a i) * ∑ j : Fin m, W i j :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
              _ = p a := by simp_rw [hW1, mul_one, ← Finset.mul_sum, (hνa a hpos.ne').2, mul_one]
      _ = 1 := hp1
  have hv_j_sum : ∀ a : Fin ι, ∑ j : Fin m, v a j = p a := fun a ↦ by
    rcases (hp0 a).eq_or_lt with h0 | hpos
    · simp [v, u, ← h0]
    · calc ∑ j : Fin m, v a j
          = ∑ i : Fin m, ∑ j : Fin m, p a * νa a i * W i j := Finset.sum_comm
        _ = ∑ i : Fin m, (p a * νa a i) * ∑ j : Fin m, W i j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = p a := by simp_rw [hW1, mul_one, ← Finset.mul_sum, (hνa a hpos.ne').2, mul_one]
  have hp_ent : ∀ a : Fin ι, p a * posteriorCondEnt W (νa a) =
      ∑ j : Fin m, ∑ i : Fin m, u a i j * Real.log (v a j / u a i j) := fun a ↦ by
    rcases (hp0 a).eq_or_lt with h0 | hpos
    · simp [u, ← h0]
    · simp only [posteriorCondEnt_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_eq : v a j = p a * ∑ i' : Fin m, νa a i' * W i' j := by
        simp only [v, u, Finset.mul_sum, mul_assoc]
      rw [hv_eq, show u a i j = p a * (νa a i * W i j) by dsimp [u]; ring,
        mul_div_mul_left _ _ hpos.ne']
      ring
  have hdiff_eq : posteriorCondEnt W ν - ∑ a : Fin ι, p a * posteriorCondEnt W (νa a) =
      ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin ι,
        (u a i j * Real.log (B j / A i j) - u a i j * Real.log (v a j / u a i j)) := by
    rw [posteriorCondEnt_eq]
    simp_rw [hp_ent]
    have h2 : (∑ a : Fin ι, ∑ j : Fin m, ∑ i : Fin m, u a i j * Real.log (v a j / u a i j)) =
        ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin ι, u a i j * Real.log (v a j / u a i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm_eq : (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j)) =
        A i j * Real.log (B j / A i j) := rfl
    rw [hterm_eq, ← hu_sum i j, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hstep1 : ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin ι,
      (u a i j * Real.log (B j / A i j) - u a i j * Real.log (v a j / u a i j)) ≤
      ∑ a : Fin ι, ∑ j : Fin m, v a j * Real.log (B j / v a j) := by
    have hpt1 : ∀ j i a,
        u a i j * Real.log (B j / A i j) - u a i j * Real.log (v a j / u a i j) ≤
          u a i j * Real.log (B j / v a j) := fun j i a ↦ by
      rcases (hu0 a i j).eq_or_lt with h0 | hupos
      · simp [← h0]
      · have hApos : 0 < A i j := lt_of_lt_of_le hupos
          (hu_sum i j ▸ Finset.single_le_sum (fun a' _ ↦ hu0 a' i j) (Finset.mem_univ a))
        have hvpos : 0 < v a j := lt_of_lt_of_le hupos
          (Finset.single_le_sum (fun i' _ ↦ hu0 a i' j) (Finset.mem_univ i))
        have hBpos : 0 < B j := lt_of_lt_of_le hApos
          (Finset.single_le_sum (fun i' _ ↦ hA0 i' j) (Finset.mem_univ i))
        have hu_le_A : u a i j / A i j ≤ 1 := (div_le_one hApos).mpr
          (hu_sum i j ▸ Finset.single_le_sum (fun a' _ ↦ hu0 a' i j) (Finset.mem_univ a))
        have hlog_id : Real.log (B j / A i j) - Real.log (v a j / u a i j) =
            Real.log (u a i j / A i j) + Real.log (B j / v a j) := by
          rw [Real.log_div hBpos.ne' hApos.ne', Real.log_div hvpos.ne' hupos.ne',
            Real.log_div hupos.ne' hApos.ne', Real.log_div hBpos.ne' hvpos.ne']; ring
        rw [← mul_sub, hlog_id]
        refine mul_le_mul_of_nonneg_left ?_ hupos.le
        linarith [Real.log_nonpos (div_nonneg hupos.le hApos.le) hu_le_A]
    calc ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin ι,
            (u a i j * Real.log (B j / A i j) - u a i j * Real.log (v a j / u a i j))
        ≤ ∑ j : Fin m, ∑ i : Fin m, ∑ a : Fin ι, u a i j * Real.log (B j / v a j) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun a _ ↦ hpt1 j i a
      _ = ∑ j : Fin m, ∑ a : Fin ι, (∑ i : Fin m, u a i j) * Real.log (B j / v a j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ a : Fin ι, ∑ j : Fin m, v a j * Real.log (B j / v a j) :=
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
  have hstep2 : ∑ a : Fin ι, ∑ j : Fin m, v a j * Real.log (B j / v a j) ≤
      posteriorShannon p := by
    have hpt2 : ∀ a j, v a j * Real.log (B j / v a j) ≤
        v a j * Real.log (1 / p a) + (p a * B j - v a j) := fun a j ↦ by
      rcases (hv0 a j).eq_or_lt with h0 | hvpos
      · simp only [← h0, zero_mul, zero_add, sub_zero]
        exact mul_nonneg (hp0 a) (hB0 j)
      · have hBpos : 0 < B j := lt_of_lt_of_le hvpos
          (hv_sum j ▸ Finset.single_le_sum (fun a' _ ↦ hv0 a' j) (Finset.mem_univ a))
        have hpapos : 0 < p a := by
          by_contra hle; push Not at hle
          have hpa0 : p a = 0 := le_antisymm hle (hp0 a)
          have hv0' : v a j = 0 := by simp [v, u, hpa0]
          linarith
        have hlog_id : Real.log (B j / v a j) =
            Real.log (1 / p a) + Real.log ((p a * B j) / v a j) := by
          rw [Real.log_div hBpos.ne' hvpos.ne', one_div, Real.log_inv,
            Real.log_div (mul_pos hpapos hBpos).ne' hvpos.ne',
            Real.log_mul hpapos.ne' hBpos.ne']; ring
        have hbound := Real.log_le_sub_one_of_pos (div_pos (mul_pos hpapos hBpos) hvpos)
        have hmul := mul_le_mul_of_nonneg_left hbound hvpos.le
        rw [mul_sub, mul_div_cancel₀ _ hvpos.ne', mul_one] at hmul
        calc v a j * Real.log (B j / v a j)
            = v a j * Real.log (1 / p a) + v a j * Real.log ((p a * B j) / v a j) := by
                rw [hlog_id, mul_add]
          _ ≤ v a j * Real.log (1 / p a) + (p a * B j - v a j) := by linarith
    calc ∑ a : Fin ι, ∑ j : Fin m, v a j * Real.log (B j / v a j)
        ≤ ∑ a : Fin ι, ∑ j : Fin m, (v a j * Real.log (1 / p a) + (p a * B j - v a j)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ hpt2 a j
      _ = (∑ a : Fin ι, (∑ j : Fin m, v a j) * Real.log (1 / p a)) +
            ((∑ a : Fin ι, p a) * (∑ j : Fin m, B j) - ∑ j : Fin m, ∑ a : Fin ι, v a j) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
          · have hprod : ∑ x : Fin ι, ∑ y : Fin m, p x * B y =
                (∑ a : Fin ι, p a) * ∑ j : Fin m, B j := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
            rw [hprod]
            congr 1
            exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      _ = posteriorShannon p := by
          simp_rw [hv_j_sum, hv_sum, hp1, hB_tot, one_mul, sub_self, add_zero]
          rw [posteriorShannon_eq, weightedEntropyPotential_eq]
          simp only [mul_one]
  linarith

end DiscreteMixtureIdentities

end Papers.arxiv_2609_23558
