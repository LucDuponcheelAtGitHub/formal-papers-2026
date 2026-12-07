module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.GainScalars

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Hilbert Sum Identities, `L²` Moment Propagation, and Conditional Tools for `Spod-GT`

Foundational algebraic norm inequalities, `MemLp 2` and Bochner-integrability propagation along
`SpodGTProcess`, filtration measurability, conditional expectation orthogonality (`𝒢V_k`), and
`v_i^(k)` Bernoulli independence tools for `arXiv:2602.00791v1`.

## Main declarations

* `weightedRowNormSq_sub_weightedAvg_eq`, `weighted_jensen_norm_sq`,
  `weightedRowNormSq_piInv_sub_mean_eq`, `weightedRowNormSq_piInv_le_minPiInv`,
  `weightedRowNormSq_mul_le_sup_div_phi`:
  Pythagorean weighted norm identities and bounds on `EuclideanSpace ℝ (Fin n)`.
* `X_memLp`, `Y_memLp`, `xBar_memLp`, `yBar_memLp`, `gradF_X_memLp`, `globalGrad_X_memLp`,
  `globalGrad_xBar_memLp`, `gradF_xBar_memLp`, `globalF_xBar_integrable`:
  `L²` second-moment and objective integrability propagation across all iterations `k ≥ 0`.
* `gradF_X_sub_g_integral_inner_eq_zero`, `integral_condExp_norm_g_sub_gradF_sq_le`:
  `𝒢V_k` conditional-unbiasedness orthogonality and variance bounds (`Assumption 4.2`).
* `v_indepFun_of_meas`, `integral_v_mul_of_meas`, `integral_one_sub_v_mul_of_meas`:
  `v_i^(k)` expectation factorizations (`Assumption 4.4`).

## Source correspondence

Supports `appendix.tex` (`Assumptions 4.1-4.5`, Appendices B-C).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section HilbertIdentities

lemma norm_sum_sq_le_card_mul_sum {m n : ℕ} (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖∑ i, z i‖ ^ 2 ≤ (m : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i, z i‖ ≤ ∑ i : Fin m, (1 : ℝ) * ‖z i‖ := by
    simpa only [one_mul] using norm_sum_le (Finset.univ : Finset (Fin m)) z
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖z i‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs

lemma norm_meanVec_sq_le {m n : ℕ} (hm : 0 < m) (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖meanVec z‖ ^ 2 ≤ (m : ℝ)⁻¹ * ∑ i, ‖z i‖ ^ 2 := by
  rw [meanVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_pow]
  have hcs := norm_sum_sq_le_card_mul_sum z
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc ((m : ℝ)⁻¹) ^ 2 * ‖∑ i, z i‖ ^ 2
      ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * ∑ i, ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (m : ℝ)⁻¹ * ∑ i, ‖z i‖ ^ 2 := by field_simp [hm_pos.ne']

lemma weightedRowNormSq_sub_weightedAvg_eq {m n : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1)
    (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq w (fun i ↦ z i - weightedAvg w z) =
      weightedRowNormSq w z - ‖weightedAvg w z‖ ^ 2 := by
  rw [weightedRowNormSq_def, weightedRowNormSq_def, weightedAvg_def]
  set zbar := ∑ i, w i • z i
  have hterm : ∀ i, w i * ‖z i - zbar‖ ^ 2 =
      w i * ‖z i‖ ^ 2 - 2 * ⟪w i • z i, zbar⟫ + w i * ‖zbar‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum, ← sum_inner]
  rw [← Finset.sum_mul, hw_sum, one_mul, real_inner_self_eq_norm_sq]
  ring

lemma weightedRowNormSq_sub_weightedAvg_le {m n : ℕ} {w : Fin m → ℝ}
    (hw_sum : ∑ i, w i = 1) (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq w (fun i ↦ z i - weightedAvg w z) ≤ weightedRowNormSq w z := by
  rw [weightedRowNormSq_sub_weightedAvg_eq hw_sum z]
  linarith [sq_nonneg ‖weightedAvg w z‖]

lemma weighted_jensen_norm_sq {m n : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    ‖weightedAvg w z‖ ^ 2 ≤ weightedRowNormSq w z := by
  have h := weightedRowNormSq_nonneg hw_nn (fun i ↦ z i - weightedAvg w z)
  rw [weightedRowNormSq_sub_weightedAvg_eq hw_sum z] at h
  linarith

lemma weightedRowNormSq_piInv_sub_mean_eq {m n : ℕ} {P : DecentralizedLoss m n}
    {M : MixingGraph m} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P M μ) (y : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq (piHat S) (fun i ↦ (piHat S i)⁻¹ • y i - (m : ℝ) • meanVec y) =
      weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) y - (m : ℝ) ^ 2 * ‖meanVec y‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ (piHat S i)⁻¹ • y i
  have hu_avg : weightedAvg (piHat S) u = (m : ℝ) • meanVec y := by
    rw [weightedAvg_def, meanVec_def, smul_smul, mul_inv_cancel₀ hm0, one_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_inv_cancel₀ (piHat_pos S i).ne', one_smul]
  have hid := weightedRowNormSq_sub_weightedAvg_eq (piHat_sum S) u
  have hlhs : weightedRowNormSq (piHat S) (fun i ↦ u i - weightedAvg (piHat S) u) =
      weightedRowNormSq (piHat S) (fun i ↦ (piHat S i)⁻¹ • y i - (m : ℝ) • meanVec y) := by
    simp only [u, hu_avg]
  have hrhs : weightedRowNormSq (piHat S) u = weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) y := by
    rw [weightedRowNormSq_def, weightedRowNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (piHat_pos S i).le), mul_pow]
    field_simp [(piHat_pos S i).ne']
  rw [← hlhs, hid, hrhs, hu_avg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m), mul_pow]

lemma weightedRowNormSq_const_vec {m n : ℕ} {w : Fin m → ℝ} (hw_sum : ∑ i, w i = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq w (fun _ ↦ v) = ‖v‖ ^ 2 := by
  rw [weightedRowNormSq_def, ← Finset.sum_mul, hw_sum, one_mul]

lemma weightedRowNormSq_piInv_le_minPiInv {m n : ℕ} {P : DecentralizedLoss m n}
    {M : MixingGraph m} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P M μ) (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) z ≤
      (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (piHat S))⁻¹ *
        rowNormSq z := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  rw [weightedRowNormSq_def, rowNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hmin : 0 < Matrix.minVecEntry (piHat S) := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ hmin (Matrix.minVecEntry_le (piHat S) i)) (sq_nonneg _)

lemma weightedRowNormSq_mul_le_sup_div_phi {m n : ℕ} {P : DecentralizedLoss m n}
    {M : MixingGraph m} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : SpodGTProcess P M μ) (c : Fin m → ℝ) (z : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∑ i, c i * ‖z i‖ ^ 2 ≤
      (Finset.univ.sup' (@Finset.univ_nonempty (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩)
        fun i ↦ c i / phiHat S i) * weightedRowNormSq (phiHat S) z := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  rw [weightedRowNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hphi := phiHat_pos S i
  have hsup : c i / phiHat S i ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ c j / phiHat S j :=
    Finset.le_sup' (f := fun j ↦ c j / phiHat S j) (Finset.mem_univ i)
  calc c i * ‖z i‖ ^ 2 = (c i / phiHat S i) * (phiHat S i * ‖z i‖ ^ 2) := by
        field_simp [hphi.ne']
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ c j / phiHat S j) *
          (phiHat S i * ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsup (mul_nonneg hphi.le (sq_nonneg _))

lemma rowNormSq_sub_le_two_add {m n : ℕ} (a b : Fin m → EuclideanSpace ℝ (Fin n)) :
    rowNormSq (fun i ↦ a i + b i) ≤ 2 * rowNormSq a + 2 * rowNormSq b := by
  rw [rowNormSq_def, rowNormSq_def, rowNormSq_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖a i + b i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a i) (b i)) 2
    _ ≤ 2 * ‖a i‖ ^ 2 + 2 * ‖b i‖ ^ 2 := by nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]

end HilbertIdentities

section MeasurabilityAndLp

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma memLp_smul_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) {a : Ω → ℝ} (ha_meas : AEStronglyMeasurable a μ)
    (ha_bdd : ∀ ω, |a ω| ≤ c) {f : Ω → E} (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ a ω • f ω) 2 μ := by
  refine (hf.const_smul c).mono (ha_meas.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_right (ha_bdd ω) (norm_nonneg _)

lemma memLp_integrable_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      simpa only [Pi.mul_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω))

lemma v_stronglyMeasurable (k : ℕ) (i : Fin m) :
    StronglyMeasurable (fun ω ↦ S.v k ω i) :=
  (S.v_meas k i).mono (process_𝒢V_le S k)

lemma v_stronglyMeasurable_ℋ (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.ℋ k] (fun ω ↦ S.v k ω i) :=
  (S.v_meas k i).mono (S.𝒢V_le_ℋ k)

lemma vHat_stronglyMeasurable (k : ℕ) (i j : Fin m) :
    StronglyMeasurable (fun ω ↦ S.vHat k ω i j) :=
  (S.vHat_meas k i j).mono (process_𝒢_le S (k + 1))

lemma X_stronglyMeasurable (k : ℕ) (i : Fin m) :
    StronglyMeasurable (fun ω ↦ S.X k ω i) :=
  (S.X_meas k i).mono (process_𝒢_le S k)

lemma X_stronglyMeasurable_𝒢V (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.𝒢V k] (fun ω ↦ S.X k ω i) :=
  (S.X_meas k i).mono (S.𝒢_le_𝒢V k)

lemma X_stronglyMeasurable_ℋ (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.ℋ k] (fun ω ↦ S.X k ω i) :=
  (S.X_meas k i).mono (process_𝒢_le_ℋ S k)

lemma g_stronglyMeasurable (k : ℕ) (i : Fin m) :
    StronglyMeasurable (fun ω ↦ S.g k ω i) :=
  (S.g_meas k i).mono (S.ℋ_le k)

lemma Y_stronglyMeasurable (k : ℕ) (i : Fin m) :
    StronglyMeasurable (fun ω ↦ S.Y k ω i) :=
  (S.Y_meas k i).mono (S.ℋ_le k)

lemma xBar_stronglyMeasurable_𝒢 (k : ℕ) :
    StronglyMeasurable[S.𝒢 k] (fun ω ↦ xBar S k ω) := by
  simp_rw [xBar_def]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (S.X_meas k i).const_smul (phiHat S i)

lemma xBar_stronglyMeasurable_𝒢V (k : ℕ) :
    StronglyMeasurable[S.𝒢V k] (fun ω ↦ xBar S k ω) :=
  (xBar_stronglyMeasurable_𝒢 S k).mono (S.𝒢_le_𝒢V k)

lemma xBar_stronglyMeasurable_ℋ (k : ℕ) :
    StronglyMeasurable[S.ℋ k] (fun ω ↦ xBar S k ω) :=
  (xBar_stronglyMeasurable_𝒢 S k).mono (process_𝒢_le_ℋ S k)

lemma xBar_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable (fun ω ↦ xBar S k ω) :=
  (xBar_stronglyMeasurable_𝒢 S k).mono (process_𝒢_le S k)

lemma yBar_stronglyMeasurable_ℋ (k : ℕ) :
    StronglyMeasurable[S.ℋ k] (fun ω ↦ yBar S k ω) := by
  simp_rw [yBar_def]
  exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ S.Y_meas k i).const_smul ((m : ℝ)⁻¹)

lemma yBar_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable (fun ω ↦ yBar S k ω) :=
  (yBar_stronglyMeasurable_ℋ S k).mono (S.ℋ_le k)

lemma sporadicRowMatrix_stronglyMeasurable (k : ℕ) (i j : Fin m) :
    StronglyMeasurable (fun ω ↦ sporadicRowMatrix M (S.vHat k ω) i j) := by
  by_cases hij : i = j
  · subst hij
    simp_rw [sporadicRowMatrix_apply_self]
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun l _ ↦
      (vHat_stronglyMeasurable S k i l).const_mul (M.A i l))
  · simp_rw [sporadicRowMatrix_apply_ne M _ hij]
    exact (vHat_stronglyMeasurable S k i j).const_mul (M.A i j)

lemma sporadicColMatrix_stronglyMeasurable (k : ℕ) (i j : Fin m) :
    StronglyMeasurable (fun ω ↦ sporadicColMatrix M (S.vHat k ω) i j) := by
  by_cases hij : i = j
  · subst hij
    simp_rw [sporadicColMatrix_apply_self]
    exact stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun l _ ↦
      (vHat_stronglyMeasurable S k l i).const_mul (M.B l i))
  · simp_rw [sporadicColMatrix_apply_ne M _ hij]
    exact (vHat_stronglyMeasurable S k i j).const_mul (M.B i j)

lemma sporadicRowMatrix_abs_le_one (k : ℕ) (ω : Ω) (i j : Fin m) :
    |sporadicRowMatrix M (S.vHat k ω) i j| ≤ 1 := by
  have hsto := sporadicRowMatrix_mem_rowStochastic M
    (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).1)
    (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).2)
  exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_rowStochastic hsto (i := i) (j := j)],
    Matrix.le_one_of_mem_rowStochastic hsto⟩

lemma sporadicColMatrix_abs_le_one (k : ℕ) (ω : Ω) (i j : Fin m) :
    |sporadicColMatrix M (S.vHat k ω) i j| ≤ 1 := by
  have hsto := sporadicColMatrix_mem_colStochastic M
    (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).1)
    (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).2)
  exact abs_le.mpr ⟨by linarith [Matrix.nonneg_of_mem_colStochastic hsto (i := i) (j := j)],
    Matrix.le_one_of_mem_colStochastic hsto⟩

lemma XY_memLp (k : ℕ) :
    (∀ i, MemLp (fun ω ↦ S.X k ω i) 2 μ) ∧ (∀ i, MemLp (fun ω ↦ S.Y k ω i) 2 μ) := by
  have _ := S.prob
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp_rw [S.X_zero]
      exact memLp_const _
    · simp_rw [S.Y_zero]
      exact memLp_smul_of_bound zero_le_one (v_stronglyMeasurable S 0 i).aestronglyMeasurable
        (fun ω ↦ abs_le.mpr ⟨by linarith [(process_v_bdd S (k := 0) (ω := ω) (i := i)).1],
          (process_v_bdd S).2⟩) (S.g_memLp 0 i)
  | succ k ih =>
    have hX_sum : ∀ i, MemLp (fun ω ↦ ∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j)
        2 μ := fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicRowMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicRowMatrix_abs_le_one S k ω i j) (ih.1 j)
    have hY_sum : ∀ i, MemLp (fun ω ↦ ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j)
        2 μ := fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (ih.2 j)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp_rw [S.X_step]
      exact (hX_sum i).sub (MemLp.const_smul (hY_sum i) (S.η k i))
    · simp_rw [S.Y_step]
      have hv1 := memLp_smul_of_bound zero_le_one
        (v_stronglyMeasurable S (k + 1) i).aestronglyMeasurable
        (fun ω ↦ abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k + 1) (ω := ω) (i := i)).1],
          (process_v_bdd S).2⟩) (S.g_memLp (k + 1) i)
      have hv0 := memLp_smul_of_bound zero_le_one
        (v_stronglyMeasurable S k i).aestronglyMeasurable
        (fun ω ↦ abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
          (process_v_bdd S).2⟩) (S.g_memLp k i)
      exact ((hY_sum i).add hv1).sub hv0

lemma X_memLp (k : ℕ) (i : Fin m) : MemLp (fun ω ↦ S.X k ω i) 2 μ := (XY_memLp S k).1 i
lemma Y_memLp (k : ℕ) (i : Fin m) : MemLp (fun ω ↦ S.Y k ω i) 2 μ := (XY_memLp S k).2 i

lemma xBar_memLp (k : ℕ) : MemLp (fun ω ↦ xBar S k ω) 2 μ := by
  simp_rw [xBar_def]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (X_memLp S k i).const_smul (phiHat S i)

lemma yBar_memLp (k : ℕ) : MemLp (fun ω ↦ yBar S k ω) 2 μ := by
  simp_rw [yBar_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ Y_memLp S k i).const_smul ((m : ℝ)⁻¹)

lemma v_memLp_smul (k : ℕ) (i : Fin m) {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : MemLp z 2 μ) :
    MemLp (fun ω ↦ S.v k ω i • z ω) 2 μ :=
  memLp_smul_of_bound zero_le_one (v_stronglyMeasurable S k i).aestronglyMeasurable
    (fun ω ↦ abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
      (process_v_bdd S).2⟩) hz

lemma gradF_comp_memLp [IsProbabilityMeasure μ] (i : Fin m)
    {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : MemLp z 2 μ) :
    MemLp (fun ω ↦ P.gradF i (z ω)) 2 μ := by
  have hcont : Continuous (P.gradF i) := (P.smooth i).continuous_grad
  have hmeas : AEStronglyMeasurable (fun ω ↦ P.gradF i (z ω)) μ :=
    hcont.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hbdd : ∀ ω, ‖P.gradF i (z ω)‖ ≤ ‖P.gradF i 0‖ + P.L i * ‖z ω‖ := fun ω ↦ by
    have hlip := (P.smooth i).lipschitz (z ω) 0
    rw [sub_zero] at hlip
    calc ‖P.gradF i (z ω)‖ = ‖(P.gradF i (z ω) - P.gradF i 0) + P.gradF i 0‖ := by
          congr 1; abel
      _ ≤ ‖P.gradF i (z ω) - P.gradF i 0‖ + ‖P.gradF i 0‖ := norm_add_le _ _
      _ ≤ P.L i * ‖z ω‖ + ‖P.gradF i 0‖ := add_le_add hlip le_rfl
      _ = ‖P.gradF i 0‖ + P.L i * ‖z ω‖ := add_comm _ _
  have hrhs : MemLp (fun ω ↦ ‖P.gradF i 0‖ + P.L i * ‖z ω‖) 2 μ :=
    (memLp_const ‖P.gradF i 0‖).add (hz.norm.const_mul (P.L i))
  exact hrhs.mono' hmeas (Eventually.of_forall hbdd)

lemma globalGrad_comp_memLp [IsProbabilityMeasure μ] {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hz : MemLp z 2 μ) :
    MemLp (fun ω ↦ globalGrad P (z ω)) 2 μ := by
  simp_rw [globalGrad_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ gradF_comp_memLp i hz).const_smul ((m : ℝ)⁻¹)

lemma globalF_xBar_integrable (k : ℕ) : Integrable (fun ω ↦ globalF P (xBar S k ω)) μ := by
  have _ := S.prob
  have hsm := global_smooth P
  have hcont : Continuous (globalF P) := hsm.continuous
  have hx := xBar_memLp S k
  have hmeas : AEStronglyMeasurable (fun ω ↦ globalF P (xBar S k ω)) μ :=
    hcont.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦
      |globalF P 0| + ‖globalGrad P 0‖ * ‖xBar S k ω‖ + globalLip P / 2 * ‖xBar S k ω‖ ^ 2) μ :=
    ((integrable_const _).add ((hx.norm.integrable one_le_two).const_mul _)).add
      ((hx.integrable_norm_pow two_ne_zero).const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hs := hsm.abs_sub_sub_inner_le 0 (xBar S k ω)
  rw [sub_zero] at hs
  have hinner : |⟪globalGrad P 0, xBar S k ω⟫| ≤ ‖globalGrad P 0‖ * ‖xBar S k ω‖ :=
    abs_real_inner_le_norm _ _
  calc ‖globalF P (xBar S k ω)‖ = |globalF P (xBar S k ω)| := Real.norm_eq_abs _
    _ = |(globalF P (xBar S k ω) - globalF P 0 - ⟪globalGrad P 0, xBar S k ω⟫) +
          globalF P 0 + ⟪globalGrad P 0, xBar S k ω⟫| := by ring_nf
    _ ≤ |globalF P (xBar S k ω) - globalF P 0 - ⟪globalGrad P 0, xBar S k ω⟫| +
          |globalF P 0| + |⟪globalGrad P 0, xBar S k ω⟫| := by
        linarith [abs_add_le (globalF P (xBar S k ω) - globalF P 0 -
            ⟪globalGrad P 0, xBar S k ω⟫ + globalF P 0) ⟪globalGrad P 0, xBar S k ω⟫,
          abs_add_le (globalF P (xBar S k ω) - globalF P 0 -
            ⟪globalGrad P 0, xBar S k ω⟫) (globalF P 0)]
    _ ≤ globalLip P / 2 * ‖xBar S k ω‖ ^ 2 + |globalF P 0| +
          ‖globalGrad P 0‖ * ‖xBar S k ω‖ := add_le_add (add_le_add hs le_rfl) hinner
    _ = |globalF P 0| + ‖globalGrad P 0‖ * ‖xBar S k ω‖ +
          globalLip P / 2 * ‖xBar S k ω‖ ^ 2 := by ring

lemma gradF_X_memLp (k : ℕ) (i : Fin m) : MemLp (fun ω ↦ P.gradF i (S.X k ω i)) 2 μ :=
  have _ := S.prob
  gradF_comp_memLp i (X_memLp S k i)

lemma gradF_xBar_memLp (k : ℕ) (i : Fin m) : MemLp (fun ω ↦ P.gradF i (xBar S k ω)) 2 μ :=
  have _ := S.prob
  gradF_comp_memLp i (xBar_memLp S k)

lemma globalGrad_X_memLp (k : ℕ) (i : Fin m) :
    MemLp (fun ω ↦ globalGrad P (S.X k ω i)) 2 μ :=
  have _ := S.prob
  globalGrad_comp_memLp (X_memLp S k i)

lemma globalGrad_xBar_memLp (k : ℕ) : MemLp (fun ω ↦ globalGrad P (xBar S k ω)) 2 μ :=
  have _ := S.prob
  globalGrad_comp_memLp (xBar_memLp S k)

lemma gradF_X_stronglyMeasurable_𝒢V (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.𝒢V k] (fun ω ↦ P.gradF i (S.X k ω i)) :=
  (P.smooth i).continuous_grad.comp_stronglyMeasurable (X_stronglyMeasurable_𝒢V S k i)

lemma gradF_xBar_stronglyMeasurable_𝒢 (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.𝒢 k] (fun ω ↦ P.gradF i (xBar S k ω)) :=
  (P.smooth i).continuous_grad.comp_stronglyMeasurable (xBar_stronglyMeasurable_𝒢 S k)

lemma globalGrad_X_stronglyMeasurable_𝒢V (k : ℕ) (i : Fin m) :
    StronglyMeasurable[S.𝒢V k] (fun ω ↦ globalGrad P (S.X k ω i)) :=
  (global_smooth P).continuous_grad.comp_stronglyMeasurable (X_stronglyMeasurable_𝒢V S k i)

lemma globalGrad_xBar_stronglyMeasurable_𝒢 (k : ℕ) :
    StronglyMeasurable[S.𝒢 k] (fun ω ↦ globalGrad P (xBar S k ω)) :=
  (global_smooth P).continuous_grad.comp_stronglyMeasurable (xBar_stronglyMeasurable_𝒢 S k)

lemma xBar_step (k : ℕ) (ω : Ω) :
    xBar S (k + 1) ω =
      (∑ i, phiHat S i • ∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j) -
        ∑ i, (phiHat S i * S.η k i) • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j := by
  simp_rw [xBar_def, S.X_step, smul_sub, Finset.sum_sub_distrib, smul_smul]

end MeasurabilityAndLp

section ConditionalAndBernoulli

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma gradF_X_sub_g_condExp_eq_zero (k : ℕ) (i : Fin m) :
    μ[fun ω ↦ S.g k ω i - P.gradF i (S.X k ω i) | S.𝒢V k] =ᵐ[μ] 0 := by
  have _ := S.prob
  have hg_int : Integrable (fun ω ↦ S.g k ω i) μ := (S.g_memLp k i).integrable one_le_two
  have hgf_int : Integrable (fun ω ↦ P.gradF i (S.X k ω i)) μ :=
    (gradF_X_memLp S k i).integrable one_le_two
  have hsub := condExp_sub hg_int hgf_int (S.𝒢V k)
  have hg_eq := S.g_unbiased k i
  have hgf_eq := condExp_of_stronglyMeasurable (process_𝒢V_le S k)
    (gradF_X_stronglyMeasurable_𝒢V S k i) hgf_int
  change μ[(fun ω ↦ S.g k ω i) - (fun ω ↦ P.gradF i (S.X k ω i)) | S.𝒢V k] =ᵐ[μ] 0
  filter_upwards [hsub, hg_eq] with ω hs hu
  rw [hs, Pi.sub_apply, hu, hgf_eq, sub_self, Pi.zero_apply]

lemma gradF_X_sub_g_integral_inner_eq_zero (k : ℕ) (i : Fin m)
    {h : Ω → EuclideanSpace ℝ (Fin n)} (hh_mem : MemLp h 2 μ)
    (hh_meas : StronglyMeasurable[S.𝒢V k] h) :
    ∫ ω, ⟪S.g k ω i - P.gradF i (S.X k ω i), h ω⟫ ∂μ = 0 := by
  have _ := S.prob
  have hmem : MemLp (fun ω ↦ S.g k ω i - P.gradF i (S.X k ω i)) 2 μ :=
    (S.g_memLp k i).sub (gradF_X_memLp S k i)
  rw [← integral_condExp_inner_eq (process_𝒢V_le S k) hmem hh_mem hh_meas.aestronglyMeasurable]
  trans ∫ _ : Ω, (0 : ℝ) ∂μ
  · refine integral_congr_ae ?_
    filter_upwards [gradF_X_sub_g_condExp_eq_zero S k i] with ω hω
    rw [hω, Pi.zero_apply, inner_zero_left]
  · simp

lemma integral_condExp_norm_g_sub_gradF_sq_le (k : ℕ) (i : Fin m) :
    ∫ ω, ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ ≤
      ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
        (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ) := by
  have _ := S.prob
  have hmem : MemLp (fun ω ↦ S.g k ω i - P.gradF i (S.X k ω i)) 2 μ :=
    (S.g_memLp k i).sub (gradF_X_memLp S k i)
  have hnorm_int : Integrable (fun ω ↦ ‖globalGrad P (S.X k ω i)‖ ^ 2) μ :=
    (globalGrad_X_memLp S k i).integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun ω ↦ ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
      (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) μ :=
    ((integrable_const _).add (hnorm_int.const_mul (S.σ₁ i ^ 2))).const_mul _
  have hc_int : Integrable (μ[fun ω ↦ ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 | S.𝒢V k]) μ :=
    integrable_condExp
  calc ∫ ω, ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ
      = ∫ ω, μ[fun ω ↦ ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 | S.𝒢V k] ω ∂μ :=
        (integral_condExp (process_𝒢V_le S k)).symm
    _ ≤ ∫ ω, ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
          (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2) ∂μ :=
        integral_mono_ae hc_int hrhs_int (S.g_var_le k i)
    _ = ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
          (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ) := by
        rw [integral_const_mul,
          integral_add (integrable_const _) (hnorm_int.const_mul (S.σ₁ i ^ 2)),
          integral_const, probReal_univ, one_smul, integral_const_mul]

lemma v_indepFun_of_meas {β : Type*} [MeasurableSpace β] (k : ℕ) {h : Ω → β}
    (hh : Measurable[S.𝒢 k] h) :
    (fun ω ↦ S.v k ω) ⟂ᵢ[μ] h := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (S.v_indep_𝒢 k) hh.comap_le

lemma integral_v_mul_of_meas (k : ℕ) (i : Fin m) {h : Ω → ℝ} (hh : StronglyMeasurable[S.𝒢 k] h) :
    ∫ ω, S.v k ω i * h ω ∂μ = S.p i * ∫ ω, h ω ∂μ := by
  have _ := S.prob
  have hind : (fun ω ↦ S.v k ω i) ⟂ᵢ[μ] h :=
    (v_indepFun_of_meas S k hh.measurable).comp (measurable_pi_apply i) measurable_id
  have hv_m : AEStronglyMeasurable (fun ω ↦ S.v k ω i) μ :=
    (v_stronglyMeasurable S k i).aestronglyMeasurable
  have hh_m : AEStronglyMeasurable h μ := (hh.mono (process_𝒢_le S k)).aestronglyMeasurable
  have hf := hind.integral_fun_mul_eq_mul_integral hv_m hh_m
  simpa only [S.v_mean k i] using hf

lemma integral_one_sub_v_mul_of_meas (k : ℕ) (i : Fin m) {h : Ω → ℝ}
    (hh : StronglyMeasurable[S.𝒢 k] h) :
    ∫ ω, (1 - S.v k ω i) * h ω ∂μ = (1 - S.p i) * ∫ ω, h ω ∂μ := by
  have _ := S.prob
  have hind : (fun ω ↦ 1 - S.v k ω i) ⟂ᵢ[μ] h :=
    (v_indepFun_of_meas S k hh.measurable).comp (measurable_const.sub (measurable_pi_apply i))
      measurable_id
  have hv_m : AEStronglyMeasurable (fun ω ↦ 1 - S.v k ω i) μ :=
    (stronglyMeasurable_const.sub (v_stronglyMeasurable S k i)).aestronglyMeasurable
  have hh_m : AEStronglyMeasurable h μ := (hh.mono (process_𝒢_le S k)).aestronglyMeasurable
  have hf := hind.integral_fun_mul_eq_mul_integral hv_m hh_m
  have hmean : ∫ ω, 1 - S.v k ω i ∂μ = 1 - S.p i := by
    rw [integral_sub (integrable_const 1) (Integrable.of_mem_Icc 0 1
      (v_stronglyMeasurable S k i).aemeasurable (Eventually.of_forall fun ω ↦ process_v_bdd S)),
      integral_const, probReal_univ, one_smul, S.v_mean k i]
  simpa only [hmean] using hf

lemma v_sq_eq (k : ℕ) (ω : Ω) (i : Fin m) : S.v k ω i ^ 2 = S.v k ω i := by
  rcases S.v_zero_or_one k ω i with h | h <;> simp [h]

lemma one_sub_v_sq_eq (k : ℕ) (ω : Ω) (i : Fin m) : (1 - S.v k ω i) ^ 2 = 1 - S.v k ω i := by
  rcases S.v_zero_or_one k ω i with h | h <;> simp [h]

lemma vHat_sq_eq (k : ℕ) (ω : Ω) (i j : Fin m) : S.vHat k ω i j ^ 2 = S.vHat k ω i j := by
  rcases S.vHat_zero_or_one k ω i j with h | h <;> simp [h]

end ConditionalAndBernoulli

end

end Papers.arxiv_2602_00791
