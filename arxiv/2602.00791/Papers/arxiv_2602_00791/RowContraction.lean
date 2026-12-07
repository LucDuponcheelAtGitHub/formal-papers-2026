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

public import Papers.arxiv_2602_00791.SporadicIdentities

/-!
# Row-Stochastic Expected and Sporadic Contraction for `Spod-GT`

Formalization of `Lemma B.3(i)` (`lemma:expected_contraction`) and `Lemma B.4(i)`
(`lemma:sporadic_contraction`) of `arXiv:2602.00791v1`, proving deterministic expected
`φ̂`-weighted contraction for `Â`, mean-square sporadic consensus contraction for `Â^(k)` in
expectation, and the polynomial link-probability threshold bound guaranteeing
`ρ̂_{0,A} ≤ (1 - ρ̂_A) / 4` (`ρ̃_A < 1`).

## Main declarations

* `expectedRow_contraction`, `expectedRow_contraction_integral`: deterministic and `L²`-integral
  `φ̂`-weighted contraction bounds for `Â` (`Lemma B.3(i)`).
* `integral_sporadicRow_sub_expected_norm_sq_le`, `sporadicRow_contraction`,
  `sporadicRow_X_contraction`: mean-square sporadic variance and contraction bounds for `Â^(k)`
  (`Lemma B.4(i)`).
* `rho0A_le_quarter_sub_rhoHatA`, `rhoTildeA_lt_one_of_rHatA_le`: communication probability
  threshold bounds under `r̂_A ≤ p̂_{ij}`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemmas B.3(i), B.4(i)`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section ExpectedRowContraction

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.3(i)`: expected row-stochastic mixing matrix `Â` contracts the `φ̂`-weighted consensus
deviation by `ρ̂_A ∈ [0, 1)`. -/
theorem expectedRow_contraction (R_A : Matrix.DirectedRouting M.A)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x j) - weightedAvg (phiHat S) x) ≤
      rhoHatA S R_A * weightedRowNormSq (phiHat S) (fun i ↦ x i - weightedAvg (phiHat S) x) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  rw [rhoHatA_def, ← expectedRowRouting_maxLength S R_A, ← expectedRowRouting_maxEdgeUtility S R_A]
  simpa only [weightedRowNormSq_def, weightedAvg_def] using
    Matrix.sum_weighted_norm_sub_sq_mulVec_le
      (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (S.pHat_pos i j).le) S.pHat_le_one)
      (expectedRowMatrix_diag_pos M S.pHat_le_one)
      (fun i ↦ (phiHat_pos S i).le) (phiHat_sum S) (phiHat_vecMul S)
      (expectedRowRouting S R_A) x

/-- Integral form of `Lemma B.3(i)` for square-integrable iterates. -/
lemma expectedRow_contraction_integral (R_A : Matrix.DirectedRouting M.A)
    {x : Ω → Fin m → EuclideanSpace ℝ (Fin n)} (hx_mem : ∀ j, MemLp (fun ω ↦ x ω j) 2 μ) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
          weightedAvg (phiHat S) (x ω)) ∂μ ≤
      rhoHatA S R_A *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω)) ∂μ := by
  have _ := S.prob
  have hxbar_mem : MemLp (fun ω ↦ weightedAvg (phiHat S) (x ω)) 2 μ := by
    simp_rw [weightedAvg_def]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hx_mem j).const_smul (phiHat S j)
  have hlhs_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
      (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
        weightedAvg (phiHat S) (x ω))) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((memLp_finsetSum Finset.univ fun j _ ↦
        (hx_mem j).const_smul (expectedRowMatrix M S.pHat i j)).sub
          hxbar_mem).integrable_norm_pow two_ne_zero).const_mul _
  have hrhs_int : Integrable (fun ω ↦ rhoHatA S R_A * weightedRowNormSq (phiHat S)
      (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω))) μ :=
    (integrable_finsetSum _ fun i _ ↦
      (((hx_mem i).sub hxbar_mem).integrable_norm_pow two_ne_zero).const_mul _).const_mul _
  calc ∫ ω, weightedRowNormSq (phiHat S)
          (fun i ↦ (∑ j, expectedRowMatrix M S.pHat i j • x ω j) -
            weightedAvg (phiHat S) (x ω)) ∂μ
      ≤ ∫ ω, rhoHatA S R_A * weightedRowNormSq (phiHat S)
            (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω)) ∂μ :=
          integral_mono hlhs_int hrhs_int fun ω ↦ expectedRow_contraction S R_A (x ω)
    _ = rhoHatA S R_A * ∫ ω, weightedRowNormSq (phiHat S)
            (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω)) ∂μ := integral_const_mul _ _

end ExpectedRowContraction

section SporadicRowContraction

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Sporadic variance bound for `(Â^(k) - Â) x` in `φ̂`-weighted squared norm:
`E[‖(Â^(k) - Â) x‖_{φ̂}^2] ≤ ρ̂_{0,A} E[‖x - 1 x̄_{φ̂}‖_{φ̂}^2]`. -/
lemma integral_sporadicRow_sub_expected_norm_sq_le (k : ℕ)
    {x : Ω → Fin m → EuclideanSpace ℝ (Fin n)} (hx_mem : ∀ j, MemLp (fun ω ↦ x ω j) 2 μ)
    (hx_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ x ω j)) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
          expectedRowMatrix M S.pHat i j) • x ω j) ∂μ ≤
      rho0A S *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω)) ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let z : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦ x ω i - weightedAvg (phiHat S) (x ω)
  have hxbar_mem : MemLp (fun ω ↦ weightedAvg (phiHat S) (x ω)) 2 μ := by
    simp_rw [weightedAvg_def]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hx_mem j).const_smul (phiHat S j)
  have hz_mem : ∀ j, MemLp (fun ω ↦ z ω j) 2 μ := fun j ↦ (hx_mem j).sub hxbar_mem
  have hz_int : ∀ j, Integrable (fun ω ↦ ‖z ω j‖ ^ 2) μ := fun j ↦
    (hz_mem j).integrable_norm_pow two_ne_zero
  let supA : ℝ := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
    M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
  have hsupA_le : ∀ i j, M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) ≤ supA := fun i j ↦
    Finset.le_sup' (f := fun e : Fin m × Fin m ↦
      M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) (Finset.mem_univ (i, j))
  have hsupA_nn : 0 ≤ supA := le_trans
    (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos 0 0).le) (sub_nonneg.mpr (S.pHat_le_one 0 0)))
    (hsupA_le 0 0)
  have hpair_le : ∀ i j, ∫ ω, ‖x ω j - x ω i‖ ^ 2 ∂μ ≤
      2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ := fun i j ↦ by
    have hpt : ∀ ω, ‖x ω j - x ω i‖ ^ 2 ≤ 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2 := fun ω ↦ by
      rw [show x ω j - x ω i = z ω j - z ω i by simp only [z]; abel]
      have htri : ‖z ω j - z ω i‖ ≤ ‖z ω j‖ + ‖z ω i‖ := norm_sub_le (z ω j) (z ω i)
      calc ‖z ω j - z ω i‖ ^ 2 ≤ (‖z ω j‖ + ‖z ω i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2 := by nlinarith [sq_nonneg (‖z ω j‖ - ‖z ω i‖)]
    have hlhs : Integrable (fun ω ↦ ‖x ω j - x ω i‖ ^ 2) μ :=
      ((hx_mem j).sub (hx_mem i)).integrable_norm_pow two_ne_zero
    have hrhs : Integrable (fun ω ↦ 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2) μ :=
      ((hz_int j).const_mul 2).add ((hz_int i).const_mul 2)
    calc ∫ ω, ‖x ω j - x ω i‖ ^ 2 ∂μ
        ≤ ∫ ω, 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2 ∂μ := integral_mono hlhs hrhs hpt
      _ = 2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ := by
          rw [integral_add ((hz_int j).const_mul 2) ((hz_int i).const_mul 2),
            integral_const_mul, integral_const_mul]
  have h1 : ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
          expectedRowMatrix M S.pHat i j) • x ω j) ∂μ ≤
      supA * ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
        (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by
    rw [integral_sporadicRow_sub_expected_norm_sq S k hx_mem hx_meas]
    calc ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
          M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖x ω j - x ω i‖ ^ 2 ∂μ
        ≤ ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
            supA * (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (phiHat_pos S i).le
          have hc_nn : 0 ≤ M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) :=
            mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos i j).le)
              (sub_nonneg.mpr (S.pHat_le_one i j))
          have ha : 0 ≤ ∫ ω, ‖z ω j‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
          have hb : 0 ≤ ∫ ω, ‖z ω i‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
          exact (mul_le_mul_of_nonneg_left (hpair_le i j) hc_nn).trans
            (mul_le_mul_of_nonneg_right (hsupA_le i j) (by linarith))
      _ = supA * ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
            (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm]
          congr 1
          rw [Finset.mul_sum]
  have hsum_eq : ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
        (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) =
      2 * (∑ j, (∑ i ∈ Finset.univ.filter (· ≠ j), phiHat S i) * ∫ ω, ‖z ω j‖ ^ 2 ∂μ) +
        2 * (∑ i, ((m : ℝ) - 1) * phiHat S i * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by
    have hsplit : ∀ i : Fin m, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
          (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) =
        2 * (∑ j ∈ Finset.univ.filter (· ≠ i), phiHat S i * ∫ ω, ‖z ω j‖ ^ 2 ∂μ) +
          2 * (((m : ℝ) - 1) * phiHat S i * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := fun i ↦ by
      have hcard : ((Finset.univ.filter (· ≠ i) : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        have hm1 : 1 ≤ m := by have hm := M.hm; omega
        rw [show Finset.univ.filter (· ≠ i) = Finset.univ.erase i by
          ext j; simp [Finset.mem_erase, ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hm1, Nat.cast_one]
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_add]
      congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have hcomm : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), phiHat S i * ∫ ω, ‖z ω j‖ ^ 2 ∂μ =
        ∑ j, ∑ i ∈ Finset.univ.filter (· ≠ j), phiHat S i * ∫ ω, ‖z ω j‖ ^ 2 ∂μ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, Ne.symm hji]
    rw [hcomm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
  have hphi_max : 0 < Matrix.maxVecEntry (phiHat S) :=
    Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hphi_min : 0 < Matrix.minVecEntry (phiHat S) :=
    Matrix.minVecEntry_pos_of_pos (phiHat_pos S)
  have hbound1 : ∑ j, (∑ i ∈ Finset.univ.filter (· ≠ j), phiHat S i) * ∫ ω, ‖z ω j‖ ^ 2 ∂μ ≤
      ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ j, ∫ ω, ‖z ω j‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun ω ↦ sq_nonneg _)
    have hcard : ((Finset.univ.filter (· ≠ j) : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      have hm1 : 1 ≤ m := by have hm := M.hm; omega
      rw [show Finset.univ.filter (· ≠ j) = Finset.univ.erase j by
        ext i; simp [Finset.mem_erase], Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm1, Nat.cast_one]
    calc ∑ i ∈ Finset.univ.filter (· ≠ j), phiHat S i
        ≤ ∑ _ ∈ Finset.univ.filter (· ≠ j), Matrix.maxVecEntry (phiHat S) :=
          Finset.sum_le_sum fun i _ ↦ Matrix.le_maxVecEntry (phiHat S) i
      _ = ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hbound2 : ∑ i, ((m : ℝ) - 1) * phiHat S i * ∫ ω, ‖z ω i‖ ^ 2 ∂μ ≤
      ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ i, ∫ ω, ‖z ω i‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (integral_nonneg fun ω ↦ sq_nonneg _)
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
      linarith
    exact mul_le_mul_of_nonneg_left (Matrix.le_maxVecEntry (phiHat S) i) hm1
  have hbound3 : 4 * ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ j, ∫ ω, ‖z ω j‖ ^ 2 ∂μ ≤
      4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        ∑ j, phiHat S j * ∫ ω, ‖z ω j‖ ^ 2 ∂μ := by
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have hm : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
      linarith
    have hcoeff_nn : 0 ≤ 4 * ((m : ℝ) - 1) *
        (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) :=
      mul_nonneg (mul_nonneg (by norm_num) hm1) (div_nonneg hphi_max.le hphi_min.le)
    rw [show 4 * ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ j, ∫ ω, ‖z ω j‖ ^ 2 ∂μ =
        4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
          ∑ j, Matrix.minVecEntry (phiHat S) * ∫ ω, ‖z ω j‖ ^ 2 ∂μ by
        rw [← Finset.mul_sum]
        field_simp [hphi_min.ne']]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Matrix.minVecEntry_le (phiHat S) j)
        (integral_nonneg fun ω ↦ sq_nonneg _)) hcoeff_nn
  have hint_eq : ∑ j, phiHat S j * ∫ ω, ‖z ω j‖ ^ 2 ∂μ =
      ∫ ω, weightedRowNormSq (phiHat S) (z ω) ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun j _ ↦ (hz_int j).const_mul (phiHat S j)]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
  have htot : ∑ i, phiHat S i * ∑ j ∈ Finset.univ.filter (· ≠ i),
        (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) ≤
      4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
        ∫ ω, weightedRowNormSq (phiHat S) (z ω) ∂μ := by
    rw [hsum_eq, ← hint_eq]
    calc 2 * (∑ j, (∑ i ∈ Finset.univ.filter (· ≠ j), phiHat S i) * ∫ ω, ‖z ω j‖ ^ 2 ∂μ) +
          2 * (∑ i, ((m : ℝ) - 1) * phiHat S i * ∫ ω, ‖z ω i‖ ^ 2 ∂μ)
        ≤ 2 * (((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ j, ∫ ω, ‖z ω j‖ ^ 2 ∂μ) +
            2 * (((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ i, ∫ ω, ‖z ω i‖ ^ 2 ∂μ) :=
          add_le_add (mul_le_mul_of_nonneg_left hbound1 zero_le_two)
            (mul_le_mul_of_nonneg_left hbound2 zero_le_two)
      _ = 4 * ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) * ∑ j, ∫ ω, ‖z ω j‖ ^ 2 ∂μ := by ring
      _ ≤ 4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
            ∑ j, phiHat S j * ∫ ω, ‖z ω j‖ ^ 2 ∂μ := hbound3
  calc ∫ ω, weightedRowNormSq (phiHat S)
          (fun i ↦ ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j -
            expectedRowMatrix M S.pHat i j) • x ω j) ∂μ
      ≤ supA * (4 * ((m : ℝ) - 1) *
          (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
            ∫ ω, weightedRowNormSq (phiHat S) (z ω) ∂μ) :=
          h1.trans (mul_le_mul_of_nonneg_left htot hsupA_nn)
    _ = rho0A S * ∫ ω, weightedRowNormSq (phiHat S) (z ω) ∂μ := by
        rw [rho0A_def]; ring

/-- `Lemma B.4(i)` contraction bound: for any `ℋ_k`-measurable `L²` vector family `x`,
`E[‖Â^(k) x - 1 x̄_{φ̂}‖_{φ̂}^2] ≤ (ρ̂_A + ρ̂_{0,A}) E[‖x - 1 x̄_{φ̂}‖_{φ̂}^2]`. -/
theorem sporadicRow_contraction (R_A : Matrix.DirectedRouting M.A) (k : ℕ)
    {x : Ω → Fin m → EuclideanSpace ℝ (Fin n)} (hx_mem : ∀ j, MemLp (fun ω ↦ x ω j) 2 μ)
    (hx_meas : ∀ j, StronglyMeasurable[S.ℋ k] (fun ω ↦ x ω j)) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • x ω j) -
          weightedAvg (phiHat S) (x ω)) ∂μ ≤
      (rhoHatA S R_A + rho0A S) *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ x ω i - weightedAvg (phiHat S) (x ω)) ∂μ := by
  rw [integral_sporadicRow_mul_norm_sq S k hx_mem hx_meas, add_mul]
  exact add_le_add (expectedRow_contraction_integral S R_A hx_mem)
    (integral_sporadicRow_sub_expected_norm_sq_le S k hx_mem hx_meas)

/-- Specialization of `Lemma B.4(i)` to the `Spod-GT` iterates `X^(k)`. -/
lemma sporadicRow_X_contraction (R_A : Matrix.DirectedRouting M.A) (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j) - xBar S k ω) ∂μ ≤
      (rhoHatA S R_A + rho0A S) *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
  simpa only [xBar_def, weightedAvg_def] using
    sporadicRow_contraction S R_A k (X_memLp S k) (X_stronglyMeasurable_ℋ S k)

private lemma expectedRowMatrix_diag_ge (i : Fin m) :
    M.A i i ≤ expectedRowMatrix M S.pHat i i := by
  rw [expectedRowMatrix_apply_self]
  have hsum : ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * S.pHat i l ≤
      ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l :=
    Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_right
      (Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch) (S.pHat_le_one i l)
  have hrow : M.A i i + ∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l = 1 := by
    have hpart : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext l; simp [Finset.mem_erase, ne_comm]
    rw [← hpart, Finset.add_sum_erase Finset.univ (fun l ↦ M.A i l) (Finset.mem_univ i),
      Matrix.sum_row_of_mem_rowStochastic M.A_rowStoch i]
  linarith

private lemma leastPosEntry_expectedRow_ge (R_A : Matrix.DirectedRouting M.A)
    (hp : ∀ i j, rHatA M R_A ≤ S.pHat i j) :
    rHatA M R_A * Matrix.leastPosEntry M.A ≤
      Matrix.leastPosEntry (expectedRowMatrix M S.pHat) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hr := rHatA_mem_Ioo M R_A
  refine Matrix.le_leastPosEntry_of_pos ⟨0, 0, expectedRowMatrix_diag_pos M S.pHat_le_one 0⟩
    fun i j hij ↦ ?_
  by_cases h : i = j
  · subst h
    calc rHatA M R_A * Matrix.leastPosEntry M.A
        ≤ 1 * Matrix.leastPosEntry M.A :=
          mul_le_mul_of_nonneg_right hr.2.le (Matrix.leastPosEntry_nonneg M.A)
      _ = Matrix.leastPosEntry M.A := one_mul _
      _ ≤ M.A i i := Matrix.leastPosEntry_le (M.A_diag_pos i)
      _ ≤ expectedRowMatrix M S.pHat i i := expectedRowMatrix_diag_ge S i
  · rw [expectedRowMatrix_apply_ne M S.pHat h] at hij ⊢
    have hA_pos : 0 < M.A i j := by
      by_contra! hle
      exact hij.not_ge (mul_nonpos_of_nonpos_of_nonneg hle (S.pHat_pos i j).le)
    rw [mul_comm (M.A i j) (S.pHat i j)]
    exact mul_le_mul (hp i j) (Matrix.leastPosEntry_le hA_pos)
      (Matrix.leastPosEntry_nonneg M.A) (S.pHat_pos i j).le

/-- Threshold bound in `Lemma B.4(i)`: if `r̂_A ≤ p̂_{ij}` for all `i, j`, then
`ρ̂_{0,A} ≤ (1 - ρ̂_A) / 4`. -/
theorem rho0A_le_quarter_sub_rhoHatA (R_A : Matrix.DirectedRouting M.A)
    (hp : ∀ i j, rHatA M R_A ≤ S.pHat i j) :
    rho0A S ≤ (1 - rhoHatA S R_A) / 4 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nontrivial (Fin m) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have hm := M.hm; simpa using (by omega : 1 < m))
  set x : ℝ := rHatA M R_A
  have hx := rHatA_mem_Ioo M R_A
  have hx0 : 0 < x := hx.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have hm := M.hm; omega)
  have hD_pos : (0 : ℝ) < R_A.maxLength := Nat.cast_pos.mpr R_A.one_le_maxLength
  have hK_pos : (0 : ℝ) < Matrix.maxEdgeUtility R_A :=
    Nat.cast_pos.mpr R_A.one_le_maxEdgeUtility
  have hphi_min_pos : 0 < Matrix.minVecEntry (phiHat S) :=
    Matrix.minVecEntry_pos_of_pos (phiHat_pos S)
  have hphi_max_pos : 0 < Matrix.maxVecEntry (phiHat S) :=
    Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hphi_max_le : Matrix.maxVecEntry (phiHat S) ≤ 1 :=
    Matrix.maxVecEntry_le_of_sum_eq_one (fun i ↦ (phiHat_pos S i).le) (phiHat_sum S)
  have ha_pos : 0 < Matrix.leastPosEntry M.A :=
    Matrix.leastPosEntry_pos_of_isIrreducible M.A_irred
  have hlpe_le : x * Matrix.leastPosEntry M.A ≤
      Matrix.leastPosEntry (expectedRowMatrix M S.pHat) :=
    leastPosEntry_expectedRow_ge S R_A hp
  have hphi_min_lb : (x * Matrix.leastPosEntry M.A) ^ m / m ≤ Matrix.minVecEntry (phiHat S) := by
    refine Matrix.le_minVecEntry_iff.mpr fun i ↦ ?_
    have hstat := Matrix.stationaryVec_min_ge_pow_card
      (expectedRowMatrix_mem_rowStochastic M (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one)
      (expectedRowMatrix_isIrreducible M S.pHat_pos S.pHat_le_one)
      (fun a ↦ (phiHat_pos S a).le) (phiHat_sum S) (phiHat_vecMul S) i
    simp only [Fintype.card_fin] at hstat
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hx0.le ha_pos.le) hlpe_le m) hm_pos.le).trans hstat
  let maxA : ℝ := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦ M.A e.1 e.2
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun e : Fin m × Fin m ↦ M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) ≤
      maxA ^ 2 * (1 - x) := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun e _ ↦ ?_
    have hAe_nn : 0 ≤ M.A e.1 e.2 := Matrix.nonneg_of_mem_rowStochastic M.A_rowStoch
    have hAe_le : M.A e.1 e.2 ≤ maxA :=
      Finset.le_sup' (f := fun f : Fin m × Fin m ↦ M.A f.1 f.2) (Finset.mem_univ e)
    have hp_le : S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) ≤ 1 - x := by
      calc S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
          ≤ 1 * (1 - S.pHat e.1 e.2) :=
            mul_le_mul_of_nonneg_right (S.pHat_le_one e.1 e.2)
              (sub_nonneg.mpr (S.pHat_le_one e.1 e.2))
        _ = 1 - S.pHat e.1 e.2 := one_mul _
        _ ≤ 1 - x := sub_le_sub_left (hp e.1 e.2) 1
    calc M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
        = M.A e.1 e.2 ^ 2 * (S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) := by ring
      _ ≤ maxA ^ 2 * (1 - x) :=
          mul_le_mul (pow_le_pow_left₀ hAe_nn hAe_le 2) hp_le
            (mul_nonneg (S.pHat_pos e.1 e.2).le (sub_nonneg.mpr (S.pHat_le_one e.1 e.2)))
            (sq_nonneg _)
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
    linarith
  have h4rho0 : 4 * rho0A S * (Matrix.minVecEntry (phiHat S) * R_A.maxLength *
      Matrix.maxEdgeUtility R_A) ≤
      16 * ((m : ℝ) - 1) * R_A.maxLength * Matrix.maxEdgeUtility R_A * maxA ^ 2 * (1 - x) := by
    have h1 : 4 * rho0A S ≤ 16 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (phiHat S)) *
        (maxA ^ 2 * (1 - x)) := by
      rw [rho0A_def]
      calc 4 * (4 * ((m : ℝ) - 1) *
            (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
            Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
              M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
          = 16 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
              Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
                M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) := by ring
        _ ≤ 16 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (phiHat S)) * (maxA ^ 2 * (1 - x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hphi_max_le hphi_min_pos.le) (by positivity))
              hsup_le (by
                have h0 := mul_nonneg (mul_nonneg (sq_nonneg (M.A 0 0)) (S.pHat_pos 0 0).le)
                  (sub_nonneg.mpr (S.pHat_le_one 0 0))
                exact h0.trans (Finset.le_sup' (f := fun e : Fin m × Fin m ↦
                    M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2))
                  (Finset.mem_univ (0, 0))))
              (by positivity)
    calc 4 * rho0A S * (Matrix.minVecEntry (phiHat S) * R_A.maxLength * Matrix.maxEdgeUtility R_A)
        ≤ 16 * ((m : ℝ) - 1) * (1 / Matrix.minVecEntry (phiHat S)) * (maxA ^ 2 * (1 - x)) *
            (Matrix.minVecEntry (phiHat S) * R_A.maxLength * Matrix.maxEdgeUtility R_A) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 16 * ((m : ℝ) - 1) * R_A.maxLength * Matrix.maxEdgeUtility R_A *
            maxA ^ 2 * (1 - x) := by field_simp [hphi_min_pos.ne']
  have h1sub : (x * Matrix.leastPosEntry M.A) ^ (2 * (m + 1)) / m ^ 2 ≤
      (1 - rhoHatA S R_A) * (Matrix.minVecEntry (phiHat S) * R_A.maxLength *
        Matrix.maxEdgeUtility R_A) := by
    have hrdef : rhoHatA S R_A =
        1 - Matrix.minVecEntry (phiHat S) *
          (Matrix.leastPosEntry (expectedRowMatrix M S.pHat)) ^ 2 /
          ((Matrix.maxVecEntry (phiHat S)) ^ 2 * R_A.maxLength * Matrix.maxEdgeUtility R_A) := rfl
    have h1r : 1 - rhoHatA S R_A = Matrix.minVecEntry (phiHat S) *
        (Matrix.leastPosEntry (expectedRowMatrix M S.pHat)) ^ 2 /
        ((Matrix.maxVecEntry (phiHat S)) ^ 2 * R_A.maxLength * Matrix.maxEdgeUtility R_A) := by
      rw [hrdef]; ring
    have hpow_id : ((x * Matrix.leastPosEntry M.A) ^ m / m) ^ 2 *
        (x * Matrix.leastPosEntry M.A) ^ 2 =
        (x * Matrix.leastPosEntry M.A) ^ (2 * (m + 1)) / m ^ 2 := by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      congr 2; omega
    calc (x * Matrix.leastPosEntry M.A) ^ (2 * (m + 1)) / m ^ 2
        = ((x * Matrix.leastPosEntry M.A) ^ m / m) ^ 2 * (x * Matrix.leastPosEntry M.A) ^ 2 :=
          hpow_id.symm
      _ ≤ (Matrix.minVecEntry (phiHat S)) ^ 2 *
            (Matrix.leastPosEntry (expectedRowMatrix M S.pHat)) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hphi_min_lb 2)
            (pow_le_pow_left₀ (mul_nonneg hx0.le ha_pos.le) hlpe_le 2) (by positivity)
            (pow_nonneg hphi_min_pos.le 2)
      _ ≤ (Matrix.minVecEntry (phiHat S)) ^ 2 *
            (Matrix.leastPosEntry (expectedRowMatrix M S.pHat)) ^ 2 /
            (Matrix.maxVecEntry (phiHat S)) ^ 2 :=
          le_div_self (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos hphi_max_pos 2)
            (pow_le_one₀ hphi_max_pos.le hphi_max_le)
      _ = (1 - rhoHatA S R_A) * (Matrix.minVecEntry (phiHat S) * R_A.maxLength *
            Matrix.maxEdgeUtility R_A) := by
          rw [h1r]; field_simp [hphi_max_pos.ne', hD_pos.ne', hK_pos.ne']
  have htau_def : tauHatA M R_A =
      16 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (R_A.maxLength : ℝ) * (Matrix.maxEdgeUtility R_A : ℝ) *
        maxA ^ 2 / Matrix.leastPosEntry M.A ^ (2 * (m + 1)) := rfl
  have hpoly : thresholdPoly (2 * (m + 1)) (tauHatA M R_A) x = 0 := thresholdRoot_eq_zero _ _
  rw [thresholdPoly_def] at hpoly
  have hroot_eq : tauHatA M R_A * (1 - x) = x ^ (2 * (m + 1)) := by linarith
  have hbridge : 16 * ((m : ℝ) - 1) * R_A.maxLength * Matrix.maxEdgeUtility R_A *
      maxA ^ 2 * (1 - x) = (x * Matrix.leastPosEntry M.A) ^ (2 * (m + 1)) / m ^ 2 := by
    have hmul := congrArg (· * (Matrix.leastPosEntry M.A ^ (2 * (m + 1)) / (m : ℝ) ^ 2)) hroot_eq
    rw [htau_def] at hmul
    calc 16 * ((m : ℝ) - 1) * R_A.maxLength * Matrix.maxEdgeUtility R_A * maxA ^ 2 * (1 - x)
        = (16 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) * R_A.maxLength * Matrix.maxEdgeUtility R_A *
            maxA ^ 2 / Matrix.leastPosEntry M.A ^ (2 * (m + 1))) * (1 - x) *
            (Matrix.leastPosEntry M.A ^ (2 * (m + 1)) / (m : ℝ) ^ 2) := by
          field_simp [ha_pos.ne', hm_pos.ne']
      _ = x ^ (2 * (m + 1)) * (Matrix.leastPosEntry M.A ^ (2 * (m + 1)) / (m : ℝ) ^ 2) := hmul
      _ = (x * Matrix.leastPosEntry M.A) ^ (2 * (m + 1)) / m ^ 2 := by rw [mul_pow]; ring
  have hden_pos : 0 < Matrix.minVecEntry (phiHat S) * R_A.maxLength *
      Matrix.maxEdgeUtility R_A := mul_pos (mul_pos hphi_min_pos hD_pos) hK_pos
  have h4le : 4 * rho0A S ≤ 1 - rhoHatA S R_A :=
    le_of_mul_le_mul_right (h4rho0.trans (hbridge.symm ▸ h1sub)) hden_pos
  linarith

lemma rhoTildeA_lt_one_of_rHatA_le (R_A : Matrix.DirectedRouting M.A)
    (hp : ∀ i j, rHatA M R_A ≤ S.pHat i j) :
    rhoTildeA S R_A < 1 := by
  rw [rhoTildeA_def]
  linarith [rho0A_le_quarter_sub_rhoHatA S R_A hp, (rhoHatA_mem_Ico S R_A).2]

end SporadicRowContraction

end

end Papers.arxiv_2602_00791
