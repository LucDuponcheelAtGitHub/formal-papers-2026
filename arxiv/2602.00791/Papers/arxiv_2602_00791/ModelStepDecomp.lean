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

public import Papers.arxiv_2602_00791.ColContraction
public import Papers.arxiv_2602_00791.RowContraction

/-!
# Sporadic Model Variance and Martingale Decomposition for `Spod-GT`

Formalization of `Lemma B.5(i)` (`lemma:trackingeffect`) and the martingale / column-mixing
decompositions supporting `Lemma B.5(ii)` of `arXiv:2602.00791v1`.

## Main declarations

* `trackingEffect_sporadicModelDiv`: `Lemma B.5(i)`, bound on `E[‖(Â^(k) - Â) X^(k)‖_{φ̂}²]`.
* `xBar_step_martingale_eq`: centered martingale decomposition of `x̄_{φ̂}^(k+1) - x̄_{φ̂}^(k)`.
* `expectedCol_Y_sum_norm_sq_le`: `‖B̂ Y^(k)‖²` bound via `max(π̂)² / min(π̂)`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma B.5`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section LemmaB5i

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.5(i)`: sporadic row mixing variance `E[‖(Â^(k) - Â) X^(k)‖_{φ̂}²]`. -/
theorem trackingEffect_sporadicModelDiv (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦
        ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) •
          S.X k ω j) ∂μ ≤
      rho0A S * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
  simpa only [xBar_def, weightedAvg_def] using
    integral_sporadicRow_sub_expected_norm_sq_le S k (X_memLp S k) (X_stronglyMeasurable_ℋ S k)

end LemmaB5i

section MartingaleDecomp

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Centered link-indicator decomposition of `x̄_{φ̂}^(k+1) - x̄_{φ̂}^(k)` into an `ℋ_k`-measurable
drift term plus zero-mean independent link fluctuations `(v̂_{ij}^(k) - p̂_{ij}) • w_{ij}`. -/
lemma xBar_step_martingale_eq (k : ℕ) (ω : Ω) :
    let d : EuclideanSpace ℝ (Fin n) :=
      - ∑ i, (phiHat S i * S.η k i) • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j
    let w : Fin m × Fin m → EuclideanSpace ℝ (Fin n) := fun e ↦
      if e.1 = e.2 then 0
      else (phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1) -
        (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) • S.Y k ω e.2
    xBar S (k + 1) ω - xBar S k ω =
      d + ∑ e : Fin m × Fin m, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) • w e := by
  have hx_eq : xBar S k ω =
      ∑ i, phiHat S i • ∑ j, expectedRowMatrix M S.pHat i j • S.X k ω j := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hstat := phiHat_vecMul S
    simp_rw [← Finset.sum_smul]
    rw [xBar_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congrFun hstat j
    simp only [Matrix.vecMul, dotProduct] at hj
    rw [hj]
  have hrow_diff : (∑ i, phiHat S i • ∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j) -
      xBar S k ω =
      ∑ e : Fin m × Fin m, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) •
        (if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin n))
          else (phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1)) := by
    rw [hx_eq, ← Finset.sum_sub_distrib]
    have hinner : ∀ i : Fin m,
        phiHat S i • ∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j -
        phiHat S i • ∑ j, expectedRowMatrix M S.pHat i j • S.X k ω j =
        ∑ j : Fin m, (S.vHat k ω i j - S.pHat i j) •
          (if i = j then (0 : EuclideanSpace ℝ (Fin n))
            else (phiHat S i * M.A i j) • (S.X k ω j - S.X k ω i)) := fun i ↦ by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j -
          expectedRowMatrix M S.pHat i j • S.X k ω j =
          (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) •
            S.X k ω j := fun j ↦ (sub_smul _ _ _).symm
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
        ext j; simp [Finset.mem_erase, ne_comm]
      have hdiag : sporadicRowMatrix M (S.vHat k ω) i i - expectedRowMatrix M S.pHat i i =
          -∑ j ∈ Finset.univ.filter (· ≠ i), M.A i j * (S.vHat k ω i j - S.pHat i j) := by
        simp only [sporadicRowMatrix_apply_self, expectedRowMatrix_apply_self, mul_sub,
          Finset.sum_sub_distrib]
        ring
      rw [herase, hdiag, neg_smul, Finset.sum_smul]
      have hoff : ∑ j ∈ Finset.univ.filter (· ≠ i),
            (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) •
              S.X k ω j =
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            (M.A i j * (S.vHat k ω i j - S.pHat i j)) • S.X k ω j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : i ≠ j := (Finset.mem_filter.mp hj).2.symm
        rw [sporadicRowMatrix_apply_ne M _ hji, expectedRowMatrix_apply_ne M _ hji, mul_sub]
      rw [hoff, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.smul_sum]
      have hrhs : ∑ j : Fin m, (S.vHat k ω i j - S.pHat i j) •
            (if i = j then (0 : EuclideanSpace ℝ (Fin n))
              else (phiHat S i * M.A i j) • (S.X k ω j - S.X k ω i)) =
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            phiHat S i • ((M.A i j * (S.vHat k ω i j - S.pHat i j)) • S.X k ω j -
              (M.A i j * (S.vHat k ω i j - S.pHat i j)) • S.X k ω i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), herase]
        simp only [↓reduceIte, smul_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_filter.mp hj).2.symm
        simp only [hij, ↓reduceIte, ← smul_sub, smul_smul]
        congr 1; ring
      rw [hrhs]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
  have hcol_diff : (∑ i, (phiHat S i * S.η k i) •
        ∑ j, (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
          S.Y k ω j) =
      ∑ e : Fin m × Fin m, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) •
        (if e.1 = e.2 then (0 : EuclideanSpace ℝ (Fin n))
          else (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) •
            S.Y k ω e.2) := by
    have hsplit : ∀ i : Fin m, (phiHat S i * S.η k i) •
          ∑ j, (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
            S.Y k ω j =
        (∑ j ∈ Finset.univ.filter (· ≠ i),
          (S.vHat k ω i j - S.pHat i j) •
            ((M.B i j * (phiHat S i * S.η k i)) • S.Y k ω j)) -
          ∑ l ∈ Finset.univ.filter (· ≠ i),
            (S.vHat k ω l i - S.pHat l i) •
              ((M.B l i * (phiHat S i * S.η k i)) • S.Y k ω i) := fun i ↦ by
      have hterm : ∀ j,
          (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) • S.Y k ω j =
          (if i = j then
              -∑ l ∈ Finset.univ.filter (· ≠ i), M.B l i * (S.vHat k ω l i - S.pHat l i)
            else M.B i j * (S.vHat k ω i j - S.pHat i j)) • S.Y k ω j := fun j ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, sporadicColMatrix_apply_self, expectedColMatrix_apply_self]
          congr 1; simp only [mul_sub, Finset.sum_sub_distrib]; ring
        · simp only [hij, ↓reduceIte, sporadicColMatrix_apply_ne M _ hij,
            expectedColMatrix_apply_ne M _ hij, mul_sub]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
        ext j; simp [Finset.mem_erase, ne_comm]
      rw [herase, hterm i]
      simp only [↓reduceIte, neg_smul, Finset.sum_smul]
      have hoff : ∑ j ∈ Finset.univ.filter (· ≠ i),
            (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
              S.Y k ω j =
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            (M.B i j * (S.vHat k ω i j - S.pHat i j)) • S.Y k ω j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_filter.mp hj).2.symm
        rw [hterm j]
        simp only [hij, ↓reduceIte]
      rw [hoff, smul_add, smul_neg, Finset.smul_sum, Finset.smul_sum]
      simp_rw [smul_smul]
      rw [add_comm, ← sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; ring
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 1; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hswap : ∑ i, ∑ l ∈ Finset.univ.filter (· ≠ i),
          (S.vHat k ω l i - S.pHat l i) •
            ((M.B l i * (phiHat S i * S.η k i)) • S.Y k ω i) =
        ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
          (S.vHat k ω i j - S.pHat i j) •
            ((M.B i j * (phiHat S j * S.η k j)) • S.Y k ω j) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij]
    rw [hswap, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : Finset.univ.erase i = Finset.univ.filter (· ≠ i) := by
      ext j; simp [Finset.mem_erase, ne_comm]
    rw [herase]
    simp only [↓reduceIte, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.symm
    simp only [hij, ↓reduceIte, ← smul_sub]
    congr 1
    rw [← sub_smul, ← mul_sub]
  have hcol_split : ∑ i, (phiHat S i * S.η k i) •
        ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j =
      (∑ i, (phiHat S i * S.η k i) • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j) +
        ∑ i, (phiHat S i * S.η k i) •
          ∑ j, (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
            S.Y k ω j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul, add_sub_cancel]
  rw [xBar_step, hcol_split, show (∑ i, phiHat S i • ∑ j,
        sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j) -
        ((∑ i, (phiHat S i * S.η k i) • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j) +
          ∑ i, (phiHat S i * S.η k i) •
            ∑ j, (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
              S.Y k ω j) - xBar S k ω =
      -(∑ i, (phiHat S i * S.η k i) • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j) +
        ((∑ i, phiHat S i • ∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j - xBar S k ω) -
          ∑ i, (phiHat S i * S.η k i) •
            ∑ j, (sporadicColMatrix M (S.vHat k ω) i j - expectedColMatrix M S.pHat i j) •
              S.Y k ω j) by abel]
  congr 1
  rw [hrow_diff, hcol_diff, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.1 = e.2
  · simp [he]
  · simp [he, smul_sub]

/-- Expected column-mixing energy bound `E[‖B̂ Y^(k)‖²] ≤ (max π̂)² / min(π̂) E[‖Y^(k)‖_{π̂⁻¹}²]`.
-/
lemma expectedCol_Y_sum_norm_sq_le (k : ℕ) :
    ∫ ω, ∑ i, ‖∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j‖ ^ 2 ∂μ ≤
      (@Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (piHat S) ^ 2 /
          @Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (piHat S)) *
        ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have _ : Nonempty (Fin m) := ⟨0⟩
  let v : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j
  have hpi_max : 0 < Matrix.maxVecEntry (piHat S) := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hpi_min : 0 < Matrix.minVecEntry (piHat S) := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hB_nn : ∀ a b, 0 ≤ expectedColMatrix M S.pHat a b := fun a b ↦
    Matrix.nonneg_of_mem_colStochastic
      (expectedColMatrix_mem_colStochastic M (fun x y ↦ (S.pHat_pos x y).le) S.pHat_le_one)
  have hjensen : ∀ ω i, ‖v ω i‖ ^ 2 ≤
      (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := fun ω i ↦ by
    set s : ℝ := ∑ l, expectedColMatrix M S.pHat i l
    have hs_pos : 0 < s := (expectedColMatrix_diag_pos M S.pHat_le_one i).trans_le
      (Finset.single_le_sum (fun l _ ↦ hB_nn i l) (Finset.mem_univ i))
    have hsq : ‖v ω i‖ ^ 2 ≤ s * ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := by
      have hrew : v ω i = s • ∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j := by
        simp_rw [v, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_cancel₀ _ hs_pos.ne']
      rw [hrew, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
      have hw_nn : ∀ j, 0 ≤ expectedColMatrix M S.pHat i j / s := fun j ↦
        div_nonneg (hB_nn i j) hs_pos.le
      have hw_sum : ∑ j, expectedColMatrix M S.pHat i j / s = 1 := by
        rw [← Finset.sum_div, div_self hs_pos.ne']
      have htri : ‖∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j‖ ≤
          ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw_nn j)])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ Real.sqrt (expectedColMatrix M S.pHat i j / s))
        (fun j ↦ Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖)
      have h1 : (∑ j, Real.sqrt (expectedColMatrix M S.pHat i j / s) *
          (Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖)) =
          ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn j)]
      have h2 : ∑ j, Real.sqrt (expectedColMatrix M S.pHat i j / s) ^ 2 = 1 := by
        trans ∑ j, expectedColMatrix M S.pHat i j / s
        · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw_nn j)
        · exact hw_sum
      have h3 : ∑ j, (Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖) ^ 2 =
          ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn j)]
      rw [h1, h2, one_mul, h3] at hcs
      calc s ^ 2 * ‖∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j‖ ^ 2
          ≤ s ^ 2 * ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs)
              (sq_nonneg _)
        _ = s * ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hs_pos.ne']
    have hs_le : s ≤ Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S) := by
      have hmv := congrFun (piHat_mulVec S) i
      simp only [Matrix.mulVec, dotProduct] at hmv
      calc s = ∑ l, (piHat S l)⁻¹ * (expectedColMatrix M S.pHat i l * piHat S l) :=
            Finset.sum_congr rfl fun l _ ↦ by field_simp [(piHat_pos S l).ne']
        _ ≤ ∑ l, (Matrix.minVecEntry (piHat S))⁻¹ *
              (expectedColMatrix M S.pHat i l * piHat S l) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
              (inv_anti₀ hpi_min (Matrix.minVecEntry_le (piHat S) l))
              (mul_nonneg (hB_nn i l) (piHat_pos S l).le)
        _ = (Matrix.minVecEntry (piHat S))⁻¹ * piHat S i := by rw [← Finset.mul_sum, hmv]
        _ ≤ (Matrix.minVecEntry (piHat S))⁻¹ * Matrix.maxVecEntry (piHat S) :=
            mul_le_mul_of_nonneg_left (Matrix.le_maxVecEntry (piHat S) i)
              (inv_nonneg.mpr hpi_min.le)
        _ = Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S) := by ring
    exact hsq.trans (mul_le_mul_of_nonneg_right hs_le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i j) (sq_nonneg _)))
  have hcol_sum : ∀ j, ∑ i, expectedColMatrix M S.pHat i j = 1 := fun j ↦
    Matrix.sum_col_of_mem_colStochastic
      (expectedColMatrix_mem_colStochastic M (fun x y ↦ (S.pHat_pos x y).le) S.pHat_le_one) j
  have hv_mem : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (Y_memLp S k j).const_smul (expectedColMatrix M S.pHat i j)
  have hlhs_int : Integrable (fun ω ↦ ∑ i, ‖v ω i‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ ↦ (hv_mem i).integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun ω ↦
      (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
        weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω)) μ :=
    (integrable_finsetSum _ fun j _ ↦
      ((Y_memLp S k j).integrable_norm_pow two_ne_zero).const_mul _).const_mul _
  refine (integral_mono hlhs_int hrhs_int fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
  calc ∑ i, ‖v ω i‖ ^ 2
      ≤ ∑ i, (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hjensen ω i
    _ = (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ j, (∑ i, expectedColMatrix M S.pHat i j) * ‖S.Y k ω j‖ ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ j, (piHat S j * (piHat S j)⁻¹) * ‖S.Y k ω j‖ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcol_sum j, mul_inv_cancel₀ (piHat_pos S j).ne']
    _ ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ j, Matrix.maxVecEntry (piHat S) * ((piHat S j)⁻¹ * ‖S.Y k ω j‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (div_nonneg hpi_max.le hpi_min.le)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (Matrix.le_maxVecEntry (piHat S) j)
          (mul_nonneg (inv_nonneg.mpr (piHat_pos S j).le) (sq_nonneg _))
    _ = (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
          weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) := by
        rw [weightedRowNormSq_def, ← Finset.mul_sum]; ring

end MartingaleDecomp

end

end Papers.arxiv_2602_00791
