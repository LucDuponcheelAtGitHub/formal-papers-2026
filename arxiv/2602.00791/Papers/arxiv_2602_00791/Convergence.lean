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

public import Papers.arxiv_2602_00791.ConvergenceCoeffs

/-!
# Convergence Guarantees (`Theorem 4.10`) for `Spod-GT`

Non-convex Cesàro convergence rate (`Theorem 4.10`), asymptotic stationarity-gap `limsup` / `lim`
bounds, and exact zero-gap convergence under full participation (`p_i = 1, B_i = D_i`) for
`arXiv:2602.00791v1`.

## Main declarations

* `convergence_constantLR`: finite-iteration `O(1 / (k + 1))` Cesàro convergence bound
  (`Theorem 4.10`, `Eq. (17)`).
* `convergence_asymptotic_limsup_constantLR`, `convergence_asymptotic_tendsto_constantLR`:
  asymptotic `limsup` and limit stationarity-gap bounds (`Eq. (18)`).
* `convergence_fullParticipation_constantLR`: exact zero-gap convergence (`Section 4.4`, line 587)
  under full gradient participation `p_i = 1` and full-batch evaluation `B_i = D_i`.

## Source correspondence

Corresponds to `example_paper.tex` (`Theorem 4.10`, `Eqs. (17)–(18)`) and `appendix.tex`
(`Appendix H`, proof of `Theorem 4.10`).

## Formalization Notes

* Uses repaired `LossDescentConstraints` (`lossDescent_constraints_sharp`) and `ResolventBounds`
  (`finTwo_resolvent_bounds`). See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section Theorem410

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- `Theorem 4.10` (`example_paper.tex:559`, `Eq. (17)`): finite-iteration `O(1 / (k + 1))`
Cesàro gradient-norm convergence rate under constant learning rates and `Proposition 4.9`,
including explicit optimality, initial model consensus, and initial gradient-tracking consensus
error terms. -/
theorem convergence_constantLR (hbdd : BddBelow (Set.range (globalF P)))
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂)
    (hΓ₃ : 1 < Γ₃) (hconst : ∀ k i, S.η k i = S.η 0 i)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i)
    (hp : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        fun j ↦ phiHat S j * piHat S j) /
      (9 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i)
    (hB_sz : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i)
    (hpHat : ∀ i j, rHatSharpB G S (lossGamma1 S R_B Γ₂) Γ₃ ≤ S.pHat i j)
    (hη : ∀ i, S.η 0 i < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃) (k : ℕ) :
    ((k : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ ≤
      (globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) /
          (qSharp S R_B Γ₂ Γ₃ * maxEta S 0 * ((k : ℝ) + 1)) +
        convInitModelCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 0 / ((k : ℝ) + 1) +
        convInitGTCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 1 / ((k : ℝ) + 1) +
        asymptoticGap G S R_A R_B Γ₂ Γ₃ := by
  have _ := S.prob
  obtain ⟨hq_pos, _, hgk, hgr⟩ :=
    lossDescent_constraints_sharp G S R_A R_B hA hB hΓ₂ hΓ₃ hconst hhet hp hB_sz hpHat hη
  have hη_half : ∀ i, S.η 0 i < lrBoundSharp S R_A R_B / Real.sqrt 2 := fun i ↦
    (hη i).trans_le (min_le_left _ _)
  obtain ⟨hinit_res, hnoise_res⟩ := resolvent_init_and_noise_bounds G S R_A R_B hA hB hη_half
  have hspec : Matrix.perronRoot (psiMatSharp S R_A R_B 0) < 1 :=
    (spectralRadius_psiMatSharp_lt_one S R_A R_B hA hB 0 fun i ↦
      (hη_half i).trans_le (div_le_self (lrBoundSharp_pos S R_A R_B hA hB).le
        (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)))).2
  have hc_eq := constLR_scalars_eq G S R_A R_B hconst
  have hpsiMat_const : ∀ s, psiMatSharp S R_A R_B s = psiMatSharp S R_A R_B 0 := fun s ↦
    (hc_eq s).2.2.2.1
  have hprod_const : ∀ lo hi, matProdLeft (psiMatSharp S R_A R_B) lo hi =
      matProdLeft (fun _ ↦ psiMatSharp S R_A R_B 0) lo hi := fun lo hi ↦ by
    induction hi with
    | zero => rfl
    | succ hi ih =>
      by_cases h : hi + 1 ≤ lo
      · rw [matProdLeft_of_le _ h, matProdLeft_of_le _ h]
      · rw [matProdLeft_succ _ (by omega), matProdLeft_succ _ (by omega), hpsiMat_const hi, ih]
  set R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
  have hrange_le : ∀ j,
      (∑ s ∈ Finset.range (k + 1),
        psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s) j ≤
      (psi0VecSharp S R_B 0 ᵥ* R) j := fun j ↦ by
    have hcongr : ∑ s ∈ Finset.range (k + 1),
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s =
        ∑ s ∈ Finset.range (k + 1),
          psi0VecSharp S R_B 0 ᵥ* matProdLeft (fun _ ↦ psiMatSharp S R_A R_B 0) 0 s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [(hc_eq s).2.2.2.2.2.2.2.2.2.1, hprod_const]
    rw [hcongr]
    exact sum_range_vecMul_matProdLeft_le (psi0VecSharp_nonneg S R_B 0)
      (psiMatSharp_nonneg S R_A R_B hA hB 0) hspec (k + 1) j
  have hIcc_le : ∀ r j,
      (∑ s ∈ Finset.Icc (r + 1) k,
        psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) j ≤
      (psi0VecSharp S R_B 0 ᵥ* R) j := fun r j ↦ by
    have hcongr : ∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s =
        ∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B 0 ᵥ* matProdLeft (fun _ ↦ psiMatSharp S R_A R_B 0) (r + 1) s :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [(hc_eq s).2.2.2.2.2.2.2.2.2.1, hprod_const]
    rw [hcongr]
    exact sum_Icc_vecMul_matProdLeft_le (psi0VecSharp_nonneg S R_B 0)
      (psiMatSharp_nonneg S R_A R_B hA hB 0) hspec r k j
  have hinit_le :
      (∑ s ∈ Finset.range (k + 1),
        psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) 0 s) ⬝ᵥ consensusErrVec S 0 ≤
      (convInitModelSpNum S R_A + convInitModelLinNum S R_A R_B * maxEta S 0) *
        consensusErrVec S 0 0 +
        convInitGTNum S R_A R_B * maxEta S 0 * consensusErrVec S 0 1 :=
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hrange_le j) (consensusErrVec_nonneg S 0 j)).trans hinit_res
  have hnoise_pt : ∀ r ∈ Finset.range k,
      (∑ s ∈ Finset.Icc (r + 1) k,
        psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
          omegaVecSharp G S R_A R_B r ≤
      (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 := fun r _ ↦ by
    rw [(hc_eq r).2.2.2.2.2.2.2.1]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hIcc_le r j) (omegaVecSharp_nonneg G S R_A R_B hA hB 0 j)
  have hnoise_dot_nn : 0 ≤ (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 := by
    have hnn := finTwo_resolvent_bounds S R_A R_B hA hB hη_half |>.1
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (omegaVecSharp_nonneg G S R_A R_B hA hB 0 j)
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (psi0VecSharp_nonneg S R_B 0 i) (hnn i j)
  have hnoise_sum :
      (∑ r ∈ Finset.range k,
        (∑ s ∈ Finset.Icc (r + 1) k,
          psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
          omegaVecSharp G S R_A R_B r) +
      ∑ r ∈ Finset.range (k + 1), omega0Sharp G S r ≤
      ((k : ℝ) + 1) * ((convSqNum S R_A R_B * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
        maxEta S 0 ^ 2 + convConstNum S R_A R_B * (avgSigma0Sq S + 5 * avgDelta0Sq G S)) *
        maxEta S 0) := by
    have h1 : ∑ r ∈ Finset.range k,
          (∑ s ∈ Finset.Icc (r + 1) k,
            psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
            omegaVecSharp G S R_A R_B r ≤
        ((k : ℝ) + 1) * ((psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0) := by
      calc _ ≤ ∑ _ ∈ Finset.range k, (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 :=
            Finset.sum_le_sum hnoise_pt
        _ = (k : ℝ) * ((psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) * ((psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0) :=
            mul_le_mul_of_nonneg_right (by linarith) hnoise_dot_nn
    have h2 : ∑ r ∈ Finset.range (k + 1), omega0Sharp G S r =
        ((k : ℝ) + 1) * omega0Sharp G S 0 := by
      rw [Finset.sum_congr rfl fun r _ ↦ (hc_eq r).2.2.2.2.2.2.2.2.2.2.2.2.2, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc _ ≤ ((k : ℝ) + 1) *
          ((psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 + omega0Sharp G S 0) := by
          linarith only [h1, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hnoise_res (by positivity)
  have hgrad_lb : qSharp S R_B Γ₂ Γ₃ * maxEta S 0 *
        ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ ≤
      gamma0Sharp G S k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        ∑ r ∈ Finset.range k,
          (gamma0Sharp G S r -
            (∑ s ∈ Finset.Icc (r + 1) k,
              psi0VecSharp S R_B s ᵥ* matProdLeft (psiMatSharp S R_A R_B) (r + 1) s) ⬝ᵥ
              gammaVecSharp G S R_A R_B r) *
            ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ := by
    rw [Finset.sum_range_succ _ k, mul_add, add_comm]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hgk k) (integral_nonneg fun _ ↦ sq_nonneg _)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
        (hgr r k (Finset.mem_range.mp hr)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hF_lb : FStar P ≤ ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ := by
    have h1 := integral_mono (integrable_const (FStar P)) (globalF_xBar_integrable S (k + 1))
      (fun ω ↦ FStar_le P hbdd (xBar S (k + 1) ω))
    simpa [integral_const, probReal_univ] using h1
  have hexp := globalF_expanded S G R_A R_B hA hB k
  have hcomb : qSharp S R_B Γ₂ Γ₃ * maxEta S 0 *
        ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ ≤
      (globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) +
        (convInitModelSpNum S R_A + convInitModelLinNum S R_A R_B * maxEta S 0) *
          consensusErrVec S 0 0 +
        convInitGTNum S R_A R_B * maxEta S 0 * consensusErrVec S 0 1 +
        ((k : ℝ) + 1) * ((convSqNum S R_A R_B * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
          maxEta S 0 ^ 2 + convConstNum S R_A R_B * (avgSigma0Sq S + 5 * avgDelta0Sq G S)) *
          maxEta S 0) := by
    linarith only [hF_lb, hexp, hgrad_lb, hinit_le, hnoise_sum]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden_pos : 0 < qSharp S R_B Γ₂ Γ₃ * maxEta S 0 * ((k : ℝ) + 1) := mul_pos hq_pos hk_pos
  have hq_ne : qSharp S R_B Γ₂ Γ₃ ≠ 0 := (qSharp_pos S R_B hB hΓ₂ hΓ₃).ne'
  have hme_ne : maxEta S 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq_pos; exact lt_irrefl _ hq_pos
  calc ((k : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ
      = (qSharp S R_B Γ₂ Γ₃ * maxEta S 0 *
          ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) /
          (qSharp S R_B Γ₂ Γ₃ * maxEta S 0 * ((k : ℝ) + 1)) := by
        field_simp [hq_ne, hme_ne, hk_pos.ne']
    _ ≤ ((globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) +
          (convInitModelSpNum S R_A + convInitModelLinNum S R_A R_B * maxEta S 0) *
            consensusErrVec S 0 0 +
          convInitGTNum S R_A R_B * maxEta S 0 * consensusErrVec S 0 1 +
          ((k : ℝ) + 1) * ((convSqNum S R_A R_B * (avgSigma0Sq S + 3 * avgDelta0Sq G S) *
            maxEta S 0 ^ 2 + convConstNum S R_A R_B * (avgSigma0Sq S + 5 * avgDelta0Sq G S)) *
            maxEta S 0)) / (qSharp S R_B Γ₂ Γ₃ * maxEta S 0 * ((k : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hcomb hden_pos.le
    _ = (globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) /
            (qSharp S R_B Γ₂ Γ₃ * maxEta S 0 * ((k : ℝ) + 1)) +
          convInitModelCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 0 / ((k : ℝ) + 1) +
          convInitGTCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 1 / ((k : ℝ) + 1) +
          asymptoticGap G S R_A R_B Γ₂ Γ₃ := by
        rw [asymptoticGap_def, convInitModelCoeff_def, convInitGTCoeff_def, convSqCoeff_def,
          convConstCoeff_def]
        field_simp [hq_ne, hme_ne, hk_pos.ne']; ring

/-- Asymptotic `limsup` stationarity-gap bound (`Eq. (18)`) for `Theorem 4.10`. -/
theorem convergence_asymptotic_limsup_constantLR (hbdd : BddBelow (Set.range (globalF P)))
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂)
    (hΓ₃ : 1 < Γ₃) (hconst : ∀ k i, S.η k i = S.η 0 i)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i)
    (hp : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        fun j ↦ phiHat S j * piHat S j) /
      (9 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i)
    (hB_sz : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i)
    (hpHat : ∀ i j, rHatSharpB G S (lossGamma1 S R_B Γ₂) Γ₃ ≤ S.pHat i j)
    (hη : ∀ i, S.η 0 i < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃) :
    let avg : ℕ → ℝ := fun k ↦
      ((k : ℝ) + 1)⁻¹ * ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ
    Filter.IsBoundedUnder (· ≤ ·) atTop avg ∧
      Filter.limsup avg atTop ≤ asymptoticGap G S R_A R_B Γ₂ Γ₃ := by
  intro avg
  obtain ⟨hq_pos, _, _, _⟩ :=
    lossDescent_constraints_sharp G S R_A R_B hA hB hΓ₂ hΓ₃ hconst hhet hp hB_sz hpHat hη
  have hq_ne : qSharp S R_B Γ₂ Γ₃ ≠ 0 := (qSharp_pos S R_B hB hΓ₂ hΓ₃).ne'
  have hme_ne : maxEta S 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq_pos; exact lt_irrefl _ hq_pos
  set A : ℝ := (globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) /
      (qSharp S R_B Γ₂ Γ₃ * maxEta S 0) +
    convInitModelCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 0 +
    convInitGTCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 1
  set B : ℝ := asymptoticGap G S R_A R_B Γ₂ Γ₃
  have hle : ∀ k : ℕ, avg k ≤ A / ((k : ℝ) + 1) + B := fun k ↦ by
    have hconv :=
      convergence_constantLR G S R_A R_B hbdd hA hB hΓ₂ hΓ₃ hconst hhet hp hB_sz hpHat hη k
    refine hconv.trans_eq ?_
    dsimp only [A, B]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq_ne, hme_ne, hk_ne]
  have hnonneg : ∀ k : ℕ, 0 ≤ avg k := fun k ↦
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have htend : Tendsto (fun k : ℕ ↦ A / ((k : ℝ) + 1) + B) atTop (𝓝 B) := by
    have h0 : Tendsto (fun k : ℕ ↦ A / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop avg := by
    refine ⟨|A| + B, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ ?_)⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : A / ((k : ℝ) + 1) ≤ |A| := by
      calc A / ((k : ℝ) + 1) ≤ |A| / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| / 1 := div_le_div_of_nonneg_left (abs_nonneg A) zero_lt_one hk1
        _ = |A| := div_one _
    exact (hle k).trans (add_le_add hdiv le_rfl)
  have hlim_le : Filter.limsup avg atTop ≤ B := by
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop avg :=
      Filter.isCoboundedUnder_le_of_le atTop hnonneg
    have hlim_rhs : Filter.limsup (fun k : ℕ ↦ A / ((k : ℝ) + 1) + B) atTop = B :=
      htend.limsup_eq
    exact (Filter.limsup_le_limsup (Eventually.of_forall hle) hcob
      htend.isBoundedUnder_le).trans_eq hlim_rhs
  exact ⟨hbdd_le, hlim_le⟩

/-- Convergent-limit corollary of `Theorem 4.10`. -/
theorem convergence_asymptotic_tendsto_constantLR (hbdd : BddBelow (Set.range (globalF P)))
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂)
    (hΓ₃ : 1 < Γ₃) (hconst : ∀ k i, S.η k i = S.η 0 i)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i)
    (hp : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩
        fun j ↦ phiHat S j * piHat S j) /
      (9 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i)
    (hB_sz : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i)
    (hpHat : ∀ i j, rHatSharpB G S (lossGamma1 S R_B Γ₂) Γ₃ ≤ S.pHat i j)
    (hη : ∀ i, S.η 0 i < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃) {L : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ *
      ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) atTop (𝓝 L)) :
    L ≤ asymptoticGap G S R_A R_B Γ₂ Γ₃ := by
  have hres :=
    convergence_asymptotic_limsup_constantLR G S R_A R_B hbdd hA hB hΓ₂ hΓ₃ hconst hhet hp hB_sz
      hpHat hη
  rw [← hlim.limsup_eq]
  exact hres.2

/-- Exact zero-gap convergence (`Section 4.4`, line 587) under full gradient participation
`p_i = 1` and full-batch evaluation `B_i = D_i`. -/
theorem convergence_fullParticipation_constantLR (hbdd : BddBelow (Set.range (globalF P)))
    (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂)
    (hΓ₃ : 1 < Γ₃) (hconst : ∀ k i, S.η k i = S.η 0 i)
    (hhet : ∀ i, 1 / Γ₃ ≤ avgFin (S.η 0) / S.η 0 i)
    (hp_full : ∀ i, S.p i = 1) (hB_full : ∀ i, S.B i = S.D i)
    (hpHat : ∀ i j, rHatSharpB G S (lossGamma1 S R_B Γ₂) Γ₃ ≤ S.pHat i j)
    (hη : ∀ i, S.η 0 i < lrBoundLossSharp G S R_A R_B Γ₂ Γ₃) :
    asymptoticGap G S R_A R_B Γ₂ Γ₃ = 0 ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ *
        ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have _ := S.prob
  have hs0 : avgSigma0Sq S = 0 := by
    rw [avgSigma0Sq_def, avgFin_def]
    convert mul_zero (m : ℝ)⁻¹
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hB_full i, div_self (Nat.cast_pos.mpr (S.D_pos i)).ne', sub_self, mul_zero]
  have hd0 : avgDelta0Sq G S = 0 := by
    rw [avgDelta0Sq_def, avgFin_def]
    convert mul_zero (m : ℝ)⁻¹
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hp_full i, sub_self, zero_mul]
  have hgap : asymptoticGap G S R_A R_B Γ₂ Γ₃ = 0 := by
    rw [asymptoticGap_def, hs0, hd0]; ring
  have hp_cond : ∀ i, 1 - (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (9 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * G.δ₁ i ^ 2) ≤ S.p i := fun i ↦ by
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    have hΓ₁ := one_lt_lossGamma1 S R_B hB hΓ₂
    have hw := Matrix.minVecEntry_pos_of_pos fun j ↦ mul_pos (phiHat_pos S j) (piHat_pos S j)
    have hpm := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
    have hδ := G.δ₁_pos i
    have hnn : 0 ≤ (m : ℝ) * (Matrix.minVecEntry fun j ↦ phiHat S j * piHat S j) /
        (9 * lossGamma1 S R_B Γ₂ * Γ₃ * Matrix.maxVecEntry (phiHat S) * G.δ₁ i ^ 2) := by
      positivity
    rw [hp_full i]; linarith
  have hB_cond : ∀ i, (S.D i : ℝ) / (1 + (m : ℝ) * (@Matrix.minVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ fun j ↦ phiHat S j * piHat S j) /
      (6 * lossGamma1 S R_B Γ₂ * Γ₃ * (@Matrix.maxVecEntry (Fin m) _
        ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S)) * S.σ₁ i ^ 2) * S.D i) ≤ S.B i := fun i ↦ by
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    have hΓ₁ := one_lt_lossGamma1 S R_B hB hΓ₂
    have hw := Matrix.minVecEntry_pos_of_pos fun j ↦ mul_pos (phiHat_pos S j) (piHat_pos S j)
    have hpm := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
    have hσ := S.σ₁_pos i
    have hc_nn : 0 ≤ (m : ℝ) * (Matrix.minVecEntry fun j ↦ phiHat S j * piHat S j) /
        (6 * lossGamma1 S R_B Γ₂ * Γ₃ * Matrix.maxVecEntry (phiHat S) * S.σ₁ i ^ 2) * S.D i := by
      positivity
    rw [hB_full i]
    exact div_le_self (Nat.cast_nonneg _) (by linarith)
  obtain ⟨hq_pos, _, _, _⟩ :=
    lossDescent_constraints_sharp G S R_A R_B hA hB hΓ₂ hΓ₃ hconst hhet hp_cond hB_cond hpHat hη
  have hq_ne : qSharp S R_B Γ₂ Γ₃ ≠ 0 := (qSharp_pos S R_B hB hΓ₂ hΓ₃).ne'
  have hme_ne : maxEta S 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq_pos; exact lt_irrefl _ hq_pos
  set A : ℝ := (globalF P (weightedAvg (phiHat S) S.x₀) - FStar P) /
      (qSharp S R_B Γ₂ Γ₃ * maxEta S 0) +
    convInitModelCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 0 +
    convInitGTCoeff S R_A R_B Γ₂ Γ₃ * consensusErrVec S 0 1
  have hle : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ *
        ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ ≤
      A / ((k : ℝ) + 1) := fun k ↦ by
    have hc := convergence_constantLR G S R_A R_B hbdd hA hB hΓ₂ hΓ₃ hconst hhet hp_cond hB_cond
      hpHat hη k
    rw [hgap, add_zero] at hc
    refine hc.trans_eq ?_
    dsimp only [A]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq_ne, hme_ne, hk_ne]
  have hnonneg : ∀ k : ℕ, 0 ≤ ((k : ℝ) + 1)⁻¹ *
      ∑ r ∈ Finset.range (k + 1), ∫ ω, ‖globalGrad P (xBar S r ω)‖ ^ 2 ∂μ := fun k ↦
    mul_nonneg (inv_nonneg.mpr (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have htend : Tendsto (fun k : ℕ ↦ A / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨hgap, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hnonneg hle⟩

end Theorem410

end

end Papers.arxiv_2602_00791
