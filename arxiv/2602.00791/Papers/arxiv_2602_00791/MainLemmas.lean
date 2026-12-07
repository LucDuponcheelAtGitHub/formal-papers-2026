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

public import Papers.arxiv_2602_00791.GradConsensusBounds
public import Papers.arxiv_2602_00791.ModelStepBounds
public import Papers.arxiv_2602_00791.TrackingBounds

/-!
# One-Step Model and Tracking Consensus Lemmas (`Lemmas C.1–C.2`) for `Spod-GT`

Formalization of `Lemma C.1` (`lemma:xdispersion`) and repaired `Lemma C.2` (`lemma:ydispersion`)
of `arXiv:2602.00791v1`.

## Main declarations

* `modelConsensus_step`: `Lemma C.1` (`ψ₁₁`, `ψ₁₂`, `γ₁`, `ω₁`), bounding
  `E[‖X^(k+1) - 1 x̄_{φ̂}^(k+1)‖_{φ̂}²]`.
* `mul_kappa5Sharp_le_kappa4Sharp`: coefficient inequality `m κ₅' ≤ κ₄'`.
* `trackingConsensus_step`: repaired `Lemma C.2` (`ψ₂₁'`, `ψ₂₂'`, `γ₂'`, `ω₂'`), bounding
  `E[‖Λ_{π̂}⁻¹ Y^(k+1) - m 1 ȳ^(k+1)‖_{π̂}²]`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemmas C.1–C.2`).

## Formalization Notes

* `trackingConsensus_step` incorporates `min(π̂_i)⁻¹` in `κ₇'`, `c_{B0}`, and repaired `Lemma
  B.5(iii)` (`κ₄'`, `κ₅'`, `4 m`) in place of the literal `appendix.tex` `Eq. (35)` constants.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section YoungHelpers

private lemma young_norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) {ε : ℝ}
    (hε : 0 < ε) :
    ‖u + v‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans_eq (by ring)
  have hcross : 2 * ‖u‖ * ‖v‖ ≤ ε * ‖u‖ ^ 2 + ε⁻¹ * ‖v‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hε
    have hsq : 0 ≤ (ε * ‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    calc ε * (2 * ‖u‖ * ‖v‖) = 2 * (ε * ‖u‖) * ‖v‖ := by ring
      _ ≤ (ε * ‖u‖) ^ 2 + ‖v‖ ^ 2 := by linarith
      _ = ε * (ε * ‖u‖ ^ 2 + ε⁻¹ * ‖v‖ ^ 2) := by field_simp [hε.ne']
  linarith

private lemma young_weightedRowNormSq_add_le {m n : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v : Fin m → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    weightedRowNormSq w (fun i ↦ u i + v i) ≤
      (1 + ε) * weightedRowNormSq w u + (1 + ε⁻¹) * weightedRowNormSq w v := by
  simp_rw [weightedRowNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc w i * ‖u i + v i‖ ^ 2 ≤ w i * ((1 + ε) * ‖u i‖ ^ 2 + (1 + ε⁻¹) * ‖v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (young_norm_add_sq_le (u i) (v i) hε) (hw i)
    _ = (1 + ε) * (w i * ‖u i‖ ^ 2) + (1 + ε⁻¹) * (w i * ‖v i‖ ^ 2) := by ring

private lemma young_weightedRowNormSq_sub_le {m n : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u v : Fin m → EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    weightedRowNormSq w (fun i ↦ u i - v i) ≤
      (1 + ε) * weightedRowNormSq w u + (1 + ε⁻¹) * weightedRowNormSq w v := by
  have h := young_weightedRowNormSq_add_le hw u (fun i ↦ -v i) hε
  simpa only [weightedRowNormSq_def, sub_eq_add_neg, norm_neg] using h

private lemma integral_weightedRowNormSq_sub_le_of_lhs_nonpos {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {u v : Ω → Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : Integrable (fun ω ↦ weightedRowNormSq w (u ω)) μ)
    (hv : Integrable (fun ω ↦ weightedRowNormSq w (v ω)) μ)
    (huv : Integrable (fun ω ↦ weightedRowNormSq w (fun i ↦ u ω i - v ω i)) μ)
    (hu0 : ∫ ω, weightedRowNormSq w (u ω) ∂μ ≤ 0) :
    ∫ ω, weightedRowNormSq w (fun i ↦ u ω i - v ω i) ∂μ ≤
      ∫ ω, weightedRowNormSq w (v ω) ∂μ := by
  have hv_nn : 0 ≤ ∫ ω, weightedRowNormSq w (v ω) ∂μ :=
    integral_nonneg fun ω ↦ weightedRowNormSq_nonneg hw _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / (∫ ω, weightedRowNormSq w (v ω) ∂μ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hy : ∫ ω, weightedRowNormSq w (fun i ↦ u ω i - v ω i) ∂μ ≤
      (1 + δ⁻¹) * ∫ ω, weightedRowNormSq w (u ω) ∂μ +
        (1 + δ) * ∫ ω, weightedRowNormSq w (v ω) ∂μ := by
    calc ∫ ω, weightedRowNormSq w (fun i ↦ u ω i - v ω i) ∂μ
        ≤ ∫ ω, (1 + δ⁻¹) * weightedRowNormSq w (u ω) +
            (1 + δ) * weightedRowNormSq w (v ω) ∂μ := by
          refine integral_mono huv ((hu.const_mul _).add (hv.const_mul _)) fun ω ↦ ?_
          calc weightedRowNormSq w (fun i ↦ u ω i - v ω i)
              ≤ (1 + δ⁻¹) * weightedRowNormSq w (u ω) +
                  (1 + (δ⁻¹)⁻¹) * weightedRowNormSq w (v ω) :=
                young_weightedRowNormSq_sub_le hw (u ω) (v ω) (inv_pos.mpr hδ)
            _ = _ := by rw [inv_inv]
      _ = _ := by
          rw [integral_add (f := fun ω ↦ (1 + δ⁻¹) * weightedRowNormSq w (u ω))
              (g := fun ω ↦ (1 + δ) * weightedRowNormSq w (v ω))
              (hu.const_mul _) (hv.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : (1 + δ⁻¹) * ∫ ω, weightedRowNormSq w (u ω) ∂μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hu0
  have h2 : δ * ∫ ω, weightedRowNormSq w (v ω) ∂μ ≤ ε := by
    calc δ * ∫ ω, weightedRowNormSq w (v ω) ∂μ
        = ε * ((∫ ω, weightedRowNormSq w (v ω) ∂μ) /
            (∫ ω, weightedRowNormSq w (v ω) ∂μ + 1)) := by simp only [δ]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith

private lemma integral_weightedRowNormSq_add_le_of_lhs_nonpos {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i)
    {u v : Ω → Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : Integrable (fun ω ↦ weightedRowNormSq w (u ω)) μ)
    (hv : Integrable (fun ω ↦ weightedRowNormSq w (v ω)) μ)
    (huv : Integrable (fun ω ↦ weightedRowNormSq w (fun i ↦ u ω i + v ω i)) μ)
    (hu0 : ∫ ω, weightedRowNormSq w (u ω) ∂μ ≤ 0) :
    ∫ ω, weightedRowNormSq w (fun i ↦ u ω i + v ω i) ∂μ ≤
      ∫ ω, weightedRowNormSq w (v ω) ∂μ := by
  have hv' : Integrable (fun ω ↦ weightedRowNormSq w (fun i ↦ -v ω i)) μ := by
    simpa only [weightedRowNormSq_def, norm_neg] using hv
  have huv' : Integrable (fun ω ↦ weightedRowNormSq w (fun i ↦ u ω i - -v ω i)) μ := by
    simpa only [sub_neg_eq_add] using huv
  have h := integral_weightedRowNormSq_sub_le_of_lhs_nonpos hw hu hv' huv' hu0
  simpa only [sub_neg_eq_add, weightedRowNormSq_def, norm_neg] using h

end YoungHelpers

section MainLemmas

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

private lemma xNext_sub_xBarCurr_bound (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (hA : rhoTildeA S R_A < 1) (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) ∂μ ≤
      psi11 S R_A k *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi12 S R_A k *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        gamma1 G S R_A k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        omega1 G S R_A k := by
  have _ := S.prob
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  let a : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    (∑ j, sporadicRowMatrix M (S.vHat k ω) i j • S.X k ω j) - xBar S k ω
  let w : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    S.η k i • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j
  have ha_mem : ∀ i, MemLp (fun ω ↦ a ω i) 2 μ := fun i ↦
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicRowMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicRowMatrix_abs_le_one S k ω i j) (X_memLp S k j)).sub (xBar_memLp S k)
  have hw_mem : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ := fun i ↦
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul (S.η k i)
  have ha_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S) (a ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((ha_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hw_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S) (w ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((hw_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have haw_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
      (fun i ↦ a ω i - w ω i)) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((ha_mem i).sub (hw_mem i)).integrable_norm_pow two_ne_zero).const_mul _
  have hrew : ∀ ω i, S.X (k + 1) ω i - xBar S k ω = a ω i - w ω i := fun ω i ↦ by
    simp only [a, w, S.X_step]; abel
  have hphi_nn : ∀ i, 0 ≤ phiHat S i := fun i ↦ (phiHat_pos S i).le
  have hrow_c := sporadicRow_X_contraction S R_A k
  have hA_nn : 0 ≤ rhoHatA S R_A + rho0A S :=
    add_nonneg (rhoHatA_mem_Ico S R_A).1 (rho0A_nonneg S)
  have hX_nn : 0 ≤ ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ :=
    integral_nonneg fun ω ↦ weightedRowNormSq_nonneg hphi_nn _
  have hy_step1 : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) ∂μ ≤
      ((1 + rhoTildeA S R_A) / 2) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
    simp_rw [hrew]
    have hsplit : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ a ω i - w ω i) ∂μ ≤
        ((1 + rhoTildeA S R_A) / 2) *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          kappa6 S R_A * ∫ ω, weightedRowNormSq (phiHat S) (w ω) ∂μ := by
      rcases eq_or_lt_of_le hA_nn with hzero | hpos
      · have hrA0 : rhoHatA S R_A = 0 := by linarith [(rhoHatA_mem_Ico S R_A).1, rho0A_nonneg S]
        have hr0A0 : rho0A S = 0 := by linarith [(rhoHatA_mem_Ico S R_A).1, rho0A_nonneg S]
        have hrt0 : rhoTildeA S R_A = 0 := by rw [rhoTildeA_def, hrA0, hr0A0]; ring
        have hk6 : kappa6 S R_A = 1 := by rw [kappa6_def, hrA0, hrt0]; norm_num
        have ha0 : ∫ ω, weightedRowNormSq (phiHat S) (a ω) ∂μ ≤ 0 := by
          simpa [a, ← hzero] using hrow_c
        have hle := integral_weightedRowNormSq_sub_le_of_lhs_nonpos hphi_nn ha_int hw_int haw_int
          ha0
        rw [hrt0, hk6, one_mul]
        linarith
      · set ε : ℝ := (1 - rhoTildeA S R_A) / (2 * (rhoHatA S R_A + rho0A S))
        have hε : 0 < ε := div_pos (sub_pos.mpr hA) (mul_pos zero_lt_two hpos)
        have hmono : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ a ω i - w ω i) ∂μ ≤
            (1 + ε) * ∫ ω, weightedRowNormSq (phiHat S) (a ω) ∂μ +
              (1 + ε⁻¹) * ∫ ω, weightedRowNormSq (phiHat S) (w ω) ∂μ := by
          calc ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ a ω i - w ω i) ∂μ
              ≤ ∫ ω, (1 + ε) * weightedRowNormSq (phiHat S) (a ω) +
                  (1 + ε⁻¹) * weightedRowNormSq (phiHat S) (w ω) ∂μ :=
                integral_mono haw_int ((ha_int.const_mul _).add (hw_int.const_mul _)) fun ω ↦
                  young_weightedRowNormSq_sub_le hphi_nn (a ω) (w ω) hε
            _ = _ := by
                rw [integral_add (f := fun ω ↦ (1 + ε) * weightedRowNormSq (phiHat S) (a ω))
                    (g := fun ω ↦ (1 + ε⁻¹) * weightedRowNormSq (phiHat S) (w ω))
                    (ha_int.const_mul _) (hw_int.const_mul _),
                  integral_const_mul, integral_const_mul]
        have hcoeff1 : (1 + ε) * (rhoHatA S R_A + rho0A S) ≤ (1 + rhoTildeA S R_A) / 2 := by
          have hr0 : 0 ≤ rho0A S := rho0A_nonneg S
          calc (1 + ε) * (rhoHatA S R_A + rho0A S)
              = (rhoHatA S R_A + rho0A S) + (1 - rhoTildeA S R_A) / 2 := by
                simp only [ε]; field_simp [hpos.ne']
            _ ≤ rhoTildeA S R_A + (1 - rhoTildeA S R_A) / 2 := by rw [rhoTildeA_def]; linarith
            _ = (1 + rhoTildeA S R_A) / 2 := by ring
        have hcoeff2 : 1 + ε⁻¹ ≤ kappa6 S R_A := by
          rw [kappa6_def, show ε⁻¹ = 2 * (rhoHatA S R_A + rho0A S) / (1 - rhoTildeA S R_A) by
            simp only [ε]; rw [inv_div]]
          have hsub : 1 - (rhoHatA S R_A + 2 * rho0A S) ≠ 0 := by
            rw [← rhoTildeA_def]; exact (sub_pos.mpr hA).ne'
          have h1eq : 1 + 2 * (rhoHatA S R_A + rho0A S) / (1 - rhoTildeA S R_A) =
              (1 + rhoHatA S R_A) / (1 - rhoTildeA S R_A) := by
            rw [rhoTildeA_def]; field_simp [hsub]; ring
          exact h1eq.le
        have hm1 := mul_le_mul_of_nonneg_left hrow_c (by positivity : 0 ≤ 1 + ε)
        have hbound1 : (1 + ε) * ∫ ω, weightedRowNormSq (phiHat S) (a ω) ∂μ ≤
            ((1 + rhoTildeA S R_A) / 2) *
              ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
          calc (1 + ε) * ∫ ω, weightedRowNormSq (phiHat S) (a ω) ∂μ
              ≤ (1 + ε) * ((rhoHatA S R_A + rho0A S) *
                  ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ) := hm1
            _ = (1 + ε) * (rhoHatA S R_A + rho0A S) *
                  ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by ring
            _ ≤ ((1 + rhoTildeA S R_A) / 2) *
                  ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ :=
                mul_le_mul_of_nonneg_right hcoeff1 hX_nn
        have hw_nn : 0 ≤ ∫ ω, weightedRowNormSq (phiHat S) (w ω) ∂μ :=
          integral_nonneg fun ω ↦ weightedRowNormSq_nonneg hphi_nn _
        linarith [mul_le_mul_of_nonneg_right hcoeff2 hw_nn]
    have hw_eta := descentEffect_etaBy_phiNormSq S k
    have hk6_nn : 0 ≤ kappa6 S R_A := (kappa6_pos S R_A hA).le
    have hw_mul : kappa6 S R_A * ∫ ω, weightedRowNormSq (phiHat S) (w ω) ∂μ ≤
        kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hw_eta hk6_nn
    linarith
  have hy_pi := descentEffect_yPiInv_integral S k
  have hy_bar := descentEffect_yBar S G k
  have hk_nn : 0 ≤ kappa6 S R_A * kappa3 S * maxEta S k ^ 2 := by
    have hk6 := (kappa6_pos S R_A hA).le
    have hk3 := (kappa3_pos S).le
    positivity
  have h12 : kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
        ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ ≤
      (m : ℝ) * kappa1 S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi12 S R_A k * ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        gamma1 G S R_A k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        omega1 G S R_A k := by
    rw [psi12_def, gamma1_def, omega1_def]
    calc kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ
        ≤ kappa6 S R_A * kappa3 S * maxEta S k ^ 2 *
            (∫ ω, weightedRowNormSq (piHat S)
                (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
              (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
                kappa1 S / m *
                  ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
                kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ)) := by
          refine mul_le_mul_of_nonneg_left (hy_pi.trans ?_) hk_nn
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy_bar (sq_nonneg _))
      _ = _ := by
          field_simp [hm_ne]
          ring
  rw [psi11_def, add_mul]
  linarith [hy_step1, h12]

/-- `Lemma C.1` (`lemma:xdispersion`): one-step expected model consensus bound in terms of
`ψ₁₁^(k)`, `ψ₁₂^(k)`, `γ₁^(k)`, and `ω₁^(k)`. -/
theorem modelConsensus_step (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (hA : rhoTildeA S R_A < 1) (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ ≤
      psi11 S R_A k *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi12 S R_A k *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        gamma1 G S R_A k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        omega1 G S R_A k := by
  have _ := S.prob
  have h_lhs_int : Integrable (fun ω ↦
      weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((X_memLp S (k + 1) i).sub (xBar_memLp S (k + 1))).integrable_norm_pow
        two_ne_zero).const_mul _
  have h_rhs_int : Integrable (fun ω ↦
      weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((X_memLp S (k + 1) i).sub (xBar_memLp S k)).integrable_norm_pow
        two_ne_zero).const_mul _
  have h_pt : ∀ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ≤
      weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) := fun ω ↦ by
    let z : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ S.X (k + 1) ω i - xBar S k ω
    have hz_avg : weightedAvg (phiHat S) z = xBar S (k + 1) ω - xBar S k ω := by
      simp only [weightedAvg_def, z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        phiHat_sum S, one_smul, xBar_def]
    have hdiff : ∀ i, S.X (k + 1) ω i - xBar S (k + 1) ω = z i - weightedAvg (phiHat S) z :=
      fun i ↦ by rw [hz_avg]; simp only [z]; abel
    simp_rw [hdiff]
    exact weightedRowNormSq_sub_weightedAvg_le (phiHat_sum S) z
  calc ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ
      ≤ ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) ∂μ :=
        integral_mono h_lhs_int h_rhs_int h_pt
    _ ≤ _ := xNext_sub_xBarCurr_bound S G R_A hA k

/-- Client-weighted summation inequality `m κ₅' ≤ κ₄'`. -/
lemma mul_kappa5Sharp_le_kappa4Sharp : (m : ℝ) * kappa5Sharp S ≤ kappa4Sharp S := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  rw [kappa5Sharp_def, avgFin_def, avgFin_def, kappa4Sharp_def]
  have hrew : (m : ℝ) * (4 * ((m : ℝ)⁻¹ * ∑ i, S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ *
        (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2 +
      10 * ((m : ℝ)⁻¹ * ∑ i, S.p i * P.L i ^ 2)) =
      ∑ i, phiHat S i * (2 * ((S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2))) := by
    rw [mul_add,
      show (m : ℝ) * (4 * ((m : ℝ)⁻¹ * ∑ i, S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ *
            (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2) =
          (4 * globalLip P ^ 2) * ((m : ℝ) * ((m : ℝ)⁻¹ * ∑ i, S.p i * S.σ₁ i ^ 2 *
            (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i))) by ring,
      show (m : ℝ) * (10 * ((m : ℝ)⁻¹ * ∑ i, S.p i * P.L i ^ 2)) =
          10 * ((m : ℝ) * ((m : ℝ)⁻¹ * ∑ i, S.p i * P.L i ^ 2)) by ring,
      mul_inv_cancel_left₀ hm_ne, mul_inv_cancel_left₀ hm_ne,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hBi : (S.B i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (S.B_pos i)).ne'
    have hDi : (S.D i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (S.D_pos i)).ne'
    field_simp [(phiHat_pos S i).ne', hBi, hDi]
    ring
  rw [hrew]
  calc ∑ i, phiHat S i * (2 * ((S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2)))
      ≤ ∑ i, phiHat S i * (2 * kappa4 S) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_kappa4 S i) zero_le_two) (phiHat_pos S i).le
    _ = (∑ i, phiHat S i) * (2 * kappa4 S) := (Finset.sum_mul _ _ _).symm
    _ = 2 * kappa4 S := by rw [phiHat_sum S, one_mul]

/-- Repaired `Lemma C.2` (`lemma:ydispersion`): one-step expected gradient tracking consensus
bound in terms of `ψ₂₁'^(k)`, `ψ₂₂'^(k)`, `γ₂'^(k)`, and `ω₂'^(k)`. -/
theorem trackingConsensus_step (G : GradDiversity P) (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (k : ℕ) :
    ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y (k + 1) ω i - (m : ℝ) • yBar S (k + 1) ω) ∂μ ≤
      psi21Sharp S R_A R_B k *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi22Sharp S R_A R_B k *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        gamma2Sharp G S R_A R_B k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        omega2Sharp G S R_A R_B k := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  let u : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) - (m : ℝ) • yBar S k ω
  let dg : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i
  let zg : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    (piHat S i)⁻¹ • dg ω i - (m : ℝ) • meanVec (dg ω)
  have hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ := fun i ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul
      (piHat S i)⁻¹).sub ((yBar_memLp S k).const_smul (m : ℝ))
  have hdg_mem : ∀ i, MemLp (fun ω ↦ dg ω i) 2 μ := fun i ↦
    (v_memLp_smul S (k + 1) i (S.g_memLp (k + 1) i)).sub (v_memLp_smul S k i (S.g_memLp k i))
  have hdbar_mem : MemLp (fun ω ↦ meanVec (dg ω)) 2 μ := by
    simp_rw [meanVec_def]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hdg_mem i).const_smul (m : ℝ)⁻¹
  have hzg_mem : ∀ i, MemLp (fun ω ↦ zg ω i) 2 μ := fun i ↦
    ((hdg_mem i).const_smul (piHat S i)⁻¹).sub (hdbar_mem.const_smul (m : ℝ))
  have hu_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S) (u ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((hu_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hzg_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S) (zg ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((hzg_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hsum_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S)
      (fun i ↦ u ω i + zg ω i)) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((hu_mem i).add (hzg_mem i)).integrable_norm_pow two_ne_zero).const_mul _
  have hrew : ∀ ω i, (piHat S i)⁻¹ • S.Y (k + 1) ω i - (m : ℝ) • yBar S (k + 1) ω =
      u ω i + zg ω i := fun ω i ↦ by
    have hy_step : yBar S (k + 1) ω - yBar S k ω = meanVec (dg ω) := by
      rw [yBar_eq_gBarV S (k + 1), yBar_eq_gBarV S k, gBarV_def, gBarV_def, meanVec_def,
        ← smul_sub, ← Finset.sum_sub_distrib]
    have hy1 : yBar S (k + 1) ω = yBar S k ω + meanVec (dg ω) := eq_add_of_sub_eq' hy_step
    simp only [u, zg, dg, S.Y_step, hy1, smul_add, smul_sub]
    abel
  have hpi_nn : ∀ i, 0 ≤ piHat S i := fun i ↦ (piHat_pos S i).le
  have hzg_pt : ∀ ω, weightedRowNormSq (piHat S) (zg ω) ≤
      ((Matrix.minVecEntry (piHat S))⁻¹ + m) * rowNormSq (dg ω) := fun ω ↦ by
    have h1 := weightedRowNormSq_piInv_sub_mean_eq S (dg ω)
    have h2 := weightedRowNormSq_piInv_le_minPiInv S (dg ω)
    have hdg_nn : 0 ≤ rowNormSq (dg ω) := rowNormSq_nonneg _
    have hm_nn : 0 ≤ (m : ℝ) * rowNormSq (dg ω) := mul_nonneg (Nat.cast_nonneg m) hdg_nn
    have hmean_nn : 0 ≤ (m : ℝ) ^ 2 * ‖meanVec (dg ω)‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    change weightedRowNormSq (piHat S) (zg ω) = _ at h1
    linarith
  have hdg_int : Integrable (fun ω ↦ rowNormSq (dg ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ (hdg_mem i).integrable_norm_pow two_ne_zero
  have hzg_le_dg : ∫ ω, weightedRowNormSq (piHat S) (zg ω) ∂μ ≤
      ((Matrix.minVecEntry (piHat S))⁻¹ + m) * ∫ ω, rowNormSq (dg ω) ∂μ := by
    calc ∫ ω, weightedRowNormSq (piHat S) (zg ω) ∂μ
        ≤ ∫ ω, ((Matrix.minVecEntry (piHat S))⁻¹ + m) * rowNormSq (dg ω) ∂μ :=
          integral_mono hzg_int (hdg_int.const_mul _) hzg_pt
      _ = ((Matrix.minVecEntry (piHat S))⁻¹ + m) * ∫ ω, rowNormSq (dg ω) ∂μ :=
          integral_const_mul _ _
  have hcol := sporadicCol_Y_contraction S R_B k
  have hrt_nn : 0 ≤ rhoTildeB S R_B := rhoTildeB_nonneg S R_B
  have hY_nn : 0 ≤ ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ :=
    integral_nonneg fun ω ↦ weightedRowNormSq_nonneg hpi_nn _
  have hybar_nn : 0 ≤ ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have hstep1 : ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y (k + 1) ω i - (m : ℝ) • yBar S (k + 1) ω) ∂μ ≤
      ((1 + rhoTildeB S R_B) / 2) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        cB0 S R_B * (m : ℝ) ^ 2 * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ +
        kappa7Sharp S R_B * ∫ ω, rowNormSq (dg ω) ∂μ := by
    simp_rw [hrew]
    rcases eq_or_lt_of_le hrt_nn with hzero | hpos
    · have hrB0 : rhoHatB S R_B = 0 := by
        rw [rhoTildeB_def] at hzero
        linarith [(rhoHatB_mem_Ico S R_B).1, rho0B_nonneg S]
      have hr0B0 : rho0B S = 0 := by
        rw [rhoTildeB_def] at hzero
        linarith [(rhoHatB_mem_Ico S R_B).1, rho0B_nonneg S]
      have hcB : cB0 S R_B = 0 := by
        rw [cB0_def]; split_ifs with hz
        · rfl
        · exact absurd hzero.symm hz
      have hu0 : ∫ ω, weightedRowNormSq (piHat S) (u ω) ∂μ ≤ 0 := by
        simpa [u, hrB0, hr0B0] using hcol
      have hle := integral_weightedRowNormSq_add_le_of_lhs_nonpos hpi_nn hu_int hzg_int hsum_int hu0
      have hk7 : 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) ≤ kappa7Sharp S R_B := by
        rw [kappa7Sharp_def, ← hzero, sub_zero, add_zero, div_one, mul_one]
      have hpi_inv_nn : 0 ≤ (Matrix.minVecEntry (piHat S))⁻¹ + m := by
        have hmin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
        positivity
      have hdg_nn : 0 ≤ ∫ ω, rowNormSq (dg ω) ∂μ := integral_nonneg fun ω ↦ rowNormSq_nonneg _
      have hdg_half : ((Matrix.minVecEntry (piHat S))⁻¹ + m) * ∫ ω, rowNormSq (dg ω) ∂μ ≤
          kappa7Sharp S R_B * ∫ ω, rowNormSq (dg ω) ∂μ :=
        mul_le_mul_of_nonneg_right (by linarith) hdg_nn
      rw [← hzero, hcB]
      linarith
    · set ε : ℝ := (1 - rhoTildeB S R_B) / (2 * rhoTildeB S R_B)
      have hε : 0 < ε := div_pos (sub_pos.mpr hB) (mul_pos zero_lt_two hpos)
      have hmono : ∫ ω, weightedRowNormSq (piHat S) (fun i ↦ u ω i + zg ω i) ∂μ ≤
          (1 + ε) * ∫ ω, weightedRowNormSq (piHat S) (u ω) ∂μ +
            (1 + ε⁻¹) * ∫ ω, weightedRowNormSq (piHat S) (zg ω) ∂μ := by
        calc ∫ ω, weightedRowNormSq (piHat S) (fun i ↦ u ω i + zg ω i) ∂μ
            ≤ ∫ ω, (1 + ε) * weightedRowNormSq (piHat S) (u ω) +
                (1 + ε⁻¹) * weightedRowNormSq (piHat S) (zg ω) ∂μ :=
              integral_mono hsum_int ((hu_int.const_mul _).add (hzg_int.const_mul _)) fun ω ↦
                young_weightedRowNormSq_add_le hpi_nn (u ω) (zg ω) hε
          _ = _ := by
              rw [integral_add (f := fun ω ↦ (1 + ε) * weightedRowNormSq (piHat S) (u ω))
                  (g := fun ω ↦ (1 + ε⁻¹) * weightedRowNormSq (piHat S) (zg ω))
                  (hu_int.const_mul _) (hzg_int.const_mul _),
                integral_const_mul, integral_const_mul]
      have hcol_rew : ∫ ω, weightedRowNormSq (piHat S) (u ω) ∂μ ≤
          rhoTildeB S R_B * ∫ ω, weightedRowNormSq (piHat S)
              (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
            (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := by
        rw [rhoTildeB_def]; exact hcol
      have h1ε_mul := mul_le_mul_of_nonneg_left hcol_rew (by positivity : 0 ≤ 1 + ε)
      have hc1 : (1 + ε) * rhoTildeB S R_B = (1 + rhoTildeB S R_B) / 2 := by
        simp only [ε]; field_simp [hpos.ne']; ring
      have hc2 : (1 + ε) * ((m : ℝ) ^ 2 * rho0B S) = cB0 S R_B * (m : ℝ) ^ 2 := by
        rw [cB0_def]
        split_ifs with hz
        · exfalso; linarith
        · simp only [ε]; field_simp [hpos.ne']; ring
      rw [mul_add, ← mul_assoc _ (rhoTildeB S R_B), hc1, ← mul_assoc _ ((m : ℝ) ^ 2 * _), hc2]
        at h1ε_mul
      have hzg_mul := mul_le_mul_of_nonneg_left hzg_le_dg (by positivity : 0 ≤ 1 + ε⁻¹)
      rw [← mul_assoc] at hzg_mul
      have hc3 : (1 + ε⁻¹) * ((Matrix.minVecEntry (piHat S))⁻¹ + m) ≤ kappa7Sharp S R_B := by
        rw [kappa7Sharp_def, show ε⁻¹ = 2 * rhoTildeB S R_B / (1 - rhoTildeB S R_B) by
          simp only [ε]; rw [inv_div]]
        have heq : 1 + 2 * rhoTildeB S R_B / (1 - rhoTildeB S R_B) =
            (1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B) := by
          field_simp [(sub_pos.mpr hB).ne']; ring
        have hpi_inv_nn : 0 ≤ (Matrix.minVecEntry (piHat S))⁻¹ + m := by
          have hmin := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
          positivity
        rw [heq]
        have hhalf : ((1 + rhoTildeB S R_B) / (1 - rhoTildeB S R_B)) *
              ((Matrix.minVecEntry (piHat S))⁻¹ + m) =
            (2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * (1 + rhoTildeB S R_B) /
              (1 - rhoTildeB S R_B)) / 2 := by ring
        rw [hhalf]
        have hnn : 0 ≤ 2 * ((Matrix.minVecEntry (piHat S))⁻¹ + m) * (1 + rhoTildeB S R_B) /
            (1 - rhoTildeB S R_B) :=
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hpi_inv_nn) (by linarith))
            (sub_pos.mpr hB).le
        linarith
      have hdg_nn : 0 ≤ ∫ ω, rowNormSq (dg ω) ∂μ := integral_nonneg fun ω ↦ rowNormSq_nonneg _
      linarith [mul_le_mul_of_nonneg_right hc3 hdg_nn]
  have hybar_mul : cB0 S R_B * (m : ℝ) ^ 2 * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ ≤
      cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
        cB0 S R_B * (m : ℝ) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    calc cB0 S R_B * (m : ℝ) ^ 2 * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ
        ≤ cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
            kappa1 S / m *
              ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (descentEffect_yBar S G k)
            (mul_nonneg (cB0_nonneg S R_B) (sq_nonneg (m : ℝ)))
      _ = _ := by field_simp [hm_ne]
  have hdg_bound := trackingEffect_sporadicSgdDivSharp S G k
  have hk4_nn : 0 ≤ kappa4Sharp S := (kappa4Sharp_pos S).le
  have hk7_nn : 0 ≤ kappa7Sharp S R_B := (kappa7Sharp_pos S R_B hB).le
  have hsum_x1 : ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
      ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ =
      ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) ∂μ := by
    have i1 : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
        (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω)) μ :=
      integrable_finsetSum _ fun i _ ↦
        (((X_memLp S (k + 1) i).sub (xBar_memLp S (k + 1))).integrable_norm_pow
          two_ne_zero).const_mul _
    have i2 : Integrable (fun ω ↦ ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) μ :=
      ((xBar_memLp S (k + 1)).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    let z : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ S.X (k + 1) ω i - xBar S k ω
    have hz_avg : weightedAvg (phiHat S) z = xBar S (k + 1) ω - xBar S k ω := by
      simp only [weightedAvg_def, z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        phiHat_sum S, one_smul, xBar_def]
    have hdiff : ∀ i, S.X (k + 1) ω i - xBar S (k + 1) ω = z i - weightedAvg (phiHat S) z :=
      fun i ↦ by rw [hz_avg]; simp only [z]; abel
    have hid := weightedRowNormSq_sub_weightedAvg_eq (phiHat_sum S) z
    simp_rw [hdiff, hz_avg] at hid ⊢
    linarith
  have hk7_k4_m5 : kappa7Sharp S R_B * kappa4Sharp S *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
      kappa7Sharp S R_B * ((m : ℝ) * kappa5Sharp S) *
        ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ ≤
      kappa7Sharp S R_B * kappa4Sharp S *
        (psi11 S R_A k * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          psi12 S R_A k * ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          gamma1 G S R_A k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
          omega1 G S R_A k) := by
    calc kappa7Sharp S R_B * kappa4Sharp S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
          kappa7Sharp S R_B * ((m : ℝ) * kappa5Sharp S) *
            ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ
        ≤ kappa7Sharp S R_B * kappa4Sharp S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
          kappa7Sharp S R_B * kappa4Sharp S * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
          gcongr; exact mul_kappa5Sharp_le_kappa4Sharp S
      _ = kappa7Sharp S R_B * kappa4Sharp S *
            (∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
              ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ) := by ring
      _ = kappa7Sharp S R_B * kappa4Sharp S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S k ω) ∂μ := by
          rw [hsum_x1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (xNext_sub_xBarCurr_bound S G R_A hA k)
            (mul_nonneg hk7_nn hk4_nn)
  have hk7_dg : kappa7Sharp S R_B * ∫ ω, rowNormSq (dg ω) ∂μ ≤
      kappa7Sharp S R_B * kappa4Sharp S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed0 G S +
        (kappa7Sharp S R_B * kappa4Sharp S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
        kappa7Sharp S R_B * ((m : ℝ) * kappa5Sharp S) *
          ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ) := by
    calc kappa7Sharp S R_B * ∫ ω, rowNormSq (dg ω) ∂μ
        ≤ kappa7Sharp S R_B * (4 * (m : ℝ) * avgMixed0 G S +
            kappa4Sharp S *
              (∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
                ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ) +
            4 * (m : ℝ) * avgMixed1 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
            (m : ℝ) * kappa5Sharp S * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hdg_bound hk7_nn
      _ = _ := by ring
  have hslack1 : 0 ≤ (kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * rho0A S) *
      ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
    have h1 := (kappa7Sharp_pos S R_B hB).le
    have h2 := (kappa5Sharp_pos S).le
    have h3 := (kappa3_pos S).le
    have h4 := (kappa1_pos S).le
    have h5 := rho0A_nonneg S
    have h6 : 0 ≤ ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ :=
      integral_nonneg fun ω ↦ weightedRowNormSq_nonneg (fun i ↦ (phiHat_pos S i).le) _
    positivity
  have hslack2 : 0 ≤ ((m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2) *
      ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ := by
    have h1 := (kappa7Sharp_pos S R_B hB).le
    have h2 := (kappa5Sharp_pos S).le
    have h3 := (kappa3_pos S).le
    positivity
  have hslack3 : 0 ≤ ((m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S *
      maxEta S k ^ 2) * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have h1 := (kappa7Sharp_pos S R_B hB).le
    have h2 := (kappa5Sharp_pos S).le
    have h3 := (kappa3_pos S).le
    have h4 : 0 ≤ kappa2 G S := by linarith [kappa2_ge_three G S]
    have h5 : 0 ≤ ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    positivity
  have hslack4 : 0 ≤ (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * kappa7Sharp S R_B *
      kappa5Sharp S * kappa3 S * maxEta S k ^ 2 := by
    have h1 := avgSigma0Sq_nonneg S
    have h2 := avgDelta0Sq_nonneg G S
    have h3 := (kappa7Sharp_pos S R_B hB).le
    have h4 := (kappa5Sharp_pos S).le
    have h5 := (kappa3_pos S).le
    positivity
  have hrhs_eq :
      ((1 + rhoTildeB S R_B) / 2 *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
          cB0 S R_B * (m : ℝ) * kappa1 S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          cB0 S R_B * (m : ℝ) ^ 2 * kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) +
        (kappa7Sharp S R_B * kappa4Sharp S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed1 G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed0 G S +
        kappa7Sharp S R_B * kappa4Sharp S *
          (psi11 S R_A k * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            psi12 S R_A k * ∫ ω, weightedRowNormSq (piHat S)
              (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
            gamma1 G S R_A k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
            omega1 G S R_A k))) +
      ((kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 +
        (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * rho0A S) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        ((m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        ((m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * kappa2 G S * maxEta S k ^ 2) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * kappa7Sharp S R_B *
          kappa5Sharp S * kappa3 S * maxEta S k ^ 2) =
      psi21Sharp S R_A R_B k *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi22Sharp S R_A R_B k *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        gamma2Sharp G S R_A R_B k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        omega2Sharp G S R_A R_B k := by
    rw [psi21Sharp_def, psi22Sharp_def, gamma2Sharp_def, omega2Sharp_def]
    ring
  rw [← hrhs_eq]
  change ∫ ω, weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y (k + 1) ω i - (m : ℝ) • yBar S (k + 1) ω) ∂μ ≤ _
  linarith [hstep1, hybar_mul, hk7_dg, hk7_k4_m5, hslack1, hslack2, hslack3, hslack4]

end MainLemmas

end

end Papers.arxiv_2602_00791
