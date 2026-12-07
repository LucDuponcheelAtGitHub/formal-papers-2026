module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19681.EulerianTransport
public import Papers.arxiv_2606_19681.FokkerPlanck
public import Papers.arxiv_2606_19681.SmallNoiseDomainLinearization
public import Papers.arxiv_2606_19681.SmallNoiseLinearization
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Picard
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Small-Noise Asymptotic Consistency with Full Fokker–Planck vFTLE

Formalization of the main consistency theorems and remarks in Section 3.5 of Shingyu Leung's
preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent
Computation in Stochastic Flows* (`arXiv:2606.19681v1`), building on
`Papers.arxiv_2606_19681.SmallNoiseMoments`,
`Papers.arxiv_2606_19681.SmallNoiseLinearization`, and
`Papers.arxiv_2606_19681.SmallNoiseDomainLinearization`:

1. **Leading-order covariance consistency** (Theorem 3.9):
   both global (`abs_entry_covMatrix_smallNoise_sub_charCovSol_le`,
   `covMatrix_smallNoise_sub_charCovSol_le`, `covMatrix_smallNoise_sub_charCovPullback_le`) and
   domain-local under `DomainSmoothSmallNoiseFlowData` and `HasLinearGrowthOn`
   (`*_onCompact`, `*_onDomain`), proving `Σ_0^T(x₀) = ε² C_T(x₀) + O(|ε|³)`.
2. **Consistency of moment-based vFTLE** (Corollary 3.10):
   global (`covMatrixVFTLE_smallNoise_sub_momentVFTLE_le`) and domain-local
   (`covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onCompact`,
   `covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onDomain`), proving
   `|v_0^T(x₀) - μ_0^T(x₀)| = O(ε)` whenever `λ_max(C_T(x₀)) ≥ c > 0`.
3. **Regularized diagnostic and ridge-order invariance** (Section 3.5, Remarks 3.11–3.12):
   `Papers.arxiv_2606_19681.regMomentVFTLE`,
   `Papers.arxiv_2606_19681.momentVFTLE_le_iff_normalizedMomentVFTLE_le`,
   `Papers.arxiv_2606_19681.momentVFTLE_sub_momentVFTLE_of_amp`, and a concrete 1D non-vacuity
   witness (`Papers.arxiv_2606_19681.exists_smoothSmallNoise_consistency_witness`).

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5
  (Theorem 3.9, Eq. (3.15), Corollary 3.10, and Remarks 3.11–3.12, lines 519–556).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ComplexOrder InnerProductSpace Interval Matrix MatrixOrder NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Leading-Order Covariance Consistency (Theorem 3.9) -/

section CovarianceConsistency

variable {d m : ℕ}

private lemma isLinearizedDisplacement_sdePicardSol
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀
      (sdePicardSol hW 0 (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀)
        (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀)) := by
  have ht₀ : (0 : ℝ) ∈ Icc 0 (T : ℝ) := ⟨le_rfl, T.coe_nonneg⟩
  let A := variationalGen u 0 (T : ℝ) T.coe_nonneg 0 x₀
  have hA_cont : Continuous A :=
    continuous_variationalGen ht₀ hdata.u_continuousOn hdata.fderiv_u_continuousOn
      (fun τ hτ x y ↦ hdata.u_lipschitz hτ x y) x₀
  have hb_cont : Continuous (uncurry (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀)) := by
    have hfun : uncurry (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀) =
        fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A p.1)) p.2 := by
      ext p i; simp [uncurry, linearizedDrift_def, A, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact (Matrix.continuous_toEuclideanCLM.comp (hA_cont.comp NNReal.continuous_coe)).comp
      continuous_fst |>.clm_apply continuous_snd
  have hproj : Continuous fun t : ℝ≥0 ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t : ℝ) :=
    (continuous_subtype_val.comp continuous_projIcc).comp NNReal.continuous_coe
  have hflow_cont : Continuous fun t : ℝ≥0 ↦
      detFlow u 0 (T : ℝ) 0 x₀ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t) :=
    (continuousOn_detFlow ht₀ hdata.u_continuousOn
      (fun τ hτ x y ↦ hdata.u_lipschitz hτ x y) x₀).comp_continuous hproj
      fun t ↦ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2
  have hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
      linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ p.1 p.2 i k := fun i k ↦ by
    have hB_t : Continuous fun t : ℝ≥0 ↦
        B (detFlow u 0 (T : ℝ) 0 x₀ (Set.projIcc 0 (T : ℝ) T.coe_nonneg t))
          (Set.projIcc 0 (T : ℝ) T.coe_nonneg t) :=
      hdata.B_continuousOn.comp_continuous (hflow_cont.prodMk hproj) fun t ↦
        ⟨mem_univ _, (Set.projIcc 0 (T : ℝ) T.coe_nonneg t).2⟩
    simpa only [linearizedDiff_apply, Function.comp_def] using
      (hB_t.matrix_elem i k).comp continuous_fst
  have hLip : ∀ T' : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T', ∀ x y,
      ‖linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t x -
        linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t y‖ ^ 2 +
      ∑ i, ∑ k, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ t x i k -
        linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2 := by
    intro T'
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T')
      (Matrix.continuous_toEuclideanCLM.comp (hA_cont.comp NNReal.continuous_coe)).continuousOn
    refine ⟨(max M 0) ^ 2, sq_nonneg _, fun t ht x y ↦ ?_⟩
    have hdiff_zero : ∑ i : Fin d, ∑ k : Fin m,
        (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ t x i k -
          linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ t y i k) ^ 2 = 0 := by
      simp [linearizedDiff_apply]
    have hsub : linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t x -
        linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t y =
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A t)) (x - y) := by
      rw [linearizedDrift_def, linearizedDrift_def, Matrix.toEuclideanCLM_apply, ← map_sub]
    have hnorm : ‖linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t x -
        linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ t y‖ ≤ max M 0 * ‖x - y‖ := by
      rw [hsub]
      exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A t)).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right ((hM t ⟨zero_le, ht⟩).trans (le_max_left M 0)) (norm_nonneg _))
    rw [hdiff_zero, add_zero]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  exact isMultiSDESolution_sdePicardSol hW 0 (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀)
    (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀) hW_cont hb_cont hσ_cont hLip

private lemma abs_cov_sub_scaled_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Fin d → Ω → ℝ}
    (hU : ∀ i, MemLp (U i) 2 P) (hV : ∀ i, MemLp (V i) 2 P)
    {C_R C_V ε : ℝ} (hε1 : |ε| ≤ 1)
    (hR_bound : ∀ i, ∫ ω, (U i ω - ε * V i ω) ^ 2 ∂P ≤ C_R * ε ^ 4)
    (hV_bound : ∀ i, ∫ ω, (V i ω) ^ 2 ∂P ≤ C_V) (i j : Fin d) :
    |cov[U i, U j; P] - ε ^ 2 * cov[V i, V j; P]| ≤ (2 * C_R + C_V) * |ε| ^ 3 := by
  by_cases hε0 : ε = 0
  · subst hε0
    have hU0 (k : Fin d) : U k =ᵐ[P] 0 := by
      have h0 : ∫ ω, (U k ω) ^ 2 ∂P ≤ 0 := by simpa using hR_bound k
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hU k).integrable_sq).mp
        (le_antisymm h0 (integral_nonneg fun _ ↦ sq_nonneg _))).mono fun ω hω ↦
        sq_eq_zero_iff.mp hω
    rw [TauCeti.covariance_congr_ae (hU0 i) (hU0 j)]; simp
  · have hCR_nn : 0 ≤ C_R := by
      have hpos : 0 < ε ^ 4 := by
        have : 0 < (ε ^ 2) ^ 2 := pow_pos (sq_pos_of_ne_zero hε0) 2
        linarith [show ε ^ 4 = (ε ^ 2) ^ 2 by ring]
      exact nonneg_of_mul_nonneg_left
        ((integral_nonneg fun ω ↦ sq_nonneg (U i ω - ε * V i ω)).trans (hR_bound i)) hpos
    have hε_pos : 0 < |ε| := abs_pos.mpr hε0
    have habs_ne : |ε| ≠ 0 := hε_pos.ne'
    have h4 : ε ^ 4 = |ε| ^ 4 := by
      calc ε ^ 4 = (ε ^ 2) ^ 2 := by ring
        _ = (|ε| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |ε| ^ 4 := by ring
    have h2 : ε ^ 2 = |ε| ^ 2 := (sq_abs _).symm
    let R_i := fun ω ↦ U i ω - ε * V i ω
    let R_j := fun ω ↦ U j ω - ε * V j ω
    let W_i := fun ω ↦ ε * V i ω
    let W_j := fun ω ↦ ε * V j ω
    have hRi_lp : MemLp R_i 2 P := (hU i).sub ((hV i).const_mul ε)
    have hRj_lp : MemLp R_j 2 P := (hU j).sub ((hV j).const_mul ε)
    have hWi_lp : MemLp W_i 2 P := (hV i).const_mul ε
    have hWj_lp : MemLp W_j 2 P := (hV j).const_mul ε
    have hsplit : cov[U i, U j; P] - ε ^ 2 * cov[V i, V j; P] =
        cov[R_i, W_j; P] + cov[W_i, R_j; P] + cov[R_i, R_j; P] := by
      have hUi : U i = W_i + R_i := funext fun ω ↦ by simp [W_i, R_i]
      have hUj : U j = W_j + R_j := funext fun ω ↦ by simp [W_j, R_j]
      have hWc : cov[W_i, W_j; P] = ε ^ 2 * cov[V i, V j; P] := by
        simp only [W_i, W_j, covariance_const_mul_left, covariance_const_mul_right]; ring
      rw [hUi, hUj, covariance_add_left hWi_lp hRi_lp (hWj_lp.add hRj_lp),
        covariance_add_right hWi_lp hWj_lp hRj_lp,
        covariance_add_right hRi_lp hWj_lp hRj_lp, hWc]; ring
    have hcov_bound {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) (t : ℝ) (ht : 0 < t) :
        |cov[A, B; P]| ≤ (1 / (2 * t)) * ∫ ω, (A ω) ^ 2 ∂P + (t / 2) * ∫ ω, (B ω) ^ 2 ∂P := by
      let mA := ∫ ω, A ω ∂P; let mB := ∫ ω, B ω ∂P; have ht_ne : t ≠ 0 := ht.ne'
      have hvar {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
          ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ ∫ ω, (Z ω) ^ 2 ∂P := by
        let mZ := ∫ ω', Z ω' ∂P
        have hid : ∫ ω, (Z ω - mZ) ^ 2 ∂P = (∫ ω, (Z ω) ^ 2 ∂P) - mZ ^ 2 := by
          have h1 : (fun ω ↦ (Z ω - mZ) ^ 2) =
              fun ω ↦ (Z ω) ^ 2 - 2 * mZ * Z ω + mZ ^ 2 := by ext ω; ring
          have hsub_int : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * mZ * Z ω) P :=
            hZ.integrable_sq.sub ((hZ.integrable one_le_two).const_mul (2 * mZ))
          rw [h1, integral_add hsub_int (integrable_const _),
            integral_sub hZ.integrable_sq ((hZ.integrable one_le_two).const_mul (2 * mZ)),
            integral_const_mul, integral_const, probReal_univ, one_smul]
          dsimp only [mZ]; ring
        linarith [sq_nonneg mZ]
      have hpt (ω : Ω) : |(A ω - mA) * (B ω - mB)| ≤
          (1 / (2 * t)) * (A ω - mA) ^ 2 + (t / 2) * (B ω - mB) ^ 2 := by
        have h1 : 2 * t * ((A ω - mA) * (B ω - mB)) ≤ (A ω - mA) ^ 2 + t ^ 2 * (B ω - mB) ^ 2 := by
          nlinarith [sq_nonneg ((A ω - mA) - t * (B ω - mB))]
        have h2' : -((A ω - mA) ^ 2 + t ^ 2 * (B ω - mB) ^ 2) ≤
            2 * t * ((A ω - mA) * (B ω - mB)) := by
          nlinarith [sq_nonneg ((A ω - mA) + t * (B ω - mB))]
        rw [abs_le]; constructor
        · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * t)
          calc 2 * t * -(1 / (2 * t) * (A ω - mA) ^ 2 + t / 2 * (B ω - mB) ^ 2)
              = -((A ω - mA) ^ 2 + t ^ 2 * (B ω - mB) ^ 2) := by field_simp
            _ ≤ 2 * t * ((A ω - mA) * (B ω - mB)) := h2'
        · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * t)
          calc 2 * t * ((A ω - mA) * (B ω - mB))
              ≤ (A ω - mA) ^ 2 + t ^ 2 * (B ω - mB) ^ 2 := h1
            _ = 2 * t * (1 / (2 * t) * (A ω - mA) ^ 2 + t / 2 * (B ω - mB) ^ 2) := by field_simp
      have hintA : Integrable (fun ω ↦ (A ω - mA) ^ 2) P := (hA.sub (memLp_const mA)).integrable_sq
      have hintB : Integrable (fun ω ↦ (B ω - mB) ^ 2) P := (hB.sub (memLp_const mB)).integrable_sq
      calc |cov[A, B; P]|
          ≤ ∫ ω, |(A ω - mA) * (B ω - mB)| ∂P := by
            change |∫ ω, (A ω - mA) * (B ω - mB) ∂P| ≤ _
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ (1 / (2 * t)) * ∫ ω, (A ω - mA) ^ 2 ∂P + (t / 2) * ∫ ω, (B ω - mB) ^ 2 ∂P := by
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add (hintA.const_mul _) (hintB.const_mul _)]
            exact integral_mono ((hA.sub (memLp_const mA)).integrable_mul
              (hB.sub (memLp_const mB))).norm ((hintA.const_mul _).add (hintB.const_mul _)) hpt
        _ ≤ (1 / (2 * t)) * ∫ ω, (A ω) ^ 2 ∂P + (t / 2) * ∫ ω, (B ω) ^ 2 ∂P :=
            add_le_add (mul_le_mul_of_nonneg_left (hvar hA) (by positivity))
              (mul_le_mul_of_nonneg_left (hvar hB) (by positivity))
    have hW_sq (k : Fin d) : ∫ ω, (ε * V k ω) ^ 2 ∂P ≤ C_V * ε ^ 2 := by
      have h1 : (fun ω ↦ (ε * V k ω) ^ 2) = fun ω ↦ ε ^ 2 * (V k ω) ^ 2 := by ext ω; ring
      rw [h1, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hV_bound k) (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hb1 : |cov[R_i, W_j; P]| ≤ ((C_R + C_V) / 2) * |ε| ^ 3 := by
      calc |cov[R_i, W_j; P]|
          ≤ (1 / (2 * |ε|)) * ∫ ω, (R_i ω) ^ 2 ∂P + (|ε| / 2) * ∫ ω, (W_j ω) ^ 2 ∂P :=
            hcov_bound hRi_lp hWj_lp |ε| hε_pos
        _ ≤ (1 / (2 * |ε|)) * (C_R * ε ^ 4) + (|ε| / 2) * (C_V * ε ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hR_bound i) (by positivity))
              (mul_le_mul_of_nonneg_left (hW_sq j) (by positivity))
        _ = ((C_R + C_V) / 2) * |ε| ^ 3 := by rw [h4, h2]; field_simp
    have hb2 : |cov[W_i, R_j; P]| ≤ ((C_R + C_V) / 2) * |ε| ^ 3 := by
      rw [covariance_comm]
      calc |cov[R_j, W_i; P]|
          ≤ (1 / (2 * |ε|)) * ∫ ω, (R_j ω) ^ 2 ∂P + (|ε| / 2) * ∫ ω, (W_i ω) ^ 2 ∂P :=
            hcov_bound hRj_lp hWi_lp |ε| hε_pos
        _ ≤ (1 / (2 * |ε|)) * (C_R * ε ^ 4) + (|ε| / 2) * (C_V * ε ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hR_bound j) (by positivity))
              (mul_le_mul_of_nonneg_left (hW_sq i) (by positivity))
        _ = ((C_R + C_V) / 2) * |ε| ^ 3 := by rw [h4, h2]; field_simp
    have hb3 : |cov[R_i, R_j; P]| ≤ C_R * |ε| ^ 3 := by
      calc |cov[R_i, R_j; P]|
          ≤ (1 / (2 * 1)) * ∫ ω, (R_i ω) ^ 2 ∂P + (1 / 2) * ∫ ω, (R_j ω) ^ 2 ∂P :=
            hcov_bound hRi_lp hRj_lp 1 zero_lt_one
        _ ≤ (1 / (2 * 1)) * (C_R * ε ^ 4) + (1 / 2) * (C_R * ε ^ 4) :=
            add_le_add (mul_le_mul_of_nonneg_left (hR_bound i) (by positivity))
              (mul_le_mul_of_nonneg_left (hR_bound j) (by positivity))
        _ = C_R * (|ε| ^ 3 * |ε|) := by rw [h4]; ring
        _ ≤ C_R * (|ε| ^ 3 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε1 (by positivity)) hCR_nn
        _ = C_R * |ε| ^ 3 := by ring
    rw [hsplit]
    have htri : |cov[R_i, W_j; P] + cov[W_i, R_j; P] + cov[R_i, R_j; P]| ≤
        |cov[R_i, W_j; P]| + |cov[W_i, R_j; P]| + |cov[R_i, R_j; P]| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith

private lemma integral_norm_linearizedDisplacement_sq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_V : ℝ, 0 ≤ C_V ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η →
        ∫ ω, ‖η T ω‖ ^ 2 ∂P ≤ C_V := by
  have := hW.isProbabilityMeasure
  let C_pre : ℝ := 3 * ((T : ℝ) + (m : ℝ))
  let C_src : ℝ := C_pre * (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2
  let C_gr : ℝ := C_pre * hdata.Ku ^ 2
  let C_V : ℝ := C_src * (T : ℝ) * Real.exp (C_gr * (T : ℝ))
  refine ⟨C_V, by positivity, fun x₀ η hη ↦ ?_⟩
  let hη_ito : ∀ i : Fin d, IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun s ω ↦ η s ω i) (fun _ ↦ 0)
      (fun s ω ↦ linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i)
      (fun k s ω ↦ linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k) :=
    fun i ↦ hη.isMultiItoProcess_coord i
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖η r.toNNReal ω‖ ^ 2 ∂P
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) :=
    continuousOn_integral_norm_sq_Icc hW_cont hη_ito T
  have hφ_ineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      φ r ≤ C_src * (T : ℝ) + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
    intro r hr
    let s₀ : ℝ≥0 := r.toNNReal
    have hs₀_coe : (s₀ : ℝ) = r := Real.coe_toNNReal r hr.1
    have hs₀_le : s₀ ≤ T := by rw [← NNReal.coe_le_coe, hs₀_coe]; exact hr.2
    have hito := IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont hη_ito (t := s₀) (T := T)
      hs₀_le
    have htime : ∫ s, (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
          (η s ω) i) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s
          (η s ω) i k) ^ 2 ∂P)) ∂(timeMeasure s₀) =
        ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀
            v.toNNReal (η v.toNNReal ω) i) ^ 2 ∂P) +
          ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ v.toNNReal
            (η v.toNNReal ω) i k) ^ 2 ∂P)) := by
      rw [intervalIntegral.integral_of_le hr.1, ← hs₀_coe, ← map_coe_timeMeasure s₀,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
      simp only [timeMeasure_def, Real.toNNReal_coe]
    have hstep : ∀ s ≤ T, (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
          (η s ω) i) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s
          (η s ω) i k) ^ 2 ∂P)) ≤
        (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 + hdata.Ku ^ 2 * ∫ ω, ‖η s ω‖ ^ 2 ∂P := by
      intro s hs
      have hs_icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      have hη2_int : Integrable (fun ω ↦ ‖η s ω‖ ^ 2) P := (hη.memLp s).norm.integrable_sq
      have hsum_drift : (∑ i : Fin d, ∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
          (η s ω) i) ^ 2 ∂P) ≤ hdata.Ku ^ 2 * ∫ ω, ‖η s ω‖ ^ 2 ∂P := by
        have hdrift_sq (ω : Ω) : (∑ i : Fin d, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
            (η s ω) i) ^ 2) ≤ hdata.Ku ^ 2 * ‖η s ω‖ ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq]
          have hlin : linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) =
              fderiv ℝ (fun z ↦ u z (s : ℝ)) (detFlow u 0 (T : ℝ) 0 x₀ (s : ℝ)) (η s ω) := by
            rw [linearizedDrift_def, variationalGen_of_mem u T.coe_nonneg 0 x₀ hs_icc,
              jacMatrix_mulVec]
          rw [hlin]
          have hnorm : ‖fderiv ℝ (fun z ↦ u z (s : ℝ)) (detFlow u 0 (T : ℝ) 0 x₀ (s : ℝ))
              (η s ω)‖ ≤ hdata.Ku * ‖η s ω‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              (hdata.fderiv_u_norm_le _ (s : ℝ) hs_icc) (norm_nonneg _))
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
        have ha_int (i : Fin d) : Integrable (fun ω ↦
            (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i) ^ 2) P :=
          (hη2_int.const_mul (hdata.Ku ^ 2)).mono'
            ((((((hη_ito i).brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted
              s).mono (ℱ.le s)).aestronglyMeasurable).pow 2))
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
                (hdrift_sq ω))
        rw [← integral_finsetSum Finset.univ fun i _ ↦ ha_int i, ← integral_const_mul]
        refine integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ ha_int i)
          (hη2_int.const_mul _) hdrift_sq
      have hsum_diff : (∑ i : Fin d, ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg
          0 x₀ s (η s ω) i k) ^ 2 ∂P) ≤ (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 := by
        have hd_le (i : Fin d) (k : Fin m) :
            ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k) ^ 2 ∂P ≤
              hdata.Bmax ^ 2 := by
          have hpt (ω : Ω) :
              (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k) ^ 2 ≤
                hdata.Bmax ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdata.B_entry_le _ _
              (Set.projIcc 0 (T : ℝ) T.coe_nonneg s).2 i k) 2
          have hconst_int : Integrable (fun ω : Ω ↦
              (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k) ^ 2) P := by
            simp only [linearizedDiff_apply]; exact integrable_const _
          calc ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s (η s ω) i k) ^ 2 ∂P
              ≤ ∫ _ : Ω, hdata.Bmax ^ 2 ∂P :=
                integral_mono hconst_int (integrable_const _) hpt
            _ = hdata.Bmax ^ 2 := by simp
        calc (∑ i : Fin d, ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg
              0 x₀ s (η s ω) i k) ^ 2 ∂P)
            ≤ ∑ _i : Fin d, ∑ _k : Fin m, hdata.Bmax ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hd_le i k
          _ = (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 := by simp; ring
      calc (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
              (η s ω) i) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ s
              (η s ω) i k) ^ 2 ∂P))
          = (∑ i : Fin d, ∫ ω, (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀ s
              (η s ω) i) ^ 2 ∂P) +
            (∑ i : Fin d, ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg
              0 x₀ s (η s ω) i k) ^ 2 ∂P) := Finset.sum_add_distrib
        _ ≤ hdata.Ku ^ 2 * ∫ ω, ‖η s ω‖ ^ 2 ∂P + (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 :=
            add_le_add hsum_drift hsum_diff
        _ = (d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 + hdata.Ku ^ 2 * ∫ ω, ‖η s ω‖ ^ 2 ∂P :=
            add_comm _ _
    have hint_le : ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ)
          T.coe_nonneg 0 x₀ v.toNNReal (η v.toNNReal ω) i) ^ 2 ∂P) +
        ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ v.toNNReal
          (η v.toNNReal ω) i k) ^ 2 ∂P)) ≤
        ∫ v in (0 : ℝ)..r, ((d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 + hdata.Ku ^ 2 * φ v) := by
      have hint_l : IntervalIntegrable (fun v : ℝ ↦ ∑ i : Fin d, ((∫ ω, (linearizedDrift u 0
          (T : ℝ) T.coe_nonneg 0 x₀ v.toNNReal (η v.toNNReal ω) i) ^ 2 ∂P) +
          ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ v.toNNReal
            (η v.toNNReal ω) i k) ^ 2 ∂P)) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1, ← hs₀_coe]
        change Integrable _ (volume.restrict (Ioc (0 : ℝ) s₀))
        rw [← map_coe_timeMeasure s₀,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
        simp only [Function.comp_def, Real.toNNReal_coe]
        exact integrable_finsetSum Finset.univ fun i _ ↦
          (((hη_ito i).brownianIntegrable_drift.memLp_timeMeasure
            s₀).integrable_sq.integral_prod_left).add
            (integrable_finsetSum Finset.univ fun k _ ↦
              (((hη_ito i).brownianIntegrable_diff k).memLp_timeMeasure
                s₀).integrable_sq.integral_prod_left)
      refine intervalIntegral.integral_mono_on hr.1 hint_l
        ((continuousOn_const.add ((hφ_cont.mono
          (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ hr)).const_mul _)).intervalIntegrable)
        fun v hv ↦ ?_
      have hv_le : v.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal v hv.1]; exact hv.2.trans hr.2
      exact hstep v.toNNReal hv_le
    have hint_r : ∫ v in (0 : ℝ)..r, ((d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2 +
        hdata.Ku ^ 2 * φ v) ≤
        ((d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2) * (T : ℝ) +
        hdata.Ku ^ 2 * ∫ v in (0 : ℝ)..r, φ v := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((hφ_cont.mono (uIcc_subset_Icc ⟨le_rfl,
          T.coe_nonneg⟩ hr)).const_mul _).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
      refine add_le_add ?_ le_rfl
      rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hr.2 (by positivity)
    calc φ r = ∫ ω, ‖η s₀ ω‖ ^ 2 ∂P := rfl
      _ ≤ C_pre * ∫ v in (0 : ℝ)..r, (∑ i : Fin d, ((∫ ω, (linearizedDrift u 0 (T : ℝ)
            T.coe_nonneg 0 x₀ v.toNNReal (η v.toNNReal ω) i) ^ 2 ∂P) +
            ∑ k : Fin m, ∫ ω, (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀ v.toNNReal
              (η v.toNNReal ω) i k) ^ 2 ∂P)) := by
          rw [← htime]; simpa only [C_pre, Fintype.card_fin] using hito
      _ ≤ C_pre * (((d : ℝ) * (m : ℝ) * hdata.Bmax ^ 2) * (T : ℝ) +
            hdata.Ku ^ 2 * ∫ v in (0 : ℝ)..r, φ v) :=
          mul_le_mul_of_nonneg_left (hint_le.trans hint_r) (by positivity)
      _ = C_src * (T : ℝ) + C_gr * ∫ v in (0 : ℝ)..r, φ v := by
          simp only [C_src, C_gr]; ring
  have hgr_t := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (by positivity) hφ_ineq
    (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  have hφT : φ (T : ℝ) = ∫ ω, ‖η T ω‖ ^ 2 ∂P := by simp [φ]
  rw [hφT, sub_zero] at hgr_t
  exact hgr_t

/-- **Theorem 3.9 — Entrywise leading-order covariance consistency**: under Assumption 3.8, there
exists a uniform constant `C_entry ≥ 0` (independent of `x₀`, `ε`, and `Xε`) such that for
`|ε| ≤ 1`, every entry `(i, j)` of `TauCeti.covMatrix (P.map (Xε T))` differs from
`(ε² • charCovSol u B 0 T hT 0 0 x₀ T) i j` by at most `C_entry * |ε|³`. -/
theorem abs_entry_covMatrix_smallNoise_sub_charCovSol_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_entry : ℝ, 0 ≤ C_entry ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ i j : Fin d,
          |(TauCeti.covMatrix (P.map (Xε T)) -
            (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) i j| ≤
            C_entry * |ε| ^ 3 := by
  have := hW.isProbabilityMeasure
  obtain ⟨C_R, hCR_nn, hR2⟩ := integral_norm_linearizedRemainder_sq_le hW_cont hdata
  obtain ⟨C_V, hCV_nn, hV2⟩ := integral_norm_linearizedDisplacement_sq_le hW_cont hdata
  refine ⟨2 * C_R + C_V, by positivity, fun x₀ {ε} hε1 {Xε} hXε i j ↦ ?_⟩
  let η := sdePicardSol hW 0 (linearizedDrift u 0 (T : ℝ) T.coe_nonneg 0 x₀)
    (linearizedDiff u B 0 (T : ℝ) T.coe_nonneg 0 x₀)
  have hη : IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η :=
    isLinearizedDisplacement_sdePicardSol hW_cont hdata x₀
  have hcov_η : TauCeti.covMatrix (P.map (η T)) =
      charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) :=
    covMatrix_linearizedDisplacement_eq_charCovSol hW_cont T.coe_nonneg
      hdata.u_continuousOn hdata.fderiv_u_continuousOn
      (fun τ hτ x y ↦ hdata.u_lipschitz hτ x y) hdata.B_continuousOn hη le_rfl
  let xT : EuclideanSpace ℝ (Fin d) := detFlow u 0 (T : ℝ) 0 x₀ T
  let U : Fin d → Ω → ℝ := fun k ω ↦ Xε T ω k - xT k
  let V : Fin d → Ω → ℝ := fun k ω ↦ η T ω k
  have hU_lp (k : Fin d) : MemLp (U k) 2 P := (hXε.memLp_coord T k).sub (memLp_const _)
  have hV_lp (k : Fin d) : MemLp (V k) 2 P := hη.memLp_coord T k
  have hR_coord (k : Fin d) : ∫ ω, (U k ω - ε * V k ω) ^ 2 ∂P ≤ C_R * ε ^ 4 := by
    have hpt (ω : Ω) : (U k ω - ε * V k ω) ^ 2 ≤
        ‖Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω‖ ^ 2 := by
      have hcoord : U k ω - ε * V k ω =
          (Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω) k := by
        simp only [U, V, xT, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : |U k ω - ε * V k ω| ≤ ‖Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω‖ := by
        rw [hcoord]
        exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ k)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    exact (integral_mono ((hU_lp k).sub ((hV_lp k).const_mul ε)).integrable_sq
      ((((hXε.memLp T).sub (memLp_const _)).sub ((hη.memLp T).const_smul ε)).norm.integrable_sq)
      hpt).trans (hR2 x₀ ε Xε η hXε hη T le_rfl)
  have hV_coord (k : Fin d) : ∫ ω, (V k ω) ^ 2 ∂P ≤ C_V := by
    have hpt (ω : Ω) : (V k ω) ^ 2 ≤ ‖η T ω‖ ^ 2 :=
      (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le _ k)) 2)
    exact (integral_mono (hV_lp k).integrable_sq (hη.memLp T).norm.integrable_sq hpt).trans
      (hV2 x₀ η hη)
  have hproj_meas (k : Fin d) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (P.map (Xε T)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable
  have hproj_meas_η (k : Fin d) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (P.map (η T)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable
  have hcov_X : TauCeti.covMatrix (P.map (Xε T)) i j = cov[U i, U j; P] := by
    rw [TauCeti.covMatrix_apply,
      covariance_map (hproj_meas i) (hproj_meas j) (hXε.memLp T).aestronglyMeasurable.aemeasurable]
    simp only [Function.comp_def, U]
    rw [covariance_sub_const_left ((hXε.memLp_coord T i).integrable one_le_two),
      covariance_sub_const_right ((hXε.memLp_coord T j).integrable one_le_two)]
  have hcov_V : charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) i j = cov[V i, V j; P] := by
    rw [← hcov_η, TauCeti.covMatrix_apply,
      covariance_map (hproj_meas_η i) (hproj_meas_η j)
        (hη.memLp T).aestronglyMeasurable.aemeasurable]; rfl
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcov_X, hcov_V]
  exact abs_cov_sub_scaled_le hU_lp hV_lp hε1 hR_coord hV_coord i j

section OperatorNormConsistency

open scoped Matrix.Norms.L2Operator

/-- **Theorem 3.9 — Operator-norm leading-order covariance consistency** (Eq. (3.15)): under
Assumption 3.8, there exists a uniform constant `C_cov ≥ 0` (independent of `x₀`, `ε`, and `Xε`)
such that for `|ε| ≤ 1`,
`‖TauCeti.covMatrix (P.map (Xε T)) - (ε² • charCovSol u B 0 T hT 0 0 x₀ T)‖ ≤ C_cov * |ε|³`. -/
theorem covMatrix_smallNoise_sub_charCovSol_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ‖TauCeti.covMatrix (P.map (Xε T)) -
          (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)‖ ≤
          C_cov * |ε| ^ 3 := by
  obtain ⟨C_entry, hCe_nn, hentry⟩ :=
    abs_entry_covMatrix_smallNoise_sub_charCovSol_le hW_cont hdata
  refine ⟨(d : ℝ) * C_entry, by positivity, fun x₀ {ε} hε1 {Xε} hXε ↦ ?_⟩
  have h1 := Matrix.l2_opNorm_le_card_mul_of_entry_le
    (A := TauCeti.covMatrix (P.map (Xε T)) -
      (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ))
    (ε := C_entry * |ε| ^ 3) (by positivity) (fun i j ↦ hentry x₀ hε1 hXε i j)
  simpa only [Fintype.card_fin, mul_assoc] using h1

/-- **Theorem 3.9 — Eulerian pullback covariance consistency** (Eq. (3.7)): equivalent formulation
expressing the leading-order covariance via
`charCovPullback (eulerianCovField u B 0 T hT 0 0) u 0 T 0 T x₀`, uniformly in `x₀`. -/
theorem covMatrix_smallNoise_sub_charCovPullback_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ‖TauCeti.covMatrix (P.map (Xε T)) -
          (ε ^ 2) • charCovPullback (eulerianCovField u B 0 (T : ℝ) T.coe_nonneg 0 0)
            u 0 (T : ℝ) 0 (T : ℝ) x₀‖ ≤ C_cov * |ε| ^ 3 := by
  obtain ⟨C_cov, hC_nn, hbound⟩ := covMatrix_smallNoise_sub_charCovSol_le hW_cont hdata
  refine ⟨C_cov, hC_nn, fun x₀ {ε} hε1 {Xε} hXε ↦ ?_⟩
  have hpb := charCovPullback_eulerianCovField B ⟨le_rfl, T.coe_nonneg⟩ ⟨T.coe_nonneg, le_rfl⟩
    hdata.u_continuousOn (fun τ hτ x y ↦ hdata.u_lipschitz hτ x y) 0 x₀
  simpa only [hpb, Pi.zero_apply] using hbound x₀ hε1 hXε

end OperatorNormConsistency

section DomainLocalCovarianceConsistency

open scoped Matrix.Norms.L2Operator

/-- **Theorem 3.9 — Domain-local entrywise leading-order covariance consistency (uniform on
compact sets)** (Assumption 3.8): under `DomainSmoothSmallNoiseFlowData` and global
`HasLinearGrowthOn`, for every compact `K ⊆ Ω` there exists `C_entry ≥ 0` uniform over all
`IsLocalDetTrajectory Ω u T x₀ γ` with `γ '' [0, T] ⊆ K` such that
`|(Σ_0^T(x₀) - ε² C_T(x₀))_{i,j}| ≤ C_entry |ε|³` for `|ε| ≤ 1`. -/
theorem abs_entry_covMatrix_smallNoise_sub_charCovSol_le_onCompact
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C_entry : ℝ, 0 ≤ C_entry ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ →
        γ '' Icc 0 (T : ℝ) ⊆ K →
        ∀ {ε : ℝ}, |ε| ≤ 1 →
        ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          ∀ i j : Fin d,
            |(TauCeti.covMatrix (P.map (Xε T)) -
              (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) i j| ≤
              C_entry * |ε| ^ 3 := by
  have := hW.isProbabilityMeasure
  obtain ⟨C_R, hCR_nn, hR2⟩ :=
    integral_norm_linearizedRemainder_sq_le_onCompact hW_cont hdata hlin hK hKΩ
  obtain ⟨ψ, r₀, hψ_cd, hψ_range, hψ_cpt, hψ_tsupp, hr₀_pos, hr₀_K⟩ :=
    exists_closedThickening_cutoff hK hdata.Ω_open hKΩ
  obtain ⟨hcut⟩ :=
    smoothSmallNoiseFlowData_cutoff T.coe_nonneg hdata hψ_cd hψ_range hψ_cpt hψ_tsupp
  let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
  let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
  obtain ⟨C_V, hCV_nn, hV2⟩ := integral_norm_linearizedDisplacement_sq_le hW_cont hcut
  refine ⟨2 * C_R + C_V, by positivity, fun x₀ γ hγ hγK {ε} hε1 {Xε} hXε i j ↦ ?_⟩
  have hγ_int_K : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ s) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1 :=
    fun s hs z hz ↦ hr₀_K (γ s) (hγK ⟨s, hs, rfl⟩) z hz
  have hdet_eq :=
    domain_local_variational_and_charCov_eq hdata T.coe_nonneg hγ hr₀_pos hcut hγ_int_K
  let η := sdePicardSol hW 0 (linearizedDrift uCut 0 (T : ℝ) T.coe_nonneg 0 x₀)
    (linearizedDiff uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀)
  have hη_cut : IsLinearizedDisplacement ℱ W P hW uCut BCut 0 (T : ℝ) T.coe_nonneg 0 x₀ η :=
    isLinearizedDisplacement_sdePicardSol hW_cont hcut x₀
  have hη : IsLinearizedDisplacement ℱ W P hW u B 0 (T : ℝ) T.coe_nonneg 0 x₀ η :=
    (isLinearizedDisplacement_iff_cutoff hdata T.coe_nonneg hγ hr₀_pos hcut hγ_int_K).mpr hη_cut
  have hcov_η_cut : TauCeti.covMatrix (P.map (η T)) =
      charCovSol uCut BCut 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) :=
    covMatrix_linearizedDisplacement_eq_charCovSol hW_cont T.coe_nonneg
      hcut.u_continuousOn hcut.fderiv_u_continuousOn
      (fun τ hτ x y ↦ hcut.u_lipschitz hτ x y) hcut.B_continuousOn hη_cut le_rfl
  have hchar_eq : charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) =
      charCovSol uCut BCut 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) :=
    hdet_eq.2.2.2.2.2.2.1 ⟨T.coe_nonneg, le_rfl⟩
  have hcov_η : TauCeti.covMatrix (P.map (η T)) =
      charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) :=
    hcov_η_cut.trans hchar_eq.symm
  let xT : EuclideanSpace ℝ (Fin d) := detFlow u 0 (T : ℝ) 0 x₀ T
  let U : Fin d → Ω₀ → ℝ := fun k ω ↦ Xε T ω k - xT k
  let V : Fin d → Ω₀ → ℝ := fun k ω ↦ η T ω k
  have hU_lp (k : Fin d) : MemLp (U k) 2 P := (hXε.memLp_coord T k).sub (memLp_const _)
  have hV_lp (k : Fin d) : MemLp (V k) 2 P := hη_cut.memLp_coord T k
  have hR_coord (k : Fin d) : ∫ ω, (U k ω - ε * V k ω) ^ 2 ∂P ≤ C_R * ε ^ 4 := by
    have hpt (ω : Ω₀) : (U k ω - ε * V k ω) ^ 2 ≤
        ‖Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω‖ ^ 2 := by
      have hcoord : U k ω - ε * V k ω =
          (Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω) k := by
        simp only [U, V, xT, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : |U k ω - ε * V k ω| ≤
          ‖Xε T ω - detFlow u 0 (T : ℝ) 0 x₀ T - ε • η T ω‖ := by
        rw [hcoord]
        exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ k)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
    exact (integral_mono ((hU_lp k).sub ((hV_lp k).const_mul ε)).integrable_sq
      ((((hXε.memLp T).sub (memLp_const _)).sub
        ((hη_cut.memLp T).const_smul ε)).norm.integrable_sq)
      hpt).trans (hR2 x₀ γ hγ hγK hε1 Xε η hXε hη T le_rfl)
  have hV_coord (k : Fin d) : ∫ ω, (V k ω) ^ 2 ∂P ≤ C_V := by
    have hpt (ω : Ω₀) : (V k ω) ^ 2 ≤ ‖η T ω‖ ^ 2 :=
      (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le _ k)) 2)
    exact (integral_mono (hV_lp k).integrable_sq (hη_cut.memLp T).norm.integrable_sq hpt).trans
      (hV2 x₀ η hη_cut)
  have hproj_meas (k : Fin d) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (P.map (Xε T)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable
  have hproj_meas_η (k : Fin d) :
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) (P.map (η T)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable
  have hcov_X : TauCeti.covMatrix (P.map (Xε T)) i j = cov[U i, U j; P] := by
    rw [TauCeti.covMatrix_apply,
      covariance_map (hproj_meas i) (hproj_meas j)
        (hXε.memLp T).aestronglyMeasurable.aemeasurable]
    simp only [Function.comp_def, U]
    rw [covariance_sub_const_left ((hXε.memLp_coord T i).integrable one_le_two),
      covariance_sub_const_right ((hXε.memLp_coord T j).integrable one_le_two)]
  have hcov_V : charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) i j = cov[V i, V j; P] := by
    rw [← hcov_η, TauCeti.covMatrix_apply,
      covariance_map (hproj_meas_η i) (hproj_meas_η j)
        (hη_cut.memLp T).aestronglyMeasurable.aemeasurable]; rfl
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcov_X, hcov_V]
  exact abs_cov_sub_scaled_le hU_lp hV_lp hε1 hR_coord hV_coord i j

/-- **Theorem 3.9 — Pointwise domain-local entrywise leading-order covariance consistency**
(Assumption 3.8). -/
theorem abs_entry_covMatrix_smallNoise_sub_charCovSol_le_onDomain
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ) :
    ∃ C_entry : ℝ, 0 ≤ C_entry ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ∀ i j : Fin d,
          |(TauCeti.covMatrix (P.map (Xε T)) -
            (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) i j| ≤
            C_entry * |ε| ^ 3 := by
  have hγ' := isLocalDetTrajectory_iff.mp hγ
  have hK : IsCompact (γ '' Icc 0 (T : ℝ)) := isCompact_Icc.image_of_continuousOn hγ'.2.1
  have hKΩ : γ '' Icc 0 (T : ℝ) ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact interior_subset (hγ'.2.2.1 t ht)
  obtain ⟨C_entry, hC_nn, hbound⟩ :=
    abs_entry_covMatrix_smallNoise_sub_charCovSol_le_onCompact hW_cont hdata hlin hK hKΩ
  exact ⟨C_entry, hC_nn, fun {ε} hε1 {Xε} hXε i j ↦ hbound x₀ γ hγ Subset.rfl hε1 hXε i j⟩

/-- **Theorem 3.9 — Domain-local operator-norm covariance consistency (uniform on compact sets)**
(Assumption 3.8). -/
theorem covMatrix_smallNoise_sub_charCovSol_le_onCompact
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ →
        γ '' Icc 0 (T : ℝ) ⊆ K →
        ∀ {ε : ℝ}, |ε| ≤ 1 →
        ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          ‖TauCeti.covMatrix (P.map (Xε T)) -
            (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)‖ ≤
            C_cov * |ε| ^ 3 := by
  obtain ⟨C_entry, hCe_nn, hentry⟩ :=
    abs_entry_covMatrix_smallNoise_sub_charCovSol_le_onCompact hW_cont hdata hlin hK hKΩ
  refine ⟨(d : ℝ) * C_entry, by positivity, fun x₀ γ hγ hγK {ε} hε1 {Xε} hXε ↦ ?_⟩
  have h1 := Matrix.l2_opNorm_le_card_mul_of_entry_le
    (A := TauCeti.covMatrix (P.map (Xε T)) -
      (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ))
    (ε := C_entry * |ε| ^ 3) (by positivity) (fun i j ↦ hentry x₀ γ hγ hγK hε1 hXε i j)
  simpa only [Fintype.card_fin, mul_assoc] using h1

/-- **Theorem 3.9 — Pointwise domain-local operator-norm covariance consistency**
(Assumption 3.8). -/
theorem covMatrix_smallNoise_sub_charCovSol_le_onDomain
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ‖TauCeti.covMatrix (P.map (Xε T)) -
          (ε ^ 2) • charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)‖ ≤
          C_cov * |ε| ^ 3 := by
  have hγ' := isLocalDetTrajectory_iff.mp hγ
  have hK : IsCompact (γ '' Icc 0 (T : ℝ)) := isCompact_Icc.image_of_continuousOn hγ'.2.1
  have hKΩ : γ '' Icc 0 (T : ℝ) ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact interior_subset (hγ'.2.2.1 t ht)
  obtain ⟨C_cov, hC_nn, hbound⟩ :=
    covMatrix_smallNoise_sub_charCovSol_le_onCompact hW_cont hdata hlin hK hKΩ
  exact ⟨C_cov, hC_nn, fun {ε} hε1 {Xε} hXε ↦ hbound x₀ γ hγ Subset.rfl hε1 hXε⟩

/-- **Theorem 3.9 — Domain-local Eulerian pullback covariance consistency (uniform on compact
sets)** (Eq. (3.7), Assumption 3.8). -/
theorem covMatrix_smallNoise_sub_charCovPullback_le_onCompact
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ →
        γ '' Icc 0 (T : ℝ) ⊆ K →
        ∀ {ε : ℝ}, |ε| ≤ 1 →
        ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          ‖TauCeti.covMatrix (P.map (Xε T)) -
            (ε ^ 2) • charCovPullback (eulerianCovField u B 0 (T : ℝ) T.coe_nonneg 0 0)
              u 0 (T : ℝ) 0 (T : ℝ) x₀‖ ≤ C_cov * |ε| ^ 3 := by
  obtain ⟨C_cov, hC_nn, hbound⟩ :=
    covMatrix_smallNoise_sub_charCovSol_le_onCompact hW_cont hdata hlin hK hKΩ
  obtain ⟨ψ, r₀, hψ_cd, hψ_range, hψ_cpt, hψ_tsupp, hr₀_pos, hr₀_K⟩ :=
    exists_closedThickening_cutoff hK hdata.Ω_open hKΩ
  obtain ⟨hcut⟩ :=
    smoothSmallNoiseFlowData_cutoff T.coe_nonneg hdata hψ_cd hψ_range hψ_cpt hψ_tsupp
  let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
  let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
  refine ⟨C_cov, hC_nn, fun x₀ γ hγ hγK {ε} hε1 {Xε} hXε ↦ ?_⟩
  have hγ_int_K : ∀ s ∈ Icc 0 (T : ℝ), ∀ z ∈ closedBall (γ s) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1 :=
    fun s hs z hz ↦ hr₀_K (γ s) (hγK ⟨s, hs, rfl⟩) z hz
  have hdet_eq :=
    domain_local_variational_and_charCov_eq hdata T.coe_nonneg hγ hr₀_pos hcut hγ_int_K
  have hpb_cut := charCovPullback_eulerianCovField BCut ⟨le_rfl, T.coe_nonneg⟩
    ⟨T.coe_nonneg, le_rfl⟩ hcut.u_continuousOn (fun τ hτ x y ↦ hcut.u_lipschitz hτ x y) 0 x₀
  have hpb_eq :
      charCovPullback (eulerianCovField u B 0 (T : ℝ) T.coe_nonneg 0 0)
        u 0 (T : ℝ) 0 (T : ℝ) x₀ =
        charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ) := by
    have h1 : charCovPullback (eulerianCovField u B 0 (T : ℝ) T.coe_nonneg 0 0)
          u 0 (T : ℝ) 0 (T : ℝ) x₀ =
        charCovPullback (eulerianCovField uCut BCut 0 (T : ℝ) T.coe_nonneg 0 0)
          uCut 0 (T : ℝ) 0 (T : ℝ) x₀ := hdet_eq.2.2.2.2.2.2.2
    rw [h1, hpb_cut]
    simpa only [Pi.zero_apply] using (hdet_eq.2.2.2.2.2.2.1 ⟨T.coe_nonneg, le_rfl⟩).symm
  rw [hpb_eq]
  exact hbound x₀ γ hγ hγK hε1 hXε

/-- **Theorem 3.9 — Pointwise domain-local Eulerian pullback covariance consistency**
(Eq. (3.7), Assumption 3.8). -/
theorem covMatrix_smallNoise_sub_charCovPullback_le_onDomain
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ) :
    ∃ C_cov : ℝ, 0 ≤ C_cov ∧
      ∀ {ε : ℝ}, |ε| ≤ 1 →
      ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        ‖TauCeti.covMatrix (P.map (Xε T)) -
          (ε ^ 2) • charCovPullback (eulerianCovField u B 0 (T : ℝ) T.coe_nonneg 0 0)
            u 0 (T : ℝ) 0 (T : ℝ) x₀‖ ≤ C_cov * |ε| ^ 3 := by
  have hγ' := isLocalDetTrajectory_iff.mp hγ
  have hK : IsCompact (γ '' Icc 0 (T : ℝ)) := isCompact_Icc.image_of_continuousOn hγ'.2.1
  have hKΩ : γ '' Icc 0 (T : ℝ) ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact interior_subset (hγ'.2.2.1 t ht)
  obtain ⟨C_cov, hC_nn, hbound⟩ :=
    covMatrix_smallNoise_sub_charCovPullback_le_onCompact hW_cont hdata hlin hK hKΩ
  exact ⟨C_cov, hC_nn, fun {ε} hε1 {Xε} hXε ↦ hbound x₀ γ hγ Subset.rfl hε1 hXε⟩

end DomainLocalCovarianceConsistency

end CovarianceConsistency

/-! ### 2. Consistency of Moment-Based vFTLE (Corollary 3.10) -/

section VFTLEConsistency

variable {d m : ℕ}

private lemma abs_log_sub_log_le_of_ge {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ a⁻¹ * |x - y| := by
  have hmono {p q : ℝ} (hp : a ≤ p) (hpq : p ≤ q) :
      Real.log q - Real.log p ≤ a⁻¹ * (q - p) := by
    have hp_pos : 0 < p := ha.trans_le hp
    have hq_pos : 0 < q := hp_pos.trans_le hpq
    rw [← Real.log_div hq_pos.ne' hp_pos.ne']
    calc Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      _ = p⁻¹ * (q - p) := by field_simp
      _ ≤ a⁻¹ * (q - p) := mul_le_mul_of_nonneg_right (inv_anti₀ ha hp) (sub_nonneg.mpr hpq)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hx) hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmono hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmono hy hyx

private lemma abs_covMatrixVFTLE_sub_momentVFTLE_of_entry_bound [NeZero d]
    {T_r c C_entry ε : ℝ} (hT_pos : 0 < T_r) (hc : 0 < c) (hCe_nn : 0 ≤ C_entry)
    (hε_pos : 0 < ε) (hε_le : ε ≤ min 1 (c / (2 * ((d : ℝ) * C_entry + 1))))
    {Sig C_T : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.IsHermitian) (hC : C_T.IsHermitian)
    (hC_eig : c ≤ hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (hentry : ∀ i j : Fin d, |(Sig - (ε ^ 2) • C_T) i j| ≤ C_entry * |ε| ^ 3) :
    |covMatrixVFTLE Sig T_r - momentVFTLE ε C_T T_r| ≤
      (T_r⁻¹ * ((d : ℝ) * C_entry) / c) * ε := by
  let K_eig : ℝ := (d : ℝ) * C_entry
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε_pos]; exact hε_le.trans (min_le_left _ _)
  have hε2C : ((ε ^ 2) • C_T).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hC).eq]
  have heig_pert : |hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
      hε2C.eigenvalues₀ ⟨0, Fintype.card_pos⟩| ≤ K_eig * ε ^ 3 := by
    have h1 := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le hSig hε2C
      (ε := C_entry * |ε| ^ 3)
      (fun i j ↦ by rw [Real.norm_eq_abs]; simpa only [Matrix.sub_apply] using hentry i j)
      ⟨0, Fintype.card_pos⟩
    exact h1.trans_eq (by rw [Fintype.card_fin, abs_of_pos hε_pos]; dsimp only [K_eig]; ring)
  have heig_scale : hε2C.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    eigenvalues₀_zero_smul_of_nonneg hC (sq_nonneg ε) hε2C
  rw [heig_scale] at heig_pert
  have hε_small : K_eig * ε ≤ c / 2 := by
    have h1 : ε ≤ c / (2 * (K_eig + 1)) := hε_le.trans (min_le_right _ _)
    have h3 : (K_eig + 1) * ε ≤ c / 2 := by
      have hne : K_eig + 1 ≠ 0 := by positivity
      calc (K_eig + 1) * ε ≤ (K_eig + 1) * (c / (2 * (K_eig + 1))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c / 2 := by field_simp
    nlinarith
  have hpert_half : K_eig * ε ^ 3 ≤ (c / 2) * ε ^ 2 := by
    calc K_eig * ε ^ 3 = (K_eig * ε) * ε ^ 2 := by ring
      _ ≤ (c / 2) * ε ^ 2 := mul_le_mul_of_nonneg_right hε_small (sq_nonneg ε)
  have hlower_Sig : (c / 2) * ε ^ 2 ≤ hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have hlo := (abs_le.mp heig_pert).1
    have hc_le : c * ε ^ 2 ≤ ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by nlinarith
    linarith
  have hlower_C : (c / 2) * ε ^ 2 ≤ ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    nlinarith [sq_pos_of_pos hε_pos]
  have hlog_pert :=
    abs_log_sub_log_le_of_ge (by positivity : 0 < (c / 2) * ε ^ 2) hlower_Sig hlower_C
  rw [covMatrixVFTLE_eq_of_isHermitian hSig T_r,
    momentVFTLE_def, covMatrixVFTLE_eq_of_isHermitian hε2C T_r, heig_scale,
    Real.log_sqrt ((by positivity : (0 : ℝ) ≤ (c / 2) * ε ^ 2).trans hlower_Sig),
    Real.log_sqrt ((by positivity : (0 : ℝ) ≤ (c / 2) * ε ^ 2).trans hlower_C),
    abs_of_pos hT_pos]
  have halg : T_r⁻¹ * (Real.log (hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩) / 2) -
      T_r⁻¹ * (Real.log (ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩) / 2) =
      (T_r⁻¹ / 2) * (Real.log (hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩) -
        Real.log (ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) := by ring
  rw [halg, abs_mul, abs_of_pos (by positivity : 0 < T_r⁻¹ / 2)]
  calc (T_r⁻¹ / 2) * |Real.log (hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩) -
          Real.log (ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩)|
      ≤ (T_r⁻¹ / 2) * (((c / 2) * ε ^ 2)⁻¹ *
          |hSig.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
            ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩|) :=
        mul_le_mul_of_nonneg_left hlog_pert (by positivity)
    _ ≤ (T_r⁻¹ / 2) * (((c / 2) * ε ^ 2)⁻¹ * (K_eig * ε ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heig_pert (by positivity))
          (by positivity)
    _ = (T_r⁻¹ * K_eig / c) * ε := by
        have hT_ne : T_r ≠ 0 := hT_pos.ne'
        have hc_ne : c ≠ 0 := hc.ne'
        have hε_ne : ε ≠ 0 := hε_pos.ne'
        field_simp

/-- **Corollary 3.10 — Consistency of moment-based vFTLE**: under Assumption 3.8, if `0 < T` and
`c > 0`, there exist uniform `ε₀ > 0` and `C_vftle ≥ 0` (independent of `x₀`) such that
`|v_0^T(x₀) - μ_0^T(x₀)| ≤ C_vftle * ε` for every `x₀` satisfying `λ_max(C_T(x₀)) ≥ c` and every
`ε ∈ (0, ε₀]`. -/
theorem covMatrixVFTLE_smallNoise_sub_momentVFTLE_le [NeZero d]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : SmoothSmallNoiseFlowData d m u B T)
    (hT_pos : 0 < (T : ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)),
        c ≤ (isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀
          (T : ℝ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ →
        ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          |covMatrixVFTLE (TauCeti.covMatrix (P.map (Xε T))) (T : ℝ) -
            momentVFTLE ε (charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) (T : ℝ)| ≤
            C_vftle * ε := by
  obtain ⟨C_entry, hCe_nn, hentry⟩ :=
    abs_entry_covMatrix_smallNoise_sub_charCovSol_le hW_cont hdata
  let K_eig : ℝ := (d : ℝ) * C_entry
  refine ⟨min 1 (c / (2 * (K_eig + 1))), lt_min zero_lt_one (div_pos hc (by positivity)),
    (T : ℝ)⁻¹ * K_eig / c, by positivity, fun x₀ hC_eig {ε} hε {Xε} hXε ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_left _ _)
  exact abs_covMatrixVFTLE_sub_momentVFTLE_of_entry_bound hT_pos hc hCe_nn hε.1 hε.2
    (TauCeti.isHermitian_covMatrix (P.map (Xε T)))
    (isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀ (T : ℝ))
    hC_eig (fun i j ↦ hentry x₀ hε1 hXε i j)

/-- **Corollary 3.10 — Domain-local consistency of moment-based vFTLE (uniform on compact sets)**
(Assumption 3.8). -/
theorem covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onCompact [NeZero d]
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hT_pos : 0 < (T : ℝ)) {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)),
        IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ →
        γ '' Icc 0 (T : ℝ) ⊆ K →
        c ≤ (isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀
          (T : ℝ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ →
        ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ →
        ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
          IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
          |covMatrixVFTLE (TauCeti.covMatrix (P.map (Xε T))) (T : ℝ) -
            momentVFTLE ε (charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) (T : ℝ)| ≤
            C_vftle * ε := by
  obtain ⟨C_entry, hCe_nn, hentry⟩ :=
    abs_entry_covMatrix_smallNoise_sub_charCovSol_le_onCompact hW_cont hdata hlin hK hKΩ
  let K_eig : ℝ := (d : ℝ) * C_entry
  refine ⟨min 1 (c / (2 * (K_eig + 1))), lt_min zero_lt_one (div_pos hc (by positivity)),
    (T : ℝ)⁻¹ * K_eig / c, by positivity, fun x₀ γ hγ hγK hC_eig {ε} hε {Xε} hXε ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := by rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_left _ _)
  exact abs_covMatrixVFTLE_sub_momentVFTLE_of_entry_bound hT_pos hc hCe_nn hε.1 hε.2
    (TauCeti.isHermitian_covMatrix (P.map (Xε T)))
    (isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀ (T : ℝ))
    hC_eig (fun i j ↦ hentry x₀ γ hγ hγK hε1 hXε i j)

/-- **Corollary 3.10 — Pointwise domain-local consistency of moment-based vFTLE**
(Assumption 3.8). -/
theorem covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onDomain [NeZero d]
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ≥0}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B (T : ℝ))
    {C_lin : ℝ} (hlin : HasLinearGrowthOn u B (T : ℝ) C_lin)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsLocalDetTrajectory Ω u (T : ℝ) x₀ γ)
    (hT_pos : 0 < (T : ℝ)) {c : ℝ} (hc : 0 < c)
    (hC_eig : c ≤ (isHermitian_charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 Matrix.isSymm_zero x₀
      (T : ℝ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    ∃ ε₀ > 0, ∃ C_vftle : ℝ, 0 ≤ C_vftle ∧
      ∀ {ε : ℝ}, ε ∈ Set.Ioc 0 ε₀ →
      ∀ {Xε : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)},
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u T) (smallNoiseDiff B T ε) Xε →
        |covMatrixVFTLE (TauCeti.covMatrix (P.map (Xε T))) (T : ℝ) -
          momentVFTLE ε (charCovSol u B 0 (T : ℝ) T.coe_nonneg 0 0 x₀ (T : ℝ)) (T : ℝ)| ≤
          C_vftle * ε := by
  have hγ' := isLocalDetTrajectory_iff.mp hγ
  have hK : IsCompact (γ '' Icc 0 (T : ℝ)) := isCompact_Icc.image_of_continuousOn hγ'.2.1
  have hKΩ : γ '' Icc 0 (T : ℝ) ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩; exact interior_subset (hγ'.2.2.1 t ht)
  obtain ⟨ε₀, hε₀, C_vftle, hC_nn, hbound⟩ :=
    covMatrixVFTLE_smallNoise_sub_momentVFTLE_le_onCompact hW_cont hdata hlin hK hKΩ hT_pos hc
  exact ⟨ε₀, hε₀, C_vftle, hC_nn, fun {ε} hε {Xε} hXε ↦ hbound x₀ γ hγ Subset.rfl hC_eig hε hXε⟩

end VFTLEConsistency

/-! ### 3. Regularized Moment-vFTLE, Ridge-Order Invariance, and Non-Vacuity Witness -/

section RemarksAndWitness

variable {d m : ℕ}

/-- Regularized moment-based vFTLE (Section 3.5, Remark 3.11, lines 550–552):
`μ_{0, δ}^T = |T|⁻¹ log √(ε² λ_max(C_T) + δ)` with `δ > 0` to avoid logarithmic degeneracy when
`λ_max(C_T)` vanishes or is small. -/
noncomputable def regMomentVFTLE [NeZero d] (ε δ : ℝ)
    (C_T : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) : ℝ :=
  (|T|)⁻¹ * Real.log (Real.sqrt
    (ε ^ 2 * (isHermitian_symPart C_T).eigenvalues₀ ⟨0, Fintype.card_pos⟩ + δ))

/-- Unfolded definition of `regMomentVFTLE`. -/
theorem regMomentVFTLE_def [NeZero d] (ε δ : ℝ)
    (C_T : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    regMomentVFTLE ε δ C_T T = (|T|)⁻¹ * Real.log (Real.sqrt
      (ε ^ 2 * (isHermitian_symPart C_T).eigenvalues₀ ⟨0, Fintype.card_pos⟩ + δ)) := by rfl

/-- Evaluation of `regMomentVFTLE` on any Hermitian (real symmetric) matrix `C_T`. -/
theorem regMomentVFTLE_eq_of_isHermitian [NeZero d] (ε δ : ℝ)
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian) (T : ℝ) :
    regMomentVFTLE ε δ C_T T = (|T|)⁻¹ * Real.log (Real.sqrt
      (ε ^ 2 * hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ + δ)) := by
  simp only [regMomentVFTLE_def, symPart_eq_self hC]

/-- At a degenerate zero-covariance point (`λ_max(C_T) = 0`), `regMomentVFTLE` evaluates cleanly to
`|T|⁻¹ log √δ` for any `δ > 0` (Section 3.5, Remark 3.11). -/
theorem regMomentVFTLE_eq_of_zero_eigenvalue [NeZero d] (ε δ : ℝ)
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian)
    (hzero : hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0) (T : ℝ) :
    regMomentVFTLE ε δ C_T T = (|T|)⁻¹ * Real.log (Real.sqrt δ) := by
  rw [regMomentVFTLE_eq_of_isHermitian ε δ hC T, hzero, mul_zero, zero_add]

/-- Strict positivity of the regularization shift: for `0 < ε`, `0 < δ`, `T ≠ 0`, and positive
semidefinite `C_T` with positive largest eigenvalue,
`momentVFTLE ε C_T T < regMomentVFTLE ε δ C_T T`. -/
theorem momentVFTLE_lt_regMomentVFTLE [NeZero d] {ε δ T : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hT : T ≠ 0)
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.PosSemidef)
    (hC_pos : 0 < hC.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    momentVFTLE ε C_T T < regMomentVFTLE ε δ C_T T := by
  have hε2C : ((ε ^ 2) • C_T).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
      (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).eq]
  rw [momentVFTLE_def, covMatrixVFTLE_eq_of_isHermitian hε2C T,
    eigenvalues₀_zero_smul_of_nonneg hC.isHermitian (sq_nonneg ε) hε2C,
    regMomentVFTLE_eq_of_isHermitian ε δ hC.isHermitian T]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (abs_pos.mpr hT))
  refine Real.log_lt_log (Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos hε) hC_pos)) ?_
  exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg ε) hC_pos.le) (by linarith)

/-- Monotonicity of `regMomentVFTLE` with respect to the regularization parameter `δ > 0`. -/
theorem regMomentVFTLE_mono_delta [NeZero d] (ε : ℝ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.PosSemidef) (T : ℝ) :
    regMomentVFTLE ε δ₁ C_T T ≤ regMomentVFTLE ε δ₂ C_T T := by
  have heig_nn : 0 ≤ hC.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hC.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩
  rw [regMomentVFTLE_eq_of_isHermitian ε δ₁ hC.isHermitian T,
    regMomentVFTLE_eq_of_isHermitian ε δ₂ hC.isHermitian T]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg T))
  refine Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) ?_
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Ridge-order invariance** (Section 3.5, Remark 3.12, lines 554–556): for spatially constant
noise amplitude `ε > 0` and Hermitian matrices `C₁, C₂` with positive top eigenvalues,
`momentVFTLE` and `normalizedMomentVFTLE` induce the exact same spatial ordering (hence identical
ridge locations). -/
theorem momentVFTLE_le_iff_normalizedMomentVFTLE_le [NeZero d] {ε : ℝ}
    (hε : 0 < ε) {C₁ C₂ : Matrix (Fin d) (Fin d) ℝ}
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hC₁_pos : 0 < hC₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (hC₂_pos : 0 < hC₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩) (T : ℝ) :
    momentVFTLE ε C₁ T ≤ momentVFTLE ε C₂ T ↔
      normalizedMomentVFTLE C₁ T ≤ normalizedMomentVFTLE C₂ T := by
  rw [momentVFTLE_eq_normalizedMomentVFTLE_add hC₁ hC₁_pos hε T,
    momentVFTLE_eq_normalizedMomentVFTLE_add hC₂ hC₂_pos hε T,
    add_le_add_iff_right]

/-- Strict ridge-order invariance between `momentVFTLE` and `normalizedMomentVFTLE`. -/
theorem momentVFTLE_lt_iff_normalizedMomentVFTLE_lt [NeZero d] {ε : ℝ}
    (hε : 0 < ε) {C₁ C₂ : Matrix (Fin d) (Fin d) ℝ}
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hC₁_pos : 0 < hC₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (hC₂_pos : 0 < hC₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩) (T : ℝ) :
    momentVFTLE ε C₁ T < momentVFTLE ε C₂ T ↔
      normalizedMomentVFTLE C₁ T < normalizedMomentVFTLE C₂ T := by
  rw [momentVFTLE_eq_normalizedMomentVFTLE_add hC₁ hC₁_pos hε T,
    momentVFTLE_eq_normalizedMomentVFTLE_add hC₂ hC₂_pos hε T,
    add_lt_add_iff_right]

/-- Amplitude-comparison shift for `momentVFTLE` (Section 3.5, Remark 3.12): comparing two spatially
constant noise amplitudes `ε₁, ε₂ > 0` shifts `momentVFTLE` by `|T|⁻¹ log(ε₂ / ε₁)`. -/
theorem momentVFTLE_sub_momentVFTLE_of_amp [NeZero d] {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {C_T : Matrix (Fin d) (Fin d) ℝ} (hC : C_T.IsHermitian)
    (hC_pos : 0 < hC.eigenvalues₀ ⟨0, Fintype.card_pos⟩) (T : ℝ) :
    momentVFTLE ε₂ C_T T - momentVFTLE ε₁ C_T T = (|T|)⁻¹ * Real.log (ε₂ / ε₁) := by
  rw [momentVFTLE_eq_normalizedMomentVFTLE_add hC hC_pos hε₂ T,
    momentVFTLE_eq_normalizedMomentVFTLE_add hC hC_pos hε₁ T,
    Real.log_div hε₂.ne' hε₁.ne']
  ring

/-- **Non-vacuity witness for Section 3.5**: on the 1D Wiener space with zero drift `u ≡ 0`,
identity diffusion `B ≡ 1`, horizon `T = 1`, and domain `Ω = Set.univ`, `SmoothSmallNoiseFlowData`,
`TrajectoryInDomain`, `IsMultiSDESolution`, and the strict top eigenvalue lower bound
`0 < 1 ≤ λ_max(C_1(x₀))` are all simultaneously inhabited. -/
theorem exists_smoothSmallNoise_consistency_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (B : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      Nonempty (SmoothSmallNoiseFlowData 1 1 u B (1 : ℝ≥0)) ∧
      TrajectoryInDomain Set.univ u 1 x₀ ∧
      (∀ ε : ℝ, ∃ Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
        IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u 1) (smallNoiseDiff B 1 ε) Xε) ∧
      (1 : ℝ) ≤ (isHermitian_charCovSol u B 0 (1 : ℝ≥0) (1 : ℝ≥0).coe_nonneg 0
        Matrix.isSymm_zero x₀ (1 : ℝ≥0)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let Ω := Fin 1 → SingleWienerSpace
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := piGluedWienerMeasure (Fin 1)
  let ℱ : Filtration ℝ≥0 mΩ :=
    Filtration.natural (fun t ω (i : Fin 1) ↦ piGluedWienerProcess (Fin 1) i t ω) fun t ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 1)
  have hW : IsFilteredIndepPreBrownian ℱ W P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  have hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_gluedWienerProcess (ω k)
  let u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let B : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hdata : SmoothSmallNoiseFlowData 1 1 u B (1 : ℝ≥0) :=
    { u_continuousOn := continuousOn_const
      u_contDiff_space := fun _ _ ↦ contDiff_const
      fderiv_u_continuousOn := by
        have h0 : (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
            fderiv ℝ (fun x ↦ u x p.1) p.2) = 0 := by ext p v; simp [u]
        rw [h0]; exact continuousOn_const
      Ku := 0
      Ku_nonneg := le_rfl
      fderiv_u_norm_le := fun x τ _ ↦ by simp [u]
      Mu := 0
      Mu_nonneg := le_rfl
      second_fderiv_u_norm_le := fun x τ _ ↦ by
        have h0 : (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) = 0 := by ext z v; simp [u]
        simp [h0]
      B_continuousOn := continuousOn_const
      Bmax := 1
      Bmax_nonneg := zero_le_one
      B_entry_le := fun _ _ _ i k ↦ by
        rw [Fin.eq_zero i, Fin.eq_zero k]; simp [B]
      LB := 0
      LB_nonneg := le_rfl
      B_entry_lip := fun _ _ _ i k ↦ by simp [B] }
  have hsol : ∀ ε : ℝ, ∃ Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
      IsMultiSDESolution ℱ W P hW x₀ (smallNoiseDrift u 1) (smallNoiseDiff B 1 ε) Xε := fun ε ↦
    ⟨sdePicardSol hW x₀ (smallNoiseDrift u 1) (smallNoiseDiff B 1 ε),
      isMultiSDESolution_sdePicardSol hW x₀ (smallNoiseDrift u 1) (smallNoiseDiff B 1 ε)
        hW_cont
        (by
          have h0 : uncurry (smallNoiseDrift u 1) = fun _ ↦ 0 := by
            ext p i; simp [uncurry, smallNoiseDrift_apply, u]
          rw [h0]; exact continuous_const)
        (fun i k ↦ by
          have h0 : (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin 1) ↦
              smallNoiseDiff B 1 ε p.1 p.2 i k) = fun _ ↦ ε * (1 : Matrix (Fin 1) (Fin 1) ℝ) i k :=
            funext fun _ ↦ by simp [smallNoiseDiff_apply, B]
          rw [h0]; exact continuous_const)
        (fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by
          simp [smallNoiseDrift_def, smallNoiseDiff_apply, u, B]⟩)⟩
  have hC_eq : charCovSol u B 0 (1 : ℝ≥0) (1 : ℝ≥0).coe_nonneg 0 0 x₀ (1 : ℝ≥0) = 1 := by
    have hD : ∀ y s, diffusionTensor B y s = 1 := fun y s ↦ by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [diffusionTensor_apply, B]
    have hvar : ∀ t s, variationalMat u 0 (1 : ℝ≥0) (1 : ℝ≥0).coe_nonneg 0 x₀ t s = 1 := by
      intro t s
      have h0 : ∀ y, ∀ τ ∈ Icc (0 : ℝ) (1 : ℝ≥0), jacMatrix (fun z ↦ u z τ) y = 0 := by
        intro y τ _; ext i j; simp [jacMatrix_apply, u]
      rw [variationalMat_const (1 : ℝ≥0).coe_nonneg 0 x₀ h0 t s, smul_zero, NormedSpace.exp_zero]
    rw [charCovSol_def, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    simp_rw [hvar, hD, Matrix.transpose_one, Matrix.one_mul]
    simp
  have heig : (1 : ℝ) ≤ (isHermitian_charCovSol u B 0 (1 : ℝ≥0) (1 : ℝ≥0).coe_nonneg 0
      Matrix.isSymm_zero x₀ (1 : ℝ≥0)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have h1 : (isHermitian_charCovSol u B 0 (1 : ℝ≥0) (1 : ℝ≥0).coe_nonneg 0
        Matrix.isSymm_zero x₀ (1 : ℝ≥0)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        (Matrix.isHermitian_one : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ := by congr 1
    rw [h1]
    have hmax : (Matrix.isHermitian_one :
        (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian).maxEigenvalue = 1 :=
      Matrix.IsHermitian.maxEigenvalue_one
    rw [Matrix.IsHermitian.maxEigenvalue_def] at hmax
    exact hmax.ge
  exact ⟨Ω, mΩ, P, hW.isProbabilityMeasure, ℱ, W, hW, u, B, x₀,
    hW_cont, ⟨hdata⟩, trajectoryInDomain_iff.mpr fun _ _ ↦ mem_univ _, hsol, heig⟩

end RemarksAndWitness

end Papers.arxiv_2606_19681
