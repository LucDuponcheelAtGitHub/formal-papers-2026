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

public import Papers.arxiv_2602_00791.LossDescentConstraints

/-!
# Convergence Rate Coefficients and Resolvent Noise Bounds (`Theorem 4.10`)

Initial gradient-tracking consensus error bound (`ς_1^(0)`), explicit Cesàro convergence rate
coefficients (`convInitModelCoeff`, `convInitGTCoeff`, `convSqCoeff`, `convConstCoeff`,
`asymptoticGap`), positivity properties, resolvent-weighted initial/noise bounds, and
stationary-vector invariance under equal link-communication probabilities for `arXiv:2602.00791v1`.

## Main declarations

* `consensusErrVec_zero_one_le`: initial gradient-tracking consensus error bound independent of
  `(p, B, η)`.
* `convInitModelSpNum`, `convInitModelLinNum`, `convInitGTNum`, `convSqNum`, `convConstNum`,
  `convInitModelCoeff`, `convInitGTCoeff`, `convSqCoeff`, `convConstCoeff`, `asymptoticGap`:
  explicit numerator and normalized convergence rate coefficients.
* `resolvent_init_and_noise_bounds`: Neumann resolvent bounds on initial model/tracking consensus
  errors and cumulative stochastic/diversity noise for `Theorem 4.10`.
* `statVecs_eq_of_pHat_eq`, `batch_var_coeff_le_one`, `one_sub_batch_ratio_nonneg`: helper
  lemmas used in `Theorem 4.10` and `Corollary 4.11`.

## Source correspondence

Corresponds to `example_paper.tex` (`Theorem 4.10`, `Eqs. (17)–(18)`) and `appendix.tex`
(`Appendix H`).

## Formalization Notes

* Uses repaired `LossDescentConstraints` (`lossDescent_constraints_sharp`) and `ResolventBounds`
  (`finTwo_resolvent_bounds`). See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section BatchAndStationaryHelpers

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

lemma one_sub_batch_ratio_nonneg (i : Fin m) : 0 ≤ 1 - (S.B i : ℝ) / S.D i :=
  sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))

lemma batch_var_coeff_le_one (i : Fin m) :
    ((S.B i : ℝ))⁻¹ * (1 - (S.B i : ℝ) / S.D i) ≤ 1 := by
  have hB1 : (1 : ℝ) ≤ S.B i := by exact_mod_cast S.B_pos i
  have hD0 : (0 : ℝ) < S.D i := by exact_mod_cast S.D_pos i
  have hBD_nn : 0 ≤ (S.B i : ℝ) / S.D i := div_nonneg (Nat.cast_nonneg _) hD0.le
  rw [← one_div, one_div_mul_eq_div]
  exact (div_le_div₀ zero_le_one (by linarith) zero_lt_one hB1).trans_eq (div_one 1)

lemma statVecs_eq_of_pHat_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    (S₁ : SpodGTProcess P M μ₁) (S₂ : SpodGTProcess P M μ₂)
    (hp : ∀ i j, S₁.pHat i j = S₂.pHat i j) :
    phiHat S₁ = phiHat S₂ ∧ piHat S₁ = piHat S₂ := by
  have : Nonempty (Fin m) := ⟨⟨0, by have hm := M.hm; omega⟩⟩
  have hp_fun : S₁.pHat = S₂.pHat := funext fun i ↦ funext (hp i)
  have hrow_eq : expectedRowMatrix M S₁.pHat = expectedRowMatrix M S₂.pHat := by rw [hp_fun]
  have hcol_eq : expectedColMatrix M S₁.pHat = expectedColMatrix M S₂.pHat := by rw [hp_fun]
  have huniqA := Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (expectedRowMatrix_mem_rowStochastic M (fun i j ↦ (S₂.pHat_pos i j).le) S₂.pHat_le_one)
    (expectedRowMatrix_isIrreducible M S₂.pHat_pos S₂.pHat_le_one)
  have huniqB := Matrix.existsUnique_rightStationaryVec_of_isIrreducible_colStochastic
    (expectedColMatrix_mem_colStochastic M (fun i j ↦ (S₂.pHat_pos i j).le) S₂.pHat_le_one)
    (expectedColMatrix_isIrreducible M S₂.pHat_pos S₂.pHat_le_one)
  have hphi1 : (∀ i, 0 < phiHat S₁ i) ∧ (∑ i, phiHat S₁ i = 1) ∧
      phiHat S₁ ᵥ* expectedRowMatrix M S₂.pHat = phiHat S₁ := by
    rw [← hrow_eq]; exact ⟨phiHat_pos S₁, phiHat_sum S₁, phiHat_vecMul S₁⟩
  have hphi2 : (∀ i, 0 < phiHat S₂ i) ∧ (∑ i, phiHat S₂ i = 1) ∧
      phiHat S₂ ᵥ* expectedRowMatrix M S₂.pHat = phiHat S₂ :=
    ⟨phiHat_pos S₂, phiHat_sum S₂, phiHat_vecMul S₂⟩
  have hpi1 : (∀ i, 0 < piHat S₁ i) ∧ (∑ i, piHat S₁ i = 1) ∧
      expectedColMatrix M S₂.pHat *ᵥ piHat S₁ = piHat S₁ := by
    rw [← hcol_eq]; exact ⟨piHat_pos S₁, piHat_sum S₁, piHat_mulVec S₁⟩
  have hpi2 : (∀ i, 0 < piHat S₂ i) ∧ (∑ i, piHat S₂ i = 1) ∧
      expectedColMatrix M S₂.pHat *ᵥ piHat S₂ = piHat S₂ :=
    ⟨piHat_pos S₂, piHat_sum S₂, piHat_mulVec S₂⟩
  exact ⟨huniqA.unique hphi1 hphi2, huniqB.unique hpi1 hpi2⟩

lemma pHat_invariant_scalars {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} (R_A : Matrix.DirectedRouting M.A)
    (R_B : Matrix.DirectedRouting M.B) (S₁ : SpodGTProcess P M μ₁) (S₂ : SpodGTProcess P M μ₂)
    (hp : ∀ i j, S₁.pHat i j = S₂.pHat i j) (Γ₂ Γ₃ : ℝ) :
    (phiHat S₁ = phiHat S₂ ∧ piHat S₁ = piHat S₂) ∧
      rho0A S₁ = rho0A S₂ ∧ rho0B S₁ = rho0B S₂ ∧
      rhoHatA S₁ R_A = rhoHatA S₂ R_A ∧ rhoHatB S₁ R_B = rhoHatB S₂ R_B ∧
      rhoTildeA S₁ R_A = rhoTildeA S₂ R_A ∧ rhoTildeB S₁ R_B = rhoTildeB S₂ R_B ∧
      kappa3 S₁ = kappa3 S₂ ∧ kappa6 S₁ R_A = kappa6 S₂ R_A ∧
      kappa7Sharp S₁ R_B = kappa7Sharp S₂ R_B ∧ cB0 S₁ R_B = cB0 S₂ R_B ∧
      lossGamma1 S₁ R_B Γ₂ = lossGamma1 S₂ R_B Γ₂ ∧
      remCoeff S₁ R_B Γ₂ Γ₃ = remCoeff S₂ R_B Γ₂ Γ₃ ∧
      qSharp S₁ R_B Γ₂ Γ₃ = qSharp S₂ R_B Γ₂ Γ₃ := by
  have hstat := statVecs_eq_of_pHat_eq S₁ S₂ hp
  have hp_fun : S₁.pHat = S₂.pHat := funext fun i ↦ funext (hp i)
  have hr0A : rho0A S₁ = rho0A S₂ := by simp only [rho0A_def, hstat.1, hp]
  have hr0B : rho0B S₁ = rho0B S₂ := by simp only [rho0B_def, hstat.2, hp]
  have hrHA : rhoHatA S₁ R_A = rhoHatA S₂ R_A := by simp only [rhoHatA_def, hp_fun, hstat.1]
  have hrHB : rhoHatB S₁ R_B = rhoHatB S₂ R_B := by simp only [rhoHatB_def, hp_fun, hstat.2]
  have hrTA : rhoTildeA S₁ R_A = rhoTildeA S₂ R_A := by
    rw [rhoTildeA_def, rhoTildeA_def, hrHA, hr0A]
  have hrTB : rhoTildeB S₁ R_B = rhoTildeB S₂ R_B := by
    rw [rhoTildeB_def, rhoTildeB_def, hrHB, hr0B]
  have hk3 : kappa3 S₁ = kappa3 S₂ := by
    simp only [kappa3_def, colLinkVar_def, hstat.1, hstat.2, hp]
  have hk6 : kappa6 S₁ R_A = kappa6 S₂ R_A := by rw [kappa6_def, kappa6_def, hrHA, hrTA]
  have hk7 : kappa7Sharp S₁ R_B = kappa7Sharp S₂ R_B := by
    simp only [kappa7Sharp_def, hstat.2, hrTB]
  have hcB : cB0 S₁ R_B = cB0 S₂ R_B := by rw [cB0_def, cB0_def, hrTB, hr0B]
  have hG1 : lossGamma1 S₁ R_B Γ₂ = lossGamma1 S₂ R_B Γ₂ := by
    rw [lossGamma1_def, lossGamma1_def, hk7, hrTB]
  have hrem : remCoeff S₁ R_B Γ₂ Γ₃ = remCoeff S₂ R_B Γ₂ Γ₃ := by
    simp only [remCoeff_def, hG1, hstat.1, hstat.2]
  have hq : qSharp S₁ R_B Γ₂ Γ₃ = qSharp S₂ R_B Γ₂ Γ₃ := by rw [qSharp_def, qSharp_def, hrem]
  exact ⟨hstat, hr0A, hr0B, hrHA, hrHB, hrTA, hrTB, hk3, hk6, hk7, hcB, hG1, hrem, hq⟩

end BatchAndStationaryHelpers

section InitialTrackingBound

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Initial gradient-tracking consensus error bound independent of `(p, B, η)`:
`ς_1^(0) ≤ ∑_i π̂_i⁻¹ (2 (σ_{0,i}^2 + σ_{1,i}^2 ‖∇F(x₀_i)‖^2) + 2 ‖∇F_i(x₀_i)‖^2)`. -/
lemma consensusErrVec_zero_one_le :
    consensusErrVec S 0 1 ≤
      ∑ i, (piHat S i)⁻¹ *
        (2 * (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.x₀ i)‖ ^ 2) +
          2 * ‖P.gradF i (S.x₀ i)‖ ^ 2) := by
  have _ := S.prob
  rw [consensusErrVec_one]
  have hpi_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (m : ℝ) • yBar S 0 ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((((Y_memLp S 0 i).const_smul (piHat S i)⁻¹).sub
        ((yBar_memLp S 0).const_smul (m : ℝ))).integrable_norm_pow two_ne_zero).const_mul _
  have hpiInv_int : Integrable (fun ω ↦ weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y 0 ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((Y_memLp S 0 i).integrable_norm_pow two_ne_zero).const_mul _
  have hpt1 : ∀ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (m : ℝ) • yBar S 0 ω) ≤
      weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y 0 ω) := fun ω ↦ by
    have heq := weightedRowNormSq_piInv_sub_mean_eq S (S.Y 0 ω)
    change weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (m : ℝ) • yBar S 0 ω) = _ at heq
    have hnn : 0 ≤ (m : ℝ) ^ 2 * ‖meanVec (S.Y 0 ω)‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith only [heq, hnn]
  have h1 : ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (m : ℝ) • yBar S 0 ω) ∂μ ≤
      ∑ i, (piHat S i)⁻¹ * ∫ ω, ‖S.Y 0 ω i‖ ^ 2 ∂μ := by
    calc ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y 0 ω i - (m : ℝ) • yBar S 0 ω) ∂μ
        ≤ ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y 0 ω) ∂μ :=
          integral_mono hpi_int hpiInv_int hpt1
      _ = ∑ i, (piHat S i)⁻¹ * ∫ ω, ‖S.Y 0 ω i‖ ^ 2 ∂μ := by
          simp_rw [weightedRowNormSq_def]
          rw [integral_finsetSum _ fun i _ ↦
            ((Y_memLp S 0 i).integrable_norm_pow two_ne_zero).const_mul _]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (piHat_pos S i).le)
  have hy_pt : ∀ ω, ‖S.Y 0 ω i‖ ^ 2 ≤
      2 * ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2 + 2 * ‖P.gradF i (S.x₀ i)‖ ^ 2 := fun ω ↦ by
    rw [S.Y_zero, norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow]
    have hv1 : S.v 0 ω i ^ 2 ≤ 1 := by
      rcases S.v_zero_or_one 0 ω i with h | h <;> simp [h]
    have hg1 : S.v 0 ω i ^ 2 * ‖S.g 0 ω i‖ ^ 2 ≤ ‖S.g 0 ω i‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hv1
    have htri : ‖S.g 0 ω i‖ ≤ ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ + ‖P.gradF i (S.x₀ i)‖ := by
      calc ‖S.g 0 ω i‖
          = ‖(S.g 0 ω i - P.gradF i (S.X 0 ω i)) + P.gradF i (S.x₀ i)‖ := by
            rw [S.X_zero, sub_add_cancel]
        _ ≤ ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ + ‖P.gradF i (S.x₀ i)‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith only [hg1, hsq, sq_nonneg (‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ - ‖P.gradF i (S.x₀ i)‖)]
  have hg_diff_int : Integrable (fun ω ↦ ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2) μ :=
    ((S.g_memLp 0 i).sub (gradF_X_memLp S 0 i)).integrable_norm_pow two_ne_zero
  have hy_int : Integrable (fun ω ↦ ‖S.Y 0 ω i‖ ^ 2) μ :=
    (Y_memLp S 0 i).integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable
      (fun ω ↦ 2 * ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2 + 2 * ‖P.gradF i (S.x₀ i)‖ ^ 2) μ :=
    (hg_diff_int.const_mul 2).add (integrable_const _)
  have hvar := integral_condExp_norm_g_sub_gradF_sq_le S 0 i
  have hX0 : ∫ ω, ‖globalGrad P (S.X 0 ω i)‖ ^ 2 ∂μ = ‖globalGrad P (S.x₀ i)‖ ^ 2 := by
    simp_rw [S.X_zero]
    rw [integral_const, probReal_univ, one_smul]
  rw [hX0] at hvar
  have hcoeff_le : (1 - (S.B i : ℝ) / S.D i) / S.B i ≤ 1 := by
    rw [div_eq_inv_mul]
    exact batch_var_coeff_le_one S i
  have hvar1 : ∫ ω, ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2 ∂μ ≤
      S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.x₀ i)‖ ^ 2 := by
    have hnn : 0 ≤ S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.x₀ i)‖ ^ 2 := by positivity
    exact hvar.trans (mul_le_of_le_one_left hnn hcoeff_le)
  calc ∫ ω, ‖S.Y 0 ω i‖ ^ 2 ∂μ
      ≤ ∫ ω, 2 * ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2 + 2 * ‖P.gradF i (S.x₀ i)‖ ^ 2 ∂μ :=
        integral_mono hy_int hrhs_int hy_pt
    _ = 2 * ∫ ω, ‖S.g 0 ω i - P.gradF i (S.X 0 ω i)‖ ^ 2 ∂μ + 2 * ‖P.gradF i (S.x₀ i)‖ ^ 2 := by
        rw [integral_add (hg_diff_int.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ _ := by linarith only [hvar1]

end InitialTrackingBound

section ConvergenceCoefficients

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- Sporadic `O(ρ̂_{0,A})` numerator coefficient for the initial model consensus error in
`Theorem 4.10`. -/
@[expose]
def convInitModelSpNum : ℝ :=
  (globalLip P / 2) * rho0A S * (8 / (1 - rhoTildeA S R_A))

/-- Step-size-linear numerator coefficient for the initial model consensus error in
`Theorem 4.10`. -/
@[expose]
def convInitModelLinNum : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  let phiMax := Matrix.maxVecEntry (phiHat S)
  let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
    (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
  let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
    (globalLip P / 2) * kappa3 S * H0
  let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  let r00 := 8 / (1 - rhoTildeA S R_A)
  let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  c01Lin * r00 + c02Lin * r10

/-- Numerator coefficient for the initial gradient-tracking consensus term in `Theorem 4.10`. -/
@[expose]
def convInitGTNum : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  let phiMax := Matrix.maxVecEntry (phiHat S)
  let psi01Cap := (globalLip P / 2) * rho0A S +
    ((1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
      (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0) * H0
  let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
    (globalLip P / 2) * kappa3 S * H0
  let r11 := 16 / (1 - rhoTildeB S R_B)
  let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  psi01Cap * r01c * H0 + c02Lin * r11

/-- Numerator coefficient for the `max(η_i^(0))^2` noise term in `Theorem 4.10`. -/
@[expose]
def convSqNum : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  let phiMax := Matrix.maxVecEntry (phiHat S)
  let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
    (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
  let psi01Cap := (globalLip P / 2) * rho0A S + c01Lin * H0
  let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
    (globalLip P / 2) * kappa3 S * H0
  let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  let r00 := 8 / (1 - rhoTildeA S R_A)
  let r11 := 16 / (1 - rhoTildeB S R_B)
  let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  let om1c := (m : ℝ) ^ 2 * kappa6 S R_A * kappa3 S
  let om2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * om1c +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S
  c01Lin * r00 * om1c + c02Lin * r10 * om1c + psi01Cap * r01c * om2EtaCoeff * H0 +
    c02Lin * r11 * om2EtaCoeff

/-- Numerator coefficient for the `O(1)` noise term in `Theorem 4.10`. -/
@[expose]
def convConstNum : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  let phiMax := Matrix.maxVecEntry (phiHat S)
  let c01Zero := (globalLip P / 2) * rho0A S
  let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
    (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
  let psi01Cap := c01Zero + c01Lin * H0
  let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
    (globalLip P / 2) * kappa3 S * H0
  let r00 := 8 / (1 - rhoTildeA S R_A)
  let r11 := 16 / (1 - rhoTildeB S R_B)
  let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  let om1c := (m : ℝ) ^ 2 * kappa6 S R_A * kappa3 S
  let om2Const := 4 * (m : ℝ) * kappa7Sharp S R_B + cB0 S R_B * (m : ℝ) ^ 2
  c01Zero * r00 * om1c * H0 + psi01Cap * r01c * om2Const * H0 + c02Lin * r11 * om2Const +
    (m : ℝ) / 2 * (1 + 3 * rho0B S) * phiMax +
    (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * H0

/-- Normalized coefficient for initial model consensus error in `Theorem 4.10`. -/
@[expose]
def convInitModelCoeff (Γ₂ Γ₃ : ℝ) : ℝ :=
  (convInitModelLinNum S R_A R_B + convInitModelSpNum S R_A / maxEta S 0) / qSharp S R_B Γ₂ Γ₃

/-- Normalized coefficient for initial gradient-tracking consensus error in `Theorem 4.10`. -/
@[expose]
def convInitGTCoeff (Γ₂ Γ₃ : ℝ) : ℝ :=
  convInitGTNum S R_A R_B / qSharp S R_B Γ₂ Γ₃

/-- Normalized coefficient for the `max(η_i^(0))^2` noise term in `Theorem 4.10`. -/
@[expose]
def convSqCoeff (Γ₂ Γ₃ : ℝ) : ℝ :=
  convSqNum S R_A R_B / qSharp S R_B Γ₂ Γ₃

/-- Normalized coefficient for the `O(1)` noise term in `Theorem 4.10`. -/
@[expose]
def convConstCoeff (Γ₂ Γ₃ : ℝ) : ℝ :=
  convConstNum S R_A R_B / qSharp S R_B Γ₂ Γ₃

/-- Asymptotic stationarity gap (`Eq. (18)`) for `Theorem 4.10`. -/
@[expose]
def asymptoticGap (Γ₂ Γ₃ : ℝ) : ℝ :=
  convSqCoeff S R_A R_B Γ₂ Γ₃ * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * maxEta S 0 ^ 2 +
    convConstCoeff S R_A R_B Γ₂ Γ₃ * (avgSigma0Sq S + 5 * avgDelta0Sq G S)

lemma convInitModelSpNum_def : convInitModelSpNum S R_A =
    (globalLip P / 2) * rho0A S * (8 / (1 - rhoTildeA S R_A)) := rfl

lemma convInitModelLinNum_def : convInitModelLinNum S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
    let phiMax := Matrix.maxVecEntry (phiHat S)
    let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
      (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
    let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S * H0
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    let r00 := 8 / (1 - rhoTildeA S R_A)
    let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    c01Lin * r00 + c02Lin * r10 := rfl

lemma convInitGTNum_def : convInitGTNum S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
    let phiMax := Matrix.maxVecEntry (phiHat S)
    let psi01Cap := (globalLip P / 2) * rho0A S +
      ((1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
        (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0) * H0
    let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S * H0
    let r11 := 16 / (1 - rhoTildeB S R_B)
    let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    psi01Cap * r01c * H0 + c02Lin * r11 := rfl

lemma convSqNum_def : convSqNum S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
    let phiMax := Matrix.maxVecEntry (phiHat S)
    let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
      (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
    let psi01Cap := (globalLip P / 2) * rho0A S + c01Lin * H0
    let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S * H0
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    let r00 := 8 / (1 - rhoTildeA S R_A)
    let r11 := 16 / (1 - rhoTildeB S R_B)
    let r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    let om1c := (m : ℝ) ^ 2 * kappa6 S R_A * kappa3 S
    let om2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * om1c +
      (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S
    c01Lin * r00 * om1c + c02Lin * r10 * om1c + psi01Cap * r01c * om2EtaCoeff * H0 +
      c02Lin * r11 * om2EtaCoeff := rfl

lemma convConstNum_def : convConstNum S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
    let phiMax := Matrix.maxVecEntry (phiHat S)
    let c01Zero := (globalLip P / 2) * rho0A S
    let c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
      (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
    let psi01Cap := c01Zero + c01Lin * H0
    let c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) +
      (globalLip P / 2) * kappa3 S * H0
    let r00 := 8 / (1 - rhoTildeA S R_A)
    let r11 := 16 / (1 - rhoTildeB S R_B)
    let r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
    let om1c := (m : ℝ) ^ 2 * kappa6 S R_A * kappa3 S
    let om2Const := 4 * (m : ℝ) * kappa7Sharp S R_B + cB0 S R_B * (m : ℝ) ^ 2
    c01Zero * r00 * om1c * H0 + psi01Cap * r01c * om2Const * H0 + c02Lin * r11 * om2Const +
      (m : ℝ) / 2 * (1 + 3 * rho0B S) * phiMax +
      (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * H0 := rfl

lemma convInitModelCoeff_def (Γ₂ Γ₃ : ℝ) :
    convInitModelCoeff S R_A R_B Γ₂ Γ₃ =
      (convInitModelLinNum S R_A R_B + convInitModelSpNum S R_A / maxEta S 0) /
        qSharp S R_B Γ₂ Γ₃ := rfl

lemma convInitGTCoeff_def (Γ₂ Γ₃ : ℝ) :
    convInitGTCoeff S R_A R_B Γ₂ Γ₃ = convInitGTNum S R_A R_B / qSharp S R_B Γ₂ Γ₃ := rfl

lemma convSqCoeff_def (Γ₂ Γ₃ : ℝ) :
    convSqCoeff S R_A R_B Γ₂ Γ₃ = convSqNum S R_A R_B / qSharp S R_B Γ₂ Γ₃ := rfl

lemma convConstCoeff_def (Γ₂ Γ₃ : ℝ) :
    convConstCoeff S R_A R_B Γ₂ Γ₃ = convConstNum S R_A R_B / qSharp S R_B Γ₂ Γ₃ := rfl

lemma asymptoticGap_def (Γ₂ Γ₃ : ℝ) : asymptoticGap G S R_A R_B Γ₂ Γ₃ =
    convSqCoeff S R_A R_B Γ₂ Γ₃ * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * maxEta S 0 ^ 2 +
      convConstCoeff S R_A R_B Γ₂ Γ₃ * (avgSigma0Sq S + 5 * avgDelta0Sq G S) := rfl

private lemma convNum_pos_facts (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    (0 : ℝ) < m ∧ 0 < globalLip P ∧ 0 < lrBoundSharp S R_A R_B / Real.sqrt 2 ∧
      0 < @Matrix.maxVecEntry (Fin m) _ ⟨⟨0, by have hm := M.hm; omega⟩⟩ (phiHat S) ∧
      0 < kappa1 S ∧ 0 < kappa3 S ∧ 0 < kappa4Sharp S ∧ 0 < kappa5Sharp S ∧
      0 < kappa6 S R_A ∧ 0 < kappa7Sharp S R_B ∧
      0 < 1 - rhoTildeA S R_A ∧ 0 < 1 - rhoTildeB S R_B ∧
      0 ≤ rho0A S ∧ 0 ≤ rho0B S ∧ 0 ≤ rhoTildeB S R_B ∧ 0 ≤ cB0 S R_B := by
  have hm := M.hm
  exact ⟨by exact_mod_cast (by omega : 0 < m), globalLip_pos (by omega) P,
    div_pos (lrBoundSharp_pos S R_A R_B hA hB) (Real.sqrt_pos.mpr zero_lt_two),
    @Matrix.maxVecEntry_pos_of_pos (Fin m) _ ⟨⟨0, by omega⟩⟩ _ (phiHat_pos S),
    kappa1_pos S, kappa3_pos S, kappa4Sharp_pos S, kappa5Sharp_pos S,
    kappa6_pos S R_A hA, kappa7Sharp_pos S R_B hB, sub_pos.mpr hA, sub_pos.mpr hB,
    rho0A_nonneg S, rho0B_nonneg S, rhoTildeB_nonneg S R_B, cB0_nonneg S R_B⟩

lemma convInitModelSpNum_nonneg (hA : rhoTildeA S R_A < 1) :
    0 ≤ convInitModelSpNum S R_A := by
  have hL : 0 < globalLip P := globalLip_pos (by have hm := M.hm; omega) P
  have hrA : 0 < 1 - rhoTildeA S R_A := sub_pos.mpr hA
  have hr0A := rho0A_nonneg S
  rw [convInitModelSpNum_def]
  positivity

lemma convInitModelLinNum_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < convInitModelLinNum S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  obtain ⟨hm0, hL, hH0, hphiMax, hk1, hk3, hk4s, hk5s, _, hk7s, hrA, hrB, hr0A, hr0B, hrtB,
      hcB⟩ := convNum_pos_facts S R_A R_B hA hB
  rw [convInitModelLinNum_def]; dsimp only
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

lemma convInitGTNum_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < convInitGTNum S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  obtain ⟨hm0, hL, hH0, hphiMax, hk1, hk3, _, _, hk6, _, hrA, hrB, hr0A, hr0B, hrtB, _⟩ :=
    convNum_pos_facts S R_A R_B hA hB
  rw [convInitGTNum_def]; dsimp only
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

lemma convSqNum_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < convSqNum S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  obtain ⟨hm0, hL, hH0, hphiMax, hk1, hk3, hk4s, hk5s, hk6, hk7s, hrA, hrB, hr0A, hr0B, hrtB,
      hcB⟩ := convNum_pos_facts S R_A R_B hA hB
  rw [convSqNum_def]; dsimp only
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (by positivity) (by positivity)) (by positivity)) (by positivity)

lemma convConstNum_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < convConstNum S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  obtain ⟨hm0, hL, hH0, hphiMax, hk1, hk3, _, _, hk6, hk7s, hrA, hrB, hr0A, hr0B, hrtB, hcB⟩ :=
    convNum_pos_facts S R_A R_B hA hB
  rw [convConstNum_def]; dsimp only
  exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

lemma convInitModelCoeff_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < convInitModelCoeff S R_A R_B Γ₂ Γ₃ := by
  rw [convInitModelCoeff_def]
  exact div_pos (add_pos_of_pos_of_nonneg (convInitModelLinNum_pos S R_A R_B hA hB)
    (div_nonneg (convInitModelSpNum_nonneg S R_A hA) (maxEta_nonneg S 0)))
    (qSharp_pos S R_B hB hΓ₂ hΓ₃)

lemma convInitGTCoeff_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < convInitGTCoeff S R_A R_B Γ₂ Γ₃ :=
  div_pos (convInitGTNum_pos S R_A R_B hA hB) (qSharp_pos S R_B hB hΓ₂ hΓ₃)

lemma convSqCoeff_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < convSqCoeff S R_A R_B Γ₂ Γ₃ :=
  div_pos (convSqNum_pos S R_A R_B hA hB) (qSharp_pos S R_B hB hΓ₂ hΓ₃)

lemma convConstCoeff_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 < convConstCoeff S R_A R_B Γ₂ Γ₃ :=
  div_pos (convConstNum_pos S R_A R_B hA hB) (qSharp_pos S R_B hB hΓ₂ hΓ₃)

lemma asymptoticGap_nonneg (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {Γ₂ Γ₃ : ℝ} (hΓ₂ : 1 < Γ₂) (hΓ₃ : 1 < Γ₃) :
    0 ≤ asymptoticGap G S R_A R_B Γ₂ Γ₃ := by
  have h1 := (convSqCoeff_pos S R_A R_B hA hB hΓ₂ hΓ₃).le
  have h2 := (convConstCoeff_pos S R_A R_B hA hB hΓ₂ hΓ₃).le
  have hs0 := avgSigma0Sq_nonneg S
  have hd0 := avgDelta0Sq_nonneg G S
  rw [asymptoticGap_def]
  positivity

/-- Resolvent domination bounds for the initial model/tracking consensus errors and cumulative
stochastic/diversity noise terms used in `Theorem 4.10`. -/
lemma resolvent_init_and_noise_bounds (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (hη : ∀ i, S.η 0 i < lrBoundSharp S R_A R_B / Real.sqrt 2) :
    let R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
    (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ consensusErrVec S 0 ≤
        (convInitModelSpNum S R_A + convInitModelLinNum S R_A R_B * maxEta S 0) *
          consensusErrVec S 0 0 +
          convInitGTNum S R_A R_B * maxEta S 0 * consensusErrVec S 0 1 ∧
      (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 + omega0Sharp G S 0 ≤
        (convSqNum S R_A R_B * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * maxEta S 0 ^ 2 +
          convConstNum S R_A R_B * (avgSigma0Sq S + 5 * avgDelta0Sq G S)) * maxEta S 0 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hL : 0 < globalLip P := globalLip_pos (by have hm := M.hm; omega) P
  have hphiMax := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S
  have hk4s := kappa4Sharp_pos S; have hk5s := kappa5Sharp_pos S
  have hk6 := kappa6_pos S R_A hA; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := sub_pos.mpr hA; have hrB := sub_pos.mpr hB
  have hr0A := rho0A_nonneg S; have hr0B := rho0B_nonneg S
  have hrtB := rhoTildeB_nonneg S R_B; have hcB := cB0_nonneg S R_B
  have hme_nn : 0 ≤ maxEta S 0 := maxEta_nonneg S 0
  have hmax_H0 : maxEta S 0 ≤ lrBoundSharp S R_A R_B / Real.sqrt 2 := by
    rw [maxEta_def, Matrix.maxVecEntry_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hη i).le
  set H0 := lrBoundSharp S R_A R_B / Real.sqrt 2
  have hH0_nn : 0 ≤ H0 := hme_nn.trans hmax_H0
  set phiMax := Matrix.maxVecEntry (phiHat S)
  set c01Zero := (globalLip P / 2) * rho0A S
  set c01Lin := (1 + 3 * rho0B S) / 2 * kappa1 S * phiMax +
    (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0
  set psi01Cap := c01Zero + c01Lin * H0
  set c02Lin := 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) + (globalLip P / 2) * kappa3 S * H0
  set d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  set r00 := 8 / (1 - rhoTildeA S R_A)
  set r11 := 16 / (1 - rhoTildeB S R_B)
  set r10 := 64 * d21 / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  set r01c := 64 * kappa6 S R_A * kappa3 S / ((1 - rhoTildeA S R_A) * (1 - rhoTildeB S R_B))
  set om1c := (m : ℝ) ^ 2 * kappa6 S R_A * kappa3 S
  set om2EtaCoeff := kappa7Sharp S R_B * kappa4Sharp S * om1c +
    (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S
  set om2Const := 4 * (m : ℝ) * kappa7Sharp S R_B + cB0 S R_B * (m : ℝ) ^ 2
  obtain ⟨hR_nn, hR00, hR11, hR10, hR01⟩ := finTwo_resolvent_bounds S R_A R_B hA hB hη
  set R := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - psiMatSharp S R_A R_B 0)⁻¹
  have hmpe : maxPhiEta S 0 ≤ phiMax * maxEta S 0 := maxPhiEta_le S 0
  have hpsi01_le : psi01Sharp S 0 ≤ c01Zero + c01Lin * maxEta S 0 := by
    rw [psi01Sharp_def]
    dsimp only [c01Zero, c01Lin]
    have h1 : (1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S 0 ≤
        (1 + 3 * rho0B S) / 2 * kappa1 S * (phiMax * maxEta S 0) :=
      mul_le_mul_of_nonneg_left hmpe (by positivity)
    have h2 : (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * maxEta S 0 ^ 2 ≤
        (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0 * maxEta S 0 := by
      calc (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * maxEta S 0 ^ 2
          = ((globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * maxEta S 0) * maxEta S 0 := by
            ring
        _ ≤ ((globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * H0) * maxEta S 0 := by
            gcongr
    linarith only [h1, h2, show (1 + 3 * rho0B S) / 2 * kappa1 S * (phiMax * maxEta S 0) +
        (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S 0 ^ 2) =
      (1 + 3 * rho0B S) / 2 * kappa1 S * (phiMax * maxEta S 0) + (globalLip P / 2) * rho0A S +
        (globalLip P / 2) * (m : ℝ) * kappa1 S * kappa3 S * maxEta S 0 ^ 2 by ring]
  have hpsi01_cap : psi01Sharp S 0 ≤ psi01Cap :=
    hpsi01_le.trans (by dsimp only [psi01Cap]; gcongr)
  have hpsi02_le : psi02Sharp S R_B 0 ≤ c02Lin * maxEta S 0 := by
    rw [psi02Sharp_def]
    dsimp only [c02Lin]
    have h1 : 3 * maxPhiEta S 0 * rhoTildeB S R_B / (2 * (m : ℝ)) ≤
        3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) * maxEta S 0 := by
      calc 3 * maxPhiEta S 0 * rhoTildeB S R_B / (2 * (m : ℝ))
          ≤ 3 * (phiMax * maxEta S 0) * rhoTildeB S R_B / (2 * (m : ℝ)) := by gcongr
        _ = 3 * phiMax * rhoTildeB S R_B / (2 * (m : ℝ)) * maxEta S 0 := by ring
    have h2 : (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2 ≤
        (globalLip P / 2) * kappa3 S * H0 * maxEta S 0 := by
      calc (globalLip P / 2) * kappa3 S * maxEta S 0 ^ 2
          = ((globalLip P / 2) * kappa3 S * maxEta S 0) * maxEta S 0 := by ring
        _ ≤ ((globalLip P / 2) * kappa3 S * H0) * maxEta S 0 := by gcongr
    linarith only [h1, h2]
  have hinit : (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ consensusErrVec S 0 ≤
      (convInitModelSpNum S R_A + convInitModelLinNum S R_A R_B * maxEta S 0) *
        consensusErrVec S 0 0 +
        convInitGTNum S R_A R_B * maxEta S 0 * consensusErrVec S 0 1 := by
    have hdot_eq : (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ consensusErrVec S 0 =
        (psi01Sharp S 0 * R 0 0 + psi02Sharp S R_B 0 * R 1 0) * consensusErrVec S 0 0 +
          (psi01Sharp S 0 * R 0 1 + psi02Sharp S R_B 0 * R 1 1) * consensusErrVec S 0 1 := by
      simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, psi0VecSharp_zero, psi0VecSharp_one]
    have hm1 : psi01Sharp S 0 * R 0 0 ≤ c01Zero * r00 + c01Lin * r00 * maxEta S 0 := by
      calc psi01Sharp S 0 * R 0 0
          ≤ (c01Zero + c01Lin * maxEta S 0) * r00 :=
            mul_le_mul hpsi01_le hR00 (hR_nn 0 0) (by dsimp [c01Zero, c01Lin]; positivity)
        _ = c01Zero * r00 + c01Lin * r00 * maxEta S 0 := by ring
    have hm2 : psi02Sharp S R_B 0 * R 1 0 ≤ c02Lin * r10 * maxEta S 0 := by
      calc psi02Sharp S R_B 0 * R 1 0
          ≤ (c02Lin * maxEta S 0) * r10 :=
            mul_le_mul hpsi02_le hR10 (hR_nn 1 0) (by dsimp [c02Lin]; positivity)
        _ = c02Lin * r10 * maxEta S 0 := by ring
    have h1 : psi01Sharp S 0 * R 0 1 ≤ psi01Cap * r01c * H0 * maxEta S 0 := by
      calc psi01Sharp S 0 * R 0 1
          ≤ psi01Cap * (r01c * maxEta S 0 ^ 2) :=
            mul_le_mul hpsi01_cap hR01 (hR_nn 0 1)
              (by dsimp [psi01Cap, c01Zero, c01Lin]; positivity)
        _ = (psi01Cap * r01c * maxEta S 0) * maxEta S 0 := by ring
        _ ≤ (psi01Cap * r01c * H0) * maxEta S 0 := by gcongr
    have h2 : psi02Sharp S R_B 0 * R 1 1 ≤ c02Lin * r11 * maxEta S 0 := by
      calc psi02Sharp S R_B 0 * R 1 1
          ≤ (c02Lin * maxEta S 0) * r11 :=
            mul_le_mul hpsi02_le hR11 (hR_nn 1 1) (by dsimp [c02Lin]; positivity)
        _ = c02Lin * r11 * maxEta S 0 := by ring
    have hmod_sp_eq : convInitModelSpNum S R_A = c01Zero * r00 := rfl
    have hmod_lin_eq : convInitModelLinNum S R_A R_B = c01Lin * r00 + c02Lin * r10 := by
      unfold convInitModelLinNum
      dsimp only [H0, phiMax, c01Lin, c02Lin, d21, r00, r10]
    have hinit_eq : convInitGTNum S R_A R_B = psi01Cap * r01c * H0 + c02Lin * r11 := by
      unfold convInitGTNum
      dsimp only [H0, phiMax, psi01Cap, c01Zero, c01Lin, c02Lin, r11, r01c]
    rw [hdot_eq, hmod_sp_eq, hmod_lin_eq, hinit_eq]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (consensusErrVec_nonneg S 0 0))
      (mul_le_mul_of_nonneg_right ?_ (consensusErrVec_nonneg S 0 1))
    · linarith only [hm1, hm2]
    · linarith only [h1, h2]
  set N0 := avgSigma0Sq S + 3 * avgDelta0Sq G S
  set N1 := avgSigma0Sq S + 5 * avgDelta0Sq G S
  have hN0_nn : 0 ≤ N0 := add_nonneg (avgSigma0Sq_nonneg S) (by linarith [avgDelta0Sq_nonneg G S])
  have hN0_le : N0 ≤ N1 := by
    dsimp only [N0, N1]; linarith [avgDelta0Sq_nonneg G S]
  have hN1_nn : 0 ≤ N1 := hN0_nn.trans hN0_le
  have hom1_eq : omega1 G S R_A 0 = om1c * N0 * maxEta S 0 ^ 2 := by
    rw [omega1_def]; dsimp only [om1c, N0]; ring
  have hom2_le : omega2Sharp G S R_A R_B 0 ≤
      om2Const * N1 + om2EtaCoeff * N0 * maxEta S 0 ^ 2 := by
    rw [omega2Sharp_def, hom1_eq]
    have hmix := avgMixed0_le G S
    change avgMixed0 G S ≤ N1 at hmix
    have hk47 : 0 ≤ 4 * (m : ℝ) * kappa7Sharp S R_B := by positivity
    calc kappa7Sharp S R_B * kappa4Sharp S * (om1c * N0 * maxEta S 0 ^ 2) +
          4 * (m : ℝ) * kappa7Sharp S R_B * avgMixed0 G S +
          (m : ℝ) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) * kappa7Sharp S R_B * kappa5Sharp S *
            kappa3 S * maxEta S 0 ^ 2 +
          cB0 S R_B * (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S)
        ≤ kappa7Sharp S R_B * kappa4Sharp S * (om1c * N0 * maxEta S 0 ^ 2) +
            4 * (m : ℝ) * kappa7Sharp S R_B * N1 +
            (m : ℝ) * N0 * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S 0 ^ 2 +
            cB0 S R_B * (m : ℝ) ^ 2 * N1 := by gcongr
      _ = om2Const * N1 + om2EtaCoeff * N0 * maxEta S 0 ^ 2 := by
          dsimp only [om2Const, om2EtaCoeff]; ring
  have hnoise_split : (psi0VecSharp S R_B 0 ᵥ* R) ⬝ᵥ omegaVecSharp G S R_A R_B 0 =
      psi01Sharp S 0 * R 0 0 * omega1 G S R_A 0 +
      psi02Sharp S R_B 0 * R 1 0 * omega1 G S R_A 0 +
      psi01Sharp S 0 * R 0 1 * omega2Sharp G S R_A R_B 0 +
      psi02Sharp S R_B 0 * R 1 1 * omega2Sharp G S R_A R_B 0 := by
    simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, psi0VecSharp_zero, psi0VecSharp_one,
      omegaVecSharp_zero, omegaVecSharp_one]
    ring
  have hp1 : psi01Sharp S 0 * R 0 0 * omega1 G S R_A 0 ≤
      (c01Lin * r00 * om1c * N0 * maxEta S 0 ^ 2 + c01Zero * r00 * om1c * H0 * N1) *
        maxEta S 0 := by
    have hmul : psi01Sharp S 0 * R 0 0 ≤ (c01Zero + c01Lin * maxEta S 0) * r00 :=
      mul_le_mul hpsi01_le hR00 (hR_nn 0 0) (by dsimp [c01Zero, c01Lin]; positivity)
    calc psi01Sharp S 0 * R 0 0 * omega1 G S R_A 0
        ≤ (c01Zero + c01Lin * maxEta S 0) * r00 * (om1c * N0 * maxEta S 0 ^ 2) := by
          rw [← hom1_eq]; exact mul_le_mul_of_nonneg_right hmul (omega1_nonneg G S R_A hA 0)
      _ = (c01Lin * r00 * om1c * N0 * maxEta S 0 ^ 2 +
            c01Zero * r00 * om1c * maxEta S 0 * N0) * maxEta S 0 := by ring
      _ ≤ (c01Lin * r00 * om1c * N0 * maxEta S 0 ^ 2 +
            c01Zero * r00 * om1c * H0 * N1) * maxEta S 0 := by
          dsimp [c01Zero, c01Lin, r00, om1c]; gcongr
  have hp2 : psi02Sharp S R_B 0 * R 1 0 * omega1 G S R_A 0 ≤
      (c02Lin * r10 * om1c * N0 * maxEta S 0 ^ 2) * maxEta S 0 := by
    have hmul : psi02Sharp S R_B 0 * R 1 0 ≤ (c02Lin * maxEta S 0) * r10 :=
      mul_le_mul hpsi02_le hR10 (hR_nn 1 0) (by dsimp [c02Lin]; positivity)
    calc psi02Sharp S R_B 0 * R 1 0 * omega1 G S R_A 0
        ≤ (c02Lin * maxEta S 0) * r10 * (om1c * N0 * maxEta S 0 ^ 2) := by
          rw [← hom1_eq]; exact mul_le_mul_of_nonneg_right hmul (omega1_nonneg G S R_A hA 0)
      _ = (c02Lin * r10 * om1c * N0 * maxEta S 0 ^ 2) * maxEta S 0 := by ring
  have hp3 : psi01Sharp S 0 * R 0 1 * omega2Sharp G S R_A R_B 0 ≤
      (psi01Cap * r01c * om2EtaCoeff * H0 * N0 * maxEta S 0 ^ 2 +
        psi01Cap * r01c * om2Const * H0 * N1) * maxEta S 0 := by
    have hmul : psi01Sharp S 0 * R 0 1 ≤ psi01Cap * (r01c * maxEta S 0 ^ 2) :=
      mul_le_mul hpsi01_cap hR01 (hR_nn 0 1) (by dsimp [psi01Cap, c01Zero, c01Lin]; positivity)
    have hnn_lhs : 0 ≤ psi01Cap * (r01c * maxEta S 0 ^ 2) := by
      dsimp [psi01Cap, c01Zero, c01Lin, r01c]; positivity
    calc psi01Sharp S 0 * R 0 1 * omega2Sharp G S R_A R_B 0
        ≤ (psi01Cap * (r01c * maxEta S 0 ^ 2)) *
            (om2Const * N1 + om2EtaCoeff * N0 * maxEta S 0 ^ 2) :=
          mul_le_mul hmul hom2_le (omega2Sharp_nonneg G S R_A R_B hA hB 0) hnn_lhs
      _ = (psi01Cap * r01c * om2EtaCoeff * maxEta S 0 * N0 * maxEta S 0 ^ 2 +
            psi01Cap * r01c * om2Const * maxEta S 0 * N1) * maxEta S 0 := by ring
      _ ≤ (psi01Cap * r01c * om2EtaCoeff * H0 * N0 * maxEta S 0 ^ 2 +
            psi01Cap * r01c * om2Const * H0 * N1) * maxEta S 0 := by
          dsimp [psi01Cap, c01Zero, c01Lin, r01c, om2EtaCoeff, om2Const, om1c]; gcongr
  have hp4 : psi02Sharp S R_B 0 * R 1 1 * omega2Sharp G S R_A R_B 0 ≤
      (c02Lin * r11 * om2EtaCoeff * N0 * maxEta S 0 ^ 2 +
        c02Lin * r11 * om2Const * N1) * maxEta S 0 := by
    have hmul : psi02Sharp S R_B 0 * R 1 1 ≤ (c02Lin * maxEta S 0) * r11 :=
      mul_le_mul hpsi02_le hR11 (hR_nn 1 1) (by dsimp [c02Lin]; positivity)
    have hnn_lhs : 0 ≤ (c02Lin * maxEta S 0) * r11 := by dsimp [c02Lin, r11]; positivity
    calc psi02Sharp S R_B 0 * R 1 1 * omega2Sharp G S R_A R_B 0
        ≤ ((c02Lin * maxEta S 0) * r11) * (om2Const * N1 + om2EtaCoeff * N0 * maxEta S 0 ^ 2) :=
          mul_le_mul hmul hom2_le (omega2Sharp_nonneg G S R_A R_B hA hB 0) hnn_lhs
      _ = (c02Lin * r11 * om2EtaCoeff * N0 * maxEta S 0 ^ 2 +
            c02Lin * r11 * om2Const * N1) * maxEta S 0 := by ring
  have hme_sq : maxEta S 0 ^ 2 ≤ H0 * maxEta S 0 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hmax_H0 hme_nn
  have hp0 : omega0Sharp G S 0 ≤
      (((m : ℝ) / 2 * (1 + 3 * rho0B S) * phiMax +
        (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * H0) * N1) * maxEta S 0 := by
    rw [omega0Sharp_def]
    change (m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S 0 * N0 +
        (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S 0 ^ 2 * N0 ≤ _
    calc (m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S 0 * N0 +
          (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S 0 ^ 2 * N0
        ≤ (m : ℝ) / 2 * (1 + 3 * rho0B S) * (phiMax * maxEta S 0) * N1 +
            (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * (H0 * maxEta S 0) * N1 := by gcongr
      _ = (((m : ℝ) / 2 * (1 + 3 * rho0B S) * phiMax +
            (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * H0) * N1) * maxEta S 0 := by ring
  refine ⟨hinit, ?_⟩
  rw [hnoise_split]
  have hrhs_eq : (convSqNum S R_A R_B * N0 * maxEta S 0 ^ 2 +
        convConstNum S R_A R_B * N1) * maxEta S 0 =
      (c01Lin * r00 * om1c * N0 * maxEta S 0 ^ 2 + c01Zero * r00 * om1c * H0 * N1) *
        maxEta S 0 +
      (c02Lin * r10 * om1c * N0 * maxEta S 0 ^ 2) * maxEta S 0 +
      (psi01Cap * r01c * om2EtaCoeff * H0 * N0 * maxEta S 0 ^ 2 +
        psi01Cap * r01c * om2Const * H0 * N1) * maxEta S 0 +
      (c02Lin * r11 * om2EtaCoeff * N0 * maxEta S 0 ^ 2 + c02Lin * r11 * om2Const * N1) *
        maxEta S 0 +
      (((m : ℝ) / 2 * (1 + 3 * rho0B S) * phiMax +
        (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * H0) * N1) * maxEta S 0 := by
    unfold convSqNum convConstNum
    dsimp only [H0, phiMax, c01Zero, c01Lin, psi01Cap, c02Lin, d21, r00, r11, r10, r01c, om1c,
      om2EtaCoeff, om2Const]
    ring
  rw [hrhs_eq]
  linarith only [hp1, hp2, hp3, hp4, hp0]

end ConvergenceCoefficients

end

end Papers.arxiv_2602_00791
