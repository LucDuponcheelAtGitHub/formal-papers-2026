module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea P. Hernandez, Michael Ibrahim, Nagi
   Gebraeel, "Private and Distributionally Robust Federated Multiclass Classification",
   arXiv:2610.13631 (v1), https://arxiv.org/abs/2610.13631v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13631.MeasurableSubgradient

import PaperLib.InformationTheory.Renyi.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Differential Privacy Guarantees for DP-Fed DRO

Formalizes Section 5 and Appendices A.2,
A.3, and A.6 of
`arXiv:2610.13631v1` (*"Private and Distributionally Robust Federated Multiclass Classification"*):

1. **Sensitivities and calibrated Gaussian noise scales** (exported from
   `Papers.arxiv_2610_13631.MeasurableSubgradient`):
   `clientSensitivityM`, `clientSensitivityLam`, `sigmaM`, `sigmaLam`, `composedPrivacyEps`,
   and the `L`-normalized local dataset sample subtype `NormalizedSample`.
2. **Local update sensitivity bounds**:
   - `dpClientUpdateM_sensitivity_le` (Lemma 1): Frobenius-norm
     sensitivity bound `2 * √2 * L / (N_g * (ρ + 1 / η_g))` for `dpClientUpdateM`.
   - `dpClientUpdateLam_sensitivity_le` (Lemma 2): scalar
     sensitivity bound `κ * ν_g / N_g` for `dpClientUpdateLam`.
3. **Single-round Gaussian mechanisms and repaired Theorem 1**:
   - `dpClientMMechanism`, `dpClientLamMechanism`, `dpClientJointMechanism`: single-round
     Gaussian mechanisms perturbing `dpClientUpdateM` and `dpClientUpdateLam`.
   - `isApproxIndistinguishable_dpClientM`, `isDifferentiallyPrivate_dpClientM`,
     `isDifferentiallyPrivate_dpClientLam`, `isDifferentiallyPrivate_dpClientLam_normalized`,
     `isApproxIndistinguishable_dpClientJoint`, `isDifferentiallyPrivate_dpClientJoint`:
     repaired per-round `(ε_M, δ_M)`-, `(ε_lam, δ_lam)`-, and joint differential privacy under the
     standard Gaussian mechanism regime `ε_M, ε_lam ∈ (0, 1]` and `δ_M, δ_lam ∈ (0, 1)`
     (including zero-noise boundary cases `L = 0` and `κ * ν_g = 0`).
   - `not_dp_client_update_lam_large_eps` and `not_dp_client_update_M_large_eps`: explicit
     counterexamples on genuine normalized datasets demonstrating that Theorem 1 in
     `arXiv:2610.13631v1` fails when `ε_lam > 1` or `ε_M > 1`.
4. **Adaptive $T$-round moments accountant composition (Theorem 2)**:
   - `measurable_dpClientUpdateM`, `dpClientPrefixState` (exported from `MeasurableSubgradient`),
     `dpClientRoundKernel`, `dpClientAdaptiveChain`: $T$-round adaptive Markov-kernel chain running
     directly on `dpClientUpdateM` and `dpClientUpdateLam`, tracking `(M̃_g^t, λ̃_g^t)`, recursive
     Bertsekas dual multiplier `τ_g^t`, and measurable server broadcasts `(M^{t-1}, μ_g^{t-1})`.
   - `dpClientRoundKernel_zero_eq_dpClientJointMechanism` and
     `dpClientAdaptiveChain_one_snd_eq_dpClientJointMechanism`: exact round-`0` / `T = 1`
     identification with `dpClientJointMechanism`.
   - `isApproxIndistinguishable_dpClientAdaptiveChain`,
     `isDifferentiallyPrivate_dpClientAdaptiveChain`: `(ε_bar, δ_bar)`-differential privacy across
     all `ε_M, ε_lam > 0` and `δ, δ_bar ∈ (0, 1]` with
     `ε_bar = composedPrivacyEps T ε_M ε_lam δ δ_bar`.
   - `privacyGuarantees_nonvacuity_witness`: concrete multi-round witness instantiating both
     single-round privacy and `T = 2` adaptive moments-accountant composition.

## Main declarations

- `Papers.arxiv_2610_13631.dpClientUpdateM_sensitivity_le`,
  `Papers.arxiv_2610_13631.dpClientUpdateLam_sensitivity_le`.
- `Papers.arxiv_2610_13631.dpClientMMechanism`,
  `Papers.arxiv_2610_13631.dpClientLamMechanism`,
  `Papers.arxiv_2610_13631.dpClientJointMechanism`,
  `Papers.arxiv_2610_13631.isApproxIndistinguishable_dpClientM`,
  `Papers.arxiv_2610_13631.isDifferentiallyPrivate_dpClientM`,
  `Papers.arxiv_2610_13631.isDifferentiallyPrivate_dpClientLam`,
  `Papers.arxiv_2610_13631.isDifferentiallyPrivate_dpClientLam_normalized`,
  `Papers.arxiv_2610_13631.isApproxIndistinguishable_dpClientJoint`,
  `Papers.arxiv_2610_13631.isDifferentiallyPrivate_dpClientJoint`.
- `Papers.arxiv_2610_13631.not_dp_client_update_lam_large_eps`,
  `Papers.arxiv_2610_13631.not_dp_client_update_M_large_eps`.
- `Papers.arxiv_2610_13631.dpClientRoundKernel`,
  `Papers.arxiv_2610_13631.dpClientAdaptiveChain`,
  `Papers.arxiv_2610_13631.dpClientRoundKernel_zero_eq_dpClientJointMechanism`,
  `Papers.arxiv_2610_13631.dpClientAdaptiveChain_one_snd_eq_dpClientJointMechanism`,
  `Papers.arxiv_2610_13631.isApproxIndistinguishable_dpClientAdaptiveChain`,
  `Papers.arxiv_2610_13631.isDifferentiallyPrivate_dpClientAdaptiveChain`,
  `Papers.arxiv_2610_13631.privacyGuarantees_nonvacuity_witness`.

## Source correspondence

- `main.tex`, Section 5 (lines 384–513), Lemma 1 (lines 388–401, Appendix A.2
  lines 927–1013), Lemma 2 (lines 406–424, Appendix A.3 lines 1015–1088), Theorem 1
  (lines 431–470), and Theorem 2 (lines 484–511, Appendix A.6 lines 2084–2601).

## Formalization Notes

- Theorem 1 (lines 431–470 of `arXiv:2610.13631v1`) states
  `(ε_M, δ_M)`- and `(ε_lam, δ_lam)`-differential privacy for the standard calibrated Gaussian noise
  scales `σ_{M,g}` and `σ_{lam,g}` while omitting the Dwork–Roth Theorem 3.22 regime assumptions
  `ε_M ≤ 1` and `ε_lam ≤ 1` (together with `δ_M < 1` and `δ_lam < 1`). As shown in
  `not_dp_client_update_lam_large_eps` and `not_dp_client_update_M_large_eps`, both conclusions
  fail at `ε = 5, δ = 1/2` on explicit normalized datasets. Notice that Theorem 2 uses Rényi
  divergence moments rather than per-round `(ε, δ)`
  composition and remains valid for all `ε_M, ε_lam > 0` and `δ, δ_bar ∈ (0, 1]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2610_13631

/-! ### 1. Local update sensitivity bounds (Lemmas 1 and 2) -/

section SensitivityLemmas

private lemma subgradNonsmoothM_eq {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (tau_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    subgradNonsmoothM e κ γ samples tau_g M_g lam_g =
      (N_g : ℝ)⁻¹ • ∑ n : Fin N_g,
        subgradRobustLossM e κ M_g (samples n).1 (samples n).2 lam_g +
      subgradBertsekasM e γ tau_g M_g lam_g := rfl

private lemma subgradNonsmoothLam_eq {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (tau_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    subgradNonsmoothLam e κ γ samples tau_g M_g lam_g =
      (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g +
      subgradBertsekasLam e γ tau_g M_g lam_g := rfl

private lemma subgradRobustLossLam_eq {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g : ℝ) :
    subgradRobustLossLam e κ M_g x_n y_n lam_g =
      if oneHotLabel (robustLossActivePair e κ M_g x_n y_n lam_g).1 = y_n then 0 else -κ := rfl

private lemma subgradRobustLossM_eq {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g : ℝ) :
    subgradRobustLossM e κ M_g x_n y_n lam_g =
      Matrix.vecMulVec
        (oneHotLabel (robustLossActivePair e κ M_g x_n y_n lam_g).2 -
          oneHotLabel (robustLossActivePair e κ M_g x_n y_n lam_g).1).ofLp
        (e x_n) := rfl

private lemma subgradBertsekasM_eq {K P : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ tau_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    subgradBertsekasM e γ tau_g M_g lam_g =
      (max 0 (tau_g + γ * (dualNormPenalty e M_g - lam_g))) • subgradDualNormPenalty e M_g := rfl

/-- **Lemma 1**: Frobenius sensitivity of the proximal linearized
local model update `dpClientUpdateM` under single-sample dataset replacement when all feature
vectors satisfy `‖e x_n‖_2 ≤ L`. -/
theorem dpClientUpdateM_sensitivity_le {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ : ℝ) {ρ η_g L : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g)
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (hD : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L)
    (hD' : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L)
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    ‖dpClientUpdateM e κ γ ρ η_g D_g M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev -
        dpClientUpdateM e κ γ ρ η_g D_g' M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev‖ ≤
      clientSensitivityM L N_g ρ η_g := by
  obtain ⟨j, hj⟩ := (InformationTheory.adjacentDatasets_iff D_g D_g').mp hadj
  let g : Fin N_g → Matrix (Fin K) (Fin P) ℝ :=
    fun n ↦ subgradRobustLossM e κ M_tilde_prev (D_g n).1 (D_g n).2 lam_tilde_prev
  let g' : Fin N_g → Matrix (Fin K) (Fin P) ℝ :=
    fun n ↦ subgradRobustLossM e κ M_tilde_prev (D_g' n).1 (D_g' n).2 lam_tilde_prev
  let b : Matrix (Fin K) (Fin P) ℝ :=
    -subgradBertsekasM e γ tau_prev M_tilde_prev lam_tilde_prev +
      ρ • (M_prev - mu_prev) + η_g⁻¹ • M_tilde_prev
  have h1 : dpClientUpdateM e κ γ ρ η_g D_g M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev =
      (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g n) + b) := by
    rw [dpClientUpdateM_def, subgradNonsmoothM_eq]; congr 1; dsimp [b]; abel
  have h2 : dpClientUpdateM e κ γ ρ η_g D_g' M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev =
      (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g' n) + b) := by
    rw [dpClientUpdateM_def, subgradNonsmoothM_eq]; congr 1; dsimp [b]; abel
  rw [h1, h2]
  exact matrix_update_sensitivity_of_subgrad_bound g g' b hρ hη
    ⟨j, fun n hn ↦ by simp [g, g', hj n hn]⟩
    (fun n ↦ norm_subgradRobustLossM_le_of_norm_le e κ M_tilde_prev
      (D_g n).1 (D_g n).2 lam_tilde_prev L (hD n))
    (fun n ↦ norm_subgradRobustLossM_le_of_norm_le e κ M_tilde_prev
      (D_g' n).1 (D_g' n).2 lam_tilde_prev L (hD' n))

/-- **Lemma 2**: Scalar sensitivity of the proximal linearized
local DRO variable update `dpClientUpdateLam` under single-sample dataset replacement. -/
theorem dpClientUpdateLam_sensitivity_le {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ν_g : ℝ} (hν : 0 ≤ ν_g)
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    |dpClientUpdateLam e r_g κ γ ν_g D_g M_tilde_prev lam_tilde_prev tau_prev -
        dpClientUpdateLam e r_g κ γ ν_g D_g' M_tilde_prev lam_tilde_prev tau_prev| ≤
      clientSensitivityLam κ ν_g N_g := by
  obtain ⟨j, hj⟩ := (InformationTheory.adjacentDatasets_iff D_g D_g').mp hadj
  let g : Fin N_g → ℝ :=
    fun n ↦ subgradRobustLossLam e κ M_tilde_prev (D_g n).1 (D_g n).2 lam_tilde_prev
  let g' : Fin N_g → ℝ :=
    fun n ↦ subgradRobustLossLam e κ M_tilde_prev (D_g' n).1 (D_g' n).2 lam_tilde_prev
  have hsum_eq : (∑ n : Fin N_g, (g n - g' n)) = g j - g' j :=
    Finset.sum_eq_single j (fun n _ hn ↦ by dsimp [g, g']; rw [hj n hn, sub_self])
      (fun hmem ↦ absurd (Finset.mem_univ j) hmem)
  have hdiff :
      dpClientUpdateLam e r_g κ γ ν_g D_g M_tilde_prev lam_tilde_prev tau_prev -
          dpClientUpdateLam e r_g κ γ ν_g D_g' M_tilde_prev lam_tilde_prev tau_prev =
        -(ν_g * (N_g : ℝ)⁻¹) * (g j - g' j) := by
    rw [dpClientUpdateLam_def, dpClientUpdateLam_def,
      subgradNonsmoothLam_eq, subgradNonsmoothLam_eq]
    calc (lam_tilde_prev - ν_g * (r_g + ((N_g : ℝ)⁻¹ * ∑ n : Fin N_g, g n +
            subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev))) -
          (lam_tilde_prev - ν_g * (r_g + ((N_g : ℝ)⁻¹ * ∑ n : Fin N_g, g' n +
            subgradBertsekasLam e γ tau_prev M_tilde_prev lam_tilde_prev)))
        = -(ν_g * (N_g : ℝ)⁻¹) * ∑ n : Fin N_g, (g n - g' n) := by rw [Finset.sum_sub_distrib]; ring
      _ = -(ν_g * (N_g : ℝ)⁻¹) * (g j - g' j) := by rw [hsum_eq]
  obtain ⟨hgj_lo, hgj_hi⟩ :=
    subgradRobustLossLam_mem_Icc e hκ M_tilde_prev (D_g j).1 (D_g j).2 lam_tilde_prev
  obtain ⟨hgj'_lo, hgj'_hi⟩ :=
    subgradRobustLossLam_mem_Icc e hκ M_tilde_prev (D_g' j).1 (D_g' j).2 lam_tilde_prev
  have hsub_abs : |g j - g' j| ≤ κ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcoef_nonneg : 0 ≤ ν_g * (N_g : ℝ)⁻¹ := mul_nonneg hν (inv_nonneg.mpr (Nat.cast_nonneg N_g))
  calc |dpClientUpdateLam e r_g κ γ ν_g D_g M_tilde_prev lam_tilde_prev tau_prev -
          dpClientUpdateLam e r_g κ γ ν_g D_g' M_tilde_prev lam_tilde_prev tau_prev|
      = (ν_g * (N_g : ℝ)⁻¹) * |g j - g' j| := by
          rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hcoef_nonneg]
    _ ≤ (ν_g * (N_g : ℝ)⁻¹) * κ := mul_le_mul_of_nonneg_left hsub_abs hcoef_nonneg
    _ = clientSensitivityLam κ ν_g N_g := by rw [clientSensitivityLam_def]; ring

end SensitivityLemmas

/-! ### 2. Single-round Gaussian mechanisms and repaired Theorem 1 -/

section SingleRoundPrivacy

private lemma isDifferentiallyPrivate_normalized {K P N_g : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (L : ℝ)
    {α : Type*} [MeasurableSpace α]
    (M : (Fin N_g → E × EuclideanSpace ℝ (Fin K)) → Measure α) {ε δ : ℝ}
    (hM : ∀ D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K),
      InformationTheory.AdjacentDatasets D_g D_g' →
      (∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L) →
      (∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L) →
      InformationTheory.IsApproxIndistinguishable ε δ (M D_g) (M D_g')) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → NormalizedSample e L K ↦ M (fun n ↦ (D_g n).1)) ε δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro D_g D_g' hadj
  obtain ⟨j, hj⟩ := (InformationTheory.adjacentDatasets_iff D_g D_g').mp hadj
  exact hM _ _
    ((InformationTheory.adjacentDatasets_iff _ _).mpr
      ⟨j, fun n hn ↦ congrArg Subtype.val (hj n hn)⟩)
    (fun n ↦ (D_g n).2) (fun n ↦ (D_g' n).2)

/-- Single-round Gaussian mechanism releasing the perturbed local model matrix
`M̃_g^t = M_g^t + ξ_g^t`, where `ξ_g^t ~ N(0, σ_{M,g}^2 I_{KP})`. -/
@[expose] noncomputable def dpClientMMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ_M : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    Measure (Matrix (Fin K) (Fin P) ℝ) :=
  let σ_M := sigmaM L N_g ρ η_g ε_M δ_M
  let μ_M := (matrixFrobeniusEquiv K P).symm
    (dpClientUpdateM e κ γ ρ η_g D_g M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
  (multivariateGaussian μ_M ((σ_M ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))).map
    (matrixFrobeniusEquiv K P)

instance isProbabilityMeasure_dpClientMMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ_M : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    IsProbabilityMeasure (dpClientMMechanism e κ γ ρ η_g L ε_M δ_M D_g
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev) := by
  dsimp only [dpClientMMechanism]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_matrixFrobeniusEquiv K P).aemeasurable).mpr inferInstance

/-- Single-round Gaussian mechanism releasing the perturbed local DRO dual variable
`λ̃_g^t = λ_g^t + ζ_g^t`, where `ζ_g^t ~ N(0, σ_{λ,g}^2)`. -/
@[expose] noncomputable def dpClientLamMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g ε_lam δ_lam : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) : Measure ℝ :=
  let σ_lam := sigmaLam κ ν_g N_g ε_lam δ_lam
  let μ_lam := dpClientUpdateLam e r_g κ γ ν_g D_g M_tilde_prev lam_tilde_prev tau_prev
  gaussianReal μ_lam ⟨σ_lam ^ 2, sq_nonneg σ_lam⟩

instance isProbabilityMeasure_dpClientLamMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g ε_lam δ_lam : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    IsProbabilityMeasure
      (dpClientLamMechanism e r_g κ γ ν_g ε_lam δ_lam D_g M_tilde_prev lam_tilde_prev tau_prev) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _

/-- Joint single-round independent Gaussian release `(M̃_g^t, λ̃_g^t)` at iteration `t`. -/
@[expose] noncomputable def dpClientJointMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M δ_M ε_lam δ_lam : ℝ)
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    Measure (ClientRoundOutput K P) :=
  (dpClientMMechanism e κ γ ρ η_g L ε_M δ_M D_g
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev).prod
    (dpClientLamMechanism e r_g κ γ ν_g ε_lam δ_lam D_g M_tilde_prev lam_tilde_prev tau_prev)

/-- **Repaired Theorem 1 (Primal Matrix Part, pairwise on normalized raw datasets)**: for
`0 < ε_M ≤ 1` and `0 < δ_M < 1`, adjacent local datasets with `‖e x_n‖_2 ≤ L` yield
`(ε_M, δ_M)`-indistinguishable perturbed matrix releases `dpClientMMechanism`. -/
theorem isApproxIndistinguishable_dpClientM {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ : ℝ) {ρ η_g L ε_M δ_M : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g)
    (hε0 : 0 < ε_M) (hε1 : ε_M ≤ 1) (hδ0 : 0 < δ_M) (hδ1 : δ_M < 1)
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (hD : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L)
    (hD' : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L)
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    InformationTheory.IsApproxIndistinguishable ε_M δ_M
      (dpClientMMechanism e κ γ ρ η_g L ε_M δ_M D_g
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
      (dpClientMMechanism e κ γ ρ η_g L ε_M δ_M D_g'
        M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev) := by
  have hsens := dpClientUpdateM_sensitivity_le e κ γ hρ hη hadj hD hD'
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  have hnorm :
      ‖(matrixFrobeniusEquiv K P).symm
          (dpClientUpdateM e κ γ ρ η_g D_g M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev) -
        (matrixFrobeniusEquiv K P).symm
          (dpClientUpdateM e κ γ ρ η_g D_g'
            M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)‖ ≤
        clientSensitivityM L N_g ρ η_g := by
    rw [← map_sub, (matrixFrobeniusEquiv K P).symm.norm_map]; exact hsens
  exact (InformationTheory.isApproxIndistinguishable_isotropicMultivariateGaussian
    _ _ (clientSensitivityM L N_g ρ η_g) ε_M δ_M (sigmaM L N_g ρ η_g ε_M δ_M)
    hnorm hε0 hε1 hδ0 hδ1 (le_refl _)).map (measurable_matrixFrobeniusEquiv K P)

/-- **Repaired Theorem 1 (Primal Matrix Part, full `IsDifferentiallyPrivate` on normalized
datasets)**: `dpClientMMechanism` is `(ε_M, δ_M)`-differentially private on
`Fin N_g → NormalizedSample e L K`. -/
theorem isDifferentiallyPrivate_dpClientM {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ : ℝ) {ρ η_g L ε_M δ_M : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g)
    (hε0 : 0 < ε_M) (hε1 : ε_M ≤ 1) (hδ0 : 0 < δ_M) (hδ1 : δ_M < 1)
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → NormalizedSample e L K ↦
        dpClientMMechanism e κ γ ρ η_g L ε_M δ_M (fun n ↦ (D_g n).1)
          M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
      ε_M δ_M :=
  isDifferentiallyPrivate_normalized e L _ fun _ _ hadj hD hD' ↦
    isApproxIndistinguishable_dpClientM e κ γ hρ hη hε0 hε1 hδ0 hδ1 hadj hD hD'
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev

/-- **Repaired Theorem 1 (Dual DRO Variable Part)**: for `0 ≤ κ`, `0 ≤ ν_g`, `0 < ε_lam ≤ 1`,
and `0 < δ_lam < 1`, `dpClientLamMechanism` is `(ε_lam, δ_lam)`-differentially private. -/
theorem isDifferentiallyPrivate_dpClientLam {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ν_g : ℝ} (hν : 0 ≤ ν_g)
    {ε_lam δ_lam : ℝ} (hε0 : 0 < ε_lam) (hε1 : ε_lam ≤ 1) (hδ0 : 0 < δ_lam) (hδ1 : δ_lam < 1)
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K) ↦
        dpClientLamMechanism e r_g κ γ ν_g ε_lam δ_lam D_g M_tilde_prev lam_tilde_prev tau_prev)
      ε_lam δ_lam := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro D_g D_g' hadj
  exact InformationTheory.isApproxIndistinguishable_gaussianReal_calibrated _ _
    (clientSensitivityLam κ ν_g N_g) ε_lam δ_lam (sigmaLam κ ν_g N_g ε_lam δ_lam)
    (dpClientUpdateLam_sensitivity_le e r_g hκ γ hν hadj M_tilde_prev lam_tilde_prev tau_prev)
    hε0 hε1 hδ0 hδ1 (le_refl _)

/-- Corollary of `isDifferentiallyPrivate_dpClientLam` restricted to `NormalizedSample e L K`. -/
theorem isDifferentiallyPrivate_dpClientLam_normalized {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (L r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ν_g : ℝ} (hν : 0 ≤ ν_g)
    {ε_lam δ_lam : ℝ} (hε0 : 0 < ε_lam) (hε1 : ε_lam ≤ 1) (hδ0 : 0 < δ_lam) (hδ1 : δ_lam < 1)
    (M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev tau_prev : ℝ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → NormalizedSample e L K ↦
        dpClientLamMechanism e r_g κ γ ν_g ε_lam δ_lam (fun n ↦ (D_g n).1)
          M_tilde_prev lam_tilde_prev tau_prev)
      ε_lam δ_lam :=
  isDifferentiallyPrivate_normalized e L _ fun _ _ hadj _ _ ↦
    (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
      (isDifferentiallyPrivate_dpClientLam (N_g := N_g) e r_g hκ γ hν hε0 hε1 hδ0 hδ1
        M_tilde_prev lam_tilde_prev tau_prev) _ _ hadj

private lemma isApproxIndistinguishable_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {ε₁ δ₁ ε₂ δ₂ : ℝ} {P₁ Q₁ : Measure X} {P₂ Q₂ : Measure Y}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h₁ : InformationTheory.IsApproxIndistinguishable ε₁ δ₁ P₁ Q₁)
    (h₂ : InformationTheory.IsApproxIndistinguishable ε₂ δ₂ P₂ Q₂) :
    InformationTheory.IsApproxIndistinguishable (ε₁ + ε₂) (Real.exp ε₁ * δ₂ + δ₁)
      (P₁.prod P₂) (Q₁.prod Q₂) := by
  have hswap : ∀ {A : Measure X} {B C : Measure Y}
      [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C],
      InformationTheory.IsApproxIndistinguishable ε₂ δ₂ B C →
      InformationTheory.IsApproxIndistinguishable ε₂ δ₂ (A.prod B) (A.prod C) := by
    intro A B C _ _ _ hBC
    have hprod := (hBC.prod_right_prob A).map measurable_swap
    simpa [Measure.prod_swap] using hprod
  refine (InformationTheory.isApproxIndistinguishable_iff_forall _ _ _ _).mpr fun E hE ↦ ?_
  have h1f := ((h₁.prod_right_prob P₂).approxIndistinguishableReal hE).1
  have h2f := ((hswap h₂ (A := Q₁)).approxIndistinguishableReal hE).1
  have h1b := ((h₁.symm.prod_right_prob Q₂).approxIndistinguishableReal hE).1
  have h2b := ((hswap h₂.symm (A := P₁)).approxIndistinguishableReal hE).1
  exact ⟨InformationTheory.le_exp_add_mul_add_of_le h1f h2f,
    InformationTheory.le_exp_add_mul_add_of_le h1b h2b⟩

/-- **Repaired Theorem 1 (Joint Single-Round Privacy, pairwise)**: for `0 < ε_M, ε_lam ≤ 1`
and `0 < δ_M, δ_lam < 1`, the joint release `dpClientJointMechanism` of `(M̃_g^t, λ̃_g^t)` is
`(ε_M + ε_lam, Real.exp ε_M * δ_lam + δ_M)`-indistinguishable on `L`-normalized local datasets. -/
theorem isApproxIndistinguishable_dpClientJoint {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ρ η_g ν_g L ε_M δ_M ε_lam δ_lam : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 ≤ ν_g)
    (hεM0 : 0 < ε_M) (hεM1 : ε_M ≤ 1) (hδM0 : 0 < δ_M) (hδM1 : δ_M < 1)
    (hεL0 : 0 < ε_lam) (hεL1 : ε_lam ≤ 1) (hδL0 : 0 < δ_lam) (hδL1 : δ_lam < 1)
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (hD : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L)
    (hD' : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L)
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    InformationTheory.IsApproxIndistinguishable (ε_M + ε_lam) (Real.exp ε_M * δ_lam + δ_M)
      (dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M δ_M ε_lam δ_lam
        D_g M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
      (dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M δ_M ε_lam δ_lam
        D_g' M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev) := by
  have hM := isApproxIndistinguishable_dpClientM e κ γ hρ hη hεM0 hεM1 hδM0 hδM1 hadj hD hD'
    M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev
  have hlam := ((InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
    (isDifferentiallyPrivate_dpClientLam (N_g := N_g) e r_g hκ γ hν hεL0 hεL1 hδL0 hδL1
      M_tilde_prev lam_tilde_prev tau_prev)) D_g D_g' hadj
  exact isApproxIndistinguishable_prod hM hlam

/-- **Repaired Theorem 1 (Joint Single-Round Privacy, full `IsDifferentiallyPrivate`)**:
`dpClientJointMechanism` is `(ε_M + ε_lam, Real.exp ε_M * δ_lam + δ_M)`-differentially private
on `Fin N_g → NormalizedSample e L K`. -/
theorem isDifferentiallyPrivate_dpClientJoint {K P N_g : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ρ η_g ν_g L ε_M δ_M ε_lam δ_lam : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 ≤ ν_g)
    (hεM0 : 0 < ε_M) (hεM1 : ε_M ≤ 1) (hδM0 : 0 < δ_M) (hδM1 : δ_M < 1)
    (hεL0 : 0 < ε_lam) (hεL1 : ε_lam ≤ 1) (hδL0 : 0 < δ_lam) (hδL1 : δ_lam < 1)
    (M_prev M_tilde_prev : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_prev : ℝ)
    (mu_prev : Matrix (Fin K) (Fin P) ℝ) (tau_prev : ℝ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → NormalizedSample e L K ↦
        dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M δ_M ε_lam δ_lam
          (fun n ↦ (D_g n).1) M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev)
      (ε_M + ε_lam) (Real.exp ε_M * δ_lam + δ_M) :=
  isDifferentiallyPrivate_normalized e L _ fun _ _ hadj hD hD' ↦
    isApproxIndistinguishable_dpClientJoint e r_g hκ γ hρ hη hν
      hεM0 hεM1 hδM0 hδM1 hεL0 hεL1 hδL0 hδL1 hadj hD hD'
      M_prev M_tilde_prev lam_tilde_prev mu_prev tau_prev

end SingleRoundPrivacy

/-! ### 3. Large-`ε` counterexamples to Theorem 1 without `ε ≤ 1`
(`README.md#formalization-notes`) -/

section LargeEpsCounterexamples

private lemma robustLossActivePair_eq_of_strictMax {K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K)) (lam_g : ℝ)
    (q₀ : Fin K × Fin K)
    (hstrict : ∀ q : Fin K × Fin K, q ≠ q₀ →
      (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
          (if oneHotLabel q.1 = y_n then 0 else κ * lam_g) <
        (M_g *ᵥ e x_n) q₀.2 - (M_g *ᵥ e x_n) q₀.1 + (if q₀.2 = q₀.1 then (0 : ℝ) else 1) -
          (if oneHotLabel q₀.1 = y_n then 0 else κ * lam_g)) :
    robustLossActivePair e κ M_g x_n y_n lam_g = q₀ := by
  have hmax := (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun q : Fin K × Fin K ↦
      (M_g *ᵥ e x_n) q.2 - (M_g *ᵥ e x_n) q.1 + (if q.2 = q.1 then (0 : ℝ) else 1) -
        (if oneHotLabel q.1 = y_n then 0 else κ * lam_g))
    Finset.univ_nonempty)).2 q₀ (Finset.mem_univ q₀)
  by_contra hne; exact not_le_of_gt (hstrict _ hne) hmax

private lemma oneHotLabel_eq_iff {K : ℕ} (i j : Fin K) :
    oneHotLabel i = oneHotLabel j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg oneHotLabel h⟩
  have hi : oneHotLabel i i = oneHotLabel j i := congrFun (congrArg WithLp.ofLp h) i
  by_contra hij; simp [oneHotLabel_apply, hij] at hi

private lemma not_isApproxIndistinguishable_gaussianReal_shift {μ₀ μ₁ : ℝ} (hμ : μ₁ - μ₀ = 1) :
    let v : ℝ≥0 := ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩
    ¬ InformationTheory.IsApproxIndistinguishable 5 (1 / 2)
        (gaussianReal μ₁ v) (gaussianReal μ₀ v) := by
  intro v hind
  have hmap : ∀ m : ℝ, (gaussianReal m v).map (fun x : ℝ ↦ (-μ₀) + 1 * x) =
      gaussianReal (m - μ₀) v := fun m ↦ by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1 <;> [ring; (ext; simp)]
  have hind_shifted := hind.map (by fun_prop : Measurable fun x : ℝ ↦ (-μ₀) + 1 * x)
  rw [hmap μ₁, hmap μ₀, hμ, sub_self] at hind_shifted
  exact InformationTheory.not_isApproxIndistinguishable_gaussianReal_of_large_eps hind_shifted

private lemma sum_fin2_fin1 (f : Fin 2 × Fin 1 → ℝ) :
    (∑ p : Fin 2 × Fin 1, f p) = f (0, 0) + f (1, 0) := by
  rw [← Finset.univ_product_univ, Finset.sum_product, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.sum_univ_one]

/-- **Counterexample to unguarded Theorem 1 (`λ̃_g^t` release)**:
at `K = 2, P = 1, N_g = 2, r_g = 0, κ = 2, γ = 1, ν_g = 1, L = 1` with `ε_lam = 5` and
`δ_lam = 1 / 2`, there exist adjacent `1`-normalized datasets `D_g, D_g'` whose
`dpClientLamMechanism` output distributions fail `(5, 1 / 2)`-indistinguishability. -/
theorem not_dp_client_update_lam_large_eps :
    let e : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    have hx₀ : ‖WithLp.toLp 2 (e x₀)‖ ≤ 1 := by rw [EuclideanSpace.norm_eq]; simp [e, x₀]
    let s₀ : NormalizedSample e 1 2 := ⟨(x₀, oneHotLabel (0 : Fin 2)), hx₀⟩
    let s₁ : NormalizedSample e 1 2 := ⟨(x₀, oneHotLabel (1 : Fin 2)), hx₀⟩
    let D_g : Fin 2 → NormalizedSample e 1 2 := ![s₁, s₁]
    let D_g' : Fin 2 → NormalizedSample e 1 2 := ![s₀, s₁]
    let M_prev : Matrix (Fin 2) (Fin 1) ℝ := !![(10 : ℝ); 0]
    InformationTheory.AdjacentDatasets D_g D_g' ∧
      ¬ InformationTheory.IsApproxIndistinguishable 5 (1 / 2)
          (dpClientLamMechanism e 0 2 1 1 5 (1 / 2) (fun n ↦ (D_g n).1) M_prev (-1) 0)
          (dpClientLamMechanism e 0 2 1 1 5 (1 / 2) (fun n ↦ (D_g' n).1) M_prev (-1) 0) := by
  intro e x₀ hx₀ s₀ s₁ D_g D_g' M_prev
  have hadj : InformationTheory.AdjacentDatasets D_g D_g' :=
    (InformationTheory.adjacentDatasets_iff D_g D_g').mpr
      ⟨0, fun i hi ↦ by fin_cases i <;> [exact absurd rfl hi; rfl]⟩
  refine ⟨hadj, fun hind ↦ ?_⟩
  have hact : ∀ y : EuclideanSpace ℝ (Fin 2),
      robustLossActivePair e 2 M_prev x₀ y (-1) = (1, 0) := fun y ↦ by
    refine robustLossActivePair_eq_of_strictMax e 2 M_prev x₀ y (-1) (1, 0) fun q hq ↦ ?_
    have hmul0 : (M_prev *ᵥ e x₀) 0 = 10 := by simp [M_prev, e, x₀, Matrix.mulVec, dotProduct]
    have hmul1 : (M_prev *ᵥ e x₀) 1 = 0 := by simp [M_prev, e, x₀, Matrix.mulVec, dotProduct]
    by_cases h0 : oneHotLabel (0 : Fin 2) = y <;> by_cases h1 : oneHotLabel (1 : Fin 2) = y
    · exact absurd (h0.trans h1.symm) (by simp [oneHotLabel_eq_iff])
    all_goals
      rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp only [hmul0, hmul1, h0, h1, Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one,
          ↓reduceIte, mul_neg, mul_one, lt_self_iff_false] <;>
        try norm_num
      exact absurd rfl hq
  have hsub₁ : subgradRobustLossLam e 2 M_prev x₀ (oneHotLabel (1 : Fin 2)) (-1) = 0 := by
    rw [subgradRobustLossLam_eq, hact (oneHotLabel (1 : Fin 2))]; simp
  have hsub₀ : subgradRobustLossLam e 2 M_prev x₀ (oneHotLabel (0 : Fin 2)) (-1) = -2 := by
    rw [subgradRobustLossLam_eq, hact (oneHotLabel (0 : Fin 2))]; simp [oneHotLabel_eq_iff]
  have hμ_diff :
      dpClientUpdateLam e 0 2 1 1 (fun n ↦ (D_g' n).1) M_prev (-1) 0 -
        dpClientUpdateLam e 0 2 1 1 (fun n ↦ (D_g n).1) M_prev (-1) 0 = 1 := by
    rw [dpClientUpdateLam_def, dpClientUpdateLam_def,
      subgradNonsmoothLam_eq, subgradNonsmoothLam_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [D_g, D_g', s₀, s₁]; simp [hsub₀, hsub₁]; ring
  have hσ_eq : sigmaLam 2 1 2 5 (1 / 2) = Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5 := by
    rw [sigmaLam_def, clientSensitivityLam_def]; norm_num
  let v : ℝ≥0 := ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩
  have hv_eq : (⟨sigmaLam 2 1 2 5 (1 / 2) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    ext; change sigmaLam 2 1 2 5 (1 / 2) ^ 2 = (Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2
    rw [hσ_eq]
  rw [dpClientLamMechanism, dpClientLamMechanism, hv_eq] at hind
  exact not_isApproxIndistinguishable_gaussianReal_shift hμ_diff hind.symm

private lemma map_linear_proj_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ) (w : EuclideanSpace ℝ ι) (hw : ∑ p : ι, w p ^ 2 = 1)
    (a b : ℝ) :
    (multivariateGaussian m ((σ ^ 2) • (1 : Matrix ι ι ℝ))).map
        (fun z : EuclideanSpace ℝ ι ↦ a + b * ∑ p : ι, w p * z p) =
      gaussianReal (a + b * ∑ p : ι, w p * m p) ⟨(b * σ) ^ 2, sq_nonneg (b * σ)⟩ := by
  let L : Matrix Unit ι ℝ := Matrix.of fun _ p ↦ w p
  have hL_apply : ∀ z : EuclideanSpace ℝ ι, L.toEuclideanLin z () = ∑ p : ι, w p * z p := fun z ↦ by
    change (L *ᵥ z.ofLp) () = _; simp [L, Matrix.mulVec, dotProduct]
  have hL_cov : L * (1 : Matrix ι ι ℝ) * L.transpose = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq]
    exact hw
  have hsmul : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
      (fun z : EuclideanSpace ℝ ι ↦ m + σ • z) =
      multivariateGaussian m ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
    simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one m σ
  have hcomp_fun :
      (fun z : EuclideanSpace ℝ ι ↦ a + b * ∑ p : ι, w p * z p) ∘
          (fun z : EuclideanSpace ℝ ι ↦ m + σ • z) =
        (fun u : ℝ ↦ (a + b * ∑ p : ι, w p * m p) + (b * σ) * u) ∘
          (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z ()) := by
    ext z; simp only [Function.comp_apply, hL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum_split : (∑ p : ι, w p * (m p + σ * z p)) =
        (∑ p : ι, w p * m p) + σ * ∑ p : ι, w p * z p := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_split]; ring
  have hproj_unit : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
      (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z ()) = gaussianReal 0 1 := by
    have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
        (fun z : EuclideanSpace ℝ ι ↦ L.toEuclideanLin z ()) =
        ((multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
          L.toEuclideanLin).map (fun y : EuclideanSpace ℝ Unit ↦ y ()) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    have h2 :
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map L.toEuclideanLin =
          multivariateGaussian (0 : EuclideanSpace ℝ Unit) (1 : Matrix Unit Unit ℝ) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L 0
      simp only [map_zero, add_zero, hL_cov] at h; exact h
    have h3 : (multivariateGaussian (0 : EuclideanSpace ℝ Unit) (1 : Matrix Unit Unit ℝ)).map
        (fun y : EuclideanSpace ℝ Unit ↦ y ()) = gaussianReal 0 1 := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map (by fun_prop) (by fun_prop)]
      exact (measurePreserving_eval (fun _ : Unit ↦ gaussianReal 0 1) ()).map_eq
    rw [h1, h2, h3]
  rw [← hsmul, Measure.map_map (by fun_prop) (by fun_prop), hcomp_fun,
    ← Measure.map_map (by fun_prop) (by fun_prop), hproj_unit,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · ext; simp only [mul_one]; rfl

/-- **Counterexample to unguarded Theorem 1 (`M̃_g^t` release)**:
at `K = 2, P = 1, N_g = 1, κ = 1, γ = 1, ρ = 1, η_g = 1, L = 1` with `ε_M = 5` and `δ_M = 1 / 2`,
there exist adjacent `1`-normalized datasets `D_g, D_g'` whose `dpClientMMechanism` output
distributions fail `(5, 1 / 2)`-indistinguishability. -/
theorem not_dp_client_update_M_large_eps :
    let e : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    have hx₀ : ‖WithLp.toLp 2 (e x₀)‖ ≤ 1 := by rw [EuclideanSpace.norm_eq]; simp [e, x₀]
    let D_g : Fin 1 → NormalizedSample e 1 2 := fun _ ↦ ⟨(x₀, oneHotLabel (0 : Fin 2)), hx₀⟩
    let D_g' : Fin 1 → NormalizedSample e 1 2 := fun _ ↦ ⟨(x₀, oneHotLabel (1 : Fin 2)), hx₀⟩
    InformationTheory.AdjacentDatasets D_g D_g' ∧
      ¬ InformationTheory.IsApproxIndistinguishable 5 (1 / 2)
          (dpClientMMechanism e 1 1 1 1 1 5 (1 / 2) (fun n ↦ (D_g n).1) 0 0 1 0 0)
          (dpClientMMechanism e 1 1 1 1 1 5 (1 / 2) (fun n ↦ (D_g' n).1) 0 0 1 0 0) := by
  intro e x₀ hx₀ D_g D_g'
  have hadj : InformationTheory.AdjacentDatasets D_g D_g' :=
    (InformationTheory.adjacentDatasets_iff D_g D_g').mpr
      ⟨0, fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
  refine ⟨hadj, fun hind ↦ ?_⟩
  have hact₀ : robustLossActivePair e 1 (0 : Matrix (Fin 2) (Fin 1) ℝ) x₀
      (oneHotLabel (0 : Fin 2)) 1 = (0, 1) := by
    refine robustLossActivePair_eq_of_strictMax e 1 0 x₀ (oneHotLabel (0 : Fin 2)) 1 (0, 1)
      fun ⟨i, j⟩ hq ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [oneHotLabel_eq_iff] <;> norm_num
    exact absurd rfl hq
  have hact₁ : robustLossActivePair e 1 (0 : Matrix (Fin 2) (Fin 1) ℝ) x₀
      (oneHotLabel (1 : Fin 2)) 1 = (1, 0) := by
    refine robustLossActivePair_eq_of_strictMax e 1 0 x₀ (oneHotLabel (1 : Fin 2)) 1 (1, 0)
      fun ⟨i, j⟩ hq ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [oneHotLabel_eq_iff] <;> norm_num
    exact absurd rfl hq
  have hbert0 : subgradBertsekasM e 1 0 (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 = 0 := by
    have hd : dualNormPenalty e (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 :=
      le_antisymm ((dualNormPenalty_le e 0).trans (by simp)) (dualNormPenalty_nonneg e 0)
    rw [subgradBertsekasM_eq, hd]; norm_num
  have hM_entry : ∀ (y : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 × Fin 2)
      (hp : robustLossActivePair e 1 (0 : Matrix (Fin 2) (Fin 1) ℝ) x₀ y 1 = p) (i : Fin 2),
      dpClientUpdateM e 1 1 1 1 (fun _ : Fin 1 ↦ (x₀, y)) 0 0 1 0 0 i 0 =
        ((oneHotLabel p.1 i : ℝ) - (oneHotLabel p.2 i : ℝ)) / 2 := fun y p hp i ↦ by
    rw [dpClientUpdateM_def, subgradNonsmoothM_eq, hbert0, subgradRobustLossM_eq, hp,
      Finset.univ_unique, Finset.sum_singleton]
    simp [Matrix.vecMulVec_apply, e, x₀]; ring
  let w : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    WithLp.toLp 2 fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then 1 / Real.sqrt 2 else -1 / Real.sqrt 2
  have hw_norm : ∑ p : Fin 2 × Fin 1, w p ^ 2 = 1 := by
    rw [sum_fin2_fin1]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    simp only [w, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [div_pow, one_pow, neg_div, neg_sq, div_pow, one_pow, hsq]; norm_num
  let π : Matrix (Fin 2) (Fin 1) ℝ → ℝ := fun M ↦
    1 / 2 + (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * M 0 0 + (-1 / Real.sqrt 2) * M 1 0)
  have hπ_meas : Measurable π := by
    have h00 : Measurable fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0 := Matrix.measurable_apply
    have h10 : Measurable fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 1 0 := Matrix.measurable_apply
    fun_prop
  have hσ_eq : sigmaM 1 1 1 1 5 (1 / 2) =
      Real.sqrt 2 * (Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) := by
    rw [sigmaM_def, clientSensitivityM_def]; norm_num; ring
  have hvar_eq :
      (⟨((1 / Real.sqrt 2) * sigmaM 1 1 1 1 5 (1 / 2)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
        ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩ := by
    ext
    have hprod : (1 / Real.sqrt 2) * (Real.sqrt 2 *
        (Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5)) =
        Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5 := by field_simp
    change ((1 / Real.sqrt 2) * sigmaM 1 1 1 1 5 (1 / 2)) ^ 2 =
      (Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2
    rw [hσ_eq, hprod]
  have hmap_gen : ∀ D : Fin 1 → (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2),
      (dpClientMMechanism e 1 1 1 1 1 5 (1 / 2) D 0 0 1 0 0).map π =
        gaussianReal
          (1 / 2 + (1 / Real.sqrt 2) *
            ((1 / Real.sqrt 2) * dpClientUpdateM e 1 1 1 1 D 0 0 1 0 0 0 0 +
              (-1 / Real.sqrt 2) * dpClientUpdateM e 1 1 1 1 D 0 0 1 0 0 1 0))
          ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩ := fun D ↦ by
    rw [dpClientMMechanism, Measure.map_map hπ_meas (measurable_matrixFrobeniusEquiv 2 1)]
    have hfun : π ∘ matrixFrobeniusEquiv 2 1 =
        fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦
          1 / 2 + (1 / Real.sqrt 2) * ∑ p : Fin 2 × Fin 1, w p * z p := funext fun z ↦ by
      rw [sum_fin2_fin1]; simp [π, w]
    rw [hfun, map_linear_proj_multivariateGaussian _ _ w hw_norm (1 / 2) (1 / Real.sqrt 2), hvar_eq]
    congr 1; rw [sum_fin2_fin1]; simp [w]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hmap₀ : (dpClientMMechanism e 1 1 1 1 1 5 (1 / 2) (fun n ↦ (D_g n).1) 0 0 1 0 0).map π =
      gaussianReal 1 ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩ := by
    have h00 : dpClientUpdateM e 1 1 1 1 (fun n ↦ (D_g n).1) 0 0 1 0 0 0 0 = 1 / 2 := by
      simpa [D_g] using hM_entry (oneHotLabel (0 : Fin 2)) (0, 1) hact₀ 0
    have h10 : dpClientUpdateM e 1 1 1 1 (fun n ↦ (D_g n).1) 0 0 1 0 0 1 0 = -1 / 2 := by
      simpa [D_g] using hM_entry (oneHotLabel (0 : Fin 2)) (0, 1) hact₀ 1
    rw [hmap_gen, h00, h10]; congr 1; field_simp; linarith
  have hmap₁ : (dpClientMMechanism e 1 1 1 1 1 5 (1 / 2) (fun n ↦ (D_g' n).1) 0 0 1 0 0).map π =
      gaussianReal 0 ⟨(Real.sqrt (2 * Real.log (1.25 / (1 / 2))) / 5) ^ 2, sq_nonneg _⟩ := by
    have h00 : dpClientUpdateM e 1 1 1 1 (fun n ↦ (D_g' n).1) 0 0 1 0 0 0 0 = -1 / 2 := by
      simpa [D_g'] using hM_entry (oneHotLabel (1 : Fin 2)) (1, 0) hact₁ 0
    have h10 : dpClientUpdateM e 1 1 1 1 (fun n ↦ (D_g' n).1) 0 0 1 0 0 1 0 = 1 / 2 := by
      simpa [D_g'] using hM_entry (oneHotLabel (1 : Fin 2)) (1, 0) hact₁ 1
    rw [hmap_gen, h00, h10]; congr 1; field_simp; linarith
  have hind_proj := hind.map hπ_meas
  rw [hmap₀, hmap₁] at hind_proj
  exact not_isApproxIndistinguishable_gaussianReal_shift (by norm_num) hind_proj

end LargeEpsCounterexamples

/-! ### 4. Adaptive $T$-round moments accountant composition (Theorem 2) -/

section AdaptiveMomentsComposition

private lemma renyiDiv_prod_le {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ ν₁ : Measure X₁} {μ₂ ν₂ : Measure X₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂]
    {q c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h₁ : InformationTheory.renyiDiv (ENNReal.ofReal q) μ₁ ν₁ ≤ ENNReal.ofReal c₁)
    (h₂ : InformationTheory.renyiDiv (ENNReal.ofReal q) μ₂ ν₂ ≤ ENNReal.ofReal c₂) :
    InformationTheory.renyiDiv (ENNReal.ofReal q) (μ₁.prod μ₂) (ν₁.prod ν₂) ≤
      ENNReal.ofReal (c₁ + c₂) := by
  rw [InformationTheory.renyiDiv_prod, ENNReal.ofReal_add hc₁ hc₂]; exact add_le_add h₁ h₂

private lemma renyiDiv_le_of_mul_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {τ A : ℝ} (hτ : 0 < τ)
    (h : ENNReal.ofReal τ * InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ)) μ ν ≤
      ENNReal.ofReal (A * τ * (τ + 1))) :
    InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ)) μ ν ≤ ENNReal.ofReal (A * (τ + 1)) := by
  have hmul : ENNReal.ofReal τ * InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ)) μ ν ≤
      ENNReal.ofReal τ * ENNReal.ofReal (A * (τ + 1)) := by
    rw [← ENNReal.ofReal_mul hτ.le]; simpa [mul_assoc, mul_left_comm, mul_comm] using h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hτ).ne'
    ENNReal.ofReal_ne_top).mp hmul

private lemma gaussian_calibrated_renyi_coeff {Δ ε δ : ℝ}
    (hΔ : Δ ≠ 0) (hε : ε ≠ 0) (hlog : 0 < Real.log (1.25 / δ)) :
    Δ ^ 2 / (2 * (Δ * Real.sqrt (2 * Real.log (1.25 / δ)) / ε) ^ 2) =
      ε ^ 2 / (4 * Real.log (1.25 / δ)) := by
  have hsq : Real.sqrt (2 * Real.log (1.25 / δ)) ^ 2 = 2 * Real.log (1.25 / δ) :=
    Real.sq_sqrt (by positivity)
  field_simp [hΔ, hε, hlog.ne']; rw [hsq]; ring

private noncomputable def clientMEucKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    Kernel (ClientPrefixTranscript K P T t) (EuclideanSpace ℝ (Fin K × Fin P)) :=
  let st := dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le
  let hst := measurable_dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le
  let hmean_M := (measurable_matrixFrobeniusEquiv_symm K P).comp
    (measurable_dpClientUpdateM e κ γ ρ η_g D_g (hM_prev t)
      (measurable_fst.comp hst) (measurable_fst.comp (measurable_snd.comp hst))
      (hmu_prev t) (measurable_snd.comp (measurable_snd.comp hst)))
  ⟨fun h ↦ multivariateGaussian
      ((matrixFrobeniusEquiv K P).symm
        (dpClientUpdateM e κ γ ρ η_g D_g (M_prev_fn t h) (st h).1 (st h).2.1
          (mu_prev_fn t h) (st h).2.2))
      ((sigmaM L N_g ρ η_g ε_M δ ^ 2) • (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ)),
    ProbabilityTheory.measurable_multivariateGaussian.comp (hmean_M.prodMk measurable_const)⟩

private instance isMarkovKernel_clientMEucKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    IsMarkovKernel (clientMEucKernel e κ γ ρ η_g L ε_M δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (multivariateGaussian _ _); infer_instance⟩

private noncomputable def clientMKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    Kernel (ClientPrefixTranscript K P T t) (Matrix (Fin K) (Fin P) ℝ) :=
  (clientMEucKernel e κ γ ρ η_g L ε_M δ M_tilde_init lam_tilde_init tau_init
    M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t).map (matrixFrobeniusEquiv K P)

private noncomputable def clientLamKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g ε_lam δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ)
    (lam_tilde_init tau_init : ℝ)
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    Kernel (ClientPrefixTranscript K P T t) ℝ :=
  let st := dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le
  let hst := measurable_dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le
  let hmean_lam := measurable_dpClientUpdateLam e r_g κ γ ν_g D_g
    (measurable_fst.comp hst) (measurable_fst.comp (measurable_snd.comp hst))
    (measurable_snd.comp (measurable_snd.comp hst))
  ⟨fun h ↦ gaussianReal (dpClientUpdateLam e r_g κ γ ν_g D_g (st h).1 (st h).2.1 (st h).2.2)
      ⟨sigmaLam κ ν_g N_g ε_lam δ ^ 2, sq_nonneg _⟩,
    measurable_gaussianReal.comp (hmean_lam.prodMk measurable_const)⟩

private lemma clientMKernel_apply {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T)
    (h : ClientPrefixTranscript K P T t) :
    clientMKernel e κ γ ρ η_g L ε_M δ M_tilde_init lam_tilde_init tau_init
        M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t h =
      (multivariateGaussian
        ((matrixFrobeniusEquiv K P).symm
          (dpClientUpdateM e κ γ ρ η_g D_g (M_prev_fn t h)
            (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).1
            (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).2.1
            (mu_prev_fn t h)
            (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).2.2))
        ((sigmaM L N_g ρ η_g ε_M δ ^ 2) •
          (1 : Matrix (Fin K × Fin P) (Fin K × Fin P) ℝ))).map
        (matrixFrobeniusEquiv K P) := by
  rw [clientMKernel, Kernel.map_apply _ (measurable_matrixFrobeniusEquiv K P)]; rfl

private lemma clientLamKernel_apply {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g ε_lam δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ)
    (lam_tilde_init tau_init : ℝ)
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T)
    (h : ClientPrefixTranscript K P T t) :
    clientLamKernel e r_g κ γ ν_g ε_lam δ M_tilde_init lam_tilde_init tau_init D_g t h =
      gaussianReal
        (dpClientUpdateLam e r_g κ γ ν_g D_g
          (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).1
          (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).2.1
          (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h).2.2)
        ⟨sigmaLam κ ν_g N_g ε_lam δ ^ 2, sq_nonneg _⟩ := rfl

private instance isMarkovKernel_clientMKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g L ε_M δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    IsMarkovKernel (clientMKernel e κ γ ρ η_g L ε_M δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t) :=
  Kernel.IsMarkovKernel.map _ (measurable_matrixFrobeniusEquiv K P)

private instance isMarkovKernel_clientLamKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g ε_lam δ : ℝ) (M_tilde_init : Matrix (Fin K) (Fin P) ℝ)
    (lam_tilde_init tau_init : ℝ)
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    IsMarkovKernel (clientLamKernel e r_g κ γ ν_g ε_lam δ
      M_tilde_init lam_tilde_init tau_init D_g t) := by
  dsimp only [clientLamKernel]
  exact ⟨fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _⟩

/-- Round-`t` conditional Markov kernel releasing the perturbed client pair `(M̃_g^t, λ̃_g^t)`
given the prefix transcript `h` and measurable server-broadcast functions `M_prev_fn` and
`mu_prev_fn`. -/
noncomputable def dpClientRoundKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M ε_lam δ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    Kernel (ClientPrefixTranscript K P T t) (ClientRoundOutput K P) :=
  (clientMKernel e κ γ ρ η_g L ε_M δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t) ×ₖ
    (clientLamKernel e r_g κ γ ν_g ε_lam δ M_tilde_init lam_tilde_init tau_init D_g t)

instance isMarkovKernel_dpClientRoundKernel {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M ε_lam δ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (t : Fin T) :
    IsMarkovKernel
      (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
        M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t) := by
  dsimp only [dpClientRoundKernel]; infer_instance

/-- Full $T$-round adaptive client transcript distribution `chain(κ_g(D_g))` across iterations
`t = 0, ..., T - 1`. -/
noncomputable def dpClientAdaptiveChain {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M ε_lam δ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) :
    Measure (InformationTheory.AdaptiveTranscript (fun _ : Fin T ↦ ClientRoundOutput K P)) :=
  InformationTheory.adaptiveKernelChain (Y := fun _ : Fin T ↦ ClientRoundOutput K P)
    (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g)

/-- Round-`0` kernel bridge: evaluating `dpClientRoundKernel` at `t = 0` coincides with the
single-round joint Theorem 1 mechanism `dpClientJointMechanism`. -/
theorem dpClientRoundKernel_zero_eq_dpClientJointMechanism {K P N_g T : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M ε_lam δ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn :
      ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (hT : 0 < T)
    (h : ClientPrefixTranscript K P T ⟨0, hT⟩)
    (M_prev mu_prev : Matrix (Fin K) (Fin P) ℝ)
    (hM0 : M_prev_fn ⟨0, hT⟩ h = M_prev)
    (hmu0 : mu_prev_fn ⟨0, hT⟩ h = mu_prev) :
    dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev
      D_g ⟨0, hT⟩ h =
      dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M δ ε_lam δ
        D_g M_prev M_tilde_init lam_tilde_init mu_prev tau_init := by
  let _ := isMarkovKernel_clientMKernel e κ γ ρ η_g L ε_M δ M_tilde_init lam_tilde_init tau_init
    M_prev_fn mu_prev_fn hM_prev hmu_prev D_g ⟨0, hT⟩
  let _ := isMarkovKernel_clientLamKernel e r_g κ γ ν_g ε_lam δ M_tilde_init lam_tilde_init tau_init
    D_g ⟨0, hT⟩
  dsimp only [dpClientRoundKernel, dpClientJointMechanism]
  rw [ProbabilityTheory.Kernel.prod_apply, clientMKernel_apply, clientLamKernel_apply, hM0, hmu0]
  simp only [Fin.val_mk, dpClientPrefixState_zero]
  rfl

/-- Single-round chain bridge: for horizon `T = 1`, pushing `dpClientAdaptiveChain` forward along
`Prod.snd` recovers `dpClientJointMechanism`. -/
theorem dpClientAdaptiveChain_one_snd_eq_dpClientJointMechanism {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ρ η_g ν_g L ε_M ε_lam δ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn :
      ∀ t : Fin 1, ClientPrefixTranscript K P 1 t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    (M_prev mu_prev : Matrix (Fin K) (Fin P) ℝ)
    (hM0 : ∀ h, M_prev_fn 0 h = M_prev)
    (hmu0 : ∀ h, mu_prev_fn 0 h = mu_prev) :
    (dpClientAdaptiveChain e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g).map
        Prod.snd =
      dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M δ ε_lam δ
        D_g M_prev M_tilde_init lam_tilde_init mu_prev tau_init := by
  let _ := isMarkovKernel_dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
    M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g 0
  let h₀ : ClientPrefixTranscript K P 1 0 := fun i ↦ Fin.elim0 i
  have hchain : dpClientAdaptiveChain e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g =
      (Measure.dirac h₀) ⊗ₘ
        (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
          M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g 0) := by
    rw [dpClientAdaptiveChain, InformationTheory.adaptiveKernelChain_succ,
      InformationTheory.adaptiveKernelChain_zero]
    rfl
  rw [hchain]
  change (Measure.dirac h₀ ⊗ₘ
    dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g 0).snd = _
  rw [Measure.snd_compProd, Measure.dirac_bind (ProbabilityTheory.Kernel.measurable _)]
  exact dpClientRoundKernel_zero_eq_dpClientJointMechanism e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
    M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g zero_lt_one
    h₀ M_prev mu_prev (hM0 h₀) (hmu0 h₀)

private lemma roundKernel_quadratic_logMoment_bound {K P N_g T : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ρ η_g ν_g L ε_M ε_lam δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 ≤ ν_g)
    (hεM : 0 < ε_M) (hεlam : 0 < ε_lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t)) (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (hD : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L)
    (hD' : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L)
    (t : Fin T) (h : ClientPrefixTranscript K P T t) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal τ *
        InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ))
          (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t h)
          (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g' t h) ≤
      ENNReal.ofReal (((ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) * τ * (τ + 1)) := by
  have hL0 : 0 ≤ L := (norm_nonneg (WithLp.toLp 2 (e (D_g 0).1))).trans (hD 0)
  have hlog : 0 < Real.log (1.25 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hAM_nn : 0 ≤ ε_M ^ 2 / (4 * Real.log (1.25 / δ)) := by positivity
  have hAlam_nn : 0 ≤ ε_lam ^ 2 / (4 * Real.log (1.25 / δ)) := by positivity
  have hM_div :
      InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ))
          (clientMKernel e κ γ ρ η_g L ε_M δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t h)
          (clientMKernel e κ γ ρ η_g L ε_M δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g' t h) ≤
        ENNReal.ofReal ((ε_M ^ 2 / (4 * Real.log (1.25 / δ))) * (τ + 1)) := by
    rw [clientMKernel_apply, clientMKernel_apply]
    set st := dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h
    have hsensM := dpClientUpdateM_sensitivity_le e κ γ hρ hη hadj hD hD'
      (M_prev_fn t h) st.1 st.2.1 (mu_prev_fn t h) st.2.2
    rcases hL0.eq_or_lt with hL_zero | hL_pos
    · have hzero : clientSensitivityM L N_g ρ η_g = 0 := by
        rw [clientSensitivityM_def, ← hL_zero]; simp
      rw [hzero, norm_le_zero_iff, sub_eq_zero] at hsensM
      rw [hsensM, InformationTheory.renyiDiv_self]; simp
    · have hΔM : 0 < clientSensitivityM L N_g ρ η_g := clientSensitivityM_pos hL_pos N_g hρ hη
      have hσM : 0 < sigmaM L N_g ρ η_g ε_M δ := sigmaM_pos hL_pos N_g hρ hη hεM hδ0 hδ1
      have hnorm :
          ‖(matrixFrobeniusEquiv K P).symm
              (dpClientUpdateM e κ γ ρ η_g D_g
                (M_prev_fn t h) st.1 st.2.1 (mu_prev_fn t h) st.2.2) -
            (matrixFrobeniusEquiv K P).symm
              (dpClientUpdateM e κ γ ρ η_g D_g'
                (M_prev_fn t h) st.1 st.2.1 (mu_prev_fn t h) st.2.2)‖ ≤
            clientSensitivityM L N_g ρ η_g := by
        rw [← map_sub, (matrixFrobeniusEquiv K P).symm.norm_map]; exact hsensM
      have hquad := InformationTheory.renyiDiv_multivariateGaussian_quadratic_bound _ _ hτ hσM hnorm
      rw [sigmaM_def, gaussian_calibrated_renyi_coeff hΔM.ne' hεM.ne' hlog] at hquad
      refine renyiDiv_le_of_mul_le hτ
        ((mul_le_mul_of_nonneg_left (InformationTheory.renyiDiv_map_le (ENNReal.ofReal (1 + τ))
          (measurable_matrixFrobeniusEquiv K P)) zero_le).trans ?_)
      simpa [sigmaM_def] using hquad
  have hlam_div :
      InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ))
          (clientLamKernel e r_g κ γ ν_g ε_lam δ M_tilde_init lam_tilde_init tau_init D_g t h)
          (clientLamKernel e r_g κ γ ν_g ε_lam δ M_tilde_init lam_tilde_init tau_init D_g' t h) ≤
        ENNReal.ofReal ((ε_lam ^ 2 / (4 * Real.log (1.25 / δ))) * (τ + 1)) := by
    rw [clientLamKernel_apply, clientLamKernel_apply]
    set st := dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init t.1 t.2.le h
    let v_lam : ℝ≥0 := ⟨sigmaLam κ ν_g N_g ε_lam δ ^ 2, sq_nonneg _⟩
    change InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ))
        (gaussianReal (dpClientUpdateLam e r_g κ γ ν_g D_g st.1 st.2.1 st.2.2) v_lam)
        (gaussianReal (dpClientUpdateLam e r_g κ γ ν_g D_g' st.1 st.2.1 st.2.2) v_lam) ≤ _
    have hsensLam := dpClientUpdateLam_sensitivity_le e r_g hκ γ hν hadj st.1 st.2.1 st.2.2
    rcases (mul_nonneg hκ hν).eq_or_lt with hκν_zero | hκν_pos
    · have hzero : clientSensitivityLam κ ν_g N_g = 0 := by
        rw [clientSensitivityLam_def, ← hκν_zero, zero_div]
      rw [hzero, abs_nonpos_iff, sub_eq_zero] at hsensLam
      rw [hsensLam, InformationTheory.renyiDiv_self]; simp
    · have hΔlam : 0 < clientSensitivityLam κ ν_g N_g := clientSensitivityLam_pos hκν_pos N_g
      have hσlam : 0 < sigmaLam κ ν_g N_g ε_lam δ := sigmaLam_pos hκν_pos N_g hεlam hδ0 hδ1
      have hquad := InformationTheory.renyiDiv_gaussianReal_quadratic_bound
        (dpClientUpdateLam e r_g κ γ ν_g D_g st.1 st.2.1 st.2.2)
        (dpClientUpdateLam e r_g κ γ ν_g D_g' st.1 st.2.1 st.2.2) hτ hσlam hsensLam
      rw [sigmaLam_def, gaussian_calibrated_renyi_coeff hΔlam.ne' hεlam.ne' hlog] at hquad
      exact renyiDiv_le_of_mul_le hτ (by simpa [v_lam, sigmaLam_def] using hquad)
  have hjoint_div :
      InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ))
          (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g t h)
          (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
            M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g' t h) ≤
        ENNReal.ofReal (((ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) * (τ + 1)) := by
    have hsum_eq : (ε_M ^ 2 / (4 * Real.log (1.25 / δ))) * (τ + 1) +
        (ε_lam ^ 2 / (4 * Real.log (1.25 / δ))) * (τ + 1) =
        ((ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) * (τ + 1) := by ring
    dsimp only [dpClientRoundKernel]
    rw [Kernel.prod_apply, Kernel.prod_apply, ← hsum_eq]
    exact renyiDiv_prod_le
      (mul_nonneg hAM_nn (by linarith)) (mul_nonneg hAlam_nn (by linarith)) hM_div hlam_div
  calc ENNReal.ofReal τ * InformationTheory.renyiDiv (ENNReal.ofReal (1 + τ)) _ _
      ≤ ENNReal.ofReal τ * ENNReal.ofReal
          (((ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) * (τ + 1)) :=
          mul_le_mul_of_nonneg_left hjoint_div zero_le
    _ = ENNReal.ofReal (((ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) * τ * (τ + 1)) := by
          rw [← ENNReal.ofReal_mul hτ.le]; congr 1; ring

/-- **Theorem 2 (pairwise adaptive composition)**: for all
`ε_M, ε_lam > 0`, `δ ∈ (0, 1]`, and `δ_bar ∈ (0, 1]`, the $T$-round adaptive client transcript
distributions `dpClientAdaptiveChain` under adjacent `L`-normalized local datasets `D_g, D_g'`
are `(composedPrivacyEps T ε_M ε_lam δ δ_bar, δ_bar)`-indistinguishable. -/
theorem isApproxIndistinguishable_dpClientAdaptiveChain {K P N_g T : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ρ η_g ν_g L ε_M ε_lam δ δ_bar : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 ≤ ν_g)
    (hεM : 0 < ε_M) (hεlam : 0 < ε_lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδbar0 : 0 < δ_bar) (hδbar1 : δ_bar ≤ 1)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t))
    {D_g D_g' : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hadj : InformationTheory.AdjacentDatasets D_g D_g')
    (hD : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g n).1)‖ ≤ L)
    (hD' : ∀ n : Fin N_g, ‖WithLp.toLp 2 (e (D_g' n).1)‖ ≤ L) :
    InformationTheory.IsApproxIndistinguishable
      (composedPrivacyEps T ε_M ε_lam δ δ_bar) δ_bar
      (dpClientAdaptiveChain e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
        M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g)
      (dpClientAdaptiveChain e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
        M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g') := by
  have : MeasurableSpace.CountablyGenerated (Matrix (Fin K) (Fin P) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin K → Fin P → ℝ))
  let A_round : ℝ := (ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))
  have hlog : 0 < Real.log (1.25 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hA_nn : 0 ≤ A_round := by positivity
  have hcomp := InformationTheory.isApproxIndistinguishable_adaptiveKernelChain_of_quadratic
    (Y := fun _ : Fin T ↦ ClientRoundOutput K P)
    (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g)
    (dpClientRoundKernel e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
      M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev D_g')
    (fun _ ↦ A_round) (fun _ ↦ hA_nn)
    (fun t h τ hτ ↦ roundKernel_quadratic_logMoment_bound e r_g hκ γ hρ hη hν
      hεM hεlam hδ0 hδ1 M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn
      hM_prev hmu_prev hadj hD hD' t h hτ)
    (fun t h τ hτ ↦ roundKernel_quadratic_logMoment_bound e r_g hκ γ hρ hη hν
      hεM hεlam hδ0 hδ1 M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn
      hM_prev hmu_prev hadj.symm hD' hD t h hτ)
    hδbar0 hδbar1
  have heps_eq :
      (∑ _ : Fin T, A_round) + 2 * Real.sqrt ((∑ _ : Fin T, A_round) * Real.log (1 / δ_bar)) =
        composedPrivacyEps T ε_M ε_lam δ δ_bar := by
    have hsum : (∑ _ : Fin T, A_round) =
        T * (ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ)) := by simp [A_round]; ring
    have hlog_bar : 0 ≤ Real.log (1 / δ_bar) := Real.log_nonneg (one_le_div hδbar0 |>.mpr hδbar1)
    have hprod_nn : 0 ≤ (T * (ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ))) *
        Real.log (1 / δ_bar) := by positivity
    rw [hsum, composedPrivacyEps_def, ← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg 2)]
    congr 2; ring
  change InformationTheory.IsApproxIndistinguishable
    (composedPrivacyEps T ε_M ε_lam δ δ_bar) δ_bar _ _
  rwa [← heps_eq]

/-- **Theorem 2 (full `IsDifferentiallyPrivate` on normalized datasets)**: for all
`ε_M, ε_lam > 0`, `δ ∈ (0, 1]`, and `δ_bar ∈ (0, 1]`, the $T$-round adaptive
client transcript release `dpClientAdaptiveChain` is
`(composedPrivacyEps T ε_M ε_lam δ δ_bar, δ_bar)`-differentially private on
`Fin N_g → NormalizedSample e L K`. -/
theorem isDifferentiallyPrivate_dpClientAdaptiveChain {K P N_g T : ℕ} [NeZero K] [NeZero N_g]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ : ℝ) {ρ η_g ν_g L ε_M ε_lam δ δ_bar : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hν : 0 ≤ ν_g)
    (hεM : 0 < ε_M) (hεlam : 0 < ε_lam) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδbar0 : 0 < δ_bar) (hδbar1 : δ_bar ≤ 1)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ)
    (M_prev_fn mu_prev_fn : ∀ t : Fin T, ClientPrefixTranscript K P T t → Matrix (Fin K) (Fin P) ℝ)
    (hM_prev : ∀ t, Measurable (M_prev_fn t))
    (hmu_prev : ∀ t, Measurable (mu_prev_fn t)) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D_g : Fin N_g → NormalizedSample e L K ↦
        dpClientAdaptiveChain e r_g κ γ ρ η_g ν_g L ε_M ε_lam δ
          M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn hM_prev hmu_prev
          (fun n ↦ (D_g n).1))
      (composedPrivacyEps T ε_M ε_lam δ δ_bar) δ_bar :=
  isDifferentiallyPrivate_normalized e L _ fun _ _ hadj hD hD' ↦
    isApproxIndistinguishable_dpClientAdaptiveChain e r_g hκ γ hρ hη hν
      hεM hεlam hδ0 hδ1 hδbar0 hδbar1 M_tilde_init lam_tilde_init tau_init M_prev_fn mu_prev_fn
      hM_prev hmu_prev hadj hD hD'

/-- Non-vacuity witness on intended multiclass federated DRO carriers (`K = 2, P = 1, N_g = 1,
T = 2`): simultaneously instantiates single-round `(1/2, 1/2)`-differential privacy for `M̃_g^t` and
`λ̃_g^t` and `2`-round adaptive moments-accountant composition with `ε_M = 2, ε_lam = 3, δ = 1/2,
δ_bar = 1/4` and nontrivial round-dependent server broadcasts `M^{(1)} = (1/2) • M̃_g^{(0)}`. -/
theorem privacyGuarantees_nonvacuity_witness :
    let e : (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) := LinearEquiv.refl ℝ (Fin 1 → ℝ)
    let M_prev_fn : ∀ t : Fin 2, ClientPrefixTranscript 2 1 2 t → Matrix (Fin 2) (Fin 1) ℝ
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, h => (1 / 2 : ℝ) • h.2.1
    let mu_prev_fn : ∀ t : Fin 2, ClientPrefixTranscript 2 1 2 t → Matrix (Fin 2) (Fin 1) ℝ
      | ⟨0, _⟩, _ => 0
      | ⟨1, _⟩, h => h.2.1 - (1 / 2 : ℝ) • h.2.1
    have hM_prev : ∀ t : Fin 2, Measurable (M_prev_fn t) := fun t ↦ by
      fin_cases t
      · exact measurable_const
      · exact Measurable.of_eval_matrix _ fun i j ↦
          (Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd)).const_mul _
    have hmu_prev : ∀ t : Fin 2, Measurable (mu_prev_fn t) := fun t ↦ by
      fin_cases t
      · exact measurable_const
      · refine Measurable.of_eval_matrix _ fun i j ↦ ?_
        have hm : Measurable fun h : ClientPrefixTranscript 2 1 2 ⟨1, by omega⟩ ↦ h.2.1 i j :=
          Matrix.measurable_apply.comp (measurable_fst.comp measurable_snd)
        exact hm.sub (hm.const_mul _)
    InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin 1 → NormalizedSample e 1 2 ↦
          dpClientMMechanism e 1 1 1 1 1 (1 / 2) (1 / 2) (fun n ↦ (D_g n).1) 0 0 0 0 0)
        (1 / 2) (1 / 2) ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin 1 → NormalizedSample e 1 2 ↦
          dpClientLamMechanism e 0 1 1 1 (1 / 2) (1 / 2) (fun n ↦ (D_g n).1) 0 0 0)
        (1 / 2) (1 / 2) ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin 1 → NormalizedSample e 1 2 ↦
          dpClientJointMechanism e 0 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
            (fun n ↦ (D_g n).1) 0 0 0 0 0)
        (1 / 2 + 1 / 2) (Real.exp (1 / 2) * (1 / 2) + 1 / 2) ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin 1 → NormalizedSample e 1 2 ↦
          dpClientAdaptiveChain e 0 1 1 1 1 1 1 2 3 (1 / 2) 0 0 0 M_prev_fn mu_prev_fn
            hM_prev hmu_prev (fun n ↦ (D_g n).1))
        (composedPrivacyEps 2 2 3 (1 / 2) (1 / 4)) (1 / 4) := by
  intro e M_prev_fn mu_prev_fn hM_prev hmu_prev
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isDifferentiallyPrivate_dpClientM e 1 1 one_pos one_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 0 0 0 0
  · exact isDifferentiallyPrivate_dpClientLam_normalized e 1 0 zero_le_one 1 zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 0 0
  · exact isDifferentiallyPrivate_dpClientJoint e 0 zero_le_one 1 one_pos one_pos zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 0 0 0 0
  · exact isDifferentiallyPrivate_dpClientAdaptiveChain e 0 zero_le_one 1 one_pos one_pos
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 0 0 0 M_prev_fn mu_prev_fn hM_prev hmu_prev

end AdaptiveMomentsComposition

end Papers.arxiv_2610_13631
