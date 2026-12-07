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

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianCalibration
public import PaperLib.InformationTheory.DifferentialPrivacy.MomentsAccountant
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2610_13631.DPAlgorithm

/-!
# Measurable Client Updates and Privacy Parameters for DP-Fed DRO

Provides the foundational privacy sensitivity/noise definitions, `L`-normalized dataset carrier,
matrix Frobenius measurability helpers, Borel measurability of the canonical client updates
(`measurable_dpClientUpdateM`, `measurable_dpClientUpdateLam`), and recursive Bertsekas
dual-multiplier state extraction `dpClientPrefixState` used in
`Papers.arxiv_2610_13631.PrivacyGuarantees`.

## Main declarations

- `Papers.arxiv_2610_13631.clientSensitivityM`,
  `Papers.arxiv_2610_13631.clientSensitivityLam`,
  `Papers.arxiv_2610_13631.sigmaM`, `Papers.arxiv_2610_13631.sigmaLam`,
  `Papers.arxiv_2610_13631.composedPrivacyEps`,
  `Papers.arxiv_2610_13631.NormalizedSample`,
  `Papers.arxiv_2610_13631.ClientRoundOutput`,
  `Papers.arxiv_2610_13631.ClientPrefixTranscript`.
- `Papers.arxiv_2610_13631.measurable_dpClientUpdateM`,
  `Papers.arxiv_2610_13631.measurable_dpClientUpdateLam`,
  `Papers.arxiv_2610_13631.dpClientPrefixState`,
  `Papers.arxiv_2610_13631.measurable_dpClientPrefixState`.

## Source correspondence

- `main.tex`, Section 5 (lines 384–513), and Appendices A.2 (Lemma 1, lines 927–1013),
  A.3 (Lemma 2, lines 1015–1088), and A.6 (Theorem 2, lines 2084–2601).

## Formalization Notes

None in the measurability and sensitivity definitions below; see `README.md#formalization-notes`
for the `ε ≤ 1` regime requirement on single-round Theorem 1.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2610_13631

/-! ### 1. Sensitivities, calibrated Gaussian noise scales, and normalized samples -/

section SensitivitiesAndParameters

/-- Local model update Frobenius sensitivity `Δ_{M, g} := 2 √2 L / (N_g (ρ + 1 / η_g))`
(Section 5, Lemma 1). -/
@[expose] noncomputable def clientSensitivityM (L : ℝ) (N_g : ℕ) (ρ η_g : ℝ) : ℝ :=
  (2 * Real.sqrt 2 * L) / (N_g * (ρ + 1 / η_g))

/-- Local DRO variable sensitivity `Δ_{λ, g} := κ ν_g / N_g` (Section 5, Lemma 2). -/
@[expose] noncomputable def clientSensitivityLam (κ ν_g : ℝ) (N_g : ℕ) : ℝ := κ * ν_g / N_g

/-- Calibrated Gaussian standard deviation `σ_{M, g}` for the local model update
(Section 5, Theorem 1, `main.tex:443–448`). -/
@[expose] noncomputable def sigmaM (L : ℝ) (N_g : ℕ) (ρ η_g ε_M δ_M : ℝ) : ℝ :=
  clientSensitivityM L N_g ρ η_g * Real.sqrt (2 * Real.log (1.25 / δ_M)) / ε_M

/-- Calibrated Gaussian standard deviation `σ_{λ, g}` for the local DRO variable
(Section 5, Theorem 1, `main.tex:450–454`). -/
@[expose] noncomputable def sigmaLam (κ ν_g : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) : ℝ :=
  clientSensitivityLam κ ν_g N_g * Real.sqrt (2 * Real.log (1.25 / δ_lam)) / ε_lam

/-- Composed $T$-round privacy budget `ε̄` from the moments accountant
(Section 5, Theorem 2, `main.tex:495–504`). -/
@[expose] noncomputable def composedPrivacyEps (T : ℕ) (ε_M ε_lam δ δ_bar : ℝ) : ℝ :=
  T * (ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ)) +
    Real.sqrt (T * (ε_M ^ 2 + ε_lam ^ 2) * Real.log (1 / δ_bar) / Real.log (1.25 / δ))

/-- Feature–label sample `(x_n, y_n)` satisfying the feature normalization bound
`‖e x_n‖_2 ≤ L`. -/
@[expose] def NormalizedSample {P : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (L : ℝ) (K : ℕ) : Type _ :=
  { z : E × EuclideanSpace ℝ (Fin K) // ‖WithLp.toLp 2 (e z.1)‖ ≤ L }

/-- Single-round client output pair `(M̃_g^t, λ̃_g^t)` in `Matrix (Fin K) (Fin P) ℝ × ℝ`. -/
abbrev ClientRoundOutput (K P : ℕ) : Type := Matrix (Fin K) (Fin P) ℝ × ℝ

/-- Prefix transcript space entering round `t : Fin T` of the client's adaptive release chain. -/
abbrev ClientPrefixTranscript (K P T : ℕ) (t : Fin T) : Type :=
  InformationTheory.AdaptiveTranscript
    (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P) t.1 t.2.le)

theorem clientSensitivityM_def (L : ℝ) (N_g : ℕ) (ρ η_g : ℝ) :
    clientSensitivityM L N_g ρ η_g = (2 * Real.sqrt 2 * L) / (N_g * (ρ + 1 / η_g)) := rfl

theorem clientSensitivityLam_def (κ ν_g : ℝ) (N_g : ℕ) :
    clientSensitivityLam κ ν_g N_g = κ * ν_g / N_g := rfl

theorem sigmaM_def (L : ℝ) (N_g : ℕ) (ρ η_g ε_M δ_M : ℝ) :
    sigmaM L N_g ρ η_g ε_M δ_M =
      clientSensitivityM L N_g ρ η_g * Real.sqrt (2 * Real.log (1.25 / δ_M)) / ε_M := rfl

theorem sigmaLam_def (κ ν_g : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) :
    sigmaLam κ ν_g N_g ε_lam δ_lam =
      clientSensitivityLam κ ν_g N_g * Real.sqrt (2 * Real.log (1.25 / δ_lam)) / ε_lam := rfl

theorem composedPrivacyEps_def (T : ℕ) (ε_M ε_lam δ δ_bar : ℝ) :
    composedPrivacyEps T ε_M ε_lam δ δ_bar =
      T * (ε_M ^ 2 + ε_lam ^ 2) / (4 * Real.log (1.25 / δ)) +
        Real.sqrt (T * (ε_M ^ 2 + ε_lam ^ 2) * Real.log (1 / δ_bar) / Real.log (1.25 / δ)) := rfl

lemma clientSensitivityM_pos {L : ℝ} (hL : 0 < L) (N_g : ℕ) [NeZero N_g] {ρ η_g : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) : 0 < clientSensitivityM L N_g ρ η_g := by
  have : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  rw [clientSensitivityM_def]; positivity

lemma clientSensitivityLam_pos {κ ν_g : ℝ} (hκν : 0 < κ * ν_g) (N_g : ℕ) [NeZero N_g] :
    0 < clientSensitivityLam κ ν_g N_g := by
  have : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  rw [clientSensitivityLam_def]; positivity

lemma sigmaM_pos {L : ℝ} (hL : 0 < L) (N_g : ℕ) [NeZero N_g] {ρ η_g ε_M δ_M : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η_g) (hε : 0 < ε_M) (hδ0 : 0 < δ_M) (hδ1 : δ_M ≤ 1) :
    0 < sigmaM L N_g ρ η_g ε_M δ_M := by
  have hs := clientSensitivityM_pos hL N_g hρ hη
  have hlog : 0 < Real.log (1.25 / δ_M) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  rw [sigmaM_def]; positivity

lemma sigmaLam_pos {κ ν_g : ℝ} (hκν : 0 < κ * ν_g) (N_g : ℕ) [NeZero N_g]
    {ε_lam δ_lam : ℝ} (hε : 0 < ε_lam) (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) :
    0 < sigmaLam κ ν_g N_g ε_lam δ_lam := by
  have hs := clientSensitivityLam_pos hκν N_g
  have hlog : 0 < Real.log (1.25 / δ_lam) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  rw [sigmaLam_def]; positivity

end SensitivitiesAndParameters

/-! ### 2. Matrix Frobenius measurability and generic proximal matrix sensitivity helper -/

section MatrixHelpers

lemma measurable_matrixFrobeniusEquiv (K P : ℕ) :
    Measurable (matrixFrobeniusEquiv K P) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simpa only [matrixFrobeniusEquiv_apply] using
    (PiLp.continuous_apply 2 (fun _ : Fin K × Fin P ↦ ℝ) (i, j)).measurable

lemma measurable_matrixFrobeniusEquiv_symm (K P : ℕ) :
    Measurable (matrixFrobeniusEquiv K P).symm := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin K × Fin P ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun p ↦ ?_)
  simpa only [matrixFrobeniusEquiv_symm_apply] using (Matrix.measurable_apply (i := p.1) (j := p.2))

lemma matrix_update_sensitivity_of_subgrad_bound {K P N_g : ℕ} [NeZero N_g]
    (g g' : Fin N_g → Matrix (Fin K) (Fin P) ℝ) (b : Matrix (Fin K) (Fin P) ℝ)
    {ρ η_g L : ℝ} (hρ : 0 < ρ) (hη : 0 < η_g)
    (hadj : ∃ j : Fin N_g, ∀ n : Fin N_g, n ≠ j → g n = g' n)
    (hg : ∀ n : Fin N_g, ‖g n‖ ≤ Real.sqrt 2 * L)
    (hg' : ∀ n : Fin N_g, ‖g' n‖ ≤ Real.sqrt 2 * L) :
    ‖(ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g n) + b) -
        (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g' n) + b)‖ ≤
      clientSensitivityM L N_g ρ η_g := by
  obtain ⟨j, hj⟩ := hadj
  have hsum_eq : (∑ n : Fin N_g, (g' n - g n)) = g' j - g j :=
    Finset.sum_eq_single j (fun n _ hn ↦ by rw [hj n hn, sub_self])
      (fun hmem ↦ absurd (Finset.mem_univ j) hmem)
  have hdiff :
      (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g n) + b) -
          (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g' n) + b) =
        ((ρ + η_g⁻¹)⁻¹ * (N_g : ℝ)⁻¹) • (g' j - g j) := by
    have hinner : (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g n) + b) -
        (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g' n) + b) =
        (N_g : ℝ)⁻¹ • ∑ n : Fin N_g, (g' n - g n) := by rw [Finset.sum_sub_distrib, smul_sub]; abel
    rw [← smul_sub, hinner, hsum_eq, smul_smul]
  have hN_pos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  have hcoef_nonneg : 0 ≤ (ρ + η_g⁻¹)⁻¹ * (N_g : ℝ)⁻¹ := by positivity
  have hsub_norm : ‖g' j - g j‖ ≤ 2 * Real.sqrt 2 * L :=
    (norm_sub_le _ _).trans ((add_le_add (hg' j) (hg j)).trans_eq (by ring))
  calc ‖(ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g n) + b) -
          (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g, g' n) + b)‖
      = ((ρ + η_g⁻¹)⁻¹ * (N_g : ℝ)⁻¹) * ‖g' j - g j‖ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg hcoef_nonneg]
    _ ≤ ((ρ + η_g⁻¹)⁻¹ * (N_g : ℝ)⁻¹) * (2 * Real.sqrt 2 * L) :=
          mul_le_mul_of_nonneg_left hsub_norm hcoef_nonneg
    _ = clientSensitivityM L N_g ρ η_g := by
          rw [clientSensitivityM_def, one_div]
          field_simp [hN_pos.ne', (add_pos hρ (inv_pos.mpr hη)).ne', hη.ne']

end MatrixHelpers

/-! ### 3. Client update measurability and recursive prefix state -/

section MeasurableSelectorsAndUpdates

private lemma measurable_robustLossActivePair {K P : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ : ℝ) (x_n : E) (y_n : EuclideanSpace ℝ (Fin K))
    {Ω : Type*} [MeasurableSpace Ω] {M_tilde_fn : Ω → Matrix (Fin K) (Fin P) ℝ}
    {lam_tilde_fn : Ω → ℝ}
    (hM_tilde : Measurable M_tilde_fn) (hlam_tilde : Measurable lam_tilde_fn) :
    @Measurable Ω (Fin K × Fin K) _ ⊤ fun ω ↦
      robustLossActivePair e κ (M_tilde_fn ω) x_n y_n (lam_tilde_fn ω) := by
  refine measurable_choose_argmax_finset (fun ω (q : Fin K × Fin K) ↦
    (M_tilde_fn ω *ᵥ e x_n) q.2 - (M_tilde_fn ω *ᵥ e x_n) q.1 +
      (if q.2 = q.1 then (0 : ℝ) else 1) -
      (if oneHotLabel q.1 = y_n then 0 else κ * lam_tilde_fn ω)) fun q ↦ ?_
  have hmv : ∀ k : Fin K, Measurable fun ω : Ω ↦ (M_tilde_fn ω *ᵥ e x_n) k := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun p _ ↦
      (hM_tilde.eval_matrix (i := k) (j := p)).mul_const _
  have hpen : Measurable fun ω : Ω ↦
      if oneHotLabel q.1 = y_n then (0 : ℝ) else κ * lam_tilde_fn ω := by
    by_cases hq : oneHotLabel q.1 = y_n <;> simp [hq, hlam_tilde.const_mul]
  exact (((hmv q.2).sub (hmv q.1)).add measurable_const).sub hpen

/-- Measurability of `dpClientUpdateM` composed with measurable history functions. -/
lemma measurable_dpClientUpdateM {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (κ γ ρ η_g : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    {Ω : Type*} [MeasurableSpace Ω]
    {M_prev_fn M_tilde_fn mu_fn : Ω → Matrix (Fin K) (Fin P) ℝ} {lam_tilde_fn tau_fn : Ω → ℝ}
    (hM_prev : Measurable M_prev_fn) (hM_tilde : Measurable M_tilde_fn)
    (hlam_tilde : Measurable lam_tilde_fn) (hmu : Measurable mu_fn) (htau : Measurable tau_fn) :
    Measurable fun ω : Ω ↦ dpClientUpdateM e κ γ ρ η_g D_g
      (M_prev_fn ω) (M_tilde_fn ω) (lam_tilde_fn ω) (mu_fn ω) (tau_fn ω) := by
  have hrob : ∀ n : Fin N_g, Measurable fun ω : Ω ↦
      subgradRobustLossM e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) := fun n ↦
    Measurable.of_eval_matrix _ fun i j ↦
      (measurable_from_top fun p : Fin K × Fin K ↦
        Matrix.vecMulVec (oneHotLabel p.2 - oneHotLabel p.1).ofLp (e (D_g n).1) i j).comp
        (measurable_robustLossActivePair e κ (D_g n).1 (D_g n).2 hM_tilde hlam_tilde)
  have hcoeff : Measurable fun ω : Ω ↦
      max 0 (tau_fn ω + γ * (dualNormPenalty e (M_tilde_fn ω) - lam_tilde_fn ω)) :=
    measurable_const.max
      (htau.add (((measurable_dualNormPenalty e).comp hM_tilde).sub hlam_tilde |>.const_mul γ))
  have hsubgrad_dual : Measurable fun ω : Ω ↦ subgradDualNormPenalty e (M_tilde_fn ω) :=
    (measurable_subgradDualNormPenalty e).comp hM_tilde
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hentry :
      (fun ω : Ω ↦ dpClientUpdateM e κ γ ρ η_g D_g
          (M_prev_fn ω) (M_tilde_fn ω) (lam_tilde_fn ω) (mu_fn ω) (tau_fn ω) i j) =
        fun ω : Ω ↦ (ρ + η_g⁻¹)⁻¹ *
          (-((N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
              subgradRobustLossM e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) i j +
            max 0 (tau_fn ω + γ * (dualNormPenalty e (M_tilde_fn ω) - lam_tilde_fn ω)) *
              subgradDualNormPenalty e (M_tilde_fn ω) i j) +
            ρ * (M_prev_fn ω i j - mu_fn ω i j) + η_g⁻¹ * M_tilde_fn ω i j) := by
    ext ω
    have hsplit : dpClientUpdateM e κ γ ρ η_g D_g
        (M_prev_fn ω) (M_tilde_fn ω) (lam_tilde_fn ω) (mu_fn ω) (tau_fn ω) =
        (ρ + η_g⁻¹)⁻¹ • (-((N_g : ℝ)⁻¹ • ∑ n : Fin N_g,
            subgradRobustLossM e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) +
          (max 0 (tau_fn ω + γ * (dualNormPenalty e (M_tilde_fn ω) - lam_tilde_fn ω))) •
            subgradDualNormPenalty e (M_tilde_fn ω)) +
          ρ • (M_prev_fn ω - mu_fn ω) + η_g⁻¹ • M_tilde_fn ω) := rfl
    rw [hsplit]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.sum_apply, smul_eq_mul]
  rw [hentry]
  have hsum_meas : Measurable fun ω : Ω ↦ ∑ n : Fin N_g,
      subgradRobustLossM e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) i j :=
    Finset.measurable_sum Finset.univ fun n _ ↦ (hrob n).eval_matrix
  exact ((hsum_meas.const_mul _ |>.add (hcoeff.mul hsubgrad_dual.eval_matrix)).neg.add
    ((hM_prev.eval_matrix.sub hmu.eval_matrix).const_mul _)).add
    (hM_tilde.eval_matrix.const_mul _) |>.const_mul _

private lemma subgradNonsmoothLam_eq {K P N_g : ℕ} [NeZero K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) (tau_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    subgradNonsmoothLam e κ γ samples tau_g M_g lam_g =
      (N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
        subgradRobustLossLam e κ M_g (samples n).1 (samples n).2 lam_g +
      subgradBertsekasLam e γ tau_g M_g lam_g := rfl

/-- Measurability of `dpClientUpdateLam` composed with measurable history functions. -/
lemma measurable_dpClientUpdateLam {K P N_g : ℕ} [NeZero K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g κ γ ν_g : ℝ) (D_g : Fin N_g → E × EuclideanSpace ℝ (Fin K))
    {Ω : Type*} [MeasurableSpace Ω] {M_tilde_fn : Ω → Matrix (Fin K) (Fin P) ℝ}
    {lam_tilde_fn tau_fn : Ω → ℝ} (hM_tilde : Measurable M_tilde_fn)
    (hlam_tilde : Measurable lam_tilde_fn) (htau : Measurable tau_fn) :
    Measurable fun ω : Ω ↦
      dpClientUpdateLam e r_g κ γ ν_g D_g (M_tilde_fn ω) (lam_tilde_fn ω) (tau_fn ω) := by
  have hrob : ∀ n : Fin N_g, Measurable fun ω : Ω ↦
      subgradRobustLossLam e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) := fun n ↦
    (measurable_from_top fun p : Fin K × Fin K ↦
      if oneHotLabel p.1 = (D_g n).2 then (0 : ℝ) else -κ).comp
      (measurable_robustLossActivePair e κ (D_g n).1 (D_g n).2 hM_tilde hlam_tilde)
  have hbert : Measurable fun ω : Ω ↦
      subgradBertsekasLam e γ (tau_fn ω) (M_tilde_fn ω) (lam_tilde_fn ω) :=
    (measurable_const.max
      (htau.add (((measurable_dualNormPenalty e).comp hM_tilde).sub hlam_tilde |>.const_mul γ))).neg
  have hunfold :
      (fun ω : Ω ↦ dpClientUpdateLam e r_g κ γ ν_g D_g (M_tilde_fn ω) (lam_tilde_fn ω) (tau_fn ω)) =
        fun ω : Ω ↦ lam_tilde_fn ω - ν_g * (r_g +
          ((N_g : ℝ)⁻¹ * ∑ n : Fin N_g,
              subgradRobustLossLam e κ (M_tilde_fn ω) (D_g n).1 (D_g n).2 (lam_tilde_fn ω) +
            subgradBertsekasLam e γ (tau_fn ω) (M_tilde_fn ω) (lam_tilde_fn ω))) := by
    ext ω; rw [dpClientUpdateLam_def, subgradNonsmoothLam_eq]
  rw [hunfold]
  exact hlam_tilde.sub ((measurable_const.add
    (((Finset.measurable_sum Finset.univ fun n _ ↦ hrob n).const_mul _).add hbert)).const_mul ν_g)

/-- Recursive extraction of client `g`'s local state `(M̃_g^{k-1}, λ̃_g^{k-1}, τ_g^{k-1})`
entering round `k` from a prefix transcript `h` of perturbed releases `(M̃_g^0, λ̃_g^0), ...,
(M̃_g^{k-1}, λ̃_g^{k-1})`, following Algorithm 2 (`dpFedDROStep_tau`). -/
noncomputable def dpClientPrefixState {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ) {T : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ T),
      InformationTheory.AdaptiveTranscript
        (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P) k hk) →
        Matrix (Fin K) (Fin P) ℝ × ℝ × ℝ
  | 0, _, _ => (M_tilde_init, lam_tilde_init, tau_init)
  | m + 1, hm, h =>
      let prev := dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init
        m (Nat.le_of_succ_le hm) h.1
      (h.2.1, h.2.2, max 0 (prev.2.2 + γ * (dualNormPenalty e h.2.1 - h.2.2)))

/-- Unfolding formula for `dpClientPrefixState` at round `0`. -/
@[simp]
lemma dpClientPrefixState_zero {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ) {T : ℕ}
    (h0 : 0 ≤ T)
    (h : InformationTheory.AdaptiveTranscript
      (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P) 0 h0)) :
    dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init 0 h0 h =
      (M_tilde_init, lam_tilde_init, tau_init) := by
  rw [dpClientPrefixState]

/-- Measurability of the recursive client prefix state `dpClientPrefixState`. -/
lemma measurable_dpClientPrefixState {K P : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (γ : ℝ)
    (M_tilde_init : Matrix (Fin K) (Fin P) ℝ) (lam_tilde_init tau_init : ℝ) {T : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ T),
      Measurable (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init (T := T) k hk)
  | 0, _ => measurable_const
  | m + 1, hm => by
      have ih := measurable_dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init
        (T := T) m (Nat.le_of_succ_le hm)
      have hM : Measurable fun h : InformationTheory.AdaptiveTranscript
          (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P)
            (m + 1) hm) ↦ h.2.1 := measurable_fst.comp measurable_snd
      have hlam : Measurable fun h : InformationTheory.AdaptiveTranscript
          (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P)
            (m + 1) hm) ↦ h.2.2 := measurable_snd.comp measurable_snd
      have htau_prev : Measurable fun h : InformationTheory.AdaptiveTranscript
          (InformationTheory.adaptivePrefixSpaces (fun _ : Fin T ↦ ClientRoundOutput K P)
            (m + 1) hm) ↦
          (dpClientPrefixState e γ M_tilde_init lam_tilde_init tau_init
            m (Nat.le_of_succ_le hm) h.1).2.2 :=
        measurable_snd.comp (measurable_snd.comp (ih.comp measurable_fst))
      exact hM.prodMk (hlam.prodMk (measurable_const.max
        (htau_prev.add (((measurable_dualNormPenalty e).comp hM).sub hlam |>.const_mul γ))))

end MeasurableSelectorsAndUpdates

end Papers.arxiv_2610_13631
