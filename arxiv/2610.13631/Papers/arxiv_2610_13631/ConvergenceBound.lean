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
public import Papers.arxiv_2610_13631.RademacherTraceSpace
public import Papers.arxiv_2610_13631.SingleIterationBound
public import Papers.arxiv_2610_13631.TrajectoryMemLp

/-!
# Ergodic Convergence Bound for DP-Fed DRO

Formalizes Section 6 and Appendix A.7 (lines 3013–3348) of `arXiv:2610.13631v1`.

## Main declarations
- `Papers.arxiv_2610_13631.subgradBoundLam`, `Papers.arxiv_2610_13631.noiseSubgradM`,
  `Papers.arxiv_2610_13631.noiseSubgradLam`, `Papers.arxiv_2610_13631.etaStep`,
  `Papers.arxiv_2610_13631.nuStep`, `Papers.arxiv_2610_13631.convergenceConstM1`,
  `Papers.arxiv_2610_13631.convergenceConstM2`,
  `Papers.arxiv_2610_13631.calibrated_variance_M_eq`,
  `Papers.arxiv_2610_13631.calibrated_variance_lam_eq`.
- `Papers.arxiv_2610_13631.integrable_ergodicConvergenceMetric_traceMeasure`,
  `Papers.arxiv_2610_13631.ergodic_convergence_dp_fed_dro`,
  `Papers.arxiv_2610_13631.ergodic_convergence_dp_fed_dro_rademacher`.

## Source correspondence
- `main.tex`, lines 600–624 and 3013–3348.

## Formalization Notes
- In `arXiv:2610.13631v1` (lines 600–608, 3095–3106), expectation step Eq. (178)
  uses `L²` penalty-subgradient bounds under Gaussian noise (`ergodic_convergence_dp_fed_dro`),
  whereas pathwise bounds hold under bounded Rademacher noise
  (`ergodic_convergence_dp_fed_dro_rademacher`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2610_13631

section ParametersAndCancellation

private lemma log_div_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < Real.log (1.25 / δ) :=
  Real.log_pos (by rw [one_lt_div hδ0]; linarith)

/-- Unpenalized scalar DRO dual subgradient bound `S_g := max{r_g, κ - r_g}`. -/
def subgradBoundLam (r_g κ : ℝ) : ℝ := max r_g (κ - r_g)
/-- Definitional unfolding of `subgradBoundLam`. -/
theorem subgradBoundLam_def (r_g κ : ℝ) : subgradBoundLam r_g κ = max r_g (κ - r_g) := by rfl
/-- Nonnegativity `0 ≤ max{r_g, κ - r_g}` whenever `0 ≤ κ`. -/
theorem subgradBoundLam_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (r_g : ℝ) : 0 ≤ subgradBoundLam r_g κ := by
  rw [subgradBoundLam_def]; linarith [le_max_left r_g (κ - r_g), le_max_right r_g (κ - r_g)]

/-- Effective noisy matrix-block subgradient constant `D_{M,g}`. -/
noncomputable def noiseSubgradM (L C : ℝ) (K P N_g : ℕ) (ε_M δ_M : ℝ) : ℝ :=
  Real.sqrt (2 * (L + C) ^ 2 +
    16 * (K : ℝ) * (P : ℝ) * L ^ 2 * Real.log (1.25 / δ_M) / ((N_g : ℝ) ^ 2 * ε_M ^ 2))
/-- Definitional unfolding of `noiseSubgradM`. -/
theorem noiseSubgradM_def (L C : ℝ) (K P N_g : ℕ) (ε_M δ_M : ℝ) :
    noiseSubgradM L C K P N_g ε_M δ_M = Real.sqrt (2 * (L + C) ^ 2 +
      16 * (K : ℝ) * (P : ℝ) * L ^ 2 * Real.log (1.25 / δ_M) / ((N_g : ℝ) ^ 2 * ε_M ^ 2)) := by
  rfl
/-- Strict positivity of `noiseSubgradM` for `0 ≤ L`, `0 < C`, `N_g ≠ 0`, `0 < ε_M`, and
`δ_M ∈ (0, 1]`. -/
theorem noiseSubgradM_pos {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (K P N_g : ℕ) [NeZero N_g]
    {ε_M : ℝ} (hε : 0 < ε_M) {δ_M : ℝ} (hδ0 : 0 < δ_M) (hδ1 : δ_M ≤ 1) :
    0 < noiseSubgradM L C K P N_g ε_M δ_M := by
  rw [noiseSubgradM_def]
  have hlog := (log_div_pos hδ0 hδ1).le
  have hLC : 0 < L + C := by linarith
  have hden : 0 < (N_g : ℝ) ^ 2 * ε_M ^ 2 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N_g)) 2) (pow_pos hε 2)
  exact Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) hden.le))

/-- Effective noisy scalar-block subgradient constant `D_{λ,g}`. -/
noncomputable def noiseSubgradLam (r_g κ V : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) : ℝ :=
  Real.sqrt ((subgradBoundLam r_g κ + V) ^ 2 +
    2 * κ ^ 2 * Real.log (1.25 / δ_lam) / ((N_g : ℝ) ^ 2 * ε_lam ^ 2))
/-- Definitional unfolding of `noiseSubgradLam`. -/
theorem noiseSubgradLam_def (r_g κ V : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) :
    noiseSubgradLam r_g κ V N_g ε_lam δ_lam = Real.sqrt ((subgradBoundLam r_g κ + V) ^ 2 +
      2 * κ ^ 2 * Real.log (1.25 / δ_lam) / ((N_g : ℝ) ^ 2 * ε_lam ^ 2)) := by rfl
/-- Strict positivity of `noiseSubgradLam` for `0 ≤ κ`, `0 < V`, `N_g ≠ 0`, `0 < ε_lam`, and
`δ_lam ∈ (0, 1]`. -/
theorem noiseSubgradLam_pos (r_g : ℝ) {κ V : ℝ} (hκ : 0 ≤ κ) (hV : 0 < V) (N_g : ℕ) [NeZero N_g]
    {ε_lam : ℝ} (hε : 0 < ε_lam) {δ_lam : ℝ} (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) :
    0 < noiseSubgradLam r_g κ V N_g ε_lam δ_lam := by
  rw [noiseSubgradLam_def]
  have hlog := (log_div_pos hδ0 hδ1).le
  have hSV : 0 < subgradBoundLam r_g κ + V := by linarith [subgradBoundLam_nonneg hκ r_g]
  have hden : 0 < (N_g : ℝ) ^ 2 * ε_lam ^ 2 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos N_g)) 2) (pow_pos hε 2)
  exact Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) hden.le))

/-- Horizon-calibrated matrix-block proximal step size `η_g`. -/
noncomputable def etaStep (c_M : ℝ) (T : ℕ) (L C : ℝ) (K P N_g : ℕ) (ε_M δ_M : ℝ) : ℝ :=
  c_M / Real.sqrt ((T : ℝ) * (2 * (L + C) ^ 2 +
    16 * (K : ℝ) * (P : ℝ) * L ^ 2 * Real.log (1.25 / δ_M) / ((N_g : ℝ) ^ 2 * ε_M ^ 2)))
/-- Definitional unfolding of `etaStep`. -/
theorem etaStep_def (c_M : ℝ) (T : ℕ) (L C : ℝ) (K P N_g : ℕ) (ε_M δ_M : ℝ) :
    etaStep c_M T L C K P N_g ε_M δ_M = c_M / Real.sqrt ((T : ℝ) * (2 * (L + C) ^ 2 +
      16 * (K : ℝ) * (P : ℝ) * L ^ 2 * Real.log (1.25 / δ_M) / ((N_g : ℝ) ^ 2 * ε_M ^ 2))) := by
  rfl
/-- Factorization `η_g = c_M / (√T * D_{M,g})` separating `T` from `noiseSubgradM`. -/
theorem etaStep_eq_div (c_M : ℝ) (T : ℕ) (L C : ℝ) (K P N_g : ℕ) (ε_M δ_M : ℝ) :
    etaStep c_M T L C K P N_g ε_M δ_M =
      c_M / (Real.sqrt (T : ℝ) * noiseSubgradM L C K P N_g ε_M δ_M) := by
  rw [etaStep_def, noiseSubgradM_def, Real.sqrt_mul (Nat.cast_nonneg T)]
/-- Strict positivity of `etaStep` for `0 < c_M`, `1 ≤ T`, `0 ≤ L`, `0 < C`, `N_g ≠ 0`,
`0 < ε_M`, and `δ_M ∈ (0, 1]`. -/
theorem etaStep_pos {c_M : ℝ} (hcM : 0 < c_M) {T : ℕ} (hT : 1 ≤ T) {L C : ℝ} (hL : 0 ≤ L)
    (hC : 0 < C) (K P N_g : ℕ) [NeZero N_g] {ε_M : ℝ} (hε : 0 < ε_M) {δ_M : ℝ} (hδ0 : 0 < δ_M)
    (hδ1 : δ_M ≤ 1) : 0 < etaStep c_M T L C K P N_g ε_M δ_M := by
  rw [etaStep_eq_div]; exact div_pos hcM (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (noiseSubgradM_pos hL hC K P N_g hε hδ0 hδ1))
/-- Antitone monotonicity of `etaStep` with respect to the matrix penalty constant `C`. -/
theorem etaStep_antitone_C {c_M : ℝ} (hcM : 0 ≤ c_M) {T : ℕ} (hT : 1 ≤ T) {L C₁ C₂ : ℝ}
    (hL : 0 ≤ L) (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂) (K P N_g : ℕ) [NeZero N_g] {ε_M : ℝ}
    (hε : 0 < ε_M) {δ_M : ℝ} (hδ0 : 0 < δ_M) (hδ1 : δ_M ≤ 1) :
    etaStep c_M T L C₂ K P N_g ε_M δ_M ≤ etaStep c_M T L C₁ K P N_g ε_M δ_M := by
  rw [etaStep_eq_div, etaStep_eq_div]; have hTs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hD : noiseSubgradM L C₁ K P N_g ε_M δ_M ≤ noiseSubgradM L C₂ K P N_g ε_M δ_M := by
    rw [noiseSubgradM_def, noiseSubgradM_def]; exact Real.sqrt_le_sqrt (add_le_add
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (by linarith)) zero_le_two) le_rfl)
  exact div_le_div_of_nonneg_left hcM
    (mul_pos hTs (noiseSubgradM_pos hL hC₁ K P N_g hε hδ0 hδ1))
    (mul_le_mul_of_nonneg_left hD hTs.le)

/-- Horizon-calibrated scalar-block proximal step size `ν_g`. -/
noncomputable def nuStep (c_lam : ℝ) (T : ℕ) (r_g κ V : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) : ℝ :=
  c_lam / Real.sqrt ((T : ℝ) * ((subgradBoundLam r_g κ + V) ^ 2 +
    2 * κ ^ 2 * Real.log (1.25 / δ_lam) / ((N_g : ℝ) ^ 2 * ε_lam ^ 2)))
/-- Definitional unfolding of `nuStep`. -/
theorem nuStep_def (c_lam : ℝ) (T : ℕ) (r_g κ V : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) :
    nuStep c_lam T r_g κ V N_g ε_lam δ_lam = c_lam / Real.sqrt ((T : ℝ) *
      ((subgradBoundLam r_g κ + V) ^ 2 +
        2 * κ ^ 2 * Real.log (1.25 / δ_lam) / ((N_g : ℝ) ^ 2 * ε_lam ^ 2))) := by rfl
/-- Factorization `ν_g = c_{λ,g} / (√T * D_{λ,g})` separating `T` from `noiseSubgradLam`. -/
theorem nuStep_eq_div (c_lam : ℝ) (T : ℕ) (r_g κ V : ℝ) (N_g : ℕ) (ε_lam δ_lam : ℝ) :
    nuStep c_lam T r_g κ V N_g ε_lam δ_lam =
      c_lam / (Real.sqrt (T : ℝ) * noiseSubgradLam r_g κ V N_g ε_lam δ_lam) := by
  rw [nuStep_def, noiseSubgradLam_def, Real.sqrt_mul (Nat.cast_nonneg T)]
/-- Strict positivity of `nuStep` for `0 < c_lam`, `1 ≤ T`, `0 ≤ κ`, `0 < V`, `N_g ≠ 0`,
`0 < ε_lam`, and `δ_lam ∈ (0, 1]`. -/
theorem nuStep_pos {c_lam : ℝ} (hclam : 0 < c_lam) {T : ℕ} (hT : 1 ≤ T) (r_g : ℝ) {κ V : ℝ}
    (hκ : 0 ≤ κ) (hV : 0 < V) (N_g : ℕ) [NeZero N_g] {ε_lam : ℝ} (hε : 0 < ε_lam) {δ_lam : ℝ}
    (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) : 0 < nuStep c_lam T r_g κ V N_g ε_lam δ_lam := by
  rw [nuStep_eq_div]; exact div_pos hclam (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    (noiseSubgradLam_pos r_g hκ hV N_g hε hδ0 hδ1))
/-- Antitone monotonicity of `nuStep` with respect to the scalar penalty constant `V`. -/
theorem nuStep_antitone_V {c_lam : ℝ} (hclam : 0 ≤ c_lam) {T : ℕ} (hT : 1 ≤ T) (r_g : ℝ)
    {κ V₁ V₂ : ℝ} (hκ : 0 ≤ κ) (hV₁ : 0 < V₁) (hV : V₁ ≤ V₂) (N_g : ℕ) [NeZero N_g] {ε_lam : ℝ}
    (hε : 0 < ε_lam) {δ_lam : ℝ} (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) :
    nuStep c_lam T r_g κ V₂ N_g ε_lam δ_lam ≤ nuStep c_lam T r_g κ V₁ N_g ε_lam δ_lam := by
  rw [nuStep_eq_div, nuStep_eq_div]; have hS := subgradBoundLam_nonneg hκ r_g
  have hTs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  have hD : noiseSubgradLam r_g κ V₁ N_g ε_lam δ_lam ≤
      noiseSubgradLam r_g κ V₂ N_g ε_lam δ_lam := by
    rw [noiseSubgradLam_def, noiseSubgradLam_def]
    exact Real.sqrt_le_sqrt (add_le_add (sq_le_sq' (by linarith) (by linarith)) le_rfl)
  exact div_le_div_of_nonneg_left hclam
    (mul_pos hTs (noiseSubgradLam_pos r_g hκ hV₁ N_g hε hδ0 hδ1))
    (mul_le_mul_of_nonneg_left hD hTs.le)

/-- Leading `O(1 / √T)` convergence rate constant `M_{1,T}`. -/
noncomputable def convergenceConstM1 {G : ℕ} (α : Fin G → ℝ) (c_M : ℝ) (c_lam r : Fin G → ℝ)
    (L C κ V : ℝ) (K P : ℕ) (N : Fin G → ℕ) (ε_M δ_M ε_lam δ_lam : ℝ) : ℝ :=
  c_M * (∑ g : Fin G, α g * noiseSubgradM L C K P (N g) ε_M δ_M) +
    ∑ g : Fin G, α g * c_lam g * noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam
/-- Definitional unfolding of `convergenceConstM1`. -/
theorem convergenceConstM1_def {G : ℕ} (α : Fin G → ℝ) (c_M : ℝ) (c_lam r : Fin G → ℝ)
    (L C κ V : ℝ) (K P : ℕ) (N : Fin G → ℕ) (ε_M δ_M ε_lam δ_lam : ℝ) :
    convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam =
      c_M * (∑ g : Fin G, α g * noiseSubgradM L C K P (N g) ε_M δ_M) +
        ∑ g : Fin G, α g * c_lam g * noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam := by rfl

/-- Consensus `O(1 / T)` convergence rate constant `M_2`. -/
noncomputable def convergenceConstM2 (ρ c_M β : ℝ) : ℝ := (ρ / 2) * c_M ^ 2 + β ^ 2 / (2 * ρ)
/-- Definitional unfolding of `convergenceConstM2`. -/
theorem convergenceConstM2_def (ρ c_M β : ℝ) :
    convergenceConstM2 ρ c_M β = (ρ / 2) * c_M ^ 2 + β ^ 2 / (2 * ρ) := by rfl

/-- Exact step-size cancellation for the DP-calibrated matrix perturbation variance. -/
theorem calibrated_variance_M_eq (K P N_g : ℕ) [NeZero N_g] (L : ℝ) {ρ η_g : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η_g) {ε_M : ℝ} (hε : 0 < ε_M) {δ_M : ℝ} (hδ0 : 0 < δ_M) (hδ1 : δ_M ≤ 1) :
    (ρ + η_g⁻¹) ^ 2 * ((K * P : ℝ) * sigmaM L N_g ρ η_g ε_M δ_M ^ 2) =
      16 * (K : ℝ) * (P : ℝ) * L ^ 2 * Real.log (1.25 / δ_M) / ((N_g : ℝ) ^ 2 * ε_M ^ 2) := by
  have hc := (add_pos hρ (inv_pos.mpr hη)).ne'
  have hN : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_g)
  have hlog := mul_nonneg zero_le_two (log_div_pos hδ0 hδ1).le
  rw [sigmaM_def, clientSensitivityM_def, one_div, div_pow, mul_pow, Real.sq_sqrt hlog,
    div_pow, mul_pow]
  field_simp [hc, hN, hε.ne']
  rw [Real.sq_sqrt zero_le_two]; ring

/-- Exact step-size cancellation for the DP-calibrated scalar perturbation variance. -/
theorem calibrated_variance_lam_eq (κ : ℝ) {ν_g : ℝ} (hν : 0 < ν_g) (N_g : ℕ) [NeZero N_g]
    {ε_lam : ℝ} (hε : 0 < ε_lam) {δ_lam : ℝ} (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) :
    sigmaLam κ ν_g N_g ε_lam δ_lam ^ 2 / ν_g ^ 2 =
      2 * κ ^ 2 * Real.log (1.25 / δ_lam) / ((N_g : ℝ) ^ 2 * ε_lam ^ 2) := by
  have hN : (N_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_g)
  have hlog := mul_nonneg zero_le_two (log_div_pos hδ0 hδ1).le
  rw [sigmaLam_def, clientSensitivityLam_def, div_pow, mul_pow, Real.sq_sqrt hlog, div_pow, mul_pow]
  field_simp [hν.ne', hN, hε.ne']

end ParametersAndCancellation

section ExpectationAndConvergence

private lemma integral_add_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, f ω + g ω + h ω ∂μ = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) + ∫ ω, h ω ∂μ := by
  have hfg : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private lemma integral_sq_le_of_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z Y : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hZ : Integrable (fun ω ↦ Z ω ^ 2) μ) (hY : MemLp Y 2 μ) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZY : ∀ ω, Z ω ≤ A + Y ω) (hY_sq : ∫ ω, Y ω ^ 2 ∂μ ≤ B ^ 2) :
    ∫ ω, Z ω ^ 2 ∂μ ≤ (A + B) ^ 2 := by
  have hintY := hY.integrable one_le_two; have hintY2 := hY.integrable_sq
  have hY_mean : ∫ ω, Y ω ∂μ ≤ B := by
    have hnn : 0 ≤ ∫ ω, (Y ω - B) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [show (fun ω ↦ (Y ω - B) ^ 2) = fun ω ↦ Y ω ^ 2 + (-2 * B) * Y ω + B ^ 2 by ext; ring,
      integral_add_three hintY2 (hintY.const_mul (-2 * B)) (integrable_const (B ^ 2)),
      integral_const_mul, show (∫ _ : Ω, B ^ 2 ∂μ) = B ^ 2 by simp] at hnn; nlinarith
  have hsum_int : Integrable (fun ω ↦ A ^ 2 + (2 * A) * Y ω + Y ω ^ 2) μ :=
    ((integrable_const (A ^ 2)).add (hintY.const_mul (2 * A))).add hintY2
  have hmono := integral_mono hZ hsum_int fun ω ↦
    (sq_le_sq' (by linarith [hZ_nn ω, hZY ω]) (hZY ω)).trans_eq (by ring)
  rw [integral_add_three (integrable_const (A ^ 2)) (hintY.const_mul (2 * A)) hintY2,
    show (∫ _ : Ω, A ^ 2 ∂μ) = A ^ 2 by simp, integral_const_mul] at hmono
  nlinarith [mul_le_mul_of_nonneg_left hY_mean (show 0 ≤ 2 * A by positivity)]

private lemma step_tradeoff_le {a c D T_r s x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hD : 0 < D)
    (hT : 0 < T_r) (hs : s ^ 2 ≤ c ^ 2) (hx : x = c / (Real.sqrt T_r * D)) :
    a * ((x / 2) * D ^ 2) + (s ^ 2 / T_r) * (a * (2 * x)⁻¹) ≤ a * c * D / Real.sqrt T_r := by
  have hTs := Real.sqrt_pos.mpr hT; have hx_pos : 0 < x := hx ▸ div_pos hc (mul_pos hTs hD)
  have h1 : (x / 2) * D ^ 2 + s ^ 2 / (2 * T_r * x) ≤ c * D / Real.sqrt T_r := by
    have hle := div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2 * T_r * x)
    have heq : (x / 2) * D ^ 2 + c ^ 2 / (2 * T_r * x) = c * D / Real.sqrt T_r := by
      rw [hx]; field_simp [hc.ne', hD.ne', hT.ne', hTs.ne']; rw [Real.sq_sqrt hT.le]; ring
    linarith
  have heqL : a * ((x / 2) * D ^ 2) + (s ^ 2 / T_r) * (a * (2 * x)⁻¹) =
      a * ((x / 2) * D ^ 2 + s ^ 2 / (2 * T_r * x)) := by field_simp [hx_pos.ne', hT.ne']
  rw [heqL, mul_assoc a c D, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 ha

private lemma memLp_two_of_fintype {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [OpensMeasurableSpace F] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → F) : MemLp f 2 μ := by
  let _ := Fintype.ofFinite Ω
  exact MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f)) (∑ ω : Ω, ‖f ω‖)
    (Filter.Eventually.of_forall fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ ω))

private noncomputable def clientRoundTerm {K P : ℕ} (η_g ν_g c d : ℝ)
    (A ξ M_diff : Matrix (Fin K) (Fin P) ℝ) (b ζ lam_diff : ℝ) : ℝ :=
  (η_g / 2) * ‖A - c • ξ‖ ^ 2 + (ν_g / 2) * |b - d * ζ| ^ 2 -
    c * ⟪ξ, M_diff⟫ - d * ζ * lam_diff

private lemma round_expectation_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K P : ℕ} {A M_diff ξ : Ω → Matrix (Fin K) (Fin P) ℝ}
    {b Yl ζ : Ω → ℝ} {η_g ν_g : ℝ} (hη : 0 < η_g) (hν : 0 < ν_g) (c d B_M B_lam V_ξ V_ζ : ℝ)
    (hind_ξ : IndepFun (fun ω ↦ (η_g * c) • (matrixFrobeniusEquiv K P).symm (A ω) +
      c • (matrixFrobeniusEquiv K P).symm (M_diff ω))
      (fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)) μ)
    (hind_ζ : IndepFun (fun ω ↦ (ν_g * d) * b ω + d * Yl ω) ζ μ)
    (hA : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (A ω)) 2 μ)
    (hM : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (M_diff ω)) 2 μ) (hb : MemLp b 2 μ)
    (hYl : MemLp Yl 2 μ) (hξ : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)) 2 μ)
    (hζ : MemLp ζ 2 μ) (hA_sq : ∫ ω, ‖A ω‖ ^ 2 ∂μ ≤ B_M) (hb_sq : ∫ ω, (b ω) ^ 2 ∂μ ≤ B_lam)
    (hξ_0 : ∫ ω, (matrixFrobeniusEquiv K P).symm (ξ ω) ∂μ = 0) (hξ_v : ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ V_ξ)
    (hζ_0 : ∫ ω, ζ ω ∂μ = 0) (hζ_v : ∫ ω, (ζ ω) ^ 2 ∂μ ≤ V_ζ) :
    let R := fun ω ↦ clientRoundTerm η_g ν_g c d (A ω) (ξ ω) (M_diff ω) (b ω) (ζ ω) (Yl ω)
    Integrable R μ ∧
      ∫ ω, R ω ∂μ ≤ (η_g / 2) * (B_M + c ^ 2 * V_ξ) + (ν_g / 2) * (B_lam + d ^ 2 * V_ζ) := by
  intro R; let uA := fun ω ↦ (matrixFrobeniusEquiv K P).symm (A ω)
  let uM := fun ω ↦ (matrixFrobeniusEquiv K P).symm (M_diff ω)
  let uξ := fun ω ↦ (matrixFrobeniusEquiv K P).symm (ξ ω)
  let WM := fun ω ↦ (η_g * c) • uA ω + c • uM ω; let Wl := fun ω ↦ (ν_g * d) * b ω + d * Yl ω
  have hWM : MemLp WM 2 μ := (hA.const_smul (η_g * c)).add (hM.const_smul c)
  have hWl : MemLp Wl 2 μ := (hb.const_mul (ν_g * d)).add (hYl.const_mul d)
  let F1 := fun ω ↦ (η_g / 2) * ‖uA ω‖ ^ 2 + (ν_g / 2) * (b ω) ^ 2
  let F2 := fun ω ↦ (η_g / 2 * c ^ 2) * ‖uξ ω‖ ^ 2 + (ν_g / 2 * d ^ 2) * (ζ ω) ^ 2
  let F3 := fun ω ↦ -⟪WM ω, uξ ω⟫ - Wl ω * ζ ω
  have hR_eq : R = fun ω ↦ F1 ω + F2 ω + F3 ω := funext fun ω ↦ by
    dsimp [R, clientRoundTerm, F1, F2, F3, WM, Wl, uA, uM, uξ]
    rw [← (matrixFrobeniusEquiv K P).symm.norm_map, map_sub, map_smul, sq_abs,
      real_inner_comm (M_diff ω) (ξ ω), ← inner_symm_matrixFrobeniusEquiv (M_diff ω) (ξ ω),
      @norm_sub_sq_real (EuclideanSpace ℝ (Fin K × Fin P)) _ _
        ((matrixFrobeniusEquiv K P).symm (A ω)) (c • (matrixFrobeniusEquiv K P).symm (ξ ω)),
      inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_left,
      inner_smul_left, inner_smul_left]; simp only [conj_trivial]; ring
  have hin : Integrable (fun ω ↦ ⟪WM ω, uξ ω⟫) μ :=
    (hWM.norm.integrable_mul hξ.norm).mono' (hWM.aestronglyMeasurable.inner hξ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)
  have hneg : Integrable (fun ω ↦ -⟪WM ω, uξ ω⟫) μ := hin.neg
  have hmul : Integrable (fun ω ↦ Wl ω * ζ ω) μ := hWl.integrable_mul hζ
  have hF1 : Integrable F1 μ :=
    (hA.norm.integrable_sq.const_mul _).add (hb.integrable_sq.const_mul _)
  have hF2 : Integrable F2 μ :=
    (hξ.norm.integrable_sq.const_mul _).add (hζ.integrable_sq.const_mul _)
  have hF3 : Integrable F3 μ := hneg.sub hmul
  rw [hR_eq]; refine ⟨(hF1.add hF2).add hF3, ?_⟩; rw [integral_add_three hF1 hF2 hF3]
  have h3_0 : ∫ ω, F3 ω ∂μ = 0 := by
    dsimp only [F3]; rw [integral_sub hneg hmul, integral_neg,
      integral_inner_eq_zero_of_indepFun hind_ξ hWM hξ hξ_0,
      integral_mul_eq_zero_of_indepFun hind_ζ hWl hζ hζ_0, neg_zero, sub_zero]
  have h1_le : ∫ ω, F1 ω ∂μ ≤ (η_g / 2) * B_M + (ν_g / 2) * B_lam := by
    dsimp [F1]; rw [integral_add (hA.norm.integrable_sq.const_mul _) (hb.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul]; simp_rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    linarith [mul_le_mul_of_nonneg_left hA_sq (by positivity : 0 ≤ η_g / 2),
      mul_le_mul_of_nonneg_left hb_sq (by positivity : 0 ≤ ν_g / 2)]
  have h2_le : ∫ ω, F2 ω ∂μ ≤ (η_g / 2 * c ^ 2) * V_ξ + (ν_g / 2 * d ^ 2) * V_ζ := by
    dsimp [F2]; rw [integral_add (hξ.norm.integrable_sq.const_mul _) (hζ.integrable_sq.const_mul _),
      integral_const_mul, integral_const_mul]; simp_rw [(matrixFrobeniusEquiv K P).symm.norm_map]
    linarith [mul_le_mul_of_nonneg_left hξ_v (by positivity : 0 ≤ η_g / 2 * c ^ 2),
      mul_le_mul_of_nonneg_left hζ_v (by positivity : 0 ≤ ν_g / 2 * d ^ 2)]
  linarith

private lemma calibrated_sigma_ne_zero {G K P T : ℕ} {ρ κ L C V c_M ε_M δ_M ε_lam δ_lam : ℝ}
    {c_lam r : Fin G → ℝ} {N : Fin G → ℕ} (hN : ∀ g, NeZero (N g)) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hC : 0 < C) (hV : 0 < V) (hcM : 0 < c_M) (hclam : ∀ g, 0 < c_lam g)
    (hεM : 0 < ε_M) (hδM0 : 0 < δ_M) (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam)
    (hδlam1 : δ_lam ≤ 1) (hT : 1 ≤ T) :
    (∀ g, sigmaM L (N g) ρ (etaStep c_M T L C K P (N g) ε_M δ_M) ε_M δ_M ≠ 0) ∧
      (κ = 0 ∨ ∀ g, sigmaLam κ (nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam) (N g)
        ε_lam δ_lam ≠ 0) := by
  refine ⟨fun g ↦ by have := hN g; exact (sigmaM_pos hL (N g) hρ
    (etaStep_pos hcM hT hL.le hC K P (N g) hεM hδM0 hδM1) hεM hδM0 hδM1).ne', ?_⟩
  rcases hκ.eq_or_lt with rfl | hκ_pos
  · exact Or.inl rfl
  · refine Or.inr fun g ↦ ?_; have := hN g; exact (sigmaLam_pos (mul_pos hκ_pos
      (nuStep_pos (hclam g) hT (r g) hκ_pos.le hV (N g) hεlam hδlam0 hδlam1))
      (N g) hεlam hδlam0 hδlam1).ne'

section ModelContext

variable {G K P T : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma subgradAugmentedObj_pt_bounds {N_g : ℕ} [NeZero N_g] (e : E ≃ₗ[ℝ] (Fin P → ℝ))
    (r_g : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (γ L : ℝ) {samples_g : Fin N_g → E × EuclideanSpace ℝ (Fin K)}
    (hx_g : ∀ n, ‖WithLp.toLp 2 (e (samples_g n).1)‖ ≤ L) (tau_g : ℝ)
    (M_g : Matrix (Fin K) (Fin P) ℝ) (lam_g : ℝ) :
    ‖subgradAugmentedObjM e κ γ samples_g tau_g M_g lam_g‖ ≤
      Real.sqrt 2 * L + ‖subgradBertsekasM e γ tau_g M_g lam_g‖ ∧
    |subgradAugmentedObjLam e r_g κ γ samples_g tau_g M_g lam_g| ≤
      subgradBoundLam r_g κ + |subgradBertsekasLam e γ tau_g M_g lam_g| := by
  refine ⟨(norm_add_le _ _).trans (add_le_add
    (abs_subgradNonsmoothM_part_le e κ samples_g M_g lam_g L hx_g) le_rfl), ?_⟩
  have hd : subgradAugmentedObjLam e r_g κ γ samples_g tau_g M_g lam_g =
      (r_g + (N_g : ℝ)⁻¹ * ∑ n, subgradRobustLossLam e κ M_g (samples_g n).1 (samples_g n).2 lam_g)
      + subgradBertsekasLam e γ tau_g M_g lam_g := by change r_g + (_ + _) = _; ring
  rw [hd, subgradBoundLam_def]; exact (abs_add_le _ _).trans (add_le_add
    (abs_r_add_subgradRobustLossLam_avg_le e r_g hκ samples_g M_g lam_g) le_rfl)

private lemma integrable_localAugmentedObj_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N_g : ℕ} (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r_g κ γ : ℝ)
    (samples : Fin N_g → E × EuclideanSpace ℝ (Fin K)) {tau : Ω → ℝ}
    {M_g : Ω → Matrix (Fin K) (Fin P) ℝ} {lam_g : Ω → ℝ} (htau : MemLp tau 2 μ)
    (hM : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (M_g ω)) 2 μ) (hlam : MemLp lam_g 2 μ) :
    Integrable (fun ω ↦ localAugmentedObj e r_g κ γ samples (tau ω) (M_g ω) (lam_g ω)) μ := by
  let uM := fun ω ↦ (matrixFrobeniusEquiv K P).symm (M_g ω)
  have hint_loss : ∀ n : Fin N_g,
      Integrable (fun ω ↦ localRobustLoss e κ (M_g ω) (samples n).1 (samples n).2 (lam_g ω)) μ :=
    fun n ↦ by
      let fn := fun q : EuclideanSpace ℝ (Fin K × Fin P) × ℝ ↦
        localRobustLoss e κ (matrixFrobeniusEquiv K P q.1) (samples n).1 (samples n).2 q.2
      let Cx : ℝ := Real.sqrt 2 * ‖WithLp.toLp 2 (e (samples n).1)‖; let L_n : ℝ := Cx + |κ|
      have hL_nn : 0 ≤ L_n := by dsimp [L_n, Cx]; positivity
      have hlip : LipschitzWith (Real.toNNReal L_n) fn := by
        have hstep : ∀ q₁ q₂, fn q₁ - fn q₂ ≤ L_n * ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
          let M₁ := matrixFrobeniusEquiv K P q₁.1; let M₂ := matrixFrobeniusEquiv K P q₂.1
          have hs := subgradRobustLoss_ineq e κ M₁ M₂ (samples n).1 (samples n).2 q₁.2 q₂.2
          have hnM : ‖M₂ - M₁‖ = ‖q₁.1 - q₂.1‖ := by
            rw [norm_sub_rev M₂ M₁, ← map_sub, (matrixFrobeniusEquiv K P).norm_map]
          have hm : |⟪subgradRobustLossM e κ M₁ (samples n).1 (samples n).2 q₁.2, M₂ - M₁⟫| ≤
              Cx * ‖q₁ - q₂‖ := (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_right
              (norm_subgradRobustLossM_le e κ M₁ (samples n).1 (samples n).2 q₁.2)
              (norm_nonneg _)).trans
            (by rw [hnM]; exact mul_le_mul_of_nonneg_left (norm_fst_le (q₁ - q₂)) (by positivity)))
          have hgl : |subgradRobustLossLam e κ M₁ (samples n).1 (samples n).2 q₁.2| ≤ |κ| := by
            change |if oneHotLabel (robustLossActivePair e κ M₁ (samples n).1 (samples n).2 q₁.2).1
              = (samples n).2 then 0 else -κ| ≤ |κ|
            split_ifs <;> simp
          have hl : |subgradRobustLossLam e κ M₁ (samples n).1 (samples n).2 q₁.2 *
              (q₂.2 - q₁.2)| ≤ |κ| * ‖q₁ - q₂‖ := by
            rw [abs_mul, abs_sub_comm q₂.2 q₁.2]; exact mul_le_mul hgl
              (by rw [← Real.norm_eq_abs]; exact norm_snd_le (q₁ - q₂))
              (abs_nonneg _) (abs_nonneg _)
          have h1 := neg_abs_le
            ⟪subgradRobustLossM e κ M₁ (samples n).1 (samples n).2 q₁.2, M₂ - M₁⟫
          have h2 := neg_abs_le (subgradRobustLossLam e κ M₁ (samples n).1 (samples n).2 q₁.2 *
            (q₂.2 - q₁.2))
          dsimp [fn, L_n, Cx, M₁, M₂] at hs hm hl h1 h2 ⊢; linarith
        refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
        rw [Real.coe_toNNReal _ hL_nn, Real.dist_eq, dist_eq_norm, abs_le]
        have h21 := hstep q₂ q₁; rw [norm_sub_rev] at h21; exact ⟨by linarith, hstep q₁ q₂⟩
      rw [show (fun ω ↦ localRobustLoss e κ (M_g ω) (samples n).1 (samples n).2 (lam_g ω)) =
        fun ω ↦ fn (uM ω, lam_g ω) by ext ω; simp [fn, uM]]
      refine (((integrable_const ‖fn 0‖).add (((hM.norm.integrable one_le_two).add
        (hlam.norm.integrable one_le_two)).const_mul L_n))).mono'
        (hlip.continuous.comp_aestronglyMeasurable
          (hM.aestronglyMeasurable.prodMk hlam.aestronglyMeasurable))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hd := hlip.dist_le_mul (uM ω, lam_g ω) 0
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_zero_right, Prod.norm_def] at hd
      have h1 := hd.trans (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _)
        (norm_nonneg _)) hL_nn)
      dsimp only [Pi.add_apply]; linarith [norm_sub_norm_le (fn (uM ω, lam_g ω)) (fn 0)]
  have hint_bert : Integrable (fun ω ↦ bertsekasPenalty e γ (tau ω) (M_g ω) (lam_g ω)) μ := by
    let w := fun ω ↦ max (0 : ℝ) (tau ω + γ * (dualNormPenalty e (M_g ω) - lam_g ω))
    have hw_meas : AEStronglyMeasurable w μ := by
      rw [show w = fun ω ↦ max (0 : ℝ)
        (tau ω + γ * (dualNormPenalty e (matrixFrobeniusEquiv K P (uM ω)) - lam_g ω)) by
          ext ω; simp [w, uM]]
      exact (continuous_const.max (continuous_fst.add (continuous_const.mul
        (((continuous_dualNormPenalty_euclid e).comp (continuous_fst.comp continuous_snd)).sub
          (continuous_snd.comp continuous_snd))))).comp_aestronglyMeasurable
        (htau.aestronglyMeasurable.prodMk
          (hM.aestronglyMeasurable.prodMk hlam.aestronglyMeasurable))
    let Cφ := dualNormEquivConst e; have hCφ : 0 ≤ Cφ := dualNormEquivConst_nonneg e
    have hw_lp : MemLp w 2 μ :=
      (htau.norm.add (((hM.norm.const_mul Cφ).add hlam.norm).const_mul |γ|)).mono' hw_meas
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [w, uM, Pi.add_apply]; rw [Real.norm_of_nonneg (le_max_left _ _),
            Real.norm_eq_abs, Real.norm_eq_abs, (matrixFrobeniusEquiv K P).symm.norm_map]
          refine max_le (by positivity) ?_
          have h2 : γ * (dualNormPenalty e (M_g ω) - lam_g ω) ≤ |γ| * (Cφ * ‖M_g ω‖ + |lam_g ω|) :=
            (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add ((abs_of_nonneg (dualNormPenalty_nonneg e
                (M_g ω))).trans_le (dualNormPenalty_le e (M_g ω))) le_rfl)) (abs_nonneg _)))
          linarith [le_abs_self (tau ω)])
    simp_rw [bertsekasPenalty_def]; exact (hw_lp.integrable_sq.sub htau.integrable_sq).const_mul _
  simp_rw [localAugmentedObj_def, localNonsmoothObj_def]
  exact ((hlam.integrable one_le_two).mul_const r_g).add
    (((integrable_finsetSum _ fun n _ ↦ hint_loss n).const_mul _).add hint_bert)

private lemma expected_ergodic_bound_of_round_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ)
    {κ γ ρ L C V c_M β ε_M δ_M ε_lam δ_lam : ℝ} {α c_lam : Fin G → ℝ} (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    (ξ : Ω → ℕ → Fin G → Matrix (Fin K) (Fin P) ℝ) (ζ : Ω → ℕ → Fin G → ℝ)
    (M_star : Matrix (Fin K) (Fin P) ℝ) (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g))
    (hγ : 0 < γ) (hρ : 0 < ρ)
    (hκ : 0 ≤ κ) (hα : ∀ g, 0 ≤ α g) (hα_sum : ∑ g, α g = 1) (hL : 0 ≤ L) (hC : 0 < C)
    (hV : 0 < V) (hcM : 0 < c_M) (hclam : ∀ g, 0 < c_lam g) (hM_star : ‖M_star‖ ≤ c_M)
    (hlam_star : ∀ g, |lam_star g| ≤ c_lam g) (hεM : 0 < ε_M) (hδM0 : 0 < δ_M) (hδM1 : δ_M ≤ 1)
    (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam) (hδlam1 : δ_lam ≤ 1) (hT : 1 ≤ T) (hβ : 0 < β) :
    let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
    let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
    Integrable (fun ω ↦ ergodicConvergenceMetric e r κ γ ρ η ν α N samples (ξ ω) (ζ ω) T β
      M_star lam_star) P_meas →
    (∀ (t : Fin T) (g : Fin G),
      let st := fun ω ↦ dpFedDROTrace e r κ γ ρ η ν α N samples (ξ ω) (ζ ω) t.1
      let R := fun ω ↦ clientRoundTerm (η g) (ν g) (ρ + (η g)⁻¹) (ν g)⁻¹
        (subgradAugmentedObjM e κ γ (samples g) ((st ω).tau g) ((st ω).MTilde g)
          ((st ω).lamTilde g)) (ξ ω t.1 g) (M_star - (st ω).MTilde g)
        (subgradAugmentedObjLam e (r g) κ γ (samples g) ((st ω).tau g) ((st ω).MTilde g)
          ((st ω).lamTilde g)) (ζ ω t.1 g) (lam_star g - (st ω).lamTilde g)
      Integrable R P_meas ∧ ∫ ω, R ω ∂P_meas ≤
        (η g / 2) * (2 * (L + C) ^ 2 +
          (ρ + (η g)⁻¹) ^ 2 * ((K * P : ℝ) * sigmaM L (N g) ρ (η g) ε_M δ_M ^ 2)) +
        (ν g / 2) * ((subgradBoundLam (r g) κ + V) ^ 2 +
          ((ν g)⁻¹) ^ 2 * sigmaLam κ (ν g) (N g) ε_lam δ_lam ^ 2)) →
    ∫ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples (ξ ω) (ζ ω) T β M_star lam_star
        ∂P_meas ≤
      convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) +
        convergenceConstM2 ρ c_M β / (T : ℝ) := by
  intro η ν hint_lhs hround; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη : ∀ g, 0 < η g := fun g ↦ by
    have := hN g; exact etaStep_pos hcM hT hL hC K P (N g) hεM hδM0 hδM1
  have hν : ∀ g, 0 < ν g := fun g ↦ by
    have := hN g; exact nuStep_pos (hclam g) hT (r g) hκ hV (N g) hεlam hδlam0 hδlam1
  let st := fun ω (k : ℕ) ↦ dpFedDROTrace e r κ γ ρ η ν α N samples (ξ ω) (ζ ω) k
  let R_tg := fun (t : Fin T) (g : Fin G) (ω : Ω) ↦ α g *
    clientRoundTerm (η g) (ν g) (ρ + (η g)⁻¹) (ν g)⁻¹
      (subgradAugmentedObjM e κ γ (samples g) ((st ω t.1).tau g) ((st ω t.1).MTilde g)
        ((st ω t.1).lamTilde g)) (ξ ω t.1 g) (M_star - (st ω t.1).MTilde g)
      (subgradAugmentedObjLam e (r g) κ γ (samples g) ((st ω t.1).tau g) ((st ω t.1).MTilde g)
        ((st ω t.1).lamTilde g)) (ζ ω t.1 g) (lam_star g - (st ω t.1).lamTilde g)
  let K_c : ℝ := (‖M_star‖ ^ 2 / (T : ℝ)) * (∑ g, α g * (2 * η g)⁻¹) +
    (2 * (T : ℝ))⁻¹ * (∑ g, α g * ((lam_star g) ^ 2 / ν g)) + (ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2 +
    β ^ 2 / (2 * ρ * (T : ℝ))
  have hR_int : ∀ t g, Integrable (R_tg t g) P_meas := fun t g ↦ (hround t g).1.const_mul (α g)
  have hS_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t, ∑ g, R_tg t g ω) P_meas :=
    (integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun g _ ↦ hR_int t g).const_mul _
  have hK_int : Integrable (fun _ : Ω ↦ K_c) P_meas := integrable_const K_c
  have hSK_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * (∑ t, ∑ g, R_tg t g ω) + K_c) P_meas :=
    hS_int.add hK_int
  have hpt : ∀ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples (ξ ω) (ζ ω) T β M_star
      lam_star ≤ (T : ℝ)⁻¹ * (∑ t, ∑ g, R_tg t g ω) + K_c := fun ω ↦
    (ergodic_pathwise_bound e r κ hγ hρ hη hν hα hα_sum N samples (ξ ω) (ζ ω) hT hβ M_star
      lam_star).trans_eq <| by
      dsimp only [K_c]; simp only [add_assoc]; congr 1
      rw [← mul_add, ← mul_sub, ← mul_sub]; congr 1
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [R_tg, clientRoundTerm, st]; ring
  have hint_ineq := integral_mono hint_lhs hSK_int hpt
  rw [integral_add hS_int hK_int, integral_const_mul,
    integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun g _ ↦ hR_int t g,
    show (∫ _ : Ω, K_c ∂P_meas) = K_c by simp] at hint_ineq
  have ht_le : ∀ t : Fin T, ∫ ω, (∑ g, R_tg t g ω) ∂P_meas ≤
      ∑ g, (α g * ((η g / 2) * noiseSubgradM L C K P (N g) ε_M δ_M ^ 2) +
        α g * ((ν g / 2) * noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam ^ 2)) := fun t ↦ by
    rw [integral_finsetSum _ fun g _ ↦ hR_int t g]; refine Finset.sum_le_sum fun g _ ↦ ?_
    have := hN g
    have hDM : 2 * (L + C) ^ 2 + (ρ + (η g)⁻¹) ^ 2 * ((K * P : ℝ) *
        sigmaM L (N g) ρ (η g) ε_M δ_M ^ 2) = noiseSubgradM L C K P (N g) ε_M δ_M ^ 2 := by
      have hlog := (log_div_pos hδM0 hδM1).le
      rw [calibrated_variance_M_eq K P (N g) L hρ (hη g) hεM hδM0 hδM1, noiseSubgradM_def,
        Real.sq_sqrt (add_nonneg (by positivity) (div_nonneg (by positivity) (by positivity)))]
    have hDl : (subgradBoundLam (r g) κ + V) ^ 2 + ((ν g)⁻¹) ^ 2 *
        sigmaLam κ (ν g) (N g) ε_lam δ_lam ^ 2 =
        noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam ^ 2 := by
      have hlog := (log_div_pos hδlam0 hδlam1).le
      rw [show ((ν g)⁻¹) ^ 2 * sigmaLam κ (ν g) (N g) ε_lam δ_lam ^ 2 =
          sigmaLam κ (ν g) (N g) ε_lam δ_lam ^ 2 / ν g ^ 2 by ring,
        calibrated_variance_lam_eq κ (hν g) (N g) hεlam hδlam0 hδlam1, noiseSubgradLam_def,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (by positivity) (by positivity)))]
    have hr := (hround t g).2; rw [hDM, hDl] at hr; dsimp only [R_tg]
    rw [integral_const_mul, ← mul_add]; exact mul_le_mul_of_nonneg_left hr (hα g)
  have hsum_le : (T : ℝ)⁻¹ * (∑ t : Fin T, ∫ ω, (∑ g, R_tg t g ω) ∂P_meas) ≤
      ∑ g, (α g * ((η g / 2) * noiseSubgradM L C K P (N g) ε_M δ_M ^ 2) +
        α g * ((ν g / 2) * noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam ^ 2)) :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ht_le t)
      (inv_nonneg.mpr hT_pos.le)).trans_eq (by simp [inv_mul_cancel_left₀ hT_pos.ne'])
  have hM_sq : ‖M_star‖ ^ 2 ≤ c_M ^ 2 := sq_le_sq' (by linarith [norm_nonneg M_star, hcM]) hM_star
  have hblocks : (∑ g, (α g * ((η g / 2) * noiseSubgradM L C K P (N g) ε_M δ_M ^ 2) +
      α g * ((ν g / 2) * noiseSubgradLam (r g) κ V (N g) ε_lam δ_lam ^ 2))) +
      (‖M_star‖ ^ 2 / (T : ℝ)) * (∑ g, α g * (2 * η g)⁻¹) +
      (2 * (T : ℝ))⁻¹ * (∑ g, α g * ((lam_star g) ^ 2 / ν g)) ≤
      convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      convergenceConstM1_def, add_div, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have := hN g
    have hm1 := step_tradeoff_le (hα g) hcM (noiseSubgradM_pos hL hC K P (N g) hεM hδM0 hδM1)
      hT_pos hM_sq (etaStep_eq_div c_M T L C K P (N g) ε_M δ_M)
    have hl_sq : (lam_star g) ^ 2 ≤ (c_lam g) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (lam_star g), hclam g]) (hlam_star g)
    have hm2 := step_tradeoff_le (hα g) (hclam g)
      (noiseSubgradLam_pos (r g) hκ hV (N g) hεlam hδlam0 hδlam1) hT_pos hl_sq
      (nuStep_eq_div (c_lam g) T (r g) κ V (N g) ε_lam δ_lam)
    have hc_comm : α g * c_M * noiseSubgradM L C K P (N g) ε_M δ_M / Real.sqrt (T : ℝ) =
        c_M * (α g * noiseSubgradM L C K P (N g) ε_M δ_M) / Real.sqrt (T : ℝ) := by ring
    have hl_eq : ((lam_star g) ^ 2 / (T : ℝ)) * (α g * (2 * ν g)⁻¹) =
        (2 * (T : ℝ))⁻¹ * (α g * ((lam_star g) ^ 2 / ν g)) := by ring
    dsimp only [η, ν] at hl_eq ⊢; linarith
  have hM2 : (ρ / (2 * (T : ℝ))) * ‖M_star‖ ^ 2 + β ^ 2 / (2 * ρ * (T : ℝ)) ≤
      convergenceConstM2 ρ c_M β / (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM_sq (by positivity : 0 ≤ ρ / (2 * (T : ℝ)))
    have h2 : (ρ / (2 * (T : ℝ))) * c_M ^ 2 + β ^ 2 / (2 * ρ * (T : ℝ)) =
        convergenceConstM2 ρ c_M β / (T : ℝ) := by
      rw [convergenceConstM2_def]; field_simp [hρ.ne', hT_pos.ne']
    linarith
  dsimp only [K_c] at hint_ineq; linarith

/-- Bochner integrability of `ergodicConvergenceMetric` under the canonical `T`-round Gaussian
`traceMeasure` with DP-calibrated step sizes `etaStep` and `nuStep`. -/
theorem integrable_ergodicConvergenceMetric_traceMeasure (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ)
    {κ : ℝ} (γ : ℝ) {ρ : ℝ} (α : Fin G → ℝ) (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K)) {L C V c_M : ℝ}
    {c_lam : Fin G → ℝ} {ε_M δ_M ε_lam δ_lam : ℝ} (β : ℝ) (M_star : Matrix (Fin K) (Fin P) ℝ)
    (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g)) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hC : 0 < C) (hV : 0 < V) (hcM : 0 < c_M) (hclam : ∀ g : Fin G, 0 < c_lam g)
    (hεM : 0 < ε_M) (hδM0 : 0 < δ_M) (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam)
    (hδlam1 : δ_lam ≤ 1) (hT : 1 ≤ T) :
    let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
    let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
    let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
    let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
    Integrable (fun ω ↦ ergodicConvergenceMetric e r κ γ ρ η ν α N samples (traceXi ω)
      (traceZeta ω) T β M_star lam_star) (traceMeasure G K P T σ_M σ_lam) := by
  intro η ν σ_M σ_lam; let P_tr := traceMeasure G K P T σ_M σ_lam
  obtain ⟨hσM, hσlam⟩ := calibrated_sigma_ne_zero (K := K) (P := P) (r := r)
    hN hρ hκ hL hC hV hcM hclam hεM hδM0 hδM1 hεlam hδlam0 hδlam1 hT
  have hmem := memLp_two_dpFedDROTrace (T := T) e r κ γ ρ η ν α N samples hσM hσlam
  let st := fun (k : ℕ) (ω : ConvergenceTraceSpace G K P T) ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) k
  change Integrable (fun ω ↦ (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ g : Fin G, α g *
    (localAugmentedObj e (r g) κ γ (samples g) ((st t.1 ω).tau g) ((st t.1 ω).MTilde g)
        ((st t.1 ω).lamTilde g) -
      localAugmentedObj e (r g) κ γ (samples g) ((st t.1 ω).tau g) M_star (lam_star g))) +
    β * ∑ g : Fin G, α g *
      ‖ergodicAverageClientM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T g -
        ergodicAverageGlobalM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T‖) P_tr
  refine Integrable.add
    ((integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun g _ ↦ ?_).const_mul _)
    ((integrable_finsetSum _ fun g _ ↦ ?_).const_mul β)
  · obtain ⟨hMt, hlt, _, htau⟩ := (hmem t.1 (Nat.le_of_lt t.isLt)).2 g
    exact ((integrable_localAugmentedObj_of_memLp e (r g) κ γ (samples g) htau hMt hlt).sub
      (integrable_localAugmentedObj_of_memLp e (r g) κ γ (samples g) htau
        (memLp_const _) (memLp_const _))).const_mul _
  · let diff_t := fun (t : Fin T) ω ↦ (matrixFrobeniusEquiv K P).symm ((st (t.1 + 1) ω).MTilde g) -
      (matrixFrobeniusEquiv K P).symm (st (t.1 + 1) ω).M
    have hsum : ∀ s : Finset (Fin T), MemLp (fun ω ↦ ∑ t ∈ s, diff_t t ω) 2 P_tr := fun s ↦
      Finset.induction_on s (by simp) fun t s ht ihs ↦ by
        simp_rw [Finset.sum_insert ht]; obtain ⟨hM_s, hg_s⟩ := hmem (t.1 + 1) t.isLt
        exact ((hg_s g).1.sub hM_s).add ihs
    have hdiff_lp : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm
        (ergodicAverageClientM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T g -
          ergodicAverageGlobalM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T)) 2 P_tr := by
      rw [show (fun ω ↦ (matrixFrobeniusEquiv K P).symm
          (ergodicAverageClientM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T g -
            ergodicAverageGlobalM e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T)) =
          fun ω ↦ (T : ℝ)⁻¹ • ∑ t : Fin T, diff_t t ω from funext fun ω ↦ by
        change (matrixFrobeniusEquiv K P).symm
          ((T : ℝ)⁻¹ • (∑ t : Fin T, (st (t.1 + 1) ω).MTilde g) -
            (T : ℝ)⁻¹ • ∑ t : Fin T, (st (t.1 + 1) ω).M) = _
        rw [← smul_sub, ← Finset.sum_sub_distrib, map_smul, map_sum]; simp_rw [map_sub]; rfl]
      exact (hsum Finset.univ).const_smul (T : ℝ)⁻¹
    simp_rw [← (matrixFrobeniusEquiv K P).symm.norm_map]
    exact (hdiff_lp.norm.integrable one_le_two).const_mul (α g)

/-- Expected `T`-round ergodic optimality and consensus bound `M_{1,T} / √T + M_2 / T` for
DP-Fed DRO under the canonical Gaussian `traceMeasure` assuming `L²` penalty-subgradient bounds
along the trajectory. -/
theorem ergodic_convergence_dp_fed_dro (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ) {κ γ ρ : ℝ}
    {α : Fin G → ℝ} (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K))
    {L C V c_M : ℝ} {c_lam : Fin G → ℝ} {ε_M δ_M ε_lam δ_lam β : ℝ}
    (M_star : Matrix (Fin K) (Fin P) ℝ) (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g))
    (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hα : ∀ g, 0 ≤ α g)
    (hα_sum : ∑ g, α g = 1) (hL : 0 < L) (hC : 0 < C) (hV : 0 < V)
    (hx : ∀ (g : Fin G) (n : Fin (N g)), ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L) (hcM : 0 < c_M)
    (hclam : ∀ g, 0 < c_lam g) (hM_star : ‖M_star‖ ≤ c_M)
    (hlam_star : ∀ g, |lam_star g| ≤ c_lam g) (hεM : 0 < ε_M) (hδM0 : 0 < δ_M)
    (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam) (hδlam1 : δ_lam ≤ 1)
    (hT : 1 ≤ T) (hβ : 0 < β)
    (hpenM :
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let P_tr := traceMeasure G K P T (fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M)
        (fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam)
      let st := fun ω ↦ dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω)
      ∀ (t : Fin T) (g : Fin G), ∫ ω, ‖subgradBertsekasM e γ ((st ω t.1).tau g)
        ((st ω t.1).MTilde g) ((st ω t.1).lamTilde g)‖ ^ 2 ∂P_tr ≤ 2 * C ^ 2)
    (hpenLam :
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let P_tr := traceMeasure G K P T (fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M)
        (fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam)
      let st := fun ω ↦ dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω)
      ∀ (t : Fin T) (g : Fin G), ∫ ω, |subgradBertsekasLam e γ ((st ω t.1).tau g)
        ((st ω t.1).MTilde g) ((st ω t.1).lamTilde g)| ^ 2 ∂P_tr ≤ V ^ 2) :
    let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
    let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
    let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
    let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
    ∫ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T β M_star
        lam_star ∂(traceMeasure G K P T σ_M σ_lam) ≤
      convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) +
        convergenceConstM2 ρ c_M β / (T : ℝ) := by
  intro η ν σ_M σ_lam; let P_tr := traceMeasure G K P T σ_M σ_lam
  obtain ⟨hσM, hσlam⟩ := calibrated_sigma_ne_zero (K := K) (P := P) (r := r)
    hN hρ hκ hL hC hV hcM hclam hεM hδM0 hδM1 hεlam hδlam0 hδlam1 hT
  have hmem := memLp_two_dpFedDROTrace (T := T) e r κ γ ρ η ν α N samples hσM hσlam
  refine expected_ergodic_bound_of_round_bounds (P_meas := P_tr) e r N samples traceXi traceZeta
    M_star lam_star hN hγ hρ hκ hα hα_sum hL.le hC hV hcM hclam hM_star hlam_star hεM hδM0 hδM1
    hεlam hδlam0 hδlam1 hT hβ
    (integrable_ergodicConvergenceMetric_traceMeasure e r γ α N samples β M_star lam_star hN hρ hκ
      hL hC hV hcM hclam hεM hδM0 hδM1 hεlam hδlam0 hδlam1 hT) fun t g ↦ ?_
  intro st R; have := hN g
  let φA := fun s : DPFedDROState G K P ↦
    subgradAugmentedObjM e κ γ (samples g) (s.tau g) (s.MTilde g) (s.lamTilde g)
  let φb := fun s : DPFedDROState G K P ↦
    subgradAugmentedObjLam e (r g) κ γ (samples g) (s.tau g) (s.MTilde g) (s.lamTilde g)
  let st_next := fun ω : ConvergenceTraceSpace G K P T ↦
    dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) (t.1 + 1)
  have hη_g := etaStep_pos hcM hT hL.le hC K P (N g) hεM hδM0 hδM1
  have hν_g := nuStep_pos (hclam g) hT (r g) hκ hV (N g) hεlam hδlam0 hδlam1
  have hc_ne := (add_pos hρ (inv_pos.mpr hη_g)).ne'
  obtain ⟨hM_t, hg_t⟩ := hmem t.1 (Nat.le_of_lt t.isLt)
  obtain ⟨hMt_t, hlt_t, hmu_t, _⟩ := hg_t g
  obtain ⟨hMt_s, hlt_s, _, _⟩ := (hmem (t.1 + 1) t.isLt).2 g
  have hξ_lp := memLp_two_traceXi_euclid (K := K) (P := P) σ_M σ_lam t g
  have hζ_lp := memLp_two_traceZeta (K := K) (P := P) σ_M σ_lam t g
  have ha_lp : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (φA (st ω))) 2 P_tr := by
    rw [show (fun ω ↦ (matrixFrobeniusEquiv K P).symm (φA (st ω))) =
        fun ω ↦ ρ • ((matrixFrobeniusEquiv K P).symm (st ω).M -
          (matrixFrobeniusEquiv K P).symm ((st ω).mu g)) +
          (η g)⁻¹ • (matrixFrobeniusEquiv K P).symm ((st ω).MTilde g) -
          (ρ + (η g)⁻¹) • ((matrixFrobeniusEquiv K P).symm ((st_next ω).MTilde g) -
            (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)) from funext fun ω ↦ by
      have hstep : (st_next ω).MTilde g - traceXi ω t.1 g = (ρ + (η g)⁻¹)⁻¹ •
          (-φA (st ω) + ρ • ((st ω).M - (st ω).mu g) + (η g)⁻¹ • (st ω).MTilde g) := by
        dsimp [st_next, st, φA]; rw [add_sub_cancel_right, dpClientUpdateM_def]; rfl
      have hid : φA (st ω) = ρ • ((st ω).M - (st ω).mu g) + (η g)⁻¹ • (st ω).MTilde g -
          (ρ + (η g)⁻¹) • ((st_next ω).MTilde g - traceXi ω t.1 g) := by
        rw [hstep, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]; abel
      rw [hid, map_sub, map_add, map_smul, map_sub, map_smul, map_smul, map_sub]]
    exact (((hM_t.sub hmu_t).const_smul ρ).add (hMt_t.const_smul (η g)⁻¹)).sub
      ((hMt_s.sub hξ_lp).const_smul (ρ + (η g)⁻¹))
  have hb_lp : MemLp (fun ω ↦ φb (st ω)) 2 P_tr := by
    rw [show (fun ω ↦ φb (st ω)) = fun ω ↦
        (ν g)⁻¹ * ((st ω).lamTilde g - ((st_next ω).lamTilde g - traceZeta ω t.1 g)) by
      ext ω; have hstep : (st_next ω).lamTilde g - traceZeta ω t.1 g =
          (st ω).lamTilde g - ν g * φb (st ω) := by
        dsimp [st_next, st, φb]; rw [add_sub_cancel_right, dpClientUpdateLam_def]; rfl
      rw [hstep, sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hν_g.ne', one_mul]]
    exact (hlt_t.sub (hlt_s.sub hζ_lp)).const_mul (ν g)⁻¹
  obtain ⟨hbertM_lp, hbertLam_lp⟩ :=
    memLp_two_subgradBertsekas_trace e r κ γ ρ η ν α N samples hσM hσlam t.1 (Nat.le_of_lt t.isLt) g
  have ha_sq : ∫ ω, ‖φA (st ω)‖ ^ 2 ∂P_tr ≤ 2 * (L + C) ^ 2 := by
    have hsq2 : (Real.sqrt 2 * C) ^ 2 = 2 * C ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    have hbd := integral_sq_le_of_le_add (by positivity) (by positivity : 0 < Real.sqrt 2 * C)
      (by simp_rw [← (matrixFrobeniusEquiv K P).symm.norm_map]; exact ha_lp.norm.integrable_sq)
      (by simp_rw [← (matrixFrobeniusEquiv K P).symm.norm_map]; exact hbertM_lp.norm)
      (fun _ ↦ norm_nonneg _)
      (fun ω ↦ (subgradAugmentedObj_pt_bounds e (r g) hκ γ L (hx g) _ _ _).1) (hsq2 ▸ hpenM t g)
    rwa [show (Real.sqrt 2 * L + Real.sqrt 2 * C) ^ 2 = 2 * (L + C) ^ 2 by
      rw [← mul_add, mul_pow, Real.sq_sqrt zero_le_two]] at hbd
  have hb_sq : ∫ ω, (φb (st ω)) ^ 2 ∂P_tr ≤ (subgradBoundLam (r g) κ + V) ^ 2 := by
    rw [show (∫ ω, (φb (st ω)) ^ 2 ∂P_tr) = ∫ ω, |φb (st ω)| ^ 2 ∂P_tr from
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq_abs _).symm)]
    exact integral_sq_le_of_le_add (subgradBoundLam_nonneg hκ (r g)) hV
      (by simp_rw [sq_abs]; exact hb_lp.integrable_sq)
      (by simp_rw [← Real.norm_eq_abs]; exact hbertLam_lp.norm) (fun _ ↦ abs_nonneg _)
      (fun ω ↦ (subgradAugmentedObj_pt_bounds e (r g) hκ γ L (hx g) _ _ _).2) (hpenLam t g)
  have huM_lp : MemLp (fun ω ↦ (matrixFrobeniusEquiv K P).symm (M_star - (st ω).MTilde g))
      2 P_tr := by simp_rw [map_sub]; exact (memLp_const _).sub hMt_t
  have hYl_lp : MemLp (fun ω ↦ lam_star g - (st ω).lamTilde g) 2 P_tr := (memLp_const _).sub hlt_t
  refine round_expectation_le hη_g hν_g (ρ + (η g)⁻¹) (ν g)⁻¹ (2 * (L + C) ^ 2)
    ((subgradBoundLam (r g) κ + V) ^ 2) ((K * P : ℝ) * σ_M g ^ 2) (σ_lam g ^ 2) ?_ ?_ ha_lp huM_lp
    hb_lp hYl_lp hξ_lp hζ_lp ha_sq hb_sq (integral_traceXi_euclid σ_M σ_lam t g)
    (integral_norm_traceXi_sq σ_M σ_lam t g).le (integral_traceZeta σ_M σ_lam t g)
    (integral_traceZeta_sq σ_M σ_lam t g).le
  · rw [show (fun ω ↦ (matrixFrobeniusEquiv K P).symm (traceXi ω t.1 g)) =
        ((fun w : ConvergenceRoundSpace G K P ↦ w.1 g) ∘ fun ω ↦ ω t) by
      ext ω p; simp [traceXi_apply_lt]]
    refine (indepFun_past_traceRound σ_M σ_lam t ((ha_lp.const_smul (η g * (ρ + (η g)⁻¹))).add
      (huM_lp.const_smul (ρ + (η g)⁻¹))).aestronglyMeasurable fun ω₁ ω₂ hs ↦ ?_).comp measurable_id
      (((continuous_apply g).comp continuous_fst).measurable)
    dsimp [st, φA]; rw [dpFedDROTrace_trace_eq_of_eq_lt e r κ γ ρ η ν α N samples t hs]
  · rw [show (fun ω ↦ traceZeta ω t.1 g) =
        ((fun w : ConvergenceRoundSpace G K P ↦ w.2 g) ∘ fun ω ↦ ω t) by
      ext ω; exact traceZeta_apply_lt ω t g]
    refine (indepFun_past_traceRound σ_M σ_lam t
      ((hb_lp.const_mul _).add (hYl_lp.const_mul _)).aestronglyMeasurable fun ω₁ ω₂ hs ↦ ?_).comp
      measurable_id (((continuous_apply g).comp continuous_snd).measurable)
    dsimp [st, φb]; rw [dpFedDROTrace_trace_eq_of_eq_lt e r κ γ ρ η ν α N samples t hs]

/-- Expected `T`-round ergodic optimality and consensus bound `M_{1,T} / √T + M_2 / T` on the
finite bounded-noise `RademacherTraceSpace` under trajectory-uniform penalty-subgradient bounds
`‖∂_{M_g} R_g‖_F ≤ √2 C` and `|∂_{λ_g} R_g| ≤ V`. -/
theorem ergodic_convergence_dp_fed_dro_rademacher (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ)
    {κ γ ρ : ℝ} {α : Fin G → ℝ} (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K)) {L C V c_M : ℝ}
    {c_lam : Fin G → ℝ} {ε_M δ_M ε_lam δ_lam β : ℝ} (M_star : Matrix (Fin K) (Fin P) ℝ)
    (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g)) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hα : ∀ g : Fin G, 0 ≤ α g) (hα_sum : ∑ g : Fin G, α g = 1) (hL : 0 < L) (hC : 0 < C)
    (hV : 0 < V) (hx : ∀ (g : Fin G) (n : Fin (N g)), ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L)
    (hcM : 0 < c_M) (hclam : ∀ g : Fin G, 0 < c_lam g) (hM_star : ‖M_star‖ ≤ c_M)
    (hlam_star : ∀ g : Fin G, |lam_star g| ≤ c_lam g) (hεM : 0 < ε_M) (hδM0 : 0 < δ_M)
    (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam) (hδlam1 : δ_lam ≤ 1)
    (hT : 1 ≤ T) (hβ : 0 < β)
    (hpenM :
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let st := fun ω ↦ dpFedDROTrace e r κ γ ρ η ν α N samples
        (rademacherXi (fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M) ω)
        (rademacherZeta (fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam) ω)
      ∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
        ‖subgradBertsekasM e γ ((st ω t.1).tau g) ((st ω t.1).MTilde g)
          ((st ω t.1).lamTilde g)‖ ≤ Real.sqrt 2 * C)
    (hpenLam :
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let st := fun ω ↦ dpFedDROTrace e r κ γ ρ η ν α N samples
        (rademacherXi (fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M) ω)
        (rademacherZeta (fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam) ω)
      ∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
        |subgradBertsekasLam e γ ((st ω t.1).tau g) ((st ω t.1).MTilde g)
          ((st ω t.1).lamTilde g)| ≤ V) :
    let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
    let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
    let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
    let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
    ∫ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples (rademacherXi σ_M ω)
        (rademacherZeta σ_lam ω) T β M_star lam_star ∂(rademacherTraceMeasure G K P T) ≤
      convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) +
        convergenceConstM2 ρ c_M β / (T : ℝ) := by
  intro η ν σ_M σ_lam; let P_rad := rademacherTraceMeasure G K P T
  refine expected_ergodic_bound_of_round_bounds (P_meas := P_rad) e r N samples (rademacherXi σ_M)
    (rademacherZeta σ_lam) M_star lam_star hN hγ hρ hκ hα hα_sum hL.le hC hV hcM hclam hM_star
    hlam_star hεM hδM0 hδM1 hεlam hδlam0 hδlam1 hT hβ .of_finite fun t g ↦ ?_
  intro st R; have := hN g
  let φA := fun s : DPFedDROState G K P ↦
    subgradAugmentedObjM e κ γ (samples g) (s.tau g) (s.MTilde g) (s.lamTilde g)
  let φb := fun s : DPFedDROState G K P ↦
    subgradAugmentedObjLam e (r g) κ γ (samples g) (s.tau g) (s.MTilde g) (s.lamTilde g)
  have hη_g := etaStep_pos hcM hT hL.le hC K P (N g) hεM hδM0 hδM1
  have hν_g := nuStep_pos (hclam g) hT (r g) hκ hV (N g) hεlam hδlam0 hδlam1
  have hξ_mean : ∫ ω, (matrixFrobeniusEquiv K P).symm (rademacherXi σ_M ω t.1 g) ∂P_rad = 0 := by
    let X := fun ω : RademacherTraceSpace G K P T ↦
      (matrixFrobeniusEquiv K P).symm (rademacherXi σ_M ω t.1 g)
    have hcomm := (matrixFrobeniusEquiv K P).toContinuousLinearMap.integral_comp_comm
      (Integrable.of_finite : Integrable X P_rad)
    have hmap : ∫ ω, matrixFrobeniusEquiv K P (X ω) ∂P_rad = 0 := by
      simpa [X] using integral_rademacherXi σ_M t g
    exact (matrixFrobeniusEquiv K P).injective (by rw [map_zero, ← hmap]; exact hcomm.symm)
  have ha_sq : ∫ ω, ‖φA (st ω)‖ ^ 2 ∂P_rad ≤ 2 * (L + C) ^ 2 := by
    refine (integral_mono .of_finite (integrable_const (2 * (L + C) ^ 2)) fun ω ↦ ?_).trans_eq
      (by simp [P_rad])
    have hpt : ‖φA (st ω)‖ ≤ Real.sqrt 2 * (L + C) := by
      rw [mul_add]; exact (subgradAugmentedObj_pt_bounds e (r g) hκ γ L (hx g) _ _ _).1.trans
        (add_le_add le_rfl (hpenM ω t g))
    exact (sq_le_sq' (by linarith [norm_nonneg (φA (st ω))]) hpt).trans_eq
      (by rw [mul_pow, Real.sq_sqrt zero_le_two])
  have hb_sq : ∫ ω, (φb (st ω)) ^ 2 ∂P_rad ≤ (subgradBoundLam (r g) κ + V) ^ 2 := by
    refine (integral_mono .of_finite (integrable_const ((subgradBoundLam (r g) κ + V) ^ 2))
      fun ω ↦ ?_).trans_eq (by simp [P_rad])
    have hpt := (subgradAugmentedObj_pt_bounds e (r g) hκ γ L (hx g) _ _ _).2.trans
      (add_le_add le_rfl (hpenLam ω t g))
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (φb (st ω))]) hpt
  have hst_past : ∀ (ω₁ ω₂ : RademacherTraceSpace G K P T),
      (∀ s : Fin T, s.1 < t.1 → ω₁ s = ω₂ s) → st ω₁ = st ω₂ := fun ω₁ ω₂ hs ↦
    dpFedDROTrace_eq_of_eq_lt e r κ γ ρ η ν α N samples t.1 fun s hst ↦ by
      have hsT : s < T := Nat.lt_trans hst t.isLt; have hr := hs ⟨s, hsT⟩ hst
      refine ⟨by ext g' i j; change rademacherXi σ_M ω₁ (⟨s, hsT⟩ : Fin T).1 g' i j =
                   rademacherXi σ_M ω₂ (⟨s, hsT⟩ : Fin T).1 g' i j
                 rw [rademacherXi_apply_lt, rademacherXi_apply_lt, hr],
        by ext g'; change rademacherZeta σ_lam ω₁ (⟨s, hsT⟩ : Fin T).1 g' =
             rademacherZeta σ_lam ω₂ (⟨s, hsT⟩ : Fin T).1 g'
           rw [rademacherZeta_apply_lt, rademacherZeta_apply_lt, hr]⟩
  refine round_expectation_le hη_g hν_g (ρ + (η g)⁻¹) (ν g)⁻¹ (2 * (L + C) ^ 2)
    ((subgradBoundLam (r g) κ + V) ^ 2) ((K * P : ℝ) * σ_M g ^ 2) (σ_lam g ^ 2) ?_ ?_
    (memLp_two_of_fintype P_rad _) (memLp_two_of_fintype P_rad _) (memLp_two_of_fintype P_rad _)
    (memLp_two_of_fintype P_rad _) (memLp_two_of_fintype P_rad _) (memLp_two_of_fintype P_rad _)
    ha_sq hb_sq hξ_mean (by simp_rw [norm_rademacherXi_sq]; simp [P_rad])
    (integral_rademacherZeta σ_lam t g) (by simp_rw [rademacherZeta_sq]; simp [P_rad])
  · rw [show (fun ω : RademacherTraceSpace G K P T ↦
        (matrixFrobeniusEquiv K P).symm (rademacherXi σ_M ω t.1 g)) =
        ((fun w : RademacherRoundSpace G K P ↦ (matrixFrobeniusEquiv K P).symm
          (Matrix.of fun i j ↦ σ_M g * rademacherBool (w.1 g (i, j)))) ∘ fun ω ↦ ω t) by
      ext ω p; simp [rademacherXi_apply_lt]]
    refine (indepFun_past_rademacherRound t
      (fun ω ↦ (η g * (ρ + (η g)⁻¹)) • (matrixFrobeniusEquiv K P).symm (φA (st ω)) +
        (ρ + (η g)⁻¹) • (matrixFrobeniusEquiv K P).symm (M_star - (st ω).MTilde g))
      fun ω₁ ω₂ hs ↦ by simp only [hst_past ω₁ ω₂ hs]).comp
      measurable_id (measurable_of_finite _)
  · rw [show (fun ω : RademacherTraceSpace G K P T ↦ rademacherZeta σ_lam ω t.1 g) =
        ((fun w : RademacherRoundSpace G K P ↦ σ_lam g * rademacherBool (w.2 g)) ∘
          fun ω ↦ ω t) by
      ext ω; exact rademacherZeta_apply_lt σ_lam ω t g]
    refine (indepFun_past_rademacherRound t
      (fun ω ↦ (ν g * (ν g)⁻¹) * φb (st ω) + (ν g)⁻¹ * (lam_star g - (st ω).lamTilde g))
      fun ω₁ ω₂ hs ↦ by simp only [hst_past ω₁ ω₂ hs]).comp
      measurable_id (measurable_of_finite _)

end ModelContext

end ExpectationAndConvergence

end Papers.arxiv_2610_13631
