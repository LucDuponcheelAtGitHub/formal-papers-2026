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

public import Papers.arxiv_2610_13631.ConvergenceBound
public import Papers.arxiv_2610_13631.FederatedFormulation
public import Papers.arxiv_2610_13631.PrivacyGuarantees
public import Papers.arxiv_2610_13631.TrajectoryPenaltyBounds
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Unconditional Step-Size Existence and Simulated Pump Convergence Witness

Eliminates the external trajectory penalty-subgradient hypotheses from Theorem 3 via a
fixed-point envelope argument over
`TrajectoryPenaltyBounds` and instantiates the full non-private and private federated DRO
pipeline on the concrete Section 7.1 industrial pump hyperparameters (`T = 150`,
`K = 4`, `P = 13`, `G = 4`, `α_g = 1/4`, `r_g = 1/10`, `κ = 1/2`, `ρ = 4/5`, `γ = 1/10`,
`β = 2/5`, `L = 1`, `c_M = 2`, `c_{λ,g} = 6`, with normalized one-hot training samples):

1. **Monotonicity of calibrated Gaussian noise scales**: `sigmaM_mono_eta` (in `0 < η_g`) and
   `sigmaLam_mono_nu` (in `0 ≤ ν_g`).
2. **Unconditional Theorem 3 fixed-point existence**: `exists_ergodic_convergence_dp_fed_dro`
   (under `traceMeasure` with `L²` penalty bounds) and
   `exists_ergodic_convergence_dp_fed_dro_rademacher` (under `rademacherTraceMeasure` with
   pointwise trajectory bounds).
3. **Full-horizon Section 7.1 non-vacuity and Theorem 3 witnesses**:
   - `pump_experiment_nonvacuity_witness`: simultaneously inhabits Theorem 1, Theorem 2,
     Proposition 1–2 /
     Algorithm 1, Algorithm 2 / Lemma 5,
     `exists_ergodic_convergence_dp_fed_dro_rademacher`, and `exists_ergodic_convergence_dp_fed_dro`
     at `T = 150`.
   - `thm3_pump_gaussian_unboundedness_witness`: instantiates the Gaussian unboundedness refutation
     `not_ae_subgradBertsekasLam_le_calibrated` on the standing Section 7.1 setup.

## Main declarations

- `Papers.arxiv_2610_13631.sigmaM_mono_eta`, `Papers.arxiv_2610_13631.sigmaLam_mono_nu`.
- `Papers.arxiv_2610_13631.exists_ergodic_convergence_dp_fed_dro`,
  `Papers.arxiv_2610_13631.exists_ergodic_convergence_dp_fed_dro_rademacher`.
- `Papers.arxiv_2610_13631.pump_experiment_nonvacuity_witness`,
  `Papers.arxiv_2610_13631.thm3_pump_gaussian_unboundedness_witness`.

## Source correspondence

- `main.tex`, Theorem 3 (lines 600–624), Appendix A.7 (lines 3080–3143), and Section 7.1
  (lines 720–733).

## Formalization Notes

- `thm3_pump_gaussian_unboundedness_witness` instantiates the discrepancy in Theorem 3
  (`arXiv:2610.13631v1`, lines 600–608 and 3095–3106) on concrete Section 7.1 data satisfying
  every standing assumption (`README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2610_13631

section CalibratedMonotonicity

private lemma log_div_nonneg_witness {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Real.log (1.25 / δ) :=
  Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))

/-- Monotonicity of calibrated matrix noise scale `sigmaM L N_g ρ η ε_M δ_M` in step size
`0 < η₁ ≤ η₂`. -/
theorem sigmaM_mono_eta {L : ℝ} (hL : 0 ≤ L) (N_g : ℕ) [NeZero N_g] {ρ η₁ η₂ ε_M δ_M : ℝ}
    (hρ : 0 < ρ) (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂) (hε : 0 < ε_M) (hδ0 : 0 < δ_M) (hδ1 : δ_M ≤ 1) :
    sigmaM L N_g ρ η₁ ε_M δ_M ≤ sigmaM L N_g ρ η₂ ε_M δ_M := by
  have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ hη
  have hlog := log_div_nonneg_witness hδ0 hδ1
  have hden₂ : 0 < ρ + 1 / η₂ := add_pos hρ (one_div_pos.mpr hη₂)
  have hden₁_le : ρ + 1 / η₂ ≤ ρ + 1 / η₁ := add_le_add_right (one_div_le_one_div_of_le hη₁ hη) ρ
  rw [sigmaM_def, sigmaM_def, clientSensitivityM_def, clientSensitivityM_def]
  have hnum : 0 ≤ 2 * Real.sqrt 2 * L := by positivity
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  have hmul : (N_g : ℝ) * (ρ + 1 / η₂) ≤ (N_g : ℝ) * (ρ + 1 / η₁) :=
    mul_le_mul_of_nonneg_left hden₁_le hNpos.le
  have hsens := div_le_div_of_nonneg_left hnum (mul_pos hNpos hden₂) hmul
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsens (Real.sqrt_nonneg _)) hε.le

/-- Monotonicity of calibrated scalar noise scale `sigmaLam κ ν N_g ε_lam δ_lam` in step size
`0 ≤ ν₁ ≤ ν₂`. -/
theorem sigmaLam_mono_nu {κ : ℝ} (hκ : 0 ≤ κ) (N_g : ℕ) [NeZero N_g] {ν₁ ν₂ ε_lam δ_lam : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν : ν₁ ≤ ν₂) (hε : 0 < ε_lam) (hδ0 : 0 < δ_lam) (hδ1 : δ_lam ≤ 1) :
    sigmaLam κ ν₁ N_g ε_lam δ_lam ≤ sigmaLam κ ν₂ N_g ε_lam δ_lam := by
  have hlog := log_div_nonneg_witness hδ0 hδ1
  have hNpos : (0 : ℝ) < N_g := Nat.cast_pos.mpr (NeZero.pos N_g)
  rw [sigmaLam_def, sigmaLam_def, clientSensitivityLam_def, clientSensitivityLam_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul le_rfl hν hν₁ hκ) hNpos.le)
      (Real.sqrt_nonneg _))
    hε.le

end CalibratedMonotonicity

section FixedPointConvergence

variable {G K P T : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional fixed-point Theorem 3 convergence over `traceMeasure`: for any valid training
horizon `T ≥ 1`, step-size constants `c_M, c_{λ,g} > 0` bounding `(M_star, lam_star)`, and
privacy parameters `ε_M, ε_lam > 0`, `δ_M, δ_lam ∈ (0, 1]`, there exist self-consistent constants
`C ≥ 1` and `V ≥ 1` defining `η_g = etaStep ... C ...` and `ν_g = nuStep ... V ...` that
unconditionally satisfy the `L²` Bertsekas penalty-subgradient bounds and hence yield the
`M_{1,T} / √T + M_2 / T` expected ergodic optimality and consensus bound. -/
theorem exists_ergodic_convergence_dp_fed_dro (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ)
    {κ γ ρ : ℝ} {α : Fin G → ℝ} (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K)) {L c_M : ℝ}
    {c_lam : Fin G → ℝ} {ε_M δ_M ε_lam δ_lam β : ℝ} (M_star : Matrix (Fin K) (Fin P) ℝ)
    (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g)) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hα : ∀ g, 0 ≤ α g) (hα_sum : ∑ g, α g = 1) (hL : 0 < L)
    (hx : ∀ (g : Fin G) (n : Fin (N g)), ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L)
    (hcM : 0 < c_M) (hclam : ∀ g, 0 < c_lam g) (hM_star : ‖M_star‖ ≤ c_M)
    (hlam_star : ∀ g, |lam_star g| ≤ c_lam g) (hεM : 0 < ε_M) (hδM0 : 0 < δ_M)
    (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam) (hδlam1 : δ_lam ≤ 1)
    (hT : 1 ≤ T) (hβ : 0 < β) :
    ∃ C > 0, ∃ V > 0,
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
      let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
      (∀ (t : Fin T) (g : Fin G),
        ∫ ω, ‖subgradBertsekasM e γ
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (traceXi ω) (traceZeta ω) t.1).lamTilde g)‖ ^ 2
            ∂(traceMeasure G K P T σ_M σ_lam) ≤ 2 * C ^ 2) ∧
      (∀ (t : Fin T) (g : Fin G),
        ∫ ω, |subgradBertsekasLam e γ
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
            ((dpFedDROTrace e r κ γ ρ η ν α N samples
              (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ^ 2
            ∂(traceMeasure G K P T σ_M σ_lam) ≤ V ^ 2) ∧
      ∫ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) T β
          M_star lam_star ∂(traceMeasure G K P T σ_M σ_lam) ≤
        convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) +
          convergenceConstM2 ρ c_M β / (T : ℝ) := by
  let η_max := fun g : Fin G ↦ etaStep c_M T L 1 K P (N g) ε_M δ_M
  let ν_max := fun g : Fin G ↦ nuStep (c_lam g) T (r g) κ 1 (N g) ε_lam δ_lam
  let σ_M_max := fun g : Fin G ↦ sigmaM L (N g) ρ (η_max g) ε_M δ_M
  let σ_lam_max := fun g : Fin G ↦ sigmaLam κ (ν_max g) (N g) ε_lam δ_lam
  obtain ⟨C_unif, hCu0, V_unif, hVu0, hunif⟩ :=
    exists_uniform_L2_subgradBertsekas_trace (K := K) (P := P) (T := T) e r κ γ hρ.le α N samples
      η_max ν_max σ_M_max σ_lam_max
  let C : ℝ := max C_unif 1
  let V : ℝ := max V_unif 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hV1 : 1 ≤ V := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
  let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
  let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
  let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
  have hη_pos : ∀ g, 0 < η g := fun g ↦ by
    have := hN g
    exact etaStep_pos hcM hT hL.le hC_pos K P (N g) hεM hδM0 hδM1
  have hν_pos : ∀ g, 0 < ν g := fun g ↦ by
    have := hN g
    exact nuStep_pos (hclam g) hT (r g) hκ hV_pos (N g) hεlam hδlam0 hδlam1
  have hη_le : ∀ g, η g ≤ η_max g := fun g ↦ by
    have := hN g
    exact etaStep_antitone_C hcM.le hT hL.le zero_lt_one hC1 K P (N g) hεM hδM0 hδM1
  have hν_le : ∀ g, ν g ≤ ν_max g := fun g ↦ by
    have := hN g
    exact nuStep_antitone_V (hclam g).le hT (r g) hκ zero_lt_one hV1 (N g) hεlam hδlam0 hδlam1
  have hσM_bound : ∀ g, σ_M g ≠ 0 ∧ |σ_M g| ≤ σ_M_max g := fun g ↦ by
    have := hN g
    have hpos : 0 < σ_M g := sigmaM_pos hL (N g) hρ (hη_pos g) hεM hδM0 hδM1
    refine ⟨hpos.ne', (abs_of_pos hpos).symm ▸
      sigmaM_mono_eta hL.le (N g) hρ (hη_pos g) (hη_le g) hεM hδM0 hδM1⟩
  have hσlam_bound : (κ = 0 ∨ ∀ g, σ_lam g ≠ 0) ∧ ∀ g, |σ_lam g| ≤ σ_lam_max g := by
    refine ⟨?_, fun g ↦ ?_⟩
    · rcases hκ.eq_or_lt with rfl | hκ_pos
      · exact Or.inl rfl
      · refine Or.inr fun g ↦ ?_; have := hN g
        exact (sigmaLam_pos (mul_pos hκ_pos (hν_pos g)) (N g) hεlam hδlam0 hδlam1).ne'
    · have := hN g
      have hlogL := log_div_nonneg_witness hδlam0 hδlam1
      have hnn : 0 ≤ σ_lam g := by
        dsimp only [σ_lam]
        rw [sigmaLam_def, clientSensitivityLam_def]
        exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hκ (hν_pos g).le)
          (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hεlam.le
      exact (abs_of_nonneg hnn).symm ▸
        sigmaLam_mono_nu hκ (N g) (hν_pos g).le (hν_le g) hεlam hδlam0 hδlam1
  have hbd := hunif η ν σ_M σ_lam (fun g ↦ ⟨hη_pos g, hη_le g⟩)
    (fun g ↦ ⟨(hν_pos g).le, hν_le g⟩) hσM_bound hσlam_bound
  have hpenM : ∀ (t : Fin T) (g : Fin G),
      ∫ ω, ‖subgradBertsekasM e γ
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (traceXi ω) (traceZeta ω) t.1).lamTilde g)‖ ^ 2
          ∂(traceMeasure G K P T σ_M σ_lam) ≤ 2 * C ^ 2 := fun t g ↦
    (hbd t g).1.trans (by nlinarith [le_max_left C_unif 1, hCu0])
  have hpenLam : ∀ (t : Fin T) (g : Fin G),
      ∫ ω, |subgradBertsekasLam e γ
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (traceXi ω) (traceZeta ω) t.1).lamTilde g)| ^ 2
          ∂(traceMeasure G K P T σ_M σ_lam) ≤ V ^ 2 := fun t g ↦
    (hbd t g).2.trans (by nlinarith [le_max_left V_unif 1, hVu0])
  exact ⟨C, hC_pos, V, hV_pos, hpenM, hpenLam,
    ergodic_convergence_dp_fed_dro e r N samples M_star lam_star hN hγ hρ hκ hα hα_sum hL
      hC_pos hV_pos hx hcM hclam hM_star hlam_star hεM hδM0 hδM1 hεlam hδlam0 hδlam1 hT hβ
      hpenM hpenLam⟩

/-- Unconditional fixed-point Theorem 3 convergence over `rademacherTraceMeasure`: produces
self-consistent constants `C ≥ 1` and `V ≥ 1` unconditionally satisfying the trajectory-uniform
pointwise Bertsekas penalty-subgradient bounds on `RademacherTraceSpace` and yielding the
`M_{1,T} / √T + M_2 / T` ergodic convergence bound. -/
theorem exists_ergodic_convergence_dp_fed_dro_rademacher (e : E ≃ₗ[ℝ] (Fin P → ℝ)) (r : Fin G → ℝ)
    {κ γ ρ : ℝ} {α : Fin G → ℝ} (N : Fin G → ℕ)
    (samples : ∀ g : Fin G, Fin (N g) → E × EuclideanSpace ℝ (Fin K)) {L c_M : ℝ}
    {c_lam : Fin G → ℝ} {ε_M δ_M ε_lam δ_lam β : ℝ} (M_star : Matrix (Fin K) (Fin P) ℝ)
    (lam_star : Fin G → ℝ) (hN : ∀ g : Fin G, NeZero (N g)) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hα : ∀ g, 0 ≤ α g) (hα_sum : ∑ g, α g = 1) (hL : 0 < L)
    (hx : ∀ (g : Fin G) (n : Fin (N g)), ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L)
    (hcM : 0 < c_M) (hclam : ∀ g, 0 < c_lam g) (hM_star : ‖M_star‖ ≤ c_M)
    (hlam_star : ∀ g, |lam_star g| ≤ c_lam g) (hεM : 0 < ε_M) (hδM0 : 0 < δ_M)
    (hδM1 : δ_M ≤ 1) (hεlam : 0 < ε_lam) (hδlam0 : 0 < δ_lam) (hδlam1 : δ_lam ≤ 1)
    (hT : 1 ≤ T) (hβ : 0 < β) :
    ∃ C > 0, ∃ V > 0,
      let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
      let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
      let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
      let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
      (∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
        ‖subgradBertsekasM e γ
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)‖ ≤
          Real.sqrt 2 * C) ∧
      (∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
        |subgradBertsekasLam e γ
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
          ((dpFedDROTrace e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)| ≤ V) ∧
      ∫ ω, ergodicConvergenceMetric e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) T β M_star lam_star
          ∂(rademacherTraceMeasure G K P T) ≤
        convergenceConstM1 α c_M c_lam r L C κ V K P N ε_M δ_M ε_lam δ_lam / Real.sqrt (T : ℝ) +
          convergenceConstM2 ρ c_M β / (T : ℝ) := by
  let η_max := fun g : Fin G ↦ etaStep c_M T L 1 K P (N g) ε_M δ_M
  let ν_max := fun g : Fin G ↦ nuStep (c_lam g) T (r g) κ 1 (N g) ε_lam δ_lam
  let σ_M_max := fun g : Fin G ↦ sigmaM L (N g) ρ (η_max g) ε_M δ_M
  let σ_lam_max := fun g : Fin G ↦ sigmaLam κ (ν_max g) (N g) ε_lam δ_lam
  obtain ⟨C_rad, hCrad0, V_rad, hVrad0, hunif⟩ :=
    exists_uniform_pointwise_subgradBertsekas_rademacher (K := K) (P := P) (T := T) e r κ γ
      hρ.le α N samples η_max ν_max σ_M_max σ_lam_max
  let C : ℝ := max C_rad 1
  let V : ℝ := max V_rad 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hV1 : 1 ≤ V := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV1
  let η := fun g ↦ etaStep c_M T L C K P (N g) ε_M δ_M
  let ν := fun g ↦ nuStep (c_lam g) T (r g) κ V (N g) ε_lam δ_lam
  let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ_M
  let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ_lam
  have hη_pos : ∀ g, 0 < η g := fun g ↦ by
    have := hN g
    exact etaStep_pos hcM hT hL.le hC_pos K P (N g) hεM hδM0 hδM1
  have hν_pos : ∀ g, 0 < ν g := fun g ↦ by
    have := hN g
    exact nuStep_pos (hclam g) hT (r g) hκ hV_pos (N g) hεlam hδlam0 hδlam1
  have hη_le : ∀ g, η g ≤ η_max g := fun g ↦ by
    have := hN g
    exact etaStep_antitone_C hcM.le hT hL.le zero_lt_one hC1 K P (N g) hεM hδM0 hδM1
  have hν_le : ∀ g, ν g ≤ ν_max g := fun g ↦ by
    have := hN g
    exact nuStep_antitone_V (hclam g).le hT (r g) hκ zero_lt_one hV1 (N g) hεlam hδlam0 hδlam1
  have hσM_bound : ∀ g, |σ_M g| ≤ σ_M_max g := fun g ↦ by
    have := hN g
    have hnn : 0 ≤ σ_M g := (sigmaM_pos hL (N g) hρ (hη_pos g) hεM hδM0 hδM1).le
    exact (abs_of_nonneg hnn).symm ▸
      sigmaM_mono_eta hL.le (N g) hρ (hη_pos g) (hη_le g) hεM hδM0 hδM1
  have hσlam_bound : ∀ g, |σ_lam g| ≤ σ_lam_max g := fun g ↦ by
    have := hN g
    have hlog := log_div_nonneg_witness hδlam0 hδlam1
    have hnn : 0 ≤ σ_lam g := by
      dsimp only [σ_lam]
      rw [sigmaLam_def, clientSensitivityLam_def]
      exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg hκ (hν_pos g).le)
        (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hεlam.le
    exact (abs_of_nonneg hnn).symm ▸
      sigmaLam_mono_nu hκ (N g) (hν_pos g).le (hν_le g) hεlam hδlam0 hδlam1
  have hbd := hunif η ν σ_M σ_lam (fun g ↦ ⟨hη_pos g, hη_le g⟩)
    (fun g ↦ ⟨(hν_pos g).le, hν_le g⟩) hσM_bound hσlam_bound
  have hpenM : ∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
      ‖subgradBertsekasM e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)‖ ≤
        Real.sqrt 2 * C := fun ω t g ↦
    (hbd ω t g).1.trans (mul_le_mul_of_nonneg_left (le_max_left C_rad 1) (Real.sqrt_nonneg 2))
  have hpenLam : ∀ (ω : RademacherTraceSpace G K P T) (t : Fin T) (g : Fin G),
      |subgradBertsekasLam e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).tau g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).MTilde g)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples
          (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) t.1).lamTilde g)| ≤ V := fun ω t g ↦
    (hbd ω t g).2.trans (le_max_left V_rad 1)
  exact ⟨C, hC_pos, V, hV_pos, hpenM, hpenLam,
    ergodic_convergence_dp_fed_dro_rademacher e r N samples M_star lam_star hN hγ hρ hκ hα
      hα_sum hL hC_pos hV_pos hx hcM hclam hM_star hlam_star hεM hδM0 hδM1 hεlam hδlam0 hδlam1
      hT hβ hpenM hpenLam⟩

end FixedPointConvergence

section PumpWitness

private lemma norm_toLp_pi_single_zero {P : ℕ} [NeZero P] :
    ‖WithLp.toLp 2 (Pi.single (0 : Fin P) (1 : ℝ) : Fin P → ℝ)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin P, ‖(WithLp.toLp 2 (Pi.single (0 : Fin P) (1 : ℝ) : Fin P → ℝ)) i‖ ^ 2 =
      1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hsum, Real.sqrt_one]

/-- Normalized canonical feature map on `Fin 13 → ℝ` with Section 7.1
(`arXiv:2610.13631v1`, lines 720–733) hyperparameters `T = 150`, `K = 4`, `P = 13`, `G = 4`,
`α_g = 1/4`, `r_g = 1/10`, `κ = 1/2`, `ρ = 4/5`, `γ = 1/10`, `β = 2/5`, `L = 1`, `c_M = 2`,
`c_{λ,g} = 6`, `ε = 1/10`, `ε_M = √(19/20) / 10`, `ε_λ = √(1/20) / 10`, `δ = 10⁻⁶`, and unit-norm
one-hot samples across 4 clients; `pump_experiment_nonvacuity_witness` jointly inhabits Theorem 1,
Theorem 2, Algorithm 1 (Propositions 1–2), Algorithm 2 (Lemma 5), Rademacher Theorem 3,
and Gaussian `L²` Theorem 3 on these concrete domain carriers. -/
theorem pump_experiment_nonvacuity_witness :
    let e : (Fin 13 → ℝ) ≃ₗ[ℝ] (Fin 13 → ℝ) := LinearEquiv.refl ℝ (Fin 13 → ℝ)
    let x_unit : Fin 13 → ℝ := Pi.single 0 (1 : ℝ)
    let α : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let r : Fin 4 → ℝ := fun _ ↦ 1 / 10
    let κ : ℝ := 1 / 2
    let ρ : ℝ := 4 / 5
    let γ : ℝ := 1 / 10
    let β : ℝ := 2 / 5
    let L : ℝ := 1
    let c_M : ℝ := 2
    let c_lam : Fin 4 → ℝ := fun _ ↦ 6
    let ε_M : ℝ := Real.sqrt (19 / 20) / 10
    let ε_lam : ℝ := Real.sqrt (1 / 20) / 10
    let δ : ℝ := 1 / 1000000
    let N : Fin 4 → ℕ := fun _ ↦ 320
    let samples : ∀ g : Fin 4, Fin (N g) → (Fin 13 → ℝ) × EuclideanSpace ℝ (Fin 4) :=
      fun g _ ↦ (x_unit, oneHotLabel g)
    let M_star : Matrix (Fin 4) (Fin 13) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let lam_star : Fin 4 → ℝ := fun _ ↦ 2
    let P₀ : Fin 4 → Measure ((Fin 13 → ℝ) × EuclideanSpace ℝ (Fin 4)) :=
      fun g ↦ uniformProbMeasure (samples g)
    let init1 : NonPrivateFedDROState 4 13 4 :=
      { M := 0, Mg := fun _ ↦ 0, lamG := fun _ ↦ 0, μg := fun _ ↦ 0 }
    let M_prev_fn : ∀ t : Fin 150, ClientPrefixTranscript 4 13 150 t → Matrix (Fin 4) (Fin 13) ℝ :=
      fun _ _ ↦ 0
    let mu_prev_fn : ∀ t : Fin 150, ClientPrefixTranscript 4 13 150 t → Matrix (Fin 4) (Fin 13) ℝ :=
      fun _ _ ↦ 0
    have hM_prev : ∀ t : Fin 150, Measurable (M_prev_fn t) := fun _ ↦ measurable_const
    have hmu_prev : ∀ t : Fin 150, Measurable (mu_prev_fn t) := fun _ ↦ measurable_const
    (∀ g : Fin 4,
      InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin (N g) → NormalizedSample e L 4 ↦
          dpClientMMechanism e κ γ ρ (1 / 10) L ε_M δ (fun n ↦ (D_g n).1) 0 0 0 0 0)
        ε_M δ ∧
      InformationTheory.IsDifferentiallyPrivate
        (fun D_g : Fin (N g) → NormalizedSample e L 4 ↦
          dpClientLamMechanism e (r g) κ γ (1 / 10) ε_lam δ (fun n ↦ (D_g n).1) 0 0 0)
        ε_lam δ ∧
      @InformationTheory.IsDifferentiallyPrivate
        (NormalizedSample e L 4)
        (InformationTheory.AdaptiveTranscript (fun _ : Fin 150 ↦ ClientRoundOutput 4 13))
        (InformationTheory.instMeasurableSpaceAdaptiveTranscript _)
        (N g)
        (fun D_g : Fin (N g) → NormalizedSample e L 4 ↦
          dpClientAdaptiveChain (T := 150) e (r g) κ γ ρ (1 / 10) (1 / 10) L ε_M ε_lam δ 0 0 0
            M_prev_fn mu_prev_fn hM_prev hmu_prev (fun n ↦ (D_g n).1))
        (composedPrivacyEps 150 ε_M ε_lam δ δ) δ) ∧
    ((∑ g : Fin 4, ENNReal.ofReal (α g) • P₀ g) ∈ mixtureWassersteinAmbiguitySet r κ P₀ ∧
      ∑ g : Fin 4, α g • (nonPrivateFedDROTrace e α r κ ρ samples init1 150).μg g = 0 ∧
      ∑ g : Fin 4, α g •
        (dpFedDROTrace e r κ γ ρ (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) α N samples
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) 150).mu g = 0 ∧
      (∃ E_T > 0, ∀ (g : Fin 4) (t : ℕ), t ≤ 150 →
        ‖(dpFedDROTrace e r κ γ ρ (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) α N samples
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) t).MTilde g‖ ≤ E_T)) ∧
    (∃ C > 0, ∃ V > 0,
      let η := fun g ↦ etaStep c_M 150 L C 4 13 (N g) ε_M δ
      let ν := fun g ↦ nuStep (c_lam g) 150 (r g) κ V (N g) ε_lam δ
      let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ
      let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ
      ∫ ω : RademacherTraceSpace 4 4 13 150,
          ergodicConvergenceMetric e r κ γ ρ η ν α N samples
            (rademacherXi σ_M ω) (rademacherZeta σ_lam ω) 150 β M_star lam_star
          ∂(rademacherTraceMeasure 4 4 13 150) ≤
        convergenceConstM1 α c_M c_lam r L C κ V 4 13 N ε_M δ ε_lam δ / Real.sqrt (150 : ℝ) +
          convergenceConstM2 ρ c_M β / (150 : ℝ)) ∧
    (∃ C > 0, ∃ V > 0,
      let η := fun g ↦ etaStep c_M 150 L C 4 13 (N g) ε_M δ
      let ν := fun g ↦ nuStep (c_lam g) 150 (r g) κ V (N g) ε_lam δ
      let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ
      let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ
      ∫ ω : ConvergenceTraceSpace 4 4 13 150,
          ergodicConvergenceMetric e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) 150 β
            M_star lam_star
          ∂(traceMeasure 4 4 13 150 σ_M σ_lam) ≤
        convergenceConstM1 α c_M c_lam r L C κ V 4 13 N ε_M δ ε_lam δ / Real.sqrt (150 : ℝ) +
          convergenceConstM2 ρ c_M β / (150 : ℝ)) := by
  intro e x_unit α r κ ρ γ β L c_M c_lam ε_M ε_lam δ N samples M_star lam_star P₀ init1
    M_prev_fn mu_prev_fn hM_prev hmu_prev
  have hx_unit : ‖WithLp.toLp 2 (e x_unit)‖ ≤ 1 := norm_toLp_pi_single_zero
  have hN : ∀ g : Fin 4, NeZero (N g) := fun _ ↦ ⟨by norm_num [N]⟩
  have hγ : 0 < γ := by norm_num [γ]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hκ : 0 < κ := by norm_num [κ]
  have hβ : 0 < β := by norm_num [β]
  have hL : 0 < L := by norm_num [L]
  have hcM : 0 < c_M := by norm_num [c_M]
  have hclam : ∀ g : Fin 4, 0 < c_lam g := fun _ ↦ by norm_num [c_lam]
  have hα0 : ∀ g : Fin 4, 0 ≤ α g := fun _ ↦ by norm_num [α]
  have hα1 : ∑ g : Fin 4, α g = 1 := by simp [α]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hεM0 : 0 < ε_M := by dsimp [ε_M]; positivity
  have hεM1 : ε_M ≤ 1 := by
    have hs : Real.sqrt (19 / 20) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
    dsimp [ε_M]; linarith
  have hεL0 : 0 < ε_lam := by dsimp [ε_lam]; positivity
  have hεL1 : ε_lam ≤ 1 := by
    have hs : Real.sqrt (1 / 20) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
    dsimp [ε_lam]; linarith
  have hx : ∀ (g : Fin 4) (n : Fin (N g)), ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L :=
    fun _ _ ↦ hx_unit
  have hy : ∀ (g : Fin 4) (n : Fin (N g)), (samples g n).2 ∈ oneHotLabelSet 4 :=
    fun g _ ↦ oneHotLabel_mem_oneHotLabelSet g
  have hM_star : ‖M_star‖ ≤ c_M := by
    have hnorm : ‖M_star‖ = 1 := by
      rw [Matrix.frobenius_norm_def, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      have hrow0 : ∑ j : Fin 13, (M_star 0 j) ^ 2 = 1 := by
        rw [Fin.sum_univ_succ]
        have h00 : (M_star 0 0) ^ 2 = 1 := by simp [M_star]
        have hrest : ∑ j : Fin 12, (M_star 0 j.succ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
            simp [M_star, hne]
        rw [h00, hrest, add_zero]
      have hrow_ne : ∀ i : Fin 4, i ≠ 0 → ∑ j : Fin 13, (M_star i j) ^ 2 = 0 :=
        fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [M_star, hi]
      rw [hrow0, hrow_ne 1 (by decide), hrow_ne 2 (by decide), hrow_ne 3 (by decide)]
      norm_num
    rw [hnorm]; norm_num [c_M]
  have hlam_star : ∀ g : Fin 4, |lam_star g| ≤ c_lam g := fun _ ↦ by norm_num [lam_star, c_lam]
  refine ⟨fun g ↦ ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have := hN g
    refine ⟨?_, ?_, ?_⟩
    · exact isDifferentiallyPrivate_dpClientM e κ γ hρ (by norm_num) hεM0 hεM1 hδ0 hδ1 0 0 0 0 0
    · exact isDifferentiallyPrivate_dpClientLam_normalized e L (r g) hκ.le γ (by norm_num)
        hεL0 hεL1 hδ0 hδ1 0 0 0
    · exact isDifferentiallyPrivate_dpClientAdaptiveChain (η_g := 1 / 10) (ν_g := 1 / 10)
        e (r g) hκ.le γ hρ (by norm_num) (by norm_num) hεM0 hεL0 hδ0 hδ1.le hδ0 hδ1.le
        0 0 0 M_prev_fn mu_prev_fn hM_prev hmu_prev
  · exact ⟨α, P₀, hα0, hα1, fun g ↦
      uniformProbMeasure_mem_wassersteinAmbiguitySet (by norm_num [r]) hκ.le (hy g), rfl⟩
  · exact nonPrivateFedDROTrace_dual_sum_eq_zero e hα1 r κ ρ samples init1 (by norm_num)
  · exact dpFedDROTrace_dual_sum_eq_zero e r κ γ ρ _ _ α N samples _ _ hα1 149
  · obtain ⟨E_T, hET, hbd⟩ := dpFedDRO_trajectory_bounded e r κ γ ρ
      (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) α N samples (fun _ _ ↦ 0) (fun _ _ ↦ 0) 150
    exact ⟨E_T, hET, fun g t ht ↦ (hbd g t ht).1⟩
  · obtain ⟨C, hC, V, hV, _, _, hbd⟩ := exists_ergodic_convergence_dp_fed_dro_rademacher
      (G := 4) (K := 4) (P := 13) (T := 150) e r N samples M_star lam_star hN hγ hρ hκ.le
      hα0 hα1 hL hx hcM hclam hM_star hlam_star hεM0 hδ0 hδ1.le hεL0 hδ0 hδ1.le
      (by norm_num) hβ
    exact ⟨C, hC, V, hV, hbd⟩
  · obtain ⟨C, hC, V, hV, _, _, hbd⟩ := exists_ergodic_convergence_dp_fed_dro
      (G := 4) (K := 4) (P := 13) (T := 150) e r N samples M_star lam_star hN hγ hρ hκ.le
      hα0 hα1 hL hx hcM hclam hM_star hlam_star hεM0 hδ0 hδ1.le hεL0 hδ0 hδ1.le
      (by norm_num) hβ
    exact ⟨C, hC, V, hV, hbd⟩

/-- Concrete Section 7.1 counterexample witnessing the discrepancy in Theorem 3:
under calibrated Gaussian noise on `T = 150` rounds
satisfying all standing hypotheses (`L = 1`, `‖e x_n‖_2 ≤ 1`, `y_n ∈ oneHotLabelSet 4`,
`0 < ρ, γ, κ, η_g, ν_g, ε_λ`, `0 < δ ≤ 1`, `∑ α_g = 1`), no finite constant `V : ℝ` almost surely
bounds `|subgradBertsekasLam|` along the trajectory. -/
theorem thm3_pump_gaussian_unboundedness_witness (V : ℝ) :
    let e : (Fin 13 → ℝ) ≃ₗ[ℝ] (Fin 13 → ℝ) := LinearEquiv.refl ℝ (Fin 13 → ℝ)
    let x_unit : Fin 13 → ℝ := Pi.single 0 (1 : ℝ)
    let α : Fin 4 → ℝ := fun _ ↦ 1 / 4
    let r : Fin 4 → ℝ := fun _ ↦ 1 / 10
    let κ : ℝ := 1 / 2
    let ρ : ℝ := 4 / 5
    let γ : ℝ := 1 / 10
    let L : ℝ := 1
    let c_M : ℝ := 2
    let c_lam : Fin 4 → ℝ := fun _ ↦ 6
    let ε_M : ℝ := Real.sqrt (19 / 20) / 10
    let ε_lam : ℝ := Real.sqrt (1 / 20) / 10
    let δ : ℝ := 1 / 1000000
    let N : Fin 4 → ℕ := fun _ ↦ 320
    let samples : ∀ g : Fin 4, Fin (N g) → (Fin 13 → ℝ) × EuclideanSpace ℝ (Fin 4) :=
      fun g _ ↦ (x_unit, oneHotLabel g)
    let η := fun g ↦ etaStep c_M 150 L 1 4 13 (N g) ε_M δ
    let ν := fun g ↦ nuStep (c_lam g) 150 (r g) κ 1 (N g) ε_lam δ
    let σ_M := fun g ↦ sigmaM L (N g) ρ (η g) ε_M δ
    let σ_lam := fun g ↦ sigmaLam κ (ν g) (N g) ε_lam δ
    (∀ g n, ‖WithLp.toLp 2 (e (samples g n).1)‖ ≤ L ∧ (samples g n).2 ∈ oneHotLabelSet 4) ∧
    (∑ g : Fin 4, α g = 1) ∧
    ¬ (∀ᵐ ω ∂(traceMeasure 4 4 13 150 σ_M σ_lam), ∀ t : Fin 150,
      |subgradBertsekasLam e γ
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).tau 0)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).MTilde 0)
        ((dpFedDROTrace e r κ γ ρ η ν α N samples (traceXi ω) (traceZeta ω) t.1).lamTilde 0)| ≤
        V) := by
  intro e x_unit α r κ ρ γ L c_M c_lam ε_M ε_lam δ N samples η ν σ_M σ_lam
  have hN0 : NeZero (N 0) := ⟨by norm_num [N]⟩
  have hεL0 : 0 < ε_lam := by dsimp [ε_lam]; positivity
  have hν0 : 0 < ν 0 :=
    nuStep_pos (by norm_num [c_lam]) (by norm_num) (r 0) (by norm_num [κ]) zero_lt_one (N 0)
      hεL0 (by norm_num [δ]) (by norm_num [δ])
  refine ⟨fun g _ ↦ ⟨norm_toLp_pi_single_zero, oneHotLabel_mem_oneHotLabelSet g⟩,
    by simp [α], ?_⟩
  exact not_ae_subgradBertsekasLam_le_calibrated (G := 4) (K := 4) (P := 13) (T := 150)
    (hT := by norm_num) e r (by norm_num [κ]) (by norm_num [γ]) ρ η ν α N samples σ_M σ_lam
    0 hν0 hεL0 (by norm_num [δ]) (by norm_num [δ]) rfl V

end PumpWitness

end Papers.arxiv_2610_13631
