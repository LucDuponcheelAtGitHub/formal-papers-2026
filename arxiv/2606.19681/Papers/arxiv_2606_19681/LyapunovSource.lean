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

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2606_19681.DetFlow
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Local Lyapunov Source Integrators, Error Bounds, and Spectral PSD Clipping

Formalization of Section 4.3 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering local Lyapunov covariance source integrators (midpoint, explicit midpoint RK2, Heun RK2,
classical RK4), symmetry preservation, second-order local truncation and global convergence bounds
for Heun rollouts, and Frobenius-optimal spectral positive-semidefinite clipping.

## Main declarations

- **Local source integrators**: `Papers.arxiv_2606_19681.lyapunovSourceRHS`,
  `Papers.arxiv_2606_19681.isSymm_lyapunovSourceRHS`,
  `Papers.arxiv_2606_19681.isHermitian_lyapunovSourceRHS`,
  `Papers.arxiv_2606_19681.lyapunovSourceRHS_sub`,
  `Papers.arxiv_2606_19681.midpointSourceStep`,
  `Papers.arxiv_2606_19681.midpointSourceStep_zero`,
  `Papers.arxiv_2606_19681.isSymm_midpointSourceStep`,
  `Papers.arxiv_2606_19681.explicitMidpointSourceStep`,
  `Papers.arxiv_2606_19681.explicitMidpointSourceStep_zero`,
  `Papers.arxiv_2606_19681.isSymm_explicitMidpointSourceStep`,
  `Papers.arxiv_2606_19681.heunSourceStep`, `Papers.arxiv_2606_19681.heunSourceStep_zero`,
  `Papers.arxiv_2606_19681.isSymm_heunSourceStep`,
  `Papers.arxiv_2606_19681.rk4SourceStep`, `Papers.arxiv_2606_19681.rk4SourceStep_zero`,
  `Papers.arxiv_2606_19681.isSymm_rk4SourceStep`.
- **Stability & Heun error bounds**: `Papers.arxiv_2606_19681.norm_lyapunovSourceRHS_sub_le`,
  `Papers.arxiv_2606_19681.lipschitzWith_lyapunovSourceRHS`,
  `Papers.arxiv_2606_19681.norm_heunSourceStep_local_error_le`,
  `Papers.arxiv_2606_19681.hasLipschitzIncrement_heunSourceStep_const`,
  `Papers.arxiv_2606_19681.heunSourceRollout`,
  `Papers.arxiv_2606_19681.heunSourceRollout_const_eq_iterate`,
  `Papers.arxiv_2606_19681.isSymm_heunSourceRollout`,
  `Papers.arxiv_2606_19681.norm_heunSourceStep_sub_le`,
  `Papers.arxiv_2606_19681.norm_heunSourceRollout_sub_le`.
- **Spectral PSD clipping**: `Papers.arxiv_2606_19681.clipPSD`,
  `Papers.arxiv_2606_19681.posSemidef_clipPSD`, `Papers.arxiv_2606_19681.isHermitian_clipPSD`,
  `Papers.arxiv_2606_19681.isSymm_clipPSD`, `Papers.arxiv_2606_19681.eigenvalues₀_clipPSD`,
  `Papers.arxiv_2606_19681.clipPSD_eq_self_of_posSemidef`,
  `Papers.arxiv_2606_19681.frobenius_norm_sub_clipPSD_le`,
  `Papers.arxiv_2606_19681.norm_svec_sub_clipPSD_le`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 4.3 (lines 611–634).
-/

public section

open Filter Function Matrix Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Local Source Updates and Symmetry Preservation -/

section LocalSourceUpdates

variable {d : ℕ}

/-- Local continuous Lyapunov source right-hand side `A * Q + Q * Aᵀ + D`. -/
@[expose]
def lyapunovSourceRHS (A D Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A * Q + Q * Aᵀ + D

/-- Unfolded definition of `Papers.arxiv_2606_19681.lyapunovSourceRHS`. -/
theorem lyapunovSourceRHS_def (A D Q : Matrix (Fin d) (Fin d) ℝ) :
    lyapunovSourceRHS A D Q = A * Q + Q * Aᵀ + D := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.lyapunovSourceRHS`. -/
@[simp, grind =]
theorem lyapunovSourceRHS_apply (A D Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    lyapunovSourceRHS A D Q i j = (A * Q) i j + (Q * Aᵀ) i j + D i j := rfl

/-- `Papers.arxiv_2606_19681.lyapunovSourceRHS A D` preserves matrix symmetry whenever `D` and `Q`
are symmetric. -/
theorem isSymm_lyapunovSourceRHS {A D Q : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsSymm) (hQ : Q.IsSymm) : (lyapunovSourceRHS A D Q).IsSymm := by
  rw [lyapunovSourceRHS_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD.eq, hQ.eq,
    add_comm (Q * Aᵀ) (A * Q)]

/-- `Papers.arxiv_2606_19681.lyapunovSourceRHS A D` preserves Hermitian symmetry over `ℝ`. -/
theorem isHermitian_lyapunovSourceRHS {A D Q : Matrix (Fin d) (Fin d) ℝ}
    (hD : D.IsSymm) (hQ : Q.IsSymm) : (lyapunovSourceRHS A D Q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lyapunovSourceRHS hD hQ)

/-- Difference formula for `Papers.arxiv_2606_19681.lyapunovSourceRHS`: `D` cancels and
`lyapunovSourceRHS A D Q₁ - lyapunovSourceRHS A D Q₂ = A * (Q₁ - Q₂) + (Q₁ - Q₂) * Aᵀ`. -/
theorem lyapunovSourceRHS_sub (A D Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    lyapunovSourceRHS A D Q₁ - lyapunovSourceRHS A D Q₂ =
      A * (Q₁ - Q₂) + (Q₁ - Q₂) * Aᵀ := by
  simp only [lyapunovSourceRHS_def, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- General midpoint local source update `Q + dt • lyapunovSourceRHS A_mid D_mid Q_mid`. -/
@[expose]
def midpointSourceStep (A_mid D_mid Q Q_mid : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Q + dt • lyapunovSourceRHS A_mid D_mid Q_mid

/-- Unfolded definition of `Papers.arxiv_2606_19681.midpointSourceStep`. -/
theorem midpointSourceStep_def (A_mid D_mid Q Q_mid : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    midpointSourceStep A_mid D_mid Q Q_mid dt = Q + dt • lyapunovSourceRHS A_mid D_mid Q_mid := rfl

/-- Evaluation formula for `Papers.arxiv_2606_19681.midpointSourceStep`. -/
@[simp, grind =]
theorem midpointSourceStep_apply (A_mid D_mid Q Q_mid : Matrix (Fin d) (Fin d) ℝ) (dt : ℝ) :
    midpointSourceStep A_mid D_mid Q Q_mid dt = Q + dt • lyapunovSourceRHS A_mid D_mid Q_mid := rfl

/-- Zero-step evaluation of `Papers.arxiv_2606_19681.midpointSourceStep`. -/
theorem midpointSourceStep_zero (A_mid D_mid Q Q_mid : Matrix (Fin d) (Fin d) ℝ) :
    midpointSourceStep A_mid D_mid Q Q_mid 0 = Q := by
  rw [midpointSourceStep_def, zero_smul, add_zero]

/-- `Papers.arxiv_2606_19681.midpointSourceStep` preserves matrix symmetry whenever `D_mid`, `Q`,
and `Q_mid` are symmetric. -/
theorem isSymm_midpointSourceStep {A_mid D_mid Q Q_mid : Matrix (Fin d) (Fin d) ℝ}
    (hD : D_mid.IsSymm) (hQ : Q.IsSymm) (hQ_mid : Q_mid.IsSymm) (dt : ℝ) :
    (midpointSourceStep A_mid D_mid Q Q_mid dt).IsSymm := by
  rw [midpointSourceStep_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    hQ.eq, (isSymm_lyapunovSourceRHS hD hQ_mid).eq]

/-- Two-stage explicit midpoint (RK2) local source update for nonautonomous `(A(t), D(t))`. -/
@[expose]
noncomputable def explicitMidpointSourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  midpointSourceStep (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) Q
    (Q + (dt / 2) • lyapunovSourceRHS (A t₀) (D t₀) Q) dt

/-- Unfolded definition of `Papers.arxiv_2606_19681.explicitMidpointSourceStep`. -/
theorem explicitMidpointSourceStep_def (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    explicitMidpointSourceStep A D t₀ dt Q =
      midpointSourceStep (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) Q
        (Q + (dt / 2) • lyapunovSourceRHS (A t₀) (D t₀) Q) dt := rfl

/-- Zero-step evaluation of `Papers.arxiv_2606_19681.explicitMidpointSourceStep`. -/
@[simp, grind =]
theorem explicitMidpointSourceStep_zero (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    explicitMidpointSourceStep A D t₀ 0 Q = Q := by
  rw [explicitMidpointSourceStep_def, midpointSourceStep_zero]

/-- `Papers.arxiv_2606_19681.explicitMidpointSourceStep` preserves matrix symmetry whenever `Q`,
`D t₀`, and `D (t₀ + dt / 2)` are symmetric. -/
theorem isSymm_explicitMidpointSourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (hD₀ : (D t₀).IsSymm)
    (hD_mid : (D (t₀ + dt / 2)).IsSymm) :
    (explicitMidpointSourceStep A D t₀ dt Q).IsSymm := by
  refine isSymm_midpointSourceStep hD_mid hQ ?_ dt
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hQ.eq,
    (isSymm_lyapunovSourceRHS hD₀ hQ).eq]

/-- Two-stage explicit Heun (RK2 predictor-corrector) local source update for nonautonomous
`(A(t), D(t))`. -/
@[expose]
noncomputable def heunSourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let k₁ := lyapunovSourceRHS (A t₀) (D t₀) Q
  let k₂ := lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q + dt • k₁)
  Q + (dt / 2) • (k₁ + k₂)

/-- Unfolded definition of `Papers.arxiv_2606_19681.heunSourceStep`. -/
theorem heunSourceStep_def (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    heunSourceStep A D t₀ dt Q = Q + (dt / 2) • (lyapunovSourceRHS (A t₀) (D t₀) Q +
      lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt))
        (Q + dt • lyapunovSourceRHS (A t₀) (D t₀) Q)) := rfl

/-- Evaluation formula for `Papers.arxiv_2606_19681.heunSourceStep`. -/
@[simp, grind =]
theorem heunSourceStep_apply (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    heunSourceStep A D t₀ dt Q = Q + (dt / 2) • (lyapunovSourceRHS (A t₀) (D t₀) Q +
      lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt))
        (Q + dt • lyapunovSourceRHS (A t₀) (D t₀) Q)) := rfl

/-- Zero-step evaluation of `Papers.arxiv_2606_19681.heunSourceStep`. -/
theorem heunSourceStep_zero (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : heunSourceStep A D t₀ 0 Q = Q := by
  rw [heunSourceStep_def, zero_div, zero_smul, add_zero]

/-- `Papers.arxiv_2606_19681.heunSourceStep` preserves matrix symmetry whenever `Q`, `D t₀`, and
`D (t₀ + dt)` are symmetric. -/
theorem isSymm_heunSourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (hD₀ : (D t₀).IsSymm)
    (hD₁ : (D (t₀ + dt)).IsSymm) : (heunSourceStep A D t₀ dt Q).IsSymm := by
  let k₁ := lyapunovSourceRHS (A t₀) (D t₀) Q
  have hk₁ : k₁.IsSymm := isSymm_lyapunovSourceRHS hD₀ hQ
  have hpred : (Q + dt • k₁).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hQ.eq, hk₁.eq]
  have hk₂ : (lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q + dt • k₁)).IsSymm :=
    isSymm_lyapunovSourceRHS hD₁ hpred
  rw [heunSourceStep_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_add, hQ.eq, hk₁.eq, hk₂.eq]

/-- Classical 4-stage explicit RK4 local source update for nonautonomous `(A(t), D(t))`. -/
@[expose]
noncomputable def rk4SourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let k₁ := lyapunovSourceRHS (A t₀) (D t₀) Q
  let k₂ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₁)
  let k₃ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₂)
  let k₄ := lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q + dt • k₃)
  Q + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- Unfolded definition of `Papers.arxiv_2606_19681.rk4SourceStep`. -/
theorem rk4SourceStep_def (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    rk4SourceStep A D t₀ dt Q =
      let k₁ := lyapunovSourceRHS (A t₀) (D t₀) Q
      let k₂ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₁)
      let k₃ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₂)
      let k₄ := lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q + dt • k₃)
      Q + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := rfl

/-- Zero-step evaluation of `Papers.arxiv_2606_19681.rk4SourceStep`. -/
@[simp, grind =]
theorem rk4SourceStep_zero (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : rk4SourceStep A D t₀ 0 Q = Q := by
  rw [rk4SourceStep_def]; dsimp only; rw [zero_div, zero_smul, add_zero]

/-- `Papers.arxiv_2606_19681.rk4SourceStep` preserves matrix symmetry whenever `Q`, `D t₀`,
`D (t₀ + dt / 2)`, and `D (t₀ + dt)` are symmetric. -/
theorem isSymm_rk4SourceStep (A D : ℝ → Matrix (Fin d) (Fin d) ℝ) (t₀ dt : ℝ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsSymm) (hD₀ : (D t₀).IsSymm)
    (hD_mid : (D (t₀ + dt / 2)).IsSymm) (hD₁ : (D (t₀ + dt)).IsSymm) :
    (rk4SourceStep A D t₀ dt Q).IsSymm := by
  have hadd_smul : ∀ {X Y : Matrix (Fin d) (Fin d) ℝ} (c : ℝ),
      X.IsSymm → Y.IsSymm → (X + c • Y).IsSymm := fun c hX hY ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hX.eq, hY.eq]
  let k₁ := lyapunovSourceRHS (A t₀) (D t₀) Q
  have hk₁ : k₁.IsSymm := isSymm_lyapunovSourceRHS hD₀ hQ
  let k₂ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₁)
  have hk₂ : k₂.IsSymm := isSymm_lyapunovSourceRHS hD_mid (hadd_smul (dt / 2) hQ hk₁)
  let k₃ := lyapunovSourceRHS (A (t₀ + dt / 2)) (D (t₀ + dt / 2)) (Q + (dt / 2) • k₂)
  have hk₃ : k₃.IsSymm := isSymm_lyapunovSourceRHS hD_mid (hadd_smul (dt / 2) hQ hk₂)
  let k₄ := lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q + dt • k₃)
  have hk₄ : k₄.IsSymm := isSymm_lyapunovSourceRHS hD₁ (hadd_smul dt hQ hk₃)
  have hsum : (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_smul, hk₁.eq, hk₂.eq, hk₃.eq, hk₄.eq]
  rw [rk4SourceStep_def]
  exact hadd_smul (dt / 6) hQ hsum

end LocalSourceUpdates

/-! ### 2. Lipschitz Stability and Second-Order Heun Error Bounds -/

section LocalSourceErrorBounds

open scoped Matrix.Norms.Frobenius

variable {d : ℕ}

/-- In the Frobenius norm, `Papers.arxiv_2606_19681.lyapunovSourceRHS A D` is
`(2 * ‖A‖)`-Lipschitz. -/
theorem norm_lyapunovSourceRHS_sub_le (A D Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ) :
    ‖lyapunovSourceRHS A D Q₁ - lyapunovSourceRHS A D Q₂‖ ≤ (2 * ‖A‖) * ‖Q₁ - Q₂‖ := by
  rw [lyapunovSourceRHS_sub]
  calc
    ‖A * (Q₁ - Q₂) + (Q₁ - Q₂) * Aᵀ‖
        ≤ ‖A * (Q₁ - Q₂)‖ + ‖(Q₁ - Q₂) * Aᵀ‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖Q₁ - Q₂‖ + ‖Q₁ - Q₂‖ * ‖Aᵀ‖ :=
        add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = (2 * ‖A‖) * ‖Q₁ - Q₂‖ := by rw [Matrix.frobenius_norm_transpose A]; ring

/-- Bundled `LipschitzWith` witness for `Papers.arxiv_2606_19681.lyapunovSourceRHS A D` in the
Frobenius norm. -/
theorem lipschitzWith_lyapunovSourceRHS (A D : Matrix (Fin d) (Fin d) ℝ) :
    LipschitzWith ⟨2 * ‖A‖, mul_nonneg zero_le_two (norm_nonneg A)⟩
      (lyapunovSourceRHS A D) :=
  LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    rw [dist_eq_norm]; exact norm_lyapunovSourceRHS_sub_le A D Q₁ Q₂

/-- **Second-order (`O(dt³)`) local truncation error of `heunSourceStep`** along any `C³` solution
`Q` of the nonautonomous matrix Lyapunov ODE `Q'(t) = A(t) Q(t) + Q(t) A(t)ᵀ + D(t)` on
`[t₀, t₀ + dt]` (`0 < dt`). -/
theorem norm_heunSourceStep_local_error_le
    {A D Q : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ dt M_A M₂ M₃ : ℝ} (hdt : 0 < dt)
    (hQ : ContDiffOn ℝ 3 Q (Icc t₀ (t₀ + dt)))
    (hode : ∀ t ∈ Icc t₀ (t₀ + dt),
      HasDerivWithinAt Q (lyapunovSourceRHS (A t) (D t) (Q t)) (Icc t₀ (t₀ + dt)) t)
    (hA : ‖A (t₀ + dt)‖ ≤ M_A)
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + dt), ‖iteratedDerivWithin 2 Q (Icc t₀ (t₀ + dt)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + dt), ‖iteratedDerivWithin 3 Q (Icc t₀ (t₀ + dt)) t‖ ≤ M₃) :
    ‖heunSourceStep A D t₀ dt (Q t₀) - Q (t₀ + dt)‖ ≤ (M_A * M₂ + M₃) * dt ^ 3 := by
  let s : Set ℝ := Icc t₀ (t₀ + dt)
  have hlt : t₀ < t₀ + dt := lt_add_of_pos_right t₀ hdt
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hlt
  have ht₀_mem : t₀ ∈ s := ⟨le_rfl, by linarith⟩
  have ht₁_mem : t₀ + dt ∈ s := ⟨by linarith, le_rfl⟩
  have hdiff_sub : t₀ + dt - t₀ = dt := by ring
  have hQ₁_eq : ∀ t ∈ s, iteratedDerivWithin 1 Q s t = lyapunovSourceRHS (A t) (D t) (Q t) :=
    fun t ht ↦ by rw [iteratedDerivWithin_one]; exact (hode t ht).derivWithin (hs_uniq t ht)
  have hQ₁_0 : iteratedDerivWithin 1 Q s t₀ = lyapunovSourceRHS (A t₀) (D t₀) (Q t₀) :=
    hQ₁_eq t₀ ht₀_mem
  have hQ₁_1 : iteratedDerivWithin 1 Q s (t₀ + dt) =
      lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q (t₀ + dt)) := hQ₁_eq (t₀ + dt) ht₁_mem
  have htay1 : ‖Q (t₀ + dt) - (Q t₀ + dt • iteratedDerivWithin 1 Q s t₀)‖ ≤ M₂ * dt ^ 2 := by
    have hrem := taylor_mean_remainder_bound (f := Q) (n := 1)
      (hQ.of_le (by norm_num)) ht₁_mem hM₂
    have heval : taylorWithinEval Q 1 s t₀ (t₀ + dt) =
        Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]; simp [hdiff_sub]
    rw [heval, hdiff_sub, Nat.factorial_one, Nat.cast_one, div_one] at hrem; exact hrem
  have htay2 : ‖Q (t₀ + dt) - (Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ +
      (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀)‖ ≤ M₃ * dt ^ 3 / 2 := by
    have hrem := taylor_mean_remainder_bound (f := Q) (n := 2)
      (by exact_mod_cast hQ) ht₁_mem hM₃
    have heval : taylorWithinEval Q 2 s t₀ (t₀ + dt) =
        Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ +
          (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀ := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
        iteratedDerivWithin_zero, Nat.factorial_one, pow_one, one_mul, Nat.factorial_two,
        Nat.cast_ofNat, hdiff_sub]
      rw [div_eq_inv_mul]
    rw [heval, hdiff_sub, Nat.factorial_two, Nat.cast_ofNat] at hrem; exact hrem
  let Q₁ : ℝ → Matrix (Fin d) (Fin d) ℝ := derivWithin Q s
  have hQ₁_cd : ContDiffOn ℝ 2 Q₁ s := by
    rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs_uniq]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hm3 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hm
      have hfn : iteratedDerivWithin m Q₁ s = iteratedDerivWithin (m + 1) Q s :=
        (iteratedDerivWithin_succ' (f := Q) (s := s) (n := m)).symm
      rw [hfn]; exact hQ.continuousOn_iteratedDerivWithin hm3 hs_uniq
    · have hm3 : ((m + 1 : ℕ) : WithTop ℕ∞) < 3 := by exact_mod_cast Nat.succ_lt_succ hm
      have hfn : iteratedDerivWithin m Q₁ s = iteratedDerivWithin (m + 1) Q s :=
        (iteratedDerivWithin_succ' (f := Q) (s := s) (n := m)).symm
      rw [hfn]; exact hQ.differentiableOn_iteratedDerivWithin hm3 hs_uniq
  have hQ₁_der1 : iteratedDerivWithin 1 Q₁ s t₀ = iteratedDerivWithin 2 Q s t₀ :=
    congrFun (iteratedDerivWithin_succ' (f := Q) (s := s) (n := 1)).symm t₀
  have hQ₁_der2 : ∀ y : ℝ, iteratedDerivWithin 2 Q₁ s y = iteratedDerivWithin 3 Q s y := fun y ↦
    congrFun (iteratedDerivWithin_succ' (f := Q) (s := s) (n := 2)).symm y
  have hQ₁_tay : ‖Q₁ (t₀ + dt) - (Q₁ t₀ + dt • iteratedDerivWithin 1 Q₁ s t₀)‖ ≤ M₃ * dt ^ 2 := by
    have hrem := taylor_mean_remainder_bound (f := Q₁) (n := 1)
      (by exact_mod_cast hQ₁_cd) ht₁_mem fun y hy ↦ by
        change ‖iteratedDerivWithin 2 Q₁ s y‖ ≤ M₃; rw [hQ₁_der2 y]; exact hM₃ y hy
    have heval : taylorWithinEval Q₁ 1 s t₀ (t₀ + dt) =
        Q₁ t₀ + dt • iteratedDerivWithin 1 Q₁ s t₀ := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]; simp [hdiff_sub]
    rw [heval, hdiff_sub, Nat.factorial_one, Nat.cast_one, div_one] at hrem; exact hrem
  have hpred_err : ‖Q t₀ + dt • lyapunovSourceRHS (A t₀) (D t₀) (Q t₀) - Q (t₀ + dt)‖ ≤
      M₂ * dt ^ 2 := by rw [← hQ₁_0, norm_sub_rev]; exact htay1
  have hk2_err : ‖lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt))
        (Q t₀ + dt • lyapunovSourceRHS (A t₀) (D t₀) (Q t₀)) -
      lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q (t₀ + dt))‖ ≤
      2 * M_A * (M₂ * dt ^ 2) := by
    refine (norm_lyapunovSourceRHS_sub_le (A (t₀ + dt)) (D (t₀ + dt)) _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA zero_le_two) hpred_err
      (norm_nonneg _) (mul_nonneg zero_le_two ((norm_nonneg _).trans hA))
  have htrap_err : ‖Q t₀ + (dt / 2) • (Q₁ t₀ + Q₁ (t₀ + dt)) - Q (t₀ + dt)‖ ≤ M₃ * dt ^ 3 := by
    have hsplit : Q t₀ + (dt / 2) • (Q₁ t₀ + Q₁ (t₀ + dt)) - Q (t₀ + dt) =
        (dt / 2) • (Q₁ (t₀ + dt) - (Q₁ t₀ + dt • iteratedDerivWithin 1 Q₁ s t₀)) -
          (Q (t₀ + dt) - (Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ +
            (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀)) := by
      rw [hQ₁_der1, iteratedDerivWithin_one]
      change Q t₀ + (dt / 2) • (Q₁ t₀ + Q₁ (t₀ + dt)) - Q (t₀ + dt) =
        (dt / 2) • (Q₁ (t₀ + dt) - (Q₁ t₀ + dt • iteratedDerivWithin 2 Q s t₀)) -
          (Q (t₀ + dt) - (Q t₀ + dt • Q₁ t₀ + (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀))
      module
    rw [hsplit]
    calc
      ‖(dt / 2) • (Q₁ (t₀ + dt) - (Q₁ t₀ + dt • iteratedDerivWithin 1 Q₁ s t₀)) -
          (Q (t₀ + dt) - (Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ +
            (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀))‖
          ≤ ‖(dt / 2) • (Q₁ (t₀ + dt) - (Q₁ t₀ + dt • iteratedDerivWithin 1 Q₁ s t₀))‖ +
            ‖Q (t₀ + dt) - (Q t₀ + dt • iteratedDerivWithin 1 Q s t₀ +
              (dt ^ 2 / 2) • iteratedDerivWithin 2 Q s t₀)‖ := norm_sub_le _ _
      _ ≤ (dt / 2) * (M₃ * dt ^ 2) + M₃ * dt ^ 3 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt)]
          exact add_le_add (mul_le_mul_of_nonneg_left hQ₁_tay (half_pos hdt).le) htay2
      _ = M₃ * dt ^ 3 := by ring
  have hfinal_split : heunSourceStep A D t₀ dt (Q t₀) - Q (t₀ + dt) =
      (dt / 2) • (lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt))
          (Q t₀ + dt • lyapunovSourceRHS (A t₀) (D t₀) (Q t₀)) -
        lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q (t₀ + dt))) +
      (Q t₀ + (dt / 2) • (Q₁ t₀ + Q₁ (t₀ + dt)) - Q (t₀ + dt)) := by
    have hq0 : Q₁ t₀ = lyapunovSourceRHS (A t₀) (D t₀) (Q t₀) := by
      rw [← hQ₁_0, iteratedDerivWithin_one]; rfl
    have hq1 : Q₁ (t₀ + dt) = lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q (t₀ + dt)) := by
      rw [← hQ₁_1, iteratedDerivWithin_one]; rfl
    rw [heunSourceStep_apply, hq0, hq1, smul_sub, smul_add, smul_add]; abel
  rw [hfinal_split]
  calc
    ‖(dt / 2) • (lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt))
          (Q t₀ + dt • lyapunovSourceRHS (A t₀) (D t₀) (Q t₀)) -
        lyapunovSourceRHS (A (t₀ + dt)) (D (t₀ + dt)) (Q (t₀ + dt))) +
      (Q t₀ + (dt / 2) • (Q₁ t₀ + Q₁ (t₀ + dt)) - Q (t₀ + dt))‖
        ≤ (dt / 2) * (2 * M_A * (M₂ * dt ^ 2)) + M₃ * dt ^ 3 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ htrap_err)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt)]
          exact mul_le_mul_of_nonneg_left hk2_err (half_pos hdt).le
    _ = (M_A * M₂ + M₃) * dt ^ 3 := by ring

/-- Step Lipschitz stability of nonautonomous `heunSourceStep A D t` in the Frobenius norm when
`‖A t‖ ≤ M_A` and `‖A (t + h)‖ ≤ M_A` (`0 ≤ M_A`, `0 ≤ h ≤ dt₀`). -/
theorem norm_heunSourceStep_sub_le {A D : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {t dt₀ h M_A : ℝ} (hh : 0 ≤ h) (hh_le : h ≤ dt₀) (hM_A : 0 ≤ M_A)
    (hA₀ : ‖A t‖ ≤ M_A) (hA₁ : ‖A (t + h)‖ ≤ M_A) (u v : Matrix (Fin d) (Fin d) ℝ) :
    ‖heunSourceStep A D t h u - heunSourceStep A D t h v‖ ≤
      (1 + h * (2 * M_A + dt₀ * (2 * M_A) ^ 2 / 2)) * ‖u - v‖ := by
  set L : ℝ := 2 * M_A
  have hL : 0 ≤ L := mul_nonneg zero_le_two hM_A
  have hk1 : ‖lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v‖ ≤ L * ‖u - v‖ :=
    (norm_lyapunovSourceRHS_sub_le (A t) (D t) u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ zero_le_two) (norm_nonneg _))
  have hpred : ‖(u + h • lyapunovSourceRHS (A t) (D t) u) -
        (v + h • lyapunovSourceRHS (A t) (D t) v)‖ ≤ (1 + h * L) * ‖u - v‖ := by
    have hsplit : (u + h • lyapunovSourceRHS (A t) (D t) u) -
          (v + h • lyapunovSourceRHS (A t) (D t) v) =
        (u - v) + h • (lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v) := by
      rw [smul_sub]; abel
    have hnorm := hsplit ▸ norm_add_le (u - v)
      (h • (lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh] at hnorm
    linarith [mul_le_mul_of_nonneg_left hk1 hh]
  have hk2 : ‖lyapunovSourceRHS (A (t + h)) (D (t + h))
          (u + h • lyapunovSourceRHS (A t) (D t) u) -
        lyapunovSourceRHS (A (t + h)) (D (t + h))
          (v + h • lyapunovSourceRHS (A t) (D t) v)‖ ≤ L * ((1 + h * L) * ‖u - v‖) :=
    (norm_lyapunovSourceRHS_sub_le (A (t + h)) (D (t + h)) _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hA₁ zero_le_two) hpred (norm_nonneg _) hL)
  have hsplit : heunSourceStep A D t h u - heunSourceStep A D t h v =
      (u - v) + (h / 2) •
        ((lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v) +
          (lyapunovSourceRHS (A (t + h)) (D (t + h))
              (u + h • lyapunovSourceRHS (A t) (D t) u) -
            lyapunovSourceRHS (A (t + h)) (D (t + h))
              (v + h • lyapunovSourceRHS (A t) (D t) v))) := by
    rw [heunSourceStep_apply, heunSourceStep_apply]; module
  have hnorm := hsplit ▸ norm_add_le (u - v) _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh zero_le_two)] at hnorm
  have hsum : ‖(lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v) +
        (lyapunovSourceRHS (A (t + h)) (D (t + h))
            (u + h • lyapunovSourceRHS (A t) (D t) u) -
          lyapunovSourceRHS (A (t + h)) (D (t + h))
            (v + h • lyapunovSourceRHS (A t) (D t) v))‖ ≤ (2 * L + h * L ^ 2) * ‖u - v‖ :=
    (norm_add_le _ _).trans (by
      linarith [show L * ‖u - v‖ + L * ((1 + h * L) * ‖u - v‖) =
        (2 * L + h * L ^ 2) * ‖u - v‖ by ring])
  have hstep : (h / 2) * ((2 * L + h * L ^ 2) * ‖u - v‖) ≤
      (h * (L + dt₀ * L ^ 2 / 2)) * ‖u - v‖ := by
    have h1 : h * L ^ 2 / 2 ≤ dt₀ * L ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh_le (sq_nonneg L)) zero_le_two
    rw [← mul_assoc, show (h / 2) * (2 * L + h * L ^ 2) = h * (L + h * L ^ 2 / 2) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) (norm_nonneg _)
  have hmul : (h / 2) * ‖(lyapunovSourceRHS (A t) (D t) u - lyapunovSourceRHS (A t) (D t) v) +
        (lyapunovSourceRHS (A (t + h)) (D (t + h))
            (u + h • lyapunovSourceRHS (A t) (D t) u) -
          lyapunovSourceRHS (A (t + h)) (D (t + h))
            (v + h • lyapunovSourceRHS (A t) (D t) v))‖ ≤
      (h * (L + dt₀ * L ^ 2 / 2)) * ‖u - v‖ :=
    (mul_le_mul_of_nonneg_left hsum (div_nonneg hh zero_le_two)).trans hstep
  linarith

/-- Sharp Lipschitz increment bound for autonomous `heunSourceStep` on `(0, dt₀]` in the
Frobenius norm, with constant `2 * ‖A‖ + dt₀ * (2 * ‖A‖) ^ 2 / 2`. -/
theorem hasLipschitzIncrement_heunSourceStep_const (A D : Matrix (Fin d) (Fin d) ℝ) (dt₀ : ℝ) :
    HasLipschitzIncrement
      (fun dt Q ↦ heunSourceStep (fun _ ↦ A) (fun _ ↦ D) 0 dt Q)
      dt₀ (2 * ‖A‖ + dt₀ * (2 * ‖A‖) ^ 2 / 2) := by
  rw [hasLipschitzIncrement_iff]
  intro h hh u v
  have hh_pos : 0 < h := hh.1
  rw [oneStepIncrement_of_ne_zero _ hh_pos.ne', oneStepIncrement_of_ne_zero _ hh_pos.ne',
    heunSourceStep_apply, heunSourceStep_apply]
  have hinc : ∀ Q : Matrix (Fin d) (Fin d) ℝ,
      h⁻¹ • (Q + (h / 2) • (lyapunovSourceRHS A D Q +
          lyapunovSourceRHS A D (Q + h • lyapunovSourceRHS A D Q)) - Q) =
        (1 / 2 : ℝ) • (lyapunovSourceRHS A D Q +
          lyapunovSourceRHS A D (Q + h • lyapunovSourceRHS A D Q)) := fun Q ↦ by
    rw [add_sub_cancel_left, smul_smul, show h⁻¹ * (h / 2) = 1 / 2 by field_simp]
  rw [hinc u, hinc v, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  set L : ℝ := 2 * ‖A‖
  have hL : 0 ≤ L := mul_nonneg zero_le_two (norm_nonneg A)
  have h1 := norm_lyapunovSourceRHS_sub_le A D u v
  have hpred : ‖(u + h • lyapunovSourceRHS A D u) - (v + h • lyapunovSourceRHS A D v)‖ ≤
      (1 + h * L) * ‖u - v‖ := by
    have hsplit : (u + h • lyapunovSourceRHS A D u) - (v + h • lyapunovSourceRHS A D v) =
        (u - v) + h • (lyapunovSourceRHS A D u - lyapunovSourceRHS A D v) := by
      rw [smul_sub]; abel
    have hnorm := hsplit ▸ norm_add_le (u - v)
      (h • (lyapunovSourceRHS A D u - lyapunovSourceRHS A D v))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos] at hnorm
    linarith [mul_le_mul_of_nonneg_left h1 hh_pos.le]
  have h2 : ‖lyapunovSourceRHS A D (u + h • lyapunovSourceRHS A D u) -
        lyapunovSourceRHS A D (v + h • lyapunovSourceRHS A D v)‖ ≤ L * ((1 + h * L) * ‖u - v‖) :=
    (norm_lyapunovSourceRHS_sub_le A D _ _).trans (mul_le_mul_of_nonneg_left hpred hL)
  have hdiff : ‖(lyapunovSourceRHS A D u +
          lyapunovSourceRHS A D (u + h • lyapunovSourceRHS A D u)) -
        (lyapunovSourceRHS A D v + lyapunovSourceRHS A D (v + h • lyapunovSourceRHS A D v))‖ ≤
      (2 * L + h * L ^ 2) * ‖u - v‖ := by
    have hsplit : (lyapunovSourceRHS A D u +
          lyapunovSourceRHS A D (u + h • lyapunovSourceRHS A D u)) -
        (lyapunovSourceRHS A D v + lyapunovSourceRHS A D (v + h • lyapunovSourceRHS A D v)) =
        (lyapunovSourceRHS A D u - lyapunovSourceRHS A D v) +
          (lyapunovSourceRHS A D (u + h • lyapunovSourceRHS A D u) -
            lyapunovSourceRHS A D (v + h • lyapunovSourceRHS A D v)) := by abel
    have hnorm := hsplit ▸ norm_add_le _ _
    linarith [show L * ‖u - v‖ + L * ((1 + h * L) * ‖u - v‖) =
      (2 * L + h * L ^ 2) * ‖u - v‖ by ring]
  have hle : (1 / 2 : ℝ) * (2 * L + h * L ^ 2) ≤ L + dt₀ * L ^ 2 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ L ^ 2 / 2 by positivity)]
  calc
    (1 / 2 : ℝ) * ‖(lyapunovSourceRHS A D u +
          lyapunovSourceRHS A D (u + h • lyapunovSourceRHS A D u)) -
        (lyapunovSourceRHS A D v + lyapunovSourceRHS A D (v + h • lyapunovSourceRHS A D v))‖
        ≤ (1 / 2 : ℝ) * ((2 * L + h * L ^ 2) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = ((1 / 2 : ℝ) * (2 * L + h * L ^ 2)) * ‖u - v‖ := by ring
    _ ≤ (L + dt₀ * L ^ 2 / 2) * ‖u - v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Nonautonomous Heun RK2 rollout trajectory advancing `Q_init` from `t₀` with step size `dt`
over `k` time steps. -/
@[expose]
noncomputable def heunSourceRollout (A D : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t₀ dt : ℝ) (Q_init : Matrix (Fin d) (Fin d) ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => Q_init
  | k + 1 => heunSourceStep A D (t₀ + (k : ℝ) * dt) dt (heunSourceRollout A D t₀ dt Q_init k)

/-- Base step `k = 0` of `Papers.arxiv_2606_19681.heunSourceRollout`. -/
@[simp, grind =]
theorem heunSourceRollout_zero (A D : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t₀ dt : ℝ) (Q_init : Matrix (Fin d) (Fin d) ℝ) :
    heunSourceRollout A D t₀ dt Q_init 0 = Q_init := rfl

/-- Recursive step `k + 1` of `Papers.arxiv_2606_19681.heunSourceRollout`. -/
@[simp, grind =]
theorem heunSourceRollout_succ (A D : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t₀ dt : ℝ) (Q_init : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    heunSourceRollout A D t₀ dt Q_init (k + 1) =
      heunSourceStep A D (t₀ + (k : ℝ) * dt) dt (heunSourceRollout A D t₀ dt Q_init k) := rfl

/-- For constant `(A, D)`, `heunSourceRollout` reduces to `Function.iterate`. -/
theorem heunSourceRollout_const_eq_iterate (A D : Matrix (Fin d) (Fin d) ℝ)
    (t₀ dt : ℝ) (Q_init : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    heunSourceRollout (fun _ ↦ A) (fun _ ↦ D) t₀ dt Q_init k =
      (fun Q ↦ heunSourceStep (fun _ ↦ A) (fun _ ↦ D) 0 dt Q)^[k] Q_init := by
  induction k with
  | zero => rfl
  | succ m ih => rw [heunSourceRollout_succ, Function.iterate_succ_apply', ih]; rfl

/-- `Papers.arxiv_2606_19681.heunSourceRollout` preserves matrix symmetry whenever `Q_init` and
all `D t` are symmetric. -/
theorem isSymm_heunSourceRollout (A D : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t₀ dt : ℝ) {Q_init : Matrix (Fin d) (Fin d) ℝ} (hQ : Q_init.IsSymm)
    (hD : ∀ t : ℝ, (D t).IsSymm) (k : ℕ) :
    (heunSourceRollout A D t₀ dt Q_init k).IsSymm := by
  induction k with
  | zero => exact hQ
  | succ m ih => exact isSymm_heunSourceStep A D _ dt ih (hD _) (hD _)

private lemma heun_geom_sum_mul_le_gronwallEnvelope {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ ((n : ℝ) * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * ((n : ℝ) * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * ((n : ℝ) * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

/-- **Second-order (`O(dt²)`) global convergence of nonautonomous `heunSourceRollout`** along any
`C³` solution `Q` of `Q'(t) = lyapunovSourceRHS (A t) (D t) (Q t)` on `[t₀, t₀ + T]`
(`dt ∈ (0, dt₀]`, `(n : ℝ) * dt ≤ T`). -/
theorem norm_heunSourceRollout_sub_le
    {A D Q : ℝ → Matrix (Fin d) (Fin d) ℝ} {t₀ dt₀ T M_A M₂ M₃ dt : ℝ} {n : ℕ}
    (Q_init : Matrix (Fin d) (Fin d) ℝ)
    (hdt : dt ∈ Ioc 0 dt₀) (hnT : (n : ℝ) * dt ≤ T) (hM_A : 0 ≤ M_A)
    (hQ : ContDiffOn ℝ 3 Q (Icc t₀ (t₀ + T)))
    (hode : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivWithinAt Q (lyapunovSourceRHS (A t) (D t) (Q t)) (Icc t₀ (t₀ + T)) t)
    (hA : ∀ t ∈ Icc t₀ (t₀ + T), ‖A t‖ ≤ M_A)
    (hM₂ : ∀ t ∈ Icc t₀ (t₀ + T), ‖iteratedDerivWithin 2 Q (Icc t₀ (t₀ + T)) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Icc t₀ (t₀ + T), ‖iteratedDerivWithin 3 Q (Icc t₀ (t₀ + T)) t‖ ≤ M₃) :
    let Λ : ℝ := 2 * M_A + dt₀ * (2 * M_A) ^ 2 / 2
    ‖heunSourceRollout A D t₀ dt Q_init n - Q (t₀ + (n : ℝ) * dt)‖ ≤
      Real.exp (Λ * ((n : ℝ) * dt)) * ‖Q_init - Q t₀‖ +
        (M_A * M₂ + M₃) * dt ^ 2 * gronwallEnvelope Λ ((n : ℝ) * dt) := by
  intro Λ
  have hdt_nn : 0 ≤ dt := hdt.1.le
  have hdt₀_nn : 0 ≤ dt₀ := hdt_nn.trans hdt.2
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hdt_nn).trans hnT
  have h0T : t₀ ∈ Icc t₀ (t₀ + T) := ⟨le_rfl, by linarith⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t₀ h0T)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ t₀ h0T)
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have h1dtΛ : 0 ≤ 1 + dt * Λ := add_nonneg zero_le_one (mul_nonneg hdt_nn hΛ_nn)
  have hC_nn : 0 ≤ M_A * M₂ + M₃ := by positivity
  have hgeom : ∀ k ≤ n,
      ‖heunSourceRollout A D t₀ dt Q_init k - Q (t₀ + (k : ℝ) * dt)‖ ≤
        (1 + dt * Λ) ^ k * ‖Q_init - Q t₀‖ +
          (M_A * M₂ + M₃) * dt ^ 3 * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have ihm := ih (Nat.le_of_succ_le hk)
      have hm1_le : ((m + 1 : ℕ) : ℝ) * dt ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdt.1.le).trans hnT
      have hsub : Icc (t₀ + (m : ℝ) * dt) (t₀ + (m : ℝ) * dt + dt) ⊆ Icc t₀ (t₀ + T) := fun t ht ↦
        ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hdt.1.le)).trans ht.1, by
          linarith [ht.2, show (m : ℝ) * dt + dt = ((m + 1 : ℕ) : ℝ) * dt by push_cast; ring]⟩
      have ht_m : t₀ + (m : ℝ) * dt ∈ Icc t₀ (t₀ + T) := hsub ⟨le_rfl, by linarith [hdt.1]⟩
      have ht_m1 : t₀ + (m : ℝ) * dt + dt ∈ Icc t₀ (t₀ + T) := hsub ⟨by linarith [hdt.1], le_rfl⟩
      have hstab := norm_heunSourceStep_sub_le (A := A) (D := D) (t := t₀ + (m : ℝ) * dt)
        hdt.1.le hdt.2 hM_A (hA _ ht_m) (hA _ ht_m1)
        (heunSourceRollout A D t₀ dt Q_init m) (Q (t₀ + (m : ℝ) * dt))
      have hloc_step : ‖heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (Q (t₀ + (m : ℝ) * dt)) -
            Q (t₀ + (m : ℝ) * dt + dt)‖ ≤ (M_A * M₂ + M₃) * dt ^ 3 := by
        have huniq_big : UniqueDiffOn ℝ (Icc t₀ (t₀ + T)) :=
          uniqueDiffOn_Icc (lt_add_of_pos_right t₀
            (lt_of_lt_of_le (mul_pos (by exact_mod_cast Nat.succ_pos m) hdt.1) hm1_le))
        have huniq_sm : UniqueDiffOn ℝ (Icc (t₀ + (m : ℝ) * dt) (t₀ + (m : ℝ) * dt + dt)) :=
          uniqueDiffOn_Icc (lt_add_of_pos_right _ hdt.1)
        refine norm_heunSourceStep_local_error_le hdt.1 (hQ.mono hsub)
          (fun t ht ↦ (hode t (hsub ht)).mono hsub) (hA _ ht_m1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_subset hsub huniq_sm huniq_big (hQ.of_le (by norm_num)) ht,
            ← iteratedDerivWithin_eq_iteratedFDerivWithin]
          exact hM₂ t (hsub ht)
        · rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
            iteratedFDerivWithin_subset hsub huniq_sm huniq_big hQ ht,
            ← iteratedDerivWithin_eq_iteratedFDerivWithin]
          exact hM₃ t (hsub ht)
      have hsplit : heunSourceRollout A D t₀ dt Q_init (m + 1) -
            Q (t₀ + ((m + 1 : ℕ) : ℝ) * dt) =
          (heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (heunSourceRollout A D t₀ dt Q_init m) -
            heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (Q (t₀ + (m : ℝ) * dt))) +
          (heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (Q (t₀ + (m : ℝ) * dt)) -
            Q (t₀ + (m : ℝ) * dt + dt)) := by
        rw [heunSourceRollout_succ, show t₀ + ((m + 1 : ℕ) : ℝ) * dt =
          t₀ + (m : ℝ) * dt + dt by push_cast; ring]; abel
      calc
        ‖heunSourceRollout A D t₀ dt Q_init (m + 1) - Q (t₀ + ((m + 1 : ℕ) : ℝ) * dt)‖
            ≤ ‖heunSourceStep A D (t₀ + (m : ℝ) * dt) dt
                  (heunSourceRollout A D t₀ dt Q_init m) -
                heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (Q (t₀ + (m : ℝ) * dt))‖ +
              ‖heunSourceStep A D (t₀ + (m : ℝ) * dt) dt (Q (t₀ + (m : ℝ) * dt)) -
                Q (t₀ + (m : ℝ) * dt + dt)‖ := hsplit ▸ norm_add_le _ _
        _ ≤ (1 + dt * Λ) * ‖heunSourceRollout A D t₀ dt Q_init m -
                Q (t₀ + (m : ℝ) * dt)‖ + (M_A * M₂ + M₃) * dt ^ 3 := add_le_add hstab hloc_step
        _ ≤ (1 + dt * Λ) * ((1 + dt * Λ) ^ m * ‖Q_init - Q t₀‖ +
                (M_A * M₂ + M₃) * dt ^ 3 * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j) +
              (M_A * M₂ + M₃) * dt ^ 3 := add_le_add (mul_le_mul_of_nonneg_left ihm h1dtΛ) le_rfl
        _ = (1 + dt * Λ) ^ (m + 1) * ‖Q_init - Q t₀‖ +
              (M_A * M₂ + M₃) * dt ^ 3 * ∑ j ∈ Finset.range (m + 1), (1 + dt * Λ) ^ j := by
            rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  have hpow : (1 + dt * Λ) ^ n ≤ Real.exp (Λ * ((n : ℝ) * dt)) := calc
    (1 + dt * Λ) ^ n ≤ (Real.exp (dt * Λ)) ^ n :=
      pow_le_pow_left₀ h1dtΛ (by linarith [Real.add_one_le_exp (dt * Λ)]) n
    _ = Real.exp (Λ * ((n : ℝ) * dt)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    ‖heunSourceRollout A D t₀ dt Q_init n - Q (t₀ + (n : ℝ) * dt)‖
        ≤ (1 + dt * Λ) ^ n * ‖Q_init - Q t₀‖ +
            (M_A * M₂ + M₃) * dt ^ 2 * (dt * ∑ j ∈ Finset.range n, (1 + dt * Λ) ^ j) :=
          (hgeom n le_rfl).trans_eq (by rw [show dt ^ 3 = dt ^ 2 * dt by ring]; ring)
    _ ≤ Real.exp (Λ * ((n : ℝ) * dt)) * ‖Q_init - Q t₀‖ +
          (M_A * M₂ + M₃) * dt ^ 2 * gronwallEnvelope Λ ((n : ℝ) * dt) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (heun_geom_sum_mul_le_gronwallEnvelope hdt.1.le hΛ_nn n)
            (mul_nonneg hC_nn (sq_nonneg dt)))

end LocalSourceErrorBounds

/-! ### 3. Spectral Positive-Semidefinite Clipping -/

section SpectralClipping

variable {d : ℕ}

/-- Spectral positive-semidefinite clipping safeguard: symmetrizes `Q` via
`Papers.arxiv_2606_19681.symPart` and projects negative eigenvalues to zero using
`Matrix.IsHermitian.posSemidefPart`. -/
@[expose]
noncomputable def clipPSD (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (isHermitian_symPart Q).posSemidefPart

/-- Unfolded definition of `Papers.arxiv_2606_19681.clipPSD`. -/
theorem clipPSD_def (Q : Matrix (Fin d) (Fin d) ℝ) :
    clipPSD Q = (isHermitian_symPart Q).posSemidefPart := rfl

/-- `Papers.arxiv_2606_19681.clipPSD Q` is always positive semidefinite. -/
theorem posSemidef_clipPSD (Q : Matrix (Fin d) (Fin d) ℝ) : (clipPSD Q).PosSemidef :=
  (isHermitian_symPart Q).posSemidef_posSemidefPart

/-- `Papers.arxiv_2606_19681.clipPSD Q` is always Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_clipPSD (Q : Matrix (Fin d) (Fin d) ℝ) : (clipPSD Q).IsHermitian :=
  (posSemidef_clipPSD Q).isHermitian

/-- `Papers.arxiv_2606_19681.clipPSD Q` is always symmetric (`IsSymm`). -/
theorem isSymm_clipPSD (Q : Matrix (Fin d) (Fin d) ℝ) : (clipPSD Q).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_clipPSD Q)

/-- Sorted eigenvalues of `Papers.arxiv_2606_19681.clipPSD Q` equal `max λ_k(symPart Q) 0`. -/
theorem eigenvalues₀_clipPSD (Q : Matrix (Fin d) (Fin d) ℝ) (k : Fin (Fintype.card (Fin d))) :
    (isHermitian_clipPSD Q).eigenvalues₀ k = max ((isHermitian_symPart Q).eigenvalues₀ k) 0 :=
  (isHermitian_symPart Q).eigenvalues₀_posSemidefPart k

private lemma clipPSD_eq_posSemidefPart_of_isSymm {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) : clipPSD Q = (Matrix.isHermitian_iff_isSymm.mpr hQ).posSemidefPart := by
  rw [clipPSD_def, (isHermitian_symPart Q).posSemidefPart_eq_posPart, symPart_eq_self_of_isSymm hQ,
    ← (Matrix.isHermitian_iff_isSymm.mpr hQ).posSemidefPart_eq_posPart]

/-- Every positive semidefinite matrix is fixed by `Papers.arxiv_2606_19681.clipPSD`. -/
theorem clipPSD_eq_self_of_posSemidef {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    clipPSD Q = Q := by
  rw [clipPSD_eq_posSemidefPart_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)]
  exact Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hQ

section FrobeniusProjection

open scoped Matrix.Norms.Frobenius

/-- **Frobenius optimality of spectral clipping**: for any symmetric matrix `Q` (`Q.IsSymm`),
`clipPSD Q` is the nearest positive semidefinite matrix to `Q` in the Frobenius norm. -/
theorem frobenius_norm_sub_clipPSD_le {Q B : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsSymm) (hB : B.PosSemidef) : ‖Q - clipPSD Q‖ ≤ ‖Q - B‖ := by
  rw [clipPSD_eq_posSemidefPart_of_isSymm hQ]
  exact (Matrix.isHermitian_iff_isSymm.mpr hQ).frobenius_norm_sub_posSemidefPart_le hB

/-- **Best PSD approximation in symmetric-vectorization coordinates**: in the isometric
`Matrix.svecEquiv` representation on `EuclideanSpace ℝ (TauCeti.upperTriangle d)`, `clipPSD Q`
minimizes the Euclidean distance to `Q` over all positive semidefinite symmetric matrices `B`. -/
theorem norm_svec_sub_clipPSD_le
    (Q B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (hB : (B : Matrix (Fin d) (Fin d) ℝ).PosSemidef) :
    ‖Matrix.svecEquiv Q - Matrix.svecEquiv
        ⟨clipPSD (Q : Matrix (Fin d) (Fin d) ℝ),
          Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_clipPSD _)⟩‖ ≤
      ‖Matrix.svecEquiv Q - Matrix.svecEquiv B‖ := by
  let Q_clip : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨clipPSD (Q : Matrix (Fin d) (Fin d) ℝ),
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_clipPSD _)⟩
  change ‖Matrix.svecEquiv Q - Matrix.svecEquiv Q_clip‖ ≤
    ‖Matrix.svecEquiv Q - Matrix.svecEquiv B‖
  rw [Matrix.svecEquiv_def, Matrix.svecEquiv_def, Matrix.svecEquiv_def,
    ← map_sub, ← map_sub, ← Matrix.svecEquiv_def, ← Matrix.svecEquiv_def,
    Matrix.norm_svec, Matrix.norm_svec]
  change ‖(Q : Matrix (Fin d) (Fin d) ℝ) - (Q_clip : Matrix (Fin d) (Fin d) ℝ)‖ ≤
    ‖(Q : Matrix (Fin d) (Fin d) ℝ) - (B : Matrix (Fin d) (Fin d) ℝ)‖
  exact frobenius_norm_sub_clipPSD_le
    (Matrix.isHermitian_iff_isSymm.mp (selfAdjoint.isHermitian_coe Q)) hB

end FrobeniusProjection

end SpectralClipping

end Papers.arxiv_2606_19681
