module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.BarthScaling
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.ENOSignPreserving
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rusanov Entropy Diffusion and Sign-Preserving Reconstructions

Formalization of Section 4.2 (`cas-sc-main.tex:666-694`) of Singh, Kumar, Bhoriya, and Balsara
(`arXiv:2602.20757v2`) under standard Lean axioms:

1. Arithmetic interface averages `avgState` and preservation of strict positivity
   `isPositiveState_avgState` via quadratic convexity of kinetic energy per unit density.
2. Maximum wave speeds `maxWaveSpeedX`/`maxWaveSpeedY`, diagonal dissipation matrices
   `diagLambdaX`/`diagLambdaY`, and Rusanov diffusion matrices `rusanovDiffX`/`rusanovDiffY`
   (`\eqref{diffusiontype}`), together with Barth's identity `rusanovDiffX_eq_smul` /
   `rusanovDiffY_eq_smul`, symmetry, positive semidefiniteness, and positive definiteness.
3. Scaled entropy-variable projections `scaledEntropyVarX`/`scaledEntropyVarY` and transpose
   inverses `invTransposeScaledX`/`invTransposeScaledY`.
4. Sign-preserving MinMod (`k = 2`) and ENO (`k = 1, 3, 4`) scaled entropy-variable interface
   reconstructions `reconScaledJumpX`/`reconEntropyJumpX` (and `Y`), constant-state vanishing,
   order-1 reduction (`reconEntropyJumpX_one`), and the entropy-dissipation inequality
   $\Delta \mathbf{V}_{i+1/2}^\top \mathbf{D}_{d, i+1/2} [\![\hat{\mathbf{V}}]\!]^k \ge 0$
   (`rusanov_recon_dot_nonneg_X`, `rusanov_recon_dot_nonneg_Y`).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 4.2 (`cas-sc-main.tex:656-694`), Eqs. `\eqref{es_numflux}`, `\eqref{diffusiontype}`,
  `\eqref{eq:entropy_stable_flux_x}`, `\eqref{eq:entropy_stable_flux_y}`.
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix
open NumericalAnalysis.FiniteVolume

section InterfaceAverages

/-- Arithmetic average interface state $\bar{\mathbf{U}}_{i+1/2} = \frac{1}{2}(\mathbf{U}_L +
\mathbf{U}_R)$. -/
noncomputable def avgState (UL UR : Fin 10 → ℝ) : Fin 10 → ℝ := (1 / 2 : ℝ) • (UL + UR)

/-- Definitional characterization of `avgState`. -/
theorem avgState_def (UL UR : Fin 10 → ℝ) :
    avgState UL UR = (1 / 2 : ℝ) • (UL + UR) := by rfl

/-- Componentwise characterization of `avgState`. -/
@[simp] theorem avgState_apply (UL UR : Fin 10 → ℝ) (i : Fin 10) :
    avgState UL UR i = (UL i + UR i) / 2 := by
  rw [avgState_def]; simp [Pi.smul_apply, Pi.add_apply]; ring

/-- Idempotence of `avgState` on equal states. -/
theorem avgState_self (U : Fin 10 → ℝ) : avgState U U = U := by
  ext i; simp only [avgState_apply]; ring

private lemma sq_div_convex {mL mR ρL ρR : ℝ} (hL : 0 < ρL) (hR : 0 < ρR) :
    ((mL + mR) / 2) ^ 2 / ((ρL + ρR) / 2) ≤ (mL ^ 2 / ρL + mR ^ 2 / ρR) / 2 := by
  have hden : 0 < ρL + ρR := add_pos hL hR
  rw [← sub_nonneg]
  have hdiff :
      (mL ^ 2 / ρL + mR ^ 2 / ρR) / 2 - ((mL + mR) / 2) ^ 2 / ((ρL + ρR) / 2) =
        (mL * ρR - mR * ρL) ^ 2 / (2 * ρL * ρR * (ρL + ρR)) := by
    field_simp [hL.ne', hR.ne', hden.ne']; ring
  rw [hdiff]
  positivity

private lemma sq_avg_le (a b : ℝ) : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma pPerp_eq_of_rho_pos {U : Fin 10 → ℝ} (hρ : 0 < U 0) :
    pPerp U = U 5 - (1 / 2 : ℝ) * (U 1 ^ 2 / U 0 + U 2 ^ 2 / U 0 + U 3 ^ 2 / U 0) -
      (1 / 2 : ℝ) * (U 6 ^ 2 + U 7 ^ 2 + U 8 ^ 2) - (1 / 2 : ℝ) * U 4 - (1 / 2 : ℝ) * U 9 ^ 2 := by
  rw [pPerp_apply]
  field_simp [hρ.ne']

/-- Concavity of perpendicular pressure $p_\perp(\mathbf{U})$ under arithmetic averaging on states
with positive density. -/
theorem pPerp_avgState_ge {UL UR : Fin 10 → ℝ} (hL : 0 < UL 0) (hR : 0 < UR 0) :
    (pPerp UL + pPerp UR) / 2 ≤ pPerp (avgState UL UR) := by
  have havg0 : 0 < avgState UL UR 0 := by simp only [avgState_apply]; linarith
  rw [pPerp_eq_of_rho_pos hL, pPerp_eq_of_rho_pos hR, pPerp_eq_of_rho_pos havg0]
  simp only [avgState_apply]
  linarith [sq_div_convex hL hR (mL := UL 1) (mR := UR 1),
    sq_div_convex hL hR (mL := UL 2) (mR := UR 2),
    sq_div_convex hL hR (mL := UL 3) (mR := UR 3),
    sq_avg_le (UL 6) (UR 6), sq_avg_le (UL 7) (UR 7),
    sq_avg_le (UL 8) (UR 8), sq_avg_le (UL 9) (UR 9)]

/-- Arithmetic averaging preserves `IsPositiveState`. -/
theorem isPositiveState_avgState {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR) :
    IsPositiveState (avgState UL UR) := by
  obtain ⟨hρL, h4L, hpL⟩ := isPositiveState_iff.mp hL
  obtain ⟨hρR, h4R, hpR⟩ := isPositiveState_iff.mp hR
  rw [isPositiveState_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [avgState_apply]; linarith
  · simp only [avgState_apply]; linarith
  · linarith [pPerp_avgState_ge hρL hρR]

end InterfaceAverages

section MaxWaveSpeedsAndLambda

/-- Maximum absolute wave speed $\max_{1 \le k \le 10} |\lambda_x^k|$ in the $x$-direction. -/
noncomputable def maxWaveSpeedX (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 10 ↦ |symEigX ch U k|

theorem maxWaveSpeedX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    maxWaveSpeedX ch U =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 10 ↦ |symEigX ch U k| := by rfl

/-- Maximum absolute wave speed $\max_{1 \le k \le 10} |\lambda_y^k|$ in the $y$-direction. -/
noncomputable def maxWaveSpeedY (ch : ℝ) (U : Fin 10 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 10 ↦ |symEigY ch U k|

theorem maxWaveSpeedY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    maxWaveSpeedY ch U =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 10 ↦ |symEigY ch U k| := by rfl

/-- Upper bound on each $x$-eigenvalue magnitude by `maxWaveSpeedX`. -/
theorem abs_symEigX_le_maxWaveSpeedX (ch : ℝ) (U : Fin 10 → ℝ) (k : Fin 10) :
    |symEigX ch U k| ≤ maxWaveSpeedX ch U :=
  Finset.le_sup' (fun j : Fin 10 ↦ |symEigX ch U j|) (Finset.mem_univ k)

/-- Upper bound on each $y$-eigenvalue magnitude by `maxWaveSpeedY`. -/
theorem abs_symEigY_le_maxWaveSpeedY (ch : ℝ) (U : Fin 10 → ℝ) (k : Fin 10) :
    |symEigY ch U k| ≤ maxWaveSpeedY ch U :=
  Finset.le_sup' (fun j : Fin 10 ↦ |symEigY ch U j|) (Finset.mem_univ k)

/-- Nonnegativity of `maxWaveSpeedX`. -/
theorem maxWaveSpeedX_nonneg (ch : ℝ) (U : Fin 10 → ℝ) : 0 ≤ maxWaveSpeedX ch U :=
  (abs_nonneg (symEigX ch U 0)).trans (abs_symEigX_le_maxWaveSpeedX ch U 0)

/-- Nonnegativity of `maxWaveSpeedY`. -/
theorem maxWaveSpeedY_nonneg (ch : ℝ) (U : Fin 10 → ℝ) : 0 ≤ maxWaveSpeedY ch U :=
  (abs_nonneg (symEigY ch U 0)).trans (abs_symEigY_le_maxWaveSpeedY ch U 0)

/-- Strict positivity of `maxWaveSpeedX` on `IsPositiveState U`. -/
theorem maxWaveSpeedX_pos (ch : ℝ) {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    0 < maxWaveSpeedX ch U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hU
  have hBd : U 6 ^ 2 ≤ magSq U := by
    rw [magSq_apply]; linarith [sq_nonneg (U 7), sq_nonneg (U 8)]
  have ha2 : 0 < perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hfast : 0 < symFastSq U (U 6) :=
    lt_of_lt_of_le ha2 (symSlowSq_le_perpSoundSq_le_symFastSq hρ hpp.le hBd).2
  have hcf : 0 < Real.sqrt (symFastSq U (U 6)) := Real.sqrt_pos.mpr hfast
  have h0 := abs_symEigX_le_maxWaveSpeedX ch U 0
  have h9 := abs_symEigX_le_maxWaveSpeedX ch U 9
  have hdiff : symEigX ch U 9 - symEigX ch U 0 = 2 * Real.sqrt (symFastSq U (U 6)) := by
    simp only [symEigX_apply]; norm_num; ring
  have htri := abs_sub (symEigX ch U 9) (symEigX ch U 0)
  rw [hdiff, abs_of_pos (by positivity)] at htri
  linarith

/-- Strict positivity of `maxWaveSpeedY` on `IsPositiveState U`. -/
theorem maxWaveSpeedY_pos (ch : ℝ) {U : Fin 10 → ℝ} (hU : IsPositiveState U) :
    0 < maxWaveSpeedY ch U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hU
  have hBd : U 7 ^ 2 ≤ magSq U := by
    rw [magSq_apply]; linarith [sq_nonneg (U 6), sq_nonneg (U 8)]
  have ha2 : 0 < perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hfast : 0 < symFastSq U (U 7) :=
    lt_of_lt_of_le ha2 (symSlowSq_le_perpSoundSq_le_symFastSq hρ hpp.le hBd).2
  have hcf : 0 < Real.sqrt (symFastSq U (U 7)) := Real.sqrt_pos.mpr hfast
  have h0 := abs_symEigY_le_maxWaveSpeedY ch U 0
  have h9 := abs_symEigY_le_maxWaveSpeedY ch U 9
  have hdiff : symEigY ch U 9 - symEigY ch U 0 = 2 * Real.sqrt (symFastSq U (U 7)) := by
    simp only [symEigY_apply]; norm_num; ring
  have htri := abs_sub (symEigY ch U 9) (symEigY ch U 0)
  rw [hdiff, abs_of_pos (by positivity)] at htri
  linarith

/-- Rusanov diagonal wave-speed matrix $\Lambda_x = (\max_k |\lambda_x^k|) \mathbf{I}_{10}$. -/
noncomputable def diagLambdaX (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  maxWaveSpeedX ch U • (1 : Matrix (Fin 10) (Fin 10) ℝ)

theorem diagLambdaX_def (ch : ℝ) (U : Fin 10 → ℝ) :
    diagLambdaX ch U = maxWaveSpeedX ch U • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by rfl

@[simp] theorem diagLambdaX_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    diagLambdaX ch U i j = if i = j then maxWaveSpeedX ch U else 0 := by
  rw [diagLambdaX_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem diagLambdaX_mulVec (ch : ℝ) (U v : Fin 10 → ℝ) :
    diagLambdaX ch U *ᵥ v = maxWaveSpeedX ch U • v := by
  rw [diagLambdaX_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Rusanov diagonal wave-speed matrix $\Lambda_y = (\max_k |\lambda_y^k|) \mathbf{I}_{10}$. -/
noncomputable def diagLambdaY (ch : ℝ) (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  maxWaveSpeedY ch U • (1 : Matrix (Fin 10) (Fin 10) ℝ)

theorem diagLambdaY_def (ch : ℝ) (U : Fin 10 → ℝ) :
    diagLambdaY ch U = maxWaveSpeedY ch U • (1 : Matrix (Fin 10) (Fin 10) ℝ) := by rfl

@[simp] theorem diagLambdaY_apply (ch : ℝ) (U : Fin 10 → ℝ) (i j : Fin 10) :
    diagLambdaY ch U i j = if i = j then maxWaveSpeedY ch U else 0 := by
  rw [diagLambdaY_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem diagLambdaY_mulVec (ch : ℝ) (U v : Fin 10 → ℝ) :
    diagLambdaY ch U *ᵥ v = maxWaveSpeedY ch U • v := by
  rw [diagLambdaY_def, Matrix.smul_mulVec, Matrix.one_mulVec]

end MaxWaveSpeedsAndLambda

section RusanovDiffusionMatrices

/-- Rusanov entropy-diffusion matrix $\mathbf{D}_x(\mathbf{U}_L, \mathbf{U}_R) =
\tilde{R}^x \Lambda_x (\tilde{R}^x)^\top$ evaluated at the arithmetic average state. -/
noncomputable def rusanovDiffX (ch : ℝ) (UL UR : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  let Uavg := avgState UL UR
  scaledConsRightEigX Uavg * diagLambdaX ch Uavg * (scaledConsRightEigX Uavg)ᵀ

theorem rusanovDiffX_def (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    rusanovDiffX ch UL UR =
      scaledConsRightEigX (avgState UL UR) * diagLambdaX ch (avgState UL UR) *
        (scaledConsRightEigX (avgState UL UR))ᵀ := by rfl

@[simp] theorem rusanovDiffX_apply (ch : ℝ) (UL UR : Fin 10 → ℝ) (i j : Fin 10) :
    rusanovDiffX ch UL UR i j =
      (scaledConsRightEigX (avgState UL UR) * diagLambdaX ch (avgState UL UR) *
        (scaledConsRightEigX (avgState UL UR))ᵀ) i j := by rfl

/-- Rusanov entropy-diffusion matrix $\mathbf{D}_y(\mathbf{U}_L, \mathbf{U}_R) =
\tilde{R}^y \Lambda_y (\tilde{R}^y)^\top$ evaluated at the arithmetic average state. -/
noncomputable def rusanovDiffY (ch : ℝ) (UL UR : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  let Uavg := avgState UL UR
  scaledConsRightEigY Uavg * diagLambdaY ch Uavg * (scaledConsRightEigY Uavg)ᵀ

theorem rusanovDiffY_def (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    rusanovDiffY ch UL UR =
      scaledConsRightEigY (avgState UL UR) * diagLambdaY ch (avgState UL UR) *
        (scaledConsRightEigY (avgState UL UR))ᵀ := by rfl

@[simp] theorem rusanovDiffY_apply (ch : ℝ) (UL UR : Fin 10 → ℝ) (i j : Fin 10) :
    rusanovDiffY ch UL UR i j =
      (scaledConsRightEigY (avgState UL UR) * diagLambdaY ch (avgState UL UR) *
        (scaledConsRightEigY (avgState UL UR))ᵀ) i j := by rfl

/-- Barth factorization simplification of `rusanovDiffX`:
$\mathbf{D}_x = \max_k|\lambda_x^k| \, (\partial\mathbf{U}/\partial\mathbf{V})$
at $\bar{\mathbf{U}}$. -/
theorem rusanovDiffX_eq_smul (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (havg : IsPositiveState (avgState UL UR)) :
    rusanovDiffX ch UL UR = maxWaveSpeedX ch (avgState UL UR) • dUdV (avgState UL UR) := by
  rw [rusanovDiffX_def, diagLambdaX_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    scaledConsRightEigX_barths_id havg]

/-- Barth factorization simplification of `rusanovDiffY`:
$\mathbf{D}_y = \max_k|\lambda_y^k| \, (\partial\mathbf{U}/\partial\mathbf{V})$
at $\bar{\mathbf{U}}$. -/
theorem rusanovDiffY_eq_smul (ch : ℝ) {UL UR : Fin 10 → ℝ}
    (havg : IsPositiveState (avgState UL UR)) :
    rusanovDiffY ch UL UR = maxWaveSpeedY ch (avgState UL UR) • dUdV (avgState UL UR) := by
  rw [rusanovDiffY_def, diagLambdaY_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    scaledConsRightEigY_barths_id havg]

private lemma scaled_diag_isSymm (R : Matrix (Fin 10) (Fin 10) ℝ) (c : ℝ) :
    (R * (c • (1 : Matrix (Fin 10) (Fin 10) ℝ)) * Rᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of `rusanovDiffX`. -/
theorem rusanovDiffX_isSymm (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    (rusanovDiffX ch UL UR).IsSymm := by
  rw [rusanovDiffX_def, diagLambdaX_def]
  exact scaled_diag_isSymm _ _

/-- Symmetry of `rusanovDiffY`. -/
theorem rusanovDiffY_isSymm (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    (rusanovDiffY ch UL UR).IsSymm := by
  rw [rusanovDiffY_def, diagLambdaY_def]
  exact scaled_diag_isSymm _ _

private lemma scaled_diag_quad_nonneg (R : Matrix (Fin 10) (Fin 10) ℝ) {c : ℝ} (hc : 0 ≤ c)
    (v : Fin 10 → ℝ) :
    0 ≤ v ⬝ᵥ ((R * (c • (1 : Matrix (Fin 10) (Fin 10) ℝ)) * Rᵀ) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact mul_nonneg hc (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)

/-- Nonnegativity of the quadratic form $v^\top \mathbf{D}_x v$. -/
theorem rusanovDiffX_quad_nonneg (ch : ℝ) (UL UR v : Fin 10 → ℝ) :
    0 ≤ v ⬝ᵥ (rusanovDiffX ch UL UR *ᵥ v) := by
  rw [rusanovDiffX_def, diagLambdaX_def]
  exact scaled_diag_quad_nonneg _ (maxWaveSpeedX_nonneg ch (avgState UL UR)) v

/-- Nonnegativity of the quadratic form $v^\top \mathbf{D}_y v$. -/
theorem rusanovDiffY_quad_nonneg (ch : ℝ) (UL UR v : Fin 10 → ℝ) :
    0 ≤ v ⬝ᵥ (rusanovDiffY ch UL UR *ᵥ v) := by
  rw [rusanovDiffY_def, diagLambdaY_def]
  exact scaled_diag_quad_nonneg _ (maxWaveSpeedY_nonneg ch (avgState UL UR)) v

/-- Positive semidefiniteness of `rusanovDiffX`. -/
theorem rusanovDiffX_posSemidef (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    (rusanovDiffX ch UL UR).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rusanovDiffX_isSymm ch UL UR) fun v ↦ by
    simpa only [star_trivial] using rusanovDiffX_quad_nonneg ch UL UR v

/-- Positive semidefiniteness of `rusanovDiffY`. -/
theorem rusanovDiffY_posSemidef (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    (rusanovDiffY ch UL UR).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rusanovDiffY_isSymm ch UL UR) fun v ↦ by
    simpa only [star_trivial] using rusanovDiffY_quad_nonneg ch UL UR v

/-- Positive definiteness of `rusanovDiffX` for positive states with positive wave-speed bound. -/
theorem rusanovDiffX_posDef {ch : ℝ} {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR)
    (hlam : 0 < maxWaveSpeedX ch (avgState UL UR)) :
    (rusanovDiffX ch UL UR).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (rusanovDiffX_isSymm ch UL UR) fun v hv ↦ ?_
  have havg := isPositiveState_avgState hL hR
  rw [rusanovDiffX_eq_smul ch havg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hlam
    (by simpa only [star_trivial] using (dUdV_posDef havg).dotProduct_mulVec_pos hv)

/-- Positive definiteness of `rusanovDiffY` for positive states with positive wave-speed bound. -/
theorem rusanovDiffY_posDef {ch : ℝ} {UL UR : Fin 10 → ℝ}
    (hL : IsPositiveState UL) (hR : IsPositiveState UR)
    (hlam : 0 < maxWaveSpeedY ch (avgState UL UR)) :
    (rusanovDiffY ch UL UR).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (rusanovDiffY_isSymm ch UL UR) fun v hv ↦ ?_
  have havg := isPositiveState_avgState hL hR
  rw [rusanovDiffY_eq_smul ch havg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hlam
    (by simpa only [star_trivial] using (dUdV_posDef havg).dotProduct_mulVec_pos hv)

end RusanovDiffusionMatrices

section ScaledEntropyProjection

/-- Scaled entropy variables $\mathcal{W}_x = (\tilde{R}^x)^\top \mathbf{V}$ at `U_iface`. -/
noncomputable def scaledEntropyVarX (U_iface V : Fin 10 → ℝ) : Fin 10 → ℝ :=
  (scaledConsRightEigX U_iface)ᵀ *ᵥ V

theorem scaledEntropyVarX_def (U_iface V : Fin 10 → ℝ) :
    scaledEntropyVarX U_iface V = (scaledConsRightEigX U_iface)ᵀ *ᵥ V := by rfl

@[simp] theorem scaledEntropyVarX_apply (U_iface V : Fin 10 → ℝ) (m : Fin 10) :
    scaledEntropyVarX U_iface V m = ((scaledConsRightEigX U_iface)ᵀ *ᵥ V) m := by rfl

/-- Scaled entropy variables $\mathcal{W}_y = (\tilde{R}^y)^\top \mathbf{V}$ at `U_iface`. -/
noncomputable def scaledEntropyVarY (U_iface V : Fin 10 → ℝ) : Fin 10 → ℝ :=
  (scaledConsRightEigY U_iface)ᵀ *ᵥ V

theorem scaledEntropyVarY_def (U_iface V : Fin 10 → ℝ) :
    scaledEntropyVarY U_iface V = (scaledConsRightEigY U_iface)ᵀ *ᵥ V := by rfl

@[simp] theorem scaledEntropyVarY_apply (U_iface V : Fin 10 → ℝ) (m : Fin 10) :
    scaledEntropyVarY U_iface V m = ((scaledConsRightEigY U_iface)ᵀ *ᵥ V) m := by rfl

/-- Inverse scaled transform $\hat{\mathbf{V}}_x = ((\tilde{R}^x)^\top)^{-1} \hat{\mathcal{W}}_x$
at `U_iface`. -/
noncomputable def invTransposeScaledX (U_iface W : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ((scaledConsRightEigX U_iface)ᵀ)⁻¹ *ᵥ W

theorem invTransposeScaledX_def (U_iface W : Fin 10 → ℝ) :
    invTransposeScaledX U_iface W = ((scaledConsRightEigX U_iface)ᵀ)⁻¹ *ᵥ W := by rfl

@[simp] theorem invTransposeScaledX_apply (U_iface W : Fin 10 → ℝ) (m : Fin 10) :
    invTransposeScaledX U_iface W m = (((scaledConsRightEigX U_iface)ᵀ)⁻¹ *ᵥ W) m := by rfl

/-- Inverse scaled transform $\hat{\mathbf{V}}_y = ((\tilde{R}^y)^\top)^{-1} \hat{\mathcal{W}}_y$
at `U_iface`. -/
noncomputable def invTransposeScaledY (U_iface W : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ((scaledConsRightEigY U_iface)ᵀ)⁻¹ *ᵥ W

theorem invTransposeScaledY_def (U_iface W : Fin 10 → ℝ) :
    invTransposeScaledY U_iface W = ((scaledConsRightEigY U_iface)ᵀ)⁻¹ *ᵥ W := by rfl

@[simp] theorem invTransposeScaledY_apply (U_iface W : Fin 10 → ℝ) (m : Fin 10) :
    invTransposeScaledY U_iface W m = (((scaledConsRightEigY U_iface)ᵀ)⁻¹ *ᵥ W) m := by rfl

private lemma inv_transpose_mulVec_cancel {R : Matrix (Fin 10) (Fin 10) ℝ}
    (hR : IsUnit R) (V : Fin 10 → ℝ) : (Rᵀ)⁻¹ *ᵥ (Rᵀ *ᵥ V) = V := by
  have hdet : IsUnit (Rᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hR
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma transpose_inv_mulVec_cancel {R : Matrix (Fin 10) (Fin 10) ℝ}
    (hR : IsUnit R) (W : Fin 10 → ℝ) : Rᵀ *ᵥ ((Rᵀ)⁻¹ *ᵥ W) = W := by
  have hdet : IsUnit (Rᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hR
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Left-inverse identity for `invTransposeScaledX` and `scaledEntropyVarX` on positive states. -/
theorem invTransposeScaledX_scaledEntropyVarX {U_iface : Fin 10 → ℝ}
    (hU : IsPositiveState U_iface) (V : Fin 10 → ℝ) :
    invTransposeScaledX U_iface (scaledEntropyVarX U_iface V) = V := by
  rw [invTransposeScaledX_def, scaledEntropyVarX_def]
  exact inv_transpose_mulVec_cancel (isUnit_scaledConsRightEigX hU) V

/-- Right-inverse identity for `scaledEntropyVarX` and `invTransposeScaledX` on positive states. -/
theorem scaledEntropyVarX_invTransposeScaledX {U_iface : Fin 10 → ℝ}
    (hU : IsPositiveState U_iface) (W : Fin 10 → ℝ) :
    scaledEntropyVarX U_iface (invTransposeScaledX U_iface W) = W := by
  rw [scaledEntropyVarX_def, invTransposeScaledX_def]
  exact transpose_inv_mulVec_cancel (isUnit_scaledConsRightEigX hU) W

/-- Left-inverse identity for `invTransposeScaledY` and `scaledEntropyVarY` on positive states. -/
theorem invTransposeScaledY_scaledEntropyVarY {U_iface : Fin 10 → ℝ}
    (hU : IsPositiveState U_iface) (V : Fin 10 → ℝ) :
    invTransposeScaledY U_iface (scaledEntropyVarY U_iface V) = V := by
  rw [invTransposeScaledY_def, scaledEntropyVarY_def]
  exact inv_transpose_mulVec_cancel (isUnit_scaledConsRightEigY hU) V

/-- Right-inverse identity for `scaledEntropyVarY` and `invTransposeScaledY` on positive states. -/
theorem scaledEntropyVarY_invTransposeScaledY {U_iface : Fin 10 → ℝ}
    (hU : IsPositiveState U_iface) (W : Fin 10 → ℝ) :
    scaledEntropyVarY U_iface (invTransposeScaledY U_iface W) = W := by
  rw [scaledEntropyVarY_def, invTransposeScaledY_def]
  exact transpose_inv_mulVec_cancel (isUnit_scaledConsRightEigY hU) W

end ScaledEntropyProjection

section SignPreservingReconstructionAndDissipation

/-- Scalar second-order MinMod MUSCL interface jump across `i + 1/2`. -/
noncomputable def minmodJump (w : ℤ → ℝ) (i : ℤ) : ℝ :=
  musclLeftPlus (w i) (w (i + 1)) (w (i + 2)) - musclRightMinus (w (i - 1)) (w i) (w (i + 1))

theorem minmodJump_def (w : ℤ → ℝ) (i : ℤ) :
    minmodJump w i =
      musclLeftPlus (w i) (w (i + 1)) (w (i + 2)) -
        musclRightMinus (w (i - 1)) (w i) (w (i + 1)) := by rfl

/-- `minmodJump` vanishes on constant grid functions. -/
@[simp] theorem minmodJump_const (c : ℝ) (i : ℤ) : minmodJump (fun _ ↦ c) i = 0 := by
  rw [minmodJump_def, musclLeftPlus_const, musclRightMinus_const, sub_self]

/-- **Sign-preserving property of MinMod MUSCL reconstruction**:
`0 ≤ minmodJump w i * (w (i + 1) - w i)`. -/
theorem minmodJump_mul_nonneg (w : ℤ → ℝ) (i : ℤ) :
    0 ≤ minmodJump w i * (w (i + 1) - w i) := by
  set d := w (i + 1) - w i
  set mR := minmod d (w (i + 2) - w (i + 1))
  set mL := minmod (w i - w (i - 1)) d
  have hj : minmodJump w i = (d - mR) / 2 + (d - mL) / 2 := by
    rw [minmodJump_def, musclLeftPlus_def, musclRightMinus_def]; ring
  rw [hj]
  rcases le_total 0 d with hd | hd
  · have hmR : mR ≤ d := minmod_le_left_of_nonneg hd
    have hmL : mL ≤ d := by
      dsimp only [mL]; rw [minmod_comm]; exact minmod_le_left_of_nonneg hd
    exact mul_nonneg (by linarith) hd
  · have hmR : d ≤ mR := minmod_ge_left_of_nonpos hd
    have hmL : d ≤ mL := by
      dsimp only [mL]; rw [minmod_comm]; exact minmod_ge_left_of_nonpos hd
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hd

private lemma enoJump_one (v : ℤ → ℝ) (i : ℤ) : enoJump v i 1 = v (i + 1) - v i := by
  have heq : ∀ j : ℤ, enoReconLeft v j 1 = v j ∧ enoReconRight v j 1 = v j := by
    intro j
    have hs : enoStencilStart v j 1 = j := by
      rw [enoStencilStart_apply, show (1 - 1 : ℕ) = 0 by rfl, enoStencilLoop_zero]
    have hp : enoCellPoly v j 1 = Polynomial.C (v j) := by
      rw [enoCellPoly_def, enoPrimPoly_def]; simp [enoIterDiff_zero]
    rw [enoReconLeft_def, enoReconRight_def, hs, hp]; simp
  rw [enoJump_def, (heq (i + 1)).1, (heq i).2]

/-- Order-`k` reconstructed scaled entropy-variable jump in the $x$-direction across `i + 1/2`,
using MinMod at `k = 2` and ENO otherwise. -/
noncomputable def reconScaledJumpX (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) : Fin 10 → ℝ :=
  let U_iface := avgState (U i) (U (i + 1))
  fun m ↦
    if k = 2 then
      minmodJump (fun l ↦ scaledEntropyVarX U_iface (entropyVar (U l)) m) i
    else
      enoJump (fun l ↦ scaledEntropyVarX U_iface (entropyVar (U l)) m) i k

theorem reconScaledJumpX_def (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) :
    reconScaledJumpX k U i = fun m ↦
      if k = 2 then
        minmodJump (fun l ↦ scaledEntropyVarX (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i
      else
        enoJump (fun l ↦ scaledEntropyVarX (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i k := by rfl

@[simp] theorem reconScaledJumpX_apply (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) (m : Fin 10) :
    reconScaledJumpX k U i m =
      if k = 2 then
        minmodJump (fun l ↦ scaledEntropyVarX (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i
      else
        enoJump (fun l ↦ scaledEntropyVarX (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i k := by rfl

/-- Order-`k` reconstructed entropy-variable jump $[\![\hat{\mathbf{V}}]\!]^k_{x, i+1/2}$
in the $x$-direction. -/
noncomputable def reconEntropyJumpX (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) : Fin 10 → ℝ :=
  invTransposeScaledX (avgState (U i) (U (i + 1))) (reconScaledJumpX k U i)

theorem reconEntropyJumpX_def (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) :
    reconEntropyJumpX k U i =
      invTransposeScaledX (avgState (U i) (U (i + 1))) (reconScaledJumpX k U i) := by rfl

@[simp] theorem reconEntropyJumpX_apply (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) (m : Fin 10) :
    reconEntropyJumpX k U i m =
      invTransposeScaledX (avgState (U i) (U (i + 1))) (reconScaledJumpX k U i) m := by rfl

/-- Order-`k` reconstructed scaled entropy-variable jump in the $y$-direction across `i + 1/2`,
using MinMod at `k = 2` and ENO otherwise. -/
noncomputable def reconScaledJumpY (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) : Fin 10 → ℝ :=
  let U_iface := avgState (U i) (U (i + 1))
  fun m ↦
    if k = 2 then
      minmodJump (fun l ↦ scaledEntropyVarY U_iface (entropyVar (U l)) m) i
    else
      enoJump (fun l ↦ scaledEntropyVarY U_iface (entropyVar (U l)) m) i k

theorem reconScaledJumpY_def (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) :
    reconScaledJumpY k U i = fun m ↦
      if k = 2 then
        minmodJump (fun l ↦ scaledEntropyVarY (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i
      else
        enoJump (fun l ↦ scaledEntropyVarY (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i k := by rfl

@[simp] theorem reconScaledJumpY_apply (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) (m : Fin 10) :
    reconScaledJumpY k U i m =
      if k = 2 then
        minmodJump (fun l ↦ scaledEntropyVarY (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i
      else
        enoJump (fun l ↦ scaledEntropyVarY (avgState (U i) (U (i + 1)))
          (entropyVar (U l)) m) i k := by rfl

/-- Order-`k` reconstructed entropy-variable jump $[\![\hat{\mathbf{V}}]\!]^k_{y, i+1/2}$
in the $y$-direction. -/
noncomputable def reconEntropyJumpY (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) : Fin 10 → ℝ :=
  invTransposeScaledY (avgState (U i) (U (i + 1))) (reconScaledJumpY k U i)

theorem reconEntropyJumpY_def (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) :
    reconEntropyJumpY k U i =
      invTransposeScaledY (avgState (U i) (U (i + 1))) (reconScaledJumpY k U i) := by rfl

@[simp] theorem reconEntropyJumpY_apply (k : ℕ) (U : ℤ → Fin 10 → ℝ) (i : ℤ) (m : Fin 10) :
    reconEntropyJumpY k U i m =
      invTransposeScaledY (avgState (U i) (U (i + 1))) (reconScaledJumpY k U i) m := by rfl

/-- Constant-state vanishing of `reconEntropyJumpX` for any order `k ≥ 1`. -/
theorem reconEntropyJumpX_const {k : ℕ} (hk : 1 ≤ k) (U0 : Fin 10 → ℝ) (i : ℤ) :
    reconEntropyJumpX k (fun _ ↦ U0) i = 0 := by
  have hsc : reconScaledJumpX k (fun _ ↦ U0) i = 0 := by
    ext m; rw [reconScaledJumpX_apply]
    split_ifs
    · exact minmodJump_const _ i
    · exact enoJump_const _ i hk
  rw [reconEntropyJumpX_def, hsc, invTransposeScaledX_def, Matrix.mulVec_zero]

/-- Constant-state vanishing of `reconEntropyJumpY` for any order `k ≥ 1`. -/
theorem reconEntropyJumpY_const {k : ℕ} (hk : 1 ≤ k) (U0 : Fin 10 → ℝ) (i : ℤ) :
    reconEntropyJumpY k (fun _ ↦ U0) i = 0 := by
  have hsc : reconScaledJumpY k (fun _ ↦ U0) i = 0 := by
    ext m; rw [reconScaledJumpY_apply]
    split_ifs
    · exact minmodJump_const _ i
    · exact enoJump_const _ i hk
  rw [reconEntropyJumpY_def, hsc, invTransposeScaledY_def, Matrix.mulVec_zero]

/-- At order `k = 1`, `reconEntropyJumpX` reduces to the un-reconstructed jump
$\mathbf{V}_{i+1} - \mathbf{V}_i$. -/
theorem reconEntropyJumpX_one {U : ℤ → Fin 10 → ℝ} {i : ℤ}
    (hi : IsPositiveState (U i)) (hi1 : IsPositiveState (U (i + 1))) :
    reconEntropyJumpX 1 U i = entropyVar (U (i + 1)) - entropyVar (U i) := by
  have havg := isPositiveState_avgState hi hi1
  have hsc : reconScaledJumpX 1 U i =
      scaledEntropyVarX (avgState (U i) (U (i + 1)))
        (entropyVar (U (i + 1)) - entropyVar (U i)) := by
    ext m
    rw [reconScaledJumpX_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), enoJump_one]
    simp only [scaledEntropyVarX_def, Matrix.mulVec_sub, Pi.sub_apply]
  rw [reconEntropyJumpX_def, hsc, invTransposeScaledX_scaledEntropyVarX havg]

/-- At order `k = 1`, `reconEntropyJumpY` reduces to the un-reconstructed jump
$\mathbf{V}_{i+1} - \mathbf{V}_i$. -/
theorem reconEntropyJumpY_one {U : ℤ → Fin 10 → ℝ} {i : ℤ}
    (hi : IsPositiveState (U i)) (hi1 : IsPositiveState (U (i + 1))) :
    reconEntropyJumpY 1 U i = entropyVar (U (i + 1)) - entropyVar (U i) := by
  have havg := isPositiveState_avgState hi hi1
  have hsc : reconScaledJumpY 1 U i =
      scaledEntropyVarY (avgState (U i) (U (i + 1)))
        (entropyVar (U (i + 1)) - entropyVar (U i)) := by
    ext m
    rw [reconScaledJumpY_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), enoJump_one]
    simp only [scaledEntropyVarY_def, Matrix.mulVec_sub, Pi.sub_apply]
  rw [reconEntropyJumpY_def, hsc, invTransposeScaledY_scaledEntropyVarY havg]

private lemma rusanov_recon_dot_nonneg_aux {R : Matrix (Fin 10) (Fin 10) ℝ}
    (hR : IsUnit R) {lam : ℝ} (hlam : 0 ≤ lam) (V0 V1 what : Fin 10 → ℝ)
    (hsign : ∀ m : Fin 10, 0 ≤ what m * ((Rᵀ *ᵥ V1) m - (Rᵀ *ᵥ V0) m)) :
    0 ≤ (V1 - V0) ⬝ᵥ ((R * (lam • (1 : Matrix (Fin 10) (Fin 10) ℝ)) * Rᵀ) *ᵥ
      ((Rᵀ)⁻¹ *ᵥ what)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transpose_inv_mulVec_cancel hR,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine mul_nonneg hlam (Finset.sum_nonneg fun m _ ↦ ?_)
  rw [Matrix.mulVec_sub, Pi.sub_apply, mul_comm]
  exact hsign m

/-- **Entropy-dissipation nonnegativity in the $x$-direction** for MinMod (`k = 2`) and ENO
(`k = 1, 3, 4`) scaled entropy-variable reconstructions across interface `i + 1/2`. -/
theorem rusanov_recon_dot_nonneg_X (ch : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {U : ℤ → Fin 10 → ℝ} {i : ℤ}
    (hi : IsPositiveState (U i)) (hi1 : IsPositiveState (U (i + 1))) :
    0 ≤ (entropyVar (U (i + 1)) - entropyVar (U i)) ⬝ᵥ
      (rusanovDiffX ch (U i) (U (i + 1)) *ᵥ reconEntropyJumpX k U i) := by
  set Uavg := avgState (U i) (U (i + 1))
  have havg : IsPositiveState Uavg := isPositiveState_avgState hi hi1
  rw [rusanovDiffX_def, diagLambdaX_def, reconEntropyJumpX_def, invTransposeScaledX_def]
  refine rusanov_recon_dot_nonneg_aux (isUnit_scaledConsRightEigX havg)
    (maxWaveSpeedX_nonneg ch Uavg) (entropyVar (U i)) (entropyVar (U (i + 1)))
    (reconScaledJumpX k U i) fun m ↦ ?_
  by_cases hk2 : k = 2
  · rw [reconScaledJumpX_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk2 h]
    exact minmodJump_mul_nonneg (fun l ↦ scaledEntropyVarX Uavg (entropyVar (U l)) m) i
  · rw [reconScaledJumpX_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
    exact enoJump_mul_nonneg_of_le_four
      (fun l ↦ scaledEntropyVarX Uavg (entropyVar (U l)) m) i hk1 hk4

/-- **Entropy-dissipation nonnegativity in the $y$-direction** for MinMod (`k = 2`) and ENO
(`k = 1, 3, 4`) scaled entropy-variable reconstructions across interface `i + 1/2`. -/
theorem rusanov_recon_dot_nonneg_Y (ch : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {U : ℤ → Fin 10 → ℝ} {i : ℤ}
    (hi : IsPositiveState (U i)) (hi1 : IsPositiveState (U (i + 1))) :
    0 ≤ (entropyVar (U (i + 1)) - entropyVar (U i)) ⬝ᵥ
      (rusanovDiffY ch (U i) (U (i + 1)) *ᵥ reconEntropyJumpY k U i) := by
  set Uavg := avgState (U i) (U (i + 1))
  have havg : IsPositiveState Uavg := isPositiveState_avgState hi hi1
  rw [rusanovDiffY_def, diagLambdaY_def, reconEntropyJumpY_def, invTransposeScaledY_def]
  refine rusanov_recon_dot_nonneg_aux (isUnit_scaledConsRightEigY havg)
    (maxWaveSpeedY_nonneg ch Uavg) (entropyVar (U i)) (entropyVar (U (i + 1)))
    (reconScaledJumpY k U i) fun m ↦ ?_
  by_cases hk2 : k = 2
  · rw [reconScaledJumpY_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk2 h]
    exact minmodJump_mul_nonneg (fun l ↦ scaledEntropyVarY Uavg (entropyVar (U l)) m) i
  · rw [reconScaledJumpY_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
    exact enoJump_mul_nonneg_of_le_four
      (fun l ↦ scaledEntropyVarY Uavg (entropyVar (U l)) m) i hk1 hk4

/-- Un-reconstructed first-order Rusanov entropy-dissipation inequality in the $x$-direction. -/
theorem rusanov_firstOrder_dot_nonneg_X (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    0 ≤ (entropyVar UR - entropyVar UL) ⬝ᵥ
      (rusanovDiffX ch UL UR *ᵥ (entropyVar UR - entropyVar UL)) :=
  rusanovDiffX_quad_nonneg ch UL UR (entropyVar UR - entropyVar UL)

/-- Un-reconstructed first-order Rusanov entropy-dissipation inequality in the $y$-direction. -/
theorem rusanov_firstOrder_dot_nonneg_Y (ch : ℝ) (UL UR : Fin 10 → ℝ) :
    0 ≤ (entropyVar UR - entropyVar UL) ⬝ᵥ
      (rusanovDiffY ch UL UR *ᵥ (entropyVar UR - entropyVar UL)) :=
  rusanovDiffY_quad_nonneg ch UL UR (entropyVar UR - entropyVar UL)

end SignPreservingReconstructionAndDissipation

end Papers.arxiv_2602_20757
