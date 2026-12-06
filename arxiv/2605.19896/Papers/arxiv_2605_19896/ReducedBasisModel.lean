module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.FiniteElementModel

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Combined Parameter-State Reduced-Basis Surrogate Model (`arXiv:2605.19896v1`)

Formalization of the combined parameter-state reduced-basis (RB) reduced-order model (ROM) from
Section 3.2 and its exact snapshot reproduction properties for
Section 4.1 (`\eqref{eq:tr_compliance_cond}`) of *Adaptive Reduced-Basis Trust-Region Methods for
Defect Identification in Elastic Materials* (`arXiv:2605.19896v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19896.RBData`, `Papers.arxiv_2605_19896.RBData.ofProjInit`,
  `Papers.arxiv_2605_19896.RBData.ofTransposeInit`, `Papers.arxiv_2605_19896.IsOrthonormalRB`,
  `Papers.arxiv_2605_19896.RBData.liftQ`, `Papers.arxiv_2605_19896.RBData.liftV`,
  `Papers.arxiv_2605_19896.projQ`, `Papers.arxiv_2605_19896.projV`: reduced parameter and state
  basis data, Gram-orthonormality, lifting operators, and Gram-orthogonal projections.
* `Papers.arxiv_2605_19896.M_Hr`, `Papers.arxiv_2605_19896.A_r0`,
  `Papers.arxiv_2605_19896.A_rj`, `Papers.arxiv_2605_19896.A_rj_eq_sum`,
  `Papers.arxiv_2605_19896.A_r`, `Papers.arxiv_2605_19896.A_r_eq_projected_A_h`: reduced mass
  matrix and offline--online affine stiffness decomposition.
* `Papers.arxiv_2605_19896.romAsFOM`, `Papers.arxiv_2605_19896.Qad_r`,
  `Papers.arxiv_2605_19896.romPrimalU`, `Papers.arxiv_2605_19896.romPrimalV`,
  `Papers.arxiv_2605_19896.romLiftedU`, `Papers.arxiv_2605_19896.romLiftedV`,
  `Papers.arxiv_2605_19896.romLifted_vel_disp_step`,
  `Papers.arxiv_2605_19896.romPrimal_galerkin_orthogonality`,
  `Papers.arxiv_2605_19896.romJ`, `Papers.arxiv_2605_19896.romGradJ`,
  `Papers.arxiv_2605_19896.romAdjointP`, `Papers.arxiv_2605_19896.romLinObjective`,
  `Papers.arxiv_2605_19896.romLinGrad`, `Papers.arxiv_2605_19896.IsROMMinimizer`,
  `Papers.arxiv_2605_19896.IsROMIRGNMMinimizer`,
  `Papers.arxiv_2605_19896.romAdaptiveAlphaCond`,
  `Papers.arxiv_2605_19896.hasFDerivAt_romJ`,
  `Papers.arxiv_2605_19896.hasFDerivAt_romLinObjective`,
  `Papers.arxiv_2605_19896.isROMIRGNMMinimizer_iff_criticality`: reduced primal, adjoint, and
  linearized systems, reduced misfit objective (`\eqref{eq:J_r}`), exact reduced gradients, and
  ROM-IRGNM subproblem optimality (`\eqref{prob:lin_prob_rom}`, `\eqref{eq:choice_of_alpha_ROM}`).
* `Papers.arxiv_2605_19896.romLifted_eq_fomPrimal_of_mem_range`,
  `Papers.arxiv_2605_19896.romGradJ_eq_projQ_fomGradJ_of_mem_range`: exact Galerkin reproduction
  of primal trajectories, adjoint trajectories, objective values, and gradients when snapshots lie
  in the reduced subspaces (`\eqref{eq:tr_compliance_cond}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open Matrix
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Reduced-Basis Spaces, Orthonormality, Lifting & Projections -/

section ReducedSpaces

/-- Combined parameter and state reduced-basis data bundle over a full-order model `F`. -/
structure RBData (F : FOMData) where
  /-- Reduced parameter space dimension `n_Q`. -/
  n_Q : ℕ
  /-- Reduced state space dimension `n_V`. -/
  n_V : ℕ
  /-- Parameter reduced-basis matrix `\Psi_Q \in \mathbb{R}^{N_Q \times n_Q}`. -/
  Ψ_Q : Matrix (Fin F.N_Q) (Fin n_Q) ℝ
  /-- State reduced-basis matrix `\Psi_V \in \mathbb{R}^{N_V \times n_V}`. -/
  Ψ_V : Matrix (Fin F.N_V) (Fin n_V) ℝ
  /-- Reduced initial displacement vector `u_r^0 \in \mathbb{R}^{n_V}`. -/
  u0_r : Fin n_V → ℝ
  /-- Reduced initial velocity vector `\dot{u}_r^0 \in \mathbb{R}^{n_V}`. -/
  v0_r : Fin n_V → ℝ

/-- Canonical `RBData` constructor projecting `(u_0, v_0)` via `M_V`-orthogonal projection
`\Psi_V^\top M_V u_0` and `\Psi_V^\top M_V v_0`. -/
abbrev RBData.ofProjInit (F : FOMData) {n_Q n_V : ℕ}
    (Ψ_Q : Matrix (Fin F.N_Q) (Fin n_Q) ℝ) (Ψ_V : Matrix (Fin F.N_V) (Fin n_V) ℝ) : RBData F where
  n_Q := n_Q
  n_V := n_V
  Ψ_Q := Ψ_Q
  Ψ_V := Ψ_V
  u0_r := Ψ_Vᵀ *ᵥ (F.M_V *ᵥ F.u₀)
  v0_r := Ψ_Vᵀ *ᵥ (F.M_V *ᵥ F.v₀)

/-- Coordinate-transpose `RBData` constructor setting `u_r^0 := \Psi_V^\top u_h^0` and
`\dot{u}_r^0 := \Psi_V^\top \dot{u}_h^0` (`main.tex:846-847`). -/
abbrev RBData.ofTransposeInit (F : FOMData) {n_Q n_V : ℕ}
    (Ψ_Q : Matrix (Fin F.N_Q) (Fin n_Q) ℝ) (Ψ_V : Matrix (Fin F.N_V) (Fin n_V) ℝ) : RBData F where
  n_Q := n_Q
  n_V := n_V
  Ψ_Q := Ψ_Q
  Ψ_V := Ψ_V
  u0_r := Ψ_Vᵀ *ᵥ F.u₀
  v0_r := Ψ_Vᵀ *ᵥ F.v₀

/-- Gram-orthonormality of the state and parameter reduced bases (`main.tex:818-820`):
`\Psi_V^\top M_V \Psi_V = I_{n_V}` and `\Psi_Q^\top M_Q \Psi_Q = I_{n_Q}`. -/
def IsOrthonormalRB (F : FOMData) (R : RBData F) : Prop :=
  R.Ψ_Vᵀ * F.M_V * R.Ψ_V = 1 ∧ R.Ψ_Qᵀ * F.M_Q * R.Ψ_Q = 1

lemma isOrthonormalRB_iff (F : FOMData) (R : RBData F) :
    IsOrthonormalRB F R ↔ R.Ψ_Vᵀ * F.M_V * R.Ψ_V = 1 ∧ R.Ψ_Qᵀ * F.M_Q * R.Ψ_Q = 1 := by rfl

/-- Lift a reduced parameter `q_r \in Q_r` into `Q_h` via `\Psi_Q q_r`. -/
def RBData.liftQ {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) : Q_h F.N_Q :=
  WithLp.toLp 2 (R.Ψ_Q *ᵥ q_r.ofLp)

/-- Lift a reduced state vector `u_r \in \mathbb{R}^{n_V}` into `\mathbb{R}^{N_V}` via
`\Psi_V u_r`. -/
def RBData.liftV {F : FOMData} (R : RBData F) (u_r : Fin R.n_V → ℝ) : Fin F.N_V → ℝ :=
  R.Ψ_V *ᵥ u_r

/-- Prefix alias for `RBData.liftQ`. -/
abbrev liftQ {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) : Q_h F.N_Q := R.liftQ q_r

/-- Prefix alias for `RBData.liftV`. -/
abbrev liftV {F : FOMData} (R : RBData F) (u_r : Fin R.n_V → ℝ) : Fin F.N_V → ℝ := R.liftV u_r

/-- `M_Q`-orthogonal projection `\Psi_Q^\top M_Q q` from `Q_h` onto `Q_r`. -/
def projQ (F : FOMData) (R : RBData F) (q : Q_h F.N_Q) : Q_h R.n_Q :=
  WithLp.toLp 2 (R.Ψ_Qᵀ *ᵥ (F.M_Q *ᵥ q.ofLp))

/-- `M_V`-orthogonal projection `\Psi_V^\top M_V u` from `V_h` onto `V_r`. -/
def projV (F : FOMData) (R : RBData F) (u : Fin F.N_V → ℝ) : Fin R.n_V → ℝ :=
  R.Ψ_Vᵀ *ᵥ (F.M_V *ᵥ u)

lemma liftQ_def {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) :
    R.liftQ q_r = WithLp.toLp 2 (R.Ψ_Q *ᵥ q_r.ofLp) := by rfl

@[simp] lemma ofLp_liftQ {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) :
    (R.liftQ q_r).ofLp = R.Ψ_Q *ᵥ q_r.ofLp := by rfl

lemma liftV_def {F : FOMData} (R : RBData F) (u_r : Fin R.n_V → ℝ) :
    R.liftV u_r = R.Ψ_V *ᵥ u_r := by rfl

lemma projQ_def (F : FOMData) (R : RBData F) (q : Q_h F.N_Q) :
    projQ F R q = WithLp.toLp 2 (R.Ψ_Qᵀ *ᵥ (F.M_Q *ᵥ q.ofLp)) := by rfl

@[simp] lemma ofLp_projQ (F : FOMData) (R : RBData F) (q : Q_h F.N_Q) :
    (projQ F R q).ofLp = R.Ψ_Qᵀ *ᵥ (F.M_Q *ᵥ q.ofLp) := by rfl

lemma projV_def (F : FOMData) (R : RBData F) (u : Fin F.N_V → ℝ) :
    projV F R u = R.Ψ_Vᵀ *ᵥ (F.M_V *ᵥ u) := by rfl

@[simp] lemma liftQ_zero {F : FOMData} (R : RBData F) : R.liftQ 0 = 0 := by
  ext i; simp [liftQ_def]

@[simp] lemma liftQ_add {F : FOMData} (R : RBData F) (q₁ q₂ : Q_h R.n_Q) :
    R.liftQ (q₁ + q₂) = R.liftQ q₁ + R.liftQ q₂ := by
  ext i; simp [liftQ_def, mulVec_add]

@[simp] lemma liftQ_sub {F : FOMData} (R : RBData F) (q₁ q₂ : Q_h R.n_Q) :
    R.liftQ (q₁ - q₂) = R.liftQ q₁ - R.liftQ q₂ := by
  ext i; simp [liftQ_def, mulVec_sub]

@[simp] lemma liftQ_neg {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) :
    R.liftQ (-q_r) = -R.liftQ q_r := by
  ext i; simp [liftQ_def, mulVec_neg]

@[simp] lemma liftQ_smul {F : FOMData} (R : RBData F) (c : ℝ) (q_r : Q_h R.n_Q) :
    R.liftQ (c • q_r) = c • R.liftQ q_r := by
  ext i; simp [liftQ_def, mulVec_smul]

@[simp] lemma liftV_zero {F : FOMData} (R : RBData F) : R.liftV 0 = 0 := by
  simp [liftV_def]

@[simp] lemma liftV_add {F : FOMData} (R : RBData F) (u₁ u₂ : Fin R.n_V → ℝ) :
    R.liftV (u₁ + u₂) = R.liftV u₁ + R.liftV u₂ := by
  simp [liftV_def, mulVec_add]

@[simp] lemma liftV_sub {F : FOMData} (R : RBData F) (u₁ u₂ : Fin R.n_V → ℝ) :
    R.liftV (u₁ - u₂) = R.liftV u₁ - R.liftV u₂ := by
  simp [liftV_def, mulVec_sub]

@[simp] lemma liftV_neg {F : FOMData} (R : RBData F) (u_r : Fin R.n_V → ℝ) :
    R.liftV (-u_r) = -R.liftV u_r := by
  simp [liftV_def, mulVec_neg]

@[simp] lemma liftV_smul {F : FOMData} (R : RBData F) (c : ℝ) (u_r : Fin R.n_V → ℝ) :
    R.liftV (c • u_r) = c • R.liftV u_r := by
  simp [liftV_def, mulVec_smul]

lemma liftV_zetaStep {F : FOMData} (R : RBData F) (ζ : ℝ) (u₀ u₁ : Fin R.n_V → ℝ) :
    R.liftV (zetaStep ζ u₀ u₁) = zetaStep ζ (R.liftV u₀) (R.liftV u₁) := by
  simp [zetaStep_def]

@[simp] lemma projQ_zero (F : FOMData) (R : RBData F) : projQ F R 0 = 0 := by
  ext i; simp [projQ_def]

@[simp] lemma projQ_add (F : FOMData) (R : RBData F) (q₁ q₂ : Q_h F.N_Q) :
    projQ F R (q₁ + q₂) = projQ F R q₁ + projQ F R q₂ := by
  ext i; simp [projQ_def, mulVec_add]

@[simp] lemma projQ_sub (F : FOMData) (R : RBData F) (q₁ q₂ : Q_h F.N_Q) :
    projQ F R (q₁ - q₂) = projQ F R q₁ - projQ F R q₂ := by
  ext i; simp [projQ_def, mulVec_sub]

@[simp] lemma projQ_neg (F : FOMData) (R : RBData F) (q : Q_h F.N_Q) :
    projQ F R (-q) = -projQ F R q := by
  ext i; simp [projQ_def, mulVec_neg]

@[simp] lemma projQ_smul (F : FOMData) (R : RBData F) (c : ℝ) (q : Q_h F.N_Q) :
    projQ F R (c • q) = c • projQ F R q := by
  ext i; simp [projQ_def, mulVec_smul]

@[simp] lemma projV_zero (F : FOMData) (R : RBData F) : projV F R 0 = 0 := by
  simp [projV_def]

@[simp] lemma projV_add (F : FOMData) (R : RBData F) (u₁ u₂ : Fin F.N_V → ℝ) :
    projV F R (u₁ + u₂) = projV F R u₁ + projV F R u₂ := by
  simp [projV_def, mulVec_add]

@[simp] lemma projV_sub (F : FOMData) (R : RBData F) (u₁ u₂ : Fin F.N_V → ℝ) :
    projV F R (u₁ - u₂) = projV F R u₁ - projV F R u₂ := by
  simp [projV_def, mulVec_sub]

@[simp] lemma projV_neg (F : FOMData) (R : RBData F) (u : Fin F.N_V → ℝ) :
    projV F R (-u) = -projV F R u := by
  simp [projV_def, mulVec_neg]

@[simp] lemma projV_smul (F : FOMData) (R : RBData F) (c : ℝ) (u : Fin F.N_V → ℝ) :
    projV F R (c • u) = c • projV F R u := by
  simp [projV_def, mulVec_smul]

/-- Continuous linear parameter-lifting operator `liftQCLM R : Q_h R.n_Q →L[ℝ] Q_h F.N_Q`. -/
def liftQCLM {F : FOMData} (R : RBData F) : Q_h R.n_Q →L[ℝ] Q_h F.N_Q :=
  (Matrix.toEuclideanLin R.Ψ_Q).toContinuousLinearMap

@[simp] lemma liftQCLM_apply {F : FOMData} (R : RBData F) (q_r : Q_h R.n_Q) :
    liftQCLM R q_r = R.liftQ q_r := by
  ext i; simp [liftQCLM, liftQ_def]

/-- Continuous linear parameter-projection operator `projQCLM F R : Q_h F.N_Q →L[ℝ] Q_h R.n_Q`. -/
def projQCLM (F : FOMData) (R : RBData F) : Q_h F.N_Q →L[ℝ] Q_h R.n_Q :=
  (Matrix.toEuclideanLin (R.Ψ_Qᵀ * F.M_Q)).toContinuousLinearMap

@[simp] lemma projQCLM_apply (F : FOMData) (R : RBData F) (q : Q_h F.N_Q) :
    projQCLM F R q = projQ F R q := by
  ext i; simp [projQCLM, projQ_def, mulVec_mulVec]

lemma continuous_liftQ {F : FOMData} (R : RBData F) : Continuous R.liftQ := by
  simpa only [funext (liftQCLM_apply R)] using (liftQCLM R).continuous

lemma continuous_projQ (F : FOMData) (R : RBData F) : Continuous (projQ F R) := by
  simpa only [funext (projQCLM_apply F R)] using (projQCLM F R).continuous

/-- Retraction identity `projV F R (R.liftV u_r) = u_r` under `IsOrthonormalRB F R`. -/
theorem projV_liftV {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (u_r : Fin R.n_V → ℝ) :
    projV F R (R.liftV u_r) = u_r := by
  rw [projV_def, liftV_def, mulVec_mulVec, mulVec_mulVec,
    (isOrthonormalRB_iff F R).mp hR |>.1, one_mulVec]

/-- Retraction identity `projQ F R (R.liftQ q_r) = q_r` under `IsOrthonormalRB F R`. -/
theorem projQ_liftQ {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (q_r : Q_h R.n_Q) :
    projQ F R (R.liftQ q_r) = q_r := by
  ext i
  have h := congr_fun (show (R.Ψ_Qᵀ * F.M_Q * R.Ψ_Q) *ᵥ q_r.ofLp = q_r.ofLp by
    rw [(isOrthonormalRB_iff F R).mp hR |>.2, one_mulVec]) i
  simpa only [ofLp_projQ, ofLp_liftQ, mulVec_mulVec, Matrix.mul_assoc] using h

/-- Injectivity of `R.Ψ_V.mulVec` under `IsOrthonormalRB F R`. -/
theorem mulVec_Ψ_V_injective {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R) :
    Function.Injective R.Ψ_V.mulVec := fun u₁ u₂ h ↦ by
  rw [← projV_liftV hR u₁, ← projV_liftV hR u₂, liftV_def, liftV_def, h]

/-- Injectivity of `R.liftV` under `IsOrthonormalRB F R`. -/
theorem liftV_injective {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R) :
    Function.Injective R.liftV :=
  mulVec_Ψ_V_injective hR

/-- Injectivity of `R.liftQ` under `IsOrthonormalRB F R`. -/
theorem liftQ_injective {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R) :
    Function.Injective R.liftQ := fun q₁ q₂ h ↦ by
  rw [← projQ_liftQ hR q₁, ← projQ_liftQ hR q₂, h]

/-- Exact reproduction `R.liftV (projV F R u) = u` for `u ∈ Set.range R.liftV`. -/
theorem liftV_projV_of_mem_range {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    {u : Fin F.N_V → ℝ} (hu : u ∈ Set.range R.liftV) :
    R.liftV (projV F R u) = u := by
  obtain ⟨u_r, rfl⟩ := hu
  rw [projV_liftV hR]

/-- Exact reproduction `R.liftQ (projQ F R q) = q` for `q ∈ Set.range R.liftQ`. -/
theorem liftQ_projQ_of_mem_range {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    {q : Q_h F.N_Q} (hq : q ∈ Set.range R.liftQ) :
    R.liftQ (projQ F R q) = q := by
  obtain ⟨q_r, rfl⟩ := hq
  rw [projQ_liftQ hR]

private lemma mInner_one_eq_inner {n : ℕ} (q₁ q₂ : Q_h n) :
    mInner (1 : Matrix (Fin n) (Fin n) ℝ) q₁.ofLp q₂.ofLp = ⟪q₁, q₂⟫_ℝ := by
  rw [mInner_def, one_mulVec, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mInner_conj_matrix {N n : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (Ψ : Matrix (Fin N) (Fin n) ℝ) (x y : Fin n → ℝ) :
    mInner (Ψᵀ * M * Ψ) x y = mInner M (Ψ *ᵥ x) (Ψ *ᵥ y) := by
  rw [mInner_def, mInner_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

/-- Gram-inner-product isometry `⟨\Psi_Q q₁, \Psi_Q q₂⟩_{M_Q} = ⟪q₁, q₂⟫_ℝ` under
`IsOrthonormalRB F R`. -/
theorem mInner_M_Q_liftQ {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (q₁ q₂ : Q_h R.n_Q) :
    mInner F.M_Q (R.liftQ q₁).ofLp (R.liftQ q₂).ofLp = ⟪q₁, q₂⟫_ℝ := by
  rw [ofLp_liftQ, ofLp_liftQ, ← mInner_conj_matrix, (isOrthonormalRB_iff F R).mp hR |>.2,
    mInner_one_eq_inner]

/-- Gram-norm isometry `\|\Psi_Q q_r\|_{M_Q}^2 = ‖q_r‖^2` under `IsOrthonormalRB F R`. -/
theorem mNormSq_M_Q_liftQ_eq_norm_sq {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (q_r : Q_h R.n_Q) :
    mNormSq F.M_Q (R.liftQ q_r).ofLp = ‖q_r‖ ^ 2 := by
  rw [mNormSq_def, mInner_M_Q_liftQ hR, real_inner_self_eq_norm_sq]

/-- State Gram-inner-product isometry `⟨\Psi_V u₁, \Psi_V u₂⟩_{M_V} = u₁ ⬝ᵥ u₂` under
`IsOrthonormalRB F R`. -/
theorem mInner_M_V_liftV {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (u₁ u₂ : Fin R.n_V → ℝ) :
    mInner F.M_V (R.liftV u₁) (R.liftV u₂) = dotProduct u₁ u₂ := by
  rw [liftV_def, liftV_def, ← mInner_conj_matrix, (isOrthonormalRB_iff F R).mp hR |>.1,
    mInner_def, one_mulVec]

/-- State Gram-norm isometry `\|\Psi_V u_r\|_{M_V}^2 = u_r ⬝ᵥ u_r` under `IsOrthonormalRB F R`. -/
theorem mNormSq_M_V_liftV {F : FOMData} {R : RBData F} (hR : IsOrthonormalRB F R)
    (u_r : Fin R.n_V → ℝ) :
    mNormSq F.M_V (R.liftV u_r) = dotProduct u_r u_r := by
  rw [mNormSq_def, mInner_M_V_liftV hR]

end ReducedSpaces

/-! ### 2. Reduced Matrices & Offline--Online Affine Decomposition -/

section ReducedOperators

private lemma posDef_one_fin {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine .of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ ?_
  simp only [star_trivial, one_mulVec]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 :=
    by_contra fun h ↦ hx (funext fun i ↦ by_contra fun hi ↦ h ⟨i, hi⟩)
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma isSymm_conj_matrix {N n : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm)
    (Ψ : Matrix (Fin N) (Fin n) ℝ) : (Ψᵀ * M * Ψ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM.eq, Matrix.mul_assoc]

private lemma posSemidef_conj_matrix {N n : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (Ψ : Matrix (Fin N) (Fin n) ℝ) : (Ψᵀ * M * Ψ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_conj_matrix
      (isHermitian_iff_isSymm.mp hM.isHermitian) Ψ)) fun x ↦ ?_
  have hx := mNormSq_nonneg hM (Ψ *ᵥ x)
  rwa [mNormSq_def, ← mInner_conj_matrix, mInner_def] at hx

private lemma posDef_conj_matrix {N n : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {Ψ : Matrix (Fin N) (Fin n) ℝ} (hinj : Function.Injective Ψ.mulVec) :
    (Ψᵀ * M * Ψ).PosDef := by
  refine .of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_conj_matrix
      (isHermitian_iff_isSymm.mp hM.isHermitian) Ψ)) fun x hx ↦ ?_
  have hΨx : Ψ *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by rw [h0, mulVec_zero]))
  have hpos := mNormSq_pos hM hΨx
  rw [mNormSq_def, ← mInner_conj_matrix, mInner_def] at hpos
  simpa only [star_trivial] using hpos

/-- Reduced `L^2` pivot mass matrix `M_{H,r} := \Psi_V^\top M_H \Psi_V` (`main.tex:824`). -/
def M_Hr (F : FOMData) (R : RBData F) : Matrix (Fin R.n_V) (Fin R.n_V) ℝ :=
  R.Ψ_Vᵀ * F.M_H * R.Ψ_V

lemma M_Hr_def (F : FOMData) (R : RBData F) : M_Hr F R = R.Ψ_Vᵀ * F.M_H * R.Ψ_V := by rfl

/-- Symmetry of `M_Hr F R` when `F.M_H` is symmetric. -/
theorem M_Hr_isSymm {F : FOMData} (hMH : F.M_H.IsSymm) (R : RBData F) :
    (M_Hr F R).IsSymm :=
  isSymm_conj_matrix hMH R.Ψ_V

/-- Positive-semidefiniteness of `M_Hr F R` when `F.M_H` is positive-semidefinite. -/
theorem M_Hr_posSemidef {F : FOMData} (hMH : F.M_H.PosSemidef) (R : RBData F) :
    (M_Hr F R).PosSemidef :=
  posSemidef_conj_matrix hMH R.Ψ_V

/-- Positive-definiteness of `M_Hr F R` when `F.M_H` is positive-definite and `\Psi_V` has
linearly independent columns. -/
theorem M_Hr_posDef_of_injective {F : FOMData} (hMH : F.M_H.PosDef) {R : RBData F}
    (hinj : Function.Injective R.Ψ_V.mulVec) :
    (M_Hr F R).PosDef :=
  posDef_conj_matrix hMH hinj

/-- Positive-definiteness of `M_Hr F R` under `F.M_H.PosDef` and `IsOrthonormalRB F R`. -/
theorem M_Hr_posDef {F : FOMData} (hMH : F.M_H.PosDef) {R : RBData F}
    (hR : IsOrthonormalRB F R) :
    (M_Hr F R).PosDef :=
  M_Hr_posDef_of_injective hMH (mulVec_Ψ_V_injective hR)

/-- Reduced baseline stiffness block `A_{r,0} := \Psi_V^\top A_{h,0} \Psi_V` (`main.tex:832`). -/
def A_r0 (F : FOMData) (R : RBData F) : Matrix (Fin R.n_V) (Fin R.n_V) ℝ :=
  R.Ψ_Vᵀ * F.A₀ * R.Ψ_V

/-- Precomputed offline reduced directional stiffness block
`A_{r,j} := \Psi_V^\top A_h(\tilde{q}_j) \Psi_V - A_{r,0}` (`main.tex:834`). -/
def A_rj (F : FOMData) (R : RBData F) (j : Fin R.n_Q) : Matrix (Fin R.n_V) (Fin R.n_V) ℝ :=
  R.Ψ_Vᵀ * A_h F (fun p ↦ R.Ψ_Q p j) * R.Ψ_V - A_r0 F R

/-- Online reduced affine stiffness operator
`A_r(q_r) := A_{r,0} + \sum_{j=1}^{n_Q} q_{r,j} A_{r,j}` (`main.tex:828`). -/
def A_r (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) : Matrix (Fin R.n_V) (Fin R.n_V) ℝ :=
  A_r0 F R + ∑ j : Fin R.n_Q, q_r j • A_rj F R j

lemma A_r0_def (F : FOMData) (R : RBData F) : A_r0 F R = R.Ψ_Vᵀ * F.A₀ * R.Ψ_V := by rfl

lemma A_rj_def (F : FOMData) (R : RBData F) (j : Fin R.n_Q) :
    A_rj F R j = R.Ψ_Vᵀ * A_h F (fun p ↦ R.Ψ_Q p j) * R.Ψ_V - A_r0 F R := by rfl

lemma A_r_def (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    A_r F R q_r = A_r0 F R + ∑ j : Fin R.n_Q, q_r j • A_rj F R j := by rfl

@[simp] lemma A_r_zero (F : FOMData) (R : RBData F) : A_r F R 0 = A_r0 F R := by
  simp [A_r_def]

/-- Expansion of the offline reduced stiffness block `A_{r,j}` in terms of the full-order affine
blocks `F.Ap p`. -/
theorem A_rj_eq_sum (F : FOMData) (R : RBData F) (j : Fin R.n_Q) :
    A_rj F R j = ∑ p : Fin F.N_Q, R.Ψ_Q p j • (R.Ψ_Vᵀ * F.Ap p * R.Ψ_V) := by
  rw [A_rj_def, A_r0_def, A_h_def, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left,
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Offline--online decomposition identity**: the online affine combination `A_r(q_r)` coincides
with the Galerkin projection `\Psi_V^\top A_h(\Psi_Q q_r) \Psi_V` (`main.tex:828-836`). -/
theorem A_r_eq_projected_A_h (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    A_r F R q_r = R.Ψ_Vᵀ * A_h F (R.Ψ_Q *ᵥ q_r) * R.Ψ_V := by
  rw [A_r_def, A_r0_def, A_h_def, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp_rw [A_rj_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_smul]
  refine congrArg (· • (R.Ψ_Vᵀ * F.Ap p * R.Ψ_V)) ?_
  simp only [mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Symmetry of `A_{r,0}` when `F.A₀` is symmetric. -/
theorem A_r0_isSymm {F : FOMData} (hA₀ : F.A₀.IsSymm) (R : RBData F) :
    (A_r0 F R).IsSymm :=
  isSymm_conj_matrix hA₀ R.Ψ_V

/-- Symmetry of `A_{r,j}` when all directional stiffness blocks `F.Ap p` are symmetric. -/
theorem A_rj_isSymm {F : FOMData} (hAp : ∀ p, (F.Ap p).IsSymm) (R : RBData F) (j : Fin R.n_Q) :
    (A_rj F R j).IsSymm := by
  rw [A_rj_eq_sum, IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [transpose_smul, (isSymm_conj_matrix (hAp p) R.Ψ_V).eq]

/-- Symmetry of `A_r(q_r)` when `A_h(\Psi_Q q_r)` is symmetric. -/
theorem A_r_isSymm {F : FOMData} {R : RBData F} {q_r : Fin R.n_Q → ℝ}
    (hA : (A_h F (R.Ψ_Q *ᵥ q_r)).IsSymm) :
    (A_r F R q_r).IsSymm := by
  rw [A_r_eq_projected_A_h]
  exact isSymm_conj_matrix hA R.Ψ_V

/-- Positive-semidefiniteness of `A_r(q_r)` when `A_h(\Psi_Q q_r)` is positive-semidefinite. -/
theorem A_r_posSemidef {F : FOMData} {R : RBData F} {q_r : Fin R.n_Q → ℝ}
    (hA : (A_h F (R.Ψ_Q *ᵥ q_r)).PosSemidef) :
    (A_r F R q_r).PosSemidef := by
  rw [A_r_eq_projected_A_h]
  exact posSemidef_conj_matrix hA R.Ψ_V

/-- Positive-definiteness of `A_r(q_r)` when `A_h(\Psi_Q q_r)` is positive-definite and `\Psi_V`
has linearly independent columns. -/
theorem A_r_posDef_of_injective {F : FOMData} {R : RBData F} {q_r : Fin R.n_Q → ℝ}
    (hA : (A_h F (R.Ψ_Q *ᵥ q_r)).PosDef) (hinj : Function.Injective R.Ψ_V.mulVec) :
    (A_r F R q_r).PosDef := by
  rw [A_r_eq_projected_A_h]
  exact posDef_conj_matrix hA hinj

/-- Positive-definiteness of `A_r(q_r)` under `(A_h F (R.Ψ_Q *ᵥ q_r)).PosDef` and
`IsOrthonormalRB F R`. -/
theorem A_r_posDef {F : FOMData} {R : RBData F} {q_r : Fin R.n_Q → ℝ}
    (hA : (A_h F (R.Ψ_Q *ᵥ q_r)).PosDef) (hR : IsOrthonormalRB F R) :
    (A_r F R q_r).PosDef :=
  A_r_posDef_of_injective hA (mulVec_Ψ_V_injective hR)

end ReducedOperators

/-! ### 3. Reduced Primal, Adjoint, Linearized Systems, Objectives & ROM-IRGNM -/

section ReducedModelAndIRGNM

/-- Embedding of the reduced-order model `(F, R)` as a lower-dimensional `FOMData` instance
(`main.tex:823-855`). -/
abbrev romAsFOM (F : FOMData) (R : RBData F) : FOMData where
  N_Q := R.n_Q
  N_V := R.n_V
  N_C := F.N_C
  K := F.K
  dt := F.dt
  ζ := F.ζ
  ρ := F.ρ
  M_Q := 1
  M_H := M_Hr F R
  M_V := 1
  M_C := F.M_C
  C_mat := F.C_mat * R.Ψ_V
  A₀ := A_r0 F R
  Ap := A_rj F R
  u₀ := R.u0_r
  v₀ := R.v0_r
  l_h := fun k ↦ R.Ψ_Vᵀ *ᵥ F.l_h k
  y_h_delta := F.y_h_delta

/-- The affine stiffness operator of `romAsFOM F R` equals `A_r F R`. -/
@[simp] theorem A_h_romAsFOM (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    A_h (romAsFOM F R) q_r = A_r F R q_r := by
  rw [A_h_def, A_r_def]

/-- The effective `\zeta`-scheme matrix `S_r(q_r, \chi)` of `romAsFOM F R` equals the Galerkin
projection `\Psi_V^\top S_h(\Psi_Q q_r, \chi) \Psi_V` (`main.tex:850`). -/
theorem S_h_romAsFOM (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) (χ : ℝ) :
    S_h (romAsFOM F R) q_r χ = R.Ψ_Vᵀ * S_h F (R.Ψ_Q *ᵥ q_r) χ * R.Ψ_V := by
  rw [S_h_def, S_h_def, A_h_romAsFOM, A_r_eq_projected_A_h]
  dsimp only [romAsFOM]
  rw [M_Hr_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]

lemma fomPrimalForcing_romAsFOM (F : FOMData) (R : RBData F) (k : Fin F.K) :
    fomPrimalForcing (romAsFOM F R) k = R.Ψ_Vᵀ *ᵥ fomPrimalForcing F k := by
  rw [fomPrimalForcing_def, fomPrimalForcing_def, zetaStep_def, zetaStep_def,
    mulVec_add, mulVec_smul, mulVec_smul]

/-- Inheritance of `IsWellPosedFOM` by `romAsFOM F R` when `\Psi_V` has linearly independent
columns. -/
theorem isWellPosedFOM_romAsFOM_of_injective {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hinj : Function.Injective R.Ψ_V.mulVec) :
    IsWellPosedFOM (romAsFOM F R) := by
  obtain ⟨hK, hdt, hζ, hρ, _, hMH, _, hMC, hA₀, hAp⟩ := (isWellPosedFOM_def F).mp hF
  exact (isWellPosedFOM_def (romAsFOM F R)).mpr
    ⟨hK, hdt, hζ, hρ, posDef_one_fin, M_Hr_posDef_of_injective hMH hinj,
      posDef_one_fin, hMC, A_r0_isSymm hA₀ R, A_rj_isSymm hAp R⟩

/-- Inheritance of `IsWellPosedFOM` by `romAsFOM F R` under `IsOrthonormalRB F R`. -/
theorem isWellPosedFOM_romAsFOM {F : FOMData} (hF : IsWellPosedFOM F) {R : RBData F}
    (hR : IsOrthonormalRB F R) :
    IsWellPosedFOM (romAsFOM F R) :=
  isWellPosedFOM_romAsFOM_of_injective hF (mulVec_Ψ_V_injective hR)

/-- Reduced admissible parameter set
`Q_{\mathrm{ad},r} := \{q_r \in Q_r \mid \Psi_Q q_r \in Q_{\mathrm{ad},h}\}`
(`\eqref{eq:def_reduced_admissiable_set}`, `main.tex:859-865`). -/
def Qad_r (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q)) : Set (Q_h R.n_Q) :=
  {q_r | R.liftQ q_r ∈ Qad_h}

lemma Qad_r_def (F : FOMData) (R : RBData F) (Qad_h : Set (Q_h F.N_Q)) :
    Qad_r F R Qad_h = {q_r | R.liftQ q_r ∈ Qad_h} := by rfl

@[simp] lemma mem_Qad_r_iff {F : FOMData} {R : RBData F} {Qad_h : Set (Q_h F.N_Q)}
    {q_r : Q_h R.n_Q} :
    q_r ∈ Qad_r F R Qad_h ↔ R.liftQ q_r ∈ Qad_h := by rfl

/-- Closedness of `Qad_r F R Qad_h` when `Qad_h` is closed. -/
theorem isClosed_Qad_r {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hclosed : IsClosed Qad_h) :
    IsClosed (Qad_r F R Qad_h) :=
  hclosed.preimage (continuous_liftQ R)

/-- Convexity of `Qad_r F R Qad_h` when `Qad_h` is convex. -/
theorem convex_Qad_r {F : FOMData} (R : RBData F) {Qad_h : Set (Q_h F.N_Q)}
    (hconv : Convex ℝ Qad_h) :
    Convex ℝ (Qad_r F R Qad_h) := by
  have heq : Qad_r F R Qad_h = (liftQCLM R).toLinearMap ⁻¹' Qad_h := by
    ext q_r; simp [Qad_r_def]
  rw [heq]
  exact hconv.linear_preimage (liftQCLM R).toLinearMap

/-- Compactness of `Qad_r F R Qad_h` when `Qad_h` is compact and `IsOrthonormalRB F R` holds. -/
theorem isCompact_Qad_r {F : FOMData} {R : RBData F} {Qad_h : Set (Q_h F.N_Q)}
    (hcomp : IsCompact Qad_h) (hR : IsOrthonormalRB F R) :
    IsCompact (Qad_r F R Qad_h) := by
  have hclosed : IsClosed (Qad_r F R Qad_h) := isClosed_Qad_r R hcomp.isClosed
  have hsub : Qad_r F R Qad_h ⊆ projQ F R '' Qad_h := fun q_r hq ↦
    ⟨R.liftQ q_r, hq, projQ_liftQ hR q_r⟩
  have hbdd : Bornology.IsBounded (Qad_r F R Qad_h) :=
    (hcomp.image (continuous_projQ F R)).isBounded.subset hsub
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Inheritance of `IsAdmissibleFOMSet` by `(romAsFOM F R, Qad_r F R Qad_h)` when `Qad_r` is
nonempty and `IsOrthonormalRB F R` holds. -/
theorem isAdmissibleFOMSet_romAsFOM {F : FOMData} {R : RBData F} {Qad_h : Set (Q_h F.N_Q)}
    (hne : (Qad_r F R Qad_h).Nonempty) (hQad : IsAdmissibleFOMSet F Qad_h)
    (hR : IsOrthonormalRB F R) :
    IsAdmissibleFOMSet (romAsFOM F R) (Qad_r F R Qad_h) := by
  obtain ⟨_, hclosed, hconv, hpd⟩ := (isAdmissibleFOMSet_def F Qad_h).mp hQad
  refine (isAdmissibleFOMSet_def (romAsFOM F R) (Qad_r F R Qad_h)).mpr
    ⟨hne, isClosed_Qad_r R hclosed, convex_Qad_r R hconv, fun q_r hq ↦ ?_⟩
  rw [A_h_romAsFOM]
  exact A_r_posDef (hpd (R.liftQ q_r) hq) hR

/-- Reduced primal displacement trajectory `u_r(q_r)` in `\mathbb{R}^{n_V}`
(`\eqref{eq:ROM_primal_PDE_system}`). -/
def romPrimalU (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomPrimalU (romAsFOM F R) q_r

/-- Reduced primal velocity trajectory `\dot{u}_r(q_r)` in `\mathbb{R}^{n_V}`
(`\eqref{eq:ROM_primal_PDE_system}`). -/
def romPrimalV (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomPrimalV (romAsFOM F R) q_r

/-- Full-order lifted reduced displacement trajectory `\Psi_V u_r^k(q_r) \in \mathbb{R}^{N_V}`. -/
def romLiftedU (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    Fin F.N_V → ℝ :=
  R.liftV (romPrimalU F R q_r.ofLp k)

/-- Full-order lifted reduced velocity trajectory `\Psi_V \dot{u}_r^k(q_r) \in \mathbb{R}^{N_V}`. -/
def romLiftedV (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    Fin F.N_V → ℝ :=
  R.liftV (romPrimalV F R q_r.ofLp k)

lemma romPrimalU_def (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    romPrimalU F R q_r = fomPrimalU (romAsFOM F R) q_r := by rfl

lemma romPrimalV_def (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    romPrimalV F R q_r = fomPrimalV (romAsFOM F R) q_r := by rfl

lemma romLiftedU_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    romLiftedU F R q_r k = R.liftV (romPrimalU F R q_r.ofLp k) := by rfl

lemma romLiftedV_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (k : Fin (F.K + 1)) :
    romLiftedV F R q_r k = R.liftV (romPrimalV F R q_r.ofLp k) := by rfl

@[simp] lemma romPrimalU_zero (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    romPrimalU F R q_r 0 = R.u0_r := by
  rw [romPrimalU_def, fomPrimalU_zero]

@[simp] lemma romPrimalV_zero (F : FOMData) (R : RBData F) (q_r : Fin R.n_Q → ℝ) :
    romPrimalV F R q_r 0 = R.v0_r := by
  rw [romPrimalV_def, fomPrimalV_zero]

@[simp] lemma romLiftedU_zero (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romLiftedU F R q_r 0 = R.liftV R.u0_r := by
  rw [romLiftedU_def, romPrimalU_zero]

@[simp] lemma romLiftedV_zero (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romLiftedV F R q_r 0 = R.liftV R.v0_r := by
  rw [romLiftedV_def, romPrimalV_zero]

/-- Unique solvability of the reduced primal `\zeta`-scheme (`\eqref{eq:ROM_primal_PDE_system}`). -/
theorem existsUnique_romPrimal {F : FOMData} (hdt : 0 < F.dt) (hρ : 0 < F.ρ) (hMH : F.M_H.PosDef)
    (hζ : 0 ≤ F.ζ) {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef) :
    ∃! uv : (Fin (F.K + 1) → (Fin R.n_V → ℝ)) × (Fin (F.K + 1) → (Fin R.n_V → ℝ)),
      IsFOMPrimalODE (romAsFOM F R) q_r uv.1 uv.2 := by
  refine existsUnique_fomPrimal (F := romAsFOM F R) hdt hρ (M_Hr_posDef hMH hR) hζ ?_
  rw [A_h_romAsFOM]
  exact A_r_posSemidef hAq

/-- Kinematic velocity--displacement `\zeta`-step relation for the lifted reduced trajectory
`(romLiftedU, romLiftedV)`. -/
theorem romLifted_vel_disp_step {F : FOMData} (hdt : F.dt ≠ 0) (R : RBData F)
    {q_r : Q_h R.n_Q} (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    (1 / F.dt) • (romLiftedU F R q_r k.succ - romLiftedU F R q_r k.castSucc) =
      zetaStep F.ζ (romLiftedV F R q_r k.castSucc) (romLiftedV F R q_r k.succ) := by
  have hode := isFOMPrimalODE_fomPrimal (F := romAsFOM F R) hdt hS
  rw [isFOMPrimalODE_iff, isPrimalODE_iff] at hode
  have h2 := (hode.2.2 k).2
  simp only [romLiftedU_def, romLiftedV_def, romPrimalU_def, romPrimalV_def,
    ← liftV_sub, ← liftV_smul, ← liftV_zetaStep, h2]

/-- **Galerkin orthogonality** of the full-order primal residual of `(romLiftedU, romLiftedV)`
against the reduced state basis `\Psi_V`. -/
theorem romPrimal_galerkin_orthogonality {F : FOMData} (hdt : F.dt ≠ 0) (R : RBData F)
    {q_r : Q_h R.n_Q} (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (k : Fin F.K) :
    R.Ψ_Vᵀ *ᵥ ((F.ρ / F.dt) • F.M_H *ᵥ (romLiftedV F R q_r k.succ -
        romLiftedV F R q_r k.castSucc) +
      A_h F (R.liftQ q_r).ofLp *ᵥ zetaStep F.ζ (romLiftedU F R q_r k.castSucc)
        (romLiftedU F R q_r k.succ) -
      fomPrimalForcing F k) = 0 := by
  have hode := isFOMPrimalODE_fomPrimal (F := romAsFOM F R) hdt hS
  rw [isFOMPrimalODE_iff, isPrimalODE_iff] at hode
  have h1 := (hode.2.2 k).1
  rw [A_h_romAsFOM, A_r_eq_projected_A_h, fomPrimalForcing_romAsFOM] at h1
  dsimp only [romAsFOM] at h1
  rw [M_Hr_def] at h1
  rw [romLiftedU_def, romLiftedU_def, romLiftedV_def, romLiftedV_def, romPrimalU_def,
    romPrimalV_def, ofLp_liftQ, ← liftV_sub, ← liftV_zetaStep, liftV_def, liftV_def,
    mulVec_sub, mulVec_add, mulVec_smul]
  simp only [← mulVec_mulVec] at h1 ⊢
  exact sub_eq_zero.mpr h1

/-- Reduced misfit objective `J_r(q_r)` (`\eqref{eq:J_r}`, `main.tex:870-873`). -/
def romJ (F : FOMData) (R : RBData F) : Q_h R.n_Q → ℝ :=
  fomJ (romAsFOM F R)

/-- Reduced observation Gram matrix `C_r := \Psi_V^\top C^\top M_C C \Psi_V` (`main.tex:876`). -/
def C_r (F : FOMData) (R : RBData F) : Matrix (Fin R.n_V) (Fin R.n_V) ℝ :=
  R.Ψ_Vᵀ * (F.C_matᵀ * F.M_C * F.C_mat) * R.Ψ_V

/-- Precomputed reduced observation-data vector
`(Cy^\delta)_r^k := \Psi_V^\top C^\top M_C y_h^{\delta,k}` (`main.tex:876`). -/
def Cy_delta_r (F : FOMData) (R : RBData F) (k : Fin (F.K + 1)) : Fin R.n_V → ℝ :=
  R.Ψ_Vᵀ *ᵥ (F.C_matᵀ *ᵥ (F.M_C *ᵥ F.y_h_delta k))

lemma romJ_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romJ F R q_r = fomJ (romAsFOM F R) q_r := by rfl

lemma C_r_def (F : FOMData) (R : RBData F) :
    C_r F R = R.Ψ_Vᵀ * (F.C_matᵀ * F.M_C * F.C_mat) * R.Ψ_V := by rfl

lemma Cy_delta_r_def (F : FOMData) (R : RBData F) (k : Fin (F.K + 1)) :
    Cy_delta_r F R k = R.Ψ_Vᵀ *ᵥ (F.C_matᵀ *ᵥ (F.M_C *ᵥ F.y_h_delta k)) := by rfl

/-- Representation of `romJ F R q_r` as the `M_C`-misfit of the lifted state `romLiftedU`. -/
theorem romJ_eq_lifted_misfit (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romJ F R q_r = (F.dt / 2) * ∑ k : Fin F.K,
      mNormSq F.M_C (F.C_mat *ᵥ romLiftedU F R q_r k.succ - F.y_h_delta k.succ) := by
  rw [romJ_def, fomJ_def]
  refine congrArg ((F.dt / 2) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [fomMisfit_def, romLiftedU_def, liftV_def, romPrimalU_def, mulVec_mulVec]

/-- Online quadratic expansion of `J_r(q_r)` in reduced coordinates (`\eqref{eq:J_r}`). -/
theorem romJ_eq_quadratic_expansion {F : FOMData} (hMC : F.M_C.IsSymm) (R : RBData F)
    (q_r : Q_h R.n_Q) :
    romJ F R q_r = F.dt * ∑ k : Fin F.K, (1 / 2) * mNormSq F.M_C (F.y_h_delta k.succ) +
      F.dt * ∑ k : Fin F.K, ((1 / 2) * mNormSq (C_r F R) (romPrimalU F R q_r.ofLp k.succ) -
        dotProduct (romPrimalU F R q_r.ofLp k.succ) (Cy_delta_r F R k.succ)) := by
  rw [romJ_def, fomJ_eq_quadratic_expansion (F := romAsFOM F R) hMC q_r]
  have hCr : (F.C_mat * R.Ψ_V)ᵀ * F.M_C * (F.C_mat * R.Ψ_V) = C_r F R := by
    rw [C_r_def, transpose_mul]; simp only [Matrix.mul_assoc]
  have hCy : ∀ k : Fin F.K, (F.C_mat * R.Ψ_V)ᵀ *ᵥ F.M_C *ᵥ F.y_h_delta k.succ =
      Cy_delta_r F R k.succ := fun k ↦ by
    rw [Cy_delta_r_def, transpose_mul]; simp only [← mulVec_mulVec]
  simp only [hCr, hCy, romPrimalU_def]

/-- Reduced backward adjoint displacement trajectory `p_r(q_r) \in \mathbb{R}^{n_V}`. -/
def romAdjointP (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomAdjointP (romAsFOM F R) q_r

/-- Reduced backward adjoint velocity trajectory `\dot{p}_r(q_r) \in \mathbb{R}^{n_V}`. -/
def romAdjointW (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomAdjointW (romAsFOM F R) q_r

/-- Reduced discrete gradient `\nabla J_r(q_r) \in Q_r` (`main.tex:880`). -/
def romGradJ (F : FOMData) (R : RBData F) : Q_h R.n_Q → Q_h R.n_Q :=
  fomGradJ (romAsFOM F R)

lemma romAdjointP_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romAdjointP F R q_r = fomAdjointP (romAsFOM F R) q_r := by rfl

lemma romAdjointW_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romAdjointW F R q_r = fomAdjointW (romAsFOM F R) q_r := by rfl

lemma romGradJ_def (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romGradJ F R q_r = fomGradJ (romAsFOM F R) q_r := by rfl

@[simp] lemma romAdjointP_last (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romAdjointP F R q_r (Fin.last F.K) = 0 := by
  rw [romAdjointP_def, fomAdjointP_last]

@[simp] lemma romAdjointW_last (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) :
    romAdjointW F R q_r (Fin.last F.K) = 0 := by
  rw [romAdjointW_def, fomAdjointW_last]

lemma romGradJ_apply (F : FOMData) (R : RBData F) (q_r : Q_h R.n_Q) (j : Fin R.n_Q) :
    (romGradJ F R q_r).ofLp j = - ∑ k : Fin F.K, F.dt * dotProduct
      (zetaStep F.ζ (romAdjointP F R q_r k.succ) (romAdjointP F R q_r k.castSucc))
      (A_rj F R j *ᵥ zetaStep F.ζ (romPrimalU F R q_r.ofLp k.castSucc)
        (romPrimalU F R q_r.ofLp k.succ)) := by
  rw [romGradJ_def, fomGradJ_def]
  dsimp only [romAsFOM]
  have h1inv : (1 : Matrix (Fin R.n_Q) (Fin R.n_Q) ℝ)⁻¹ = 1 := by simp
  rw [h1inv, one_mulVec, fomGradJEuclid_def, ← romAdjointP_def, ← romPrimalU_def]

/-- Fréchet differentiability of `romJ F R` at `q_r` with Riesz gradient `romGradJ F R q_r`. -/
theorem hasFDerivAt_romJ {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0) (hMH : F.M_H.IsSymm)
    (hMC : F.M_C.IsSymm) (R : RBData F) {q_r : Q_h R.n_Q}
    (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) :
    HasFDerivAt (romJ F R) (innerSL ℝ (romGradJ F R q_r)) q_r := by
  obtain ⟨D, hD, _⟩ := hasFDerivAt_fomJ (F := romAsFOM F R) hdt hζ (M_Hr_isSymm hMH R) hMC hS
  have hDeq : D = innerSL ℝ (romGradJ F R q_r) := ContinuousLinearMap.ext fun d_r ↦ by
    have hm := mInner_fomGradJ_eq_fderiv (F := romAsFOM F R) hdt hζ posDef_one_fin
      (M_Hr_isSymm hMH R) hMC hS d_r
    rw [← hD.fderiv, ← hm]
    dsimp only [romAsFOM]
    rw [← romGradJ_def, mInner_one_eq_inner, innerSL_apply_apply]
  have hD' : HasFDerivAt (romJ F R) D q_r := by
    simpa only [funext (romJ_def F R)] using hD
  exact hDeq ▸ hD'

/-- Linearized reduced primal displacement trajectory `\tilde{u}_r(q_r, d_r)`. -/
def romLinPrimalU (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomLinPrimalU (romAsFOM F R) q_r d_r

/-- Linearized reduced primal velocity trajectory `\dot{\tilde{u}}_r(q_r, d_r)`. -/
def romLinPrimalV (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomLinPrimalV (romAsFOM F R) q_r d_r

/-- Linearized reduced backward adjoint displacement trajectory `\tilde{p}_r(q_r, d_r)`. -/
def romLinAdjointP (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomLinAdjointP (romAsFOM F R) q_r d_r

/-- Linearized reduced backward adjoint velocity trajectory `\dot{\tilde{p}}_r(q_r, d_r)`. -/
def romLinAdjointW (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
  fomLinAdjointW (romAsFOM F R) q_r d_r

/-- Tikhonov-regularized Gauss--Newton linearized reduced objective `\widetilde{J}_r`
(`main.tex:905-912`). -/
def romLinObjective (F : FOMData) (R : RBData F) :
    ℝ → Q_h R.n_Q → Q_h R.n_Q → Q_h R.n_Q → ℝ :=
  fomLinObjective (romAsFOM F R)

/-- Reduced gradient `\nabla_{d_r} \widetilde{J}_r(d_r; q_r, \alpha) \in Q_r`
(`main.tex:932`). -/
def romLinGrad (F : FOMData) (R : RBData F) :
    ℝ → Q_h R.n_Q → Q_h R.n_Q → Q_h R.n_Q → Q_h R.n_Q :=
  fomLinGrad (romAsFOM F R)

lemma romLinPrimalU_def (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinPrimalU F R q_r d_r = fomLinPrimalU (romAsFOM F R) q_r d_r := by rfl

lemma romLinPrimalV_def (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinPrimalV F R q_r d_r = fomLinPrimalV (romAsFOM F R) q_r d_r := by rfl

lemma romLinAdjointP_def (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinAdjointP F R q_r d_r = fomLinAdjointP (romAsFOM F R) q_r d_r := by rfl

lemma romLinAdjointW_def (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinAdjointW F R q_r d_r = fomLinAdjointW (romAsFOM F R) q_r d_r := by rfl

lemma romLinObjective_def (F : FOMData) (R : RBData F) (α : ℝ) (q0_r q_r d_r : Q_h R.n_Q) :
    romLinObjective F R α q0_r q_r d_r = fomLinObjective (romAsFOM F R) α q0_r q_r d_r := by rfl

lemma romLinGrad_def (F : FOMData) (R : RBData F) (α : ℝ) (q0_r q_r d_r : Q_h R.n_Q) :
    romLinGrad F R α q0_r q_r d_r = fomLinGrad (romAsFOM F R) α q0_r q_r d_r := by rfl

@[simp] lemma romLinPrimalU_zero (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinPrimalU F R q_r d_r 0 = 0 := by
  rw [romLinPrimalU_def, fomLinPrimalU_zero]

@[simp] lemma romLinPrimalV_zero (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinPrimalV F R q_r d_r 0 = 0 := by
  rw [romLinPrimalV_def, fomLinPrimalV_zero]

@[simp] lemma romLinAdjointP_last (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinAdjointP F R q_r d_r (Fin.last F.K) = 0 := by
  rw [romLinAdjointP_def, fomLinAdjointP_last]

@[simp] lemma romLinAdjointW_last (F : FOMData) (R : RBData F) (q_r d_r : Q_h R.n_Q) :
    romLinAdjointW F R q_r d_r (Fin.last F.K) = 0 := by
  rw [romLinAdjointW_def, fomLinAdjointW_last]

/-- Fréchet differentiability of `romLinObjective F R α q0_r q_r` with Riesz gradient
`romLinGrad F R α q0_r q_r d0_r`. -/
theorem hasFDerivAt_romLinObjective {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMH : F.M_H.IsSymm) (hMC : F.M_C.IsSymm) (R : RBData F) (α : ℝ)
    (q0_r q_r d0_r : Q_h R.n_Q) (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) :
    HasFDerivAt (romLinObjective F R α q0_r q_r)
      (innerSL ℝ (romLinGrad F R α q0_r q_r d0_r)) d0_r := by
  obtain ⟨D, hD, hDeq⟩ := hasFDerivAt_fomLinObjective (F := romAsFOM F R) hdt hζ posDef_one_fin
    (M_Hr_isSymm hMH R) hMC α q0_r q_r d0_r hS
  have hD_clm : D = innerSL ℝ (romLinGrad F R α q0_r q_r d0_r) :=
    ContinuousLinearMap.ext fun h ↦ by
      rw [hDeq h]
      dsimp only [romAsFOM]
      rw [← romLinGrad_def, mInner_one_eq_inner, innerSL_apply_apply]
  have hD' : HasFDerivAt (romLinObjective F R α q0_r q_r) D d0_r := by
    simpa only [funext (romLinObjective_def F R α q0_r q_r)] using hD
  exact hD_clm ▸ hD'

/-- Global optimality predicate for a reduced optimization problem
`\min_{q_r \in \Omega_r} J_r(q_r)` (`\eqref{prob:prob_ROM}`). -/
def IsROMMinimizer (F : FOMData) (R : RBData F) (Ω_r : Set (Q_h R.n_Q))
    (q_r : Q_h R.n_Q) : Prop :=
  IsFOMMinimizer (romAsFOM F R) Ω_r q_r

/-- Optimality predicate for the constrained ROM-IRGNM linearized subproblem
`\eqref{prob:lin_prob_rom}`. -/
def IsROMIRGNMMinimizer (F : FOMData) (R : RBData F) (Ω_r : Set (Q_h R.n_Q)) (α : ℝ)
    (q0_r q_r d_r : Q_h R.n_Q) : Prop :=
  IsFOMIRGNMMinimizer (romAsFOM F R) Ω_r α q0_r q_r d_r

/-- Inexact discrepancy-principle condition
`\theta J_r(q_r) \le 2 \widetilde{J}_r(d_r; q_r, 0) \le \Theta J_r(q_r)`
(`\eqref{eq:choice_of_alpha_ROM}`, `main.tex:926`). -/
def romAdaptiveAlphaCond (F : FOMData) (R : RBData F) (θ Θ : ℝ)
    (q0_r q_r d_r : Q_h R.n_Q) : Prop :=
  fomAdaptiveAlphaCond (romAsFOM F R) θ Θ q0_r q_r d_r

lemma isROMMinimizer_iff (F : FOMData) (R : RBData F) (Ω_r : Set (Q_h R.n_Q))
    (q_r : Q_h R.n_Q) :
    IsROMMinimizer F R Ω_r q_r ↔ q_r ∈ Ω_r ∧ ∀ q_r' ∈ Ω_r, romJ F R q_r ≤ romJ F R q_r' := by
  change IsFOMMinimizer (romAsFOM F R) Ω_r q_r ↔ _
  simpa only [romJ_def] using isFOMMinimizer_iff (romAsFOM F R) Ω_r q_r

lemma isROMIRGNMMinimizer_iff (F : FOMData) (R : RBData F) (Ω_r : Set (Q_h R.n_Q)) (α : ℝ)
    (q0_r q_r d_r : Q_h R.n_Q) :
    IsROMIRGNMMinimizer F R Ω_r α q0_r q_r d_r ↔
      q_r + d_r ∈ Ω_r ∧ ∀ d_r' : Q_h R.n_Q, q_r + d_r' ∈ Ω_r →
        romLinObjective F R α q0_r q_r d_r ≤ romLinObjective F R α q0_r q_r d_r' := by
  change IsFOMIRGNMMinimizer (romAsFOM F R) Ω_r α q0_r q_r d_r ↔ _
  simpa only [romLinObjective_def] using
    isFOMIRGNMMinimizer_iff (romAsFOM F R) Ω_r α q0_r q_r d_r

lemma romAdaptiveAlphaCond_iff (F : FOMData) (R : RBData F) (θ Θ : ℝ)
    (q0_r q_r d_r : Q_h R.n_Q) :
    romAdaptiveAlphaCond F R θ Θ q0_r q_r d_r ↔
      θ * romJ F R q_r ≤ 2 * romLinObjective F R 0 q0_r q_r d_r ∧
        2 * romLinObjective F R 0 q0_r q_r d_r ≤ Θ * romJ F R q_r := by
  change fomAdaptiveAlphaCond (romAsFOM F R) θ Θ q0_r q_r d_r ↔ _
  simpa only [romJ_def, romLinObjective_def] using
    fomAdaptiveAlphaCond_iff (romAsFOM F R) θ Θ q0_r q_r d_r

/-- Necessary variational inequality and projected-gradient criticality for a minimizer of
`romJ F R` over a closed convex reduced constraint set `Ω_r`. -/
theorem isROMMinimizer_criticality {F : FOMData} {R : RBData F} {Ω_r : Set (Q_h R.n_Q)}
    (hclosed : IsClosed Ω_r) (hconv : Convex ℝ Ω_r) (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMH : F.M_H.IsSymm) (hMC : F.M_C.IsSymm) {q_r : Q_h R.n_Q}
    (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ)) (hmin : IsROMMinimizer F R Ω_r q_r) :
    let g := romGradJ F R q_r
    (∀ y ∈ Ω_r, 0 ≤ ⟪g, y - q_r⟫_ℝ) ∧
      Optimization.metricProj Ω_r (q_r - g) = q_r ∧
      Optimization.projectedGradient Ω_r g q_r = 0 := by
  intro g
  have hmin' : IsFOMMinimizer (romAsFOM F R) Ω_r q_r := by
    rw [isFOMMinimizer_iff]; simpa only [romJ_def] using (isROMMinimizer_iff F R Ω_r q_r).mp hmin
  have hcrit := isFOMMinimizer_criticality (F := romAsFOM F R) hclosed hconv hdt hζ
    posDef_one_fin (M_Hr_isSymm hMH R) hMC hS hmin'
  dsimp only [romAsFOM] at hcrit
  have hg_eq : WithLp.toLp 2 ((1 : Matrix (Fin R.n_Q) (Fin R.n_Q) ℝ) *ᵥ
      (fomGradJ (romAsFOM F R) q_r).ofLp) = g := by
    rw [one_mulVec, WithLp.toLp_ofLp, ← romGradJ_def]
  simp only [hg_eq] at hcrit
  refine ⟨fun y hy ↦ ?_, hcrit.2.1, hcrit.2.2⟩
  have h1 := hcrit.1 y hy
  rwa [← romGradJ_def, mInner_one_eq_inner] at h1

/-- Necessary and sufficient KKT variational inequality and projected-gradient criticality for the
convex quadratic ROM-IRGNM subproblem (`\eqref{prob:lin_prob_rom}`). -/
theorem isROMIRGNMMinimizer_iff_criticality {F : FOMData} {R : RBData F} {Ω_r : Set (Q_h R.n_Q)}
    (hclosed : IsClosed Ω_r) (hconv : Convex ℝ Ω_r) (hdt_nn : 0 ≤ F.dt) (hdt : F.dt ≠ 0)
    (hζ : F.ζ ≠ 0) {α : ℝ} (hα : 0 ≤ α) (hMH : F.M_H.IsSymm) (hMC : F.M_C.PosDef)
    (q0_r q_r d_r : Q_h R.n_Q) (hS : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ))
    (hd_mem : q_r + d_r ∈ Ω_r) :
    let Ω : Set (Q_h R.n_Q) := {d' | q_r + d' ∈ Ω_r}
    let g := romLinGrad F R α q0_r q_r d_r
    IsROMIRGNMMinimizer F R Ω_r α q0_r q_r d_r ↔
      (∀ d' ∈ Ω, 0 ≤ ⟪g, d' - d_r⟫_ℝ) ∧
      Optimization.metricProj Ω (d_r - g) = d_r ∧
      Optimization.projectedGradient Ω g d_r = 0 := by
  intro Ω g
  have hiff := isFOMIRGNMMinimizer_iff_criticality (F := romAsFOM F R) hclosed hconv hdt_nn hdt
    hζ hα posDef_one_fin (M_Hr_isSymm hMH R) hMC q0_r q_r d_r hS hd_mem
  dsimp only [romAsFOM] at hiff
  have hg_eq : WithLp.toLp 2 ((1 : Matrix (Fin R.n_Q) (Fin R.n_Q) ℝ) *ᵥ
      (fomLinGrad (romAsFOM F R) α q0_r q_r d_r).ofLp) = g := by
    rw [one_mulVec, WithLp.toLp_ofLp, ← romLinGrad_def]
  have hbase : IsROMIRGNMMinimizer F R Ω_r α q0_r q_r d_r ↔
      IsFOMIRGNMMinimizer (romAsFOM F R) Ω_r α q0_r q_r d_r := by
    rw [isROMIRGNMMinimizer_iff, isFOMIRGNMMinimizer_iff]
    simp only [romLinObjective_def]
  rw [hbase, hiff]
  refine and_congr ?_ (by simp only [hg_eq]; exact Iff.rfl)
  exact forall₂_congr fun d' _ ↦ by rw [← romLinGrad_def, mInner_one_eq_inner]

end ReducedModelAndIRGNM

/-! ### 4. Exact Galerkin Snapshot Reproduction Theorems -/

section SnapshotReproduction

/-- Linear equivariance of `adjointEndpointForcing` under matrix-vector multiplication when
`ζ ≠ 0`. -/
private lemma adjointEndpointForcing_mulVec {N n K : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (M : Matrix (Fin n) (Fin N) ℝ) (r : Fin (K + 1) → (Fin N → ℝ)) (k : Fin K) :
    adjointEndpointForcing ζ (fun j ↦ M *ᵥ r j) k = M *ᵥ adjointEndpointForcing ζ r k := by
  let δ : Fin K → (Fin n → ℝ) := fun i ↦
    adjointEndpointForcing ζ (fun j ↦ M *ᵥ r j) i - M *ᵥ adjointEndpointForcing ζ r i
  have hpair : ∀ du : Fin (K + 1) → (Fin n → ℝ), du 0 = 0 →
      ∑ i : Fin K, dotProduct (zetaStep ζ (du i.castSucc) (du i.succ)) (δ i) = 0 := by
    intro du hdu0
    have h1 := sum_zetaStep_adjointEndpointForcing (dt := 1) hζ (fun j ↦ M *ᵥ r j) hdu0
    have hduM : (fun j ↦ Mᵀ *ᵥ du j) 0 = 0 := by simp [hdu0]
    have h2 := sum_zetaStep_adjointEndpointForcing (dt := 1) (du := fun j ↦ Mᵀ *ᵥ du j) hζ r hduM
    simp only [one_mul] at h1 h2
    have h2L : (∑ i : Fin K, dotProduct (zetaStep ζ (Mᵀ *ᵥ du i.castSucc) (Mᵀ *ᵥ du i.succ))
          (adjointEndpointForcing ζ r i)) =
        ∑ i : Fin K, dotProduct (zetaStep ζ (du i.castSucc) (du i.succ))
          (M *ᵥ adjointEndpointForcing ζ r i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [zetaStep_def, zetaStep_def, ← mulVec_smul, ← mulVec_smul, ← mulVec_add,
          dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    have h2R : (∑ i : Fin K, dotProduct (Mᵀ *ᵥ du i.succ) (r i.succ)) =
        ∑ i : Fin K, dotProduct (du i.succ) (M *ᵥ r i.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [h2L, h2R] at h2
    simp only [δ, dotProduct_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  let duSeq : ℕ → (Fin n → ℝ) := fun m ↦
    Nat.rec 0 (fun j prev ↦ if hj : j < K then ζ⁻¹ • (δ ⟨j, hj⟩ - (1 - ζ) • prev) else 0) m
  let du : Fin (K + 1) → (Fin n → ℝ) := fun j ↦ duSeq j.1
  have hdu0 : du 0 = 0 := rfl
  have hstep : ∀ i : Fin K, zetaStep ζ (du i.castSucc) (du i.succ) = δ i := fun i ↦ by
    have hsucc : du i.succ = ζ⁻¹ • (δ i - (1 - ζ) • du i.castSucc) := by
      change duSeq (i.1 + 1) = _
      simp [duSeq, i.isLt, du]
    rw [hsucc, zetaStep_def, smul_inv_smul₀ hζ, add_sub_cancel]
  have hsum0 := hpair du hdu0
  simp_rw [hstep] at hsum0
  have hzero : δ k = 0 := by
    have hk0 : dotProduct (δ k) (δ k) = 0 :=
      le_antisymm
        (by
          rw [← hsum0]
          exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)
            (Finset.mem_univ k))
        (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)
    ext p
    have hp0 : δ k p * δ k p = 0 :=
      le_antisymm
        (by
          rw [← hk0]
          exact Finset.single_le_sum (fun q _ ↦ mul_self_nonneg _) (Finset.mem_univ p))
        (mul_self_nonneg _)
    exact mul_self_eq_zero.mp hp0
  exact sub_eq_zero.mp hzero

/-- **Exact Galerkin primal snapshot reproduction**: if the full-order primal displacement
trajectory at `\Psi_Q q_r` lies in `Set.range R.liftV` and the reduced initial conditions lift to
`(F.u₀, F.v₀)`, then the lifted reduced primal trajectory and reduced objective reproduce the
full-order primal trajectory and full-order objective exactly (`\eqref{eq:tr_compliance_cond}`). -/
theorem romLifted_eq_fomPrimal_of_mem_range {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    {R : RBData F} {q_r : Q_h R.n_Q}
    (hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ))
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ))
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    (hu_mem : ∀ k : Fin (F.K + 1), fomPrimalU F (R.liftQ q_r).ofLp k ∈ Set.range R.liftV) :
    (∀ k : Fin (F.K + 1),
      romLiftedU F R q_r k = fomPrimalU F (R.liftQ q_r).ofLp k ∧
      romLiftedV F R q_r k = fomPrimalV F (R.liftQ q_r).ofLp k) ∧
    romJ F R q_r = fomJ F (R.liftQ q_r) := by
  let q := R.liftQ q_r
  have hfom := isFOMPrimalODE_fomPrimal hdt hS_fom
  rw [isFOMPrimalODE_iff, isPrimalODE_iff] at hfom
  let u_c : Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
    fun k ↦ if k = 0 then R.u0_r else (hu_mem k).choose
  have hu_lift : ∀ k : Fin (F.K + 1), R.liftV (u_c k) = fomPrimalU F q.ofLp k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [u_c, hu0]
    · simp only [u_c, hk, ↓reduceIte]; exact (hu_mem k).choose_spec
  let v_c : Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
    Fin.induction R.v0_r fun j prev ↦
      (1 / F.ζ) • ((1 / F.dt) • (u_c j.succ - u_c j.castSucc) - (1 - F.ζ) • prev)
  have hv_lift : ∀ k : Fin (F.K + 1), R.liftV (v_c k) = fomPrimalV F q.ofLp k := by
    refine Fin.induction (by simp [v_c, hv0]) fun k ih ↦ ?_
    change R.liftV ((1 / F.ζ) • ((1 / F.dt) • (u_c k.succ - u_c k.castSucc) -
      (1 - F.ζ) • v_c k.castSucc)) = fomPrimalV F q.ofLp k.succ
    rw [liftV_smul, liftV_sub, liftV_smul, liftV_sub, liftV_smul, hu_lift, hu_lift, ih,
      (hfom.2.2 k).2, ← eq_div_zeta_sub_of_zetaStep hζ]
  have hcand_ode : IsPrimalODE (romAsFOM F R) q_r.ofLp R.u0_r R.v0_r
      (fomPrimalForcing (romAsFOM F R)) u_c v_c := by
    refine (isPrimalODE_iff _ _ _ _ _ _ _).mpr ⟨by simp [u_c], by simp [v_c], fun k ↦ ⟨?_, ?_⟩⟩
    · rw [A_h_romAsFOM, A_r_eq_projected_A_h, fomPrimalForcing_romAsFOM]
      dsimp only [romAsFOM]
      rw [M_Hr_def]
      simp only [← mulVec_mulVec]
      rw [← liftV_def, ← liftV_def, liftV_sub, liftV_zetaStep, hv_lift, hv_lift, hu_lift, hu_lift,
        ← mulVec_smul, ← mulVec_add, ← ofLp_liftQ, (hfom.2.2 k).1]
    · have hv_succ : v_c k.succ = (1 / F.ζ) • ((1 / F.dt) • (u_c k.succ - u_c k.castSucc) -
          (1 - F.ζ) • v_c k.castSucc) := Fin.induction_succ _ _ k
      rw [hv_succ, zetaStep_def, smul_smul, mul_one_div_cancel hζ, one_smul, add_sub_cancel]
  obtain ⟨hu_eq, hv_eq⟩ := eq_primalSolve_of_isPrimalBlockSystem hS_rom
    ((isPrimalODE_iff_blockSystem (F := romAsFOM F R) hdt _ _ _ _ _ _).mp hcand_ode)
  have htraj : ∀ k : Fin (F.K + 1),
      romLiftedU F R q_r k = fomPrimalU F q.ofLp k ∧
      romLiftedV F R q_r k = fomPrimalV F q.ofLp k := fun k ↦ by
    rw [romLiftedU_def, romPrimalU_def, fomPrimalU_def, ← congr_fun hu_eq k, hu_lift k,
      romLiftedV_def, romPrimalV_def, fomPrimalV_def, ← congr_fun hv_eq k, hv_lift k]
    exact ⟨rfl, rfl⟩
  refine ⟨htraj, ?_⟩
  rw [romJ_eq_lifted_misfit, fomJ_def]
  refine congrArg ((F.dt / 2) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [(htraj k.succ).1, fomMisfit_def]

/-- **Exact Galerkin adjoint and gradient reproduction**: if both the full-order primal and
adjoint trajectories at `\Psi_Q q_r` lie in `Set.range R.liftV`, then the lifted reduced adjoint
reproduces `fomAdjointP`, the reduced gradient equals `projQ F R (fomGradJ F (R.liftQ q_r))`, and
when `fomGradJ F (R.liftQ q_r) ∈ Set.range R.liftQ` the lifted reduced gradient equals the exact
full-order gradient (`\eqref{eq:tr_compliance_cond}`). -/
theorem romGradJ_eq_projQ_fomGradJ_of_mem_range {F : FOMData} (hdt : F.dt ≠ 0) (hζ : F.ζ ≠ 0)
    (hMH : F.M_H.IsSymm) (hMQ : F.M_Q.PosDef) {R : RBData F} (hR : IsOrthonormalRB F R)
    {q_r : Q_h R.n_Q}
    (hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ))
    (hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ))
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    (hu_mem : ∀ k : Fin (F.K + 1), fomPrimalU F (R.liftQ q_r).ofLp k ∈ Set.range R.liftV)
    (hp_mem : ∀ k : Fin (F.K + 1), fomAdjointP F (R.liftQ q_r) k ∈ Set.range R.liftV) :
    (∀ k : Fin (F.K + 1), R.liftV (romAdjointP F R q_r k) = fomAdjointP F (R.liftQ q_r) k) ∧
    romGradJ F R q_r = projQ F R (fomGradJ F (R.liftQ q_r)) ∧
    (fomGradJ F (R.liftQ q_r) ∈ Set.range R.liftQ →
      R.liftQ (romGradJ F R q_r) = fomGradJ F (R.liftQ q_r)) := by
  let q := R.liftQ q_r
  have hpr := (romLifted_eq_fomPrimal_of_mem_range hdt hζ hS_fom hS_rom hu0 hv0 hu_mem).1
  have hadj_fom := isAdjointODE_fomAdjoint hdt hMH hS_fom
  rw [isAdjointODE_iff] at hadj_fom
  let p_c : Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
    fun k ↦ if k = Fin.last F.K then 0 else (hp_mem k).choose
  have hp_lift : ∀ k : Fin (F.K + 1), R.liftV (p_c k) = fomAdjointP F q k := fun k ↦ by
    by_cases hk : k = Fin.last F.K
    · subst hk; simp [p_c]
    · simp only [p_c, hk, ↓reduceIte]; exact (hp_mem k).choose_spec
  let w_rev : Fin (F.K + 1) → (Fin R.n_V → ℝ) :=
    Fin.induction 0 fun j prev ↦
      (1 / F.ζ) • ((1 / F.dt) • (p_c j.succ.rev - p_c j.castSucc.rev) - (1 - F.ζ) • prev)
  let w_c : Fin (F.K + 1) → (Fin R.n_V → ℝ) := fun k ↦ w_rev k.rev
  have hw_rev_lift : ∀ j : Fin (F.K + 1), R.liftV (w_rev j) = fomAdjointW F q j.rev := by
    refine Fin.induction (by simp [w_rev]) fun j ih ↦ ?_
    change R.liftV ((1 / F.ζ) • ((1 / F.dt) • (p_c j.succ.rev - p_c j.castSucc.rev) -
      (1 - F.ζ) • w_rev j.castSucc)) = fomAdjointW F q j.succ.rev
    have hadj2 := (hadj_fom.2.2 j.rev).2
    rw [← Fin.rev_succ, ← Fin.rev_castSucc] at hadj2
    rw [liftV_smul, liftV_sub, liftV_smul, liftV_sub, liftV_smul, hp_lift, hp_lift, ih, hadj2,
      ← eq_div_zeta_sub_of_zetaStep hζ]
  have hw_lift : ∀ k : Fin (F.K + 1), R.liftV (w_c k) = fomAdjointW F q k := fun k ↦ by
    simpa only [w_c, Fin.rev_rev] using hw_rev_lift k.rev
  have hmis_eq : ∀ k : Fin (F.K + 1), fomMisfitAdjointVec (romAsFOM F R) q_r k =
      R.Ψ_Vᵀ *ᵥ fomMisfitAdjointVec F q k := fun k ↦ by
    rw [fomMisfitAdjointVec_def, fomMisfitAdjointVec_def, fomMisfit_def, fomMisfit_def]
    have hu_eq : fomPrimalU (romAsFOM F R) q_r.ofLp k = romPrimalU F R q_r.ofLp k :=
      (romPrimalU_def F R q_r.ofLp ▸ rfl)
    rw [hu_eq]
    dsimp only [romAsFOM]
    rw [transpose_mul]
    simp only [← mulVec_mulVec]
    rw [← liftV_def, ← romLiftedU_def, (hpr k).1]
  have hcand_adj : IsAdjointODE (romAsFOM F R) q_r.ofLp
      (adjointEndpointForcing F.ζ (fomMisfitAdjointVec (romAsFOM F R) q_r)) p_c w_c := by
    refine (isAdjointODE_iff _ _ _ _ _).mpr
      ⟨by simp [p_c], by simp [w_c, w_rev], fun k ↦ ⟨?_, ?_⟩⟩
    · have hAT : (A_h (romAsFOM F R) q_r.ofLp)ᵀ = R.Ψ_Vᵀ * (A_h F q.ofLp)ᵀ * R.Ψ_V := by
        rw [A_h_romAsFOM, A_r_eq_projected_A_h, transpose_mul, transpose_mul,
          transpose_transpose, Matrix.mul_assoc]
        rfl
      rw [hAT, funext hmis_eq, adjointEndpointForcing_mulVec hζ]
      dsimp only [romAsFOM]
      rw [M_Hr_def]
      simp only [← mulVec_mulVec]
      rw [← liftV_def, ← liftV_def, liftV_sub, liftV_zetaStep, hw_lift, hw_lift, hp_lift, hp_lift,
        ← mulVec_smul, ← mulVec_add, (hadj_fom.2.2 k).1]
    · have hw_step : w_c k.castSucc = (1 / F.ζ) • ((1 / F.dt) • (p_c k.castSucc - p_c k.succ) -
          (1 - F.ζ) • w_c k.succ) := by
        have hind : w_rev k.rev.succ = (1 / F.ζ) •
            ((1 / F.dt) • (p_c k.rev.succ.rev - p_c k.rev.castSucc.rev) -
              (1 - F.ζ) • w_rev k.rev.castSucc) := Fin.induction_succ 0 _ k.rev
        simpa only [w_c, Fin.rev_castSucc, Fin.rev_succ, ← Fin.rev_succ, ← Fin.rev_castSucc,
          Fin.rev_rev] using hind
      rw [hw_step, zetaStep_def, smul_smul, mul_one_div_cancel hζ, one_smul, add_sub_cancel]
  have hadj_rom := isAdjointODE_fomAdjoint (F := romAsFOM F R) hdt (M_Hr_isSymm hMH R) hS_rom
  obtain ⟨_, _, hp_uniq⟩ := existsUnique_adjoint (F := romAsFOM F R) hdt (M_Hr_isSymm hMH R) hS_rom
    (adjointEndpointForcing F.ζ (fomMisfitAdjointVec (romAsFOM F R) q_r))
  have hp_eq : romAdjointP F R q_r = p_c :=
    congrArg Prod.fst ((hp_uniq ⟨_, _⟩ hadj_rom).trans (hp_uniq ⟨p_c, w_c⟩ hcand_adj).symm)
  have hp_rom_lift : ∀ k : Fin (F.K + 1), R.liftV (romAdjointP F R q_r k) = fomAdjointP F q k :=
    fun k ↦ by rw [hp_eq, hp_lift k]
  have hgrad : romGradJ F R q_r = projQ F R (fomGradJ F q) := by
    ext j
    rw [romGradJ_apply, ofLp_projQ, fomGradJ_def]
    dsimp only
    have hMQ_inv : F.M_Q *ᵥ (F.M_Q⁻¹ *ᵥ fomGradJEuclid F q) = fomGradJEuclid F q := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hMQ.isUnit), one_mulVec]
    have hrhs : (R.Ψ_Qᵀ *ᵥ (F.M_Q *ᵥ (F.M_Q⁻¹ *ᵥ fomGradJEuclid F q))) j =
        - ∑ p : Fin F.N_Q, R.Ψ_Q p j * ∑ k : Fin F.K, F.dt * dotProduct
          (zetaStep F.ζ (fomAdjointP F q k.succ) (fomAdjointP F q k.castSucc))
          ((F.Ap p) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc)
            (fomPrimalU F q.ofLp k.succ)) := by
      rw [hMQ_inv, mulVec, dotProduct]
      simp only [transpose_apply, fomGradJEuclid_def, mul_neg, Finset.sum_neg_distrib]
    rw [hrhs]
    refine congrArg Neg.neg ?_
    have hterm : ∀ k : Fin F.K,
        F.dt * dotProduct
          (zetaStep F.ζ (romAdjointP F R q_r k.succ) (romAdjointP F R q_r k.castSucc))
          (A_rj F R j *ᵥ zetaStep F.ζ (romPrimalU F R q_r.ofLp k.castSucc)
            (romPrimalU F R q_r.ofLp k.succ)) =
        ∑ p : Fin F.N_Q, R.Ψ_Q p j * (F.dt * dotProduct
          (zetaStep F.ζ (fomAdjointP F q k.succ) (fomAdjointP F q k.castSucc))
          ((F.Ap p) *ᵥ zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc)
            (fomPrimalU F q.ofLp k.succ))) := fun k ↦ by
      have hpz : R.Ψ_V *ᵥ zetaStep F.ζ (romAdjointP F R q_r k.succ)
          (romAdjointP F R q_r k.castSucc) =
          zetaStep F.ζ (fomAdjointP F q k.succ) (fomAdjointP F q k.castSucc) := by
        rw [← liftV_def, liftV_zetaStep, hp_rom_lift, hp_rom_lift]
      have huz : R.Ψ_V *ᵥ zetaStep F.ζ (romPrimalU F R q_r.ofLp k.castSucc)
          (romPrimalU F R q_r.ofLp k.succ) =
          zetaStep F.ζ (fomPrimalU F q.ofLp k.castSucc) (fomPrimalU F q.ofLp k.succ) := by
        rw [← liftV_def, liftV_zetaStep, ← romLiftedU_def, ← romLiftedU_def, (hpr _).1, (hpr _).1]
      rw [A_rj_eq_sum, sum_mulVec, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mInner_def, mInner_conj_matrix,
        hpz, huz, mInner_def]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  exact ⟨hp_rom_lift, hgrad, fun hg_mem ↦ by rw [hgrad, liftQ_projQ_of_mem_range hR hg_mem]⟩

/-- First-order trust-region surrogate consistency (`\eqref{eq:tr_compliance_cond}`,
`main.tex:1108-1116`) for a well-posed full-order model under snapshot inclusion. -/
theorem rom_first_order_consistency {F : FOMData} (hF : IsWellPosedFOM F)
    {R : RBData F} (hR : IsOrthonormalRB F R) {q_r : Q_h R.n_Q}
    (hAq : (A_h F (R.liftQ q_r).ofLp).PosSemidef)
    (hu0 : R.liftV R.u0_r = F.u₀) (hv0 : R.liftV R.v0_r = F.v₀)
    (hu_mem : ∀ k : Fin (F.K + 1), fomPrimalU F (R.liftQ q_r).ofLp k ∈ Set.range R.liftV)
    (hp_mem : ∀ k : Fin (F.K + 1), fomAdjointP F (R.liftQ q_r) k ∈ Set.range R.liftV)
    (hg_mem : fomGradJ F (R.liftQ q_r) ∈ Set.range R.liftQ) :
    romJ F R q_r = fomJ F (R.liftQ q_r) ∧
      R.liftQ (romGradJ F R q_r) = fomGradJ F (R.liftQ q_r) := by
  obtain ⟨_, hdt, hζ, hρ, hMQ, hMH, _, _, _, _⟩ := (isWellPosedFOM_def F).mp hF
  have hζ0 : 0 ≤ F.ζ := by linarith [hζ.1]
  have hζ_ne : F.ζ ≠ 0 := by linarith [hζ.1]
  have hS_fom : IsUnit (S_h F (R.liftQ q_r).ofLp F.ζ) :=
    (S_h_posDef hρ hMH hAq (mul_nonneg hζ0 hζ0)).isUnit
  have hS_rom : IsUnit (S_h (romAsFOM F R) q_r.ofLp F.ζ) := by
    refine (S_h_posDef (F := romAsFOM F R) hρ (M_Hr_posDef hMH hR) ?_ (mul_nonneg hζ0 hζ0)).isUnit
    rw [A_h_romAsFOM]
    exact A_r_posSemidef hAq
  exact ⟨(romLifted_eq_fomPrimal_of_mem_range hdt.ne' hζ_ne hS_fom hS_rom hu0 hv0 hu_mem).2,
    (romGradJ_eq_projQ_fomGradJ_of_mem_range hdt.ne' hζ_ne
      (isHermitian_iff_isSymm.mp hMH.isHermitian) hMQ hR hS_fom hS_rom hu0 hv0
      hu_mem hp_mem).2.2 hg_mem⟩

end SnapshotReproduction

end Papers.arxiv_2605_19896

end
