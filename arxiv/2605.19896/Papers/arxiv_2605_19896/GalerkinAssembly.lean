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
public import Papers.arxiv_2605_19896.StoredEnergy

/-!
# Spatial Galerkin Finite-Element Assembly into FOMData (`arXiv:2605.19896v1`)

Formalization of the Section 3.1 spatial Galerkin and temporal `\zeta`-grid discretization
assembly from the continuous elastic inverse problem (`StateV cfg`, `PivotH cfg`, `ObsC`) into
`FOMData` (`galerkinFOMData`), together with proved `IsWellPosedFOM`, inherited stiffness coercivity
`IsAdmissibleFOMSet`, and discrete Bessel–Gram observation boundedness (`galerkin_C_mat_bound`)
from *Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic Materials*
(`arXiv:2605.19896v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19896.GalerkinDiscretizationData`,
  `Papers.arxiv_2605_19896.galerkinLiftV`, `Papers.arxiv_2605_19896.galerkinLiftC`,
  `Papers.arxiv_2605_19896.galerkinFOMData`: finite-element state/observation basis assembly
  into `FOMData` (`main.tex:628-706`).
* `Papers.arxiv_2605_19896.galerkin_mNormSq_M_V`,
  `Papers.arxiv_2605_19896.galerkin_mNormSq_M_C`,
  `Papers.arxiv_2605_19896.galerkin_mNormSq_A_h`: Gram-norm and bilinear-form identities between
  discrete coefficient vectors and lifted Sobolev/observation elements.
* `Papers.arxiv_2605_19896.isWellPosedFOM_galerkinFOMData`,
  `Papers.arxiv_2605_19896.galerkin_A_h_coercive`,
  `Papers.arxiv_2605_19896.isAdmissibleFOMSet_galerkin`,
  `Papers.arxiv_2605_19896.galerkin_C_mat_bound`: proved Gram positive definiteness, stiffness
  symmetry and coercivity on `Qad`, admissibility, and discrete observation boundedness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Section 3.1
Galerkin finite-element operator assembly (`main.tex:628-706`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open MeasureTheory Set Matrix
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Section 3.1 Spatial Galerkin Finite-Element Assembly Bridge (`galerkinFOMData`) -/

section GalerkinAssemblyBridge

private lemma posDef_one_fin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  rw [star_trivial, Matrix.one_mulVec]
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have h0 : x ⬝ᵥ x = 0 := le_antisymm hle hnn
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (x i)).mp h0
  exact hx (funext fun i ↦ mul_self_eq_zero.mp (hcoord i (Finset.mem_univ i)))

/-- Spatial Galerkin and temporal `\zeta`-grid discretization bundle assembling a continuous
elastic inverse problem on `StateV cfg`, `PivotH cfg`, and `ObsC` into `FOMData`
(`main.tex:628-706`). -/
structure GalerkinDiscretizationData (cfg : ElasticBodyConfig) (N_Q : ℕ) (ObsC : Type*)
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC] where
  /-- Finite-element state dimension `N_V`. -/
  N_V : ℕ
  /-- Finite-element observation dimension `N_C`. -/
  N_C : ℕ
  /-- Number of uniform time steps `K`. -/
  K : ℕ
  /-- Time-step size `\Delta t`. -/
  dt : ℝ
  /-- Generalized trapezoidal weight `\zeta`. -/
  ζ : ℝ
  /-- Continuous affine stiffness system on `StateV cfg`. -/
  sys : AffineElasticSystem cfg N_Q
  /-- Continuous spatial observation operator `\mathcal{C} : V \to C`. -/
  C_op : StateV cfg →L[ℝ] ObsC
  /-- Linearly independent state basis `\varphi_1, \dots, \varphi_{N_V} \in V`. -/
  φ : Fin N_V → StateV cfg
  /-- Linear independence of `\varphi` in `StateV cfg`. -/
  hφ_li : LinearIndependent ℝ φ
  /-- Linearly independent observation basis `c_1, \dots, c_{N_C} \in C`. -/
  c_basis : Fin N_C → ObsC
  /-- Linear independence of `c_basis` in `ObsC`. -/
  hc_li : LinearIndependent ℝ c_basis
  /-- Positive number of time steps `0 < K`. -/
  hK_pos : 0 < K
  /-- Positive time-step size `0 < dt`. -/
  hdt_pos : 0 < dt
  /-- Unconditional-stability weight range `\zeta \in [1/2, 1]`. -/
  hζ_mem : ζ ∈ Icc (1 / 2 : ℝ) 1
  /-- Continuous initial displacement `u_0 \in V`. -/
  u₀ : StateV cfg
  /-- Continuous initial velocity `u_1 \in V`. -/
  u₁ : StateV cfg
  /-- Discrete nodal load evaluations `\bm{L}_h^k`. -/
  l_nodal : Fin (K + 1) → (Fin N_V → ℝ)
  /-- Sampled continuous noisy observations `y^\delta(t^k) \in C`. -/
  y_obs : Fin (K + 1) → ObsC
  /-- Tikhonov regularization center `q_\circ \in \mathscr{Q}`. -/
  q_circ : ParamQ N_Q

/-- Galerkin lift `\bm{w} \mapsto \sum_{i=1}^{N_V} w_i \varphi_i \in V` (`main.tex:649`). -/
def galerkinLiftV {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (w : Fin D.N_V → ℝ) : StateV cfg :=
  ∑ i : Fin D.N_V, w i • D.φ i

theorem galerkinLiftV_def {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (w : Fin D.N_V → ℝ) :
    galerkinLiftV D w = ∑ i : Fin D.N_V, w i • D.φ i := by rfl

/-- Galerkin lift `\bm{z} \mapsto \sum_{i=1}^{N_C} z_i c_i \in C` (`main.tex:655`). -/
def galerkinLiftC {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (z : Fin D.N_C → ℝ) : ObsC :=
  ∑ i : Fin D.N_C, z i • D.c_basis i

theorem galerkinLiftC_def {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (z : Fin D.N_C → ℝ) :
    galerkinLiftC D z = ∑ i : Fin D.N_C, z i • D.c_basis i := by rfl

/-- Assembled Galerkin `L^2` pivot Gram matrix `M_H = (\langle \iota \varphi_i, \iota \varphi_j
\rangle_H)`. -/
def galerkinMH {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : Matrix (Fin D.N_V) (Fin D.N_V) ℝ :=
  Matrix.gram ℝ (pivotMap cfg ∘ D.φ)

/-- Assembled Galerkin `V` Gram matrix `M_V = (\langle \varphi_i, \varphi_j \rangle_V)`. -/
def galerkinMV {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : Matrix (Fin D.N_V) (Fin D.N_V) ℝ :=
  Matrix.gram ℝ D.φ

/-- Assembled Galerkin observation Gram matrix `M_C = (\langle c_i, c_j \rangle_C)`. -/
def galerkinMC {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : Matrix (Fin D.N_C) (Fin D.N_C) ℝ :=
  Matrix.gram ℝ D.c_basis

/-- Assembled Galerkin discrete observation matrix `C_mat = M_C⁻¹ R_C`. -/
def galerkinCMat {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : Matrix (Fin D.N_C) (Fin D.N_V) ℝ :=
  (Matrix.gram ℝ D.c_basis)⁻¹ * Matrix.of (fun i j ↦ ⟪D.C_op (D.φ j), D.c_basis i⟫_ℝ)

/-- Assembled Galerkin baseline stiffness matrix `A₀ = (a_0(\varphi_j, \varphi_i))`. -/
def galerkinA0 {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : Matrix (Fin D.N_V) (Fin D.N_V) ℝ :=
  Matrix.of (fun i j ↦ D.sys.A0 (D.φ j) (D.φ i))

/-- Assembled Galerkin directional stiffness matrix block `A_p = (a_p(\varphi_j, \varphi_i))`. -/
def galerkinAp {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (p : Fin N_Q) :
    Matrix (Fin D.N_V) (Fin D.N_V) ℝ :=
  Matrix.of (fun i j ↦ D.sys.Ap p (D.φ j) (D.φ i))

/-- Assembled Galerkin initial displacement dual evaluation
`j ↦ \langle u₀, \varphi_j \rangle_V`. -/
def galerkinU0 {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (j : Fin D.N_V) : ℝ :=
  ⟪D.u₀, D.φ j⟫_ℝ

/-- Assembled Galerkin initial velocity dual evaluation `j ↦ \langle u₁, \varphi_j \rangle_V`. -/
def galerkinV0 {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (j : Fin D.N_V) : ℝ :=
  ⟪D.u₁, D.φ j⟫_ℝ

lemma galerkinU0_eq_zero_of_eq_zero {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    {D : GalerkinDiscretizationData cfg N_Q ObsC} (hu : D.u₀ = 0) :
    galerkinU0 D = 0 := by
  ext j; simp [galerkinU0, hu]

lemma galerkinV0_eq_zero_of_eq_zero {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    {D : GalerkinDiscretizationData cfg N_Q ObsC} (hv : D.u₁ = 0) :
    galerkinV0 D = 0 := by
  ext j; simp [galerkinV0, hv]

/-- Assembled Galerkin observation projection vector `k ↦ M_C⁻¹ (\langle y^k, c_j \rangle_C)`. -/
def galerkinYObs {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (k : Fin (D.K + 1)) : Fin D.N_C → ℝ :=
  (Matrix.gram ℝ D.c_basis)⁻¹ *ᵥ (fun j ↦ ⟪D.y_obs k, D.c_basis j⟫_ℝ)

/-- **Section 3.1 Galerkin finite-element assembly `galerkinFOMData`** (`main.tex:639-701`)
producing a concrete `FOMData` bundle from `GalerkinDiscretizationData`. -/
@[expose] def galerkinFOMData {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) : FOMData where
  N_Q := N_Q
  N_V := D.N_V
  N_C := D.N_C
  K := D.K
  dt := D.dt
  ζ := D.ζ
  ρ := cfg.ρ
  M_Q := 1
  M_H := galerkinMH D
  M_V := galerkinMV D
  M_C := galerkinMC D
  C_mat := galerkinCMat D
  A₀ := galerkinA0 D
  Ap := galerkinAp D
  u₀ := galerkinU0 D
  v₀ := galerkinV0 D
  l_h := D.l_nodal
  y_h_delta := galerkinYObs D

private lemma mNormSq_gram_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : Fin n → E) (w : Fin n → ℝ) :
    mNormSq (Matrix.gram ℝ b) w = ‖∑ i : Fin n, w i • b i‖ ^ 2 := by
  have h1 : w ⬝ᵥ (Matrix.gram ℝ b *ᵥ w) = ∑ i : Fin n, ∑ j : Fin n, w i * w j * ⟪b i, b j⟫_ℝ := by
    simp only [dotProduct, mulVec, Matrix.gram_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) (b i)]; ring
  have h2 : ‖∑ i : Fin n, w i • b i‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w i * w j * ⟪b i, b j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [mNormSq_def, mInner_def, h1, h2]

@[simp]
theorem galerkin_mNormSq_M_V {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (w : Fin D.N_V → ℝ) :
    mNormSq (galerkinFOMData D).M_V w = ‖galerkinLiftV D w‖ ^ 2 := by
  change mNormSq (Matrix.gram ℝ D.φ) w = ‖∑ i : Fin D.N_V, w i • D.φ i‖ ^ 2
  exact mNormSq_gram_eq_norm_sq D.φ w

@[simp]
theorem galerkin_mNormSq_M_C {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (z : Fin D.N_C → ℝ) :
    mNormSq (galerkinFOMData D).M_C z = ‖galerkinLiftC D z‖ ^ 2 := by
  change mNormSq (Matrix.gram ℝ D.c_basis) z = ‖∑ i : Fin D.N_C, z i • D.c_basis i‖ ^ 2
  exact mNormSq_gram_eq_norm_sq D.c_basis z

private lemma gram_bessel_bound {V C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] {nV nC : ℕ}
    (T_op : V →L[ℝ] C) (φ : Fin nV → V) (c_basis : Fin nC → C)
    (hc_li : LinearIndependent ℝ c_basis) (w : Fin nV → ℝ) :
    let M_C := Matrix.gram ℝ c_basis
    let R := Matrix.of (fun i j ↦ ⟪T_op (φ j), c_basis i⟫_ℝ)
    let C_mat := M_C⁻¹ * R
    mNormSq M_C (C_mat *ᵥ w) ≤ ‖T_op‖ ^ 2 * mNormSq (Matrix.gram ℝ φ) w := by
  intro M_C R C_mat
  let z : Fin nC → ℝ := C_mat *ᵥ w
  let u_h : V := ∑ j : Fin nV, w j • φ j
  let z_h : C := ∑ i : Fin nC, z i • c_basis i
  have hMC_pd : M_C.PosDef := Matrix.posDef_gram_of_linearIndependent hc_li
  have hMC_det : IsUnit M_C.det := (isUnit_iff_isUnit_det _).mp hMC_pd.isUnit
  have hMz : M_C *ᵥ z = R *ᵥ w := by
    dsimp only [z, C_mat]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M_C hMC_det, Matrix.one_mul]
  have hRw : ∀ i : Fin nC, (R *ᵥ w) i = ⟪T_op u_h, c_basis i⟫_ℝ := fun i ↦ by
    have hsum : (R *ᵥ w) i = ∑ j : Fin nV, ⟪T_op (φ j), c_basis i⟫_ℝ * w j := rfl
    rw [hsum]
    have hC : T_op u_h = ∑ j : Fin nV, w j • T_op (φ j) := by
      rw [show u_h = ∑ j : Fin nV, w j • φ j from rfl, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul T_op (w j) (φ j)
    rw [hC, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, mul_comm]
  have hinner_eq : ⟪z_h, z_h⟫_ℝ = ⟪T_op u_h, z_h⟫_ℝ := by
    have h1 : z ⬝ᵥ (M_C *ᵥ z) = ⟪z_h, z_h⟫_ℝ := by
      have hgm := mNormSq_gram_eq_norm_sq c_basis z
      rw [mNormSq_def, mInner_def, ← real_inner_self_eq_norm_sq] at hgm
      exact hgm
    rw [hMz] at h1
    have hdot : z ⬝ᵥ (R *ᵥ w) = ∑ i : Fin nC, z i * ⟪T_op u_h, c_basis i⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (z i * ·) (hRw i)
    have hRhs : ⟪T_op u_h, z_h⟫_ℝ = ∑ i : Fin nC, z i * ⟪T_op u_h, c_basis i⟫_ℝ := by
      rw [show z_h = ∑ i : Fin nC, z i • c_basis i from rfl, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
    exact (h1.symm.trans hdot).trans hRhs.symm
  have horth : ‖T_op u_h‖ ^ 2 = ‖T_op u_h - z_h‖ ^ 2 + ‖z_h‖ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq z_h, ← hinner_eq]; ring
  have hz_le : ‖z_h‖ ^ 2 ≤ ‖T_op‖ ^ 2 * ‖u_h‖ ^ 2 := by
    have h1 : ‖z_h‖ ^ 2 ≤ ‖T_op u_h‖ ^ 2 := by linarith [sq_nonneg ‖T_op u_h - z_h‖]
    exact h1.trans ((pow_le_pow_left₀ (norm_nonneg _) (T_op.le_opNorm u_h) 2).trans_eq
      (mul_pow _ _ 2))
  rw [mNormSq_gram_eq_norm_sq c_basis z, mNormSq_gram_eq_norm_sq φ w]
  exact hz_le

private lemma galerkin_bilin_quad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {nV : ℕ} (B : V →L[ℝ] V →L[ℝ] ℝ) (φ : Fin nV → V) (w : Fin nV → ℝ) :
    mNormSq (Matrix.of fun i j ↦ B (φ j) (φ i)) w =
      B (∑ j : Fin nV, w j • φ j) (∑ i : Fin nV, w i • φ i) := by
  have hleft : mNormSq (Matrix.of fun i j ↦ B (φ j) (φ i)) w =
      ∑ i : Fin nV, ∑ j : Fin nV, w i * w j * B (φ j) (φ i) := by
    simp only [mNormSq_def, mInner_def, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hB1 : B (∑ j : Fin nV, w j • φ j) = ∑ j : Fin nV, w j • B (φ j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul B (w j) (φ j)
  have hright : B (∑ j : Fin nV, w j • φ j) (∑ i : Fin nV, w i • φ i) =
      ∑ i : Fin nV, ∑ j : Fin nV, w i * w j * B (φ j) (φ i) := by
    rw [hB1, sum_apply]
    have hstep : ∀ j : Fin nV, (w j • B (φ j)) (∑ i : Fin nV, w i • φ i) =
        ∑ i : Fin nV, w i * w j * B (φ j) (φ i) := fun j ↦ by
      rw [smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]; ring
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [hleft, hright]

private lemma galerkinFOMData_A_h_eq {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (q : ParamQ N_Q) :
    A_h (galerkinFOMData D) q.ofLp =
      Matrix.of fun i j ↦ affineBilinForm D.sys q (D.φ j) (D.φ i) := by
  refine Eq.trans (A_h_def (galerkinFOMData D) q.ofLp :
      A_h (galerkinFOMData D) q.ofLp =
        galerkinA0 D + ∑ p : Fin N_Q, q.ofLp p • galerkinAp D p) ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (affineBilinForm_apply D.sys q (D.φ j) (D.φ i)).symm

/-- Quadratic-form identity `w^\top A_h(q) w = A(q)(u_h, u_h)` for `u_h = galerkinLiftV D w`
(`main.tex:643`, `653`). -/
theorem galerkin_mNormSq_A_h {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (q : ParamQ N_Q) (w : Fin D.N_V → ℝ) :
    mNormSq (A_h (galerkinFOMData D) q.ofLp) w =
      affineBilinForm D.sys q (galerkinLiftV D w) (galerkinLiftV D w) := by
  have hM := galerkinFOMData_A_h_eq D q
  exact (congrArg (fun M : Matrix (Fin D.N_V) (Fin D.N_V) ℝ ↦ mNormSq M w) hM).trans
    (@galerkin_bilin_quad (StateV cfg) _ _ D.N_V (affineBilinForm D.sys q) D.φ w)

/-- **Proved well-posedness (`IsWellPosedFOM`) of `galerkinFOMData D`** (`main.tex:639-644`):
`M_Q`, `M_H`, `M_V`, and `M_C` are positive definite and `A_0`, `A_p` are symmetric. -/
theorem isWellPosedFOM_galerkinFOMData {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) :
    IsWellPosedFOM (galerkinFOMData D) := by
  let φH : Fin D.N_V → PivotH cfg := fun j ↦ pivotMap cfg (D.φ j)
  have hφH_li : LinearIndependent ℝ φH :=
    D.hφ_li.map' (pivotMap cfg).toLinearMap (LinearMap.ker_eq_bot.mpr (pivotMap_injective cfg))
  have hMQ : (galerkinFOMData D).M_Q.PosDef := posDef_one_fin N_Q
  have hMH : (galerkinFOMData D).M_H.PosDef := Matrix.posDef_gram_of_linearIndependent hφH_li
  have hMV : (galerkinFOMData D).M_V.PosDef := Matrix.posDef_gram_of_linearIndependent D.hφ_li
  have hMC : (galerkinFOMData D).M_C.PosDef := Matrix.posDef_gram_of_linearIndependent D.hc_li
  have hA0_symm : (galerkinFOMData D).A₀.IsSymm :=
    Matrix.IsSymm.ext fun i j ↦ D.sys.A0_symm (D.φ i) (D.φ j)
  have hAp_symm : ∀ p : Fin (galerkinFOMData D).N_Q, ((galerkinFOMData D).Ap p).IsSymm := fun p ↦
    Matrix.IsSymm.ext fun i j ↦ D.sys.Ap_symm p (D.φ i) (D.φ j)
  exact ⟨D.hK_pos, D.hdt_pos, D.hζ_mem, cfg.hρ_pos, hMQ, hMH, hMV, hMC, hA0_symm, hAp_symm⟩

/-- **Inherited discrete stiffness coercivity on `Qad D.sys.qa D.sys.qb`**:
`c_A \|w\|_{M_V}^2 \le \|w\|_{A_h(q)}^2` (`main.tex:643`, Assumption 2.1). -/
theorem galerkin_A_h_coercive {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) {q : ParamQ N_Q}
    (hq : q ∈ Qad D.sys.qa D.sys.qb) (w : Fin D.N_V → ℝ) :
    D.sys.coercivityConst * mNormSq (galerkinFOMData D).M_V w ≤
      mNormSq (A_h (galerkinFOMData D) q.ofLp) w := by
  rw [galerkin_mNormSq_M_V, galerkin_mNormSq_A_h]
  exact D.sys.coercive_Qad hq (galerkinLiftV D w)

/-- **Admissibility (`IsAdmissibleFOMSet`) of `Qad D.sys.qa D.sys.qb` for `galerkinFOMData D`**. -/
theorem isAdmissibleFOMSet_galerkin {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) :
    IsAdmissibleFOMSet (galerkinFOMData D) (Qad D.sys.qa D.sys.qb) := by
  have hwp := isWellPosedFOM_galerkinFOMData D
  refine ⟨(nonempty_Qad_iff D.sys.qa D.sys.qb).mpr D.sys.hqa_le_qb,
    isClosed_Qad D.sys.qa D.sys.qb, convex_Qad D.sys.qa D.sys.qb, fun q hq ↦ ?_⟩
  have hsymm : (A_h (galerkinFOMData D) q.ofLp).IsSymm :=
    A_h_isSymm hwp.2.2.2.2.2.2.2.2.1 hwp.2.2.2.2.2.2.2.2.2 q.ofLp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsymm) fun w hw ↦ ?_
  have hMV_pos : 0 < mNormSq (galerkinFOMData D).M_V w := mNormSq_pos hwp.2.2.2.2.2.2.1 hw
  have hcoer := galerkin_A_h_coercive D hq w
  have hpos : 0 < mNormSq (A_h (galerkinFOMData D) q.ofLp) w :=
    lt_of_lt_of_le (mul_pos D.sys.hcoercivityConst_pos hMV_pos) hcoer
  simpa only [mNormSq_def, mInner_def, star_trivial] using hpos

/-- **Discrete observation Bessel–Gram bound (`main.tex:693-695`)**:
`\|\mathcal{C}_h v_h\|_{C_h}^2 \le \|\mathcal{C}\|_{\mathcal{L}(V, C)}^2 \|v_h\|_{V_h}^2`. -/
theorem galerkin_C_mat_bound {cfg : ElasticBodyConfig} {N_Q : ℕ} {ObsC : Type*}
    [NormedAddCommGroup ObsC] [InnerProductSpace ℝ ObsC]
    (D : GalerkinDiscretizationData cfg N_Q ObsC) (w : Fin D.N_V → ℝ) :
    mNormSq (galerkinFOMData D).M_C ((galerkinFOMData D).C_mat *ᵥ w) ≤
      ‖D.C_op‖ ^ 2 * mNormSq (galerkinFOMData D).M_V w := by
  change mNormSq (Matrix.gram ℝ D.c_basis) (((Matrix.gram ℝ D.c_basis)⁻¹ *
      Matrix.of (fun i j ↦ ⟪D.C_op (D.φ j), D.c_basis i⟫_ℝ)) *ᵥ w) ≤
    ‖D.C_op‖ ^ 2 * mNormSq (Matrix.gram ℝ D.φ) w
  exact gram_bessel_bound D.C_op D.φ D.c_basis D.hc_li w

end GalerkinAssemblyBridge

end Papers.arxiv_2605_19896

end
