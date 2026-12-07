module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ensemble Control Formulation of State-Space Models: Definitions and Structural Assumptions

Core definitions, canonical carriers, structural assumptions, and operator-norm bounds for the
ensemble optimal control formulation of continuous-time state-space model (SSM) training, proved
under standard Lean axioms:

1. **Matrix spectral 2-norm action and operator-norm estimates**: isometric identification
   `matVecLI` between `Matrix (Fin p) (Fin q) ℝ` (equipped with `Matrix.Norms.L2Operator`) and
   `EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)`, matrix-vector action `matVec`,
   adjoint transpose identity, and coordinate partial-derivative bounds for first- and second-order
   Fréchet derivatives in control space.
2. **General ensemble optimal control problem $(\mathbf{P})$**: `EnsembleProblem`,
   `IsAdmissibleControl`, `IsEnsembleSolution`, `IsAdmissiblePair`, `avgRunningCost`,
   `avgTerminalCost`, `ensembleCost`, `IsOptimalPair`, `IsW11LocalMinimizer`, `w11Norm`,
   `ensembleHamiltonian`, and `IsEnsembleAdjoint`.
3. **State-space model ensemble training problem $(\mathbf{PS})$**: `SSMProblem`, reduction
   `SSMProblem.toEnsembleProblem` to $(\mathbf{P})$, `ssmReadout`, `ssmCost`, `ssmHamiltonian`,
   `IsSSMStateTrajectory`, `IsSSMAdjointTrajectory`, structural regularity predicate
   `SSMMainAssumption`, and the explicit a priori and convergence constants `constMX`, `constMP`,
   `constGA`, `constGB`, `constHA`, `constHB`, `constCX`, `constCE`, and `constBeta0`.

## Main declarations

* `Papers.arxiv_2603_13587.matVecLI`, `Papers.arxiv_2603_13587.matVec`,
  `Papers.arxiv_2603_13587.IsModulusOfContinuity`.
* `Papers.arxiv_2603_13587.norm_fderiv_le_sqrt_mul`,
  `Papers.arxiv_2603_13587.norm_iteratedFDeriv_two_le_mul`.
* `Papers.arxiv_2603_13587.w11Norm`, `Papers.arxiv_2603_13587.EnsembleProblem`,
  `Papers.arxiv_2603_13587.IsAdmissibleControl`, `Papers.arxiv_2603_13587.IsAdmissiblePair`,
  `Papers.arxiv_2603_13587.ensembleCost`, `Papers.arxiv_2603_13587.ensembleCost_eq_avg`,
  `Papers.arxiv_2603_13587.IsOptimalPair`, `Papers.arxiv_2603_13587.IsW11LocalMinimizer`,
  `Papers.arxiv_2603_13587.ensembleHamiltonian`, `Papers.arxiv_2603_13587.IsEnsembleAdjoint`.
* `Papers.arxiv_2603_13587.SSMProblem`, `Papers.arxiv_2603_13587.SSMMainAssumption`,
  `Papers.arxiv_2603_13587.constGA`, `Papers.arxiv_2603_13587.constGB`,
  `Papers.arxiv_2603_13587.constHA`, `Papers.arxiv_2603_13587.constHB`,
  `Papers.arxiv_2603_13587.constMX`, `Papers.arxiv_2603_13587.constMP`,
  `Papers.arxiv_2603_13587.constCX`, `Papers.arxiv_2603_13587.constCE`,
  `Papers.arxiv_2603_13587.constBeta0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):

* Notation (`main.tex:131-133`): `EuclideanSpace ℝ (Fin n)`, `Matrix.Norms.L2Operator`, `matVecLI`,
  `matVec`, `ContinuousMap` supremum norm.
* Section 2.1 (`main.tex:139-196`): `EnsembleProblem`, `IsAdmissibleControl`, `IsEnsembleSolution`,
  `IsAdmissiblePair`, `avgRunningCost`, `avgTerminalCost`, `ensembleCost`,
  `ensembleCost_eq_avg`, `IsOptimalPair`.
* Section 2.2 (Eq. (2.4), `main.tex:198-267`): `SSMProblem`, `ssmDrift`, `ssmReadout`,
  `ssmRunningCost`, `SSMProblem.toEnsembleProblem`, `ssmCost`, `ssmCost_eq_split`,
  `ssmHamiltonian`, `IsSSMStateTrajectory`, `IsSSMAdjointTrajectory`.
* Assumption 2.1 (`main.tex:269-305`): `SSMMainAssumption`, `constGA`,
  `constGB`, `constHA`, `constHB`.
* Remark 2.1 (`main.tex:307-355`):
  `norm_clm_le_sqrt_mul_of_basis_bound`, `norm_fderiv_le_sqrt_mul`,
  `norm_cmmap_two_le_mul_of_basis_bound`, `norm_iteratedFDeriv_two_le_mul`,
  `constGA_le_sqrt_mul`, `constHA_le_mul`, `constGB_le_sqrt_mul`, `constHB_le_mul`.
* Definition 3.1 (`main.tex:494-503`): `w11Norm`, `IsW11LocalMinimizer`.
* Constants in Lemma 4.1 (`main.tex:598-602`) and Theorem 4.1 (`main.tex:671-675`):
  `supNormX0`, `constMX`, `constMP`, `constCX`, `constCE`, `constBeta0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Matrix 2-Norm Action and Modulus of Continuity -/

/-- Linear isometric equivalence identifying a real `p × q` matrix (under the spectral 2-norm
`Matrix.Norms.L2Operator`) with its induced continuous linear operator
`EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)`. -/
noncomputable def matVecLI {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℝ ≃ₗᵢ[ℝ]
      (EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) where
  toLinearEquiv :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin q)).trans
      LinearMap.toContinuousLinearMap
  norm_map' _ := rfl

/-- Action of a real `p × q` matrix on a Euclidean vector `x ∈ ℝ^q`. -/
noncomputable def matVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin p) :=
  matVecLI M x

/-- Definitional formula for `matVec`. -/
theorem matVec_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    matVec M x = matVecLI M x := by
  rfl

@[simp]
theorem matVecLI_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    matVecLI M x = matVec M x := by
  rfl

/-- Evaluation of `matVec` in `Matrix.toEuclideanLin` coordinates. -/
theorem matVec_eq_toEuclideanLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec M x = Matrix.toEuclideanLin M x := by
  rfl

/-- Coordinatewise formula for `matVec M x`. -/
theorem matVec_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    (matVec M x).ofLp i = (M *ᵥ x.ofLp) i := by
  rfl

@[simp]
theorem matVec_zero_left {p q : ℕ} (x : EuclideanSpace ℝ (Fin q)) :
    matVec (0 : Matrix (Fin p) (Fin q) ℝ) x = 0 := by
  rw [matVec_def, map_zero, zero_apply]

@[simp]
theorem matVec_zero_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matVec M 0 = 0 := by
  rw [matVec_def, map_zero]

theorem matVec_add_left {p q : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec (M₁ + M₂) x = matVec M₁ x + matVec M₂ x := by
  rw [matVec_def, map_add, add_apply]; rfl

theorem matVec_add_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matVec M (x + y) = matVec M x + matVec M y := by
  rw [matVec_def, map_add]; rfl

theorem matVec_sub_left {p q : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec (M₁ - M₂) x = matVec M₁ x - matVec M₂ x := by
  rw [matVec_def, map_sub, sub_apply]; rfl

theorem matVec_sub_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x y : EuclideanSpace ℝ (Fin q)) :
    matVec M (x - y) = matVec M x - matVec M y := by
  rw [matVec_def, map_sub]; rfl

theorem matVec_neg_left {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec (-M) x = -matVec M x := by
  rw [matVec_def, map_neg, neg_apply]; rfl

theorem matVec_neg_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec M (-x) = -matVec M x := by
  rw [matVec_def, map_neg]; rfl

theorem matVec_smul_left {p q : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec (c • M) x = c • matVec M x := by
  rw [matVec_def, map_smul, smul_apply]; rfl

theorem matVec_smul_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    matVec M (c • x) = c • matVec M x := by
  rw [matVec_def, map_smul]; rfl

/-- Submultiplicativity of `matVec` under the matrix spectral 2-norm and vector Euclidean norm. -/
theorem norm_matVec_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖matVec M x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [matVec_def, ← matVecLI.norm_map M]
  exact (matVecLI M).le_opNorm x

/-- Joint continuity of `(M, x) ↦ matVec M x`. -/
theorem continuous_matVec {p q : ℕ} :
    Continuous fun pair : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) ↦
      matVec pair.1 pair.2 := by
  have h1 : Continuous fun pair : Matrix (Fin p) (Fin q) ℝ × EuclideanSpace ℝ (Fin q) ↦
      (matVecLI pair.1, pair.2) :=
    (matVecLI.continuous.comp continuous_fst).prodMk continuous_snd
  exact isBoundedBilinearMap_apply.continuous.comp h1

/-- Transpose-adjoint identity for `matVecLI`: `(matVecLI M).adjoint = matVecLI Mᵀ`. -/
theorem adjoint_matVecLI {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (matVecLI M).adjoint = matVecLI Mᵀ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have h2 : Mᴴ = Mᵀ := Matrix.conjTranspose_eq_transpose_of_trivial M
  rw [h2] at h1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, Matrix.toEuclideanLin M y⟫_ℝ = ⟪Matrix.toEuclideanLin Mᵀ x, y⟫_ℝ
  rw [h1, LinearMap.adjoint_inner_left]

/-- Inner-product transpose identity `⟪matVec M x, y⟫ = ⟪x, matVec Mᵀ y⟫`. -/
theorem inner_matVec_left {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪matVec M x, y⟫_ℝ = ⟪x, matVec Mᵀ y⟫_ℝ := by
  rw [matVec_def, ← ContinuousLinearMap.adjoint_inner_right, adjoint_matVecLI, matVec_def]

/-- Inner-product transpose identity `⟪x, matVec M y⟫ = ⟪matVec Mᵀ x, y⟫`. -/
theorem inner_matVec_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)) :
    ⟪x, matVec M y⟫_ℝ = ⟪matVec Mᵀ x, y⟫_ℝ := by
  rw [real_inner_comm, inner_matVec_left, real_inner_comm]

/-- Spectral 2-norm invariance under matrix transpose: `‖Mᵀ‖ = ‖M‖`. -/
@[simp]
theorem norm_transpose_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.l2_opNorm_conjTranspose M

/-- A function `θ : ℝ → ℝ` is a modulus of continuity on `[0, ∞)` if it is nonnegative on `[0, ∞)`
and tends to `0` as `r → 0⁺` along `[0, ∞)`. -/
def IsModulusOfContinuity (θ : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ θ r) ∧ Tendsto θ (𝓝[≥] (0 : ℝ)) (𝓝 0)

/-- Definitional formula for `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (θ : ℝ → ℝ) :
    IsModulusOfContinuity θ ↔ (∀ r, 0 ≤ r → 0 ≤ θ r) ∧ Tendsto θ (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  rfl

@[grind =]
theorem isModulusOfContinuity_iff {θ : ℝ → ℝ} :
    IsModulusOfContinuity θ ↔ (∀ r, 0 ≤ r → 0 ≤ θ r) ∧ Tendsto θ (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  rfl

/-- Every modulus of continuity vanishes at `0`. -/
theorem IsModulusOfContinuity.apply_zero {θ : ℝ → ℝ} (hθ : IsModulusOfContinuity θ) :
    θ 0 = 0 := by
  rw [isModulusOfContinuity_iff] at hθ
  have hpure : pure (0 : ℝ) ≤ 𝓝[≥] (0 : ℝ) :=
    le_inf (pure_le_nhds 0) (le_principal_iff.mpr le_rfl)
  exact tendsto_nhds_unique (tendsto_pure_nhds θ 0) (hθ.2.mono_left hpure)

/-- Nonnegative linear combinations preserve `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.add {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsModulusOfContinuity θ₁) (h₂ : IsModulusOfContinuity θ₂) :
    IsModulusOfContinuity (fun r ↦ θ₁ r + θ₂ r) := by
  rw [isModulusOfContinuity_iff] at h₁ h₂ ⊢
  exact ⟨fun r hr ↦ add_nonneg (h₁.1 r hr) (h₂.1 r hr), by simpa using h₁.2.add h₂.2⟩

/-- Nonnegative scalar multiples preserve `IsModulusOfContinuity`. -/
theorem IsModulusOfContinuity.const_mul {θ : ℝ → ℝ} (hθ : IsModulusOfContinuity θ)
    {c : ℝ} (hc : 0 ≤ c) :
    IsModulusOfContinuity (fun r ↦ c * θ r) := by
  rw [isModulusOfContinuity_iff] at hθ ⊢
  exact ⟨fun r hr ↦ mul_nonneg hc (hθ.1 r hr), by simpa using hθ.2.const_mul c⟩

/-- The linear map `r ↦ L * r` (`0 ≤ L`) is a modulus of continuity. -/
theorem isModulusOfContinuity_mul_left {L : ℝ} (hL : 0 ≤ L) :
    IsModulusOfContinuity (fun r ↦ L * r) := by
  rw [isModulusOfContinuity_iff]
  refine ⟨fun r hr ↦ mul_nonneg hL hr, ?_⟩
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[≥] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using hid.const_mul L

/-! ### 2. Operator-Norm Estimates from Coordinate Partials (Remark 2.1) -/

private lemma sum_abs_le_sqrt_mul_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, |v.ofLp i|) ≤ Real.sqrt m * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ |v.ofLp i|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sq_abs] at hcs
  have hnorm_sq : (∑ i : Fin m, v.ofLp i ^ 2) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hcs
  have hrhs : ‖v‖ ^ 2 * (m : ℝ) = (Real.sqrt m * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_comm]
  rw [hrhs] at hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp hcs

private lemma euclidean_eq_sum_single {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- **Linear operator-norm bound via coordinate partials.** If `L : ℝ^m →L[ℝ] E` into a real normed
space satisfies `‖L e_i‖ ≤ G_bar` for every standard basis vector `e_i`, then
`‖L‖ ≤ √m * G_bar`. -/
theorem norm_clm_le_sqrt_mul_of_basis_bound {m : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] E) {G_bar : ℝ} (hG : 0 ≤ G_bar)
    (hpart : ∀ i : Fin m, ‖L (EuclideanSpace.single i 1)‖ ≤ G_bar) :
    ‖L‖ ≤ Real.sqrt m * G_bar := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  conv_lhs => rw [euclidean_eq_sum_single v, map_sum]
  calc ‖∑ i : Fin m, L (v.ofLp i • EuclideanSpace.single i (1 : ℝ))‖
      ≤ ∑ i : Fin m, ‖L (v.ofLp i • EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |v.ofLp i| * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin m, |v.ofLp i| * G_bar :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpart i) (abs_nonneg _)
    _ = G_bar * ∑ i : Fin m, |v.ofLp i| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ G_bar * (Real.sqrt m * ‖v‖) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm v) hG
    _ = Real.sqrt m * G_bar * ‖v‖ := by ring

/-- **First-order Fréchet operator-norm estimate from coordinate partials.** If every coordinate
partial `∂F / ∂u_i` at `u ∈ ℝ^m` has norm at most `G_bar ≥ 0`, then
`‖fderiv ℝ F u‖ ≤ √m * G_bar`. -/
theorem norm_fderiv_le_sqrt_mul {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin m) → E) (u : EuclideanSpace ℝ (Fin m)) {G_bar : ℝ}
    (hG : 0 ≤ G_bar)
    (hpart : ∀ i : Fin m, ‖fderiv ℝ F u (EuclideanSpace.single i 1)‖ ≤ G_bar) :
    ‖fderiv ℝ F u‖ ≤ Real.sqrt m * G_bar :=
  norm_clm_le_sqrt_mul_of_basis_bound (fderiv ℝ F u) hG hpart

/-- **Bilinear operator-norm bound via coordinate partials.** If a continuous bilinear map
`B₂ : ℝ^m × ℝ^m → E` satisfies `‖B₂(e_i, e_j)‖ ≤ H_bar` (`H_bar ≥ 0`) on all pairs of standard
basis vectors, then `‖B₂‖ ≤ m * H_bar`. -/
theorem norm_cmmap_two_le_mul_of_basis_bound {m : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B₂ : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin m)) E)
    {H_bar : ℝ} (hH : 0 ≤ H_bar)
    (hpart : ∀ i j : Fin m,
      ‖B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]‖ ≤ H_bar) :
    ‖B₂‖ ≤ (m : ℝ) * H_bar := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun z ↦ ?_
  simp only [Fin.prod_univ_two]
  let v := z 0
  let w := z 1
  have hz : z = ![v, w] := by
    ext k; fin_cases k <;> rfl
  rw [hz]
  have hexp : B₂ ![v, w] = ∑ i : Fin m, ∑ j : Fin m,
      (v.ofLp i * w.ofLp j) •
        B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
    let sv : EuclideanSpace ℝ (Fin m) := ∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ)
    let sw : EuclideanSpace ℝ (Fin m) := ∑ j : Fin m, w.ofLp j • EuclideanSpace.single j (1 : ℝ)
    have hv : v = sv := euclidean_eq_sum_single v
    have hw : w = sw := euclidean_eq_sum_single w
    conv_lhs => rw [hv, hw]
    have hupd0 : ![sv, sw] =
        Function.update ![sv, sw] 0
          (∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
      ext k; fin_cases k <;> rfl
    have h1 : B₂ ![sv, sw] =
        ∑ i : Fin m, v.ofLp i • B₂ ![EuclideanSpace.single i (1 : ℝ), sw] := by
      conv_lhs => rw [hupd0]
      change B₂.toMultilinearMap (Function.update ![sv, sw] 0
        (∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ))) = _
      rw [B₂.toMultilinearMap.map_update_sum Finset.univ 0
        (fun i ↦ v.ofLp i • EuclideanSpace.single i (1 : ℝ)) ![sv, sw]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change B₂ (Function.update ![sv, sw] 0 (v.ofLp i • EuclideanSpace.single i (1 : ℝ))) = _
      rw [B₂.map_update_smul]
      congr 1
      apply congrArg B₂
      ext k; fin_cases k <;> rfl
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd1 : ![EuclideanSpace.single i (1 : ℝ), sw] =
        Function.update ![EuclideanSpace.single i (1 : ℝ), sw] 1
          (∑ j : Fin m, w.ofLp j • EuclideanSpace.single j (1 : ℝ)) := by
      ext k; fin_cases k <;> rfl
    have h2 : B₂ ![EuclideanSpace.single i (1 : ℝ), sw] =
        ∑ j : Fin m, w.ofLp j •
          B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)] := by
      conv_lhs => rw [hupd1]
      change B₂.toMultilinearMap (Function.update ![EuclideanSpace.single i (1 : ℝ), sw] 1
        (∑ j : Fin m, w.ofLp j • EuclideanSpace.single j (1 : ℝ))) = _
      rw [B₂.toMultilinearMap.map_update_sum Finset.univ 1
        (fun j ↦ w.ofLp j • EuclideanSpace.single j (1 : ℝ))
        ![EuclideanSpace.single i (1 : ℝ), sw]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change B₂ (Function.update ![EuclideanSpace.single i (1 : ℝ), sw] 1
        (w.ofLp j • EuclideanSpace.single j (1 : ℝ))) = _
      rw [B₂.map_update_smul]
      congr 1
      apply congrArg B₂
      ext k; fin_cases k <;> rfl
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hexp]
  calc ‖∑ i : Fin m, ∑ j : Fin m,
        (v.ofLp i * w.ofLp j) •
          B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]‖
      ≤ ∑ i : Fin m, ‖∑ j : Fin m,
          (v.ofLp i * w.ofLp j) •
            B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]‖ :=
          norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
          ‖(v.ofLp i * w.ofLp j) •
            B₂ ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v.ofLp i| * |w.ofLp j| * H_bar := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hpart i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = H_bar * (∑ i : Fin m, |v.ofLp i|) * (∑ j : Fin m, |w.ofLp j|) := by
          have hsum : (∑ i : Fin m, ∑ j : Fin m, |v.ofLp i| * |w.ofLp j| * H_bar) =
              ∑ i : Fin m, |v.ofLp i| * ((∑ j : Fin m, |w.ofLp j|) * H_bar) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc ∑ j : Fin m, |v.ofLp i| * |w.ofLp j| * H_bar
                = ∑ j : Fin m, |v.ofLp i| * (|w.ofLp j| * H_bar) :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
              _ = |v.ofLp i| * ∑ j : Fin m, |w.ofLp j| * H_bar := (Finset.mul_sum _ _ _).symm
              _ = |v.ofLp i| * ((∑ j : Fin m, |w.ofLp j|) * H_bar) := by
                  rw [Finset.sum_mul]
          rw [hsum, ← Finset.sum_mul]
          ring
    _ ≤ H_bar * (Real.sqrt m * ‖v‖) * (Real.sqrt m * ‖w‖) := by
          have hv_le := sum_abs_le_sqrt_mul_norm v
          have hw_le := sum_abs_le_sqrt_mul_norm w
          have hvw : (∑ i : Fin m, |v.ofLp i|) * (∑ j : Fin m, |w.ofLp j|) ≤
              (Real.sqrt m * ‖v‖) * (Real.sqrt m * ‖w‖) :=
            mul_le_mul hv_le hw_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hvw hH
          linarith
    _ = (m : ℝ) * H_bar * (‖v‖ * ‖w‖) := by
          have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
          calc H_bar * (Real.sqrt m * ‖v‖) * (Real.sqrt m * ‖w‖)
              = (Real.sqrt m * Real.sqrt m) * H_bar * (‖v‖ * ‖w‖) := by ring
            _ = (m : ℝ) * H_bar * (‖v‖ * ‖w‖) := by rw [hsq]

/-- **Second-order Fréchet operator-norm estimate from coordinate partials.** If every second
coordinate partial `∂²F / (∂u_i ∂u_j)` at `u ∈ ℝ^m` has norm at most `H_bar ≥ 0`, then
`‖iteratedFDeriv ℝ 2 F u‖ ≤ m * H_bar`. -/
theorem norm_iteratedFDeriv_two_le_mul {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin m) → E) (u : EuclideanSpace ℝ (Fin m)) {H_bar : ℝ}
    (hH : 0 ≤ H_bar)
    (hpart : ∀ i j : Fin m,
      ‖iteratedFDeriv ℝ 2 F u ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤ H_bar) :
    ‖iteratedFDeriv ℝ 2 F u‖ ≤ (m : ℝ) * H_bar :=
  norm_cmmap_two_le_mul_of_basis_bound (iteratedFDeriv ℝ 2 F u) hH hpart

/-! ### 3. Trajectory $W^{1,1}$ Norm and General Ensemble Control Problem $(\mathbf{P})$ -/

/-- The $W^{1,1}([0, T]; \mathbb{R}^n)$ norm $\int_0^T |z(t)|\,dt + \int_0^T |\dot{z}(t)|\,dt$ of a
trajectory $z : \mathbb{R} \to \mathbb{R}^n$. -/
noncomputable def w11Norm {n : ℕ} (T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ t in (0 : ℝ)..T, ‖z t‖) + ∫ t in (0 : ℝ)..T, ‖deriv z t‖

/-- Definitional formula for `w11Norm`. -/
theorem w11Norm_def {n : ℕ} (T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    w11Norm T z = (∫ t in (0 : ℝ)..T, ‖z t‖) + ∫ t in (0 : ℝ)..T, ‖deriv z t‖ := by
  rfl

@[simp]
theorem w11Norm_zero {n : ℕ} (T : ℝ) :
    w11Norm T (0 : ℝ → EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [w11Norm_def]
  simp

/-- On a nonnegative horizon `0 ≤ T`, `w11Norm T z` is nonnegative. -/
theorem w11Norm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ w11Norm T z := by
  rw [w11Norm_def]
  exact add_nonneg (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)
    (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)

/-- General ensemble optimal control problem $(\mathbf{P})$ over a probability space
$(\Omega, \Sigma, \mu)$ on horizon $[0, T]$ with shared measurable control valued in
$U \subseteq \mathbb{R}^m$. -/
structure EnsembleProblem (n m : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Terminal time $T > 0$. -/
  T : ℝ
  /-- Positivity of the terminal time $T > 0$. -/
  hT : 0 < T
  /-- Ensemble probability measure $\mu$ on $(\Omega, \Sigma)$. -/
  μ : Measure Ω
  /-- Witness that $\mu$ is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Control constraint set $U \subseteq \mathbb{R}^m$. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- Ensemble system dynamics $b(t, x, u, \omega)$. -/
  b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω → EuclideanSpace ℝ (Fin n)
  /-- Initial state distribution $x_0 : \Omega \to \mathbb{R}^n$. -/
  x₀ : Ω → EuclideanSpace ℝ (Fin n)
  /-- Measurability of the initial state map $x_0$. -/
  hx₀_meas : Measurable x₀
  /-- Running cost $L(t, x, u, \omega)$. -/
  L : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → Ω → ℝ
  /-- Terminal cost $g(x, \omega)$. -/
  g : EuclideanSpace ℝ (Fin n) → Ω → ℝ

/-- Admissible control set $\mathcal{U}[0, T]$: controls $u : \mathbb{R} \to \mathbb{R}^m$ whose
restriction to $[0, T]$ is Borel measurable and valued in $U$. -/
def IsAdmissibleControl {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  Measurable (Set.domRestrict (Icc 0 P.T) u) ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.U

/-- Definitional formula for `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsAdmissibleControl P u ↔
      Measurable (Set.domRestrict (Icc 0 P.T) u) ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.U := by
  rfl

@[grind =]
theorem isAdmissibleControl_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsAdmissibleControl P u ↔
      Measurable (Set.domRestrict (Icc 0 P.T) u) ∧ ∀ t ∈ Icc 0 P.T, u t ∈ P.U := by
  rfl

/-- Carathéodory/$W^{1,1}$ solution predicate for the ensemble state system $\dot{x}(t, \omega) =
b(t, x(t, \omega), u(t), \omega)$ on $[0, T]$ with $x(0, \omega) = x_0(\omega)$. -/
def IsEnsembleSolution {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ x t ω) 0 P.T) ∧
    (∀ ω, x 0 ω = P.x₀ ω) ∧
    (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
      HasDerivAt (fun s ↦ x s ω) (P.b t (x t ω) (u t) ω) t)

/-- Definitional formula for `IsEnsembleSolution`. -/
theorem isEnsembleSolution_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsEnsembleSolution P u x ↔
      (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ x t ω) 0 P.T) ∧
        (∀ ω, x 0 ω = P.x₀ ω) ∧
        (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
          HasDerivAt (fun s ↦ x s ω) (P.b t (x t ω) (u t) ω) t) := by
  rfl

@[grind =]
theorem isEnsembleSolution_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsEnsembleSolution P u x ↔
      (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ x t ω) 0 P.T) ∧
        (∀ ω, x 0 ω = P.x₀ ω) ∧
        (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
          HasDerivAt (fun s ↦ x s ω) (P.b t (x t ω) (u t) ω) t) := by
  rfl

/-- Admissible control-state pair $(u, x)$ for problem $(\mathbf{P})$: $u \in \mathcal{U}[0, T]$,
each $\omega \mapsto x(t, \omega)$ is measurable for $t \in [0, T]$, and for every $\omega \in
\Omega$, $x(\cdot, \omega)$ is the unique solution of the forward state equation on $[0, T]$. -/
def IsAdmissiblePair {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAdmissibleControl P u ∧
    (∀ t ∈ Icc 0 P.T, Measurable fun ω ↦ x t ω) ∧
    IsEnsembleSolution P u x ∧
    (∀ ω (y : ℝ → EuclideanSpace ℝ (Fin n)),
      AbsolutelyContinuousOnInterval y 0 P.T → y 0 = P.x₀ ω →
      (∀ᵐ t ∂volume.restrict (Icc 0 P.T), HasDerivAt y (P.b t (y t) (u t) ω) t) →
      EqOn y (fun t ↦ x t ω) (Icc 0 P.T))

/-- Definitional formula for `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsAdmissiblePair P u x ↔
      IsAdmissibleControl P u ∧
        (∀ t ∈ Icc 0 P.T, Measurable fun ω ↦ x t ω) ∧
        IsEnsembleSolution P u x ∧
        (∀ ω (y : ℝ → EuclideanSpace ℝ (Fin n)),
          AbsolutelyContinuousOnInterval y 0 P.T → y 0 = P.x₀ ω →
          (∀ᵐ t ∂volume.restrict (Icc 0 P.T), HasDerivAt y (P.b t (y t) (u t) ω) t) →
          EqOn y (fun t ↦ x t ω) (Icc 0 P.T)) := by
  rfl

@[grind =]
theorem isAdmissiblePair_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsAdmissiblePair P u x ↔
      IsAdmissibleControl P u ∧
        (∀ t ∈ Icc 0 P.T, Measurable fun ω ↦ x t ω) ∧
        IsEnsembleSolution P u x ∧
        (∀ ω (y : ℝ → EuclideanSpace ℝ (Fin n)),
          AbsolutelyContinuousOnInterval y 0 P.T → y 0 = P.x₀ ω →
          (∀ᵐ t ∂volume.restrict (Icc 0 P.T), HasDerivAt y (P.b t (y t) (u t) ω) t) →
          EqOn y (fun t ↦ x t ω) (Icc 0 P.T)) := by
  rfl

/-- Ensemble-averaged running cost $\overline{L}(t, x_t, u_t) := \mathbb{E}_\omega[L(t, x_t(\omega),
u_t, \omega)]$. -/
noncomputable def avgRunningCost {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (t : ℝ) (x_t : Ω → EuclideanSpace ℝ (Fin n))
    (u_t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ ω, P.L t (x_t ω) u_t ω ∂P.μ

@[simp]
theorem avgRunningCost_apply {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (t : ℝ) (x_t : Ω → EuclideanSpace ℝ (Fin n))
    (u_t : EuclideanSpace ℝ (Fin m)) :
    avgRunningCost P t x_t u_t = ∫ ω, P.L t (x_t ω) u_t ω ∂P.μ := by
  rfl

/-- Ensemble-averaged terminal cost $\overline{g}(x_T) := \mathbb{E}_\omega[g(x_T(\omega),
\omega)]$. -/
noncomputable def avgTerminalCost {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (x_T : Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, P.g (x_T ω) ω ∂P.μ

@[simp]
theorem avgTerminalCost_apply {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (x_T : Ω → EuclideanSpace ℝ (Fin n)) :
    avgTerminalCost P x_T = ∫ ω, P.g (x_T ω) ω ∂P.μ := by
  rfl

/-- Expected ensemble cost functional $J(u) := \int_0^T \mathbb{E}_\omega[L(t, x(t, \omega), u(t),
\omega)]\,dt + \mathbb{E}_\omega[g(x(T, \omega), \omega)]$. -/
noncomputable def ensembleCost {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x t ω) (u t) ω ∂P.μ) + ∫ ω, P.g (x P.T ω) ω ∂P.μ

/-- Definitional formula for `ensembleCost`. -/
theorem ensembleCost_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    ensembleCost P u x =
      (∫ t in (0 : ℝ)..P.T, ∫ ω, P.L t (x t ω) (u t) ω ∂P.μ) + ∫ ω, P.g (x P.T ω) ω ∂P.μ := by
  rfl

/-- Representation of `ensembleCost` via ensemble-averaged running and terminal costs
$\overline{L}$ and $\overline{g}$. -/
theorem ensembleCost_eq_avg {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    ensembleCost P u x =
      (∫ t in (0 : ℝ)..P.T, avgRunningCost P t (x t) (u t)) + avgTerminalCost P (x P.T) := by
  rfl

/-- Global optimality of an admissible pair $(u^*, x^*)$ for problem $(\mathbf{P})$. -/
def IsOptimalPair {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAdmissiblePair P u_star x_star ∧
    ∀ u x, IsAdmissiblePair P u x → ensembleCost P u_star x_star ≤ ensembleCost P u x

/-- Definitional formula for `IsOptimalPair`. -/
theorem isOptimalPair_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsOptimalPair P u_star x_star ↔
      IsAdmissiblePair P u_star x_star ∧
        ∀ u x, IsAdmissiblePair P u x → ensembleCost P u_star x_star ≤ ensembleCost P u x := by
  rfl

@[grind =]
theorem isOptimalPair_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsOptimalPair P u_star x_star ↔
      IsAdmissiblePair P u_star x_star ∧
        ∀ u x, IsAdmissiblePair P u x → ensembleCost P u_star x_star ≤ ensembleCost P u x := by
  rfl

/-- $W^{1,1}$-local minimizer for problem $(\mathbf{P})$: there exists $\varepsilon > 0$ such that
$J(u^*) \le J(u)$ for every admissible $(u, x)$ satisfying $\|x^*(\cdot, \omega) - x(\cdot,
\omega)\|_{W^{1,1}} \le \varepsilon$ for all $\omega \in \Omega$. -/
def IsW11LocalMinimizer {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAdmissiblePair P u_star x_star ∧
    ∃ ε > 0, ∀ u x, IsAdmissiblePair P u x →
      (∀ ω, w11Norm P.T (fun t ↦ x_star t ω - x t ω) ≤ ε) →
      ensembleCost P u_star x_star ≤ ensembleCost P u x

/-- Definitional formula for `IsW11LocalMinimizer`. -/
theorem isW11LocalMinimizer_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsW11LocalMinimizer P u_star x_star ↔
      IsAdmissiblePair P u_star x_star ∧
        ∃ ε > 0, ∀ u x, IsAdmissiblePair P u x →
          (∀ ω, w11Norm P.T (fun t ↦ x_star t ω - x t ω) ≤ ε) →
          ensembleCost P u_star x_star ≤ ensembleCost P u x := by
  rfl

@[grind =]
theorem isW11LocalMinimizer_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsW11LocalMinimizer P u_star x_star ↔
      IsAdmissiblePair P u_star x_star ∧
        ∃ ε > 0, ∀ u x, IsAdmissiblePair P u x →
          (∀ ω, w11Norm P.T (fun t ↦ x_star t ω - x t ω) ≤ ε) →
          ensembleCost P u_star x_star ≤ ensembleCost P u x := by
  rfl

/-- Every globally optimal admissible pair is a $W^{1,1}$-local minimizer. -/
theorem IsOptimalPair.isW11LocalMinimizer {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star : ℝ → Ω → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalPair P u_star x_star) :
    IsW11LocalMinimizer P u_star x_star := by
  rw [isOptimalPair_iff] at hopt
  rw [isW11LocalMinimizer_iff]
  exact ⟨hopt.1, 1, zero_lt_one, fun u x hadm _ ↦ hopt.2 u x hadm⟩

/-- Ensemble Pontryagin Hamiltonian functional
$H(x_t, p_t, u_t, t) := \mathbb{E}_\omega[p_t(\omega) \cdot b(t, x_t(\omega), u_t, \omega) -
L(t, x_t(\omega), u_t, \omega)]$. -/
noncomputable def ensembleHamiltonian {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (x_t p_t : Ω → EuclideanSpace ℝ (Fin n))
    (u_t : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∫ ω, (⟪p_t ω, P.b t (x_t ω) u_t ω⟫_ℝ - P.L t (x_t ω) u_t ω) ∂P.μ

/-- Definitional formula for `ensembleHamiltonian`. -/
@[simp]
theorem ensembleHamiltonian_apply {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (x_t p_t : Ω → EuclideanSpace ℝ (Fin n))
    (u_t : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ensembleHamiltonian P x_t p_t u_t t =
      ∫ ω, (⟪p_t ω, P.b t (x_t ω) u_t ω⟫_ℝ - P.L t (x_t ω) u_t ω) ∂P.μ := by
  rfl

/-- Adjoint equation predicate for problem $(\mathbf{P})$: $p(\cdot, \omega) \in W^{1,1}([0, T];
\mathbb{R}^n)$, $p(T, \omega) = -\nabla_x g(x^*(T, \omega), \omega)$, and $\dot{p}(t, \omega) =
-\nabla_x b(t, x^*(t, \omega), u^*(t), \omega)^\top p(t, \omega) +
\nabla_x L(t, x^*(t, \omega), u^*(t), \omega)$ for a.e. $t \in [0, T]$. -/
def IsEnsembleAdjoint {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star p : ℝ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 P.T) ∧
    (∀ ω, p P.T ω = -gradient (fun y ↦ P.g y ω) (x_star P.T ω)) ∧
    (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
      HasDerivAt (fun s ↦ p s ω)
        (-((fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω)).adjoint (p t ω)) +
          gradient (fun y ↦ P.L t y (u_star t) ω) (x_star t ω)) t)

/-- Definitional formula for `IsEnsembleAdjoint`. -/
theorem isEnsembleAdjoint_def {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : EnsembleProblem n m Ω) (u_star : ℝ → EuclideanSpace ℝ (Fin m))
    (x_star p : ℝ → Ω → EuclideanSpace ℝ (Fin n)) :
    IsEnsembleAdjoint P u_star x_star p ↔
      (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 P.T) ∧
        (∀ ω, p P.T ω = -gradient (fun y ↦ P.g y ω) (x_star P.T ω)) ∧
        (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
          HasDerivAt (fun s ↦ p s ω)
            (-((fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω)).adjoint (p t ω)) +
              gradient (fun y ↦ P.L t y (u_star t) ω) (x_star t ω)) t) := by
  rfl

@[grind =]
theorem isEnsembleAdjoint_iff {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : EnsembleProblem n m Ω} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    {x_star p : ℝ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsEnsembleAdjoint P u_star x_star p ↔
      (∀ ω, AbsolutelyContinuousOnInterval (fun t ↦ p t ω) 0 P.T) ∧
        (∀ ω, p P.T ω = -gradient (fun y ↦ P.g y ω) (x_star P.T ω)) ∧
        (∀ ω, ∀ᵐ t ∂volume.restrict (Icc 0 P.T),
          HasDerivAt (fun s ↦ p s ω)
            (-((fderiv ℝ (fun y ↦ P.b t y (u_star t) ω) (x_star t ω)).adjoint (p t ω)) +
              gradient (fun y ↦ P.L t y (u_star t) ω) (x_star t ω)) t) := by
  rfl

/-! ### 4. State-Space Model Training Problem $(\mathbf{PS})$ and Assumption 2.1 -/

/-- State-space model ensemble training problem $(\mathbf{PS})$ approximating a target map
$\mathcal{F} : \tilde{\Omega} \to \Omega'$ from input trajectories in $C([0, T]; \mathbb{R}^d)$ to
output trajectories in $C([0, T]; \mathbb{R}^{d'})$ via hidden state dynamics
$\dot{x}(t, \omega) = A(t, \omega; u(t)) x(t, \omega) + B(t, \omega; u(t))$ and linear readout
$y(t, \omega) = C x(t, \omega)$. -/
structure SSMProblem (n m d d' : ℕ) where
  /-- Terminal horizon $T > 0$. -/
  T : ℝ
  /-- Positivity of $T > 0$. -/
  hT : 0 < T
  /-- Data-fitting weight $\alpha > 0$. -/
  α : ℝ
  /-- Positivity of $\alpha > 0$. -/
  hα : 0 < α
  /-- Control regularization weight $\beta > 0$. -/
  β : ℝ
  /-- Positivity of $\beta > 0$. -/
  hβ : 0 < β
  /-- Ambient bounded open input neighborhood $\tilde{\Omega} \subseteq C([0, T]; \mathbb{R}^d)$. -/
  ΩTilde : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))
  /-- Ensemble input set $\Omega \subseteq \tilde{\Omega}$. -/
  ΩSet : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))
  /-- Inclusion $\Omega \subseteq \tilde{\Omega}$. -/
  hΩ_sub : ΩSet ⊆ ΩTilde
  /-- Borel probability measure $\mu$ on $\Omega$. -/
  μ : Measure ↥ΩSet
  /-- Witness that $\mu$ is a probability measure on $\Omega$. -/
  isProb : IsProbabilityMeasure μ
  /-- Target output set $\Omega' \subseteq C([0, T]; \mathbb{R}^{d'})$. -/
  ΩOut : Set C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))
  /-- Target input-output operator $\mathcal{F} : \tilde{\Omega} \to \Omega'$. -/
  FTarget : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
    C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d'))
  /-- Mapping property $\mathcal{F}(\tilde{\Omega}) \subseteq \Omega'$. -/
  hF_maps : MapsTo FTarget ΩTilde ΩOut
  /-- Initial hidden-state map $x_0 : \tilde{\Omega} \to \mathbb{R}^n$. -/
  x₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin n)
  /-- Continuity of $x_0$ on $\Omega$ (implied by $C^1$ regularity on $\tilde{\Omega}$). -/
  hx₀_cont : ContinuousOn x₀ ΩSet
  /-- Control parameter space $U \subseteq \mathbb{R}^m$. -/
  U : Set (EuclideanSpace ℝ (Fin m))
  /-- Parameterized state transition matrix $A(t, \omega; u) \in \mathbb{R}^{n \times n}$. -/
  A : ℝ → C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m) →
    Matrix (Fin n) (Fin n) ℝ
  /-- Parameterized state input vector $B(t, \omega; u) \in \mathbb{R}^n$. -/
  B : ℝ → C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)
  /-- Constant linear readout matrix $C \in \mathbb{R}^{d' \times n}$. -/
  C : Matrix (Fin d') (Fin n) ℝ

/-- Evaluation of the target trajectory $\mathcal{F}(\omega)$ at time $t \in \mathbb{R}$ clamped to
$[0, T]$ (agreeing with $\mathcal{F}(\omega)(t)$ for all $t \in [0, T]$). -/
noncomputable def ssmTargetAt {n m d d' : ℕ} (S : SSMProblem n m d d')
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) : EuclideanSpace ℝ (Fin d') :=
  S.FTarget ω (Set.projIcc 0 S.T S.hT.le t)

/-- Definitional formula for `ssmTargetAt`. -/
theorem ssmTargetAt_def {n m d d' : ℕ} (S : SSMProblem n m d d')
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ssmTargetAt S ω t = S.FTarget ω (Set.projIcc 0 S.T S.hT.le t) := by rfl

@[simp]
theorem ssmTargetAt_of_mem {n m d d' : ℕ} (S : SSMProblem n m d d')
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    ssmTargetAt S ω t = S.FTarget ω ⟨t, ht⟩ := by
  change S.FTarget ω (Set.projIcc 0 S.T S.hT.le t) = S.FTarget ω ⟨t, ht⟩
  rw [Set.projIcc_of_mem S.hT.le ht]

/-- Linear-in-state SSM drift $b(t, x, u, \omega) := A(t, \omega; u) x + B(t, \omega; u)$. -/
noncomputable def ssmDrift {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin n) :=
  matVec (S.A t ω u) x + S.B t ω u

@[simp]
theorem ssmDrift_apply {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmDrift S t x u ω = matVec (S.A t ω u) x + S.B t ω u := by rfl

/-- Linear readout $y = C x \in \mathbb{R}^{d'}$ from hidden state $x \in \mathbb{R}^n$. -/
noncomputable def ssmReadout {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d') :=
  matVec S.C x

@[simp]
theorem ssmReadout_apply {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x : EuclideanSpace ℝ (Fin n)) :
    ssmReadout S x = matVec S.C x := by rfl

/-- Running cost $L(t, x, u, \omega) := \alpha |C x - \mathcal{F}(\omega)(t)|^2 + \beta |u|^2$ of
problem $(\mathbf{PS})$. -/
noncomputable def ssmRunningCost {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) : ℝ :=
  S.α * ‖matVec S.C x - ssmTargetAt S ω t‖ ^ 2 + S.β * ‖u‖ ^ 2

@[simp]
theorem ssmRunningCost_apply {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) :
    ssmRunningCost S t x u ω =
      S.α * ‖matVec S.C x - ssmTargetAt S ω t‖ ^ 2 + S.β * ‖u‖ ^ 2 := by rfl

/-- Canonical embedding realizing problem $(\mathbf{PS})$ as a special instance of the general
ensemble optimal control problem $(\mathbf{P})$ with $g \equiv 0$. -/
noncomputable def SSMProblem.toEnsembleProblem {n m d d' : ℕ} (S : SSMProblem n m d d') :
    EnsembleProblem n m ↥S.ΩSet where
  T := S.T
  hT := S.hT
  μ := S.μ
  isProb := S.isProb
  U := S.U
  b t x u ω := ssmDrift S t x u ω.val
  x₀ ω := S.x₀ ω.val
  hx₀_meas := S.hx₀_cont.domRestrict.measurable
  L t x u ω := ssmRunningCost S t x u ω.val
  g _ _ := 0

@[simp]
theorem SSMProblem.toEnsembleProblem_T {n m d d' : ℕ} (S : SSMProblem n m d d') :
    S.toEnsembleProblem.T = S.T := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_U {n m d d' : ℕ} (S : SSMProblem n m d d') :
    S.toEnsembleProblem.U = S.U := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_μ {n m d d' : ℕ} (S : SSMProblem n m d d') :
    S.toEnsembleProblem.μ = S.μ := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_b {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (ω : ↥S.ΩSet) :
    S.toEnsembleProblem.b t x u ω = ssmDrift S t x u ω.val := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_x₀ {n m d d' : ℕ} (S : SSMProblem n m d d')
    (ω : ↥S.ΩSet) :
    S.toEnsembleProblem.x₀ ω = S.x₀ ω.val := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_L {n m d d' : ℕ} (S : SSMProblem n m d d') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (ω : ↥S.ΩSet) :
    S.toEnsembleProblem.L t x u ω = ssmRunningCost S t x u ω.val := by rfl

@[simp]
theorem SSMProblem.toEnsembleProblem_g {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x : EuclideanSpace ℝ (Fin n)) (ω : ↥S.ΩSet) :
    S.toEnsembleProblem.g x ω = 0 := by rfl

/-- Expected cost functional $J(u)$ of problem $(\mathbf{PS})$. -/
noncomputable def ssmCost {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ensembleCost S.toEnsembleProblem u x

/-- Definitional formula for `ssmCost`. -/
theorem ssmCost_def {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) :
    ssmCost S u x = ensembleCost S.toEnsembleProblem u x := by rfl

/-- Equivalence of the combined and split forms of the $(\mathbf{PS})$ cost functional:
$\int_0^T \mathbb{E}_\omega[\alpha |C x - \mathcal{F}(\omega)(t)|^2 + \beta |u(t)|^2]\,dt =
\alpha \int_0^T \mathbb{E}_\omega |C x - \mathcal{F}(\omega)(t)|^2\,dt +
\beta \int_0^T |u(t)|^2\,dt$. -/
theorem ssmCost_eq_split {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n))
    (hfit_int : ∀ t ∈ Icc 0 S.T,
      Integrable (fun ω : ↥S.ΩSet ↦ ‖matVec S.C (x t ω) - ssmTargetAt S ω.val t‖ ^ 2) S.μ)
    (hfit_time : IntervalIntegrable
      (fun t ↦ ∫ ω : ↥S.ΩSet, ‖matVec S.C (x t ω) - ssmTargetAt S ω.val t‖ ^ 2 ∂S.μ)
      volume 0 S.T)
    (hu_time : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 S.T) :
    ssmCost S u x =
      S.α * (∫ t in (0 : ℝ)..S.T,
        ∫ ω : ↥S.ΩSet, ‖matVec S.C (x t ω) - ssmTargetAt S ω.val t‖ ^ 2 ∂S.μ) +
      S.β * ∫ t in (0 : ℝ)..S.T, ‖u t‖ ^ 2 := by
  have : IsProbabilityMeasure S.μ := S.isProb
  rw [ssmCost, ensembleCost_def]
  simp only [SSMProblem.toEnsembleProblem, ssmRunningCost_apply, integral_zero, add_zero]
  have hcongr : EqOn
      (fun t ↦ ∫ ω : ↥S.ΩSet,
        (S.α * ‖matVec S.C (x t ω) - ssmTargetAt S ω.val t‖ ^ 2 + S.β * ‖u t‖ ^ 2) ∂S.μ)
      (fun t ↦ S.α * (∫ ω : ↥S.ΩSet, ‖matVec S.C (x t ω) - ssmTargetAt S ω.val t‖ ^ 2 ∂S.μ) +
        S.β * ‖u t‖ ^ 2)
      (uIcc 0 S.T) := by
    intro t ht
    rw [uIcc_of_le S.hT.le] at ht
    dsimp only
    rw [integral_add ((hfit_int t ht).const_mul S.α) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hfit_time.const_mul S.α) (hu_time.const_mul S.β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Nonnegativity of `ssmCost` for every control-trajectory pair. -/
theorem ssmCost_nonneg {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) :
    0 ≤ ssmCost S u x := by
  rw [ssmCost, ensembleCost_def]
  simp only [SSMProblem.toEnsembleProblem, ssmRunningCost_apply, integral_zero, add_zero]
  refine intervalIntegral.integral_nonneg S.hT.le fun t _ ↦ integral_nonneg fun ω ↦ ?_
  exact add_nonneg (mul_nonneg S.hα.le (sq_nonneg _)) (mul_nonneg S.hβ.le (sq_nonneg _))

/-- Pontryagin Hamiltonian functional $H(x_t, p_t, u, t)$ for problem $(\mathbf{PS})$. -/
noncomputable def ssmHamiltonian {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  ∫ ω : ↥S.ΩSet,
    (⟪p_t ω, matVec (S.A t ω.val u) (x_t ω) + S.B t ω.val u⟫_ℝ -
      S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.val t‖ ^ 2 -
      S.β * ‖u‖ ^ 2) ∂S.μ

@[simp]
theorem ssmHamiltonian_apply {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ssmHamiltonian S x_t p_t u t =
      ∫ ω : ↥S.ΩSet,
        (⟪p_t ω, matVec (S.A t ω.val u) (x_t ω) + S.B t ω.val u⟫_ℝ -
          S.α * ‖matVec S.C (x_t ω) - ssmTargetAt S ω.val t‖ ^ 2 -
          S.β * ‖u‖ ^ 2) ∂S.μ := by rfl

/-- Agreement between `ssmHamiltonian` and `ensembleHamiltonian S.toEnsembleProblem`. -/
theorem ssmHamiltonian_eq_ensembleHamiltonian {n m d d' : ℕ} (S : SSMProblem n m d d')
    (x_t p_t : ↥S.ΩSet → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ssmHamiltonian S x_t p_t u t = ensembleHamiltonian S.toEnsembleProblem x_t p_t u t := by
  rw [ssmHamiltonian_apply, ensembleHamiltonian_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [SSMProblem.toEnsembleProblem, ssmDrift_apply, ssmRunningCost_apply]
  ring

/-- Forward state trajectory predicate for $(\mathbf{PS})$ at a single input $\omega$:
$x(\cdot) \in W^{1,1}([0, T]; \mathbb{R}^n)$, $x(0) = x_0(\omega)$, and $\dot{x}(t) =
A(t, \omega; u(t)) x(t) + B(t, \omega; u(t))$ for a.e. $t \in [0, T]$. -/
def IsSSMStateTrajectory {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (x_ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  AbsolutelyContinuousOnInterval x_ω 0 S.T ∧
    x_ω 0 = S.x₀ ω ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
      HasDerivAt x_ω (matVec (S.A t ω (u t)) (x_ω t) + S.B t ω (u t)) t

@[grind =]
theorem isSSMStateTrajectory_iff {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))}
    {x_ω : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSSMStateTrajectory S u ω x_ω ↔
      AbsolutelyContinuousOnInterval x_ω 0 S.T ∧
        x_ω 0 = S.x₀ ω ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
          HasDerivAt x_ω (matVec (S.A t ω (u t)) (x_ω t) + S.B t ω (u t)) t := by
  rfl

/-- Backward adjoint trajectory predicate for $(\mathbf{PS})$ at a single input $\omega$:
$p(\cdot) \in W^{1,1}([0, T]; \mathbb{R}^n)$, $p(T) = 0$, and $\dot{p}(t) =
-A(t, \omega; u(t))^\top p(t) + 2 \alpha C^\top (C x(t) - \mathcal{F}(\omega)(t))$ for a.e.
$t \in [0, T]$. -/
def IsSSMAdjointTrajectory {n m d d' : ℕ} (S : SSMProblem n m d d')
    (u : ℝ → EuclideanSpace ℝ (Fin m))
    (ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
    (x_ω p_ω : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  AbsolutelyContinuousOnInterval p_ω 0 S.T ∧
    p_ω S.T = 0 ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
      HasDerivAt p_ω
        (-matVec (S.A t ω (u t))ᵀ (p_ω t) +
          (2 * S.α) • matVec S.Cᵀ (matVec S.C (x_ω t) - ssmTargetAt S ω t)) t

@[grind =]
theorem isSSMAdjointTrajectory_iff {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))}
    {x_ω p_ω : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsSSMAdjointTrajectory S u ω x_ω p_ω ↔
      AbsolutelyContinuousOnInterval p_ω 0 S.T ∧
        p_ω S.T = 0 ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 S.T),
          HasDerivAt p_ω
            (-matVec (S.A t ω (u t))ᵀ (p_ω t) +
              (2 * S.α) • matVec S.Cᵀ (matVec S.C (x_ω t) - ssmTargetAt S ω t)) t := by
  rfl

/-- Supremum constants $G_A, G_B, H_A, H_B$ of the first- and second-order $u$-derivatives of $A$
and $B$ over $[0, T] \times \tilde{\Omega} \times U$. -/
noncomputable def constGA {n m d d' : ℕ} (S : SSMProblem n m d d') : ℝ :=
  sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
    ‖fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))

/-- Definitional formula for `constGA`. -/
theorem constGA_def {n m d d' : ℕ} (S : SSMProblem n m d d') :
    constGA S =
      sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        ‖fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) := by rfl

/-- Supremum constant $G_B := \sup_{(t, \omega, u)} \|D_u B(t, \omega; u)\|_{\mathrm{op}}$. -/
noncomputable def constGB {n m d d' : ℕ} (S : SSMProblem n m d d') : ℝ :=
  sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
    ‖fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))

/-- Definitional formula for `constGB`. -/
theorem constGB_def {n m d d' : ℕ} (S : SSMProblem n m d d') :
    constGB S =
      sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        ‖fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) := by rfl

/-- Supremum constant $H_A := \sup_{(t, \omega, u)} \|D_u^2 A(t, \omega; u)\|_{\mathrm{op}}$. -/
noncomputable def constHA {n m d d' : ℕ} (S : SSMProblem n m d d') : ℝ :=
  sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
    ‖iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))

/-- Definitional formula for `constHA`. -/
theorem constHA_def {n m d d' : ℕ} (S : SSMProblem n m d d') :
    constHA S =
      sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        ‖iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) ''
        (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) := by rfl

/-- Supremum constant $H_B := \sup_{(t, \omega, u)} \|D_u^2 B(t, \omega; u)\|_{\mathrm{op}}$. -/
noncomputable def constHB {n m d d' : ℕ} (S : SSMProblem n m d d') : ℝ :=
  sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
    ‖iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))

/-- Definitional formula for `constHB`. -/
theorem constHB_def {n m d d' : ℕ} (S : SSMProblem n m d d') :
    constHB S =
      sSup ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        ‖iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) ''
        (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) := by rfl

/-- Supremum norm $\|x_0\| := \sup_{\omega \in \Omega} |x_0(\omega)|$ of the continuous initial
condition restricted to the compact ensemble set $\Omega$. -/
noncomputable def supNormX0 {n m d d' : ℕ} (S : SSMProblem n m d d') : ℝ :=
  sSup ((fun ω : ↥S.ΩSet ↦ ‖S.x₀ ω.val‖) '' Set.univ)

/-- Definitional formula for `supNormX0`. -/
theorem supNormX0_def {n m d d' : ℕ} (S : SSMProblem n m d d') :
    supNormX0 S = sSup ((fun ω : ↥S.ΩSet ↦ ‖S.x₀ ω.val‖) '' Set.univ) := by rfl

/-- State uniform bound constant $M_X := (\|x_0\| + T M_B) e^{T M_A}$. -/
noncomputable def constMX {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) : ℝ :=
  (supNormX0 S + S.T * M_B) * Real.exp (S.T * M_A)

/-- Definitional formula for `constMX`. -/
theorem constMX_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) :
    constMX S M_A M_B = (supNormX0 S + S.T * M_B) * Real.exp (S.T * M_A) := by rfl

/-- Adjoint uniform bound constant $M_P := 2 \alpha T |C| (|C| M_X + M_{\Omega'}) e^{T M_A}$. -/
noncomputable def constMP {n m d d' : ℕ} (S : SSMProblem n m d d')
    (M_out M_A M_B : ℝ) : ℝ :=
  2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out) * Real.exp (S.T * M_A)

/-- Definitional formula for `constMP`. -/
theorem constMP_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_out M_A M_B : ℝ) :
    constMP S M_out M_A M_B =
      2 * S.α * S.T * ‖S.C‖ * (‖S.C‖ * constMX S M_A M_B + M_out) * Real.exp (S.T * M_A) := by rfl

/-- State sensitivity constant $C_X := (G_A M_X + G_B) e^{M_A T}$. -/
noncomputable def constCX {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) : ℝ :=
  (constGA S * constMX S M_A M_B + constGB S) * Real.exp (M_A * S.T)

/-- Definitional formula for `constCX`. -/
theorem constCX_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_A M_B : ℝ) :
    constCX S M_A M_B =
      (constGA S * constMX S M_A M_B + constGB S) * Real.exp (M_A * S.T) := by rfl

/-- Second-order error constant $C_E := \frac{1}{2} C_X T (M_P G_A + \alpha |C|^2 C_X T)$. -/
noncomputable def constCE {n m d d' : ℕ} (S : SSMProblem n m d d')
    (M_out M_A M_B : ℝ) : ℝ :=
  (1 / 2) * constCX S M_A M_B * S.T *
    (constMP S M_out M_A M_B * constGA S + S.α * ‖S.C‖ ^ 2 * constCX S M_A M_B * S.T)

/-- Definitional formula for `constCE`. -/
theorem constCE_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_out M_A M_B : ℝ) :
    constCE S M_out M_A M_B =
      (1 / 2) * constCX S M_A M_B * S.T *
        (constMP S M_out M_A M_B * constGA S +
          S.α * ‖S.C‖ ^ 2 * constCX S M_A M_B * S.T) := by rfl

/-- Critical regularization threshold $\beta_0 := \frac{1}{2} M_P (H_A M_X + H_B) + C_E$. -/
noncomputable def constBeta0 {n m d d' : ℕ} (S : SSMProblem n m d d')
    (M_out M_A M_B : ℝ) : ℝ :=
  (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
    constCE S M_out M_A M_B

/-- Definitional formula for `constBeta0`. -/
theorem constBeta0_def {n m d d' : ℕ} (S : SSMProblem n m d d') (M_out M_A M_B : ℝ) :
    constBeta0 S M_out M_A M_B =
      (1 / 2) * constMP S M_out M_A M_B * (constHA S * constMX S M_A M_B + constHB S) +
        constCE S M_out M_A M_B := by rfl

/-- Standing structural and regularity assumptions (1)–(8) on problem $(\mathbf{PS})$ with explicit
positive upper bounds $M_{\Omega'}, M_A, M_B > 0$. -/
structure SSMMainAssumption {n m d d' : ℕ} (S : SSMProblem n m d d')
    (M_out M_A M_B : ℝ) : Prop where
  /-- (1) $\tilde{\Omega}$ is bounded and open, and $\Omega$ is compact and convex. -/
  isOpen_tilde : IsOpen S.ΩTilde
  isBounded_tilde : Bornology.IsBounded S.ΩTilde
  isCompact_omega : IsCompact S.ΩSet
  convex_omega : Convex ℝ S.ΩSet
  /-- (2) $\Omega'$ is compact and bounded by $M_{\Omega'} > 0$. -/
  isCompact_out : IsCompact S.ΩOut
  hM_out_pos : 0 < M_out
  bound_out : ∀ ω' ∈ S.ΩOut, ‖ω'‖ ≤ M_out
  /-- (3) $\mathcal{F}$ and $x_0$ are $C^1$ Fréchet differentiable on $\tilde{\Omega}$. -/
  contDiff_F : ContDiffOn ℝ 1 S.FTarget S.ΩTilde
  contDiff_x0 : ContDiffOn ℝ 1 S.x₀ S.ΩTilde
  /-- (4) $U$ is nonempty, convex, and compact in $\mathbb{R}^m$. -/
  nonempty_U : S.U.Nonempty
  convex_U : Convex ℝ S.U
  isCompact_U : IsCompact S.U
  /-- (5) $A$ and $B$ are jointly continuous on $[0, T] \times \tilde{\Omega} \times U$ and bounded
  by $M_A, M_B > 0$. -/
  continuous_A : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      S.A p.1 p.2.1 p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_B : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      S.B p.1 p.2.1 p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  hM_A_pos : 0 < M_A
  hM_B_pos : 0 < M_B
  bound_A : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.A t ω u‖ ≤ M_A
  bound_B : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ‖S.B t ω u‖ ≤ M_B
  /-- (6a) $A(t, \omega; \cdot)$ and $B(t, \omega; \cdot)$ are $C^2$ on an open neighborhood of $U$
  with jointly continuous first and second $u$-derivatives on $[0, T] \times \tilde{\Omega} \times
  U$. -/
  exists_open_contDiff_u : ∃ V_U : Set (EuclideanSpace ℝ (Fin m)),
    IsOpen V_U ∧ S.U ⊆ V_U ∧
      ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde,
        ContDiffOn ℝ 2 (fun u ↦ S.A t ω u) V_U ∧ ContDiffOn ℝ 2 (fun u ↦ S.B t ω u) V_U
  continuous_duA : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_duB : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_d2uA : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_d2uB : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  /-- (6b) Finiteness of the operator-norm suprema $G_A, G_B, H_A, H_B$. -/
  bddAbove_duA : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_duB : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖fderiv ℝ (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_d2uA : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖iteratedFDeriv ℝ 2 (fun u ↦ S.A p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  bddAbove_d2uB : BddAbove
    ((fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      ‖iteratedFDeriv ℝ 2 (fun u ↦ S.B p.1 p.2.1 u) p.2.2‖) '' (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
  /-- (6c) Equicontinuity of $D_u A$ and $D_u B$ in $t \in [0, T]$ uniformly over
  $\tilde{\Omega} \times U$. -/
  equicont_du : ∃ θ_A θ_B : ℝ → ℝ,
    IsModulusOfContinuity θ_A ∧ IsModulusOfContinuity θ_B ∧
      (∀ t ∈ Icc 0 S.T, ∀ s ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
        ‖fderiv ℝ (fun v ↦ S.A t ω v) u - fderiv ℝ (fun v ↦ S.A s ω v) u‖ ≤ θ_A |t - s|) ∧
      (∀ t ∈ Icc 0 S.T, ∀ s ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
        ‖fderiv ℝ (fun v ↦ S.B t ω v) u - fderiv ℝ (fun v ↦ S.B s ω v) u‖ ≤ θ_B |t - s|)
  /-- (7) Fréchet differentiability of $A$ and $B$ in $\omega \in \tilde{\Omega}$ with jointly
  continuous Fréchet derivatives $\partial_\omega A$ and $\partial_\omega B$. -/
  differentiable_omega_A : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
    DifferentiableAt ℝ (fun ω' ↦ S.A t ω' u) ω
  differentiable_omega_B : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U,
    DifferentiableAt ℝ (fun ω' ↦ S.B t ω' u) ω
  continuous_domega_A : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun ω' ↦ S.A p.1 ω' p.2.2) p.2.1)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  continuous_domega_B : ContinuousOn
    (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ (fun ω' ↦ S.B p.1 ω' p.2.2) p.2.1)
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)
  /-- (8) Full column rank of the readout matrix $C \in \mathbb{R}^{d' \times n}$ ($d' \ge n$). -/
  dim_le_out : n ≤ d'
  injective_C : Function.Injective (Matrix.toEuclideanLin S.C)

/-! ### 5. Basic Accessors and Positivity Bounds under Assumption 2.1 -/

section AssumptionBounds

variable {n m d d' : ℕ} {S : SSMProblem n m d d'} {M_out M_A M_B : ℝ}

/-- Every `SSMProblem` has a nonempty ensemble space `↥S.ΩSet` because `S.μ` is a probability
measure. -/
theorem SSMProblem.nonempty_omega (S : SSMProblem n m d d') : Nonempty ↥S.ΩSet := by
  have : IsProbabilityMeasure S.μ := S.isProb
  exact nonempty_of_isProbabilityMeasure S.μ

/-- Under `SSMMainAssumption`, the product domain `[0, T] × ΩTilde × U` is nonempty. -/
theorem SSMMainAssumption.nonempty_domain (h : SSMMainAssumption S M_out M_A M_B) :
    (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U).Nonempty := by
  obtain ⟨ω⟩ := S.nonempty_omega
  obtain ⟨u, hu⟩ := h.nonempty_U
  exact ⟨(0, ω.val, u), left_mem_Icc.mpr S.hT.le, S.hΩ_sub ω.prop, hu⟩

/-- Pointwise bound `‖D_u A(t, ω; u)‖ ≤ constGA S`. -/
theorem SSMMainAssumption.norm_fderiv_A_le (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖fderiv ℝ (fun v ↦ S.A t ω v) u‖ ≤ constGA S :=
  le_csSup h.bddAbove_duA ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u B(t, ω; u)‖ ≤ constGB S`. -/
theorem SSMMainAssumption.norm_fderiv_B_le (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖fderiv ℝ (fun v ↦ S.B t ω v) u‖ ≤ constGB S :=
  le_csSup h.bddAbove_duB ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u² A(t, ω; u)‖ ≤ constHA S`. -/
theorem SSMMainAssumption.norm_iteratedFDeriv_two_A_le (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖iteratedFDeriv ℝ 2 (fun v ↦ S.A t ω v) u‖ ≤ constHA S :=
  le_csSup h.bddAbove_d2uA ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

/-- Pointwise bound `‖D_u² B(t, ω; u)‖ ≤ constHB S`. -/
theorem SSMMainAssumption.norm_iteratedFDeriv_two_B_le (h : SSMMainAssumption S M_out M_A M_B)
    {t : ℝ} (ht : t ∈ Icc 0 S.T)
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} (hω : ω ∈ S.ΩTilde)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ S.U) :
    ‖iteratedFDeriv ℝ 2 (fun v ↦ S.B t ω v) u‖ ≤ constHB S :=
  le_csSup h.bddAbove_d2uB ⟨(t, ω, u), ⟨ht, hω, hu⟩, rfl⟩

theorem SSMMainAssumption.constGA_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constGA S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_fderiv_A_le ht hω hu)

theorem SSMMainAssumption.constGB_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constGB S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_fderiv_B_le ht hω hu)

theorem SSMMainAssumption.constHA_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constHA S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_iteratedFDeriv_two_A_le ht hω hu)

theorem SSMMainAssumption.constHB_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constHB S := by
  obtain ⟨⟨t, ω, u⟩, ht, hω, hu⟩ := h.nonempty_domain
  exact (norm_nonneg _).trans (h.norm_iteratedFDeriv_two_B_le ht hω hu)

/-- Pointwise bound `‖x₀(ω)‖ ≤ supNormX0 S` for every `ω ∈ Ω`. -/
theorem SSMMainAssumption.norm_x0_le (h : SSMMainAssumption S M_out M_A M_B) (ω : ↥S.ΩSet) :
    ‖S.x₀ ω.val‖ ≤ supNormX0 S := by
  have : CompactSpace ↥S.ΩSet := isCompact_iff_compactSpace.mp h.isCompact_omega
  have hcont : Continuous fun q : ↥S.ΩSet ↦ ‖S.x₀ q.val‖ :=
    continuous_norm.comp S.hx₀_cont.domRestrict
  exact le_csSup (isCompact_univ.image hcont).bddAbove ⟨ω, trivial, rfl⟩

theorem SSMMainAssumption.supNormX0_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ supNormX0 S := by
  obtain ⟨ω⟩ := S.nonempty_omega
  exact (norm_nonneg _).trans (h.norm_x0_le ω)

theorem SSMMainAssumption.constMX_pos (h : SSMMainAssumption S M_out M_A M_B) :
    0 < constMX S M_A M_B := by
  rw [constMX]
  have h1 : 0 ≤ supNormX0 S := h.supNormX0_nonneg
  have h2 : 0 < S.T * M_B := mul_pos S.hT h.hM_B_pos
  exact mul_pos (by linarith) (Real.exp_pos _)

theorem SSMMainAssumption.constMP_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constMP S M_out M_A M_B := by
  rw [constMP]
  have h1 : 0 ≤ constMX S M_A M_B := h.constMX_pos.le
  have h2 : 0 ≤ ‖S.C‖ * constMX S M_A M_B + M_out :=
    add_nonneg (mul_nonneg (norm_nonneg _) h1) h.hM_out_pos.le
  have hα : 0 ≤ S.α := S.hα.le
  have hT : 0 ≤ S.T := S.hT.le
  exact mul_nonneg (mul_nonneg (by positivity) h2) (Real.exp_nonneg _)

theorem SSMMainAssumption.constCX_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constCX S M_A M_B := by
  rw [constCX]
  have h1 := mul_nonneg h.constGA_nonneg h.constMX_pos.le
  exact mul_nonneg (add_nonneg h1 h.constGB_nonneg) (Real.exp_nonneg _)

theorem SSMMainAssumption.constCE_nonneg (h : SSMMainAssumption S M_out M_A M_B) :
    0 ≤ constCE S M_out M_A M_B := by
  rw [constCE]
  have hcx := h.constCX_nonneg
  have hmp := h.constMP_nonneg
  have hga := h.constGA_nonneg
  have hα : 0 ≤ S.α := S.hα.le
  have hT : 0 ≤ S.T := S.hT.le
  have hinner :
      0 ≤ constMP S M_out M_A M_B * constGA S +
        S.α * ‖S.C‖ ^ 2 * constCX S M_A M_B * S.T :=
    add_nonneg (mul_nonneg hmp hga) (mul_nonneg (mul_nonneg (by positivity) hcx) hT)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hcx) hT) hinner

/-- Supremum corollary $G_A \le \sqrt{m}\,\bar{G}_A$ from uniform coordinate partial bounds. -/
theorem constGA_le_sqrt_mul (h : SSMMainAssumption S M_out M_A M_B) {G_bar : ℝ} (hG : 0 ≤ G_bar)
    (hpart : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ∀ i : Fin m,
      ‖fderiv ℝ (fun v ↦ S.A t ω v) u (EuclideanSpace.single i 1)‖ ≤ G_bar) :
    constGA S ≤ Real.sqrt m * G_bar := by
  rw [constGA]
  refine csSup_le (h.nonempty_domain.image _) ?_
  rintro _ ⟨⟨t, ω, u⟩, ⟨ht, hω, hu⟩, rfl⟩
  exact norm_fderiv_le_sqrt_mul (fun v ↦ S.A t ω v) u hG (hpart t ht ω hω u hu)

/-- Supremum corollary $H_A \le m\,\bar{H}_A$ from uniform second coordinate partial bounds. -/
theorem constHA_le_mul (h : SSMMainAssumption S M_out M_A M_B) {H_bar : ℝ} (hH : 0 ≤ H_bar)
    (hpart : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ∀ i j : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun v ↦ S.A t ω v) u
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤ H_bar) :
    constHA S ≤ (m : ℝ) * H_bar := by
  rw [constHA]
  refine csSup_le (h.nonempty_domain.image _) ?_
  rintro _ ⟨⟨t, ω, u⟩, ⟨ht, hω, hu⟩, rfl⟩
  exact norm_iteratedFDeriv_two_le_mul (fun v ↦ S.A t ω v) u hH (hpart t ht ω hω u hu)

/-- Supremum corollary $G_B \le \sqrt{m}\,\bar{G}_B$ from uniform coordinate partial bounds. -/
theorem constGB_le_sqrt_mul (h : SSMMainAssumption S M_out M_A M_B) {G_bar : ℝ} (hG : 0 ≤ G_bar)
    (hpart : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ∀ i : Fin m,
      ‖fderiv ℝ (fun v ↦ S.B t ω v) u (EuclideanSpace.single i 1)‖ ≤ G_bar) :
    constGB S ≤ Real.sqrt m * G_bar := by
  rw [constGB]
  refine csSup_le (h.nonempty_domain.image _) ?_
  rintro _ ⟨⟨t, ω, u⟩, ⟨ht, hω, hu⟩, rfl⟩
  exact norm_fderiv_le_sqrt_mul (fun v ↦ S.B t ω v) u hG (hpart t ht ω hω u hu)

/-- Supremum corollary $H_B \le m\,\bar{H}_B$ from uniform second coordinate partial bounds. -/
theorem constHB_le_mul (h : SSMMainAssumption S M_out M_A M_B) {H_bar : ℝ} (hH : 0 ≤ H_bar)
    (hpart : ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩTilde, ∀ u ∈ S.U, ∀ i j : Fin m,
      ‖iteratedFDeriv ℝ 2 (fun v ↦ S.B t ω v) u
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]‖ ≤ H_bar) :
    constHB S ≤ (m : ℝ) * H_bar := by
  rw [constHB]
  refine csSup_le (h.nonempty_domain.image _) ?_
  rintro _ ⟨⟨t, ω, u⟩, ⟨ht, hω, hu⟩, rfl⟩
  exact norm_iteratedFDeriv_two_le_mul (fun v ↦ S.B t ω v) u hH (hpart t ht ω hω u hu)

end AssumptionBounds

end Papers.arxiv_2603_13587
