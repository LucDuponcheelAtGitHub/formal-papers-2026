module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_2607_02937.InSpanPreconditioning

/-!
# SPIN Algorithm, PDE Discretizations, and Hyper-Reduced LSPG Formulation

This module formalizes the time-discrete full-order model equations, the semi-discrete Burgers
and Fisher--KPP finite-difference operators, the affine scaled reduced-order representation and
POD initialization, the full and QDEIM-sampled LSPG objectives with basis-rotation invariance,
the SPIN adaptive ROM algorithm (`alg:inspan_outspan_rom`), and its baseline/static variants
together with query-complexity guarantees, using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.02937».backwardEulerResidual`,
  `Papers.«arxiv-2607.02937».periodicShiftIdx`,
  `Papers.«arxiv-2607.02937».burgersDiscreteRHS`,
  `Papers.«arxiv-2607.02937».fisherKPPDiscreteRHS`: implicit backward-Euler residual and
  periodic finite-difference spatial operators for viscous Burgers and Fisher--KPP.
* `Papers.«arxiv-2607.02937».romReconstruct`, `Papers.«arxiv-2607.02937».romEncode`,
  `Papers.«arxiv-2607.02937».IsDiagScalingInv`,
  `Papers.«arxiv-2607.02937».trainingSnapshotMat`,
  `Papers.«arxiv-2607.02937».IsPODInitialBasis`: affine scaled trial manifold, POD basis
  initialization, and exact state-transfer invariance under orthogonal in-span rotations.
* `Papers.«arxiv-2607.02937».lspgFullObj`, `Papers.«arxiv-2607.02937».lspgSampledObj`,
  `Papers.«arxiv-2607.02937».IsLSPGMinimizer`,
  `Papers.«arxiv-2607.02937».IsSampledLSPGMinimizer`: full and QDEIM-sampled least-squares
  Petrov--Galerkin objectives on `Matrix.deimSelectionMatrix` and equivalence under orthogonal
  basis rotations.
* `Papers.«arxiv-2607.02937».isvdStep`, `Papers.«arxiv-2607.02937».AdaptiveROMIterate`,
  `Papers.«arxiv-2607.02937».spinStep`, `Papers.«arxiv-2607.02937».baselineStep`,
  `Papers.«arxiv-2607.02937».staticStep`, `Papers.«arxiv-2607.02937».fomQueryCount`:
  unified iSVD update dispatching to `isvdOutUpdatePhi` and `inSpanUpdatePhi`,
  SPIN/baseline/static ROM recursions, orthonormality and subspace preservation invariants,
  and zero-overhead FOM query count theorem.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Section `\label{sec:methods_fom}`, Eqs. `\label{eq:fom_residual_general}`,
  `\label{eq:backward_euler_residual}`, `\label{eq:methods_burgers}`, and
  `\label{eq:methods_fisher}`: `backwardEulerResidual`, `periodicShiftIdx`,
  `burgersDiscreteRHS`, `fisherKPPDiscreteRHS`.
* Section `\label{sec:methods_rom}`, Eqs. `\label{eq:methods_rom_ansatz}`--
  `\label{eq:methods_lspg_sampled}`: `romReconstruct`, `romEncode`, `IsDiagScalingInv`,
  `trainingSnapshotMat`, `IsPODInitialBasis`, `lspgFullObj`, `lspgSampledObj`,
  `IsLSPGMinimizer`, `IsSampledLSPGMinimizer`, `lspgSampledObj_deimSelectionMatrix`.
* Sections `\label{sec:methods_query}`, `\label{sec:methods_alg}`, Algorithm
  `\label{alg:inspan_outspan_rom}`, Eqs. `\label{eq:rom_state_before_correction}`--
  `\label{eq:scaled_correction_snapshot}`, and Section `\label{sec:methods_complexity}`:
  `scaledSnapshot`, `isvdStep`, `AdaptiveROMIterate`, `spinStep`, `baselineStep`, `staticStep`,
  `spinRun`, `baselineRun`, `staticRun`, `fomQueryCount`, `spinQueryCount`, `baselineQueryCount`,
  `spinInSpanCount`.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix

/-! ### 1. Discrete Residual, Backward Euler, and PDE Spatial Operators -/

section DiscreteFOM

/-- Implicit backward-Euler residual `R^n(qNew; qOld) := qNew - qOld - dt • f qNew`. -/
def backwardEulerResidual {N : ℕ} (f : (Fin N → ℝ) → Fin N → ℝ) (dt : ℝ)
    (qNew qOld : Fin N → ℝ) : Fin N → ℝ :=
  qNew - qOld - dt • f qNew

theorem backwardEulerResidual_def {N : ℕ} (f : (Fin N → ℝ) → Fin N → ℝ) (dt : ℝ)
    (qNew qOld : Fin N → ℝ) :
    backwardEulerResidual f dt qNew qOld = qNew - qOld - dt • f qNew := by rfl

@[simp, grind =]
theorem backwardEulerResidual_apply {N : ℕ} (f : (Fin N → ℝ) → Fin N → ℝ) (dt : ℝ)
    (qNew qOld : Fin N → ℝ) (i : Fin N) :
    backwardEulerResidual f dt qNew qOld i = qNew i - qOld i - dt * f qNew i := by rfl

/-- Vanishing of the backward-Euler residual characterizes `qNew = qOld + dt • f qNew`. -/
theorem backwardEulerResidual_eq_zero_iff {N : ℕ} (f : (Fin N → ℝ) → Fin N → ℝ) (dt : ℝ)
    (qNew qOld : Fin N → ℝ) :
    backwardEulerResidual f dt qNew qOld = 0 ↔ qNew = qOld + dt • f qNew := by
  rw [backwardEulerResidual_def, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

/-- A steady state `f q = 0` satisfies the backward-Euler equation identically at `qOld = q`. -/
theorem backwardEulerResidual_self_of_rhs_eq_zero {N : ℕ} {f : (Fin N → ℝ) → Fin N → ℝ}
    {q : Fin N → ℝ} (hf : f q = 0) (dt : ℝ) :
    backwardEulerResidual f dt q q = 0 := by
  rw [backwardEulerResidual_def, hf, sub_self, smul_zero, sub_zero]

/-- Periodic grid index shift `i ↦ (i + k) mod N` on `Fin N`. -/
def periodicShiftIdx {N : ℕ} (k : ℤ) (i : Fin N) : Fin N :=
  ⟨Int.toNat ((i.1 + k) % (N : ℤ)), by
    have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr i.pos
    have hnn : 0 ≤ (i.1 + k) % (N : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hlt : (i.1 + k) % (N : ℤ) < N := Int.emod_lt_of_pos _ hpos
    omega⟩

theorem periodicShiftIdx_def {N : ℕ} (k : ℤ) (i : Fin N) :
    periodicShiftIdx k i =
      ⟨Int.toNat ((i.1 + k) % (N : ℤ)), by
        have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr i.pos
        have hnn : 0 ≤ (i.1 + k) % (N : ℤ) := Int.emod_nonneg _ hpos.ne'
        have hlt : (i.1 + k) % (N : ℤ) < N := Int.emod_lt_of_pos _ hpos
        omega⟩ := by rfl

@[simp, grind =]
theorem periodicShiftIdx_zero {N : ℕ} (i : Fin N) : periodicShiftIdx 0 i = i := by
  ext
  have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr i.pos
  have hi : (i.1 : ℤ) < N := Int.ofNat_lt.mpr i.isLt
  simp only [periodicShiftIdx_def, add_zero]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi, Int.toNat_natCast]

@[simp, grind =]
theorem periodicShiftIdx_add {N : ℕ} (k₁ k₂ : ℤ) (i : Fin N) :
    periodicShiftIdx k₁ (periodicShiftIdx k₂ i) = periodicShiftIdx (k₁ + k₂) i := by
  ext
  have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr i.pos
  have hnn : 0 ≤ (i.1 + k₂) % (N : ℤ) := Int.emod_nonneg _ hpos.ne'
  simp only [periodicShiftIdx_def]
  rw [Int.toNat_of_nonneg hnn, Int.emod_add_emod]
  have hcomm : (i.1 : ℤ) + k₂ + k₁ = (i.1 : ℤ) + (k₁ + k₂) := by ring
  rw [hcomm]

theorem periodicShiftIdx_neg_cancel {N : ℕ} (k : ℤ) (i : Fin N) :
    periodicShiftIdx (-k) (periodicShiftIdx k i) = i := by
  rw [periodicShiftIdx_add, neg_add_cancel, periodicShiftIdx_zero]

theorem periodicShiftIdx_cancel_neg {N : ℕ} (k : ℤ) (i : Fin N) :
    periodicShiftIdx k (periodicShiftIdx (-k) i) = i := by
  rw [periodicShiftIdx_add, add_neg_cancel, periodicShiftIdx_zero]

theorem periodicShiftIdx_bijective {N : ℕ} (k : ℤ) :
    Function.Bijective (periodicShiftIdx (N := N) k) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨periodicShiftIdx (-k), periodicShiftIdx_neg_cancel k, periodicShiftIdx_cancel_neg k⟩

/-- Semi-discrete 1D viscous Burgers spatial operator with periodic first-order upwind
convection and centered second-order diffusion. -/
noncomputable def burgersDiscreteRHS {N : ℕ} (nu dx : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦
    let iPrev := periodicShiftIdx (-1) i
    let iNext := periodicShiftIdx 1 i
    let conv :=
      if 0 ≤ u i then
        u i * (u i - u iPrev) / dx
      else
        u i * (u iNext - u i) / dx
    let diff := nu * (u iNext - 2 * u i + u iPrev) / dx ^ 2
    diff - conv

theorem burgersDiscreteRHS_def {N : ℕ} (nu dx : ℝ) (u : Fin N → ℝ) :
    burgersDiscreteRHS nu dx u = fun i ↦
      let iPrev := periodicShiftIdx (-1) i
      let iNext := periodicShiftIdx 1 i
      let conv :=
        if 0 ≤ u i then
          u i * (u i - u iPrev) / dx
        else
          u i * (u iNext - u i) / dx
      let diff := nu * (u iNext - 2 * u i + u iPrev) / dx ^ 2
      diff - conv := by rfl

/-- Equivalent `max`/`min` upwind formulation of `burgersDiscreteRHS`. -/
theorem burgersDiscreteRHS_eq_max_min {N : ℕ} (nu dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    burgersDiscreteRHS nu dx u i =
      nu * (u (periodicShiftIdx 1 i) - 2 * u i + u (periodicShiftIdx (-1) i)) / dx ^ 2 -
        (max (u i) 0 * (u i - u (periodicShiftIdx (-1) i)) +
          min (u i) 0 * (u (periodicShiftIdx 1 i) - u i)) / dx := by
  rw [burgersDiscreteRHS_def]
  dsimp only
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h, zero_mul, add_zero]
  · have hlt : u i ≤ 0 := le_of_not_ge h
    rw [max_eq_right hlt, min_eq_left hlt, zero_mul, zero_add]

/-- Every constant state `u ≡ c` is a steady state of `burgersDiscreteRHS`. -/
theorem burgersDiscreteRHS_const {N : ℕ} (nu dx c : ℝ) :
    burgersDiscreteRHS (N := N) nu dx (fun _ ↦ c) = 0 := by
  ext i
  rw [burgersDiscreteRHS_def, Pi.zero_apply]
  dsimp only
  split_ifs <;> ring

/-- Periodic shift equivariance of `burgersDiscreteRHS`. -/
theorem burgersDiscreteRHS_shift {N : ℕ} (nu dx : ℝ) (u : Fin N → ℝ) (k : ℤ) (i : Fin N) :
    burgersDiscreteRHS nu dx (fun j ↦ u (periodicShiftIdx k j)) i =
      burgersDiscreteRHS nu dx u (periodicShiftIdx k i) := by
  simp only [burgersDiscreteRHS_def, periodicShiftIdx_add]
  have h1 : (-1 : ℤ) + k = k + (-1) := add_comm (-1) k
  have h2 : (1 : ℤ) + k = k + 1 := add_comm 1 k
  rw [h1, h2]

/-- Semi-discrete 1D Fisher--KPP spatial operator with periodic centered diffusion and quadratic
reaction `beta * u_i * (1 - u_i)`. -/
noncomputable def fisherKPPDiscreteRHS {N : ℕ} (D beta dx : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦
    let iPrev := periodicShiftIdx (-1) i
    let iNext := periodicShiftIdx 1 i
    D * (u iNext - 2 * u i + u iPrev) / dx ^ 2 + beta * u i * (1 - u i)

theorem fisherKPPDiscreteRHS_def {N : ℕ} (D beta dx : ℝ) (u : Fin N → ℝ) :
    fisherKPPDiscreteRHS D beta dx u = fun i ↦
      let iPrev := periodicShiftIdx (-1) i
      let iNext := periodicShiftIdx 1 i
      D * (u iNext - 2 * u i + u iPrev) / dx ^ 2 + beta * u i * (1 - u i) := by rfl

@[simp, grind =]
theorem fisherKPPDiscreteRHS_apply {N : ℕ} (D beta dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    fisherKPPDiscreteRHS D beta dx u i =
      D * (u (periodicShiftIdx 1 i) - 2 * u i + u (periodicShiftIdx (-1) i)) / dx ^ 2 +
        beta * u i * (1 - u i) := by rfl

/-- Constant state `u ≡ 0` is a steady state of `fisherKPPDiscreteRHS`. -/
theorem fisherKPPDiscreteRHS_zero {N : ℕ} (D beta dx : ℝ) :
    fisherKPPDiscreteRHS (N := N) D beta dx 0 = 0 := by
  ext i
  simp [fisherKPPDiscreteRHS_apply]

/-- Constant state `u ≡ 1` is a steady state of `fisherKPPDiscreteRHS`. -/
theorem fisherKPPDiscreteRHS_one {N : ℕ} (D beta dx : ℝ) :
    fisherKPPDiscreteRHS (N := N) D beta dx (fun _ ↦ 1) = 0 := by
  ext i
  simp only [fisherKPPDiscreteRHS_apply, Pi.zero_apply]
  ring

/-- Periodic shift equivariance of `fisherKPPDiscreteRHS`. -/
theorem fisherKPPDiscreteRHS_shift {N : ℕ} (D beta dx : ℝ) (u : Fin N → ℝ) (k : ℤ)
    (i : Fin N) :
    fisherKPPDiscreteRHS D beta dx (fun j ↦ u (periodicShiftIdx k j)) i =
      fisherKPPDiscreteRHS D beta dx u (periodicShiftIdx k i) := by
  simp only [fisherKPPDiscreteRHS_apply, periodicShiftIdx_add]
  have h1 : (-1 : ℤ) + k = k + (-1) := add_comm (-1) k
  have h2 : (1 : ℤ) + k = k + 1 := add_comm 1 k
  rw [h1, h2]

end DiscreteFOM

/-! ### 2. Affine Scaled ROM Representation and POD Initialization -/

section ScaledROM

/-- Affine scaled ROM state reconstruction `qRef + D⁻¹ Φ a`. -/
def romReconstruct {N r : ℕ} (qRef dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) : Fin N → ℝ :=
  qRef + Matrix.diagonal dInv *ᵥ (Phi *ᵥ a)

theorem romReconstruct_def {N r : ℕ} (qRef dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) :
    romReconstruct qRef dInv Phi a = qRef + Matrix.diagonal dInv *ᵥ (Phi *ᵥ a) := by rfl

@[simp, grind =]
theorem romReconstruct_apply {N r : ℕ} (qRef dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (a : Fin r → ℝ) (i : Fin N) :
    romReconstruct qRef dInv Phi a i = qRef i + dInv i * (Phi *ᵥ a) i := by
  simp only [romReconstruct_def, Pi.add_apply, Matrix.mulVec_diagonal]

/-- Reduced-coordinate encoding `Φᵀ D (q - qRef)` for reduced state transfer. -/
def romEncode {N r : ℕ} (qRef d : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (q : Fin N → ℝ) : Fin r → ℝ :=
  Phiᵀ *ᵥ (Matrix.diagonal d *ᵥ (q - qRef))

theorem romEncode_def {N r : ℕ} (qRef d : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (q : Fin N → ℝ) :
    romEncode qRef d Phi q = Phiᵀ *ᵥ (Matrix.diagonal d *ᵥ (q - qRef)) := by rfl

/-- Pointwise inverse relation `d i * dInv i = 1` representing a nonsingular diagonal scaling
matrix `D` and its inverse `D⁻¹`. -/
def IsDiagScalingInv {N : ℕ} (d dInv : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, d i * dInv i = 1

theorem isDiagScalingInv_def {N : ℕ} (d dInv : Fin N → ℝ) :
    IsDiagScalingInv d dInv ↔ ∀ i : Fin N, d i * dInv i = 1 := by exact Iff.rfl

@[simp, grind =]
theorem isDiagScalingInv_iff {N : ℕ} (d dInv : Fin N → ℝ) :
    IsDiagScalingInv d dInv ↔ ∀ i : Fin N, d i * dInv i = 1 := by exact Iff.rfl

theorem isDiagScalingInv_inv {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsDiagScalingInv d (fun i ↦ (d i)⁻¹) := fun i ↦ mul_inv_cancel₀ (hd i)

theorem IsDiagScalingInv.mul_diagonal {N : ℕ} {d dInv : Fin N → ℝ}
    (hd : IsDiagScalingInv d dInv) :
    Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; exact hd i
  · rfl

theorem IsDiagScalingInv.diagonal_mul {N : ℕ} {d dInv : Fin N → ℝ}
    (hd : IsDiagScalingInv d dInv) :
    Matrix.diagonal dInv * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; rw [mul_comm]; exact hd i
  · rfl

theorem IsDiagScalingInv.diagonal_mul_mulVec {N : ℕ} {d dInv : Fin N → ℝ}
    (hd : IsDiagScalingInv d dInv) (v : Fin N → ℝ) :
    Matrix.diagonal d *ᵥ (Matrix.diagonal dInv *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hd.mul_diagonal, Matrix.one_mulVec]

theorem IsDiagScalingInv.diagonal_inv_mul_mulVec {N : ℕ} {d dInv : Fin N → ℝ}
    (hd : IsDiagScalingInv d dInv) (v : Fin N → ℝ) :
    Matrix.diagonal dInv *ᵥ (Matrix.diagonal d *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hd.diagonal_mul, Matrix.one_mulVec]

/-- Encoding a reconstructed state `qRef + D⁻¹ Φ a` recovers `a` exactly when `Φ` has
orthonormal columns and `d * dInv = 1`. -/
theorem romEncode_romReconstruct {N r : ℕ} {qRef d dInv : Fin N → ℝ}
    {Phi : Matrix (Fin N) (Fin r) ℝ} (hPhi : Phi.IsOrthonormalCols)
    (hd : IsDiagScalingInv d dInv) (a : Fin r → ℝ) :
    romEncode qRef d Phi (romReconstruct qRef dInv Phi a) = a := by
  rw [romEncode_def, romReconstruct_def, add_sub_cancel_left, hd.diagonal_mul_mulVec,
    Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.one_mulVec]

/-- Right-multiplying `Φ` by `U` shifts the reconstructed coordinates by `U *ᵥ a`. -/
theorem romReconstruct_mul {N r : ℕ} (qRef dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (U : Matrix (Fin r) (Fin r) ℝ) (a : Fin r → ℝ) :
    romReconstruct qRef dInv (Phi * U) a = romReconstruct qRef dInv Phi (U *ᵥ a) := by
  rw [romReconstruct_def, romReconstruct_def, ← Matrix.mulVec_mulVec a Phi U]

/-- Exact state-transfer invariance: under any orthogonal in-span rotation `Φ⁺ = Φ U`
(`U ∈ O(r)`), re-encoding and reconstructing `qRef + D⁻¹ Φ a` leaves the ambient ROM state
unchanged. -/
theorem romReconstruct_romEncode_eq_self_of_orthoRot {N r : ℕ} {qRef d dInv : Fin N → ℝ}
    {Phi : Matrix (Fin N) (Fin r) ℝ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (hd : IsDiagScalingInv d dInv)
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) (a : Fin r → ℝ) :
    romReconstruct qRef dInv (Phi * U)
      (romEncode qRef d (Phi * U) (romReconstruct qRef dInv Phi a)) =
      romReconstruct qRef dInv Phi a := by
  have hU_mul : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  have henc : romEncode qRef d (Phi * U) (romReconstruct qRef dInv Phi a) = Uᵀ *ᵥ a := by
    rw [romEncode_def, romReconstruct_def, add_sub_cancel_left, hd.diagonal_mul_mulVec,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec a Phiᵀ Phi,
      Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.one_mulVec]
  rw [henc, romReconstruct_mul, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]

/-- Training snapshot matrix `X_train` with columns `qTrain j - qRef`. -/
def trainingSnapshotMat {N Ns : ℕ} (qRef : Fin N → ℝ) (qTrain : Fin Ns → Fin N → ℝ) :
    Matrix (Fin N) (Fin Ns) ℝ :=
  Matrix.of fun i j ↦ qTrain j i - qRef i

theorem trainingSnapshotMat_def {N Ns : ℕ} (qRef : Fin N → ℝ) (qTrain : Fin Ns → Fin N → ℝ) :
    trainingSnapshotMat qRef qTrain = Matrix.of fun i j ↦ qTrain j i - qRef i := by rfl

@[simp, grind =]
theorem trainingSnapshotMat_apply {N Ns : ℕ} (qRef : Fin N → ℝ) (qTrain : Fin Ns → Fin N → ℝ)
    (i : Fin N) (j : Fin Ns) :
    trainingSnapshotMat qRef qTrain i j = qTrain j i - qRef i := by rfl

/-- POD initialization relation: `D * X_train = U Σ Vᵀ`, where `Φ` holds the leading `r` left
singular vectors and `σ` holds the leading `r` singular values. -/
def IsPODInitialBasis {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ) : Prop :=
  ∃ Dsvd : Matrix.FullSVD N Ns,
    Dsvd.IsFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain) ∧
    Phi = Dsvd.U.submatrix id (Fin.castLE (le_trans hr (min_le_left N Ns))) ∧
    σ = fun i ↦ Dsvd.s (Fin.castLE hr i)

theorem isPODInitialBasis_def {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ) :
    IsPODInitialBasis hr d qRef qTrain Phi σ ↔
      ∃ Dsvd : Matrix.FullSVD N Ns,
        Dsvd.IsFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain) ∧
        Phi = Dsvd.U.submatrix id (Fin.castLE (le_trans hr (min_le_left N Ns))) ∧
        σ = fun i ↦ Dsvd.s (Fin.castLE hr i) := by exact Iff.rfl

/-- Canonical POD initial basis extracted from `Matrix.canonicalFullSVD`. -/
noncomputable def podInitialBasis {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  (Matrix.canonicalFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain)).U.submatrix
    id (Fin.castLE (le_trans hr (min_le_left N Ns)))

/-- Canonical POD initial singular values extracted from `Matrix.canonicalFullSVD`. -/
noncomputable def podInitialSigma {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) : Fin r → ℝ :=
  fun i ↦
    (Matrix.canonicalFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain)).s
      (Fin.castLE hr i)

theorem podInitialBasis_def {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) :
    podInitialBasis hr d qRef qTrain =
      (Matrix.canonicalFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain)).U.submatrix
        id (Fin.castLE (le_trans hr (min_le_left N Ns))) := by rfl

theorem podInitialSigma_def {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) :
    podInitialSigma hr d qRef qTrain = fun i ↦
      (Matrix.canonicalFullSVD (Matrix.diagonal d * trainingSnapshotMat qRef qTrain)).s
        (Fin.castLE hr i) := by rfl

/-- Canonical POD initialization satisfies `IsPODInitialBasis`. -/
theorem isPODInitialBasis_canonical {N Ns r : ℕ} (hr : r ≤ min N Ns) (d qRef : Fin N → ℝ)
    (qTrain : Fin Ns → Fin N → ℝ) :
    IsPODInitialBasis hr d qRef qTrain (podInitialBasis hr d qRef qTrain)
      (podInitialSigma hr d qRef qTrain) :=
  ⟨_, Matrix.isFullSVD_canonicalFullSVD _, rfl, rfl⟩

/-- Any POD initial basis has orthonormal columns and nonnegative nonincreasing singular
values. -/
theorem IsPODInitialBasis.properties {N Ns r : ℕ} {hr : r ≤ min N Ns} {d qRef : Fin N → ℝ}
    {qTrain : Fin Ns → Fin N → ℝ} {Phi : Matrix (Fin N) (Fin r) ℝ} {σ : Fin r → ℝ}
    (hPod : IsPODInitialBasis hr d qRef qTrain Phi σ) :
    Phi.IsOrthonormalCols ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ := by
  rcases hPod with ⟨Dsvd, hD, rfl, rfl⟩
  rcases (Dsvd.isFullSVD_iff _).mp hD with ⟨hU, _, hs_nonneg, hs_anti, _⟩
  have hUgram : Dsvd.Uᵀ * Dsvd.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  refine ⟨?_, fun i ↦ hs_nonneg _, fun i j hij ↦ hs_anti (show Fin.castLE hr i ≤
    Fin.castLE hr j from hij)⟩
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hab :
      (Dsvd.Uᵀ * Dsvd.U) (Fin.castLE (le_trans hr (min_le_left N Ns)) a)
        (Fin.castLE (le_trans hr (min_le_left N Ns)) b) =
      (1 : Matrix (Fin N) (Fin N) ℝ) (Fin.castLE (le_trans hr (min_le_left N Ns)) a)
        (Fin.castLE (le_trans hr (min_le_left N Ns)) b) :=
    congrFun (congrFun hUgram _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective (le_trans hr (min_le_left N Ns))).eq_iff] using hab

end ScaledROM

/-! ### 3. Full and QDEIM-Sampled LSPG Formulations -/

section LSPG

/-- Full LSPG objective `‖D *ᵥ R(qRef + D⁻¹ Φ aHat; qOld)‖₂²`. -/
def lspgFullObj {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (qOld : Fin N → ℝ)
    (aHat : Fin r → ℝ) : ℝ :=
  let v := Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld
  v ⬝ᵥ v

theorem lspgFullObj_def {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (qOld : Fin N → ℝ)
    (aHat : Fin r → ℝ) :
    lspgFullObj R qRef d dInv Phi qOld aHat =
      (Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld) ⬝ᵥ
        (Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld) := by rfl

theorem lspgFullObj_nonneg {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (qOld : Fin N → ℝ)
    (aHat : Fin r → ℝ) :
    0 ≤ lspgFullObj R qRef d dInv Phi qOld aHat := by
  rw [lspgFullObj_def, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- QDEIM-sampled LSPG objective `‖Sᵀ D *ᵥ R(qRef + D⁻¹ Φ aHat; qOld)‖₂²`. -/
def lspgSampledObj {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) : ℝ :=
  let v := Sᵀ *ᵥ (Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld)
  v ⬝ᵥ v

theorem lspgSampledObj_def {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) :
    lspgSampledObj R qRef d dInv Phi S qOld aHat =
      (Sᵀ *ᵥ (Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld)) ⬝ᵥ
        (Sᵀ *ᵥ (Matrix.diagonal d *ᵥ R (romReconstruct qRef dInv Phi aHat) qOld)) := by rfl

theorem lspgSampledObj_nonneg {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) :
    0 ≤ lspgSampledObj R qRef d dInv Phi S qOld aHat := by
  rw [lspgSampledObj_def, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Minimizer predicate for the full LSPG problem. -/
def IsLSPGMinimizer {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (qOld : Fin N → ℝ)
    (a : Fin r → ℝ) : Prop :=
  ∀ aHat : Fin r → ℝ,
    lspgFullObj R qRef d dInv Phi qOld a ≤ lspgFullObj R qRef d dInv Phi qOld aHat

theorem isLSPGMinimizer_def {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (qOld : Fin N → ℝ)
    (a : Fin r → ℝ) :
    IsLSPGMinimizer R qRef d dInv Phi qOld a ↔
      ∀ aHat : Fin r → ℝ,
        lspgFullObj R qRef d dInv Phi qOld a ≤ lspgFullObj R qRef d dInv Phi qOld aHat := by
  exact Iff.rfl

/-- Minimizer predicate for the QDEIM-sampled LSPG problem. -/
def IsSampledLSPGMinimizer {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (a : Fin r → ℝ) : Prop :=
  ∀ aHat : Fin r → ℝ,
    lspgSampledObj R qRef d dInv Phi S qOld a ≤
      lspgSampledObj R qRef d dInv Phi S qOld aHat

theorem isSampledLSPGMinimizer_def {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (a : Fin r → ℝ) :
    IsSampledLSPGMinimizer R qRef d dInv Phi S qOld a ↔
      ∀ aHat : Fin r → ℝ,
        lspgSampledObj R qRef d dInv Phi S qOld a ≤
          lspgSampledObj R qRef d dInv Phi S qOld aHat := by exact Iff.rfl

/-- Orthogonal basis rotation transforms the full LSPG objective by `aHat ↦ U *ᵥ aHat`. -/
theorem lspgFullObj_mul {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (U : Matrix (Fin r) (Fin r) ℝ)
    (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) :
    lspgFullObj R qRef d dInv (Phi * U) qOld aHat =
      lspgFullObj R qRef d dInv Phi qOld (U *ᵥ aHat) := by
  rw [lspgFullObj_def, lspgFullObj_def, romReconstruct_mul]

/-- Orthogonal basis rotation transforms the sampled LSPG objective by `aHat ↦ U *ᵥ aHat`. -/
theorem lspgSampledObj_mul {N r m : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ) (U : Matrix (Fin r) (Fin r) ℝ)
    (S : Matrix (Fin N) (Fin m) ℝ) (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) :
    lspgSampledObj R qRef d dInv (Phi * U) S qOld aHat =
      lspgSampledObj R qRef d dInv Phi S qOld (U *ᵥ aHat) := by
  rw [lspgSampledObj_def, lspgSampledObj_def, romReconstruct_mul]

/-- Basis-rotation invariance of full LSPG minimizers under `Φ⁺ = Φ U` with `U ∈ O(r)`. -/
theorem isLSPGMinimizer_mul_orthogonal_iff {N r : ℕ} (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ)
    (qRef d dInv : Fin N → ℝ) (Phi : Matrix (Fin N) (Fin r) ℝ)
    {U : Matrix (Fin r) (Fin r) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (qOld : Fin N → ℝ) (a : Fin r → ℝ) :
    IsLSPGMinimizer R qRef d dInv Phi qOld a ↔
      IsLSPGMinimizer R qRef d dInv (Phi * U) qOld (Uᵀ *ᵥ a) := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  rw [isLSPGMinimizer_def, isLSPGMinimizer_def]
  constructor
  · intro h aHat
    rw [lspgFullObj_mul, lspgFullObj_mul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    exact h (U *ᵥ aHat)
  · intro h aHat
    have ha := h (Uᵀ *ᵥ aHat)
    rw [lspgFullObj_mul, lspgFullObj_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec, Matrix.one_mulVec] at ha
    exact ha

/-- Basis-rotation invariance of sampled LSPG minimizers under `Φ⁺ = Φ U` with `U ∈ O(r)`. -/
theorem isSampledLSPGMinimizer_mul_orthogonal_iff {N r m : ℕ}
    (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ) (qRef d dInv : Fin N → ℝ)
    (Phi : Matrix (Fin N) (Fin r) ℝ) {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin r) ℝ) (S : Matrix (Fin N) (Fin m) ℝ)
    (qOld : Fin N → ℝ) (a : Fin r → ℝ) :
    IsSampledLSPGMinimizer R qRef d dInv Phi S qOld a ↔
      IsSampledLSPGMinimizer R qRef d dInv (Phi * U) S qOld (Uᵀ *ᵥ a) := by
  have hUU : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU
  rw [isSampledLSPGMinimizer_def, isSampledLSPGMinimizer_def]
  constructor
  · intro h aHat
    rw [lspgSampledObj_mul, lspgSampledObj_mul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    exact h (U *ᵥ aHat)
  · intro h aHat
    have ha := h (Uᵀ *ᵥ aHat)
    rw [lspgSampledObj_mul, lspgSampledObj_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU,
      Matrix.one_mulVec, Matrix.one_mulVec] at ha
    exact ha

private lemma isOrthonormalCols_deimSelectionMatrix {N m : ℕ} {idx : Fin m → Fin N}
    (hidx : Function.Injective idx) :
    (Matrix.deimSelectionMatrix idx).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (Matrix.deimSelectionMatrix_transpose_mul_self hidx)

/-- Evaluating `lspgSampledObj` on `Matrix.deimSelectionMatrix idx` sums the squared scaled
residual entries over the `m` sampled grid points `idx j`. -/
theorem lspgSampledObj_deimSelectionMatrix {N r m : ℕ}
    (R : (Fin N → ℝ) → (Fin N → ℝ) → Fin N → ℝ) (qRef d dInv : Fin N → ℝ)
    (Phi : Matrix (Fin N) (Fin r) ℝ) (idx : Fin m → Fin N)
    (qOld : Fin N → ℝ) (aHat : Fin r → ℝ) :
    lspgSampledObj R qRef d dInv Phi (Matrix.deimSelectionMatrix idx) qOld aHat =
      ∑ j : Fin m,
        (d (idx j) * R (romReconstruct qRef dInv Phi aHat) qOld (idx j)) ^ 2 := by
  rw [lspgSampledObj_def, Matrix.transpose_deimSelectionMatrix_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Matrix.mulVec_diagonal, sq]

end LSPG

/-! ### 4. Operator Query, Unified iSVD Step, SPIN Algorithm, and Query Complexity -/

section SpinAlgorithm

/-- Scaled snapshot `y := D(q - qRef)`. -/
def scaledSnapshot {N : ℕ} (qRef d q : Fin N → ℝ) : Fin N → ℝ :=
  Matrix.diagonal d *ᵥ (q - qRef)

theorem scaledSnapshot_def {N : ℕ} (qRef d q : Fin N → ℝ) :
    scaledSnapshot qRef d q = Matrix.diagonal d *ᵥ (q - qRef) := by rfl

/-- Any ROM-reconstructed state maps under `scaledSnapshot` to the exact in-span vector `Φ *ᵥ a`
whenever `d * dInv = 1`. -/
theorem scaledSnapshot_romReconstruct {N r : ℕ} {qRef d dInv : Fin N → ℝ}
    (hd : IsDiagScalingInv d dInv) (Phi : Matrix (Fin N) (Fin r) ℝ) (a : Fin r → ℝ) :
    scaledSnapshot qRef d (romReconstruct qRef dInv Phi a) = Phi *ᵥ a := by
  rw [scaledSnapshot_def, romReconstruct_def, add_sub_cancel_left, hd.diagonal_mul_mulVec]

/-- Unified rank-`r` iSVD update `iSVD(Φ, σ, y, γ)` dispatching between the out-of-span update
(`ρ > 0`) and the in-span reduced-core update (`ρ = 0`). -/
noncomputable def isvdStep {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) : Matrix (Fin N) (Fin r) ℝ × (Fin r → ℝ) :=
  if 0 < orthoResidualNorm Phi y then
    (isvdOutUpdatePhi Phi σ y γ, isvdOutUpdateSigma Phi σ y γ)
  else
    (inSpanUpdatePhi Phi σ γ (projCoeff Phi y), inSpanUpdateSigma σ γ (projCoeff Phi y))

theorem isvdStep_def {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ) (σ : Fin r → ℝ)
    (y : Fin N → ℝ) (γ : ℝ) :
    isvdStep Phi σ y γ =
      if 0 < orthoResidualNorm Phi y then
        (isvdOutUpdatePhi Phi σ y γ, isvdOutUpdateSigma Phi σ y γ)
      else
        (inSpanUpdatePhi Phi σ γ (projCoeff Phi y),
          inSpanUpdateSigma σ γ (projCoeff Phi y)) := by rfl

/-- On any in-span vector `Φ *ᵥ a`, `isvdStep` simplifies directly to the canonical reduced-core
in-span update `(inSpanUpdatePhi, inSpanUpdateSigma)` with coordinate `a`. -/
theorem isvdStep_mulVec {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (σ : Fin r → ℝ) (a : Fin r → ℝ) (γ : ℝ) :
    isvdStep Phi σ (Phi *ᵥ a) γ = (inSpanUpdatePhi Phi σ γ a, inSpanUpdateSigma σ γ a) := by
  rw [isvdStep_def, orthoResidualNorm_mulVec hPhi,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), projCoeff_mulVec hPhi]

/-- For every orthonormal basis `Φ` and every snapshot `y`, `isvdStep` preserves column
orthonormality and yields nonnegative nonincreasing singular values. -/
theorem isvdStep_properties {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ}
    (hPhi : Phi.IsOrthonormalCols) (σ : Fin r → ℝ) (y : Fin N → ℝ) (γ : ℝ) :
    (isvdStep Phi σ y γ).1.IsOrthonormalCols ∧
      (∀ i, 0 ≤ (isvdStep Phi σ y γ).2 i) ∧
      Antitone (isvdStep Phi σ y γ).2 := by
  rw [isvdStep_def]
  split_ifs with hpos
  · exact (isOutOfSpanISVDUpdate_canonical Phi σ y γ hpos).properties hPhi
  · exact ⟨isOrthonormalCols_inSpanUpdatePhi hPhi σ γ _, inSpanUpdateSigma_nonneg σ γ _,
      inSpanUpdateSigma_antitone σ γ _⟩

/-- Whenever `y` is in-span (`ρ = 0`), `isvdStep` preserves the column range `span(Φ)`. -/
theorem isvdStep_range_eq_of_isInSpan {N r : ℕ} (Phi : Matrix (Fin N) (Fin r) ℝ)
    (σ : Fin r → ℝ) {y : Fin N → ℝ} (hy : IsInSpanSnapshot Phi y) (γ : ℝ) :
    (isvdStep Phi σ y γ).1.mulVecLin.range = Phi.mulVecLin.range := by
  rw [isvdStep_def, (isInSpanSnapshot_iff Phi y).mp hy,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]
  exact range_mulVecLin_inSpanUpdatePhi Phi σ γ (projCoeff Phi y)

/-- Reduced-order iterate `(Φ, σ, S, a)` evolved by the adaptive ROM recursion. -/
@[ext]
structure AdaptiveROMIterate (N r m : ℕ) where
  /-- Current orthonormal reduced basis `Φ ∈ ℝ^{N × r}`. -/
  Phi : Matrix (Fin N) (Fin r) ℝ
  /-- Retained singular values `σ ∈ ℝ^r`. -/
  σ : Fin r → ℝ
  /-- Current hyper-reduction sampling matrix `S ∈ ℝ^{N × m}`. -/
  S : Matrix (Fin N) (Fin m) ℝ
  /-- Current reduced coordinate vector `a ∈ ℝ^r`. -/
  a : Fin r → ℝ

/-- Reconstructed full-order ROM vector `qRef + D⁻¹ Φ a` of an `AdaptiveROMIterate`. -/
def AdaptiveROMIterate.qROM {N r m : ℕ} (qRef dInv : Fin N → ℝ)
    (st : AdaptiveROMIterate N r m) : Fin N → ℝ :=
  romReconstruct qRef dInv st.Phi st.a

theorem AdaptiveROMIterate.qROM_def {N r m : ℕ} (qRef dInv : Fin N → ℝ)
    (st : AdaptiveROMIterate N r m) :
    st.qROM qRef dInv = romReconstruct qRef dInv st.Phi st.a := by rfl

/-- One iteration of the SPIN adaptive ROM algorithm. -/
noncomputable def spinStep {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) : AdaptiveROMIterate N r m :=
  let aPred := romStep n st.Phi st.S st.a
  let qPred := romReconstruct qRef dInv st.Phi aPred
  let qPrev := st.qROM qRef dInv
  if (n + 1) % zs = 0 then
    let qCorr := fomQuery n qPrev
    let y := scaledSnapshot qRef d qCorr
    let upd := isvdStep st.Phi st.σ y γOut
    let sPlus := qdeimSelect upd.1
    let aNext := romEncode qRef d upd.1 qPred
    ⟨upd.1, upd.2, sPlus, aNext⟩
  else
    let y := scaledSnapshot qRef d qPred
    let upd := isvdStep st.Phi st.σ y γIn
    let aNext := romEncode qRef d upd.1 qPred
    ⟨upd.1, upd.2, st.S, aNext⟩

theorem spinStep_def {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) :
    spinStep qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n st =
      let aPred := romStep n st.Phi st.S st.a
      let qPred := romReconstruct qRef dInv st.Phi aPred
      let qPrev := st.qROM qRef dInv
      if (n + 1) % zs = 0 then
        let qCorr := fomQuery n qPrev
        let y := scaledSnapshot qRef d qCorr
        let upd := isvdStep st.Phi st.σ y γOut
        let sPlus := qdeimSelect upd.1
        let aNext := romEncode qRef d upd.1 qPred
        ⟨upd.1, upd.2, sPlus, aNext⟩
      else
        let y := scaledSnapshot qRef d qPred
        let upd := isvdStep st.Phi st.σ y γIn
        let aNext := romEncode qRef d upd.1 qPred
        ⟨upd.1, upd.2, st.S, aNext⟩ := by rfl

/-- One iteration of the baseline adaptive ROM, omitting the in-span update in the non-correction
branch. -/
noncomputable def baselineStep {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) : AdaptiveROMIterate N r m :=
  let aPred := romStep n st.Phi st.S st.a
  let qPred := romReconstruct qRef dInv st.Phi aPred
  let qPrev := st.qROM qRef dInv
  if (n + 1) % zs = 0 then
    let qCorr := fomQuery n qPrev
    let y := scaledSnapshot qRef d qCorr
    let upd := isvdStep st.Phi st.σ y γOut
    let sPlus := qdeimSelect upd.1
    let aNext := romEncode qRef d upd.1 qPred
    ⟨upd.1, upd.2, sPlus, aNext⟩
  else
    let aNext := romEncode qRef d st.Phi qPred
    ⟨st.Phi, st.σ, st.S, aNext⟩

theorem baselineStep_def {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) :
    baselineStep qRef d dInv zs γOut romStep fomQuery qdeimSelect n st =
      let aPred := romStep n st.Phi st.S st.a
      let qPred := romReconstruct qRef dInv st.Phi aPred
      let qPrev := st.qROM qRef dInv
      if (n + 1) % zs = 0 then
        let qCorr := fomQuery n qPrev
        let y := scaledSnapshot qRef d qCorr
        let upd := isvdStep st.Phi st.σ y γOut
        let sPlus := qdeimSelect upd.1
        let aNext := romEncode qRef d upd.1 qPred
        ⟨upd.1, upd.2, sPlus, aNext⟩
      else
        let aNext := romEncode qRef d st.Phi qPred
        ⟨st.Phi, st.σ, st.S, aNext⟩ := by rfl

/-- One iteration of the static ROM, omitting both out-of-span and in-span updates. -/
def staticStep {N r m : ℕ}
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) : AdaptiveROMIterate N r m :=
  ⟨st.Phi, st.σ, st.S, romStep n st.Phi st.S st.a⟩

theorem staticStep_def {N r m : ℕ}
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (n : ℕ) (st : AdaptiveROMIterate N r m) :
    staticStep romStep n st = ⟨st.Phi, st.σ, st.S, romStep n st.Phi st.S st.a⟩ := by rfl

/-- Multi-step execution of the SPIN ROM algorithm (`n = 0, 1, ..., N_t - 1`). -/
noncomputable def spinRun {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) : ℕ → AdaptiveROMIterate N r m
  | 0 => st0
  | n + 1 =>
    spinStep qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n
      (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 n)

/-- Multi-step execution of the baseline adaptive ROM. -/
noncomputable def baselineRun {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) : ℕ → AdaptiveROMIterate N r m
  | 0 => st0
  | n + 1 =>
    baselineStep qRef d dInv zs γOut romStep fomQuery qdeimSelect n
      (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 n)

/-- Multi-step execution of the static ROM. -/
def staticRun {N r m : ℕ}
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (st0 : AdaptiveROMIterate N r m) : ℕ → AdaptiveROMIterate N r m
  | 0 => st0
  | n + 1 => staticStep romStep n (staticRun romStep st0 n)

@[simp, grind =]
theorem spinRun_zero {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) :
    spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 0 = st0 := by rfl

@[simp, grind =]
theorem spinRun_succ {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) (n : ℕ) :
    spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 (n + 1) =
      spinStep qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n
        (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 n) := by rfl

@[simp, grind =]
theorem baselineRun_zero {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) :
    baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 0 = st0 := by rfl

@[simp, grind =]
theorem baselineRun_succ {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) (n : ℕ) :
    baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 (n + 1) =
      baselineStep qRef d dInv zs γOut romStep fomQuery qdeimSelect n
        (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 n) := by rfl

@[simp, grind =]
theorem staticRun_zero {N r m : ℕ}
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (st0 : AdaptiveROMIterate N r m) :
    staticRun romStep st0 0 = st0 := by rfl

@[simp, grind =]
theorem staticRun_succ {N r m : ℕ}
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (st0 : AdaptiveROMIterate N r m) (n : ℕ) :
    staticRun romStep st0 (n + 1) =
      staticStep romStep n (staticRun romStep st0 n) := by rfl

/-- Single SPIN step preserves column orthonormality and yields nonnegative nonincreasing
singular values. -/
theorem spinStep_properties {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (n : ℕ) {st : AdaptiveROMIterate N r m} (hPhi : st.Phi.IsOrthonormalCols) :
    let stNext := spinStep qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n st
    stNext.Phi.IsOrthonormalCols ∧ (∀ i, 0 ≤ stNext.σ i) ∧ Antitone stNext.σ := by
  dsimp only
  rw [spinStep_def]
  split_ifs
  · exact isvdStep_properties hPhi st.σ _ γOut
  · exact isvdStep_properties hPhi st.σ _ γIn

/-- `spinRun` preserves column orthonormality at every step `n`, and yields nonnegative
nonincreasing singular values for every `n ≥ 1`. -/
theorem spinRun_isOrthonormalCols {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {st0 : AdaptiveROMIterate N r m} (hPhi0 : st0.Phi.IsOrthonormalCols) (n : ℕ) :
    (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 n).Phi.IsOrthonormalCols := by
  induction n with
  | zero => exact hPhi0
  | succ n ih =>
    exact (spinStep_properties qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n ih).1

/-- For every `n ≥ 1`, the singular values carried by `spinRun` are nonnegative and
nonincreasing. -/
theorem spinRun_sigma_properties {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {st0 : AdaptiveROMIterate N r m} (hPhi0 : st0.Phi.IsOrthonormalCols) {n : ℕ} (hn : 0 < n) :
    (∀ i, 0 ≤ (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 n).σ i) ∧
      Antitone (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 n).σ := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    have hPhi_k := spinRun_isOrthonormalCols qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect
      hPhi0 k
    exact (spinStep_properties qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect k hPhi_k).2

/-- On a non-correction step (`¬ (n + 1) % zs = 0`), SPIN leaves the sampling matrix `S`
unchanged, preserves the reduced subspace `span(Φ⁺) = span(Φ)`, rotates `Φ` by an orthogonal
`U ∈ O(r)`, and transfers the reconstructed state `qROM` with zero error. -/
theorem spinStep_inSpan_preserves_subspace {N r m : ℕ}
    {qRef d dInv : Fin N → ℝ} (hd : IsDiagScalingInv d dInv) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {n : ℕ} (hNonCorr : (n + 1) % zs ≠ 0) {st : AdaptiveROMIterate N r m}
    (hPhi : st.Phi.IsOrthonormalCols) :
    let stNext := spinStep qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect n st
    let aPred := romStep n st.Phi st.S st.a
    stNext.S = st.S ∧
      stNext.Phi.mulVecLin.range = st.Phi.mulVecLin.range ∧
      (∃ U ∈ Matrix.orthogonalGroup (Fin r) ℝ, stNext.Phi = st.Phi * U) ∧
      stNext.qROM qRef dInv = romReconstruct qRef dInv st.Phi aPred := by
  dsimp only
  rw [spinStep_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNonCorr]
  dsimp only
  rw [scaledSnapshot_romReconstruct hd, isvdStep_mulVec hPhi]
  dsimp only
  refine ⟨rfl, range_mulVecLin_inSpanUpdatePhi st.Phi st.σ γIn _,
    ⟨inSpanUpdateU st.σ γIn _, inSpanUpdateU_mem_orthogonalGroup st.σ γIn _,
      inSpanUpdatePhi_def st.Phi st.σ γIn _⟩, ?_⟩
  rw [AdaptiveROMIterate.qROM_def, inSpanUpdatePhi_def]
  exact romReconstruct_romEncode_eq_self_of_orthoRot hPhi hd
    (inSpanUpdateU_mem_orthogonalGroup st.σ γIn _) _

/-- Across any consecutive interval of non-correction steps `[m₀, m₁)`, `spinRun` keeps the
trial subspace `span(Φ)` and sample matrix `S` invariant. -/
theorem spinRun_subspace_eq_of_interval {N r m : ℕ}
    {qRef d dInv : Fin N → ℝ} (hd : IsDiagScalingInv d dInv) (zs : ℕ) (γIn γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {st0 : AdaptiveROMIterate N r m} (hPhi0 : st0.Phi.IsOrthonormalCols) {m₀ m₁ : ℕ} (hm : m₀ ≤ m₁)
    (hno : ∀ k, m₀ ≤ k → k < m₁ → (k + 1) % zs ≠ 0) :
    (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 m₁).Phi.mulVecLin.range =
        (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 m₀).Phi.mulVecLin.range ∧
      (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 m₁).S =
        (spinRun qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect st0 m₀).S := by
  induction m₁ with
  | zero =>
    have h0 : m₀ = 0 := Nat.le_zero.mp hm
    subst h0
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hk_le : m₀ ≤ k := Nat.lt_succ_iff.mp hlt
      have ihk := ih hk_le fun j hj₁ hj₂ ↦ hno j hj₁ (Nat.lt_succ_of_lt hj₂)
      have hPhi_k := spinRun_isOrthonormalCols qRef d dInv zs γIn γOut romStep fomQuery qdeimSelect
        hPhi0 k
      have hstep := spinStep_inSpan_preserves_subspace (qRef := qRef) hd zs γIn γOut romStep
        fomQuery qdeimSelect (hno k hk_le (Nat.lt_succ_self k)) hPhi_k
      exact ⟨hstep.2.1.trans ihk.1, hstep.1.trans ihk.2⟩

/-- `baselineRun` preserves column orthonormality at every step `n`. -/
theorem baselineRun_isOrthonormalCols {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {st0 : AdaptiveROMIterate N r m} (hPhi0 : st0.Phi.IsOrthonormalCols) (n : ℕ) :
    (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 n).Phi.IsOrthonormalCols := by
  induction n with
  | zero => exact hPhi0
  | succ n ih =>
    rw [baselineRun, baselineStep_def]
    split_ifs
    · exact (isvdStep_properties ih _ _ γOut).1
    · exact ih

/-- Between correction events (`¬ (n + 1) % zs = 0`), `baselineStep` leaves `Φ`, `σ`, and `S`
strictly constant (and keeps `a = aPred` under orthonormal `Φ` and `d * dInv = 1`). -/
theorem baselineStep_constant_between_corrections {N r m : ℕ}
    {qRef d dInv : Fin N → ℝ} (hd : IsDiagScalingInv d dInv) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    {n : ℕ} (hNonCorr : (n + 1) % zs ≠ 0) {st : AdaptiveROMIterate N r m}
    (hPhi : st.Phi.IsOrthonormalCols) :
    let stNext := baselineStep qRef d dInv zs γOut romStep fomQuery qdeimSelect n st
    stNext.Phi = st.Phi ∧ stNext.σ = st.σ ∧ stNext.S = st.S ∧
      stNext.a = romStep n st.Phi st.S st.a := by
  dsimp only
  rw [baselineStep_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hNonCorr]
  exact ⟨rfl, rfl, rfl, romEncode_romReconstruct hPhi hd _⟩

/-- Across any non-correction interval `[m₀, m₁)`, `baselineRun` keeps `Φ`, `σ`, and `S`
constant. -/
theorem baselineRun_constant_between_corrections {N r m : ℕ}
    (qRef d dInv : Fin N → ℝ) (zs : ℕ) (γOut : ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (fomQuery : ℕ → (Fin N → ℝ) → Fin N → ℝ)
    (qdeimSelect : Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ)
    (st0 : AdaptiveROMIterate N r m) {m₀ m₁ : ℕ} (hm : m₀ ≤ m₁)
    (hno : ∀ k, m₀ ≤ k → k < m₁ → (k + 1) % zs ≠ 0) :
    (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₁).Phi =
        (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₀).Phi ∧
      (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₁).σ =
        (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₀).σ ∧
      (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₁).S =
        (baselineRun qRef d dInv zs γOut romStep fomQuery qdeimSelect st0 m₀).S := by
  induction m₁ with
  | zero =>
    have h0 : m₀ = 0 := Nat.le_zero.mp hm
    subst h0
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨rfl, rfl, rfl⟩
    · have hk_le : m₀ ≤ k := Nat.lt_succ_iff.mp hlt
      have ihk := ih hk_le fun j hj₁ hj₂ ↦ hno j hj₁ (Nat.lt_succ_of_lt hj₂)
      have hnon : (k + 1) % zs ≠ 0 := hno k hk_le (Nat.lt_succ_self k)
      rw [baselineRun, baselineStep_def]
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnon]
      exact ihk

/-- `staticRun` keeps `Φ = Φ₀`, `σ = σ₀`, `S = S₀`, and confines `qROM - qRef` to
`range (D⁻¹ Φ₀)` at every step `n`. -/
theorem staticRun_constant_basis {N r m : ℕ} (qRef dInv : Fin N → ℝ)
    (romStep : ℕ → Matrix (Fin N) (Fin r) ℝ → Matrix (Fin N) (Fin m) ℝ →
      (Fin r → ℝ) → Fin r → ℝ)
    (st0 : AdaptiveROMIterate N r m) (n : ℕ) :
    let stn := staticRun romStep st0 n
    stn.Phi = st0.Phi ∧ stn.σ = st0.σ ∧ stn.S = st0.S ∧
      stn.qROM qRef dInv - qRef ∈ LinearMap.range (Matrix.diagonal dInv * st0.Phi).mulVecLin := by
  have hconst : ∀ k, (staticRun romStep st0 k).Phi = st0.Phi ∧
      (staticRun romStep st0 k).σ = st0.σ ∧ (staticRun romStep st0 k).S = st0.S := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih => exact ih
  dsimp only
  rcases hconst n with ⟨hPhi, hσ, hS⟩
  refine ⟨hPhi, hσ, hS, ?_⟩
  rw [AdaptiveROMIterate.qROM_def, romReconstruct_def, hPhi, add_sub_cancel_left]
  exact ⟨(staticRun romStep st0 n).a, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩

/-- Number of out-of-span correction steps `(n + 1) % zs = 0` over `n ∈ {0, ..., Nt - 1}`. -/
def fomQueryCount (Nt zs : ℕ) : ℕ :=
  ((Finset.range Nt).filter fun n ↦ (n + 1) % zs = 0).card

theorem fomQueryCount_def (Nt zs : ℕ) :
    fomQueryCount Nt zs = ((Finset.range Nt).filter fun n ↦ (n + 1) % zs = 0).card := by rfl

/-- Exact closed form `fomQueryCount Nt zs = Nt / zs` for every `zs ≥ 1`. -/
theorem fomQueryCount_eq_div {Nt zs : ℕ} (hzs : 0 < zs) : fomQueryCount Nt zs = Nt / zs := by
  induction Nt with
  | zero => simp [fomQueryCount_def]
  | succ k ih =>
    rw [fomQueryCount_def, Finset.range_add_one, Finset.filter_insert]
    have hnot : k ∉ (Finset.range k).filter fun n ↦ (n + 1) % zs = 0 := by
      simp [Finset.mem_filter, Finset.mem_range]
    have hdiv := Nat.div_add_mod k zs
    have hmod_lt := Nat.mod_lt k hzs
    have hk1 : k + 1 = zs * (k / zs) + (k % zs + 1) := by omega
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hmod_lt) with hlt | heq
    · have hmod : (k + 1) % zs = k % zs + 1 := by
        rw [hk1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hne : (k + 1) % zs ≠ 0 := by omega
      rw [ite_eq_right hne, ← fomQueryCount_def, ih, hk1, Nat.mul_add_div hzs,
        Nat.div_eq_of_lt hlt, add_zero]
    · have hk_mul : k + 1 = zs * (k / zs + 1) := by
        rw [hk1, show k % zs + 1 = zs from heq, ← mul_add_one]
      have hmod : (k + 1) % zs = 0 := by rw [hk_mul, Nat.mul_mod_right]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, Finset.card_insert_of_notMem hnot,
        ← fomQueryCount_def, ih, hk_mul, Nat.mul_div_right _ hzs]

/-- FOM query indicator for a single `spinStep` (`1` on correction steps, `0` otherwise). -/
def spinStepFOMQueries (zs n : ℕ) : ℕ :=
  if (n + 1) % zs = 0 then 1 else 0

/-- FOM query indicator for a single `baselineStep`. -/
def baselineStepFOMQueries (zs n : ℕ) : ℕ :=
  if (n + 1) % zs = 0 then 1 else 0

/-- In-span update indicator for a single `spinStep` (`1` on non-correction steps, `0`
otherwise). -/
def spinStepInSpanUpdates (zs n : ℕ) : ℕ :=
  if (n + 1) % zs = 0 then 0 else 1

/-- Total FOM queries performed by `spinRun` over `Nt` steps. -/
def spinQueryCount (Nt zs : ℕ) : ℕ :=
  ∑ n ∈ Finset.range Nt, spinStepFOMQueries zs n

/-- Total FOM queries performed by `baselineRun` over `Nt` steps. -/
def baselineQueryCount (Nt zs : ℕ) : ℕ :=
  ∑ n ∈ Finset.range Nt, baselineStepFOMQueries zs n

/-- Total in-span updates performed by `spinRun` over `Nt` steps. -/
def spinInSpanCount (Nt zs : ℕ) : ℕ :=
  ∑ n ∈ Finset.range Nt, spinStepInSpanUpdates zs n

theorem spinQueryCount_eq_fomQueryCount (Nt zs : ℕ) :
    spinQueryCount Nt zs = fomQueryCount Nt zs := by
  simp only [spinQueryCount, spinStepFOMQueries, fomQueryCount_def, Finset.card_filter]

theorem baselineQueryCount_eq_fomQueryCount (Nt zs : ℕ) :
    baselineQueryCount Nt zs = fomQueryCount Nt zs := by
  simp only [baselineQueryCount, baselineStepFOMQueries, fomQueryCount_def, Finset.card_filter]

/-- SPIN performs the exact same number of full-order operator queries as the baseline adaptive
ROM (`Nt / zs` for `zs ≥ 1`), adding zero FOM queries. -/
theorem spinQueryCount_eq_baselineQueryCount (Nt zs : ℕ) :
    spinQueryCount Nt zs = baselineQueryCount Nt zs := by
  rw [spinQueryCount_eq_fomQueryCount, baselineQueryCount_eq_fomQueryCount]

theorem spinQueryCount_eq_div {Nt zs : ℕ} (hzs : 0 < zs) :
    spinQueryCount Nt zs = Nt / zs := by
  rw [spinQueryCount_eq_fomQueryCount, fomQueryCount_eq_div hzs]

theorem baselineQueryCount_eq_div {Nt zs : ℕ} (hzs : 0 < zs) :
    baselineQueryCount Nt zs = Nt / zs := by
  rw [baselineQueryCount_eq_fomQueryCount, fomQueryCount_eq_div hzs]

theorem spinQueryCount_add_inSpanCount (Nt zs : ℕ) :
    spinQueryCount Nt zs + spinInSpanCount Nt zs = Nt := by
  simp only [spinQueryCount, spinInSpanCount, spinStepFOMQueries, spinStepInSpanUpdates,
    ← Finset.sum_add_distrib]
  have h1 : ∀ n, (if (n + 1) % zs = 0 then 1 else 0) +
      (if (n + 1) % zs = 0 then 0 else 1) = 1 := by
    intro n; split_ifs <;> omega
  simp [h1]

/-- Over a single correction block of `zs ≥ 1` steps, SPIN performs `1` out-of-span FOM query
and `zs - 1` in-span updates. -/
theorem spinInSpanCount_block {zs : ℕ} (hzs : 0 < zs) :
    spinInSpanCount zs zs = zs - 1 := by
  have hsum := spinQueryCount_add_inSpanCount zs zs
  rw [spinQueryCount_eq_div hzs, Nat.div_self hzs] at hsum
  omega

end SpinAlgorithm

/-! ### 5. Non-Vacuity and Consistency Witnesses -/

section Witnesses

/-- Concrete `Fin 3` witness for `burgersDiscreteRHS`: constant profiles are steady states while
the non-constant profile `![1, 0, 0]` has nonzero RHS. -/
theorem exists_burgersDiscreteRHS_nontrivial :
    burgersDiscreteRHS (N := 3) (1 / 100) (1 / 3) (fun _ ↦ 2) = 0 ∧
      burgersDiscreteRHS (N := 3) (1 / 100) (1 / 3) ![1, 0, 0] ≠ 0 := by
  refine ⟨burgersDiscreteRHS_const _ _ _, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp only [burgersDiscreteRHS_def, Pi.zero_apply] at h0
  have hp1 : periodicShiftIdx (N := 3) 1 0 = 1 := by decide
  have hm1 : periodicShiftIdx (N := 3) (-1) 0 = 2 := by decide
  rw [hp1, hm1] at h0
  norm_num at h0

/-- Concrete `Fin 3` witness for `fisherKPPDiscreteRHS`: `0` and `1` are steady states while
the uniform half-saturated state `1/2` has strictly positive reaction rate. -/
theorem exists_fisherKPPDiscreteRHS_nontrivial :
    fisherKPPDiscreteRHS (N := 3) (1 / 10000) 20 (1 / 3) 0 = 0 ∧
      fisherKPPDiscreteRHS (N := 3) (1 / 10000) 20 (1 / 3) (fun _ ↦ 1) = 0 ∧
      0 < fisherKPPDiscreteRHS (N := 3) (1 / 10000) 20 (1 / 3) (fun _ ↦ 1 / 2) 0 := by
  refine ⟨fisherKPPDiscreteRHS_zero _ _ _, fisherKPPDiscreteRHS_one _ _ _, ?_⟩
  simp only [fisherKPPDiscreteRHS_apply]
  norm_num

/-- Concrete `3 × 2` orthonormal basis built from `Matrix.givensFinTwo` in its top two rows
and zero in row 2, together with non-identity diagonal scaling `d = ![1, 2, 1]`. -/
private noncomputable def witnessPhi0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then Matrix.givensFinTwo ⟨i.1, hi⟩ j else 0

private lemma isOrthonormalCols_witnessPhi0 : witnessPhi0.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hG : Matrix.givensFinTwoᵀ * Matrix.givensFinTwo = 1 :=
    Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo
  have hab := congrFun (congrFun hG a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, witnessPhi0,
    Matrix.of_apply, Fin.sum_univ_three] at hab ⊢
  fin_cases a <;> fin_cases b <;> simpa [Fin.sum_univ_two] using hab

/-- Intended-domain joint consistency witness for `spinRun`: non-identity diagonal scaling,
non-axis-aligned orthonormal `3 × 2` basis, nontrivial reduced dynamics, DEIM selection via
`Matrix.deimSelectionMatrix ∘ Matrix.deimIndices`, exact first-step subspace preservation, and
exact FOM query count over `10` steps with `zs = 2`. -/
theorem exists_spinRun_consistent_witness :
    ∃ (qRef d dInv : Fin 3 → ℝ) (st0 : AdaptiveROMIterate 3 2 2),
      IsDiagScalingInv d dInv ∧
      st0.Phi.IsOrthonormalCols ∧
      st0.S.IsOrthonormalCols ∧
      (∀ n, (spinRun qRef d dInv 2 1 (1 / 4)
        (fun _ _ _ a ↦ ![a 1 + 1, a 0]) (fun _ q ↦ q + ![0, 0, 1])
        (fun U ↦ Matrix.deimSelectionMatrix (Matrix.deimIndices U)) st0 n).Phi.IsOrthonormalCols) ∧
      (spinRun qRef d dInv 2 1 (1 / 4)
        (fun _ _ _ a ↦ ![a 1 + 1, a 0]) (fun _ q ↦ q + ![0, 0, 1])
        (fun U ↦ Matrix.deimSelectionMatrix (Matrix.deimIndices U)) st0 1).Phi.mulVecLin.range =
        st0.Phi.mulVecLin.range ∧
      spinQueryCount 10 2 = 5 := by
  let qRef : Fin 3 → ℝ := ![1, 0, -1]
  let d : Fin 3 → ℝ := ![1, 2, 1]
  let dInv : Fin 3 → ℝ := ![1, 1 / 2, 1]
  let idx0 : Fin 2 → Fin 3 := ![0, 1]
  let S0 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.deimSelectionMatrix idx0
  let st0 : AdaptiveROMIterate 3 2 2 := ⟨witnessPhi0, ![2, 1], S0, ![1, 0]⟩
  have hd : IsDiagScalingInv d dInv := by
    intro i
    fin_cases i <;> norm_num [d, dInv]
  have hidx0 : Function.Injective idx0 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idx0] at hab ⊢
  have hPhi : st0.Phi.IsOrthonormalCols := isOrthonormalCols_witnessPhi0
  have hS : st0.S.IsOrthonormalCols := isOrthonormalCols_deimSelectionMatrix hidx0
  refine ⟨qRef, d, dInv, st0, hd, hPhi, hS, ?_, ?_, ?_⟩
  · intro n
    exact spinRun_isOrthonormalCols qRef d dInv 2 1 (1 / 4) _ _ _ hPhi n
  · exact (spinStep_inSpan_preserves_subspace hd 2 1 (1 / 4)
      (fun _ _ _ a ↦ ![a 1 + 1, a 0]) (fun _ q ↦ q + ![0, 0, 1])
      (fun U ↦ Matrix.deimSelectionMatrix (Matrix.deimIndices U))
      (n := 0) (by decide) hPhi).2.1
  · exact spinQueryCount_eq_div (Nt := 10) (zs := 2) (by decide)

end Witnesses

end Papers.arxiv_2607_02937

