module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28872.VCTOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Incompressible SPH Projection Scheme, Smagorinsky Turbulence, Boundary Conditions, and V&V

This module formalizes Sections 3.2–3.5 and the analytical verification benchmarks in Section 4
of Fujioka et al., *A generalized vertical coordinate transformation based on SPH(2) for efficient
free surface flow simulations* (`arXiv:2607.28872`):

- **Incompressible Navier–Stokes governing equations (Section 3.2)**:
  velocity gradient tensor, symmetric strain-rate tensor $\mathbf{S}$, variable-viscosity stress
  diffusion term $\nu \nabla^2 \mathbf{v} + (\nabla \otimes \mathbf{v} + (\nabla \otimes
  \mathbf{v})^T)\nabla \nu$, and momentum residual.
- **ISPH projection scheme & VCT equivalence (Section 3.3, Eqs. (37)–(40))**:
  Chorin/stabilized ISPH predictor-corrector
  splitting, discrete divergence-free projection identity, Monaghan's symmetric summation pressure
  gradient with exact pairwise momentum conservation, VCT-transformed predictor/corrector/PPE
  equations, and exact equivalence with physical-space ISPH under `vctMap`.
- **Smagorinsky eddy-viscosity model with wall damping (Section 3.4)**: strain-rate contraction
  $\mathbf{S}:\mathbf{S} \ge 0$, van Driest-type SPH damping function $f_s$, wall vanishing,
  monotonicity, and non-negativity of $\nu_{\mathrm{E}}$.
- **Wall boundary conditions & VCT normal rotation (Section 3.5)**: no-slip
  and Householder free-slip reflection $(\mathbf{I} - 2\mathbf{n}\otimes\mathbf{n})\mathbf{v}$,
  $SO(3)$ rotation matrices $\mathbf{R}_x, \mathbf{R}_y$, comparison with the exact outward unit
  normal to $z = h(x, y)$, and pressure Neumann boundary extrapolation.
- **Analytical hydrostatic equilibrium and V&V profiles (Section 4)**: exact hydrostatic pressure
  balance $p_{\mathrm{hyd}}(z) = \rho g (z_{\mathrm{FS}} - z)$ solving Navier–Stokes and Neumann
  boundary conditions, 2D cosine and 3D sloped cosine bottom profiles, and discrete relative $L^2$
  pressure error.

## Source correspondence

* Section 3.2 (`main.tex`, lines 508–519):
  `velGradMatrix`, `strainRateTensor`, `variableViscosityDiffusion`, `nsMomentumRhs`.
* Section 3.3 (`main.tex`, lines 523–562): `isphPredictor`, `isphCorrector`,
  `isphPosUpdate`, `sphPressureGradSum`, `vctIsphPredictor`, `vctIsphCorrector`,
  `vctIsphPpeLhs`, `vctIsphPpeRhs`, and physical-vs-VCT equivalence theorems.
* Section 3.4 (`main.tex`, lines 566–580): `strainRateContraction`,
  `wallDampingFunction`, `smagorinskyEddyViscosity`.
* Section 3.5 (`main.tex`, lines 585–622): `freeSlipWallVelocity`,
  `rotX`, `rotY`, `vctWallNormal`, `bottomOutwardNormal`, `wallPressureNeumann`.
* Section 4 (`main.tex`, lines 713–788, 987–992, 1195–1202):
  `hydrostaticPressure`, `cosineBottom2D`, `slopedCosineBottom3D`, `relativeL2Error`.

## Formalization Notes

* Section 3.5 (`main.tex`, lines 596–612): `vctWallNormal` ($\mathbf{R}_x \mathbf{R}_y
  \widehat{\mathbf{n}}$) reverses the sign of the $x$-slope component relative to the outward unit
  normal to $z = h(x, y)$ when $\widehat{\mathbf{n}} = (0, 0, -1)^T$; see
  `vctWallNormal_downward_apply` and `vctWallNormal_x_slope_discrepancy`.
-/

public section

noncomputable section

open scoped ContDiff Real

namespace Papers.arxiv_2607_28872

private def coordCLM (K : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj K

@[simp]
private theorem coordCLM_apply (K : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordCLM K q = q K := by
  rfl

/-! ### Section 3.2: Velocity Gradient, Strain Rate, and Incompressible Navier–Stokes -/

/-- Covariant velocity gradient matrix `(∇ ⊗ v)_{I, K} = ∂v_K / ∂r^I` at `r ∈ ℝ³`. -/
@[expose] def velGradMatrix (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun I K ↦ TauCeti.coordinateDeriv [I] (fun q ↦ v q K) r

theorem velGradMatrix_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    velGradMatrix v r =
      Matrix.of fun I K ↦ TauCeti.coordinateDeriv [I] (fun q ↦ v q K) r := by
  rfl

@[simp]
theorem velGradMatrix_apply (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (I K : Fin 3) :
    velGradMatrix v r I K = TauCeti.coordinateDeriv [I] (fun q ↦ v q K) r := by
  rfl

/-- Physical divergence `∇ · v = ∑ I, ∂v_I / ∂r^I` of a 3D velocity field. -/
@[expose] def physDiv (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ I : Fin 3, TauCeti.coordinateDeriv [I] (fun q ↦ v q I) r

theorem physDiv_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    physDiv v r = ∑ I : Fin 3, TauCeti.coordinateDeriv [I] (fun q ↦ v q I) r := by
  rfl

/-- Physical vector Laplacian `(∇² v)_K = ∑ I, ∂²v_K / ∂(r^I)²` of a 3D vector field. -/
@[expose] def physVecLaplacian (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun K ↦ ∑ I : Fin 3, TauCeti.coordinateDeriv [I, I] (fun q ↦ v q K) r

@[simp]
theorem physVecLaplacian_apply (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (K : Fin 3) :
    physVecLaplacian v r K = ∑ I : Fin 3, TauCeti.coordinateDeriv [I, I] (fun q ↦ v q K) r := by
  rfl

/-- Symmetric strain-rate tensor `S = 1/2 (∇ ⊗ v + (∇ ⊗ v)ᵀ)`. -/
@[expose] def strainRateTensor (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (velGradMatrix v r + (velGradMatrix v r).transpose)

theorem strainRateTensor_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    strainRateTensor v r = (1 / 2 : ℝ) • (velGradMatrix v r + (velGradMatrix v r).transpose) := by
  rfl

@[simp]
theorem strainRateTensor_apply (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) (I K : Fin 3) :
    strainRateTensor v r I K =
      (1 / 2 : ℝ) * (velGradMatrix v r I K + velGradMatrix v r K I) := by
  rfl

/-- Symmetry of the strain-rate tensor `Sᵀ = S`. -/
theorem strainRateTensor_transpose (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    (strainRateTensor v r).transpose = strainRateTensor v r := by
  ext I K
  simp [add_comm]

/-- Trace of the strain-rate tensor equals the velocity divergence `tr(S) = ∇ · v`. -/
theorem trace_strainRateTensor_eq_physDiv
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (strainRateTensor v r) = physDiv v r := by
  simp only [Matrix.trace, Matrix.diag, strainRateTensor_apply, velGradMatrix_apply,
    physDiv_def, Fin.sum_univ_three]
  ring

/-- Variable-viscosity momentum diffusion term
`ν ∇²v + (∇ ⊗ v + (∇ ⊗ v)ᵀ) ∇ν` appearing in Eq.. -/
@[expose] def variableViscosityDiffusion
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ν r • physVecLaplacian v r +
    matMulEuclid (velGradMatrix v r + (velGradMatrix v r).transpose) (gradient ν r)

@[simp]
theorem variableViscosityDiffusion_apply
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ν : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (K : Fin 3) :
    variableViscosityDiffusion v ν r K =
      ν r * physVecLaplacian v r K +
        ∑ I : Fin 3, (velGradMatrix v r K I + velGradMatrix v r I K) * gradient ν r I := by
  simp [variableViscosityDiffusion, matMulEuclid_apply]

/-- Right-hand side acceleration of the incompressible Navier–Stokes momentum equation
`-1/ρ ∇p + ν ∇²v + (∇ ⊗ v + (∇ ⊗ v)ᵀ) ∇ν + g` with total viscosity `ν = ν_K + ν_E`. -/
@[expose] def nsMomentumRhs (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p ν_K ν_E : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(1 / ρ) • gradient p r +
    variableViscosityDiffusion v (fun q ↦ ν_K q + ν_E q) r + g

/-! ### Section 3.3: ISPH Projection Scheme and Exact VCT Equivalence -/

/-- Physical-space ISPH predictor velocity
`v* = v^N + Δt (ν ∇²v^N + (∇⊗v^N + (∇⊗v^N)ᵀ)∇ν^N + g)`. -/
@[expose] def isphPredictor (dt : ℝ)
    (vN : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (νN : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vN r + dt • (variableViscosityDiffusion vN νN r + g)

/-- Physical-space ISPH corrector velocity `v^{N+1} = v* - Δt (1/ρ ∇p^{N+1})`. -/
@[expose] def isphCorrector (dt ρ : ℝ) (vStar : EuclideanSpace ℝ (Fin 3))
    (pNext : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vStar - dt • ((1 / ρ) • gradient pNext r)

/-- Lagrangian particle position update `r^{N+1} = r^N + v^{N+1} Δt`. -/
@[expose] def isphPosUpdate (dt : ℝ) (rN vNext : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rN + dt • vNext

/-- Exact divergence-free projection property: if `pNext` is $C^2$ and solves the pressure Poisson
equation `∇² pNext = (ρ / Δt) ∇ · vStar` everywhere with `ρ ≠ 0` and `dt ≠ 0`, then
`∇ · (isphCorrector ...) = 0`. -/
theorem physDiv_isphCorrector_eq_zero {dt ρ : ℝ} (hdt : dt ≠ 0) (hρ : ρ ≠ 0)
    {vStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {pNext : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hv : ContDiff ℝ 2 vStar) (hp : ContDiff ℝ 2 pNext)
    (hppe : ∀ r, ∑ I : Fin 3, TauCeti.coordinateDeriv [I, I] pNext r = (ρ / dt) * physDiv vStar r)
    (r : EuclideanSpace ℝ (Fin 3)) :
    physDiv (fun q ↦ isphCorrector dt ρ (vStar q) pNext q) r = 0 := by
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hv_d : Differentiable ℝ vStar := hv.differentiable (by decide)
  have hpI_d : ∀ I : Fin 3, Differentiable ℝ (TauCeti.coordinateDeriv [I] pNext) := fun I ↦
    (hp.coordinateDeriv_of_le [I] hle).differentiable one_ne_zero
  rw [physDiv_def]
  have hterm : ∀ I : Fin 3,
      TauCeti.coordinateDeriv [I] (fun q ↦ isphCorrector dt ρ (vStar q) pNext q I) r =
        TauCeti.coordinateDeriv [I] (fun q ↦ vStar q I) r -
          (dt / ρ) * TauCeti.coordinateDeriv [I, I] pNext r := by
    intro I
    have hvI : DifferentiableAt ℝ (fun q ↦ vStar q I) r :=
      ((coordCLM I).differentiableAt.comp r (hv_d r))
    have hgradI : DifferentiableAt ℝ (fun q ↦ (dt / ρ) * TauCeti.coordinateDeriv [I] pNext q) r :=
      (hpI_d I r).const_mul (dt / ρ)
    have hfun : (fun q ↦ isphCorrector dt ρ (vStar q) pNext q I) =
        fun q ↦ vStar q I - (dt / ρ) * TauCeti.coordinateDeriv [I] pNext q := by
      ext q
      simp [isphCorrector, div_eq_mul_inv]
      ring
    rw [hfun]
    have hsub : HasFDerivAt (fun q ↦ vStar q I - (dt / ρ) * TauCeti.coordinateDeriv [I] pNext q)
        (fderiv ℝ (fun q ↦ vStar q I) r -
          fderiv ℝ (fun q ↦ (dt / ρ) * TauCeti.coordinateDeriv [I] pNext q) r) r :=
      hvI.hasFDerivAt.fun_sub hgradI.hasFDerivAt
    have happ : ([I, I] : List (Fin 3)) = [I] ++ [I] := by rfl
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hsub.fderiv,
      sub_apply, fderiv_const_mul (hpI_d I r), smul_apply, smul_eq_mul, happ,
      TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hppe r, ← physDiv_def]
  field_simp [hρ, hdt]
  ring

/-- Monaghan's symmetric summation pressure gradient model:
`⟨∇p⟩_i^+ = ρ_i ∑_{j ∈ S_i} m_j (p_j / ρ_j² + p_i / ρ_i²) ∇w_{ij}`. -/
@[expose] def sphPressureGradSum {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (m ρ p : ι → ℝ) (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    EuclideanSpace ℝ (Fin d) :=
  ρ i • ∑ j ∈ S_i, (m j * (p j / ρ j ^ 2 + p i / ρ i ^ 2)) • wGrad i j

/-- Pairwise momentum-conserving antisymmetry of `(m_i / ρ_i) • sphPressureGradSum`: when
`ρ i ≠ 0` and `wGrad j i = -wGrad i j`, the pair contributions between `i` and `j` cancel. -/
theorem sphPressureGradSum_pair_antisymm {ι : Type*} {d : ℕ}
    (m ρ p : ι → ℝ) (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) {i j : ι}
    (hρi : ρ i ≠ 0) (hρj : ρ j ≠ 0) (hw : wGrad j i = -wGrad i j) :
    (m i / ρ i) • (ρ i • ((m j * (p j / ρ j ^ 2 + p i / ρ i ^ 2)) • wGrad i j)) +
      (m j / ρ j) • (ρ j • ((m i * (p i / ρ i ^ 2 + p j / ρ j ^ 2)) • wGrad j i)) = 0 := by
  rw [hw, smul_neg, smul_neg, smul_neg, smul_smul, smul_smul, smul_smul, smul_smul,
    div_mul_cancel₀ _ hρi, div_mul_cancel₀ _ hρj]
  have hcoeff : m i * (m j * (p j / ρ j ^ 2 + p i / ρ i ^ 2)) =
      m j * (m i * (p i / ρ i ^ 2 + p j / ρ j ^ 2)) := by ring
  rw [hcoeff, add_neg_cancel]

/-- Exact total discrete linear momentum conservation of Monaghan's summation pressure gradient:
summed over a closed particle system `S` with antisymmetric kernel gradients
`wGrad j i = -wGrad i j`, `∑ i ∈ S, (m i / ρ i) • sphPressureGradSum S m ρ p wGrad i = 0`. -/
theorem sum_sphPressureGradSum_eq_zero {ι : Type*} {d : ℕ}
    (S : Finset ι) (m ρ p : ι → ℝ) (wGrad : ι → ι → EuclideanSpace ℝ (Fin d))
    (hρ : ∀ i ∈ S, ρ i ≠ 0) (hw : ∀ i ∈ S, ∀ j ∈ S, wGrad j i = -wGrad i j) :
    ∑ i ∈ S, (m i / ρ i) • sphPressureGradSum S m ρ p wGrad i = 0 := by
  simp only [sphPressureGradSum, Finset.smul_sum]
  let term : ι → ι → EuclideanSpace ℝ (Fin d) := fun i j ↦
    (m i / ρ i) • (ρ i • ((m j * (p j / ρ j ^ 2 + p i / ρ i ^ 2)) • wGrad i j))
  change ∑ i ∈ S, ∑ j ∈ S, term i j = 0
  have hswap : ∑ i ∈ S, ∑ j ∈ S, term i j = ∑ j ∈ S, ∑ i ∈ S, term i j :=
    Finset.sum_comm
  have hdouble : (∑ i ∈ S, ∑ j ∈ S, term i j) + (∑ i ∈ S, ∑ j ∈ S, term i j) = 0 := by
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    exact sphPressureGradSum_pair_antisymm m ρ p wGrad (hρ i hi) (hρ j hj) (hw i hi j hj)
  rw [← two_smul ℝ] at hdouble
  exact (smul_eq_zero.mp hdouble).resolve_left (by norm_num)

/-- Covariant VCT velocity gradient matrix `J(r) * (∇̂ ⊗ v̂)(r̂)` at physical position `r`. -/
@[expose] def vctVelGradMatrix (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  vctJacobianMatrix α β r * velGradMatrix vHat (vctMap α β r)

/-- Exact velocity gradient transformation
`velGradMatrix (vHat ∘ vctMap α β) r = vctVelGradMatrix`. -/
theorem velGradMatrix_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (hv : DifferentiableAt ℝ vHat (vctMap α β r)) :
    velGradMatrix (vHat ∘ vctMap α β) r = vctVelGradMatrix α β vHat r := by
  ext I K
  have hvK : DifferentiableAt ℝ (fun q ↦ vHat q K) (vctMap α β r) :=
    (coordCLM K).differentiableAt.comp (vctMap α β r) hv
  rw [velGradMatrix_apply]
  change TauCeti.coordinateDeriv [I] ((fun q ↦ vHat q K) ∘ vctMap α β) r = _
  rw [coordinateDeriv_comp_vctMap hα hβ hvK I, vctVelGradMatrix, Matrix.mul_apply]
  rfl

/-- VCT-transformed viscous diffusion operator in projected coordinates: `ν̂(r̂) (c_trans · D̂
v̂) + (J ∇̂⊗v̂ + (J ∇̂⊗v̂)ᵀ) (J ∇̂ ν̂)`. -/
@[expose] def vctVariableViscosityDiffusion (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (νHat : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let rHat := vctMap α β r
  let J := vctJacobianMatrix α β r
  let G := vctVelGradMatrix α β vHat r
  νHat rHat • WithLp.toLp 2 (fun K ↦
    inner ℝ (vctLapCoeffVec α β r) (projDerivVec (fun q ↦ vHat q K) rHat)) +
    matMulEuclid (G + G.transpose) (matMulEuclid J (gradient νHat rHat))

/-- VCT-transformed ISPH predictor step. -/
@[expose] def vctIsphPredictor (dt : ℝ) (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHatN : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (νHatN : EuclideanSpace ℝ (Fin 3) → ℝ)
    (g r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vHatN (vctMap α β r) + dt • (vctVariableViscosityDiffusion α β vHatN νHatN r + g)

/-- VCT-transformed ISPH corrector step (Eq. (38), `main.tex` line 552). -/
@[expose] def vctIsphCorrector (dt ρ : ℝ) (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vStar : EuclideanSpace ℝ (Fin 3))
    (pHatNext : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vStar - dt • ((1 / ρ) • matMulEuclid (vctJacobianMatrix α β r)
    (gradient pHatNext (vctMap α β r)))

/-- VCT-transformed pressure Poisson equation left-hand side `c_trans · D̂ p̂^{N+1}`. -/
@[expose] def vctIsphPpeLhs (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (pHatNext : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (vctLapCoeffVec α β r) (projDerivVec pHatNext (vctMap α β r))

/-- VCT-transformed stabilized pressure Poisson equation right-hand side. -/
@[expose] def vctIsphPpeRhs (ρ dt γ rhoHatN : ℝ) (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHatStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / dt) * vctDiv α β vHatStar r + γ * ((ρ - rhoHatN) / dt ^ 2)

/-- Exact equivalence of the VCT-transformed ISPH predictor with the physical-space ISPH predictor
under `v^N = v̂^N ∘ vctMap α β` and `ν^N = ν̂^N ∘ vctMap α β`. -/
theorem vctIsphPredictor_eq_isphPredictor (dt : ℝ) {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {vHatN : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {νHatN : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β)
    (hv : ContDiff ℝ 2 vHatN) (hν : ContDiff ℝ 1 νHatN)
    (g r : EuclideanSpace ℝ (Fin 3)) :
    vctIsphPredictor dt α β vHatN νHatN g r =
      isphPredictor dt (vHatN ∘ vctMap α β) (νHatN ∘ vctMap α β) g r := by
  have hα_d : Differentiable ℝ α := hα.differentiable (by decide)
  have hβ_d : Differentiable ℝ β := hβ.differentiable (by decide)
  have hv_d : Differentiable ℝ vHatN := hv.differentiable (by decide)
  have hν_d : Differentiable ℝ νHatN := hν.differentiable one_ne_zero
  simp only [vctIsphPredictor, isphPredictor, Function.comp_apply]
  congr 2
  simp only [vctVariableViscosityDiffusion, variableViscosityDiffusion, Function.comp_apply]
  rw [velGradMatrix_comp_vctMap (hα_d _) (hβ_d _) (hv_d _),
    gradient_comp_vctMap (hα_d _) (hβ_d _) (hν_d _)]
  ext K
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, physVecLaplacian_apply]
  congr 2
  congr 1
  have hvK : ContDiff ℝ 2 (fun q ↦ vHatN q K) := (coordCLM K).contDiff.comp hv
  exact (laplacian_comp_vctMap hα hβ hvK r).symm

/-- Exact equivalence of the VCT-transformed ISPH corrector with the physical-space ISPH corrector
under `p^{N+1} = p̂^{N+1} ∘ vctMap α β`. -/
theorem vctIsphCorrector_eq_isphCorrector (dt ρ : ℝ) {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pHatNext : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (hp : DifferentiableAt ℝ pHatNext (vctMap α β r))
    (vStar : EuclideanSpace ℝ (Fin 3)) :
    vctIsphCorrector dt ρ α β vStar pHatNext r =
      isphCorrector dt ρ vStar (pHatNext ∘ vctMap α β) r := by
  simp only [vctIsphCorrector, isphCorrector]
  rw [gradient_comp_vctMap hα hβ hp]

/-- Exact equivalence of the VCT-transformed pressure Poisson equation with the physical-space
stabilized ISPH pressure Poisson equation under `p^{N+1} = p̂^{N+1} ∘ vctMap α β` and
`v^* = v̂^* ∘ vctMap α β`. -/
theorem vctIsphPpe_eq_isphPpe (ρ dt γ rhoHatN : ℝ) {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {pHatNext : EuclideanSpace ℝ (Fin 3) → ℝ}
    {vHatStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (hp : ContDiff ℝ 2 pHatNext)
    {r : EuclideanSpace ℝ (Fin 3)}
    (hv : DifferentiableAt ℝ vHatStar (vctMap α β r)) :
    vctIsphPpeLhs α β pHatNext r = vctIsphPpeRhs ρ dt γ rhoHatN α β vHatStar r ↔
      ∑ I : Fin 3, TauCeti.coordinateDeriv [I, I] (pHatNext ∘ vctMap α β) r =
        (ρ / dt) * physDiv (vHatStar ∘ vctMap α β) r + γ * ((ρ - rhoHatN) / dt ^ 2) := by
  have hα_d : DifferentiableAt ℝ α (horizProj r) := (hα.differentiable (by decide)) (horizProj r)
  have hβ_d : DifferentiableAt ℝ β (horizProj r) := (hβ.differentiable (by decide)) (horizProj r)
  have hdiv : physDiv (vHatStar ∘ vctMap α β) r = vctDiv α β vHatStar r :=
    physDiv_comp_vctMap hα_d hβ_d hv
  rw [vctIsphPpeLhs, vctIsphPpeRhs, ← laplacian_comp_vctMap hα hβ hp r, hdiv]

/-! ### Section 3.4: Smagorinsky Eddy Viscosity and Wall Damping Function -/

/-- Frobenius double contraction `S : S = ∑_{I, K} S_{I, K}²` of the strain-rate tensor. -/
@[expose] def strainRateContraction (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ I : Fin 3, ∑ K : Fin 3, S I K ^ 2

theorem strainRateContraction_nonneg (S : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ strainRateContraction S := by
  unfold strainRateContraction
  positivity

/-- Van Driest-type SPH wall damping function
`f_s = 1 - exp(-(10 * d_0 / d_s) * (d_wall / r_e))` (Section 3.4, Eq. 576). -/
@[expose] def wallDampingFunction (d_0 d_s d_wall r_e : ℝ) : ℝ :=
  1 - Real.exp (-(10 * d_0 / d_s) * (d_wall / r_e))

@[simp]
theorem wallDampingFunction_zero_wall (d_0 d_s r_e : ℝ) :
    wallDampingFunction d_0 d_s 0 r_e = 0 := by
  simp [wallDampingFunction]

theorem wallDampingFunction_nonneg {d_0 d_s d_wall r_e : ℝ}
    (hd0 : 0 ≤ d_0) (hds : 0 ≤ d_s) (hdw : 0 ≤ d_wall) (hre : 0 ≤ r_e) :
    0 ≤ wallDampingFunction d_0 d_s d_wall r_e := by
  unfold wallDampingFunction
  have hexp_arg : -(10 * d_0 / d_s) * (d_wall / r_e) ≤ 0 := by
    have h1 : 0 ≤ 10 * d_0 / d_s := by positivity
    have h2 : 0 ≤ d_wall / r_e := by positivity
    nlinarith
  linarith [Real.exp_le_one_iff.mpr hexp_arg]

theorem wallDampingFunction_lt_one (d_0 d_s d_wall r_e : ℝ) :
    wallDampingFunction d_0 d_s d_wall r_e < 1 := by
  unfold wallDampingFunction
  linarith [Real.exp_pos (-(10 * d_0 / d_s) * (d_wall / r_e))]

/-- Smagorinsky subgrid-scale eddy viscosity `ν_E = (C_s * f_s * Δ)² * √(2 (S : S))`
(Section 3.4, Eq. 570). -/
@[expose] def smagorinskyEddyViscosity (C_s f_s Δ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (C_s * f_s * Δ) ^ 2 * Real.sqrt (2 * strainRateContraction S)

@[simp]
theorem smagorinskyEddyViscosity_zero_damping (C_s Δ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    smagorinskyEddyViscosity C_s 0 Δ S = 0 := by
  simp [smagorinskyEddyViscosity]

theorem smagorinskyEddyViscosity_nonneg (C_s f_s Δ : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ smagorinskyEddyViscosity C_s f_s Δ S := by
  unfold smagorinskyEddyViscosity
  have h1 : 0 ≤ (C_s * f_s * Δ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.sqrt (2 * strainRateContraction S) := Real.sqrt_nonneg _
  exact mul_nonneg h1 h2

/-! ### Section 3.5: Wall Boundary Conditions, VCT Normal Rotation, and Pressure Neumann BC -/

/-- Free-slip wall velocity reflection `(I - 2 n ⊗ n) v_wall = v_wall - (2 ⟨n, v_wall⟩) n`
(Section 3.5, Eq. 592). -/
@[expose] def freeSlipWallVelocity (n v_wall : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  v_wall - (2 * inner ℝ n v_wall) • n

/-- Normal component reversal under `freeSlipWallVelocity` when `‖n‖ = 1`:
`⟨n, freeSlipWallVelocity n v_wall⟩ = -⟨n, v_wall⟩`. -/
theorem inner_freeSlipWallVelocity {n v_wall : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    inner ℝ n (freeSlipWallVelocity n v_wall) = -inner ℝ n v_wall := by
  rw [freeSlipWallVelocity, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

/-- Involution property of `freeSlipWallVelocity` when `‖n‖ = 1`. -/
theorem freeSlipWallVelocity_involutive {n v_wall : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    freeSlipWallVelocity n (freeSlipWallVelocity n v_wall) = v_wall := by
  rw [freeSlipWallVelocity, inner_freeSlipWallVelocity hn, freeSlipWallVelocity]
  ext i
  simp

/-- Euclidean norm preservation under `freeSlipWallVelocity` when `‖n‖ = 1`. -/
theorem norm_freeSlipWallVelocity {n v_wall : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ‖freeSlipWallVelocity n v_wall‖ = ‖v_wall‖ := by
  have hsq : ‖freeSlipWallVelocity n v_wall‖ ^ 2 = ‖v_wall‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, freeSlipWallVelocity,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq n, hn,
      real_inner_comm v_wall n]
    simp only [conj_trivial]
    ring
  nlinarith [norm_nonneg (freeSlipWallVelocity n v_wall), norm_nonneg v_wall]

/-- Elementary $x$-axis rotation matrix `R_x(θ_y)` (Section 3.5, Eq. 600). -/
@[expose] def rotX (θ_y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => Real.cos θ_y
    | 1, 2 => -Real.sin θ_y
    | 2, 0 => 0
    | 2, 1 => Real.sin θ_y
    | 2, 2 => Real.cos θ_y

/-- Elementary $y$-axis rotation matrix `R_y(θ_x)` (Section 3.5, Eq. 606). -/
@[expose] def rotY (θ_x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ_x
    | 0, 1 => 0
    | 0, 2 => Real.sin θ_x
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => -Real.sin θ_x
    | 2, 1 => 0
    | 2, 2 => Real.cos θ_x

/-- Orthogonality `R_x(θ) * R_x(θ)ᵀ = 1`. -/
theorem rotX_mul_transpose (θ : ℝ) : rotX θ * (rotX θ).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rotX] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Unit determinant `det(R_x(θ)) = 1`. -/
@[simp]
theorem det_rotX (θ : ℝ) : (rotX θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotX, Matrix.of_apply, mul_zero, add_zero, sub_zero, zero_mul, one_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Orthogonality `R_y(θ) * R_y(θ)ᵀ = 1`. -/
theorem rotY_mul_transpose (θ : ℝ) : rotY θ * (rotY θ).transpose = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rotY] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Unit determinant `det(R_y(θ)) = 1`. -/
@[simp]
theorem det_rotY (θ : ℝ) : (rotY θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotY, Matrix.of_apply, mul_zero, add_zero, sub_zero, zero_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Paper's VCT rotated normal vector `n = R_x(arctan(∂_y h)) R_y(arctan(∂_x h)) nHat`
(Section 3.5, Eq. 597). -/
@[expose] def vctWallNormal (hx hy : ℝ) (nHat : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  matMulEuclid (rotX (Real.arctan hy) * rotY (Real.arctan hx)) nHat

/-- Exact outward (downward) unit normal `(hx, hy, -1) / √(1 + hx² + hy²)` to the bottom surface
`z = h(x, y)` with slopes `hx = ∂_x h` and `hy = ∂_y h`. -/
@[expose] def bottomOutwardNormal (hx hy : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (1 + hx ^ 2 + hy ^ 2)) • WithLp.toLp 2 ![hx, hy, -1]

theorem norm_bottomOutwardNormal (hx hy : ℝ) : ‖bottomOutwardNormal hx hy‖ = 1 := by
  have hpos : 0 < 1 + hx ^ 2 + hy ^ 2 := by positivity
  rw [bottomOutwardNormal, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.norm_eq_abs, sq_abs]
  change 1 / Real.sqrt (1 + hx ^ 2 + hy ^ 2) * Real.sqrt (hx ^ 2 + hy ^ 2 + (-1 : ℝ) ^ 2) = 1
  have hsum : hx ^ 2 + hy ^ 2 + (-1 : ℝ) ^ 2 = 1 + hx ^ 2 + hy ^ 2 := by ring
  rw [hsum, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

/-- Exact action of `vctWallNormal hx hy` on the projected bottom outward normal `(0, 0, -1)ᵀ`,
showing the negative $x$-slope sign (`-sin(arctan hx)`) noted in `README.md#formalization-notes`. -/
theorem vctWallNormal_downward_apply (hx hy : ℝ) :
    vctWallNormal hx hy (WithLp.toLp 2 ![0, 0, -1]) =
      WithLp.toLp 2 ![
        -Real.sin (Real.arctan hx),
        Real.sin (Real.arctan hy) * Real.cos (Real.arctan hx),
        -(Real.cos (Real.arctan hy) * Real.cos (Real.arctan hx))
      ] := by
  ext i
  rw [vctWallNormal, matMulEuclid_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> dsimp [rotX, rotY] <;> ring

/-- Concrete counterexample on a 2D ramp `h(x, y) = x` (`hx = 1, hy = 0`): `vctWallNormal` yields
`(-1/√2, 0, -1/√2)`, whereas the true outward unit normal to `z = x` is `(1/√2, 0, -1/√2)`. -/
theorem vctWallNormal_x_slope_discrepancy :
    vctWallNormal 1 0 (WithLp.toLp 2 ![0, 0, -1]) 0 = -(1 / Real.sqrt 2) ∧
      bottomOutwardNormal 1 0 0 = 1 / Real.sqrt 2 := by
  constructor
  · rw [vctWallNormal_downward_apply]
    simp only [Matrix.cons_val_zero, Real.arctan_one, Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    linarith
  · simp only [bottomOutwardNormal, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    norm_num

/-- Wall particle pressure Neumann boundary extrapolation (Eq. (56), `main.tex` line 620):
`p_j^{N+1} = p_i^{N+1} + ρ r_{ij} · (ν ∇²v^N + (∇⊗v^N + (∇⊗v^N)ᵀ)∇ν^N + g)`. -/
@[expose] def wallPressureNeumann (p_i ρ : ℝ)
    (r_ij diff_i g : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  p_i + ρ * inner ℝ r_ij (diff_i + g)

/-! ### Section 4: Analytical Hydrostatic Equilibrium and V&V Benchmark Profiles -/

/-- Exact hydrostatic pressure distribution `p(z) = ρ g (z_FS - z)` (Section 4.1, 4.2, 4.4.1). -/
@[expose] def hydrostaticPressure (ρ g z_FS : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ * g * (z_FS - r 2)

@[simp]
theorem hydrostaticPressure_at_surface (ρ g z_FS : ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (hz : r 2 = z_FS) :
    hydrostaticPressure ρ g z_FS r = 0 := by
  simp [hydrostaticPressure, hz]

/-- Exact Euclidean gradient of `hydrostaticPressure ρ g z_FS` equals `(0, 0, -ρ g)ᵀ`. -/
theorem gradient_hydrostaticPressure (ρ g z_FS : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gradient (hydrostaticPressure ρ g z_FS) r = WithLp.toLp 2 ![0, 0, -(ρ * g)] := by
  have hfderiv : HasFDerivAt (hydrostaticPressure ρ g z_FS) (-((ρ * g) • coordCLM 2)) r := by
    have h := (hasFDerivAt_const (ρ * g * z_FS) r).fun_sub
      (((coordCLM 2).hasFDerivAt (x := r)).const_smul (ρ * g))
    have heq : (fun i : EuclideanSpace ℝ (Fin 3) ↦ ρ * g * z_FS - ((ρ * g) • coordCLM 2) i) =
        hydrostaticPressure ρ g z_FS := by
      ext q
      simp [hydrostaticPressure]
      ring
    rw [← heq]
    exact h.congr_fderiv (by ext v; simp)
  ext I
  rw [gradient_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfderiv.fderiv]
  fin_cases I <;> simp

/-- Exact hydrostatic balance: for zero velocity `v = 0`, uniform density `ρ ≠ 0`, and downward
gravity `g_vec = (0, 0, -g)ᵀ`, `hydrostaticPressure ρ g z_FS` solves the stationary incompressible
Navier–Stokes momentum equation (`nsMomentumRhs = 0`) and satisfies `wallPressureNeumann`
identically. -/
theorem hydrostaticPressure_exact_equilibrium {ρ : ℝ} (hρ : ρ ≠ 0) (g z_FS : ℝ)
    (ν_K ν_E : EuclideanSpace ℝ (Fin 3) → ℝ) (r_i r_j : EuclideanSpace ℝ (Fin 3)) :
    nsMomentumRhs ρ (fun _ ↦ 0) (hydrostaticPressure ρ g z_FS) ν_K ν_E
        (WithLp.toLp 2 ![0, 0, -g]) r_i = 0 ∧
      wallPressureNeumann (hydrostaticPressure ρ g z_FS r_i) ρ (r_j - r_i) 0
        (WithLp.toLp 2 ![0, 0, -g]) = hydrostaticPressure ρ g z_FS r_j := by
  constructor
  · ext K
    rw [nsMomentumRhs, gradient_hydrostaticPressure]
    fin_cases K <;>
      simp [variableViscosityDiffusion, physVecLaplacian, TauCeti.coordinateDeriv_const,
        matMulEuclid_apply, velGradMatrix]
    field_simp [hρ]
    ring
  · simp only [wallPressureNeumann, PiLp.inner_apply, Fin.sum_univ_three, zero_add,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      RCLike.inner_apply, conj_trivial, zero_mul, add_zero, zero_add, hydrostaticPressure]
    change ρ * g * (z_FS - r_i 2) + ρ * (-g * (r_j 2 - r_i 2)) = ρ * g * (z_FS - r_j 2)
    ring

/-- 2D cosine bottom topography `h(x) = R_cos * cos(2π x / 50)` (Section 4.2, Eq. 784). -/
@[expose] def cosineBottom2D (R_cos x : ℝ) : ℝ :=
  R_cos * Real.cos (2 * Real.pi * x / 50)

/-- 3D sloped cosine bottom topography `h(x, y) = 0.1 x + 2 cos(2π x / 20)`
(Section 4.4.3, Eq. 1197). -/
@[expose] def slopedCosineBottom3D (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 10 : ℝ) * p 0 + 2 * Real.cos (2 * Real.pi * p 0 / 20)

/-- Discrete relative $L^2$ error `√(∑ (p_num - p_exact)² / ∑ p_exact²)`
(Section 4.1, 4.2, 4.4.1). -/
@[expose] def relativeL2Error {ι : Type*} (S : Finset ι) (pNum pExact : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ S, (pNum i - pExact i) ^ 2) / (∑ i ∈ S, pExact i ^ 2))

@[simp]
theorem relativeL2Error_self {ι : Type*} (S : Finset ι) (pExact : ι → ℝ) :
    relativeL2Error S pExact pExact = 0 := by
  simp [relativeL2Error]

theorem relativeL2Error_nonneg {ι : Type*} (S : Finset ι) (pNum pExact : ι → ℝ) :
    0 ≤ relativeL2Error S pNum pExact :=
  Real.sqrt_nonneg _

end Papers.arxiv_2607_28872
