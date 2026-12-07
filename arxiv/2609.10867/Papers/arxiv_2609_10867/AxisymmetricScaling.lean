module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Axisymmetric Hou–Luo Variables, Elliptic Regularity, and Euler Scaling Symmetry

Three-dimensional axisymmetric Hou–Luo velocity-vorticity-streamfunction calculus, the
axis-regular elliptic operator $\mathcal{E} = \partial_r^2 + \frac{3}{r}\partial_r + \partial_z^2$,
the convection-varied axisymmetric Euler equations, and two-parameter $(\eta, \alpha)$ scaling
symmetries from `arXiv:2609.10867v2`.

## Main declarations

* `closedMeridionalHalfPlane`, `closure_meridionalHalfPlane`, `meridianVelR`, `meridianVelZ`
* `vecCurl_axisymmetricVecField`, `vecCurl_azimuthalVectorPotential`, `axialVorticityFromSwirl`,
  `houLuoVelocity3D`, `houLuoVelocity3D_eq_axisymmetricVecField`,
  `vecCurl_houLuoVelocity3D_two_of_ne_zero`, `vecCurl_houLuoVelocity3D_axis_two`
* `axisymEllipticOffAxis`, `axisymElliptic`, `vecCurl_houLuoVelocity3D_phi_div_cylRadius`,
  `tendsto_axisymEllipticOffAxis_zero`, `IsConvectionVariedAxisymEulerAt`, `IsAxisymEulerAt`,
  `isConvectionVariedAxisymEulerAt_parabolicShear`
* `IsEuler3DSolution`, `rescaleEulerVel`, `rescaleEulerPress`,
  `isClassicalNavierStokesOn_zero_iff_isEuler3DSolution`, `isEuler3DSolution_rescaleEuler`,
  `vecCurl_rescaleEulerVel`, `spatialVelGrad_rescaleEulerVel`
* `rescaleReducedSwirl`, `rescaleReducedVorticity`, `rescaleReducedStream`,
  `reducedSwirl_rescaleEulerVel`, `reducedVorticity_rescaleEulerVel`,
  `partialRho_rescaleReducedSwirl`, `partialZ_rescaleReducedSwirl`,
  `rescaleEulerVel_houLuoVelocity3D`, `isEuler3DSolution_couetteSpacetimeVel`,
  `exists_smooth_isEuler3DSolution_vecCurl_ne_zero`, `not_isEuler3DSolution_radial`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` Section 1.1;
  `main_supplemental.tex` Sections 1.1, 3.2.2, 5.1, 10, and 14).
* `\label{sec: The 3D Axisymmetric Equations}`, `\eqref{eq:vector_potential}`,
  `\eqref{eq:scaled_vars}`, `\eqref{eq:stream}`, `\eqref{eq:rescaled_stream_relations}`,
  `\eqref{eq:reconstruction-vorticity-axis-formula-appx}` — `closedMeridionalHalfPlane`,
  `meridianVelR`, `meridianVelZ`, `vecCurl_axisymmetricVecField`,
  `vecCurl_azimuthalVectorPotential`, `axialVorticityFromSwirl`, `houLuoVelocity3D`,
  `vecCurl_houLuoVelocity3D_two_of_ne_zero`, `vecCurl_houLuoVelocity3D_axis_two`.
* `\eqref{eq:Euler1}`–`\eqref{eq:Euler3}`, `\eqref{eq:transformed_1}`–`\eqref{eq:transformed_3}`,
  and Section 1.1 axis continuation — `axisymEllipticOffAxis`, `axisymElliptic`,
  `vecCurl_houLuoVelocity3D_phi_div_cylRadius`, `partialRho_zero_of_even`,
  `tendsto_three_div_mul_partialRho_zero`, `tendsto_axisymEllipticOffAxis_zero`,
  `IsConvectionVariedAxisymEulerAt`, `IsAxisymEulerAt`.
* `\label{appx: linear stability variables}`, `\eqref{eq:euler}`–`\eqref{eq:gradu-scaling}`,
  `\eqref{eq:euler-main-scaling}` — `IsEuler3DSolution`, `rescaleEulerVel`, `rescaleEulerPress`,
  `timeDerivSpacetime_rescaleEulerVel`, `fderiv_rescaleEulerVel`,
  `spatialConvection_rescaleEulerVel`, `gradient_rescaleEulerPress`, `spatialDiv_rescaleEulerVel`,
  `isEuler3DSolution_rescaleEuler`, `vecCurl_rescaleEulerVel`, `spatialVelGrad_rescaleEulerVel`,
  `rescaleReducedSwirl`, `rescaleReducedVorticity`, `rescaleReducedStream`,
  `reducedSwirl_rescaleEulerVel`, `reducedVorticity_rescaleEulerVel`,
  `partialRho_rescaleReducedSwirl`, `partialZ_rescaleReducedSwirl`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867
open Asymptotics EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Metric Set
open TauCeti.PDE
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

/-! ### 1. Closed meridional half-plane, Hou–Luo meridian velocities, and 3D cylindrical curl -/

/-- Closed meridional half-plane $\{(\rho, z) \in \mathbb{R}^2 \mid 0 \le \rho\}$. -/
def closedMeridionalHalfPlane : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1}
theorem closedMeridionalHalfPlane_def : closedMeridionalHalfPlane = {q : ℝ × ℝ | 0 ≤ q.1} := rfl
@[simp, grind =] theorem mem_closedMeridionalHalfPlane_iff (q : ℝ × ℝ) :
    q ∈ closedMeridionalHalfPlane ↔ 0 ≤ q.1 := Iff.rfl
/-- Inclusion of `meridionalHalfPlane` $\{0 < \rho\}$ in `closedMeridionalHalfPlane`. -/
theorem meridionalHalfPlane_subset_closedMeridionalHalfPlane :
    meridionalHalfPlane ⊆ closedMeridionalHalfPlane := fun _ hq ↦
  ((mem_meridionalHalfPlane_iff _).mp hq).le
/-- Topological closedness of `closedMeridionalHalfPlane`. -/
theorem isClosed_closedMeridionalHalfPlane : IsClosed closedMeridionalHalfPlane :=
  isClosed_le continuous_const continuous_fst
/-- The topological closure of `meridionalHalfPlane` is `closedMeridionalHalfPlane`. -/
theorem closure_meridionalHalfPlane : closure meridionalHalfPlane = closedMeridionalHalfPlane := by
  refine Subset.antisymm (closure_minimal meridionalHalfPlane_subset_closedMeridionalHalfPlane
    isClosed_closedMeridionalHalfPlane) fun q hq ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hq1 : 0 ≤ q.1 := (mem_closedMeridionalHalfPlane_iff q).mp hq
  refine ⟨(q.1 + ε / 2, q.2), (mem_meridionalHalfPlane_iff _).mpr (by linarith), ?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, show q.1 - (q.1 + ε / 2) = -(ε / 2) by ring,
    abs_neg, abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]; linarith
/-- Cylindrical coordinates `cylCoords x` always lie in `closedMeridionalHalfPlane`. -/
theorem cylCoords_mem_closedMeridionalHalfPlane (x : Vec3) :
    cylCoords x ∈ closedMeridionalHalfPlane :=
  (mem_closedMeridionalHalfPlane_iff _).mpr (cylRadius_nonneg x)

/-- Radial meridian velocity component $u^r(r, z) = -r\,\partial_z \psi(r, z)$. -/
def meridianVelR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := -q.1 * partialZ ψ q
/-- Axial meridian velocity component $u^z(r, z) = 2\psi(r, z) + r\,\partial_r \psi(r, z)$. -/
def meridianVelZ (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := 2 * ψ q + q.1 * partialRho ψ q
theorem meridianVelR_def (ψ : ℝ × ℝ → ℝ) : meridianVelR ψ = fun q ↦ -q.1 * partialZ ψ q := rfl
theorem meridianVelZ_def (ψ : ℝ × ℝ → ℝ) :
    meridianVelZ ψ = fun q ↦ 2 * ψ q + q.1 * partialRho ψ q := rfl
@[simp, grind =] theorem meridianVelR_apply (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelR ψ q = -q.1 * partialZ ψ q := rfl
@[simp, grind =] theorem meridianVelZ_apply (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelZ ψ q = 2 * ψ q + q.1 * partialRho ψ q := rfl
/-- Evaluation of `meridianVelR` on the symmetry axis $r = 0$: $u^r(0, z) = 0$. -/
theorem meridianVelR_zero_left (ψ : ℝ × ℝ → ℝ) (z : ℝ) : meridianVelR ψ (0, z) = 0 := by simp
/-- Evaluation of `meridianVelZ` on the symmetry axis $r = 0$: $u^z(0, z) = 2\psi(0, z)$. -/
theorem meridianVelZ_zero_left (ψ : ℝ × ℝ → ℝ) (z : ℝ) :
    meridianVelZ ψ (0, z) = 2 * ψ (0, z) := by simp
/-- Scalar multiplication linearity of `meridianVelR`. -/
theorem meridianVelR_smul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelR (c • ψ) q = c * meridianVelR ψ q := by
  simp only [meridianVelR_apply, partialZ_def, Pi.smul_apply, smul_eq_mul,
    deriv_const_mul_field]; ring
/-- Scalar multiplication linearity of `meridianVelZ`. -/
theorem meridianVelZ_smul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelZ (c • ψ) q = c * meridianVelZ ψ q := by
  simp only [meridianVelZ_apply, partialRho_def, Pi.smul_apply, smul_eq_mul,
    deriv_const_mul_field]; ring
/-- Negation linearity of `meridianVelR`. -/
theorem meridianVelR_neg (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelR (-ψ) q = -meridianVelR ψ q := by
  simpa [neg_one_smul] using meridianVelR_smul (-1) ψ q
/-- Negation linearity of `meridianVelZ`. -/
theorem meridianVelZ_neg (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    meridianVelZ (-ψ) q = -meridianVelZ ψ q := by
  simpa [neg_one_smul] using meridianVelZ_smul (-1) ψ q
/-- Additivity of `meridianVelR` for differentiable streamfunctions. -/
theorem meridianVelR_add {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ q) (hψ₂ : DifferentiableAt ℝ ψ₂ q) :
    meridianVelR (ψ₁ + ψ₂) q = meridianVelR ψ₁ q + meridianVelR ψ₂ q := by
  rw [meridianVelR_apply, partialZ_add hψ₁ hψ₂, meridianVelR_apply, meridianVelR_apply]; ring
/-- Additivity of `meridianVelZ` for differentiable streamfunctions. -/
theorem meridianVelZ_add {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ q) (hψ₂ : DifferentiableAt ℝ ψ₂ q) :
    meridianVelZ (ψ₁ + ψ₂) q = meridianVelZ ψ₁ q + meridianVelZ ψ₂ q := by
  rw [meridianVelZ_apply, partialRho_add hψ₁ hψ₂, Pi.add_apply, meridianVelZ_apply,
    meridianVelZ_apply]; ring
/-- Subtraction linearity of `meridianVelR` for differentiable streamfunctions. -/
theorem meridianVelR_sub {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ q) (hψ₂ : DifferentiableAt ℝ ψ₂ q) :
    meridianVelR (ψ₁ - ψ₂) q = meridianVelR ψ₁ q - meridianVelR ψ₂ q := by
  rw [sub_eq_add_neg, meridianVelR_add hψ₁ (show DifferentiableAt ℝ (-ψ₂) q from hψ₂.neg),
    meridianVelR_neg, sub_eq_add_neg]
/-- Subtraction linearity of `meridianVelZ` for differentiable streamfunctions. -/
theorem meridianVelZ_sub {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : DifferentiableAt ℝ ψ₁ q) (hψ₂ : DifferentiableAt ℝ ψ₂ q) :
    meridianVelZ (ψ₁ - ψ₂) q = meridianVelZ ψ₁ q - meridianVelZ ψ₂ q := by
  rw [sub_eq_add_neg, meridianVelZ_add hψ₁ (show DifferentiableAt ℝ (-ψ₂) q from hψ₂.neg),
    meridianVelZ_neg, sub_eq_add_neg]

private def vec3ProjCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
private lemma vec3ProjCLM_apply (i : Fin 3) (x : Vec3) : vec3ProjCLM i x = x i := rfl
private lemma fderiv_coord_apply_of_differentiableAt {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) (i : Fin 3) (v : Vec3) :
    fderiv ℝ (fun y ↦ w y i) x v = (fderiv ℝ w x v) i := by
  have hcomp : (fun y ↦ w y i) = vec3ProjCLM i ∘ w := rfl
  rw [hcomp, fderiv_comp x (vec3ProjCLM i).differentiableAt hw, (vec3ProjCLM i).fderiv]; rfl
private lemma inner_vec3_expand (u v : Vec3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Cylindrical 3D curl off the symmetry axis**: for an axisymmetric vector field
$u = u_r e_\rho + u_\theta e_\varphi + u_z e_z$ differentiable in meridional coordinates at an
off-axis point $x$ (`cylRadius x ≠ 0`), $\nabla \times u(x) = (-\partial_z u_\theta) e_\rho +
(\partial_z u_r - \partial_\rho u_z) e_\varphi + (\partial_\rho u_\theta + u_\theta / \rho) e_z$. -/
theorem vecCurl_axisymmetricVecField {ur uθ uz : ℝ × ℝ → ℝ} {x : Vec3} (hρ : cylRadius x ≠ 0)
    (hur : DifferentiableAt ℝ ur (cylCoords x)) (huθ : DifferentiableAt ℝ uθ (cylCoords x))
    (huz : DifferentiableAt ℝ uz (cylCoords x)) :
    vecCurl (axisymmetricVecField ur uθ uz) x =
      (-partialZ uθ (cylCoords x)) • cylBasisRho x +
      (partialZ ur (cylCoords x) - partialRho uz (cylCoords x)) • cylBasisPhi x +
      (partialRho uθ (cylCoords x) + uθ (cylCoords x) / cylRadius x) • cylBasisZ := by
  have hw := differentiableAt_axisymmetricVecField hρ hur huθ huz; have hsq := cylRadius_sq x
  have hr0 : ⟪cylBasisRho x, single 0 1⟫_ℝ = x 0 / cylRadius x := by rw [inner_vec3_expand]; simp
  have hp0 : ⟪cylBasisPhi x, single 0 1⟫_ℝ = -x 1 / cylRadius x := by rw [inner_vec3_expand]; simp
  have hz0 : ⟪cylBasisZ, single 0 1⟫_ℝ = 0 := by rw [inner_vec3_expand]; simp
  have hr1 : ⟪cylBasisRho x, single 1 1⟫_ℝ = x 1 / cylRadius x := by rw [inner_vec3_expand]; simp
  have hp1 : ⟪cylBasisPhi x, single 1 1⟫_ℝ = x 0 / cylRadius x := by rw [inner_vec3_expand]; simp
  have hz1 : ⟪cylBasisZ, single 1 1⟫_ℝ = 0 := by rw [inner_vec3_expand]; simp
  have hr2 : ⟪cylBasisRho x, single 2 1⟫_ℝ = 0 := by rw [inner_vec3_expand]; simp
  have hp2 : ⟪cylBasisPhi x, single 2 1⟫_ℝ = 0 := by rw [inner_vec3_expand]; simp
  have hz2 : ⟪cylBasisZ, single 2 1⟫_ℝ = 1 := by rw [inner_vec3_expand]; simp
  ext m; rw [vecCurl_apply, fderiv_coord_apply_of_differentiableAt hw,
    fderiv_coord_apply_of_differentiableAt hw, fderiv_axisymmetricVecField_apply hρ hur huθ huz,
    fderiv_axisymmetricVecField_apply hρ hur huθ huz]
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one,
      curlIndexPair_two, hr0, hp0, hz0, hr1, hp1, hz1, hr2, hp2, hz2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, cylBasisRho_zero, cylBasisRho_one, cylBasisRho_two,
      cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two, cylBasisZ_zero, cylBasisZ_one,
      cylBasisZ_two] <;> field_simp [hρ]
  exacts [by ring, by ring,
    by linear_combination (partialRho uθ (cylCoords x) * cylRadius x + uθ (cylCoords x)) * (-hsq)]
private lemma partialRho_fst_mul {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) :
    partialRho (fun p ↦ p.1 * f p) q = f q + q.1 * partialRho f q := by
  have hd : HasDerivAt (fun r ↦ r * f (r, q.2)) (1 * f q + q.1 * partialRho f q) q.1 :=
    (hasDerivAt_id q.1).fun_mul (hasDerivAt_partialRho_slice hf)
  rw [partialRho_def]; exact hd.deriv.trans (by ring)
private lemma partialZ_fst_mul (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialZ (fun p ↦ p.1 * f p) q = q.1 * partialZ f q := by
  simp [partialZ_def, deriv_const_mul_field]

/-- **3D vector-potential velocity recovery**: off the axis (`cylRadius x ≠ 0`), for $\psi_\bullet$
differentiable at `cylCoords x`, the curl of $(r \psi_\bullet) e_\varphi$ recovers
`meridianVelR ψ_b • e_ρ + meridianVelZ ψ_b • e_z`. -/
theorem vecCurl_azimuthalVectorPotential {ψ_b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hψ : DifferentiableAt ℝ ψ_b (cylCoords x)) :
    vecCurl (axisymmetricVecField (fun _ ↦ 0) (fun q ↦ q.1 * ψ_b q) (fun _ ↦ 0)) x =
      axisymmetricVecField (meridianVelR ψ_b) (fun _ ↦ 0) (meridianVelZ ψ_b) x := by
  have h0 : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) := differentiableAt_const 0
  have hφ : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 * ψ_b q) (cylCoords x) :=
    differentiableAt_fst.mul hψ
  rw [vecCurl_axisymmetricVecField hρ h0 hφ h0, axisymmetricVecField_def, partialZ_fst_mul,
    partialRho_fst_mul hψ]
  have hd0_z : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) = 0 := by simp [partialZ_def]
  have hd0_r : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (cylCoords x) = 0 := by simp [partialRho_def]
  rw [hd0_z, hd0_r, sub_self]
  simp only [zero_smul, add_zero, meridianVelR_apply, meridianVelZ_apply, cylCoords_apply]
  refine congrArg₂ (· + ·) (congrArg (· • cylBasisRho x) (by ring)) (congrArg (· • cylBasisZ) ?_)
  field_simp [hρ]; ring

/-- Axial vorticity $\omega^z(r, z) = 2 u_\bullet(r, z) + r\,\partial_r u_\bullet(r, z)$. -/
def axialVorticityFromSwirl (u_b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := 2 * u_b q + q.1 * partialRho u_b q
theorem axialVorticityFromSwirl_def (u_b : ℝ × ℝ → ℝ) :
    axialVorticityFromSwirl u_b = fun q ↦ 2 * u_b q + q.1 * partialRho u_b q := rfl
@[simp, grind =] theorem axialVorticityFromSwirl_apply (u_b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axialVorticityFromSwirl u_b q = 2 * u_b q + q.1 * partialRho u_b q := rfl
/-- Evaluation of `axialVorticityFromSwirl` on the symmetry axis $r = 0$. -/
theorem axialVorticityFromSwirl_zero_left (u_b : ℝ × ℝ → ℝ) (z : ℝ) :
    axialVorticityFromSwirl u_b (0, z) = 2 * u_b (0, z) := by simp

/-- Singularity-free Cartesian representation of the 3D axisymmetric Hou–Luo velocity field. -/
def houLuoVelocity3D (u_b ψ_b : ℝ × ℝ → ℝ) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-x 0 * partialZ ψ_b (cylCoords x) - x 1 * u_b (cylCoords x),
    -x 1 * partialZ ψ_b (cylCoords x) + x 0 * u_b (cylCoords x), meridianVelZ ψ_b (cylCoords x)]
theorem houLuoVelocity3D_def (u_b ψ_b : ℝ × ℝ → ℝ) (x : Vec3) :
    houLuoVelocity3D u_b ψ_b x = WithLp.toLp 2
      ![-x 0 * partialZ ψ_b (cylCoords x) - x 1 * u_b (cylCoords x),
        -x 1 * partialZ ψ_b (cylCoords x) + x 0 * u_b (cylCoords x),
        meridianVelZ ψ_b (cylCoords x)] := rfl
@[simp, grind =] theorem houLuoVelocity3D_apply_zero (u_b ψ_b : ℝ × ℝ → ℝ) (x : Vec3) :
    houLuoVelocity3D u_b ψ_b x 0 = -x 0 * partialZ ψ_b (cylCoords x) - x 1 * u_b (cylCoords x) :=
  rfl
@[simp, grind =] theorem houLuoVelocity3D_apply_one (u_b ψ_b : ℝ × ℝ → ℝ) (x : Vec3) :
    houLuoVelocity3D u_b ψ_b x 1 = -x 1 * partialZ ψ_b (cylCoords x) + x 0 * u_b (cylCoords x) :=
  rfl
@[simp, grind =] theorem houLuoVelocity3D_apply_two (u_b ψ_b : ℝ × ℝ → ℝ) (x : Vec3) :
    houLuoVelocity3D u_b ψ_b x 2 = meridianVelZ ψ_b (cylCoords x) := rfl

/-- Off the symmetry axis (`cylRadius x ≠ 0`), `houLuoVelocity3D u_b ψ_b x` coincides with
`axisymmetricVecField (meridianVelR ψ_b) (fun q ↦ q.1 * u_b q) (meridianVelZ ψ_b) x`. -/
theorem houLuoVelocity3D_eq_axisymmetricVecField {u_b ψ_b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) : houLuoVelocity3D u_b ψ_b x =
      axisymmetricVecField (meridianVelR ψ_b) (fun q ↦ q.1 * u_b q) (meridianVelZ ψ_b) x := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, houLuoVelocity3D_apply_zero, axisymmetricVecField_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, meridianVelR_apply, cylCoords_apply, cylBasisRho_zero,
      cylBasisPhi_zero, cylBasisZ_zero]; field_simp [hρ]; ring
  · simp only [Fin.mk_one, houLuoVelocity3D_apply_one, axisymmetricVecField_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, meridianVelR_apply, cylCoords_apply, cylBasisRho_one,
      cylBasisPhi_one, cylBasisZ_one]; field_simp [hρ]; ring
  · simp [axisymmetricVecField_def]

private lemma continuous_cylCoords : Continuous cylCoords := by
  have hr : cylRadius = fun y : Vec3 ↦ Real.sqrt ((vec3ProjCLM 0 y) ^ 2 + (vec3ProjCLM 1 y) ^ 2) :=
    funext cylRadius_def
  have hc : cylCoords = fun y : Vec3 ↦ (cylRadius y, vec3ProjCLM 2 y) := funext cylCoords_apply
  rw [hc, hr]; fun_prop
private lemma eventuallyEq_houLuoVelocity3D_of_ne_zero {u_b ψ_b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) : houLuoVelocity3D u_b ψ_b =ᶠ[𝓝 x]
      axisymmetricVecField (meridianVelR ψ_b) (fun q ↦ q.1 * u_b q) (meridianVelZ ψ_b) :=
  ((continuous_fst.comp continuous_cylCoords).continuousAt.eventually_ne hρ).mono fun _ hy ↦
    houLuoVelocity3D_eq_axisymmetricVecField hy
private lemma vecCurl_congr_eventuallyEq {w₁ w₂ : Vec3 → Vec3} {x : Vec3}
    (h : w₁ =ᶠ[𝓝 x] w₂) : vecCurl w₁ x = vecCurl w₂ x := by
  have hc : ∀ k : Fin 3, (fun y ↦ w₁ y k) =ᶠ[𝓝 x] (fun y ↦ w₂ y k) :=
    fun k ↦ h.mono fun _ hy ↦ congrArg (fun v : Vec3 ↦ v k) hy
  ext m; rw [vecCurl_apply, vecCurl_apply, (hc _).fderiv_eq, (hc _).fderiv_eq]

/-- Off-axis axial vorticity of `houLuoVelocity3D`: for `cylRadius x ≠ 0` and differentiable
`meridianVelR ψ_b`, `u_b`, and `meridianVelZ ψ_b` at `cylCoords x`,
`(vecCurl (houLuoVelocity3D u_b ψ_b) x) 2 = axialVorticityFromSwirl u_b (cylCoords x)`. -/
theorem vecCurl_houLuoVelocity3D_two_of_ne_zero {u_b ψ_b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hur : DifferentiableAt ℝ (meridianVelR ψ_b) (cylCoords x))
    (hu : DifferentiableAt ℝ u_b (cylCoords x))
    (huz : DifferentiableAt ℝ (meridianVelZ ψ_b) (cylCoords x)) :
    (vecCurl (houLuoVelocity3D u_b ψ_b) x) 2 = axialVorticityFromSwirl u_b (cylCoords x) := by
  have huθ : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 * u_b q) (cylCoords x) :=
    differentiableAt_fst.mul hu
  rw [vecCurl_congr_eventuallyEq (eventuallyEq_houLuoVelocity3D_of_ne_zero hρ),
    vecCurl_axisymmetricVecField hρ hur huθ huz, partialRho_fst_mul hu]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cylBasisRho_two, cylBasisPhi_two,
    cylBasisZ_two, mul_zero, add_zero, zero_add, mul_one, axialVorticityFromSwirl_apply,
    cylCoords_apply]; field_simp [hρ]; ring
private lemma hasFDerivAt_coord_mul_cylCoords_axis {g : ℝ × ℝ → ℝ} {z : ℝ}
    (hg : ContinuousAt g (0, z)) {i : Fin 3} (hi : (WithLp.toLp 2 ![0, 0, z] : Vec3) i = 0) :
    HasFDerivAt (fun y : Vec3 ↦ y i * g (cylCoords y))
      (g (0, z) • vec3ProjCLM i) (WithLp.toLp 2 ![0, 0, z]) := by
  let p : Vec3 := WithLp.toLp 2 ![0, 0, z]; have hpi : p i = 0 := hi
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hp_cyl : cylCoords p = (0, z) := by rw [cylCoords_apply, cylRadius_def]; simp [p]
  have hcont_shift : ContinuousAt (fun h : Vec3 ↦ cylCoords (p + h)) 0 :=
    continuous_cylCoords.continuousAt.comp (continuous_const.add continuous_id).continuousAt
  have htend : Tendsto (fun h : Vec3 ↦ g (cylCoords (p + h)) - g (0, z)) (𝓝 0) (𝓝 0) := by
    have h0 : cylCoords (p + 0) = (0, z) := by rw [add_zero, hp_cyl]
    simpa using (hg.tendsto.comp (h0 ▸ hcont_shift.tendsto)).sub
      (tendsto_const_nhds (x := g (0, z)))
  refine isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp htend c hc] with h hh; rw [Real.dist_eq, sub_zero] at hh
  have hexpr : (p + h) i * g (cylCoords (p + h)) - p i * g (cylCoords p) -
      (g (0, z) • vec3ProjCLM i) h = h i * (g (cylCoords (p + h)) - g (0, z)) := by
    rw [PiLp.add_apply, hpi, zero_add, zero_mul, sub_zero, smul_apply, vec3ProjCLM_apply,
      smul_eq_mul]; ring
  rw [hexpr, Real.norm_eq_abs, abs_mul]
  have hle : |h i| * |g (cylCoords (p + h)) - g (0, z)| ≤ ‖h‖ * c := mul_le_mul
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i) hh.le (abs_nonneg _) (norm_nonneg h)
  linarith
/-- **Exact on-axis 3D curl identity**: at $(0, 0, z)$, if $u_\bullet$ and $\partial_z \psi_\bullet$
are continuous at $(0, z)$, then $(\nabla \times u)(0, 0, z)_2 = 2 u_\bullet(0, z)$. -/
theorem vecCurl_houLuoVelocity3D_axis_two {u_b ψ_b : ℝ × ℝ → ℝ} (z : ℝ)
    (hu : ContinuousAt u_b (0, z)) (hψ : ContinuousAt (partialZ ψ_b) (0, z)) :
    (vecCurl (houLuoVelocity3D u_b ψ_b) (WithLp.toLp 2 ![0, 0, z])) 2 = 2 * u_b (0, z) := by
  let p : Vec3 := WithLp.toLp 2 ![0, 0, z]
  have hw1 : HasFDerivAt (fun y : Vec3 ↦ houLuoVelocity3D u_b ψ_b y 1)
      (-(partialZ ψ_b (0, z) • vec3ProjCLM 1) + u_b (0, z) • vec3ProjCLM 0) p := by
    convert (hasFDerivAt_coord_mul_cylCoords_axis hψ (rfl : p 1 = 0)).neg.add
      (hasFDerivAt_coord_mul_cylCoords_axis hu (rfl : p 0 = 0)) using 1
    ext y; simp [houLuoVelocity3D_apply_one]
  have hw0 : HasFDerivAt (fun y : Vec3 ↦ houLuoVelocity3D u_b ψ_b y 0)
      (-(partialZ ψ_b (0, z) • vec3ProjCLM 0) - u_b (0, z) • vec3ProjCLM 1) p := by
    convert (hasFDerivAt_coord_mul_cylCoords_axis hψ (rfl : p 0 = 0)).neg.sub
      (hasFDerivAt_coord_mul_cylCoords_axis hu (rfl : p 1 = 0)) using 1
    ext y; simp [houLuoVelocity3D_apply_zero]
  have hs00 : vec3ProjCLM 0 (single 0 1) = 1 := by simp [vec3ProjCLM_apply]
  have hs10 : vec3ProjCLM 1 (single 0 1) = 0 := by simp [vec3ProjCLM_apply]
  have hs01 : vec3ProjCLM 0 (single 1 1) = 0 := by simp [vec3ProjCLM_apply]
  have hs11 : vec3ProjCLM 1 (single 1 1) = 1 := by simp [vec3ProjCLM_apply]
  rw [vecCurl_apply, curlIndexPair_two, hw1.fderiv, hw0.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, hs00, hs10, hs01, hs11]; ring

/-! ### 2. Axisymmetric elliptic operator $\mathcal{E}$ and axis-regular continuation -/

/-- Off-axis reduced axisymmetric elliptic operator $\partial_r^2 \psi + \frac{3}{r}\partial_r \psi
+ \partial_z^2 \psi$. -/
def axisymEllipticOffAxis (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialRho (partialRho ψ) q + 3 / q.1 * partialRho ψ q + partialZ (partialZ ψ) q
theorem axisymEllipticOffAxis_def (ψ : ℝ × ℝ → ℝ) : axisymEllipticOffAxis ψ =
    fun q ↦ partialRho (partialRho ψ) q + 3 / q.1 * partialRho ψ q + partialZ (partialZ ψ) q := rfl
@[simp, grind =] theorem axisymEllipticOffAxis_apply (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymEllipticOffAxis ψ q =
      partialRho (partialRho ψ) q + 3 / q.1 * partialRho ψ q + partialZ (partialZ ψ) q := rfl

/-- Reduced axisymmetric elliptic operator $\mathcal{E}$ with axis-regular value
$4\,\partial_r^2 \psi(0, z) + \partial_z^2 \psi(0, z)$ at $r = 0$. -/
def axisymElliptic (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 = 0 then 4 * partialRho (partialRho ψ) q + partialZ (partialZ ψ) q
  else axisymEllipticOffAxis ψ q
theorem axisymElliptic_def (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymElliptic ψ q = if q.1 = 0 then 4 * partialRho (partialRho ψ) q + partialZ (partialZ ψ) q
      else axisymEllipticOffAxis ψ q := rfl
/-- Off the symmetry axis ($q.1 \neq 0$), `axisymElliptic` agrees with `axisymEllipticOffAxis`. -/
theorem axisymElliptic_of_ne_zero {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q.1 ≠ 0) :
    axisymElliptic ψ q = axisymEllipticOffAxis ψ q := by simp [axisymElliptic_def, hq]
@[simp, grind =] theorem axisymElliptic_zero_left (ψ : ℝ × ℝ → ℝ) (z : ℝ) :
    axisymElliptic ψ (0, z) = 4 * partialRho (partialRho ψ) (0, z) + partialZ (partialZ ψ) (0, z) :=
  by simp [axisymElliptic_def]
/-- Scalar multiplication linearity of `axisymElliptic`. -/
theorem axisymElliptic_smul (c : ℝ) (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymElliptic (c • ψ) q = c * axisymElliptic ψ q := by
  have hr : partialRho (c • ψ) = c • partialRho ψ := funext fun _ ↦ deriv_const_mul_field c
  have hz : partialZ (c • ψ) = c • partialZ ψ := funext fun _ ↦ deriv_const_mul_field c
  have hrr : partialRho (c • partialRho ψ) q = c * partialRho (partialRho ψ) q :=
    deriv_const_mul_field c
  have hzz : partialZ (c • partialZ ψ) q = c * partialZ (partialZ ψ) q := deriv_const_mul_field c
  by_cases hq : q.1 = 0
  · simp only [axisymElliptic_def, hq, ↓reduceIte, hr, hz, hrr, hzz]; ring
  · simp only [axisymElliptic_of_ne_zero hq, axisymEllipticOffAxis_apply, hr, hz, hrr, hzz,
      Pi.smul_apply, smul_eq_mul]; ring
/-- Negation linearity of `axisymElliptic`. -/
theorem axisymElliptic_neg (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    axisymElliptic (-ψ) q = -axisymElliptic ψ q := by
  simpa [neg_one_smul] using axisymElliptic_smul (-1) ψ q
/-- Additivity of `axisymElliptic` for functions that are $C^2$ at $q$. -/
theorem axisymElliptic_add {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ q) (hψ₂ : ContDiffAt ℝ 2 ψ₂ q) :
    axisymElliptic (ψ₁ + ψ₂) q = axisymElliptic ψ₁ q + axisymElliptic ψ₂ q := by
  have h1 : partialRho (ψ₁ + ψ₂) =ᶠ[𝓝 q] partialRho ψ₁ + partialRho ψ₂ := by
    filter_upwards [hψ₁.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hψ₂.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with p hp₁ hp₂
    exact partialRho_add (hp₁.differentiableAt (by norm_num)) (hp₂.differentiableAt (by norm_num))
  have h2 : partialZ (ψ₁ + ψ₂) =ᶠ[𝓝 q] partialZ ψ₁ + partialZ ψ₂ := by
    filter_upwards [hψ₁.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hψ₂.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with p hp₁ hp₂
    exact partialZ_add (hp₁.differentiableAt (by norm_num)) (hp₂.differentiableAt (by norm_num))
  have hrr : partialRho (partialRho (ψ₁ + ψ₂)) q =
      partialRho (partialRho ψ₁) q + partialRho (partialRho ψ₂) q := by
    have hev : (fun r ↦ partialRho (ψ₁ + ψ₂) (r, q.2)) =ᶠ[𝓝 q.1]
        fun r ↦ partialRho ψ₁ (r, q.2) + partialRho ψ₂ (r, q.2) :=
      h1.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
    rw [partialRho_def, hev.deriv_eq]
    exact ((hasDerivAt_partialRho_slice ((contDiffAt_partialRho hψ₁
      (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialRho_slice
      ((contDiffAt_partialRho hψ₂ (by norm_num)).differentiableAt one_ne_zero))).deriv
  have hzz : partialZ (partialZ (ψ₁ + ψ₂)) q =
      partialZ (partialZ ψ₁) q + partialZ (partialZ ψ₂) q := by
    have hev : (fun z ↦ partialZ (ψ₁ + ψ₂) (q.1, z)) =ᶠ[𝓝 q.2]
        fun z ↦ partialZ ψ₁ (q.1, z) + partialZ ψ₂ (q.1, z) :=
      h2.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
    rw [partialZ_def, hev.deriv_eq]
    exact ((hasDerivAt_partialZ_slice ((contDiffAt_partialZ hψ₁
      (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialZ_slice
      ((contDiffAt_partialZ hψ₂ (by norm_num)).differentiableAt one_ne_zero))).deriv
  by_cases hq : q.1 = 0
  · simp only [axisymElliptic_def, hq, ↓reduceIte, hrr, hzz]; ring
  · simp only [axisymElliptic_of_ne_zero hq, axisymEllipticOffAxis_apply, h1.eq_of_nhds, hrr, hzz,
      Pi.add_apply]; ring
/-- Subtraction linearity of `axisymElliptic` for functions that are $C^2$ at $q$. -/
theorem axisymElliptic_sub {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ q) (hψ₂ : ContDiffAt ℝ 2 ψ₂ q) :
    axisymElliptic (ψ₁ - ψ₂) q = axisymElliptic ψ₁ q - axisymElliptic ψ₂ q := by
  rw [sub_eq_add_neg, axisymElliptic_add hψ₁ (show ContDiffAt ℝ 2 (-ψ₂) q from hψ₂.neg),
    axisymElliptic_neg, sub_eq_add_neg]

/-- **3D curl-of-curl elliptic identity**: off the symmetry axis (`cylRadius x ≠ 0`), if
$\psi_\bullet$ is $C^2$ at `cylCoords x` and $u_\bullet$ is differentiable at `cylCoords x`, then
$\langle \nabla \times u(x), e_\varphi(x) \rangle / \rho(x) = -\mathcal{E}\psi_\bullet(\rho, z)$
for `u = houLuoVelocity3D u_b ψ_b`. -/
theorem vecCurl_houLuoVelocity3D_phi_div_cylRadius {u_b ψ_b : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hψ : ContDiffAt ℝ 2 ψ_b (cylCoords x))
    (hu : DifferentiableAt ℝ u_b (cylCoords x)) :
    ⟪vecCurl (houLuoVelocity3D u_b ψ_b) x, cylBasisPhi x⟫_ℝ / cylRadius x =
      -axisymElliptic ψ_b (cylCoords x) := by
  have hψ_diff : DifferentiableAt ℝ ψ_b (cylCoords x) := hψ.differentiableAt (by norm_num)
  have hpRho_diff := (contDiffAt_partialRho hψ (by norm_num)).differentiableAt one_ne_zero
  have hpZ_diff := (contDiffAt_partialZ hψ (by norm_num)).differentiableAt one_ne_zero
  have hur : DifferentiableAt ℝ (meridianVelR ψ_b) (cylCoords x) := by
    rw [meridianVelR_def]; exact differentiableAt_fst.neg.mul hpZ_diff
  have huθ : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 * u_b q) (cylCoords x) :=
    differentiableAt_fst.mul hu
  have huz : DifferentiableAt ℝ (meridianVelZ ψ_b) (cylCoords x) := by
    rw [meridianVelZ_def]; exact (hψ_diff.const_mul 2).add (differentiableAt_fst.mul hpRho_diff)
  rw [vecCurl_congr_eventuallyEq (eventuallyEq_houLuoVelocity3D_of_ne_zero hρ),
    vecCurl_axisymmetricVecField hρ hur huθ huz]
  have hinner :
      ⟪(-partialZ (fun q ↦ q.1 * u_b q) (cylCoords x)) • cylBasisRho x +
          (partialZ (meridianVelR ψ_b) (cylCoords x) -
            partialRho (meridianVelZ ψ_b) (cylCoords x)) • cylBasisPhi x +
          (partialRho (fun q ↦ q.1 * u_b q) (cylCoords x) +
            ((cylCoords x).1 * u_b (cylCoords x)) / cylRadius x) • cylBasisZ,
        cylBasisPhi x⟫_ℝ =
      partialZ (meridianVelR ψ_b) (cylCoords x) - partialRho (meridianVelZ ψ_b) (cylCoords x) := by
    simpa [axisymmetricVecField_def] using inner_axisymmetricVecField_cylBasisPhi
      (uρ := fun q ↦ -partialZ (fun p ↦ p.1 * u_b p) q)
      (uφ := fun q ↦ partialZ (meridianVelR ψ_b) q - partialRho (meridianVelZ ψ_b) q)
      (uz := fun q ↦ partialRho (fun p ↦ p.1 * u_b p) q + (q.1 * u_b q) / q.1) hρ
  have hdz_ur : partialZ (meridianVelR ψ_b) (cylCoords x) =
      -cylRadius x * partialZ (partialZ ψ_b) (cylCoords x) := by
    simp [partialZ_def, meridianVelR_apply, cylCoords_apply, deriv_const_mul_field]
  have hdr_uz : partialRho (meridianVelZ ψ_b) (cylCoords x) =
      3 * partialRho ψ_b (cylCoords x) +
        cylRadius x * partialRho (partialRho ψ_b) (cylCoords x) := by
    have hd : HasDerivAt (fun r ↦ 2 * ψ_b (r, x 2) + r * partialRho ψ_b (r, x 2))
        (2 * partialRho ψ_b (cylCoords x) + (1 * partialRho ψ_b (cylCoords x) +
          cylRadius x * partialRho (partialRho ψ_b) (cylCoords x))) (cylRadius x) :=
      ((hasDerivAt_partialRho_slice hψ_diff).const_mul 2).fun_add
        ((hasDerivAt_id (cylRadius x)).fun_mul (hasDerivAt_partialRho_slice hpRho_diff))
    rw [partialRho_def, meridianVelZ_def]; exact hd.deriv.trans (by ring)
  rw [hinner, hdz_ur, hdr_uz, axisymElliptic_of_ne_zero (show (cylCoords x).1 ≠ 0 from hρ),
    axisymEllipticOffAxis_apply]
  dsimp only [cylCoords_apply]; field_simp [hρ]; ring
/-- Any profile $f$ that is radially even at height $z$ satisfies $\partial_\rho f(0, z) = 0$. -/
theorem partialRho_zero_of_even {f : ℝ × ℝ → ℝ} {z : ℝ} (heven : ∀ r, f (-r, z) = f (r, z)) :
    partialRho f (0, z) = 0 := by
  rw [partialRho_def]; by_cases hd : DifferentiableAt ℝ (fun r ↦ f (r, z)) 0
  · have hd0 : HasDerivAt (fun r ↦ f (r, z)) (deriv (fun r ↦ f (r, z)) 0) (-0) := by
      rw [neg_zero]; exact hd.hasDerivAt
    have hneg := hd0.comp 0 (hasDerivAt_neg (0 : ℝ))
    rw [show (fun r ↦ f (r, z)) ∘ Neg.neg = fun r ↦ f (r, z) from funext heven] at hneg
    linarith [hd.hasDerivAt.unique hneg]
  · exact deriv_zero_of_not_differentiableAt hd
/-- For $f$ $C^2$ at $(0, z)$ and radially even at height $z$,
$\frac{3}{r}\,\partial_r f(r, z) \to 3\,\partial_r^2 f(0, z)$ as $r \to 0$ ($r \neq 0$). -/
theorem tendsto_three_div_mul_partialRho_zero {f : ℝ × ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f (0, z)) (heven : ∀ r, f (-r, z) = f (r, z)) :
    Tendsto (fun r ↦ 3 / r * partialRho f (r, z)) (𝓝[≠] 0)
      (𝓝 (3 * partialRho (partialRho f) (0, z))) := by
  have hd := hasDerivAt_partialRho_slice
    ((contDiffAt_partialRho hf (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero)
  refine (hd.tendsto_slope_zero.const_mul 3).congr fun r ↦ ?_
  simp only [zero_add, partialRho_zero_of_even heven, sub_zero, smul_eq_mul]; ring
/-- **Axis-regular continuation theorem**: if $f : \mathbb{R}^2 \to \mathbb{R}$ is $C^2$ at $(0, z)$
and radially even at height $z$, then $\mathcal{E}_{\mathrm{off}} f(r, z) \to \mathcal{E} f(0, z)$
as $r \to 0$ ($r \neq 0$). -/
theorem tendsto_axisymEllipticOffAxis_zero {f : ℝ × ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f (0, z)) (heven : ∀ r, f (-r, z) = f (r, z)) :
    Tendsto (fun r ↦ axisymEllipticOffAxis f (r, z)) (𝓝[≠] 0) (𝓝 (axisymElliptic f (0, z))) := by
  have hrr_cont := (contDiffAt_partialRho (contDiffAt_partialRho hf
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)) (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hzz_cont := (contDiffAt_partialZ (contDiffAt_partialZ hf
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)) (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hslice : Tendsto (fun r : ℝ ↦ (r, z)) (𝓝[≠] 0) (𝓝 (0, z)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  rw [axisymElliptic_zero_left]; convert ((hrr_cont.tendsto.comp hslice).add
    (tendsto_three_div_mul_partialRho_zero hf heven)).add (hzz_cont.tendsto.comp hslice) using 2
  exacts [by simp only [Function.comp_apply, axisymEllipticOffAxis_apply], by ring]

/-! ### 3. Spacetime axisymmetric convection-varied Euler equations -/

/-- Convection-varied reduced 3D axisymmetric Euler system with convection strength $\varepsilon$
for time-first curried fields `u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ` at $(t, q)$. -/
def IsConvectionVariedAxisymEulerAt (ε : ℝ) (u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) : Prop :=
  deriv (fun s ↦ u_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (u_b t) q +
      ε * meridianVelZ (ψ_b t) q * partialZ (u_b t) q = 2 * u_b t q * partialZ (ψ_b t) q ∧
  deriv (fun s ↦ ω_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (ω_b t) q +
      ε * meridianVelZ (ψ_b t) q * partialZ (ω_b t) q = 2 * u_b t q * partialZ (u_b t) q ∧
  -axisymElliptic (ψ_b t) q = ω_b t q
theorem isConvectionVariedAxisymEulerAt_def (ε : ℝ) (u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) : IsConvectionVariedAxisymEulerAt ε u_b ω_b ψ_b t q =
      (deriv (fun s ↦ u_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (u_b t) q +
          ε * meridianVelZ (ψ_b t) q * partialZ (u_b t) q = 2 * u_b t q * partialZ (ψ_b t) q ∧
      deriv (fun s ↦ ω_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (ω_b t) q +
          ε * meridianVelZ (ψ_b t) q * partialZ (ω_b t) q = 2 * u_b t q * partialZ (u_b t) q ∧
      -axisymElliptic (ψ_b t) q = ω_b t q) := rfl
@[simp, grind =] theorem isConvectionVariedAxisymEulerAt_iff
    {ε : ℝ} {u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsConvectionVariedAxisymEulerAt ε u_b ω_b ψ_b t q ↔
      deriv (fun s ↦ u_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (u_b t) q +
          ε * meridianVelZ (ψ_b t) q * partialZ (u_b t) q = 2 * u_b t q * partialZ (ψ_b t) q ∧
      deriv (fun s ↦ ω_b s q) t + ε * meridianVelR (ψ_b t) q * partialRho (ω_b t) q +
          ε * meridianVelZ (ψ_b t) q * partialZ (ω_b t) q = 2 * u_b t q * partialZ (u_b t) q ∧
      -axisymElliptic (ψ_b t) q = ω_b t q := Iff.rfl
/-- Full reduced 3D axisymmetric Euler system ($\varepsilon = 1$) at $(t, q)$. -/
def IsAxisymEulerAt (u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : Prop :=
  IsConvectionVariedAxisymEulerAt 1 u_b ω_b ψ_b t q
theorem isAxisymEulerAt_def (u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) :
    IsAxisymEulerAt u_b ω_b ψ_b t q = IsConvectionVariedAxisymEulerAt 1 u_b ω_b ψ_b t q := rfl
theorem isAxisymEulerAt_iff_convectionVaried {u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsAxisymEulerAt u_b ω_b ψ_b t q ↔ IsConvectionVariedAxisymEulerAt 1 u_b ω_b ψ_b t q := Iff.rfl
@[simp, grind =] theorem isAxisymEulerAt_iff {u_b ω_b ψ_b : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsAxisymEulerAt u_b ω_b ψ_b t q ↔
      deriv (fun s ↦ u_b s q) t + meridianVelR (ψ_b t) q * partialRho (u_b t) q +
          meridianVelZ (ψ_b t) q * partialZ (u_b t) q = 2 * u_b t q * partialZ (ψ_b t) q ∧
      deriv (fun s ↦ ω_b s q) t + meridianVelR (ψ_b t) q * partialRho (ω_b t) q +
          meridianVelZ (ψ_b t) q * partialZ (ω_b t) q = 2 * u_b t q * partialZ (u_b t) q ∧
      -axisymElliptic (ψ_b t) q = ω_b t q := by simp [isAxisymEulerAt_def]
/-- Smooth non-zero-vorticity exact solution of `IsConvectionVariedAxisymEulerAt`: the stationary
parabolic axial shear $u_\bullet = 0$, $\omega_\bullet = 8$, $\psi_\bullet(r, z) = -r^2$. -/
theorem isConvectionVariedAxisymEulerAt_parabolicShear (ε t : ℝ) (q : ℝ × ℝ) :
    IsConvectionVariedAxisymEulerAt ε (fun _ _ ↦ 0) (fun _ _ ↦ 8) (fun _ p ↦ -p.1 ^ 2) t q := by
  have hr1 : partialRho (fun p : ℝ × ℝ ↦ -p.1 ^ 2) = fun p ↦ -2 * p.1 := funext fun p ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 2) (-2 * p.1) p.1 := by
      simpa [pow_one, mul_comm] using (hasDerivAt_pow 2 p.1).fun_neg
    exact hd.deriv
  have hr2 : partialRho (partialRho (fun p : ℝ × ℝ ↦ -p.1 ^ 2)) q = -2 := by
    rw [hr1, partialRho_def]; simp
  have hz2 : partialZ (partialZ (fun p : ℝ × ℝ ↦ -p.1 ^ 2)) q = 0 := by
    have hz1 : partialZ (fun p : ℝ × ℝ ↦ -p.1 ^ 2) = fun _ ↦ 0 :=
      funext fun p ↦ deriv_const p.2 (-p.1 ^ 2)
    rw [hz1, partialZ_def]; exact deriv_const q.2 0
  rw [isConvectionVariedAxisymEulerAt_iff]
  refine ⟨by simp [partialRho_def, partialZ_def], by simp [partialRho_def, partialZ_def], ?_⟩
  by_cases hq : q.1 = 0
  · simp [axisymElliptic_def, hq, hr2, hz2]; norm_num
  · rw [axisymElliptic_of_ne_zero hq, axisymEllipticOffAxis_apply, hr2, hr1, hz2]
    field_simp [hq]; ring

/-! ### 4. 3D Euler scaling symmetry and reduced axisymmetric variable scaling -/

/-- Pointwise classical solution $(u, p)$ of the 3D incompressible Euler equations
$\partial_t u + (u \cdot \nabla) u + \nabla p = 0$, $\mathrm{div}\, u = 0$ on `Spacetime3`. -/
def IsEuler3DSolution (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ) : Prop :=
  ∀ (x : Vec3) (t : ℝ), DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
    DifferentiableAt ℝ (fun y ↦ p (y, t)) x ∧ DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
    timeDerivSpacetime u (x, t) + spatialConvection (fun y ↦ u (y, t)) (fun y ↦ u (y, t)) x +
      ∇ (fun y ↦ p (y, t)) x = 0 ∧ spatialDiv (fun y ↦ u (y, t)) x = 0
theorem isEuler3DSolution_def (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ) :
    IsEuler3DSolution u p = (∀ (x : Vec3) (t : ℝ), DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
      DifferentiableAt ℝ (fun y ↦ p (y, t)) x ∧ DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
      timeDerivSpacetime u (x, t) + spatialConvection (fun y ↦ u (y, t)) (fun y ↦ u (y, t)) x +
        ∇ (fun y ↦ p (y, t)) x = 0 ∧ spatialDiv (fun y ↦ u (y, t)) x = 0) := rfl
@[simp, grind =] theorem isEuler3DSolution_iff {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ} :
    IsEuler3DSolution u p ↔ ∀ (x : Vec3) (t : ℝ), DifferentiableAt ℝ (fun y ↦ u (y, t)) x ∧
      DifferentiableAt ℝ (fun y ↦ p (y, t)) x ∧ DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
      timeDerivSpacetime u (x, t) + spatialConvection (fun y ↦ u (y, t)) (fun y ↦ u (y, t)) x +
        ∇ (fun y ↦ p (y, t)) x = 0 ∧ spatialDiv (fun y ↦ u (y, t)) x = 0 := Iff.rfl
private lemma spatialDiv_eq_pointwiseDiv_of_diff {w : Vec3 → Vec3} {x : Vec3}
    (hw : DifferentiableAt ℝ w x) : spatialDiv w x = pointwiseDiv w x := by
  rw [spatialDiv_apply, pointwiseDiv_apply]; let b := basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show b.toBasis i = single i (1 : ℝ) by simp [b],
    fderiv_coord_apply_of_differentiableAt hw]; simp [b]
private lemma spatialConvection_eq_directionalConvection_of_diff {a b : Vec3 → Vec3} {x : Vec3}
    (hb : DifferentiableAt ℝ b x) : spatialConvection a b x = directionalConvection a b x := by
  ext i; rw [spatialConvection_apply, directionalConvection_apply, real_inner_comm,
    inner_gradient_left, fderiv_coord_apply_of_differentiableAt hb]
/-- Bridge between `IsEuler3DSolution` with spatially $C^2$ velocity slices and
`IsClassicalNavierStokesOn 0 0 Set.univ Set.univ`. -/
theorem isClassicalNavierStokesOn_zero_iff_isEuler3DSolution
    (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ) :
    IsClassicalNavierStokesOn 0 0 Set.univ Set.univ
        (fun q : ℝ × Vec3 ↦ u (q.2, q.1)) (fun q : ℝ × Vec3 ↦ p (q.2, q.1)) ↔
      IsEuler3DSolution u p ∧ ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ u (x, t)) := by
  rw [isClassicalNavierStokesOn_iff, isEuler3DSolution_iff]; constructor
  · intro h; refine ⟨fun x t ↦ ?_, fun t ↦ contDiffOn_univ.mp (h t (mem_univ t)).1⟩
    obtain ⟨hcdOn, hdivOn, hpOn, hmom⟩ := h t (mem_univ t)
    have hdiff := ((contDiffOn_univ.mp hcdOn).differentiable (by norm_num)) x
    obtain ⟨hdt, heq⟩ := hmom x (mem_univ x)
    refine ⟨hdiff, (differentiableOn_univ.mp hpOn) x, hdt, ?_,
      (spatialDiv_eq_pointwiseDiv_of_diff hdiff).trans
        ((isClassicalDivergenceFreeOn_iff.mp hdivOn).2 x (mem_univ x))⟩
    rw [timeDerivSpacetime_apply, spatialConvection_eq_directionalConvection_of_diff hdiff]
    simpa [zero_smul, sub_zero] using heq
  · rintro ⟨heul, hcd⟩ t _
    have hdiff : Differentiable ℝ (fun x ↦ u (x, t)) := fun x ↦ (heul x t).1
    have hpdiff : Differentiable ℝ (fun x ↦ p (x, t)) := fun x ↦ (heul x t).2.1
    refine ⟨(hcd t).contDiffOn, isClassicalDivergenceFreeOn_iff.mpr ⟨hdiff.differentiableOn,
      fun x _ ↦ (spatialDiv_eq_pointwiseDiv_of_diff (hdiff x)).symm.trans (heul x t).2.2.2.2⟩,
      hpdiff.differentiableOn, fun x _ ↦ ⟨(heul x t).2.2.1, ?_⟩⟩
    have hmom := (heul x t).2.2.2.1; rw [timeDerivSpacetime_apply,
      spatialConvection_eq_directionalConvection_of_diff (hdiff x)] at hmom
    simpa [zero_smul, sub_zero] using hmom

/-- Two-parameter Euler velocity rescaling $u_{\eta, \alpha}(x, t) =
\eta^\alpha u(\eta x, \eta^{\alpha + 1} t)$. -/
def rescaleEulerVel (η α : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  (η ^ α) • u (η • z.1, η ^ (α + 1) * z.2)
/-- Two-parameter Euler pressure rescaling $p_{\eta, \alpha}(x, t) =
\eta^{2\alpha} p(\eta x, \eta^{\alpha + 1} t)$. -/
def rescaleEulerPress (η α : ℝ) (p : Spacetime3 → ℝ) (z : Spacetime3) : ℝ :=
  η ^ (2 * α) * p (η • z.1, η ^ (α + 1) * z.2)
theorem rescaleEulerVel_def (η α : ℝ) (u : Spacetime3 → Vec3) :
    rescaleEulerVel η α u = fun z ↦ (η ^ α) • u (η • z.1, η ^ (α + 1) * z.2) := rfl
theorem rescaleEulerPress_def (η α : ℝ) (p : Spacetime3 → ℝ) :
    rescaleEulerPress η α p = fun z ↦ η ^ (2 * α) * p (η • z.1, η ^ (α + 1) * z.2) := rfl
@[simp, grind =] theorem rescaleEulerVel_apply (η α : ℝ) (u : Spacetime3 → Vec3) (z : Spacetime3) :
    rescaleEulerVel η α u z = (η ^ α) • u (η • z.1, η ^ (α + 1) * z.2) := rfl
@[simp, grind =] theorem rescaleEulerPress_apply (η α : ℝ) (p : Spacetime3 → ℝ) (z : Spacetime3) :
    rescaleEulerPress η α p z = η ^ (2 * α) * p (η • z.1, η ^ (α + 1) * z.2) := rfl
@[simp, grind =] theorem rescaleEulerVel_one_left (α : ℝ) (u : Spacetime3 → Vec3) :
    rescaleEulerVel 1 α u = u := by ext z i; simp
@[simp, grind =] theorem rescaleEulerPress_one_left (α : ℝ) (p : Spacetime3 → ℝ) :
    rescaleEulerPress 1 α p = p := by ext z; simp
private lemma hasDerivAt_rescaleEulerVel_time {η α : ℝ} (hη : 0 < η)
    {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u (η • x, s)) (η ^ (α + 1) * t)) :
    HasDerivAt (fun s ↦ rescaleEulerVel η α u (x, s))
      ((η ^ (2 * α + 1)) • timeDerivSpacetime u (η • x, η ^ (α + 1) * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ η ^ (α + 1) * s) (η ^ (α + 1)) t := by
    simpa using (hasDerivAt_id t).const_mul (η ^ (α + 1))
  refine ((ht.hasDerivAt.scomp t hlin).const_smul (η ^ α)).congr_deriv ?_
  rw [timeDerivSpacetime_apply, smul_smul, ← Real.rpow_add hη]
  exact congrArg (· • deriv (fun s ↦ u (η • x, s)) (η ^ (α + 1) * t)) (congrArg (η ^ ·) (by ring))
/-- **Time-derivative scaling under `rescaleEulerVel`** ($\eta > 0$). -/
theorem timeDerivSpacetime_rescaleEulerVel {η α : ℝ} (hη : 0 < η)
    {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (ht : DifferentiableAt ℝ (fun s ↦ u (η • x, s)) (η ^ (α + 1) * t)) :
    timeDerivSpacetime (rescaleEulerVel η α u) (x, t) =
      (η ^ (2 * α + 1)) • timeDerivSpacetime u (η • x, η ^ (α + 1) * t) := by
  rw [timeDerivSpacetime_apply]; exact (hasDerivAt_rescaleEulerVel_time hη ht).deriv
private lemma hasFDerivAt_rescaleEulerVel_space {η α : ℝ} (hη : 0 < η)
    {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    HasFDerivAt (fun y ↦ rescaleEulerVel η α u (y, t))
      ((η ^ (α + 1)) • fderiv ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) x := by
  have hscale : HasFDerivAt (fun y : Vec3 ↦ η • y) (η • ContinuousLinearMap.id ℝ Vec3) x :=
    (η • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
  refine ((hx.hasFDerivAt.comp x hscale).const_smul (η ^ α)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_smul]; rw [show η ^ α * η = η ^ (α + 1) by rw [Real.rpow_add hη α 1, Real.rpow_one]]
/-- **Spatial Fréchet-derivative scaling under `rescaleEulerVel`** ($\eta > 0$). -/
theorem fderiv_rescaleEulerVel {η α : ℝ} (hη : 0 < η) {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    fderiv ℝ (fun y ↦ rescaleEulerVel η α u (y, t)) x =
      (η ^ (α + 1)) • fderiv ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x) :=
  (hasFDerivAt_rescaleEulerVel_space hη hx).fderiv
private lemma grad_coord_eq_fderiv_single (f : Vec3 → ℝ) (x : Vec3) (j : Fin 3) :
    ∇ f x j = fderiv ℝ f x (single j 1) := by
  have h : ∇ f x j = ⟪∇ f x, single j 1⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    exacts [by simp, fun k _ hkj ↦ by simp [hkj], fun hj ↦ (hj (Finset.mem_univ j)).elim]
  rw [h, inner_gradient_left]
/-- **Spatial velocity-gradient scaling** ($\eta > 0$). -/
theorem spatialVelGrad_rescaleEulerVel {η α : ℝ} (hη : 0 < η)
    {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) (i j : Fin 3) :
    spatialVelGrad (rescaleEulerVel η α u) (x, t) i j =
      η ^ (α + 1) * spatialVelGrad u (η • x, η ^ (α + 1) * t) i j := by
  have hdiff_resc := (hasFDerivAt_rescaleEulerVel_space hη hx).differentiableAt
  rw [spatialVelGrad_apply, spatialVelGrad_apply, grad_coord_eq_fderiv_single,
    grad_coord_eq_fderiv_single, fderiv_coord_apply_of_differentiableAt hdiff_resc,
    fderiv_coord_apply_of_differentiableAt hx, fderiv_rescaleEulerVel hη hx]; simp
/-- **Vorticity scaling** ($\eta > 0$). -/
theorem vecCurl_rescaleEulerVel {η α : ℝ} (hη : 0 < η) {u : Spacetime3 → Vec3} {x : Vec3} {t : ℝ}
    (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    vecCurl (fun y ↦ rescaleEulerVel η α u (y, t)) x =
      (η ^ (α + 1)) • vecCurl (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x) := by
  have hdiff_resc := (hasFDerivAt_rescaleEulerVel_space hη hx).differentiableAt
  ext m; rw [vecCurl_apply, PiLp.smul_apply, vecCurl_apply, smul_eq_mul,
    fderiv_coord_apply_of_differentiableAt hdiff_resc,
    fderiv_coord_apply_of_differentiableAt hdiff_resc, fderiv_coord_apply_of_differentiableAt hx,
    fderiv_coord_apply_of_differentiableAt hx, fderiv_rescaleEulerVel hη hx]
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- **Spatial divergence scaling** ($\eta > 0$). -/
theorem spatialDiv_rescaleEulerVel {η α : ℝ} (hη : 0 < η) {u : Spacetime3 → Vec3} {x : Vec3}
    {t : ℝ} (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    spatialDiv (fun y ↦ rescaleEulerVel η α u (y, t)) x =
      η ^ (α + 1) * spatialDiv (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x) := by
  have hdiff_resc := (hasFDerivAt_rescaleEulerVel_space hη hx).differentiableAt
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_coord_apply_of_differentiableAt hdiff_resc,
    fderiv_coord_apply_of_differentiableAt hx, fderiv_rescaleEulerVel hη hx]; simp
/-- **Convective transport scaling** ($\eta > 0$). -/
theorem spatialConvection_rescaleEulerVel {η α : ℝ} (hη : 0 < η) {u : Spacetime3 → Vec3}
    {x : Vec3} {t : ℝ} (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    spatialConvection (fun y ↦ rescaleEulerVel η α u (y, t))
        (fun y ↦ rescaleEulerVel η α u (y, t)) x =
      (η ^ (2 * α + 1)) • spatialConvection (fun y ↦ u (y, η ^ (α + 1) * t))
        (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x) := by
  have hdiff_resc := (hasFDerivAt_rescaleEulerVel_space hη hx).differentiableAt
  rw [spatialConvection_eq_directionalConvection_of_diff hdiff_resc,
    spatialConvection_eq_directionalConvection_of_diff hx, directionalConvection_apply,
    directionalConvection_apply, fderiv_rescaleEulerVel hη hx, rescaleEulerVel_apply]
  simp only [smul_apply, map_smul, smul_smul]; rw [← Real.rpow_add hη]
  exact congrArg (· • fderiv ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)
    (u (η • x, η ^ (α + 1) * t))) (congrArg (η ^ ·) (by ring))
private lemma hasFDerivAt_rescaleEulerPress_space {η α : ℝ} (hη : 0 < η) {p : Spacetime3 → ℝ}
    {x : Vec3} {t : ℝ} (hp : DifferentiableAt ℝ (fun y ↦ p (y, η ^ (α + 1) * t)) (η • x)) :
    HasFDerivAt (fun y ↦ rescaleEulerPress η α p (y, t))
      ((η ^ (2 * α + 1)) • fderiv ℝ (fun y ↦ p (y, η ^ (α + 1) * t)) (η • x)) x := by
  have hscale : HasFDerivAt (fun y : Vec3 ↦ η • y) (η • ContinuousLinearMap.id ℝ Vec3) x :=
    (η • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
  refine ((hp.hasFDerivAt.comp x hscale).const_mul (η ^ (2 * α))).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  rw [← mul_assoc, show η ^ (2 * α) * η = η ^ (2 * α + 1) by
    rw [Real.rpow_add hη (2 * α) 1, Real.rpow_one]]
/-- **Pressure gradient scaling** ($\eta > 0$). -/
theorem gradient_rescaleEulerPress {η α : ℝ} (hη : 0 < η) {p : Spacetime3 → ℝ} {x : Vec3} {t : ℝ}
    (hp : DifferentiableAt ℝ (fun y ↦ p (y, η ^ (α + 1) * t)) (η • x)) :
    ∇ (fun y ↦ rescaleEulerPress η α p (y, t)) x =
      (η ^ (2 * α + 1)) • ∇ (fun y ↦ p (y, η ^ (α + 1) * t)) (η • x) := by
  ext j; rw [PiLp.smul_apply, smul_eq_mul, grad_coord_eq_fderiv_single, grad_coord_eq_fderiv_single,
    (hasFDerivAt_rescaleEulerPress_space hη hp).fderiv]; simp
/-- **3D Euler scaling symmetry**: for $\eta > 0$ and $\alpha \in \mathbb{R}$,
`IsEuler3DSolution u p → IsEuler3DSolution (rescaleEulerVel η α u) (rescaleEulerPress η α p)`. -/
theorem isEuler3DSolution_rescaleEuler {η α : ℝ} (hη : 0 < η)
    {u : Spacetime3 → Vec3} {p : Spacetime3 → ℝ} (h : IsEuler3DSolution u p) :
    IsEuler3DSolution (rescaleEulerVel η α u) (rescaleEulerPress η α p) := fun x t ↦ by
  obtain ⟨hx, hp, ht, hmom, hdiv⟩ := h (η • x) (η ^ (α + 1) * t)
  refine ⟨(hasFDerivAt_rescaleEulerVel_space hη hx).differentiableAt,
    (hasFDerivAt_rescaleEulerPress_space hη hp).differentiableAt,
    (hasDerivAt_rescaleEulerVel_time hη ht).differentiableAt, ?_, ?_⟩
  · rw [timeDerivSpacetime_rescaleEulerVel hη ht, spatialConvection_rescaleEulerVel hη hx,
      gradient_rescaleEulerPress hη hp, ← smul_add, ← smul_add, hmom, smul_zero]
  · rw [spatialDiv_rescaleEulerVel hη hx, hdiv, mul_zero]

/-! ### 5. Reduced axisymmetric variable scaling laws and Couette witness -/

/-- Scaling of `cylRadius` under non-negative spatial dilation: $\rho(\eta x) = \eta \rho(x)$. -/
theorem cylRadius_smul_of_nonneg {η : ℝ} (hη : 0 ≤ η) (x : Vec3) :
    cylRadius (η • x) = η * cylRadius x := by
  rw [cylRadius_def, cylRadius_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    show (η * x 0) ^ 2 + (η * x 1) ^ 2 = η ^ 2 * (x 0 ^ 2 + x 1 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη]
/-- Invariance of `cylBasisPhi` under positive dilation ($\eta > 0$). -/
theorem cylBasisPhi_smul_of_pos {η : ℝ} (hη : 0 < η) (x : Vec3) :
    cylBasisPhi (η • x) = cylBasisPhi x := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, cylBasisPhi_zero, PiLp.smul_apply, smul_eq_mul,
      cylRadius_smul_of_nonneg hη.le, neg_mul_eq_mul_neg]
    exact mul_div_mul_left (-x 1) (cylRadius x) hη.ne'
  · simp only [Fin.mk_one, cylBasisPhi_one, PiLp.smul_apply, smul_eq_mul,
      cylRadius_smul_of_nonneg hη.le]
    exact mul_div_mul_left (x 0) (cylRadius x) hη.ne'
  · simp

/-- **3D-to-reduced swirl scaling**: off the axis (`cylRadius x ≠ 0`), $u^\theta / \rho$ scales by
$\eta^{\alpha + 1}$ for $\eta > 0$. -/
theorem reducedSwirl_rescaleEulerVel {η α : ℝ} (hη : 0 < η) (u : Spacetime3 → Vec3)
    {x : Vec3} (hρ : cylRadius x ≠ 0) (t : ℝ) :
    ⟪rescaleEulerVel η α u (x, t), cylBasisPhi x⟫_ℝ / cylRadius x =
      η ^ (α + 1) *
        (⟪u (η • x, η ^ (α + 1) * t), cylBasisPhi (η • x)⟫_ℝ / cylRadius (η • x)) := by
  rw [rescaleEulerVel_apply, real_inner_smul_left, cylBasisPhi_smul_of_pos hη,
    cylRadius_smul_of_nonneg hη.le, Real.rpow_add hη α 1, Real.rpow_one]; field_simp [hρ, hη.ne']
/-- **3D-to-reduced vorticity scaling**: off the axis (`cylRadius x ≠ 0`), $\omega^\theta / \rho$
scales by $\eta^{\alpha + 2}$ for $\eta > 0$. -/
theorem reducedVorticity_rescaleEulerVel {η α : ℝ} (hη : 0 < η) {u : Spacetime3 → Vec3}
    {x : Vec3} (hρ : cylRadius x ≠ 0) {t : ℝ}
    (hx : DifferentiableAt ℝ (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x)) :
    ⟪vecCurl (fun y ↦ rescaleEulerVel η α u (y, t)) x, cylBasisPhi x⟫_ℝ / cylRadius x =
      η ^ (α + 2) * (⟪vecCurl (fun y ↦ u (y, η ^ (α + 1) * t)) (η • x), cylBasisPhi (η • x)⟫_ℝ /
        cylRadius (η • x)) := by
  rw [vecCurl_rescaleEulerVel hη hx, real_inner_smul_left, cylBasisPhi_smul_of_pos hη,
    cylRadius_smul_of_nonneg hη.le, show α + 2 = (α + 1) + 1 by ring,
    Real.rpow_add hη (α + 1) 1, Real.rpow_one]; field_simp [hρ, hη.ne']

/-- Induced Euler rescaling of the reduced swirl $u_\bullet$ (exponent $\alpha + 1$). -/
def rescaleReducedSwirl (η α : ℝ) (u_b : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  η ^ (α + 1) * u_b (η ^ (α + 1) * t) (η * q.1, η * q.2)
/-- Induced Euler rescaling of the reduced vorticity $\omega_\bullet$ (exponent $\alpha + 2$). -/
def rescaleReducedVorticity (η α : ℝ) (ω_b : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  η ^ (α + 2) * ω_b (η ^ (α + 1) * t) (η * q.1, η * q.2)
/-- Induced Euler rescaling of the reduced streamfunction $\psi_\bullet$ (exponent $\alpha$). -/
def rescaleReducedStream (η α : ℝ) (ψ_b : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  η ^ α * ψ_b (η ^ (α + 1) * t) (η * q.1, η * q.2)
theorem rescaleReducedSwirl_def (η α : ℝ) (u_b : ℝ → ℝ × ℝ → ℝ) : rescaleReducedSwirl η α u_b =
    fun t q ↦ η ^ (α + 1) * u_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
theorem rescaleReducedVorticity_def (η α : ℝ) (ω_b : ℝ → ℝ × ℝ → ℝ) :
    rescaleReducedVorticity η α ω_b =
      fun t q ↦ η ^ (α + 2) * ω_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
theorem rescaleReducedStream_def (η α : ℝ) (ψ_b : ℝ → ℝ × ℝ → ℝ) : rescaleReducedStream η α ψ_b =
    fun t q ↦ η ^ α * ψ_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
@[simp, grind =] theorem rescaleReducedSwirl_apply (η α : ℝ) (u_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) :
    rescaleReducedSwirl η α u_b t q = η ^ (α + 1) * u_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
@[simp, grind =] theorem rescaleReducedVorticity_apply (η α : ℝ) (ω_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) : rescaleReducedVorticity η α ω_b t q =
      η ^ (α + 2) * ω_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
@[simp, grind =] theorem rescaleReducedStream_apply (η α : ℝ) (ψ_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) :
    rescaleReducedStream η α ψ_b t q = η ^ α * ψ_b (η ^ (α + 1) * t) (η * q.1, η * q.2) := rfl
/-- Meridional quotient derivation of `rescaleReducedSwirl` for $\eta > 0$ and $q.1 \neq 0$. -/
theorem reducedSwirl_quotient_scaling {η α : ℝ} (hη : 0 < η) (u_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) {q : ℝ × ℝ} (hq : q.1 ≠ 0) :
    (η ^ α * ((η * q.1) * u_b (η ^ (α + 1) * t) (η * q.1, η * q.2))) / q.1 =
      rescaleReducedSwirl η α u_b t q := by
  rw [rescaleReducedSwirl_apply, Real.rpow_add hη α 1, Real.rpow_one]; field_simp [hq]
/-- Meridional quotient derivation of `rescaleReducedVorticity` for $\eta > 0$ and $q.1 \neq 0$. -/
theorem reducedVorticity_quotient_scaling {η α : ℝ} (hη : 0 < η) (ω_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) {q : ℝ × ℝ} (hq : q.1 ≠ 0) :
    (η ^ (α + 1) * ((η * q.1) * ω_b (η ^ (α + 1) * t) (η * q.1, η * q.2))) / q.1 =
      rescaleReducedVorticity η α ω_b t q := by
  rw [rescaleReducedVorticity_apply, show α + 2 = (α + 1) + 1 by ring,
    Real.rpow_add hη (α + 1) 1, Real.rpow_one]; field_simp [hq]
private lemma partialRho_const_mul_dilate (a c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialRho (fun p ↦ a * f (c * p.1, c * p.2)) q = a * c * partialRho f (c * q.1, c * q.2) := by
  rw [partialRho_def, deriv_const_mul_field,
    deriv_comp_mul_left (c := c) (f := fun r ↦ f (r, c * q.2)) (x := q.1),
    smul_eq_mul, partialRho_def]; ring
private lemma partialZ_const_mul_dilate (a c : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialZ (fun p ↦ a * f (c * p.1, c * p.2)) q = a * c * partialZ f (c * q.1, c * q.2) := by
  rw [partialZ_def, deriv_const_mul_field,
    deriv_comp_mul_left (c := c) (f := fun z ↦ f (c * q.1, z)) (x := q.2),
    smul_eq_mul, partialZ_def]; ring
private lemma rpow_mul_self_pos {η : ℝ} (hη : 0 < η) (b : ℝ) : η ^ b * η = η ^ (b + 1) := by
  rw [Real.rpow_add hη b 1, Real.rpow_one]
/-- **Radial derivative scaling of reduced swirl** ($\eta > 0$, exponent $\alpha + 2$). -/
theorem partialRho_rescaleReducedSwirl {η α : ℝ} (hη : 0 < η) (u_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) : partialRho (rescaleReducedSwirl η α u_b t) q =
      η ^ (α + 2) * partialRho (u_b (η ^ (α + 1) * t)) (η * q.1, η * q.2) := by
  rw [rescaleReducedSwirl_def, partialRho_const_mul_dilate, rpow_mul_self_pos hη (α + 1),
    show α + 1 + 1 = α + 2 by ring]
/-- **Axial derivative scaling of reduced swirl** ($\eta > 0$, exponent $\alpha + 2$). -/
theorem partialZ_rescaleReducedSwirl {η α : ℝ} (hη : 0 < η) (u_b : ℝ → ℝ × ℝ → ℝ)
    (t : ℝ) (q : ℝ × ℝ) : partialZ (rescaleReducedSwirl η α u_b t) q =
      η ^ (α + 2) * partialZ (u_b (η ^ (α + 1) * t)) (η * q.1, η * q.2) := by
  rw [rescaleReducedSwirl_def, partialZ_const_mul_dilate, rpow_mul_self_pos hη (α + 1),
    show α + 1 + 1 = α + 2 by ring]
/-- Exact intertwining between `rescaleEulerVel` and `houLuoVelocity3D` across all of
`Spacetime3` (including on the symmetry axis). -/
theorem rescaleEulerVel_houLuoVelocity3D {η α : ℝ} (hη : 0 < η)
    (u_b ψ_b : ℝ → ℝ × ℝ → ℝ) (z : Spacetime3) :
    rescaleEulerVel η α (fun w ↦ houLuoVelocity3D (u_b w.2) (ψ_b w.2) w.1) z =
      houLuoVelocity3D (rescaleReducedSwirl η α u_b z.2)
        (rescaleReducedStream η α ψ_b z.2) z.1 := by
  have hα1 := rpow_mul_self_pos hη α
  have hpZ : ∀ q : ℝ × ℝ, partialZ (rescaleReducedStream η α ψ_b z.2) q =
      η ^ (α + 1) * partialZ (ψ_b (η ^ (α + 1) * z.2)) (η * q.1, η * q.2) := fun q ↦ by
    rw [rescaleReducedStream_def, partialZ_const_mul_dilate, hα1]
  have hpR : ∀ q : ℝ × ℝ, partialRho (rescaleReducedStream η α ψ_b z.2) q =
      η ^ (α + 1) * partialRho (ψ_b (η ^ (α + 1) * z.2)) (η * q.1, η * q.2) := fun q ↦ by
    rw [rescaleReducedStream_def, partialRho_const_mul_dilate, hα1]
  have hcyl : cylCoords (η • z.1) = (η * cylRadius z.1, η * z.1 2) := by
    rw [cylCoords_apply, cylRadius_smul_of_nonneg hη.le, PiLp.smul_apply, smul_eq_mul]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rescaleEulerVel_apply, PiLp.smul_apply,
      smul_eq_mul, houLuoVelocity3D_apply_zero, houLuoVelocity3D_apply_one,
      houLuoVelocity3D_apply_two, meridianVelZ_apply, hcyl, cylCoords_apply, hpZ, hpR,
      rescaleReducedSwirl_apply, rescaleReducedStream_apply, ← hα1] <;> ring
/-- **Positive witness**: stationary planar Couette shear `couetteSpacetimeVel c` with $p = 0$
solves `IsEuler3DSolution` for every shear rate $c \in \mathbb{R}$. -/
theorem isEuler3DSolution_couetteSpacetimeVel (c : ℝ) :
    IsEuler3DSolution (couetteSpacetimeVel c) 0 := fun x t ↦ by
  have hu_cd : ContDiff ℝ ∞ (fun y : Vec3 ↦ couetteSpacetimeVel c (y, t)) :=
    (contDiff_couetteSpacetimeVel c).comp (contDiff_id.prodMk contDiff_const)
  have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hd1 : fderiv ℝ (fun y : Vec3 ↦ c * y 0) x = c • vec3ProjCLM 0 :=
    ((vec3ProjCLM 0).hasFDerivAt.const_mul c).fderiv
  have ht_const : (fun s ↦ couetteSpacetimeVel c (x, s)) =
      fun _ ↦ couetteSpacetimeVel c (x, 0) := by ext s i; fin_cases i <;> simp
  refine ⟨(hu_cd.differentiable (by simp)) x, differentiableAt_const 0,
    ht_const ▸ differentiableAt_const (couetteSpacetimeVel c (x, 0)), ?_, ?_⟩
  · have hdt : timeDerivSpacetime (couetteSpacetimeVel c) (x, t) = 0 := by
      rw [timeDerivSpacetime_apply, ht_const]; exact deriv_const t _
    have hconv : spatialConvection (fun y ↦ couetteSpacetimeVel c (y, t))
        (fun y ↦ couetteSpacetimeVel c (y, t)) x = 0 := by
      ext i; rw [spatialConvection_apply, PiLp.zero_apply, inner_vec3_expand]
      simp only [couetteSpacetimeVel_apply_zero, couetteSpacetimeVel_apply_one,
        couetteSpacetimeVel_apply_two, zero_mul, zero_add, add_zero, grad_coord_eq_fderiv_single]
      fin_cases i <;> simp [couetteSpacetimeVel_apply_zero, couetteSpacetimeVel_apply_one,
        couetteSpacetimeVel_apply_two, hd0, hd1, vec3ProjCLM_apply]
    have hgp : ∇ (fun y : Vec3 ↦ (0 : Spacetime3 → ℝ) (y, t)) x = 0 := by simp
    rw [hdt, hconv, hgp, add_zero, add_zero]
  · rw [spatialDiv_apply, Fin.sum_univ_three]
    simp [couetteSpacetimeVel_apply_zero, couetteSpacetimeVel_apply_one,
      couetteSpacetimeVel_apply_two, hd0, hd1, vec3ProjCLM_apply]
/-- Smooth non-irrotational 3D Euler witness (`couetteSpacetimeVel 1` with $p = 0$). -/
theorem exists_smooth_isEuler3DSolution_vecCurl_ne_zero :
    ∃ (u : Spacetime3 → Vec3) (p : Spacetime3 → ℝ),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ p ∧ IsEuler3DSolution u p ∧
      ∀ (x : Vec3) (t : ℝ), vecCurl (fun y ↦ u (y, t)) x ≠ 0 := by
  refine ⟨couetteSpacetimeVel 1, 0, contDiff_couetteSpacetimeVel 1, contDiff_const,
    isEuler3DSolution_couetteSpacetimeVel 1, fun x t h0 ↦ ?_⟩
  rw [vecCurl_couetteSpacetimeVel] at h0; simpa using congrArg (fun v : Vec3 ↦ v 2) h0
/-- **Negative witness**: spatial radial dilation $u(x, t) = x$ fails `IsEuler3DSolution`. -/
theorem not_isEuler3DSolution_radial (p : Spacetime3 → ℝ) :
    ¬ IsEuler3DSolution (fun z ↦ z.1) p := fun h ↦ by
  have hdiv := (h 0 0).2.2.2.2; rw [spatialDiv_apply, Fin.sum_univ_three] at hdiv
  have hd : ∀ i : Fin 3, fderiv ℝ (fun y : Vec3 ↦ y i) 0 (single i 1) = 1 := fun i ↦ by
    change fderiv ℝ (vec3ProjCLM i) 0 (single i 1) = 1
    rw [(vec3ProjCLM i).fderiv]; simp [vec3ProjCLM_apply]
  rw [hd 0, hd 1, hd 2] at hdiv; norm_num at hdiv
end Papers.arxiv_2609_10867
end
