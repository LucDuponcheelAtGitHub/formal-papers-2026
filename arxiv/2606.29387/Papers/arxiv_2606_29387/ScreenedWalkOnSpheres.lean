module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "Dipole
   Diffusion Error in Thin Geometry: Optical Thickness Laws for Grid-Free Subsurface
   Scattering", arXiv:2606.29387 (v1), https://arxiv.org/abs/2606.29387v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_29387.Medium
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Grid-Free Screened Walk-on-Spheres, Single Scattering, and Curvature Perturbation

Formalizes Section 5 (lines 712–838) and Section 9
(lines 1096–1132) of Alpay and Basaran (`arXiv:2606.29387v1`). See
`ScreenedWoSRepresentation.lean` for the 3D spherical Walk-on-Spheres integral representation
Eq. (14) and its ball Born sensitivity specialization.

## Main declarations

- `wosSurvivalWeight`, `wosSurvivalWeight_pos`, `wosSurvivalWeight_lt_one`, and
  `tendsto_wosSurvivalWeight_zero`: modified Helmholtz Poisson-kernel survival weight
  $\bar P(R) = \kappa R / \sinh(\kappa R) \in (0, 1)$ and its harmonic limit $\bar P(R) \to 1$ as
  $R \to 0^+$ (Eq. (14)).
- `screenedBallGreen`, `screenedBallGreen_boundary`, `screenedBallGreen_pos`,
  `tendsto_screenedBallGreen_zero`, `laplacian_radial_three`, and `screenedBallGreen_pde`:
  three-dimensional screened-Poisson ball Green's function $G^c_R(t)$, its Dirichlet boundary
  vanishing, harmonic limit as $\kappa \to 0^+$, and exact PDE
  $(\Delta - \kappa^2) G^c_R(\|x\|) = 0$.
- `sdfBallRadius` and `tangentHalfSpaceSdf`: signed-distance empty-ball radius
  $R(x) = z_b - \mathrm{sdf}(x)$ and tangent half-space distance $\langle x - x_0, n \rangle$.
- `ballUniformFluence`, `ballUniformFluence_boundary`, `tendsto_ballUniformFluence_zero`,
  `ballUniformFluence_pde`, `slabExpSourceFluence`, `slabExpSourceFluence_zero`,
  `slabExpSourceFluence_thickness`, and `slabExpSourceFluence_ode`: closed-form spherical and
  finite-slab validation benchmarks.
- `henyeyGreenstein`, `henyeyGreenstein_pos`, `integral_henyeyGreenstein`,
  `ScatteringMedium.singleScatterIntegrand`, `ScatteringMedium.singleScatterReflectance`,
  `ScatteringMedium.integrableOn_singleScatterIntegrand`,
  `ScatteringMedium.singleScatterReflectance_pos`,
  `ScatteringMedium.singleScatterReflectance_le`, and
  `ScatteringMedium.not_integrableOn_singleScatterIntegrand_zero`:
  normalized Henyey--Greenstein phase function and single-scattering BSSRDF (Section 5.1,
  Eq. (15)), together with rigorous integrability for $r \ne 0$ and $\Theta(z^{-2})$
  divergence at $r = 0$.
- `normalCoordDiffusionOp`, `flatHalfSpaceOp`, `normalCoordDiffusionOp_sub_flatHalfSpaceOp`,
  `normalCoordDiffusionOp_sub_flatHalfSpaceOp_medium`, `hessian_norm_grad_eq_one_apply_grad`,
  `normalCoord_laplacian_eq`, and `normalCoord_sphere_depth_laplacian`: curvature-perturbed
  normal-coordinate diffusion operator $\partial_z^2 - 2H\,\partial_z - c$ derived from the 3D
  spatial Laplacian $(\Delta - c)$ in normal coordinates, isolating the dimensionless group
  $\ell_d H$.

## Source correspondence

- `main.tex`, Section 5 (lines 712–838),
  Equations (14) and (15), and Section 9 (lines 1096–1132).

## Formalization Notes

- For the single-scattering integral Eq. (15)
  (`ScatteringMedium.singleScatterReflectance`), `main.tex:792-796` writes $R^{(1)}(r)$ over
  $z \in (0, \infty)$ without noting the on-axis
  singularity at $r = 0$. At $r = 0$, $d = z$ and the integrand behaves as $\Theta(z^{-2})$ near
  $z = 0^+$, so it is not Lebesgue integrable on $(0, \infty)$
  (`not_integrableOn_singleScatterIntegrand_zero`), and Mathlib's totalized Bochner integral
  assigns `singleScatterReflectance 0 = 0` (`singleScatterReflectance_zero`). For all $r \ne 0$,
  the integrand is strictly positive and dominated by $C e^{-\sigma_t z} / r^2$, hence Lebesgue
  integrable with $0 < R^{(1)}(r)$ (`integrableOn_singleScatterIntegrand`,
  `singleScatterReflectance_pos`).

-/

public section

noncomputable section

namespace Papers.arxiv_2606_29387

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Walk-on-Spheres Survival Weight and Screened Ball Green's Function -/

/-- Modified Helmholtz Poisson-kernel survival weight $\bar P(R) = \kappa R / \sinh(\kappa R)$
(Eq. (14)). -/
@[expose] def wosSurvivalWeight (κ R : ℝ) : ℝ :=
  (κ * R) / Real.sinh (κ * R)

theorem wosSurvivalWeight_def (κ R : ℝ) :
    wosSurvivalWeight κ R = (κ * R) / Real.sinh (κ * R) := rfl

/-- For $\kappa > 0$ and $R > 0$, the survival weight $\bar P(R)$ is strictly positive. -/
theorem wosSurvivalWeight_pos {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    0 < wosSurvivalWeight κ R := by
  have hx : 0 < κ * R := mul_pos hκ hR
  exact div_pos hx (Real.sinh_pos_iff.mpr hx)

private lemma lt_sinh_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one]
    at hsum
  norm_num at hsum
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [Real.sinh_eq, hinv]
  have hprod_nonneg :
      0 ≤ (Real.exp x - (1 + x + x ^ 2 / 2)) * (Real.exp x + (1 + x + x ^ 2 / 2) - 2 * x) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hpoly : 0 < x ^ 3 + x ^ 4 / 4 := by positivity
  have hmul : 2 * x * Real.exp x < Real.exp x * Real.exp x - 1 := by
    nlinarith
  have hdiv : 2 * x < Real.exp x - (Real.exp x)⁻¹ := by
    rw [lt_sub_iff_add_lt]
    have h1 : (2 * x + (Real.exp x)⁻¹) * Real.exp x < Real.exp x * Real.exp x := by
      calc
        (2 * x + (Real.exp x)⁻¹) * Real.exp x
          = 2 * x * Real.exp x + 1 := by
              rw [add_mul, inv_mul_cancel₀ hexp_pos.ne']
        _ < Real.exp x * Real.exp x := by linarith
    exact lt_of_mul_lt_mul_right h1 hexp_pos.le
  linarith

/-- For $\kappa > 0$ and $R > 0$, the survival weight satisfies $\bar P(R) < 1$, ensuring
almost-sure termination of the screened Walk-on-Spheres estimator (Eq. (14)). -/
theorem wosSurvivalWeight_lt_one {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    wosSurvivalWeight κ R < 1 := by
  have hx : 0 < κ * R := mul_pos hκ hR
  rw [wosSurvivalWeight_def, div_lt_one (Real.sinh_pos_iff.mpr hx)]
  exact lt_sinh_of_pos hx

/-- For any scattering medium and positive empty-ball radius $R > 0$, the Walk-on-Spheres survival
weight is strictly less than $1$. -/
theorem ScatteringMedium.wosSurvivalWeight_lt_one (m : ScatteringMedium) {R : ℝ} (hR : 0 < R) :
    Papers.arxiv_2606_29387.wosSurvivalWeight m.transportCoeff R < 1 :=
  Papers.arxiv_2606_29387.wosSurvivalWeight_lt_one m.transportCoeff_pos hR

private lemma tendsto_sinh_div_self_zero :
    Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by
    simpa using Real.hasDerivAt_sinh 0
  have hslope := hd.tendsto_slope_zero
  simpa [slope_def_field, Real.sinh_zero, div_eq_inv_mul] using hslope

private lemma tendsto_self_div_sinh_zero :
    Tendsto (fun x : ℝ ↦ x / Real.sinh x) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.sinh x / x)⁻¹) (𝓝[≠] 0) (𝓝 1⁻¹) :=
    tendsto_sinh_div_self_zero.inv₀ one_ne_zero
  simp only [inv_div, inv_one] at h1
  exact h1

/-- In the harmonic limit $\kappa R \to 0^+$, the survival weight converges to $1$. -/
theorem tendsto_wosSurvivalWeight_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (wosSurvivalWeight κ) (𝓝[>] 0) (𝓝 1) := by
  have hmul : Tendsto (fun R : ℝ ↦ κ * R) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul κ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
      exact mul_ne_zero hκ.ne' hR.ne'
  exact tendsto_self_div_sinh_zero.comp hmul

/-- Screened-Poisson ball Green's function
$G^c_R(t) = \sinh(\kappa(R - t)) / (4\pi t \sinh(\kappa R))$ (Eq. (14)). -/
@[expose] def screenedBallGreen (κ R t : ℝ) : ℝ :=
  Real.sinh (κ * (R - t)) / (4 * Real.pi * t * Real.sinh (κ * R))

theorem screenedBallGreen_def (κ R t : ℝ) :
    screenedBallGreen κ R t =
      Real.sinh (κ * (R - t)) / (4 * Real.pi * t * Real.sinh (κ * R)) := rfl

/-- Dirichlet boundary condition $G^c_R(R) = 0$ on the sphere $\partial B(x, R)$. -/
@[simp]
theorem screenedBallGreen_boundary (κ R : ℝ) :
    screenedBallGreen κ R R = 0 := by
  simp [screenedBallGreen_def]

/-- Positivity of the ball Green's function $G^c_R(t) > 0$ on the open punctured ball $0 < t < R$
for $\kappa > 0$. -/
theorem screenedBallGreen_pos {κ R t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (htR : t < R) :
    0 < screenedBallGreen κ R t := by
  have hR : 0 < R := lt_trans ht htR
  have hnum : 0 < Real.sinh (κ * (R - t)) :=
    Real.sinh_pos_iff.mpr (mul_pos hκ (sub_pos.mpr htR))
  have hden : 0 < 4 * Real.pi * t * Real.sinh (κ * R) :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
      (Real.sinh_pos_iff.mpr (mul_pos hκ hR))
  exact div_pos hnum hden

/-- Harmonic limit $\lim_{\kappa \to 0^+} G^c_R(t) = (R - t) / (4\pi t R)$ for $0 < t < R$
(`line 732`). -/
theorem tendsto_screenedBallGreen_zero {R t : ℝ} (ht : 0 < t) (htR : t < R) :
    Tendsto (fun κ ↦ screenedBallGreen κ R t) (𝓝[>] 0)
      (𝓝 ((R - t) / (4 * Real.pi * t * R))) := by
  have hR : 0 < R := lt_trans ht htR
  have hRt : 0 < R - t := sub_pos.mpr htR
  have h1 : Tendsto (fun κ : ℝ ↦ Real.sinh (κ * (R - t)) / (κ * (R - t))) (𝓝[>] 0) (𝓝 1) := by
    have hm : Tendsto (fun κ : ℝ ↦ κ * (R - t)) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (R - t)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
        exact mul_ne_zero hκ.ne' hRt.ne'
    exact tendsto_sinh_div_self_zero.comp hm
  have h2 : Tendsto (fun κ : ℝ ↦ (κ * R) / Real.sinh (κ * R)) (𝓝[>] 0) (𝓝 1) := by
    have hm : Tendsto (fun κ : ℝ ↦ κ * R) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const R).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
        exact mul_ne_zero hκ.ne' hR.ne'
    exact tendsto_self_div_sinh_zero.comp hm
  have hprod : Tendsto (fun κ : ℝ ↦
      ((R - t) / (4 * Real.pi * t * R)) *
        ((Real.sinh (κ * (R - t)) / (κ * (R - t))) * ((κ * R) / Real.sinh (κ * R))))
      (𝓝[>] 0) (𝓝 ((R - t) / (4 * Real.pi * t * R))) := by
    simpa using (h1.mul h2).const_mul ((R - t) / (4 * Real.pi * t * R))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hRt0 : R - t ≠ 0 := hRt.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [screenedBallGreen_def]
  field_simp

/-- Three-dimensional radial Laplacian formula
$\Delta(f(\|x\|)) = f''(\|x\|) + \frac{2}{\|x\|} f'(\|x\|)$ at any $x \ne 0$ in
$\mathbb{R}^3$. -/
theorem laplacian_radial_three {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x =
      deriv (deriv f) ‖x‖ + (2 / ‖x‖) * deriv f ‖x‖ := by
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_norm_ne : ‖x‖ ≠ 0 := hx_norm_pos.ne'
  have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) =
      Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
    ext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  have hs_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_norm_pos
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) :=
    (Real.contDiffAt_sqrt (n := 2) hs_pos.ne').of_le le_rfl
  have hsq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x := by
    rw [hnorm_eq]
    exact hsqrt_cd.comp x hsq_cd
  have hcomp : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) x =
      deriv (deriv f) ‖x‖ * ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x‖ ^ 2 +
        deriv f ‖x‖ * Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x := by
    simpa [Function.comp_def] using hf.laplacian_comp hq
  have hfd_norm : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x =
      ‖x‖⁻¹ • innerSL ℝ x :=
    (TauCeti.hasFDerivAt_norm_of_ne hx).fderiv
  have hgrad_norm : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
    rw [gradient, hfd_norm, map_smul]
    congr 1
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply x
  have hgrad_norm_sq : ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x‖ ^ 2 = 1 := by
    rw [hgrad_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm_pos),
      inv_mul_cancel₀ hx_norm_ne, one_pow]
  have hcomp_norm : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x =
      deriv (deriv Real.sqrt) (‖x‖ ^ 2) *
          ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x‖ ^ 2 +
        deriv Real.sqrt (‖x‖ ^ 2) *
          Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x := by
    rw [hnorm_eq]
    exact hsqrt_cd.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) hsq_cd
  have hfd_sq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ x := by
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
    norm_cast
  have hgrad_sq : ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    rw [gradient, hfd_sq, map_smul]
    congr 1
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply x
  have hgrad_sq_norm : ‖∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [hgrad_sq, norm_smul, Real.norm_ofNat]
    ring
  have hΔ_sq : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) x = 6 := by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hsqrt_d1 : deriv Real.sqrt =ᶠ[𝓝 (‖x‖ ^ 2)] fun s ↦ (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [eventually_gt_nhds hs_pos] with s hs
    simpa [one_div] using (Real.hasDerivAt_sqrt hs.ne').deriv
  have hsqrt_d1_at : deriv Real.sqrt (‖x‖ ^ 2) = (2 * ‖x‖)⁻¹ := by
    rw [hsqrt_d1.self_of_nhds]
    dsimp only
    rw [Real.sqrt_sq (norm_nonneg x)]
  have hsqrt_d2_at : deriv (deriv Real.sqrt) (‖x‖ ^ 2) = -(4 * ‖x‖ ^ 3)⁻¹ := by
    rw [hsqrt_d1.deriv_eq]
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) (2 * (2 * Real.sqrt (‖x‖ ^ 2))⁻¹)
        (‖x‖ ^ 2) := by
      simpa [one_div] using (Real.hasDerivAt_sqrt hs_pos.ne').const_mul 2
    have hden_ne : 2 * Real.sqrt (‖x‖ ^ 2) ≠ 0 := by
      rw [Real.sqrt_sq (norm_nonneg x)]
      positivity
    have hinv_d : deriv (fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹) (‖x‖ ^ 2) =
        -(2 * (2 * Real.sqrt (‖x‖ ^ 2))⁻¹) / (2 * Real.sqrt (‖x‖ ^ 2)) ^ 2 :=
      (hd_den.inv hden_ne).deriv
    rw [hinv_d, Real.sqrt_sq (norm_nonneg x)]
    field_simp
    ring
  have hΔ_norm : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x = 2 / ‖x‖ := by
    rw [hcomp_norm, hgrad_sq_norm, hΔ_sq, hsqrt_d1_at, hsqrt_d2_at]
    field_simp
    ring
  rw [hcomp, hgrad_norm_sq, hΔ_norm]
  ring

private lemma hasDerivAt_sinh_mul (κ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sinh (κ * u)) (κ * Real.cosh (κ * s)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ κ * u) κ s := by
    simpa using (hasDerivAt_id s).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sinh (κ * s)).comp (h := fun u : ℝ ↦ κ * u) s h1

private lemma hasDerivAt_cosh_mul (κ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cosh (κ * u)) (κ * Real.sinh (κ * s)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ κ * u) κ s := by
    simpa using (hasDerivAt_id s).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cosh (κ * s)).comp (h := fun u : ℝ ↦ κ * u) s h1

private lemma hasDerivAt_exp_mul (α s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (α * u)) (α * Real.exp (α * s)) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ α * u) α s := by
    simpa using (hasDerivAt_id s).const_mul α
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (α * s)).comp (h := fun u : ℝ ↦ α * u) s h1

private lemma contDiff_sinh_mul_sub (κ R : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ Real.sinh (κ * (R - t))) :=
  (contDiff_const.mul (contDiff_const.sub contDiff_id)).sinh

private lemma hasDerivAt_sinh_mul_sub (κ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sinh (κ * (R - s))) (-κ * Real.cosh (κ * (R - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ * (R - s)) (-κ) t := by
    simpa using ((hasDerivAt_id t).const_sub R).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sinh (κ * (R - t))).comp (h := fun s : ℝ ↦ κ * (R - s)) t h1

private lemma hasDerivAt_cosh_mul_sub (κ R t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cosh (κ * (R - s))) (-κ * Real.sinh (κ * (R - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ κ * (R - s)) (-κ) t := by
    simpa using ((hasDerivAt_id t).const_sub R).const_mul κ
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cosh (κ * (R - t))).comp (h := fun s : ℝ ↦ κ * (R - s)) t h1

/-- On the punctured ball $0 < \|x\| < R$ in $\mathbb{R}^3$, $x \mapsto G^c_R(\|x\|)$ solves the
homogeneous screened-Poisson equation $(\Delta - \kappa^2) G^c_R(\|x\|) = 0$ (Eq. (14)). -/
theorem screenedBallGreen_pde {κ R : ℝ} (_hκ : 0 < κ) (_hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < ‖x‖) (_hxR : ‖x‖ < R) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ screenedBallGreen κ R ‖y‖) x -
      κ ^ 2 * screenedBallGreen κ R ‖x‖ = 0 := by
  set t := ‖x‖
  have ht0 : t ≠ 0 := hx0.ne'
  set C := (4 * Real.pi * Real.sinh (κ * R))⁻¹
  have hGreen_eq : screenedBallGreen κ R = fun s : ℝ ↦ C * (Real.sinh (κ * (R - s)) / s) := by
    ext s
    rw [screenedBallGreen_def]
    dsimp only [C]
    ring
  have hcd : ContDiffAt ℝ 2 (screenedBallGreen κ R) t := by
    rw [hGreen_eq]
    exact contDiffAt_const.mul
      ((contDiff_sinh_mul_sub κ R).contDiffAt.div contDiffAt_id ht0)
  have hd1_fn : deriv (screenedBallGreen κ R) =ᶠ[𝓝 t] fun s ↦
      C * ((-κ * Real.cosh (κ * (R - s)) * s - Real.sinh (κ * (R - s))) / s ^ 2) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    rw [hGreen_eq]
    have hd : HasDerivAt (fun u : ℝ ↦ C * (Real.sinh (κ * (R - u)) / u))
        (C * ((-κ * Real.cosh (κ * (R - s)) * s - Real.sinh (κ * (R - s)) * 1) / s ^ 2)) s :=
      ((hasDerivAt_sinh_mul_sub κ R s).div (hasDerivAt_id s) hs).const_mul C
    rw [hd.deriv]
    ring
  have hd1_at : deriv (screenedBallGreen κ R) t =
      C * ((-κ * Real.cosh (κ * (R - t)) * t - Real.sinh (κ * (R - t))) / t ^ 2) :=
    hd1_fn.self_of_nhds
  have hd2_at : deriv (deriv (screenedBallGreen κ R)) t =
      C * ((κ ^ 2 * Real.sinh (κ * (R - t)) * t ^ 2 +
        2 * κ * Real.cosh (κ * (R - t)) * t + 2 * Real.sinh (κ * (R - t))) / t ^ 3) := by
    rw [hd1_fn.deriv_eq]
    have hnum : HasDerivAt
        (fun s : ℝ ↦ -κ * Real.cosh (κ * (R - s)) * s - Real.sinh (κ * (R - s)))
        ((-κ * (-κ * Real.sinh (κ * (R - t))) * t + -κ * Real.cosh (κ * (R - t)) * 1) -
          -κ * Real.cosh (κ * (R - t))) t :=
      (((hasDerivAt_cosh_mul_sub κ R t).const_mul (-κ)).mul (hasDerivAt_id t)).sub
        (hasDerivAt_sinh_mul_sub κ R t)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1)) t :=
      hasDerivAt_pow 2 t
    have hd : HasDerivAt
        (fun u : ℝ ↦ C * ((-κ * Real.cosh (κ * (R - u)) * u - Real.sinh (κ * (R - u))) / u ^ 2))
        (C * ((((-κ * (-κ * Real.sinh (κ * (R - t))) * t + -κ * Real.cosh (κ * (R - t)) * 1) -
          -κ * Real.cosh (κ * (R - t))) * t ^ 2 -
          (-κ * Real.cosh (κ * (R - t)) * t - Real.sinh (κ * (R - t))) * (2 * t ^ (2 - 1))) /
          (t ^ 2) ^ 2)) t :=
      (hnum.div hden (pow_ne_zero 2 ht0)).const_mul C
    rw [hd.deriv]
    field_simp
    ring
  rw [laplacian_radial_three (norm_pos_iff.mp hx0) hcd]
  change deriv (deriv (screenedBallGreen κ R)) t +
      (2 / t) * deriv (screenedBallGreen κ R) t - κ ^ 2 * screenedBallGreen κ R t = 0
  rw [hd1_at, hd2_at, hGreen_eq]
  field_simp
  ring

/-- Empty-ball radius $R(x) = z_b - \mathrm{sdf}(x)$ from the signed distance field (`line 744`). -/
@[expose] def sdfBallRadius (m : ScatteringMedium) (sdfVal : ℝ) : ℝ :=
  m.extrapolationDist - sdfVal

theorem sdfBallRadius_def (m : ScatteringMedium) (sdfVal : ℝ) :
    sdfBallRadius m sdfVal = m.extrapolationDist - sdfVal := rfl

/-- Inside the medium ($\mathrm{sdf}(x) \le 0$), the distance to the extrapolated boundary
$z_b - \mathrm{sdf}(x)$ is strictly positive. -/
theorem sdfBallRadius_pos_of_nonpos (m : ScatteringMedium) {sdfVal : ℝ} (hsdf : sdfVal ≤ 0) :
    0 < sdfBallRadius m sdfVal := by
  rw [sdfBallRadius_def]
  linarith [m.extrapolationDist_pos]

/-- Tangent half-space signed-distance field $\mathrm{sdf}(x) = \langle x - x_0, n \rangle$ at a
surface hit $x_0$ with unit outward normal $n$ (`line 762`). -/
@[expose] def tangentHalfSpaceSdf (x x₀ n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (x - x₀) n

theorem tangentHalfSpaceSdf_def (x x₀ n : EuclideanSpace ℝ (Fin 3)) :
    tangentHalfSpaceSdf x x₀ n = inner ℝ (x - x₀) n := rfl

/-- The tangent half-space signed distance vanishes at the surface point $x_0$. -/
@[simp]
theorem tangentHalfSpaceSdf_self (x₀ n : EuclideanSpace ℝ (Fin 3)) :
    tangentHalfSpaceSdf x₀ x₀ n = 0 := by
  simp [tangentHalfSpaceSdf_def]

/-! ### Closed-Form Validation Solutions -/

/-- Closed-form radial fluence
$\phi(\rho) = (f_0 / c)\,[1 - (L/\rho)\sinh(\kappa\rho)/\sinh(\kappa L)]$ inside a ball of
radius $L$ with uniform source $f_0$ and $\kappa = \sqrt{c}$ (`line 827`). -/
@[expose] def ballUniformFluence (c f₀ L r : ℝ) : ℝ :=
  (f₀ / c) * (1 - (L / r) * (Real.sinh (Real.sqrt c * r) / Real.sinh (Real.sqrt c * L)))

theorem ballUniformFluence_def (c f₀ L r : ℝ) :
    ballUniformFluence c f₀ L r =
      (f₀ / c) *
        (1 - (L / r) * (Real.sinh (Real.sqrt c * r) / Real.sinh (Real.sqrt c * L))) := rfl

/-- Zero Dirichlet boundary condition $\phi(L) = 0$ at the ball boundary $\rho = L$. -/
theorem ballUniformFluence_boundary {c f₀ L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    ballUniformFluence c f₀ L L = 0 := by
  have hκ : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsinh : Real.sinh (Real.sqrt c * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos hκ hL)).ne'
  rw [ballUniformFluence_def, div_self hL.ne', div_self hsinh]
  ring

/-- Regularity at the ball center $\rho \to 0^+$:
$\lim_{\rho \to 0^+} \phi(\rho) = (f_0/c)\,(1 - \kappa L / \sinh(\kappa L))$. -/
theorem tendsto_ballUniformFluence_zero {c f₀ L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Tendsto (ballUniformFluence c f₀ L) (𝓝[>] 0)
      (𝓝 ((f₀ / c) * (1 - (Real.sqrt c * L) / Real.sinh (Real.sqrt c * L)))) := by
  have hκ : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h1 : Tendsto (fun r : ℝ ↦ Real.sinh (Real.sqrt c * r) / (Real.sqrt c * r))
      (𝓝[>] 0) (𝓝 1) := by
    have hm : Tendsto (fun r : ℝ ↦ Real.sqrt c * r) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (Real.sqrt c)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_ne_zero hκ.ne' hr.ne'
    exact tendsto_sinh_div_self_zero.comp hm
  have h2 : Tendsto (fun r : ℝ ↦
      (f₀ / c) * (1 - ((Real.sqrt c * L) / Real.sinh (Real.sqrt c * L)) *
        (Real.sinh (Real.sqrt c * r) / (Real.sqrt c * r))))
      (𝓝[>] 0) (𝓝 ((f₀ / c) * (1 - (Real.sqrt c * L) / Real.sinh (Real.sqrt c * L)))) := by
    simpa using ((h1.const_mul ((Real.sqrt c * L) / Real.sinh (Real.sqrt c * L))).const_sub 1
      |>.const_mul (f₀ / c))
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hr0 : r ≠ 0 := hr.ne'
  have hκ0 : Real.sqrt c ≠ 0 := hκ.ne'
  rw [ballUniformFluence_def]
  field_simp

/-- On the punctured ball $0 < \|x\| < L$ in $\mathbb{R}^3$,
$\phi(x) = \text{ballUniformFluence } c\,f_0\,L\,\|x\|$ solves the inhomogeneous
screened-Poisson PDE $(\Delta - c)\phi(x) = -f_0$ (`line 827`). -/
theorem ballUniformFluence_pde {c f₀ L : ℝ} (hc : 0 < c) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx0 : 0 < ‖x‖) (_hxL : ‖x‖ < L) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ballUniformFluence c f₀ L ‖y‖) x -
      c * ballUniformFluence c f₀ L ‖x‖ = -f₀ := by
  set t := ‖x‖
  have ht0 : t ≠ 0 := hx0.ne'
  set κ := Real.sqrt c
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hc
  have hκ_sq : κ ^ 2 = c := Real.sq_sqrt hc.le
  have hsinh_ne : Real.sinh (κ * L) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ_pos hL)).ne'
  set A := f₀ / c
  set B := (f₀ * L) / (c * Real.sinh (κ * L))
  have hφ_eq : ballUniformFluence c f₀ L = fun s : ℝ ↦ A - B * (Real.sinh (κ * s) / s) := by
    ext s
    rw [ballUniformFluence_def]
    dsimp only [A, B, κ]
    ring
  have hsinh_cd : ContDiff ℝ 2 (fun s : ℝ ↦ Real.sinh (κ * s)) :=
    (contDiff_const.mul contDiff_id).sinh
  have hcd : ContDiffAt ℝ 2 (ballUniformFluence c f₀ L) t := by
    rw [hφ_eq]
    exact contDiffAt_const.sub
      (contDiffAt_const.mul (hsinh_cd.contDiffAt.div contDiffAt_id ht0))
  have hd1_fn : deriv (ballUniformFluence c f₀ L) =ᶠ[𝓝 t] fun s ↦
      -B * ((κ * Real.cosh (κ * s) * s - Real.sinh (κ * s)) / s ^ 2) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    rw [hφ_eq]
    have hd : HasDerivAt (fun u : ℝ ↦ A - B * (Real.sinh (κ * u) / u))
        (-(B * ((κ * Real.cosh (κ * s) * s - Real.sinh (κ * s) * 1) / s ^ 2))) s :=
      (((hasDerivAt_sinh_mul κ s).div (hasDerivAt_id s) hs).const_mul B).const_sub A
    rw [hd.deriv]
    ring
  have hd1_at : deriv (ballUniformFluence c f₀ L) t =
      -B * ((κ * Real.cosh (κ * t) * t - Real.sinh (κ * t)) / t ^ 2) :=
    hd1_fn.self_of_nhds
  have hd2_at : deriv (deriv (ballUniformFluence c f₀ L)) t =
      -B * ((κ ^ 2 * Real.sinh (κ * t) * t ^ 2 -
        2 * κ * Real.cosh (κ * t) * t + 2 * Real.sinh (κ * t)) / t ^ 3) := by
    rw [hd1_fn.deriv_eq]
    have hnum : HasDerivAt
        (fun s : ℝ ↦ κ * Real.cosh (κ * s) * s - Real.sinh (κ * s))
        ((κ * (κ * Real.sinh (κ * t)) * t + κ * Real.cosh (κ * t) * 1) -
          κ * Real.cosh (κ * t)) t :=
      (((hasDerivAt_cosh_mul κ t).const_mul κ).mul (hasDerivAt_id t)).sub
        (hasDerivAt_sinh_mul κ t)
    have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1)) t :=
      hasDerivAt_pow 2 t
    have hd : HasDerivAt
        (fun u : ℝ ↦ -B * ((κ * Real.cosh (κ * u) * u - Real.sinh (κ * u)) / u ^ 2))
        (-B * (((κ * (κ * Real.sinh (κ * t)) * t + κ * Real.cosh (κ * t) * 1 -
          κ * Real.cosh (κ * t)) * t ^ 2 -
          (κ * Real.cosh (κ * t) * t - Real.sinh (κ * t)) * (2 * t ^ (2 - 1))) /
          (t ^ 2) ^ 2)) t :=
      (hnum.div hden (pow_ne_zero 2 ht0)).const_mul (-B)
    rw [hd.deriv]
    field_simp
    ring
  rw [laplacian_radial_three (norm_pos_iff.mp hx0) hcd]
  change deriv (deriv (ballUniformFluence c f₀ L)) t +
      (2 / t) * deriv (ballUniformFluence c f₀ L) t - c * ballUniformFluence c f₀ L t = -f₀
  rw [hd1_at, hd2_at, hφ_eq]
  dsimp only [A, B]
  have hc0 : c ≠ 0 := hc.ne'
  rw [← hκ_sq]
  field_simp
  ring

/-- Closed-form 1D slab solution
$u_{\mathrm{slab}}(z) = \frac{f_0}{\kappa^2 - \sigma^2}\left(e^{-\sigma z} -
\frac{\sinh(\kappa(T - z)) + e^{-\sigma T}\sinh(\kappa z)}{\sinh(\kappa T)}\right)$
solving $u''(z) - \kappa^2 u(z) = -f_0 e^{-\sigma z}$ with homogeneous Dirichlet boundary
conditions $u(0) = u(T) = 0$ (`lines 829–831`). -/
@[expose] def slabExpSourceFluence (κ σ f₀ T z : ℝ) : ℝ :=
  (f₀ / (κ ^ 2 - σ ^ 2)) *
    (Real.exp (-σ * z) -
      (Real.sinh (κ * (T - z)) + Real.exp (-σ * T) * Real.sinh (κ * z)) / Real.sinh (κ * T))

theorem slabExpSourceFluence_def (κ σ f₀ T z : ℝ) :
    slabExpSourceFluence κ σ f₀ T z =
      (f₀ / (κ ^ 2 - σ ^ 2)) *
        (Real.exp (-σ * z) -
          (Real.sinh (κ * (T - z)) + Real.exp (-σ * T) * Real.sinh (κ * z)) /
            Real.sinh (κ * T)) := rfl

/-- Left Dirichlet boundary condition $u_{\mathrm{slab}}(0) = 0$ at $z = 0$. -/
theorem slabExpSourceFluence_zero {κ σ f₀ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    slabExpSourceFluence κ σ f₀ T 0 = 0 := by
  have hsinh : Real.sinh (κ * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hT)).ne'
  rw [slabExpSourceFluence_def]
  simp only [mul_zero, Real.exp_zero, sub_zero, Real.sinh_zero, add_zero]
  rw [div_self hsinh, sub_self, mul_zero]

/-- Right Dirichlet boundary condition $u_{\mathrm{slab}}(T) = 0$ at $z = T$. -/
theorem slabExpSourceFluence_thickness {κ σ f₀ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    slabExpSourceFluence κ σ f₀ T T = 0 := by
  have hsinh : Real.sinh (κ * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hT)).ne'
  rw [slabExpSourceFluence_def]
  simp only [sub_self, mul_zero, Real.sinh_zero, zero_add]
  rw [mul_div_cancel_right₀ _ hsinh, sub_self, mul_zero]

/-- For $\kappa > 0$, $T > 0$, and $\sigma^2 \ne \kappa^2$, $u_{\mathrm{slab}}$ solves the 1D
inhomogeneous modified Helmholtz ODE
$u_{\mathrm{slab}}''(z) - \kappa^2 u_{\mathrm{slab}}(z) = -f_0 e^{-\sigma z}$
for all $z \in \mathbb{R}$. -/
theorem slabExpSourceFluence_ode {κ σ f₀ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    (hσκ : σ ^ 2 ≠ κ ^ 2) (z : ℝ) :
    deriv (deriv (slabExpSourceFluence κ σ f₀ T)) z -
      κ ^ 2 * slabExpSourceFluence κ σ f₀ T z = -f₀ * Real.exp (-σ * z) := by
  have hsinh : Real.sinh (κ * T) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hT)).ne'
  have hκσ : κ ^ 2 - σ ^ 2 ≠ 0 := sub_ne_zero.mpr hσκ.symm
  set A := f₀ / (κ ^ 2 - σ ^ 2)
  set B := (Real.sinh (κ * T))⁻¹
  set C := Real.exp (-σ * T) / Real.sinh (κ * T)
  have hu_eq : slabExpSourceFluence κ σ f₀ T = fun s : ℝ ↦
      A * (Real.exp (-σ * s) - B * Real.sinh (κ * (T - s)) - C * Real.sinh (κ * s)) := by
    ext s
    rw [slabExpSourceFluence_def]
    dsimp only [A, B, C]
    ring
  have hd1_fn : deriv (slabExpSourceFluence κ σ f₀ T) = fun s : ℝ ↦
      A * (-σ * Real.exp (-σ * s) - B * (-κ * Real.cosh (κ * (T - s))) -
        C * (κ * Real.cosh (κ * s))) := by
    ext s
    rw [hu_eq]
    have hd : HasDerivAt
        (fun u : ℝ ↦ A * (Real.exp (-σ * u) - B * Real.sinh (κ * (T - u)) -
          C * Real.sinh (κ * u)))
        (A * (-σ * Real.exp (-σ * s) - B * (-κ * Real.cosh (κ * (T - s))) -
          C * (κ * Real.cosh (κ * s)))) s :=
      (((hasDerivAt_exp_mul (-σ) s).sub ((hasDerivAt_sinh_mul_sub κ T s).const_mul B)).sub
        ((hasDerivAt_sinh_mul κ s).const_mul C)).const_mul A
    exact hd.deriv
  have hd2_at : deriv (deriv (slabExpSourceFluence κ σ f₀ T)) z =
      A * (-σ * (-σ * Real.exp (-σ * z)) - B * (-κ * (-κ * Real.sinh (κ * (T - z)))) -
        C * (κ * (κ * Real.sinh (κ * z)))) := by
    rw [hd1_fn]
    have hd : HasDerivAt
        (fun u : ℝ ↦ A * (-σ * Real.exp (-σ * u) - B * (-κ * Real.cosh (κ * (T - u))) -
          C * (κ * Real.cosh (κ * u))))
        (A * (-σ * (-σ * Real.exp (-σ * z)) - B * (-κ * (-κ * Real.sinh (κ * (T - z)))) -
          C * (κ * (κ * Real.sinh (κ * z))))) z :=
      (((((hasDerivAt_exp_mul (-σ) z).const_mul (-σ)).sub
        (((hasDerivAt_cosh_mul_sub κ T z).const_mul (-κ)).const_mul B)).sub
        (((hasDerivAt_cosh_mul κ z).const_mul κ).const_mul C))).const_mul A
    exact hd.deriv
  rw [hd2_at, hu_eq]
  dsimp only [A]
  field_simp
  ring

/-! ### Henyey--Greenstein Phase Function and Single-Scattering BSSRDF -/

/-- Henyey--Greenstein phase function
$p_g(\cos\theta) = \frac{1 - g^2}{4\pi (1 + g^2 - 2g\cos\theta)^{3/2}}$ (`line 794`). -/
@[expose] def henyeyGreenstein (g cosTheta : ℝ) : ℝ :=
  (1 - g ^ 2) / (4 * Real.pi * (1 + g ^ 2 - 2 * g * cosTheta) ^ ((3 : ℝ) / 2))

theorem henyeyGreenstein_def (g cosTheta : ℝ) :
    henyeyGreenstein g cosTheta =
      (1 - g ^ 2) / (4 * Real.pi * (1 + g ^ 2 - 2 * g * cosTheta) ^ ((3 : ℝ) / 2)) := rfl

/-- At zero anisotropy $g = 0$, the Henyey--Greenstein phase function reduces to the isotropic
constant $1 / (4\pi)$. -/
@[simp]
theorem henyeyGreenstein_isotropic (cosTheta : ℝ) :
    henyeyGreenstein 0 cosTheta = 1 / (4 * Real.pi) := by
  simp [henyeyGreenstein_def]

private lemma henyeyGreenstein_denom_pos {g cosTheta : ℝ} (hg1 : -1 < g) (hg2 : g < 1)
    (hμ1 : -1 ≤ cosTheta) (hμ2 : cosTheta ≤ 1) :
    0 < 1 + g ^ 2 - 2 * g * cosTheta := by
  have h1 : |g| < 1 := abs_lt.mpr ⟨hg1, hg2⟩
  have h2 : |cosTheta| ≤ 1 := abs_le.mpr ⟨hμ1, hμ2⟩
  have h3 : g * cosTheta ≤ |g| := by
    calc
      g * cosTheta ≤ |g * cosTheta| := le_abs_self _
      _ = |g| * |cosTheta| := abs_mul g cosTheta
      _ ≤ |g| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g)
      _ = |g| := mul_one _
  have h4 : 0 < (1 - |g|) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
  have h5 : |g| ^ 2 = g ^ 2 := sq_abs g
  nlinarith

/-- For $g \in (-1, 1)$ and $\cos\theta \in [-1, 1]$, the Henyey--Greenstein phase function is
strictly positive. -/
theorem henyeyGreenstein_pos {g cosTheta : ℝ} (hg1 : -1 < g) (hg2 : g < 1)
    (hμ1 : -1 ≤ cosTheta) (hμ2 : cosTheta ≤ 1) :
    0 < henyeyGreenstein g cosTheta := by
  have hnum : 0 < 1 - g ^ 2 := by nlinarith
  have hbase : 0 < 1 + g ^ 2 - 2 * g * cosTheta := henyeyGreenstein_denom_pos hg1 hg2 hμ1 hμ2
  have hden : 0 < 4 * Real.pi * (1 + g ^ 2 - 2 * g * cosTheta) ^ ((3 : ℝ) / 2) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.rpow_pos_of_pos hbase _)
  exact div_pos hnum hden

private lemma rpow_neg_half_sq_of_pos {a : ℝ} (ha : 0 < a) :
    (a ^ 2) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
  have h1 : (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) := by ring
  rw [h1, Real.rpow_neg (sq_nonneg a), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]

/-- Normalization of the Henyey--Greenstein phase function over the unit sphere:
$\int_{-1}^{1} 2\pi\,p_g(\mu)\,d\mu = 1$ for every $g \in (-1, 1)$. -/
theorem integral_henyeyGreenstein {g : ℝ} (hg1 : -1 < g) (hg2 : g < 1) :
    (∫ μ in (-1 : ℝ)..1, 2 * Real.pi * henyeyGreenstein g μ) = 1 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp only [henyeyGreenstein_isotropic]
    have hconst : (fun _ : ℝ ↦ 2 * Real.pi * (1 / (4 * Real.pi))) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) := by
      ext μ
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · set F : ℝ → ℝ := fun μ ↦ ((1 - g ^ 2) / (2 * g)) * (1 + g ^ 2 - 2 * g * μ) ^ (-(1 : ℝ) / 2)
    have hderiv : ∀ μ ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt F (2 * Real.pi * henyeyGreenstein g μ) μ := by
      intro μ hμ
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
      have hbase : 0 < 1 + g ^ 2 - 2 * g * μ := henyeyGreenstein_denom_pos hg1 hg2 hμ.1 hμ.2
      have hu : HasDerivAt (fun x : ℝ ↦ 1 + g ^ 2 - 2 * g * x) (-2 * g) μ := by
        simpa using ((hasDerivAt_id μ).const_mul (2 * g)).const_sub (1 + g ^ 2)
      have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + g ^ 2 - 2 * g * x) ^ (-(1 : ℝ) / 2))
          ((-(1 : ℝ) / 2) * (1 + g ^ 2 - 2 * g * μ) ^ ((-(1 : ℝ) / 2) - 1) * (-2 * g)) μ :=
        (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hbase.ne')).comp
          (h := fun x : ℝ ↦ 1 + g ^ 2 - 2 * g * x) μ hu
      have hF : HasDerivAt F
          (((1 - g ^ 2) / (2 * g)) *
            ((-(1 : ℝ) / 2) * (1 + g ^ 2 - 2 * g * μ) ^ ((-(1 : ℝ) / 2) - 1) * (-2 * g))) μ :=
        hrpow.const_mul ((1 - g ^ 2) / (2 * g))
      convert hF using 1
      have hexp1 : (-(1 : ℝ) / 2) - 1 = -((3 : ℝ) / 2) := by ring
      rw [henyeyGreenstein_def, hexp1, Real.rpow_neg hbase.le]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have hcont : ContinuousOn (fun μ : ℝ ↦ 2 * Real.pi * henyeyGreenstein g μ)
        (uIcc (-1 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine continuousOn_const.mul ?_
      refine continuousOn_const.div ?_ ?_
      · refine continuousOn_const.mul ?_
        refine ContinuousOn.rpow_const ?_ fun μ hμ ↦
          Or.inl (henyeyGreenstein_denom_pos hg1 hg2 hμ.1 hμ.2).ne'
        exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      · intro μ hμ
        have hbase := henyeyGreenstein_denom_pos hg1 hg2 hμ.1 hμ.2
        exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
          (Real.rpow_pos_of_pos hbase _).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]
    have hb1 : 1 + g ^ 2 - 2 * g * 1 = (1 - g) ^ 2 := by ring
    have hb2 : 1 + g ^ 2 - 2 * g * (-1) = (1 + g) ^ 2 := by ring
    rw [hb1, hb2, rpow_neg_half_sq_of_pos (sub_pos.mpr hg2),
      rpow_neg_half_sq_of_pos (by linarith)]
    have h1g : 1 - g ≠ 0 := (sub_pos.mpr hg2).ne'
    have h2g : 1 + g ≠ 0 := (by linarith : 0 < 1 + g).ne'
    field_simp
    ring

namespace ScatteringMedium

variable (m : ScatteringMedium)

/-- Single-scattering depth integrand at radial offset $r$ and depth $z > 0$ (Eq. (15)):
$\sigma_s e^{-\sigma_t z} p_g(z / d) e^{-\sigma_t d} (z / d^3)$ with $d = \sqrt{r^2 + z^2}$. -/
@[expose] def singleScatterIntegrand (r z : ℝ) : ℝ :=
  let d := Real.sqrt (r ^ 2 + z ^ 2)
  m.sigmaS * Real.exp (-m.sigmaT * z) * henyeyGreenstein m.anisotropy (z / d) *
    Real.exp (-m.sigmaT * d) * (z / d ^ 3)

theorem singleScatterIntegrand_def (r z : ℝ) :
    m.singleScatterIntegrand r z =
      m.sigmaS * Real.exp (-m.sigmaT * z) *
        henyeyGreenstein m.anisotropy (z / Real.sqrt (r ^ 2 + z ^ 2)) *
        Real.exp (-m.sigmaT * Real.sqrt (r ^ 2 + z ^ 2)) *
        (z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3) := rfl

/-- For every depth $z > 0$ and radial distance $r \in \mathbb{R}$, the single-scattering integrand
is strictly positive. -/
theorem singleScatterIntegrand_pos (r : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < m.singleScatterIntegrand r z := by
  have hd_pos : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos_nonneg : 0 ≤ z / Real.sqrt (r ^ 2 + z ^ 2) := div_nonneg hz.le hd_pos.le
  have hcos_le_one : z / Real.sqrt (r ^ 2 + z ^ 2) ≤ 1 := by
    rw [div_le_one hd_pos]
    calc
      z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hp : 0 < henyeyGreenstein m.anisotropy (z / Real.sqrt (r ^ 2 + z ^ 2)) :=
    henyeyGreenstein_pos m.anisotropy_gt_neg_one m.anisotropy_lt_one (by linarith) hcos_le_one
  rw [singleScatterIntegrand_def]
  have h1 : 0 < m.sigmaS := m.sigmaS_pos
  have h2 : 0 < Real.exp (-m.sigmaT * z) := Real.exp_pos _
  have h3 : 0 < Real.exp (-m.sigmaT * Real.sqrt (r ^ 2 + z ^ 2)) := Real.exp_pos _
  have h4 : 0 < z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := div_pos hz (pow_pos hd_pos 3)
  positivity

/-- Single-scattering radial diffuse-reflectance profile $R^{(1)}(r)$ (Eq. (15)),
integrated over depth $z \in (0, \infty)$ using the unreduced optical coefficients. -/
@[expose] def singleScatterReflectance (r : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), m.singleScatterIntegrand r z

theorem singleScatterReflectance_def (r : ℝ) :
    m.singleScatterReflectance r = ∫ z in Ioi (0 : ℝ), m.singleScatterIntegrand r z := rfl

/-- Nonnegativity of the single-scattering reflectance profile $R^{(1)}(r) \ge 0$. -/
theorem singleScatterReflectance_nonneg (r : ℝ) :
    0 ≤ m.singleScatterReflectance r := by
  rw [singleScatterReflectance_def]
  refine setIntegral_nonneg measurableSet_Ioi fun z hz ↦ ?_
  exact (m.singleScatterIntegrand_pos r hz).le

private lemma continuousOn_singleScatterIntegrand (r : ℝ) :
    ContinuousOn (m.singleScatterIntegrand r) (Ioi 0) := by
  intro z (hz : 0 < z)
  have hd_pos : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd_cont : ContinuousAt (fun t : ℝ ↦ Real.sqrt (r ^ 2 + t ^ 2)) z :=
    ((continuous_const.add (continuous_pow 2)).sqrt).continuousAt
  have hcos_le_one : z / Real.sqrt (r ^ 2 + z ^ 2) ≤ 1 := by
    rw [div_le_one hd_pos]
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hcos_nonneg : 0 ≤ z / Real.sqrt (r ^ 2 + z ^ 2) := div_nonneg hz.le hd_pos.le
  have hbase_pos : 0 < 1 + m.anisotropy ^ 2 - 2 * m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2)) :=
    henyeyGreenstein_denom_pos m.anisotropy_gt_neg_one m.anisotropy_lt_one (by linarith) hcos_le_one
  have hcos_cont : ContinuousAt (fun t : ℝ ↦ t / Real.sqrt (r ^ 2 + t ^ 2)) z :=
    continuousAt_id.div hd_cont hd_pos.ne'
  have hhg_cont : ContinuousAt (fun t : ℝ ↦
      henyeyGreenstein m.anisotropy (t / Real.sqrt (r ^ 2 + t ^ 2))) z := by
    simp only [henyeyGreenstein_def]
    refine continuousAt_const.div (continuousAt_const.mul ?_) ?_
    · refine ContinuousAt.rpow_const ?_ (Or.inl hbase_pos.ne')
      exact continuousAt_const.sub (continuousAt_const.mul hcos_cont)
    · exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (Real.rpow_pos_of_pos hbase_pos _).ne'
  refine (((((continuousAt_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousAt)).mul hhg_cont).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hd_cont))).mul
      (continuousAt_id.div (hd_cont.pow 3) (pow_ne_zero 3 hd_pos.ne')))).continuousWithinAt

private lemma singleScatterIntegrand_le_exp {r : ℝ} (hr : r ≠ 0) {z : ℝ} (hz : 0 < z) :
    m.singleScatterIntegrand r z ≤
      (m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) / r ^ 2) *
        Real.exp (-m.sigmaT * z) := by
  have hd_pos : 0 < Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hz_le_d : z ≤ Real.sqrt (r ^ 2 + z ^ 2) := by
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hr_abs_pos : 0 < |r| := abs_pos.mpr hr
  have hr_le_d : |r| ≤ Real.sqrt (r ^ 2 + z ^ 2) := by
    calc |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ Real.sqrt (r ^ 2 + z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hcos_le_one : z / Real.sqrt (r ^ 2 + z ^ 2) ≤ 1 := (div_le_one hd_pos).mpr hz_le_d
  have hcos_nonneg : 0 ≤ z / Real.sqrt (r ^ 2 + z ^ 2) := div_nonneg hz.le hd_pos.le
  have hg1 : |m.anisotropy| < 1 :=
    abs_lt.mpr ⟨m.anisotropy_gt_neg_one, m.anisotropy_lt_one⟩
  have h1g_pos : 0 < 1 - |m.anisotropy| := sub_pos.mpr hg1
  have hdenom_lb : (1 - |m.anisotropy|) ^ 2 ≤
      1 + m.anisotropy ^ 2 - 2 * m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2)) := by
    have hprod : m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2)) ≤ |m.anisotropy| := by
      calc m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2))
          ≤ |m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2))| := le_abs_self _
        _ = |m.anisotropy| * |z / Real.sqrt (r ^ 2 + z ^ 2)| := abs_mul _ _
        _ ≤ |m.anisotropy| * 1 := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith, hcos_le_one⟩) (abs_nonneg _)
        _ = |m.anisotropy| := mul_one _
    have hsq : |m.anisotropy| ^ 2 = m.anisotropy ^ 2 := sq_abs _
    nlinarith
  have hrpow_lb : (1 - |m.anisotropy|) ^ 3 ≤
      (1 + m.anisotropy ^ 2 - 2 * m.anisotropy * (z / Real.sqrt (r ^ 2 + z ^ 2))) ^
        ((3 : ℝ) / 2) := by
    have hpow_eq : (1 - |m.anisotropy|) ^ 3 = ((1 - |m.anisotropy|) ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1g_pos.le]
      norm_num
    rw [hpow_eq]
    exact Real.rpow_le_rpow (sq_nonneg _) hdenom_lb (by norm_num)
  have hnumer_pos : 0 < 1 - m.anisotropy ^ 2 := by
    nlinarith [m.anisotropy_gt_neg_one, m.anisotropy_lt_one]
  have hhg_le : henyeyGreenstein m.anisotropy (z / Real.sqrt (r ^ 2 + z ^ 2)) ≤
      (1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3) := by
    rw [henyeyGreenstein_def]
    refine div_le_div_of_nonneg_left hnumer_pos.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hrpow_lb (by positivity)
  have hexp_d_le : Real.exp (-m.sigmaT * Real.sqrt (r ^ 2 + z ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.sigmaT_pos.le)
      hd_pos.le)
  have hgeom_le : z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 ≤ 1 / r ^ 2 := by
    have h1 : z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 =
        (z / Real.sqrt (r ^ 2 + z ^ 2)) * (Real.sqrt (r ^ 2 + z ^ 2) ^ 2)⁻¹ := by
      field_simp
    have h2 : (Real.sqrt (r ^ 2 + z ^ 2) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := by
      have hsq : r ^ 2 ≤ Real.sqrt (r ^ 2 + z ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith
      exact (inv_le_inv₀ (pow_pos hd_pos 2) (sq_pos_of_ne_zero hr)).mpr hsq
    rw [h1, one_div]
    calc (z / Real.sqrt (r ^ 2 + z ^ 2)) * (Real.sqrt (r ^ 2 + z ^ 2) ^ 2)⁻¹
        ≤ 1 * (r ^ 2)⁻¹ := mul_le_mul hcos_le_one h2 (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
      _ = (r ^ 2)⁻¹ := one_mul _
  rw [singleScatterIntegrand_def]
  have h1 : 0 < m.sigmaS := m.sigmaS_pos
  have h2 : 0 < Real.exp (-m.sigmaT * z) := Real.exp_pos _
  have h3 : 0 < henyeyGreenstein m.anisotropy (z / Real.sqrt (r ^ 2 + z ^ 2)) :=
    henyeyGreenstein_pos m.anisotropy_gt_neg_one m.anisotropy_lt_one (by linarith) hcos_le_one
  have h4 : 0 < Real.exp (-m.sigmaT * Real.sqrt (r ^ 2 + z ^ 2)) := Real.exp_pos _
  have h5 : 0 < z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3 := div_pos hz (pow_pos hd_pos 3)
  calc
    m.sigmaS * Real.exp (-m.sigmaT * z) *
        henyeyGreenstein m.anisotropy (z / Real.sqrt (r ^ 2 + z ^ 2)) *
        Real.exp (-m.sigmaT * Real.sqrt (r ^ 2 + z ^ 2)) * (z / Real.sqrt (r ^ 2 + z ^ 2) ^ 3)
      ≤ m.sigmaS * Real.exp (-m.sigmaT * z) *
          ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) * 1 *
          (1 / r ^ 2) := by
          gcongr
    _ = (m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) / r ^ 2) *
          Real.exp (-m.sigmaT * z) := by ring

/-- Off-axis Lebesgue integrability of the single-scattering integrand (Eq. (15)):
for every $r \ne 0$, $z \mapsto \sigma_s e^{-\sigma_t z} p_g(z/d) e^{-\sigma_t d} (z/d^3)$ is
Lebesgue integrable on $(0, \infty)$. -/
theorem integrableOn_singleScatterIntegrand {r : ℝ} (hr : r ≠ 0) :
    IntegrableOn (m.singleScatterIntegrand r) (Ioi 0) := by
  let C := m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) / r ^ 2
  have hdom : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-m.sigmaT * z)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith [m.sigmaT_pos]) 0).const_mul C
  have hmeas : AEStronglyMeasurable (m.singleScatterIntegrand r) (volume.restrict (Ioi 0)) :=
    (m.continuousOn_singleScatterIntegrand r).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (m.singleScatterIntegrand_pos r hz).le]
  exact m.singleScatterIntegrand_le_exp hr hz

/-- Strict positivity of the off-axis single-scattering reflectance profile $R^{(1)}(r) > 0$ for
every $r \ne 0$ (Eq. (15)). -/
theorem singleScatterReflectance_pos {r : ℝ} (hr : r ≠ 0) :
    0 < m.singleScatterReflectance r := by
  rw [singleScatterReflectance_def]
  have hnn : ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ m.singleScatterIntegrand r z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (m.singleScatterIntegrand_pos r hz).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnn
    (m.integrableOn_singleScatterIntegrand hr)).mpr ?_
  have hsup : Function.support (m.singleScatterIntegrand r) ∩ Ioi 0 = Ioi 0 := by
    ext z
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    intro hz
    exact (m.singleScatterIntegrand_pos r hz).ne'
  rw [hsup]
  simp

/-- Closed-form exponential-tail upper bound on the off-axis single-scattering reflectance
$R^{(1)}(r) \le \frac{\sigma_s (1 - g^2)}{4\pi (1 - |g|)^3 \sigma_t r^2}$ for $r \ne 0$. -/
theorem singleScatterReflectance_le {r : ℝ} (hr : r ≠ 0) :
    m.singleScatterReflectance r ≤
      m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) /
        (m.sigmaT * r ^ 2) := by
  rw [singleScatterReflectance_def]
  let C := m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) / r ^ 2
  have hdom : IntegrableOn (fun z : ℝ ↦ C * Real.exp (-m.sigmaT * z)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith [m.sigmaT_pos]) 0).const_mul C
  have hle : ∫ z in Ioi (0 : ℝ), m.singleScatterIntegrand r z ≤
      ∫ z in Ioi (0 : ℝ), C * Real.exp (-m.sigmaT * z) := by
    refine setIntegral_mono_on (m.integrableOn_singleScatterIntegrand hr) hdom measurableSet_Ioi
      fun z (hz : 0 < z) ↦ m.singleScatterIntegrand_le_exp hr hz
  have hint_exp : ∫ z in Ioi (0 : ℝ), C * Real.exp (-m.sigmaT * z) = C / m.sigmaT := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [m.sigmaT_pos]) 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hint_exp] at hle
  calc ∫ z in Ioi (0 : ℝ), m.singleScatterIntegrand r z
      ≤ C / m.sigmaT := hle
    _ = m.sigmaS * ((1 - m.anisotropy ^ 2) / (4 * Real.pi * (1 - |m.anisotropy|) ^ 3)) /
          (m.sigmaT * r ^ 2) := by dsimp only [C]; ring

/-- On-axis $\Theta(z^{-2})$ divergence of the single-scattering integrand at $r = 0$
(Eq. (15)): for $r = 0$, $d = z$ and $z / d^3 = z^{-2}$, so
`m.singleScatterIntegrand 0` is **not** Lebesgue integrable on $(0, \infty)$. -/
theorem not_integrableOn_singleScatterIntegrand_zero :
    ¬ IntegrableOn (m.singleScatterIntegrand 0) (Ioi 0) := by
  intro hint
  have hint_Ioc : IntegrableOn (m.singleScatterIntegrand 0) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  let c₀ := m.sigmaS * henyeyGreenstein m.anisotropy 1 * Real.exp (-2 * m.sigmaT)
  have hc₀ : 0 < c₀ := by
    have hp := henyeyGreenstein_pos m.anisotropy_gt_neg_one m.anisotropy_lt_one
      (by norm_num) le_rfl
    exact mul_pos (mul_pos m.sigmaS_pos hp) (Real.exp_pos _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z in Ioc (0 : ℝ) 1, m.singleScatterIntegrand 0 z) / c₀ + 1)
  have hN_pos : 0 < N := by
    have hnn : 0 ≤ ∫ z in Ioc (0 : ℝ) 1, m.singleScatterIntegrand 0 z :=
      setIntegral_nonneg measurableSet_Ioc fun z hz ↦ (m.singleScatterIntegrand_pos 0 hz.1).le
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact Nat.cast_pos.mp this
  let a : ℝ := (N : ℝ)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have ha_le : a ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hN_pos)
  have hsub : Ioc a 1 ⊆ Ioc 0 1 := fun z hz ↦ ⟨lt_trans ha_pos hz.1, hz.2⟩
  have h_le_int : ∫ z in Ioc a 1, m.singleScatterIntegrand 0 z ≤
      ∫ z in Ioc (0 : ℝ) 1, m.singleScatterIntegrand 0 z := by
    refine setIntegral_mono_set hint_Ioc ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact (m.singleScatterIntegrand_pos 0 hz.1).le
  have h_lb_fn : ∀ z ∈ Ioc a 1, c₀ * (z ^ 2)⁻¹ ≤ m.singleScatterIntegrand 0 z := by
    intro z hz
    have hz_pos : 0 < z := lt_trans ha_pos hz.1
    have hd_eq : Real.sqrt (0 ^ 2 + z ^ 2) = z := by
      simp [Real.sqrt_sq hz_pos.le]
    rw [singleScatterIntegrand_def, hd_eq, div_self hz_pos.ne']
    have hexp_mul : Real.exp (-m.sigmaT * z) * Real.exp (-m.sigmaT * z) =
        Real.exp (-2 * m.sigmaT * z) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hexp_ge : Real.exp (-2 * m.sigmaT) ≤ Real.exp (-2 * m.sigmaT * z) := by
      refine Real.exp_le_exp.mpr ?_
      have := m.sigmaT_pos
      nlinarith [hz.2]
    have hzd : z / z ^ 3 = (z ^ 2)⁻¹ := by
      have hz0 : z ≠ 0 := hz_pos.ne'
      field_simp
    have hhg_pos : 0 < henyeyGreenstein m.anisotropy 1 :=
      henyeyGreenstein_pos m.anisotropy_gt_neg_one m.anisotropy_lt_one (by norm_num) le_rfl
    have hcoeff_nn : 0 ≤ m.sigmaS * henyeyGreenstein m.anisotropy 1 :=
      (mul_pos m.sigmaS_pos hhg_pos).le
    calc
      c₀ * (z ^ 2)⁻¹
        = m.sigmaS * henyeyGreenstein m.anisotropy 1 * Real.exp (-2 * m.sigmaT) * (z ^ 2)⁻¹ := rfl
      _ ≤ m.sigmaS * henyeyGreenstein m.anisotropy 1 *
            Real.exp (-2 * m.sigmaT * z) * (z ^ 2)⁻¹ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_ge hcoeff_nn) (inv_nonneg.mpr (sq_nonneg z))
      _ = m.sigmaS * Real.exp (-m.sigmaT * z) * henyeyGreenstein m.anisotropy 1 *
            Real.exp (-m.sigmaT * z) * (z / z ^ 3) := by
          rw [← hzd]
          have : Real.exp (-2 * m.sigmaT * z) =
              Real.exp (-m.sigmaT * z) * Real.exp (-m.sigmaT * z) := hexp_mul.symm
          rw [this]
          ring
  have h_inv_int : IntervalIntegrable (fun z : ℝ ↦ c₀ * (z ^ 2)⁻¹) volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ha_le]
    refine continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun z hz ↦ ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le ha_pos hz.1).ne'
  have h_inv_val : ∫ z in Ioc a 1, c₀ * (z ^ 2)⁻¹ = c₀ * ((N : ℝ) - 1) := by
    rw [← intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_const_mul]
    have hderiv : ∀ z ∈ uIcc a 1, HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (z ^ 2)⁻¹ z := by
      intro z hz
      rw [uIcc_of_le ha_le] at hz
      have hz0 : z ≠ 0 := (lt_of_lt_of_le ha_pos hz.1).ne'
      simpa using (hasDerivAt_inv hz0).fun_neg
    have hpow_int : IntervalIntegrable (fun z : ℝ ↦ (z ^ 2)⁻¹) volume a 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ha_le]
      exact (continuousOn_pow 2).inv₀ fun z hz ↦ pow_ne_zero 2 (lt_of_lt_of_le ha_pos hz.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpow_int]
    dsimp only [a]
    rw [inv_inv, inv_one]
    ring
  have h_lb_int : c₀ * ((N : ℝ) - 1) ≤ ∫ z in Ioc a 1, m.singleScatterIntegrand 0 z := by
    rw [← h_inv_val]
    refine setIntegral_mono_on h_inv_int.1 (hint_Ioc.mono_set hsub) measurableSet_Ioc h_lb_fn
  have hcontra : (N : ℝ) ≤ (∫ z in Ioc (0 : ℝ) 1, m.singleScatterIntegrand 0 z) / c₀ + 1 := by
    have h1 : c₀ * ((N : ℝ) - 1) ≤ ∫ z in Ioc (0 : ℝ) 1, m.singleScatterIntegrand 0 z :=
      h_lb_int.trans h_le_int
    rw [← le_div_iff₀' hc₀] at h1
    linarith
  linarith

/-- Because the on-axis integrand diverges as $\Theta(z^{-2})$ near $z = 0^+$, Mathlib's
totalized Bochner integral assigns `singleScatterReflectance 0 = 0` (`integral_undef`). -/
@[simp]
theorem singleScatterReflectance_zero : m.singleScatterReflectance 0 = 0 := by
  rw [singleScatterReflectance_def]
  exact integral_undef m.not_integrableOn_singleScatterIntegrand_zero

end ScatteringMedium

/-! ### Curvature-Perturbed Normal-Coordinate Diffusion Operator -/

/-- Normal-coordinate diffusion operator $\partial_z^2 - 2H\,\partial_z - c$ near a boundary of
mean curvature $H$ (`line 1116`). -/
@[expose]
def normalCoordDiffusionOp (H c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv u) z - 2 * H * deriv u z - c * u z

theorem normalCoordDiffusionOp_def (H c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    normalCoordDiffusionOp H c u z = deriv (deriv u) z - 2 * H * deriv u z - c * u z := rfl

/-- Flat half-space diffusion operator $\partial_z^2 - c$ solved by the planar dipole
(`line 1117`). -/
@[expose]
def flatHalfSpaceOp (c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv u) z - c * u z

theorem flatHalfSpaceOp_def (c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    flatHalfSpaceOp c u z = deriv (deriv u) z - c * u z := rfl

/-- At zero mean curvature $H = 0$, the normal-coordinate operator reduces to the flat half-space
operator. -/
@[simp]
theorem normalCoordDiffusionOp_zero (c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    normalCoordDiffusionOp 0 c u z = flatHalfSpaceOp c u z := by
  simp [normalCoordDiffusionOp_def, flatHalfSpaceOp_def]

/-- The curvature perturbation between the normal-coordinate operator and the flat half-space
operator is the first-order drift $-2H\,\partial_z u(z)$ (`lines 1116–1118`). -/
theorem normalCoordDiffusionOp_sub_flatHalfSpaceOp (H c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    normalCoordDiffusionOp H c u z - flatHalfSpaceOp c u z = -2 * H * deriv u z := by
  rw [normalCoordDiffusionOp_def, flatHalfSpaceOp_def]
  ring

/-- Expressed in units of the medium's diffusion length $\ell_d = 1/\kappa$, the curvature drift
isolates the single dimensionless curvature group $\ell_d H$ (`lines 1120–1121`):
$(\partial_z^2 - 2H\,\partial_z - c)u(z) - (\partial_z^2 - c)u(z) =
-\frac{2}{\ell_d}(\ell_d H)\,u'(z)$. -/
theorem normalCoordDiffusionOp_sub_flatHalfSpaceOp_medium (m : ScatteringMedium) (H : ℝ)
    (u : ℝ → ℝ) (z : ℝ) :
    normalCoordDiffusionOp H m.screeningConst u z - flatHalfSpaceOp m.screeningConst u z =
      -(2 / m.diffusionLength) * (m.diffusionLength * H) * deriv u z := by
  rw [normalCoordDiffusionOp_sub_flatHalfSpaceOp]
  have hld : m.diffusionLength ≠ 0 := m.diffusionLength_pos.ne'
  field_simp

/-- **Eikonal Hessian orthogonality**: if a $C^2$ depth coordinate $d : \mathbb{R}^3 \to \mathbb{R}$
satisfies $\|\nabla d(y)\| = 1$ in a neighborhood of $x$, then differentiating
$\|\nabla d(y)\|^2 = 1$ annihilates the normal component of the Hessian:
$D^2 d(x)(v, \nabla d(x)) = 0$ for all $v \in \mathbb{R}^3$. -/
theorem hessian_norm_grad_eq_one_apply_grad
    {d : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hd : ContDiffAt ℝ 2 d x) (hunit : ∀ᶠ y in 𝓝 x, ‖∇ d y‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ d) x v (∇ d x) = 0 := by
  have hev_sq : ∀ᶠ y in 𝓝 x, ‖∇ d y‖ ^ 2 = (1 : ℝ) :=
    hunit.mono fun y hy ↦ by rw [hy, one_pow]
  have hd_diff1 : ContDiffAt ℝ 1 (fderiv ℝ d) x := hd.fderiv_right (m := 1) (by norm_num)
  have hgrad_diff : ContDiffAt ℝ 1 (∇ d) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.contDiffAt.comp x hd_diff1
  have h1 := (hasStrictFDerivAt_norm_sq (∇ d x)).hasFDerivAt
  have h2 : HasFDerivAt (∇ d) (fderiv ℝ (∇ d) x) x :=
    (hgrad_diff.differentiableAt one_ne_zero).hasFDerivAt
  have hsq_deriv : HasFDerivAt (fun y ↦ ‖∇ d y‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (∇ d x)).comp (fderiv ℝ (∇ d) x)) x := by
    simpa [Function.comp_def] using h1.comp x h2
  have hconst_deriv : HasFDerivAt (fun y ↦ ‖∇ d y‖ ^ 2) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hev_sq
  have hzero_map := hsq_deriv.unique hconst_deriv
  have hzero_v := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L v) hzero_map
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, zero_apply, nsmul_eq_mul, Nat.cast_ofNat,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hzero_v
  have hgrad_fd : fderiv ℝ (∇ d) x v =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ (fderiv ℝ d) x v) := by
    have hdual_deriv : HasFDerivAt (∇ d)
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap).comp
          (fderiv ℝ (fderiv ℝ d) x)) x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.hasFDerivAt.comp x
        (hd_diff1.differentiableAt one_ne_zero).hasFDerivAt
    rw [hdual_deriv.fderiv]
    rfl
  have hcomm : ⟪∇ d x, fderiv ℝ (∇ d) x v⟫_ℝ = ⟪fderiv ℝ (∇ d) x v, ∇ d x⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, hgrad_fd, InnerProductSpace.toDual_symm_apply] at hzero_v
  exact hzero_v

/-- **Section 9 curved-surface normal-coordinate Laplacian derivation** (`main.tex:1114-1121`):
for any smooth normal depth function $d : \mathbb{R}^3 \to \mathbb{R}$ satisfying
$\|\nabla d(x)\| = 1$ and $\Delta d(x) = -2H$ near a boundary of mean curvature $H$, and any $C^2$
depth profile $f$, the 3D screened-Poisson operator $(\Delta - c)(f \circ d)$ equals the
normal-coordinate operator `normalCoordDiffusionOp H c f (d x) = f''(d x) - 2 H f'(d x) - c f(d x)`.
-/
theorem normalCoord_laplacian_eq {d : EuclideanSpace ℝ (Fin 3) → ℝ} {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {H c : ℝ}
    (hd : ContDiffAt ℝ 2 d x) (hf : ContDiffAt ℝ 2 f (d x))
    (hnorm : ‖∇ d x‖ = 1) (hlap : Δ d x = -2 * H) :
    Δ (fun y ↦ f (d y)) x - c * f (d x) = normalCoordDiffusionOp H c f (d x) := by
  have hcomp := hf.laplacian_comp hd
  rw [hnorm, one_pow, mul_one, hlap] at hcomp
  rw [normalCoordDiffusionOp_def, show (fun y ↦ f (d y)) = f ∘ d from rfl, hcomp]
  ring

/-- **Sphere depth witness for the curvature-perturbed operator**: for a ball of radius $R$ with
inward normal depth $d(y) = R - \|y\|$, at any $x \ne 0$ we have $\|\nabla d(x)\| = 1$ and
$\Delta d(x) = -2/\|x\|$ (on $\partial B(0, R)$, mean curvature $H = 1/R$), so
$(\Delta - c)(f \circ d)(x) = (\partial_z^2 - 2H\,\partial_z - c)f(d(x))$. -/
theorem normalCoord_sphere_depth_laplacian {R c : ℝ} {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f (R - ‖x‖)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (R - ‖y‖)) x - c * f (R - ‖x‖) =
      normalCoordDiffusionOp (1 / ‖x‖) c f (R - ‖x‖) := by
  let d : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ R - ‖y‖
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x := by
    have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) =
        Real.sqrt ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
      ext y; exact (Real.sqrt_sq (norm_nonneg y)).symm
    rw [hnorm_eq]
    exact ((Real.contDiffAt_sqrt (n := 2) (pow_pos hx_pos 2).ne').of_le le_rfl).comp x
      (contDiff_norm_sq ℝ).contDiffAt
  have hd_cd : ContDiffAt ℝ 2 d x := contDiffAt_const.sub hnorm_cd
  have hgrad_d : ∇ d x = -(‖x‖⁻¹ • x) := by
    have hfd_d : fderiv ℝ d x = -(‖x‖⁻¹ • innerSL ℝ x) := by
      have h : HasFDerivAt d (0 - ‖x‖⁻¹ • innerSL ℝ x) x :=
        (hasFDerivAt_const R x).fun_sub (TauCeti.hasFDerivAt_norm_of_ne hx)
      rw [zero_sub] at h
      exact h.fderiv
    rw [gradient, hfd_d, map_neg, map_smul]
    congr 2
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply x
  have hnorm_grad : ‖∇ d x‖ = 1 := by
    rw [hgrad_d, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  have hlap_d : Δ d x = -2 * (1 / ‖x‖) := by
    have hcomp := laplacian_radial_three (f := fun r ↦ R - r) hx
      (contDiffAt_const.sub contDiffAt_id)
    have hd1 : deriv (fun r : ℝ ↦ R - r) ‖x‖ = -1 := by simp
    have hd2 : deriv (deriv (fun r : ℝ ↦ R - r)) ‖x‖ = 0 := by
      have hconst : deriv (fun r : ℝ ↦ R - r) = fun _ ↦ -1 := by
        ext r; simp
      rw [hconst]
      simp
    rw [show d = fun y ↦ (fun r ↦ R - r) ‖y‖ from rfl, hcomp, hd1, hd2]
    ring
  exact normalCoord_laplacian_eq hd_cd hf hnorm_grad hlap_d

end Papers.arxiv_2606_29387
