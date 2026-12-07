module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.VolumePotential

import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.SommerfeldConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Outgoing Sommerfeld Radiation Condition for Exterior 2D and 3D Volume Potentials

This module proves under standard Lean axioms that the exterior radiating volume potentials
$u(x) = \int_{B_R(0)} \Phi_k^{(d)}(x - y)\,g(y)\,dy$ ($d \in \{2, 3\}$) of any integrable source
$g \in L^1(B_R(0))$ satisfy the outgoing Sommerfeld radiation condition
`SatisfiesOutgoingRadiation d k u`.

## Main declarations

- `exteriorPotential2D`, `exteriorPotential2D_def`: exterior 2D volume potential for an
  integrable source supported in $B_R(0)$.
- `satisfiesOutgoingRadiation_exteriorPotential2D`: proof of `SatisfiesOutgoingRadiation 2 k`
  via dominated parametric Fréchet differentiation and Hankel Sommerfeld remainder bounds.
- `exteriorPotential3D`, `exteriorPotential3D_def`: exterior 3D volume potential for an
  integrable source supported in $B_R(0)$.
- `satisfiesOutgoingRadiation_exteriorPotential3D`: proof of `SatisfiesOutgoingRadiation 3 k`
  via dominated parametric Fréchet differentiation and quantitative radial derivative bounds.

## Source correspondence

- `main.tex` (Eq. (2) and lines 87--94): outgoing Sommerfeld radiation property
  of the 2D and 3D volume potential kernels $\Phi_k^{(2)}(x - y) = (i / 4) H_0^{(1)}(k \|x - y\|)$
  and $\Phi_k^{(3)}(x - y) = e^{i k \|x - y\|} / (4\pi \|x - y\|)$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Real RealInnerProductSpace Topology

namespace Papers.arxiv_2610_23428

private theorem hasFDerivAt_norm_euclidean {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnz.ne'
  have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).sqrt hsq
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ √(‖w‖ ^ 2)) = fun w ↦ ‖w‖ :=
    funext fun w ↦ Real.sqrt_sq (norm_nonneg w)
  have hclm : (1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z) = ‖z‖⁻¹ • innerSL ℝ z := by
    ext v
    simp only [smul_apply, smul_eq_mul, Real.sqrt_sq hnz.le, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hnz.ne']
  rwa [heq, hclm] at hd

private def helmholtzScalar3D (k : ℝ) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)

private def helmholtzScalar3DDeriv (k : ℝ) (r : ℝ) : ℂ :=
  helmholtzScalar3D k r * (Complex.I * (k : ℂ) - ((r : ℂ))⁻¹)

private theorem helmholtzFundSol3D_eq_scalar (k : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    helmholtzFundSol3D k z = helmholtzScalar3D k ‖z‖ := by
  rw [helmholtzFundSol3D_def, helmholtzScalar3D]

private theorem hasDerivAt_helmholtzScalar3D (k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (helmholtzScalar3D k) (helmholtzScalar3DDeriv k r) r := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpi_ne : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hden_ne : (4 * (Real.pi : ℂ) * (r : ℂ)) ≠ 0 := mul_ne_zero hpi_ne hr_ne
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ))
      (Complex.I * (k : ℂ)) r := by
    simpa [mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (Complex.I * (k : ℂ))
  have hnum : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ))) r := by
    simpa [mul_comm] using hlin.cexp
  have hden : HasDerivAt (fun s : ℝ ↦ (4 * (Real.pi : ℂ) * (s : ℂ))) (4 * (Real.pi : ℂ)) r := by
    simpa [mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (4 * (Real.pi : ℂ))
  have hq := hnum.div hden hden_ne
  have hfn : ((fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ))) /
      (fun s : ℝ ↦ (4 * (Real.pi : ℂ) * (s : ℂ)))) = helmholtzScalar3D k := by
    ext s; simp [helmholtzScalar3D]
  rw [hfn] at hq
  refine hq.congr_deriv ?_
  dsimp only [helmholtzScalar3DDeriv, helmholtzScalar3D]
  push_cast; field_simp [hr_ne, hpi_ne, hden_ne]

private theorem hasFDerivAt_helmholtzFundSol3D_sub (k : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ helmholtzFundSol3D k (w - y))
      (helmholtzScalar3DDeriv k ‖x - y‖ •
        ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)) x := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_ne
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - y‖)
      (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x := by
    have hcomp := (hasFDerivAt_norm_euclidean hsub_ne).comp x hsub
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hderC := (hasDerivAt_helmholtzScalar3D k hnr_pos).hasFDerivAt
  have h1 := hderC.comp x hnorm
  have hfn : (helmholtzScalar3D k ∘ fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - y‖) =
      fun w ↦ helmholtzFundSol3D k (w - y) :=
    funext fun w ↦ (helmholtzFundSol3D_eq_scalar k (w - y)).symm
  rw [hfn] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, Complex.real_smul,
    smul_eq_mul, mul_comm, one_mul]

private theorem norm_helmholtzScalar3D (k : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖helmholtzScalar3D k r‖ = (4 * Real.pi * r)⁻¹ := by
  rw [helmholtzScalar3D, norm_div]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := by
    have h : Complex.I * (k : ℂ) * (r : ℂ) = Complex.ofReal (k * r) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hr), one_div]

private theorem norm_helmholtzScalar3DDeriv_le {k : ℝ} (hk : 0 ≤ k) {r : ℝ} (hr : 0 < r) :
    ‖helmholtzScalar3DDeriv k r‖ ≤ (k + r⁻¹) / (4 * Real.pi * r) := by
  rw [helmholtzScalar3DDeriv, norm_mul, norm_helmholtzScalar3D k hr.le]
  have hsub : ‖Complex.I * (k : ℂ) - ((r : ℂ))⁻¹‖ ≤ k + r⁻¹ := by
    calc ‖Complex.I * (k : ℂ) - ((r : ℂ))⁻¹‖
        ≤ ‖Complex.I * (k : ℂ)‖ + ‖((r : ℂ))⁻¹‖ := norm_sub_le _ _
      _ = k + r⁻¹ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hk, Real.norm_of_nonneg hr.le]
  calc (4 * Real.pi * r)⁻¹ * ‖Complex.I * (k : ℂ) - ((r : ℂ))⁻¹‖
      ≤ (4 * Real.pi * r)⁻¹ * (k + r⁻¹) := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = (k + r⁻¹) / (4 * Real.pi * r) := by rw [div_eq_mul_inv, mul_comm]

private theorem norm_unitProjection_diff_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ≠ 0) (hxy : x ≠ y) :
    let d_vec := x - y
    |‖d_vec‖⁻¹ * ⟪d_vec, ‖x‖⁻¹ • x⟫_ℝ - 1| ≤ 2 * ‖y‖ / ‖d_vec‖ := by
  intro d
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hid : ‖d‖⁻¹ * ⟪d, ‖x‖⁻¹ • x⟫_ℝ - 1 = (⟪d, x⟫_ℝ - ‖d‖ * ‖x‖) / (‖d‖ * ‖x‖) := by
    rw [inner_smul_right]; field_simp [hd_pos.ne', hx_pos.ne']
  have hnum : |⟪d, x⟫_ℝ - ‖d‖ * ‖x‖| ≤ 2 * ‖y‖ * ‖x‖ := by
    have hsplit : ⟪d, x⟫_ℝ - ‖d‖ * ‖x‖ = (‖x‖ - ‖d‖) * ‖x‖ - ⟪y, x⟫_ℝ := by
      dsimp only [d]; rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [hsplit]
    have htri : |‖x‖ - ‖d‖| ≤ ‖y‖ := by
      have h1 : ‖x‖ - ‖x - y‖ ≤ ‖y‖ := by
        calc ‖x‖ - ‖x - y‖ ≤ ‖x - (x - y)‖ := norm_sub_norm_le x (x - y)
          _ = ‖y‖ := by rw [sub_sub_cancel]
      have h2 : ‖x - y‖ - ‖x‖ ≤ ‖y‖ := by
        calc ‖x - y‖ - ‖x‖ ≤ ‖(x - y) - x‖ := norm_sub_norm_le (x - y) x
          _ = ‖-y‖ := by rw [sub_sub_cancel_left]
          _ = ‖y‖ := norm_neg y
      exact abs_le.mpr ⟨by dsimp only [d]; linarith, by dsimp only [d]; linarith⟩
    calc |(‖x‖ - ‖d‖) * ‖x‖ - ⟪y, x⟫_ℝ|
        ≤ |(‖x‖ - ‖d‖) * ‖x‖| + |⟪y, x⟫_ℝ| := abs_sub _ _
      _ = |‖x‖ - ‖d‖| * ‖x‖ + |⟪y, x⟫_ℝ| := by rw [abs_mul, abs_of_pos hx_pos]
      _ ≤ ‖y‖ * ‖x‖ + ‖y‖ * ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right htri hx_pos.le) (abs_real_inner_le_norm y x)
      _ = 2 * ‖y‖ * ‖x‖ := by ring
  rw [hid, abs_div, abs_of_pos (mul_pos hd_pos hx_pos)]
  calc |⟪d, x⟫_ℝ - ‖d‖ * ‖x‖| / (‖d‖ * ‖x‖)
      ≤ (2 * ‖y‖ * ‖x‖) / (‖d‖ * ‖x‖) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 2 * ‖y‖ / ‖d‖ := by field_simp [hd_pos.ne', hx_pos.ne']

private theorem norm_sommerfeldKernelError_le {k R : ℝ} (hk : 0 < k) (_hR : 0 < R)
    {x y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < R) (hx : 2 * R < ‖x‖) :
    let F' := helmholtzScalar3DDeriv k ‖x - y‖ •
      ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)
    ‖F' (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * helmholtzFundSol3D k (x - y)‖ ≤
      ((2 * k * R + 1) / Real.pi) / ‖x‖ ^ 2 := by
  intro F'
  have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hd_half : ‖x‖ / 2 < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
  have hd_pos : 0 < ‖x - y‖ := lt_trans (half_pos hx_pos) hd_half
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
  set α : ℝ := ‖x - y‖⁻¹ * ⟪x - y, ‖x‖⁻¹ • x⟫_ℝ
  have happ : F' (‖x‖⁻¹ • x) = helmholtzScalar3DDeriv k ‖x - y‖ * (α : ℂ) := by
    simp only [F', smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      Complex.real_smul, smul_eq_mul, mul_one, α]
  have halg : F' (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * helmholtzFundSol3D k (x - y) =
      helmholtzFundSol3D k (x - y) *
        (Complex.I * (k : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α : ℂ) / (‖x - y‖ : ℂ))) := by
    rw [happ, helmholtzScalar3DDeriv, ← helmholtzFundSol3D_eq_scalar]; push_cast; ring
  have hα_abs : |α| ≤ 1 := by
    dsimp only [α]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    have hcs := abs_real_inner_le_norm (x - y) (‖x‖⁻¹ • x)
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    rw [hu, mul_one] at hcs
    exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hd_pos.le)).trans_eq
      (inv_mul_cancel₀ hd_pos.ne')
  have hα_diff : |α - 1| ≤ 2 * R / ‖x - y‖ :=
    (norm_unitProjection_diff_le hx_ne hxy).trans
      (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
  have hfactor : ‖Complex.I * (k : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α : ℂ) / (‖x - y‖ : ℂ))‖ ≤
      (2 * k * R + 1) / ‖x - y‖ := by
    calc ‖Complex.I * (k : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α : ℂ) / (‖x - y‖ : ℂ))‖
        ≤ ‖Complex.I * (k : ℂ) * ((α - 1 : ℝ) : ℂ)‖ + ‖(α : ℂ) / (‖x - y‖ : ℂ)‖ :=
          norm_sub_le _ _
      _ = k * |α - 1| + |α| / ‖x - y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hk.le, Complex.norm_real, Real.norm_eq_abs, norm_div,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
      _ ≤ k * (2 * R / ‖x - y‖) + 1 / ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hα_diff hk.le)
            (div_le_div_of_nonneg_right hα_abs hd_pos.le)
      _ = (2 * k * R + 1) / ‖x - y‖ := by ring
  rw [halg, norm_mul, norm_helmholtzFundSol3D]
  have hd_sq : (‖x‖ / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hd_half.le 2
  calc (4 * Real.pi * ‖x - y‖)⁻¹ *
        ‖Complex.I * (k : ℂ) * ((α - 1 : ℝ) : ℂ) - ((α : ℂ) / (‖x - y‖ : ℂ))‖
      ≤ (4 * Real.pi * ‖x - y‖)⁻¹ * ((2 * k * R + 1) / ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (2 * k * R + 1) / (4 * Real.pi * ‖x - y‖ ^ 2) := by
        field_simp [hd_pos.ne', Real.pi_ne_zero]
    _ ≤ (2 * k * R + 1) / (4 * Real.pi * (‖x‖ / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hd_sq (by positivity))
    _ = ((2 * k * R + 1) / Real.pi) / ‖x‖ ^ 2 := by
        field_simp [hx_pos.ne', Real.pi_ne_zero]
        norm_num

/-- Exterior three-dimensional radiating potential
$u(x) = \int_{B_R(0)} \Phi_k^{(3)}(x - y)\,g(y)\,dy$. -/
def exteriorPotential3D (k R : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y, helmholtzFundSol3D k (x - y) * g y ∂measureBall 3 R

/-- Unfolding identity for `exteriorPotential3D`. -/
theorem exteriorPotential3D_def (k R : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    exteriorPotential3D k R g x = ∫ y, helmholtzFundSol3D k (x - y) * g y ∂measureBall 3 R := by
  rw [exteriorPotential3D]

/-- Every 3D radiating volume potential of an integrable source $g \in L^1(B_R)$ satisfies the
outgoing Sommerfeld radiation condition `SatisfiesOutgoingRadiation 3 k`. -/
theorem satisfiesOutgoingRadiation_exteriorPotential3D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Integrable g (measureBall 3 R)) :
    SatisfiesOutgoingRadiation 3 k (exteriorPotential3D k R g) := by
  let μ := measureBall 3 R
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x y ↦ helmholtzFundSol3D k (x - y) * g y
  let F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :=
    fun x y ↦ (helmholtzScalar3DDeriv k ‖x - y‖ * g y) •
      ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)
  have hmem_ball : ∀ᵐ y ∂μ, ‖y‖ < R := by
    have hm : ∀ᵐ y ∂measureBall 3 R, y ∈ domainBall 3 R := by
      rw [measureBall_def]; exact ae_restrict_mem (measurableSet_domainBall 3 R)
    exact hm.mono fun y hy ↦ mem_domainBall_iff.mp hy
  have hclm_norm : ∀ x y : EuclideanSpace ℝ (Fin 3), x ≠ y →
      ‖ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)‖ ≤ 1 := by
    intro x y hxy
    have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_one, mul_one, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hd_pos), one_mul]
    calc ‖x - y‖⁻¹ * |⟪x - y, v⟫_ℝ|
        ≤ ‖x - y‖⁻¹ * (‖x - y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - y) v) (inv_nonneg.mpr hd_pos.le)
      _ = ‖v‖ := inv_mul_cancel_left₀ hd_pos.ne' ‖v‖
  have hhasFDeriv : ∀ x : EuclideanSpace ℝ (Fin 3), 2 * R < ‖x‖ →
      HasFDerivAt (exteriorPotential3D k R g) (∫ y, F' x y ∂μ) x ∧
        Integrable (F x) μ ∧ Integrable (F' x) μ := by
    intro x₀ hx₀
    let ε : ℝ := (‖x₀‖ - 2 * R) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let s : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball x₀ ε
    have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hε
    have hx_gt : ∀ x ∈ s, 2 * R < ‖x‖ := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have htri := norm_sub_norm_le x₀ (x₀ - x)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      dsimp only [ε] at hx; linarith
    have hd_lower : ∀ x ∈ s, ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < R → R < ‖x - y‖ := by
      intro x hx y hy; have hx2R := hx_gt x hx; linarith [norm_sub_norm_le x y]
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
      Filter.Eventually.of_forall fun x ↦
        (((measurable_helmholtzFundSol3D k).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable).mul
            hg.aestronglyMeasurable
    have hF_int : Integrable (F x₀) μ := by
      refine (hg.norm.const_mul (4 * Real.pi * R)⁻¹).mono'
        ((((measurable_helmholtzFundSol3D k).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable).mul
            hg.aestronglyMeasurable) ?_
      filter_upwards [hmem_ball] with y hy
      have hdR : R < ‖x₀ - y‖ := hd_lower x₀ (mem_ball_self hε) y hy
      rw [norm_mul, norm_helmholtzFundSol3D]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hdR.le (by positivity)))
        (norm_nonneg _)
    let C₀ : ℝ := (k + R⁻¹) / (4 * Real.pi * R)
    have hF'_meas : AEStronglyMeasurable (F' x₀) μ := by
      have hcont_clm : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            helmholtzScalar3DDeriv k ‖x₀ - y‖ •
              ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ))
          (domainBall 3 R) := by
        intro y hy
        rw [mem_domainBall_iff] at hy
        have hd_pos : 0 < ‖x₀ - y‖ := lt_trans hR (hd_lower x₀ (mem_ball_self hε) y hy)
        have hsub_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ x₀ - w) y :=
          (continuous_const.sub continuous_id).continuousAt
        have hnorm_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖x₀ - w‖) y :=
          (continuous_norm.continuousAt (x := x₀ - y)).comp (f := fun w ↦ x₀ - w) hsub_cont
        have hd_der : ContinuousAt (helmholtzScalar3DDeriv k) ‖x₀ - y‖ := by
          unfold helmholtzScalar3DDeriv helmholtzScalar3D
          have h1 : ContinuousAt
              (fun r : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) ‖x₀ - y‖ :=
            (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal)).continuousAt
          have h2 : ContinuousAt (fun r : ℝ ↦ ((4 * Real.pi * r : ℝ) : ℂ)) ‖x₀ - y‖ :=
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousAt
          have h2_ne : ((4 * Real.pi * ‖x₀ - y‖ : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by positivity)
          have h3 : ContinuousAt
              (fun r : ℝ ↦ Complex.I * (k : ℂ) - ((r : ℂ))⁻¹) ‖x₀ - y‖ :=
            continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.inv₀
              (Complex.ofReal_ne_zero.mpr hd_pos.ne'))
          exact (h1.div h2 h2_ne).mul h3
        have hscal_cont : ContinuousAt
            (fun w : EuclideanSpace ℝ (Fin 3) ↦ helmholtzScalar3DDeriv k ‖x₀ - w‖) y :=
          hd_der.comp (f := fun w ↦ ‖x₀ - w‖) hnorm_cont
        have hinner_cont : ContinuousAt
            (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖x₀ - w‖⁻¹ • innerSL ℝ (x₀ - w)) y :=
          (hnorm_cont.inv₀ hd_pos.ne').smul ((innerSL ℝ).continuous.continuousAt.comp hsub_cont)
        have hsmulR_cont : ContinuousAt
            (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
              ContinuousLinearMap.smulRight L (1 : ℂ)) (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) :=
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℂ).flip (1 : ℂ)
            |>.continuous.continuousAt
        exact (hscal_cont.smul (ContinuousAt.comp hsmulR_cont hinner_cont)).continuousWithinAt
      have hmeas_dom : AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin 3) ↦
            helmholtzScalar3DDeriv k ‖x₀ - y‖ •
              ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ)) μ := by
        rw [show μ = volume.restrict (domainBall 3 R) from measureBall_def 3 R]
        exact hcont_clm.aestronglyMeasurable (measurableSet_domainBall 3 R)
      have hF'_eq : F' x₀ = fun y ↦ g y • (helmholtzScalar3DDeriv k ‖x₀ - y‖ •
          ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ)) := by
        ext y v; simp only [F', smul_apply, smul_eq_mul]; ring
      rw [hF'_eq]
      exact hg.aestronglyMeasurable.smul hmeas_dom
    have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F' x y‖ ≤ C₀ * ‖g y‖ := by
      filter_upwards [hmem_ball] with y hy x hx
      have hdR : R < ‖x - y‖ := hd_lower x hx y hy
      have hd_pos : 0 < ‖x - y‖ := lt_trans hR hdR
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
      have hsd : ‖helmholtzScalar3DDeriv k ‖x - y‖‖ ≤ C₀ :=
        (norm_helmholtzScalar3DDeriv_le hk.le hd_pos).trans
          (div_le_div₀ (by positivity)
            (add_le_add_right (inv_anti₀ hR hdR.le) k) (by positivity)
            (mul_le_mul_of_nonneg_left hdR.le (by positivity)))
      calc ‖F' x y‖
          = ‖helmholtzScalar3DDeriv k ‖x - y‖ * g y‖ *
              ‖ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)‖ :=
            norm_smul _ _
        _ ≤ (C₀ * ‖g y‖) * 1 :=
            mul_le_mul (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hsd (norm_nonneg _))
              (hclm_norm x y hxy) (norm_nonneg _) (by positivity)
        _ = C₀ * ‖g y‖ := mul_one _
    have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ s, HasFDerivAt (F · y) (F' x y) x := by
      filter_upwards [hmem_ball] with y hy x hx
      have hd_pos : 0 < ‖x - y‖ := lt_trans hR (hd_lower x hx y hy)
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
      have hd1 := (hasFDerivAt_helmholtzFundSol3D_sub k hxy).mul_const (g y)
      refine hd1.congr_fderiv ?_
      ext v; simp only [F', smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
    have hF'_int : Integrable (F' x₀) μ :=
      (hg.norm.const_mul C₀).mono' hF'_meas (h_bound.mono fun y hy ↦ hy x₀ (mem_ball_self hε))
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
      hF'_meas h_bound (hg.norm.const_mul C₀) h_diff
    have hext_eq : (fun x ↦ ∫ y, F x y ∂μ) = exteriorPotential3D k R g :=
      funext fun x ↦ (exteriorPotential3D_def k R g x).symm
    rw [hext_eq] at hparam
    exact ⟨hparam, hF_int, hF'_int⟩
  have hev_gt : ∀ᶠ x : EuclideanSpace ℝ (Fin 3) in cocompact (EuclideanSpace ℝ (Fin 3)),
      2 * R < ‖x‖ := tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (2 * R))
  rw [satisfiesOutgoingRadiation_def]
  refine ⟨hev_gt.mono fun x hx ↦ (hhasFDeriv x hx).1.differentiableAt, ?_⟩
  let K : ℝ := ((2 * k * R + 1) / Real.pi) * ∫ y, ‖g y‖ ∂μ
  refine squeeze_zero_norm' (a := fun x : EuclideanSpace ℝ (Fin 3) ↦ K * ‖x‖⁻¹) ?_ ?_
  · filter_upwards [hev_gt] with x hx
    obtain ⟨hfd, hF_int, hF'_int⟩ := hhasFDeriv x hx
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx
    have hrpow : ‖x‖ ^ ((((3 : ℕ) : ℝ) - 1) / 2) = ‖x‖ := by
      rw [show (((3 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) by norm_num, Real.rpow_one]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)),
      hrpow, hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int (‖x‖⁻¹ • x),
      exteriorPotential3D_def, ← integral_const_mul]
    have hsub_int : (∫ y, F' x y (‖x‖⁻¹ • x) ∂μ) -
          (∫ y, Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y) ∂μ) =
        ∫ y, (F' x y (‖x‖⁻¹ • x) -
          Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)) ∂μ :=
      (integral_sub ((ContinuousLinearMap.apply ℝ ℂ (‖x‖⁻¹ • x)).integrable_comp hF'_int)
        (hF_int.const_mul (Complex.I * (k : ℂ)))).symm
    change ‖x‖ * ‖(∫ y, F' x y (‖x‖⁻¹ • x) ∂μ) -
        (∫ y, Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y) ∂μ)‖ ≤ K * ‖x‖⁻¹
    rw [hsub_int]
    let C_x : ℝ := ((2 * k * R + 1) / Real.pi) / ‖x‖ ^ 2
    have hpt_bd : ∀ᵐ y ∂μ,
        ‖F' x y (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)‖ ≤
          C_x * ‖g y‖ := by
      filter_upwards [hmem_ball] with y hy
      let L_xy := helmholtzScalar3DDeriv k ‖x - y‖ •
        ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)
      have hfactor_g :
          F' x y (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y) =
            (L_xy (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * helmholtzFundSol3D k (x - y)) * g y := by
        simp only [F', L_xy, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
      rw [hfactor_g, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sommerfeldKernelError_le hk hR hy hx) (norm_nonneg _)
    have hint_bd :
        ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
            Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)) ∂μ‖ ≤
          C_x * ∫ y, ‖g y‖ ∂μ := by
      calc ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
              Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)) ∂μ‖
          ≤ ∫ y, ‖F' x y (‖x‖⁻¹ • x) -
              Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, C_x * ‖g y‖ ∂μ :=
            integral_mono_ae
              (((ContinuousLinearMap.apply ℝ ℂ (‖x‖⁻¹ • x)).integrable_comp hF'_int).sub
                (hF_int.const_mul (Complex.I * (k : ℂ)))).norm
              (hg.norm.const_mul C_x) hpt_bd
        _ = C_x * ∫ y, ‖g y‖ ∂μ := integral_const_mul C_x _
    calc ‖x‖ * ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
            Complex.I * (k : ℂ) * (helmholtzFundSol3D k (x - y) * g y)) ∂μ‖
        ≤ ‖x‖ * (C_x * ∫ y, ‖g y‖ ∂μ) := mul_le_mul_of_nonneg_left hint_bd hx_pos.le
      _ = K * ‖x‖⁻¹ := by
          dsimp only [C_x, K]; field_simp [hx_pos.ne', Real.pi_ne_zero]
  · have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖⁻¹)
        (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) :=
      tendsto_norm_cocompact_atTop.inv_tendsto_atTop
    simpa only [mul_zero] using hinv.const_mul K

/-! ### Exterior 2D Volume Potential and Hankel Sommerfeld Radiation Condition -/

private theorem hasDerivAt_hankelH1Int_zero {r : ℝ} (hr : 0 < r) :
    HasDerivAt (Complex.hankelH1Int 0) (-Complex.hankelH1Int 1 r) r := by
  simpa using Complex.hasDerivAt_hankelH1Int 0 hr

private theorem deriv_hankelH1Int_zero {r : ℝ} (hr : 0 < r) :
    deriv (Complex.hankelH1Int 0) r = -Complex.hankelH1Int 1 r := by
  simpa using Complex.deriv_hankelH1Int 0 hr

private theorem hasFDerivAt_helmholtzFundSol2D_sub {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ helmholtzFundSol2D k (w - y))
      (((Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x - y‖))) •
        ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)) x := by
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnr_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr hsub_ne
  have hkr_pos : 0 < k * ‖x - y‖ := mul_pos hk hnr_pos
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - y‖)
      (‖x - y‖⁻¹ • innerSL ℝ (x - y)) x := by
    have hcomp := (hasFDerivAt_norm_euclidean hsub_ne).comp x hsub
    simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
  have hscale : HasDerivAt (fun r : ℝ ↦ k * r) k ‖x - y‖ := by
    simpa using (hasDerivAt_id ‖x - y‖).const_mul k
  have hhankel : HasDerivAt (fun r : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 r)
      ((Complex.I / 4) * (-Complex.hankelH1Int 1 (k * ‖x - y‖))) (k * ‖x - y‖) :=
    (hasDerivAt_hankelH1Int_zero hkr_pos).const_mul (Complex.I / 4)
  have hscal : HasDerivAt (fun r : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * r))
      (k • ((Complex.I / 4) * (-Complex.hankelH1Int 1 (k * ‖x - y‖)))) ‖x - y‖ :=
    hhankel.scomp ‖x - y‖ hscale
  have h1 := hscal.hasFDerivAt.comp x hnorm
  have hfn : ((fun r : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 (k * r)) ∘
      fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - y‖) =
      fun w ↦ helmholtzFundSol2D k (w - y) :=
    funext fun w ↦ (helmholtzFundSol2D_def k (w - y)).symm
  rw [hfn] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, Complex.real_smul,
    smul_eq_mul]
  ring

/-- Exterior two-dimensional radiating potential
$u(x) = \int_{B_R(0)} \Phi_k^{(2)}(x - y)\,g(y)\,dy$. -/
def exteriorPotential2D (k R : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ y, helmholtzFundSol2D k (x - y) * g y ∂measureBall 2 R

/-- Unfolding identity for `exteriorPotential2D`. -/
theorem exteriorPotential2D_def (k R : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    exteriorPotential2D k R g x = ∫ y, helmholtzFundSol2D k (x - y) * g y ∂measureBall 2 R := by
  rw [exteriorPotential2D]

/-- Every 2D radiating volume potential of an integrable source $g \in L^1(B_R)$ satisfies the
outgoing Sommerfeld radiation condition `SatisfiesOutgoingRadiation 2 k`. -/
theorem satisfiesOutgoingRadiation_exteriorPotential2D {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : Integrable g (measureBall 2 R)) :
    SatisfiesOutgoingRadiation 2 k (exteriorPotential2D k R g) := by
  obtain ⟨C₀, hC₀_pos, hH0⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  obtain ⟨C₁, hC₁_pos, hH1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 1
  obtain ⟨C₂, hC₂_nonneg, hder⟩ := Complex.exists_norm_deriv_hankelH1Int_zero_sub_I_mul_le
  let μ := measureBall 2 R
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun x y ↦ helmholtzFundSol2D k (x - y) * g y
  let F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    fun x y ↦ (((Complex.I / 4) * (k : ℂ) *
        (-Complex.hankelH1Int 1 (k * ‖x - y‖))) * g y) •
      ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)
  have hmem_ball : ∀ᵐ y ∂μ, ‖y‖ < R := by
    have hm : ∀ᵐ y ∂measureBall 2 R, y ∈ domainBall 2 R := by
      rw [measureBall_def]; exact ae_restrict_mem (measurableSet_domainBall 2 R)
    exact hm.mono fun y hy ↦ mem_domainBall_iff.mp hy
  have hclm_norm : ∀ x y : EuclideanSpace ℝ (Fin 2), x ≠ y →
      ‖ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)‖ ≤ 1 := by
    intro x y hxy
    have hd_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_one, mul_one, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hd_pos), one_mul]
    calc ‖x - y‖⁻¹ * |⟪x - y, v⟫_ℝ|
        ≤ ‖x - y‖⁻¹ * (‖x - y‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x - y) v) (inv_nonneg.mpr hd_pos.le)
      _ = ‖v‖ := inv_mul_cancel_left₀ hd_pos.ne' ‖v‖
  let R₂ : ℝ := max (2 * R) (4 / k)
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hhasFDeriv : ∀ x : EuclideanSpace ℝ (Fin 2), R₂ < ‖x‖ →
      HasFDerivAt (exteriorPotential2D k R g) (∫ y, F' x y ∂μ) x ∧
        Integrable (F x) μ ∧ Integrable (F' x) μ := by
    intro x₀ hx₀
    let ε : ℝ := (‖x₀‖ - R₂) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let s : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ ε
    have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hε
    have hx_gt : ∀ x ∈ s, R₂ < ‖x‖ := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have htri := norm_sub_norm_le x₀ (x₀ - x)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      dsimp only [ε] at hx; linarith
    have hd_lower : ∀ x ∈ s, ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < R →
        R < ‖x - y‖ ∧ 2 < k * ‖x - y‖ := by
      intro x hx y hy
      have hxR₂ := hx_gt x hx
      have hx2R : 2 * R < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hxR₂
      have hx4k : 4 / k < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hxR₂
      have hxy_half : ‖x‖ / 2 < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      refine ⟨by linarith, ?_⟩
      have hk4 : 4 < k * ‖x‖ := by linarith [(div_lt_iff₀ hk).mp hx4k]
      have hkx_half : k * (‖x‖ / 2) < k * ‖x - y‖ := mul_lt_mul_of_pos_left hxy_half hk
      linarith
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
      Filter.Eventually.of_forall fun x ↦
        (((measurable_helmholtzFundSol2D hk).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable).mul
            hg.aestronglyMeasurable
    have hF_int : Integrable (F x₀) μ := by
      refine (hg.norm.const_mul (C₀ / 4)).mono'
        ((((measurable_helmholtzFundSol2D hk).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable).mul
            hg.aestronglyMeasurable) ?_
      filter_upwards [hmem_ball] with y hy
      have hkr2 : 2 < k * ‖x₀ - y‖ := (hd_lower x₀ (mem_ball_self hε) y hy).2
      have hH : ‖Complex.hankelH1Int 0 (k * ‖x₀ - y‖)‖ ≤ C₀ := by
        have h1 := hH0 (k * ‖x₀ - y‖) (by linarith)
        have hrpow : (k * ‖x₀ - y‖) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        nlinarith [hC₀_pos]
      have hI4 : ‖Complex.I / (4 : ℂ)‖ = 1 / 4 := by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      rw [norm_mul, helmholtzFundSol2D_def, norm_mul, hI4]
      calc (1 / 4 * ‖Complex.hankelH1Int 0 (k * ‖x₀ - y‖)‖) * ‖g y‖
          ≤ (1 / 4 * C₀) * ‖g y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH (by positivity)) (norm_nonneg _)
        _ = C₀ / 4 * ‖g y‖ := by ring
    let D₀ : ℝ := (k / 4) * C₁
    have hF'_meas : AEStronglyMeasurable (F' x₀) μ := by
      have hcont_clm : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ((Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x₀ - y‖))) •
              ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ))
          (domainBall 2 R) := by
        intro y hy
        rw [mem_domainBall_iff] at hy
        have hd_pos : 0 < ‖x₀ - y‖ := lt_trans hR (hd_lower x₀ (mem_ball_self hε) y hy).1
        have hkr_pos : 0 < k * ‖x₀ - y‖ := mul_pos hk hd_pos
        have hsub_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ x₀ - w) y :=
          (continuous_const.sub continuous_id).continuousAt
        have hnorm_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖x₀ - w‖) y :=
          (continuous_norm.continuousAt (x := x₀ - y)).comp (f := fun w ↦ x₀ - w) hsub_cont
        have hkr_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ k * ‖x₀ - w‖) y :=
          continuousAt_const.mul hnorm_cont
        have hH1_cont : ContinuousAt (Complex.hankelH1Int 1) (k * ‖x₀ - y‖) :=
          (Complex.contDiffAt_hankelH1Int 1 hkr_pos).continuousAt
        have hscal_cont : ContinuousAt
            (fun w : EuclideanSpace ℝ (Fin 2) ↦
              (Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x₀ - w‖))) y :=
          continuousAt_const.mul (hH1_cont.comp (f := fun w ↦ k * ‖x₀ - w‖) hkr_cont).neg
        have hinner_cont : ContinuousAt
            (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖x₀ - w‖⁻¹ • innerSL ℝ (x₀ - w)) y :=
          (hnorm_cont.inv₀ hd_pos.ne').smul ((innerSL ℝ).continuous.continuousAt.comp hsub_cont)
        have hsmulR_cont : ContinuousAt
            (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦
              ContinuousLinearMap.smulRight L (1 : ℂ)) (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) :=
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ).flip (1 : ℂ)
            |>.continuous.continuousAt
        exact (hscal_cont.smul (ContinuousAt.comp hsmulR_cont hinner_cont)).continuousWithinAt
      have hmeas_dom : AEStronglyMeasurable
          (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ((Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x₀ - y‖))) •
              ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ)) μ := by
        rw [show μ = volume.restrict (domainBall 2 R) from measureBall_def 2 R]
        exact hcont_clm.aestronglyMeasurable (measurableSet_domainBall 2 R)
      have hF'_eq : F' x₀ = fun y ↦ g y •
          (((Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x₀ - y‖))) •
            ContinuousLinearMap.smulRight (‖x₀ - y‖⁻¹ • innerSL ℝ (x₀ - y)) (1 : ℂ)) := by
        ext y v; simp only [F', smul_apply, smul_eq_mul]; ring
      rw [hF'_eq]
      exact hg.aestronglyMeasurable.smul hmeas_dom
    have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ s, ‖F' x y‖ ≤ D₀ * ‖g y‖ := by
      filter_upwards [hmem_ball] with y hy x hx
      obtain ⟨hdR, hkr2⟩ := hd_lower x hx y hy
      have hd_pos : 0 < ‖x - y‖ := lt_trans hR hdR
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
      have hH1_bd : ‖Complex.hankelH1Int 1 (k * ‖x - y‖)‖ ≤ C₁ := by
        have h1 := hH1 (k * ‖x - y‖) (by linarith)
        have hrpow : (k * ‖x - y‖) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        nlinarith [hC₁_pos]
      have hI4k : ‖(Complex.I / 4) * (k : ℂ)‖ = k / 4 := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hk.le]
        ring
      have hscal_bd :
          ‖(Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x - y‖))‖ ≤ D₀ := by
        rw [norm_mul, norm_neg, hI4k]
        exact mul_le_mul_of_nonneg_left hH1_bd (by positivity)
      calc ‖F' x y‖
          = ‖((Complex.I / 4) * (k : ℂ) * (-Complex.hankelH1Int 1 (k * ‖x - y‖))) * g y‖ *
              ‖ContinuousLinearMap.smulRight (‖x - y‖⁻¹ • innerSL ℝ (x - y)) (1 : ℂ)‖ :=
            norm_smul _ _
        _ ≤ (D₀ * ‖g y‖) * 1 :=
            mul_le_mul (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hscal_bd (norm_nonneg _))
              (hclm_norm x y hxy) (norm_nonneg _) (by positivity)
        _ = D₀ * ‖g y‖ := mul_one _
    have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ s, HasFDerivAt (F · y) (F' x y) x := by
      filter_upwards [hmem_ball] with y hy x hx
      have hd_pos : 0 < ‖x - y‖ := lt_trans hR (hd_lower x hx y hy).1
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
      have hd1 := (hasFDerivAt_helmholtzFundSol2D_sub hk hxy).mul_const (g y)
      refine hd1.congr_fderiv ?_
      ext v; simp only [F', smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
    have hF'_int : Integrable (F' x₀) μ :=
      (hg.norm.const_mul D₀).mono' hF'_meas (h_bound.mono fun y hy ↦ hy x₀ (mem_ball_self hε))
    have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int
      hF'_meas h_bound (hg.norm.const_mul D₀) h_diff
    have hext_eq : (fun x ↦ ∫ y, F x y ∂μ) = exteriorPotential2D k R g :=
      funext fun x ↦ (exteriorPotential2D_def k R g x).symm
    rw [hext_eq] at hparam
    exact ⟨hparam, hF_int, hF'_int⟩
  have hev_gt : ∀ᶠ x : EuclideanSpace ℝ (Fin 2) in cocompact (EuclideanSpace ℝ (Fin 2)),
      R₂ < ‖x‖ := tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R₂)
  rw [satisfiesOutgoingRadiation_def]
  refine ⟨hev_gt.mono fun x hx ↦ (hhasFDeriv x hx).1.differentiableAt, ?_⟩
  let M_ker : ℝ := (k / 4) *
    (C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) + 4 * R * C₀ * (k / 2) ^ (-(1 / 2 : ℝ)))
  let K : ℝ := M_ker * ∫ y, ‖g y‖ ∂μ
  refine squeeze_zero_norm' (a := fun x : EuclideanSpace ℝ (Fin 2) ↦ K * ‖x‖⁻¹) ?_ ?_
  · filter_upwards [hev_gt] with x hx
    obtain ⟨hfd, hF_int, hF'_int⟩ := hhasFDeriv x hx
    have hx_pos : 0 < ‖x‖ := lt_trans hR₂_pos hx
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hx2R : 2 * R < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
    have hx4k : 4 / k < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
    have hk4 : 4 < k * ‖x‖ := by linarith [(div_lt_iff₀ hk).mp hx4k]
    have hrpow_half : ‖x‖ ^ ((((2 : ℕ) : ℝ) - 1) / 2) = ‖x‖ ^ (1 / 2 : ℝ) := by
      rw [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg _)),
      hrpow_half, hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int (‖x‖⁻¹ • x),
      exteriorPotential2D_def, ← integral_const_mul]
    have hsub_int : (∫ y, F' x y (‖x‖⁻¹ • x) ∂μ) -
          (∫ y, Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y) ∂μ) =
        ∫ y, (F' x y (‖x‖⁻¹ • x) -
          Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)) ∂μ :=
      (integral_sub ((ContinuousLinearMap.apply ℝ ℂ (‖x‖⁻¹ • x)).integrable_comp hF'_int)
        (hF_int.const_mul (Complex.I * (k : ℂ)))).symm
    change ‖x‖ ^ (1 / 2 : ℝ) * ‖(∫ y, F' x y (‖x‖⁻¹ • x) ∂μ) -
        (∫ y, Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y) ∂μ)‖ ≤ K * ‖x‖⁻¹
    rw [hsub_int]
    let C_x : ℝ := M_ker * ‖x‖ ^ (-(3 / 2 : ℝ))
    have hpt_bd : ∀ᵐ y ∂μ,
        ‖F' x y (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)‖ ≤
          C_x * ‖g y‖ := by
      filter_upwards [hmem_ball] with y hy
      have hd_half : ‖x‖ / 2 < ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hd_pos : 0 < ‖x - y‖ := lt_trans (half_pos hx_pos) hd_half
      have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hd_pos)
      have hkr_lo : k * (‖x‖ / 2) < k * ‖x - y‖ := mul_lt_mul_of_pos_left hd_half hk
      have hkr2 : 2 < k * ‖x - y‖ := by linarith
      have hkr_pos : 0 < k * ‖x - y‖ := by linarith
      set α : ℝ := ‖x - y‖⁻¹ * ⟪x - y, ‖x‖⁻¹ • x⟫_ℝ
      have hα_abs : |α| ≤ 1 := by
        dsimp only [α]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
        have hcs := abs_real_inner_le_norm (x - y) (‖x‖⁻¹ • x)
        have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
        rw [hu, mul_one] at hcs
        exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hd_pos.le)).trans_eq
          (inv_mul_cancel₀ hd_pos.ne')
      have hα_diff : |α - 1| ≤ 4 * R / ‖x‖ := by
        calc |α - 1| ≤ 2 * ‖y‖ / ‖x - y‖ := norm_unitProjection_diff_le hx_ne hxy
          _ ≤ 2 * R / ‖x - y‖ := div_le_div_of_nonneg_right (by linarith) hd_pos.le
          _ ≤ 2 * R / (‖x‖ / 2) :=
              div_le_div_of_nonneg_left (by positivity) (half_pos hx_pos) hd_half.le
          _ = 4 * R / ‖x‖ := by ring
      have hfactor_g :
          F' x y (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y) =
            ((Complex.I / 4) * (k : ℂ) *
              ((α : ℂ) * (deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                  Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)) +
                ((α - 1 : ℝ) : ℂ) * (Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)))) * g y := by
        simp only [F', smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          Complex.real_smul, smul_eq_mul, mul_one, helmholtzFundSol2D_def,
          deriv_hankelH1Int_zero hkr_pos, α]
        push_cast; ring
      have hder_bd : ‖deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
            Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)‖ ≤
          C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
        have h1 := hder (k * ‖x - y‖) hkr2.le
        have hrpow : (k * ‖x - y‖) ^ (-(3 / 2 : ℝ)) ≤ ((k / 2) * ‖x‖) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        rw [Real.mul_rpow (by positivity) hx_pos.le] at hrpow
        calc ‖deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)‖
            ≤ C₂ * (k * ‖x - y‖) ^ (-(3 / 2 : ℝ)) := h1
          _ ≤ C₂ * ((k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow hC₂_nonneg
          _ = C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by ring
      have hH0_bd : ‖Complex.hankelH1Int 0 (k * ‖x - y‖)‖ ≤
          C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        have h1 := hH0 (k * ‖x - y‖) (by linarith)
        have hrpow : (k * ‖x - y‖) ^ (-(1 / 2 : ℝ)) ≤ ((k / 2) * ‖x‖) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        rw [Real.mul_rpow (by positivity) hx_pos.le] at hrpow
        calc ‖Complex.hankelH1Int 0 (k * ‖x - y‖)‖
            ≤ C₀ * (k * ‖x - y‖) ^ (-(1 / 2 : ℝ)) := h1
          _ ≤ C₀ * ((k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow hC₀_pos.le
          _ = C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by ring
      have hterm1 : ‖(α : ℂ) * (deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
            Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖))‖ ≤
          C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |α| * ‖deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)‖
            ≤ 1 * (C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul hα_abs hder_bd (norm_nonneg _) zero_le_one
          _ = C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := one_mul _
      have hterm2 : ‖((α - 1 : ℝ) : ℂ) *
            (Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖))‖ ≤
          4 * R * C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
        have hrpow_combine : ‖x‖⁻¹ * ‖x‖ ^ (-(1 / 2 : ℝ)) = ‖x‖ ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
          norm_num
        calc |α - 1| * ‖Complex.hankelH1Int 0 (k * ‖x - y‖)‖
            ≤ (4 * R / ‖x‖) * (C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul hα_diff hH0_bd (norm_nonneg _) (by positivity)
          _ = 4 * R * C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * (‖x‖⁻¹ * ‖x‖ ^ (-(1 / 2 : ℝ))) := by ring
          _ = 4 * R * C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
              rw [hrpow_combine]
      have hI4k : ‖(Complex.I / 4) * (k : ℂ)‖ = k / 4 := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hk.le]
        ring
      have hker : ‖(Complex.I / 4) * (k : ℂ) *
            ((α : ℂ) * (deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)) +
              ((α - 1 : ℝ) : ℂ) * (Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)))‖ ≤ C_x := by
        rw [norm_mul, hI4k]
        calc (k / 4) * ‖(α : ℂ) * (deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖)) +
              ((α - 1 : ℝ) : ℂ) * (Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖))‖
            ≤ (k / 4) * (‖(α : ℂ) * (deriv (Complex.hankelH1Int 0) (k * ‖x - y‖) -
                  Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖))‖ +
                ‖((α - 1 : ℝ) : ℂ) * (Complex.I * Complex.hankelH1Int 0 (k * ‖x - y‖))‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ ≤ (k / 4) * (C₂ * (k / 2) ^ (-(3 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ)) +
                4 * R * C₀ * (k / 2) ^ (-(1 / 2 : ℝ)) * ‖x‖ ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
          _ = C_x := by dsimp only [C_x, M_ker]; ring
      rw [hfactor_g, norm_mul]
      exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)
    have hint_bd :
        ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
            Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)) ∂μ‖ ≤
          C_x * ∫ y, ‖g y‖ ∂μ := by
      calc ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
              Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)) ∂μ‖
          ≤ ∫ y, ‖F' x y (‖x‖⁻¹ • x) -
              Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, C_x * ‖g y‖ ∂μ :=
            integral_mono_ae
              (((ContinuousLinearMap.apply ℝ ℂ (‖x‖⁻¹ • x)).integrable_comp hF'_int).sub
                (hF_int.const_mul (Complex.I * (k : ℂ)))).norm
              (hg.norm.const_mul C_x) hpt_bd
        _ = C_x * ∫ y, ‖g y‖ ∂μ := integral_const_mul C_x _
    have hrpow_prod : ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) = ‖x‖⁻¹ := by
      rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    calc ‖x‖ ^ (1 / 2 : ℝ) * ‖∫ y, (F' x y (‖x‖⁻¹ • x) -
            Complex.I * (k : ℂ) * (helmholtzFundSol2D k (x - y) * g y)) ∂μ‖
        ≤ ‖x‖ ^ (1 / 2 : ℝ) * (C_x * ∫ y, ‖g y‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hint_bd (Real.rpow_nonneg hx_pos.le _)
      _ = K * (‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) := by
          dsimp only [C_x, K]; ring
      _ = K * ‖x‖⁻¹ := by rw [hrpow_prod]
  · have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) :=
      tendsto_norm_cocompact_atTop.inv_tendsto_atTop
    simpa only [mul_zero] using hinv.const_mul K

end Papers.arxiv_2610_23428
