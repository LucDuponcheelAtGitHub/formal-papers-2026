module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Majdoub, "An extension of a
   critical Hardy--Rellich inequality: explicit constants and the sharp weight range",
   arXiv:2606.15668, https://arxiv.org/abs/2606.15668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SpherePoincare
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pointwise Polar Decompositions, Hessian Bounds, and Radial Profiles

This module develops under standard Lean axioms the pointwise differential-geometric identities
and estimates on punctured Euclidean space `ℝ^N \ {0}` underlying the critical weighted
Hardy--Rellich inequalities:

* the open punctured domain `puncturedEuclidean N` and its test-function space
  `𝓓(puncturedEuclidean N, ℝ)`;
* the pointwise Hilbert--Schmidt Hessian norm `hessianHSNorm`, its comparison with `Δ u`, and its
  one-dimensional specialization;
* radial derivatives `radialDeriv`, `radialSecondDeriv`, the spherical gradient `sphericalGrad`,
  the polar decomposition of `∇ u`, and the pointwise Hessian bounds;
* the exact polar norm-square decomposition and power-convexity estimate for `∇(u(x) / ‖x‖)`;
* radial functions `IsRadial`, the Emden--Fowler parameterization `radialFromLog`, the radial
  Hessian norm formula, and weighted `L^1` integrability on `ℝ^N \ {0}`.

## Main declarations

* `Papers.arxiv_2606_15668.puncturedEuclidean`, `hessianHSNorm`,
  `sq_laplacian_le_mul_sq_hessianHSNorm`, `abs_laplacian_pow_le_hessianHSNorm_pow`
* `Papers.arxiv_2606_15668.radialDeriv`, `radialSecondDeriv`, `sphericalGrad`,
  `gradient_eq_radialDeriv_add_sphericalGrad`
* `Papers.arxiv_2606_15668.radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le`,
  `abs_radialSecondDeriv_le_hessianHSNorm`, `norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm`,
  `inv_smul_deriv_sphericalGrad_eq`
* `Papers.arxiv_2606_15668.norm_gradient_div_norm_sq_eq`, `norm_gradient_div_norm_pow_le`
* `Papers.arxiv_2606_15668.IsRadial`, `radialFromLog`,
  `isRadial_testFunction_iff_exists_radialFromLog`, `sq_hessianHSNorm_comp_norm`
* `Papers.arxiv_2606_15668.integrable_norm_gradient_div_norm_pow_mul_rpow`,
  `integrable_hessianHSNorm_pow_mul_rpow`, `integrable_abs_laplacian_pow_mul_rpow`

## Source correspondence

* `Final12062026.tex`:
  * Section 3, Eq. `(3.1)`: `gradient_eq_radialDeriv_add_sphericalGrad`,
    `inner_radialDeriv_smul_inv_smul_sphericalGrad_eq_zero`.
  * Section 3.1, Lemma 3.1: `radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le`,
    `abs_radialSecondDeriv_le_hessianHSNorm`, `norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm`.
  * Section 3.1, Remark 3.2: `inv_smul_deriv_sphericalGrad_eq`.
  * Section 3.2, Eqs. `(3.3)`--`(3.4)`: `norm_gradient_div_norm_sq_eq`, `add_rpow_half_le`,
    `norm_gradient_div_norm_pow_le`.
  * Section 4 (lines 540--561): `IsRadial`, `radialFromLog`,
    `isRadial_testFunction_iff_exists_radialFromLog`, `sq_hessianHSNorm_comp_norm`.

## Formalization Notes

None in the pointwise identities and estimates formalized in this module.
-/

public section

noncomputable section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_15668

/-! ### 1. Punctured Euclidean space -/

/-- The punctured Euclidean space `ℝ^N \ {0}` viewed as an open subset of
`EuclideanSpace ℝ (Fin N)`. -/
def puncturedEuclidean (N : ℕ) : Opens (EuclideanSpace ℝ (Fin N)) :=
  ⟨({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), isOpen_compl_singleton⟩

/-- Unfolding identity for `puncturedEuclidean`. -/
theorem puncturedEuclidean_def (N : ℕ) :
    puncturedEuclidean N =
      ⟨({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), isOpen_compl_singleton⟩ := by rfl

/-- The underlying set of `puncturedEuclidean N` is `{0}ᶜ`. -/
@[simp]
theorem coe_puncturedEuclidean (N : ℕ) :
    ((puncturedEuclidean N : Opens (EuclideanSpace ℝ (Fin N))) :
      Set (EuclideanSpace ℝ (Fin N))) = {0}ᶜ := by rfl

variable {N : ℕ}

/-- Membership in `puncturedEuclidean N` means being nonzero. -/
@[simp, grind =]
theorem mem_puncturedEuclidean_iff {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ puncturedEuclidean N ↔ x ≠ 0 := by
  rw [← SetLike.mem_coe, coe_puncturedEuclidean, Set.mem_compl_singleton_iff]

/-! ### 2. Hilbert--Schmidt Hessian norm, radial derivatives, and spherical gradient -/

/-- The pointwise Hilbert--Schmidt norm `|D²u(x)|` of the Hessian endomorphism
`fderiv ℝ (gradient u) x` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (fderiv ℝ (gradient u) x).hilbertSchmidtNorm

/-- Unfolding identity for `hessianHSNorm`. -/
theorem hessianHSNorm_def (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    hessianHSNorm u x = (fderiv ℝ (gradient u) x).hilbertSchmidtNorm := by rfl

/-- The Hilbert--Schmidt Hessian norm is everywhere nonnegative. -/
theorem hessianHSNorm_nonneg (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ hessianHSNorm u x :=
  ContinuousLinearMap.hilbertSchmidtNorm_nonneg _

private theorem sq_hilbertSchmidtNorm_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin N))) :
    T.hilbertSchmidtNorm ^ 2 = ∑ i : ι, ‖T (b i)‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm b.toHilbertBasis,
    T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b.toHilbertBasis,
    ENNReal.toReal_ofReal (sq_nonneg _), TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  rfl

private theorem opNorm_le_hilbertSchmidtNorm_euclidean
    (T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ‖T‖ ≤ T.hilbertSchmidtNorm := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toHilbertBasis
  refine T.norm_le_hilbertSchmidtNorm b ?_
  rw [T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b]
  exact ENNReal.ofReal_ne_top

/-- Coordinate expansion of the squared Hilbert--Schmidt Hessian norm in the standard orthonormal
basis of `EuclideanSpace ℝ (Fin N)`. -/
theorem sq_hessianHSNorm_eq_sum (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    hessianHSNorm u x ^ 2 = ∑ i : Fin N, ∑ j : Fin N,
      ⟪EuclideanSpace.single j (1 : ℝ),
        fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let T := fderiv ℝ (gradient u) x
  rw [hessianHSNorm_def, T.sq_hilbertSchmidtNorm b.toHilbertBasis,
    T.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius b.toHilbertBasis,
    ENNReal.toReal_ofReal (sq_nonneg _),
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq b b T.toLinearMap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [T, b, EuclideanSpace.basisFun_apply, Real.norm_eq_abs, sq_abs]

private theorem laplacian_eq_sum_inner_fderiv_gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Δ u x = ∑ i : Fin N,
      ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one u x, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [b, EuclideanSpace.basisFun_apply]

/-- Pointwise Cauchy--Schwarz comparison between the squared Laplacian and the squared
Hilbert--Schmidt Hessian norm: `(Δ u x)² ≤ N |D²u(x)|²`. -/
theorem sq_laplacian_le_mul_sq_hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (Δ u x) ^ 2 ≤ (N : ℝ) * hessianHSNorm u x ^ 2 := by
  rw [laplacian_eq_sum_inner_fderiv_gradient, sq_hessianHSNorm_eq_sum]
  let d : Fin N → ℝ := fun i ↦
    ⟪EuclideanSpace.single i (1 : ℝ),
      fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ
  have hcs : (∑ i : Fin N, d i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, d i ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := d)
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg N))
  exact Finset.single_le_sum
    (f := fun j : Fin N ↦
      ⟪EuclideanSpace.single j (1 : ℝ),
        fderiv ℝ (gradient u) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- `N`-th power comparison between `|Δ u x|` and `hessianHSNorm u x`:
`|Δ u x|^N ≤ N^{N/2} |D²u(x)|^N`. -/
theorem abs_laplacian_pow_le_hessianHSNorm_pow (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    |Δ u x| ^ N ≤ (N : ℝ) ^ ((N : ℝ) / 2) * hessianHSNorm u x ^ N := by
  have h1 : |Δ u x| ≤ √(N : ℝ) * hessianHSNorm u x := by
    have hsq := Real.sqrt_le_sqrt (sq_laplacian_le_mul_sq_hessianHSNorm u x)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg N),
      Real.sqrt_sq (hessianHSNorm_nonneg u x)] at hsq
  have hpow := pow_le_pow_left₀ (abs_nonneg _) h1 N
  rwa [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul (Nat.cast_nonneg N), show (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) / 2 by ring] at hpow

/-- In dimension one, the modulus of the Laplacian equals the Hilbert--Schmidt Hessian norm
everywhere without regularity assumptions. -/
theorem abs_laplacian_fin_one_eq_hessianHSNorm (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : |Δ u x| = hessianHSNorm u x := by
  have hsq : (Δ u x) ^ 2 = hessianHSNorm u x ^ 2 := by
    rw [laplacian_eq_sum_inner_fderiv_gradient, sq_hessianHSNorm_eq_sum]; simp
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (hessianHSNorm_nonneg u x)] at hsqrt

/-- Radial first derivative `∂_r u(rω)` along the ray in unit direction `ω ∈ S^{N-1}`. -/
noncomputable def radialDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ u (s • (ω : EuclideanSpace ℝ (Fin N)))) r

/-- Unfolding identity for `radialDeriv`. -/
theorem radialDeriv_def (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) :
    radialDeriv u ω r = deriv (fun s : ℝ ↦ u (s • (ω : EuclideanSpace ℝ (Fin N)))) r := by rfl

private theorem hasDerivAt_smul_unit
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • (ω : EuclideanSpace ℝ (Fin N))) ↑ω r :=
  ((hasDerivAt_id r).smul_const (ω : EuclideanSpace ℝ (Fin N))).congr_deriv (one_smul _ _)

/-- Directional-derivative representation `∂_r u(rω) = ⟪∇ u(rω), ω⟫_ℝ` when differentiable. -/
theorem radialDeriv_eq_inner_gradient {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ}
    (hu : DifferentiableAt ℝ u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    radialDeriv u ω r =
      ⟪gradient u (r • (ω : EuclideanSpace ℝ (Fin N))), (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ := by
  have hd : HasDerivAt (fun s : ℝ ↦ u (s • ↑ω)) (fderiv ℝ u (r • ↑ω) ↑ω) r :=
    hu.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_smul_unit ω r)
  rw [radialDeriv_def, hd.deriv, ← toDual_apply_apply, toDual_gradient]

/-- Radial second derivative `∂_{rr} u(rω)` along the ray in unit direction `ω ∈ S^{N-1}`. -/
noncomputable def radialSecondDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) : ℝ :=
  deriv (radialDeriv u ω) r

/-- Unfolding identity for `radialSecondDeriv`. -/
theorem radialSecondDeriv_def (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) :
    radialSecondDeriv u ω r = deriv (radialDeriv u ω) r := by rfl

private theorem differentiableAt_gradient_of_contDiffAt_two {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (gradient u) x :=
  (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearMap.differentiableAt.comp x
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private theorem hasDerivAt_radialDeriv_of_contDiffAt_two {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hu : ContDiffAt ℝ 2 u (r • ω.1)) :
    HasDerivAt (radialDeriv u ω) ⟪fderiv ℝ (gradient u) (r • ω.1) ω.1, ω.1⟫_ℝ r := by
  have hcont : ContinuousAt (fun s : ℝ ↦ s • ω.1) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hev : radialDeriv u ω =ᶠ[𝓝 r] fun s : ℝ ↦ ⟪gradient u (s • ω.1), ω.1⟫_ℝ := by
    filter_upwards [hcont.eventually (hu.eventually (by simp))] with s hs
    exact radialDeriv_eq_inner_gradient (hs.differentiableAt (by norm_num))
  have hg : HasDerivAt (fun s : ℝ ↦ gradient u (s • ω.1))
      (fderiv ℝ (gradient u) (r • ω.1) ω.1) r := by
    have hg0 := (differentiableAt_gradient_of_contDiffAt_two hu).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_smul_unit ω r)
    exact hg0
  have dinner := hg.inner ℝ (hasDerivAt_const r ω.1)
  simp only [inner_zero_right, zero_add] at dinner
  exact dinner.congr_of_eventuallyEq hev

/-- Hessian quadratic-form representation `∂_{rr} u(rω) = ⟪D(∇ u)(rω) ω, ω⟫_ℝ` for `C²` `u`. -/
theorem radialSecondDeriv_eq_inner_fderiv_gradient {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ}
    (hu : ContDiffAt ℝ 2 u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    radialSecondDeriv u ω r =
      ⟪fderiv ℝ (gradient u) (r • (ω : EuclideanSpace ℝ (Fin N)))
        (ω : EuclideanSpace ℝ (Fin N)), (ω : EuclideanSpace ℝ (Fin N))⟫_ℝ :=
  (hasDerivAt_radialDeriv_of_contDiffAt_two hu).deriv

/-- In dimension one, for `u` of class `C²` at `x`, `hessianHSNorm u x` equals the modulus of the
second univariate derivative of `t ↦ u (EuclideanSpace.single 0 t)` at `x 0`. -/
theorem hessianHSNorm_fin_one {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hu : ContDiffAt ℝ 2 u x) :
    hessianHSNorm u x = |iteratedDeriv 2 (fun t : ℝ ↦ u (EuclideanSpace.single 0 t)) (x 0)| := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ω : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨e₀, by simp [e₀]⟩
  have hx : x 0 • ω.1 = x := by ext i; rw [Subsingleton.elim i 0]; simp [ω, e₀]
  have hfun : (fun t : ℝ ↦ u (EuclideanSpace.single 0 t)) = fun s : ℝ ↦ u (s • ω.1) := by
    funext s; congr 1; ext i; rw [Subsingleton.elim i 0]; simp [ω, e₀]
  have hu' : ContDiffAt ℝ 2 u (x 0 • ω.1) := by rwa [hx]
  have hrd_eq : deriv (fun s : ℝ ↦ u (s • ω.1)) = radialDeriv u ω := funext fun _ ↦ rfl
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ u (EuclideanSpace.single 0 t)) (x 0) = Δ u x := by
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hrd_eq, ← radialSecondDeriv_def,
      radialSecondDeriv_eq_inner_fderiv_gradient hu', hx,
      laplacian_eq_sum_inner_fderiv_gradient, Fin.sum_univ_one, real_inner_comm]
  rw [h2, abs_laplacian_fin_one_eq_hessianHSNorm]

/-- The spherical gradient `∇_{S^{N-1}} u(x) = ‖x‖ • tangentialGrad u x`, scaled so that
`∇ u(rω) = ∂_r u(rω) ω + r⁻¹ ∇_{S^{N-1}} u(rω)` for `r > 0` and `ω ∈ S^{N-1}`. -/
noncomputable def sphericalGrad (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ‖x‖ • TauCeti.tangentialGrad u x

/-- Unfolding identity for `sphericalGrad`. -/
theorem sphericalGrad_def (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad u x = ‖x‖ • TauCeti.tangentialGrad u x := by rfl

/-- Along a ray `r • ω` with `r > 0`, `sphericalGrad u (r • ω) = r • tangentialGrad u (r • ω)`. -/
theorem sphericalGrad_smul_unit (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) =
      r • TauCeti.tangentialGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  rw [sphericalGrad_def, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]

/-- Rescaling `sphericalGrad u (r • ω)` by `1 / r` (`r > 0`) recovers `tangentialGrad u (r • ω)`. -/
theorem inv_smul_sphericalGrad_smul_unit (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    (1 / r) • sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) =
      TauCeti.tangentialGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  rw [sphericalGrad_smul_unit u ω hr, smul_smul, one_div_mul_cancel hr.ne', one_smul]

/-- The spherical gradient at `x` is orthogonal to the position vector `x`. -/
@[simp]
theorem inner_sphericalGrad_self (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ⟪sphericalGrad u x, x⟫_ℝ = 0 := by
  rw [sphericalGrad_def, real_inner_smul_left, TauCeti.inner_tangentialGrad_self, mul_zero]

private theorem inner_unit_sphericalGrad_smul_unit (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) :
    ⟪ω.1, sphericalGrad u (r • ω.1)⟫_ℝ = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [sphericalGrad_def]
  · have h := inner_sphericalGrad_self u (r • ω.1)
    rw [real_inner_smul_right, mul_eq_zero] at h; rw [real_inner_comm]; exact h.resolve_left hr

/-- In dimension one, the spherical gradient vanishes identically. -/
theorem sphericalGrad_fin_one (u : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : sphericalGrad u x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sphericalGrad_def]
  · rw [sphericalGrad_def]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; rw [Subsingleton.elim i 0]; exact h0)
    have htg : TauCeti.tangentialGrad u x = 0 := by
      ext i; rw [Subsingleton.elim i 0]
      simp only [TauCeti.tangentialGrad_def, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
        PiLp.norm_eq_of_L2, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, smul_eq_mul]
      have hsq : |x 0|⁻¹ * x 0 * (|x 0|⁻¹ * x 0) = 1 := by
        calc |x 0|⁻¹ * x 0 * (|x 0|⁻¹ * x 0) = (|x 0| ^ 2)⁻¹ * x 0 ^ 2 := by ring
          _ = (x 0 ^ 2)⁻¹ * x 0 ^ 2 := by rw [sq_abs]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx0)
      linear_combination -(gradient u x 0) * hsq
    simp [htg]

/-! ### 3. Polar gradient decomposition, pointwise Hessian bounds, and `∇(u / ‖x‖)` estimates -/

/-- Orthogonal polar decomposition of the Euclidean gradient for `r > 0` and `ω ∈ S^{N-1}`:
`∇ u(rω) = ∂_r u(rω) • ω + (1 / r) • ∇_{S^{N-1}} u(rω)`. -/
theorem gradient_eq_radialDeriv_add_sphericalGrad {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableAt ℝ u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    gradient u (r • (ω : EuclideanSpace ℝ (Fin N))) =
      radialDeriv u ω r • (ω : EuclideanSpace ℝ (Fin N)) +
        (1 / r) • sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  have hunit : ‖r • ω.1‖⁻¹ • (r • ω.1) = ω.1 := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le,
      inv_smul_smul₀ hr.ne']
  rw [inv_smul_sphericalGrad_smul_unit u ω hr, TauCeti.tangentialGrad_def, hunit,
    radialDeriv_eq_inner_gradient hu]; abel

/-- Orthogonality of the radial and angular gradient components along any ray. -/
theorem inner_radialDeriv_smul_inv_smul_sphericalGrad_eq_zero (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (r : ℝ) :
    ⟪radialDeriv u ω r • (ω : EuclideanSpace ℝ (Fin N)),
      (1 / r) • sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N)))⟫_ℝ = 0 := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_unit_sphericalGrad_smul_unit,
    mul_zero, mul_zero]

private theorem hasDerivAt_inv_smul_sphericalGrad
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ}
    (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (r • ω.1)) :
    HasDerivAt (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • ω.1))
      (fderiv ℝ (gradient u) (r • ω.1) ω.1 - radialSecondDeriv u ω r • ω.1) r := by
  have hcont : ContinuousAt (fun s : ℝ ↦ s • ω.1) r :=
    (continuous_id.smul continuous_const).continuousAt
  have hevP : (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • ω.1)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ gradient u (s • ω.1) - radialDeriv u ω s • ω.1 := by
    filter_upwards [Ioi_mem_nhds hr, hcont.eventually (hu.eventually (by simp))] with s hs hsu
    rw [gradient_eq_radialDeriv_add_sphericalGrad hs (hsu.differentiableAt (by norm_num))]; abel
  have hg : HasDerivAt (fun s : ℝ ↦ gradient u (s • ω.1))
      (fderiv ℝ (gradient u) (r • ω.1) ω.1) r := by
    have hg0 := (differentiableAt_gradient_of_contDiffAt_two hu).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_smul_unit ω r)
    exact hg0
  have hrd : HasDerivAt (fun s : ℝ ↦ radialDeriv u ω s • ω.1)
      (radialSecondDeriv u ω r • ω.1) r :=
    ((radialSecondDeriv_eq_inner_fderiv_gradient hu).symm ▸
      hasDerivAt_radialDeriv_of_contDiffAt_two hu).smul_const ω.1
  exact (hg.sub hrd).congr_of_eventuallyEq hevP

private theorem radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le_of_contDiffAt
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ}
    (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (r • ω.1)) :
    radialSecondDeriv u ω r ^ 2 +
        ‖deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • ω.1)) r‖ ^ 2 ≤
      hessianHSNorm u (r • ω.1) ^ 2 := by
  let P : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ (1 / s) • sphericalGrad u (s • ω.1)
  let T := fderiv ℝ (gradient u) (r • ω.1)
  have hdP : HasDerivAt P (T ω.1 - radialSecondDeriv u ω r • ω.1) r :=
    hasDerivAt_inv_smul_sphericalGrad hr hu
  have hpyth : radialSecondDeriv u ω r ^ 2 + ‖deriv P r‖ ^ 2 = ‖T ω.1‖ ^ 2 := by
    rw [hdP.deriv, radialSecondDeriv_eq_inner_fderiv_gradient hu, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ω, mul_one, sq_abs]
    ring
  have hbound : ‖T ω.1‖ ≤ hessianHSNorm u (r • ω.1) := by
    calc ‖T ω.1‖ ≤ ‖T‖ * ‖ω.1‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [norm_eq_of_mem_sphere ω, mul_one]
      _ ≤ T.hilbertSchmidtNorm := opNorm_le_hilbertSchmidtNorm_euclidean T
  rw [hpyth]; exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

private theorem contDiffAt_smul_unit_of_contDiffOn {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 u (r • ω.1) := by
  have hne : r • ω.1 ≠ 0 := by
    rw [← norm_pos_iff, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
    exact hr
  exact hu.contDiffAt (isOpen_compl_singleton.mem_nhds hne)

/-- Combined Pythagorean Hessian bound along any ray `r • ω` (`r > 0`, `ω ∈ S^{N-1}`) for `u` of
class `C²` on `ℝ^N \ {0}`:
`(∂_{rr} u(rω))² + ‖∂_r (r⁻¹ ∇_{S^{N-1}} u(rω))‖² ≤ |D²u(rω)|²`. -/
theorem radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    radialSecondDeriv u ω r ^ 2 +
        ‖deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r‖ ^ 2 ≤
      hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) ^ 2 :=
  radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le_of_contDiffAt hr
    (contDiffAt_smul_unit_of_contDiffOn hu ω hr)

/-- Pointwise radial Hessian bound `|∂_{rr} u(rω)| ≤ |D²u(rω)|` for `C²` `u` on `ℝ^N \ {0}`. -/
theorem abs_radialSecondDeriv_le_hessianHSNorm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    |radialSecondDeriv u ω r| ≤ hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  have hsqrt := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le hu ω hr))
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (hessianHSNorm_nonneg u _)] at hsqrt

/-- Pointwise angular Hessian bound `‖∂_r (r⁻¹ ∇_{S^{N-1}} u(rω))‖ ≤ |D²u(rω)|` on `ℝ^N \ {0}`. -/
theorem norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    ‖deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r‖ ≤
      hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  have hsqrt := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans
    (radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le hu ω hr))
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (hessianHSNorm_nonneg u _)] at hsqrt

/-- Pythagorean Hessian bound along `r • ω` (`r > 0`) for `u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le_of_testFunction
    (u : 𝓓(puncturedEuclidean N, ℝ)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {r : ℝ} (hr : 0 < r) :
    radialSecondDeriv u ω r ^ 2 +
        ‖deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r‖ ^ 2 ≤
      hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) ^ 2 :=
  radialSecondDeriv_sq_add_norm_deriv_sphericalGrad_sq_le
    ((u.contDiff.of_le (by simp)).contDiffOn) ω hr

/-- Radial Hessian bound `|∂_{rr} u(rω)| ≤ |D²u(rω)|` for `u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem abs_radialSecondDeriv_le_hessianHSNorm_of_testFunction (u : 𝓓(puncturedEuclidean N, ℝ))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    |radialSecondDeriv u ω r| ≤ hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) :=
  abs_radialSecondDeriv_le_hessianHSNorm ((u.contDiff.of_le (by simp)).contDiffOn) ω hr

/-- Angular Hessian bound `‖∂_r (r⁻¹ ∇_{S^{N-1}} u(rω))‖ ≤ |D²u(rω)|` for test functions. -/
theorem norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm_of_testFunction
    (u : 𝓓(puncturedEuclidean N, ℝ)) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1)
    {r : ℝ} (hr : 0 < r) :
    ‖deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r‖ ≤
      hessianHSNorm u (r • (ω : EuclideanSpace ℝ (Fin N))) :=
  norm_deriv_inv_smul_sphericalGrad_le_hessianHSNorm ((u.contDiff.of_le (by simp)).contDiffOn) ω hr

/-- Radial-derivative product-rule decomposition of the spherical gradient along a ray (`r > 0`,
`ω ∈ S^{N-1}`) for `C²` `u` on `ℝ^N \ {0}`:
`(1 / r) • ∂_r (∇_{S^{N-1}} u(rω)) =`
`∂_r ((1 / r) • ∇_{S^{N-1}} u(rω)) + (1 / r²) • ∇_{S^{N-1}} u(rω)`. -/
theorem inv_smul_deriv_sphericalGrad_eq {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    (1 / r) • deriv (fun s : ℝ ↦ sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r =
      deriv (fun s : ℝ ↦ (1 / s) • sphericalGrad u (s • (ω : EuclideanSpace ℝ (Fin N)))) r +
        (1 / r ^ 2) • sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N))) := by
  let P : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ (1 / s) • sphericalGrad u (s • ω.1)
  have hdP : HasDerivAt P (deriv P r) r :=
    (hasDerivAt_inv_smul_sphericalGrad hr
      (contDiffAt_smul_unit_of_contDiffOn hu ω hr)).differentiableAt.hasDerivAt
  have hev : (fun s : ℝ ↦ sphericalGrad u (s • ω.1)) =ᶠ[𝓝 r] fun s : ℝ ↦ s • P s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp only [P, smul_smul, mul_one_div_cancel hs.ne', one_smul]
  have hdS := ((hasDerivAt_id r).smul hdP).congr_of_eventuallyEq hev
  rw [hdS.deriv]
  ext i
  simp only [P, id_eq, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  field_simp [hr.ne']

/-- Radial derivative identity `∂_r (r ∂_r u(rω) - u(rω)) = r ∂_{rr} u(rω)` for `C²` `u`. -/
theorem deriv_mul_radialDeriv_sub_eq {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ}
    (hu : ContDiffAt ℝ 2 u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    deriv (fun s : ℝ ↦ s * radialDeriv u ω s - u (s • (ω : EuclideanSpace ℝ (Fin N)))) r =
      r * radialSecondDeriv u ω r := by
  have hrd : HasDerivAt (radialDeriv u ω) (radialSecondDeriv u ω r) r :=
    (radialSecondDeriv_eq_inner_fderiv_gradient hu).symm ▸
      hasDerivAt_radialDeriv_of_contDiffAt_two hu
  have hu1 : HasDerivAt (fun s : ℝ ↦ u (s • ω.1)) (radialDeriv u ω r) r := by
    have hd : HasDerivAt (fun s : ℝ ↦ u (s • ω.1)) (fderiv ℝ u (r • ω.1) ω.1) r :=
      (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_smul_unit ω r)
    rwa [radialDeriv_def, hd.deriv]
  have hsub : HasDerivAt (fun s : ℝ ↦ s * radialDeriv u ω s - u (s • ω.1))
      (1 * radialDeriv u ω r + id r * radialSecondDeriv u ω r - radialDeriv u ω r) r :=
    (((hasDerivAt_id r).fun_mul hrd).sub hu1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hsub.deriv]; simp only [id_eq]; ring

private theorem gradient_div_norm_smul_unit {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableAt ℝ u (r • ω.1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) (r • ω.1) =
      ((r * radialDeriv u ω r - u (r • ω.1)) / r ^ 2) • ω.1 +
        (1 / r ^ 2) • sphericalGrad u (r • ω.1) := by
  set x : EuclideanSpace ℝ (Fin N) := r • ω.1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hinv_fd :=
    TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) (norm_pos_iff.mp (hx_norm.symm ▸ hr))
  have hdiv_fd : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖)
      (r⁻¹ • gradient u x - (u x / r ^ 2) • ω.1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ u y * ‖y‖ ^ (-1 : ℝ)) _ x :=
      hu.hasFDerivAt.mul hinv_fd
    have hdiv_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ u y * ‖y‖ ^ (-1 : ℝ)) =ᶠ[𝓝 x]
        fun y ↦ u y / ‖y‖ :=
      Eventually.of_forall fun y ↦ by dsimp only; rw [Real.rpow_neg_one, div_eq_mul_inv]
    refine (hmul.congr_of_eventuallyEq hdiv_eq.symm).congr_fderiv ?_
    ext w
    have hgrad : fderiv ℝ u x w = ⟪gradient u x, w⟫_ℝ := by
      rw [← toDual_apply_apply, toDual_gradient]
    have hr3 : r ^ (-1 - 2 : ℝ) = (r ^ 3)⁻¹ := by
      rw [show (-1 - 2 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
    simp only [toDual_apply_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      smul_eq_mul, hx_norm, Real.rpow_neg_one, hr3, hgrad, inner_sub_left, real_inner_smul_left]
    simp only [x, real_inner_smul_left]; field_simp [hr.ne']; ring
  rw [hdiv_fd.gradient, gradient_eq_radialDeriv_add_sphericalGrad hr hu]
  ext i; simp only [x, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hr.ne']; ring

/-- Exact polar decomposition of `‖∇(u(x) / ‖x‖)‖²` at `x = r • ω` (`r > 0`, `ω ∈ S^{N-1}`). -/
theorem norm_gradient_div_norm_sq_eq {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableAt ℝ u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖)
        (r • (ω : EuclideanSpace ℝ (Fin N)))‖ ^ 2 =
      (1 / r ^ 4) * ‖sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N)))‖ ^ 2 +
        (1 / r ^ 4) * (r * radialDeriv u ω r - u (r • (ω : EuclideanSpace ℝ (Fin N)))) ^ 2 := by
  rw [gradient_div_norm_smul_unit hr hu, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, inner_unit_sphericalGrad_smul_unit, mul_zero, mul_zero, mul_zero,
    norm_smul, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, sq_abs, sq_abs]; ring

/-- Elementary two-term convexity inequality `(A + B)^{N/2} ≤ 2^{N/2 - 1} (A^{N/2} + B^{N/2})` for
`N ≥ 2` and `A, B ≥ 0`. -/
theorem add_rpow_half_le (hN : 2 ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B) ^ ((N : ℝ) / 2) ≤
      (2 : ℝ) ^ ((N : ℝ) / 2 - 1) * (A ^ ((N : ℝ) / 2) + B ^ ((N : ℝ) / 2)) := by
  lift A to ℝ≥0 using hA; lift B to ℝ≥0 using hB
  have hp : (1 : ℝ) ≤ (N : ℝ) / 2 := by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow A B hp

private theorem sq_rpow_half_eq_pow (N : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ 2) ^ ((N : ℝ) / 2) = z ^ N := by
  rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]
  have hexp : ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-- Pointwise `N`-th power decoupling bound for `‖∇(u(x) / ‖x‖)‖^N` (`N ≥ 2`, `r > 0`) into its
angular and radial contributions. -/
theorem norm_gradient_div_norm_pow_le (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableAt ℝ u (r • (ω : EuclideanSpace ℝ (Fin N)))) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖)
        (r • (ω : EuclideanSpace ℝ (Fin N)))‖ ^ N ≤
      (2 : ℝ) ^ ((N : ℝ) / 2 - 1) *
        ((1 / r ^ (2 * N)) * ‖sphericalGrad u (r • (ω : EuclideanSpace ℝ (Fin N)))‖ ^ N +
          (1 / r ^ (2 * N)) *
            |r * radialDeriv u ω r - u (r • (ω : EuclideanSpace ℝ (Fin N)))| ^ N) := by
  set g := ‖gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) (r • ω.1)‖
  set S := ‖sphericalGrad u (r • ω.1)‖
  set R := |r * radialDeriv u ω r - u (r • ω.1)|
  have hg_pow : g ^ N = (g ^ 2) ^ ((N : ℝ) / 2) := (sq_rpow_half_eq_pow N (norm_nonneg _)).symm
  have hS_sq : (1 / r ^ 4) * S ^ 2 = (S / r ^ 2) ^ 2 := by ring
  have hR_sq : (1 / r ^ 4) * (r * radialDeriv u ω r - u (r • ω.1)) ^ 2 = (R / r ^ 2) ^ 2 := by
    dsimp [R]; rw [div_pow, sq_abs]; ring
  rw [hg_pow, norm_gradient_div_norm_sq_eq hr hu, hS_sq, hR_sq]
  refine (add_rpow_half_le hN (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [sq_rpow_half_eq_pow N (div_nonneg (norm_nonneg _) (sq_nonneg r)),
    sq_rpow_half_eq_pow N (div_nonneg (abs_nonneg _) (sq_nonneg r)),
    div_pow, div_pow, ← pow_mul]
  ring

/-! ### 4. Radial functions, log-radial test functions, and the radial Hessian identity -/

/-- A function `u : EuclideanSpace ℝ (Fin N) → ℝ` is radial if `u x` depends only on `‖x‖`. -/
def IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin N), ‖x‖ = ‖y‖ → u x = u y

/-- Unfolding identity for `IsRadial`. -/
theorem isRadial_def (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsRadial u = ∀ x y : EuclideanSpace ℝ (Fin N), ‖x‖ = ‖y‖ → u x = u y := by rfl

/-- Characterization of `IsRadial` by norm invariance. -/
@[simp, grind =]
theorem isRadial_iff {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsRadial u ↔ ∀ x y : EuclideanSpace ℝ (Fin N), ‖x‖ = ‖y‖ → u x = u y := by rw [isRadial_def]

/-- Any function of the form `x ↦ φ ‖x‖` is radial. -/
theorem isRadial_comp_norm (φ : ℝ → ℝ) :
    IsRadial (fun x : EuclideanSpace ℝ (Fin N) ↦ φ ‖x‖) := by
  rw [isRadial_iff]; exact fun _ _ h ↦ congrArg φ h

private theorem radialFromLog_eventuallyEq_zero (N : ℕ) (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (fun x : EuclideanSpace ℝ (Fin N) ↦ if x = 0 then (0 : ℝ) else v (Real.log ‖x‖)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    v.hasCompactSupport.isBounded
  filter_upwards [Metric.ball_mem_nhds 0 (Real.exp_pos (-M - 1))] with x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · simp only [Pi.zero_apply, hx0, ↓reduceIte]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hbound : |Real.log ‖x‖| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM hmem
    linarith [(abs_le.mp hbound).1,
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hx0)).mpr (mem_ball_zero_iff.mp hx)]

/-- Logarithmic Emden--Fowler radial test function `x ↦ v (log ‖x‖)` on `ℝ^N \ {0}` associated to
a one-dimensional test function `v ∈ 𝓓(⊤, ℝ)`, extended by `0` at the origin. -/
noncomputable def radialFromLog (N : ℕ) (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓(puncturedEuclidean N, ℝ) where
  toFun x := if x = 0 then 0 else v (Real.log ‖x‖)
  contDiff' := contDiff_iff_contDiffAt.mpr fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (radialFromLog_eventuallyEq_zero N v)
    · have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.log ‖y‖) x :=
        (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)
      refine (v.contDiff.contDiffAt.comp x hlog).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      simp [mem_compl_singleton_iff.mp hy]
  hasCompactSupport' := by
    obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
      v.hasCompactSupport.isBounded
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (Real.exp M)) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos M).trans hgt)
    refine hx ?_; simp only [hx0, ↓reduceIte]
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hbound : |Real.log ‖x‖| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM hmem
    linarith [(abs_le.mp hbound).2, (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hx0)).mpr hgt]
  tsupport_subset' := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_puncturedEuclidean_iff]; rintro rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr (radialFromLog_eventuallyEq_zero N v)) hx

/-- Away from the origin, `radialFromLog N v x = v (Real.log ‖x‖)`. -/
theorem radialFromLog_apply_of_ne_zero (v : 𝓓((⊤ : Opens ℝ), ℝ))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ≠ 0) :
    radialFromLog N v x = v (Real.log ‖x‖) := by
  change (if x = 0 then 0 else v (Real.log ‖x‖)) = v (Real.log ‖x‖); simp [hx]

/-- At the origin, `radialFromLog N v` evaluates to `0`. -/
@[simp]
theorem radialFromLog_apply_zero (N : ℕ) (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    radialFromLog N v 0 = 0 := by
  let z : EuclideanSpace ℝ (Fin N) := 0
  change (if z = 0 then 0 else v (Real.log ‖z‖)) = 0; simp [z]

/-- Every log-radial test function `radialFromLog N v` is radial. -/
theorem isRadial_radialFromLog (N : ℕ) (v : 𝓓((⊤ : Opens ℝ), ℝ)) :
    IsRadial (radialFromLog N v : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [isRadial_iff]; intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · simp [norm_eq_zero.mp (by simpa using hxy.symm)]
  · have hy : y ≠ 0 := norm_ne_zero_iff.mp (hxy ▸ norm_ne_zero_iff.mpr hx)
    rw [radialFromLog_apply_of_ne_zero v hx, radialFromLog_apply_of_ne_zero v hy, hxy]

/-- For `N ≥ 1`, a test function `u ∈ 𝓓(puncturedEuclidean N, ℝ)` is radial if and only if it is of
the form `radialFromLog N v` for some `v ∈ 𝓓(⊤, ℝ)`. -/
theorem isRadial_testFunction_iff_exists_radialFromLog (hN : 1 ≤ N)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    IsRadial (u : EuclideanSpace ℝ (Fin N) → ℝ) ↔
      ∃ v : 𝓓((⊤ : Opens ℝ), ℝ), u = radialFromLog N v := by
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ isRadial_radialFromLog N v⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℝ → ℝ := fun t ↦ u (Real.exp t • e₀)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    u.contDiff.comp (Real.contDiff_exp.smul contDiff_const)
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
    fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp ((isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem)
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : EuclideanSpace ℝ (Fin N)))
    |>.mp u.hasCompactSupport.isBounded
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := Real.log δ) (b := Real.log R')) fun t ht ↦ ?_
    rw [mem_Icc]; refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hexp : ‖Real.exp t • e₀‖ < δ := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le, ← Real.exp_log hδ_pos]
        exact Real.exp_lt_exp.mpr hlt
      exact ht (show u (Real.exp t • e₀) = 0 from
        image_eq_zero_of_notMem_tsupport (hδ_ball (mem_ball_zero_iff.mpr hexp)))
    · by_contra hgt; push Not at hgt
      have hexp : R' < ‖Real.exp t • e₀‖ := by
        rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (Real.exp_pos t).le,
          ← Real.exp_log hR'_pos]
        exact Real.exp_lt_exp.mpr hgt
      have hnot : Real.exp t • e₀ ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) := fun hmem ↦ by
        linarith [mem_closedBall_zero_iff.mp (hR hmem), le_max_left R 1]
      exact ht (show u (Real.exp t • e₀) = 0 from image_eq_zero_of_notMem_tsupport hnot)
  let v : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg_smooth, hg_supp, subset_univ _⟩
  refine ⟨v, TestFunction.ext fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialFromLog_apply_zero]; exact image_eq_zero_of_notMem_tsupport h0_notMem
  · rw [radialFromLog_apply_of_ne_zero v hx]
    change u x = u (Real.exp (Real.log ‖x‖) • e₀)
    rw [Real.exp_log (norm_pos_iff.mpr hx)]
    exact isRadial_iff.mp hu x (‖x‖ • e₀)
      (by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg x)])

private theorem gradient_comp_norm_of_ne_zero {φ : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ ‖y‖) :
    gradient (fun z : EuclideanSpace ℝ (Fin N) ↦ φ ‖z‖) y = (deriv φ ‖y‖ / ‖y‖) • y := by
  have hgd : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦ φ ‖z‖)
      ((deriv φ ‖y‖ / ‖y‖) • y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hφ.hasDerivAt.comp_hasFDerivAt y
      (TauCeti.hasFDerivAt_norm_of_ne hy)).congr_fderiv ?_
    ext w
    simp only [toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, div_eq_mul_inv]
    ring
  exact hgd.gradient

private theorem sphericalGrad_eq_zero_of_not_differentiableAt
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ¬ DifferentiableAt ℝ f x) : sphericalGrad f x = 0 := by
  rw [sphericalGrad_def, TauCeti.tangentialGrad_def, gradient,
    fderiv_zero_of_not_differentiableAt hf, map_zero]
  simp

/-- The spherical gradient of any radial profile `y ↦ φ ‖y‖` vanishes everywhere. -/
@[simp]
theorem sphericalGrad_comp_norm (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    sphericalGrad (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sphericalGrad_def]
  · by_cases hφ : DifferentiableAt ℝ φ ‖x‖
    · have hg := gradient_comp_norm_of_ne_zero hx hφ
      have htg : TauCeti.tangentialGrad (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) x = 0 := by
        have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        rw [TauCeti.tangentialGrad_def, hg, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, smul_smul]
        have hc : deriv φ ‖x‖ / ‖x‖ * (‖x‖⁻¹ * ‖x‖ ^ 2) * ‖x‖⁻¹ = deriv φ ‖x‖ / ‖x‖ := by
          field_simp [hx_ne]
        rw [hc, sub_self]
      rw [sphericalGrad_def, htg, smul_zero]
    · have hnot : ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) x := by
        intro hd
        let θ : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
        have hθ : ‖θ‖ = 1 := norm_smul_inv_norm hx
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hd' : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) (‖x‖ • θ) := by
          rwa [smul_inv_smul₀ hx_pos.ne' x]
        have hsmul_d : HasDerivAt (fun s : ℝ ↦ s • θ) θ ‖x‖ :=
          ((hasDerivAt_id ‖x‖).smul_const θ).congr_deriv (one_smul _ _)
        have hray : DifferentiableAt ℝ (fun s : ℝ ↦ φ ‖s • θ‖) ‖x‖ := by
          have hray0 := (hd'.hasFDerivAt.comp_hasDerivAt ‖x‖ hsmul_d).differentiableAt
          exact hray0
        have hev : (fun s : ℝ ↦ φ ‖s • θ‖) =ᶠ[𝓝 ‖x‖] φ := by
          filter_upwards [Ioi_mem_nhds hx_pos] with s hs
          rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg hs.le]
        exact hφ (hray.congr_of_eventuallyEq hev.symm)
      exact sphericalGrad_eq_zero_of_not_differentiableAt hnot

/-- For `r > 0` and `ω ∈ S^{N-1}`, the radial derivative of `y ↦ φ ‖y‖` equals `deriv φ r`. -/
theorem radialDeriv_comp_norm (φ : ℝ → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    radialDeriv (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) ω r = deriv φ r := by
  rw [radialDeriv_def]; refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hs.le]

/-- For `r > 0` and `ω ∈ S^{N-1}`, the second radial derivative of `y ↦ φ ‖y‖` equals
`iteratedDeriv 2 φ r`. -/
theorem radialSecondDeriv_comp_norm (φ : ℝ → ℝ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    radialSecondDeriv (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) ω r =
      iteratedDeriv 2 φ r := by
  rw [radialSecondDeriv_def, iteratedDeriv_succ, iteratedDeriv_one]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact radialDeriv_comp_norm φ ω hs

/-- Norm of `∇(φ(‖y‖) / ‖y‖)` at `r • ω` (`r > 0`, `ω ∈ S^{N-1}`) when `φ` is differentiable at
`r`. -/
theorem norm_gradient_comp_norm_div_norm {φ : ℝ → ℝ}
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableAt ℝ φ r) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖ / ‖y‖)
        (r • (ω : EuclideanSpace ℝ (Fin N)))‖ =
      |r * deriv φ r - φ r| / r ^ 2 := by
  set x : EuclideanSpace ℝ (Fin N) := r • ω.1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hu : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖) x :=
    (hx_norm ▸ hφ).comp x (differentiableAt_id.norm ℝ (norm_pos_iff.mp (hx_norm.symm ▸ hr)))
  have hsq := norm_gradient_div_norm_sq_eq hr hu
  rw [sphericalGrad_comp_norm, norm_zero, radialDeriv_comp_norm φ ω hr, hx_norm] at hsq
  have hsq' : ‖gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖ / ‖y‖) x‖ ^ 2 =
      (|r * deriv φ r - φ r| / r ^ 2) ^ 2 := by rw [hsq, div_pow, sq_abs]; ring
  have hsqrt := congrArg Real.sqrt hsq'
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (div_nonneg (abs_nonneg _) (sq_nonneg r))]
    at hsqrt

/-- Radial squared Hilbert--Schmidt Hessian norm formula for `N ≥ 1`, `r > 0`, `ω ∈ S^{N-1}`, and
`φ` of class `C²` on `(0, ∞)`:
`|D²(φ ∘ ‖·‖)(rω)|² = (φ''(r))² + (N - 1) (φ'(r) / r)²`. -/
theorem sq_hessianHSNorm_comp_norm (hN : 1 ≤ N) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {r : ℝ} (hr : 0 < r) :
    hessianHSNorm (fun y : EuclideanSpace ℝ (Fin N) ↦ φ ‖y‖)
        (r • (ω : EuclideanSpace ℝ (Fin N))) ^ 2 =
      iteratedDeriv 2 φ r ^ 2 + ((N : ℝ) - 1) * (deriv φ r / r) ^ 2 := by
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ φ ‖y‖
  set x : EuclideanSpace ℝ (Fin N) := r • ω.1
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm.symm ▸ hr)
  have hφ_at : ContDiffAt ℝ 2 φ r := hφ.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) r :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
      (hφ_at.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hgrad_ev : gradient F =ᶠ[𝓝 x] fun y : EuclideanSpace ℝ (Fin N) ↦
      (deriv φ ‖y‖ / ‖y‖) • y := by
    have hφ2_nhds : ∀ᶠ s in 𝓝 ‖x‖, ContDiffAt ℝ 2 φ s := hx_norm.symm ▸ hφ_at.eventually (by simp)
    filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne,
      continuous_norm.continuousAt.eventually hφ2_nhds] with y hy hyφ
    exact gradient_comp_norm_of_ne_zero hy (hyφ.differentiableAt (by norm_num))
  have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) (innerSL ℝ ω.1) x := by
    refine (TauCeti.hasFDerivAt_norm_of_ne hx_ne).congr_fderiv ?_
    ext w
    simp only [x, hx_norm, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    field_simp [hr.ne']
  have hc_deriv : HasDerivAt (fun s : ℝ ↦ deriv φ s / s)
      ((iteratedDeriv 2 φ r * r - deriv φ r) / r ^ 2) r := by
    have hd2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ r) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hφ'_diff.hasDerivAt
    have hdiv := hd2.div (hasDerivAt_id r) hr.ne'
    simp only [id_eq, mul_one] at hdiv; exact hdiv
  have hc_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ deriv φ ‖y‖ / ‖y‖)
      (((iteratedDeriv 2 φ r * r - deriv φ r) / r ^ 2) • innerSL ℝ ω.1) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ ↦ deriv φ s / s)
      (f := fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) x (hx_norm.symm ▸ hc_deriv) hnorm_fd
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (deriv φ r / r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
      (iteratedDeriv 2 φ r - deriv φ r / r) • (innerSL ℝ ω.1).smulRight ω.1
  have hH_fd : HasFDerivAt (gradient F) L x := by
    have hsmul_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (deriv φ ‖y‖ / ‖y‖) • y) _ x :=
      hc_fd.smul (hasFDerivAt_id x)
    refine (hsmul_fd.congr_of_eventuallyEq hgrad_ev).congr_fderiv ?_
    ext v i
    simp only [L, x, hx_norm, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr.ne']
  let i₀ : Fin N := ⟨0, by omega⟩
  have hortho : Orthonormal ℝ (({i₀} : Set (Fin N)).domRestrict fun _ : Fin N ↦ ω.1) :=
    ⟨fun _ ↦ norm_eq_of_mem_sphere ω, fun ⟨_, hi⟩ ⟨_, hj⟩ hij ↦ False.elim <| hij <|
      Subtype.ext <| (mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm⟩
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  have hb0 : b i₀ = ω.1 := hb i₀ (mem_singleton i₀)
  rw [hessianHSNorm_def, sq_hilbertSchmidtNorm_eq_sum_orthonormalBasis _ b, hH_fd.fderiv,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h_at_i0 : ‖L (b i₀)‖ ^ 2 = iteratedDeriv 2 φ r ^ 2 := by
    have h1 : ⟪ω.1, ω.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω, one_pow]
    have hvec : L (b i₀) = iteratedDeriv 2 φ r • ω.1 := by
      rw [hb0]
      simp only [L, add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h1, one_smul]
      module
    rw [hvec, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs, sq_abs]
  have h_off_i0 : ∀ i ∈ (Finset.univ : Finset (Fin N)).erase i₀,
      ‖L (b i)‖ ^ 2 = (deriv φ r / r) ^ 2 := by
    intro i hi
    have horth_i : ⟪ω.1, b i⟫_ℝ = 0 := hb0 ▸ b.orthonormal.2 (Finset.mem_erase.mp hi).1.symm
    have hvec : L (b i) = (deriv φ r / r) • b i := by simp [L, horth_i]
    rw [hvec, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  rw [h_at_i0, Finset.sum_congr rfl h_off_i0, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

/-! ### 5. Smoothness, compact support, and weighted integrability on `ℝ^N \ {0}` -/

/-- For any test function `u ∈ 𝓓(puncturedEuclidean N, ℝ)`, the quotient `y ↦ u y / ‖y‖` is
globally smooth (`C^∞`) on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_div_norm_of_testFunction (u : 𝓓(puncturedEuclidean N, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0_notMem :
        (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
      fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  · exact u.contDiff.contDiffAt.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- The topological support of `y ↦ u y / ‖y‖` is contained in `puncturedEuclidean N` for every
`u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem tsupport_div_norm_subset (u : 𝓓(puncturedEuclidean N, ℝ)) :
    tsupport (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) ⊆ puncturedEuclidean N :=
  (closure_mono fun _ hy ↦ by intro hu0; exact hy (by simp [hu0])).trans u.tsupport_subset

/-- For `u ∈ 𝓓(puncturedEuclidean N, ℝ)`, the quotient `y ↦ u y / ‖y‖` has compact support. -/
theorem hasCompactSupport_div_norm (u : 𝓓(puncturedEuclidean N, ℝ)) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin N) ↦ u y / ‖y‖) :=
  HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport fun _ hy ↦
    subset_tsupport _ fun hu0 ↦ hy (by simp [hu0])

private theorem integrable_pow_mul_rpow_of_vanish_off_tsupport (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g)
    (hvan : ∀ x, x ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) → g x = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ g x ^ N * ‖x‖ ^ a) volume := by
  have hN0 : N ≠ 0 := by omega
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ g x ^ N * ‖x‖ ^ a
  have hF_supp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport fun x hx ↦ by
      by_contra hnot; exact hx (by simp [F, hvan x hnot, zero_pow hN0])
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · have h0_notMem :
          (0 : EuclideanSpace ℝ (Fin N)) ∉ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
        fun h0 ↦ (mem_puncturedEuclidean_iff.mp (u.tsupport_subset h0)) rfl
      refine continuousAt_const (y := (0 : ℝ)).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h0_notMem] with y hy
      simp [F, hvan y hy, zero_pow hN0]
    · exact (hg.pow N).continuousAt.mul
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx)))
  exact hF_cont.integrable_of_hasCompactSupport hF_supp

/-- Global integrability of `x ↦ ‖∇(u(y) / ‖y‖)(x)‖^N * ‖x‖^a` for `N ≥ 1`, arbitrary `a ∈ ℝ`, and
`u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem integrable_norm_gradient_div_norm_pow_mul_rpow (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖gradient (fun y ↦ u y / ‖y‖) x‖ ^ N * ‖x‖ ^ a) volume := by
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y / ‖y‖
  have hw_cont : Continuous (gradient w) :=
    ((contDiff_div_norm_of_testFunction u).of_le (by simp) : ContDiff ℝ 1 w).continuous_gradient
      one_ne_zero
  refine integrable_pow_mul_rpow_of_vanish_off_tsupport hN a u (continuous_norm.comp hw_cont)
    fun x hx ↦ ?_
  have hsub : tsupport w ⊆ tsupport (u : EuclideanSpace ℝ (Fin N) → ℝ) :=
    closure_mono fun _ hy ↦ by intro hu0; exact hy (by simp [w, hu0])
  have hxw : x ∉ tsupport w := fun hmem ↦ hx (hsub hmem)
  change ‖gradient w x‖ = 0
  rw [TauCeti.gradient_of_notMem_tsupport hxw, norm_zero]

/-- Global integrability of `x ↦ hessianHSNorm u x ^ N * ‖x‖^a` for `N ≥ 1`, arbitrary `a ∈ ℝ`, and
`u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem integrable_hessianHSNorm_pow_mul_rpow (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ hessianHSNorm u x ^ N * ‖x‖ ^ a) volume := by
  have hgrad_smooth : ContDiff ℝ (⊤ : ℕ∞) (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.contDiff.comp
      (u.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hfderiv_cont : Continuous (fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ))) :=
    (hgrad_smooth.of_le (by simp) : ContDiff ℝ 1 _).continuous_fderiv one_ne_zero
  have hhs_cont : Continuous (hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
    have h_eq : hessianHSNorm (u : EuclideanSpace ℝ (Fin N) → ℝ) = fun x ↦
        √(∑ i : Fin N, ∑ j : Fin N,
          ⟪EuclideanSpace.single j (1 : ℝ),
            fderiv ℝ (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) x
              (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ^ 2) :=
      funext fun x ↦ by rw [← sq_hessianHSNorm_eq_sum, Real.sqrt_sq (hessianHSNorm_nonneg u x)]
    rw [h_eq]; fun_prop
  refine integrable_pow_mul_rpow_of_vanish_off_tsupport hN a u hhs_cont fun x hx ↦ ?_
  have hx_grad : x ∉ tsupport (gradient (u : EuclideanSpace ℝ (Fin N) → ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact TauCeti.gradient_of_notMem_tsupport hy
  rw [hessianHSNorm_def, fderiv_of_notMem_tsupport ℝ hx_grad,
    ContinuousLinearMap.hilbertSchmidtNorm_zero]

/-- Global integrability of `x ↦ |Δ u x|^N * ‖x‖^a` for `N ≥ 1`, arbitrary `a ∈ ℝ`, and
`u ∈ 𝓓(puncturedEuclidean N, ℝ)`. -/
theorem integrable_abs_laplacian_pow_mul_rpow (hN : 1 ≤ N) (a : ℝ)
    (u : 𝓓(puncturedEuclidean N, ℝ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |Δ (u : EuclideanSpace ℝ (Fin N) → ℝ) x| ^ N * ‖x‖ ^ a) volume := by
  have hΔ_cont : Continuous (Δ (u : EuclideanSpace ℝ (Fin N) → ℝ)) :=
    ((u.contDiff.of_le (by simp) : ContDiff ℝ 2 (u : EuclideanSpace ℝ (Fin N) → ℝ))
      |>.continuous_laplacian)
  refine integrable_pow_mul_rpow_of_vanish_off_tsupport hN a u (continuous_abs.comp hΔ_cont)
    fun x hx ↦ ?_
  have hxΔ : x ∉ tsupport (Δ (u : EuclideanSpace ℝ (Fin N) → ℝ)) := fun hmem ↦
    hx (TauCeti.tsupport_laplacian_subset (u : EuclideanSpace ℝ (Fin N) → ℝ) hmem)
  simp [image_eq_zero_of_notMem_tsupport hxΔ]

end Papers.arxiv_2606_15668

end
