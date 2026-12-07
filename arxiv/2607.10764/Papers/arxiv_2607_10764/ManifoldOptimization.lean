module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang, Francois Chin
   Po Shin, "A Unified Dual Framework for Sparse-Array Near-Field Beam Focusing With Spatial
   Interference Suppression", arXiv:2607.10764 (v1), https://arxiv.org/abs/2607.10764v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2607_10764.AdaptiveAlgorithms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Riemannian Constant-Modulus Manifold Optimization and 3D LEO Formation Witness

This module formalizes Section IV-E and Section V-A of `arXiv:2607.10764v1` under standard Lean
axioms.

## Main declarations

- Tangent geometry, gradients, and directional derivatives: `constantModulusTangentSpace`,
  `wirtingerGradMeanSIR`, `re_dotProduct_wirtingerGradMeanSIR_self`, `hasDerivAt_meanSIR_line`,
  `riemannianProjectCM`, `riemannianProjectCM_ortho`, `vecNormSq_sub_riemannianProjectCM_le`,
  `riemannianGradMeanSIR`, `re_dotProduct_wirtingerGradMeanSIR_eq_riemannianGradMeanSIR`,
  `riemannianGradMeanSIR_eq_zero_iff_forall_hasDerivAt`.
- Retraction tangency, MRT stationarity, and MVDR-initialized iteration: `constantModulusRetr`,
  `constantModulusRetr_mem_constantModulusManifold`, `constantModulusRetr_zero`,
  `hasDerivAt_constantModulusRetr`, `mrtInitWeight`,
  `riemannianGradMeanSIR_mrtInitWeight_eq_zero_of_symmetric`, `mvdrProjectedInitWeight`,
  `riemannianBeamformerIter`.
- 3D LEO formation symmetry, spanning, covariance positive definiteness, and witness:
  `leoFormationPos`, `leoFormationTarget`, `leoFormationProtectionRegion`,
  `riemannianGradMeanSIR_mrtInitWeight_leoFormation`, `span_leoFormationProtectionRegion_eq_top`,
  `posDef_spatialCovarianceMatrix_leoFormation`, `leoFormationJointIntendedDomainWitness`.

## Source correspondence

- Section IV-E / Algorithm 4 (lines 2709–2767); Section V-A (lines 2800–2856).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10764

open Filter Matrix MeasureTheory Set
open scoped ComplexConjugate ComplexOrder Topology

/-! ### 1. Constant-Modulus Tangent Geometry and Riemannian Gradient (Section IV-E) -/

section ManifoldOptimization

variable {M : ℕ}

private theorem star_star_dotProduct (x y : Fin M → ℂ) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by simp [dotProduct, mul_comm]
private theorem re_star_dotProduct_comm (x y : Fin M → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [← star_star_dotProduct x y, RCLike.star_def, Complex.conj_re]
private theorem star_dotProduct_mulVec_of_isHermitian {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) (u v : Fin M → ℂ) :
    star (star v ⬝ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec]; nth_rw 1 [← hA.eq]; rw [← star_mulVec A v, star_star_dotProduct]

private theorem hasDerivAt_quad_zero (a₀ a₁ a₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a₀ + a₁ * t + a₂ * t ^ 2) a₁ 0 := by
  have h1 := (hasDerivAt_const (0 : ℝ) a₀).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul a₁)
  have h2 : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (a₂ * (1 * 0 + 0 * 1)) 0 := by
    simpa only [sq] using
      ((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))).const_mul a₂
  simpa using h1.fun_add h2

private theorem norm_add_ofReal_mul_sq (z₀ z₁ : ℂ) (t : ℝ) :
    ‖z₀ + (t : ℂ) * z₁‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * (z₀ * star z₁).re * t + ‖z₁‖ ^ 2 * t ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def,
    Complex.conj_re, Complex.conj_im]; ring

/-- Tangent space $T_w \mathcal{M}_{\mathrm{CM}} = \{g \in \mathbb{C}^M \mid \forall m,\,
\mathrm{Re}(g_m \overline{w_m}) = 0\}$ to the constant-modulus torus manifold at $w$. -/
def constantModulusTangentSpace (w : Fin M → ℂ) : Set (Fin M → ℂ) :=
  {g | ∀ m, (g m * star (w m)).re = 0}
theorem constantModulusTangentSpace_def (w : Fin M → ℂ) :
    constantModulusTangentSpace w = {g | ∀ m, (g m * star (w m)).re = 0} := by rfl
@[simp, grind =] theorem mem_constantModulusTangentSpace_iff {w g : Fin M → ℂ} :
    g ∈ constantModulusTangentSpace w ↔ ∀ m, (g m * star (w m)).re = 0 := by rfl

/-- Euclidean / Wirtinger gradient
$\nabla_{w^*} f(w) = \frac{a_t^H w}{\mathrm{Re}(w^H R_g w)} a_t -
\frac{|a_t^H w|^2}{(\mathrm{Re}(w^H R_g w))^2} R_g w \in \mathbb{C}^M$
of the mean-SIR Rayleigh quotient $f(w) = |a_t^H w|^2 / \mathrm{Re}(w^H R_g w)$. -/
noncomputable def wirtingerGradMeanSIR (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) (w : Fin M → ℂ) : Fin M → ℂ :=
  (((star w ⬝ᵥ (Rg *ᵥ w)).re : ℂ)⁻¹ * (star a_t ⬝ᵥ w)) • a_t -
    (((‖star a_t ⬝ᵥ w‖ ^ 2 / ((star w ⬝ᵥ (Rg *ᵥ w)).re) ^ 2) : ℝ) : ℂ) • (Rg *ᵥ w)
theorem wirtingerGradMeanSIR_def (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) (w : Fin M → ℂ) :
    wirtingerGradMeanSIR a_t Rg w =
      (((star w ⬝ᵥ (Rg *ᵥ w)).re : ℂ)⁻¹ * (star a_t ⬝ᵥ w)) • a_t -
        (((‖star a_t ⬝ᵥ w‖ ^ 2 / ((star w ⬝ᵥ (Rg *ᵥ w)).re) ^ 2) : ℝ) : ℂ) • (Rg *ᵥ w) := by rfl

/-- Radial orthogonality of the Wirtinger gradient of `meanSIR`:
$\mathrm{Re}(w^H \nabla_{w^*} f(w)) = 0$ whenever $\mathrm{Re}(w^H R_g w) > 0$. -/
theorem re_dotProduct_wirtingerGradMeanSIR_self (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) {w : Fin M → ℂ} (hpos : 0 < (star w ⬝ᵥ (Rg *ᵥ w)).re) :
    (star w ⬝ᵥ wirtingerGradMeanSIR a_t Rg w).re = 0 := by
  rw [wirtingerGradMeanSIR_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  let d : ℝ := (star w ⬝ᵥ (Rg *ᵥ w)).re; let z : ℂ := star a_t ⬝ᵥ w
  have hterm1 : (((d : ℂ)⁻¹ * z) * (star w ⬝ᵥ a_t)).re = ‖z‖ ^ 2 / d := by
    rw [(star_star_dotProduct a_t w).symm, mul_assoc, show z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  have hterm2 : ((((‖z‖ ^ 2 / d ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Rg *ᵥ w)))).re = ‖z‖ ^ 2 / d := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (‖z‖ ^ 2 / d ^ 2) * d = ‖z‖ ^ 2 / d
    rw [sq d, div_mul_eq_div_div, div_mul_cancel₀ _ hpos.ne']
  rw [Complex.sub_re]
  change (((d : ℂ)⁻¹ * z) * (star w ⬝ᵥ a_t)).re -
    ((((‖z‖ ^ 2 / d ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ (Rg *ᵥ w)))).re = 0
  rw [hterm1, hterm2, sub_self]

/-- Exact real directional derivative of `meanSIR` along any perturbation $v \in \mathbb{C}^M$:
when $R_g$ is Hermitian and $\mathrm{Re}(w^H R_g w) > 0$,
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{SIR}_{\mathrm{mean}}(w + t v) =
2\, \mathrm{Re}(v^H \nabla_{w^*} f(w))$. -/
theorem hasDerivAt_meanSIR_line (a_t : Fin M → ℂ) {Rg : Matrix (Fin M) (Fin M) ℂ}
    (hRg : Rg.IsHermitian) {w : Fin M → ℂ} (hpos : 0 < (star w ⬝ᵥ (Rg *ᵥ w)).re)
    (v : Fin M → ℂ) :
    HasDerivAt (fun t : ℝ ↦ meanSIR a_t Rg (w + (t : ℂ) • v))
      (2 * (star v ⬝ᵥ wirtingerGradMeanSIR a_t Rg w).re) 0 := by
  let z₀ : ℂ := star a_t ⬝ᵥ w; let z₁ : ℂ := star a_t ⬝ᵥ v
  let d₀ : ℝ := (star w ⬝ᵥ (Rg *ᵥ w)).re; let q₁ : ℝ := (star v ⬝ᵥ (Rg *ᵥ w)).re
  let d₂ : ℝ := (star v ⬝ᵥ (Rg *ᵥ v)).re
  have hnum_eq : ∀ t : ℝ, ‖star a_t ⬝ᵥ (w + (t : ℂ) • v)‖ ^ 2 =
      ‖z₀‖ ^ 2 + (2 * (z₀ * star z₁).re) * t + ‖z₁‖ ^ 2 * t ^ 2 := fun t ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, norm_add_ofReal_mul_sq]
  have hden_eq : ∀ t : ℝ, (star (w + (t : ℂ) • v) ⬝ᵥ (Rg *ᵥ (w + (t : ℂ) • v))).re =
      d₀ + (2 * q₁) * t + d₂ * t ^ 2 := fun t ↦ by
    have hsym : (star w ⬝ᵥ (Rg *ᵥ v)).re = q₁ := by
      rw [← star_dotProduct_mulVec_of_isHermitian hRg w v, RCLike.star_def, Complex.conj_re]
    have hexp : star (w + (t : ℂ) • v) ⬝ᵥ (Rg *ᵥ (w + (t : ℂ) • v)) =
        star w ⬝ᵥ (Rg *ᵥ w) + (t : ℂ) * (star w ⬝ᵥ (Rg *ᵥ v)) +
          (t : ℂ) * (star v ⬝ᵥ (Rg *ᵥ w)) + ((t ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rg *ᵥ v)) := by
      simp only [star_add, star_smul, RCLike.star_def, Complex.conj_ofReal, mulVec_add,
        mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Complex.ofReal_pow]; ring
    rw [hexp]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hsym]; dsimp only [d₀, q₁, d₂]; ring
  have hc := hasDerivAt_quad_zero (‖z₀‖ ^ 2) (2 * (z₀ * star z₁).re) (‖z₁‖ ^ 2)
  have hd := hasDerivAt_quad_zero d₀ (2 * q₁) d₂
  have hquot := hc.fun_div hd (by simpa [d₀] using hpos.ne')
  have hfun : (fun t : ℝ ↦ meanSIR a_t Rg (w + (t : ℂ) • v)) =
      fun t : ℝ ↦ (‖z₀‖ ^ 2 + (2 * (z₀ * star z₁).re) * t + ‖z₁‖ ^ 2 * t ^ 2) /
        (d₀ + (2 * q₁) * t + d₂ * t ^ 2) := by
    ext t; simp only [meanSIR_def, hnum_eq t, hden_eq t]
  have hval : ((2 * (z₀ * star z₁).re) * (d₀ + (2 * q₁) * 0 + d₂ * 0 ^ 2) -
      (‖z₀‖ ^ 2 + (2 * (z₀ * star z₁).re) * 0 + ‖z₁‖ ^ 2 * 0 ^ 2) * (2 * q₁)) /
        (d₀ + (2 * q₁) * 0 + d₂ * 0 ^ 2) ^ 2 =
      2 * (star v ⬝ᵥ wirtingerGradMeanSIR a_t Rg w).re := by
    have h1 : (((d₀ : ℂ)⁻¹ * z₀) * star z₁).re = d₀⁻¹ * (z₀ * star z₁).re := by
      rw [mul_assoc, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have h2 : (((‖z₀‖ ^ 2 / d₀ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rg *ᵥ w))).re =
        (‖z₀‖ ^ 2 / d₀ ^ 2) * q₁ := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [wirtingerGradMeanSIR_def, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, (star_star_dotProduct a_t v).symm, Complex.sub_re]
    change _ = 2 * ((((d₀ : ℂ)⁻¹ * z₀) * star z₁).re -
      (((‖z₀‖ ^ 2 / d₀ ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (Rg *ᵥ w))).re)
    rw [h1, h2]; field_simp [hpos.ne']; ring
  rw [hfun, ← hval]; exact hquot

/-- Riemannian tangent-space projection
$\mathrm{Proj}_w(g)_m = g_m - \frac{\mathrm{Re}(g_m \overline{w_m})}{|w_m|^2} w_m$ onto
$T_w \mathcal{M}_{\mathrm{CM}}$. -/
noncomputable def riemannianProjectCM (w g : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ g m - (((g m * star (w m)).re / ‖w m‖ ^ 2 : ℝ) : ℂ) * w m
theorem riemannianProjectCM_def (w g : Fin M → ℂ) :
    riemannianProjectCM w g =
      fun m ↦ g m - (((g m * star (w m)).re / ‖w m‖ ^ 2 : ℝ) : ℂ) * w m := by rfl
@[simp, grind =] theorem riemannianProjectCM_apply (w g : Fin M → ℂ) (m : Fin M) :
    riemannianProjectCM w g m =
      g m - (((g m * star (w m)).re / ‖w m‖ ^ 2 : ℝ) : ℂ) * w m := by rfl

/-- `riemannianProjectCM w g` lies in `constantModulusTangentSpace w` whenever all components of
$w$ are non-zero. -/
theorem riemannianProjectCM_mem_constantModulusTangentSpace {w : Fin M → ℂ}
    (hw : ∀ m, w m ≠ 0) (g : Fin M → ℂ) :
    riemannianProjectCM w g ∈ constantModulusTangentSpace w := by
  rw [mem_constantModulusTangentSpace_iff]; intro m
  rw [riemannianProjectCM_apply, sub_mul, mul_assoc]
  have hww : w m * star (w m) = ((‖w m‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_ne : ‖w m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw m))
  rw [hww, ← Complex.ofReal_mul, div_mul_cancel₀ _ hnorm_ne, Complex.sub_re, Complex.ofReal_re,
    sub_self]

/-- `riemannianProjectCM w` acts as the identity on vectors $g \in T_w \mathcal{M}_{\mathrm{CM}}$.
-/
theorem riemannianProjectCM_eq_self_of_mem {w g : Fin M → ℂ}
    (hg : g ∈ constantModulusTangentSpace w) : riemannianProjectCM w g = g := by
  ext m; rw [riemannianProjectCM_apply, mem_constantModulusTangentSpace_iff.mp hg m, zero_div,
    Complex.ofReal_zero, zero_mul, sub_zero]

/-- Orthogonality of the projection residual $g - \mathrm{Proj}_w(g)$ in the real Euclidean inner
product $\mathrm{Re}(\langle \cdot, \cdot \rangle)$ to every $v \in T_w \mathcal{M}_{\mathrm{CM}}$.
-/
theorem riemannianProjectCM_ortho (w g : Fin M → ℂ) {v : Fin M → ℂ}
    (hv : v ∈ constantModulusTangentSpace w) :
    (star (g - riemannianProjectCM w g) ⬝ᵥ v).re = 0 := by
  rw [dotProduct, Complex.re_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  let c : ℝ := (g m * star (w m)).re / ‖w m‖ ^ 2
  have hdiff : (g - riemannianProjectCM w g) m = (c : ℂ) * w m := by
    rw [Pi.sub_apply, riemannianProjectCM_apply, sub_sub_cancel]
  have hprod : star ((g - riemannianProjectCM w g) m) * v m = (c : ℂ) * (star (w m) * v m) := by
    rw [hdiff, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
  rw [Pi.star_apply, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_comm (star (w m)) (v m), mem_constantModulusTangentSpace_iff.mp hv m, mul_zero]

/-- Least-squares optimality of `riemannianProjectCM`: among all tangent vectors
$v \in T_w \mathcal{M}_{\mathrm{CM}}$, `riemannianProjectCM w g` minimizes $\|g - v\|_2^2$ whenever
all components of $w$ are non-zero. -/
theorem vecNormSq_sub_riemannianProjectCM_le {w : Fin M → ℂ} (hw : ∀ m, w m ≠ 0)
    (g : Fin M → ℂ) {v : Fin M → ℂ} (hv : v ∈ constantModulusTangentSpace w) :
    vecNormSq (g - riemannianProjectCM w g) ≤ vecNormSq (g - v) := by
  let p := riemannianProjectCM w g; let r := g - p; let d := p - v
  have hp := riemannianProjectCM_mem_constantModulusTangentSpace hw g
  have hd : d ∈ constantModulusTangentSpace w := mem_constantModulusTangentSpace_iff.mpr fun m ↦ by
    dsimp only [d]; rw [Pi.sub_apply, sub_mul, Complex.sub_re,
      mem_constantModulusTangentSpace_iff.mp hp m, mem_constantModulusTangentSpace_iff.mp hv m,
      sub_self]
  have hortho : (star r ⬝ᵥ d).re = 0 := riemannianProjectCM_ortho w g hd
  have hdecomp : g - v = r + d := by dsimp only [r, d]; abel
  have hpyth : vecNormSq (r + d) = vecNormSq r + 2 * (star r ⬝ᵥ d).re + vecNormSq d := by
    rw [← (star_dotProduct_self_eq_vecNormSq (r + d)).2,
      ← (star_dotProduct_self_eq_vecNormSq r).2, ← (star_dotProduct_self_eq_vecNormSq d).2]
    have hexpand : star (r + d) ⬝ᵥ (r + d) =
        star r ⬝ᵥ r + (star r ⬝ᵥ d + star (star r ⬝ᵥ d)) + star d ⬝ᵥ d := by
      simp only [star_add, add_dotProduct, dotProduct_add, (star_star_dotProduct r d).symm]; ring
    rw [hexpand, Complex.add_re, Complex.add_re, Complex.add_re, RCLike.star_def, Complex.conj_re]
    ring
  rw [hdecomp, hpyth, hortho, mul_zero, add_zero]; linarith [vecNormSq_nonneg d]

/-- Riemannian gradient $\mathrm{grad}\, f(w) = \mathrm{Proj}_w(\nabla_{w^*} f(w))$ of `meanSIR` on
the constant-modulus manifold $\mathcal{M}_{\mathrm{CM}}$. -/
noncomputable def riemannianGradMeanSIR (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin M → ℂ) : Fin M → ℂ := riemannianProjectCM w (wirtingerGradMeanSIR a_t Rg w)
theorem riemannianGradMeanSIR_def (a_t : Fin M → ℂ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin M → ℂ) :
    riemannianGradMeanSIR a_t Rg w = riemannianProjectCM w (wirtingerGradMeanSIR a_t Rg w) := by rfl

/-- `riemannianGradMeanSIR a_t Rg w` lies in `constantModulusTangentSpace w` whenever all
components of $w$ are non-zero. -/
theorem riemannianGradMeanSIR_mem_constantModulusTangentSpace (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) {w : Fin M → ℂ} (hw : ∀ m, w m ≠ 0) :
    riemannianGradMeanSIR a_t Rg w ∈ constantModulusTangentSpace w :=
  riemannianProjectCM_mem_constantModulusTangentSpace hw (wirtingerGradMeanSIR a_t Rg w)

/-- On $T_w \mathcal{M}_{\mathrm{CM}}$, the real Euclidean pairing against `wirtingerGradMeanSIR`
coincides with the pairing against `riemannianGradMeanSIR`. -/
theorem re_dotProduct_wirtingerGradMeanSIR_eq_riemannianGradMeanSIR (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) {w v : Fin M → ℂ} (hv : v ∈ constantModulusTangentSpace w) :
    (star v ⬝ᵥ wirtingerGradMeanSIR a_t Rg w).re =
      (star v ⬝ᵥ riemannianGradMeanSIR a_t Rg w).re := by
  let g := wirtingerGradMeanSIR a_t Rg w
  have hortho := riemannianProjectCM_ortho w g hv
  rw [star_sub, sub_dotProduct, Complex.sub_re, re_star_dotProduct_comm g v,
    re_star_dotProduct_comm (riemannianProjectCM w g) v] at hortho
  exact sub_eq_zero.mp hortho

/-- First-order Riemannian stationarity characterization: when $R_g$ is Hermitian,
$\mathrm{Re}(w^H R_g w) > 0$, and every component of $w$ is non-zero, `riemannianGradMeanSIR`
vanishes at $w$ iff every $v \in T_w \mathcal{M}_{\mathrm{CM}}$ has zero directional derivative of
`meanSIR` at $t = 0$. -/
theorem riemannianGradMeanSIR_eq_zero_iff_forall_hasDerivAt (a_t : Fin M → ℂ)
    {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg : Rg.IsHermitian) {w : Fin M → ℂ}
    (hpos : 0 < (star w ⬝ᵥ (Rg *ᵥ w)).re) (hw : ∀ m, w m ≠ 0) :
    riemannianGradMeanSIR a_t Rg w = 0 ↔ ∀ v ∈ constantModulusTangentSpace w,
      HasDerivAt (fun t : ℝ ↦ meanSIR a_t Rg (w + (t : ℂ) • v)) 0 0 := by
  refine ⟨fun hzero v hv ↦ ?_, fun hall ↦ ?_⟩
  · have hd := hasDerivAt_meanSIR_line a_t hRg hpos v
    rw [re_dotProduct_wirtingerGradMeanSIR_eq_riemannianGradMeanSIR a_t Rg hv, hzero,
      dotProduct_zero, Complex.zero_re, mul_zero] at hd; exact hd
  · let g := riemannianGradMeanSIR a_t Rg w
    have hg_mem := riemannianGradMeanSIR_mem_constantModulusTangentSpace a_t Rg hw
    have huniq := (hasDerivAt_meanSIR_line a_t hRg hpos g).unique (hall g hg_mem)
    rw [re_dotProduct_wirtingerGradMeanSIR_eq_riemannianGradMeanSIR a_t Rg hg_mem,
      (star_dotProduct_self_eq_vecNormSq g).2] at huniq
    exact vecNormSq_eq_zero_iff.mp (by linarith)

/-- Element-wise normalization retraction
$\mathrm{Retr}_w(v)_m = \sqrt{P_m}\, (w_m + v_m) / |w_m + v_m|$ onto $\mathcal{M}_{\mathrm{CM}}$. -/
noncomputable def constantModulusRetr (P_m : ℝ) (w v : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt P_m / ‖w m + v m‖ : ℂ) * (w m + v m)
theorem constantModulusRetr_def (P_m : ℝ) (w v : Fin M → ℂ) :
    constantModulusRetr P_m w v = fun m ↦ (Real.sqrt P_m / ‖w m + v m‖ : ℂ) * (w m + v m) := by rfl
@[simp, grind =] theorem constantModulusRetr_apply (P_m : ℝ) (w v : Fin M → ℂ) (m : Fin M) :
    constantModulusRetr P_m w v m = (Real.sqrt P_m / ‖w m + v m‖ : ℂ) * (w m + v m) := by rfl

private theorem norm_sqrt_div_norm_mul {P_m : ℝ} (hP : 0 ≤ P_m) {z : ℂ} (hz : z ≠ 0) :
    ‖(Real.sqrt P_m / ‖z‖ : ℂ) * z‖ = Real.sqrt P_m := by
  have hsq : ‖(Real.sqrt P_m / ‖z‖ : ℂ) * z‖ ^ 2 = P_m := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg P_m), Real.norm_of_nonneg (norm_nonneg z),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz), Real.sq_sqrt hP]
  rw [← Real.sqrt_sq (norm_nonneg ((Real.sqrt P_m / ‖z‖ : ℂ) * z)), hsq]

/-- `constantModulusRetr P_m w v` lies on `constantModulusManifold (fun _ ↦ P_m)` whenever
$P_m \ge 0$ and every component $w_m + v_m$ is non-zero. -/
theorem constantModulusRetr_mem_constantModulusManifold {P_m : ℝ} (hP : 0 ≤ P_m)
    {w v : Fin M → ℂ} (h : ∀ m, w m + v m ≠ 0) :
    constantModulusRetr P_m w v ∈ constantModulusManifold (fun _ ↦ P_m) :=
  mem_constantModulusManifold_iff.mpr fun m ↦ norm_sqrt_div_norm_mul hP (h m)

/-- Zero-step consistency of the retraction: $\mathrm{Retr}_w(0) = w$ whenever $P_m \ge 0$ and
$w \in \mathcal{M}_{\mathrm{CM}}(P_m)$. -/
theorem constantModulusRetr_zero {P_m : ℝ} (hP : 0 ≤ P_m) {w : Fin M → ℂ}
    (hw : w ∈ constantModulusManifold (fun _ ↦ P_m)) : constantModulusRetr P_m w 0 = w := by
  ext m; rw [constantModulusRetr_apply, Pi.zero_apply, add_zero]
  by_cases hPm : P_m = 0
  · subst hPm
    have hwm : w m = 0 := by simpa [Real.sqrt_zero] using mem_constantModulusManifold_iff.mp hw m
    simp [hwm]
  · have hnorm_eq : ‖w m‖ = Real.sqrt P_m := mem_constantModulusManifold_iff.mp hw m
    have hnorm_ne : (‖w m‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (hnorm_eq ▸ Real.sqrt_pos.mpr (lt_of_le_of_ne hP (Ne.symm hPm))).ne'
    rw [← hnorm_eq, div_self hnorm_ne, one_mul]

/-- First-order retraction tangency of `constantModulusRetr`: for $P_m > 0$,
$w \in \mathcal{M}_{\mathrm{CM}}(P_m)$, and $v \in T_w \mathcal{M}_{\mathrm{CM}}$,
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Retr}_w(t v) = v$. -/
theorem hasDerivAt_constantModulusRetr {P_m : ℝ} (hP : 0 < P_m) {w v : Fin M → ℂ}
    (hw : w ∈ constantModulusManifold (fun _ ↦ P_m)) (hv : v ∈ constantModulusTangentSpace w) :
    HasDerivAt (fun t : ℝ ↦ constantModulusRetr P_m w ((t : ℂ) • v)) v 0 := by
  rw [hasDerivAt_pi]; intro m
  have hwm_sq : ‖w m‖ ^ 2 = P_m := by
    rw [mem_constantModulusManifold_iff.mp hw m, Real.sq_sqrt hP.le]
  have hortho_m : (w m * star (v m)).re = 0 := by
    have hconj : star (v m * star (w m)) = w m * star (v m) := by rw [star_mul, star_star, mul_comm]
    have hre : (star (v m * star (w m))).re = (v m * star (w m)).re := Complex.conj_re _
    rw [← hconj, hre, mem_constantModulusTangentSpace_iff.mp hv m]
  have hnorm_fun : ∀ t : ℝ, ‖w m + (t : ℂ) * v m‖ =
      Real.sqrt (P_m + ‖v m‖ ^ 2 * t ^ 2) := fun t ↦ by
    have hsq := norm_add_ofReal_mul_sq (w m) (v m) t
    rw [hwm_sq, hortho_m, mul_zero, zero_mul, add_zero] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (w m + (t : ℂ) * v m)), hsq]
  have hq : HasDerivAt (fun t : ℝ ↦ P_m + ‖v m‖ ^ 2 * t ^ 2) 0 0 := by
    simpa using hasDerivAt_quad_zero P_m 0 (‖v m‖ ^ 2)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (P_m + ‖v m‖ ^ 2 * t ^ 2)) 0 0 := by
    simpa using hq.sqrt (by simpa using hP.ne')
  have hsqrt_pos : Real.sqrt P_m ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hscale_real :
      HasDerivAt (fun t : ℝ ↦ Real.sqrt P_m / Real.sqrt (P_m + ‖v m‖ ^ 2 * t ^ 2)) 0 0 := by
    simpa [div_eq_mul_inv] using
      (hsqrt.fun_inv (by simpa using hsqrt_pos)).const_mul (Real.sqrt P_m)
  have hscale_c : HasDerivAt
      (fun t : ℝ ↦ ((Real.sqrt P_m / Real.sqrt (P_m + ‖v m‖ ^ 2 * t ^ 2) : ℝ) : ℂ)) (0 : ℂ) 0 := by
    simpa using hscale_real.ofReal_comp
  have hlin : HasDerivAt (fun t : ℝ ↦ w m + (t : ℂ) * v m) (v m) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (v m)).const_add (w m)
  have hprod := hscale_c.fun_mul hlin
  have hval : (0 : ℂ) * (w m + ((0 : ℝ) : ℂ) * v m) +
      ((Real.sqrt P_m / Real.sqrt (P_m + ‖v m‖ ^ 2 * (0 : ℝ) ^ 2) : ℝ) : ℂ) * v m = v m := by
    simp [div_self hsqrt_pos]
  rw [hval] at hprod
  have hcongr : (fun t : ℝ ↦ constantModulusRetr P_m w ((t : ℂ) • v) m) = fun t : ℝ ↦
      ((Real.sqrt P_m / Real.sqrt (P_m + ‖v m‖ ^ 2 * t ^ 2) : ℝ) : ℂ) * (w m + (t : ℂ) * v m) := by
    ext t; rw [constantModulusRetr_apply, Pi.smul_apply, smul_eq_mul, hnorm_fun t,
      Complex.ofReal_div]
  rwa [hcongr]

/-- Maximum-ratio transmission (MRT) constant-modulus initialization
$w_0^{\mathrm{MRT}} = \sqrt{P_m}\, a_t \oslash |a_t|$. -/
noncomputable def mrtInitWeight (P_m : ℝ) (a_t : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt P_m / ‖a_t m‖ : ℂ) * a_t m
theorem mrtInitWeight_def (P_m : ℝ) (a_t : Fin M → ℂ) :
    mrtInitWeight P_m a_t = fun m ↦ (Real.sqrt P_m / ‖a_t m‖ : ℂ) * a_t m := by rfl
@[simp, grind =] theorem mrtInitWeight_apply (P_m : ℝ) (a_t : Fin M → ℂ) (m : Fin M) :
    mrtInitWeight P_m a_t m = (Real.sqrt P_m / ‖a_t m‖ : ℂ) * a_t m := by rfl

/-- `mrtInitWeight P_m a_t` lies on `constantModulusManifold (fun _ ↦ P_m)` whenever $P_m \ge 0$
and all components of $a_t$ are non-zero. -/
theorem mrtInitWeight_mem_constantModulusManifold {P_m : ℝ} (hP : 0 ≤ P_m)
    {a_t : Fin M → ℂ} (ha_t : ∀ m, a_t m ≠ 0) :
    mrtInitWeight P_m a_t ∈ constantModulusManifold (fun _ ↦ P_m) :=
  mem_constantModulusManifold_iff.mpr fun m ↦ norm_sqrt_div_norm_mul hP (ha_t m)

private theorem riemannianProjectCM_smul_ofReal (w : Fin M → ℂ) (c : ℝ) :
    riemannianProjectCM w ((c : ℂ) • w) = 0 := by
  ext m; rw [riemannianProjectCM_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hwm : w m = 0
  · simp [hwm]
  · have hww : (c : ℂ) * w m * star (w m) = ((c * ‖w m‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul]
    rw [hww, Complex.ofReal_re, mul_div_cancel_right₀ c (pow_ne_zero 2 (norm_ne_zero_iff.mpr hwm)),
      sub_self]

/-- Stationarity of the MRT constant-modulus initializer under symmetric array geometry: when
$P_m > 0$, $r_0 > 0$, every component of $a_t$ has modulus $r_0$, and $R_g a_t = \lambda a_t$ for
$\lambda \in \mathbb{R}$, `riemannianGradMeanSIR a_t Rg (mrtInitWeight P_m a_t) = 0`. -/
theorem riemannianGradMeanSIR_mrtInitWeight_eq_zero_of_symmetric {P_m r_0 lam : ℝ}
    (hP : 0 < P_m) (hr : 0 < r_0) {a_t : Fin M → ℂ} (ha_mod : ∀ m, ‖a_t m‖ = r_0)
    {Rg : Matrix (Fin M) (Fin M) ℂ} (hRg_sym : Rg *ᵥ a_t = (lam : ℂ) • a_t) :
    riemannianGradMeanSIR a_t Rg (mrtInitWeight P_m a_t) = 0 := by
  let w0 := mrtInitWeight P_m a_t
  have hP_sqrt_ne : Real.sqrt P_m ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hw0_eq : w0 = ((Real.sqrt P_m / r_0 : ℝ) : ℂ) • a_t := by
    ext m; dsimp only [w0]; rw [mrtInitWeight_apply, ha_mod m, Complex.ofReal_div, Pi.smul_apply,
      smul_eq_mul]
  have hat_eq : a_t = ((r_0 / Real.sqrt P_m : ℝ) : ℂ) • w0 := by
    rw [hw0_eq, smul_smul, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm r_0 (Real.sqrt P_m),
      div_self (mul_ne_zero hP_sqrt_ne hr.ne'), Complex.ofReal_one, one_smul]
  have hRg_w0 : Rg *ᵥ w0 = (lam : ℂ) • w0 := by rw [hw0_eq, mulVec_smul, hRg_sym, smul_comm]
  let z_re : ℝ := (Real.sqrt P_m / r_0) * vecNormSq a_t
  have hdot_real : star a_t ⬝ᵥ w0 = (z_re : ℂ) := by
    dsimp only [z_re]; rw [hw0_eq, dotProduct_smul, (star_dotProduct_self_eq_vecNormSq a_t).1,
      smul_eq_mul, Complex.ofReal_mul]
  let d : ℝ := (star w0 ⬝ᵥ (Rg *ᵥ w0)).re; let s : ℝ := ‖(z_re : ℂ)‖ ^ 2 / d ^ 2
  have hwirt_collinear : wirtingerGradMeanSIR a_t Rg w0 =
      ((d⁻¹ * z_re * (r_0 / Real.sqrt P_m) - s * lam : ℝ) : ℂ) • w0 := by
    rw [wirtingerGradMeanSIR_def, hdot_real]
    change (((d : ℂ)⁻¹ * (z_re : ℂ)) • a_t - (s : ℂ) • (Rg *ᵥ w0)) = _
    rw [hat_eq, hRg_w0, smul_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring
  rw [riemannianGradMeanSIR_def]; change riemannianProjectCM w0 (wirtingerGradMeanSIR a_t Rg w0) = 0
  rw [hwirt_collinear, riemannianProjectCM_smul_ofReal]

/-- MVDR-projected constant-modulus initialization
$w_0 = \sqrt{P_m}\, w_{\mathrm{MVDR}} \oslash |w_{\mathrm{MVDR}}|$. -/
noncomputable def mvdrProjectedInitWeight (P_m : ℝ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a_t : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt P_m / ‖mvdrWeight Rg a_t m‖ : ℂ) * mvdrWeight Rg a_t m
theorem mvdrProjectedInitWeight_def (P_m : ℝ) (Rg : Matrix (Fin M) (Fin M) ℂ) (a_t : Fin M → ℂ) :
    mvdrProjectedInitWeight P_m Rg a_t =
      fun m ↦ (Real.sqrt P_m / ‖mvdrWeight Rg a_t m‖ : ℂ) * mvdrWeight Rg a_t m := by rfl
@[simp, grind =] theorem mvdrProjectedInitWeight_apply (P_m : ℝ) (Rg : Matrix (Fin M) (Fin M) ℂ)
    (a_t : Fin M → ℂ) (m : Fin M) : mvdrProjectedInitWeight P_m Rg a_t m =
      (Real.sqrt P_m / ‖mvdrWeight Rg a_t m‖ : ℂ) * mvdrWeight Rg a_t m := by rfl

/-- `mvdrProjectedInitWeight P_m Rg a_t` lies on `constantModulusManifold (fun _ ↦ P_m)` whenever
$P_m \ge 0$ and every component of `mvdrWeight Rg a_t` is non-zero. -/
theorem mvdrProjectedInitWeight_mem_constantModulusManifold {P_m : ℝ} (hP : 0 ≤ P_m)
    {Rg : Matrix (Fin M) (Fin M) ℂ} {a_t : Fin M → ℂ} (h : ∀ m, mvdrWeight Rg a_t m ≠ 0) :
    mvdrProjectedInitWeight P_m Rg a_t ∈ constantModulusManifold (fun _ ↦ P_m) :=
  mem_constantModulusManifold_iff.mpr fun m ↦ norm_sqrt_div_norm_mul hP (h m)

/-- Riemannian constant-modulus beamformer iterate sequence
$w_{k+1} = \mathrm{Retr}_{w_k}(\eta\, \mathrm{grad}\, f(w_k))$ initialized at
`mvdrProjectedInitWeight P_m Rg a_t`. -/
noncomputable def riemannianBeamformerIter (P_m η : ℝ) (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) : ℕ → (Fin M → ℂ)
  | 0 => mvdrProjectedInitWeight P_m Rg a_t
  | k + 1 => constantModulusRetr P_m (riemannianBeamformerIter P_m η a_t Rg k)
      ((η : ℂ) • riemannianGradMeanSIR a_t Rg (riemannianBeamformerIter P_m η a_t Rg k))
@[simp, grind =] theorem riemannianBeamformerIter_zero (P_m η : ℝ) (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) :
    riemannianBeamformerIter P_m η a_t Rg 0 = mvdrProjectedInitWeight P_m Rg a_t := by rfl
@[simp, grind =] theorem riemannianBeamformerIter_succ (P_m η : ℝ) (a_t : Fin M → ℂ)
    (Rg : Matrix (Fin M) (Fin M) ℂ) (k : ℕ) :
    riemannianBeamformerIter P_m η a_t Rg (k + 1) =
      constantModulusRetr P_m (riemannianBeamformerIter P_m η a_t Rg k)
        ((η : ℂ) • riemannianGradMeanSIR a_t Rg (riemannianBeamformerIter P_m η a_t Rg k)) := by rfl

end ManifoldOptimization

/-! ### 2. Concrete 3D LEO Satellite Formation Symmetry, Spanning, and Witness (Section V-A) -/

section LEOFormation

/-- Two-satellite 3D LEO formation positions $p_0 = (-150, 0, 600)$ and $p_1 = (150, 0, 600)$. -/
noncomputable def leoFormationPos : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun m ↦ WithLp.toLp 2 (if m = 0 then ![-150, 0, 600] else ![150, 0, 600])
theorem leoFormationPos_def : leoFormationPos =
    fun m ↦ WithLp.toLp 2 (if m = 0 then ![-150, 0, 600] else ![150, 0, 600]) := by rfl
/-- Airborne target position $q^\star = (0, 0, 10) \in \mathbb{R}^3$. -/
noncomputable def leoFormationTarget : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 10]
theorem leoFormationTarget_def : leoFormationTarget = WithLp.toLp 2 ![0, 0, 10] := by rfl
/-- Compact 3D protection region $\mathcal{G} = \overline{B}(0, 20) \subset \mathbb{R}^3$. -/
noncomputable def leoFormationProtectionRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 20
theorem leoFormationProtectionRegion_def :
    leoFormationProtectionRegion = Metric.closedBall 0 20 := by rfl

private noncomputable def leoReflectX :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 ↦ if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
private theorem leoReflectX_pos_zero : leoReflectX (leoFormationPos 0) = leoFormationPos 1 := by
  ext i; fin_cases i <;> simp [leoReflectX, leoFormationPos]
private theorem leoReflectX_pos_one : leoReflectX (leoFormationPos 1) = leoFormationPos 0 := by
  ext i; fin_cases i <;> simp [leoReflectX, leoFormationPos]
private theorem leoReflectX_target : leoReflectX leoFormationTarget = leoFormationTarget := by
  ext i; fin_cases i <;> simp [leoReflectX, leoFormationTarget]
private theorem leoReflectX_preimage_protectionRegion :
    leoReflectX ⁻¹' leoFormationProtectionRegion = leoFormationProtectionRegion := by
  ext q; simp [leoFormationProtectionRegion, Metric.mem_closedBall, dist_zero_right]
private theorem elemRange_leoReflectX (q : EuclideanSpace ℝ (Fin 3)) :
    elemRange leoFormationPos (leoReflectX q) 0 = elemRange leoFormationPos q 1 ∧
      elemRange leoFormationPos (leoReflectX q) 1 = elemRange leoFormationPos q 0 :=
  ⟨by rw [elemRange_apply, elemRange_apply, ← leoReflectX_pos_one, ← map_sub, leoReflectX.norm_map],
   by rw [elemRange_apply, elemRange_apply, ← leoReflectX_pos_zero, ← map_sub,
        leoReflectX.norm_map]⟩
private theorem nearFieldSteeringVec_leoReflectX (k : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    nearFieldSteeringVec leoFormationPos k (leoReflectX q) 0 =
      nearFieldSteeringVec leoFormationPos k q 1 ∧
    nearFieldSteeringVec leoFormationPos k (leoReflectX q) 1 =
      nearFieldSteeringVec leoFormationPos k q 0 := by
  obtain ⟨h0, h1⟩ := elemRange_leoReflectX q
  simp only [nearFieldSteeringVec_apply, h0, h1, and_self]
private theorem leoFormationPos_z (m : Fin 2) : (leoFormationPos m).ofLp 2 = 600 := by
  dsimp only [leoFormationPos]; split_ifs <;> rfl
private theorem abs_ofLp_le_norm (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |x.ofLp i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; simpa using (EuclideanSpace.norm_eq x ▸
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖)
      (Finset.mem_univ i)))
private theorem le_elemRange_leoFormationPos {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ leoFormationProtectionRegion) (m : Fin 2) :
    580 ≤ elemRange leoFormationPos q m := by
  rw [elemRange_apply]
  have hq_z : |q.ofLp 2| ≤ 20 := (abs_ofLp_le_norm q 2).trans
    (by simpa [leoFormationProtectionRegion, Metric.mem_closedBall, dist_zero_right] using hq)
  have hdiff_z : 580 ≤ |(q - leoFormationPos m).ofLp 2| := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, leoFormationPos_z,
      abs_of_nonpos (by linarith [(abs_le.mp hq_z).2])]
    linarith [(abs_le.mp hq_z).2]
  exact hdiff_z.trans (abs_ofLp_le_norm (q - leoFormationPos m) 2)
private theorem leoFormationTarget_ne_pos (m : Fin 2) : leoFormationTarget ≠ leoFormationPos m := by
  intro hm; have hz : leoFormationTarget.ofLp 2 = (leoFormationPos m).ofLp 2 := by rw [hm]
  rw [leoFormationPos_z] at hz; change (10 : ℝ) = 600 at hz; norm_num at hz
private theorem continuousOn_leoFormationSteering (k : ℝ) :
    ContinuousOn (nearFieldSteeringVec leoFormationPos k) leoFormationProtectionRegion :=
  continuousOn_nearFieldSteeringVec leoFormationPos k fun q hq m hqm ↦ by
    have hle := le_elemRange_leoFormationPos hq m
    rw [hqm, elemRange_apply, sub_self, norm_zero] at hle; norm_num at hle

/-- Concrete 3D LEO instantiation of MRT constant-modulus stationarity: by reflection symmetry
$(x, y, z) \mapsto (-x, y, z)$ preserving $\overline{B}(0, 20)$ and 3D Lebesgue `volume` while
swapping the two satellites and fixing `leoFormationTarget`, $a_t(0) = a_t(1)$,
$(R_g)_{0,0} = (R_g)_{1,1}$, $(R_g)_{0,1} = (R_g)_{1,0}$, $R_g a_t$ is a real scalar multiple of
$a_t$, and `riemannianGradMeanSIR a_t Rg (mrtInitWeight (64 / 2) a_t) = 0`. -/
theorem riemannianGradMeanSIR_mrtInitWeight_leoFormation :
    let k := wavenumber (3 / 20); let a := nearFieldSteeringVec leoFormationPos k
    let a_t := a leoFormationTarget
    let Rg := spatialCovarianceMatrix a volume leoFormationProtectionRegion
    a_t 0 = a_t 1 ∧ Rg 0 0 = Rg 1 1 ∧ Rg 0 1 = Rg 1 0 ∧
      (∃ lam : ℝ, Rg *ᵥ a_t = (lam : ℂ) • a_t) ∧
      riemannianGradMeanSIR a_t Rg (mrtInitWeight (64 / (2 : ℝ)) a_t) = 0 := by
  dsimp only
  let k := wavenumber (3 / 20); let a := nearFieldSteeringVec leoFormationPos k
  let a_t := a leoFormationTarget; let G := leoFormationProtectionRegion
  let Rg := spatialCovarianceMatrix a volume G
  have hat_sym : a_t 0 = a_t 1 := by
    have h := (nearFieldSteeringVec_leoReflectX k leoFormationTarget).1
    rwa [leoReflectX_target] at h
  have hmp := leoReflectX.measurePreserving
  have hemb : MeasurableEmbedding leoReflectX := leoReflectX.toMeasurableEquiv.measurableEmbedding
  have hM00 : steeringMomentMatrix a (volume.restrict G) 0 0 =
      steeringMomentMatrix a (volume.restrict G) 1 1 := by
    rw [steeringMomentMatrix_apply, steeringMomentMatrix_apply]
    have hpre := hmp.setIntegral_preimage_emb hemb (fun q ↦ a q 1 * star (a q 1)) G
    rw [leoReflectX_preimage_protectionRegion] at hpre; rw [← hpre]
    refine setIntegral_congr_fun measurableSet_closedBall fun q _ ↦ ?_
    dsimp only [a]; rw [(nearFieldSteeringVec_leoReflectX k q).2]
  have hM01 : steeringMomentMatrix a (volume.restrict G) 0 1 =
      steeringMomentMatrix a (volume.restrict G) 1 0 := by
    rw [steeringMomentMatrix_apply, steeringMomentMatrix_apply]
    have hpre := hmp.setIntegral_preimage_emb hemb (fun q ↦ a q 1 * star (a q 0)) G
    rw [leoReflectX_preimage_protectionRegion] at hpre; rw [← hpre]
    refine setIntegral_congr_fun measurableSet_closedBall fun q _ ↦ ?_
    dsimp only [a]; rw [(nearFieldSteeringVec_leoReflectX k q).1,
      (nearFieldSteeringVec_leoReflectX k q).2]
  have hRg00 : Rg 0 0 = Rg 1 1 := by
    dsimp only [Rg]; rw [spatialCovarianceMatrix_def, Matrix.smul_apply, Matrix.smul_apply, hM00]
  have hRg01 : Rg 0 1 = Rg 1 0 := by
    dsimp only [Rg]; rw [spatialCovarianceMatrix_def, Matrix.smul_apply, Matrix.smul_apply, hM01]
  have hHerm := isHermitian_spatialCovarianceMatrix a volume G
  have hRg00_real : Rg 0 0 = ((Rg 0 0).re : ℂ) := by
    have h := congrFun (congrFun hHerm.eq 0) 0; rw [conjTranspose_apply, RCLike.star_def] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  have hRg01_real : Rg 0 1 = ((Rg 0 1).re : ℂ) := by
    have h := congrFun (congrFun hHerm.eq 1) 0; rw [conjTranspose_apply, RCLike.star_def] at h
    change (starRingEnd ℂ) (Rg 0 1) = Rg 1 0 at h; rw [← hRg01] at h
    exact (Complex.conj_eq_iff_re.mp h).symm
  let lam : ℝ := (Rg 0 0).re + (Rg 0 1).re
  have heig : Rg *ᵥ a_t = (lam : ℂ) • a_t := by
    ext m; fin_cases m
    · change (Rg *ᵥ a_t) 0 = ((lam : ℂ) • a_t) 0
      rw [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, ← hat_sym,
        hRg00_real, hRg01_real]; dsimp only [lam]; push_cast; ring
    · change (Rg *ᵥ a_t) 1 = ((lam : ℂ) • a_t) 1
      rw [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hat_sym, ← hRg01,
        ← hRg00, hRg00_real, hRg01_real]; dsimp only [lam]; push_cast; ring
  let r₀ : ℝ := (elemRange leoFormationPos leoFormationTarget 0)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (elemRange_pos_iff.mpr (leoFormationTarget_ne_pos 0))
  have ha_mod : ∀ m : Fin 2, ‖a_t m‖ = r₀ := fun m ↦ by
    fin_cases m
    · exact norm_nearFieldSteeringVec_apply leoFormationPos k leoFormationTarget 0
    · change ‖a_t 1‖ = r₀; rw [← hat_sym]
      exact norm_nearFieldSteeringVec_apply leoFormationPos k leoFormationTarget 0
  exact ⟨hat_sym, hRg00, hRg01, ⟨lam, heig⟩,
    riemannianGradMeanSIR_mrtInitWeight_eq_zero_of_symmetric (by norm_num) hr₀_pos ha_mod heig⟩

/-- Full-rank steering span on the 3D LEO protection ball: for any wavenumber $k \in \mathbb{R}$,
the image of $\overline{B}(0, 20)$ under `nearFieldSteeringVec leoFormationPos k` spans
$\mathbb{C}^2$. -/
theorem span_leoFormationProtectionRegion_eq_top (k : ℝ) :
    Submodule.span ℂ (nearFieldSteeringVec leoFormationPos k '' leoFormationProtectionRegion) =
      ⊤ := by
  let a := nearFieldSteeringVec leoFormationPos k; let G := leoFormationProtectionRegion
  let q₀ : EuclideanSpace ℝ (Fin 3) := 0
  let q₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 0]
  have hq₀ : q₀ ∈ G := Metric.mem_closedBall_self (by norm_num)
  have hq₁ : q₁ ∈ G := by
    change q₁ ∈ Metric.closedBall 0 20; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖q₁‖ ^ 2 = 100 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]; simp [q₁]; norm_num
    nlinarith [norm_nonneg q₁]
  have ha₀_sym : a q₀ 0 = a q₀ 1 := by
    have h := (nearFieldSteeringVec_leoReflectX k 0).1; rw [map_zero] at h; exact h
  have ha₀_ne : a q₀ 0 ≠ 0 := fun h0 ↦ by
    have hn := norm_nearFieldSteeringVec_apply leoFormationPos k q₀ 0
    have hle := le_elemRange_leoFormationPos hq₀ 0
    dsimp only [a] at h0; rw [h0, norm_zero] at hn; exact (inv_ne_zero (by linarith)) hn.symm
  have hr₁_ne : elemRange leoFormationPos q₁ 0 ≠ elemRange leoFormationPos q₁ 1 := fun heq ↦ by
    have hsq0 : elemRange leoFormationPos q₁ 0 ^ 2 = 385600 := by
      rw [elemRange_apply, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
      simp [q₁, leoFormationPos]; norm_num
    have hsq1 : elemRange leoFormationPos q₁ 1 ^ 2 = 379600 := by
      rw [elemRange_apply, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_three]
      simp [q₁, leoFormationPos]; norm_num
    rw [heq, hsq1] at hsq0; norm_num at hsq0
  have hd_ne : a q₁ 0 - a q₁ 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ hr₁_ne <| by
    have hn : ‖a q₁ 0‖ = ‖a q₁ 1‖ := congrArg norm heq; dsimp only [a] at hn
    rwa [norm_nearFieldSteeringVec_apply, norm_nearFieldSteeringVec_apply, _root_.inv_inj] at hn
  rw [Submodule.eq_top_iff']; intro u
  let β : ℂ := (u 0 - u 1) / (a q₁ 0 - a q₁ 1); let α : ℂ := (u 0 - β * a q₁ 0) / a q₀ 0
  have hcomb : α • a q₀ + β • a q₁ = u := by
    ext m; fin_cases m
    · change α * a q₀ 0 + β * a q₁ 0 = u 0
      dsimp only [α]; rw [div_mul_cancel₀ _ ha₀_ne, sub_add_cancel]
    · change α * a q₀ 1 + β * a q₁ 1 = u 1
      rw [← ha₀_sym]; dsimp only [α]; rw [div_mul_cancel₀ _ ha₀_ne]
      have hβ : β * (a q₁ 0 - a q₁ 1) = u 0 - u 1 := div_mul_cancel₀ _ hd_ne
      linear_combination -hβ
  rw [← hcomb]
  exact (Submodule.span ℂ (a '' G)).add_mem
    ((Submodule.span ℂ (a '' G)).smul_mem α (Submodule.subset_span ⟨q₀, hq₀, rfl⟩))
    ((Submodule.span ℂ (a '' G)).smul_mem β (Submodule.subset_span ⟨q₁, hq₁, rfl⟩))

/-- Strict positive definiteness of the 3D LEO spatial interference covariance matrix over
`leoFormationProtectionRegion` for every wavenumber $k \in \mathbb{R}$. -/
theorem posDef_spatialCovarianceMatrix_leoFormation (k : ℝ) :
    (spatialCovarianceMatrix (nearFieldSteeringVec leoFormationPos k) volume
      leoFormationProtectionRegion).PosDef := by
  let a := nearFieldSteeringVec leoFormationPos k; let G := leoFormationProtectionRegion
  have hG_comp : IsCompact G := isCompact_closedBall 0 20
  have ha_cont : ContinuousOn a G := continuousOn_leoFormationSteering k
  have hint : ∀ i j : Fin 2, IntegrableOn (fun q ↦ a q i * star (a q j)) G volume := fun i j ↦
    ((continuous_apply i).comp_continuousOn ha_cont |>.mul
      ((continuous_star.comp (continuous_apply j)).comp_continuousOn ha_cont)).integrableOn_compact
      hG_comp
  have hvol_pos : 0 < volume G :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hvol_real_pos : 0 < volume.real G :=
    ENNReal.ofReal_pos.mp (hvol_pos.trans_eq (ofReal_measureReal hG_comp.measure_lt_top.ne).symm)
  have hHerm := isHermitian_spatialCovarianceMatrix a volume G
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hHerm, fun w hw ↦ ?_⟩
  have hquad_real : star w ⬝ᵥ (spatialCovarianceMatrix a volume G *ᵥ w) =
      ((star w ⬝ᵥ (spatialCovarianceMatrix a volume G *ᵥ w)).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (star_dotProduct_mulVec_of_isHermitian hHerm w w)).symm
  have hpos_re : 0 < (star w ⬝ᵥ (spatialCovarianceMatrix a volume G *ᵥ w)).re := by
    rw [re_quadForm_spatialCovarianceMatrix hint w]; refine mul_pos (inv_pos.mpr hvol_real_pos) ?_
    have hex_q : ∃ q ∈ G, star (a q) ⬝ᵥ w ≠ 0 := by
      by_contra! hall
      have hw_span : w ∈ Submodule.span ℂ (a '' G) := by
        rw [span_leoFormationProtectionRegion_eq_top k]; trivial
      have hzero : star w ⬝ᵥ w = 0 := by
        refine Submodule.span_induction (p := fun u _ ↦ star u ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hw_span
        · rintro _ ⟨q, hq, rfl⟩; exact hall q hq
        · simp
        · intro x y _ _ hx hy; rw [star_add, add_dotProduct, hx, hy, add_zero]
        · intro c x _ hx; rw [star_smul, smul_dotProduct, hx, smul_zero]
      have hn : vecNormSq w = 0 := by
        rw [← (star_dotProduct_self_eq_vecNormSq w).2, hzero, Complex.zero_re]
      exact hw (vecNormSq_eq_zero_iff.mp hn)
    obtain ⟨q_star, hq_star, hne_star⟩ := hex_q
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ ‖star (a q) ⬝ᵥ w‖ ^ 2
    have hf_cont : ContinuousOn f G := by
      have hdot_cont : ContinuousOn (fun q ↦ star (a q) ⬝ᵥ w) G := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
        exact (((continuous_star.comp (continuous_apply 0)).comp_continuousOn ha_cont).mul
          continuousOn_const).add
          (((continuous_star.comp (continuous_apply 1)).comp_continuousOn ha_cont).mul
            continuousOn_const)
      exact (continuous_norm.comp_continuousOn hdot_cont).pow 2
    have hf_pos : 0 < f q_star := sq_pos_of_pos (norm_pos_iff.mpr hne_star)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousOn_iff.mp hf_cont q_star hq_star (f q_star / 2) (half_pos hf_pos)
    let U : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 20 ∩ Metric.ball q_star δ
    have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hq_clos : q_star ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 20) := by
      rwa [closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (20 : ℝ) ≠ 0)]
    have hU_ne : U.Nonempty := by
      obtain ⟨y, hy_ball, hy_dist⟩ := Metric.mem_closure_iff.mp hq_clos δ hδ_pos
      exact ⟨y, hy_ball, by rwa [Metric.mem_ball, dist_comm]⟩
    have hU_sub_G : U ⊆ G := inter_subset_left.trans Metric.ball_subset_closedBall
    have hsub : U ⊆ {q | f q ≠ 0} := fun q hqU hfq0 ↦ by
      have hd := hδ_ball q (hU_sub_G hqU) hqU.2; rw [Real.dist_eq, abs_lt] at hd; linarith
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero_int ↦ ?_
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf_cont.integrableOn_compact hG_comp)).mp hzero_int.symm
    have hmeas0 : (volume.restrict G) {q | f q ≠ 0} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff, f] using hae
    have hle := measure_mono (μ := volume.restrict G) hsub
    rw [hmeas0, Measure.restrict_apply hU_open.measurableSet,
      inter_eq_self_of_subset_left hU_sub_G, nonpos_iff_eq_zero] at hle
    exact (hU_open.measure_pos volume hU_ne).ne' hle
  rw [hquad_real]; exact RCLike.ofReal_pos.mpr hpos_re

/-- Joint intended-domain non-vacuity witness for the 3D LEO satellite formation benchmark with
$M = 2$ platforms at altitude $h_s = 600$ and baseline $D = 300$, target $q^\star = (0, 0, 10)$,
protection region $\mathcal{G} = \overline{B}(0, 20) \subset \mathbb{R}^3$, wavelength
$\lambda = 3 / 20$, power budget $P_{\mathrm{tot}} = 64$, and leakage threshold $\tau = 1$. -/
theorem leoFormationJointIntendedDomainWitness :
    let k := wavenumber (3 / 20); let a := nearFieldSteeringVec leoFormationPos k
    let a_t := a leoFormationTarget
    leoFormationProtectionRegion.Nonempty ∧ IsCompact leoFormationProtectionRegion ∧
      ContinuousOn a leoFormationProtectionRegion ∧ a_t ≠ 0 ∧
      (0 : Fin 2 → ℂ) ∈
        interior {w | IsCanonicalBeamFeasible a leoFormationProtectionRegion 1 64 w} ∧
      mvdrProjectedInitWeight (64 / (2 : ℝ)) 1 a_t ∈ uniformConstantModulusManifold 2 64 ∧
      vecNormSq (mvdrProjectedInitWeight (64 / (2 : ℝ)) 1 a_t) = 64 ∧
      Submodule.span ℂ (a '' leoFormationProtectionRegion) = ⊤ ∧
      (spatialCovarianceMatrix a volume leoFormationProtectionRegion).PosDef ∧
      ∃ G_seq w_seq q_seq, G_seq 0 = {0} ∧
        IsCuttingPlaneBeamSeq a_t a leoFormationProtectionRegion 1 64 G_seq w_seq q_seq := by
  dsimp only
  let k := wavenumber (3 / 20); let a := nearFieldSteeringVec leoFormationPos k
  let a_t := a leoFormationTarget
  have hint : (0 : Fin 2 → ℂ) ∈
      interior {w | IsCanonicalBeamFeasible a leoFormationProtectionRegion 1 64 w} := by
    rw [mem_interior]
    refine ⟨Metric.ball 0 (1 / 4), fun w hw ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwm_le : ∀ m : Fin 2, ‖w m‖ ≤ 1 / 4 := fun m ↦ (norm_le_pi_norm w m).trans hw.le
    rw [mem_ofPred_eq, isCanonicalBeamFeasible_iff]; refine ⟨fun q hq ↦ ?_, ?_⟩
    · have ha_le : ∀ m : Fin 2, ‖a q m‖ ≤ 1 := fun m ↦ by
        dsimp only [a]; rw [norm_nearFieldSteeringVec_apply]
        exact inv_le_one_of_one_le₀ (by linarith [le_elemRange_leoFormationPos hq m])
      have hdot_le : ‖star (a q) ⬝ᵥ w‖ ≤ 1 / 2 := by
        rw [dotProduct, Fin.sum_univ_two]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Pi.star_apply, Pi.star_apply, norm_star, norm_star]
        linarith [mul_le_mul (ha_le 0) (hwm_le 0) (norm_nonneg _) zero_le_one,
          mul_le_mul (ha_le 1) (hwm_le 1) (norm_nonneg _) zero_le_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) hdot_le 2).trans (by norm_num)
    · rw [vecNormSq_def, Fin.sum_univ_two]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hwm_le 0) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hwm_le 1) 2]
  have hmvdr_ne : ∀ m : Fin 2, mvdrWeight 1 a_t m ≠ 0 := fun m ↦ by
    rw [mvdrWeight_def, inv_one, one_mulVec]
    exact nearFieldSteeringVec_apply_ne_zero k (leoFormationTarget_ne_pos m)
  have hcm : mvdrProjectedInitWeight (64 / (2 : ℝ)) 1 a_t ∈
      uniformConstantModulusManifold 2 64 := by
    rw [uniformConstantModulusManifold_def]
    simpa using mvdrProjectedInitWeight_mem_constantModulusManifold
      (P_m := 64 / (2 : ℝ)) (by norm_num) hmvdr_ne
  have hG_ne : leoFormationProtectionRegion.Nonempty := Metric.nonempty_closedBall.mpr (by norm_num)
  have hG_comp : IsCompact leoFormationProtectionRegion := isCompact_closedBall 0 20
  have ha_cont : ContinuousOn a leoFormationProtectionRegion := continuousOn_leoFormationSteering k
  have h0_sub : ({0} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ leoFormationProtectionRegion :=
    singleton_subset_iff.mpr (Metric.mem_closedBall_self (by norm_num))
  exact ⟨hG_ne, hG_comp, ha_cont, nearFieldSteeringVec_ne_zero k leoFormationTarget_ne_pos,
    hint, hcm, vecNormSq_eq_of_mem_uniformConstantModulusManifold (by norm_num) hcm,
    span_leoFormationProtectionRegion_eq_top k, posDef_spatialCovarianceMatrix_leoFormation k,
    exists_isCuttingPlaneBeamSeq a_t hG_ne hG_comp ha_cont h0_sub (by norm_num) (by norm_num)⟩

end LEOFormation

end Papers.arxiv_2607_10764
