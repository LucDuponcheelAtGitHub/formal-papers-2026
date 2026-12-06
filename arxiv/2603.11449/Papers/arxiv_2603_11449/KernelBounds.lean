module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Canonical $(\alpha,\beta)$-harmonic kernel, modulus estimates, and Wirtinger bounds

This module formalizes the canonical $(\alpha,\beta)$-harmonic function $u_{\alpha,\beta}$,
the Poisson-type normalization constant $c_{\alpha,\beta}$, and the $(\alpha,\beta)$-harmonic
Poisson kernel $K_{\alpha,\beta} = c_{\alpha,\beta} u_{\alpha,\beta}$ on the open unit disk,
together with regularity, modulus bounds, first-order Wirtinger derivative formulas, the PDE
$\Delta_{\alpha,\beta} u_{\alpha,\beta} = 0$, and higher-order Wirtinger derivative estimates.

## Main declarations

* `Papers.arxiv_2603_11449.uKernel`: the canonical $(\alpha,\beta)$-harmonic function
  $u_{\alpha,\beta}(z) = (1 - |z|^2)^{\alpha+\beta+1} / ((1 - z)^{\alpha+1}
  (1 - \overline{z})^{\beta+1})$.
* `Papers.arxiv_2603_11449.poissonNormConst`: the normalization constant
  $c_{\alpha,\beta} = \Gamma(\alpha+1)\Gamma(\beta+1)/\Gamma(\alpha+\beta+1)$.
* `Papers.arxiv_2603_11449.poissonKernelAB`: the $(\alpha,\beta)$-harmonic Poisson kernel
  $K_{\alpha,\beta}(z) = c_{\alpha,\beta} u_{\alpha,\beta}(z)$.
* `Papers.arxiv_2603_11449.poissonNormConst_ne_zero`: nonvanishing of $c_{\alpha,\beta}$ when
  $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and $\mathrm{Re}(\alpha+\beta) > -1$.
* `Papers.arxiv_2603_11449.uKernel_ne_zero`, `contDiffOn_uKernel`,
  `continuousOn_uKernel_ball_prod_sphere`: nonvanishing, smoothness on the open unit disk, and
  joint continuity on concentric closed disks times the unit circle.
* `Papers.arxiv_2603_11449.norm_uKernel_le`, `norm_uKernel_eq_of_eq_of_im_zero`: the
  Klintberg--Olofsson modulus estimate for $u_{\alpha,\beta}$ and exact equality for equal real
  parameters.
* `Papers.arxiv_2603_11449.wirtingerDeriv_uKernel_apply_one`,
  `conjWirtingerDeriv_uKernel_apply_one`, `uKernel_deltaAlphaBeta_eq_zero`: first-order
  Wirtinger derivatives of $u_{\alpha,\beta}$ and $\Delta_{\alpha,\beta} u_{\alpha,\beta} = 0$.
* `Papers.arxiv_2603_11449.iterWirtingerDz`, `iterWirtingerDbar`,
  `uKernelDerivBoundConst`, `norm_iterWirtingerDz_iterWirtingerDbar_uKernel_le`: iterated
  Wirtinger derivatives and the higher-order growth bound for $u_{\alpha,\beta}$.

## Source correspondence

* Definition of $u_{\alpha,\beta}$ and the $(\alpha,\beta)$-harmonic operator
  $\Delta_{\alpha,\beta}$ from the introduction of arXiv:2603.11449.
* Normalization constant $c_{\alpha,\beta}$ and Poisson kernel $K_{\alpha,\beta}$ from the
  preliminaries section on Poisson-type integral representations.
* First-order Wirtinger derivative formulas for $u_{\alpha,\beta}$, higher-order Wirtinger
  derivative growth estimates for $u_{\alpha,\beta}$, and the Klintberg--Olofsson modulus bound
  from the preliminaries and integral mean sections of arXiv:2603.11449.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Metric
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2603_11449

/-! ### Canonical kernel and normalization constants -/

/-- The canonical $(\alpha,\beta)$-harmonic function on the unit disk:
$u_{\alpha,\beta}(z) = (1 - |z|^2)^{\alpha+\beta+1} /
((1 - z)^{\alpha+1} (1 - \overline{z})^{\beta+1})$. -/
noncomputable def uKernel (α β z : ℂ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) /
    ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1))

/-- The normalization constant
$c_{\alpha,\beta} = \Gamma(\alpha + 1)\Gamma(\beta + 1)/\Gamma(\alpha + \beta + 1)$. -/
noncomputable def poissonNormConst (α β : ℂ) : ℂ :=
  Complex.Gamma (α + 1) * Complex.Gamma (β + 1) / Complex.Gamma (α + β + 1)

/-- The $(\alpha,\beta)$-harmonic Poisson kernel
$K_{\alpha,\beta}(z) = c_{\alpha,\beta} u_{\alpha,\beta}(z)$. -/
noncomputable def poissonKernelAB (α β z : ℂ) : ℂ :=
  poissonNormConst α β * uKernel α β z

/-- Defining formula for `uKernel`. -/
theorem uKernel_def (α β z : ℂ) :
    uKernel α β z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) /
        ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)) :=
  rfl

/-- Defining formula for `poissonNormConst`. -/
theorem poissonNormConst_def (α β : ℂ) :
    poissonNormConst α β =
      Complex.Gamma (α + 1) * Complex.Gamma (β + 1) / Complex.Gamma (α + β + 1) :=
  rfl

/-- Defining formula for `poissonKernelAB`. -/
theorem poissonKernelAB_def (α β z : ℂ) :
    poissonKernelAB α β z = poissonNormConst α β * uKernel α β z :=
  rfl

private theorem one_sub_norm_sq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

/-- On the open unit disk, `((1 - ‖z‖^2 : ℝ) : ℂ)` lies in `Complex.slitPlane`. -/
theorem one_sub_norm_sq_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane :=
  ofReal_mem_slitPlane.mpr (one_sub_norm_sq_pos hz)

/-- On the open unit disk, `(1 - z).re` is strictly positive. -/
theorem one_sub_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have h : ‖(1 - z) - 1‖ < 1 := by simpa using hz
  exact TauCeti.re_pos_of_norm_sub_one_lt_one h

/-- On the open unit disk, `1 - z` lies in `Complex.slitPlane`. -/
theorem one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (one_sub_re_pos hz))

private theorem one_sub_star_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - star z).re := by
  simpa using one_sub_re_pos hz

/-- On the open unit disk, `1 - star z` lies in `Complex.slitPlane`. -/
theorem one_sub_star_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - star z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl (one_sub_star_re_pos hz))

/-- On the open unit disk, `1 - z ≠ 0`. -/
theorem one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  slitPlane_ne_zero (one_sub_mem_slitPlane hz)

/-- On the open unit disk, `1 - star z ≠ 0`. -/
theorem one_sub_star_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - star z ≠ 0 :=
  slitPlane_ne_zero (one_sub_star_mem_slitPlane hz)

/-- On the open unit disk, `((1 - ‖z‖^2 : ℝ) : ℂ) ≠ 0`. -/
theorem one_sub_norm_sq_cast_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (one_sub_norm_sq_pos hz).ne'

/-- When $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and
$\mathrm{Re}(\alpha + \beta) > -1$, the normalization constant $c_{\alpha,\beta}$ is nonzero. -/
theorem poissonNormConst_ne_zero {α β : ℂ} (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ))
    (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ)) (hre : -1 < (α + β).re) :
    poissonNormConst α β ≠ 0 := by
  have hΓα : Complex.Gamma (α + 1) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hα m (by rw [show α = (α + 1) - 1 by ring, h]; ring)
  have hΓβ : Complex.Gamma (β + 1) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hβ m (by rw [show β = (β + 1) - 1 by ring, h]; ring)
  have hΓαβ : Complex.Gamma (α + β + 1) ≠ 0 := by
    refine Complex.Gamma_ne_zero_of_re_pos ?_
    simp only [add_re, one_re] at hre ⊢
    linarith
  exact div_ne_zero (mul_ne_zero hΓα hΓβ) hΓαβ

/-- The canonical kernel $u_{\alpha,\beta}(z)$ does not vanish on the open unit disk. -/
theorem uKernel_ne_zero (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) : uKernel α β z ≠ 0 := by
  rw [uKernel_def]
  refine div_ne_zero ?_ (mul_ne_zero ?_ ?_)
  · exact cpow_ne_zero_iff.mpr (Or.inl (one_sub_norm_sq_cast_ne_zero hz))
  · exact cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero hz))
  · exact cpow_ne_zero_iff.mpr (Or.inl (one_sub_star_ne_zero hz))

/-- Version of `uKernel_ne_zero` phrased with `z ∈ Metric.ball 0 1`. -/
theorem uKernel_ne_zero_of_mem_ball (α β : ℂ) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    uKernel α β z ≠ 0 :=
  uKernel_ne_zero α β (mem_ball_zero_iff.mp hz)

/-- The $(\alpha,\beta)$-harmonic Poisson kernel $K_{\alpha,\beta}(z)$ does not vanish on the
open unit disk when $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and
$\mathrm{Re}(\alpha + \beta) > -1$. -/
theorem poissonKernelAB_ne_zero {α β : ℂ} (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ))
    (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ)) (hre : -1 < (α + β).re) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonKernelAB α β z ≠ 0 :=
  mul_ne_zero (poissonNormConst_ne_zero hα hβ hre) (uKernel_ne_zero α β hz)

private theorem contDiffAt_cpow_const_of_slitPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℂ} {x : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f x) (hfx : f x ∈ slitPlane) (c : ℂ) :
    ContDiffAt ℝ n (fun y ↦ f y ^ c) x := by
  have heq : (fun y ↦ f y ^ c) =ᶠ[𝓝 x] fun y ↦ Complex.exp (Complex.log (f y) * c) :=
    (hf.continuousAt.eventually_ne (slitPlane_ne_zero hfx)).mono fun y hy ↦
      cpow_def_of_ne_zero hy c
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hlog : ContDiffAt ℝ n (fun y ↦ Complex.log (f y)) x :=
    ((Complex.contDiffAt_log hfx).restrict_scalars ℝ).comp x hf
  exact (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp x (hlog.mul contDiffAt_const)

/-- At every point of the open unit disk, $u_{\alpha,\beta}$ is $C^\infty$ as a function of a
real variable. -/
theorem contDiffAt_uKernel (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ⊤ (uKernel α β) z := by
  have hD : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ))
  have h1 : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ 1 - w) z := contDiffAt_const.sub contDiffAt_id
  have h2 : ContDiffAt ℝ ⊤ (fun w : ℂ ↦ 1 - star w) z := by
    have hconj : (star : ℂ → ℂ) = Complex.conjCLE :=
      funext fun w ↦ (Complex.conjCLE_apply w).symm
    have hstar : ContDiffAt ℝ ⊤ (star : ℂ → ℂ) z := by
      rw [hconj]; exact Complex.conjCLE.contDiff.contDiffAt
    exact contDiffAt_const.sub hstar
  have hnum := contDiffAt_cpow_const_of_slitPlane hD (one_sub_norm_sq_mem_slitPlane hz) (α + β + 1)
  have hd1 := contDiffAt_cpow_const_of_slitPlane h1 (one_sub_mem_slitPlane hz) (α + 1)
  have hd2 := contDiffAt_cpow_const_of_slitPlane h2 (one_sub_star_mem_slitPlane hz) (β + 1)
  have hden_ne : (1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1) ≠ 0 :=
    mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (one_sub_ne_zero hz)))
      (cpow_ne_zero_iff.mpr (Or.inl (one_sub_star_ne_zero hz)))
  have heq : uKernel α β = (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1)) *
      (fun w ↦ ((1 - w) ^ (α + 1) * (1 - star w) ^ (β + 1))⁻¹) := by
    ext w; rw [uKernel_def, div_eq_mul_inv]; rfl
  rw [heq]
  exact hnum.mul ((hd1.mul hd2).fun_inv hden_ne)

/-- $u_{\alpha,\beta}$ is $C^\infty$ on the open unit disk. -/
theorem contDiffOn_uKernel (α β : ℂ) : ContDiffOn ℝ ⊤ (uKernel α β) (Metric.ball 0 1) :=
  fun _ hz ↦ (contDiffAt_uKernel α β (mem_ball_zero_iff.mp hz)).contDiffWithinAt

/-- $K_{\alpha,\beta}$ is $C^\infty$ on the open unit disk. -/
theorem contDiffOn_poissonKernelAB (α β : ℂ) :
    ContDiffOn ℝ ⊤ (poissonKernelAB α β) (Metric.ball 0 1) :=
  contDiffOn_const.mul (contDiffOn_uKernel α β)

/-- For $R < 1$, $(z, \zeta) \mapsto u_{\alpha,\beta}(z \overline{\zeta})$ is jointly continuous
on $\overline{B(0, R)} \times S(0, 1)$. -/
theorem continuousOn_uKernel_ball_prod_sphere (α β : ℂ) {R : ℝ} (hR : R < 1) :
    ContinuousOn (fun p : ℂ × ℂ ↦ uKernel α β (p.1 * star p.2))
      (Metric.closedBall 0 R ×ˢ Metric.sphere 0 1) := by
  have hmap : Set.MapsTo (fun p : ℂ × ℂ ↦ p.1 * star p.2)
      (Metric.closedBall 0 R ×ˢ Metric.sphere 0 1) (Metric.ball 0 1) := by
    rintro ⟨z, ζ⟩ ⟨hz, hζ⟩
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_sphere_zero_iff_norm] at hζ
    rw [mem_ball_zero_iff, norm_mul, norm_star, hζ, mul_one]
    exact hz.trans_lt hR
  exact (contDiffOn_uKernel α β).continuousOn.comp
    (continuous_fst.mul (continuous_star.comp continuous_snd)).continuousOn hmap

/-- For $R < 1$, $(z, \zeta) \mapsto K_{\alpha,\beta}(z \overline{\zeta})$ is jointly continuous
on $\overline{B(0, R)} \times S(0, 1)$. -/
theorem continuousOn_poissonKernelAB_ball_prod_sphere (α β : ℂ) {R : ℝ} (hR : R < 1) :
    ContinuousOn (fun p : ℂ × ℂ ↦ poissonKernelAB α β (p.1 * star p.2))
      (Metric.closedBall 0 R ×ˢ Metric.sphere 0 1) :=
  continuousOn_const.mul (continuousOn_uKernel_ball_prod_sphere α β hR)

/-! ### Klintberg--Olofsson kernel modulus estimate -/

/-- Exact modulus formula for $u_{\alpha,\beta}(z)$ on the open unit disk. -/
theorem norm_uKernel_eq (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖uKernel α β z‖ = Real.exp ((1 - z).arg * (α - β).im) *
      (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2) := by
  have ht := one_sub_norm_sq_pos hz
  have hw0 := one_sub_ne_zero hz
  have hwc0 := one_sub_star_ne_zero hz
  have hw_arg_ne : (1 - z).arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz))
    linarith [(abs_lt.mp hlt).2, Real.pi_pos]
  have hstar_eq : 1 - star z = conj (1 - z) := by simp
  have harg_conj : (1 - star z).arg = -(1 - z).arg := by
    rw [hstar_eq, Complex.arg_conj, ite_eq_right hw_arg_ne]
  have hnorm_conj : ‖1 - star z‖ = ‖1 - z‖ := by rw [hstar_eq, Complex.norm_conj]
  have hnum : ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1)‖ =
      (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
  have hd1 : ‖(1 - z) ^ (α + 1)‖ =
      ‖1 - z‖ ^ (α.re + 1) / Real.exp ((1 - z).arg * α.im) := by
    rw [Complex.norm_cpow_of_ne_zero hw0]; simp
  have hd2 : ‖(1 - star z) ^ (β + 1)‖ =
      ‖1 - z‖ ^ (β.re + 1) / Real.exp (-(1 - z).arg * β.im) := by
    rw [Complex.norm_cpow_of_ne_zero hwc0, hnorm_conj, harg_conj]; simp
  have hw_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr hw0
  have hexp_prod : ‖(1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)‖ =
      ‖1 - z‖ ^ ((α + β).re + 2) / Real.exp ((1 - z).arg * (α - β).im) := by
    rw [norm_mul, hd1, hd2, div_mul_div_comm, ← Real.rpow_add hw_pos, ← Real.exp_add]
    congr 2 <;> [simp only [add_re]; simp only [sub_im]] <;> ring
  rw [uKernel_def, norm_div, hnum, hexp_prod]
  have hexp_pos : 0 < Real.exp ((1 - z).arg * (α - β).im) := Real.exp_pos _
  field_simp

/-- The Klintberg--Olofsson modulus bound for $u_{\alpha,\beta}(z)$ on the open unit disk. -/
theorem norm_uKernel_le (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖uKernel α β z‖ ≤ Real.exp (Real.pi / 2 * |(α - β).im|) *
      (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2) := by
  rw [norm_uKernel_eq α β hz]
  have habs : |(1 - z).arg| ≤ Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz))).le
  have harg_le : (1 - z).arg * (α - β).im ≤ Real.pi / 2 * |(α - β).im| := by
    calc (1 - z).arg * (α - β).im ≤ |(1 - z).arg * (α - β).im| := le_abs_self _
      _ = |(1 - z).arg| * |(α - β).im| := abs_mul _ _
      _ ≤ Real.pi / 2 * |(α - β).im| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hnum_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) :=
    (Real.rpow_pos_of_pos (one_sub_norm_sq_pos hz) _).le
  have hden_nonneg : 0 ≤ ‖1 - z‖ ^ ((α + β).re + 2) :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero hz)) _).le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg_le) hnum_nonneg) hden_nonneg

/-- Pointwise modulus bound for $K_{\alpha,\beta}(z)$ on the open unit disk. -/
theorem norm_poissonKernelAB_le (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖poissonKernelAB α β z‖ ≤ ‖poissonNormConst α β‖ *
      (Real.exp (Real.pi / 2 * |(α - β).im|) *
        (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2)) := by
  rw [poissonKernelAB_def, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_uKernel_le α β hz) (norm_nonneg _)

/-- Exact kernel modulus formula when $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$. -/
theorem norm_uKernel_eq_of_im_eq {α β : ℂ} (him : α.im = β.im) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖uKernel α β z‖ =
      (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2) := by
  rw [norm_uKernel_eq α β hz, show (α - β).im = 0 by simp [him]]
  simp

/-- When $\alpha = \beta$ is real, $u_{\alpha,\beta}(z)$ is real and positive on the open unit
disk, with exact real formula. -/
theorem uKernel_eq_of_eq_of_im_zero {α β : ℂ} (hαβ : α = β) (him : α.im = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    uKernel α β z =
      (((1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2) : ℝ) : ℂ) := by
  subst hαβ
  have hα : α = (α.re : ℂ) := Complex.ext rfl him
  have hw_arg_ne : (1 - z).arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_re_pos hz))
    linarith [(abs_lt.mp hlt).2, Real.pi_pos]
  have hconj_pow : (1 - star z) ^ ((α.re : ℂ) + 1) = conj ((1 - z) ^ ((α.re : ℂ) + 1)) := by
    have h1 : (1 - star z) = conj (1 - z) := by simp
    have h2 : conj ((α.re : ℂ) + 1) = (α.re : ℂ) + 1 := by simp
    rw [h1, ← h2, Complex.conj_cpow _ _ hw_arg_ne]
    simp
  have hden : (1 - z) ^ ((α.re : ℂ) + 1) * (1 - star z) ^ ((α.re : ℂ) + 1) =
      ((‖1 - z‖ ^ (2 * α.re + 2) : ℝ) : ℂ) := by
    rw [hconj_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖(1 - z) ^ ((α.re : ℂ) + 1)‖ = ‖1 - z‖ ^ (α.re + 1) from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_cpow_real],
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; ring
  have hnum : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ ((α.re : ℂ) + (α.re : ℂ) + 1) =
      (((1 - ‖z‖ ^ 2) ^ (2 * α.re + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow (one_sub_norm_sq_pos hz).le]
    congr 2; ring
  rw [uKernel_def, hα, hnum, hden, ← Complex.ofReal_div]
  simp [two_mul]

/-- Exact equality in the Klintberg--Olofsson bound when $\alpha = \beta$ is real. -/
theorem norm_uKernel_eq_of_eq_of_im_zero {α β : ℂ} (hαβ : α = β) (him : α.im = 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖uKernel α β z‖ =
      (1 - ‖z‖ ^ 2) ^ ((α + β).re + 1) / ‖1 - z‖ ^ ((α + β).re + 2) := by
  rw [uKernel_eq_of_eq_of_im_zero hαβ him hz, Complex.norm_real, Real.norm_of_nonneg]
  exact div_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos hz).le _)
    (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### Wirtinger calculus helpers and first-order derivatives of `uKernel` -/

private theorem one_sub_norm_sq_cast_eq (z : ℂ) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
  rw [ofReal_sub, ofReal_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rfl

private theorem wirtingerDeriv_const_apply_one (c z : ℂ) :
    TauCeti.wirtingerDeriv (fun _ : ℂ ↦ c) z 1 = 0 := by
  rw [TauCeti.wirtingerDeriv_apply]; simp

private theorem conjWirtingerDeriv_const_apply_one (c z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ c) z 1 = 0 := by
  rw [TauCeti.conjWirtingerDeriv_apply]; simp

private theorem wirtingerDeriv_const_mul_apply_one (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ c * f w) z 1 = c * TauCeti.wirtingerDeriv f z 1 := by
  have hsmul : (fun w ↦ c * f w) = c • f := rfl
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hsmul,
    fderiv_const_smul_field c]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

private theorem conjWirtingerDeriv_const_mul_apply_one (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ c * f w) z 1 =
      c * TauCeti.conjWirtingerDeriv f z 1 := by
  have hsmul : (fun w ↦ c * f w) = c • f := rfl
  rw [hsmul, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul]

private theorem wirtingerDeriv_comp_holomorphic_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    TauCeti.wirtingerDeriv (fun w ↦ g (f w)) z 1 =
      deriv g (f z) * TauCeti.wirtingerDeriv f z 1 := by
  have hcomp := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  change HasFDerivAt (fun w ↦ g (f w)) _ z at hcomp
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem conjWirtingerDeriv_comp_holomorphic_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℂ g (f z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ g (f w)) z 1 =
      deriv g (f z) * TauCeti.conjWirtingerDeriv f z 1 := by
  have hcomp := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z hf.hasFDerivAt
  change HasFDerivAt (fun w ↦ g (f w)) _ z at hcomp
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem wirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.wirtingerDeriv g z 1 + g z * TauCeti.wirtingerDeriv f z 1 := by
  simpa only [smul_eq_mul, mul_comm] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

private theorem conjWirtingerDeriv_mul_apply_one {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w * g w) z 1 =
      f z * TauCeti.conjWirtingerDeriv g z 1 + g z * TauCeti.conjWirtingerDeriv f z 1 := by
  simpa only [smul_eq_mul, mul_comm] using TauCeti.conjWirtingerDeriv_smul_apply hf hg 1

private theorem wirtingerDeriv_cpow_const_apply_one {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (hfs : f z ∈ slitPlane) :
    TauCeti.wirtingerDeriv (fun w ↦ f w ^ c) z 1 =
      c * f z ^ (c - 1) * TauCeti.wirtingerDeriv f z 1 := by
  have hg : HasDerivAt (fun u : ℂ ↦ u ^ c) (c * f z ^ (c - 1)) (f z) :=
    (Complex.hasStrictDerivAt_cpow_const hfs).hasDerivAt
  rw [wirtingerDeriv_comp_holomorphic_apply_one hf hg.differentiableAt, hg.deriv]

private theorem conjWirtingerDeriv_cpow_const_apply_one {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (hfs : f z ∈ slitPlane) :
    TauCeti.conjWirtingerDeriv (fun w ↦ f w ^ c) z 1 =
      c * f z ^ (c - 1) * TauCeti.conjWirtingerDeriv f z 1 := by
  have hg : HasDerivAt (fun u : ℂ ↦ u ^ c) (c * f z ^ (c - 1)) (f z) :=
    (Complex.hasStrictDerivAt_cpow_const hfs).hasDerivAt
  rw [conjWirtingerDeriv_comp_holomorphic_apply_one hf hg.differentiableAt, hg.deriv]

private theorem differentiableAt_star_real (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ star w) z := by
  have h : (fun w : ℂ ↦ star w) = Complex.conjCLE :=
    funext fun w ↦ (Complex.conjCLE_apply w).symm
  rw [h]; exact Complex.conjCLE.differentiableAt

private theorem wirtingerDeriv_star_apply_one (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ star w) z 1 = 0 := by
  have h : (fun w : ℂ ↦ star w) = Complex.conjCLE :=
    funext fun w ↦ (Complex.conjCLE_apply w).symm
  rw [TauCeti.wirtingerDeriv_apply, h, Complex.conjCLE.fderiv]; simp

private theorem conjWirtingerDeriv_star_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ star w) z 1 = 1 := by
  have h : (fun w : ℂ ↦ star w) = Complex.conjCLE :=
    funext fun w ↦ (Complex.conjCLE_apply w).symm
  rw [TauCeti.conjWirtingerDeriv_apply, h, Complex.conjCLE.fderiv]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, smul_eq_mul,
    mul_one, Complex.conj_I]
  norm_num

private theorem wirtingerDeriv_one_sub_apply_one (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ 1 - w) z 1 = -1 := by
  have hd : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  rw [hd.differentiableAt.wirtingerDeriv_eq_fderiv, hd.hasFDerivAt.fderiv]; simp

private theorem conjWirtingerDeriv_one_sub_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ 1 - w) z 1 = 0 := by
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z := by fun_prop
  rw [hd.conjWirtingerDeriv_eq_zero]; rfl

private theorem wirtingerDeriv_one_sub_star_apply_one (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ 1 - star w) z 1 = 0 := by
  have hsub : (fun w : ℂ ↦ 1 - star w) = (fun _ : ℂ ↦ (1 : ℂ)) - (fun w : ℂ ↦ star w) := rfl
  rw [hsub, TauCeti.wirtingerDeriv_sub (differentiableAt_const 1) (differentiableAt_star_real z),
    sub_apply, wirtingerDeriv_const_apply_one, wirtingerDeriv_star_apply_one, sub_zero]

private theorem conjWirtingerDeriv_one_sub_star_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ 1 - star w) z 1 = -1 := by
  have hsub : (fun w : ℂ ↦ 1 - star w) = (fun _ : ℂ ↦ (1 : ℂ)) - (fun w : ℂ ↦ star w) := rfl
  rw [hsub,
    TauCeti.conjWirtingerDeriv_sub (differentiableAt_const 1) (differentiableAt_star_real z),
    sub_apply, conjWirtingerDeriv_const_apply_one, conjWirtingerDeriv_star_apply_one, zero_sub]

private theorem hasFDerivAt_one_sub_norm_sq (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM ∘L (-(2 • innerSL ℝ z))) z :=
  Complex.ofRealCLM.hasFDerivAt.comp z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (c := (1 : ℝ)))

private theorem differentiableAt_one_sub_norm_sq (z : ℂ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z :=
  (hasFDerivAt_one_sub_norm_sq z).differentiableAt

private theorem wirtingerDeriv_one_sub_norm_sq_apply_one (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z 1 = -star z := by
  rw [TauCeti.wirtingerDeriv_apply, (hasFDerivAt_one_sub_norm_sq z).fderiv]
  apply Complex.ext <;> simp [Complex.inner]

private theorem conjWirtingerDeriv_one_sub_norm_sq_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)) z 1 = -z := by
  rw [TauCeti.conjWirtingerDeriv_apply, (hasFDerivAt_one_sub_norm_sq z).fderiv]
  apply Complex.ext <;> simp [Complex.inner]

private theorem differentiableAt_cpow_const_real {f : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (hfs : f z ∈ slitPlane) :
    DifferentiableAt ℝ (fun w ↦ f w ^ c) z :=
  ((Complex.hasStrictDerivAt_cpow_const hfs).hasDerivAt.differentiableAt.restrictScalars ℝ).comp
    z hf

private theorem uKernel_eq_cpow_prod (α β : ℂ) :
    uKernel α β = fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) *
      ((1 - w) ^ (-(α + 1)) * (1 - star w) ^ (-(β + 1))) := by
  ext w; rw [uKernel_def, cpow_neg, cpow_neg, div_eq_mul_inv, mul_inv]

/-- Split logarithmic form of the holomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem wirtingerDeriv_uKernel_apply_one_split (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (uKernel α β) z 1 =
      ((α + 1) / (1 - z) - (α + β + 1) * star z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) *
        uKernel α β z := by
  have hfD_diff := differentiableAt_one_sub_norm_sq z
  have hf1_diff : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_fun_id
  have hf2_diff : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_star_real z)
  have hfD_s := one_sub_norm_sq_mem_slitPlane hz
  have hf1_s := one_sub_mem_slitPlane hz
  have hf2_s := one_sub_star_mem_slitPlane hz
  have hfD_ne := slitPlane_ne_zero hfD_s
  have hf1_ne := slitPlane_ne_zero hf1_s
  have hpD := differentiableAt_cpow_const_real (α + β + 1) hfD_diff hfD_s
  have hp1 := differentiableAt_cpow_const_real (-(α + 1)) hf1_diff hf1_s
  have hp2 := differentiableAt_cpow_const_real (-(β + 1)) hf2_diff hf2_s
  rw [uKernel_eq_cpow_prod α β, wirtingerDeriv_mul_apply_one hpD (hp1.fun_mul hp2),
    wirtingerDeriv_mul_apply_one hp1 hp2,
    wirtingerDeriv_cpow_const_apply_one (α + β + 1) hfD_diff hfD_s,
    wirtingerDeriv_cpow_const_apply_one (-(α + 1)) hf1_diff hf1_s,
    wirtingerDeriv_cpow_const_apply_one (-(β + 1)) hf2_diff hf2_s,
    wirtingerDeriv_one_sub_norm_sq_apply_one, wirtingerDeriv_one_sub_apply_one,
    wirtingerDeriv_one_sub_star_apply_one]
  have hpowD : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1 - 1) =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [cpow_sub _ _ hfD_ne, cpow_one]
  have hpow1 : (1 - z) ^ (-(α + 1) - 1) = (1 - z) ^ (-(α + 1)) / (1 - z) := by
    rw [cpow_sub _ _ hf1_ne, cpow_one]
  rw [hpowD, hpow1]
  dsimp only
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hfD_ne ⊢
  field_simp [hfD_ne, hf1_ne]
  ring

/-- First-order holomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem wirtingerDeriv_uKernel_apply_one (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (uKernel α β) z 1 =
      ((α + 1) * (1 - star z) / ((1 - z) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) -
        β * star z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * uKernel α β z := by
  rw [wirtingerDeriv_uKernel_apply_one_split α β hz]
  congr 1
  have hD_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := one_sub_norm_sq_cast_eq z
  have hD_ne := one_sub_norm_sq_cast_ne_zero hz
  have h1_ne := one_sub_ne_zero hz
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD_eq hD_ne
  field_simp [hD_ne, h1_ne]
  rw [hD_eq]
  ring

/-- Expanded form of the holomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem wirtingerDeriv_uKernel_apply_one_expanded (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (uKernel α β) z 1 =
      (α + 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) /
          ((1 - z) ^ (α + 2) * (1 - star z) ^ β) -
        β * star z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) /
          ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)) := by
  rw [wirtingerDeriv_uKernel_apply_one α β hz, uKernel_def]
  have hD := one_sub_norm_sq_cast_ne_zero hz
  have h1 := one_sub_ne_zero hz
  have h2 := one_sub_star_ne_zero hz
  rw [show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) from by
        rw [cpow_add _ _ hD, cpow_one],
      show (1 - z) ^ (α + 2) = (1 - z) ^ (α + 1) * (1 - z) from by
        rw [show α + 2 = (α + 1) + 1 by ring, cpow_add _ _ h1, cpow_one],
      show (1 - star z) ^ (β + 1) = (1 - star z) ^ β * (1 - star z) from by
        rw [cpow_add _ _ h2, cpow_one]]
  have hDp : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hD)
  have h1p : (1 - z) ^ (α + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1)
  have h2p : (1 - star z) ^ β ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h2)
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD hDp ⊢
  field_simp [hD, h1, h2, hDp, h1p, h2p]

/-- Split logarithmic form of the antiholomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem conjWirtingerDeriv_uKernel_apply_one_split (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (uKernel α β) z 1 =
      ((β + 1) / (1 - star z) - (α + β + 1) * z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) *
        uKernel α β z := by
  have hfD_diff := differentiableAt_one_sub_norm_sq z
  have hf1_diff : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_fun_id
  have hf2_diff : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_star_real z)
  have hfD_s := one_sub_norm_sq_mem_slitPlane hz
  have hf1_s := one_sub_mem_slitPlane hz
  have hf2_s := one_sub_star_mem_slitPlane hz
  have hfD_ne := slitPlane_ne_zero hfD_s
  have hf2_ne := slitPlane_ne_zero hf2_s
  have hpD := differentiableAt_cpow_const_real (α + β + 1) hfD_diff hfD_s
  have hp1 := differentiableAt_cpow_const_real (-(α + 1)) hf1_diff hf1_s
  have hp2 := differentiableAt_cpow_const_real (-(β + 1)) hf2_diff hf2_s
  rw [uKernel_eq_cpow_prod α β, conjWirtingerDeriv_mul_apply_one hpD (hp1.fun_mul hp2),
    conjWirtingerDeriv_mul_apply_one hp1 hp2,
    conjWirtingerDeriv_cpow_const_apply_one (α + β + 1) hfD_diff hfD_s,
    conjWirtingerDeriv_cpow_const_apply_one (-(α + 1)) hf1_diff hf1_s,
    conjWirtingerDeriv_cpow_const_apply_one (-(β + 1)) hf2_diff hf2_s,
    conjWirtingerDeriv_one_sub_norm_sq_apply_one, conjWirtingerDeriv_one_sub_apply_one,
    conjWirtingerDeriv_one_sub_star_apply_one]
  have hpowD : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1 - 1) =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [cpow_sub _ _ hfD_ne, cpow_one]
  have hpow2 : (1 - star z) ^ (-(β + 1) - 1) = (1 - star z) ^ (-(β + 1)) / (1 - star z) := by
    rw [cpow_sub _ _ hf2_ne, cpow_one]
  rw [hpowD, hpow2]
  dsimp only
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hfD_ne ⊢
  field_simp [hfD_ne, hf2_ne]
  ring

/-- First-order antiholomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem conjWirtingerDeriv_uKernel_apply_one (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (uKernel α β) z 1 =
      ((β + 1) * (1 - z) / ((1 - star z) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) -
        α * z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * uKernel α β z := by
  rw [conjWirtingerDeriv_uKernel_apply_one_split α β hz]
  congr 1
  have hD_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := one_sub_norm_sq_cast_eq z
  have hD_ne := one_sub_norm_sq_cast_ne_zero hz
  have h2_ne := one_sub_star_ne_zero hz
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD_eq hD_ne
  field_simp [hD_ne, h2_ne]
  rw [hD_eq]
  ring

/-- Expanded form of the antiholomorphic Wirtinger derivative of $u_{\alpha,\beta}$. -/
theorem conjWirtingerDeriv_uKernel_apply_one_expanded (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (uKernel α β) z 1 =
      (β + 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) /
          ((1 - z) ^ α * (1 - star z) ^ (β + 2)) -
        α * z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) /
          ((1 - z) ^ (α + 1) * (1 - star z) ^ (β + 1)) := by
  rw [conjWirtingerDeriv_uKernel_apply_one α β hz, uKernel_def]
  have hD := one_sub_norm_sq_cast_ne_zero hz
  have h1 := one_sub_ne_zero hz
  have h2 := one_sub_star_ne_zero hz
  rw [show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) =
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) from by
        rw [cpow_add _ _ hD, cpow_one],
      show (1 - z) ^ (α + 1) = (1 - z) ^ α * (1 - z) from by rw [cpow_add _ _ h1, cpow_one],
      show (1 - star z) ^ (β + 2) = (1 - star z) ^ (β + 1) * (1 - star z) from by
        rw [show β + 2 = (β + 1) + 1 by ring, cpow_add _ _ h2, cpow_one]]
  have hDp : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hD)
  have h1p : (1 - z) ^ α ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1)
  have h2p : (1 - star z) ^ (β + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h2)
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD hDp ⊢
  field_simp [hD, h1, h2, hDp, h1p, h2p]

/-- The canonical function $u_{\alpha,\beta}$ satisfies the $(\alpha,\beta)$-harmonic equation
$\Delta_{\alpha,\beta} u_{\alpha,\beta} = 0$ on the open unit disk. -/
theorem uKernel_deltaAlphaBeta_eq_zero (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        TauCeti.wirtingerDeriv (fun w ↦ TauCeti.conjWirtingerDeriv (uKernel α β) w 1) z 1 +
      α * z * TauCeti.wirtingerDeriv (uKernel α β) z 1 +
      β * star z * TauCeti.conjWirtingerDeriv (uKernel α β) z 1 -
      α * β * uKernel α β z = 0 := by
  let A : ℂ → ℂ := fun w ↦
    (β + 1) * (1 - star w)⁻¹ - (α + β + 1) * (w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹)
  have heq : (fun w ↦ TauCeti.conjWirtingerDeriv (uKernel α β) w 1) =ᶠ[𝓝 z]
      fun w ↦ A w * uKernel α β w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    rw [conjWirtingerDeriv_uKernel_apply_one_split α β (mem_ball_zero_iff.mp hw)]
    simp [A, div_eq_mul_inv, mul_assoc]
  have hD_ne := one_sub_norm_sq_cast_ne_zero hz
  have h1_ne := one_sub_ne_zero hz
  have h2_ne := one_sub_star_ne_zero hz
  have hD_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := one_sub_norm_sq_cast_eq z
  have hD_diff := differentiableAt_one_sub_norm_sq z
  have h2_diff : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_star_real z)
  have h2_inv_diff : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - star w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) h2_ne).restrictScalars ℝ).comp z h2_diff
  have hD_inv_diff : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hD_ne).restrictScalars ℝ).comp z hD_diff
  have hA_diff : DifferentiableAt ℝ A z :=
    ((differentiableAt_const _).fun_mul h2_inv_diff).fun_sub
      ((differentiableAt_const _).fun_mul (differentiableAt_fun_id.fun_mul hD_inv_diff))
  have hu_diff : DifferentiableAt ℝ (uKernel α β) z :=
    (contDiffAt_uKernel α β hz).differentiableAt (by simp)
  have h2_inv_dz : TauCeti.wirtingerDeriv (fun w : ℂ ↦ (1 - star w)⁻¹) z 1 = 0 := by
    rw [wirtingerDeriv_comp_holomorphic_apply_one h2_diff (differentiableAt_inv (𝕜 := ℂ) h2_ne),
      wirtingerDeriv_one_sub_star_apply_one, mul_zero]
  have hD_inv_dz : TauCeti.wirtingerDeriv (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) z 1 =
      star z / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    have hg := hasDerivAt_inv hD_ne
    rw [wirtingerDeriv_comp_holomorphic_apply_one hD_diff hg.differentiableAt, hg.deriv,
      wirtingerDeriv_one_sub_norm_sq_apply_one]
    ring
  have hprod_dz : TauCeti.wirtingerDeriv (fun w : ℂ ↦ w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) z 1 =
      1 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    have hid_dz : TauCeti.wirtingerDeriv (fun w : ℂ ↦ w) z 1 = 1 := by
      rw [TauCeti.wirtingerDeriv_apply, fderiv_fun_id]; simp; norm_num
    rw [wirtingerDeriv_mul_apply_one differentiableAt_fun_id hD_inv_diff, hD_inv_dz, hid_dz]
    generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD_eq hD_ne
    field_simp [hD_ne]
    rw [hD_eq]
    ring
  have hA_dz : TauCeti.wirtingerDeriv A z 1 = -(α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    have hA_sub : A = (fun w ↦ (β + 1) * (1 - star w)⁻¹) -
        (fun w ↦ (α + β + 1) * (w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹)) := rfl
    rw [hA_sub, TauCeti.wirtingerDeriv_sub ((differentiableAt_const _).fun_mul h2_inv_diff)
        ((differentiableAt_const _).fun_mul (differentiableAt_fun_id.fun_mul hD_inv_diff)),
      sub_apply, wirtingerDeriv_const_mul_apply_one, wirtingerDeriv_const_mul_apply_one,
      h2_inv_dz, hprod_dz]
    ring
  rw [heq.wirtingerDeriv_eq, wirtingerDeriv_mul_apply_one hA_diff hu_diff, hA_dz,
    wirtingerDeriv_uKernel_apply_one_split α β hz,
    conjWirtingerDeriv_uKernel_apply_one_split α β hz]
  dsimp only [A]
  generalize ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = D at hD_eq hD_ne
  field_simp [hD_ne, h1_ne, h2_ne]
  rw [hD_eq]
  ring

/-! ### Iterated Wirtinger derivatives and higher-order kernel bounds -/

/-- $k$-fold iterated holomorphic Wirtinger derivative `∂_z^k g(z)`. -/
noncomputable def iterWirtingerDz (k : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fun h w ↦ TauCeti.wirtingerDeriv h w 1)^[k] g z

/-- $l$-fold iterated antiholomorphic Wirtinger derivative `∂_{\bar z}^l g(z)`. -/
noncomputable def iterWirtingerDbar (l : ℕ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fun h w ↦ TauCeti.conjWirtingerDeriv h w 1)^[l] g z

/-- Defining formula for `iterWirtingerDz`. -/
theorem iterWirtingerDz_def (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDz k g z = (fun h w ↦ TauCeti.wirtingerDeriv h w 1)^[k] g z := rfl

/-- Defining formula for `iterWirtingerDbar`. -/
theorem iterWirtingerDbar_def (l : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDbar l g z = (fun h w ↦ TauCeti.conjWirtingerDeriv h w 1)^[l] g z := rfl

@[simp]
theorem iterWirtingerDz_zero (g : ℂ → ℂ) (z : ℂ) : iterWirtingerDz 0 g z = g z := rfl

@[simp]
theorem iterWirtingerDbar_zero (g : ℂ → ℂ) (z : ℂ) : iterWirtingerDbar 0 g z = g z := rfl

theorem iterWirtingerDz_succ (k : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDz (k + 1) g z = TauCeti.wirtingerDeriv (iterWirtingerDz k g) z 1 :=
  congrFun (Function.iterate_succ_apply' _ k g) z

theorem iterWirtingerDbar_succ (l : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDbar (l + 1) g z = TauCeti.conjWirtingerDeriv (iterWirtingerDbar l g) z 1 :=
  congrFun (Function.iterate_succ_apply' _ l g) z

private theorem iterWirtingerDz_const_mul (k : ℕ) (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDz k (fun w ↦ c * g w) z = c * iterWirtingerDz k g z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iterWirtingerDz_succ, show iterWirtingerDz k (fun w ↦ c * g w) =
        fun w ↦ c * iterWirtingerDz k g w from funext ih,
      wirtingerDeriv_const_mul_apply_one, iterWirtingerDz_succ]

private theorem not_differentiableAt_comp_mul_right {g : ℂ → ℂ} {c z : ℂ} (hc : c ≠ 0)
    (hg : ¬ DifferentiableAt ℝ g (z * c)) : ¬ DifferentiableAt ℝ (fun w ↦ g (w * c)) z := by
  intro hd
  apply hg
  have hz_eq : (z * c) * c⁻¹ = z := by simp [hc]
  have hd' : DifferentiableAt ℝ (fun w ↦ g (w * c)) ((z * c) * c⁻¹) := hz_eq.symm ▸ hd
  have hinv : DifferentiableAt ℝ (fun u : ℂ ↦ u * c⁻¹) (z * c) :=
    ((differentiableAt_id (𝕜 := ℂ)).mul_const c⁻¹).restrictScalars ℝ
  exact (hd'.comp (z * c) hinv).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [hc])

/-- Holomorphic Wirtinger derivative of a rotated or scaled function `w ↦ g (w * c)`. -/
theorem wirtingerDeriv_comp_mul_right_apply_one (g : ℂ → ℂ) (c z : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ g (w * c)) z 1 = c * TauCeti.wirtingerDeriv g (z * c) 1 := by
  by_cases hg : DifferentiableAt ℝ g (z * c)
  · have hlin : HasFDerivAt (fun w : ℂ ↦ w * c)
        ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
      simpa [smul_eq_mul, mul_comm] using ((hasFDerivAt_id z).mul_const c).restrictScalars ℝ
    have hcomp : HasFDerivAt (fun w ↦ g (w * c))
        ((fderiv ℝ g (z * c)).comp ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z :=
      hg.hasFDerivAt.comp z hlin
    conv_lhs => rw [TauCeti.wirtingerDeriv_apply]
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]
    have hIc : c * I = I • c := by simp [smul_eq_mul, mul_comm]
    rw [hIc,
      TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := g) (z * c) c,
      TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := g) (z * c)
        (I • c)]
    simp only [smul_eq_mul, map_mul, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · by_cases hc : c = 0
    · subst hc; simp [TauCeti.wirtingerDeriv_apply]
    · simp [TauCeti.wirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hg,
        fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_mul_right hc hg)]

/-- Antiholomorphic Wirtinger derivative of a rotated or scaled function `w ↦ g (w * c)`. -/
theorem conjWirtingerDeriv_comp_mul_right_apply_one (g : ℂ → ℂ) (c z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w ↦ g (w * c)) z 1 =
      star c * TauCeti.conjWirtingerDeriv g (z * c) 1 := by
  by_cases hg : DifferentiableAt ℝ g (z * c)
  · have hlin : HasFDerivAt (fun w : ℂ ↦ w * c)
        ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
      simpa [smul_eq_mul, mul_comm] using ((hasFDerivAt_id z).mul_const c).restrictScalars ℝ
    have hcomp : HasFDerivAt (fun w ↦ g (w * c))
        ((fderiv ℝ g (z * c)).comp ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)) z :=
      hg.hasFDerivAt.comp z hlin
    conv_lhs => rw [TauCeti.conjWirtingerDeriv_apply]
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, mul_one]
    have hIc : c * I = I • c := by simp [smul_eq_mul, mul_comm]
    rw [hIc,
      TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := g) (z * c) c,
      TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := g) (z * c)
        (I • c)]
    simp only [smul_eq_mul, map_mul, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq, Complex.star_def]
    ring
  · by_cases hc : c = 0
    · subst hc; simp [TauCeti.conjWirtingerDeriv_apply]
    · simp [TauCeti.conjWirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hg,
        fderiv_zero_of_not_differentiableAt (not_differentiableAt_comp_mul_right hc hg)]

/-- Iterated holomorphic Wirtinger derivative of `w ↦ g (w * c)`. -/
theorem iterWirtingerDz_comp_mul_right (k : ℕ) (g : ℂ → ℂ) (c z : ℂ) :
    iterWirtingerDz k (fun w ↦ g (w * c)) z = c ^ k * iterWirtingerDz k g (z * c) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iterWirtingerDz_succ, show iterWirtingerDz k (fun w ↦ g (w * c)) =
        fun w ↦ c ^ k * iterWirtingerDz k g (w * c) from funext ih,
      wirtingerDeriv_const_mul_apply_one, wirtingerDeriv_comp_mul_right_apply_one,
      iterWirtingerDz_succ]
    ring

/-- Iterated antiholomorphic Wirtinger derivative of `w ↦ g (w * c)`. -/
theorem iterWirtingerDbar_comp_mul_right (l : ℕ) (g : ℂ → ℂ) (c z : ℂ) :
    iterWirtingerDbar l (fun w ↦ g (w * c)) z =
      (star c) ^ l * iterWirtingerDbar l g (z * c) := by
  induction l generalizing z with
  | zero => simp
  | succ l ih =>
    rw [iterWirtingerDbar_succ, show iterWirtingerDbar l (fun w ↦ g (w * c)) =
        fun w ↦ (star c) ^ l * iterWirtingerDbar l g (w * c) from funext ih,
      conjWirtingerDeriv_const_mul_apply_one, conjWirtingerDeriv_comp_mul_right_apply_one,
      iterWirtingerDbar_succ]
    ring

/-- Explicit nonnegative constant for the higher-order Wirtinger derivative bound of
$u_{\alpha,\beta}$. -/
noncomputable def uKernelDerivBoundConst (α β : ℂ) (k l : ℕ) : ℝ :=
  (∏ s ∈ Finset.range l, (4 * (s : ℝ) + 2 * ‖β + 1‖ + ‖α + β + 1‖)) *
    (∏ s ∈ Finset.range k, (4 * ((l + s : ℕ) : ℝ) + 2 * ‖α + 1‖ + ‖α + β + 1‖))

theorem uKernelDerivBoundConst_nonneg (α β : ℂ) (k l : ℕ) :
    0 ≤ uKernelDerivBoundConst α β k l := by
  unfold uKernelDerivBoundConst
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

@[simp]
theorem uKernelDerivBoundConst_zero_zero (α β : ℂ) :
    uKernelDerivBoundConst α β 0 0 = 1 := by
  simp [uKernelDerivBoundConst]

private structure UKernelTerm where
  coeff : ℂ
  powZ : ℕ
  powConjZ : ℕ
  powInvOneSubZ : ℕ
  powInvOneSubConjZ : ℕ
  powInvOneSubNormSq : ℕ

private noncomputable def evalTerm (α β : ℂ) (t : UKernelTerm) (z : ℂ) : ℂ :=
  t.coeff * z ^ t.powZ * (star z) ^ t.powConjZ * ((1 - z)⁻¹) ^ t.powInvOneSubZ *
    ((1 - star z)⁻¹) ^ t.powInvOneSubConjZ *
    (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ t.powInvOneSubNormSq * uKernel α β z

private noncomputable def evalList (α β : ℂ) (L : List UKernelTerm) (z : ℂ) : ℂ :=
  (L.map (fun t ↦ evalTerm α β t z)).sum

private noncomputable def termWeight (t : UKernelTerm) : ℝ :=
  ‖t.coeff‖ * (2 : ℝ) ^ (t.powInvOneSubZ + t.powInvOneSubConjZ)

private noncomputable def listWeight (L : List UKernelTerm) : ℝ :=
  (L.map termWeight).sum

private def TermBounded (n : ℕ) (t : UKernelTerm) : Prop :=
  t.powZ ≤ n ∧ t.powConjZ ≤ n ∧ t.powInvOneSubZ ≤ n ∧ t.powInvOneSubConjZ ≤ n ∧
    t.powInvOneSubNormSq ≤ n ∧ t.powInvOneSubZ + t.powInvOneSubConjZ + t.powInvOneSubNormSq ≤ n

private noncomputable def diffDzTerm (α β : ℂ) (t : UKernelTerm) : List UKernelTerm :=
  [ { t with coeff := t.coeff * (t.powZ : ℂ), powZ := t.powZ - 1 },
    { t with
      coeff := t.coeff * (t.powInvOneSubZ : ℂ)
      powInvOneSubZ := t.powInvOneSubZ + 1 },
    { t with
      coeff := t.coeff * (t.powInvOneSubNormSq : ℂ)
      powConjZ := t.powConjZ + 1
      powInvOneSubNormSq := t.powInvOneSubNormSq + 1 },
    { t with coeff := t.coeff * (α + 1), powInvOneSubZ := t.powInvOneSubZ + 1 },
    { t with
      coeff := -t.coeff * (α + β + 1)
      powConjZ := t.powConjZ + 1
      powInvOneSubNormSq := t.powInvOneSubNormSq + 1 } ]

private noncomputable def diffDbarTerm (α β : ℂ) (t : UKernelTerm) : List UKernelTerm :=
  [ { t with coeff := t.coeff * (t.powConjZ : ℂ), powConjZ := t.powConjZ - 1 },
    { t with
      coeff := t.coeff * (t.powInvOneSubConjZ : ℂ)
      powInvOneSubConjZ := t.powInvOneSubConjZ + 1 },
    { t with
      coeff := t.coeff * (t.powInvOneSubNormSq : ℂ)
      powZ := t.powZ + 1
      powInvOneSubNormSq := t.powInvOneSubNormSq + 1 },
    { t with coeff := t.coeff * (β + 1), powInvOneSubConjZ := t.powInvOneSubConjZ + 1 },
    { t with
      coeff := -t.coeff * (α + β + 1)
      powZ := t.powZ + 1
      powInvOneSubNormSq := t.powInvOneSubNormSq + 1 } ]

private noncomputable def diffDzList (α β : ℂ) (L : List UKernelTerm) : List UKernelTerm :=
  L.flatMap (diffDzTerm α β)

private noncomputable def diffDbarList (α β : ℂ) (L : List UKernelTerm) : List UKernelTerm :=
  L.flatMap (diffDbarTerm α β)

private theorem hasDerivAt_inv_pow (m : ℕ) {u : ℂ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℂ ↦ (x⁻¹) ^ m) (-(m : ℂ) * (u⁻¹) ^ (m + 1)) u := by
  have hpow := (hasDerivAt_pow m (u⁻¹)).comp u (hasDerivAt_inv hu)
  refine hpow.congr_deriv ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show -(u ^ 2)⁻¹ = -((u⁻¹) ^ 2) from by rw [inv_pow],
      mul_neg, neg_mul, mul_assoc, ← pow_add, show m + 2 = m + 1 + 1 by ring]

private theorem evalTerm_factors_diffAt (α β : ℂ) (t : UKernelTerm) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ (fun w : ℂ ↦ w ^ t.powZ) z ∧
      DifferentiableAt ℝ (fun w : ℂ ↦ (star w) ^ t.powConjZ) z ∧
      DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - w)⁻¹) ^ t.powInvOneSubZ) z ∧
      DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - star w)⁻¹) ^ t.powInvOneSubConjZ) z ∧
      DifferentiableAt ℝ (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ t.powInvOneSubNormSq) z ∧
      DifferentiableAt ℝ (uKernel α β) z := by
  have hz_d : DifferentiableAt ℝ (fun w : ℂ ↦ w) z := differentiableAt_fun_id
  have hzc_d : DifferentiableAt ℝ (fun w : ℂ ↦ star w) z := differentiableAt_star_real z
  have h1_d : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) (one_sub_ne_zero hz)).restrictScalars ℝ).comp z
      ((differentiableAt_const (1 : ℂ)).fun_sub hz_d)
  have h2_d : DifferentiableAt ℝ (fun w : ℂ ↦ (1 - star w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) (one_sub_star_ne_zero hz)).restrictScalars ℝ).comp z
      ((differentiableAt_const (1 : ℂ)).fun_sub hzc_d)
  have hD_d : DifferentiableAt ℝ (fun w : ℂ ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) (one_sub_norm_sq_cast_ne_zero hz)).restrictScalars ℝ).comp z
      (differentiableAt_one_sub_norm_sq z)
  exact ⟨hz_d.fun_pow _, hzc_d.fun_pow _, h1_d.fun_pow _, h2_d.fun_pow _, hD_d.fun_pow _,
    (contDiffAt_uKernel α β hz).differentiableAt (by simp)⟩

private theorem differentiableAt_evalTerm (α β : ℂ) (t : UKernelTerm) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ (evalTerm α β t) z := by
  rcases evalTerm_factors_diffAt α β t hz with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ((((((differentiableAt_const t.coeff).fun_mul h1).fun_mul h2).fun_mul h3).fun_mul
    h4).fun_mul h5).fun_mul h6

private theorem differentiableAt_evalList (α β : ℂ) (L : List UKernelTerm) {z : ℂ}
    (hz : ‖z‖ < 1) : DifferentiableAt ℝ (evalList α β L) z := by
  induction L with
  | nil =>
    have h0 : evalList α β [] = fun _ : ℂ ↦ (0 : ℂ) := by ext w; simp [evalList]
    rw [h0]; exact differentiableAt_const (0 : ℂ)
  | cons t ts ih =>
    have hfun : evalList α β (t :: ts) = fun w ↦ evalTerm α β t w + evalList α β ts w := by
      ext w; simp [evalList]
    rw [hfun]; exact (differentiableAt_evalTerm α β t hz).fun_add ih

private theorem wirtingerDeriv_pow_id_apply_one (n : ℕ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ w ^ n) z 1 = (n : ℂ) * z ^ (n - 1) := by
  have hd : HasDerivAt (fun w : ℂ ↦ w ^ n) ((n : ℂ) * z ^ (n - 1)) z := hasDerivAt_pow n z
  rw [hd.differentiableAt.wirtingerDeriv_eq_fderiv, hd.hasFDerivAt.fderiv]; simp

private theorem conjWirtingerDeriv_pow_id_apply_one (n : ℕ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ w ^ n) z 1 = 0 := by
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ n) z := (hasDerivAt_pow n z).differentiableAt
  rw [hd.conjWirtingerDeriv_eq_zero]; rfl

private theorem wirtingerDeriv_pow_star_apply_one (n : ℕ) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (star w) ^ n) z 1 = 0 := by
  rw [wirtingerDeriv_comp_holomorphic_apply_one (differentiableAt_star_real z)
      (hasDerivAt_pow n (star z)).differentiableAt, wirtingerDeriv_star_apply_one, mul_zero]

private theorem conjWirtingerDeriv_pow_star_apply_one (n : ℕ) (z : ℂ) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (star w) ^ n) z 1 =
      (n : ℂ) * (star z) ^ (n - 1) := by
  have hg := hasDerivAt_pow n (star z)
  rw [conjWirtingerDeriv_comp_holomorphic_apply_one (differentiableAt_star_real z)
      hg.differentiableAt, hg.deriv, conjWirtingerDeriv_star_apply_one, mul_one]

private theorem wirtingerDeriv_inv_one_sub_pow_apply_one (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ ((1 - w)⁻¹) ^ p) z 1 =
      (p : ℂ) * ((1 - z)⁻¹) ^ (p + 1) := by
  have hf : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_fun_id
  have hg := hasDerivAt_inv_pow p (one_sub_ne_zero hz)
  rw [wirtingerDeriv_comp_holomorphic_apply_one hf hg.differentiableAt, hg.deriv,
    wirtingerDeriv_one_sub_apply_one]; ring

private theorem conjWirtingerDeriv_inv_one_sub_pow_apply_one (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ ((1 - w)⁻¹) ^ p) z 1 = 0 := by
  have hf : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_fun_id
  rw [conjWirtingerDeriv_comp_holomorphic_apply_one hf
    (hasDerivAt_inv_pow p (one_sub_ne_zero hz)).differentiableAt,
    conjWirtingerDeriv_one_sub_apply_one, mul_zero]

private theorem wirtingerDeriv_inv_one_sub_star_pow_apply_one (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ ((1 - star w)⁻¹) ^ q) z 1 = 0 := by
  have hf : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_star_real z)
  rw [wirtingerDeriv_comp_holomorphic_apply_one hf
    (hasDerivAt_inv_pow q (one_sub_star_ne_zero hz)).differentiableAt,
    wirtingerDeriv_one_sub_star_apply_one, mul_zero]

private theorem conjWirtingerDeriv_inv_one_sub_star_pow_apply_one (q : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ ((1 - star w)⁻¹) ^ q) z 1 =
      (q : ℂ) * ((1 - star z)⁻¹) ^ (q + 1) := by
  have hf : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - star w) z :=
    (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_star_real z)
  have hg := hasDerivAt_inv_pow q (one_sub_star_ne_zero hz)
  rw [conjWirtingerDeriv_comp_holomorphic_apply_one hf hg.differentiableAt, hg.deriv,
    conjWirtingerDeriv_one_sub_star_apply_one]; ring

private theorem wirtingerDeriv_inv_one_sub_norm_sq_pow_apply_one (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ m) z 1 =
      (m : ℂ) * star z * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ (m + 1) := by
  have hg := hasDerivAt_inv_pow m (one_sub_norm_sq_cast_ne_zero hz)
  rw [wirtingerDeriv_comp_holomorphic_apply_one (differentiableAt_one_sub_norm_sq z)
      hg.differentiableAt, hg.deriv, wirtingerDeriv_one_sub_norm_sq_apply_one]; ring

private theorem conjWirtingerDeriv_inv_one_sub_norm_sq_pow_apply_one (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ (((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ m) z 1 =
      (m : ℂ) * z * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ (m + 1) := by
  have hg := hasDerivAt_inv_pow m (one_sub_norm_sq_cast_ne_zero hz)
  rw [conjWirtingerDeriv_comp_holomorphic_apply_one (differentiableAt_one_sub_norm_sq z)
      hg.differentiableAt, hg.deriv, conjWirtingerDeriv_one_sub_norm_sq_apply_one]; ring

private theorem wirtingerDeriv_evalTerm (α β : ℂ) (t : UKernelTerm) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (evalTerm α β t) z 1 = evalList α β (diffDzTerm α β t) z := by
  rcases evalTerm_factors_diffAt α β t hz with
    ⟨hz_diff, hzc_diff, h1_diff, h2_diff, hD_diff, hu_diff⟩
  have hterm_eq : evalTerm α β t = fun w ↦
      t.coeff * (w ^ t.powZ * ((star w) ^ t.powConjZ * (((1 - w)⁻¹) ^ t.powInvOneSubZ *
        (((1 - star w)⁻¹) ^ t.powInvOneSubConjZ *
          ((((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ t.powInvOneSubNormSq * uKernel α β w))))) := by
    ext w; simp [evalTerm, mul_assoc]
  rw [hterm_eq, wirtingerDeriv_const_mul_apply_one,
    wirtingerDeriv_mul_apply_one hz_diff
      (hzc_diff.fun_mul (h1_diff.fun_mul (h2_diff.fun_mul (hD_diff.fun_mul hu_diff)))),
    wirtingerDeriv_mul_apply_one hzc_diff
      (h1_diff.fun_mul (h2_diff.fun_mul (hD_diff.fun_mul hu_diff))),
    wirtingerDeriv_mul_apply_one h1_diff (h2_diff.fun_mul (hD_diff.fun_mul hu_diff)),
    wirtingerDeriv_mul_apply_one h2_diff (hD_diff.fun_mul hu_diff),
    wirtingerDeriv_mul_apply_one hD_diff hu_diff,
    wirtingerDeriv_pow_id_apply_one, wirtingerDeriv_pow_star_apply_one,
    wirtingerDeriv_inv_one_sub_pow_apply_one _ hz,
    wirtingerDeriv_inv_one_sub_star_pow_apply_one _ hz,
    wirtingerDeriv_inv_one_sub_norm_sq_pow_apply_one _ hz,
    wirtingerDeriv_uKernel_apply_one_split α β hz]
  simp only [evalList, diffDzTerm, evalTerm, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, pow_succ, div_eq_mul_inv]
  ring

private theorem conjWirtingerDeriv_evalTerm (α β : ℂ) (t : UKernelTerm) {z : ℂ} (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (evalTerm α β t) z 1 = evalList α β (diffDbarTerm α β t) z := by
  rcases evalTerm_factors_diffAt α β t hz with
    ⟨hz_diff, hzc_diff, h1_diff, h2_diff, hD_diff, hu_diff⟩
  have hterm_eq : evalTerm α β t = fun w ↦
      t.coeff * (w ^ t.powZ * ((star w) ^ t.powConjZ * (((1 - w)⁻¹) ^ t.powInvOneSubZ *
        (((1 - star w)⁻¹) ^ t.powInvOneSubConjZ *
          ((((1 - ‖w‖ ^ 2 : ℝ) : ℂ)⁻¹) ^ t.powInvOneSubNormSq * uKernel α β w))))) := by
    ext w; simp [evalTerm, mul_assoc]
  rw [hterm_eq, conjWirtingerDeriv_const_mul_apply_one,
    conjWirtingerDeriv_mul_apply_one hz_diff
      (hzc_diff.fun_mul (h1_diff.fun_mul (h2_diff.fun_mul (hD_diff.fun_mul hu_diff)))),
    conjWirtingerDeriv_mul_apply_one hzc_diff
      (h1_diff.fun_mul (h2_diff.fun_mul (hD_diff.fun_mul hu_diff))),
    conjWirtingerDeriv_mul_apply_one h1_diff (h2_diff.fun_mul (hD_diff.fun_mul hu_diff)),
    conjWirtingerDeriv_mul_apply_one h2_diff (hD_diff.fun_mul hu_diff),
    conjWirtingerDeriv_mul_apply_one hD_diff hu_diff,
    conjWirtingerDeriv_pow_id_apply_one, conjWirtingerDeriv_pow_star_apply_one,
    conjWirtingerDeriv_inv_one_sub_pow_apply_one _ hz,
    conjWirtingerDeriv_inv_one_sub_star_pow_apply_one _ hz,
    conjWirtingerDeriv_inv_one_sub_norm_sq_pow_apply_one _ hz,
    conjWirtingerDeriv_uKernel_apply_one_split α β hz]
  simp only [evalList, diffDbarTerm, evalTerm, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, pow_succ, div_eq_mul_inv]
  ring

private theorem wirtingerDeriv_evalList (α β : ℂ) (L : List UKernelTerm) {z : ℂ}
    (hz : ‖z‖ < 1) :
    TauCeti.wirtingerDeriv (evalList α β L) z 1 = evalList α β (diffDzList α β L) z := by
  induction L with
  | nil =>
    have h0 : evalList α β [] = fun _ : ℂ ↦ (0 : ℂ) := by ext w; simp [evalList]
    rw [h0, wirtingerDeriv_const_apply_one]; simp [diffDzList, evalList]
  | cons t ts ih =>
    have hfun : evalList α β (t :: ts) = evalTerm α β t + evalList α β ts := by
      ext w; simp [evalList]
    rw [hfun, TauCeti.wirtingerDeriv_add (differentiableAt_evalTerm α β t hz)
      (differentiableAt_evalList α β ts hz), add_apply, wirtingerDeriv_evalTerm α β t hz, ih]
    conv_rhs => rw [diffDzList, List.flatMap_cons]
    simp [evalList, diffDzList]

private theorem conjWirtingerDeriv_evalList (α β : ℂ) (L : List UKernelTerm) {z : ℂ}
    (hz : ‖z‖ < 1) :
    TauCeti.conjWirtingerDeriv (evalList α β L) z 1 = evalList α β (diffDbarList α β L) z := by
  induction L with
  | nil =>
    have h0 : evalList α β [] = fun _ : ℂ ↦ (0 : ℂ) := by ext w; simp [evalList]
    rw [h0, conjWirtingerDeriv_const_apply_one]; simp [diffDbarList, evalList]
  | cons t ts ih =>
    have hfun : evalList α β (t :: ts) = evalTerm α β t + evalList α β ts := by
      ext w; simp [evalList]
    rw [hfun, TauCeti.conjWirtingerDeriv_add (differentiableAt_evalTerm α β t hz)
      (differentiableAt_evalList α β ts hz), add_apply, conjWirtingerDeriv_evalTerm α β t hz, ih]
    conv_rhs => rw [diffDbarList, List.flatMap_cons]
    simp [evalList, diffDbarList]

private theorem termBounded_diffDzTerm {n : ℕ} (α β : ℂ) {t : UKernelTerm}
    (ht : TermBounded n t) : ∀ u ∈ diffDzTerm α β t, TermBounded (n + 1) u := by
  rcases ht with ⟨h1, h2, h3, h4, h5, hsum⟩
  intro u hu
  simp only [diffDzTerm, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem termBounded_diffDbarTerm {n : ℕ} (α β : ℂ) {t : UKernelTerm}
    (ht : TermBounded n t) : ∀ u ∈ diffDbarTerm α β t, TermBounded (n + 1) u := by
  rcases ht with ⟨h1, h2, h3, h4, h5, hsum⟩
  intro u hu
  simp only [diffDbarTerm, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

private theorem listWeight_diffDzTerm_le (α β : ℂ) {n : ℕ} {t : UKernelTerm}
    (ht : TermBounded n t) :
    listWeight (diffDzTerm α β t) ≤
      (4 * (n : ℝ) + 2 * ‖α + 1‖ + ‖α + β + 1‖) * termWeight t := by
  rcases ht with ⟨h1, _, h3, _, h5, _⟩
  have h1' : (t.powZ : ℝ) ≤ n := Nat.cast_le.mpr h1
  have h3' : (t.powInvOneSubZ : ℝ) ≤ n := Nat.cast_le.mpr h3
  have h5' : (t.powInvOneSubNormSq : ℝ) ≤ n := Nat.cast_le.mpr h5
  simp only [listWeight, diffDzTerm, termWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, norm_mul, Complex.norm_natCast, norm_neg]
  have hpow : (2 : ℝ) ^ (t.powInvOneSubZ + 1 + t.powInvOneSubConjZ) =
      2 * (2 : ℝ) ^ (t.powInvOneSubZ + t.powInvOneSubConjZ) := by
    rw [show t.powInvOneSubZ + 1 + t.powInvOneSubConjZ =
      (t.powInvOneSubZ + t.powInvOneSubConjZ) + 1 by ring, pow_succ]; ring
  rw [hpow]
  set P := (2 : ℝ) ^ (t.powInvOneSubZ + t.powInvOneSubConjZ)
  have hW_nonneg : 0 ≤ ‖t.coeff‖ * P := by positivity
  calc
    ‖t.coeff‖ * (t.powZ : ℝ) * P + (‖t.coeff‖ * (t.powInvOneSubZ : ℝ) * (2 * P) +
        (‖t.coeff‖ * (t.powInvOneSubNormSq : ℝ) * P +
          (‖t.coeff‖ * ‖α + 1‖ * (2 * P) + ‖t.coeff‖ * ‖α + β + 1‖ * P))) =
      ((t.powZ : ℝ) + 2 * (t.powInvOneSubZ : ℝ) + (t.powInvOneSubNormSq : ℝ) +
          2 * ‖α + 1‖ + ‖α + β + 1‖) * (‖t.coeff‖ * P) := by ring
    _ ≤ (4 * (n : ℝ) + 2 * ‖α + 1‖ + ‖α + β + 1‖) * (‖t.coeff‖ * P) :=
      mul_le_mul_of_nonneg_right (by linarith) hW_nonneg

private theorem listWeight_diffDbarTerm_le (α β : ℂ) {n : ℕ} {t : UKernelTerm}
    (ht : TermBounded n t) :
    listWeight (diffDbarTerm α β t) ≤
      (4 * (n : ℝ) + 2 * ‖β + 1‖ + ‖α + β + 1‖) * termWeight t := by
  rcases ht with ⟨_, h2, _, h4, h5, _⟩
  have h2' : (t.powConjZ : ℝ) ≤ n := Nat.cast_le.mpr h2
  have h4' : (t.powInvOneSubConjZ : ℝ) ≤ n := Nat.cast_le.mpr h4
  have h5' : (t.powInvOneSubNormSq : ℝ) ≤ n := Nat.cast_le.mpr h5
  simp only [listWeight, diffDbarTerm, termWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, norm_mul, Complex.norm_natCast, norm_neg]
  have hpow : (2 : ℝ) ^ (t.powInvOneSubZ + (t.powInvOneSubConjZ + 1)) =
      2 * (2 : ℝ) ^ (t.powInvOneSubZ + t.powInvOneSubConjZ) := by
    rw [show t.powInvOneSubZ + (t.powInvOneSubConjZ + 1) =
      (t.powInvOneSubZ + t.powInvOneSubConjZ) + 1 by ring, pow_succ]; ring
  rw [hpow]
  set P := (2 : ℝ) ^ (t.powInvOneSubZ + t.powInvOneSubConjZ)
  have hW_nonneg : 0 ≤ ‖t.coeff‖ * P := by positivity
  calc
    ‖t.coeff‖ * (t.powConjZ : ℝ) * P + (‖t.coeff‖ * (t.powInvOneSubConjZ : ℝ) * (2 * P) +
        (‖t.coeff‖ * (t.powInvOneSubNormSq : ℝ) * P +
          (‖t.coeff‖ * ‖β + 1‖ * (2 * P) + ‖t.coeff‖ * ‖α + β + 1‖ * P))) =
      ((t.powConjZ : ℝ) + 2 * (t.powInvOneSubConjZ : ℝ) + (t.powInvOneSubNormSq : ℝ) +
          2 * ‖β + 1‖ + ‖α + β + 1‖) * (‖t.coeff‖ * P) := by ring
    _ ≤ (4 * (n : ℝ) + 2 * ‖β + 1‖ + ‖α + β + 1‖) * (‖t.coeff‖ * P) :=
      mul_le_mul_of_nonneg_right (by linarith) hW_nonneg

private theorem listWeight_diffDzList_le (α β : ℂ) {n : ℕ} (L : List UKernelTerm)
    (hL : ∀ t ∈ L, TermBounded n t) :
    listWeight (diffDzList α β L) ≤
      (4 * (n : ℝ) + 2 * ‖α + 1‖ + ‖α + β + 1‖) * listWeight L := by
  induction L with
  | nil => simp [diffDzList, listWeight]
  | cons t ts ih =>
    have hts : ∀ u ∈ ts, TermBounded n u := fun u hu ↦ hL u (List.mem_cons_of_mem t hu)
    rw [diffDzList, List.flatMap_cons]
    simp only [listWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add]
    exact add_le_add (listWeight_diffDzTerm_le α β (hL t List.mem_cons_self)) (ih hts)

private theorem listWeight_diffDbarList_le (α β : ℂ) {n : ℕ} (L : List UKernelTerm)
    (hL : ∀ t ∈ L, TermBounded n t) :
    listWeight (diffDbarList α β L) ≤
      (4 * (n : ℝ) + 2 * ‖β + 1‖ + ‖α + β + 1‖) * listWeight L := by
  induction L with
  | nil => simp [diffDbarList, listWeight]
  | cons t ts ih =>
    have hts : ∀ u ∈ ts, TermBounded n u := fun u hu ↦ hL u (List.mem_cons_of_mem t hu)
    rw [diffDbarList, List.flatMap_cons]
    simp only [listWeight, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add]
    exact add_le_add (listWeight_diffDbarTerm_le α β (hL t List.mem_cons_self)) (ih hts)

private theorem norm_evalTerm_le (α β : ℂ) {n : ℕ} {t : UKernelTerm} (ht : TermBounded n t)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalTerm α β t z‖ ≤ termWeight t * ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ n := by
  have hD_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos hz
  have hD_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hw_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (one_sub_ne_zero hz)
  have h1_sub : 1 - ‖z‖ ≤ ‖1 - z‖ := by linarith [norm_sub_norm_le (1 : ℂ) z, norm_one (α := ℂ)]
  have hD_le_two_w : 1 - ‖z‖ ^ 2 ≤ 2 * ‖1 - z‖ := by
    calc 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      _ ≤ ‖1 - z‖ * 2 :=
        mul_le_mul h1_sub (by linarith) (by linarith [norm_nonneg z]) (norm_nonneg _)
      _ = 2 * ‖1 - z‖ := by ring
  have hinv_w : ‖(1 - z)⁻¹‖ ≤ 2 * (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [norm_inv, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hw_pos hD_pos]; linarith
  have hinv_wc : ‖(1 - star z)⁻¹‖ ≤ 2 * (1 - ‖z‖ ^ 2)⁻¹ := by
    have hstar : ‖1 - star z‖ = ‖1 - z‖ := by simpa using Complex.norm_conj (1 - z)
    rwa [norm_inv, hstar, ← norm_inv]
  have hinv_D : ‖(((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹)‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hD_pos.le]
  have hz_le : ‖z‖ ^ t.powZ ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  have hzc_le : ‖star z‖ ^ t.powConjZ ≤ 1 := by
    rw [norm_star]; exact pow_le_one₀ (norm_nonneg z) hz.le
  have hpow_deg : (1 - ‖z‖ ^ 2)⁻¹ ^
      (t.powInvOneSubZ + t.powInvOneSubConjZ + t.powInvOneSubNormSq) ≤
      (1 - ‖z‖ ^ 2)⁻¹ ^ n :=
    pow_le_pow_right₀ ((one_le_inv₀ hD_pos).mpr hD_le) ht.2.2.2.2.2
  rw [evalTerm, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow, norm_pow, norm_pow, norm_pow, hinv_D]
  calc
    ‖t.coeff‖ * ‖z‖ ^ t.powZ * ‖star z‖ ^ t.powConjZ *
        ‖(1 - z)⁻¹‖ ^ t.powInvOneSubZ * ‖(1 - star z)⁻¹‖ ^ t.powInvOneSubConjZ *
        (1 - ‖z‖ ^ 2)⁻¹ ^ t.powInvOneSubNormSq * ‖uKernel α β z‖
      ≤ ‖t.coeff‖ * 1 * 1 * (2 * (1 - ‖z‖ ^ 2)⁻¹) ^ t.powInvOneSubZ *
          (2 * (1 - ‖z‖ ^ 2)⁻¹) ^ t.powInvOneSubConjZ *
          (1 - ‖z‖ ^ 2)⁻¹ ^ t.powInvOneSubNormSq * ‖uKernel α β z‖ := by gcongr
    _ = termWeight t *
          ((1 - ‖z‖ ^ 2)⁻¹ ^ (t.powInvOneSubZ + t.powInvOneSubConjZ + t.powInvOneSubNormSq)) *
          ‖uKernel α β z‖ := by simp only [termWeight, mul_pow, pow_add]; ring
    _ ≤ termWeight t * (1 - ‖z‖ ^ 2)⁻¹ ^ n * ‖uKernel α β z‖ := by
        have htw : 0 ≤ termWeight t := by unfold termWeight; positivity
        gcongr
    _ = termWeight t * ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ n := by rw [inv_pow, div_eq_mul_inv]; ring

private theorem norm_evalList_le (α β : ℂ) {n : ℕ} (L : List UKernelTerm)
    (hL : ∀ t ∈ L, TermBounded n t) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖evalList α β L z‖ ≤ listWeight L * ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ n := by
  induction L with
  | nil => simp [evalList, listWeight]
  | cons t ts ih =>
    have hts : ∀ u ∈ ts, TermBounded n u := fun u hu ↦ hL u (List.mem_cons_of_mem t hu)
    have hev : evalList α β (t :: ts) z = evalTerm α β t z + evalList α β ts z := by
      simp [evalList]
    have hlw : listWeight (t :: ts) = termWeight t + listWeight ts := by simp [listWeight]
    rw [hev, hlw, add_mul, add_div]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_evalTerm_le α β (hL t List.mem_cons_self) hz) (ih hts))

private noncomputable def iterDbarList (α β : ℂ) : ℕ → List UKernelTerm
  | 0 => [⟨1, 0, 0, 0, 0, 0⟩]
  | l + 1 => diffDbarList α β (iterDbarList α β l)

private noncomputable def iterDzList (α β : ℂ) : ℕ → List UKernelTerm → List UKernelTerm
  | 0, L => L
  | k + 1, L => diffDzList α β (iterDzList α β k L)

private theorem iterDbarList_spec (α β : ℂ) (l : ℕ) :
    (∀ z : ℂ, ‖z‖ < 1 → iterWirtingerDbar l (uKernel α β) z =
      evalList α β (iterDbarList α β l) z) ∧
    (∀ t ∈ iterDbarList α β l, TermBounded l t) ∧
    listWeight (iterDbarList α β l) ≤
      ∏ s ∈ Finset.range l, (4 * (s : ℝ) + 2 * ‖β + 1‖ + ‖α + β + 1‖) := by
  induction l with
  | zero =>
    refine ⟨fun z _ ↦ by simp [iterDbarList, evalList, evalTerm], ?_, ?_⟩
    · intro t ht
      simp only [iterDbarList, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    · simp [iterDbarList, listWeight, termWeight]
  | succ l ih =>
    rcases ih with ⟨ih_eq, ih_bnd, ih_wt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [iterWirtingerDbar_succ]
      have hev : iterWirtingerDbar l (uKernel α β) =ᶠ[𝓝 z]
          evalList α β (iterDbarList α β l) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
        exact ih_eq w (mem_ball_zero_iff.mp hw)
      rw [hev.conjWirtingerDeriv_eq, conjWirtingerDeriv_evalList α β _ hz]; rfl
    · intro t ht
      rw [iterDbarList, diffDbarList, List.mem_flatMap] at ht
      rcases ht with ⟨u, hu, htu⟩
      exact termBounded_diffDbarTerm α β (ih_bnd u hu) t htu
    · rw [iterDbarList, Finset.prod_range_succ, mul_comm]
      exact (listWeight_diffDbarList_le α β (iterDbarList α β l) ih_bnd).trans
        (mul_le_mul_of_nonneg_left ih_wt (by positivity))

private theorem iterDzList_spec (α β : ℂ) (k l : ℕ) :
    (∀ z : ℂ, ‖z‖ < 1 → iterWirtingerDz k (iterWirtingerDbar l (uKernel α β)) z =
      evalList α β (iterDzList α β k (iterDbarList α β l)) z) ∧
    (∀ t ∈ iterDzList α β k (iterDbarList α β l), TermBounded (k + l) t) ∧
    listWeight (iterDzList α β k (iterDbarList α β l)) ≤ uKernelDerivBoundConst α β k l := by
  have hbase := iterDbarList_spec α β l
  induction k with
  | zero =>
    rcases hbase with ⟨h0_eq, h0_bnd, h0_wt⟩
    exact ⟨fun z hz ↦ by simpa [iterDzList] using h0_eq z hz,
      by simpa [iterDzList] using h0_bnd,
      by simpa [iterDzList, uKernelDerivBoundConst] using h0_wt⟩
  | succ k ih =>
    rcases ih with ⟨ih_eq, ih_bnd, ih_wt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [iterWirtingerDz_succ]
      have hev : iterWirtingerDz k (iterWirtingerDbar l (uKernel α β)) =ᶠ[𝓝 z]
          evalList α β (iterDzList α β k (iterDbarList α β l)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
        exact ih_eq w (mem_ball_zero_iff.mp hw)
      rw [hev.wirtingerDeriv_eq, wirtingerDeriv_evalList α β _ hz]; rfl
    · intro t ht
      rw [iterDzList, diffDzList, List.mem_flatMap] at ht
      rcases ht with ⟨u, hu, htu⟩
      simpa [Nat.succ_add] using termBounded_diffDzTerm α β (ih_bnd u hu) t htu
    · have hconst : uKernelDerivBoundConst α β (k + 1) l =
          (4 * ((k + l : ℕ) : ℝ) + 2 * ‖α + 1‖ + ‖α + β + 1‖) *
            uKernelDerivBoundConst α β k l := by
        simp only [uKernelDerivBoundConst, Finset.prod_range_succ, Nat.add_comm l k]; ring
      rw [iterDzList, hconst]
      exact (listWeight_diffDzList_le α β _ ih_bnd).trans
        (mul_le_mul_of_nonneg_left ih_wt (by positivity))

/-- Higher-order Wirtinger derivative modulus bound for the canonical $(\alpha,\beta)$-harmonic
function $u_{\alpha,\beta}$ on the open unit disk. -/
theorem norm_iterWirtingerDz_iterWirtingerDbar_uKernel_le (α β : ℂ) (k l : ℕ) :
    ∀ (z : ℂ), ‖z‖ < 1 →
      ‖iterWirtingerDz k (iterWirtingerDbar l (uKernel α β)) z‖ ≤
        uKernelDerivBoundConst α β k l * ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l) := by
  intro z hz
  rcases iterDzList_spec α β k l with ⟨heq, hbnd, hwt⟩
  rw [heq z hz]
  have hle := norm_evalList_le α β (iterDzList α β k (iterDbarList α β l)) hbnd hz
  have hden : 0 ≤ ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l) :=
    div_nonneg (norm_nonneg _) (pow_nonneg (one_sub_norm_sq_pos hz).le _)
  calc
    ‖evalList α β (iterDzList α β k (iterDbarList α β l)) z‖
      ≤ listWeight (iterDzList α β k (iterDbarList α β l)) * ‖uKernel α β z‖ /
          (1 - ‖z‖ ^ 2) ^ (k + l) := hle
    _ = listWeight (iterDzList α β k (iterDbarList α β l)) *
          (‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l)) := by ring
    _ ≤ uKernelDerivBoundConst α β k l * (‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l)) :=
        mul_le_mul_of_nonneg_right hwt hden
    _ = uKernelDerivBoundConst α β k l * ‖uKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l) := by ring

/-- Higher-order Wirtinger derivative modulus bound for $w \mapsto u_{\alpha,\beta}(w \bar{\zeta})$
when $\|\zeta\| = 1$. -/
theorem norm_iterWirtingerDz_iterWirtingerDbar_uKernel_mul_sphere_le (α β : ℂ) (k l : ℕ)
    {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ = 1) :
    ‖iterWirtingerDz k (iterWirtingerDbar l (fun w ↦ uKernel α β (w * star ζ))) z‖ ≤
      uKernelDerivBoundConst α β k l * ‖uKernel α β (z * star ζ)‖ / (1 - ‖z‖ ^ 2) ^ (k + l) := by
  have heq : iterWirtingerDbar l (fun w ↦ uKernel α β (w * star ζ)) =
      fun w ↦ ζ ^ l * iterWirtingerDbar l (uKernel α β) (w * star ζ) := by
    ext w; simpa only [star_star] using iterWirtingerDbar_comp_mul_right l (uKernel α β) (star ζ) w
  have heq2 : iterWirtingerDz k (iterWirtingerDbar l (fun w ↦ uKernel α β (w * star ζ))) z =
      ζ ^ l * (star ζ) ^ k *
        iterWirtingerDz k (iterWirtingerDbar l (uKernel α β)) (z * star ζ) := by
    rw [heq, iterWirtingerDz_const_mul, iterWirtingerDz_comp_mul_right]; ring
  have hnorm_zζ : ‖z * star ζ‖ = ‖z‖ := by rw [norm_mul, norm_star, hζ, mul_one]
  have hbound := norm_iterWirtingerDz_iterWirtingerDbar_uKernel_le α β k l (z * star ζ)
    (hnorm_zζ ▸ hz)
  rw [hnorm_zζ] at hbound
  rw [heq2, norm_mul, norm_mul, norm_pow, norm_pow, norm_star, hζ, one_pow, one_pow,
    one_mul, one_mul]
  exact hbound

end Papers.arxiv_2603_11449
