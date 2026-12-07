module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.Defs
public import Papers.arxiv_2608_07805.LogSinc

import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integral Kernel of $C_s$ and the Quadratic Representation of $D_s$

This module formalizes the integral-kernel representation of the commutator
$C_s = i[\arctan(P/s), \arctan(Q/s)]$ and the quadratic Hilbert-space representation of the
kernel exponent $D_s(x, y)$ from Section 2 of Rupert L. Frank and Paata Ivanisvili,
*A counterexample to the Kato conjecture for positive commutators* (`arXiv:2608.07805v1`).

1. For $s > 0$, the kernel $B_s(x, y) = \vartheta_s'(x)\,\vartheta_s'(y)\,
   F''(\vartheta_s(x) - \vartheta_s(y))$ defines a bounded self-adjoint Hilbert--Schmidt operator
   $B_s$ on $L^2(\mathbb{R})$, and setting $A_s = 2sI - B_s$ yields the identity
   $D_s(x, y) = \frac{1}{2}\langle h_x - h_y, A_s(h_x - h_y)\rangle$.
2. For $s > 0$, the kernel
   $C_s(x, y) = \frac{1}{2}\frac{s}{\sqrt{s^2 + x^2}\sqrt{s^2 + y^2}} e^{-D_s(x, y)}$
   agrees with $\frac{1}{2} e^{-s|x - y|} \frac{\vartheta_s(x) - \vartheta_s(y)}{x - y}$ away from
   the diagonal, belongs to $L^2(\mathbb{R}^2)$, and equals the integral kernel of $C_s$.

## Main declarations

* `Papers.«arxiv-2608.07805».katoDs`, `Papers.«arxiv-2608.07805».katoDs_def`,
  `Papers.«arxiv-2608.07805».katoDs_symm`,
  `Papers.«arxiv-2608.07805».katoDs_self`, `Papers.«arxiv-2608.07805».continuous_katoDs`.
* `Papers.«arxiv-2608.07805».opBsKernel`, `Papers.«arxiv-2608.07805».opBsKernel_def`,
  `Papers.«arxiv-2608.07805».opBsKernel_symm`, `Papers.«arxiv-2608.07805».opBsKernel_nonneg`,
  `Papers.«arxiv-2608.07805».memLp_opBsKernel`, `Papers.«arxiv-2608.07805».opBsKernelL2`,
  `Papers.«arxiv-2608.07805».opBs`, `Papers.«arxiv-2608.07805».coeFn_opBs`,
  `Papers.«arxiv-2608.07805».inner_opBs_right`, `Papers.«arxiv-2608.07805».isSelfAdjoint_opBs`.
* `Papers.«arxiv-2608.07805».opAs`, `Papers.«arxiv-2608.07805».opAs_def`,
  `Papers.«arxiv-2608.07805».isSelfAdjoint_opAs`,
  `Papers.«arxiv-2608.07805».inner_katoHx_opAs_im_eq_zero`,
  `Papers.«arxiv-2608.07805».katoDs_eq_half_inner_opAs`,
  `Papers.«arxiv-2608.07805».katoDs_eq_half_re_inner_opAs`.
* `Papers.«arxiv-2608.07805».csKernel`, `Papers.«arxiv-2608.07805».csKernel_def`,
  `Papers.«arxiv-2608.07805».csKernel_symm`, `Papers.«arxiv-2608.07805».csKernel_nonneg`,
  `Papers.«arxiv-2608.07805».csKernel_pos`, `Papers.«arxiv-2608.07805».csKernel_self`,
  `Papers.«arxiv-2608.07805».csKernel_eq_divided_diff`, `Papers.«arxiv-2608.07805».memLp_csKernel`,
  `Papers.«arxiv-2608.07805».csKernelL2`.
* `Papers.«arxiv-2608.07805».integral_Ioi_exp_neg_mul_sin_div_t`,
  `Papers.«arxiv-2608.07805».translateLp`,
  `Papers.«arxiv-2608.07805».translateLp_apply`, `Papers.«arxiv-2608.07805».translateLp_symm`,
  `Papers.«arxiv-2608.07805».translateLp_zero`, `Papers.«arxiv-2608.07805».coeFn_translateLp`,
  `Papers.«arxiv-2608.07805».bochnerPlancherelEquivReal_translateLp`,
  `Papers.«arxiv-2608.07805».commutatorCs_eq_hilbertSchmidtIntegralCLM`,
  `Papers.«arxiv-2608.07805».coeFn_commutatorCs`,
  `Papers.«arxiv-2608.07805».inner_commutatorCs_right`.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`), Section 2:
* `\label{lem:intkernel}`, `\label{eq:Ds-def}`, `\label{eq:Cs-kernel}`: `katoDs`, `csKernel`,
  `csKernel_eq_divided_diff`, `memLp_csKernel`, `csKernelL2`,
  `commutatorCs_eq_hilbertSchmidtIntegralCLM`.
* `\label{eq:Bs-kernel}`, `\label{lem:drep}`, `\label{eq:drep}`: `opBsKernel`, `memLp_opBsKernel`,
  `opBsKernelL2`, `opBs`, `opAs`, `katoDs_eq_half_inner_opAs`, `katoDs_eq_half_re_inner_opAs`.

-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology FourierTransform

namespace Papers.arxiv_2608_07805

/-! ### 1. Auxiliary properties of $\vartheta_s$, $D_s$, $B_s$, $A_s$, and Lemma `lem:drep` -/

section ThetaHelpers

private theorem thetaFun_mem_katoI (s x : ℝ) : thetaFun s x ∈ katoI := by
  rw [mem_katoI_iff, thetaFun_def]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x / s)], Real.arctan_lt_pi_div_two _⟩

private theorem sub_mem_Ioo_thetaFun (s x y : ℝ) :
    thetaFun s x - thetaFun s y ∈ Set.Ioo (-Real.pi) Real.pi :=
  sub_mem_Ioo_of_mem_katoI (thetaFun_mem_katoI s x) (thetaFun_mem_katoI s y)

private theorem cos_thetaFun_pos (s x : ℝ) : 0 < Real.cos (thetaFun s x) := by
  rw [thetaFun_def]; exact Real.cos_arctan_pos _

private theorem hasDerivAt_thetaFun {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (thetaFun s) (s / (s ^ 2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.arctan (r / s)) (1 / (1 + (x / s) ^ 2) * s⁻¹) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const s).arctan
  have hfun : (fun r : ℝ ↦ Real.arctan (r / s)) = thetaFun s := funext fun r ↦ by rw [thetaFun_def]
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  have hden : s ^ 2 + x ^ 2 ≠ 0 := fun h ↦
    hs (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg s, sq_nonneg x]))
  field_simp [hs, hden]

private theorem cos_thetaFun_eq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.cos (thetaFun s x) = s / Real.sqrt (s ^ 2 + x ^ 2) := by
  rw [thetaFun_def, Real.cos_arctan]
  have hsqrt : Real.sqrt (1 + (x / s) ^ 2) = Real.sqrt (s ^ 2 + x ^ 2) / s := by
    rw [show 1 + (x / s) ^ 2 = (s ^ 2 + x ^ 2) / s ^ 2 by field_simp [hs.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  rw [hsqrt, one_div, inv_div]

private theorem abs_thetaFun_sub_le {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |thetaFun s x - thetaFun s y| ≤ |x - y| / s := by
  have hbound : ∀ z : ℝ, ‖s / (s ^ 2 + z ^ 2)‖ ≤ 1 / s := fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc s / (s ^ 2 + z ^ 2) ≤ s / s ^ 2 :=
          div_le_div_of_nonneg_left hs.le (sq_pos_of_pos hs) (le_add_of_nonneg_right (sq_nonneg z))
      _ = 1 / s := by field_simp [hs.ne']
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := thetaFun s) (C := 1 / s)
    (fun z _ ↦ (hasDerivAt_thetaFun hs.ne' z).differentiableAt)
    (fun z _ ↦ by rw [(hasDerivAt_thetaFun hs.ne' z).deriv]; exact hbound z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  simpa [div_eq_inv_mul, mul_comm] using hmv

end ThetaHelpers

section DsAndOpBs

/-- The exponent function $D_s(x, y) = s |x - y| - F(\vartheta_s(x) - \vartheta_s(y))$. -/
def katoDs (s x y : ℝ) : ℝ :=
  s * |x - y| - logSinc (thetaFun s x - thetaFun s y)

/-- Definitional characterization of `katoDs`. -/
theorem katoDs_def (s x y : ℝ) :
    katoDs s x y = s * |x - y| - logSinc (thetaFun s x - thetaFun s y) := by
  rw [katoDs]

/-- Symmetry of `katoDs`: $D_s(x, y) = D_s(y, x)$. -/
theorem katoDs_symm (s x y : ℝ) : katoDs s x y = katoDs s y x := by
  rw [katoDs_def, katoDs_def, abs_sub_comm, ← logSinc_neg (thetaFun s x - thetaFun s y), neg_sub]

/-- Vanishing of `katoDs` on the diagonal: $D_s(x, x) = 0$. -/
@[simp, grind =]
theorem katoDs_self (s x : ℝ) : katoDs s x x = 0 := by
  simp [katoDs_def]

/-- Joint continuity of `(x, y) ↦ katoDs s x y` on `ℝ × ℝ`. -/
theorem continuous_katoDs (s : ℝ) : Continuous (fun p : ℝ × ℝ ↦ katoDs s p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ katoDs s p.1 p.2) =
      fun p : ℝ × ℝ ↦ s * |p.1 - p.2| - logSinc (thetaFun s p.1 - thetaFun s p.2) :=
    funext fun p ↦ katoDs_def s p.1 p.2
  rw [hfun]
  refine (continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_snd))).sub ?_
  refine continuousOn_logSinc.comp_continuous ?_ (fun p ↦ sub_mem_Ioo_thetaFun s p.1 p.2)
  exact ((continuous_thetaFun s).comp continuous_fst).sub
    ((continuous_thetaFun s).comp continuous_snd)

/-- The integral kernel $B_s(x, y) = \vartheta_s'(x)\,\vartheta_s'(y)\,
F''(\vartheta_s(x) - \vartheta_s(y))$ of the operator $B_s$ on $L^2(\mathbb{R})$. -/
def opBsKernel (s x y : ℝ) : ℝ :=
  (s / (s ^ 2 + x ^ 2)) * (s / (s ^ 2 + y ^ 2)) *
    logSincSecondDeriv (thetaFun s x - thetaFun s y)

/-- Definitional characterization of `opBsKernel`. -/
theorem opBsKernel_def (s x y : ℝ) :
    opBsKernel s x y =
      (s / (s ^ 2 + x ^ 2)) * (s / (s ^ 2 + y ^ 2)) *
        logSincSecondDeriv (thetaFun s x - thetaFun s y) := by
  rw [opBsKernel]

/-- Symmetry of `opBsKernel`: $B_s(x, y) = B_s(y, x)$. -/
theorem opBsKernel_symm (s x y : ℝ) : opBsKernel s x y = opBsKernel s y x := by
  rw [opBsKernel_def, opBsKernel_def, mul_comm (s / (s ^ 2 + x ^ 2)) (s / (s ^ 2 + y ^ 2)),
    ← logSincSecondDeriv_neg (thetaFun s x - thetaFun s y), neg_sub]

/-- Nonnegativity of `opBsKernel` for `0 ≤ s`. -/
theorem opBsKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) : 0 ≤ opBsKernel s x y := by
  rw [opBsKernel_def]
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (logSincSecondDeriv_nonneg (sub_mem_Ioo_thetaFun s x y))

/-- Joint continuity of `(x, y) ↦ opBsKernel s x y` on `ℝ × ℝ`. -/
theorem continuous_opBsKernel (s : ℝ) : Continuous (fun p : ℝ × ℝ ↦ opBsKernel s p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ opBsKernel s p.1 p.2) = fun p : ℝ × ℝ ↦
      (s / (s ^ 2 + p.1 ^ 2)) * (s / (s ^ 2 + p.2 ^ 2)) *
        logSincSecondDeriv (thetaFun s p.1 - thetaFun s p.2) :=
    funext fun p ↦ opBsKernel_def s p.1 p.2
  rw [hfun]
  have hrat : Continuous (fun x : ℝ ↦ s / (s ^ 2 + x ^ 2)) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp only [zero_div]; exact continuous_const
    · refine continuous_const.div (continuous_const.add (continuous_pow 2)) fun x h0 ↦ ?_
      exact hs (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg s, sq_nonneg x]))
  have hlog : Continuous (fun p : ℝ × ℝ ↦
      logSincSecondDeriv (thetaFun s p.1 - thetaFun s p.2)) :=
    continuousOn_logSincSecondDeriv.comp_continuous
      (((continuous_thetaFun s).comp continuous_fst).sub
        ((continuous_thetaFun s).comp continuous_snd))
      (fun p ↦ sub_mem_Ioo_thetaFun s p.1 p.2)
  exact ((hrat.comp continuous_fst).mul (hrat.comp continuous_snd)).mul hlog

private theorem opBsKernel_eq_katoTKernel {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    opBsKernel s x y =
      s⁻¹ ^ 2 * Real.cos (thetaFun s x) * Real.cos (thetaFun s y) *
        katoTKernel (thetaFun s x) (thetaFun s y) := by
  have hrat : ∀ z : ℝ, s / (s ^ 2 + z ^ 2) = s⁻¹ * Real.cos (thetaFun s z) ^ 2 := fun z ↦ by
    rw [cos_thetaFun_eq hs z, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hs.ne']
  rw [opBsKernel_def, katoTKernel_def, hrat x, hrat y]; ring

/-- Square-integrability of `opBsKernel` on `ℝ × ℝ` for `0 < s`. -/
theorem memLp_opBsKernel {s : ℝ} (hs : 0 < s) :
    MemLp (fun p : ℝ × ℝ ↦ (opBsKernel s p.1 p.2 : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  obtain ⟨C, hC_nonneg, hC⟩ := exists_bound_katoTKernel
  let g : ℝ → ℂ := fun x ↦ ((Real.sqrt (s ^ 2 + x ^ 2))⁻¹ : ℝ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).inv₀ fun x ↦
        (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg x))).ne')
  have hg_sq : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) volume := by
    have h_eq : (fun x : ℝ ↦ ‖g x‖ ^ 2) = fun x : ℝ ↦ (x ^ 2 + s ^ 2)⁻¹ := funext fun x ↦ by
      dsimp [g]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by positivity), add_comm]
    exact h_eq ▸ TauCeti.integrable_inv_sq_add_sq hs.ne'
  have hg_memLp : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2 hg_sq
  refine ((hg_memLp.mul_prod hg_memLp).const_mul (C : ℂ)).mono
    (Complex.continuous_ofReal.comp (continuous_opBsKernel s)).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hC_nonneg, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    opBsKernel_eq_katoTKernel hs p.1 p.2, abs_of_nonneg (by
      have := cos_thetaFun_pos s p.1; have := cos_thetaFun_pos s p.2
      have := katoTKernel_nonneg_of_mem (thetaFun_mem_katoI s p.1) (thetaFun_mem_katoI s p.2)
      positivity)]
  have hT_le : katoTKernel (thetaFun s p.1) (thetaFun s p.2) ≤ C := (le_abs_self _).trans
    (hC (thetaFun s p.1) (thetaFun_mem_katoI s p.1) (thetaFun s p.2) (thetaFun_mem_katoI s p.2))
  have hcos1 : 0 ≤ Real.cos (thetaFun s p.1) := (cos_thetaFun_pos s p.1).le
  have hcos2 : 0 ≤ Real.cos (thetaFun s p.2) := (cos_thetaFun_pos s p.2).le
  calc s⁻¹ ^ 2 * Real.cos (thetaFun s p.1) * Real.cos (thetaFun s p.2) *
        katoTKernel (thetaFun s p.1) (thetaFun s p.2)
      ≤ s⁻¹ ^ 2 * Real.cos (thetaFun s p.1) * Real.cos (thetaFun s p.2) * C := by gcongr
    _ = C * ((s⁻¹ * Real.cos (thetaFun s p.1)) * (s⁻¹ * Real.cos (thetaFun s p.2))) := by ring
    _ = C * ((Real.sqrt (s ^ 2 + p.1 ^ 2))⁻¹ * (Real.sqrt (s ^ 2 + p.2 ^ 2))⁻¹) := by
        rw [cos_thetaFun_eq hs p.1, cos_thetaFun_eq hs p.2]; field_simp [hs.ne']

/-- The kernel `opBsKernel s` as an element of $L^2(\mathbb{R} \times \mathbb{R}; \mathbb{C})$. -/
def opBsKernelL2 (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (memLp_opBsKernel hs).toLp (fun p : ℝ × ℝ ↦ (opBsKernel s p.1 p.2 : ℂ))

/-- Definitional characterization of `opBsKernelL2`. -/
theorem opBsKernelL2_def (s : ℝ) (hs : 0 < s) :
    opBsKernelL2 s hs =
      (memLp_opBsKernel hs).toLp (fun p : ℝ × ℝ ↦ (opBsKernel s p.1 p.2 : ℂ)) := by
  rw [opBsKernelL2]

/-- Almost-everywhere agreement of `opBsKernelL2 s hs` with `(opBsKernel s p.1 p.2 : ℂ)`. -/
theorem coeFn_opBsKernelL2 (s : ℝ) (hs : 0 < s) :
    (opBsKernelL2 s hs : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      fun p ↦ (opBsKernel s p.1 p.2 : ℂ) := by
  rw [opBsKernelL2_def]; exact (memLp_opBsKernel hs).coeFn_toLp

/-- The Hilbert--Schmidt integral operator $B_s$ on $L^2(\mathbb{R})$ with kernel
`opBsKernel s`. -/
def opBs (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.hilbertSchmidtIntegralCLM (opBsKernelL2 s hs)

/-- Definitional characterization of `opBs`. -/
theorem opBs_def (s : ℝ) (hs : 0 < s) :
    opBs s hs = MeasureTheory.hilbertSchmidtIntegralCLM (opBsKernelL2 s hs) := by
  rw [opBs]

/-- Almost-everywhere integral action of `opBs s hs`. -/
theorem coeFn_opBs (s : ℝ) (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (opBs s hs u : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, (opBsKernel s x y : ℂ) * u y := by
  rw [opBs_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (opBsKernelL2 s hs) u,
    Measure.ae_ae_of_ae_prod (coeFn_opBsKernelL2 s hs)] with x hx hK
  rw [hx]
  exact integral_congr_ae (hK.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Inner-product pairing formula $\langle u, B_s v \rangle_{L^2(\mathbb{R})}$. -/
theorem inner_opBs_right (s : ℝ) (hs : 0 < s) (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪u, opBs s hs v⟫_ℂ =
      ∫ p : ℝ × ℝ, starRingEnd ℂ (u p.1) * (opBsKernel s p.1 p.2 : ℂ) * v p.2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [opBs_def, MeasureTheory.inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_opBsKernelL2 s hs] with p hp; rw [hp]

/-- Self-adjointness of `opBs s hs` on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_opBs (s : ℝ) (hs : 0 < s) : IsSelfAdjoint (opBs s hs) := by
  rw [opBs_def]
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_
  refine MeasureTheory.adjointKernelL2_eq_iff.2 ?_
  have hswap :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp (coeFn_opBsKernelL2 s hs)
  filter_upwards [hswap, coeFn_opBsKernelL2 s hs] with q h1 h2
  have h1' : opBsKernelL2 s hs q.swap = (opBsKernel s q.2 q.1 : ℂ) := h1
  rw [h1', h2, Complex.conj_ofReal, opBsKernel_symm]

/-- The operator $A_s = 2 s I - B_s$ on $L^2(\mathbb{R})$. -/
def opAs (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ - opBs s hs

/-- Definitional characterization of `opAs`. -/
theorem opAs_def (s : ℝ) (hs : 0 < s) :
    opAs s hs = ((2 * s : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ - opBs s hs := by
  rw [opAs]

/-- Self-adjointness of `opAs s hs` on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_opAs (s : ℝ) (hs : 0 < s) : IsSelfAdjoint (opAs s hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', opAs_def, map_sub, map_smulₛₗ,
    ContinuousLinearMap.adjoint_id, Complex.conj_ofReal,
    ContinuousLinearMap.isSelfAdjoint_iff'.1 (isSelfAdjoint_opBs s hs)]

/-- The step function `katoHx x` is real-valued almost everywhere. -/
theorem ae_im_eq_zero_katoHx (x : ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), (katoHx x t).im = 0 := by
  filter_upwards [coeFn_katoHx x] with t ht
  rw [ht, katoHxFun_def]; split_ifs <;> simp

/-- `opAs s hs` preserves real-valuedness almost everywhere. -/
theorem ae_im_eq_zero_opAs {s : ℝ} (hs : 0 < s) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : ∀ᵐ t ∂(volume : Measure ℝ), (u t).im = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), (opAs s hs u t).im = 0 := by
  have hint := MeasureTheory.ae_integrable_kernel_mul (opBsKernelL2 s hs) u
  filter_upwards [Lp.coeFn_sub (((2 * s : ℝ) : ℂ) • u) (opBs s hs u),
    Lp.coeFn_smul ((2 * s : ℝ) : ℂ) u, coeFn_opBs s hs u,
    Measure.ae_ae_of_ae_prod (coeFn_opBsKernelL2 s hs), hint, hu] with x hsub hsmul hB hK hintx hux
  have happly : opAs s hs u = ((2 * s : ℝ) : ℂ) • u - opBs s hs u := by rw [opAs_def]; rfl
  rw [happly, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hB, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hux, mul_zero,
    zero_sub, neg_eq_zero]
  have hint_real : Integrable (fun y ↦ (opBsKernel s x y : ℂ) * u y) volume :=
    hintx.congr (hK.mono fun y hy ↦ by dsimp only; rw [hy])
  have him := (Complex.imCLM.integral_comp_comm hint_real).symm
  change (∫ y : ℝ, (opBsKernel s x y : ℂ) * u y).im =
    ∫ y : ℝ, ((opBsKernel s x y : ℂ) * u y).im at him
  rw [him]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu] with y huy; simp [Complex.mul_im, huy]

/-- Reality of the pairing $\langle h_x, A_s h_y \rangle_{\mathbb{C}}$. -/
theorem inner_katoHx_opAs_im_eq_zero {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (⟪katoHx x, opAs s hs (katoHx y)⟫_ℂ).im = 0 := by
  have him := (Complex.imCLM.integral_comp_comm
    (L2.integrable_inner (katoHx x) (opAs s hs (katoHx y)))).symm
  change (∫ t : ℝ, ⟪katoHx x t, opAs s hs (katoHx y) t⟫_ℂ).im =
    ∫ t : ℝ, (⟪katoHx x t, opAs s hs (katoHx y) t⟫_ℂ).im at him
  rw [L2.inner_def, him]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_im_eq_zero_katoHx x,
    ae_im_eq_zero_opAs hs (ae_im_eq_zero_katoHx y)] with t hxt hyt
  rw [RCLike.inner_apply, Complex.mul_im]; simp [hxt, hyt]

private theorem intervalIntegral_opBsKernel_inner {s : ℝ} (hs : 0 < s) (x y t : ℝ) :
    ∫ r in x..y, opBsKernel s r t =
      (s / (s ^ 2 + t ^ 2)) *
        (logSincDeriv (thetaFun s y - thetaFun s t) -
          logSincDeriv (thetaFun s x - thetaFun s t)) := by
  have hderiv : ∀ r ∈ Set.uIcc x y,
      HasDerivAt (fun r : ℝ ↦ logSincDeriv (thetaFun s r - thetaFun s t))
        ((s / (s ^ 2 + r ^ 2)) * logSincSecondDeriv (thetaFun s r - thetaFun s t)) r := by
    intro r _
    have hd1 : HasDerivAt (fun r : ℝ ↦ thetaFun s r - thetaFun s t) (s / (s ^ 2 + r ^ 2)) r := by
      simpa using (hasDerivAt_thetaFun hs.ne' r).sub_const (thetaFun s t)
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_logSincDeriv (sub_mem_Ioo_thetaFun s r t)).comp r hd1
  have hcont_inner : Continuous (fun r : ℝ ↦
      (s / (s ^ 2 + r ^ 2)) * logSincSecondDeriv (thetaFun s r - thetaFun s t)) :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) fun r ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg r)).ne').mul
      (continuousOn_logSincSecondDeriv.comp_continuous
        ((continuous_thetaFun s).sub continuous_const) (fun r ↦ sub_mem_Ioo_thetaFun s r t))
  rw [show (fun r : ℝ ↦ opBsKernel s r t) = fun r : ℝ ↦
      (s / (s ^ 2 + t ^ 2)) *
        ((s / (s ^ 2 + r ^ 2)) * logSincSecondDeriv (thetaFun s r - thetaFun s t)) from
      funext fun r ↦ by rw [opBsKernel_def]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_inner.intervalIntegrable x y)]

private theorem intervalIntegral_opBsKernel_double {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    ∫ t in x..y, ∫ r in x..y, opBsKernel s r t =
      2 * logSinc (thetaFun s x - thetaFun s y) := by
  rw [show (fun t : ℝ ↦ ∫ r in x..y, opBsKernel s r t) = fun t : ℝ ↦
      (s / (s ^ 2 + t ^ 2)) *
        (logSincDeriv (thetaFun s y - thetaFun s t) -
          logSincDeriv (thetaFun s x - thetaFun s t)) from
      funext (intervalIntegral_opBsKernel_inner hs x y)]
  have hcont : Continuous (fun t : ℝ ↦
      (s / (s ^ 2 + t ^ 2)) *
        (logSincDeriv (thetaFun s y - thetaFun s t) -
          logSincDeriv (thetaFun s x - thetaFun s t))) := by
    have h2 : ∀ a : ℝ, Continuous (fun t : ℝ ↦ logSincDeriv (thetaFun s a - thetaFun s t)) :=
      fun a ↦ continuousOn_logSincDeriv.comp_continuous
        (continuous_const.sub (continuous_thetaFun s)) (fun t ↦ sub_mem_Ioo_thetaFun s a t)
    exact (continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg t)).ne').mul ((h2 y).sub (h2 x))
  have hderiv : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun t : ℝ ↦
          -logSinc (thetaFun s y - thetaFun s t) + logSinc (thetaFun s x - thetaFun s t))
        ((s / (s ^ 2 + t ^ 2)) *
          (logSincDeriv (thetaFun s y - thetaFun s t) -
            logSincDeriv (thetaFun s x - thetaFun s t))) t := by
    intro t _
    have hd_sub : ∀ a : ℝ,
        HasDerivAt (fun t : ℝ ↦ thetaFun s a - thetaFun s t) (-(s / (s ^ 2 + t ^ 2))) t :=
      fun a ↦ by simpa using (hasDerivAt_thetaFun hs.ne' t).const_sub (thetaFun s a)
    have hdy : HasDerivAt (fun t : ℝ ↦ logSinc (thetaFun s y - thetaFun s t))
        (logSincDeriv (thetaFun s y - thetaFun s t) * -(s / (s ^ 2 + t ^ 2))) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_logSinc (sub_mem_Ioo_thetaFun s y t)).comp t (hd_sub y)
    have hdx : HasDerivAt (fun t : ℝ ↦ logSinc (thetaFun s x - thetaFun s t))
        (logSincDeriv (thetaFun s x - thetaFun s t) * -(s / (s ^ 2 + t ^ 2))) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_logSinc (sub_mem_Ioo_thetaFun s x t)).comp t (hd_sub x)
    exact (hdy.neg.add hdx).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable x y)]
  simp only [sub_self, logSinc_zero, neg_zero, zero_add]
  rw [show thetaFun s y - thetaFun s x = -(thetaFun s x - thetaFun s y) by ring, logSinc_neg]; ring

/-- **Lemma `lem:drep`**: quadratic representation of $D_s(x, y)$ via $A_s = 2sI - B_s$ and the
step functions $h_x$, $h_y$:
$$D_s(x, y) = \frac{1}{2}\langle h_x - h_y, A_s(h_x - h_y)\rangle.$$ -/
theorem katoDs_eq_half_inner_opAs {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    (katoDs s x y : ℂ) =
      (1 / 2 : ℂ) * ⟪katoHx x - katoHx y, opAs s hs (katoHx x - katoHx y)⟫_ℂ := by
  wlog hxy : x ≤ y
  · rw [katoDs_symm, this hs y x (le_of_not_ge hxy),
      show katoHx y - katoHx x = -(katoHx x - katoHx y) from (neg_sub _ _).symm,
      map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hflip : ⟪katoHx x - katoHx y, opAs s hs (katoHx x - katoHx y)⟫_ℂ =
      ⟪katoHx y - katoHx x, opAs s hs (katoHx y - katoHx x)⟫_ℂ := by
    rw [show katoHx x - katoHx y = -(katoHx y - katoHx x) from (neg_sub _ _).symm,
      map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [hflip]
  set w : Lp ℂ 2 (volume : Measure ℝ) := katoHx y - katoHx x
  have h_expand : ⟪w, opAs s hs w⟫_ℂ = ((2 * s : ℝ) : ℂ) * ⟪w, w⟫_ℂ - ⟪w, opBs s hs w⟫_ℂ := by
    rw [show opAs s hs w = ((2 * s : ℝ) : ℂ) • w - opBs s hs w by rw [opAs_def]; rfl,
      inner_sub_right, inner_smul_right]
  have h_self : ⟪w, w⟫_ℂ = ((y - x : ℝ) : ℂ) := by
    have hnorm : ‖w‖ ^ 2 = y - x := by
      rw [show w = -(katoHx x - katoHx y) from (neg_sub _ _).symm, norm_neg,
        norm_sq_katoHx_sub, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
    simp [← Complex.ofReal_pow, hnorm, inner_self_eq_norm_sq_to_K]
  have h_opBs : ⟪w, opBs s hs w⟫_ℂ =
      ((2 * logSinc (thetaFun s x - thetaFun s y) : ℝ) : ℂ) := by
    rw [inner_opBs_right]
    have hae_prod : (fun p : ℝ × ℝ ↦
          starRingEnd ℂ (w p.1) * (opBsKernel s p.1 p.2 : ℂ) * w p.2) =ᵐ[volume.prod volume]
        fun p : ℝ × ℝ ↦
          (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) p.1 * (opBsKernel s p.1 p.2 : ℂ) *
            (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (katoHx_sub_eq_indicator hxy),
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (katoHx_sub_eq_indicator hxy)]
        with p hp1 hp2
      dsimp only [Function.comp_def] at hp1 hp2
      rw [hp1, hp2]
      by_cases hp : p.1 ∈ Set.Ioo x y <;> simp [hp]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
          (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) p.1 * (opBsKernel s p.1 p.2 : ℂ) *
            (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) p.2) (volume.prod volume) := by
      refine (MeasureTheory.integrable_conj_mul_kernel_mul (opBsKernelL2 s hs) w w).congr ?_
      filter_upwards [coeFn_opBsKernelL2 s hs, hae_prod] with p hpK hpp; rw [← hpp, hpK]
    rw [integral_congr_ae hae_prod, integral_prod_symm _ hint_prod]
    have h_inner_eq : (fun t : ℝ ↦ ∫ r : ℝ,
          (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) r * (opBsKernel s r t : ℂ) *
            (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) t) =
        (Set.Ioo x y).indicator fun t : ℝ ↦
          ((∫ r in x..y, opBsKernel s r t : ℝ) : ℂ) := by
      ext t
      by_cases ht : t ∈ Set.Ioo x y
      · simp only [Set.indicator_of_mem ht, mul_one]
        have h_r : (fun r : ℝ ↦
              (Set.Ioo x y).indicator (fun _ ↦ (1 : ℂ)) r * (opBsKernel s r t : ℂ)) =
            (Set.Ioo x y).indicator fun r : ℝ ↦ (opBsKernel s r t : ℂ) :=
          funext fun r ↦ by by_cases hr : r ∈ Set.Ioo x y <;> simp [hr]
        rw [h_r, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          integral_complex_ofReal, ← intervalIntegral.integral_of_le hxy]
      · simp [ht]
    rw [h_inner_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      integral_complex_ofReal, ← intervalIntegral.integral_of_le hxy,
      intervalIntegral_opBsKernel_double hs x y]
  rw [h_expand, h_self, h_opBs, katoDs_def, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
  push_cast; ring

/-- Real-part form of `katoDs_eq_half_inner_opAs`:
$D_s(x, y) = \frac{1}{2}\mathrm{Re}\,\langle h_x - h_y, A_s(h_x - h_y)\rangle$. -/
theorem katoDs_eq_half_re_inner_opAs {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    katoDs s x y =
      (1 / 2 : ℝ) * (⟪katoHx x - katoHx y, opAs s hs (katoHx x - katoHx y)⟫_ℂ).re := by
  simpa using congrArg Complex.re (katoDs_eq_half_inner_opAs hs x y)

end DsAndOpBs

/-! ### 2. The integral kernel $C_s(x, y)$ and its $L^2(\mathbb{R}^2)$ membership -/

section CsKernel

/-- The integral kernel
$$C_s(x, y) = \frac{1}{2}\,\frac{s}{\sqrt{s^2 + x^2}\sqrt{s^2 + y^2}}\,e^{-D_s(x, y)}.$$ -/
def csKernel (s x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (s / (Real.sqrt (s ^ 2 + x ^ 2) * Real.sqrt (s ^ 2 + y ^ 2))) *
    Real.exp (-katoDs s x y)

/-- Definitional characterization of `csKernel`. -/
theorem csKernel_def (s x y : ℝ) :
    csKernel s x y =
      (1 / 2 : ℝ) * (s / (Real.sqrt (s ^ 2 + x ^ 2) * Real.sqrt (s ^ 2 + y ^ 2))) *
        Real.exp (-katoDs s x y) := by
  rw [csKernel]

/-- Symmetry of `csKernel`: $C_s(x, y) = C_s(y, x)$. -/
theorem csKernel_symm (s x y : ℝ) : csKernel s x y = csKernel s y x := by
  rw [csKernel_def, csKernel_def, mul_comm (Real.sqrt (s ^ 2 + x ^ 2)), katoDs_symm]

/-- Nonnegativity of `csKernel` for `0 ≤ s`. -/
theorem csKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) : 0 ≤ csKernel s x y := by
  rw [csKernel_def]; positivity

/-- Strict positivity of `csKernel` for `0 < s`. -/
theorem csKernel_pos {s : ℝ} (hs : 0 < s) (x y : ℝ) : 0 < csKernel s x y := by
  rw [csKernel_def]; positivity

/-- Joint continuity of `(x, y) ↦ csKernel s x y` for `0 < s`. -/
theorem continuous_csKernel {s : ℝ} (hs : 0 < s) :
    Continuous (fun p : ℝ × ℝ ↦ csKernel s p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ csKernel s p.1 p.2) = fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (s / (Real.sqrt (s ^ 2 + p.1 ^ 2) * Real.sqrt (s ^ 2 + p.2 ^ 2))) *
        Real.exp (-katoDs s p.1 p.2) :=
    funext fun p ↦ csKernel_def s p.1 p.2
  rw [hfun]
  have hsqrt : Continuous (fun x : ℝ ↦ Real.sqrt (s ^ 2 + x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
  refine (continuous_const.mul (continuous_const.div
    ((hsqrt.comp continuous_fst).mul (hsqrt.comp continuous_snd)) fun p ↦
      mul_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
        (Real.sqrt_pos.2 (by positivity)).ne')).mul
    (Real.continuous_exp.comp (continuous_katoDs s).neg)

/-- Diagonal formula $C_s(x, x) = \frac{s}{2(s^2 + x^2)}$. -/
theorem csKernel_self (s x : ℝ) : csKernel s x x = s / (2 * (s ^ 2 + x ^ 2)) := by
  rw [csKernel_def, katoDs_self, neg_zero, Real.exp_zero, mul_one,
    Real.mul_self_sqrt (by positivity), one_div, inv_mul_eq_div, div_div, mul_comm _ 2]

/-- Divided-difference identity for `csKernel` off the diagonal (`0 < s`, `x ≠ y`):
$$C_s(x, y) = \frac{1}{2} e^{-s|x - y|} \frac{\vartheta_s(x) - \vartheta_s(y)}{x - y}.$$ -/
theorem csKernel_eq_divided_diff {s : ℝ} (hs : 0 < s) {x y : ℝ} (hxy : x ≠ y) :
    csKernel s x y =
      (1 / 2 : ℝ) * Real.exp (-s * |x - y|) * ((thetaFun s x - thetaFun s y) / (x - y)) := by
  set θ : ℝ := thetaFun s x
  set φ : ℝ := thetaFun s y
  have hθφ_ne : θ - φ ≠ 0 := by
    intro h0
    have heq : Real.arctan (x / s) = Real.arctan (y / s) := by
      rw [← thetaFun_def, ← thetaFun_def]; exact sub_eq_zero.1 h0
    exact hxy (mul_right_cancel₀ (inv_ne_zero hs.ne')
      (by simpa [div_eq_mul_inv] using Real.arctan_injective heq))
  have hsinc_pos : 0 < Real.sinc (θ - φ) := sinc_pos_of_mem_Ioo (sub_mem_Ioo_thetaFun s x y)
  have hsin_ne : Real.sin (θ - φ) ≠ 0 := by
    rw [Real.sinc_of_ne_zero hθφ_ne] at hsinc_pos
    intro h0; simp [h0] at hsinc_pos
  have hexp_D : Real.exp (-katoDs s x y) =
      Real.exp (-s * |x - y|) * ((θ - φ) / Real.sin (θ - φ)) := by
    rw [katoDs_def, show -(s * |x - y| - logSinc (θ - φ)) = -s * |x - y| + logSinc (θ - φ) by
      ring, Real.exp_add, logSinc_def, Real.exp_neg, Real.exp_log hsinc_pos,
      Real.sinc_of_ne_zero hθφ_ne, inv_div]
  have hcosθ_pos : 0 < Real.cos θ := cos_thetaFun_pos s x
  have hcosφ_pos : 0 < Real.cos φ := cos_thetaFun_pos s y
  have hxy_eq : x - y = s * Real.sin (θ - φ) / (Real.cos θ * Real.cos φ) := by
    have hx_tan : x = s * Real.tan θ := by
      dsimp [θ]; rw [thetaFun_def, Real.tan_arctan]; field_simp [hs.ne']
    have hy_tan : y = s * Real.tan φ := by
      dsimp [φ]; rw [thetaFun_def, Real.tan_arctan]; field_simp [hs.ne']
    rw [hx_tan, hy_tan, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hcosθ_pos.ne', hcosφ_pos.ne']
  have hpre : s / (Real.sqrt (s ^ 2 + x ^ 2) * Real.sqrt (s ^ 2 + y ^ 2)) =
      s⁻¹ * Real.cos θ * Real.cos φ := by
    rw [cos_thetaFun_eq hs x, cos_thetaFun_eq hs y]; field_simp [hs.ne']
  rw [csKernel_def, hpre, hexp_D, hxy_eq]
  field_simp [hs.ne', hcosθ_pos.ne', hcosφ_pos.ne', hsin_ne]

private theorem thetaFun_slope_le_of_region_one {s : ℝ} (hs : 0 < s) {x y : ℝ} (hxy : x ≠ y)
    (hreg : |y - x| ≤ |x| / 2) :
    0 ≤ (thetaFun s x - thetaFun s y) / (x - y) ∧
      (thetaFun s x - thetaFun s y) / (x - y) ≤ 4 * s / (s ^ 2 + x ^ 2) := by
  have hmvt : ∃ z : ℝ, (x < z ∧ z < y ∨ y < z ∧ z < x) ∧
      (thetaFun s x - thetaFun s y) / (x - y) = s / (s ^ 2 + z ^ 2) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (thetaFun s)
        (fun z ↦ s / (s ^ 2 + z ^ 2)) hlt (continuous_thetaFun s).continuousOn
        (fun z _ ↦ hasDerivAt_thetaFun hs.ne' z)
      refine ⟨z, Or.inl hz, ?_⟩
      rw [show x - y = -(y - x) by ring,
        show thetaFun s x - thetaFun s y = -(thetaFun s y - thetaFun s x) by ring,
        neg_div_neg_eq, ← hslope]
    · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (thetaFun s)
        (fun z ↦ s / (s ^ 2 + z ^ 2)) hgt (continuous_thetaFun s).continuousOn
        (fun z _ ↦ hasDerivAt_thetaFun hs.ne' z)
      exact ⟨z, Or.inr hz, hslope.symm⟩
  obtain ⟨z, hz, hslope⟩ := hmvt
  rw [hslope]
  refine ⟨by positivity, ?_⟩
  have hzx : |z - x| ≤ |x| / 2 := by
    rcases hz with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
    · rw [abs_of_pos (sub_pos.2 hxz)]
      have : y - x = |y - x| := (abs_of_pos (sub_pos.2 (hxz.trans hzy))).symm
      linarith
    · rw [abs_of_neg (sub_neg.2 hzx), neg_sub]
      have : x - y = |y - x| := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hyz.trans hzx))]
      linarith
  have hz_abs : |x| / 2 ≤ |z| := by
    have htri : |x| - |z| ≤ |z - x| := by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub x z
    linarith
  have hden_le : (s ^ 2 + x ^ 2) / 4 ≤ s ^ 2 + z ^ 2 := by
    have hz2 : x ^ 2 / 4 ≤ z ^ 2 := by
      rw [← sq_abs x, ← sq_abs z]; nlinarith [abs_nonneg x, abs_nonneg z, hz_abs]
    linarith [sq_nonneg s]
  calc s / (s ^ 2 + z ^ 2) ≤ s / ((s ^ 2 + x ^ 2) / 4) :=
        div_le_div_of_nonneg_left hs.le (by positivity) hden_le
    _ = 4 * s / (s ^ 2 + x ^ 2) := by field_simp [show s ^ 2 + x ^ 2 ≠ 0 by positivity]

private theorem abs_csKernel_le_region_one {s : ℝ} (hs : 0 < s) {x y : ℝ}
    (hreg : |y - x| ≤ |x| / 2) :
    |csKernel s x y| ≤ (2 * s / (s ^ 2 + x ^ 2)) * Real.exp (-(s / 2) * |x - y|) := by
  rw [abs_of_nonneg (csKernel_nonneg hs.le x y)]
  have hexp_le : Real.exp (-s * |x - y|) ≤ Real.exp (-(s / 2) * |x - y|) :=
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg (x - y), hs])
  rcases eq_or_ne x y with rfl | hxy
  · rw [csKernel_self, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    have h1 : s / (2 * (s ^ 2 + x ^ 2)) = (1 / 2 : ℝ) * (s / (s ^ 2 + x ^ 2)) := by
      field_simp [show s ^ 2 + x ^ 2 ≠ 0 by positivity]
    have h2 : 2 * s / (s ^ 2 + x ^ 2) = 2 * (s / (s ^ 2 + x ^ 2)) := by ring
    rw [h1, h2]
    linarith [show 0 ≤ s / (s ^ 2 + x ^ 2) by positivity]
  · obtain ⟨hdiv_nn, hdiv_le⟩ := thetaFun_slope_le_of_region_one hs hxy hreg
    rw [csKernel_eq_divided_diff hs hxy]
    calc (1 / 2 : ℝ) * Real.exp (-s * |x - y|) * ((thetaFun s x - thetaFun s y) / (x - y))
        ≤ (1 / 2 : ℝ) * Real.exp (-(s / 2) * |x - y|) * (4 * s / (s ^ 2 + x ^ 2)) := by gcongr
      _ = (2 * s / (s ^ 2 + x ^ 2)) * Real.exp (-(s / 2) * |x - y|) := by ring

private theorem abs_csKernel_le_region_two {s : ℝ} (hs : 0 < s) {x y : ℝ}
    (hreg : |x| / 2 < |y - x|) :
    |csKernel s x y| ≤
      (1 / (2 * s)) * Real.exp (-(s / 4) * |x|) * Real.exp (-(s / 2) * |x - y|) := by
  have hxy : x ≠ y := by intro h0; subst h0; simp at hreg; linarith [abs_nonneg x]
  rw [abs_of_nonneg (csKernel_nonneg hs.le x y), csKernel_eq_divided_diff hs hxy]
  have hmvt : (thetaFun s x - thetaFun s y) / (x - y) ≤ 1 / s := by
    have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    calc (thetaFun s x - thetaFun s y) / (x - y)
        ≤ |thetaFun s x - thetaFun s y| / |x - y| := by rw [← abs_div]; exact le_abs_self _
      _ ≤ (|x - y| / s) / |x - y| := by gcongr; exact abs_thetaFun_sub_le hs x y
      _ = 1 / s := by field_simp [hpos.ne', hs.ne']
  have hexp_split : Real.exp (-s * |x - y|) =
      Real.exp (-(s / 2) * |x - y|) * Real.exp (-(s / 2) * |x - y|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_x : Real.exp (-(s / 2) * |x - y|) ≤ Real.exp (-(s / 4) * |x|) := by
    rw [Real.exp_le_exp, abs_sub_comm x y]; nlinarith [hreg.le, hs]
  have hdiv_nn : 0 ≤ (thetaFun s x - thetaFun s y) / (x - y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact div_nonneg_of_nonpos
        (sub_nonpos.2 (Real.arctan_mono (div_le_div_of_nonneg_right h.le hs.le)))
        (sub_nonpos.2 h.le)
    · exact div_nonneg
        (sub_nonneg.2 (Real.arctan_mono (div_le_div_of_nonneg_right h.le hs.le)))
        (sub_nonneg.2 h.le)
  calc (1 / 2 : ℝ) * Real.exp (-s * |x - y|) * ((thetaFun s x - thetaFun s y) / (x - y))
      = (1 / 2 : ℝ) * (Real.exp (-(s / 2) * |x - y|) * Real.exp (-(s / 2) * |x - y|)) *
          ((thetaFun s x - thetaFun s y) / (x - y)) := by rw [hexp_split]
    _ ≤ (1 / 2 : ℝ) * (Real.exp (-(s / 4) * |x|) * Real.exp (-(s / 2) * |x - y|)) *
          (1 / s) := by gcongr
    _ = (1 / (2 * s)) * Real.exp (-(s / 4) * |x|) * Real.exp (-(s / 2) * |x - y|) := by ring

/-- Square-integrability of `csKernel` on `ℝ × ℝ` for `0 < s`. -/
theorem memLp_csKernel {s : ℝ} (hs : 0 < s) :
    MemLp (fun p : ℝ × ℝ ↦ (csKernel s p.1 p.2 : ℂ)) 2
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (csKernel s p.1 p.2 : ℂ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (Complex.continuous_ofReal.comp (continuous_csKernel hs)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  let F : ℝ → ℝ := fun x ↦
    (2 * s / (s ^ 2 + x ^ 2)) ^ 2 + ((1 / (2 * s)) * Real.exp (-(s / 4) * |x|)) ^ 2
  let G : ℝ → ℝ := fun u ↦ Real.exp (-(s * |u|))
  have hF1_cont : Continuous (fun x : ℝ ↦ (2 * s / (s ^ 2 + x ^ 2)) ^ 2) :=
    (continuous_const.div (continuous_const.add (continuous_pow 2))
      fun x ↦ (by positivity : 0 < s ^ 2 + x ^ 2).ne').pow 2
  have hF1 : Integrable (fun x : ℝ ↦ (2 * s / (s ^ 2 + x ^ 2)) ^ 2) volume := by
    refine ((TauCeti.integrable_inv_sq_add_sq hs.ne').const_mul 4).mono'
      hF1_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      show (2 * s / (s ^ 2 + x ^ 2)) ^ 2 = (4 * s ^ 2 / (s ^ 2 + x ^ 2)) * (x ^ 2 + s ^ 2)⁻¹ by
        ring_nf]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg x])) (by positivity)
  have hF2 : Integrable (fun x : ℝ ↦ ((1 / (2 * s)) * Real.exp (-(s / 4) * |x|)) ^ 2) volume := by
    rw [show (fun x : ℝ ↦ ((1 / (2 * s)) * Real.exp (-(s / 4) * |x|)) ^ 2) =
        fun x : ℝ ↦ (1 / (4 * s ^ 2)) * Real.exp (-((s / 2) * |x|)) from
      funext fun x ↦ by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf]
    exact (TauCeti.integrable_exp_neg_mul_abs (by positivity)).const_mul _
  have hF : Integrable F volume := hF1.add hF2
  have hG : Integrable G volume := TauCeti.integrable_exp_neg_mul_abs hs
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2))
      (volume.prod volume) :=
    ((hF1_cont.add ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs))).pow 2)).comp continuous_fst |>.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2)) (volume.prod volume) := by
    rw [integrable_prod_iff hprod_meas]
    refine ⟨.of_forall fun x ↦ (hG.comp_sub_left x).const_mul (F x), ?_⟩
    have hnorm_eq : (fun x : ℝ ↦ ∫ y : ℝ, ‖F x * G (x - y)‖) =
        fun x : ℝ ↦ F x * ∫ u : ℝ, G u := funext fun x ↦ by
      have hnn : ∀ y : ℝ, ‖F x * G (x - y)‖ = F x * G (x - y) := fun y ↦
        Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      simp_rw [hnn, integral_const_mul, integral_sub_left_eq_self G volume x]
    exact hnorm_eq ▸ hF.mul_const _
  refine hprod_int.mono' (hmeas.norm.pow 2) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show G (p.1 - p.2) = Real.exp (-(s / 2) * |p.1 - p.2|) ^ 2 by
      dsimp [G]; rw [← Real.exp_nat_mul]; congr 1; ring]
  rcases le_or_gt (|p.2 - p.1|) (|p.1| / 2) with hreg | hreg
  · have hsq : csKernel s p.1 p.2 ^ 2 ≤
        (2 * s / (s ^ 2 + p.1 ^ 2)) ^ 2 * Real.exp (-(s / 2) * |p.1 - p.2|) ^ 2 := by
      rw [← sq_abs (csKernel s p.1 p.2), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_csKernel_le_region_one hs hreg) 2
    exact hsq.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  · have hsq : csKernel s p.1 p.2 ^ 2 ≤
        ((1 / (2 * s)) * Real.exp (-(s / 4) * |p.1|)) ^ 2 *
          Real.exp (-(s / 2) * |p.1 - p.2|) ^ 2 := by
      rw [← sq_abs (csKernel s p.1 p.2), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_csKernel_le_region_two hs hreg) 2
    exact hsq.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

/-- The kernel `csKernel s` as an element of $L^2(\mathbb{R} \times \mathbb{R}; \mathbb{C})$. -/
def csKernelL2 (s : ℝ) (hs : 0 < s) :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  (memLp_csKernel hs).toLp (fun p : ℝ × ℝ ↦ (csKernel s p.1 p.2 : ℂ))

/-- Definitional characterization of `csKernelL2`. -/
theorem csKernelL2_def (s : ℝ) (hs : 0 < s) :
    csKernelL2 s hs =
      (memLp_csKernel hs).toLp (fun p : ℝ × ℝ ↦ (csKernel s p.1 p.2 : ℂ)) := by
  rw [csKernelL2]

/-- Almost-everywhere agreement of `csKernelL2 s hs` with `(csKernel s p.1 p.2 : ℂ)`. -/
theorem coeFn_csKernelL2 (s : ℝ) (hs : 0 < s) :
    (csKernelL2 s hs : ℝ × ℝ → ℂ) =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)]
      fun p ↦ (csKernel s p.1 p.2 : ℂ) := by
  rw [csKernelL2_def]; exact (memLp_csKernel hs).coeFn_toLp

end CsKernel

/-! ### 3. Exponential sine integral, unitary translation, and Lemma `lem:intkernel` -/

section LaplaceSineAndTranslation

private theorem abs_sin_div_le (t ξ : ℝ) (ht : 0 < t) : |Real.sin (t * ξ) / t| ≤ |ξ| := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  calc |Real.sin (t * ξ)| ≤ |t * ξ| := Real.abs_sin_le_abs
    _ = |ξ| * t := by rw [abs_mul, abs_of_pos ht, mul_comm]

private theorem ofReal_sin_mul_eq (t ξ : ℝ) :
    (Real.sin (t * ξ) : ℂ) =
      (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) -
        Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))) / (2 * Complex.I) := by
  have h1 : Complex.exp (-((t : ℂ) * (ξ : ℂ)) * Complex.I) =
      Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by congr 1; ring
  have h2 : Complex.exp ((t : ℂ) * (ξ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) := by congr 1; ring
  rw [Complex.ofReal_sin, Complex.ofReal_mul, Complex.sin, h1, h2,
    div_eq_div_iff (two_ne_zero' ℂ) (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero)]
  rw [show (Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) -
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) * Complex.I * (2 * Complex.I) =
      2 * Complex.I ^ 2 * (Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) -
        Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ))) by ring, Complex.I_sq]
  ring

/-- Laplace-sine representation of the arctangent (`0 < s`):
$$\int_0^\infty e^{-s t} \frac{\sin(t \xi)}{t}\,dt = \arctan(\xi / s).$$ -/
theorem integral_Ioi_exp_neg_mul_sin_div_t {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (Real.sin (t * ξ) / t) = Real.arctan (ξ / s) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun η t ↦ Real.exp (-s * t) * (Real.sin (t * η) / t)
  let F' : ℝ → ℝ → ℝ := fun η t ↦ Real.exp (-s * t) * Real.cos (t * η)
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) μ₀ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hF_meas : ∀ η : ℝ, AEStronglyMeasurable (F η) μ₀ := fun η ↦
    ContinuousOn.aestronglyMeasurable
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn.div
          continuousOn_id fun _ hy ↦ (Set.mem_Ioi.1 hy).ne')) measurableSet_Ioi
  have hF_int : ∀ η : ℝ, Integrable (F η) μ₀ := fun η ↦ by
    refine (hexp_int.const_mul |η|).mono' (hF_meas η) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s * t) * |Real.sin (t * η) / t|
        ≤ Real.exp (-s * t) * |η| :=
          mul_le_mul_of_nonneg_left (abs_sin_div_le t η ht) (Real.exp_pos _).le
      _ = |η| * Real.exp (-s * t) := mul_comm _ _
  have h_diff_all : ∀ η₀ : ℝ,
      HasDerivAt (fun η : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F η t)
        (∫ t in Set.Ioi (0 : ℝ), F' η₀ t) η₀ := fun η₀ ↦ by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₀)
      (F := F) (F' := F') (bound := fun t ↦ Real.exp (-s * t)) (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) (hF_int η₀)
      ((by fun_prop : Continuous (F' η₀)).aestronglyMeasurable) ?_ hexp_int ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ η _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht η _
      have hs1 : HasDerivAt (fun x : ℝ ↦ Real.sin (t * x)) (Real.cos (t * η) * t) η := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_sin (t * η)).comp η ((hasDerivAt_id η).const_mul t)
      refine ((hs1.div_const t).const_mul _).congr_deriv ?_
      dsimp [F']; field_simp [(Set.mem_Ioi.1 ht).ne']
  let g : ℝ → ℝ := (fun η ↦ ∫ t in Set.Ioi (0 : ℝ), F η t) - thetaFun s
  have hg_deriv : ∀ η : ℝ, HasDerivAt g 0 η := fun η ↦ by
    have h1 := h_diff_all η
    have hval : ∫ t in Set.Ioi (0 : ℝ), F' η t = s / (s ^ 2 + η ^ 2) := by
      have heq : F' η = fun t : ℝ ↦ Real.exp (-(t * s)) * Real.cos (η * t) :=
        funext fun t ↦ by dsimp [F']; ring_nf
      exact heq ▸ TauCeti.integral_Ioi_exp_neg_mul_mul_cos hs η
    rw [hval] at h1
    simpa [g] using h1.sub (hasDerivAt_thetaFun hs.ne' η)
  have hg_const : g ξ = g 0 :=
    is_const_of_deriv_eq_zero (fun η ↦ (hg_deriv η).differentiableAt)
      (fun η ↦ (hg_deriv η).deriv) ξ 0
  have hg0 : g 0 = 0 := by simp [g, F, thetaFun_def]
  rw [hg0] at hg_const
  exact (sub_eq_zero.1 hg_const).trans (thetaFun_def s ξ)

private theorem integral_Ioi_exp_neg_mul_sin_div_t_complex {s : ℝ} (hs : 0 < s) (ξ : ℝ) :
    (thetaFun s ξ : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-s * t) / (2 * Complex.I * t)) *
          (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) -
            Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))) := by
  rw [thetaFun_def, ← integral_Ioi_exp_neg_mul_sin_div_t hs ξ, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Set.mem_Ioi.1 ht).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, ofReal_sin_mul_eq t ξ]
  field_simp [ht_ne, Complex.I_ne_zero]

/-- Unitary translation operator `(translateLp t u)(x) = u(x + t)` on $L^2(\mathbb{R})$. -/
def translateLp (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume t)
    (measurePreserving_add_right volume (-t))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Application formula for `translateLp`: precomposition by `(· + t)`. -/
theorem translateLp_apply (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp t u =
      Lp.compMeasurePreserving (· + t) (measurePreserving_add_right volume t) u := by
  rw [translateLp, Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- Almost-everywhere action of `translateLp t`. -/
theorem coeFn_translateLp (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (translateLp t u : ℝ → ℂ) =ᵐ[volume] fun x ↦ u (x + t) := by
  rw [translateLp]
  exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ u

/-- The inverse of `translateLp t` is `translateLp (-t)`. -/
@[simp]
theorem translateLp_symm (t : ℝ) : (translateLp t).symm = translateLp (-t) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp t (translateLp (-t) x),
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp (-t) x)] with z h1 h2
  dsimp only [Function.comp_def] at h2
  rw [h1, h2, add_neg_cancel_right]

/-- Translation by `0` is the identity on $L^2(\mathbb{R})$. -/
@[simp]
theorem translateLp_zero (u : Lp ℂ 2 (volume : Measure ℝ)) : translateLp 0 u = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp 0 u] with z hz
  simpa using hz

private theorem bochnerPlancherelEquivReal_translateLp_schwartz (t : ℝ) (φ : SchwartzMap ℝ ℂ) :
    ((Lp.bochnerPlancherelEquivReal ℂ) (translateLp t (φ.toLp 2)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) *
        (Lp.bochnerPlancherelEquivReal ℂ (φ.toLp 2)) ξ := by
  let φt : ℝ → ℂ := fun x ↦ φ (x + t)
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hφ_eq : φ.toLp 2 = hφ_mem.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ_mem.coeFn_toLp.symm)
  have hφt_mem : MemLp φt 2 volume :=
    hφ_mem.comp_measurePreserving (measurePreserving_add_right volume t)
  have htr : translateLp t (φ.toLp 2) = hφt_mem.toLp φt := by
    refine Lp.ext ?_
    filter_upwards [coeFn_translateLp t (φ.toLp 2),
      (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 volume), hφt_mem.coeFn_toLp] with x h1 h2 h3
    dsimp only [Function.comp_def] at h2; rw [h1, h2, h3]
  have hB1 := htr ▸ (φ.integrable.comp_add_right t).coeFn_bochnerPlancherelEquiv_toLp hφt_mem
  have hB2 := hφ_eq ▸ φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hφ_mem
  have hbf : ∀ ξ : ℝ, bochnerFourier φt ξ =
      Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * bochnerFourier (φ : ℝ → ℂ) ξ := fun ξ ↦ by
    rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun y : ℝ ↦ Complex.exp (-(⟪y - t, ξ⟫_ℝ : ℂ) * Complex.I) * φ y) t
    have h_lhs : (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φt x) =
        ∫ x : ℝ, Complex.exp (-(⟪(x + t) - t, ξ⟫_ℝ : ℂ) * Complex.I) * φ (x + t) :=
      integral_congr_ae (.of_forall fun x ↦ by simp [φt])
    rw [h_lhs, hshift]
    have h_exp : (fun y : ℝ ↦ Complex.exp (-(⟪y - t, ξ⟫_ℝ : ℂ) * Complex.I) * φ y) =
        fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) *
          (Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) • φ y) := funext fun y ↦ by
      rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]; congr 2
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; push_cast; ring
    rw [h_exp, integral_const_mul]; ring
  filter_upwards [hB1, hB2] with ξ h1 h2; rw [h1, h2, hbf ξ]

/-- Frequency-space multiplier law for unitary translation under Bochner--Plancherel:
$$\mathcal{F}_B(\mathrm{translateLp}\; t\; u)(\xi) = e^{i t \xi} (\mathcal{F}_B u)(\xi)
\quad\text{a.e.}$$ -/
theorem bochnerPlancherelEquivReal_translateLp (t : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ((Lp.bochnerPlancherelEquivReal ℂ) (translateLp t u) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) *
        (Lp.bochnerPlancherelEquivReal ℂ u) ξ := by
  let M : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (positionOp.realSpectralPVM isSelfAdjoint_positionOp).integral
      (TauCeti.ProjValMeasure.expISymbol t)
  have hM_ae : ∀ w : Lp ℂ 2 (volume : Measure ℝ), (M w : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * w ξ := fun w ↦ by
    dsimp [M]; rw [realSpectralPVM_positionOp_eq]
    simpa only [TauCeti.ProjValMeasure.expISymbol_apply, id_eq] using
      MeasureTheory.coeFn_mulRealLpPVM_integral (volume : Measure ℝ) id measurable_id
        (TauCeti.ProjValMeasure.expISymbol t) w
  have h_op : (Lp.bochnerPlancherelEquivReal ℂ) (translateLp t u) =
      M ((Lp.bochnerPlancherelEquivReal ℂ) u) := by
    refine DenseRange.induction_on (p := fun w ↦
        (Lp.bochnerPlancherelEquivReal ℂ) (translateLp t w) =
          M ((Lp.bochnerPlancherelEquivReal ℂ) w))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u ?_ ?_
    · exact isClosed_eq
        ((Lp.bochnerPlancherelEquivReal ℂ).continuous.comp (translateLp t).continuous)
        (M.continuous.comp (Lp.bochnerPlancherelEquivReal ℂ).continuous)
    · intro φ
      exact Lp.ext ((bochnerPlancherelEquivReal_translateLp_schwartz t φ).trans
        (hM_ae ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2))).symm)
  rw [h_op]; exact hM_ae ((Lp.bochnerPlancherelEquivReal ℂ) u)

end LaplaceSineAndTranslation

section IntegralKernelTheorem

private theorem memLp_norm_mul_bochnerPlancherel_schwartz (φ : SchwartzMap ℝ ℂ) :
    MemLp (fun ξ : ℝ ↦
        |ξ| * ‖((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2) : ℝ → ℂ) ξ‖) 2 volume := by
  have hφ_mem : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hφ_eq : φ.toLp 2 = hφ_mem.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ_mem.coeFn_toLp.symm)
  have hB : ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume]
      bochnerFourier (φ : ℝ → ℂ) :=
    hφ_eq ▸ φ.integrable.coeFn_bochnerPlancherelEquiv_toLp hφ_mem
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ |ξ| * ‖((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2) : ℝ → ℂ) ξ‖) volume :=
    continuous_abs.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ((Lp.bochnerPlancherelEquivReal ℂ) (φ.toLp 2))).norm
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  let Fφ : SchwartzMap ℝ ℂ := 𝓕 φ
  have hFφ_int : Integrable (fun η : ℝ ↦ ‖η‖ ^ 2 * ‖Fφ η‖ ^ 2) volume :=
    Fφ.integrable_norm_pow_mul_norm_sq 2
  have hcomp : Integrable (fun ξ : ℝ ↦
      (2 * Real.pi : ℝ) *
        (‖(2 * Real.pi)⁻¹ * ξ‖ ^ 2 * ‖Fφ ((2 * Real.pi)⁻¹ * ξ)‖ ^ 2)) volume :=
    (hFφ_int.comp_mul_left' (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul (2 * Real.pi)
  refine hcomp.congr ?_
  filter_upwards [hB] with ξ hξ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpow_pi : ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi.le,
      show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)), hξ,
    bochnerFourier_eq_smul_fourier,
    show 𝓕 (φ : ℝ → ℂ) ((2 * Real.pi)⁻¹ • ξ) = Fφ ((2 * Real.pi)⁻¹ • ξ) by
      dsimp [Fφ]; rw [SchwartzMap.fourier_coe],
    Module.finrank_self, Nat.cast_one, Complex.real_smul]
  simp only [Real.norm_eq_abs, Complex.norm_real, norm_mul, smul_eq_mul, abs_inv,
    abs_of_pos hpi, abs_of_pos (Real.rpow_pos_of_pos hpi _), mul_pow, hpow_pi]
  field_simp [hpi.ne']

private theorem inner_momentum_position_eq_and_integrable {s : ℝ} (hs : 0 < s)
    (φ : SchwartzMap ℝ ℂ) (w : Lp ℂ 2 (volume : Measure ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-s * t) / (2 * Complex.I * t)) *
        (⟪φ.toLp 2, translateLp t w⟫_ℂ - ⟪φ.toLp 2, translateLp (-t) w⟫_ℂ)) (Set.Ioi (0 : ℝ)) ∧
      ⟪φ.toLp 2, momentumBorelOp (thetaFun s) (measurable_thetaFun s)
          ⟨Real.pi / 2, abs_thetaFun_le s⟩ w⟫_ℂ =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-s * t) / (2 * Complex.I * t)) *
          (⟪φ.toLp 2, translateLp t w⟫_ℂ - ⟪φ.toLp 2, translateLp (-t) w⟫_ℂ) := by
  let FB := Lp.bochnerPlancherelEquivReal ℂ
  let u : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2
  have hleft : ⟪u, momentumBorelOp (thetaFun s) (measurable_thetaFun s)
        ⟨Real.pi / 2, abs_thetaFun_le s⟩ w⟫_ℂ =
      ∫ ξ : ℝ, starRingEnd ℂ (FB u ξ) * (thetaFun s ξ : ℂ) * FB w ξ := by
    rw [momentumBorelOp_eq_unitaryConj, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_symm]
    have hiso : ⟪u, FB.symm (positionBorelOp (thetaFun s) (measurable_thetaFun s)
          ⟨Real.pi / 2, abs_thetaFun_le s⟩ (FB w))⟫_ℂ =
        ⟪FB u, positionBorelOp (thetaFun s) (measurable_thetaFun s)
          ⟨Real.pi / 2, abs_thetaFun_le s⟩ (FB w)⟫_ℂ := by
      simpa [FB.apply_symm_apply] using
        (FB.inner_map_map u (FB.symm (positionBorelOp (thetaFun s) (measurable_thetaFun s)
          ⟨Real.pi / 2, abs_thetaFun_le s⟩ (FB w)))).symm
    rw [hiso, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [positionBorelOp_apply_ae (thetaFun s) (measurable_thetaFun s)
      ⟨Real.pi / 2, abs_thetaFun_le s⟩ (FB w)] with ξ hξ
    rw [hξ, RCLike.inner_apply]; ring
  let G : ℝ × ℝ → ℂ := fun p ↦
    starRingEnd ℂ (FB u p.2) *
      ((Real.exp (-s * p.1) / (2 * Complex.I * p.1)) *
        (Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) -
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))) * FB w p.2
  have hG_meas : AEStronglyMeasurable G ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    refine (((Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (FB u))).comp_snd).mul ?_).mul
      (Lp.aestronglyMeasurable (FB w)).comp_snd
    refine AEStronglyMeasurable.mul ?_ (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) -
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).aestronglyMeasurable
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).div
        (measurable_const.mul Complex.continuous_ofReal.measurable)).aestronglyMeasurable.comp_fst
  have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-s * t)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hξ_int : Integrable (fun ξ : ℝ ↦ |ξ| * ‖FB u ξ‖ * ‖FB w ξ‖) volume :=
    memLp_one_iff_integrable.1
      ((memLp_norm_mul_bochnerPlancherel_schwartz φ).mul (Lp.memLp (FB w)).norm)
  have hG_int : Integrable G ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    refine (hexp_int.mul_prod hξ_int).mono' hG_meas ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := volume)).ae (ae_restrict_mem measurableSet_Ioi)] with p hp1
    have ht_pos : 0 < p.1 := Set.mem_Ioi.1 hp1
    have h_sin_norm : ‖(Real.exp (-s * p.1) / (2 * Complex.I * p.1)) *
        (Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) -
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))‖ =
        Real.exp (-s * p.1) * |Real.sin (p.1 * p.2) / p.1| := by
      have hsin : (Real.exp (-s * p.1) / (2 * Complex.I * p.1)) *
          (Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) -
            Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) =
          ((Real.exp (-s * p.1) * (Real.sin (p.1 * p.2) / p.1) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_div, ofReal_sin_mul_eq p.1 p.2]
        field_simp [Complex.ofReal_ne_zero.2 ht_pos.ne', Complex.I_ne_zero]
      rw [hsin, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp [G]; rw [norm_mul, norm_mul, Complex.norm_conj, h_sin_norm]
    calc ‖FB u p.2‖ * (Real.exp (-s * p.1) * |Real.sin (p.1 * p.2) / p.1|) * ‖FB w p.2‖
        ≤ ‖FB u p.2‖ * (Real.exp (-s * p.1) * |p.2|) * ‖FB w p.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (abs_sin_div_le p.1 p.2 ht_pos) (Real.exp_pos _).le)
            (norm_nonneg _)) (norm_nonneg _)
      _ = Real.exp (-s * p.1) * (|p.2| * ‖FB u p.2‖ * ‖FB w p.2‖) := by ring
  have h_row : ∀ t : ℝ, (∫ ξ : ℝ, G (t, ξ)) =
      (Real.exp (-s * t) / (2 * Complex.I * t)) *
        (⟪u, translateLp t w⟫_ℂ - ⟪u, translateLp (-t) w⟫_ℂ) := fun t ↦ by
    rw [show (fun ξ : ℝ ↦ G (t, ξ)) = fun ξ : ℝ ↦
        (Real.exp (-s * t) / (2 * Complex.I * t)) *
          (starRingEnd ℂ (FB u ξ) *
            (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * FB w ξ -
              Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) * FB w ξ)) from
        funext fun ξ ↦ by dsimp [G]; ring,
      integral_const_mul]
    congr 1
    have hsub : (fun ξ : ℝ ↦ starRingEnd ℂ (FB u ξ) *
          (Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) * FB w ξ -
            Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) * FB w ξ)) =ᵐ[volume]
        fun ξ : ℝ ↦ ⟪FB u ξ, FB (translateLp t w) ξ⟫_ℂ -
          ⟪FB u ξ, FB (translateLp (-t) w) ξ⟫_ℂ := by
      filter_upwards [bochnerPlancherelEquivReal_translateLp t w,
        bochnerPlancherelEquivReal_translateLp (-t) w] with ξ h1 h2
      have hneg : Complex.I * ((-t : ℝ) : ℂ) * (ξ : ℂ) = -Complex.I * (t : ℂ) * (ξ : ℂ) := by
        push_cast; ring
      rw [hneg] at h2
      rw [← h1, ← h2, mul_sub, RCLike.inner_apply, RCLike.inner_apply]; ring
    rw [integral_congr_ae hsub, integral_sub
      (L2.integrable_inner (FB u) (FB (translateLp t w)))
      (L2.integrable_inner (FB u) (FB (translateLp (-t) w))),
      ← L2.inner_def, ← L2.inner_def,
      Lp.inner_bochnerPlancherelEquiv, Lp.inner_bochnerPlancherelEquiv]
  refine ⟨hG_int.integral_prod_left.congr (.of_forall h_row), ?_⟩
  rw [hleft]
  have h1 : (∫ ξ : ℝ, starRingEnd ℂ (FB u ξ) * (thetaFun s ξ : ℂ) * FB w ξ) =
      ∫ ξ : ℝ, ∫ t in Set.Ioi (0 : ℝ), G (t, ξ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [integral_Ioi_exp_neg_mul_sin_div_t_complex hs ξ, ← integral_const_mul,
      ← integral_mul_const]
  rw [h1, ← integral_integral_swap (f := fun t ξ ↦ G (t, ξ)) hG_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h_row t

private theorem inner_position_momentum_eq_and_integrable {s : ℝ} (hs : 0 < s)
    (w : Lp ℂ 2 (volume : Measure ℝ)) (ψ : SchwartzMap ℝ ℂ) :
    let gQ := positionBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-s * t) / (2 * Complex.I * t)) *
        (⟪gQ w, translateLp t (ψ.toLp 2)⟫_ℂ - ⟪gQ w, translateLp (-t) (ψ.toLp 2)⟫_ℂ))
        (Set.Ioi (0 : ℝ)) ∧
      ⟪w, gQ (momentumBorelOp (thetaFun s) (measurable_thetaFun s)
          ⟨Real.pi / 2, abs_thetaFun_le s⟩ (ψ.toLp 2))⟫_ℂ =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-s * t) / (2 * Complex.I * t)) *
          (⟪gQ w, translateLp t (ψ.toLp 2)⟫_ℂ - ⟪gQ w, translateLp (-t) (ψ.toLp 2)⟫_ℂ) := by
  intro gQ
  let fP := momentumBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩
  have hgQ_sa : ContinuousLinearMap.adjoint gQ = gQ := ContinuousLinearMap.isSelfAdjoint_iff'.1
    (isSelfAdjoint_positionBorelOp (thetaFun s) (measurable_thetaFun s)
      ⟨Real.pi / 2, abs_thetaFun_le s⟩)
  have hfP_sa : ContinuousLinearMap.adjoint fP = fP := ContinuousLinearMap.isSelfAdjoint_iff'.1
    (isSelfAdjoint_momentumBorelOp (thetaFun s) (measurable_thetaFun s)
      ⟨Real.pi / 2, abs_thetaFun_le s⟩)
  have hadj : ⟪w, gQ (fP (ψ.toLp 2))⟫_ℂ = starRingEnd ℂ ⟪ψ.toLp 2, fP (gQ w)⟫_ℂ := by
    calc ⟪w, gQ (fP (ψ.toLp 2))⟫_ℂ
        = ⟪gQ w, fP (ψ.toLp 2)⟫_ℂ := by
          conv_lhs => rw [← hgQ_sa]; rw [ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪fP (gQ w), ψ.toLp 2⟫_ℂ := by
          conv_lhs => rw [← hfP_sa]; rw [ContinuousLinearMap.adjoint_inner_right]
      _ = starRingEnd ℂ ⟪ψ.toLp 2, fP (gQ w)⟫_ℂ := (inner_conj_symm _ _).symm
  have htr : ∀ (r : ℝ) (a b : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪translateLp r a, b⟫_ℂ = ⟪a, translateLp (-r) b⟫_ℂ := fun r a b ↦ by
    calc ⟪translateLp r a, b⟫_ℂ
        = ⟪(translateLp r).symm (translateLp r a), (translateLp r).symm b⟫_ℂ :=
          ((translateLp r).symm.inner_map_map _ _).symm
      _ = ⟪a, translateLp (-r) b⟫_ℂ := by rw [(translateLp r).symm_apply_apply, translateLp_symm]
  have hconj_eq : ∀ t : ℝ, starRingEnd ℂ ((Real.exp (-s * t) / (2 * Complex.I * t)) *
        (⟪ψ.toLp 2, translateLp t (gQ w)⟫_ℂ - ⟪ψ.toLp 2, translateLp (-t) (gQ w)⟫_ℂ)) =
      (Real.exp (-s * t) / (2 * Complex.I * t)) *
        (⟪gQ w, translateLp t (ψ.toLp 2)⟫_ℂ - ⟪gQ w, translateLp (-t) (ψ.toLp 2)⟫_ℂ) := fun t ↦ by
    simp only [map_mul, map_sub, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      inner_conj_symm, htr t (gQ w) (ψ.toLp 2), htr (-t) (gQ w) (ψ.toLp 2), neg_neg]
    ring
  obtain ⟨hmp_int, hmp_eq⟩ := inner_momentum_position_eq_and_integrable hs ψ (gQ w)
  refine ⟨((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hmp_int).congr (.of_forall hconj_eq), ?_⟩
  rw [hadj, hmp_eq, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hconj_eq t

private def shiftDiff (s : ℝ) (φ ψ : SchwartzMap ℝ ℂ) (σ : ℝ) (t x : ℝ) : ℂ :=
  starRingEnd ℂ (φ x) *
    ((Real.exp (-s * t) / (2 * t)) *
      (σ * ((thetaFun s (x + σ * t) : ℂ) - (thetaFun s x : ℂ)))) * ψ (x + σ * t)

private theorem integrable_shiftDiff {s : ℝ} (hs : 0 < s) (φ ψ : SchwartzMap ℝ ℂ)
    {σ : ℝ} (hσ : |σ| = 1) :
    Integrable (Function.uncurry (shiftDiff s φ ψ σ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hm_exp : Measurable (fun p : ℝ × ℝ ↦ (Real.exp (-s * p.1) : ℂ) / (2 * (p.1 : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).div
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
  have hm_th : Measurable (fun p : ℝ × ℝ ↦
      (σ : ℂ) * ((thetaFun s (p.2 + σ * p.1) : ℂ) - (thetaFun s p.2 : ℂ))) :=
    measurable_const.mul
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_thetaFun s).measurable.comp
          (measurable_snd.add (measurable_const.mul measurable_fst)))).sub
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_thetaFun s).measurable.comp measurable_snd)))
  have hmeas : AEStronglyMeasurable (Function.uncurry (shiftDiff s φ ψ σ))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (((Complex.conjCLE.continuous.measurable.comp
      (φ.continuous.measurable.comp measurable_snd)).mul (hm_exp.mul hm_th)).mul
      (ψ.continuous.measurable.comp
        (measurable_snd.add (measurable_const.mul measurable_fst)))).aestronglyMeasurable
  have hdom_cont : Continuous
      (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (‖φ p.2‖ * ‖ψ (p.2 + σ * p.1)‖)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((φ.continuous.comp continuous_snd).norm.mul
        ((ψ.continuous.comp (continuous_snd.add (continuous_const.mul continuous_fst))).norm))
  have hint_φ : Integrable (fun x : ℝ ↦ ‖φ x‖ ^ 2) volume := by
    simpa using φ.integrable_norm_pow_mul_norm_sq 0
  have hint_ψ : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) volume := by
    simpa using ψ.integrable_norm_pow_mul_norm_sq 0
  let C : ℝ := ((∫ x : ℝ, ‖φ x‖ ^ 2) + (∫ x : ℝ, ‖ψ x‖ ^ 2)) / 2
  have hdom : Integrable
      (fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * (‖φ p.2‖ * ‖ψ (p.2 + σ * p.1)‖))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hdom_cont.aestronglyMeasurable]
    refine ⟨.of_forall fun t ↦ ?_, ?_⟩
    · have hψt : Integrable (fun x : ℝ ↦ ‖ψ (x + σ * t)‖ ^ 2) volume :=
        hint_ψ.comp_add_right (σ * t)
      have hmc : Continuous (fun x : ℝ ↦ Real.exp (-s * t) * (‖φ x‖ * ‖ψ (x + σ * t)‖)) :=
        continuous_const.mul (φ.continuous.norm.mul
          (ψ.continuous.comp (continuous_id.add continuous_const)).norm)
      refine (((hint_φ.add hψt).div_const 2).const_mul (Real.exp (-s * t))).mono'
        hmc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖φ x‖ - ‖ψ (x + σ * t)‖)])
        (Real.exp_pos _).le
    · have hbound : ∀ t : ℝ, ‖∫ x : ℝ, ‖Real.exp (-s * t) * (‖φ x‖ * ‖ψ (x + σ * t)‖)‖‖ ≤
          Real.exp (-s * t) * C := fun t ↦ by
        have hnn : ∀ x : ℝ, ‖Real.exp (-s * t) * (‖φ x‖ * ‖ψ (x + σ * t)‖)‖ =
            Real.exp (-s * t) * (‖φ x‖ * ‖ψ (x + σ * t)‖) := fun x ↦
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        simp_rw [hnn, integral_const_mul]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hψt : Integrable (fun x : ℝ ↦ ‖ψ (x + σ * t)‖ ^ 2) volume :=
          hint_ψ.comp_add_right (σ * t)
        have hmc : Continuous (fun x : ℝ ↦ ‖φ x‖ * ‖ψ (x + σ * t)‖) :=
          φ.continuous.norm.mul (ψ.continuous.comp (continuous_id.add continuous_const)).norm
        have hint_mul : Integrable (fun x : ℝ ↦ ‖φ x‖ * ‖ψ (x + σ * t)‖) volume := by
          refine ((hint_φ.add hψt).div_const 2).mono' hmc.aestronglyMeasurable
            (.of_forall fun x ↦ ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [sq_nonneg (‖φ x‖ - ‖ψ (x + σ * t)‖)]
        refine (integral_mono hint_mul ((hint_φ.add hψt).div_const 2) fun x ↦ ?_).trans_eq ?_
        · dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖φ x‖ - ‖ψ (x + σ * t)‖)]
        · rw [integral_div, Pi.add_def, integral_add hint_φ hψt,
            integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ ‖ψ y‖ ^ 2) (σ * t)]
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const C).mono'
        (hdom_cont.aestronglyMeasurable.norm.integral_prod_right') (.of_forall hbound)
  refine (hdom.const_mul (1 / (2 * s))).mono' hmeas ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume)).ae (ae_restrict_mem measurableSet_Ioi)] with p hp1
  have ht_pos : 0 < p.1 := Set.mem_Ioi.1 hp1
  dsimp only [Function.uncurry, shiftDiff]
  rw [← Complex.ofReal_sub]
  simp only [norm_mul, Complex.norm_conj, norm_div, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos ht_pos, hσ, one_mul]
  have hth : |thetaFun s (p.2 + σ * p.1) - thetaFun s p.2| ≤ p.1 / s := by
    have h1 := abs_thetaFun_sub_le hs (p.2 + σ * p.1) p.2
    rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_pos ht_pos] at h1
    exact h1
  calc ‖φ p.2‖ * (Real.exp (-s * p.1) / (2 * p.1) *
        |thetaFun s (p.2 + σ * p.1) - thetaFun s p.2|) * ‖ψ (p.2 + σ * p.1)‖
      ≤ ‖φ p.2‖ * (Real.exp (-s * p.1) / (2 * p.1) * (p.1 / s)) * ‖ψ (p.2 + σ * p.1)‖ := by gcongr
    _ = 1 / (2 * s) * (Real.exp (-s * p.1) * (‖φ p.2‖ * ‖ψ (p.2 + σ * p.1)‖)) := by
        field_simp [ht_pos.ne', hs.ne']

private theorem inner_shift_diff_schwartz (s : ℝ) (φ ψ : SchwartzMap ℝ ℂ) (r : ℝ)
    (gQ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hgQ : ∀ w : Lp ℂ 2 (volume : Measure ℝ),
      (gQ w : ℝ → ℂ) =ᵐ[volume] fun x ↦ (thetaFun s x : ℂ) * w x) :
    ⟪φ.toLp 2, translateLp r (gQ (ψ.toLp 2))⟫_ℂ - ⟪gQ (φ.toLp 2), translateLp r (ψ.toLp 2)⟫_ℂ =
      ∫ x : ℝ, starRingEnd ℂ (φ x) * ((thetaFun s (x + r) : ℂ) - (thetaFun s x : ℂ)) *
        ψ (x + r) := by
  have hqmp : QuasiMeasurePreserving (· + r) (volume : Measure ℝ) volume :=
    (measurePreserving_add_right volume r).quasiMeasurePreserving
  have h1 : ⟪φ.toLp 2, translateLp r (gQ (ψ.toLp 2))⟫_ℂ =
      ∫ x : ℝ, starRingEnd ℂ (φ x) * (thetaFun s (x + r) : ℂ) * ψ (x + r) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume, coeFn_translateLp r (gQ (ψ.toLp 2)),
      hqmp.ae_eq_comp (hgQ (ψ.toLp 2)),
      hqmp.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_def] at hx3 hx4
    rw [RCLike.inner_apply, hx1, hx2, hx3, hx4]; ring
  have h2 : ⟪gQ (φ.toLp 2), translateLp r (ψ.toLp 2)⟫_ℂ =
      ∫ x : ℝ, starRingEnd ℂ (φ x) * (thetaFun s x : ℂ) * ψ (x + r) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgQ (φ.toLp 2), φ.coeFn_toLp 2 volume, coeFn_translateLp r (ψ.toLp 2),
      hqmp.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_def] at hx4
    rw [RCLike.inner_apply, hx1, hx2, hx3, hx4, map_mul, Complex.conj_ofReal]; ring
  have hi1 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (φ x) * (thetaFun s (x + r) : ℂ) * ψ (x + r))
      volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (φ.toLp 2) (translateLp r (gQ (ψ.toLp 2)))).congr ?_
    filter_upwards [φ.coeFn_toLp 2 volume, coeFn_translateLp r (gQ (ψ.toLp 2)),
      hqmp.ae_eq_comp (hgQ (ψ.toLp 2)),
      hqmp.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_def] at hx3 hx4
    rw [RCLike.inner_apply, hx1, hx2, hx3, hx4]; ring
  have hi2 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (φ x) * (thetaFun s x : ℂ) * ψ (x + r))
      volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (gQ (φ.toLp 2)) (translateLp r (ψ.toLp 2))).congr ?_
    filter_upwards [hgQ (φ.toLp 2), φ.coeFn_toLp 2 volume, coeFn_translateLp r (ψ.toLp 2),
      hqmp.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_def] at hx4
    rw [RCLike.inner_apply, hx1, hx2, hx3, hx4, map_mul, Complex.conj_ofReal]; ring
  rw [h1, h2, ← integral_sub hi1 hi2]
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

private theorem inner_commutatorCs_schwartz {s : ℝ} (hs : 0 < s) (φ ψ : SchwartzMap ℝ ℂ) :
    ⟪φ.toLp 2, commutatorCs s (ψ.toLp 2)⟫_ℂ =
      ⟪φ.toLp 2, MeasureTheory.hilbertSchmidtIntegralCLM (csKernelL2 s hs) (ψ.toLp 2)⟫_ℂ := by
  let u : Lp ℂ 2 (volume : Measure ℝ) := φ.toLp 2
  let v : Lp ℂ 2 (volume : Measure ℝ) := ψ.toLp 2
  let gQ := positionBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩
  let fP := momentumBorelOp (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩
  have hgQ : ∀ w : Lp ℂ 2 (volume : Measure ℝ),
      (gQ w : ℝ → ℂ) =ᵐ[volume] fun x ↦ (thetaFun s x : ℂ) * w x :=
    positionBorelOp_apply_ae (thetaFun s) (measurable_thetaFun s) ⟨Real.pi / 2, abs_thetaFun_le s⟩
  have hcomm : ⟪u, commutatorCs s v⟫_ℂ = Complex.I * (⟪u, fP (gQ v)⟫_ℂ - ⟪u, gQ (fP v)⟫_ℂ) := by
    rw [show commutatorCs s v = Complex.I • (fP (gQ v) - gQ (fP v)) by
      rw [commutatorCs_eq_thetaFun s, katoCommutator_def]; rfl, inner_smul_right, inner_sub_right]
  obtain ⟨hmp_int, hmp_eq⟩ := inner_momentum_position_eq_and_integrable hs φ (gQ v)
  obtain ⟨hpm_int, hpm_eq⟩ := inner_position_momentum_eq_and_integrable hs u ψ
  rw [hcomm, hmp_eq, hpm_eq, ← integral_sub hmp_int hpm_int, ← integral_const_mul]
  have hA_int := integrable_shiftDiff hs φ ψ (σ := 1) (by norm_num)
  have hB_int := integrable_shiftDiff hs φ ψ (σ := -1) (by norm_num)
  have h_slice : Set.EqOn (fun t : ℝ ↦ Complex.I *
        ((Real.exp (-s * t) / (2 * Complex.I * t)) *
            (⟪u, translateLp t (gQ v)⟫_ℂ - ⟪u, translateLp (-t) (gQ v)⟫_ℂ) -
          (Real.exp (-s * t) / (2 * Complex.I * t)) *
            (⟪gQ u, translateLp t v⟫_ℂ - ⟪gQ u, translateLp (-t) v⟫_ℂ)))
      (fun t : ℝ ↦ (∫ x : ℝ, shiftDiff s φ ψ 1 t x) + ∫ x : ℝ, shiftDiff s φ ψ (-1) t x)
      (Set.Ioi (0 : ℝ)) := by
    intro t _
    dsimp only
    have hI_fac : Complex.I *
        ((Real.exp (-s * t) / (2 * Complex.I * t)) *
            (⟪u, translateLp t (gQ v)⟫_ℂ - ⟪u, translateLp (-t) (gQ v)⟫_ℂ) -
          (Real.exp (-s * t) / (2 * Complex.I * t)) *
            (⟪gQ u, translateLp t v⟫_ℂ - ⟪gQ u, translateLp (-t) v⟫_ℂ)) =
        (Real.exp (-s * t) / (2 * t) : ℂ) *
          ((⟪u, translateLp t (gQ v)⟫_ℂ - ⟪gQ u, translateLp t v⟫_ℂ) -
            (⟪u, translateLp (-t) (gQ v)⟫_ℂ - ⟪gQ u, translateLp (-t) v⟫_ℂ)) := by
      field_simp [Complex.I_ne_zero]; ring
    rw [hI_fac, inner_shift_diff_schwartz s φ ψ t gQ hgQ,
      inner_shift_diff_schwartz s φ ψ (-t) gQ hgQ,
      mul_sub, ← integral_const_mul, ← integral_const_mul, sub_eq_add_neg,
      show (∫ x : ℝ, (Real.exp (-s * t) / (2 * t) : ℂ) * _) =
          ∫ x : ℝ, shiftDiff s φ ψ 1 t x from
        integral_congr_ae (.of_forall fun x ↦ by dsimp [shiftDiff]; simp only [one_mul]; ring),
      show -(∫ x : ℝ, (Real.exp (-s * t) / (2 * t) : ℂ) * _) =
          ∫ x : ℝ, shiftDiff s φ ψ (-1) t x from by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp [shiftDiff]; push_cast; rw [show x + -t = x + -1 * t by ring]; ring]
  have hA_row : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, shiftDiff s φ ψ 1 t x) (Set.Ioi (0 : ℝ)) :=
    hA_int.integral_prod_left
  have hB_row : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, shiftDiff s φ ψ (-1) t x) (Set.Ioi (0 : ℝ)) :=
    hB_int.integral_prod_left
  have hA_col : Integrable (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ 1 t x) volume :=
    hA_int.integral_prod_right
  have hB_col : Integrable (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ (-1) t x) volume :=
    hB_int.integral_prod_right
  rw [setIntegral_congr_fun measurableSet_Ioi h_slice,
    integral_add hA_row hB_row,
    integral_integral_swap (f := shiftDiff s φ ψ 1) hA_int,
    integral_integral_swap (f := shiftDiff s φ ψ (-1)) hB_int,
    ← integral_add hA_col hB_col]
  have hA_x : ∀ x : ℝ, (∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ 1 t x) =
      ∫ y in Set.Ioi x, starRingEnd ℂ (φ x) * (csKernel s x y : ℂ) * ψ y := fun x ↦ by
    have hpre : (fun t : ℝ ↦ x + t) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) := by ext t; simp
    have hchg := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x)
      (fun y : ℝ ↦ starRingEnd ℂ (φ x) * (csKernel s x y : ℂ) * ψ y) (Set.Ioi x)
    rw [hpre] at hchg; rw [← hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.1 ht
    dsimp only [shiftDiff]
    rw [csKernel_eq_divided_diff hs (by linarith : x ≠ x + t), show x - (x + t) = -t by ring,
      abs_neg, abs_of_pos ht_pos]
    have heq_c := congrArg Complex.ofReal (show
      (1 / 2 : ℝ) * Real.exp (-s * t) * ((thetaFun s x - thetaFun s (x + t)) / -t) =
        (Real.exp (-s * t) / (2 * t)) * (1 * (thetaFun s (x + 1 * t) - thetaFun s x)) by
      field_simp [ht_pos.ne']; ring)
    push_cast at heq_c ⊢; simp only [one_mul, heq_c]
  have hB_x : ∀ x : ℝ, (∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ (-1) t x) =
      ∫ y in Set.Iio x, starRingEnd ℂ (φ x) * (csKernel s x y : ℂ) * ψ y := fun x ↦ by
    have hpre : (fun t : ℝ ↦ x - t) ⁻¹' Set.Iio x = Set.Ioi (0 : ℝ) := by ext t; simp
    have hchg := ((volume : Measure ℝ).measurePreserving_sub_left x).setIntegral_preimage_emb
      (measurableEmbedding_subLeft x)
      (fun y : ℝ ↦ starRingEnd ℂ (φ x) * (csKernel s x y : ℂ) * ψ y) (Set.Iio x)
    rw [hpre] at hchg; rw [← hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.1 ht
    dsimp only [shiftDiff]
    rw [csKernel_eq_divided_diff hs (by linarith : x ≠ x - t), show x - (x - t) = t by ring,
      abs_of_pos ht_pos]
    have heq_c := congrArg Complex.ofReal (show
      (1 / 2 : ℝ) * Real.exp (-s * t) * ((thetaFun s x - thetaFun s (x - t)) / t) =
        (Real.exp (-s * t) / (2 * t)) * (-1 * (thetaFun s (x + -1 * t) - thetaFun s x)) by
      rw [show x + -1 * t = x - t by ring]; field_simp [ht_pos.ne']; ring)
    push_cast at heq_c ⊢; rw [heq_c, show x + -1 * t = x - t by ring]
  have hcomb : (fun x : ℝ ↦
        (∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ 1 t x) +
          ∫ t in Set.Ioi (0 : ℝ), shiftDiff s φ ψ (-1) t x) =ᵐ[volume]
      fun x : ℝ ↦ ∫ y : ℝ, starRingEnd ℂ (u x) * (csKernel s x y : ℂ) * v y := by
    filter_upwards [MeasureTheory.ae_integrable_kernel_mul (csKernelL2 s hs) v,
      Measure.ae_ae_of_ae_prod (coeFn_csKernelL2 s hs),
      φ.coeFn_toLp 2 volume] with x hintx hKx hux
    rw [hA_x x, hB_x x, hux]
    have hint_y : Integrable (fun y : ℝ ↦ starRingEnd ℂ (φ x) * (csKernel s x y : ℂ) * ψ y)
        volume := by
      have h1 : Integrable (fun y : ℝ ↦ (csKernel s x y : ℂ) * ψ y) volume := by
        refine hintx.congr ?_
        filter_upwards [hKx, ψ.coeFn_toLp 2 volume] with y h1 h2; rw [h1, h2]
      simpa only [mul_assoc] using h1.const_mul (starRingEnd ℂ (φ x))
    rw [add_comm, setIntegral_congr_set Iio_ae_eq_Iic,
      ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_y.integrableOn hint_y.integrableOn,
      Set.Iic_union_Ioi, Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [ψ.coeFn_toLp 2 volume] with y hy; rw [hy]
  rw [integral_congr_ae hcomb, MeasureTheory.inner_hilbertSchmidtIntegralCLM_right,
    integral_prod _ (MeasureTheory.integrable_conj_mul_kernel_mul (csKernelL2 s hs) v u)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (coeFn_csKernelL2 s hs)] with x hx
  exact integral_congr_ae (hx.mono fun y hy ↦ by dsimp only; rw [hy])

/-- **Lemma `lem:intkernel`**: for $s > 0$, the commutator
$C_s = i[\arctan(P/s), \arctan(Q/s)]$ is the Hilbert--Schmidt integral operator on
$L^2(\mathbb{R})$ with integral kernel `csKernel s`. -/
theorem commutatorCs_eq_hilbertSchmidtIntegralCLM {s : ℝ} (hs : 0 < s) :
    commutatorCs s = MeasureTheory.hilbertSchmidtIntegralCLM (csKernelL2 s hs) := by
  let T := MeasureTheory.hilbertSchmidtIntegralCLM (csKernelL2 s hs)
  have h_uv : ∀ u v : Lp ℂ 2 (volume : Measure ℝ), ⟪u, commutatorCs s v⟫_ℂ = ⟪u, T v⟫_ℂ := by
    intro u v
    have h_φv : ∀ φ : SchwartzMap ℝ ℂ, ⟪φ.toLp 2, commutatorCs s v⟫_ℂ = ⟪φ.toLp 2, T v⟫_ℂ :=
      fun φ ↦ DenseRange.induction_on
        (p := fun w ↦ ⟪φ.toLp 2, commutatorCs s w⟫_ℂ = ⟪φ.toLp 2, T w⟫_ℂ)
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
        (isClosed_eq (continuous_const.inner (commutatorCs s).continuous)
          (continuous_const.inner T.continuous))
        (inner_commutatorCs_schwartz hs φ)
    exact DenseRange.induction_on
      (p := fun w ↦ ⟪w, commutatorCs s v⟫_ℂ = ⟪w, T v⟫_ℂ)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      h_φv
  ext1 v; exact ext_inner_left ℂ fun u ↦ h_uv u v

/-- Almost-everywhere integral action of `commutatorCs s` for `0 < s`. -/
theorem coeFn_commutatorCs {s : ℝ} (hs : 0 < s) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (commutatorCs s u : ℝ → ℂ) =ᵐ[volume] fun x ↦ ∫ y, (csKernel s x y : ℂ) * u y := by
  rw [commutatorCs_eq_hilbertSchmidtIntegralCLM hs]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (csKernelL2 s hs) u,
    Measure.ae_ae_of_ae_prod (coeFn_csKernelL2 s hs)] with x hx hK
  rw [hx]; exact integral_congr_ae (hK.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Inner-product pairing formula $\langle u, C_s v \rangle_{L^2(\mathbb{R})}$ for `0 < s`. -/
theorem inner_commutatorCs_right {s : ℝ} (hs : 0 < s) (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪u, commutatorCs s v⟫_ℂ =
      ∫ p : ℝ × ℝ, starRingEnd ℂ (u p.1) * (csKernel s p.1 p.2 : ℂ) * v p.2
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rw [commutatorCs_eq_hilbertSchmidtIntegralCLM hs,
    MeasureTheory.inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_csKernelL2 s hs] with p hp; rw [hp]

end IntegralKernelTheorem

end Papers.arxiv_2608_07805
