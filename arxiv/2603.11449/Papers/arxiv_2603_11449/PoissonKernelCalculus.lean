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

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2603_11449.KernelBounds
public import Papers.arxiv_2603_11449.Operators

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Papers.arxiv_2603_11449.Preliminaries
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Poisson-Type Integral Calculus, Harmonicity, Series Expansion, and Boundary Convergence

Calculus of the $(\alpha,\beta)$-harmonic integral $K_{\alpha,\beta}[f]$ on $\mathbb{D}$:
1. `poissonIntegralAB`, `circleProbMeasure` expression, $L^1$ integrability, linearity, and
   pointwise norm bounds.
2. Real analyticity (`contDiffOn_poissonIntegralAB`), Wirtinger differentiation under the
   integral sign, and $(\alpha,\beta)$-harmonicity (`poissonIntegralAB_isAlphaBetaHarmonic`).
3. `circleFourierCoeff`, hypergeometric mode series (`hasSum_uKernel_mode`,
   `circleFourierCoeff_uKernel_nat`, `circleFourierCoeff_uKernel_neg`), evaluation at $1$, and
   full mode series (`poissonIntegralAB_hasSum`).
4. Kernel $L^1$ bound, radial limit at $1$, uniform boundary convergence
   (`poissonIntegralAB_tendstoUniformlyOnCircle`), and Dirichlet solution.

## Main declarations

* `poissonIntegralAB`, `poissonIntegralAB_def`, `poissonIntegralAB_eq_circleProbMeasure`,
  `norm_poissonIntegralAB_le`, `contDiffOn_poissonIntegralAB`, `wirtingerDz_poissonIntegralAB`,
  `wirtingerDbar_poissonIntegralAB`, `iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB`,
  `poissonIntegralAB_isAlphaBetaHarmonic`.
* `circleFourierCoeff`, `hasSum_uKernel_mode`, `circleFourierCoeff_uKernel_nat`,
  `circleFourierCoeff_uKernel_neg`, `poissonIntegralAB_const_one`, `poissonIntegralAB_hasSum`,
  `poissonIntegralAB_tendstoUniformlyOnCircle`, `poissonIntegralAB_solvesAlphaBetaDirichlet`.

## Source correspondence

* `Integral_means_2026__3.12_.tex` (`arXiv:2603.11449`):
  $(\alpha,\beta)$-harmonic Poisson-type integral calculus, mode expansion, and Dirichlet boundary
  convergence on $\mathbb{D}$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_11449

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate ContDiff ENNReal Interval Nat Real

/-! ### 1. The $(\alpha,\beta)$-Poisson Integral -/

section PoissonIntegral

/-- The $(\alpha,\beta)$-harmonic Poisson-type integral
$K_{\alpha,\beta}[f](z) = \frac{1}{2\pi} \int_0^{2\pi}
K_{\alpha,\beta}(z e^{-it}) f(e^{it})\,dt$. -/
def poissonIntegralAB (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
    poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
      f (Complex.exp ((t : ℂ) * Complex.I))

/-- Defining formula for `poissonIntegralAB`. -/
theorem poissonIntegralAB_def (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    poissonIntegralAB α β f z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
          f (Complex.exp ((t : ℂ) * Complex.I)) := rfl

/-- Expression of `poissonIntegralAB` as an integral with respect to `circleProbMeasure`. -/
theorem poissonIntegralAB_eq_circleProbMeasure (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    poissonIntegralAB α β f z =
      ∫ t, poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
        f (Complex.exp ((t : ℂ) * Complex.I)) ∂circleProbMeasure := by
  rw [poissonIntegralAB_def, integral_circleProbMeasure]

private lemma norm_exp_neg_ofReal_mul_I (t : ℝ) : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
  simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-t)

private lemma star_exp_ofReal_mul_I (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-(t : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma star_exp_neg_ofReal_mul_I (t : ℝ) :
    star (Complex.exp (-(t : ℂ) * Complex.I)) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [← star_exp_ofReal_mul_I t, star_star]

private lemma intervalIntegrable_of_memCircleLp {f : ℂ → ℂ} (hf : MemCircleLp f 1) :
    IntervalIntegrable (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) :=
  integrable_circleProbMeasure_iff.mp (memLp_one_iff_integrable.mp ((memCircleLp_iff).mp hf))

private lemma aesm_uIoc_of_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IntervalIntegrable g volume 0 (2 * Real.pi)) :
    AEStronglyMeasurable g (volume.restrict (Ι 0 (2 * Real.pi))) := by
  rw [uIoc_of_le Real.two_pi_pos.le]; exact hg.1.aestronglyMeasurable

private lemma continuous_poissonKernelAB_mul_exp (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous (fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I))) := by
  refine (contDiffOn_poissonKernelAB α β).continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_
  rw [mem_ball_zero_iff, norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]; exact hz

/-- For $f \in L^1(\mathbb{T})$ and $|z| < 1$, the Poisson integrand
$t \mapsto K_{\alpha,\beta}(z e^{-it}) f(e^{it})$ is interval integrable on $[0, 2\pi]$. -/
theorem intervalIntegrable_poissonKernelAB_mul (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    IntervalIntegrable (fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
      f (Complex.exp ((t : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
  (intervalIntegrable_of_memCircleLp hf).continuousOn_mul
    (continuous_poissonKernelAB_mul_exp α β hz).continuousOn

@[simp]
theorem poissonIntegralAB_zero (α β z : ℂ) : poissonIntegralAB α β 0 z = 0 := by
  simp [poissonIntegralAB_def]

theorem poissonIntegralAB_const_mul (α β c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    poissonIntegralAB α β (fun ζ ↦ c * f ζ) z = c * poissonIntegralAB α β f z := by
  rw [poissonIntegralAB_def, poissonIntegralAB_def,
    show (fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
        (c * f (Complex.exp ((t : ℂ) * Complex.I)))) = fun t : ℝ ↦
      c * (poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
        f (Complex.exp ((t : ℂ) * Complex.I))) from (funext fun t ↦ by ring),
    intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]; ring

@[simp]
theorem poissonIntegralAB_neg (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    poissonIntegralAB α β (-f) z = -poissonIntegralAB α β f z := by
  rw [show (-f) = fun ζ ↦ (-1 : ℂ) * f ζ from (funext fun ζ ↦ by simp),
    poissonIntegralAB_const_mul]; ring

theorem poissonIntegralAB_add (α β : ℂ) {f g : ℂ → ℂ} (hf : MemCircleLp f 1)
    (hg : MemCircleLp g 1) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonIntegralAB α β (fun ζ ↦ f ζ + g ζ) z =
      poissonIntegralAB α β f z + poissonIntegralAB α β g z := by
  rw [poissonIntegralAB_def, poissonIntegralAB_def, poissonIntegralAB_def,
    show (fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
        (f (Complex.exp ((t : ℂ) * Complex.I)) + g (Complex.exp ((t : ℂ) * Complex.I)))) =
      fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
          f (Complex.exp ((t : ℂ) * Complex.I)) +
        poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
          g (Complex.exp ((t : ℂ) * Complex.I)) from (funext fun t ↦ by ring),
    intervalIntegral.integral_add (intervalIntegrable_poissonKernelAB_mul α β hf hz)
      (intervalIntegrable_poissonKernelAB_mul α β hg hz), smul_add]

theorem poissonIntegralAB_sub (α β : ℂ) {f g : ℂ → ℂ} (hf : MemCircleLp f 1)
    (hg : MemCircleLp g 1) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonIntegralAB α β (fun ζ ↦ f ζ - g ζ) z =
      poissonIntegralAB α β f z - poissonIntegralAB α β g z := by
  have hg_neg : MemCircleLp (-g) 1 := by rw [memCircleLp_iff] at hg ⊢; exact hg.neg
  rw [show (fun ζ ↦ f ζ - g ζ) = fun ζ ↦ f ζ + (-g) ζ from (funext fun _ ↦ sub_eq_add_neg _ _),
    poissonIntegralAB_add α β hf hg_neg hz, poissonIntegralAB_neg, sub_eq_add_neg]

theorem poissonIntegralAB_congr_sphere (α β : ℂ) {f g : ℂ → ℂ}
    (h : Set.EqOn f g (Metric.sphere 0 1)) (z : ℂ) :
    poissonIntegralAB α β f z = poissonIntegralAB α β g z := by
  rw [poissonIntegralAB_def, poissonIntegralAB_def]
  exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
    rw [h (by simp : Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1)])

/-- Pointwise modulus bound for `poissonIntegralAB` in terms of the integral of `‖K‖ * ‖f‖`. -/
theorem norm_poissonIntegralAB_le (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ‖poissonIntegralAB α β f z‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ‖poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I))‖ *
          ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ := by
  rw [poissonIntegralAB_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  simpa only [norm_mul] using intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ ↦ poissonKernelAB α β (z * Complex.exp (-(t : ℂ) * Complex.I)) *
      f (Complex.exp ((t : ℂ) * Complex.I))) Real.two_pi_pos.le

end PoissonIntegral

/-! ### 2. Real Analyticity, Wirtinger Differentiation, and $(\alpha,\beta)$-Harmonicity -/

section RegularityAndHarmonicity

private noncomputable def complexifyC : ℂ →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod (Complex.ofRealCLM.comp Complex.imCLM)

private lemma complexifyC_apply (z : ℂ) : complexifyC z = ((z.re : ℂ), (z.im : ℂ)) := rfl

private noncomputable def complexUKernel (α β : ℂ) (q : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  (1 - (q.1.1 ^ 2 + q.1.2 ^ 2)) ^ (α + β + 1) /
    ((1 - (q.1.1 + Complex.I * q.1.2) * q.2.2) ^ (α + 1) *
      (1 - (q.1.1 - Complex.I * q.1.2) * q.2.1) ^ (β + 1))

private lemma complexUKernel_complexify (α β z : ℂ) (t : ℝ) :
    complexUKernel α β (complexifyC z,
      (Complex.exp ((t : ℂ) * Complex.I), Complex.exp (-(t : ℂ) * Complex.I))) =
      uKernel α β (z * Complex.exp (-(t : ℂ) * Complex.I)) := by
  have hz_norm : ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) =
      ((‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, ← sq, ← sq]; push_cast; rfl
  rw [complexUKernel, uKernel_def, complexifyC_apply]; dsimp only
  rw [hz_norm, show (z.re : ℂ) + Complex.I * (z.im : ℂ) = z from
      (by rw [mul_comm Complex.I]; exact Complex.re_add_im z),
    show (z.re : ℂ) - Complex.I * (z.im : ℂ) = star z from (by apply Complex.ext <;> simp),
    ← Complex.ofReal_one, ← Complex.ofReal_sub, star_mul, star_exp_neg_ofReal_mul_I,
    mul_comm (Complex.exp _)]

private lemma analyticAt_complexUKernel (α β : ℂ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    {y : ℂ × ℂ} (hy : y ∈ Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) :
    AnalyticAt ℂ (complexUKernel α β) (complexifyC z₀, y) := by
  have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp hy.1
  have hy2 : ‖y.2‖ = 1 := mem_sphere_zero_iff_norm.mp hy.2
  have hsD : 1 - ((z₀.re : ℂ) ^ 2 + (z₀.im : ℂ) ^ 2) ∈ Complex.slitPlane := by
    rw [show ((z₀.re : ℂ) ^ 2 + (z₀.im : ℂ) ^ 2) = ((‖z₀‖ ^ 2 : ℝ) : ℂ) from
        (by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]; push_cast; rfl),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact one_sub_norm_sq_mem_slitPlane hz₀
  have hs1 : 1 - ((z₀.re : ℂ) + Complex.I * (z₀.im : ℂ)) * y.2 ∈ Complex.slitPlane := by
    rw [show (z₀.re : ℂ) + Complex.I * (z₀.im : ℂ) = z₀ from
      (by rw [mul_comm Complex.I]; exact Complex.re_add_im z₀)]
    exact one_sub_mem_slitPlane (by simpa [norm_mul, hy2] using hz₀)
  have hs2 : 1 - ((z₀.re : ℂ) - Complex.I * (z₀.im : ℂ)) * y.1 ∈ Complex.slitPlane := by
    rw [show (z₀.re : ℂ) - Complex.I * (z₀.im : ℂ) = star z₀ from (by apply Complex.ext <;> simp)]
    exact one_sub_mem_slitPlane (by simpa [norm_mul, norm_star, hy1] using hz₀)
  let F := ContinuousLinearMap.fst ℂ ℂ ℂ; let S := ContinuousLinearMap.snd ℂ ℂ ℂ
  let L := ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)
  let R := ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)
  have hnum : AnalyticAt ℂ (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      (1 - (q.1.1 ^ 2 + q.1.2 ^ 2)) ^ (α + β + 1)) (complexifyC z₀, y) :=
    (analyticAt_const.sub (((F.comp L).analyticAt _ |>.pow 2).add
      ((S.comp L).analyticAt _ |>.pow 2))).cpow analyticAt_const hsD
  have hd1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      (1 - (q.1.1 + Complex.I * q.1.2) * q.2.2) ^ (α + 1)) (complexifyC z₀, y) :=
    (analyticAt_const.sub ((((F.comp L).analyticAt _).add
      (analyticAt_const.mul ((S.comp L).analyticAt _))).mul
        ((S.comp R).analyticAt _))).cpow analyticAt_const hs1
  have hd2 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦
      (1 - (q.1.1 - Complex.I * q.1.2) * q.2.1) ^ (β + 1)) (complexifyC z₀, y) :=
    (analyticAt_const.sub ((((F.comp L).analyticAt _).sub
      (analyticAt_const.mul ((S.comp L).analyticAt _))).mul
        ((F.comp R).analyticAt _))).cpow analyticAt_const hs2
  exact hnum.div (hd1.mul hd2) (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs1)))
    (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hs2))))

/-- For any $f \in L^1(\mathbb{T})$, the Poisson-type integral $K_{\alpha,\beta}[f]$ is real
analytic ($C^\omega$, i.e. `ContDiffOn ℝ ⊤`) on the open unit disk $\mathbb{D}$. -/
theorem contDiffOn_poissonIntegralAB (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1) :
    ContDiffOn ℝ ⊤ (poissonIntegralAB α β f) (Metric.ball 0 1) := by
  have hg : Integrable (fun t : ℝ ↦ f (Complex.exp ((t : ℂ) * Complex.I))) circleProbMeasure :=
    memLp_one_iff_integrable.mp (memCircleLp_iff.mp hf)
  let ψ : ℝ → ℂ × ℂ := fun t ↦
    (Complex.exp ((t : ℂ) * Complex.I), Complex.exp (-(t : ℂ) * Complex.I))
  let F : (ℂ × ℂ) → ℂ := fun q ↦ poissonNormConst α β *
    ∫ t : ℝ, f (Complex.exp ((t : ℂ) * Complex.I)) • complexUKernel α β (q, ψ t)
      ∂circleProbMeasure
  have hF_eq : ∀ z : ℂ, poissonIntegralAB α β f z = F (complexifyC z) := fun z ↦ by
    rw [poissonIntegralAB_eq_circleProbMeasure]
    simp only [F, poissonKernelAB_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul, complexUKernel_complexify]; ring
  have h_an : AnalyticOnNhd ℝ (poissonIntegralAB α β f) (Metric.ball 0 1) := fun z₀ hz₀ ↦ by
    have hF_an : AnalyticAt ℂ F (complexifyC z₀) := analyticAt_const.mul <|
      TauCeti.analyticAt_integral_smul ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1))
        (by fun_prop) (fun t ↦ by
          simp only [ψ, mem_prod, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I, true_and]
          exact norm_exp_neg_ofReal_mul_I t)
        (fun y hy ↦ analyticAt_complexUKernel α β (mem_ball_zero_iff.mp hz₀) hy) hg
    exact ((hF_an.restrictScalars).comp (complexifyC.analyticAt z₀)).congr
      (Eventually.of_forall fun z ↦ (hF_eq z).symm)
  exact h_an.contDiffOn_of_completeSpace

private lemma continuousOn_fderiv_partial {G : ℂ × ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℝ (fun w ↦ G (w, p.2)) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) :=
  ((by simpa using hG : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) G _).fderiv_partial_of_isOpen
    (isOpen_ball.prod isOpen_univ)).continuousOn

private lemma hasFDerivAt_integral_of_contDiffOn_mul {G : ℂ × ℝ → ℂ} {ψ : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    HasFDerivAt (fun z ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t)
      ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        ψ t • fderiv ℝ (fun w ↦ G (w, t)) z₀) z₀ := by
  let W : Set (ℂ × ℝ) := Metric.ball (0 : ℂ) 1 ×ˢ Set.univ
  let D : ℂ × ℝ → ℂ →L[ℝ] ℂ := fun p ↦ fderiv ℝ (fun w ↦ G (w, p.2)) p.1
  let δ : ℝ := (1 - ‖z₀‖) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hK_sub : Metric.closedBall z₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ W := fun ⟨z, t⟩ ⟨hz, _⟩ ↦
    ⟨mem_ball_zero_iff.mpr <| by
      rw [mem_closedBall, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      dsimp [δ] at hz; linarith, mem_univ t⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn
    ((continuousOn_fderiv_partial hG).mono hK_sub)
  have hG_slice : ∀ z ∈ Metric.ball (0 : ℂ) 1, Continuous (fun t : ℝ ↦ G (z, t)) := fun z hz ↦
    hG.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun t ↦ ⟨hz, mem_univ t⟩
  have hψ_meas := aesm_uIoc_of_intervalIntegrable hψ
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun t : ℝ ↦ G (z, t) * ψ t)
      (volume.restrict (Ι 0 (2 * Real.pi))) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀)] with z hz
    exact (hG_slice z hz).aestronglyMeasurable.mul hψ_meas
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ ψ t • D (z₀, t))
      (volume.restrict (Ι 0 (2 * Real.pi))) := by
    change AEStronglyMeasurable (ψ • fun t : ℝ ↦ D (z₀, t)) _
    exact hψ_meas.smul ((continuousOn_fderiv_partial hG).comp_continuous
      (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨mem_ball_zero_iff.mpr hz₀, mem_univ t⟩).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ z ∈ Metric.ball z₀ δ,
      ‖ψ t • D (z, t)‖ ≤ C * ‖ψ t‖ := ae_of_all _ fun t ht z hz ↦ by
    rw [uIoc_of_le Real.two_pi_pos.le] at ht; rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hC (z, t) ⟨ball_subset_closedBall hz, Set.Ioc_subset_Icc_self ht⟩) (norm_nonneg _)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) (2 * Real.pi) → ∀ z ∈ Metric.ball z₀ δ,
      HasFDerivAt (fun w ↦ G (w, t) * ψ t) (ψ t • D (z, t)) z := ae_of_all _ fun t ht z hz ↦ by
    rw [uIoc_of_le Real.two_pi_pos.le] at ht
    have hmem : (z, t) ∈ W := hK_sub ⟨ball_subset_closedBall hz, Set.Ioc_subset_Icc_self ht⟩
    have hG_at : DifferentiableAt ℝ (fun w ↦ G (w, t)) z :=
      ((hG.differentiableOn one_ne_zero (z, t) hmem).differentiableAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const t))
    rw [show (fun w ↦ G (w, t) * ψ t) = fun w ↦ ψ t • G (w, t) from
      (funext fun w ↦ by rw [smul_eq_mul, mul_comm])]
    exact hG_at.hasFDerivAt.const_smul (ψ t)
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z₀ hδ) hF_meas
    (hψ.continuousOn_mul (hG_slice z₀ (mem_ball_zero_iff.mpr hz₀)).continuousOn) hF'_meas
    h_bound (hψ.norm.const_mul C) h_diff).const_smul (2 * Real.pi)⁻¹

private lemma fderiv_integral_of_contDiffOn_mul_apply {G : ℂ × ℝ → ℂ} {ψ : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (v : ℂ) :
    fderiv ℝ (fun z ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t) z₀ v =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        fderiv ℝ (fun w ↦ G (w, t)) z₀ v * ψ t := by
  have hD := hasFDerivAt_integral_of_contDiffOn_mul hG hψ hz₀
  have hD_cont : Continuous (fun t : ℝ ↦ fderiv ℝ (fun w ↦ G (w, t)) z₀) :=
    (continuousOn_fderiv_partial hG).comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨mem_ball_zero_iff.mpr hz₀, mem_univ t⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_cont.continuousOn
  have hint : IntervalIntegrable (fun t : ℝ ↦ ψ t • fderiv ℝ (fun w ↦ G (w, t)) z₀)
      volume 0 (2 * Real.pi) := by
    refine (hψ.norm.const_mul C).mono_fun' (by
      change AEStronglyMeasurable (ψ • fun t : ℝ ↦ fderiv ℝ (fun w ↦ G (w, t)) z₀) _
      exact (aesm_uIoc_of_intervalIntegrable hψ).smul hD_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le Real.two_pi_pos.le] at ht; rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t (Set.Ioc_subset_Icc_self ht)) (norm_nonneg _)
  rw [hD.fderiv, smul_apply]
  change (2 * Real.pi)⁻¹ • (ContinuousLinearMap.apply ℝ ℂ v)
      (∫ t in (0 : ℝ)..2 * Real.pi, ψ t • fderiv ℝ (fun w ↦ G (w, t)) z₀) = _
  rw [← (ContinuousLinearMap.apply ℝ ℂ v).intervalIntegral_comp_comm hint]
  simp [ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm]

private lemma wirtinger_integral_of_contDiffOn_aux {G : ℂ × ℝ → ℂ} {ψ : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (s : ℂ) :
    (2 : ℂ)⁻¹ • (fderiv ℝ (fun z ↦ (2 * Real.pi)⁻¹ •
        ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t) z₀ 1 +
      s • fderiv ℝ (fun z ↦ (2 * Real.pi)⁻¹ •
        ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t) z₀ (Complex.I • 1)) =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ G (w, t)) z₀ 1 +
          s • fderiv ℝ (fun w ↦ G (w, t)) z₀ (Complex.I • 1))) * ψ t := by
  have hint_ev : ∀ v : ℂ, IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (fun w ↦ G (w, t)) z₀ v * ψ t) volume 0 (2 * Real.pi) := fun v ↦
    hψ.continuousOn_mul (((continuousOn_fderiv_partial hG).clm_apply
      continuousOn_const).comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨mem_ball_zero_iff.mpr hz₀, mem_univ t⟩).continuousOn
  rw [fderiv_integral_of_contDiffOn_mul_apply hG hψ hz₀ 1,
    fderiv_integral_of_contDiffOn_mul_apply hG hψ hz₀ (Complex.I • 1)]
  conv_rhs =>
    rw [show (fun t : ℝ ↦ ((2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ G (w, t)) z₀ 1 +
        s • fderiv ℝ (fun w ↦ G (w, t)) z₀ (Complex.I • 1))) * ψ t) =
        fun t : ℝ ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ G (w, t)) z₀ 1 * ψ t +
          s • (fderiv ℝ (fun w ↦ G (w, t)) z₀ (Complex.I • 1) * ψ t)) from
        (funext fun t ↦ by simp only [smul_eq_mul]; ring),
      intervalIntegral.integral_smul, intervalIntegral.integral_add (hint_ev 1)
        (by simpa only [smul_eq_mul] using (hint_ev (Complex.I • 1)).const_mul s),
      intervalIntegral.integral_smul s]
  simp only [smul_eq_mul, Complex.real_smul]; ring

private lemma wirtingerDz_integral_of_contDiffOn {G : ℂ × ℝ → ℂ} {ψ : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    wirtingerDz (fun z ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t) z₀ =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        wirtingerDz (fun w ↦ G (w, t)) z₀ * ψ t := by
  simpa only [wirtingerDz_def, TauCeti.wirtingerDeriv_apply, neg_smul, ← sub_eq_add_neg] using
    wirtinger_integral_of_contDiffOn_aux hG hψ hz₀ (-Complex.I)

private lemma wirtingerDbar_integral_of_contDiffOn {G : ℂ × ℝ → ℂ} {ψ : ℝ → ℂ}
    (hG : ContDiffOn ℝ 1 G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ))
    (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    wirtingerDbar (fun z ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, G (z, t) * ψ t) z₀ =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        wirtingerDbar (fun w ↦ G (w, t)) z₀ * ψ t := by
  simpa only [wirtingerDbar_def, TauCeti.conjWirtingerDeriv_apply] using
    wirtinger_integral_of_contDiffOn_aux hG hψ hz₀ Complex.I

private lemma contDiffOn_wirtinger_partial_aux {G : ℂ × ℝ → ℂ}
    (hG : ContDiffOn ℝ ⊤ G (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ)) (s : ℂ) :
    ContDiffOn ℝ ⊤ (fun p : ℂ × ℝ ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ G (w, p.2)) p.1 1 +
      s • fderiv ℝ (fun w ↦ G (w, p.2)) p.1 (Complex.I • 1)))
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := by
  have hf := (by simpa using hG : ContDiffOn ℝ ((⊤ : WithTop ℕ∞) + 1) G _).fderiv_partial_of_isOpen
    (isOpen_ball.prod isOpen_univ)
  exact ((hf.clm_apply contDiffOn_const).add
    ((hf.clm_apply contDiffOn_const).const_smul s)).const_smul (2 : ℂ)⁻¹

private lemma contDiffOn_poissonKernelAB_rot (α β : ℂ) :
    ContDiffOn ℝ ⊤
      (fun p : ℂ × ℝ ↦ poissonKernelAB α β (p.1 * Complex.exp (-(p.2 : ℂ) * Complex.I)))
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := by
  have hexp : ContDiff ℝ ⊤ (fun p : ℂ × ℝ ↦ Complex.exp (-(p.2 : ℂ) * Complex.I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).neg).mul contDiff_const)
  refine (contDiffOn_poissonKernelAB α β).comp (contDiff_fst.mul hexp).contDiffOn fun p hp ↦ ?_
  rw [mem_ball_zero_iff, norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  exact mem_ball_zero_iff.mp hp.1

private lemma contDiffOn_iterWirtinger_poissonKernelAB (α β : ℂ) (k l : ℕ) :
    ContDiffOn ℝ ⊤
      (fun p : ℂ × ℝ ↦ iterWirtingerDz k (iterWirtingerDbar l
        (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I)))) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := by
  have hdbar : ∀ l : ℕ, ContDiffOn ℝ ⊤ (fun p : ℂ × ℝ ↦ iterWirtingerDbar l
      (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I))) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := fun l ↦ by
    induction l with
    | zero => simpa using contDiffOn_poissonKernelAB_rot α β
    | succ l ih =>
      rw [show (fun p : ℂ × ℝ ↦ iterWirtingerDbar (l + 1)
          (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I))) p.1) =
          fun p : ℂ × ℝ ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ iterWirtingerDbar l
            (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(p.2 : ℂ) * Complex.I))) w) p.1 1 +
            Complex.I • fderiv ℝ (fun w ↦ iterWirtingerDbar l
              (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(p.2 : ℂ) * Complex.I))) w)
              p.1 (Complex.I • 1)) from
        (funext fun p ↦ by rw [iterWirtingerDbar_succ, TauCeti.conjWirtingerDeriv_apply])]
      exact contDiffOn_wirtinger_partial_aux ih Complex.I
  induction k with
  | zero => simpa using hdbar l
  | succ k ih =>
    rw [show (fun p : ℂ × ℝ ↦ iterWirtingerDz (k + 1) (iterWirtingerDbar l
        (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I)))) p.1) =
        fun p : ℂ × ℝ ↦ (2 : ℂ)⁻¹ • (fderiv ℝ (fun w ↦ iterWirtingerDz k (iterWirtingerDbar l
          (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(p.2 : ℂ) * Complex.I)))) w) p.1 1 +
          (-Complex.I) • fderiv ℝ (fun w ↦ iterWirtingerDz k (iterWirtingerDbar l
            (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(p.2 : ℂ) * Complex.I)))) w)
            p.1 (Complex.I • 1)) from (funext fun p ↦ by
      rw [iterWirtingerDz_succ, TauCeti.wirtingerDeriv_apply, neg_smul, ← sub_eq_add_neg])]
    exact contDiffOn_wirtinger_partial_aux ih (-Complex.I)

private lemma iterWirtingerDbar_poissonIntegralAB (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    (l : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iterWirtingerDbar l (poissonIntegralAB α β f) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        iterWirtingerDbar l
          (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I))) z *
          f (Complex.exp ((t : ℂ) * Complex.I)) := by
  induction l generalizing z with
  | zero => simp [poissonIntegralAB_def]
  | succ l ih =>
    have hcd : ContDiffOn ℝ 1 (fun p : ℂ × ℝ ↦ iterWirtingerDbar l
        (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I))) p.1)
        (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) := by
      simpa using (contDiffOn_iterWirtinger_poissonKernelAB α β 0 l).of_le le_top
    have hev : iterWirtingerDbar l (poissonIntegralAB α β f) =ᶠ[𝓝 z]
        fun w ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, iterWirtingerDbar l
          (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(t : ℂ) * Complex.I))) w *
          f (Complex.exp ((t : ℂ) * Complex.I)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      exact ih (mem_ball_zero_iff.mp hw)
    rw [iterWirtingerDbar_succ, ← wirtingerDbar_def, wirtingerDbar_congr_nhds hev,
      wirtingerDbar_integral_of_contDiffOn hcd (intervalIntegrable_of_memCircleLp hf) hz]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
      rw [iterWirtingerDbar_succ, ← wirtingerDbar_def])

/-- Higher-order Wirtinger differentiation under the integral sign for `poissonIntegralAB` on the
open unit disk $\mathbb{D}$ when $f \in L^1(\mathbb{T})$. -/
theorem iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB (α β : ℂ) {f : ℂ → ℂ}
    (hf : MemCircleLp f 1) (k l : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f)) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        iterWirtingerDz k (iterWirtingerDbar l
          (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I)))) z *
          f (Complex.exp ((t : ℂ) * Complex.I)) := by
  induction k generalizing z with
  | zero => simpa using iterWirtingerDbar_poissonIntegralAB α β hf l hz
  | succ k ih =>
    have hcd : ContDiffOn ℝ 1 (fun p : ℂ × ℝ ↦ iterWirtingerDz k (iterWirtingerDbar l
        (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(p.2 : ℂ) * Complex.I)))) p.1)
        (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) :=
      (contDiffOn_iterWirtinger_poissonKernelAB α β k l).of_le le_top
    have hev : iterWirtingerDz k (iterWirtingerDbar l (poissonIntegralAB α β f)) =ᶠ[𝓝 z]
        fun w ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
          iterWirtingerDz k (iterWirtingerDbar l
            (fun y ↦ poissonKernelAB α β (y * Complex.exp (-(t : ℂ) * Complex.I)))) w *
            f (Complex.exp ((t : ℂ) * Complex.I)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      exact ih (mem_ball_zero_iff.mp hw)
    rw [iterWirtingerDz_succ, ← wirtingerDz_def, wirtingerDz_congr_nhds hev,
      wirtingerDz_integral_of_contDiffOn hcd (intervalIntegrable_of_memCircleLp hf) hz]
    exact congrArg ((2 * Real.pi)⁻¹ • ·)
      (intervalIntegral.integral_congr fun t _ ↦ by rw [iterWirtingerDz_succ, ← wirtingerDz_def])

private lemma iterWirtingerDz_one (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDz 1 g z = wirtingerDz g z := by
  rw [iterWirtingerDz_succ, show iterWirtingerDz 0 g = g from (funext (iterWirtingerDz_zero g)),
    wirtingerDz_def]

private lemma iterWirtingerDbar_one (g : ℂ → ℂ) (z : ℂ) :
    iterWirtingerDbar 1 g z = wirtingerDbar g z := by
  rw [iterWirtingerDbar_succ,
    show iterWirtingerDbar 0 g = g from funext (iterWirtingerDbar_zero g), wirtingerDbar_def]

/-- First-order holomorphic Wirtinger derivative under the integral sign for `poissonIntegralAB`
on the open unit disk when $f \in L^1(\mathbb{T})$. -/
theorem wirtingerDz_poissonIntegralAB (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    wirtingerDz (poissonIntegralAB α β f) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-(t : ℂ) * Complex.I) *
          TauCeti.wirtingerDeriv (poissonKernelAB α β)
            (z * Complex.exp (-(t : ℂ) * Complex.I)) 1 *
          f (Complex.exp ((t : ℂ) * Complex.I)) := by
  have h := iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf 1 0 hz
  rw [show iterWirtingerDbar 0 (poissonIntegralAB α β f) = poissonIntegralAB α β f from
    funext (iterWirtingerDbar_zero _), iterWirtingerDz_one] at h; rw [h]
  refine congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [show iterWirtingerDbar 0
      (fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I))) =
    fun w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I)) from
    funext (iterWirtingerDbar_zero _), iterWirtingerDz_one, wirtingerDz_def,
    wirtingerDeriv_comp_mul_right_apply_one]

/-- First-order antiholomorphic Wirtinger derivative under the integral sign for `poissonIntegralAB`
on the open unit disk when $f \in L^1(\mathbb{T})$. -/
theorem wirtingerDbar_poissonIntegralAB (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    wirtingerDbar (poissonIntegralAB α β f) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((t : ℂ) * Complex.I) *
          TauCeti.conjWirtingerDeriv (poissonKernelAB α β)
            (z * Complex.exp (-(t : ℂ) * Complex.I)) 1 *
          f (Complex.exp ((t : ℂ) * Complex.I)) := by
  have h := iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf 0 1 hz
  rw [iterWirtingerDz_zero, iterWirtingerDbar_one] at h; rw [h]
  refine congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [iterWirtingerDz_zero, iterWirtingerDbar_one, wirtingerDbar_def,
    conjWirtingerDeriv_comp_mul_right_apply_one, star_exp_neg_ofReal_mul_I]

private lemma linear_comb_four_integral_eq_zero {c₁ c₂ c₃ c₄ : ℂ} {g₁ g₂ g₃ g₄ : ℝ → ℂ}
    (hg₁ : IntervalIntegrable g₁ volume 0 (2 * Real.pi))
    (hg₂ : IntervalIntegrable g₂ volume 0 (2 * Real.pi))
    (hg₃ : IntervalIntegrable g₃ volume 0 (2 * Real.pi))
    (hg₄ : IntervalIntegrable g₄ volume 0 (2 * Real.pi))
    (hzero : ∀ t : ℝ, c₁ * g₁ t + c₂ * g₂ t + c₃ * g₃ t - c₄ * g₄ t = 0) :
    c₁ * (∫ t in (0 : ℝ)..2 * Real.pi, g₁ t) + c₂ * (∫ t in (0 : ℝ)..2 * Real.pi, g₂ t) +
      c₃ * (∫ t in (0 : ℝ)..2 * Real.pi, g₃ t) - c₄ * (∫ t in (0 : ℝ)..2 * Real.pi, g₄ t) = 0 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hg₁.const_mul c₁) (hg₂.const_mul c₂),
    ← intervalIntegral.integral_add ((hg₁.const_mul c₁).add (hg₂.const_mul c₂))
      (hg₃.const_mul c₃),
    ← intervalIntegral.integral_sub
      (((hg₁.const_mul c₁).add (hg₂.const_mul c₂)).add (hg₃.const_mul c₃))
      (hg₄.const_mul c₄)]
  simp [hzero]

/-- For all $\alpha, \beta \in \mathbb{C}$ and $f \in L^1(\mathbb{T})$, the Poisson-type integral
$K_{\alpha,\beta}[f]$ is $(\alpha,\beta)$-harmonic on $\mathbb{D}$. -/
theorem poissonIntegralAB_isAlphaBetaHarmonic (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1) :
    IsAlphaBetaHarmonic α β (poissonIntegralAB α β f) := by
  rw [isAlphaBetaHarmonic_iff]
  refine ⟨(contDiffOn_poissonIntegralAB α β hf).of_le le_top, fun z hz ↦ ?_⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφ := intervalIntegrable_of_memCircleLp hf
  let Kt : ℝ → ℂ → ℂ := fun t w ↦ poissonKernelAB α β (w * Complex.exp (-(t : ℂ) * Complex.I))
  let g₀ : ℝ → ℂ := fun t ↦ Kt t z * f (Complex.exp ((t : ℂ) * Complex.I))
  let g₁ : ℝ → ℂ := fun t ↦ wirtingerDz (Kt t) z * f (Complex.exp ((t : ℂ) * Complex.I))
  let g₂ : ℝ → ℂ := fun t ↦ wirtingerDbar (Kt t) z * f (Complex.exp ((t : ℂ) * Complex.I))
  let g₃ : ℝ → ℂ := fun t ↦
    wirtingerDz (wirtingerDbar (Kt t)) z * f (Complex.exp ((t : ℂ) * Complex.I))
  have hInt : ∀ (k l : ℕ), IntervalIntegrable (fun t : ℝ ↦
      iterWirtingerDz k (iterWirtingerDbar l (Kt t)) z *
        f (Complex.exp ((t : ℂ) * Complex.I))) volume 0 (2 * Real.pi) := fun k l ↦
    hφ.continuousOn_mul ((contDiffOn_iterWirtinger_poissonKernelAB α β
      k l).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun t ↦ ⟨hz, mem_univ t⟩).continuousOn
  have hi₀ : IntervalIntegrable g₀ volume 0 (2 * Real.pi) := hInt 0 0
  have hi₁ : IntervalIntegrable g₁ volume 0 (2 * Real.pi) :=
    (funext fun t ↦ by rw [show iterWirtingerDbar 0 (Kt t) = Kt t from
      (funext (iterWirtingerDbar_zero _)), iterWirtingerDz_one] :
      (fun t : ℝ ↦ iterWirtingerDz 1 (iterWirtingerDbar 0 (Kt t)) z *
        f (Complex.exp ((t : ℂ) * Complex.I))) = g₁) ▸ hInt 1 0
  have hi₂ : IntervalIntegrable g₂ volume 0 (2 * Real.pi) := by
    simpa only [iterWirtingerDz_zero, iterWirtingerDbar_one] using hInt 0 1
  have hi₃ : IntervalIntegrable g₃ volume 0 (2 * Real.pi) :=
    (funext fun t ↦ by rw [iterWirtingerDz_one, show iterWirtingerDbar 1 (Kt t) =
      wirtingerDbar (Kt t) from (funext (iterWirtingerDbar_one (Kt t)))] :
      (fun t : ℝ ↦ iterWirtingerDz 1 (iterWirtingerDbar 1 (Kt t)) z *
        f (Complex.exp ((t : ℂ) * Complex.I))) = g₃) ▸ hInt 1 1
  have h10 : wirtingerDz (poissonIntegralAB α β f) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, g₁ t := by
    have h := iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf 1 0 hzn
    rw [show iterWirtingerDbar 0 (poissonIntegralAB α β f) = poissonIntegralAB α β f from
      (funext (iterWirtingerDbar_zero _)), iterWirtingerDz_one] at h; rw [h]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
      rw [show iterWirtingerDbar 0 (Kt t) = Kt t from (funext (iterWirtingerDbar_zero _)),
        iterWirtingerDz_one])
  have h01 : wirtingerDbar (poissonIntegralAB α β f) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, g₂ t := by
    simpa only [g₂, Kt, iterWirtingerDz_zero, iterWirtingerDbar_one] using
      iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf 0 1 hzn
  have h11 : wirtingerDz (wirtingerDbar (poissonIntegralAB α β f)) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi, g₃ t := by
    have h := iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB α β hf 1 1 hzn
    rw [show iterWirtingerDbar 1 (poissonIntegralAB α β f) =
        wirtingerDbar (poissonIntegralAB α β f) from (funext (iterWirtingerDbar_one _)),
      iterWirtingerDz_one] at h; rw [h]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [g₃, Kt]
      rw [show iterWirtingerDbar 1 (Kt t) = wirtingerDbar (Kt t) from
        (funext (iterWirtingerDbar_one _)), iterWirtingerDz_one])
  rw [deltaAlphaBeta_def, poissonIntegralAB_def, h10, h01, h11]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  change ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (0 : ℝ)..2 * Real.pi, g₃ t) +
    α * z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₁ t) +
    β * star z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₂ t) -
    α * β * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₀ t) = 0
  rw [show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..2 * Real.pi, g₃ t) +
      α * z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₁ t) +
      β * star z * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₂ t) -
      α * β * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, g₀ t) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (∫ t in (0 : ℝ)..2 * Real.pi, g₃ t) +
        α * z * (∫ t in (0 : ℝ)..2 * Real.pi, g₁ t) +
        β * star z * (∫ t in (0 : ℝ)..2 * Real.pi, g₂ t) -
        α * β * (∫ t in (0 : ℝ)..2 * Real.pi, g₀ t)) by ring]
  have hzero := linear_comb_four_integral_eq_zero hi₃ hi₁ hi₂ hi₀ fun t ↦ by
    have hdelta : deltaAlphaBeta α β (Kt t) z = 0 := by
      dsimp [Kt]
      rw [deltaAlphaBeta_comp_mul α β (poissonKernelAB α β) (norm_exp_neg_ofReal_mul_I t) z]
      have hzt : ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]; exact hzn
      rw [show poissonKernelAB α β = fun w ↦ poissonNormConst α β * uKernel α β w from
          (funext (poissonKernelAB_def α β)), deltaAlphaBeta_const_mul, deltaAlphaBeta_def,
        show wirtingerDbar (uKernel α β) = fun w ↦ TauCeti.conjWirtingerDeriv (uKernel α β) w 1
          from (funext (wirtingerDbar_def _))]
      simp only [wirtingerDz_def]
      rw [uKernel_deltaAlphaBeta_eq_zero α β hzt, mul_zero]
    calc ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * g₃ t + α * z * g₁ t + β * star z * g₂ t - α * β * g₀ t
        = deltaAlphaBeta α β (Kt t) z * f (Complex.exp ((t : ℂ) * Complex.I)) := by
          rw [deltaAlphaBeta_def]; dsimp [g₀, g₁, g₂, g₃]; ring
      _ = 0 := by rw [hdelta, zero_mul]
  rw [hzero, mul_zero]

end RegularityAndHarmonicity

/-! ### 3. Circle Fourier Coefficients, Mode Expansion, and Constant Boundary Value -/

section SeriesExpansion

/-- The $k$-th circle Fourier coefficient $\hat{f}(k) = \frac{1}{2\pi} \int_0^{2\pi}
e^{-ikt} f(e^{it})\,dt$ for $k \in \mathbb{Z}$. -/
def circleFourierCoeff (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
    Complex.exp (-(k : ℂ) * t * Complex.I) * f (Complex.exp ((t : ℂ) * Complex.I))

/-- Defining formula for `circleFourierCoeff`. -/
theorem circleFourierCoeff_def (f : ℂ → ℂ) (k : ℤ) :
    circleFourierCoeff f k =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-(k : ℂ) * t * Complex.I) * f (Complex.exp ((t : ℂ) * Complex.I)) := rfl

private lemma integral_exp_int_mul_I_two_pi' (k : ℤ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hne : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (k : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        ring, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

@[simp]
theorem circleFourierCoeff_one (k : ℤ) :
    circleFourierCoeff (fun _ ↦ 1) k = if k = 0 then 1 else 0 := by
  rw [circleFourierCoeff_def,
    show (fun t : ℝ ↦ Complex.exp (-(k : ℂ) * t * Complex.I) * (1 : ℂ)) =
      fun t : ℝ ↦ Complex.exp (((-k : ℤ) : ℂ) * Complex.I * (t : ℂ)) from
      (funext fun t ↦ by push_cast; ring_nf), integral_exp_int_mul_I_two_pi']
  split_ifs with hk1 hk2 hk2
  · rw [Complex.real_smul]; push_cast; field_simp [Real.pi_ne_zero]
  · omega
  · omega
  · simp

theorem norm_circleFourierCoeff_le {f : ℂ → ℂ} (hf : MemCircleLp f 1) (k : ℤ) :
    ‖circleFourierCoeff f k‖ ≤ circleLpNorm f 1 := by
  rw [circleFourierCoeff_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
    show circleLpNorm f 1 = (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..2 * Real.pi, ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ from (by
      rw [memCircleLp_iff] at hf
      simpa using circleLpNorm_eq_integral_rpow (f := f) (p := 1) one_ne_zero (by simp)
        hf.aestronglyMeasurable)]
  refine mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
    Real.two_pi_pos.le).trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_))
    (inv_nonneg.mpr Real.two_pi_pos.le)
  rw [norm_mul, show Complex.exp (-(k : ℂ) * t * Complex.I) =
      Complex.exp ((((-k : ℤ) : ℝ) * t : ℝ) * Complex.I) from (by push_cast; ring_nf),
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma summable_norm_ascPochhammer_mul_pow (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ) * z ^ n‖) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a 1 1).radius :=
    Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a 1 1)
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hz)
  refine ((ordinaryHypergeometricSeries ℂ a 1 1).summable_norm_apply hmem).congr fun n ↦ ?_
  simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, ascPochhammer_eval_one]
  congr 1; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Product-of-series representation of $u_{\alpha,\beta}(z)$ on $|z| < 1$:
$u_{\alpha,\beta}(z) = (1 - |z|^2)^{\alpha+\beta+1}
\bigl(\sum_{j=0}^\infty \frac{(\alpha+1)_j}{j!} z^j\bigr)
\bigl(\sum_{k=0}^\infty \frac{(\beta+1)_k}{k!} \bar{z}^k\bigr)$. -/
theorem uKernel_eq_cpow_mul_tsum_mul_tsum (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    uKernel α β z =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) *
        (∑' j : ℕ, (ascPochhammer ℂ j).eval (α + 1) / (j ! : ℂ) * z ^ j) *
        (∑' k : ℕ, (ascPochhammer ℂ k).eval (β + 1) / (k ! : ℂ) * (star z) ^ k) := by
  rw [(hasSum_one_sub_cpow_neg (α + 1) hz).tsum_eq,
    (hasSum_one_sub_cpow_neg (β + 1) (by simpa [norm_star] using hz)).tsum_eq,
    uKernel_def, div_eq_mul_inv, mul_inv, ← cpow_neg, ← cpow_neg, mul_assoc]

private lemma ascPochhammer_eval_add_nat' (m k : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + k)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ k).eval (a + m) := by
  have h1 : (X + (m : ℂ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℂ) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp

private lemma factorial_add_eq_mul_ascPochhammer (m k : ℕ) :
    (((m + k)! : ℕ) : ℂ) = (m ! : ℂ) * (ascPochhammer ℂ k).eval ((m : ℂ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by ring, Nat.factorial_succ, Nat.cast_mul, ih,
      ascPochhammer_succ_eval]; push_cast; ring

private def modePairEquiv : (ℕ ⊕ ℕ) × ℕ ≃ ℕ × ℕ where
  toFun
    | (Sum.inl m, k) => (m + k, k)
    | (Sum.inr m, j) => (j, j + (m + 1))
  invFun p := if p.2 ≤ p.1 then (Sum.inl (p.1 - p.2), p.2) else (Sum.inr (p.2 - p.1 - 1), p.1)
  left_inv
    | (Sum.inl m, k) => by simp
    | (Sum.inr m, j) => by
      dsimp only; split_ifs with h
      · omega
      · simp
  right_inv p := by
    dsimp only; split_ifs with h
    · simp [Nat.sub_add_cancel h]
    · rcases p with ⟨a, b⟩; dsimp only at *; congr 1; omega

private noncomputable def uKernelProdTerm (α β z : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) *
    (((ascPochhammer ℂ p.1).eval (α + 1) / (p.1 ! : ℂ) * z ^ p.1) *
      ((ascPochhammer ℂ p.2).eval (β + 1) / (p.2 ! : ℂ) * (star z) ^ p.2))

private lemma summable_norm_uKernelProdTerm (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖uKernelProdTerm α β z p‖) := by
  have hprod := (summable_norm_ascPochhammer_mul_pow (α + 1) hz).mul_of_nonneg
    (summable_norm_ascPochhammer_mul_pow (β + 1) (z := star z) (by simpa [norm_star] using hz))
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine (hprod.mul_left ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1)‖).congr fun p ↦ ?_
  simp only [uKernelProdTerm, norm_mul, mul_assoc]

private lemma hasSum_uKernelProdTerm (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ uKernelProdTerm α β z p) (uKernel α β z) := by
  have hz_star : ‖star z‖ < 1 := by simpa [norm_star] using hz
  have h1 := hasSum_one_sub_cpow_neg (α + 1) hz; have h2 := hasSum_one_sub_cpow_neg (β + 1) hz_star
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦
      ((ascPochhammer ℂ p.1).eval (α + 1) / (p.1 ! : ℂ) * z ^ p.1) *
        ((ascPochhammer ℂ p.2).eval (β + 1) / (p.2 ! : ℂ) * (star z) ^ p.2)) :=
    Summable.of_norm (((summable_norm_ascPochhammer_mul_pow (α + 1) hz).mul_of_nonneg
      (summable_norm_ascPochhammer_mul_pow (β + 1) hz_star) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm)
  have hmul := (h1.mul h2 hprod_sum).mul_left (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1))
  rwa [← h1.tsum_eq, ← h2.tsum_eq, ← mul_assoc, ← uKernel_eq_cpow_mul_tsum_mul_tsum α β hz] at hmul

private lemma hasSum_uKernel_inl_fiber (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    HasSum (fun k : ℕ ↦ uKernelProdTerm α β z (m + k, k))
      (((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m) := by
  have hz2_norm : ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z]
  have hc : ∀ n : ℕ, ((m : ℂ) + 1) + n ≠ 0 := fun n ↦ by
    have : (((m + 1 + n : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using this
  have h_eq : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) *
      ordinaryHypergeometric (α + m + 1) (β + 1) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) =
      ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [ordinaryHypergeometric_euler_transform_complex (α + m + 1) (β + 1) hc hz2_norm,
      show ((m : ℂ) + 1) - (α + m + 1) - (β + 1) = -(α + β + 1) by ring,
      show ((m : ℂ) + 1) - (α + m + 1) = -α by ring, show ((m : ℂ) + 1) - (β + 1) = m - β by ring,
      show 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) from
        (by rw [Complex.ofReal_sub, Complex.ofReal_one]), cpow_neg, ← mul_assoc,
      mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl (one_sub_norm_sq_cast_ne_zero hz))), one_mul]
  have hsum := (hasSum_ordinaryHypergeometric (α + m + 1) (β + 1) (m + 1) hz2_norm).mul_left
    (((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) * z ^ m)
  rw [show ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) * z ^ m *
      ordinaryHypergeometric (α + m + 1) (β + 1) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) =
      ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ (α + β + 1) *
          ordinaryHypergeometric (α + m + 1) (β + 1) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ)) * z ^ m
      by ring, h_eq] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hck_ne : (ascPochhammer ℂ k).eval ((m : ℂ) + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
    exact Nat.cast_ne_zero.mpr (by omega)
      (show (((m + 1 + j : ℕ) : ℂ)) = 0 by push_cast; linear_combination hj)
  simp only [uKernelProdTerm, ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_add_nat' m k (α + 1), factorial_add_eq_mul_ascPochhammer m k,
    show α + 1 + (m : ℂ) = α + m + 1 by ring]
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (m + k).factorial_ne_zero, hck_ne]
  rw [show ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z from
    (by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl), mul_pow, pow_add]; ring

private lemma hasSum_uKernel_inr_fiber (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    HasSum (fun j : ℕ ↦ uKernelProdTerm α β z (j, j + (m + 1)))
      (((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
        ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)) := by
  have h := hasSum_uKernel_inl_fiber β α (z := star z) (by simpa [norm_star] using hz) (m + 1)
  rw [norm_star, show (((m + 1 : ℕ) : ℂ)) = (m + 1 : ℂ) by push_cast; rfl] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [uKernelProdTerm, norm_star, star_star]; rw [Nat.add_comm (m + 1) j, add_comm β α]; ring

/-- The hypergeometric mode term for $u_{\alpha,\beta}(z)$ indexed by `ℕ ⊕ ℕ`. -/
noncomputable def uKernelMode (α β z : ℂ) : ℕ ⊕ ℕ → ℂ
  | Sum.inl m =>
      ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m
  | Sum.inr m =>
      ((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
        ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)

/-- The canonical kernel $u_{\alpha,\beta}(z)$ has the absolutely convergent mode series
$\sum_{m=0}^\infty \frac{(\alpha+1)_m}{m!} {}_2F_1(-\alpha, m-\beta; m+1; |z|^2) z^m +
\sum_{m=1}^\infty \frac{(\beta+1)_m}{m!} {}_2F_1(-\beta, m-\alpha; m+1; |z|^2) \bar{z}^m$
on $|z| < 1$. -/
theorem hasSum_uKernel_mode (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (uKernelMode α β z) (uKernel α β z) := by
  refine (modePairEquiv.hasSum_iff.mpr (hasSum_uKernelProdTerm α β hz)).prod_fiberwise fun s ↦ ?_
  cases s with
  | inl m => simpa [modePairEquiv, uKernelMode] using hasSum_uKernel_inl_fiber α β hz m
  | inr m => simpa [modePairEquiv, uKernelMode] using hasSum_uKernel_inr_fiber α β hz m

private lemma summable_norm_uKernelMode (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun s : ℕ ⊕ ℕ ↦ ‖uKernelMode α β z s‖) := by
  have h_norm : Summable (fun q : (ℕ ⊕ ℕ) × ℕ ↦ ‖uKernelProdTerm α β z (modePairEquiv q)‖) :=
    modePairEquiv.summable_iff.mpr (summable_norm_uKernelProdTerm α β hz)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp h_norm).2
  have hfib : HasSum (fun k : ℕ ↦ uKernelProdTerm α β z (modePairEquiv (s, k)))
      (uKernelMode α β z s) := by
    cases s with
    | inl m => simpa [modePairEquiv, uKernelMode] using hasSum_uKernel_inl_fiber α β hz m
    | inr m => simpa [modePairEquiv, uKernelMode] using hasSum_uKernel_inr_fiber α β hz m
  rw [← hfib.tsum_eq]
  exact norm_tsum_le_tsum_norm (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp h_norm).1 s)

theorem uKernel_eq_tsum_add_tsum (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    uKernel α β z =
      (∑' m : ℕ, ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m) +
      (∑' m : ℕ, ((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
        ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)) := by
  have hs := hasSum_uKernel_mode α β hz
  have h1 := (hs.summable.comp_injective Sum.inl_injective).hasSum
  have h2 := (hs.summable.comp_injective Sum.inr_injective).hasSum
  dsimp only [Function.comp_def, uKernelMode] at h1 h2; exact hs.unique (h1.sum h2)

private lemma norm_uKernelMode_mul_exp (α β z : ℂ) (σ t : ℝ) (s : ℕ ⊕ ℕ) :
    ‖uKernelMode α β (z * Complex.exp ((σ * t : ℝ) * Complex.I)) s‖ = ‖uKernelMode α β z s‖ := by
  have hnorm : ‖z * Complex.exp ((σ * t : ℝ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  cases s <;> simp only [uKernelMode, hnorm, norm_mul, norm_pow, norm_star]

private lemma uKernel_star (α β z : ℂ) : uKernel α β (star z) = uKernel β α z := by
  rw [uKernel_def, uKernel_def, norm_star, star_star, add_comm α β,
    mul_comm ((1 - star z) ^ (α + 1))]

private lemma hasSum_integral_uKernelMode_mul (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (σ : ℝ)
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume 0 (2 * Real.pi)) :
    HasSum (fun s : ℕ ⊕ ℕ ↦ (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        uKernelMode α β (z * Complex.exp ((σ * t : ℝ) * Complex.I)) s * ψ t)
      ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        uKernel α β (z * Complex.exp ((σ * t : ℝ) * Complex.I)) * ψ t) := by
  let bound : ℕ ⊕ ℕ → ℝ → ℝ := fun s t ↦ ‖uKernelMode α β z s‖ * ‖ψ t‖
  have hnorm_z : ∀ t : ℝ, ‖z * Complex.exp ((σ * t : ℝ) * Complex.I)‖ = ‖z‖ := fun t ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_meas : ∀ s : ℕ ⊕ ℕ, AEStronglyMeasurable (fun t : ℝ ↦
      uKernelMode α β (z * Complex.exp ((σ * t : ℝ) * Complex.I)) s * ψ t)
      (volume.restrict (Ι 0 (2 * Real.pi))) := fun s ↦ by
    have hcont : Continuous (fun t : ℝ ↦
        uKernelMode α β (z * Complex.exp ((σ * t : ℝ) * Complex.I)) s) := by
      cases s <;> (simp only [uKernelMode, hnorm_z]; fun_prop)
    exact hcont.aestronglyMeasurable.mul (aesm_uIoc_of_intervalIntegrable hψ)
  have h_int_bound :
      IntervalIntegrable (fun t : ℝ ↦ ∑' s : ℕ ⊕ ℕ, bound s t) volume 0 (2 * Real.pi) := by
    rw [show (fun t : ℝ ↦ ∑' s : ℕ ⊕ ℕ, bound s t) =
      fun t : ℝ ↦ (∑' s : ℕ ⊕ ℕ, ‖uKernelMode α β z s‖) * ‖ψ t‖ from
      (funext fun t ↦ tsum_mul_right)]
    exact hψ.norm.const_mul _
  exact (intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas
    (fun s ↦ ae_of_all _ fun t _ ↦ by simp only [bound, norm_mul, norm_uKernelMode_mul_exp, le_rfl])
    (ae_of_all _ fun t _ ↦ (summable_norm_uKernelMode α β hz).mul_right ‖ψ t‖) h_int_bound
    (ae_of_all _ fun t _ ↦
      (hasSum_uKernel_mode α β (by rw [hnorm_z]; exact hz)).mul_right (ψ t))).const_smul
    (2 * Real.pi)⁻¹

/-- The $m$-th ($m \ge 0$) angular Fourier coefficient of
$\zeta \mapsto u_{\alpha,\beta}(r \zeta)$ on $\mathbb{T}$ for $|r| < 1$. -/
theorem circleFourierCoeff_uKernel_nat (α β : ℂ) {r : ℝ} (hr : |r| < 1) (m : ℕ) :
    circleFourierCoeff (fun ζ ↦ uKernel α β ((r : ℂ) * ζ)) (m : ℤ) =
      ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) * (r : ℂ) ^ m *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((r ^ 2 : ℝ) : ℂ) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  have hsum := hasSum_integral_uKernelMode_mul α β hr_norm 1
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I)).intervalIntegrable 0 (2 * Real.pi))
  have hnorm_sq : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ ^ 2 = r ^ 2 := fun t ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have heval : ∀ s : ℕ ⊕ ℕ, (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
      uKernelMode α β ((r : ℂ) * Complex.exp (((1 * t : ℝ) : ℂ) * Complex.I)) s *
        Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I) =
      if s = Sum.inl m then ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) * (r : ℂ) ^ m *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((r ^ 2 : ℝ) : ℂ)
      else 0 := fun s ↦ by
    cases s with
    | inl n =>
      have hfun : (fun t : ℝ ↦
          uKernelMode α β ((r : ℂ) * Complex.exp (((1 * t : ℝ) : ℂ) * Complex.I))
            (Sum.inl n) * Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I)) = fun t : ℝ ↦
          (((ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ)) * (r : ℂ) ^ n *
            ordinaryHypergeometric (-α) (n - β) (n + 1) ((r ^ 2 : ℝ) : ℂ)) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
        ext t; simp only [uKernelMode, one_mul, mul_pow, ← Complex.exp_nat_mul]; rw [hnorm_sq t]
        rw [← show Complex.exp ((n : ℂ) * ((t : ℂ) * Complex.I)) *
            Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I) =
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) from
          (by rw [← Complex.exp_add]; congr 1; push_cast; ring)]; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp_int_mul_I_two_pi']
      by_cases hnm : n = m
      · subst hnm; simp only [sub_self, ↓reduceIte, Complex.real_smul]
        push_cast; field_simp [Real.pi_ne_zero]
      · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [show (if (n : ℤ) - (m : ℤ) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp [hnm]
    | inr n =>
      have hfun : (fun t : ℝ ↦
          uKernelMode α β ((r : ℂ) * Complex.exp (((1 * t : ℝ) : ℂ) * Complex.I))
            (Sum.inr n) * Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I)) = fun t : ℝ ↦
          (((ascPochhammer ℂ (n + 1)).eval (β + 1) / ((n + 1)! : ℂ)) * (r : ℂ) ^ (n + 1) *
            ordinaryHypergeometric (-β) ((n + 1 : ℂ) - α) ((n + 1 : ℂ) + 1)
              ((r ^ 2 : ℝ) : ℂ)) *
            Complex.exp (((-((m : ℤ) + (n : ℤ) + 1) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
        ext t; simp only [uKernelMode, one_mul]
        rw [hnorm_sq t, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          star_exp_ofReal_mul_I, mul_pow, ← Complex.exp_nat_mul]
        rw [← show Complex.exp (((n + 1 : ℕ) : ℂ) * (-(t : ℂ) * Complex.I)) *
            Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I) =
            Complex.exp (((-((m : ℤ) + (n : ℤ) + 1) : ℤ) : ℂ) * Complex.I * (t : ℂ)) from
          (by rw [← Complex.exp_add]; congr 1; push_cast; ring)]; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp_int_mul_I_two_pi']
      have hne : -((m : ℤ) + (n : ℤ) + 1) ≠ 0 := by omega
      rw [show (if -((m : ℤ) + (n : ℤ) + 1) = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) = 0 from
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp
  have hsingle := (hasSum_single (Sum.inl m) fun s hs ↦ by
    rw [heval s]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs).unique hsum
  rw [heval (Sum.inl m)] at hsingle; simp only [↓reduceIte] at hsingle
  rw [circleFourierCoeff_def, hsingle]
  exact congrArg ((2 * Real.pi)⁻¹ • ·)
    (intervalIntegral.integral_congr fun t _ ↦ by simp [mul_comm])

/-- The $(-m)$-th ($m \ge 0$) angular Fourier coefficient of
$\zeta \mapsto u_{\alpha,\beta}(r \zeta)$ on $\mathbb{T}$ for $|r| < 1$. -/
theorem circleFourierCoeff_uKernel_neg (α β : ℂ) {r : ℝ} (hr : |r| < 1) (m : ℕ) :
    circleFourierCoeff (fun ζ ↦ uKernel α β ((r : ℂ) * ζ)) (-(m : ℤ)) =
      ((ascPochhammer ℂ m).eval (β + 1) / (m ! : ℂ)) * (r : ℂ) ^ m *
        ordinaryHypergeometric (-β) (m - α) (m + 1) ((r ^ 2 : ℝ) : ℂ) := by
  have hswap : circleFourierCoeff (fun ζ ↦ uKernel α β ((r : ℂ) * ζ)) (-(m : ℤ)) =
      circleFourierCoeff (fun ζ ↦ uKernel β α ((r : ℂ) * ζ)) (m : ℤ) := by
    rw [circleFourierCoeff_def, circleFourierCoeff_def]; refine congrArg ((2 * Real.pi)⁻¹ • ·) ?_
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun t : ℝ ↦ Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I) *
        uKernel β α ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi)
    rw [sub_self, sub_zero] at hsub; rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show Complex.exp (-((m : ℤ) : ℂ) * ((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((-(m : ℤ) : ℤ) : ℂ) * t * Complex.I) from (by
        rw [show -((m : ℤ) : ℂ) * ((2 * Real.pi - t : ℝ) : ℂ) * Complex.I =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-((-(m : ℤ) : ℤ) : ℂ) * t * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), one_mul]),
      show Complex.exp (((2 * Real.pi - t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(t : ℂ) * Complex.I) from (by
        rw [show ((2 * Real.pi - t : ℝ) : ℂ) * Complex.I =
          (2 * Real.pi * Complex.I) + (-(t : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]),
      show (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) =
        star ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) from (by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
          star_exp_ofReal_mul_I, mul_comm]), uKernel_star]
  rw [hswap]; exact circleFourierCoeff_uKernel_nat β α hr m

/-- The Poisson-type integral mode term for `poissonIntegralAB` indexed by `ℕ ⊕ ℕ`. -/
noncomputable def poissonIntegralABMode (α β : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℕ ⊕ ℕ → ℂ
  | Sum.inl m =>
      poissonNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        circleFourierCoeff f m *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m
  | Sum.inr m =>
      poissonNormConst α β * ((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
        circleFourierCoeff f (-(m + 1 : ℤ)) *
        ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)

/-- Full hypergeometric mode expansion of $K_{\alpha,\beta}[f](z)$ for $f \in L^1(\mathbb{T})$ and
$|z| < 1$. -/
theorem poissonIntegralAB_hasSum (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (poissonIntegralABMode α β f z) (poissonIntegralAB α β f z) := by
  have hsum_int := (hasSum_integral_uKernelMode_mul α β hz (-1)
    (intervalIntegrable_of_memCircleLp hf)).mul_left (poissonNormConst α β)
  rw [show poissonNormConst α β * ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
      uKernel α β (z * Complex.exp (((-1 * t : ℝ) : ℂ) * Complex.I)) *
        f (Complex.exp ((t : ℂ) * Complex.I))) = poissonIntegralAB α β f z from (by
    rw [poissonIntegralAB_def, ← smul_eq_mul, smul_comm, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
      rw [show ((-1 * t : ℝ) : ℂ) * Complex.I = -(t : ℂ) * Complex.I by push_cast; ring,
        poissonKernelAB_def]; ring))] at hsum_int
  refine hsum_int.congr_fun fun s ↦ ?_
  have hnorm_sq : ∀ t : ℝ, ‖z * Complex.exp (-(t : ℂ) * Complex.I)‖ ^ 2 = ‖z‖ ^ 2 := fun t ↦ by
    rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  cases s with
  | inl m =>
    rw [show (fun t : ℝ ↦ uKernelMode α β
          (z * Complex.exp (((-1 * t : ℝ) : ℂ) * Complex.I)) (Sum.inl m) *
          f (Complex.exp ((t : ℂ) * Complex.I))) = fun t : ℝ ↦
        (((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
          ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m) *
          (Complex.exp (-((m : ℤ) : ℂ) * t * Complex.I) *
            f (Complex.exp ((t : ℂ) * Complex.I))) from (by
        ext t
        have hσ : ((-1 * t : ℝ) : ℂ) * Complex.I = -(t : ℂ) * Complex.I := by push_cast; ring
        simp only [uKernelMode, hσ, hnorm_sq t, mul_pow, ← Complex.exp_nat_mul]
        rw [show (m : ℂ) * (-(t : ℂ) * Complex.I) = -((m : ℤ) : ℂ) * t * Complex.I by
          push_cast; ring]; ring),
      intervalIntegral.integral_const_mul, Complex.real_smul, Complex.ofReal_inv]
    simp only [poissonIntegralABMode, circleFourierCoeff_def, Complex.real_smul,
      Complex.ofReal_inv]; ring
  | inr m =>
    rw [show (fun t : ℝ ↦ uKernelMode α β
          (z * Complex.exp (((-1 * t : ℝ) : ℂ) * Complex.I)) (Sum.inr m) *
          f (Complex.exp ((t : ℂ) * Complex.I))) = fun t : ℝ ↦
        (((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
          ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
            ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)) *
          (Complex.exp (-((-(m + 1 : ℤ) : ℤ) : ℂ) * t * Complex.I) *
            f (Complex.exp ((t : ℂ) * Complex.I))) from (by
        ext t
        have hσ : ((-1 * t : ℝ) : ℂ) * Complex.I = -(t : ℂ) * Complex.I := by push_cast; ring
        simp only [uKernelMode, hσ, hnorm_sq t, star_mul, star_exp_neg_ofReal_mul_I, mul_pow,
          ← Complex.exp_nat_mul]
        rw [show ((m + 1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) =
          -((-(m + 1 : ℤ) : ℤ) : ℂ) * t * Complex.I by push_cast; ring]; ring),
      intervalIntegral.integral_const_mul, Complex.real_smul, Complex.ofReal_inv]
    simp only [poissonIntegralABMode, circleFourierCoeff_def, Complex.real_smul,
      Complex.ofReal_inv]; ring

theorem poissonIntegralAB_eq_tsum_add_tsum (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    poissonIntegralAB α β f z =
      (∑' m : ℕ, poissonNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
        circleFourierCoeff f m *
        ordinaryHypergeometric (-α) (m - β) (m + 1) ((‖z‖ ^ 2 : ℝ) : ℂ) * z ^ m) +
      (∑' m : ℕ, poissonNormConst α β *
        ((ascPochhammer ℂ (m + 1)).eval (β + 1) / ((m + 1)! : ℂ)) *
        circleFourierCoeff f (-(m + 1 : ℤ)) *
        ordinaryHypergeometric (-β) ((m + 1 : ℂ) - α) ((m + 1 : ℂ) + 1)
          ((‖z‖ ^ 2 : ℝ) : ℂ) * (star z) ^ (m + 1)) := by
  have hs := poissonIntegralAB_hasSum α β hf hz
  have h1 := (hs.summable.comp_injective Sum.inl_injective).hasSum
  have h2 := (hs.summable.comp_injective Sum.inr_injective).hasSum
  dsimp only [Function.comp_def, poissonIntegralABMode] at h1 h2; exact hs.unique (h1.sum h2)

/-- Evaluation of the Poisson-type integral on constant boundary data $f \equiv 1$: for $|z| < 1$,
$K_{\alpha,\beta}[1](z) = c_{\alpha,\beta}\,{}_2F_1(-\alpha, -\beta; 1; |z|^2)$. -/
theorem poissonIntegralAB_const_one (α β : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonIntegralAB α β (fun _ ↦ 1) z =
      poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  refine (poissonIntegralAB_hasSum α β
    (MemCircleLp.continuousOn_sphere (f := fun _ ↦ (1 : ℂ)) continuousOn_const 1) hz).unique ?_
  have hval : poissonIntegralABMode α β (fun _ : ℂ ↦ 1) z (Sum.inl 0) =
      poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [poissonIntegralABMode]
  rw [← hval]; refine hasSum_single (Sum.inl 0) fun s hs ↦ ?_
  cases s with
  | inl m =>
    have h0 : (m : ℤ) ≠ 0 := fun hm ↦ hs (by simp [Int.natCast_eq_zero.mp hm])
    rw [poissonIntegralABMode, circleFourierCoeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    ring
  | inr m =>
    have h0 : -(m + 1 : ℤ) ≠ 0 := by omega
    rw [poissonIntegralABMode, circleFourierCoeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    ring

end SeriesExpansion

/-! ### 4. Approximate Identity and Dirichlet Boundary Convergence -/

section BoundaryConvergence

private lemma poissonNormConst_mul_gamma_limit {α β : ℂ} (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ))
    (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ)) (hre : -1 < (α + β).re) :
    poissonNormConst α β * (Complex.Gamma 1 * Complex.Gamma (1 - (-α) - (-β)) /
        (Complex.Gamma (1 - (-α)) * Complex.Gamma (1 - (-β)))) = 1 := by
  have hΓα : Complex.Gamma (α + 1) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hα m (by rw [show α = (α + 1) - 1 by ring, h]; ring)
  have hΓβ : Complex.Gamma (β + 1) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h ↦ hβ m (by rw [show β = (β + 1) - 1 by ring, h]; ring)
  have hΓαβ : Complex.Gamma (α + β + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re] at hre ⊢; linarith)
  rw [poissonNormConst_def, Complex.Gamma_one, one_mul, show (1 : ℂ) - (-α) - (-β) = α + β + 1 by
      ring, show (1 : ℂ) - (-α) = α + 1 by ring, show (1 : ℂ) - (-β) = β + 1 by ring]
  field_simp [hΓα, hΓβ, hΓαβ]

/-- Radial boundary limit of $K_{\alpha,\beta}[1](r e^{i\theta})$: when
$\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and $\mathrm{Re}(\alpha + \beta) > -1$,
$c_{\alpha,\beta} \, {}_2F_1(-\alpha, -\beta; 1; r^2) \to 1$ as $r \to 1^-$. -/
theorem tendsto_poissonIntegralAB_const_one {α β : ℂ} (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ))
    (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ)) (hre : -1 < (α + β).re) :
    Tendsto (fun r : ℝ ↦
        poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hsq1 : Tendsto (fun r : ℝ ↦ r ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    simpa using ((continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨hsq1, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; change r ^ 2 < 1; nlinarith [hr.1, hr.2]
  have hc : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n ↦ by
    have : (((1 + n : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hlim := ((tendsto_ordinaryHypergeometric_ofReal_one_left (a := -α) (b := -β) hc
    (by simp only [sub_re, one_re, neg_re, add_re] at hre ⊢; linarith)).comp
    hsq).const_mul (poissonNormConst α β)
  rwa [poissonNormConst_mul_gamma_limit hα hβ hre] at hlim

/-- Uniform $L^1$ bound for the Poisson kernel $K_{\alpha,\beta}(r e^{i(\theta - t)})$ when
$\mathrm{Re}(\alpha + \beta) > -1$ and $r \in [0, 1)$. -/
theorem integral_norm_poissonKernelAB_le {α β : ℂ} (hre : -1 < (α + β).re) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ ≤
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        (Real.Gamma 1 * Real.Gamma ((α + β).re + 1) /
          (Real.Gamma (((α + β).re + 2) / 2) * Real.Gamma (((α + β).re + 2) / 2))) := by
  have hre' : -1 < α.re + β.re := by simpa [Complex.add_re] using hre
  let u : ℝ := (α + β).re + 2; have hu1 : 1 < u := by dsimp [u]; linarith
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hpt_lt : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ < 1 := fun t ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr_abs
  have hcont_K : Continuous (fun t : ℝ ↦
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖) :=
    Continuous.norm <| (contDiffOn_poissonKernelAB α β).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ mem_ball_zero_iff.mpr (hpt_lt t)
  have hcont_w : Continuous (fun t : ℝ ↦ ‖poissonNormConst α β‖ *
      (Real.exp (Real.pi / 2 * |(α - β).im|) * (1 - r ^ 2) ^ (u - 1) /
        ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u)) :=
    Continuous.mul continuous_const <| Continuous.div continuous_const
      (Continuous.rpow (by fun_prop) continuous_const fun t ↦
        Or.inl (norm_ne_zero_iff.mpr (one_sub_ne_zero (hpt_lt t))))
      fun t ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero (hpt_lt t))) u).ne'
  have hmono : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ‖poissonNormConst α β‖ *
        (Real.exp (Real.pi / 2 * |(α - β).im|) * (1 - r ^ 2) ^ (u - 1) /
          ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u) :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_K.intervalIntegrable _ _) (hcont_w.intervalIntegrable _ _) fun t _ ↦ by
      have hnz : ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ 2 = r ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one,
          sq_abs]
      simpa only [u, hnz, show (α + β).re + 2 - 1 = (α + β).re + 1 by ring] using
        norm_poissonKernelAB_le α β (hpt_lt t)) (inv_nonneg.mpr Real.two_pi_pos.le)
  have hconst_pull : (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
      ‖poissonNormConst α β‖ * (Real.exp (Real.pi / 2 * |(α - β).im|) * (1 - r ^ 2) ^ (u - 1) /
        ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u) =
      ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ordinaryHypergeometric (1 - u / 2) (1 - u / 2) 1 (r ^ 2) := by
    rw [← integral_poisson_weight_rpow_two_pi u r θ hr_abs,
      show (fun t : ℝ ↦ ‖poissonNormConst α β‖ * (Real.exp (Real.pi / 2 * |(α - β).im|) *
        (1 - r ^ 2) ^ (u - 1) / ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u)) =
        fun t : ℝ ↦ (‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|)) *
          ((1 - r ^ 2) ^ (u - 1) /
            ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ u) from
        (funext fun t ↦ by ring), intervalIntegral.integral_const_mul, one_div]; ring
  have hlimit := ordinaryHypergeometric_le_limit_one_Ico (a := 1 - u / 2) (b := 1 - u / 2) (c := 1)
    zero_lt_one (by linarith) (by linarith) (mul_self_nonneg _) (by linarith)
    (⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩ : r ^ 2 ∈ Set.Ico (0 : ℝ) 1)
  rw [show 1 - (1 - u / 2) - (1 - u / 2) = (α + β).re + 1 by dsimp [u]; ring,
    show 1 - (1 - u / 2) = ((α + β).re + 2) / 2 by dsimp [u]; ring] at hlimit
  rw [hconst_pull] at hmono; exact hmono.trans (mul_le_mul_of_nonneg_left hlimit (by positivity))

private lemma poissonIntegralAB_sub_boundary_eq (α β : ℂ) {f : ℂ → ℂ} (hf : MemCircleLp f 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    poissonIntegralAB α β f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        f (Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi)⁻¹ • (∫ t in (0 : ℝ)..2 * Real.pi,
        poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
          (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I)))) +
        (poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ) - 1) *
          f (Complex.exp ((θ : ℂ) * Complex.I)) := by
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I); let z : ℂ := (r : ℂ) * ζ
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  have h_one : poissonIntegralAB α β (fun _ ↦ 1) z =
      poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ) := by
    rw [poissonIntegralAB_const_one α β hz_norm, show ‖z‖ ^ 2 = r ^ 2 from (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1,
        Complex.norm_exp_ofReal_mul_I, mul_one])]
  have hsub := poissonIntegralAB_sub α β hf
    (MemCircleLp.continuousOn_sphere (f := fun _ : ℂ ↦ f ζ) continuousOn_const 1) hz_norm
  have hconst_mul : poissonIntegralAB α β (fun _ ↦ f ζ) z =
      f ζ * poissonIntegralAB α β (fun _ ↦ 1) z := by
    simpa using poissonIntegralAB_const_mul α β (f ζ) (fun _ ↦ 1) z
  have hI : poissonIntegralAB α β (fun w ↦ f w - f ζ) z =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..2 * Real.pi,
        poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
          (f (Complex.exp ((t : ℂ) * Complex.I)) - f ζ) := by
    rw [poissonIntegralAB_def]
    exact congrArg ((2 * Real.pi)⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by
      rw [show z * Complex.exp (-(t : ℂ) * Complex.I) =
        (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I) from (by
          dsimp [z, ζ]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)])
  rw [show poissonIntegralAB α β f z - f ζ = poissonIntegralAB α β (fun w ↦ f w - f ζ) z +
      (poissonIntegralAB α β (fun _ ↦ 1) z - 1) * f ζ by rw [hsub, hconst_mul]; ring, hI, h_one]

private lemma norm_poissonKernel_mul_sub_le (α β : ℂ) {f : ℂ → ℂ} {M ε' δ r : ℝ}
    (hre : -1 < (α + β).re) (hε' : 0 ≤ ε') (hδ : 0 < δ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr_near : 1 - δ / 2 ≤ r) (hM : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f ζ‖ ≤ M)
    (hunif : ∀ ζ₁ ∈ Metric.sphere (0 : ℂ) 1, ∀ ζ₂ ∈ Metric.sphere (0 : ℂ) 1,
      dist ζ₁ ζ₂ < δ → dist (f ζ₁) (f ζ₂) < ε') (θ t : ℝ) :
    ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
        (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤
      ε' * ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ +
      (‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        ((δ / 2) ^ ((α + β).re + 2))⁻¹ * (2 * M)) * (1 - r ^ 2) ^ ((α + β).re + 1) := by
  have hre' : -1 < α.re + β.re := by simpa [Complex.add_re] using hre
  let u : ℝ := (α + β).re + 2; have hu_nn : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u - 1 = (α + β).re + 1 := by dsimp [u]; ring
  have h1r2_nn : 0 ≤ (1 - r ^ 2) ^ (u - 1) := Real.rpow_nonneg (by nlinarith) _
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by simp))
  have hfar_nn : 0 ≤ (‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
      ((δ / 2) ^ u)⁻¹ * (2 * M)) * (1 - r ^ 2) ^ ((α + β).re + 1) := by rw [← hu1]; positivity
  have hK_nn : 0 ≤ ‖poissonKernelAB α β
      ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ := norm_nonneg _
  rw [norm_mul]
  by_cases hdist : dist (Complex.exp ((t : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I)) < δ
  · have hf_diff := hunif _ (by simp) _ (by simp) hdist; rw [dist_eq_norm] at hf_diff
    calc _ ≤ ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ * ε' :=
          mul_le_mul_of_nonneg_left hf_diff.le hK_nn
      _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_right hfar_nn
  · have hge_δ : δ ≤ ‖1 - Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ := by
      have hd := congrArg norm (show Complex.exp ((t : ℂ) * Complex.I) -
          Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) *
          (1 - Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) from
        (by rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring))
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm] at hd
      rw [← hd]; exact le_of_not_gt hdist
    have hden_ge : δ / 2 ≤ ‖1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ := by
      have hnorm_diff : ‖(1 - Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) -
          (1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ = 1 - r := by
        rw [show (1 - Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) -
            (1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) =
            -((1 - r : ℝ) : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          neg_mul, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr hr1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
      have htri := norm_sub_norm_le (1 - Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))
        (1 - (r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))
      rw [hnorm_diff] at htri; linarith
    have hz_norm : ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
    have hK_le := norm_poissonKernelAB_le α β hz_norm
    rw [show ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ ^ 2 = r ^ 2 from (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]), ← hu1] at hK_le
    have hK_far : ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ ≤
        ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
          ((δ / 2) ^ u)⁻¹ * (1 - r ^ 2) ^ (u - 1) := by
      refine hK_le.trans ?_
      have hdiv := div_le_div_of_nonneg_left
        (mul_nonneg (Real.exp_pos (Real.pi / 2 * |(α - β).im|)).le h1r2_nn)
        (Real.rpow_pos_of_pos (half_pos hδ) u) (Real.rpow_le_rpow (half_pos hδ).le hden_ge hu_nn)
      refine (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq ?_; ring
    have hf_diff_le : ‖f (Complex.exp ((t : ℂ) * Complex.I)) -
        f (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 2 * M := (norm_sub_le _ _).trans (by
      linarith [hM (Complex.exp ((t : ℂ) * Complex.I)) (by simp),
        hM (Complex.exp ((θ : ℂ) * Complex.I)) (by simp)])
    have hmul_far : ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ *
        ‖f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
          ((δ / 2) ^ u)⁻¹ * (2 * M)) * (1 - r ^ 2) ^ ((α + β).re + 1) := by
      rw [← hu1]
      exact (mul_le_mul hK_far hf_diff_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact hmul_far.trans (le_add_of_nonneg_left (mul_nonneg hε' hK_nn))

/-- **Dirichlet boundary convergence (`←` direction)**: if
$\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$, $\mathrm{Re}(\alpha + \beta) > -1$, and
$f \in C(\mathbb{T})$, then $K_{\alpha,\beta}[f](r\zeta) \to f(\zeta)$ uniformly on
$\zeta \in \mathbb{T}$ as $r \to 1^-$. -/
theorem poissonIntegralAB_tendstoUniformlyOnCircle {α β : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ)) (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ))
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    TendstoUniformlyOnCircle (poissonIntegralAB α β f) f := by
  have hre' : -1 < α.re + β.re := by simpa [Complex.add_re] using hre
  have hf_mem : MemCircleLp f 1 := MemCircleLp.continuousOn_sphere hf 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hf
  let M : ℝ := max M₀ 1
  have hM : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f ζ‖ ≤ M := fun ζ h ↦ (hM₀ ζ h).trans (le_max_left _ _)
  have hunif := (isCompact_sphere (0 : ℂ) 1).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  let L_K : ℝ := ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
    (Real.Gamma 1 * Real.Gamma ((α + β).re + 1) /
      (Real.Gamma (((α + β).re + 2) / 2) * Real.Gamma (((α + β).re + 2) / 2))) + 1
  have hL_pos : 0 < L_K := by
    have hterm : 0 ≤ ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
        (Real.Gamma 1 * Real.Gamma ((α + β).re + 1) /
          (Real.Gamma (((α + β).re + 2) / 2) * Real.Gamma (((α + β).re + 2) / 2))) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (div_nonneg (mul_nonneg (Real.Gamma_nonneg_of_nonneg (by norm_num))
          (Real.Gamma_nonneg_of_nonneg (by rw [Complex.add_re]; linarith)))
          (mul_nonneg (Real.Gamma_nonneg_of_nonneg (by rw [Complex.add_re]; linarith))
            (Real.Gamma_nonneg_of_nonneg (by rw [Complex.add_re]; linarith))))
    dsimp [L_K]; dsimp at hterm; linarith
  rw [tendstoUniformlyOnCircle_iff_forall_lt]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (3 * L_K)) (div_pos hε (by positivity))
  have h_one_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
      ‖poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ) - 1‖ * M <
        ε / 3 := by
    have hnorm : Tendsto (fun r : ℝ ↦
        ‖poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ) - 1‖ * M)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (0 * M)) := by
      simpa only [sub_self, norm_zero] using
        (((tendsto_poissonIntegralAB_const_one hα hβ hre).sub
          (tendsto_const_nhds (x := (1 : ℂ)))).norm).mul (tendsto_const_nhds (x := M))
    rw [zero_mul] at hnorm; exact hnorm.eventually_lt_const (by linarith)
  let u : ℝ := (α + β).re + 2; have hu_pos : 0 < u - 1 := by dsimp [u]; linarith
  let C_far : ℝ := ‖poissonNormConst α β‖ * Real.exp (Real.pi / 2 * |(α - β).im|) *
    ((δ / 2) ^ u)⁻¹ * (2 * M)
  have h_far_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), C_far * (1 - r ^ 2) ^ (u - 1) < ε / 3 := by
    have h1r2 : Tendsto (fun r : ℝ ↦ C_far * (1 - r ^ 2) ^ (u - 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (C_far * (1 - (1 : ℝ) ^ 2) ^ (u - 1))) :=
      ((continuous_const.mul ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦
        Or.inr hu_pos.le)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hzero : C_far * (1 - (1 : ℝ) ^ 2) ^ (u - 1) = 0 := by simp [Real.zero_rpow hu_pos.ne']
    rw [hzero] at h1r2; exact h1r2.eventually_lt_const (by linarith)
  have h_all := (by
    filter_upwards [Ico_mem_nhdsLT (max_lt (by linarith : 1 - δ / 2 < 1) zero_lt_one)] with r hr
    exact ⟨le_trans (le_max_left _ _) hr.1, le_trans (le_max_right _ _) hr.1⟩ :
      ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1), 1 - δ / 2 ≤ r ∧ 0 ≤ r).and (h_one_ev.and h_far_ev)
  rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ico_subset] at h_all
  rcases h_all with ⟨r₀, hr₀, hsub⟩; refine ⟨r₀, hr₀, fun r hr θ ↦ ?_⟩
  rcases hsub hr with ⟨⟨hr_near, hr0⟩, h1_lt, hfar_lt⟩
  have hpt_lt : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)‖ < 1 :=
    fun t ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
  rw [poissonIntegralAB_sub_boundary_eq α β hf_mem ⟨hr0, hr.2⟩ θ]
  have h_tri : ‖(2 * Real.pi)⁻¹ • (∫ t in (0 : ℝ)..2 * Real.pi,
      poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
        (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I))))‖ ≤
      (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
        ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
          (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I)))‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le)
      (inv_nonneg.mpr Real.two_pi_pos.le)
  have hcont_K : Continuous (fun t : ℝ ↦
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖) :=
    Continuous.norm <| (contDiffOn_poissonKernelAB α β).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ mem_ball_zero_iff.mpr (hpt_lt t)
  have hcont_lhs : Continuous (fun t : ℝ ↦
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
        (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I)))‖) :=
    Continuous.norm <| ((contDiffOn_poissonKernelAB α β).continuousOn.comp_continuous (by fun_prop)
      fun t ↦ mem_ball_zero_iff.mpr (hpt_lt t)).mul
      ((hf.comp_continuous (by fun_prop) fun _ ↦ by simp).sub continuous_const)
  have hcont_rhs : Continuous (fun t : ℝ ↦ (ε / (3 * L_K)) *
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖ +
      C_far * (1 - r ^ 2) ^ (u - 1)) := (continuous_const.mul hcont_K).add continuous_const
  let I_K : ℝ := ∫ t in (0 : ℝ)..2 * Real.pi,
    ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I))‖
  have hε3 : 0 ≤ ε / (3 * L_K) := (div_pos hε (mul_pos (by norm_num) hL_pos)).le
  have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hcont_lhs.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    (hcont_rhs.intervalIntegrable (μ := volume) 0 (2 * Real.pi)) fun t _ ↦ by
    simpa only [u, show (α + β).re + 2 - 1 = (α + β).re + 1 by ring] using
      norm_poissonKernel_mul_sub_le α β hre hε3 hδ_pos hr0 hr.2 hr_near hM hδ θ t
  rw [intervalIntegral.integral_add ((hcont_K.intervalIntegrable _ _).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hL' : (2 * Real.pi)⁻¹ * I_K ≤ L_K :=
    (integral_norm_poissonKernelAB_le hre ⟨hr0, hr.2⟩ θ).trans
      (by dsimp [L_K]; exact le_add_of_nonneg_right zero_le_one)
  have hint_le : (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi,
      ‖poissonKernelAB α β ((r : ℂ) * Complex.exp (((θ - t : ℝ) : ℂ) * Complex.I)) *
        (f (Complex.exp ((t : ℂ) * Complex.I)) - f (Complex.exp ((θ : ℂ) * Complex.I)))‖) ≤
      ε / 3 + C_far * (1 - r ^ 2) ^ (u - 1) := by
    calc _ ≤ (2 * Real.pi)⁻¹ *
            ((ε / (3 * L_K)) * I_K + 2 * Real.pi * (C_far * (1 - r ^ 2) ^ (u - 1))) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (ε / (3 * L_K)) * ((2 * Real.pi)⁻¹ * I_K) + C_far * (1 - r ^ 2) ^ (u - 1) := by
          field_simp [Real.two_pi_pos.ne']
      _ ≤ (ε / (3 * L_K)) * L_K + C_far * (1 - r ^ 2) ^ (u - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hL' hε3) le_rfl
      _ = ε / 3 + C_far * (1 - r ^ 2) ^ (u - 1) := by field_simp [hL_pos.ne']
  have h1_term : ‖(poissonNormConst α β * ordinaryHypergeometric (-α) (-β) 1 ((r ^ 2 : ℝ) : ℂ) -
      1) * f (Complex.exp ((θ : ℂ) * Complex.I))‖ < ε / 3 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hM (Complex.exp ((θ : ℂ) * Complex.I)) (by simp))
      (norm_nonneg _)).trans_lt h1_lt
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- For $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ with
$\mathrm{Re}(\alpha + \beta) > -1$ and $f \in C(\mathbb{T})$, the Poisson-type integral
$K_{\alpha,\beta}[f]$ solves the $(\alpha,\beta)$-harmonic Dirichlet problem with boundary data
$f$. -/
theorem poissonIntegralAB_solvesAlphaBetaDirichlet {α β : ℂ}
    (hα : ∀ n : ℕ, α ≠ -(n + 1 : ℂ)) (hβ : ∀ n : ℕ, β ≠ -(n + 1 : ℂ))
    (hre : -1 < (α + β).re) {f : ℂ → ℂ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    SolvesAlphaBetaDirichlet α β (poissonIntegralAB α β f) f :=
  ⟨poissonIntegralAB_isAlphaBetaHarmonic α β (MemCircleLp.continuousOn_sphere hf 1), hf,
    poissonIntegralAB_tendstoUniformlyOnCircle hα hβ hre hf⟩

end BoundaryConvergence

end Papers.arxiv_2603_11449

end
