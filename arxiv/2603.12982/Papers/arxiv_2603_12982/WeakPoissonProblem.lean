module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Weak Poisson Boundary Value Problem on $H^1_0(-1, 1)$

Formalization of the continuous 1D weak Poisson problem, Deep Ritz and Uzawa residual step
functionals, manufactured sine eigenmodes ($m = 1$ and $m = 40$), and hard Dirichlet boundary
cutoff studied on $\Omega = (-1, 1) \subset \mathbb{R}$ in Section 5.1 of `arXiv:2603.12982v2`:

- Hilbert space `H1ZeroUnitInterval` ($W^{1,2}_0(-1, 1)$), Dirichlet form `weakPoissonBilin`,
  load `weakPoissonLoad`, Poincaré coercivity (`isCoercive_weakPoissonBilin`), inf--sup stability,
  and unique Lax--Milgram solution `weakPoissonSol`.
- Deep Ritz objective `weakDeepRitzObj` and Uzawa step functional `weakUzawaStepObj`, with
  Dirichlet-energy error identity and unique global optimality of `weakPoissonSol f - u_k`.
- Manufactured eigenmodes $u_m^*(x) = \sin(m \pi x)$ (`sineModeH1Zero`) with forcing
  $f_m(x) = (m \pi)^2 \sin(m \pi x)$ (`sineForcingL2`), benchmarks $m = 1$ and $m = 40$, and
  hard boundary cutoff $\xi(x) = 1 - x^2$ (`parabolicCutoff`, `mulParabolicCutoffH1Zero`).

## Main declarations

* `Papers.arxiv_2603_12982.unitOpenInterval`, `Papers.arxiv_2603_12982.L2UnitInterval`,
  `Papers.arxiv_2603_12982.H1ZeroUnitInterval`.
* `Papers.arxiv_2603_12982.weakPoissonBilin`, `Papers.arxiv_2603_12982.weakPoissonLoad`,
  `Papers.arxiv_2603_12982.isCoercive_weakPoissonBilin`,
  `Papers.arxiv_2603_12982.existsUnique_weakPoisson`, `Papers.arxiv_2603_12982.weakPoissonSol`.
* `Papers.arxiv_2603_12982.weakDeepRitzObj`, `Papers.arxiv_2603_12982.weakUzawaStepObj`,
  `Papers.arxiv_2603_12982.weakUzawaStepObj_eq_error_energy`,
  `Papers.arxiv_2603_12982.isLeast_weakUzawaStepObj`.
* `Papers.arxiv_2603_12982.sineModeFun`, `Papers.arxiv_2603_12982.sineForcingFun`,
  `Papers.arxiv_2603_12982.sineModeH1Zero`, `Papers.arxiv_2603_12982.sineForcingL2`,
  `Papers.arxiv_2603_12982.weakPoissonSol_sineForcingL2`,
  `Papers.arxiv_2603_12982.weakPoissonSol_sineForcing_one`,
  `Papers.arxiv_2603_12982.weakPoissonSol_sineForcing_forty`.
* `Papers.arxiv_2603_12982.parabolicCutoff`, `Papers.arxiv_2603_12982.mulParabolicCutoffH1Zero`.

## Source correspondence

* `main.tex` (`arXiv:2603.12982v2`):
  * `\label{section:Numerical_experiments}`, `\label{eq:Elliptic-ode-weak}` (Section 5.1,
    Equations (26)--(27), lines 673--700): `H1ZeroUnitInterval`, `weakPoissonBilin`,
    `weakPoissonLoad`, `weakPoissonSol`, `weakDeepRitzObj`, `weakUzawaStepObj`, `parabolicCutoff`,
    `mulParabolicCutoffH1Zero`.
  * `\label{subsec:UzawaRitz1.0}`, `\label{subsec:UzawaRitz1.2}`
    (Sections 5.1.1--5.1.3, lines 715--861): `sineModeH1Zero`, `sineForcingL2`,
    `weakPoissonSol_sineForcingL2`, `weakPoissonSol_sineForcing_one`,
    `weakPoissonSol_sineForcing_forty`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2603_12982

/-! ### Unit interval domain and $L^2(-1, 1)$ -/

/-- The open unit interval $\Omega = (-1, 1) \subset \mathbb{R}$. -/
abbrev unitOpenInterval : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

local instance : IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) := ⟨by simp⟩
local instance : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩

private lemma intervalIntegrable_split_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable f volume (-1) 0 ∧ IntervalIntegrable f volume 0 1 := by
  have h0 : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le neg_one_lt_one.le]; norm_num
  exact ⟨hf.mono_set (uIcc_subset_uIcc left_mem_uIcc h0),
    hf.mono_set (uIcc_subset_uIcc h0 right_mem_uIcc)⟩

/-- The real Hilbert space $L^2(-1, 1)$ of square-integrable functions on $(-1, 1)$. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))

/-! ### Section 5.1: Weak 1D Poisson problem on $H^1_0(-1, 1)$ -/

/-- The homogeneous Dirichlet Sobolev space $H^1_0(-1, 1) = W^{1,2}_0(-1, 1)$. -/
abbrev H1ZeroUnitInterval : Type := TauCeti.W1p0 volume unitOpenInterval 2

/-- Normed additive commutative group structure on `H1ZeroUnitInterval`. -/
instance instNormedAddCommGroupH1ZeroUnitInterval : NormedAddCommGroup H1ZeroUnitInterval :=
  inferInstance

/-- Real Hilbert-space inner product structure on `H1ZeroUnitInterval`. -/
instance instInnerProductSpaceH1ZeroUnitInterval : InnerProductSpace ℝ H1ZeroUnitInterval :=
  inferInstance

/-- `H1ZeroUnitInterval` is nontrivial because $(-1, 1)$ is nonempty. -/
instance instNontrivialH1ZeroUnitInterval : Nontrivial H1ZeroUnitInterval := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := unitOpenInterval)
    (p := 2) ⟨0, by simp⟩
  refine ⟨⟨w, 0, fun h ↦ hw ?_⟩⟩
  rw [h, ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]

private lemma exists_w1p_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ u : TauCeti.W1p volume unitOpenInterval 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] deriv g := by
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hg.continuous.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hdg_mem : MemLp (deriv g) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact (hg.continuous_deriv le_rfl).continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hd : TauCeti.HasWeakLineDerivOn volume unitOpenInterval g (deriv g) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hg.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      ((hg.continuous_deriv le_rfl).continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hg.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hF : TauCeti.HasWeakFDerivOn volume unitOpenInterval (hg_mem.toLp g)
      (fun x ↦ innerSL ℝ (hdg_mem.toLp (deriv g) x)) :=
    TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ by
      have hsmul := hd.smul_direction v; simp only [smul_eq_mul, mul_one] at hsmul
      refine (hsmul.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [hdg_mem.coeFn_toLp] with x hx
      simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial]
  refine ⟨TauCeti.W1p.mk (hg_mem.toLp g) (hdg_mem.toLp (deriv g)) hF, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]; exact hg_mem.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]; exact hdg_mem.coeFn_toLp

private lemma exists_h1Zero_of_contDiff_one {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hleft : g (-1) = 0) (hright : g 1 = 0) :
    ∃ u : H1ZeroUnitInterval,
      (TauCeti.W1p.value u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g ∧
      (TauCeti.W1p.gradient u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] deriv g := by
  obtain ⟨w, hvw, hgw⟩ := exists_w1p_of_contDiff_one hg
  refine ⟨⟨w, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
    (by simpa using Metric.isBounded_Ioo (-1 : ℝ) 1) hg.continuous.continuousOn (fun x hx ↦ ?_)
    hvw⟩, hvw, hgw⟩
  simp only [Opens.coe_mk, frontier_Ioo neg_one_lt_one, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Continuous linear weak-derivative map $H^1_0(-1, 1) \to L^2(-1, 1)$. -/
def h1ZeroGradL : H1ZeroUnitInterval →L[ℝ] L2UnitInterval :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := unitOpenInterval) (p := 2)).comp
    (TauCeti.w1p0Submodule volume unitOpenInterval 2).toSubmodule.subtypeL

@[simp, grind =] theorem h1ZeroGradL_apply (u : H1ZeroUnitInterval) :
    h1ZeroGradL u = TauCeti.W1p.gradient u.1 := by
  rw [h1ZeroGradL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    TauCeti.W1p.gradientL_apply]

/-- The weak 1D Poisson Dirichlet bilinear form $b(u, v) = \int_{-1}^1 u'(x) v'(x)\,dx$. -/
def weakPoissonBilin : H1ZeroUnitInterval →L[ℝ] H1ZeroUnitInterval →L[ℝ] ℝ :=
  (((innerSL ℝ (E := L2UnitInterval)).comp h1ZeroGradL).flip.comp h1ZeroGradL).flip

/-- Definitional unfolding of `weakPoissonBilin`. -/
theorem weakPoissonBilin_def :
    weakPoissonBilin =
      (((innerSL ℝ (E := L2UnitInterval)).comp h1ZeroGradL).flip.comp h1ZeroGradL).flip := rfl

/-- `weakPoissonBilin` equals the $L^2(-1, 1)$ inner product of weak first derivatives. -/
theorem weakPoissonBilin_eq_inner (u v : H1ZeroUnitInterval) :
    weakPoissonBilin u v = ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient v.1⟫_ℝ := by
  simp [weakPoissonBilin_def]

@[simp, grind =]
theorem weakPoissonBilin_apply (u v : H1ZeroUnitInterval) :
    weakPoissonBilin u v =
      ∫ x in Ioo (-1 : ℝ) 1, TauCeti.W1p.gradient u.1 x * TauCeti.W1p.gradient v.1 x := by
  rw [weakPoissonBilin_eq_inner, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Diagonal evaluation `weakPoissonBilin u u = ‖u'‖_{L^2(-1, 1)}^2`. -/
theorem weakPoissonBilin_self (u : H1ZeroUnitInterval) :
    weakPoissonBilin u u = ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
  rw [weakPoissonBilin_eq_inner, real_inner_self_eq_norm_sq]

/-- Symmetry of the weak 1D Poisson bilinear form. -/
theorem weakPoissonBilin_symm (u v : H1ZeroUnitInterval) :
    weakPoissonBilin u v = weakPoissonBilin v u := by
  rw [weakPoissonBilin_eq_inner, weakPoissonBilin_eq_inner, real_inner_comm]

@[simp]
theorem weakPoissonBilin_flip : weakPoissonBilin.flip = weakPoissonBilin := by
  ext u v; exact weakPoissonBilin_symm v u

/-- The weak 1D Poisson load functional $\ell_f(v) = \int_{-1}^1 f(x) v(x)\,dx$ on
`H1ZeroUnitInterval`. -/
def weakPoissonLoad (f : L2UnitInterval) : StrongDual ℝ H1ZeroUnitInterval :=
  (innerSL ℝ f).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2))

/-- Definitional unfolding of `weakPoissonLoad`. -/
theorem weakPoissonLoad_def (f : L2UnitInterval) :
    weakPoissonLoad f =
      (innerSL ℝ f).comp
        (TauCeti.W1p0.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2)) := rfl

/-- `weakPoissonLoad f v` equals the $L^2(-1, 1)$ inner product of `f` and the value of `v`. -/
theorem weakPoissonLoad_eq_inner (f : L2UnitInterval) (v : H1ZeroUnitInterval) :
    weakPoissonLoad f v = ⟪f, TauCeti.W1p.value v.1⟫_ℝ := by
  rw [weakPoissonLoad_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    TauCeti.W1p0.valueL_apply]

@[simp, grind =]
theorem weakPoissonLoad_apply (f : L2UnitInterval) (v : H1ZeroUnitInterval) :
    weakPoissonLoad f v = ∫ x in Ioo (-1 : ℝ) 1, f x * TauCeti.W1p.value v.1 x := by
  rw [weakPoissonLoad_eq_inner, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

/-- One-dimensional Poincaré inequality on $H^1_0(-1, 1)$: `‖u‖_{L^2} ≤ 2 ‖u'‖_{L^2}`. -/
theorem norm_value_le_two_mul_norm_gradient (u : H1ZeroUnitInterval) :
    ‖TauCeti.W1p.value u.1‖ ≤ 2 * ‖TauCeti.W1p.gradient u.1‖ := by
  set g := TauCeti.W1p.gradient u.1
  set N := ∫ x in (-1 : ℝ)..1, ‖g x‖
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg neg_one_lt_one.le fun _ _ ↦ norm_nonneg _
  have hgn : IntervalIntegrable (fun x ↦ ‖g x‖) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one.le).2
      ((Lp.memLp g).integrable Fact.out).norm
  have hv_ae : ∀ᵐ t ∂volume.restrict (unitOpenInterval : Set ℝ),
      ‖TauCeti.W1p.value u.1 t‖ ≤ N := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.2,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [congrArg norm ht]
    exact (intervalIntegral.norm_integral_le_integral_norm htI.1.le).trans
      (intervalIntegral.integral_mono_interval le_rfl htI.1.le htI.2.le
        (ae_of_all _ fun _ ↦ norm_nonneg _) hgn)
  have hmeas : (measureUnivNNReal (volume.restrict (unitOpenInterval : Set ℝ)) : ℝ) = 2 := by
    rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
      Opens.coe_mk, Real.volume_Ioo, show (1 : ℝ) - (-1) = 2 by ring,
      ENNReal.toReal_ofReal zero_le_two]
  have hN : N ≤ (2 : ℝ) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖g‖ := by
    have h := Lp.integral_norm_le_mul_norm g
    simp only [Measure.restrict_apply_univ, Opens.coe_mk] at h
    rwa [Real.volume_Ioo, show (1 : ℝ) - (-1) = 2 by ring, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal zero_le_two, one_div, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le neg_one_lt_one.le] at h
  refine (Lp.norm_le_of_ae_bound hN0 hv_ae).trans ?_
  rw [hmeas]
  calc
    (2 : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * N
        ≤ (2 : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ((2 : ℝ) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖g‖) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = 2 * ‖g‖ := by rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_sub_cancel, Real.rpow_one]

/-- Explicit diagonal coercivity estimate `(1 / 5) * ‖u‖^2 ≤ weakPoissonBilin u u`. -/
theorem one_fifth_mul_norm_sq_le_weakPoissonBilin (u : H1ZeroUnitInterval) :
    (1 / 5 : ℝ) * ‖u‖ ^ 2 ≤ weakPoissonBilin u u := by
  have hpoinc := norm_value_le_two_mul_norm_gradient u
  have hsq : ‖u‖ ^ 2 = ‖TauCeti.W1p.value u.1‖ ^ 2 + ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    rw [← Submodule.norm_coe u]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.1
  have hval_sq : ‖TauCeti.W1p.value u.1‖ ^ 2 ≤ 4 * ‖TauCeti.W1p.gradient u.1‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.W1p.value u.1), norm_nonneg (TauCeti.W1p.gradient u.1)]
  rw [weakPoissonBilin_self, hsq]
  linarith

/-- Poincaré coercivity of the weak 1D Poisson bilinear form on `H1ZeroUnitInterval`. -/
theorem isCoercive_weakPoissonBilin : IsCoercive weakPoissonBilin :=
  ⟨1 / 5, by norm_num, fun u ↦ by
    linarith [one_fifth_mul_norm_sq_le_weakPoissonBilin u,
      show (1 / 5 : ℝ) * ‖u‖ * ‖u‖ = (1 / 5 : ℝ) * ‖u‖ ^ 2 by ring]⟩

theorem weakPoissonBilin_self_eq_zero_iff (u : H1ZeroUnitInterval) :
    weakPoissonBilin u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := one_fifth_mul_norm_sq_le_weakPoissonBilin u
  rw [h] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖u‖)))

/-- Both `weakPoissonBilin` and `weakPoissonBilin.flip` satisfy `SatisfiesInfSupWith (1 / 5)`. -/
theorem weakPoissonBilin_satisfiesInfSupWith :
    weakPoissonBilin.SatisfiesInfSupWith (1 / 5) ∧
      weakPoissonBilin.flip.SatisfiesInfSupWith (1 / 5) := by
  have hmain : weakPoissonBilin.SatisfiesInfSupWith (1 / 5) := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨by norm_num, fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : (1 / 5 : ℝ) * ‖u‖ ^ 2 ≤ ‖weakPoissonBilin u‖ * ‖u‖ :=
        (one_fifth_mul_norm_sq_le_weakPoissonBilin u).trans
          ((le_abs_self _).trans
            ((Real.norm_eq_abs _).symm.trans_le ((weakPoissonBilin u).le_opNorm u)))
      nlinarith
  exact ⟨hmain, by rwa [weakPoissonBilin_flip]⟩

/-- Simultaneous positive trial and test inf--sup stability of `weakPoissonBilin`. -/
theorem exists_satisfiesInfSupWith_weakPoissonBilin :
    ∃ c > 0, weakPoissonBilin.SatisfiesInfSupWith c ∧ weakPoissonBilin.flip.SatisfiesInfSupWith c :=
  ⟨1 / 5, by norm_num, weakPoissonBilin_satisfiesInfSupWith⟩

/-- The unique weak solution $u^* \in H^1_0(-1, 1)$ of $-u'' = f$ for $f \in L^2(-1, 1)$. -/
def weakPoissonSol (f : L2UnitInterval) : H1ZeroUnitInterval :=
  isCoercive_weakPoissonBilin.solutionOfFunctional (weakPoissonLoad f)

/-- Definitional unfolding of `weakPoissonSol`. -/
theorem weakPoissonSol_def (f : L2UnitInterval) :
    weakPoissonSol f = isCoercive_weakPoissonBilin.solutionOfFunctional (weakPoissonLoad f) := rfl

theorem weakPoissonBilin_weakPoissonSol (f : L2UnitInterval)
    (v : H1ZeroUnitInterval) : weakPoissonBilin (weakPoissonSol f) v = weakPoissonLoad f v :=
  isCoercive_weakPoissonBilin.apply_solutionOfFunctional_eq (weakPoissonLoad f) v

/-- Uniqueness characterization of `weakPoissonSol f`. -/
theorem eq_weakPoissonSol {f : L2UnitInterval} {u : H1ZeroUnitInterval}
    (hu : ∀ v : H1ZeroUnitInterval, weakPoissonBilin u v = weakPoissonLoad f v) :
    u = weakPoissonSol f := isCoercive_weakPoissonBilin.eq_solutionOfFunctional hu

/-- Existence and uniqueness of the weak solution of the 1D Poisson Dirichlet problem. -/
theorem existsUnique_weakPoisson (f : L2UnitInterval) :
    ∃! u : H1ZeroUnitInterval, ∀ v : H1ZeroUnitInterval,
      weakPoissonBilin u v = weakPoissonLoad f v :=
  isCoercive_weakPoissonBilin.existsUnique_forall_eq (weakPoissonLoad f)

/-! ### Deep Ritz and Uzawa residual step functionals on $H^1_0(-1, 1)$ -/

private lemma isLeast_and_unique_of_eq_poisson_energy {J : H1ZeroUnitInterval → ℝ}
    (target : H1ZeroUnitInterval) (c : ℝ)
    (hJ : ∀ w, J w = (1 / 2 : ℝ) * weakPoissonBilin (w - target) (w - target) - c) :
    IsLeast (range J) (J target) ∧ ∀ u, (∀ w, J u ≤ J w) ↔ u = target := by
  have hleast : IsLeast (range J) (J target) := ⟨⟨target, rfl⟩, fun _ ⟨w, hw⟩ ↦ by
    rw [← hw, hJ w, hJ target, sub_self, map_zero]
    linarith [isCoercive_weakPoissonBilin.apply_self_nonneg (w - target)]⟩
  refine ⟨hleast, fun u ↦ ⟨fun h ↦ ?_, fun h w ↦ h ▸ hleast.2 ⟨w, rfl⟩⟩⟩
  have hle := h target; rw [hJ u, hJ target, sub_self, map_zero] at hle
  have h0 : weakPoissonBilin (u - target) (u - target) = 0 :=
    le_antisymm (by linarith) (isCoercive_weakPoissonBilin.apply_self_nonneg _)
  exact sub_eq_zero.mp ((weakPoissonBilin_self_eq_zero_iff _).mp h0)

/-- The Deep Ritz energy functional $\mathcal{L}(u) = \tfrac{1}{2} b(u, u) - \ell_f(u)$. -/
def weakDeepRitzObj (f : L2UnitInterval) (u : H1ZeroUnitInterval) : ℝ :=
  (1 / 2 : ℝ) * weakPoissonBilin u u - weakPoissonLoad f u

/-- Definitional unfolding of `weakDeepRitzObj`. -/
theorem weakDeepRitzObj_def (f : L2UnitInterval) (u : H1ZeroUnitInterval) :
    weakDeepRitzObj f u = (1 / 2 : ℝ) * weakPoissonBilin u u - weakPoissonLoad f u := rfl

/-- Completion of the square for `weakDeepRitzObj` around `weakPoissonSol f`. -/
theorem weakDeepRitzObj_eq_error_energy (f : L2UnitInterval) (u : H1ZeroUnitInterval) :
    weakDeepRitzObj f u =
      (1 / 2 : ℝ) * weakPoissonBilin (u - weakPoissonSol f) (u - weakPoissonSol f) -
        (1 / 2 : ℝ) * weakPoissonBilin (weakPoissonSol f) (weakPoissonSol f) := by
  rw [weakDeepRitzObj_def, ← weakPoissonBilin_weakPoissonSol f u]
  simp only [map_sub, sub_apply]; rw [weakPoissonBilin_symm u (weakPoissonSol f)]; ring

/-- `weakPoissonSol f` attains the global minimum of `weakDeepRitzObj f`. -/
theorem isLeast_weakDeepRitzObj (f : L2UnitInterval) :
    IsLeast (range (weakDeepRitzObj f)) (weakDeepRitzObj f (weakPoissonSol f)) :=
  (isLeast_and_unique_of_eq_poisson_energy (weakPoissonSol f) _
    (weakDeepRitzObj_eq_error_energy f)).1

/-- `weakPoissonSol f` is the unique global minimizer of `weakDeepRitzObj f`. -/
theorem forall_weakDeepRitzObj_le_iff (f : L2UnitInterval) (u : H1ZeroUnitInterval) :
    (∀ w : H1ZeroUnitInterval, weakDeepRitzObj f u ≤ weakDeepRitzObj f w) ↔ u = weakPoissonSol f :=
  (isLeast_and_unique_of_eq_poisson_energy (weakPoissonSol f) _
    (weakDeepRitzObj_eq_error_energy f)).2 u

/-- The Uzawa residual step energy functional
$\mathcal{L}_k(r) = \tfrac{1}{2} b(r, r) + b(u_k, r) - \ell_f(r)$ on `H1ZeroUnitInterval`. -/
def weakUzawaStepObj (f : L2UnitInterval) (u_k r : H1ZeroUnitInterval) : ℝ :=
  (1 / 2 : ℝ) * weakPoissonBilin r r + weakPoissonBilin u_k r - weakPoissonLoad f r

/-- Definitional unfolding of `weakUzawaStepObj`. -/
theorem weakUzawaStepObj_def (f : L2UnitInterval) (u_k r : H1ZeroUnitInterval) :
    weakUzawaStepObj f u_k r =
      (1 / 2 : ℝ) * weakPoissonBilin r r + weakPoissonBilin u_k r - weakPoissonLoad f r := rfl

/-- Exact Dirichlet-energy error identity for `weakUzawaStepObj`. -/
theorem weakUzawaStepObj_eq_error_energy (f : L2UnitInterval) (u_k r : H1ZeroUnitInterval) :
    weakUzawaStepObj f u_k r =
      (1 / 2 : ℝ) *
          weakPoissonBilin (r - (weakPoissonSol f - u_k)) (r - (weakPoissonSol f - u_k)) -
        (1 / 2 : ℝ) *
          weakPoissonBilin (weakPoissonSol f - u_k) (weakPoissonSol f - u_k) := by
  set e_k := weakPoissonSol f - u_k
  have he : weakPoissonBilin u_k r - weakPoissonLoad f r = -weakPoissonBilin e_k r := by
    rw [← weakPoissonBilin_weakPoissonSol f r]; simp only [e_k, map_sub, sub_apply]; ring
  rw [weakUzawaStepObj_def, add_sub_assoc, he]; simp only [map_sub, sub_apply]
  rw [weakPoissonBilin_symm r e_k]; ring

/-- `weakPoissonSol f - u_k` attains the global minimum of `weakUzawaStepObj f u_k`. -/
theorem isLeast_weakUzawaStepObj (f : L2UnitInterval) (u_k : H1ZeroUnitInterval) :
    IsLeast (range (weakUzawaStepObj f u_k))
      (weakUzawaStepObj f u_k (weakPoissonSol f - u_k)) :=
  (isLeast_and_unique_of_eq_poisson_energy (weakPoissonSol f - u_k) _
    (weakUzawaStepObj_eq_error_energy f u_k)).1

/-- `weakPoissonSol f - u_k` is the unique global minimizer of `weakUzawaStepObj f u_k`. -/
theorem forall_weakUzawaStepObj_le_iff (f : L2UnitInterval) (u_k r : H1ZeroUnitInterval) :
    (∀ w : H1ZeroUnitInterval, weakUzawaStepObj f u_k r ≤ weakUzawaStepObj f u_k w) ↔
      r = weakPoissonSol f - u_k :=
  (isLeast_and_unique_of_eq_poisson_energy (weakPoissonSol f - u_k) _
    (weakUzawaStepObj_eq_error_energy f u_k)).2 r

/-! ### Manufactured sine eigenmodes and parabolic boundary cutoff -/

/-- The smooth manufactured sine mode $u_m^*(x) = \sin(m \pi x)$ for $m \in \mathbb{N}$. -/
def sineModeFun (m : ℕ) (x : ℝ) : ℝ := Real.sin ((m : ℝ) * Real.pi * x)

/-- Definitional unfolding of `sineModeFun`. -/
theorem sineModeFun_def (m : ℕ) (x : ℝ) : sineModeFun m x = Real.sin ((m : ℝ) * Real.pi * x) := rfl

/-- The manufactured sine forcing $f_m(x) = (m \pi)^2 \sin(m \pi x)$. -/
def sineForcingFun (m : ℕ) (x : ℝ) : ℝ :=
  ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * x)

/-- Definitional unfolding of `sineForcingFun`. -/
theorem sineForcingFun_def (m : ℕ) (x : ℝ) :
    sineForcingFun m x = ((m : ℝ) * Real.pi) ^ 2 * Real.sin ((m : ℝ) * Real.pi * x) := rfl

private lemma deriv_sineModeFun (m : ℕ) :
    deriv (sineModeFun m) = fun x ↦ (m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * x) := by
  ext x
  have hd : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
  have hsin : HasDerivAt (sineModeFun m)
      (Real.cos ((m : ℝ) * Real.pi * x) * ((m : ℝ) * Real.pi)) x := hd.sin
  rw [hsin.deriv, mul_comm]

/-- Existence of the Sobolev eigenmode representing `sineModeFun m` in `H1ZeroUnitInterval`. -/
theorem exists_sineModeH1Zero (m : ℕ) :
    ∃ u : H1ZeroUnitInterval,
      (TauCeti.W1p.value u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] sineModeFun m ∧
      (TauCeti.W1p.gradient u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun x ↦ (m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * x) := by
  have hcd : ContDiff ℝ 1 (sineModeFun m) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id : ContDiff ℝ 1 _)
  obtain ⟨u, hv, hg⟩ := exists_h1Zero_of_contDiff_one (g := sineModeFun m) hcd
    (by rw [sineModeFun_def, mul_neg_one, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero])
    (by rw [sineModeFun_def, mul_one, Real.sin_nat_mul_pi])
  rw [deriv_sineModeFun m] at hg
  exact ⟨u, hv, hg⟩

/-- Lift of the manufactured sine eigenmode $x \mapsto \sin(m \pi x)$ to `H1ZeroUnitInterval`. -/
def sineModeH1Zero (m : ℕ) : H1ZeroUnitInterval := (exists_sineModeH1Zero m).choose

/-- Almost everywhere value of `sineModeH1Zero m`. -/
theorem value_sineModeH1Zero_ae (m : ℕ) :
    (TauCeti.W1p.value (sineModeH1Zero m).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      sineModeFun m :=
  (exists_sineModeH1Zero m).choose_spec.1

/-- Almost everywhere weak gradient of `sineModeH1Zero m`. -/
theorem gradient_sineModeH1Zero_ae (m : ℕ) :
    (TauCeti.W1p.gradient (sineModeH1Zero m).1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun x ↦ (m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * x) :=
  (exists_sineModeH1Zero m).choose_spec.2

/-- Existence of the $L^2(-1, 1)$ forcing element representing `sineForcingFun m`. -/
theorem exists_sineForcingL2 (m : ℕ) :
    ∃ f : L2UnitInterval,
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] sineForcingFun m := by
  have hc : Continuous (sineForcingFun m) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hm : MemLp (sineForcingFun m) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact hc.continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  exact ⟨hm.toLp (sineForcingFun m), hm.coeFn_toLp⟩

/-- Lift of $x \mapsto (m \pi)^2 \sin(m \pi x)$ to `L2UnitInterval`. -/
def sineForcingL2 (m : ℕ) : L2UnitInterval := (exists_sineForcingL2 m).choose

/-- Almost everywhere identification of `sineForcingL2 m` with `sineForcingFun m`. -/
theorem coeFn_sineForcingL2_ae (m : ℕ) :
    (sineForcingL2 m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] sineForcingFun m :=
  (exists_sineForcingL2 m).choose_spec

/-- For every nonzero frequency $m \ne 0$, `sineModeH1Zero m` is nonzero in `H1ZeroUnitInterval`. -/
theorem sineModeH1Zero_ne_zero {m : ℕ} (hm : m ≠ 0) : sineModeH1Zero m ≠ 0 := by
  intro h0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have ht_mem : (1 / (2 * (m : ℝ)) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hm)
    refine ⟨by linarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) by positivity], ?_⟩
    rw [div_le_one (by positivity)]; linarith
  let sinMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun s ↦ sineModeFun m s.1,
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL neg_one_lt_one (sineModeH1Zero m).1 = sinMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one _ _).2
    filter_upwards [value_sineModeH1Zero_ae m, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs, projIcc_of_mem neg_one_lt_one.le (Ioo_subset_Icc_self hsI)]; rfl
  have hrep0 : sinMap ⟨1 / (2 * (m : ℝ)), ht_mem⟩ = 0 := by
    rw [← hrep, show (sineModeH1Zero m).1 = 0 from congrArg Subtype.val h0, map_zero,
      ContinuousMap.zero_apply]
  change Real.sin ((m : ℝ) * Real.pi * (1 / (2 * (m : ℝ)))) = 0 at hrep0
  rw [show (m : ℝ) * Real.pi * (1 / (2 * (m : ℝ))) = Real.pi / 2 by field_simp [hm_pos.ne'],
    Real.sin_pi_div_two] at hrep0
  exact one_ne_zero hrep0

/-- For every $m \in \mathbb{N}$, `weakPoissonSol (sineForcingL2 m) = sineModeH1Zero m`. -/
@[simp, grind =] theorem weakPoissonSol_sineForcingL2 (m : ℕ) :
    weakPoissonSol (sineForcingL2 m) = sineModeH1Zero m := by
  symm; apply eq_weakPoissonSol; intro v
  rw [weakPoissonBilin_apply, weakPoissonLoad_apply]
  let g : ℝ → ℝ := fun x ↦ (m : ℝ) * Real.pi * Real.cos ((m : ℝ) * Real.pi * x)
  have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ (m : ℝ) * Real.pi * x) := contDiff_const.mul contDiff_id
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.mul (Real.contDiff_cos.comp hlin)
  have hdg : deriv g = fun x ↦ -sineForcingFun m x := by
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have hcos : HasDerivAt g
        ((m : ℝ) * Real.pi * (-Real.sin ((m : ℝ) * Real.pi * x) * ((m : ℝ) * Real.pi))) x := by
      simpa [g] using (hd.cos).const_mul ((m : ℝ) * Real.pi)
    rw [hcos.deriv, sineForcingFun_def]; ring
  obtain ⟨w, hvw, hgw_ae⟩ := exists_w1p_of_contDiff_one hg_cd
  let gMap : C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun s ↦ g s.1, hg_cd.continuous.comp continuous_subtype_val⟩
  have hrep_w : TauCeti.W1p.intervalRepresentativeL neg_one_lt_one w = gMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff neg_one_lt_one _ _).2
    filter_upwards [hvw, ae_restrict_mem measurableSet_Ioo] with s hs hsI
    rw [hs, projIcc_of_mem neg_one_lt_one.le (Ioo_subset_Icc_self hsI)]; rfl
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub neg_one_lt_one w v.1
  have htrace := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule neg_one_lt_one v.2
  rw [htrace, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hLHS : ∫ x in Ioo (-1 : ℝ) 1,
      TauCeti.W1p.gradient (sineModeH1Zero m).1 x * TauCeti.W1p.gradient v.1 x =
      ∫ t in (-1 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL neg_one_lt_one w
          (projIcc (-1) 1 neg_one_lt_one.le t) * TauCeti.W1p.gradient v.1 t := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_sineModeH1Zero_ae m, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hrep_w, projIcc_of_mem neg_one_lt_one.le (Ioo_subset_Icc_self htI)]; rfl
  have hRHS : -∫ t in (-1 : ℝ)..1, TauCeti.W1p.gradient w t *
      TauCeti.W1p.intervalRepresentativeL neg_one_lt_one v.1 (projIcc (-1) 1 neg_one_lt_one.le t) =
      ∫ x in Ioo (-1 : ℝ) 1, sineForcingL2 m x * TauCeti.W1p.value v.1 x := by
    rw [intervalIntegral.integral_of_le neg_one_lt_one.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hgw_ae, coeFn_sineForcingL2_ae m,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one v.1] with t hgw hf hv
    rw [hgw, hdg, hf, hv]; ring
  exact hLHS.trans (hibp.trans hRHS)

/-- Low-frequency baseline manufactured solution specialization ($m = 1$). -/
theorem weakPoissonSol_sineForcing_one :
    sineModeH1Zero 1 ≠ 0 ∧ weakPoissonSol (sineForcingL2 1) = sineModeH1Zero 1 :=
  ⟨sineModeH1Zero_ne_zero one_ne_zero, weakPoissonSol_sineForcingL2 1⟩

/-- High-frequency manufactured solution specialization ($m = 40$). -/
theorem weakPoissonSol_sineForcing_forty :
    sineModeH1Zero 40 ≠ 0 ∧ weakPoissonSol (sineForcingL2 40) = sineModeH1Zero 40 :=
  ⟨sineModeH1Zero_ne_zero (by norm_num), weakPoissonSol_sineForcingL2 40⟩

/-- The smooth parabolic boundary cutoff $\xi(x) = 1 - x^2$ on $[-1, 1]$. -/
def parabolicCutoff (x : ℝ) : ℝ := 1 - x ^ 2

/-- Definitional unfolding of `parabolicCutoff`. -/
theorem parabolicCutoff_def (x : ℝ) : parabolicCutoff x = 1 - x ^ 2 := rfl

@[simp, grind =] theorem parabolicCutoff_neg_one : parabolicCutoff (-1) = 0 := by
  norm_num [parabolicCutoff_def]
@[simp, grind =] theorem parabolicCutoff_one : parabolicCutoff 1 = 0 := by
  norm_num [parabolicCutoff_def]

/-- Smoothness of `parabolicCutoff`. -/
theorem contDiff_parabolicCutoff : ContDiff ℝ ⊤ parabolicCutoff :=
  contDiff_const.sub (contDiff_id.pow 2)

/-- Existence of $x \mapsto z(x)(1 - x^2)$ in `H1ZeroUnitInterval` for $z \in C^1(\mathbb{R})$. -/
theorem exists_mulParabolicCutoffH1Zero {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z) :
    ∃ u : H1ZeroUnitInterval,
      (TauCeti.W1p.value u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun x ↦ z x * parabolicCutoff x := by
  obtain ⟨u, hv, -⟩ := exists_h1Zero_of_contDiff_one (g := fun x ↦ z x * parabolicCutoff x)
    (hz.mul (contDiff_parabolicCutoff.of_le le_top)) (by simp) (by simp)
  exact ⟨u, hv⟩

/-- Hard-boundary neural network ansatz $x \mapsto z(x)(1 - x^2)$ in `H1ZeroUnitInterval`. -/
def mulParabolicCutoffH1Zero (z : ℝ → ℝ) (hz : ContDiff ℝ 1 z) : H1ZeroUnitInterval :=
  (exists_mulParabolicCutoffH1Zero hz).choose

/-- Almost everywhere value of `mulParabolicCutoffH1Zero z hz`. -/
theorem value_mulParabolicCutoffH1Zero_ae (z : ℝ → ℝ) (hz : ContDiff ℝ 1 z) :
    (TauCeti.W1p.value (mulParabolicCutoffH1Zero z hz).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 1)] fun x ↦ z x * parabolicCutoff x :=
  (exists_mulParabolicCutoffH1Zero hz).choose_spec


end Papers.arxiv_2603_12982

end
