module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Papers.arxiv_2606_18221.ConservationLaw

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# One-Dimensional Linear Advection Benchmark and Periodic Transport

Mathematical formalization (under standard Lean axioms) of Section 4.1 and Appendix B.3.1 of Hao
Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation
Laws* (`arXiv:2606.18221v2`):

1. **Classical and distributional linear advection transport**: `advectionFlux1D`, traveling wave
   `advectionWave c u₀ t x = u₀ (x - c * t)`, classical conservation-law solutions
   (`isClassicalConservationSolution_advectionWave`,
   `tauCeti_isClassicalConservationSolution_advectionWave`), and distributional weak conservation
   solutions (`isWeakConservationSolution_advectionWave`) for arbitrary locally integrable initial
   data (including discontinuous step profiles).
2. **Periodic return and non-dissipative $L^1([0, 1])$ preservation**: spatial periodicity
   preservation (`periodic_advectionWave`), exact integer-period return
   (`advectionWave_return_period`) specialized to $c = 1, T = 3$ (`advectionWave_unit_three`) and
   $c = 1, T = 6$ (`advectionWave_unit_six`), and exact $L^1([0, 1])$ norm preservation
   (`intervalIntegral_abs_advectionWave_zero_one`, `integral_abs_advectionWave_Icc_zero_one`).
3. **Discontinuous piecewise-constant and smooth Fourier periodic initial data**: `1`-periodic
   piecewise-constant family `piecewiseConstPeriodic` covering both two- and three-segment
   partitions (`pairwise_disjoint_twoSegment`, `not_continuous_piecewiseConstPeriodic_twoSegment`,
   `pairwise_disjoint_threeSegment`, `not_continuous_piecewiseConstPeriodic_threeSegment`,
   `isWeakConservationSolution_piecewiseConstPeriodic`), and smooth zero-mean `1`-periodic Fourier
   series `fourierPeriodic1D` (`contDiff_fourierPeriodic1D`, `periodic_fourierPeriodic1D`,
   `integral_fourierPeriodic1D_Icc_zero_one`, `intervalIntegral_fourierPeriodic1D_zero_one`).

## Main declarations

- `Papers.arxiv_2606_18221.advectionFlux1D`, `Papers.arxiv_2606_18221.advectionWave`,
  `Papers.arxiv_2606_18221.isClassicalConservationSolution_advectionWave`,
  `Papers.arxiv_2606_18221.tauCeti_isClassicalConservationSolution_advectionWave`,
  `Papers.arxiv_2606_18221.isWeakConservationSolution_advectionWave`.
- `Papers.arxiv_2606_18221.periodic_advectionWave`,
  `Papers.arxiv_2606_18221.advectionWave_return_period`,
  `Papers.arxiv_2606_18221.advectionWave_unit_three`,
  `Papers.arxiv_2606_18221.advectionWave_unit_six`,
  `Papers.arxiv_2606_18221.integral_abs_advectionWave_Icc_zero_one`.
- `Papers.arxiv_2606_18221.piecewiseConstPeriodic`,
  `Papers.arxiv_2606_18221.not_continuous_piecewiseConstPeriodic_twoSegment`,
  `Papers.arxiv_2606_18221.not_continuous_piecewiseConstPeriodic_threeSegment`,
  `Papers.arxiv_2606_18221.isWeakConservationSolution_piecewiseConstPeriodic`,
  `Papers.arxiv_2606_18221.fourierPeriodic1D`,
  `Papers.arxiv_2606_18221.integral_fourierPeriodic1D_Icc_zero_one`.

## Source correspondence

- `secs/results.tex`: Section 4.1
  (`\label{subsec:results_convection}`, `\eqref{eq:convection_pde}`, lines 84–161).
- `secs/appendix.tex`: Appendix B.3.1 (lines 367–381).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open MeasureTheory Set Filter Topology
open NumericalAnalysis.FiniteVolume

section LinearAdvection

/-- One-dimensional linear advection flux $f_c(u) = c u$ on `Fin 1 → ℝ`. -/
def advectionFlux1D (c u : ℝ) : Fin 1 → ℝ := fun _ ↦ c * u

theorem advectionFlux1D_def (c u : ℝ) : advectionFlux1D c u = fun _ ↦ c * u := by rfl
@[simp, grind =] theorem advectionFlux1D_apply (c u : ℝ) (i : Fin 1) :
    advectionFlux1D c u i = c * u := by rfl

/-- Unit-speed advection flux identity $f_1(u) = u$. -/
theorem advectionFlux1D_one (u : ℝ) (i : Fin 1) : advectionFlux1D 1 u i = u := by
  simp [advectionFlux1D_apply]

/-- Traveling-wave transport solution $u(t, x) = u_0(x - c t)$ of $\partial_t u + c\,\partial_x u =
0$. -/
def advectionWave (c : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ := u₀ (x - c * t)

theorem advectionWave_def (c : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    advectionWave c u₀ t x = u₀ (x - c * t) := by rfl
@[simp, grind =] theorem advectionWave_apply (c : ℝ) (u₀ : ℝ → ℝ) (t x : ℝ) :
    advectionWave c u₀ t x = u₀ (x - c * t) := by rfl

/-- Initial-time identity `advectionWave c u₀ 0 x = u₀ x`. -/
@[grind =] theorem advectionWave_zero (c : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    advectionWave c u₀ 0 x = u₀ x := by simp [advectionWave_apply]

/-- Temporal derivative of `advectionWave c u₀` when `u₀` is differentiable at `x - c * t`. -/
theorem hasDerivAt_advectionWave_time (c : ℝ) {u₀ : ℝ → ℝ} {t x : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (x - c * t)) :
    HasDerivAt (fun s ↦ advectionWave c u₀ s x) (-(c * deriv u₀ (x - c * t))) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
  exact (hu₀.hasDerivAt.scomp t hsub).congr_deriv (by ring)

/-- Spatial derivative of `advectionWave c u₀` when `u₀` is differentiable at `x - c * t`. -/
theorem hasDerivAt_advectionWave_space (c : ℝ) {u₀ : ℝ → ℝ} {t x : ℝ}
    (hu₀ : DifferentiableAt ℝ u₀ (x - c * t)) :
    HasDerivAt (fun y ↦ advectionWave c u₀ t y) (deriv u₀ (x - c * t)) x :=
  (hu₀.hasDerivAt.scomp x ((hasDerivAt_id' x).sub_const (c * t))).congr_deriv (by simp)

/-- Pointwise advection PDE $\partial_t u + c\,\partial_x u = 0$ for differentiable `u₀`. -/
theorem deriv_advectionWave_add_mul_eq_zero (c : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) (t x : ℝ) :
    deriv (fun s ↦ advectionWave c u₀ s x) t +
      c * deriv (fun y ↦ advectionWave c u₀ t y) x = 0 := by
  rw [(hasDerivAt_advectionWave_time c (hu₀ (x - c * t))).deriv,
    (hasDerivAt_advectionWave_space c (hu₀ (x - c * t))).deriv]
  ring

/-- Classical multidimensional conservation-law verification (`IsClassicalConservationSolution`)
on any spatial domain $\Omega \subseteq \mathbb{R}^1$ for `advectionWave c u₀` with differentiable
`u₀`. -/
theorem isClassicalConservationSolution_advectionWave (c : ℝ) (Ω : Set (Fin 1 → ℝ)) {u₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) :
    IsClassicalConservationSolution
      (fun _ : Fin 1 ↦ fun v : Fin 1 → ℝ ↦ advectionFlux1D c (v 0)) Ω
      (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ u₀ (x 0))
      (fun (x : Fin 1 → ℝ) (t : ℝ) (_ : Fin 1) ↦ advectionWave c u₀ t (x 0)) := by
  rw [isClassicalConservationSolution_iff]
  let proj0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hflux : ∀ (x : Fin 1 → ℝ) (t : ℝ),
      HasFDerivAt (fun y : Fin 1 → ℝ ↦ c * advectionWave c u₀ t (y 0))
        ((c * deriv u₀ (x 0 - c * t)) • proj0) x := fun x t ↦ by
    have hcomp := ((hasDerivAt_advectionWave_space c (hu₀ (x 0 - c * t))).const_mul
      c).comp_hasFDerivAt x proj0.hasFDerivAt
    exact hcomp
  refine ⟨fun x _ ↦ by ext i; simp, fun x _ t _ ↦ ⟨?_, fun _ ↦ ?_⟩, fun x _ t _ _ ↦ ?_⟩
  · exact differentiableAt_pi.mpr fun _ ↦
      (hasDerivAt_advectionWave_time c (hu₀ (x 0 - c * t))).differentiableAt
  · exact differentiableAt_pi.mpr fun _ ↦ (hflux x t).differentiableAt
  · simp only [Fin.sum_univ_one, advectionFlux1D_apply]
    rw [(hasDerivAt_advectionWave_time c (hu₀ (x 0 - c * t))).deriv, (hflux x t).fderiv]
    simp [proj0, Pi.single_eq_same]

/-- Bridge to `TauCeti.PDE.IsClassicalConservationSolution` for differentiable `u₀`. -/
theorem tauCeti_isClassicalConservationSolution_advectionWave (c : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Differentiable ℝ u₀) :
    TauCeti.PDE.IsClassicalConservationSolution (fun v ↦ c * v) univ univ
      (Function.uncurry (advectionWave c u₀)) := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  intro t _ x _
  have ht := hasDerivAt_advectionWave_time c (hu₀ (x - c * t))
  have hx := (hasDerivAt_advectionWave_space c (hu₀ (x - c * t))).const_mul c
  refine ⟨ht.differentiableAt, hx.differentiableAt, ?_⟩
  change deriv (fun s ↦ advectionWave c u₀ s x) t +
    deriv (fun y ↦ c * advectionWave c u₀ t y) x = 0
  rw [ht.deriv, hx.deriv]; ring

private lemma integral_fin1_eq_integral_real (g : ℝ → ℝ) :
    (∫ x : Fin 1 → ℝ, g (x 0)) = ∫ y : ℝ, g y :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g

/-- Distributional weak conservation solution (`IsWeakConservationSolution`) for `advectionWave c
u₀` under arbitrary locally integrable initial data `u₀` (including discontinuous profiles). -/
theorem isWeakConservationSolution_advectionWave (c : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : LocallyIntegrable u₀ volume) :
    IsWeakConservationSolution (advectionFlux1D c)
      (fun x : Fin 1 → ℝ ↦ u₀ (x 0))
      (fun t (x : Fin 1 → ℝ) ↦ advectionWave c u₀ t (x 0)) := by
  rw [isWeakConservationSolution_iff]
  intro φ hφ hsupp
  let ψ : ℝ → ℝ → ℝ := fun t y ↦ φ t (fun _ ↦ y)
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd))
  let Φ : ℝ → ℝ → ℝ := fun t z ↦ ψ t (z + c * t)
  have hΦ : ContDiff ℝ 1 (Function.uncurry Φ) :=
    hψ.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst)))
  have hΦ_supp : HasCompactSupport (Function.uncurry Φ) := by
    let shearInv : ℝ × (Fin 1 → ℝ) → ℝ × ℝ := fun p ↦ (p.1, p.2 0 - c * p.1)
    have hcont : Continuous shearInv :=
      continuous_fst.prodMk (((continuous_apply 0).comp continuous_snd).sub
        (continuous_const.mul continuous_fst))
    refine HasCompactSupport.of_support_subset_isCompact (hsupp.image hcont) fun q hq ↦ ?_
    exact ⟨(q.1, fun _ ↦ q.2 + c * q.1), subset_tsupport (Function.uncurry φ) hq,
      Prod.ext rfl (by simp [shearInv])⟩
  have hinit : (∫ x : Fin 1 → ℝ, u₀ (x 0) * φ 0 x) = ∫ z : ℝ, u₀ z * Φ 0 z := by
    have hcongr : ∀ x : Fin 1 → ℝ, u₀ (x 0) * φ 0 x = u₀ (x 0) * Φ 0 (x 0) := fun x ↦ by
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
      simp [Φ, ψ, hx]
    simp_rw [hcongr]
    exact integral_fin1_eq_integral_real (fun z ↦ u₀ z * Φ 0 z)
  have hchain : ∀ t z : ℝ,
      HasDerivAt (fun s ↦ Φ s z)
        (deriv (fun s ↦ φ s (fun _ ↦ z + c * t)) t +
          c * fderiv ℝ (φ t) (fun _ ↦ z + c * t) (Pi.single 0 1)) t := by
    intro t z
    have hpi : (fun s : ℝ ↦ (fun _ : Fin 1 ↦ z + c * s)) =
        fun s ↦ Pi.single (0 : Fin 1) (z + c * s) :=
      funext fun s ↦ funext fun i ↦ by fin_cases i; simp
    have h2 : HasDerivAt (fun s : ℝ ↦ fun _ : Fin 1 ↦ z + c * s) (Pi.single (0 : Fin 1) c) t := by
      rw [hpi]
      exact ((hasDerivAt_single (0 : Fin 1) (z + c * t)).scomp t
        (((hasDerivAt_id t).const_mul c).const_add z)).congr_deriv (by ext i; fin_cases i; simp)
    have hpath : HasDerivAt (fun s : ℝ ↦ (s, fun _ : Fin 1 ↦ z + c * s))
        ((1 : ℝ), Pi.single (0 : Fin 1) c) t := (hasDerivAt_id t).prodMk h2
    have hcomp :=
      ((hφ.differentiable one_ne_zero (t, fun _ ↦ z + c * t)).hasFDerivAt).comp_hasDerivAt t hpath
    refine hcomp.congr_deriv ?_
    have hdecomp : ((1 : ℝ), Pi.single (0 : Fin 1) c) =
        ((1 : ℝ), (0 : Fin 1 → ℝ)) + c • ((0 : ℝ), Pi.single (0 : Fin 1) (1 : ℝ)) := by
      ext i; · simp
      · fin_cases i; simp [Pi.single_eq_same]
    rw [hdecomp, map_add, map_smul, smul_eq_mul,
      ← testFun_deriv_time_eq hφ t (fun _ ↦ z + c * t),
      ← testFun_fderiv_space_eq hφ t (fun _ ↦ z + c * t) 0]
  have hinner : ∀ t : ℝ,
      (∫ x : Fin 1 → ℝ,
        (advectionWave c u₀ t (x 0) * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin 1, advectionFlux1D c (advectionWave c u₀ t (x 0)) i *
            fderiv ℝ (φ t) x (Pi.single i 1))) =
      ∫ z : ℝ, u₀ z * deriv (fun s ↦ Φ s z) t := by
    intro t
    let H : ℝ → ℝ := fun y ↦ u₀ (y - c * t) *
      (deriv (fun s ↦ φ s (fun _ ↦ y)) t +
        c * fderiv ℝ (φ t) (fun _ ↦ y) (Pi.single 0 1))
    have hpt : ∀ x : Fin 1 → ℝ,
        advectionWave c u₀ t (x 0) * deriv (fun s ↦ φ s x) t +
          (∑ i : Fin 1, advectionFlux1D c (advectionWave c u₀ t (x 0)) i *
            fderiv ℝ (φ t) x (Pi.single i 1)) = H (x 0) := fun x ↦ by
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by fin_cases i; rfl
      simp only [H, Fin.sum_univ_one, advectionWave_apply, advectionFlux1D_apply]
      conv_lhs => rw [← hx]
      ring
    simp_rw [hpt]
    rw [integral_fin1_eq_integral_real H, ← integral_add_right_eq_self H (c * t)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [H]
    rw [(hchain t z).deriv, add_sub_cancel_right]
  simp_rw [hinner]
  let dΦ : ℝ × ℝ → ℝ := fun q ↦ deriv (fun s ↦ Φ s q.2) q.1
  have hdΦ_eq : ∀ q : ℝ × ℝ, dΦ q = fderiv ℝ (Function.uncurry Φ) q (1, 0) := fun q ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (((hΦ.differentiable one_ne_zero q).hasFDerivAt).comp_hasDerivAt q.1 h1).deriv
  have hdΦ_cont : Continuous dΦ := by
    rw [funext hdΦ_eq]; exact (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdΦ_supp : HasCompactSupport dΦ := by
    refine HasCompactSupport.of_support_subset_isCompact hΦ_supp fun q hq ↦ ?_
    by_contra hnot
    exact hq (by rw [hdΦ_eq q, fderiv_of_notMem_tsupport ℝ hnot]; simp)
  obtain ⟨R, _, hR⟩ := hdΦ_supp.isBounded.exists_pos_norm_lt
  obtain ⟨M₀, hM₀⟩ := hdΦ_supp.bddAbove_image (continuous_norm.comp hdΦ_cont).continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ u₀ q.2 * deriv (fun s ↦ Φ s q.2) q.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have ht_int : Integrable ((Icc (-R) R).indicator (fun _ : ℝ ↦ M)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have hz_int : Integrable ((Icc (-R) R).indicator (fun z : ℝ ↦ ‖u₀ z‖)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        ((hu₀.integrableOn_isCompact isCompact_Icc).norm)
    have hdom := ht_int.mul_prod hz_int
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ u₀ q.2 * dΦ q) (volume.prod volume) :=
      (hu₀.aestronglyMeasurable.comp_snd).mul hdΦ_cont.aestronglyMeasurable
    have hfull : Integrable (fun q : ℝ × ℝ ↦ u₀ q.2 * dΦ q) (volume.prod volume) := by
      refine hdom.mono' hmeas (Eventually.of_forall fun q ↦ ?_)
      by_cases hq : q ∈ tsupport dΦ
      · have hnorm_lt := hR q hq
        rw [Prod.norm_def] at hnorm_lt
        have ht_mem : q.1 ∈ Icc (-R) R :=
          abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hnorm_lt))
        have hz_mem : q.2 ∈ Icc (-R) R :=
          abs_le.mp (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hnorm_lt))
        have hd_le : ‖dΦ q‖ ≤ M := (hM₀ ⟨q, hq, rfl⟩).trans (le_max_left M₀ 0)
        simp only [Real.norm_eq_abs, abs_mul, indicator_of_mem ht_mem, indicator_of_mem hz_mem]
        rw [mul_comm |u₀ q.2|]
        exact mul_le_mul_of_nonneg_right hd_le (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, norm_zero]
        exact mul_nonneg (indicator_nonneg (fun _ _ ↦ hM_nn) q.1)
          (indicator_nonneg (fun z _ ↦ norm_nonneg (u₀ z)) q.2)
    exact hfull.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [hinit, integral_integral_swap hprod_int]
  have hftc : ∀ z : ℝ,
      ∫ t in Ioi (0 : ℝ), u₀ z * deriv (fun s ↦ Φ s z) t = -(u₀ z * Φ 0 z) := fun z ↦ by
    have hΦz : ContDiff ℝ 1 (fun s ↦ Φ s z) := hΦ.comp (contDiff_id.prodMk contDiff_const)
    have hΦz_supp : HasCompactSupport (fun s ↦ Φ s z) :=
      HasCompactSupport.of_support_subset_isCompact (hΦ_supp.image continuous_fst)
        fun s hs ↦ ⟨(s, z), subset_tsupport (Function.uncurry Φ) hs, rfl⟩
    rw [integral_const_mul, hΦz_supp.integral_Ioi_deriv_eq hΦz 0, mul_neg]
  simp_rw [hftc, integral_neg, add_neg_cancel]

/-- Spatial periodicity preservation under linear advection transport. -/
theorem periodic_advectionWave (c : ℝ) {u₀ : ℝ → ℝ} {P : ℝ} (hu₀ : Function.Periodic u₀ P)
    (t : ℝ) :
    Function.Periodic (advectionWave c u₀ t) P :=
  fun x ↦ by
    simp only [advectionWave_apply, show x + P - c * t = x - c * t + P by ring, hu₀ (x - c * t)]

/-- Exact integer-period return when $c \cdot T = n \in \mathbb{Z}$ for any `1`-periodic `u₀`. -/
theorem advectionWave_return_period {c T : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : Function.Periodic u₀ 1) {n : ℤ} (hT : c * T = (n : ℝ)) (x : ℝ) :
    advectionWave c u₀ T x = u₀ x := by
  rw [advectionWave_apply, hT]
  simpa using hu₀.sub_int_mul_eq (x := x) n

/-- Unit-speed integer-horizon return `advectionWave 1 u₀ n x = u₀ x`. -/
theorem advectionWave_unit_int {u₀ : ℝ → ℝ} (hu₀ : Function.Periodic u₀ 1) (n : ℤ) (x : ℝ) :
    advectionWave 1 u₀ (n : ℝ) x = u₀ x :=
  advectionWave_return_period hu₀ (one_mul (n : ℝ)) x

/-- Exact return at unit-speed horizon $c = 1, T = 3$. -/
theorem advectionWave_unit_three {u₀ : ℝ → ℝ} (hu₀ : Function.Periodic u₀ 1) (x : ℝ) :
    advectionWave 1 u₀ 3 x = u₀ x :=
  advectionWave_return_period (n := 3) hu₀ (by norm_num) x

/-- Exact return at extended unit-speed horizon $c = 1, T = 6$. -/
theorem advectionWave_unit_six {u₀ : ℝ → ℝ} (hu₀ : Function.Periodic u₀ 1) (x : ℝ) :
    advectionWave 1 u₀ 6 x = u₀ x :=
  advectionWave_return_period (n := 6) hu₀ (by norm_num) x

/-- Interval-integral $L^1([0, 1])$ norm preservation for any `1`-periodic locally integrable
`u₀`. -/
theorem intervalIntegral_abs_advectionWave_zero_one (c : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Function.Periodic u₀ 1) (hu₀_int : LocallyIntegrable u₀ volume) (t : ℝ) :
    IntervalIntegrable (fun x ↦ |advectionWave c u₀ t x|) volume 0 1 ∧
      (∫ x in (0 : ℝ)..1, |advectionWave c u₀ t x|) = ∫ x in (0 : ℝ)..1, |u₀ x| := by
  refine ⟨?_, ?_⟩
  · have hint0 : IntervalIntegrable u₀ volume (0 - c * t) (1 - c * t) :=
      intervalIntegrable_iff.mpr
        ((hu₀_int.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    have hcomp := hint0.abs.comp_sub_right (c * t)
    rwa [sub_add_cancel, sub_add_cancel] at hcomp
  · have hper : Function.Periodic (fun y ↦ |u₀ y|) 1 := fun y ↦ by simp [hu₀ y]
    simp only [advectionWave_apply]
    rw [intervalIntegral.integral_comp_sub_right (fun y ↦ |u₀ y|) (c * t)]
    simpa [sub_eq_add_neg, add_comm] using hper.intervalIntegral_add_eq (-(c * t)) 0

/-- Set-integral $L^1([0, 1])$ norm preservation on `Set.Icc 0 1`. -/
theorem integral_abs_advectionWave_Icc_zero_one (c : ℝ) {u₀ : ℝ → ℝ}
    (hu₀ : Function.Periodic u₀ 1) (hu₀_int : LocallyIntegrable u₀ volume) (t : ℝ) :
    (∫ x in Icc (0 : ℝ) 1, |advectionWave c u₀ t x|) = ∫ x in Icc (0 : ℝ) 1, |u₀ x| := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  exact (intervalIntegral_abs_advectionWave_zero_one c hu₀ hu₀_int t).2

/-- `1`-periodic piecewise-constant profile
$u_0(x) = \sum_{j = 1}^m a_j \mathbf{1}_{I_j}(\{x\})$ for an $m$-segment partition on $[0, 1)$. -/
noncomputable def piecewiseConstPeriodic {m : ℕ} (I : Fin m → Set ℝ) (a : Fin m → ℝ)
    (x : ℝ) : ℝ :=
  ∑ j : Fin m, (I j).indicator (fun _ ↦ a j) (Int.fract x)

theorem piecewiseConstPeriodic_def {m : ℕ} (I : Fin m → Set ℝ) (a : Fin m → ℝ) (x : ℝ) :
    piecewiseConstPeriodic I a x = ∑ j : Fin m, (I j).indicator (fun _ ↦ a j) (Int.fract x) := by
  rfl

@[simp, grind =] theorem piecewiseConstPeriodic_apply {m : ℕ} (I : Fin m → Set ℝ)
    (a : Fin m → ℝ) (x : ℝ) :
    piecewiseConstPeriodic I a x = ∑ j : Fin m, (I j).indicator (fun _ ↦ a j) (Int.fract x) := by
  rfl

/-- Agreement with $\sum_j a_j \mathbf{1}_{I_j}(x)$ on `[0, 1)`. -/
theorem piecewiseConstPeriodic_of_mem_Ico {m : ℕ} (I : Fin m → Set ℝ) (a : Fin m → ℝ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    piecewiseConstPeriodic I a x = ∑ j : Fin m, (I j).indicator (fun _ ↦ a j) x := by
  rw [piecewiseConstPeriodic_apply, Int.fract_eq_self.mpr ⟨hx.1, hx.2⟩]

/-- Exact `1`-periodicity of `piecewiseConstPeriodic I a`. -/
theorem periodic_piecewiseConstPeriodic {m : ℕ} (I : Fin m → Set ℝ) (a : Fin m → ℝ) :
    Function.Periodic (piecewiseConstPeriodic I a) 1 :=
  fun x ↦ by simp [piecewiseConstPeriodic_apply, Int.fract_add_one]

/-- Local Lebesgue integrability of `piecewiseConstPeriodic I a` for measurable segments `I j`. -/
theorem locallyIntegrable_piecewiseConstPeriodic {m : ℕ} {I : Fin m → Set ℝ}
    (hI : ∀ j : Fin m, MeasurableSet (I j)) (a : Fin m → ℝ) :
    LocallyIntegrable (piecewiseConstPeriodic I a) volume := by
  have hmeas : Measurable (piecewiseConstPeriodic I a) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.indicator (hI j)).comp measurable_fract
  have hbd : ∀ᵐ x : ℝ ∂volume, ‖piecewiseConstPeriodic I a x‖ ≤ ∑ j : Fin m, ‖a j‖ :=
    Eventually.of_forall fun x ↦
      (norm_sum_le Finset.univ _).trans
        (Finset.sum_le_sum fun j _ ↦ norm_indicator_le_norm_self (fun _ ↦ a j) (Int.fract x))
  exact (memLp_top_of_bound hmeas.aestronglyMeasurable (∑ j : Fin m, ‖a j‖) hbd).locallyIntegrable
    le_top

/-- Uniform amplitude bound $|u_0(x)| \le M$ for pairwise-disjoint segments with $|a_j| \le M$. -/
theorem abs_piecewiseConstPeriodic_le_of_disjoint {m : ℕ} {I : Fin m → Set ℝ} {a : Fin m → ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (I i) (I j))
    {M : ℝ} (hM0 : 0 ≤ M) (ha : ∀ j : Fin m, |a j| ≤ M) (x : ℝ) :
    |piecewiseConstPeriodic I a x| ≤ M := by
  rw [piecewiseConstPeriodic_apply]
  by_cases hex : ∃ j : Fin m, Int.fract x ∈ I j
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀, ha j₀]
    · intro j _ hjne
      simp [Set.disjoint_left.mp (hdisj hjne.symm) hj₀]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · push Not at hex
    have hzero : (∑ j : Fin m, (I j).indicator (fun _ ↦ a j) (Int.fract x)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
    rwa [hzero, abs_zero]

/-- Pairwise disjointness of a two-segment partition `![Ico 0 b, Ico b 1]`. -/
theorem pairwise_disjoint_twoSegment (b : ℝ) :
    Pairwise fun i j : Fin 2 ↦ Disjoint (![Ico (0 : ℝ) b, Ico b 1] i)
      (![Ico (0 : ℝ) b, Ico b 1] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx.2 hy.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy.2 hx.1

/-- Pairwise disjointness of a three-segment partition `![Ico 0 b₁, Ico b₁ b₂, Ico b₂ 1]` when
`b₁ ≤ b₂`. -/
theorem pairwise_disjoint_threeSegment {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    Pairwise fun i j : Fin 3 ↦ Disjoint (![Ico (0 : ℝ) b₁, Ico b₁ b₂, Ico b₂ 1] i)
      (![Ico (0 : ℝ) b₁, Ico b₁ b₂, Ico b₂ 1] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx.2 hy.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt (hx.2.trans_le hb) hy.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy.2 hx.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hx.2 hy.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt (hy.2.trans_le hb) hx.1
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy.2 hx.1

/-- Discontinuity and non-constancy witness for two-segment periodic step data on `[0, b)` and
`[b, 1)` with `b ∈ (0, 1)` and `a₀ ≠ a₁`. -/
theorem not_continuous_piecewiseConstPeriodic_twoSegment {b a₀ a₁ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (ha : a₀ ≠ a₁) :
    (∃ x y : ℝ, piecewiseConstPeriodic ![Ico (0 : ℝ) b, Ico b 1] ![a₀, a₁] x ≠
      piecewiseConstPeriodic ![Ico (0 : ℝ) b, Ico b 1] ![a₀, a₁] y) ∧
    ¬ Continuous (piecewiseConstPeriodic ![Ico (0 : ℝ) b, Ico b 1] ![a₀, a₁]) := by
  let u₀ := piecewiseConstPeriodic ![Ico (0 : ℝ) b, Ico b 1] ![a₀, a₁]
  have hu0 : u₀ 0 = a₀ := by
    dsimp only [u₀]
    rw [piecewiseConstPeriodic_of_mem_Ico _ _ ⟨le_rfl, zero_lt_one⟩, Fin.sum_univ_two]
    have hnot : (0 : ℝ) ∉ Ico b 1 := fun hm ↦ (not_le_of_gt hb0) hm.1
    simp [hb0, hnot]
  have hub : u₀ b = a₁ := by
    dsimp only [u₀]
    rw [piecewiseConstPeriodic_of_mem_Ico _ _ ⟨hb0.le, hb1⟩, Fin.sum_univ_two]
    simp [hb1]
  refine ⟨⟨0, b, by change u₀ 0 ≠ u₀ b; rw [hu0, hub]; exact ha⟩, fun hcont ↦ ?_⟩
  have hleft : ∀ᶠ x in 𝓝[<] b, u₀ x = a₀ := by
    filter_upwards [Ioo_mem_nhdsLT hb0] with x hx
    dsimp only [u₀]
    rw [piecewiseConstPeriodic_of_mem_Ico _ _ ⟨hx.1.le, hx.2.trans hb1⟩, Fin.sum_univ_two]
    have hnot : x ∉ Ico b 1 := fun hm ↦ (not_le_of_gt hx.2) hm.1
    simp [hx.1.le, hx.2, hnot]
  have htend1 : Tendsto u₀ (𝓝[<] b) (𝓝 a₁) :=
    hub ▸ (hcont.tendsto b).mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto u₀ (𝓝[<] b) (𝓝 a₀) :=
    tendsto_const_nhds.congr' (hleft.mono fun _ hx ↦ hx.symm)
  exact ha (tendsto_nhds_unique htend0 htend1)

/-- Discontinuity witness for three-segment periodic step data on `[0, b₁)`, `[b₁, b₂)`, and
`[b₂, 1)` with `0 < b₁ < b₂ < 1` and `a₀ ≠ a₁`. -/
theorem not_continuous_piecewiseConstPeriodic_threeSegment {b₁ b₂ a₀ a₁ a₂ : ℝ}
    (hb0 : 0 < b₁) (hb12 : b₁ < b₂) (hb2 : b₂ < 1) (ha : a₀ ≠ a₁) :
    ¬ Continuous (piecewiseConstPeriodic ![Ico (0 : ℝ) b₁, Ico b₁ b₂, Ico b₂ 1] ![a₀, a₁, a₂]) := by
  intro hcont
  let u₀ := piecewiseConstPeriodic ![Ico (0 : ℝ) b₁, Ico b₁ b₂, Ico b₂ 1] ![a₀, a₁, a₂]
  have hub : u₀ b₁ = a₁ := by
    dsimp only [u₀]
    rw [piecewiseConstPeriodic_of_mem_Ico _ _ ⟨hb0.le, hb12.trans hb2⟩, Fin.sum_univ_three]
    have hn2 : b₁ ∉ Ico b₂ 1 := fun hm ↦ (not_le_of_gt hb12) hm.1
    simp [hb12, hn2]
  have hleft : ∀ᶠ x in 𝓝[<] b₁, u₀ x = a₀ := by
    filter_upwards [Ioo_mem_nhdsLT hb0] with x hx
    dsimp only [u₀]
    rw [piecewiseConstPeriodic_of_mem_Ico _ _ ⟨hx.1.le, (hx.2.trans hb12).trans hb2⟩,
      Fin.sum_univ_three]
    have hn1 : x ∉ Ico b₁ b₂ := fun hm ↦ (not_le_of_gt hx.2) hm.1
    have hn2 : x ∉ Ico b₂ 1 := fun hm ↦ (not_le_of_gt (hx.2.trans hb12)) hm.1
    simp [hx.1.le, hx.2, hn1, hn2]
  have htend1 : Tendsto u₀ (𝓝[<] b₁) (𝓝 a₁) :=
    hub ▸ (hcont.tendsto b₁).mono_left nhdsWithin_le_nhds
  have htend0 : Tendsto u₀ (𝓝[<] b₁) (𝓝 a₀) :=
    tendsto_const_nhds.congr' (hleft.mono fun _ hx ↦ hx.symm)
  exact ha (tendsto_nhds_unique htend0 htend1)

/-- Every measurable-segment `piecewiseConstPeriodic` profile generates a distributional weak
solution of 1D linear advection. -/
theorem isWeakConservationSolution_piecewiseConstPeriodic (c : ℝ) {m : ℕ} {I : Fin m → Set ℝ}
    (hI : ∀ j : Fin m, MeasurableSet (I j)) (a : Fin m → ℝ) :
    IsWeakConservationSolution (advectionFlux1D c)
      (fun x : Fin 1 → ℝ ↦ piecewiseConstPeriodic I a (x 0))
      (fun t (x : Fin 1 → ℝ) ↦ advectionWave c (piecewiseConstPeriodic I a) t (x 0)) :=
  isWeakConservationSolution_advectionWave c (locallyIntegrable_piecewiseConstPeriodic hI a)

/-- Smooth `1`-periodic 1D Fourier profile
$\tilde{u}_0(x) = \sum_{k = 1}^K \bigl(a_k \cos(2\pi k x) + b_k \sin(2\pi k x)\bigr)$. -/
noncomputable def fourierPeriodic1D (K : ℕ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (a k * Real.cos (2 * Real.pi * (k : ℝ) * x) + b k * Real.sin (2 * Real.pi * (k : ℝ) * x))

theorem fourierPeriodic1D_def (K : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierPeriodic1D K a b x =
      ∑ k ∈ Finset.Icc 1 K,
        (a k * Real.cos (2 * Real.pi * (k : ℝ) * x) +
          b k * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by rfl

@[simp, grind =] theorem fourierPeriodic1D_apply (K : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierPeriodic1D K a b x =
      ∑ k ∈ Finset.Icc 1 K,
        (a k * Real.cos (2 * Real.pi * (k : ℝ) * x) +
          b k * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `fourierPeriodic1D K a b`. -/
theorem contDiff_fourierPeriodic1D (K : ℕ) (a b : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierPeriodic1D K a b) := by
  rw [show fourierPeriodic1D K a b = _ from funext (fourierPeriodic1D_apply K a b)]
  exact ContDiff.sum fun k _ ↦ by fun_prop

/-- Exact `1`-periodicity of `fourierPeriodic1D K a b`. -/
theorem periodic_fourierPeriodic1D (K : ℕ) (a b : ℕ → ℝ) :
    Function.Periodic (fourierPeriodic1D K a b) 1 := by
  intro x; simp only [fourierPeriodic1D_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : 2 * Real.pi * (k : ℝ) * (x + 1) =
      2 * Real.pi * (k : ℝ) * x + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma integral_cos_two_pi_nat_Icc {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * (k : ℝ) * x)) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := fun x _ ↦ by
    refine (((Real.hasDerivAt_sin (ω * x)).scomp x
      ((hasDerivAt_id x).const_mul ω)).div_const ω).congr_deriv ?_
    simp only [smul_eq_mul, mul_one]; field_simp [hω]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (ω * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_one, mul_zero, Real.sin_zero,
    zero_div, sub_zero]
  have hsin : Real.sin ω = 0 := by
    have heq : ω = 0 + (k : ℝ) * (2 * Real.pi) := by dsimp [ω]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  rw [hsin, zero_div]

private lemma integral_sin_two_pi_nat_Icc {k : ℕ} (hk : 1 ≤ k) :
    (∫ x in Icc (0 : ℝ) 1, Real.sin (2 * Real.pi * (k : ℝ) * x)) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -Real.cos (ω * y) / ω) (Real.sin (ω * x)) x := fun x _ ↦ by
    refine ((((Real.hasDerivAt_cos (ω * x)).scomp x
      ((hasDerivAt_id x).const_mul ω)).neg).div_const ω).congr_deriv ?_
    simp only [smul_eq_mul, mul_one]; field_simp [hω]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (ω * x)) volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_one, mul_zero, Real.cos_zero]
  have hcos : Real.cos ω = 1 := by
    have heq : ω = 0 + (k : ℝ) * (2 * Real.pi) := by dsimp [ω]; ring
    rw [heq, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  rw [hcos, sub_self]

/-- Set-integral zero-mean identity $\int_{[0, 1]} \tilde{u}_0(x)\,\mathrm{d}x = 0$ for
`fourierPeriodic1D K a b`. -/
theorem integral_fourierPeriodic1D_Icc_zero_one (K : ℕ) (a b : ℕ → ℝ) :
    (∫ x in Icc (0 : ℝ) 1, fourierPeriodic1D K a b x) = 0 := by
  simp_rw [fourierPeriodic1D_apply]
  rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 K)]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hc : IntegrableOn (fun x ↦ a k * Real.cos (2 * Real.pi * (k : ℝ) * x)) (Icc 0 1) :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
    have hs : IntegrableOn (fun x ↦ b k * Real.sin (2 * Real.pi * (k : ℝ) * x)) (Icc 0 1) :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_add hc hs, integral_const_mul, integral_const_mul,
      integral_cos_two_pi_nat_Icc hk1, integral_sin_two_pi_nat_Icc hk1,
      mul_zero, mul_zero, add_zero]
  · intro k _
    exact ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)))).continuousOn.integrableOn_compact isCompact_Icc

/-- Interval-integral zero-mean identity $\int_0^1 \tilde{u}_0(x)\,\mathrm{d}x = 0$. -/
theorem intervalIntegral_fourierPeriodic1D_zero_one (K : ℕ) (a b : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..1, fourierPeriodic1D K a b x) = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact integral_fourierPeriodic1D_Icc_zero_one K a b

end LinearAdvection

end Papers.arxiv_2606_18221
