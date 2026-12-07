module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWM1
public import Papers.arxiv_2605_29958.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diffusive Spreading and Logarithmic Boundary Asymptotics (`k = 4`)

This module formalizes the exact mass-balance flux-source identity, the Gaussian heat-kernel
integrals and boundary flux, the exact `Real.lambertWM1` balance root, and the long-time
logarithmic boundary asymptotics for diffusive spreading in the quartic (`k = 4`) free-boundary
problem (`arXiv:2605.29958v2`, Sec. 3.5.2 and Appendix D).

## Main declarations

* `Papers.arxiv_2605_29958.hasDerivAt_integral_moving_endpoints`: Leibniz's differentiation
  rule for symmetric moving-endpoint integrals `t ↦ ∫ x in (-L t)..(L t), u x t`, proved from
  dominated parametric differentiation and integration by parts.
* `Papers.arxiv_2605_29958.mass_balance_flux_source_eq`,
  `Papers.arxiv_2605_29958.mass_balance_flux_source_k4_eq`: exact balance between absorbing
  boundary flux and integrated nonlinear reproduction for any `C^{2,1}` free-boundary solution.
* `Papers.arxiv_2605_29958.gaussianDensity`, `gaussianDensity_solves_heat`,
  `integral_gaussianDensity`, `variance_gaussianDensity`: Gaussian heat-kernel properties.
* `Papers.arxiv_2605_29958.lam_mul_integral_gaussianDensity_pow_four`,
  `gaussianBoundaryFlux_eq`, `gaussian_flux_eq_source_iff`: quartic source integral, absorbing
  boundary flux, and transcendental flux-source balance equation.
* `Papers.arxiv_2605_29958.spreadingBoundaryCoeff`,
  `spreadingBalance_eq_iff_lambertWM1`, `existsUnique_spreadingBalance_ge_sqrt_two`: exact
  existence and uniqueness of the `a(t) ≥ √2` root via `Real.lambertWM1`.
* `Papers.arxiv_2605_29958.tendsto_spreadingCoeff_sq_div_two_log`,
  `tendsto_spreadingBoundary_div_log_asymptotic`: asymptotic limits `a(t)^2 / (2 log t) → 1`
  and `a(t) √(D t) / √(2 D t log t) → 1`.

## Source correspondence

* Sec. 3.5.2 (`eq:k4_spreading`, `eq:k4_Lspreading`) and Appendix D (`eq:app_mass_balance`,
  `eq:app_gaussian`, `eq:app_source_integral`, `eq:app_flux`, `eq:app_balance`, `eq:app_result`)
  of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Exact moving-endpoint mass balance -/

private lemma ae_mem_Ioo_of_uIoc_neg_one_one :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ι (-1 : ℝ) 1 → y ∈ Ioo (-1 : ℝ) 1 := by
  have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ (1 : ℝ) :=
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))
  filter_upwards [hne] with y hy hy_mem
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy_mem
  exact ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy⟩

private lemma intervalIntegral_symm_rescale {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    L * ∫ y in (-1 : ℝ)..1, g (L * y) = ∫ x in (-L)..L, g x := by
  have hsub := intervalIntegral.integral_comp_mul_left g hL.ne' (a := (-1 : ℝ)) (b := 1)
  simp only [mul_neg, mul_one, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

private lemma partial_x_eq_deriv {u : ℝ → ℝ → ℝ} {x s : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, s)) :
    fderiv ℝ (Function.uncurry u) (x, s) (1, 0) = deriv (fun z ↦ u z s) x := by
  have hx : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
  exact (hu.hasFDerivAt.comp_hasDerivAt x hx).deriv.symm

private lemma partial_t_eq_deriv {u : ℝ → ℝ → ℝ} {x s : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x, s)) :
    fderiv ℝ (Function.uncurry u) (x, s) (0, 1) = deriv (fun r ↦ u x r) s := by
  have hs : HasDerivAt (fun r : ℝ ↦ (x, r)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact (hu.hasFDerivAt.comp_hasDerivAt s hs).deriv.symm

private lemma hasDerivAt_comp_moving_x {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {y s : ℝ}
    (hL : DifferentiableAt ℝ L s)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (L s * y, s)) :
    HasDerivAt (fun r ↦ u (L r * y) r)
      (deriv L s * y * deriv (fun z ↦ u z s) (L s * y) +
        deriv (fun r ↦ u (L s * y) r) s) s := by
  have hpath : HasDerivAt (fun r ↦ (L r * y, r)) (deriv L s * y, (1 : ℝ)) s :=
    (hL.hasDerivAt.mul_const y).prodMk (hasDerivAt_id s)
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt (f := fun r ↦ (L r * y, r)) s hpath
  refine hcomp.congr_deriv ?_
  have hsplit : ((deriv L s * y, (1 : ℝ)) : ℝ × ℝ) =
      (deriv L s * y) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    partial_x_eq_deriv hu, partial_t_eq_deriv hu]

/-- Moving-endpoint Leibniz differentiation rule for a symmetric time-dependent integral
`t ↦ ∫ x in (-L t)..(L t), u x t`, derived from dominated parametric differentiation of
`s ↦ L s * ∫ y in (-1)..1, u (L s * y) s` and integration by parts. -/
theorem hasDerivAt_integral_moving_endpoints
    {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ interior I)
    (hL_pos : ∀ s ∈ I, 0 < L s)
    (hL_diff : ∀ s ∈ interior I, DifferentiableAt ℝ L s)
    (hu_cont : ∀ s ∈ I, ContinuousOn (fun x ↦ u x s) (Icc (-L s) (L s)))
    (hu_diff : ∀ s ∈ interior I, ∀ x ∈ Ioo (-L s) (L s),
      DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hux_int : IntervalIntegrable (fun x ↦ deriv (fun z ↦ u z t) x) volume (-L t) (L t))
    (hut_meas : AEStronglyMeasurable
      (fun y ↦ deriv L t * y * deriv (fun z ↦ u z t) (L t * y) +
        deriv (fun r ↦ u (L t * y) r) t)
      (volume.restrict (Ι (-1) 1)))
    (h_dom : ∃ S ∈ 𝓝 t, S ⊆ interior I ∧ ∃ bound : ℝ → ℝ,
      IntervalIntegrable bound volume (-1) 1 ∧
      ∀ s ∈ S, ∀ y ∈ Ioo (-1) 1,
        ‖deriv L s * y * deriv (fun z ↦ u z s) (L s * y) +
          deriv (fun r ↦ u (L s * y) r) s‖ ≤ bound y) :
    HasDerivAt (fun s ↦ ∫ x in (-L s)..(L s), u x s)
      (deriv L t * (u (L t) t + u (-L t) t) +
        ∫ x in (-L t)..(L t), deriv (fun r ↦ u x r) t) t := by
  obtain ⟨S, hS_nhds, hSI, bound, hbound_int, hbound_le⟩ := h_dom
  let F : ℝ → ℝ → ℝ := fun s y ↦ u (L s * y) s
  let F' : ℝ → ℝ → ℝ := fun s y ↦
    deriv L s * y * deriv (fun z ↦ u z s) (L s * y) + deriv (fun r ↦ u (L s * y) r) s
  have hcont_F : ∀ s ∈ interior I, ContinuousOn (F s) (Icc (-1) 1) := by
    intro s hs
    have hsI : s ∈ I := interior_subset hs
    have hLs : 0 < L s := hL_pos s hsI
    have hmap : MapsTo (fun y : ℝ ↦ L s * y) (Icc (-1) 1) (Icc (-L s) (L s)) := fun y hy ↦
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    exact (hu_cont s hsI).comp (continuous_const.mul continuous_id).continuousOn hmap
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (Ι (-1) 1)) := by
    filter_upwards [hS_nhds] with s hs
    have hc : ContinuousOn (F s) [[-1, 1]] := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hcont_F s (hSI hs)
    exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
  have hF_int : IntervalIntegrable (F t) volume (-1) 1 :=
    (hcont_F t ht).intervalIntegrable_of_Icc (by norm_num)
  have h_ae_bound : ∀ᵐ y ∂volume, y ∈ Ι (-1) 1 → ∀ s ∈ S, ‖F' s y‖ ≤ bound y := by
    filter_upwards [ae_mem_Ioo_of_uIoc_neg_one_one] with y hy hy_mem s hs
    exact hbound_le s hs y (hy hy_mem)
  have h_ae_diff : ∀ᵐ y ∂volume, y ∈ Ι (-1) 1 →
      ∀ s ∈ S, HasDerivAt (fun r ↦ F r y) (F' s y) s := by
    filter_upwards [ae_mem_Ioo_of_uIoc_neg_one_one] with y hy hy_mem s hs
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := hy hy_mem
    have hs_int : s ∈ interior I := hSI hs
    have hLs : 0 < L s := hL_pos s (interior_subset hs_int)
    exact hasDerivAt_comp_moving_x (hL_diff s hs_int)
      (hu_diff s hs_int (L s * y) ⟨by nlinarith [hy'.1], by nlinarith [hy'.2]⟩)
  obtain ⟨hF't_int, hderiv_int⟩ :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hS_nhds hF_meas hF_int hut_meas h_ae_bound hbound_int h_ae_diff
  have hmul : HasDerivAt (fun s ↦ L s * (∫ y in (-1 : ℝ)..1, F s y))
      (deriv L t * (∫ y in (-1 : ℝ)..1, F t y) +
        L t * (∫ y in (-1 : ℝ)..1, F' t y)) t :=
    (hL_diff t ht).hasDerivAt.mul hderiv_int
  have hcongr : ∀ᶠ s in 𝓝 t,
      L s * (∫ y in (-1 : ℝ)..1, F s y) = ∫ x in (-L s)..(L s), u x s := by
    filter_upwards [hS_nhds] with s hs
    exact intervalIntegral_symm_rescale (hL_pos s (interior_subset (hSI hs))) (fun x ↦ u x s)
  refine (hmul.congr_of_eventuallyEq (Filter.EventuallyEq.symm hcongr)).congr_deriv ?_
  have htI : t ∈ I := interior_subset ht
  have hLt : 0 < L t := hL_pos t htI
  let g1 : ℝ → ℝ := fun y ↦ deriv L t * y * deriv (fun z ↦ u z t) (L t * y)
  let g2 : ℝ → ℝ := fun y ↦ deriv (fun r ↦ u (L t * y) r) t
  have hg1_int : IntervalIntegrable g1 volume (-1) 1 := by
    have hsub :
        IntervalIntegrable (fun x ↦ x * deriv (fun z ↦ u z t) x) volume (-L t) (L t) :=
      hux_int.continuousOn_mul
        (continuous_id.continuousOn : ContinuousOn (fun x : ℝ ↦ x) [[-L t, L t]])
    have hcomp := (hsub.comp_mul_left (c := L t)).const_mul (deriv L t / L t)
    rw [neg_div, div_self hLt.ne'] at hcomp
    refine hcomp.congr (fun y _ ↦ ?_)
    simp only [g1]
    field_simp [hLt.ne']
  have hg2_int : IntervalIntegrable g2 volume (-1) 1 := by
    refine (hF't_int.sub hg1_int).congr (fun y _ ↦ ?_)
    dsimp [F', g1, g2]
    ring
  have hsplit : (∫ y in (-1 : ℝ)..1, F' t y) =
      (∫ y in (-1 : ℝ)..1, g1 y) + ∫ y in (-1 : ℝ)..1, g2 y :=
    intervalIntegral.integral_add hg1_int hg2_int
  have hg1_eq : L t * (∫ y in (-1 : ℝ)..1, g1 y) =
      deriv L t / L t * (∫ x in (-L t)..(L t), x * deriv (fun z ↦ u z t) x) := by
    have hres := intervalIntegral_symm_rescale hLt (fun x ↦ x * deriv (fun z ↦ u z t) x)
    have hres' := congrArg (deriv L t / L t * ·) hres
    rw [← hres']
    have hinner :
        deriv L t / L t *
            (L t * (∫ y in (-1 : ℝ)..1, (L t * y) * deriv (fun z ↦ u z t) (L t * y))) =
          L t * (∫ y in (-1 : ℝ)..1, g1 y) := by
      calc
        deriv L t / L t *
            (L t * (∫ y in (-1 : ℝ)..1, (L t * y) * deriv (fun z ↦ u z t) (L t * y)))
          = ∫ y in (-1 : ℝ)..1,
              deriv L t / L t * (L t * ((L t * y) * deriv (fun z ↦ u z t) (L t * y))) := by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        _ = ∫ y in (-1 : ℝ)..1, L t * g1 y := by
            refine intervalIntegral.integral_congr (fun y _ ↦ ?_)
            dsimp [g1]
            field_simp [hLt.ne']
        _ = L t * (∫ y in (-1 : ℝ)..1, g1 y) := by
            rw [intervalIntegral.integral_const_mul]
    exact hinner.symm
  have hF_eq : deriv L t * (∫ y in (-1 : ℝ)..1, F t y) =
      deriv L t / L t * (∫ x in (-L t)..(L t), u x t) := by
    change deriv L t * (∫ y in (-1 : ℝ)..1, u (L t * y) t) =
      deriv L t / L t * (∫ x in (-L t)..(L t), u x t)
    rw [← intervalIntegral_symm_rescale hLt (fun x ↦ u x t)]
    field_simp [hLt.ne']
  have hg2_eq : L t * (∫ y in (-1 : ℝ)..1, g2 y) =
      ∫ x in (-L t)..(L t), deriv (fun r ↦ u x r) t :=
    intervalIntegral_symm_rescale hLt (fun x ↦ deriv (fun r ↦ u x r) t)
  have hibp : ∫ x in (-L t)..(L t), x * deriv (fun z ↦ u z t) x =
      L t * u (L t) t - (-L t) * u (-L t) t - ∫ x in (-L t)..(L t), u x t := by
    have hu_cont' : ContinuousOn (fun x ↦ u x t) [[-L t, L t]] := by
      simpa [uIcc_of_le (by linarith : -L t ≤ L t)] using hu_cont t htI
    have h_ux_deriv : ∀ x ∈ Ioo (min (-L t) (L t)) (max (-L t) (L t)),
        HasDerivAt (fun z ↦ u z t) (deriv (fun z ↦ u z t) x) x := by
      intro x hx
      rw [min_eq_left (by linarith : -L t ≤ L t),
        max_eq_right (by linarith : -L t ≤ L t)] at hx
      have hx_path : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      have hdx := (hu_diff t ht x hx).hasFDerivAt.comp_hasDerivAt x hx_path
      rwa [← hdx.deriv] at hdx
    simpa only [one_mul, id_eq] using
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        continuous_id.continuousOn hu_cont' (fun x _ ↦ hasDerivAt_id x) h_ux_deriv
        intervalIntegrable_const hux_int
  rw [hsplit, mul_add, hg1_eq, hg2_eq, hF_eq, ← add_assoc, ← mul_add, hibp]
  have hcancel : (∫ x in (-L t)..(L t), u x t) +
      (L t * u (L t) t - (-L t) * u (-L t) t - ∫ x in (-L t)..(L t), u x t) =
      L t * (u (L t) t + u (-L t) t) := by ring
  rw [hcancel]
  have hL_cancel : deriv L t / L t * (L t * (u (L t) t + u (-L t) t)) =
      deriv L t * (u (L t) t + u (-L t) t) := by
    field_simp [hLt.ne']
  rw [hL_cancel]

private lemma derivWithin_Icc_eq_deriv_of_mem_Ioo {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b) :
    derivWithin f (Icc a b) x = deriv f x :=
  derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

private lemma derivWithin_derivWithin_Icc_eq_of_mem_Ioo
    {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b) :
    derivWithin (derivWithin f (Icc a b)) (Icc a b) x = deriv (deriv f) x := by
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact derivWithin_Icc_eq_deriv_of_mem_Ioo hz

/-- Exact flux-source mass-balance identity for any `C^{2,1}` free-boundary solution:
the total absorbing boundary flux `-D (u_x(L(t), t) - u_x(-L(t), t))` equals the integrated
nonlinear source `λ ∫_{-L(t)}^{L(t)} u(x, t)^k dx`. -/
theorem mass_balance_flux_source_eq
    {D lam : ℝ} {k : ℕ} {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hsol : IsFreeBoundarySol D lam k I L u)
    (ht : t ∈ interior I)
    (hL_diff : ∀ s ∈ interior I, DifferentiableAt ℝ L s)
    (hL_cont : ContinuousOn (deriv L) (interior I))
    (hu_diff : ∀ s ∈ interior I, ∀ x ∈ Ioo (-L s) (L s),
      DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (hux_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (huxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        derivWithin (derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)))
          (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)}) :
    -D * (derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (L t) -
        derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (-L t)) =
      lam * ∫ x in (-L t)..(L t), (u x t) ^ k := by
  rw [isFreeBoundarySol_def] at hsol
  obtain ⟨hL_pos, hu_cont_x, hpde, _, hbc, hmass⟩ := hsol
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht)
  set δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hclosed_sub : Metric.closedBall t δ ⊆ interior I := fun s hs ↦
    hε_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hs)
      (half_lt_self hε_pos)))
  let K₀ : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall t δ
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.prod (isCompact_closedBall t δ)
  have hK₀_ne : K₀.Nonempty := ⟨(0, t), ⟨by norm_num, Metric.mem_closedBall_self hδ_pos.le⟩⟩
  let dom : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)}
  have hL_cont_cb : ContinuousOn L (Metric.closedBall t δ) := fun s hs ↦
    (hL_diff s (hclosed_sub hs)).continuousAt.continuousWithinAt
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦ (L p.2 * p.1, p.2)
  have hg_cont : ContinuousOn g K₀ :=
    ((hL_cont_cb.comp (continuous_snd.continuousOn (s := K₀)) (fun _ hp ↦ hp.2)).mul
      (continuous_fst.continuousOn (s := K₀))).prodMk (continuous_snd.continuousOn (s := K₀))
  have hg_maps : MapsTo g K₀ dom := by
    intro p hp
    have hs_int : p.2 ∈ interior I := hclosed_sub hp.2
    have hLs : 0 < L p.2 := hL_pos p.2 (interior_subset hs_int)
    exact ⟨hs_int, ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩⟩
  let ux : ℝ → ℝ → ℝ := fun x s ↦ derivWithin (fun z ↦ u z s) (Icc (-L s) (L s)) x
  let uxx : ℝ → ℝ → ℝ := fun x s ↦ derivWithin (fun z ↦ ux z s) (Icc (-L s) (L s)) x
  let G : ℝ × ℝ → ℝ := fun p ↦
    deriv L p.2 * p.1 * ux (L p.2 * p.1) p.2 +
      (D * uxx (L p.2 * p.1) p.2 + lam * (u (L p.2 * p.1) p.2) ^ k)
  have hG_cont : ContinuousOn G K₀ := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv L p.2 * p.1) K₀ :=
      (hL_cont.comp (continuous_snd.continuousOn (s := K₀)) (fun _ hp ↦ hclosed_sub hp.2)).mul
        (continuous_fst.continuousOn (s := K₀))
    exact (hc1.mul (hux_cont.comp hg_cont hg_maps)).add
      ((continuousOn_const.mul (huxx_cont.comp hg_cont hg_maps)).add
        (continuousOn_const.mul ((hu_cont.comp hg_cont hg_maps).pow k)))
  obtain ⟨pmax, _, hpmax⟩ := hK₀_compact.exists_isMaxOn hK₀_ne hG_cont.norm
  set C : ℝ := ‖G pmax‖
  have hut_eq : ∀ s ∈ interior I, ∀ x ∈ Ioo (-L s) (L s),
      deriv (fun r ↦ u x r) s = D * deriv (deriv (fun z ↦ u z s)) x + lam * (u x s) ^ k := by
    intro s hs x hx
    obtain ⟨_, _, hudt⟩ := hpde s (interior_subset hs) x hx
    exact (hudt.hasDerivAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hs) interior_subset)).deriv
  have hG_eq : ∀ s ∈ Metric.closedBall t δ, ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv L s * y * deriv (fun z ↦ u z s) (L s * y) + deriv (fun r ↦ u (L s * y) r) s =
        G (y, s) := by
    intro s hs y hy
    have hs_int : s ∈ interior I := hclosed_sub hs
    have hLs : 0 < L s := hL_pos s (interior_subset hs_int)
    have hx_in : L s * y ∈ Ioo (-L s) (L s) := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    dsimp only [G, ux, uxx]
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo hx_in,
      derivWithin_derivWithin_Icc_eq_of_mem_Ioo hx_in, hut_eq s hs_int (L s * y) hx_in]
  have hLt : 0 < L t := hL_pos t (interior_subset ht)
  have hux_cont_t : ContinuousOn (fun x ↦ ux x t) (Icc (-L t) (L t)) :=
    hux_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx ↦ ⟨ht, hx⟩)
  have hux_int : IntervalIntegrable (fun x ↦ deriv (fun z ↦ u z t) x) volume (-L t) (L t) := by
    refine (hux_cont_t.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ L t :=
      compl_mem_ae_iff.mpr (measure_singleton (L t))
    filter_upwards [hne1] with x hx_ne hx_mem
    rw [Set.uIoc_of_le (by linarith)] at hx_mem
    exact derivWithin_Icc_eq_deriv_of_mem_Ioo ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩
  have hut_meas : AEStronglyMeasurable
      (fun y ↦ deriv L t * y * deriv (fun z ↦ u z t) (L t * y) +
        deriv (fun r ↦ u (L t * y) r) t)
      (volume.restrict (Ι (-1) 1)) := by
    have hcont_Gt : ContinuousOn (fun y ↦ G (y, t)) [[-1, 1]] := by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ ⟨hy, Metric.mem_closedBall_self hδ_pos.le⟩)
    have hmeas_Gt : AEStronglyMeasurable (fun y ↦ G (y, t)) (volume.restrict (Ι (-1) 1)) :=
      (hcont_Gt.aestronglyMeasurable measurableSet_uIcc).mono_measure
        (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
    refine hmeas_Gt.congr ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_mem_Ioo_of_uIoc_neg_one_one] with y hy hy_mem
    exact (hG_eq t (Metric.mem_closedBall_self hδ_pos.le) y (hy hy_mem)).symm
  have h_dom : ∃ S ∈ 𝓝 t, S ⊆ interior I ∧ ∃ bound : ℝ → ℝ,
      IntervalIntegrable bound volume (-1) 1 ∧
      ∀ s ∈ S, ∀ y ∈ Ioo (-1) 1,
        ‖deriv L s * y * deriv (fun z ↦ u z s) (L s * y) +
          deriv (fun r ↦ u (L s * y) r) s‖ ≤ bound y := by
    refine ⟨Metric.ball t δ, Metric.ball_mem_nhds t hδ_pos,
      Metric.ball_subset_closedBall.trans hclosed_sub, fun _ ↦ C, intervalIntegrable_const, ?_⟩
    intro s hs y hy
    have hs_cb : s ∈ Metric.closedBall t δ := Metric.ball_subset_closedBall hs
    rw [hG_eq s hs_cb y hy]
    exact hpmax ⟨Ioo_subset_Icc_self hy, hs_cb⟩
  have hleibniz := hasDerivAt_integral_moving_endpoints ht hL_pos hL_diff hu_cont_x hu_diff
    hux_int hut_meas h_dom
  obtain ⟨hbcL, hbcR⟩ := hbc t (interior_subset ht)
  rw [hbcL, hbcR, add_zero, mul_zero, zero_add] at hleibniz
  have hconst_deriv : HasDerivAt (fun s ↦ ∫ x in (-L s)..(L s), u x s) 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    exact hmass s (interior_subset hs)
  have hint_zero : ∫ x in (-L t)..(L t), deriv (fun r ↦ u x r) t = 0 :=
    (hconst_deriv.unique hleibniz).symm
  have hcongr_pde : ∫ x in (-L t)..(L t), deriv (fun r ↦ u x r) t =
      ∫ x in (-L t)..(L t), (D * deriv (deriv (fun z ↦ u z t)) x + lam * (u x t) ^ k) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ L t :=
      compl_mem_ae_iff.mpr (measure_singleton (L t))
    filter_upwards [hne1] with x hx_ne hx_mem
    rw [Set.uIoc_of_le (by linarith)] at hx_mem
    exact hut_eq t ht x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩
  rw [hcongr_pde] at hint_zero
  have huxx_cont_t : ContinuousOn (fun x ↦ uxx x t) (Icc (-L t) (L t)) :=
    huxx_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx ↦ ⟨ht, hx⟩)
  have huxx_int : IntervalIntegrable (fun x ↦ deriv (deriv (fun z ↦ u z t)) x)
      volume (-L t) (L t) := by
    refine (huxx_cont_t.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ L t :=
      compl_mem_ae_iff.mpr (measure_singleton (L t))
    filter_upwards [hne1] with x hx_ne hx_mem
    rw [Set.uIoc_of_le (by linarith)] at hx_mem
    exact derivWithin_derivWithin_Icc_eq_of_mem_Ioo ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩
  have huk_int : IntervalIntegrable (fun x ↦ (u x t) ^ k) volume (-L t) (L t) :=
    ((hu_cont_x t (interior_subset ht)).pow k).intervalIntegrable_of_Icc (by linarith)
  rw [intervalIntegral.integral_add (huxx_int.const_mul D) (huk_int.const_mul lam),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_zero
  have hFTC : ∫ x in (-L t)..(L t), deriv (deriv (fun z ↦ u z t)) x =
      ux (L t) t - ux (-L t) t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by linarith) hux_cont_t ?_ huxx_int
    intro x hx
    obtain ⟨_, hd2, _⟩ := hpde t (interior_subset ht) x hx
    refine hd2.hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact derivWithin_Icc_eq_deriv_of_mem_Ioo hz
  rw [hFTC] at hint_zero
  change D * (ux (L t) t - ux (-L t) t) + lam * ∫ x in (-L t)..(L t), (u x t) ^ k = 0 at hint_zero
  change -D * (ux (L t) t - ux (-L t) t) = lam * ∫ x in (-L t)..(L t), (u x t) ^ k
  linarith

/-- Specialization of `mass_balance_flux_source_eq` when `u(·, t)` is two-sided differentiable
at the boundary points `±L(t)`. -/
theorem mass_balance_flux_source_eq_of_differentiableAt
    {D lam : ℝ} {k : ℕ} {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hsol : IsFreeBoundarySol D lam k I L u)
    (ht : t ∈ interior I)
    (hL_diff : ∀ s ∈ interior I, DifferentiableAt ℝ L s)
    (hL_cont : ContinuousOn (deriv L) (interior I))
    (hu_diff : ∀ s ∈ interior I, ∀ x ∈ Ioo (-L s) (L s),
      DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (hux_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (huxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        derivWithin (derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)))
          (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (hdiffR : DifferentiableAt ℝ (fun z ↦ u z t) (L t))
    (hdiffL : DifferentiableAt ℝ (fun z ↦ u z t) (-L t)) :
    -D * (deriv (fun z ↦ u z t) (L t) - deriv (fun z ↦ u z t) (-L t)) =
      lam * ∫ x in (-L t)..(L t), (u x t) ^ k := by
  have hLt : 0 < L t := (isFreeBoundarySol_def D lam k I L u ▸ hsol).1 t (interior_subset ht)
  have huniq : UniqueDiffOn ℝ (Icc (-L t) (L t)) := uniqueDiffOn_Icc (by linarith)
  have hR : derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (L t) =
      deriv (fun z ↦ u z t) (L t) :=
    hdiffR.hasDerivAt.hasDerivWithinAt.derivWithin (huniq _ (right_mem_Icc.mpr (by linarith)))
  have hL : derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (-L t) =
      deriv (fun z ↦ u z t) (-L t) :=
    hdiffL.hasDerivAt.hasDerivWithinAt.derivWithin (huniq _ (left_mem_Icc.mpr (by linarith)))
  rw [← hR, ← hL]
  exact mass_balance_flux_source_eq hsol ht hL_diff hL_cont hu_diff hu_cont hux_cont huxx_cont

/-- Quartic exact flux-source mass-balance identity. -/
theorem mass_balance_flux_source_k4_eq
    {D lam : ℝ} {I : Set ℝ} {L : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hsol : IsFreeBoundarySol D lam 4 I L u)
    (ht : t ∈ interior I)
    (hL_diff : ∀ s ∈ interior I, DifferentiableAt ℝ L s)
    (hL_cont : ContinuousOn (deriv L) (interior I))
    (hu_diff : ∀ s ∈ interior I, ∀ x ∈ Ioo (-L s) (L s),
      DifferentiableAt ℝ (Function.uncurry u) (x, s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (hux_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)})
    (huxx_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        derivWithin (derivWithin (fun z ↦ u z p.2) (Icc (-L p.2) (L p.2)))
          (Icc (-L p.2) (L p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ interior I ∧ p.1 ∈ Icc (-L p.2) (L p.2)}) :
    -D * (derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (L t) -
        derivWithin (fun z ↦ u z t) (Icc (-L t) (L t)) (-L t)) =
      lam * ∫ x in (-L t)..(L t), (u x t) ^ 4 :=
  mass_balance_flux_source_eq hsol ht hL_diff hL_cont hu_diff hu_cont hux_cont huxx_cont

/-! ### Gaussian heat kernel properties -/

/-- One-dimensional free-diffusion Gaussian density with unit mass and variance `2 D t`:
`u(x, t) = (4 π D t)^(-1/2) exp(-x^2 / (4 D t))`. -/
noncomputable def gaussianDensity (D x t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-(x ^ 2 / (4 * D * t)))

theorem gaussianDensity_def :
    gaussianDensity = fun D x t ↦
      (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-(x ^ 2 / (4 * D * t))) := by rfl

@[simp]
theorem gaussianDensity_apply (D x t : ℝ) :
    gaussianDensity D x t =
      (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-(x ^ 2 / (4 * D * t))) := by rfl

theorem gaussianDensity_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    0 < gaussianDensity D x t := by
  rw [gaussianDensity_apply]
  positivity

theorem gaussianDensity_nonneg (D x t : ℝ) : 0 ≤ gaussianDensity D x t := by
  rw [gaussianDensity_apply]
  positivity

theorem gaussianDensity_neg (D x t : ℝ) :
    gaussianDensity D (-x) t = gaussianDensity D x t := by
  simp [gaussianDensity_apply]

theorem hasDerivAt_gaussianDensity_space {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ gaussianDensity D y t)
      (-(x / (2 * D * t)) * gaussianDensity D x t) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / (4 * D * t))) (-(2 * x / (4 * D * t))) x :=
    (((hasDerivAt_pow 2 x).div_const (4 * D * t)).neg).congr_deriv (by ring)
  have hexp := (hpow.exp).const_mul (Real.sqrt (4 * Real.pi * D * t))⁻¹
  refine hexp.congr_deriv ?_
  rw [gaussianDensity_apply]
  field_simp [hD.ne', ht.ne']
  ring

theorem deriv_gaussianDensity_space {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (fun y ↦ gaussianDensity D y t) x = -(x / (2 * D * t)) * gaussianDensity D x t :=
  (hasDerivAt_gaussianDensity_space hD ht x).deriv

/-- The Gaussian density `gaussianDensity D x t` satisfies the one-dimensional heat equation
`∂_t u = D ∂_{xx} u` for `D > 0` and `t > 0`. -/
theorem gaussianDensity_solves_heat {D x t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s ↦ gaussianDensity D x s)
      (D * deriv (deriv (fun y ↦ gaussianDensity D y t)) x) t := by
  have hpiDt : 0 < 4 * Real.pi * D * t := by positivity
  have hDt : 0 < 4 * D * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * D * t) := Real.sqrt_pos.mpr hpiDt
  have hsqrt_der : HasDerivAt (fun s ↦ (Real.sqrt (4 * Real.pi * D * s))⁻¹)
      (-(2 * t)⁻¹ * (Real.sqrt (4 * Real.pi * D * t))⁻¹) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * D * s) (4 * Real.pi * D) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
    have hsq : HasDerivAt (fun s ↦ Real.sqrt (4 * Real.pi * D * s))
        (1 / (2 * Real.sqrt (4 * Real.pi * D * t)) * (4 * Real.pi * D)) t :=
      (Real.hasDerivAt_sqrt hpiDt.ne').comp t hlin
    have hinv := hsq.inv hsqrt_pos.ne'
    refine hinv.congr_deriv ?_
    rw [Real.sq_sqrt hpiDt.le]
    field_simp [hD.ne', ht.ne', Real.pi_ne_zero]
  have hexp_der : HasDerivAt (fun s ↦ Real.exp (-(x ^ 2 / (4 * D * s))))
      (Real.exp (-(x ^ 2 / (4 * D * t))) * (x ^ 2 / (4 * D * t ^ 2))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * D * s) (4 * D) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * D)
    have hinv : HasDerivAt (fun s ↦ (4 * D * s)⁻¹) (-(4 * D) / (4 * D * t) ^ 2) t :=
      hlin.inv hDt.ne'
    have harg : HasDerivAt (fun s ↦ -(x ^ 2 / (4 * D * s))) (x ^ 2 / (4 * D * t ^ 2)) t := by
      have hmul := (hinv.const_mul (-(x ^ 2)))
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only; ring
      · field_simp [hD.ne', ht.ne']
    exact harg.exp
  have htime : HasDerivAt (fun s ↦ gaussianDensity D x s)
      ((x ^ 2 / (4 * D * t ^ 2) - (2 * t)⁻¹) * gaussianDensity D x t) t := by
    refine (hsqrt_der.mul hexp_der).congr_deriv ?_
    rw [gaussianDensity_apply]
    ring
  have hfun_der : deriv (fun y ↦ gaussianDensity D y t) =
      fun y ↦ -(y / (2 * D * t)) * gaussianDensity D y t := by
    ext y
    exact deriv_gaussianDensity_space hD ht y
  have hxx : HasDerivAt (fun y ↦ -(y / (2 * D * t)) * gaussianDensity D y t)
      ((x ^ 2 / (4 * D ^ 2 * t ^ 2) - (2 * D * t)⁻¹) * gaussianDensity D x t) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * D * t))) (-(2 * D * t)⁻¹) x :=
      ((hasDerivAt_id x).div_const (2 * D * t)).neg.congr_deriv (by ring)
    exact (hlin.mul (hasDerivAt_gaussianDensity_space hD ht x)).congr_deriv (by ring)
  rw [hfun_der, hxx.deriv]
  refine htime.congr_deriv ?_
  field_simp [hD.ne', ht.ne']

/-- The Gaussian density `gaussianDensity D x t` has total unit mass `∫ x, u(x, t) dx = 1`. -/
theorem integral_gaussianDensity {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∫ x : ℝ, gaussianDensity D x t) = 1 := by
  have hb : 0 < (4 * D * t)⁻¹ := by positivity
  have hrewrite : (fun x : ℝ ↦ gaussianDensity D x t) =
      fun x ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ * Real.exp (-(4 * D * t)⁻¹ * x ^ 2) := by
    ext x
    rw [gaussianDensity_apply]
    congr 2
    ring
  rw [hrewrite, integral_const_mul, integral_gaussian (4 * D * t)⁻¹]
  have hpi : Real.pi / (4 * D * t)⁻¹ = 4 * Real.pi * D * t := by field_simp
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y * Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
        (-2 * b * x * Real.exp (-b * x ^ 2)) x := by
      have harg : HasDerivAt (fun y : ℝ ↦ -b * y ^ 2) (-2 * b * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (-b)).congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    have hmul := (hasDerivAt_id x).mul hexp
    refine hmul.congr_deriv ?_
    simp only [id_eq]
    ring
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_sq_mul_exp_neg_mul_sq hb
  have hint_diff : Integrable
      (fun x : ℝ ↦ Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) :=
    hint_exp.sub (hint_sq.const_mul (2 * b))
  have hzero := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hF_deriv hint_diff
    (integrable_mul_exp_neg_mul_sq hb)
  rw [MeasureTheory.integral_sub hint_exp (hint_sq.const_mul (2 * b)),
    MeasureTheory.integral_const_mul, integral_gaussian b] at hzero
  have hb2 : 2 * b ≠ 0 := by positivity
  exact eq_div_of_mul_eq hb2 (by linarith)

/-- The second spatial moment (variance) of `gaussianDensity D x t` is `2 D t`. -/
theorem variance_gaussianDensity {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (∫ x : ℝ, x ^ 2 * gaussianDensity D x t) = 2 * D * t := by
  have hb : 0 < (4 * D * t)⁻¹ := by positivity
  have hrewrite : (fun x : ℝ ↦ x ^ 2 * gaussianDensity D x t) =
      fun x ↦ (Real.sqrt (4 * Real.pi * D * t))⁻¹ *
        (x ^ 2 * Real.exp (-(4 * D * t)⁻¹ * x ^ 2)) := by
    ext x
    rw [gaussianDensity_apply]
    ring_nf
  rw [hrewrite, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
  have hpi : Real.pi / (4 * D * t)⁻¹ = 4 * Real.pi * D * t := by field_simp
  rw [hpi]
  have hsqrt_ne : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hD.ne', ht.ne', hsqrt_ne]
  norm_num

/-! ### Quartic source integral and boundary flux -/

/-- Integrated quartic reaction term `λ ∫ u^4 dx = λ / (16 π^(3/2) (D t)^(3/2))`. -/
theorem lam_mul_integral_gaussianDensity_pow_four (D lam t : ℝ) (hD : 0 < D) (ht : 0 < t) :
    lam * ∫ x : ℝ, (gaussianDensity D x t) ^ 4 =
      lam / (16 * Real.pi ^ (3 / 2 : ℝ) * (D * t) ^ (3 / 2 : ℝ)) := by
  have hpiDt : 0 < 4 * Real.pi * D * t := by positivity
  have hDt : 0 < D * t := mul_pos hD ht
  have hb : 0 < (D * t)⁻¹ := inv_pos.mpr hDt
  have hsqrt4 : (Real.sqrt (4 * Real.pi * D * t)) ^ 4 = 16 * Real.pi ^ 2 * (D * t) ^ 2 := by
    calc (Real.sqrt (4 * Real.pi * D * t)) ^ 4
        = ((Real.sqrt (4 * Real.pi * D * t)) ^ 2) ^ 2 := by ring
      _ = (4 * Real.pi * D * t) ^ 2 := by rw [Real.sq_sqrt hpiDt.le]
      _ = 16 * Real.pi ^ 2 * (D * t) ^ 2 := by ring
  have hrewrite : (fun x : ℝ ↦ (gaussianDensity D x t) ^ 4) =
      fun x ↦ (16 * Real.pi ^ 2 * (D * t) ^ 2)⁻¹ * Real.exp (-(D * t)⁻¹ * x ^ 2) := by
    ext x
    rw [gaussianDensity_apply, mul_pow, inv_pow, hsqrt4, ← Real.exp_nat_mul]
    congr 2
    field_simp [hD.ne', ht.ne']
    ring
  rw [hrewrite, integral_const_mul, integral_gaussian (D * t)⁻¹]
  have hpi : Real.pi / (D * t)⁻¹ = Real.pi * (D * t) := by field_simp
  rw [hpi, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow Real.pi, Real.sqrt_eq_rpow (D * t)]
  have hpi_pow : Real.pi ^ (2 : ℝ) = Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  have hDt_pow : (D * t) ^ (2 : ℝ) = (D * t) ^ (3 / 2 : ℝ) * (D * t) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hDt]; norm_num
  have hpi2 : Real.pi ^ (2 : ℕ) = Real.pi ^ (2 : ℝ) := by norm_cast
  have hDt2 : (D * t) ^ (2 : ℕ) = (D * t) ^ (2 : ℝ) := by norm_cast
  rw [hpi2, hDt2, hpi_pow, hDt_pow]
  have h1 : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2 : (D * t) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDt _).ne'
  have h3 : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h4 : (D * t) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hDt _).ne'
  field_simp

/-- Absorbing boundary flux of `gaussianDensity` at `L = a √(D t)`:
`-D (u_x(L, t) - u_x(-L, t)) = a / (2 √π t) exp(-a^2 / 4)`. -/
theorem gaussianBoundaryFlux_eq {D t a : ℝ} (hD : 0 < D) (ht : 0 < t) :
    -D * (deriv (fun x ↦ gaussianDensity D x t) (a * Real.sqrt (D * t)) -
        deriv (fun x ↦ gaussianDensity D x t) (-(a * Real.sqrt (D * t)))) =
      a / (2 * Real.sqrt Real.pi * t) * Real.exp (-(a ^ 2 / 4)) := by
  have hDt : 0 < D * t := mul_pos hD ht
  have hsqrtDt_ne : Real.sqrt (D * t) ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
  rw [deriv_gaussianDensity_space hD ht (a * Real.sqrt (D * t)),
    deriv_gaussianDensity_space hD ht (-(a * Real.sqrt (D * t))), gaussianDensity_neg]
  have hL_sq : (a * Real.sqrt (D * t)) ^ 2 = a ^ 2 * (D * t) := by
    rw [mul_pow, Real.sq_sqrt hDt.le]
  have hsqrt_prod : Real.sqrt (4 * Real.pi * D * t) =
      2 * Real.sqrt Real.pi * Real.sqrt (D * t) := by
    calc Real.sqrt (4 * Real.pi * D * t)
        = Real.sqrt ((2 ^ 2 * Real.pi) * (D * t)) := by ring_nf
      _ = Real.sqrt (2 ^ 2 * Real.pi) * Real.sqrt (D * t) :=
          Real.sqrt_mul (by positivity) (D * t)
      _ = 2 * Real.sqrt Real.pi * Real.sqrt (D * t) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [gaussianDensity_apply, hL_sq, hsqrt_prod]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg : -(a ^ 2 * (D * t) / (4 * D * t)) = -(a ^ 2 / 4) := by
    field_simp [hD.ne', ht.ne']
  rw [harg]
  field_simp [hD.ne', ht.ne', hpi_ne, hsqrtDt_ne]
  ring

/-- Equivalence between equating the Gaussian boundary flux to the quartic source integral
and the dimensionless transcendental balance equation `a exp(-a^2 / 4) = λ / (8 π D^(3/2) √t)`. -/
theorem gaussian_flux_eq_source_iff {D lam t a : ℝ} (hD : 0 < D) (ht : 0 < t) :
    a / (2 * Real.sqrt Real.pi * t) * Real.exp (-(a ^ 2 / 4)) =
        lam / (16 * Real.pi ^ (3 / 2 : ℝ) * (D * t) ^ (3 / 2 : ℝ)) ↔
      a * Real.exp (-(a ^ 2 / 4)) = lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) := by
  have hpi_pow : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' Real.pi_pos.le (by norm_num)]
    norm_num
  have hDt_pow : (D * t) ^ (3 / 2 : ℝ) = D ^ (3 / 2 : ℝ) * (t * Real.sqrt t) := by
    rw [Real.mul_rpow hD.le ht.le, Real.sqrt_eq_rpow,
      ← Real.rpow_one_add' ht.le (by norm_num)]
    norm_num
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ht_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hD_ne : D ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  rw [hpi_pow, hDt_pow]
  constructor <;> intro h
  · have hmul := congrArg (· * (2 * Real.sqrt Real.pi * t)) h
    have hL : a / (2 * Real.sqrt Real.pi * t) * Real.exp (-(a ^ 2 / 4)) *
        (2 * Real.sqrt Real.pi * t) = a * Real.exp (-(a ^ 2 / 4)) := by
      field_simp
    have hR : lam / (16 * (Real.pi * Real.sqrt Real.pi) * (D ^ (3 / 2 : ℝ) * (t * Real.sqrt t))) *
        (2 * Real.sqrt Real.pi * t) = lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) := by
      field_simp; ring
    rwa [hL, hR] at hmul
  · have hdiv := congrArg (· / (2 * Real.sqrt Real.pi * t)) h
    have hL : a * Real.exp (-(a ^ 2 / 4)) / (2 * Real.sqrt Real.pi * t) =
        a / (2 * Real.sqrt Real.pi * t) * Real.exp (-(a ^ 2 / 4)) := by ring
    have hR : lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) / (2 * Real.sqrt Real.pi * t) =
        lam / (16 * (Real.pi * Real.sqrt Real.pi) * (D ^ (3 / 2 : ℝ) * (t * Real.sqrt t))) := by
      field_simp; ring
    rwa [hL, hR] at hdiv

/-! ### Exact `Real.lambertWM1` root and logarithmic boundary asymptotics -/

/-- Exact lower-branch solution `a(t) ≥ √2` of the flux-source balance equation
`a exp(-a^2 / 4) = λ / (8 π D^(3/2) √t)`, expressed via `Real.lambertWM1`. -/
noncomputable def spreadingBoundaryCoeff (D lam t : ℝ) : ℝ :=
  Real.sqrt (-(2 * Real.lambertWM1 (-(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t)))))

theorem spreadingBoundaryCoeff_def :
    spreadingBoundaryCoeff = fun D lam t ↦
      Real.sqrt (-(2 * Real.lambertWM1 (-(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t))))) := by
  rfl

@[simp]
theorem spreadingBoundaryCoeff_apply (D lam t : ℝ) :
    spreadingBoundaryCoeff D lam t =
      Real.sqrt (-(2 * Real.lambertWM1 (-(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t))))) := by
  rfl

private lemma rhs_sq_eq {D lam t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    (lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)) ^ 2 =
      lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) := by
  have hD3 : (D ^ (3 / 2 : ℝ)) ^ 2 = D ^ 3 := by
    rw [← Real.rpow_natCast (D ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hD.le]
    norm_num
  rw [div_pow, mul_pow, mul_pow, mul_pow, hD3, Real.sq_sqrt ht.le]
  ring

private lemma spreading_root_iff_of_pos_rhs {c a : ℝ} (hc_pos : 0 < c)
    (hc_bound : c ^ 2 ≤ 2 * Real.exp (-1)) (ha : Real.sqrt 2 ≤ a) :
    a * Real.exp (-(a ^ 2 / 4)) = c ↔
      a = Real.sqrt (-2 * Real.lambertWM1 (-(c ^ 2 / 2))) := by
  have ha_pos : 0 < a := (Real.sqrt_pos.mpr (by norm_num)).trans_le ha
  have ha_sq : 2 ≤ a ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) ha 2
  have hw : -(a ^ 2 / 2) ≤ -1 := by linarith
  have hx : -Real.exp (-1) ≤ -(c ^ 2 / 2) := by linarith
  have hx0 : -(c ^ 2 / 2) < 0 := neg_lt_zero.mpr (by positivity)
  have hW_le : Real.lambertWM1 (-(c ^ 2 / 2)) ≤ -1 := Real.lambertWM1_le_neg_one hx hx0
  have hsq_eq : (a * Real.exp (-(a ^ 2 / 4)) = c) ↔
      (-(a ^ 2 / 2)) * Real.exp (-(a ^ 2 / 2)) = -(c ^ 2 / 2) := by
    have hexp : (Real.exp (-(a ^ 2 / 4))) ^ 2 = Real.exp (-(a ^ 2 / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    constructor
    · intro h
      have hsq := congrArg (fun z : ℝ ↦ -(z ^ 2 / 2)) h
      calc (-(a ^ 2 / 2)) * Real.exp (-(a ^ 2 / 2))
          = -((a * Real.exp (-(a ^ 2 / 4))) ^ 2 / 2) := by rw [mul_pow, hexp]; ring
        _ = -(c ^ 2 / 2) := hsq
    · intro h
      have hmul : (a * Real.exp (-(a ^ 2 / 4))) ^ 2 = c ^ 2 := by
        rw [mul_pow, hexp]; linarith
      exact (sq_eq_sq₀ (by positivity) hc_pos.le).mp hmul
  rw [hsq_eq, ← Real.lambertWM1_eq_iff hx hx0 hw]
  constructor
  · intro hW
    rw [hW]
    have hmul : -2 * (-(a ^ 2 / 2)) = a ^ 2 := by ring
    rw [hmul, Real.sqrt_sq ha_pos.le]
  · intro hsqrt
    have h2 : a ^ 2 = -2 * Real.lambertWM1 (-(c ^ 2 / 2)) := by
      rw [hsqrt, Real.sq_sqrt (by linarith)]
    linarith

/-- For all `t` satisfying the threshold `λ^2 / (64 π^2 D^3 t) ≤ 2 e^{-1}`, a value `a ≥ √2`
solves the transcendental balance equation `a exp(-a^2 / 4) = λ / (8 π D^(3/2) √t)`
if and only if `a = spreadingBoundaryCoeff D lam t`. -/
theorem spreadingBalance_eq_iff_lambertWM1 {D lam t a : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) (ht : 0 < t)
    (h_thresh : lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) ≤ 2 * Real.exp (-1))
    (ha : Real.sqrt 2 ≤ a) :
    a * Real.exp (-(a ^ 2 / 4)) = lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) ↔
      a = spreadingBoundaryCoeff D lam t := by
  set c : ℝ := lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) := rhs_sq_eq hD ht
  have harg_eq : -(c ^ 2 / 2) = -(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t)) := by
    rw [hc_sq]; ring
  rw [spreadingBoundaryCoeff_apply, ← neg_mul, ← harg_eq]
  exact spreading_root_iff_of_pos_rhs hc_pos (hc_sq ▸ h_thresh) ha

/-- The explicit Lambert `W_{-1}` root `spreadingBoundaryCoeff D lam t` satisfies `√2 ≤ a(t)`
above the threshold `λ^2 / (64 π^2 D^3 t) ≤ 2 e^{-1}`. -/
theorem spreadingBoundaryCoeff_ge_sqrt_two {D lam t : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) (ht : 0 < t)
    (h_thresh : lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) ≤ 2 * Real.exp (-1)) :
    Real.sqrt 2 ≤ spreadingBoundaryCoeff D lam t := by
  have hx : -Real.exp (-1) ≤ -(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t)) := by
    calc -Real.exp (-1) = -(2 * Real.exp (-1)) / 2 := by ring
      _ ≤ -(lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t)) / 2 := by linarith
      _ = -(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t)) := by ring
  have hx0 : -(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t)) < 0 :=
    neg_lt_zero.mpr (by positivity)
  have hW : Real.lambertWM1 (-(lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * t))) ≤ -1 :=
    Real.lambertWM1_le_neg_one hx hx0
  rw [spreadingBoundaryCoeff_apply]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Existence and uniqueness of `a ≥ √2` solving `a exp(-a^2 / 4) = λ / (8 π D^(3/2) √t)`
for all `t > 0` satisfying `λ^2 / (64 π^2 D^3 t) ≤ 2 e^{-1}`. -/
theorem existsUnique_spreadingBalance_ge_sqrt_two {D lam t : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) (ht : 0 < t)
    (h_thresh : lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) ≤ 2 * Real.exp (-1)) :
    ∃! a : ℝ, Real.sqrt 2 ≤ a ∧
      a * Real.exp (-(a ^ 2 / 4)) = lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) := by
  refine ⟨spreadingBoundaryCoeff D lam t, ⟨spreadingBoundaryCoeff_ge_sqrt_two hD hlam ht h_thresh,
    ?_⟩, ?_⟩
  · exact (spreadingBalance_eq_iff_lambertWM1 hD hlam ht h_thresh
      (spreadingBoundaryCoeff_ge_sqrt_two hD hlam ht h_thresh)).mpr rfl
  · rintro a ⟨ha_ge, ha_eq⟩
    exact (spreadingBalance_eq_iff_lambertWM1 hD hlam ht h_thresh ha_ge).mp ha_eq

private lemma eventually_threshold_spreading {D lam : ℝ} (hD : 0 < D) :
    ∀ᶠ t in atTop,
      0 < t ∧ lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) ≤ 2 * Real.exp (-1) := by
  let T : ℝ := max 1 (lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3 * Real.exp (-1)))
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hden : 0 < 128 * Real.pi ^ 2 * D ^ 3 * Real.exp (-1) := by positivity
  have hmul : lam ^ 2 ≤ t * (128 * Real.pi ^ 2 * D ^ 3 * Real.exp (-1)) :=
    (div_le_iff₀ hden).mp ((le_max_right _ _).trans ht)
  refine ⟨ht_pos, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Eventually for `t → ∞`, there exists a unique `a(t) ≥ √2` solving the flux-source balance
equation. -/
theorem eventually_existsUnique_spreadingBalance_ge_sqrt_two {D lam : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) :
    ∀ᶠ t in atTop, ∃! a : ℝ, Real.sqrt 2 ≤ a ∧
      a * Real.exp (-(a ^ 2 / 4)) = lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) := by
  filter_upwards [eventually_threshold_spreading hD (lam := lam)] with t ⟨ht_pos, h_thresh⟩
  exact existsUnique_spreadingBalance_ge_sqrt_two hD hlam ht_pos h_thresh

/-- Long-time logarithmic asymptotics of the dimensionless boundary factor: if `a(t) ≥ √2`
eventually and `a(t) exp(-a(t)^2 / 4)` is asymptotic to `λ / (8 π D^(3/2) √t)`, then
`a(t)^2 / (2 log t) → 1` as `t → ∞`. -/
theorem tendsto_spreadingCoeff_sq_div_two_log {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {a : ℝ → ℝ} (ha_ge : ∀ᶠ t in atTop, Real.sqrt 2 ≤ a t)
    (ha_asymp : Tendsto
      (fun t ↦ a t * Real.exp (-(a t ^ 2 / 4)) /
        (lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)))
      atTop (𝓝 1)) :
    Tendsto (fun t ↦ (a t) ^ 2 / (2 * Real.log t)) atTop (𝓝 1) := by
  let c : ℝ → ℝ := fun t ↦ a t * Real.exp (-(a t ^ 2 / 4))
  let rhs : ℝ → ℝ := fun t ↦ lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 0) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      have h := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine h.congr (fun z ↦ ?_)
      simp [Real.sqrt_eq_rpow]
    exact tendsto_const_nhds.div_atTop (hsqrt_top.const_mul_atTop (by positivity))
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (c t / rhs t) * rhs t) atTop (𝓝 (1 * 0)) :=
      ha_asymp.mul hrhs_tendsto
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrhs_ne : rhs t ≠ 0 := by dsimp [rhs]; positivity
    exact div_mul_cancel₀ (c t) hrhs_ne
  have hc_pos : ∀ᶠ t in atTop, 0 < c t := by
    filter_upwards [ha_ge] with t ht
    have ha_pos : 0 < a t := (Real.sqrt_pos.mpr (by norm_num)).trans_le ht
    dsimp [c]
    positivity
  let x : ℝ → ℝ := fun t ↦ -((c t) ^ 2 / 2)
  have hx_tendsto : Tendsto x atTop (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto x atTop (𝓝 (-(0 ^ 2 / 2 : ℝ))) := ((hc_tendsto.pow 2).div_const 2).neg
      simpa using h0
    · filter_upwards [hc_pos] with t ht
      exact neg_lt_zero.mpr (by positivity)
  have hW_asymp : Tendsto (fun t ↦ Real.lambertWM1 (x t) / Real.log (-x t)) atTop (𝓝 1) :=
    Real.tendsto_lambertWM1_div_log_neg.comp hx_tendsto
  have ha_sq_eq : ∀ᶠ t in atTop, (a t) ^ 2 = -2 * Real.lambertWM1 (x t) := by
    have hx_ge : ∀ᶠ t in atTop, -Real.exp (-1) ≤ x t := by
      have hmem : Ioo (-Real.exp (-1)) 0 ∈ 𝓝[<] (0 : ℝ) :=
        Ioo_mem_nhdsLT (neg_lt_zero.mpr (Real.exp_pos (-1)))
      filter_upwards [hx_tendsto hmem] with t ht
      exact ht.1.le
    filter_upwards [ha_ge, hc_pos, hx_ge] with t hage hcpos hxge
    have hc_bound : (c t) ^ 2 ≤ 2 * Real.exp (-1) := by dsimp [x] at hxge; linarith
    have hroot := (spreading_root_iff_of_pos_rhs hcpos hc_bound hage).mp rfl
    have hW_le : Real.lambertWM1 (x t) ≤ -1 :=
      Real.lambertWM1_le_neg_one hxge (neg_lt_zero.mpr (by positivity))
    rw [hroot, Real.sq_sqrt (by linarith)]
  have hratio_ev : ∀ᶠ t in atTop, 1 / 2 < c t / rhs t :=
    ha_asymp.eventually (Ioi_mem_nhds (by norm_num))
  have hlog_ratio : Tendsto (fun t ↦ -2 * Real.log (-x t) / (2 * Real.log t)) atTop (𝓝 1) := by
    let r : ℝ → ℝ := fun t ↦ c t / rhs t
    have hr_log : Tendsto (fun t ↦ Real.log (r t ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3)))
        atTop (𝓝 (Real.log (1 ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3)))) :=
      ((Real.continuousAt_log (by positivity)).tendsto).comp
        (((ha_asymp.pow 2).mul_const (lam ^ 2)).div_const _)
    have hquot_zero : Tendsto
        (fun t ↦ Real.log (r t ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3)) / Real.log t)
        atTop (𝓝 0) :=
      hr_log.div_atTop Real.tendsto_log_atTop
    have hlim : Tendsto
        (fun t ↦ 1 - Real.log (r t ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3)) / Real.log t)
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hquot_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hratio_ev] with t ht1 hr
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hr_pos : 0 < r t := lt_trans (by norm_num) hr
    have hrhs_ne : rhs t ≠ 0 := by dsimp [rhs]; positivity
    have hnegx_eq : -x t = (r t ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3)) / t := by
      have hc_eq : c t = r t * rhs t := (div_mul_cancel₀ (c t) hrhs_ne).symm
      have hrhs_sq : rhs t ^ 2 = lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t) := rhs_sq_eq hD ht_pos
      dsimp [x]
      rw [neg_neg, hc_eq, mul_pow]
      calc (r t ^ 2 * rhs t ^ 2) / 2
          = r t ^ 2 * (rhs t ^ 2 / 2) := by ring
        _ = r t ^ 2 * ((lam ^ 2 / (64 * Real.pi ^ 2 * D ^ 3 * t)) / 2) := by rw [hrhs_sq]
        _ = r t ^ 2 * lam ^ 2 / (128 * Real.pi ^ 2 * D ^ 3) / t := by ring
    rw [hnegx_eq, Real.log_div (by positivity) ht_pos.ne']
    field_simp [hlogt_ne]
    ring
  have hprod : Tendsto
      (fun t ↦ (Real.lambertWM1 (x t) / Real.log (-x t)) *
        (-2 * Real.log (-x t) / (2 * Real.log t)))
      atTop (𝓝 (1 * 1)) := hW_asymp.mul hlog_ratio
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  have hlog_negx_ne : ∀ᶠ t in atTop, Real.log (-x t) ≠ 0 := by
    have hmem : Ioo (-Real.exp (-1)) 0 ∈ 𝓝[<] (0 : ℝ) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr (Real.exp_pos (-1)))
    filter_upwards [hx_tendsto hmem, hc_pos] with t hx hcp
    have hnegx_pos : 0 < -x t := by dsimp [x]; rw [neg_neg]; positivity
    have hnegx_lt : -x t < Real.exp (-1) := by linarith [hx.1]
    have hlog_lt : Real.log (-x t) < -1 := by
      simpa [Real.log_exp] using Real.log_lt_log hnegx_pos hnegx_lt
    linarith
  filter_upwards [ha_sq_eq, hlog_negx_ne, eventually_gt_atTop (1 : ℝ)] with t ha_sq hln h1
  have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos h1).ne'
  rw [ha_sq]
  field_simp [hln, hlogt_ne]

/-- Long-time boundary asymptotic `L(t) = a(t) √(D t) ~ √(2 D t log t)` as `t → ∞`. -/
theorem tendsto_spreadingBoundary_div_log_asymptotic {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    {a : ℝ → ℝ} (ha_ge : ∀ᶠ t in atTop, Real.sqrt 2 ≤ a t)
    (ha_asymp : Tendsto
      (fun t ↦ a t * Real.exp (-(a t ^ 2 / 4)) /
        (lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)))
      atTop (𝓝 1)) :
    Tendsto (fun t ↦ a t * Real.sqrt (D * t) / Real.sqrt (2 * D * t * Real.log t))
      atTop (𝓝 1) := by
  have hsq := tendsto_spreadingCoeff_sq_div_two_log hD hlam ha_ge ha_asymp
  have hsqrt :
      Tendsto (fun t ↦ Real.sqrt ((a t) ^ 2 / (2 * Real.log t))) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [ha_ge, eventually_gt_atTop (1 : ℝ)] with t hage ht1
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hDt_pos : 0 < D * t := mul_pos hD ht_pos
  have ha_pos : 0 < a t := (Real.sqrt_pos.mpr (by norm_num)).trans_le hage
  rw [Real.sqrt_div (sq_nonneg (a t)), Real.sqrt_sq ha_pos.le]
  have hden : Real.sqrt (2 * D * t * Real.log t) =
      Real.sqrt (D * t) * Real.sqrt (2 * Real.log t) := by
    rw [show 2 * D * t * Real.log t = (D * t) * (2 * Real.log t) by ring,
      Real.sqrt_mul hDt_pos.le]
  rw [hden]
  have hsqrtDt_ne : Real.sqrt (D * t) ≠ 0 := (Real.sqrt_pos.mpr hDt_pos).ne'
  field_simp [hsqrtDt_ne]

private lemma spreadingBoundaryCoeff_eventually_spec {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    (∀ᶠ t in atTop, Real.sqrt 2 ≤ spreadingBoundaryCoeff D lam t) ∧
    Tendsto
      (fun t ↦ spreadingBoundaryCoeff D lam t *
        Real.exp (-(spreadingBoundaryCoeff D lam t ^ 2 / 4)) /
        (lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t)))
      atTop (𝓝 1) := by
  have ha_ge : ∀ᶠ t in atTop, Real.sqrt 2 ≤ spreadingBoundaryCoeff D lam t := by
    filter_upwards [eventually_threshold_spreading hD (lam := lam)] with t ⟨ht_pos, h_thresh⟩
    exact spreadingBoundaryCoeff_ge_sqrt_two hD hlam ht_pos h_thresh
  refine ⟨ha_ge, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_threshold_spreading hD (lam := lam), ha_ge] with t
    ⟨ht_pos, h_thresh⟩ hge
  have heq := (spreadingBalance_eq_iff_lambertWM1 hD hlam ht_pos h_thresh hge).mpr rfl
  have hrhs_ne : lam / (8 * Real.pi * D ^ (3 / 2 : ℝ) * Real.sqrt t) ≠ 0 := by positivity
  rw [heq, div_self hrhs_ne]

/-- The exact `Real.lambertWM1` solution `spreadingBoundaryCoeff D lam` satisfies the
logarithmic asymptotic `a(t)^2 / (2 log t) → 1` as `t → ∞`. -/
theorem tendsto_spreadingBoundaryCoeff_sq_div_two_log {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    Tendsto (fun t ↦ (spreadingBoundaryCoeff D lam t) ^ 2 / (2 * Real.log t))
      atTop (𝓝 1) :=
  let ⟨ha_ge, ha_asymp⟩ := spreadingBoundaryCoeff_eventually_spec hD hlam
  tendsto_spreadingCoeff_sq_div_two_log hD hlam ha_ge ha_asymp

/-- The exact `Real.lambertWM1` boundary `L(t) = spreadingBoundaryCoeff D lam t * √(D t)` is
asymptotic to `√(2 D t log t)` as `t → ∞`. -/
theorem tendsto_spreadingBoundaryCoeff_asymptotic {D lam : ℝ} (hD : 0 < D) (hlam : 0 < lam) :
    Tendsto
      (fun t ↦ spreadingBoundaryCoeff D lam t * Real.sqrt (D * t) /
        Real.sqrt (2 * D * t * Real.log t))
      atTop (𝓝 1) :=
  let ⟨ha_ge, ha_asymp⟩ := spreadingBoundaryCoeff_eventually_spec hD hlam
  tendsto_spreadingBoundary_div_log_asymptotic hD hlam ha_ge ha_asymp

end

end Papers.arxiv_2605_29958
