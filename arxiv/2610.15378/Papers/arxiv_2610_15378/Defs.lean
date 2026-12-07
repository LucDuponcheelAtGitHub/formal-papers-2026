module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "The sharp constant in the Chang--Marshall inequality", arXiv:2610.15378 (v2),
   https://arxiv.org/abs/2610.15378v2. Original paper copyright (c) 2026 Rupert L. Frank and
   Paata Ivanisvili, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Complex.Conformal.RadialLimit
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Core Definitions, Dirichlet Integral, and Radial Boundary Infrastructure (`arXiv:2610.15378`)

Core analytic definitions, Taylor-coefficient identities, vanishing-order factorization,
normalized Dirichlet energy/integral and Parseval representation, Fatou radial boundary limits,
the Chang--Marshall boundary exponential functional, and normalized radial dilations on the unit
disk `Metric.ball (0 : ℂ) 1` for the formalization of Rupert L. Frank and Paata Ivanisvili,
*The sharp constant in the Chang--Marshall inequality* (`arXiv:2610.15378v2`).

## Main declarations

* `Complex.diskTaylorCoeff`, `Complex.hasSum_diskTaylorCoeff_mul_pow`,
  `Complex.hasSum_deriv_diskTaylorCoeff_mul_pow`, `Complex.summable_norm_diskTaylorCoeff_mul_pow`,
  `Complex.exists_gt_one_analyticOnNhd_ball`, `Complex.exists_eq_pow_mul_of_analyticOrderAt_eq`:
  Taylor coefficients at `0`, convergence of `f` and `f'`, and global vanishing-order
  factorization on the unit disk.
* `Complex.dirichletEnergy`, `Complex.dirichletIntegral`,
  `Complex.dirichletEnergy_eq_tsum`, `Complex.hasSum_dirichletIntegral`,
  `Complex.dirichletEnergy_comp_mul_lt_top`, `Complex.hasSum_dirichletIntegral_comp_mul`,
  `Complex.dirichletIntegral_comp_mul_pos`, `Complex.tendsto_dirichletIntegral_comp_mul`,
  `Complex.hasDerivAt_dirichletIntegral_comp_mul`:
  normalized Dirichlet integral, Parseval series formula, positivity, radial limit, and radial
  derivative identity.
* `Complex.radialBoundaryValue`, `Complex.aestronglyMeasurable_radialBoundaryValue`,
  `Complex.ae_tendsto_radialBoundaryValue`, `Complex.changMarshallLIntegral`,
  `Complex.changMarshallFunctional`, `Complex.normalizedRadialDilation`:
  Fatou radial boundary limits for finite Dirichlet energy, the Chang--Marshall functional `J(f)`,
  and normalized radial dilations `g_r`.

## Source correspondence

* `main__CM_.tex`:
  - `\eqref{eq:energy0}` (Section 1): `Complex.dirichletEnergy`, `Complex.dirichletIntegral`.
  - `\eqref{eq:defj}` (Section 1): `Complex.changMarshallLIntegral`,
    `Complex.changMarshallFunctional`.
  - `\eqref{eq:dfr}` (Section 3): `Complex.dirichletEnergy_eq_tsum`,
    `Complex.hasSum_dirichletIntegral`, `Complex.hasSum_dirichletIntegral_comp_mul`,
    `Complex.hasDerivAt_dirichletIntegral_comp_mul`.
  - `\eqref{eq:normalization}` (Section 3): `Complex.normalizedRadialDilation`.
  - Section 3 (`z^m u(z)` factorization, line 298) and Section 4 (Fatou radial limits &
    `D(f(r·)) → D(f)`): `Complex.exists_eq_pow_mul_of_analyticOrderAt_eq`,
    `Complex.ae_tendsto_radialBoundaryValue`, `Complex.tendsto_dirichletIntegral_comp_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Taylor Coefficients & Vanishing Order Factorization on `Metric.ball (0 : ℂ) 1` -/

section TaylorAndVanishingOrder

/-- The `n`-th Taylor coefficient of `f : ℂ → ℂ` at the origin: `(n!)⁻¹ * iteratedDeriv n f 0`. -/
def diskTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0

/-- Definitional expansion of `Complex.diskTaylorCoeff`. -/
theorem diskTaylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    diskTaylorCoeff f n = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 :=
  rfl

/-- The zeroth Taylor coefficient at the origin is `f 0`. -/
@[simp, grind =]
theorem diskTaylorCoeff_zero (f : ℂ → ℂ) : diskTaylorCoeff f 0 = f 0 := by
  simp [diskTaylorCoeff_def]

/-- The Taylor coefficients at `0` depend only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) (n : ℕ) :
    diskTaylorCoeff f n = diskTaylorCoeff g n := by
  simp only [diskTaylorCoeff_def]
  rw [hfg.iteratedDeriv_of_isOpen isOpen_ball n (mem_ball_self zero_lt_one)]

/-- Scaling a function scales its Taylor coefficients at `0`. -/
theorem diskTaylorCoeff_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    diskTaylorCoeff (fun z ↦ c * f z) n = c * diskTaylorCoeff f n := by
  simp only [diskTaylorCoeff_def, iteratedDeriv_const_mul_field]
  ring

/-- Taylor coefficients of a scaled monomial `z ↦ c * z ^ m`. -/
theorem diskTaylorCoeff_const_mul_pow (c : ℂ) (m n : ℕ) :
    diskTaylorCoeff (fun z ↦ c * z ^ m) n = if n = m then c else 0 := by
  rw [diskTaylorCoeff_const_mul, diskTaylorCoeff_def, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  · simp

/-- Taylor series convergence on `Metric.ball (0 : ℂ) R` for an analytic function. -/
theorem hasSum_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ diskTaylorCoeff f n * z ^ n) (f z) := by
  exact (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hz).congr_fun fun n ↦ by
    simp only [diskTaylorCoeff_def, sub_zero, smul_eq_mul]
    ring

/-- Taylor series convergence on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_diskTaylorCoeff_mul_pow_unit {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ diskTaylorCoeff f n * z ^ n) (f z) :=
  hasSum_diskTaylorCoeff_mul_pow hf hz

/-- Termwise-differentiated Taylor series convergence for `deriv f` on `Metric.ball (0 : ℂ) R`. -/
theorem hasSum_deriv_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * diskTaylorCoeff f (n + 1)) * z ^ n) (deriv f z) := by
  have hsum := hasSum_diskTaylorCoeff_mul_pow hf.deriv hz
  refine hsum.congr_fun fun n ↦ ?_
  have hn1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hcoeff : ((n + 1 : ℂ) * diskTaylorCoeff f (n + 1)) = diskTaylorCoeff (deriv f) n := by
    simp only [diskTaylorCoeff_def, iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp [hn1]
  rw [hcoeff]

/-- Termwise-differentiated Taylor series convergence for `deriv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_deriv_diskTaylorCoeff_mul_pow_unit {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * diskTaylorCoeff f (n + 1)) * z ^ n) (deriv f z) :=
  hasSum_deriv_diskTaylorCoeff_mul_pow hf hz

/-- Absolute summability of `‖diskTaylorCoeff f n‖ * r ^ n` for `0 ≤ r < R`. -/
theorem summable_norm_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ ‖diskTaylorCoeff f n‖ * r ^ n) := by
  let r' : ℝ := (r + R) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith
  have hr'R : r' < R := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hsub : closedBall (0 : ℂ) r' ⊆ ball (0 : ℂ) R := closedBall_subset_ball hr'R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r').exists_bound_of_continuousOn
    (hf.continuousOn.mono hsub)
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) r') :=
    ⟨hf.differentiableOn.mono (ball_subset_ball hr'R.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
  have hbound : ∀ n : ℕ, ‖diskTaylorCoeff f n‖ * r ^ n ≤ max C 0 * (r / r') ^ n := by
    intro n
    have hcau := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr'0 hdiff
      (C := max C 0) fun w hw ↦
        (hC w (sphere_subset_closedBall hw)).trans (le_max_left _ _)
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [diskTaylorCoeff_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hcoeff_le : (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ ≤ max C 0 / r' ^ n := by
      refine (mul_le_mul_of_nonneg_left hcau (inv_nonneg.mpr hfac.le)).trans_eq ?_
      field_simp [hfac.ne']
    rw [div_pow]
    calc
      (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ * r ^ n
          ≤ (max C 0 / r' ^ n) * r ^ n :=
            mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hr0 n)
      _ = max C 0 * (r ^ n / r' ^ n) := by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound ?_
  exact (summable_geometric_of_lt_one (div_nonneg hr0 hr'0.le)
    ((div_lt_one hr'0).mpr hrr')).mul_left (max C 0)

/-- Absolute summability of `n * ‖diskTaylorCoeff f n‖ * r ^ n` for `0 ≤ r < R`. -/
theorem summable_natCast_mul_norm_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ * r ^ n) := by
  set r' : ℝ := (r + R) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith
  have hr'R : r' < R := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  have hsum_r' := summable_norm_diskTaylorCoeff_mul_pow hf hr'0.le hr'R
  have hle : ∀ n : ℕ, (n : ℝ) * ‖diskTaylorCoeff f n‖ * r ^ n ≤
      (‖diskTaylorCoeff f n‖ * r' ^ n) * ((n : ℝ) * (r / r') ^ n) := fun n ↦ by
    have hpow : (r / r') ^ n = r ^ n / r' ^ n := div_pow r r' n
    rw [hpow, mul_assoc (‖diskTaylorCoeff f n‖) (r' ^ n),
      mul_left_comm (r' ^ n) (n : ℝ), mul_div_cancel₀ _ (pow_ne_zero n hr'0.ne')]
    exact le_of_eq (by ring)
  have hten : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r / r') ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr0 hr'0.le) ((div_lt_one hr'0).mpr hrr')
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hten.eventually (gt_mem_nhds zero_lt_one))
  let B : ℝ := max 1 (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ (n : ℝ) * (r / r') ^ n)
  have hB : ∀ n : ℕ, (n : ℝ) * (r / r') ^ n ≤ B := fun n ↦ by
    rcases le_or_gt N n with hn | hn
    · exact (hN n hn).le.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) * (r / r') ^ k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
  refine (hsum_r'.mul_right B).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  refine (hle n).trans ?_
  exact mul_le_mul_of_nonneg_left (hB n) (by positivity)

/-- Absolute summability of `n ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)` for
`0 ≤ r < R`. -/
theorem summable_sq_mul_norm_sq_diskTaylorCoeff_mul_pow {f : ℂ → ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := by
  have h1 := summable_natCast_mul_norm_diskTaylorCoeff_mul_pow hf hr0 hrR
  have hbound : Summable (fun n : ℕ ↦ ((n : ℝ) * ‖diskTaylorCoeff f n‖ * r ^ n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (h1.mul_left
      (∑' k : ℕ, (k : ℝ) * ‖diskTaylorCoeff f k‖ * r ^ k))
  · refine hbound.congr fun n ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2]
  · have hn_nn : 0 ≤ (n : ℝ) * ‖diskTaylorCoeff f n‖ * r ^ n := by positivity
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (h1.le_tsum n fun k _ ↦ by positivity) hn_nn

/-- A function analytic on `Metric.closedBall (0 : ℂ) 1` extends analytically to `Metric.ball 0 R`
for some `R > 1`. -/
theorem exists_gt_one_analyticOnNhd_ball {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    ∃ R : ℝ, 1 < R ∧ AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ f z}
  have hU_open : IsOpen U := isOpen_analyticAt ℂ f
  have hsub : closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦ hf z hz
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    hU_open hsub
  refine ⟨1 + δ, by linarith, fun z hz ↦ hδ_sub ?_⟩
  rw [mem_thickening_iff]
  rcases eq_or_ne z 0 with rfl | hz0
  · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    simpa using hδ_pos
  · let w : ℂ := ((min 1 ‖z‖ / ‖z‖ : ℝ) : ℂ) * z
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hw_norm : ‖w‖ = min 1 ‖z‖ := by
      dsimp [w]
      rw [norm_mul, Complex.norm_of_nonneg (div_nonneg (le_min zero_le_one hzn.le) hzn.le),
        div_mul_cancel₀ _ hzn.ne']
    have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hw_norm]
      exact min_le_left _ _
    refine ⟨w, hw_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - w = ((1 - min 1 ‖z‖ / ‖z‖ : ℝ) : ℂ) * z := by
      dsimp [w]
      push_cast
      ring
    have hcoeff_nn : 0 ≤ 1 - min 1 ‖z‖ / ‖z‖ :=
      sub_nonneg.mpr ((div_le_one hzn).mpr (min_le_right _ _))
    rw [hdiff, norm_mul, Complex.norm_of_nonneg hcoeff_nn, sub_mul, one_mul,
      div_mul_cancel₀ _ hzn.ne']
    rcases le_or_gt ‖z‖ 1 with hz1 | hz1
    · rw [min_eq_right hz1, sub_self]
      exact hδ_pos
    · rw [min_eq_left hz1.le]
      have hz_lt : ‖z‖ < 1 + δ := mem_ball_zero_iff.mp hz
      linarith

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1` and does not vanish identically there, its
analytic vanishing order at `0` is finite. -/
theorem analyticOrderAt_ne_top_of_not_eqOn_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) :
    analyticOrderAt f 0 ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
    (htop.filter_mono nhdsWithin_le_nhds).frequently
  exact hne (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hfreq)

/-- If `analyticOrderAt f 0 = (m : ℕ∞)`, then `f` does not vanish identically on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_eqOn_zero_of_analyticOrderAt_eq_natCast {f : ℂ → ℂ} {m : ℕ}
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) :
    ¬ Set.EqOn f 0 (ball (0 : ℂ) 1) := by
  intro hzero
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact hzero hz
  have htop : analyticOrderAt f 0 = ⊤ := analyticOrderAt_eq_top.mpr hev
  rw [hord] at htop
  exact ENat.natCast_ne_top m htop

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1`, does not vanish identically there, and
`f 0 = 0`, then `1 ≤ analyticOrderNatAt f 0`. -/
theorem one_le_analyticOrderNatAt_of_apply_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    1 ≤ analyticOrderNatAt f 0 := by
  have hne_top : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  have hne_zero : analyticOrderAt f 0 ≠ 0 :=
    (hf 0 (mem_ball_self zero_lt_one)).analyticOrderAt_ne_zero.mpr hf0
  have hnat_ne : analyticOrderNatAt f 0 ≠ 0 := by
    intro h0
    apply hne_zero
    rw [← Nat.cast_analyticOrderNatAt hne_top, h0, Nat.cast_zero]
  exact Nat.pos_of_ne_zero hnat_ne

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1` and `analyticOrderAt f 0 = (m : ℕ∞)`, then the
first `m` Taylor coefficients vanish at `0`. -/
theorem diskTaylorCoeff_eq_zero_of_lt_analyticOrderAt {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hord : analyticOrderAt f 0 = (m : ℕ∞))
    {k : ℕ} (hk : k < m) :
    diskTaylorCoeff f k = 0 := by
  have hiter := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hf 0 (mem_ball_self zero_lt_one))).mp hord
  rw [diskTaylorCoeff_def, hiter.1 k hk, mul_zero]

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1` and `analyticOrderAt f 0 = (m : ℕ∞)`, then the
`m`-th Taylor coefficient at `0` is nonzero. -/
theorem diskTaylorCoeff_ne_zero_of_analyticOrderAt {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hord : analyticOrderAt f 0 = (m : ℕ∞)) :
    diskTaylorCoeff f m ≠ 0 := by
  have hiter := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hf 0 (mem_ball_self zero_lt_one))).mp hord
  have hfac : (m.factorial : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [diskTaylorCoeff_def]
  exact mul_ne_zero hfac hiter.2

private lemma analyticOnNhd_iterate_dslope {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (n : ℕ) :
    AnalyticOnNhd ℂ ((Function.swap dslope (0 : ℂ))^[n] f) (ball (0 : ℂ) 1) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    simpa only [Function.iterate_succ_apply] using ih (hf.dslope 0)

/-- Global power factorization on `Metric.ball (0 : ℂ) 1`: if `f` is analytic on `ball 0 1` with
`analyticOrderAt f 0 = (m : ℕ∞)`, there exists `u : ℂ → ℂ` analytic on `ball 0 1` such that
`u 0 = diskTaylorCoeff f m`, `diskTaylorCoeff u k = diskTaylorCoeff f (m + k)` for all `k`, and
`f z = z ^ m * u z` for all `z ∈ ball 0 1`. -/
theorem exists_eq_pow_mul_of_analyticOrderAt_eq {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hord : analyticOrderAt f 0 = (m : ℕ∞)) :
    ∃ u : ℂ → ℂ,
      AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) ∧
      u 0 = diskTaylorCoeff f m ∧
      (∀ k : ℕ, diskTaylorCoeff u k = diskTaylorCoeff f (m + k)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, f z = z ^ m * u z := by
  let u : ℂ → ℂ := (Function.swap dslope (0 : ℂ))^[m] f
  have hu_an : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) := analyticOnNhd_iterate_dslope hf m
  have hu_eq : ∀ z : ℂ, f z = z ^ m * u z := by
    obtain ⟨g, hg_an, hg_ne, hfg_loc⟩ :=
      (hf 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_natCast.mp hord
    have hcoeff : ∀ k < m, (Function.swap dslope (0 : ℂ))^[k] f 0 = 0 := by
      intro k hk
      induction k generalizing f g m with
      | zero =>
        simpa [sub_self, zero_pow (Nat.pos_of_ne_zero (by omega : m ≠ 0)).ne'] using
          hfg_loc.self_of_nhds
      | succ k ih =>
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hdg : ∀ᶠ z in 𝓝 (0 : ℂ), dslope f 0 z = (z - 0) ^ m' * g z := by
          have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), dslope f 0 z = (z - 0) ^ m' * g z := by
            filter_upwards [self_mem_nhdsWithin,
              hfg_loc.filter_mono nhdsWithin_le_nhds] with z hz0 hfz
            have hz0' : z ≠ 0 := hz0
            have hf0 : f 0 = 0 := by
              simpa [sub_self, zero_pow (Nat.succ_ne_zero m')] using hfg_loc.self_of_nhds
            rw [dslope_of_ne f hz0', slope_def_field, hfz, hf0, sub_zero, sub_zero, smul_eq_mul,
              pow_succ', mul_assoc, mul_div_cancel_left₀ _ hz0']
          exact (AnalyticAt.frequently_eq_iff_eventually_eq
            ((hf 0 (mem_ball_self zero_lt_one)).dslope 0)
            (((analyticAt_id.sub analyticAt_const).pow m').mul hg_an)).mp h1.frequently
        have hord' : analyticOrderAt (dslope f 0) 0 = (m' : ℕ∞) :=
          ((hf 0 (mem_ball_self zero_lt_one)).dslope 0).analyticOrderAt_eq_natCast.mpr
            ⟨g, hg_an, hg_ne, hdg⟩
        simpa only [Function.iterate_succ_apply] using
          ih (hf.dslope 0) hord' (analyticOnNhd_iterate_dslope (hf.dslope 0) m') g hg_an hg_ne
            hdg (Nat.lt_of_succ_lt_succ hk)
    intro z
    simpa only [sub_zero, smul_eq_mul] using
      (pow_sub_smul_iterate_dslope_of_zero m hcoeff z).symm
  have hcoeff_u : ∀ k : ℕ, diskTaylorCoeff u k = diskTaylorCoeff f (m + k) := by
    intro k
    have hua : ContDiffAt ℂ (m + k) u 0 :=
      (hu_an 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
    have hpow : ContDiffAt ℂ (m + k) (fun z : ℂ ↦ z ^ m) 0 :=
      (analyticAt_id.pow m).contDiffAt.of_le le_top
    have hderiv_eq : iteratedDeriv (m + k) f 0 =
        ∑ i ∈ Finset.range (m + k + 1),
          ((m + k).choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z ^ m) 0 *
            iteratedDeriv (m + k - i) u 0 := by
      have hfn : f = (fun z : ℂ ↦ z ^ m) * u := funext hu_eq
      rw [hfn, iteratedDeriv_mul hpow hua]
    have hsum : iteratedDeriv (m + k) f 0 =
        ((m + k).choose m : ℂ) * (m.factorial : ℂ) * iteratedDeriv k u 0 := by
      rw [hderiv_eq]
      have hterm : ∀ i ∈ Finset.range (m + k + 1),
          ((m + k).choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z ^ m) 0 *
            iteratedDeriv (m + k - i) u 0 =
            if i = m then ((m + k).choose m : ℂ) * (m.factorial : ℂ) * iteratedDeriv k u 0
            else 0 := fun i _ ↦ by
        rw [iteratedDeriv_fun_pow_zero]
        split_ifs with him
        · subst him
          simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (show m ≤ m + k by omega)
    rw [Nat.add_sub_cancel_left] at hchoose
    have hchoose_c : ((m + k).choose m : ℂ) * (m.factorial : ℂ) * (k.factorial : ℂ) =
        ((m + k).factorial : ℂ) := by
      exact_mod_cast hchoose
    have hmk_fac : ((m + k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    have hk_fac : (k.factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch_ne : ((m + k).choose m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [diskTaylorCoeff_def, diskTaylorCoeff_def, hsum, ← hchoose_c]
    field_simp [hmk_fac, hk_fac, hm_fac, hch_ne]
  refine ⟨u, hu_an, ?_, hcoeff_u, fun z _ ↦ hu_eq z⟩
  simpa only [Nat.add_zero] using (diskTaylorCoeff_zero u).symm.trans (hcoeff_u 0)

end TaylorAndVanishingOrder

/-! ### 2. Normalized Dirichlet Energy & Integral -/

section DirichletEnergy

/-- Normalized Dirichlet energy of `f : ℂ → ℂ` on the unit disk as an extended nonnegative real:
`∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2) ∂Complex.diskAreaMeasure`. -/
def dirichletEnergy (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2) ∂diskAreaMeasure

/-- Normalized Dirichlet integral of `f : ℂ → ℂ` on the unit disk as a real number:
`∫ z, ‖deriv f z‖ ^ 2 ∂Complex.diskAreaMeasure`. -/
def dirichletIntegral (f : ℂ → ℂ) : ℝ :=
  ∫ z, ‖deriv f z‖ ^ 2 ∂diskAreaMeasure

/-- Definitional expansion of `Complex.dirichletEnergy`. -/
theorem dirichletEnergy_def (f : ℂ → ℂ) :
    dirichletEnergy f = ∫⁻ z, ENNReal.ofReal (‖deriv f z‖ ^ 2) ∂diskAreaMeasure :=
  rfl

/-- Definitional expansion of `Complex.dirichletIntegral`. -/
theorem dirichletIntegral_def (f : ℂ → ℂ) :
    dirichletIntegral f = ∫ z, ‖deriv f z‖ ^ 2 ∂diskAreaMeasure :=
  rfl

/-- The normalized Dirichlet integral is always nonnegative. -/
theorem dirichletIntegral_nonneg (f : ℂ → ℂ) : 0 ≤ dirichletIntegral f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The normalized Dirichlet energy of the zero function vanishes. -/
@[simp, grind =]
theorem dirichletEnergy_zero : dirichletEnergy (0 : ℂ → ℂ) = 0 := by
  simp [dirichletEnergy_def]

/-- The normalized Dirichlet integral of the zero function vanishes. -/
@[simp, grind =]
theorem dirichletIntegral_zero : dirichletIntegral (0 : ℂ → ℂ) = 0 := by
  simp [dirichletIntegral_def]

/-- The Dirichlet energy of a constant function vanishes. -/
theorem dirichletEnergy_const (c : ℂ) : dirichletEnergy (fun _ ↦ c) = 0 := by
  simp [dirichletEnergy_def]

/-- The Dirichlet integral of a constant function vanishes. -/
theorem dirichletIntegral_const (c : ℂ) : dirichletIntegral (fun _ ↦ c) = 0 := by
  simp [dirichletIntegral_def]

/-- Congruence of `Complex.dirichletEnergy` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem dirichletEnergy_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    dirichletEnergy f = dirichletEnergy g := by
  refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hev : f =ᶠ[𝓝 z] g := eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ hfg hw
  dsimp only
  rw [hev.deriv_eq]

/-- Congruence of `Complex.dirichletIntegral` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem dirichletIntegral_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    dirichletIntegral f = dirichletIntegral g := by
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hev : f =ᶠ[𝓝 z] g := eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦ hfg hw
  dsimp only
  rw [hev.deriv_eq]

/-- Scaling law for `Complex.dirichletEnergy`. -/
theorem dirichletEnergy_const_mul (c : ℂ) (f : ℂ → ℂ) :
    dirichletEnergy (fun z ↦ c * f z) = ENNReal.ofReal (‖c‖ ^ 2) * dirichletEnergy f := by
  simp only [dirichletEnergy_def, deriv_const_mul_field, norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg ‖c‖)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Scaling law for `Complex.dirichletIntegral`. -/
theorem dirichletIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) :
    dirichletIntegral (fun z ↦ c * f z) = ‖c‖ ^ 2 * dirichletIntegral f := by
  simp only [dirichletIntegral_def, deriv_const_mul_field, norm_mul, mul_pow]
  exact integral_const_mul _ _

/-- Exact normalized Dirichlet integral of a monomial `z ↦ c * z ^ m`. -/
theorem dirichletIntegral_const_mul_pow (c : ℂ) (m : ℕ) :
    dirichletIntegral (fun z ↦ c * z ^ m) = (m : ℝ) * ‖c‖ ^ 2 := by
  rw [dirichletIntegral_const_mul]
  cases m with
  | zero => simp [dirichletIntegral_const]
  | succ k =>
    have hderiv : (fun z : ℂ ↦ ‖deriv (fun w : ℂ ↦ w ^ (k + 1)) z‖ ^ 2) =
        fun z : ℂ ↦ ((k + 1 : ℝ) ^ 2) * ‖z ^ k‖ ^ 2 := by
      ext z
      rw [deriv_fun_pow (differentiableAt_id) (k + 1), deriv_id'', mul_one, norm_mul,
        norm_natCast, mul_pow]
      norm_cast
    rw [dirichletIntegral_def, hderiv, integral_const_mul]
    have hstar : ∫ z, star (z ^ k) * z ^ k ∂diskAreaMeasure =
        (((1 : ℝ) ^ (2 * k + 2) / (k + 1 : ℝ) : ℝ) : ℂ) := by
      have hs := Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl k k
      simp only [↓reduceIte] at hs
      simpa only [Measure.restrict_eq_self_of_ae_mem ae_mem_ball_diskAreaMeasure] using hs
    have hcoe : (fun z : ℂ ↦ ((‖z ^ k‖ ^ 2 : ℝ) : ℂ)) =
        fun z : ℂ ↦ star (z ^ k) * z ^ k := by
      ext z
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hre_c := congrArg Complex.re hstar
    rw [← hcoe, integral_complex_ofReal] at hre_c
    simp only [Complex.ofReal_re, one_pow] at hre_c
    rw [hre_c]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hk1]

/-- Exact normalized Dirichlet energy of a monomial `z ↦ c * z ^ m`. -/
theorem dirichletEnergy_const_mul_pow (c : ℂ) (m : ℕ) :
    dirichletEnergy (fun z ↦ c * z ^ m) = ENNReal.ofReal ((m : ℝ) * ‖c‖ ^ 2) := by
  have hint : Integrable (fun z : ℂ ↦ ‖deriv (fun w : ℂ ↦ c * w ^ m) z‖ ^ 2) diskAreaMeasure := by
    refine integrable_diskAreaMeasure_iff.mpr ?_
    have hcont : Continuous (fun z : ℂ ↦ ‖deriv (fun w : ℂ ↦ c * w ^ m) z‖ ^ 2) := by
      have hd : (fun z : ℂ ↦ deriv (fun w : ℂ ↦ c * w ^ m) z) =
          fun z : ℂ ↦ c * ((m : ℂ) * z ^ (m - 1)) := by
        ext z
        rw [deriv_const_mul_field, deriv_fun_pow differentiableAt_id m, deriv_id'', mul_one]
      simp_rw [hd]
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  rw [← dirichletIntegral_const_mul_pow c m, dirichletIntegral_def, dirichletEnergy_def]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- For `f` analytic on `Metric.ball (0 : ℂ) 1` with `dirichletEnergy f ≠ ⊤`, `z ↦ ‖deriv f z‖ ^ 2`
is `diskAreaMeasure`-integrable and `ENNReal.ofReal (dirichletIntegral f) = dirichletEnergy f`. -/
theorem integrable_norm_deriv_sq_and_ofReal_dirichletIntegral_eq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    Integrable (fun z ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure ∧
      ENNReal.ofReal (dirichletIntegral f) = dirichletEnergy f := by
  have hsm : AEStronglyMeasurable (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      ((hf.deriv.continuousOn.norm).pow 2)
  have hfin : HasFiniteIntegral (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hD
  have hint : Integrable (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure := ⟨hsm, hfin⟩
  exact ⟨hint, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1` and `dirichletEnergy f ≠ ⊤`, then
`ENNReal.ofReal (dirichletIntegral f) = dirichletEnergy f`. -/
theorem ofReal_dirichletIntegral_eq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    ENNReal.ofReal (dirichletIntegral f) = dirichletEnergy f :=
  (integrable_norm_deriv_sq_and_ofReal_dirichletIntegral_eq hf hD).2

/-- If `f` is analytic on `Metric.ball (0 : ℂ) 1` and `dirichletEnergy f ≤ 1`, then
`dirichletIntegral f ≤ 1`. -/
theorem dirichletIntegral_le_one_of_dirichletEnergy_le_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≤ 1) :
    dirichletIntegral f ≤ 1 := by
  have hne : dirichletEnergy f ≠ ⊤ := (lt_of_le_of_lt hD ENNReal.one_lt_top).ne
  rw [← ofReal_dirichletIntegral_eq hf hne, ← ENNReal.ofReal_one] at hD
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hD

/-- For `f` analytic on `Metric.ball (0 : ℂ) 1`, `dirichletEnergy f = 1` iff
`dirichletEnergy f ≠ ⊤` and `dirichletIntegral f = 1`. -/
theorem dirichletEnergy_eq_one_iff {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    dirichletEnergy f = 1 ↔ dirichletEnergy f ≠ ⊤ ∧ dirichletIntegral f = 1 := by
  constructor
  · intro h1
    have hne : dirichletEnergy f ≠ ⊤ := h1 ▸ ENNReal.one_ne_top
    refine ⟨hne, ?_⟩
    have hof := ofReal_dirichletIntegral_eq hf hne
    rw [h1, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (dirichletIntegral_nonneg f) zero_le_one).mp hof
  · rintro ⟨hne, h1⟩
    rw [← ofReal_dirichletIntegral_eq hf hne, h1, ENNReal.ofReal_one]

/-- Helper: `circleAverage` of `‖deriv f‖ ^ 2` on `sphere 0 ρ` (`0 ≤ ρ < 1`) equals
`∑' n, (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * ρ ^ (2 * n)` via Parseval on
`AddCircle 1`. -/
private lemma circleAverage_norm_deriv_sq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2) * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * ρ ^ (2 * n))
      (Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 ρ) := by
  let hFactOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) * diskTaylorCoeff f (n + 1)
  let b : ℕ → ℂ := fun n ↦ c n * (ρ : ℂ) ^ n
  have hc_summ : Summable (fun n : ℕ ↦ ‖c n‖ * ρ ^ n) := by
    have h2 := summable_norm_diskTaylorCoeff_mul_pow hf.deriv hρ0 hρ1
    refine h2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hcoeff : c n = diskTaylorCoeff (deriv f) n := by
      simp only [c, diskTaylorCoeff_def, iteratedDeriv_succ', Nat.factorial_succ]
      push_cast
      have hn1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp [hn1]
    rw [hcoeff]
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖b n‖) := by
    refine hc_summ.congr fun n ↦ ?_
    change ‖c n‖ * ρ ^ n = ‖c n * (ρ : ℂ) ^ n‖
    rw [norm_mul (c n) ((ρ : ℂ) ^ n), norm_pow (ρ : ℂ) n, Complex.norm_of_nonneg hρ0]
  let g_cont : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t ↦ deriv f ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)),
      hf.deriv.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
        fun t ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0, Circle.norm_coe, mul_one]
          exact hρ1⟩
  let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_cont
  have hsumm_C : Summable (fun n : ℕ ↦ b n • fourier (T := 1) (n : ℤ)) :=
    Summable.of_norm_bounded hsumm_norm fun n ↦ by
      rw [norm_smul, fourier_norm, mul_one]
  have hg_series : g_cont = ∑' n : ℕ, b n • fourier (T := 1) (n : ℤ) := by
    ext t
    rw [← ContinuousMap.tsum_apply hsumm_C t]
    have hmem : (ρ : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hρ0, Circle.norm_coe, mul_one]
      exact hρ1
    refine ((hasSum_deriv_diskTaylorCoeff_mul_pow_unit hf hmem).tsum_eq.symm).trans ?_
    congr 1
    funext n
    simp only [b, c, ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
      AddCircle.toCircle_nsmul, Circle.coe_pow]
    ring
  have htoLp : gL2 = ∑' k : ℕ, b k • fourierBasis (T := 1) (k : ℤ) := by
    dsimp [gL2]
    rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm_C]
    congr 1
    funext k
    simp [coe_fourierBasis]
  have hsumm_L2 : Summable (fun k : ℕ ↦ b k • fourierBasis (T := 1) (k : ℤ)) :=
    Summable.of_norm_bounded hsumm_norm fun k ↦ by
      rw [norm_smul, (fourierBasis (T := 1)).orthonormal.1 (k : ℤ), mul_one]
  have hcoeff_Z : ∀ k : ℤ, fourierCoeff gL2 k =
      if 0 ≤ k then b k.toNat else 0 := fun k ↦ by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hsumm_L2]
    split_ifs with hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Int.toNat_natCast, tsum_eq_single n fun m hm ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
            (ite_eq_right (by omega)), mul_zero], innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one ((fourierBasis (T := 1)).orthonormal.1 (n : ℤ)), mul_one]
    · have hzero : ∀ m : ℕ, (innerSL ℂ (fourierBasis (T := 1) k))
          (b m • fourierBasis (T := 1) (m : ℤ)) = 0 := fun m ↦ by
        have hne : k ≠ (m : ℤ) := by omega
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
          (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal k (m : ℤ)).trans
            (ite_eq_right (fun h ↦ absurd h hne)), mul_zero]
      simp_rw [hzero]
      exact tsum_zero
  have hparseval := hasSum_sq_fourierCoeff gL2
  have hparseval_N : HasSum (fun n : ℕ ↦ ‖b n‖ ^ 2)
      (∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    have hnat := (Nat.cast_injective.hasSum_iff (f := fun k : ℤ ↦ ‖fourierCoeff gL2 k‖ ^ 2) ?_).mpr
      hparseval
    · refine hnat.congr_fun fun n ↦ ?_
      rw [Function.comp_apply, hcoeff_Z (n : ℤ)]
      split_ifs with h
      · rw [Int.toNat_natCast]
      · exfalso; exact h (Int.natCast_nonneg n)
    · intro k hk
      have hkne : k < 0 := by
        by_contra hle
        push Not at hle
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hle
        exact hk ⟨n, rfl⟩
      rw [hcoeff_Z k]
      split_ifs with h
      · exfalso; omega
      · simp
  have hint_eq : ∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle =
      Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 ρ := by
    calc
      ∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle
          = ∫ t : AddCircle (1 : ℝ), ‖g_cont t‖ ^ 2 ∂AddCircle.haarAddCircle :=
            integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
              AddCircle.haarAddCircle g_cont).mono fun t ht ↦ by dsimp only [gL2]; rw [ht])
      _ = Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 ρ := by
            simpa only [add_zero, g_cont, ContinuousMap.coe_mk] using
              AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
                (fun z ↦ ‖deriv f z‖ ^ 2) 0 ρ
  rw [hint_eq] at hparseval_N
  refine hparseval_N.congr_fun fun n ↦ ?_
  dsimp [b, c]
  have hn1 : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    rw [show (n + 1 : ℂ) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hρ0, hn1,
    mul_pow, mul_pow, ← pow_mul, mul_comm n 2]

/-- Power-series identity for the normalized Dirichlet energy: for `f` analytic on
`Metric.ball (0 : ℂ) 1`, `dirichletEnergy f = ∑' n : ℕ, ENNReal.ofReal (n * ‖a n‖ ^ 2)`. -/
theorem dirichletEnergy_eq_tsum {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    dirichletEnergy f = ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) := by
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv f).norm.pow_const 2)
  rw [dirichletEnergy_def, lintegral_diskAreaMeasure_eq_polar _ hmeas]
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖deriv f (circleMap 0 r θ)‖ ^ 2) =
      ENNReal.ofReal Real.pi * ∑' n : ℕ, ENNReal.ofReal
        ((2 : ℝ) * (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * r ^ (2 * n + 1)) := by
    intro r ⟨hr0, hr1⟩
    have hcont : Continuous (fun θ : ℝ ↦ ‖deriv f (circleMap 0 r θ)‖ ^ 2) :=
      (hf.deriv.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1).norm.pow 2
    have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ ‖deriv f (circleMap 0 r θ)‖ ^ 2)
        (Ioo (-Real.pi) Real.pi) volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hlint : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖deriv f (circleMap 0 r θ)‖ ^ 2) =
        ENNReal.ofReal (∫ θ in Ioo (-Real.pi) Real.pi, ‖deriv f (circleMap 0 r θ)‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hint_Ioo
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    have havg_eq : ∫ θ in Ioo (-Real.pi) Real.pi, ‖deriv f (circleMap 0 r θ)‖ ^ 2 =
        (2 * Real.pi) * Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 r := by
      have hIoo : ∫ θ in Ioo (-Real.pi) Real.pi, ‖deriv f (circleMap 0 r θ)‖ ^ 2 =
          ∫ θ in (-Real.pi)..Real.pi, ‖deriv f (circleMap 0 r θ)‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          integral_Ioc_eq_integral_Ioo]
      have hper :
          Function.Periodic (fun θ : ℝ ↦ ‖deriv f (circleMap 0 r θ)‖ ^ 2) (2 * Real.pi) :=
        fun θ ↦ congrArg (fun w : ℂ ↦ ‖deriv f w‖ ^ 2) (periodic_circleMap 0 r θ)
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      rw [hIoo, hshift, Real.circleAverage_def, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [hlint, havg_eq, ← ENNReal.ofReal_mul hr0.le]
    have hsum := (circleAverage_norm_deriv_sq hf hr0.le hr1).mul_left (r * (2 * Real.pi))
    have hsum' : HasSum (fun n : ℕ ↦
        Real.pi * ((2 : ℝ) * (n + 1 : ℝ) ^ 2 *
          ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * r ^ (2 * n + 1)))
        (r * (2 * Real.pi * Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 r)) := by
      rw [← mul_assoc]
      refine hsum.congr_fun fun n ↦ ?_
      rw [pow_succ']
      ring
    rw [← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum'.summable]
    simp_rw [ENNReal.ofReal_mul Real.pi_pos.le]
    exact ENNReal.tsum_mul_left
  have hton :
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (‖deriv f (circleMap 0 r θ)‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) * ‖diskTaylorCoeff f (n + 1)‖ ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hconst_in :
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal Real.pi⁻¹ *
          (ENNReal.ofReal Real.pi * ∑' n : ℕ, ENNReal.ofReal
            ((2 : ℝ) * (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * r ^ (2 * n + 1))) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ∑' n : ℕ, ENNReal.ofReal
          ((2 : ℝ) * (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * r ^ (2 * n + 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
        inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]
    rw [hconst_in]
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun r : ℝ ↦ ENNReal.ofReal
        ((2 : ℝ) * (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 * r ^ (2 * n + 1)))
        (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const (2 * n + 1)))).aemeasurable
    rw [lintegral_tsum hmeas_n]
    refine tsum_congr fun n ↦ ?_
    have hint_r : IntegrableOn
        (fun r : ℝ ↦ (2 : ℝ) * (n + 1 : ℝ) ^ 2 * ‖diskTaylorCoeff f (n + 1)‖ ^ 2 *
          r ^ (2 * n + 1)) (Ioo (0 : ℝ) 1) volume :=
      (Continuous.continuousOn
        (continuous_const.mul (continuous_pow (2 * n + 1)))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
          exact Eventually.of_forall fun r hr ↦
            mul_nonneg (by positivity) (pow_nonneg hr.1.le (2 * n + 1)))]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by positivity),
      sub_zero]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n + 1 : ℝ) := by push_cast; ring
    rw [hden]
    field_simp [hn1]
  rw [hton]
  symm
  let F : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2)
  have h0 : F 0 = 0 := by simp [F]
  have htsum_eq : ∑' n : ℕ, F n = F 0 + ∑' n : ℕ, F (n + 1) :=
    tsum_eq_zero_add' CompleteLattice.summable
  rw [htsum_eq, h0, zero_add]
  refine tsum_congr fun n ↦ ?_
  dsimp [F]
  push_cast
  rfl

/-- Power-series identity for the finite normalized Dirichlet integral: for `f` analytic on
`Metric.ball (0 : ℂ) 1` with `dirichletEnergy f ≠ ⊤`,
`HasSum (fun n ↦ n * ‖diskTaylorCoeff f n‖ ^ 2) (dirichletIntegral f)`. -/
theorem hasSum_dirichletIntegral {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) (dirichletIntegral f) := by
  have htsum_en : ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) =
      dirichletEnergy f := (dirichletEnergy_eq_tsum hf).symm
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) := by
    let g : ℕ → NNReal := fun n ↦
      Real.toNNReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2)
    have hcoe_eq : (fun n : ℕ ↦ (g n : ℝ≥0∞)) =
        fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) := rfl
    have hcoe : (∑' n : ℕ, (g n : ℝ≥0∞)) ≠ ⊤ := by
      rw [hcoe_eq, htsum_en]
      exact hD
    have hgn : Summable (fun n : ℕ ↦ (g n : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
    refine hgn.congr fun n ↦ ?_
    exact Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
  have hof : ENNReal.ofReal (∑' n : ℕ, (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) =
      ENNReal.ofReal (dirichletIntegral f) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm, htsum_en,
      ofReal_dirichletIntegral_eq hf hD]
  have heq : ∑' n : ℕ, (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 = dirichletIntegral f :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n ↦ by positivity)
      (dirichletIntegral_nonneg f)).mp hof
  rw [← heq]
  exact hsumm.hasSum

/-- Iterated derivative of `z ↦ f (c * z)` at `0` when `f` is analytic at `0`. -/
private lemma iteratedDeriv_comp_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ f (c * z)) 0 = c ^ n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h1 : deriv (fun z ↦ f (c * z)) = fun z ↦ c * deriv f (c * z) := by
      ext z
      exact deriv_comp_mul_left c f z
    rw [iteratedDeriv_succ', h1, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ']
    ring

/-- Taylor coefficients of the radial dilation `z ↦ f (c * z)`. -/
theorem diskTaylorCoeff_comp_mul {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (c : ℂ) (n : ℕ) :
    diskTaylorCoeff (fun z ↦ f (c * z)) n = c ^ n * diskTaylorCoeff f n := by
  simp only [diskTaylorCoeff_def,
    iteratedDeriv_comp_mul_zero (hf 0 (mem_ball_self zero_lt_one)) c n]
  ring

private lemma analyticOnNhd_comp_real_mul {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ (fun z ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
  hf.comp (analyticOnNhd_const.mul analyticOnNhd_id) fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]

/-- For `f` analytic on `Metric.ball (0 : ℂ) 1` and `r ∈ [0, 1)`, the radial dilation
`z ↦ f ((r : ℂ) * z)` has finite Dirichlet energy. -/
theorem dirichletEnergy_comp_mul_lt_top {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    dirichletEnergy (fun z ↦ f ((r : ℂ) * z)) < ⊤ := by
  have hcomp := analyticOnNhd_comp_real_mul hf hr.1 hr.2
  rw [dirichletEnergy_eq_tsum hcomp]
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := by
    have h2 := summable_sq_mul_norm_sq_diskTaylorCoeff_mul_pow hf hr.1 hr.2
    refine h2.of_nonneg_of_le (fun n ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (pow_nonneg hr.1 (2 * n)))
      fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hnn : 0 ≤ ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) :=
        mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 (2 * n))
      calc
        (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)
            = (n : ℝ) * (‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := mul_assoc _ _ _
        _ ≤ (n : ℝ) ^ 2 * (‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) :=
              mul_le_mul_of_nonneg_right hsq hnn
        _ = (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) := (mul_assoc _ _ _).symm
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff (fun z ↦ f ((r : ℂ) * z)) n‖ ^ 2) =
        ENNReal.ofReal ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := fun n ↦ by
    rw [diskTaylorCoeff_comp_mul hf (r : ℂ) n, norm_mul, norm_pow,
      Complex.norm_of_nonneg hr.1, mul_pow, ← pow_mul, mul_comm n 2]
    ring_nf
  simp_rw [hterm]
  exact hsumm.tsum_ofReal_lt_top

/-- Power-series identity for the normalized Dirichlet integral of the radial dilation
`z ↦ f ((r : ℂ) * z)` (`r ∈ [0, 1)`). -/
theorem hasSum_dirichletIntegral_comp_mul {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      (dirichletIntegral (fun z ↦ f ((r : ℂ) * z))) := by
  have hcomp := analyticOnNhd_comp_real_mul hf hr.1 hr.2
  have hfin := (dirichletEnergy_comp_mul_lt_top hf hr).ne
  have hs := hasSum_dirichletIntegral hcomp hfin
  refine hs.congr_fun fun n ↦ ?_
  rw [diskTaylorCoeff_comp_mul hf (r : ℂ) n, norm_mul, norm_pow,
    Complex.norm_of_nonneg hr.1, mul_pow, ← pow_mul, mul_comm n 2]
  ring

/-- A function analytic on `Metric.closedBall (0 : ℂ) 1` has finite Dirichlet energy. -/
theorem dirichletEnergy_lt_top_of_analyticOnNhd_closedBall {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    dirichletEnergy f < ⊤ := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (closedBall (0 : ℂ) 1) :=
    (hf.deriv.continuousOn.norm).pow 2
  have hint : Integrable (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) diskAreaMeasure :=
    integrable_diskAreaMeasure_iff.mpr
      ((hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)
  rw [dirichletEnergy_def, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Power-series identity for the normalized Dirichlet integral of a function analytic on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem hasSum_dirichletIntegral_of_analyticOnNhd_closedBall {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) (dirichletIntegral f) :=
  hasSum_dirichletIntegral (hf.mono ball_subset_closedBall)
    (dirichletEnergy_lt_top_of_analyticOnNhd_closedBall hf).ne

/-- Positivity of `dirichletIntegral (fun z ↦ f (r * z))` for `r ∈ (0, 1)` when `f` is analytic
on `Metric.ball (0 : ℂ) 1`, non-identically-zero, and satisfies `f 0 = 0`. -/
theorem dirichletIntegral_comp_mul_pos {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < dirichletIntegral (fun z ↦ f ((r : ℂ) * z)) := by
  have hfin : analyticOrderAt f 0 ≠ ⊤ := analyticOrderAt_ne_top_of_not_eqOn_zero hf hne
  let m : ℕ := analyticOrderNatAt f 0
  have hm_ge : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
  have hord : analyticOrderAt f 0 = (m : ℕ∞) := (Nat.cast_analyticOrderNatAt hfin).symm
  have hcoeff_ne : diskTaylorCoeff f m ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have hterm_pos : 0 < (m : ℝ) * ‖diskTaylorCoeff f m‖ ^ 2 * r ^ (2 * m) :=
    mul_pos (mul_pos (by exact_mod_cast hm_ge) (sq_pos_of_pos (norm_pos_iff.mpr hcoeff_ne)))
      (pow_pos hr.1 (2 * m))
  have hsum := hasSum_dirichletIntegral_comp_mul hf ⟨hr.1.le, hr.2⟩
  exact hterm_pos.trans_le (hsum.summable.le_tsum m fun k _ ↦ by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _)) (pow_nonneg hr.1.le (2 * k)))
    |>.trans_eq hsum.tsum_eq

/-- Positivity of `dirichletIntegral f` when `f` has finite Dirichlet energy and vanishes to order
`m ≥ 1` at `0`. -/
theorem dirichletIntegral_pos_of_analyticOrderAt_eq {f : ℂ → ℂ} {m : ℕ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤)
    (hm : 1 ≤ m) (hord : analyticOrderAt f 0 = (m : ℕ∞)) :
    0 < dirichletIntegral f := by
  have hcoeff_ne : diskTaylorCoeff f m ≠ 0 := diskTaylorCoeff_ne_zero_of_analyticOrderAt hf hord
  have hterm_pos : 0 < (m : ℝ) * ‖diskTaylorCoeff f m‖ ^ 2 :=
    mul_pos (by exact_mod_cast hm) (sq_pos_of_pos (norm_pos_iff.mpr hcoeff_ne))
  have hsum := hasSum_dirichletIntegral hf hD
  exact (hterm_pos.trans_le (hsum.summable.le_tsum m fun k _ ↦ by positivity)).trans_eq hsum.tsum_eq

/-- Continuity of the normalized Dirichlet integral of radial dilations as `r → 1⁻`:
`dirichletIntegral (fun z ↦ f ((r : ℂ) * z)) → dirichletIntegral f`. -/
theorem tendsto_dirichletIntegral_comp_mul {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    Tendsto (fun r : ℝ ↦ dirichletIntegral (fun z ↦ f ((r : ℂ) * z)))
      (𝓝[<] (1 : ℝ)) (𝓝 (dirichletIntegral f)) := by
  have hsum_f := hasSum_dirichletIntegral hf hD
  have hdom : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' n : ℕ, (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence
      (𝓕 := 𝓝[<] (1 : ℝ))
      (f := fun (r : ℝ) (n : ℕ) ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      (g := fun (n : ℕ) ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2)
      (bound := fun (n : ℕ) ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2)
      hsum_f.summable ?_ ?_
    · intro n
      have hcont : Continuous (fun r : ℝ ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := by
        fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩ n
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1.le)
  rw [hsum_f.tsum_eq] at hdom
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  exact (hasSum_dirichletIntegral_comp_mul hf ⟨hr0.le, hr1⟩).tsum_eq

/-- Radial derivative identity for the Dirichlet integral of radial dilations:
`d/dr D(f(r·)) = (2 / r) * ∑' n, n ^ 2 * ‖a n‖ ^ 2 * r ^ (2 * n)` for `r ∈ (0, 1)`. -/
theorem hasDerivAt_dirichletIntegral_comp_mul {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ dirichletIntegral (fun z ↦ f ((s : ℂ) * z)))
      ((2 / r) * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) r := by
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2
  let g : ℕ → ℝ → ℝ := fun n s ↦ a n * s ^ (2 * n)
  let g' : ℕ → ℝ → ℝ := fun n s ↦ a n * ((2 * n : ℕ) : ℝ) * s ^ (2 * n - 1)
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith [hr.2]
  have hR0 : 0 < R := by dsimp [R]; linarith [hr.1]
  have hR1 : R < 1 := by dsimp [R]; linarith [hr.2]
  let u : ℕ → ℝ := fun n ↦ (2 * (n : ℝ)) * (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * R ^ (2 * n - 1)
  have hu : Summable u := by
    have hbase := summable_sq_mul_norm_sq_diskTaylorCoeff_mul_pow hf hR0.le hR1
    refine (hbase.mul_left (2 / R)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · have h2n : 1 ≤ 2 * n := by omega
      have hpow : R ^ (2 * n) = R * R ^ (2 * n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel h2n, pow_succ']
      dsimp [u]
      rw [hpow]
      have heq : (2 / R) * ((n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * (R * R ^ (2 * n - 1))) =
          (2 * (n : ℝ)) * (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * R ^ (2 * n - 1) := by
        field_simp [hR0.ne']
      exact heq.ge
  let t : Set ℝ := Ioo (0 : ℝ) R
  have htsum : HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, g n s) (∑' n : ℕ, g' n r) r := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨hr.1, hrR⟩ ?_
      ⟨hr.1, hrR⟩
    · intro n s _
      dsimp [g, g']
      exact ((hasDerivAt_pow (2 * n) s).const_mul (a n)).congr_deriv (by
        push_cast; ring)
    · intro n s hs
      dsimp [g', a, u]
      have hnn : 0 ≤ (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * ((2 * n : ℕ) : ℝ) * s ^ (2 * n - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
          (Nat.cast_nonneg _)) (pow_nonneg hs.1.le (2 * n - 1))
      rw [abs_of_nonneg hnn]
      have hpow : s ^ (2 * n - 1) ≤ R ^ (2 * n - 1) :=
        pow_le_pow_left₀ hs.1.le hs.2.le (2 * n - 1)
      calc
        (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * ((2 * n : ℕ) : ℝ) * s ^ (2 * n - 1)
            = (2 * (n : ℝ)) * (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * s ^ (2 * n - 1) := by
              push_cast; ring
        _ ≤ (2 * (n : ℝ)) * (n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2 * R ^ (2 * n - 1) := by
              gcongr
    · exact (hasSum_dirichletIntegral_comp_mul hf ⟨hr.1.le, hr.2⟩).summable
  have hcongr : (fun s : ℝ ↦ dirichletIntegral (fun z ↦ f ((s : ℂ) * z))) =ᶠ[𝓝 r]
      (fun s : ℝ ↦ ∑' n : ℕ, g n s) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact (hasSum_dirichletIntegral_comp_mul hf ⟨hs.1.le, hs.2⟩).tsum_eq.symm
  have hderiv_val : ∑' n : ℕ, g' n r =
      (2 / r) * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n) := by
    have hterm : ∀ n : ℕ, g' n r =
        (2 / r) * ((n : ℝ) ^ 2 * ‖diskTaylorCoeff f n‖ ^ 2 * r ^ (2 * n)) := fun n ↦ by
      dsimp [g', a]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h2n : 1 ≤ 2 * n := by omega
        have hpow : r ^ (2 * n) = r * r ^ (2 * n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel h2n, pow_succ']
        rw [hpow]
        push_cast
        field_simp [hr.1.ne']
    simp_rw [hterm, tsum_mul_left]
  rw [← hderiv_val]
  exact htsum.congr_of_eventuallyEq hcongr

end DirichletEnergy

/-! ### 3. Radial Boundary Value, Fatou's Theorem, Chang--Marshall Functional & Dilation -/

section BoundaryAndChangMarshall

/-- Radial boundary value of `f : ℂ → ℂ` at `z : ℂ`:
`limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * z))`. -/
def radialBoundaryValue (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * z))

/-- Definitional expansion of `Complex.radialBoundaryValue`. -/
theorem radialBoundaryValue_def (f : ℂ → ℂ) (z : ℂ) :
    radialBoundaryValue f z = limUnder (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ f ((r : ℂ) * z)) :=
  rfl

/-- Congruence of `Complex.radialBoundaryValue` at boundary points `z ∈ Metric.sphere (0 : ℂ) 1`
under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem radialBoundaryValue_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    radialBoundaryValue f z = radialBoundaryValue g z := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hev : (fun r : ℝ ↦ f ((r : ℂ) * z)) =ᶠ[𝓝[<] (1 : ℝ)] (fun r : ℝ ↦ g ((r : ℂ) * z)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, hz1, mul_one]
      exact hr1
    exact hfg hmem
  simp only [radialBoundaryValue_def, limUnder, Filter.map_congr hev]

/-- For `f` continuous on `Metric.closedBall (0 : ℂ) 1`, the radial boundary value at every point
of `Metric.sphere (0 : ℂ) 1` equals `f z`. -/
theorem radialBoundaryValue_eq_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    radialBoundaryValue f z = f z := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, (r : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun r hr ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1, hz1, mul_one]
    exact hr.2
  have hc_lin : Continuous (fun r : ℝ ↦ (r : ℂ) * z) :=
    Complex.continuous_ofReal.mul continuous_const
  have hfc : ContinuousWithinAt (fun r : ℝ ↦ f ((r : ℂ) * z)) (Icc (0 : ℝ) 1) 1 :=
    ContinuousWithinAt.comp (f := fun r : ℝ ↦ (r : ℂ) * z) (g := f)
      (by simpa [one_mul] using hf z (sphere_subset_closedBall hz))
      hc_lin.continuousWithinAt hmem
  have ht : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (f z)) := by
    have hlt : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ⟨hr.1.le, hr.2.le⟩)
    simpa only [Complex.ofReal_one, one_mul] using hfc.tendsto.mono_left hlt
  exact ht.limUnder_eq

private lemma ae_tendsto_Ioc_of_dirichlet {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCircleParam θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (radialBoundaryValue f (unitCircleParam θ))) := by
  have hfin : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 ≠ ⊤ := by
    have hpi_ne : ENNReal.ofReal Real.pi⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
    have hden : dirichletEnergy f = ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 := by
      rw [dirichletEnergy_def, diskAreaMeasure_def, lintegral_smul_measure, smul_eq_mul]
      congr 1
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    intro htop
    rw [hden, htop, ENNReal.mul_top hpi_ne] at hD
    exact hD rfl
  have hae := TauCeti.ae_exists_tendsto_circleMap_of_lintegral_enorm_deriv_sq_ne_top
    hf.differentiableOn zero_lt_one hfin
  filter_upwards [ae_restrict_of_ae hae] with θ ⟨L, hL⟩
  have hL' : Tendsto (fun r : ℝ ↦ f ((r : ℂ) * unitCircleParam θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    refine hL.congr fun r ↦ ?_
    rw [unitCircleParam_eq_circleMap θ, circleMap, circleMap, zero_add, zero_add,
      Complex.ofReal_one, one_mul]
  rwa [← hL'.limUnder_eq] at hL'

private def unitCircleArg' (z : ℂ) : ℝ :=
  if Complex.arg z ≤ 0 then Complex.arg z + 2 * Real.pi else Complex.arg z

private lemma measurable_unitCircleArg' : Measurable unitCircleArg' :=
  Measurable.ite (measurableSet_le measurable_arg measurable_const)
    (measurable_arg.add measurable_const) measurable_arg

private lemma unitCircleArg'_param {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * Real.pi)) :
    unitCircleArg' (unitCircleParam θ) = θ := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · have harg : Complex.arg (unitCircleParam θ) = θ := by
      rw [unitCircleParam_def, mul_comm, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩]
    simp [unitCircleArg', harg, not_le.mpr hθ.1]
  · have harg : Complex.arg (unitCircleParam θ) = θ - 2 * Real.pi := by
      rw [unitCircleParam_def, mul_comm,
        show (θ : ℂ) * I = ((θ - 2 * Real.pi : ℝ) : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
        exp_add, exp_two_pi_mul_I, mul_one, arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith, by linarith [hθ.2]⟩]
    simp [unitCircleArg', harg, show θ - 2 * Real.pi ≤ 0 by linarith [hθ.2]]

/-- **Fatou radial limit theorem for finite Dirichlet energy**: if `f` is analytic on
`Metric.ball (0 : ℂ) 1` and `dirichletEnergy f ≠ ⊤`, then at `unitCircleMeasure`-a.e. `z`,
`f ((r : ℂ) * z) → radialBoundaryValue f z` as `r → 1⁻`. -/
theorem ae_tendsto_radialBoundaryValue {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    ∀ᵐ z ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ f ((r : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (radialBoundaryValue f z)) := by
  have hae_θ := ae_tendsto_Ioc_of_dirichlet hf hD
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_θ)
  let S : Set ℂ := unitCircleArg' ⁻¹' (N ∩ Ioc 0 (2 * Real.pi)) ∪ unitCircleSetᶜ
  have hS_meas : MeasurableSet S :=
    (measurable_unitCircleArg' (hN_meas.inter measurableSet_Ioc)).union
      measurableSet_unitCircleSet.compl
  have hsub : {z : ℂ | ¬ Tendsto (fun r : ℝ ↦ f ((r : ℂ) * z)) (𝓝[<] (1 : ℝ))
      (𝓝 (radialBoundaryValue f z))} ⊆ S := fun z hz ↦ by
    by_cases hm : z ∈ unitCircleSet
    · obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap 0 1 '' Ioc 0 (2 * Real.pi) := by
        rw [image_circleMap_Ioc, abs_one]
        exact hm
      rw [← unitCircleParam_eq_circleMap θ] at hz ⊢
      refine Or.inl ⟨?_, ?_⟩
      · rw [unitCircleArg'_param hθ]
        exact hN_sub hz
      · rw [unitCircleArg'_param hθ]
        exact hθ
    · exact Or.inr hm
  have hS0 : unitCircleMeasure S = 0 := by
    rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_unitCircleParam hS_meas,
      Measure.restrict_apply (measurable_unitCircleParam hS_meas),
      show unitCircleParam ⁻¹' S ∩ Ioc 0 (2 * Real.pi) = N ∩ Ioc 0 (2 * Real.pi) by
        ext θ
        simp only [S, mem_inter_iff, mem_preimage, mem_union, mem_compl_iff,
          unitCircleParam_mem_unitCircleSet, not_true_eq_false, or_false]
        exact ⟨fun ⟨h1, h2⟩ ↦ by rwa [unitCircleArg'_param h2] at h1,
          fun ⟨h1, h2⟩ ↦ ⟨by rw [unitCircleArg'_param h2]; exact ⟨h1, h2⟩, h2⟩⟩,
      ← Measure.restrict_apply hN_meas, hN_zero, mul_zero]
  exact ae_iff.mpr (measure_mono_null hsub hS0)

/-- **Fatou radial limit theorem for finite Dirichlet energy**: if `f` is analytic on
`Metric.ball (0 : ℂ) 1` and `dirichletEnergy f ≠ ⊤`, then `radialBoundaryValue f` is
`AEStronglyMeasurable` with respect to `Complex.unitCircleMeasure`. -/
theorem aestronglyMeasurable_radialBoundaryValue {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) :
    AEStronglyMeasurable (radialBoundaryValue f) unitCircleMeasure := by
  refine aestronglyMeasurable_unitCircleMeasure_iff.mpr ?_
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_mem : ∀ n : ℕ, rseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    dsimp [rseq]
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < n + 2),
      one_div_le_one_div_of_le zero_lt_two h2]
  have hrseq_tendsto : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrseq_mem n).2⟩
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rseq] using tendsto_const_nhds.sub hdiv
  have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
      (fun θ : ℝ ↦ f ((rseq n : ℂ) * unitCircleParam θ)) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    fun n ↦ by
      have hcont : Continuous (fun θ : ℝ ↦ f ((rseq n : ℂ) * unitCircleParam θ)) :=
        hf.continuousOn.comp_continuous (continuous_const.mul continuous_unitCircleParam)
          fun θ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrseq_mem n).1.le,
              norm_unitCircleParam, mul_one]
            exact (hrseq_mem n).2
      exact hcont.aestronglyMeasurable
  have hae_lim : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * Real.pi))),
      Tendsto (fun n : ℕ ↦ f ((rseq n : ℂ) * unitCircleParam θ)) atTop
        (𝓝 (radialBoundaryValue f (unitCircleParam θ))) :=
    (ae_tendsto_Ioc_of_dirichlet hf hD).mono fun _ hθ ↦ hθ.comp hrseq_tendsto
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_n hae_lim

/-- Lebesgue integral of `exp (‖radialBoundaryValue f z‖ ^ 2)` against
`Complex.unitCircleMeasure`. -/
def changMarshallLIntegral (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (‖radialBoundaryValue f z‖ ^ 2)) ∂unitCircleMeasure

/-- Chang--Marshall exponential functional
`J(f) = (2π)⁻¹ ∫₀^{2π} exp(|f(e^{iθ})|²) dθ`. -/
def changMarshallFunctional (f : ℂ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (‖radialBoundaryValue f (unitCircleParam θ)‖ ^ 2)

/-- Definitional expansion of `Complex.changMarshallLIntegral`. -/
theorem changMarshallLIntegral_def (f : ℂ → ℂ) :
    changMarshallLIntegral f =
      ∫⁻ z, ENNReal.ofReal (Real.exp (‖radialBoundaryValue f z‖ ^ 2)) ∂unitCircleMeasure :=
  rfl

/-- Definitional expansion of `Complex.changMarshallFunctional`. -/
theorem changMarshallFunctional_def (f : ℂ → ℂ) :
    changMarshallFunctional f = (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (‖radialBoundaryValue f (unitCircleParam θ)‖ ^ 2) :=
  rfl

/-- Equivalence between `Complex.changMarshallFunctional` and the Bochner integral against
`Complex.unitCircleMeasure`. -/
theorem changMarshallFunctional_eq_integral_unitCircleMeasure (f : ℂ → ℂ) :
    changMarshallFunctional f =
      ∫ z, Real.exp (‖radialBoundaryValue f z‖ ^ 2) ∂unitCircleMeasure := by
  simpa only [changMarshallFunctional_def, smul_eq_mul] using
    (integral_unitCircleMeasure_eq (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2))).symm

/-- Congruence of `Complex.changMarshallLIntegral` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem changMarshallLIntegral_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    changMarshallLIntegral f = changMarshallLIntegral g := by
  refine lintegral_congr_ae (ae_mem_unitCircleSet.mono fun z hz ↦ ?_)
  have hz' : z ∈ sphere (0 : ℂ) 1 := hz
  dsimp only
  rw [radialBoundaryValue_congr hfg hz']

/-- Congruence of `Complex.changMarshallFunctional` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem changMarshallFunctional_congr {f g : ℂ → ℂ} (hfg : Set.EqOn f g (ball (0 : ℂ) 1)) :
    changMarshallFunctional f = changMarshallFunctional g := by
  rw [changMarshallFunctional_eq_integral_unitCircleMeasure,
    changMarshallFunctional_eq_integral_unitCircleMeasure]
  refine integral_congr_ae (ae_mem_unitCircleSet.mono fun z hz ↦ ?_)
  have hz' : z ∈ sphere (0 : ℂ) 1 := hz
  dsimp only
  rw [radialBoundaryValue_congr hfg hz']

/-- For `f` continuous on `Metric.closedBall (0 : ℂ) 1`, `changMarshallFunctional f` computes
the boundary integral directly from `f`. -/
theorem changMarshallFunctional_eq_of_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    changMarshallFunctional f =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (‖f (unitCircleParam θ)‖ ^ 2) := by
  rw [changMarshallFunctional_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [radialBoundaryValue_eq_of_continuousOn_closedBall hf (unitCircleParam_mem_unitCircleSet θ)]

/-- Exact value of `changMarshallFunctional` on monomials `z ↦ c * z ^ m`. -/
theorem changMarshallFunctional_const_mul_pow (c : ℂ) (m : ℕ) :
    changMarshallFunctional (fun z ↦ c * z ^ m) = Real.exp (‖c‖ ^ 2) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ c * z ^ m) (closedBall (0 : ℂ) 1) := by fun_prop
  rw [changMarshallFunctional_eq_of_continuousOn_closedBall hcont]
  have hnorm : ∀ θ : ℝ, Real.exp (‖c * unitCircleParam θ ^ m‖ ^ 2) = Real.exp (‖c‖ ^ 2) :=
    fun θ ↦ by
      rw [norm_mul, norm_pow, norm_unitCircleParam, one_pow, mul_one]
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- If `radialBoundaryValue f` is `AEStronglyMeasurable` against `unitCircleMeasure` and
`changMarshallLIntegral f ≠ ⊤`, then `z ↦ exp (‖radialBoundaryValue f z‖ ^ 2)` is integrable
against `unitCircleMeasure` and on `(0, 2π]`, `ENNReal.ofReal (changMarshallFunctional f) =
changMarshallLIntegral f`, and `1 ≤ changMarshallFunctional f`. -/
theorem integrableOn_and_ofReal_changMarshallFunctional_eq {f : ℂ → ℂ}
    (hsm : AEStronglyMeasurable (radialBoundaryValue f) unitCircleMeasure)
    (hfin : changMarshallLIntegral f ≠ ⊤) :
    Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure ∧
      IntegrableOn (fun θ : ℝ ↦ Real.exp (‖radialBoundaryValue f (unitCircleParam θ)‖ ^ 2))
        (Ioc 0 (2 * Real.pi)) volume ∧
      ENNReal.ofReal (changMarshallFunctional f) = changMarshallLIntegral f ∧
      1 ≤ changMarshallFunctional f := by
  have hsm_exp : AEStronglyMeasurable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2))
      unitCircleMeasure :=
    (Real.continuous_exp.comp (continuous_pow 2)).comp_aestronglyMeasurable hsm.norm
  have hfin_int : HasFiniteIntegral (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2))
      unitCircleMeasure := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact lt_top_iff_ne_top.mpr hfin
  have hint : Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure :=
    ⟨hsm_exp, hfin_int⟩
  have hint_ioc : IntegrableOn
      (fun θ : ℝ ↦ Real.exp (‖radialBoundaryValue f (unitCircleParam θ)‖ ^ 2))
      (Ioc 0 (2 * Real.pi)) volume :=
    integrable_unitCircleMeasure_iff.mp hint
  have hof : ENNReal.ofReal (changMarshallFunctional f) = changMarshallLIntegral f := by
    rw [changMarshallFunctional_eq_integral_unitCircleMeasure, changMarshallLIntegral_def]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hge1 : 1 ≤ changMarshallFunctional f := by
    rw [changMarshallFunctional_eq_integral_unitCircleMeasure]
    have hconst : ∫ _z : ℂ, (1 : ℝ) ∂unitCircleMeasure = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real,
        isProbabilityMeasure_unitCircleMeasure.measure_univ, ENNReal.toReal_one]
    have hint1 : Integrable (fun _z : ℂ ↦ (1 : ℝ)) unitCircleMeasure :=
      ⟨aestronglyMeasurable_const, by
        rw [hasFiniteIntegral_const_iff]
        exact Or.inr
          ⟨by rw [isProbabilityMeasure_unitCircleMeasure.measure_univ]; exact ENNReal.one_lt_top⟩⟩
    calc
      (1 : ℝ) = ∫ _z : ℂ, (1 : ℝ) ∂unitCircleMeasure := hconst.symm
      _ ≤ ∫ z, Real.exp (‖radialBoundaryValue f z‖ ^ 2) ∂unitCircleMeasure :=
            integral_mono hint1 hint fun z ↦ Real.one_le_exp (sq_nonneg _)
  exact ⟨hint, hint_ioc, hof, hge1⟩

/-- Normalized radial dilation of `f` at radius `r`:
`g_r(z) = f(r z) / √(D(f(r·)))`. -/
def normalizedRadialDilation (f : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  f ((r : ℂ) * z) / ((Real.sqrt (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) : ℝ) : ℂ)

/-- Definitional expansion of `Complex.normalizedRadialDilation`. -/
theorem normalizedRadialDilation_def (f : ℂ → ℂ) (r : ℝ) (z : ℂ) :
    normalizedRadialDilation f r z =
      f ((r : ℂ) * z) / ((Real.sqrt (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) : ℝ) : ℂ) :=
  rfl

/-- For `f` analytic on `Metric.ball (0 : ℂ) 1` and `r ∈ (0, 1)`, `normalizedRadialDilation f r`
is analytic on `Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (normalizedRadialDilation f r) (closedBall (0 : ℂ) 1) := by
  have hmaps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    calc
      r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz1 hr.1.le
      _ = r := mul_one r
      _ < 1 := hr.2
  have hcomp : AnalyticOnNhd ℂ (fun z : ℂ ↦ f ((r : ℂ) * z)) (closedBall (0 : ℂ) 1) :=
    hf.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps
  intro z hz
  have hfun : normalizedRadialDilation f r =
      fun w : ℂ ↦ f ((r : ℂ) * w) *
        ((Real.sqrt (dirichletIntegral (fun u ↦ f ((r : ℂ) * u))) : ℝ) : ℂ)⁻¹ := by
    ext w
    rw [normalizedRadialDilation_def, div_eq_mul_inv]
  rw [hfun]
  exact (hcomp z hz).mul analyticAt_const

/-- If `f 0 = 0`, then `normalizedRadialDilation f r 0 = 0`. -/
theorem normalizedRadialDilation_zero {f : ℂ → ℂ} (hf0 : f 0 = 0) (r : ℝ) :
    normalizedRadialDilation f r 0 = 0 := by
  simp [normalizedRadialDilation_def, hf0]

/-- Normalization of the Dirichlet integral: for `f` analytic on `Metric.ball (0 : ℂ) 1` not
identically zero, with `f 0 = 0`, and `r ∈ (0, 1)`,
`dirichletIntegral (normalizedRadialDilation f r) = 1`. -/
theorem dirichletIntegral_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    dirichletIntegral (normalizedRadialDilation f r) = 1 := by
  set D : ℝ := dirichletIntegral (fun w ↦ f ((r : ℂ) * w))
  have hD_pos : 0 < D := dirichletIntegral_comp_mul_pos hf hne hf0 hr
  have hfun : normalizedRadialDilation f r =
      fun z ↦ (((Real.sqrt D : ℝ)⁻¹ : ℝ) : ℂ) * f ((r : ℂ) * z) := by
    ext z
    rw [normalizedRadialDilation_def, div_eq_mul_inv, mul_comm]
    push_cast
    rfl
  rw [hfun, dirichletIntegral_const_mul,
    Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg D)),
    inv_pow, Real.sq_sqrt hD_pos.le, inv_mul_cancel₀ hD_pos.ne']

/-- Normalization of the Dirichlet energy: for `f` analytic on `Metric.ball (0 : ℂ) 1` not
identically zero, with `f 0 = 0`, and `r ∈ (0, 1)`,
`dirichletEnergy (normalizedRadialDilation f r) = 1`. -/
theorem dirichletEnergy_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    dirichletEnergy (normalizedRadialDilation f r) = 1 := by
  have han : AnalyticOnNhd ℂ (normalizedRadialDilation f r) (closedBall (0 : ℂ) 1) :=
    analyticOnNhd_normalizedRadialDilation hf hr
  have hfin : dirichletEnergy (normalizedRadialDilation f r) ≠ ⊤ :=
    (dirichletEnergy_lt_top_of_analyticOnNhd_closedBall han).ne
  exact (dirichletEnergy_eq_one_iff (han.mono ball_subset_closedBall)).mpr
    ⟨hfin, dirichletIntegral_normalizedRadialDilation hf hne hf0 hr⟩

end BoundaryAndChangMarshall

end Complex
