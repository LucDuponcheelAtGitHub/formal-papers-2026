module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v1),
   https://arxiv.org/abs/2602.22501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.PeriodicRodBoundary
public import Papers.arxiv_2602_22501.StationaryData

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Periodic Two-Horizon Static Data and Joint Non-Vacuity Witness

Constructs the static periodic two-horizon Weyl potential `periodicTwoHorizonSigma`
($\sigma = -u_{\mathrm{PS}}$ where $u_{\mathrm{PS}} = u_{\mathrm{PS}}^- + u_{\mathrm{PS}}^+$ in
`Eq. (38)`, `:502-516`, with $L = 8$, centers $z_0 = -2, z_1 = 2$, half-lengths
$m_0 = m_1 = 1$), together with its quadrature metric function `periodicTwoHorizonQ` and horizon
boundary conformal limit `periodicTwoHorizonGammaH`.

Proves that `(periodicTwoHorizonSigma, 0, periodicTwoHorizonQ)` solves `IsReducedEinsteinOn`,
`IsPeriodicStationaryAxisymmetric` on `periodicHorizonsTwoWitness` with integrable
$\exp(\gamma_H)$ and equal horizon areas, uniform large-$\rho$ asymptotic
`-(1) * log ρ + O(1)`, and $z$-evenness around $0$ and every lifted horizon center
`cyclicCenter periodicHorizonsTwoWitness k`, witnessing joint inhabitation of all standing
hypotheses in `StationaryData.lean` and `NoStruts.lean`.

## Main declarations

* `Papers.arxiv_2602_22501.periodicTwoHorizonSigma`: explicit static periodic two-horizon Weyl
  potential on $\mathbb{R} \times \mathbb{R}$.
* `Papers.arxiv_2602_22501.periodicTwoHorizonQ`: exact rectangular quadrature function $q$
  anchored at $(1, 0)$ with $\lim_{\rho \to 0^+} q(\rho, z) = 0$ on $(-1, 1)$.
* `Papers.arxiv_2602_22501.periodicTwoHorizonGammaH`,
  `intervalIntegrable_exp_periodicTwoHorizonGammaH`, `horizonArea_periodicTwoHorizonGammaH_pos`:
  horizon limit of `wlpGamma q σ` on $H_0 = (-3, -1)$ and $H_1 = (1, 3)$, integrability of
  $e^{\gamma_H}$, positivity, and equal horizon areas.
* `Papers.arxiv_2602_22501.stationary_two_horizon_nonvacuity`: joint non-vacuity witness for
  `IsPeriodicStationaryAxisymmetric`, `IsReducedEinsteinOn`, and $z$-even center symmetries.

## Source correspondence

* `double_periodic_Kerr.tex:225-251`: concrete two-horizon data.
* `double_periodic_Kerr.tex:502-516`: double periodic Schwarzschild solution
  $u_{\mathrm{PS}} = u_{\mathrm{PS}}^- + u_{\mathrm{PS}}^+$ ($\sigma = -u_{\mathrm{PS}}$) and
  logarithmic large-$\rho$ falloff.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Double Periodic Schwarzschild Potential: Symmetries, PDE, and Asymptotics -/

section TwoHorizonSigma

/-- Explicit static periodic two-horizon Weyl potential (`Eq. (38)`, `:502-512`) with period
$L = 8$, centers $z_0 = -2, z_1 = 2$, and half-lengths $m_0 = m_1 = 1$, extended by $0$ on
$\{\rho \le 0\}$ for total symmetry convenience. -/
def periodicTwoHorizonSigma (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ 0 then 0 else periodicRod 8 1 (p.1, p.2 + 2) + periodicRod 8 1 (p.1, p.2 - 2)

theorem periodicTwoHorizonSigma_apply {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    periodicTwoHorizonSigma p =
      periodicRod 8 1 (p.1, p.2 + 2) + periodicRod 8 1 (p.1, p.2 - 2) := by
  have hp0 : 0 < p.1 := hp
  simp [periodicTwoHorizonSigma, hp0.not_ge]

theorem periodicTwoHorizonSigma_add_period (ρ z : ℝ) :
    periodicTwoHorizonSigma (ρ, z + 8) = periodicTwoHorizonSigma (ρ, z) := by
  by_cases hρ : ρ ≤ 0
  · simp [periodicTwoHorizonSigma, hρ]
  · have hρ0 : 0 < ρ := lt_of_not_ge hρ
    rw [periodicTwoHorizonSigma_apply hρ0, periodicTwoHorizonSigma_apply hρ0]
    dsimp only
    rw [show z + 8 + 2 = (z + 2) + 8 by ring, show z + 8 - 2 = (z - 2) + 8 by ring,
      periodicRod_add_period (by norm_num) one_pos hρ0,
      periodicRod_add_period (by norm_num) one_pos hρ0]

theorem periodicTwoHorizonSigma_add_int_period (ρ : ℝ) (k : ℤ) (z : ℝ) :
    periodicTwoHorizonSigma (ρ, z + (k : ℝ) * 8) = periodicTwoHorizonSigma (ρ, z) := by
  by_cases hρ : ρ ≤ 0
  · simp [periodicTwoHorizonSigma, hρ]
  · have hρ0 : 0 < ρ := lt_of_not_ge hρ
    rw [periodicTwoHorizonSigma_apply hρ0, periodicTwoHorizonSigma_apply hρ0]
    dsimp only
    rw [show z + (k : ℝ) * 8 + 2 = (z + 2) + (k : ℝ) * 8 by ring,
      show z + (k : ℝ) * 8 - 2 = (z - 2) + (k : ℝ) * 8 by ring,
      periodicRod_add_int_period (by norm_num) one_pos hρ0 k,
      periodicRod_add_int_period (by norm_num) one_pos hρ0 k]

theorem isZEvenAt_periodicTwoHorizonSigma_zero : IsZEvenAt periodicTwoHorizonSigma 0 := by
  rw [isZEvenAt_def]
  intro ρ δ
  by_cases hρ : ρ ≤ 0
  · simp [periodicTwoHorizonSigma, hρ]
  · have hρ0 : 0 < ρ := lt_of_not_ge hρ
    rw [periodicTwoHorizonSigma_apply hρ0, periodicTwoHorizonSigma_apply hρ0]
    dsimp only
    have h1 : periodicRod 8 1 (ρ, 0 + δ + 2) = periodicRod 8 1 (ρ, 0 - δ - 2) := by
      rw [show 0 - δ - 2 = -(0 + δ + 2) by ring, periodicRod_neg_z hρ0]
    have h2 : periodicRod 8 1 (ρ, 0 + δ - 2) = periodicRod 8 1 (ρ, 0 - δ + 2) := by
      rw [show 0 + δ - 2 = -(0 - δ + 2) by ring, periodicRod_neg_z hρ0]
    rw [h1, h2, add_comm]

theorem isZEvenAt_periodicTwoHorizonSigma_neg_two : IsZEvenAt periodicTwoHorizonSigma (-2) := by
  rw [isZEvenAt_def]
  intro ρ δ
  by_cases hρ : ρ ≤ 0
  · simp [periodicTwoHorizonSigma, hρ]
  · have hρ0 : 0 < ρ := lt_of_not_ge hρ
    rw [periodicTwoHorizonSigma_apply hρ0, periodicTwoHorizonSigma_apply hρ0]
    dsimp only
    have h1 : periodicRod 8 1 (ρ, -2 + δ + 2) = periodicRod 8 1 (ρ, -2 - δ + 2) := by
      rw [show -2 + δ + 2 = δ by ring, show -2 - δ + 2 = -δ by ring, periodicRod_neg_z hρ0]
    have h2 : periodicRod 8 1 (ρ, -2 + δ - 2) = periodicRod 8 1 (ρ, -2 - δ - 2) := by
      rw [show -2 + δ - 2 = δ - 4 by ring, show -2 - δ - 2 = -(δ - 4) - 8 by ring,
        show -(δ - 4) - 8 = -(δ - 4) + (-1 : ℤ) * 8 by push_cast; ring,
        periodicRod_add_int_period (by norm_num) one_pos hρ0 (-1), periodicRod_neg_z hρ0]
    rw [h1, h2]

theorem isZEvenAt_periodicTwoHorizonSigma_two : IsZEvenAt periodicTwoHorizonSigma 2 := by
  rw [isZEvenAt_def]
  intro ρ δ
  by_cases hρ : ρ ≤ 0
  · simp [periodicTwoHorizonSigma, hρ]
  · have hρ0 : 0 < ρ := lt_of_not_ge hρ
    rw [periodicTwoHorizonSigma_apply hρ0, periodicTwoHorizonSigma_apply hρ0]
    dsimp only
    have h1 : periodicRod 8 1 (ρ, 2 + δ + 2) = periodicRod 8 1 (ρ, 2 - δ + 2) := by
      rw [show 2 + δ + 2 = 4 + δ by ring, show 2 - δ + 2 = 8 - (4 + δ) by ring,
        periodicRod_reflect_half (by norm_num) one_pos hρ0]
    have h2 : periodicRod 8 1 (ρ, 2 + δ - 2) = periodicRod 8 1 (ρ, 2 - δ - 2) := by
      rw [show 2 + δ - 2 = δ by ring, show 2 - δ - 2 = -δ by ring, periodicRod_neg_z hρ0]
    rw [h1, h2]

theorem isZEvenAt_periodicTwoHorizonSigma_cyclicCenter (k : ℤ) :
    IsZEvenAt periodicTwoHorizonSigma (cyclicCenter periodicHorizonsTwoWitness k) := by
  have hN : (0 : ℤ) < 2 := by norm_num
  set r : ℤ := k % 2
  set q : ℤ := k / 2
  have hr0 : 0 ≤ r := Int.emod_nonneg k hN.ne'
  have hr2 : r < 2 := Int.emod_lt_of_pos k hN
  have hper_even : ∀ z₀ : ℝ, IsZEvenAt periodicTwoHorizonSigma z₀ →
      IsZEvenAt periodicTwoHorizonSigma (z₀ + (q : ℝ) * 8) := fun z₀ hz₀ ↦ by
    rw [isZEvenAt_def] at hz₀ ⊢
    intro ρ' δ'
    rw [show z₀ + (q : ℝ) * 8 + δ' = (z₀ + δ') + (q : ℝ) * 8 by ring,
      show z₀ + (q : ℝ) * 8 - δ' = (z₀ - δ') + (q : ℝ) * 8 by ring,
      periodicTwoHorizonSigma_add_int_period, periodicTwoHorizonSigma_add_int_period, hz₀ ρ' δ']
  rcases show r = 0 ∨ r = 1 by omega with hr | hr
  · rw [cyclicCenter_periodicHorizons_two_witness_even hr]
    exact hper_even (-2) isZEvenAt_periodicTwoHorizonSigma_neg_two
  · rw [cyclicCenter_periodicHorizons_two_witness_odd hr]
    exact hper_even 2 isZEvenAt_periodicTwoHorizonSigma_two

private def rawTwoHorizonSigma (p : ℝ × ℝ) : ℝ :=
  periodicRod 8 1 (p.1, p.2 + 2) + periodicRod 8 1 (p.1, p.2 - 2)

private lemma eqOn_periodicTwoHorizonSigma_raw :
    EqOn periodicTwoHorizonSigma rawTwoHorizonSigma meridionalHalfPlane :=
  fun _ hp ↦ periodicTwoHorizonSigma_apply hp

theorem contDiffOn_periodicTwoHorizonSigma :
    ContDiffOn ℝ 2 periodicTwoHorizonSigma meridionalHalfPlane := by
  have hrod := contDiffOn_periodicRod (L := 8) (m := 1) (by norm_num) one_pos
  have h1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 + 2))
      meridionalHalfPlane :=
    hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
      fun p hp ↦ hp
  have h2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 - 2))
      meridionalHalfPlane :=
    hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
      fun p hp ↦ hp
  exact (h1.add h2).congr fun p hp ↦ eqOn_periodicTwoHorizonSigma_raw hp

theorem partialRho_periodicTwoHorizonSigma {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho periodicTwoHorizonSigma p =
      partialRho (periodicRod 8 1) (p.1, p.2 + 2) +
        partialRho (periodicRod 8 1) (p.1, p.2 - 2) := by
  rw [partialRho_congr_open isOpen_meridionalHalfPlane eqOn_periodicTwoHorizonSigma_raw hp,
    partialRho_def]
  have hrod := contDiffOn_periodicRod (L := 8) (m := 1) (by norm_num) one_pos
  have d1 := hrod.differentiableAt_fst isOpen_meridionalHalfPlane (by norm_num)
    (show (p.1, p.2 + 2) ∈ meridionalHalfPlane from hp)
  have d2 := hrod.differentiableAt_fst isOpen_meridionalHalfPlane (by norm_num)
    (show (p.1, p.2 - 2) ∈ meridionalHalfPlane from hp)
  exact deriv_fun_add d1 d2

theorem partialZ_periodicTwoHorizonSigma {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ periodicTwoHorizonSigma p =
      partialZ (periodicRod 8 1) (p.1, p.2 + 2) +
        partialZ (periodicRod 8 1) (p.1, p.2 - 2) := by
  rw [partialZ_congr_open isOpen_meridionalHalfPlane eqOn_periodicTwoHorizonSigma_raw hp,
    partialZ_def]
  have hrod := contDiffOn_periodicRod (L := 8) (m := 1) (by norm_num) one_pos
  have hrod_diff := hrod.differentiableOn (by norm_num)
  have d1 : DifferentiableAt ℝ (fun z ↦ periodicRod 8 1 (p.1, z + 2)) p.2 :=
    (hrod_diff.differentiableAt (isOpen_meridionalHalfPlane.mem_nhds
      (show (p.1, p.2 + 2) ∈ meridionalHalfPlane from hp))).comp p.2
      ((differentiableAt_const p.1).prodMk
        ((differentiableAt_id : DifferentiableAt ℝ (fun z : ℝ ↦ z) p.2).add_const (2 : ℝ)))
  have d2 : DifferentiableAt ℝ (fun z ↦ periodicRod 8 1 (p.1, z - 2)) p.2 :=
    (hrod_diff.differentiableAt (isOpen_meridionalHalfPlane.mem_nhds
      (show (p.1, p.2 - 2) ∈ meridionalHalfPlane from hp))).comp p.2
      ((differentiableAt_const p.1).prodMk
        ((differentiableAt_id : DifferentiableAt ℝ (fun z : ℝ ↦ z) p.2).sub_const (2 : ℝ)))
  have hraw_fn : (fun z ↦ rawTwoHorizonSigma (p.1, z)) =
      fun z ↦ periodicRod 8 1 (p.1, z + 2) + periodicRod 8 1 (p.1, z - 2) := rfl
  rw [hraw_fn, deriv_fun_add d1 d2]
  have hz1 : deriv (fun z ↦ periodicRod 8 1 (p.1, z + 2)) p.2 =
      partialZ (periodicRod 8 1) (p.1, p.2 + 2) :=
    deriv_comp_add_const (fun z ↦ periodicRod 8 1 (p.1, z)) 2 p.2
  have hz2 : deriv (fun z ↦ periodicRod 8 1 (p.1, z - 2)) p.2 =
      partialZ (periodicRod 8 1) (p.1, p.2 - 2) :=
    deriv_comp_sub_const (fun z ↦ periodicRod 8 1 (p.1, z)) 2 p.2
  rw [hz1, hz2]

theorem isAxisymmetricHarmonicOn_periodicTwoHorizonSigma :
    IsAxisymmetricHarmonicOn periodicTwoHorizonSigma meridionalHalfPlane := by
  have hrod := contDiffOn_periodicRod (L := 8) (m := 1) (by norm_num) one_pos
  have hharm := isAxisymmetricHarmonicOn_periodicRod (L := 8) (m := 1) (by norm_num) one_pos
  have h1 : IsAxisymmetricHarmonicOn (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 + 2))
      meridionalHalfPlane := by
    intro p hp
    have htr := (hharm.translateZ (-2)) p (by simpa [sub_neg_eq_add] using hp)
    simpa [sub_neg_eq_add] using htr
  have h2 : IsAxisymmetricHarmonicOn (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 - 2))
      meridionalHalfPlane := fun p hp ↦ (hharm.translateZ 2) p hp
  have hcd1 : ∀ p ∈ meridionalHalfPlane,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 + 2)) p := fun p hp ↦
    ((hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
      fun q hq ↦ hq).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
  have hcd2 : ∀ p ∈ meridionalHalfPlane,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ periodicRod 8 1 (p.1, p.2 - 2)) p := fun p hp ↦
    ((hrod.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
      fun q hq ↦ hq).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
  have hraw : IsAxisymmetricHarmonicOn rawTwoHorizonSigma meridionalHalfPlane :=
    IsAxisymmetricHarmonicOn.add hcd1 hcd2 h1 h2
  intro p hp
  have hρρ : partialRho (partialRho periodicTwoHorizonSigma) p =
      partialRho (partialRho rawTwoHorizonSigma) p :=
    partialRho_congr_open isOpen_meridionalHalfPlane (fun q hq ↦
      partialRho_congr_open isOpen_meridionalHalfPlane eqOn_periodicTwoHorizonSigma_raw hq) hp
  have hρ : partialRho periodicTwoHorizonSigma p = partialRho rawTwoHorizonSigma p :=
    partialRho_congr_open isOpen_meridionalHalfPlane eqOn_periodicTwoHorizonSigma_raw hp
  have hzz : partialZ (partialZ periodicTwoHorizonSigma) p =
      partialZ (partialZ rawTwoHorizonSigma) p :=
    partialZ_congr_open isOpen_meridionalHalfPlane (fun q hq ↦
      partialZ_congr_open isOpen_meridionalHalfPlane eqOn_periodicTwoHorizonSigma_raw hq) hp
  rw [axisymmetricLaplacian_def, hρρ, hρ, hzz]
  exact hraw p hp

theorem isReducedEinsteinOn_periodicTwoHorizonSigma :
    IsReducedEinsteinOn periodicTwoHorizonSigma (fun _ ↦ 0) meridionalHalfPlane := by
  rw [isReducedEinsteinOn_def]
  intro p hp
  have hp0 : (p.1 : ℝ) ≠ 0 := (show (0 : ℝ) < p.1 from hp).ne'
  refine ⟨?_, ?_⟩
  · rw [isREE1At_def]
    have h0r : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by rw [partialRho_def]; simp
    have h0z : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by rw [partialZ_def]; simp
    rw [h0r, h0z]
    simp [isAxisymmetricHarmonicOn_periodicTwoHorizonSigma p hp]
  · rw [isREE2At_def, axisymmetricLaplacian_def]
    have h0r : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := by
      ext q; rw [partialRho_def]; simp
    have h0z : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := by
      ext q; rw [partialZ_def]; simp
    simp [h0r, h0z, partialRho_def, partialZ_def]

/-- **Double periodic Schwarzschild asymptotic (`Eq. (38)`, `:515`)**: uniformly for
`ρ ≥ 1` and `z ∈ ℝ`, `|periodicTwoHorizonSigma (ρ, z) - (-Real.log ρ)| ≤ C`. -/
theorem periodicTwoHorizonSigma_asymp_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ≥ (1 : ℝ), ∀ z : ℝ,
      |periodicTwoHorizonSigma (ρ, z) - (-Real.log ρ)| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := periodicRod_asymp_log (L := 8) (m := 1) (by norm_num) one_pos
  refine ⟨2 * C, by linarith, fun ρ hρ z ↦ ?_⟩
  have hρ0 : (0 : ℝ) < ρ := by linarith
  rw [periodicTwoHorizonSigma_apply hρ0]
  have h1 := hbd ρ hρ (z + 2)
  have h2 := hbd ρ hρ (z - 2)
  have hcoef : -(4 * (1 : ℝ) / 8) * Real.log ρ + (-(4 * (1 : ℝ) / 8) * Real.log ρ) =
      -Real.log ρ := by ring
  calc |periodicRod 8 1 (ρ, z + 2) + periodicRod 8 1 (ρ, z - 2) - (-Real.log ρ)|
      = |(periodicRod 8 1 (ρ, z + 2) - (-(4 * 1 / 8) * Real.log ρ)) +
          (periodicRod 8 1 (ρ, z - 2) - (-(4 * 1 / 8) * Real.log ρ))| := by
        congr 1; ring
    _ ≤ |periodicRod 8 1 (ρ, z + 2) - (-(4 * 1 / 8) * Real.log ρ)| +
          |periodicRod 8 1 (ρ, z - 2) - (-(4 * 1 / 8) * Real.log ρ)| := abs_add_le _ _
    _ ≤ C + C := add_le_add h1 h2
    _ = 2 * C := by ring

end TwoHorizonSigma

/-! ### 2. Boundary Derivative Bounds on Horizons and Axis Gaps -/

section BoundaryBounds

private lemma tendsto_nhdsWithin_zero_of_abs_le {f : ℝ → ℝ} {L C : ℝ}
    (hbd : ∀ ρ ∈ Ioc (0 : ℝ) 1, |f ρ - L| ≤ C * ρ) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  have h0 : Tendsto (fun ρ : ℝ ↦ L - C * ρ) (𝓝[>] 0) (𝓝 (L - C * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0)
  have h1 : Tendsto (fun ρ : ℝ ↦ L + C * ρ) (𝓝[>] 0) (𝓝 (L + C * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
  simp only [mul_zero, sub_zero, add_zero] at h0 h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_ <;>
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    have habs := abs_le.mp (hbd ρ hρ)
    linarith

private lemma partialRho_periodicRod_neg_z {L m ρ z : ℝ} (hρ : 0 < ρ) :
    partialRho (periodicRod L m) (ρ, -z) = partialRho (periodicRod L m) (ρ, z) := by
  rw [partialRho_def, partialRho_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_gt_nhds hρ] with r hr
  exact periodicRod_neg_z hr

private lemma partialZ_periodicRod_neg_z {L m ρ z : ℝ} (hρ : 0 < ρ) :
    partialZ (periodicRod L m) (ρ, -z) = -partialZ (periodicRod L m) (ρ, z) := by
  rw [partialZ_def, partialZ_def]
  have hd : deriv (fun t ↦ periodicRod L m (ρ, -t)) z =
      -deriv (fun t ↦ periodicRod L m (ρ, t)) (-z) := by
    simpa using deriv_comp_neg (fun t ↦ periodicRod L m (ρ, t)) z
  have hfun : (fun t ↦ periodicRod L m (ρ, -t)) = fun t ↦ periodicRod L m (ρ, t) :=
    funext fun t ↦ periodicRod_neg_z hρ
  rw [hfun] at hd
  linarith

private lemma partialRho_periodicRod_add_int_period {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hρ : 0 < ρ) (k : ℤ) (z : ℝ) :
    partialRho (periodicRod L m) (ρ, z + (k : ℝ) * L) = partialRho (periodicRod L m) (ρ, z) := by
  rw [partialRho_def, partialRho_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_gt_nhds hρ] with r hr
  exact periodicRod_add_int_period hL hm hr k z

private lemma partialZ_periodicRod_add_int_period {L m ρ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hρ : 0 < ρ) (k : ℤ) (z : ℝ) :
    partialZ (periodicRod L m) (ρ, z + (k : ℝ) * L) = partialZ (periodicRod L m) (ρ, z) := by
  rw [partialZ_def, partialZ_def]
  have hcomp : deriv (fun t ↦ periodicRod L m (ρ, t + (k : ℝ) * L)) z =
      deriv (fun t ↦ periodicRod L m (ρ, t)) (z + (k : ℝ) * L) :=
    deriv_comp_add_const (fun t ↦ periodicRod L m (ρ, t)) ((k : ℝ) * L) z
  have hfun : (fun t ↦ periodicRod L m (ρ, t + (k : ℝ) * L)) =
      fun t ↦ periodicRod L m (ρ, t) := funext fun t ↦ periodicRod_add_int_period hL hm hρ k t
  rw [hfun] at hcomp
  exact hcomp.symm

theorem axis_gap_periodicTwoHorizonSigma_bounds {a b : ℝ}
    (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b,
      |partialRho periodicTwoHorizonSigma (ρ, z)| ≤ C * ρ ∧
      |partialZ periodicTwoHorizonSigma (ρ, z)| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := axis_periodicRod_bounds (L := 8) (m := 1) (a := 2 + a) (b := 2 + b)
    (by norm_num) one_pos (by linarith) (by linarith) (by linarith)
  obtain ⟨C', hC'0, hbd'⟩ := axis_periodicRod_bounds (L := 8) (m := 1) (a := 2 - b) (b := 2 - a)
    (by norm_num) one_pos (by linarith) (by linarith) (by linarith)
  refine ⟨C + C', add_nonneg hC0 hC'0, fun ρ hρ z hz ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have h1 := hbd ρ hρ (z + 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h2 := hbd' ρ hρ (2 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [partialRho_periodicTwoHorizonSigma hρ0, partialZ_periodicTwoHorizonSigma hρ0]
  have hr2 : partialRho (periodicRod 8 1) (ρ, z - 2) =
      partialRho (periodicRod 8 1) (ρ, 2 - z) := by
    rw [show z - 2 = -(2 - z) by ring, partialRho_periodicRod_neg_z hρ0]
  have hz2 : partialZ (periodicRod 8 1) (ρ, z - 2) =
      -partialZ (periodicRod 8 1) (ρ, 2 - z) := by
    rw [show z - 2 = -(2 - z) by ring, partialZ_periodicRod_neg_z hρ0]
  rw [hr2, hz2]
  dsimp only at *
  refine ⟨?_, ?_⟩
  · calc |partialRho (periodicRod 8 1) (ρ, z + 2) + partialRho (periodicRod 8 1) (ρ, 2 - z)|
        ≤ |partialRho (periodicRod 8 1) (ρ, z + 2)| +
            |partialRho (periodicRod 8 1) (ρ, 2 - z)| := abs_add_le _ _
      _ ≤ C * ρ + C' * ρ := add_le_add h1.1 h2.1
      _ = (C + C') * ρ := by ring
  · calc |partialZ (periodicRod 8 1) (ρ, z + 2) + -partialZ (periodicRod 8 1) (ρ, 2 - z)|
        ≤ |partialZ (periodicRod 8 1) (ρ, z + 2)| +
            |-partialZ (periodicRod 8 1) (ρ, 2 - z)| := abs_add_le _ _
      _ = |partialZ (periodicRod 8 1) (ρ, z + 2)| +
            |partialZ (periodicRod 8 1) (ρ, 2 - z)| := by rw [abs_neg]
      _ ≤ C + C' := add_le_add h1.2 h2.2

theorem tendsto_axis_partialRho_periodicTwoHorizonSigma (k : ℤ)
    {z : ℝ} (hz : z ∈ Ioo
      (cyclicCenter periodicHorizonsTwoWitness k + cyclicMass periodicHorizonsTwoWitness k)
      (cyclicCenter periodicHorizonsTwoWitness (k + 1) -
        cyclicMass periodicHorizonsTwoWitness (k + 1))) :
    Tendsto (fun ρ ↦ partialRho periodicTwoHorizonSigma (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  have hN : (0 : ℤ) < 2 := by norm_num
  set r : ℤ := k % 2
  set q : ℤ := k / 2
  have hk_eq : k = r + q * 2 := by linarith [Int.ediv_mul_add_emod k 2]
  have hr0 : 0 ≤ r := Int.emod_nonneg k hN.ne'
  have hr2 : r < 2 := Int.emod_lt_of_pos k hN
  set z' : ℝ := z - (q : ℝ) * 8
  have hper_ρ : ∀ ρ : ℝ, 0 < ρ →
      partialRho periodicTwoHorizonSigma (ρ, z) =
        partialRho periodicTwoHorizonSigma (ρ, z') := fun ρ hρ0 ↦ by
    rw [partialRho_periodicTwoHorizonSigma hρ0, partialRho_periodicTwoHorizonSigma hρ0]
    dsimp only
    rw [show z + 2 = (z' + 2) + (q : ℝ) * 8 by dsimp [z']; ring,
      show z - 2 = (z' - 2) + (q : ℝ) * 8 by dsimp [z']; ring,
      partialRho_periodicRod_add_int_period (by norm_num) one_pos hρ0 q,
      partialRho_periodicRod_add_int_period (by norm_num) one_pos hρ0 q]
  have hlim_z' : Tendsto (fun ρ ↦ partialRho periodicTwoHorizonSigma (ρ, z')) (𝓝[>] 0) (𝓝 0) := by
    have hz'_Ioo : z' ∈ Ioo (-1 : ℝ) 1 ∨ z' ∈ Ioo (3 : ℝ) 5 := by
      rcases show r = 0 ∨ r = 1 by omega with hr | hr
      · left
        have hr1 : (k + 1) % 2 = 1 := by omega
        have hdiv1 : (k + 1) / 2 = q := by omega
        rw [cyclicCenter_periodicHorizons_two_witness_even hr,
          cyclicCenter_periodicHorizons_two_witness_odd hr1,
          cyclicMass_periodicHorizons_two_witness,
          cyclicMass_periodicHorizons_two_witness, hdiv1] at hz
        exact ⟨by dsimp [z']; linarith [hz.1], by dsimp [z']; linarith [hz.2]⟩
      · right
        have hr1 : (k + 1) % 2 = 0 := by omega
        have hdiv1 : (k + 1) / 2 = q + 1 := by omega
        rw [cyclicCenter_periodicHorizons_two_witness_odd hr,
          cyclicCenter_periodicHorizons_two_witness_even hr1,
          cyclicMass_periodicHorizons_two_witness,
          cyclicMass_periodicHorizons_two_witness, hdiv1] at hz
        push_cast at hz
        exact ⟨by dsimp [z']; linarith [hz.1], by dsimp [z']; linarith [hz.2]⟩
    have hex_bd : ∃ C : ℝ, ∀ ρ ∈ Ioc (0 : ℝ) 1,
        |partialRho periodicTwoHorizonSigma (ρ, z')| ≤ C * ρ := by
      rcases hz'_Ioo with hz' | hz'
      · obtain ⟨C, _, hbd⟩ := axis_gap_periodicTwoHorizonSigma_bounds hz'.1 le_rfl hz'.2
        exact ⟨C, fun ρ hρ ↦ (hbd ρ hρ z' ⟨le_rfl, le_rfl⟩).1⟩
      · obtain ⟨C1, _, hb1⟩ := axis_periodicRod_bounds (L := 8) (m := 1)
          (a := z' + 2) (b := z' + 2) (by norm_num) one_pos (by linarith [hz'.1]) le_rfl
          (by linarith [hz'.2])
        obtain ⟨C2, _, hb2⟩ := axis_periodicRod_bounds (L := 8) (m := 1)
          (a := z' - 2) (b := z' - 2) (by norm_num) one_pos (by linarith [hz'.1]) le_rfl
          (by linarith [hz'.2])
        refine ⟨C1 + C2, fun ρ hρ ↦ ?_⟩
        rw [partialRho_periodicTwoHorizonSigma hρ.1]
        dsimp only
        calc |partialRho (periodicRod 8 1) (ρ, z' + 2) + partialRho (periodicRod 8 1) (ρ, z' - 2)|
            ≤ |partialRho (periodicRod 8 1) (ρ, z' + 2)| +
                |partialRho (periodicRod 8 1) (ρ, z' - 2)| := abs_add_le _ _
          _ ≤ C1 * ρ + C2 * ρ :=
              add_le_add (hb1 ρ hρ (z' + 2) ⟨le_rfl, le_rfl⟩).1
                (hb2 ρ hρ (z' - 2) ⟨le_rfl, le_rfl⟩).1
          _ = (C1 + C2) * ρ := by ring
    obtain ⟨C, hbd⟩ := hex_bd
    exact tendsto_nhdsWithin_zero_of_abs_le fun ρ hρ ↦ by simpa using hbd ρ hρ
  have hev : (fun ρ ↦ partialRho periodicTwoHorizonSigma (ρ, z)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ partialRho periodicTwoHorizonSigma (ρ, z') := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [mem_Ioi] at hρ
    exact hper_ρ ρ hρ
  exact hlim_z'.congr' hev.symm

private lemma periodicRod8_tail_bounds {ρ w : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (hw : w ∈ Ioo (-1 : ℝ) 1) :
    |∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, w)| ≤
        (∑' n : ℕ, (1 / 18 : ℝ) / ((n : ℝ) + 1) ^ 2) * ρ ∧
      |∑' n : ℕ, partialZ (periodicRodTerm 8 1 n) (ρ, w)| ≤
        ∑' n : ℕ, (1 / 9 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have hρ0 : 0 < ρ := hρ.1
  have hterm_all : ∀ n : ℕ,
      |partialRho (periodicRodTerm 8 1 n) (ρ, w)| ≤ (1 / 18 : ℝ) * ρ / ((n : ℝ) + 1) ^ 2 ∧
        |partialZ (periodicRodTerm 8 1 n) (ρ, w)| ≤ (1 / 9 : ℝ) / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    set s : ℝ := ((n : ℝ) + 1) * 8
    set sg : ℝ := 12 * ((n : ℝ) + 1)
    have hsg0 : 0 < sg := by positivity
    have hshift1 : sg / 2 ≤ s - w - 1 := by
      dsimp [sg, s]; linarith [hw.2, Nat.cast_nonneg (α := ℝ) n]
    have hshift2 : sg / 2 ≤ s + w - 1 := by
      dsimp [sg, s]; linarith [hw.1, Nat.cast_nonneg (α := ℝ) n]
    have hρ1 := abs_partialRho_rodPot_pos_le (m := 1) (w := s - w) one_pos hρ0 hsg0 hshift1
    have hρ2 := abs_partialRho_rodPot_pos_le (m := 1) (w := s + w) one_pos hρ0 hsg0 hshift2
    have hz1 := abs_partialZ_rodPot_pos_le (m := 1) (w := s - w) one_pos hρ0 hsg0 hshift1
    have hz2 := abs_partialZ_rodPot_pos_le (m := 1) (w := s + w) one_pos hρ0 hsg0 hshift2
    have hneg : partialRho (rodPot 1) (ρ, w - s) = partialRho (rodPot 1) (ρ, s - w) := by
      rw [← partialRho_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hnegz : partialZ (rodPot 1) (ρ, w - s) = -partialZ (rodPot 1) (ρ, s - w) := by
      rw [← partialZ_rodPot_neg_z hρ0]; congr 1; ext <;> simp
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [partialRho_periodicRodTerm n hρ0, hneg]
      calc |partialRho (rodPot 1) (ρ, s - w) + partialRho (rodPot 1) (ρ, w + s)|
          ≤ |partialRho (rodPot 1) (ρ, s - w)| + |partialRho (rodPot 1) (ρ, w + s)| :=
            abs_add_le _ _
        _ ≤ 4 * ρ / sg ^ 2 + 4 * ρ / sg ^ 2 :=
            add_le_add hρ1 (by simpa [add_comm w s] using hρ2)
        _ = (1 / 18 : ℝ) * ρ / ((n : ℝ) + 1) ^ 2 := by dsimp [sg]; field_simp [hn1]; ring
    · rw [partialZ_periodicRodTerm n hρ0, hnegz]
      calc |-partialZ (rodPot 1) (ρ, s - w) + partialZ (rodPot 1) (ρ, w + s)|
          ≤ |-partialZ (rodPot 1) (ρ, s - w)| + |partialZ (rodPot 1) (ρ, w + s)| :=
            abs_add_le _ _
        _ = |partialZ (rodPot 1) (ρ, s - w)| + |partialZ (rodPot 1) (ρ, w + s)| := by
            rw [abs_neg]
        _ ≤ 8 * 1 / sg ^ 2 + 8 * 1 / sg ^ 2 :=
            add_le_add hz1 (by simpa [add_comm w s] using hz2)
        _ = (1 / 9 : ℝ) / ((n : ℝ) + 1) ^ 2 := by dsimp [sg]; field_simp [hn1]; ring
  have hsum_ρ : Summable fun n : ℕ ↦ partialRho (periodicRodTerm 8 1 n) (ρ, w) :=
    Summable.of_norm_bounded (summable_inv_nat_add_one_sq ((1 / 18 : ℝ) * ρ))
      fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all n).1
  have hsum_z : Summable fun n : ℕ ↦ partialZ (periodicRodTerm 8 1 n) (ρ, w) :=
    Summable.of_norm_bounded (summable_inv_nat_add_one_sq (1 / 9 : ℝ))
      fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all n).2
  refine ⟨?_, ?_⟩
  · have hle := hsum_ρ.norm.tsum_le_tsum
      (fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all n).1)
      (summable_inv_nat_add_one_sq ((1 / 18 : ℝ) * ρ))
    have hts : (∑' n : ℕ, (1 / 18 : ℝ) * ρ / ((n : ℝ) + 1) ^ 2) =
        (∑' n : ℕ, (1 / 18 : ℝ) / ((n : ℝ) + 1) ^ 2) * ρ := by
      rw [← tsum_mul_right]; refine tsum_congr fun n ↦ ?_; ring
    simp only [Real.norm_eq_abs] at hle
    exact (norm_tsum_le_tsum_norm hsum_ρ.norm).trans (hle.trans_eq hts)
  · have hle := hsum_z.norm.tsum_le_tsum
      (fun n ↦ by rw [Real.norm_eq_abs]; exact (hterm_all n).2)
      (summable_inv_nat_add_one_sq (1 / 9 : ℝ))
    simp only [Real.norm_eq_abs] at hle
    exact (norm_tsum_le_tsum_norm hsum_z.norm).trans hle

private lemma horizon_periodicRod8_bounds_Icc {a b : ℝ}
    (ha : -1 < a) (_hab : a ≤ b) (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b,
      |partialRho (periodicRod 8 1) (ρ, z) + 2 / ρ| ≤ C * ρ ∧
      |partialZ (periodicRod 8 1) (ρ, z)| ≤ C := by
  have ha_pos : 0 < 1 + a := by linarith
  have hb_pos : 0 < 1 - b := by linarith
  have hη_bd : ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b,
      |partialRho (rodPot 1) (ρ, z) + 2 / ρ| ≤
        ((1 + a)⁻¹ ^ 2 / 2 + (1 - b)⁻¹ ^ 2 / 2) * ρ := by
    intro ρ hρ z hz
    have hρ0 : 0 < ρ := hρ.1
    have hzp : 0 < 1 + z := by linarith [hz.1]
    have hzm : 0 < 1 - z := by linarith [hz.2]
    have hRp_pos : 0 < rodRPlus 1 (ρ, z) := rodRPlus_pos hρ0
    have hRm_pos : 0 < rodRMinus 1 (ρ, z) := rodRMinus_pos hρ0
    have hRp_ge : 1 + z ≤ rodRPlus 1 (ρ, z) := by
      rw [rodRPlus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (1 + z) ^ 2 ≤ ρ ^ 2 + (z + 1) ^ 2; linarith [sq_nonneg ρ])
    have hRm_ge : 1 - z ≤ rodRMinus 1 (ρ, z) := by
      rw [rodRMinus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (1 - z) ^ 2 ≤ ρ ^ 2 + (z - 1) ^ 2; linarith [sq_nonneg ρ])
    have hRp_id : 1 - (z + 1) / rodRPlus 1 (ρ, z) =
        ρ ^ 2 / (rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z))) := by
      have hsq : rodRPlus 1 (ρ, z) ^ 2 = ρ ^ 2 + (z + 1) ^ 2 := rodRPlus_sq 1 (ρ, z)
      field_simp [hRp_pos.ne', (by linarith : rodRPlus 1 (ρ, z) + (1 + z) ≠ 0)]
      linarith
    have hRm_id : 1 + (z - 1) / rodRMinus 1 (ρ, z) =
        ρ ^ 2 / (rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z))) := by
      have hsq : rodRMinus 1 (ρ, z) ^ 2 = ρ ^ 2 + (z - 1) ^ 2 := rodRMinus_sq 1 (ρ, z)
      field_simp [hRm_pos.ne', (by linarith : rodRMinus 1 (ρ, z) + (1 - z) ≠ 0)]
      linarith
    have hform : partialRho (rodPot 1) (ρ, z) + 2 / ρ =
        ρ / (rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z))) +
          ρ / (rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z))) := by
      rw [partialRho_rodPot 1 hρ0]; dsimp only
      have hsplit : ((z - 1) / rodRMinus 1 (ρ, z) - (z + 1) / rodRPlus 1 (ρ, z)) / ρ + 2 / ρ =
          ((1 - (z + 1) / rodRPlus 1 (ρ, z)) + (1 + (z - 1) / rodRMinus 1 (ρ, z))) / ρ := by ring
      rw [hsplit, hRp_id, hRm_id]
      have dp : rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z)) ≠ 0 := by positivity
      have dm : rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z)) ≠ 0 := by positivity
      field_simp [hρ0.ne', dp, dm]
    have ht1 : ρ / (rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z))) ≤
        ((1 + a)⁻¹ ^ 2 / 2) * ρ := by
      have hden : 2 * (1 + a) ^ 2 ≤ rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z)) := by
        have := mul_le_mul (by linarith [hz.1] : 1 + a ≤ rodRPlus 1 (ρ, z))
          (by linarith [hz.1] : 2 * (1 + a) ≤ rodRPlus 1 (ρ, z) + (1 + z))
          (by positivity) hRp_pos.le
        linarith
      calc ρ / (rodRPlus 1 (ρ, z) * (rodRPlus 1 (ρ, z) + (1 + z)))
          ≤ ρ / (2 * (1 + a) ^ 2) := div_le_div_of_nonneg_left hρ0.le (by positivity) hden
        _ = ((1 + a)⁻¹ ^ 2 / 2) * ρ := by field_simp [ha_pos.ne']
    have ht2 : ρ / (rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z))) ≤
        ((1 - b)⁻¹ ^ 2 / 2) * ρ := by
      have hden : 2 * (1 - b) ^ 2 ≤ rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z)) := by
        have := mul_le_mul (by linarith [hz.2] : 1 - b ≤ rodRMinus 1 (ρ, z))
          (by linarith [hz.2] : 2 * (1 - b) ≤ rodRMinus 1 (ρ, z) + (1 - z))
          (by positivity) hRm_pos.le
        linarith
      calc ρ / (rodRMinus 1 (ρ, z) * (rodRMinus 1 (ρ, z) + (1 - z)))
          ≤ ρ / (2 * (1 - b) ^ 2) := div_le_div_of_nonneg_left hρ0.le (by positivity) hden
        _ = ((1 - b)⁻¹ ^ 2 / 2) * ρ := by field_simp [hb_pos.ne']
    rw [hform, abs_of_pos (by positivity)]
    linarith [ht1, ht2]
  set S_ρ : ℝ := ∑' n : ℕ, (1 / 18 : ℝ) / ((n : ℝ) + 1) ^ 2
  set S_z : ℝ := ∑' n : ℕ, (1 / 9 : ℝ) / ((n : ℝ) + 1) ^ 2
  set C0 : ℝ := ((1 + a)⁻¹ ^ 2 / 2 + (1 - b)⁻¹ ^ 2 / 2) + S_ρ + (1 + a)⁻¹ + (1 - b)⁻¹ + S_z
  have hS_ρ0 : 0 ≤ S_ρ := tsum_nonneg fun _ ↦ by positivity
  have hS_z0 : 0 ≤ S_z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C0, by positivity, fun ρ hρ z hz ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨hbd_tail_ρ, hbd_tail_z⟩ :=
    periodicRod8_tail_bounds hρ ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩
  have hRp_ge : 1 + a ≤ rodRPlus 1 (ρ, z) := by
    have hle : 1 + z ≤ rodRPlus 1 (ρ, z) := by
      rw [rodRPlus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (1 + z) ^ 2 ≤ ρ ^ 2 + (z + 1) ^ 2; linarith [sq_nonneg ρ])
    linarith [hz.1]
  have hRm_ge : 1 - b ≤ rodRMinus 1 (ρ, z) := by
    have hle : 1 - z ≤ rodRMinus 1 (ρ, z) := by
      rw [rodRMinus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (1 - z) ^ 2 ≤ ρ ^ 2 + (z - 1) ^ 2; linarith [sq_nonneg ρ])
    linarith [hz.2]
  have hz0_bd : |partialZ (rodPot 1) (ρ, z)| ≤ (1 + a)⁻¹ + (1 - b)⁻¹ := by
    rw [partialZ_rodPot 1 hρ0]
    calc |(rodRPlus 1 (ρ, z))⁻¹ - (rodRMinus 1 (ρ, z))⁻¹|
        ≤ |(rodRPlus 1 (ρ, z))⁻¹| + |(rodRMinus 1 (ρ, z))⁻¹| := abs_sub _ _
      _ = (rodRPlus 1 (ρ, z))⁻¹ + (rodRMinus 1 (ρ, z))⁻¹ := by
          rw [abs_of_pos (inv_pos.mpr (rodRPlus_pos hρ0)),
            abs_of_pos (inv_pos.mpr (rodRMinus_pos hρ0))]
      _ ≤ (1 + a)⁻¹ + (1 - b)⁻¹ :=
          add_le_add ((inv_le_inv₀ (rodRPlus_pos hρ0) ha_pos).mpr hRp_ge)
            ((inv_le_inv₀ (rodRMinus_pos hρ0) hb_pos).mpr hRm_ge)
  refine ⟨?_, ?_⟩
  · rw [partialRho_periodicRod (by norm_num) one_pos hρ0]
    calc |partialRho (rodPot 1) (ρ, z) + ∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, z) +
            2 / ρ|
        = |(partialRho (rodPot 1) (ρ, z) + 2 / ρ) +
            ∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, z)| := by ring_nf
      _ ≤ |partialRho (rodPot 1) (ρ, z) + 2 / ρ| +
            |∑' n : ℕ, partialRho (periodicRodTerm 8 1 n) (ρ, z)| := abs_add_le _ _
      _ ≤ ((1 + a)⁻¹ ^ 2 / 2 + (1 - b)⁻¹ ^ 2 / 2) * ρ + S_ρ * ρ :=
            add_le_add (hη_bd ρ hρ z hz) hbd_tail_ρ
      _ = (((1 + a)⁻¹ ^ 2 / 2 + (1 - b)⁻¹ ^ 2 / 2) + S_ρ) * ρ := by ring
      _ ≤ C0 * ρ := by
          have : ((1 + a)⁻¹ ^ 2 / 2 + (1 - b)⁻¹ ^ 2 / 2) + S_ρ ≤ C0 := by
            dsimp [C0]; linarith [inv_pos.mpr ha_pos, inv_pos.mpr hb_pos, hS_z0]
          exact mul_le_mul_of_nonneg_right this hρ0.le
  · rw [partialZ_periodicRod (by norm_num) one_pos hρ0]
    calc |partialZ (rodPot 1) (ρ, z) + ∑' n : ℕ, partialZ (periodicRodTerm 8 1 n) (ρ, z)|
        ≤ |partialZ (rodPot 1) (ρ, z)| + |∑' n : ℕ, partialZ (periodicRodTerm 8 1 n) (ρ, z)| :=
          abs_add_le _ _
      _ ≤ ((1 + a)⁻¹ + (1 - b)⁻¹) + S_z := add_le_add hz0_bd hbd_tail_z
      _ ≤ C0 := by
          dsimp [C0]
          linarith [sq_nonneg (1 + a)⁻¹, sq_nonneg (1 - b)⁻¹, hS_ρ0]

theorem horizon_periodicTwoHorizonSigma_bounds_Icc {a b : ℝ}
    (ha : -3 < a) (hab : a ≤ b) (hb : b < -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b,
      |partialRho periodicTwoHorizonSigma (ρ, z) + 2 / ρ| ≤ C * ρ ∧
      |partialZ periodicTwoHorizonSigma (ρ, z)| ≤ C := by
  obtain ⟨C1, hC1, hb1⟩ := horizon_periodicRod8_bounds_Icc
    (a := a + 2) (b := b + 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨C2, hC2, hb2⟩ := axis_periodicRod_bounds (L := 8) (m := 1)
    (a := 2 - b) (b := 2 - a) (by norm_num) one_pos
    (by linarith) (by linarith) (by linarith)
  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun ρ hρ z hz ↦ ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have h1 := hb1 ρ hρ (z + 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h2 := hb2 ρ hρ (-(z - 2)) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [partialRho_periodicTwoHorizonSigma hρ0, partialZ_periodicTwoHorizonSigma hρ0]
  dsimp only
  rw [show z - 2 = -(-(z - 2)) by ring, partialRho_periodicRod_neg_z hρ0,
    partialZ_periodicRod_neg_z hρ0]
  refine ⟨?_, ?_⟩
  · rw [show partialRho (periodicRod 8 1) (ρ, z + 2) +
        partialRho (periodicRod 8 1) (ρ, -(z - 2)) + 2 / ρ =
      (partialRho (periodicRod 8 1) (ρ, z + 2) + 2 / ρ) +
        partialRho (periodicRod 8 1) (ρ, -(z - 2)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1.1 h2.1).trans_eq (by ring))
  · exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h1.2 h2.2)

theorem horizon_periodicTwoHorizonSigma_bounds_left {z : ℝ} (hz : z ∈ Ioo (-3 : ℝ) (-1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1,
      |partialRho periodicTwoHorizonSigma (ρ, z) + 2 / ρ| ≤ C * ρ ∧
      |partialZ periodicTwoHorizonSigma (ρ, z)| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := horizon_periodicTwoHorizonSigma_bounds_Icc hz.1 le_rfl hz.2
  exact ⟨C, hC0, fun ρ hρ ↦ hbd ρ hρ z ⟨le_rfl, le_rfl⟩⟩

theorem tendsto_horizon_mul_partialRho_periodicTwoHorizonSigma (i : Fin 2) {z : ℝ}
    (hz : z ∈ Ioo (southPole periodicHorizonsTwoWitness i)
      (northPole periodicHorizonsTwoWitness i)) :
    Tendsto (fun ρ ↦ ρ * partialRho periodicTwoHorizonSigma (ρ, z)) (𝓝[>] 0) (𝓝 (-2)) := by
  have hlim_neg31 : ∀ w ∈ Ioo (-3 : ℝ) (-1),
      Tendsto (fun ρ ↦ ρ * partialRho periodicTwoHorizonSigma (ρ, w)) (𝓝[>] 0) (𝓝 (-2)) := by
    intro w hw
    obtain ⟨C, hC0, hbd⟩ := horizon_periodicTwoHorizonSigma_bounds_left hw
    refine tendsto_nhdsWithin_zero_of_abs_le (L := -2) (C := C) fun ρ hρ ↦ ?_
    have hρ0 : 0 < ρ := hρ.1
    have hmul : |ρ * partialRho periodicTwoHorizonSigma (ρ, w) - (-2)| ≤ C * ρ ^ 2 := by
      rw [show ρ * partialRho periodicTwoHorizonSigma (ρ, w) - (-2) =
          ρ * (partialRho periodicTwoHorizonSigma (ρ, w) + 2 / ρ) by
            field_simp [hρ0.ne']; ring,
        abs_mul, abs_of_pos hρ0]
      nlinarith [(hbd ρ hρ).1]
    have hρsq : ρ ^ 2 ≤ ρ := by nlinarith [hρ.1, hρ.2]
    exact hmul.trans (mul_le_mul_of_nonneg_left hρsq hC0)
  have hpole := periodicHorizons_two_witness_poles
  fin_cases i
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 0)
      (northPole periodicHorizonsTwoWitness 0) at hz
    rw [hpole.1, hpole.2.1] at hz
    exact hlim_neg31 z hz
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 1)
      (northPole periodicHorizonsTwoWitness 1) at hz
    rw [hpole.2.2.1, hpole.2.2.2.1] at hz
    have hneg : -z ∈ Ioo (-3 : ℝ) (-1) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hev : (fun ρ ↦ ρ * partialRho periodicTwoHorizonSigma (ρ, z)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ρ * partialRho periodicTwoHorizonSigma (ρ, -z) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      have heq : partialRho periodicTwoHorizonSigma (ρ, -z) =
          partialRho periodicTwoHorizonSigma (ρ, z) := by
        simpa using ((isZEvenAt_def _ _).mp
          isZEvenAt_periodicTwoHorizonSigma_zero.partialRho ρ z).symm
      rw [heq]
    exact (hlim_neg31 (-z) hneg).congr' hev.symm

end BoundaryBounds

/-! ### 3. Quadrature Function `q`, Axis/Horizon Limits, and Joint Non-Vacuity -/

section TwoHorizonQAndNonVacuity

private lemma intervalIntegrable_of_continuousOn_Ioc_bounded {f : ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn f (Ioc 0 1)) (hbd : ∀ ρ ∈ Ioc (0 : ℝ) 1, |f ρ| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C))
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
  simpa [Real.norm_eq_abs] using hbd ρ hρ

private lemma tendsto_integral_sub_one_of_bounded {f : ℝ → ℝ} {C : ℝ}
    (hint : IntervalIntegrable f volume 0 1) (hbd : ∀ ρ ∈ Ioc (0 : ℝ) 1, |f ρ| ≤ C) :
    Tendsto (fun ρ ↦ ∫ r in ρ..1, f r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..1, f r)) := by
  refine tendsto_nhdsWithin_zero_of_abs_le (C := C) fun ρ hρ ↦ ?_
  have hint1 := hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hρ.1.le, hρ.2⟩)))
  have hint2 := hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hρ.1.le, hρ.2⟩)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ρ)
    (f := f) (C := C) fun r hr ↦ by
      rw [uIoc_of_le hρ.1.le] at hr; simpa [Real.norm_eq_abs] using hbd r ⟨hr.1, hr.2.trans hρ.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hρ.1] at hni
  rwa [show (∫ r in ρ..1, f r) - ∫ r in (0 : ℝ)..1, f r = -(∫ r in (0 : ℝ)..ρ, f r) by
    linarith, abs_neg]

private lemma partialRho_twoHorizon_cd :
    ContDiffOn ℝ 1 (partialRho periodicTwoHorizonSigma) meridionalHalfPlane := by
  change ContDiffOn ℝ 1 (_root_.partialFst periodicTwoHorizonSigma) meridionalHalfPlane
  exact contDiffOn_periodicTwoHorizonSigma.partialFst isOpen_meridionalHalfPlane

private lemma partialZ_twoHorizon_cd :
    ContDiffOn ℝ 1 (partialZ periodicTwoHorizonSigma) meridionalHalfPlane := by
  change ContDiffOn ℝ 1 (_root_.partialSnd periodicTwoHorizonSigma) meridionalHalfPlane
  exact contDiffOn_periodicTwoHorizonSigma.partialSnd isOpen_meridionalHalfPlane

private lemma qOneFormRho_zero_omega (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    qOneFormRho σ 0 p = p.1 / 4 * (partialRho σ p ^ 2 - partialZ σ p ^ 2) := by
  have h0ρ : partialRho (0 : ℝ × ℝ → ℝ) p = 0 := by
    rw [partialRho_def]
    exact deriv_const p.1 (0 : ℝ)
  have h0z : partialZ (0 : ℝ × ℝ → ℝ) p = 0 := by
    rw [partialZ_def]
    exact deriv_const p.2 (0 : ℝ)
  rw [qOneFormRho_def, h0ρ, h0z]
  ring

private lemma qOneFormZ_zero_omega (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    qOneFormZ σ 0 p = p.1 / 2 * (partialZ σ p * partialRho σ p) := by
  have h0ρ : partialRho (0 : ℝ × ℝ → ℝ) p = 0 := by
    rw [partialRho_def]
    exact deriv_const p.1 (0 : ℝ)
  have h0z : partialZ (0 : ℝ × ℝ → ℝ) p = 0 := by
    rw [partialZ_def]
    exact deriv_const p.2 (0 : ℝ)
  rw [qOneFormZ_def, h0ρ, h0z]
  ring

private lemma qOneFormRho_twoHorizon_cd :
    ContDiffOn ℝ 1 (qOneFormRho periodicTwoHorizonSigma 0)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hdom : meridionalHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q; simp [mem_meridionalHalfPlane_iff]
  have hc : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 / 4) *
      (partialRho periodicTwoHorizonSigma q ^ 2 - partialZ periodicTwoHorizonSigma q ^ 2))
      meridionalHalfPlane :=
    (contDiffOn_fst.div_const 4).mul ((partialRho_twoHorizon_cd.pow 2).sub
      (partialZ_twoHorizon_cd.pow 2))
  rw [hdom] at hc
  exact hc.congr fun q _ ↦ qOneFormRho_zero_omega periodicTwoHorizonSigma q

private lemma qOneFormZ_twoHorizon_cd :
    ContDiffOn ℝ 1 (qOneFormZ periodicTwoHorizonSigma 0)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hdom : meridionalHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q; simp [mem_meridionalHalfPlane_iff]
  have hc : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 / 2) *
      (partialZ periodicTwoHorizonSigma q * partialRho periodicTwoHorizonSigma q))
      meridionalHalfPlane :=
    (contDiffOn_fst.div_const 2).mul (partialZ_twoHorizon_cd.mul partialRho_twoHorizon_cd)
  rw [hdom] at hc
  exact hc.congr fun q _ ↦ qOneFormZ_zero_omega periodicTwoHorizonSigma q

private lemma qOneForm_twoHorizon_closed :
    ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      partialSnd (qOneFormRho periodicTwoHorizonSigma 0) q =
        partialFst (qOneFormZ periodicTwoHorizonSigma 0) q := fun _ hq ↦
  qOneForm_closed_of_isReducedEinstein isOpen_meridionalHalfPlane Subset.rfl
    contDiffOn_periodicTwoHorizonSigma (contDiffOn_const : ContDiffOn ℝ 2 _ _)
    isReducedEinsteinOn_periodicTwoHorizonSigma hq.1

/-- Exact $q$-quadrature function for `periodicTwoHorizonSigma` with $\omega = 0$, anchored at
$(1, 0)$ plus the convergent axis integral $\int_0^1 q_\rho(r, 0)\,dr$ so $q \to 0$ on $(-1, 1)$.
-/
def periodicTwoHorizonQ (p : ℝ × ℝ) : ℝ :=
  rectPotential (qOneFormRho periodicTwoHorizonSigma 0)
    (qOneFormZ periodicTwoHorizonSigma 0) 1 0 p +
    ∫ r in (0 : ℝ)..1, qOneFormRho periodicTwoHorizonSigma 0 (r, 0)

theorem isQQuadratureOn_periodicTwoHorizonQ :
    IsQQuadratureOn periodicTwoHorizonSigma 0 periodicTwoHorizonQ meridionalHalfPlane := by
  have hP_cd := qOneFormRho_twoHorizon_cd
  have hQ_cd := qOneFormZ_twoHorizon_cd
  have hclosed := qOneForm_twoHorizon_closed
  have hrect : ∀ q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      partialFst (rectPotential (qOneFormRho periodicTwoHorizonSigma 0)
        (qOneFormZ periodicTwoHorizonSigma 0) 1 0) q =
        qOneFormRho periodicTwoHorizonSigma 0 q ∧
      partialSnd (rectPotential (qOneFormRho periodicTwoHorizonSigma 0)
        (qOneFormZ periodicTwoHorizonSigma 0) 1 0) q =
        qOneFormZ periodicTwoHorizonSigma 0 q := fun q hq ↦
    ⟨partialFst_rectPotential isOpen_Ioi (convex_Ioi 0) isOpen_univ
      convex_univ (mem_Ioi.mpr one_pos) (mem_univ 0) hP_cd hQ_cd hclosed hq,
     partialSnd_rectPotential isOpen_univ convex_univ (mem_univ 0) hQ_cd.continuousOn hq⟩
  rw [isQQuadratureOn_def]
  intro p hp
  have hp_box : p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
  refine ⟨?_, ?_⟩
  · rw [partialRho_def]
    change deriv (fun r ↦ rectPotential (qOneFormRho periodicTwoHorizonSigma 0)
      (qOneFormZ periodicTwoHorizonSigma 0) 1 0 (r, p.2) +
      ∫ r in (0 : ℝ)..1, qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) p.1 = _
    rw [deriv_add_const, ← partialFst_def]
    exact (hrect p hp_box).1
  · rw [partialZ_def]
    change deriv (fun z ↦ rectPotential (qOneFormRho periodicTwoHorizonSigma 0)
      (qOneFormZ periodicTwoHorizonSigma 0) 1 0 (p.1, z) +
      ∫ r in (0 : ℝ)..1, qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) p.2 = _
    rw [deriv_add_const, ← partialSnd_def]
    exact (hrect p hp_box).2

theorem contDiffOn_periodicTwoHorizonQ :
    ContDiffOn ℝ 2 periodicTwoHorizonQ meridionalHalfPlane := by
  have hcd := contDiffOn_rectPotential (n := 1) le_rfl isOpen_Ioi (convex_Ioi 0) isOpen_univ
    convex_univ (mem_Ioi.mpr one_pos) (mem_univ 0) qOneFormRho_twoHorizon_cd
    qOneFormZ_twoHorizon_cd qOneForm_twoHorizon_closed
  have hdom : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) = meridionalHalfPlane := by
    ext q; simp [mem_meridionalHalfPlane_iff]
  rw [hdom] at hcd
  exact (hcd.of_le (by norm_num)).add contDiffOn_const

theorem periodicTwoHorizonQ_neg_z {ρ z : ℝ} (_hρ : 0 < ρ) :
    periodicTwoHorizonQ (ρ, -z) = periodicTwoHorizonQ (ρ, z) := by
  rw [periodicTwoHorizonQ, periodicTwoHorizonQ, rectPotential_apply, rectPotential_apply]
  have hodd : ∀ t : ℝ,
      qOneFormZ periodicTwoHorizonSigma 0 (ρ, -t) =
        -qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) := fun t ↦ by
    have hr := (isZEvenAt_def _ _).mp isZEvenAt_periodicTwoHorizonSigma_zero.partialRho ρ t
    have hz := (isZOddAt_def _ _).mp isZEvenAt_periodicTwoHorizonSigma_zero.partialZ ρ t
    simp only [zero_add, zero_sub] at hr hz
    rw [qOneFormZ_zero_omega, qOneFormZ_zero_omega, hr, hz]
    ring
  have hint_neg : ∫ t in (0 : ℝ)..(-z), qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) =
      ∫ t in (0 : ℝ)..z, qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t ↦ qOneFormZ periodicTwoHorizonSigma 0 (ρ, t)) (a := -z) (b := (0 : ℝ))
    simp only [neg_zero, neg_neg] at hcomp
    calc ∫ t in (0 : ℝ)..(-z), qOneFormZ periodicTwoHorizonSigma 0 (ρ, t)
        = -(∫ t in (-z)..(0 : ℝ), qOneFormZ periodicTwoHorizonSigma 0 (ρ, t)) := by
          rw [intervalIntegral.integral_symm]
      _ = ∫ t in (-z)..(0 : ℝ), -qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) := by
          rw [intervalIntegral.integral_neg]
      _ = ∫ t in (-z)..(0 : ℝ), qOneFormZ periodicTwoHorizonSigma 0 (ρ, -t) :=
          intervalIntegral.integral_congr fun t _ ↦ (hodd t).symm
      _ = ∫ t in (0 : ℝ)..z, qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) := hcomp
  rw [hint_neg]

private lemma abs_quarter_mul_sq_sub_sq_le {r A B C : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hA : |A| ≤ C) (hB : |B| ≤ C) : |(r / 4) * (A ^ 2 - B ^ 2)| ≤ C ^ 2 / 2 := by
  have h1 : A ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.mp hA).1 (abs_le.mp hA).2
  have h2 : B ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.mp hB).1 (abs_le.mp hB).2
  have hdiff : |A ^ 2 - B ^ 2| ≤ C ^ 2 + C ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      exact add_le_add h1 h2)
  rw [abs_mul, abs_of_pos (div_pos hr.1 (by norm_num : (0 : ℝ) < 4))]
  nlinarith [hr.2, abs_nonneg (A ^ 2 - B ^ 2)]

private lemma qOneFormRho_at_zero_integrable :
    ∃ C : ℝ, 0 ≤ C ∧
      IntervalIntegrable (fun r ↦ qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) volume 0 1 ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, |qOneFormRho periodicTwoHorizonSigma 0 (r, 0)| ≤ C := by
  obtain ⟨C, hC0, hbd⟩ := axis_gap_periodicTwoHorizonSigma_bounds
    (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hbd_q : ∀ r ∈ Ioc (0 : ℝ) 1,
      |qOneFormRho periodicTwoHorizonSigma 0 (r, 0)| ≤ C ^ 2 / 2 := fun r hr ↦ by
    have h1 := hbd r hr 0 (by norm_num)
    rw [qOneFormRho_zero_omega]
    exact abs_quarter_mul_sq_sub_sq_le hr (h1.1.trans (mul_le_of_le_one_right hC0 hr.2)) h1.2
  have hcont : ContinuousOn (fun r ↦ qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) (Ioc 0 1) :=
    qOneFormRho_twoHorizon_cd.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ ⟨hr.1, mem_univ _⟩
  exact ⟨C ^ 2 / 2, by positivity,
    intervalIntegrable_of_continuousOn_Ioc_bounded hcont hbd_q, hbd_q⟩

theorem tendsto_periodicTwoHorizonQ_axis {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ρ ↦ periodicTwoHorizonQ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Cp, hCp0, hp_int, hp_bd⟩ := qOneFormRho_at_zero_integrable
  obtain ⟨Cz, hCz0, hz_bd⟩ := axis_gap_periodicTwoHorizonSigma_bounds
    (a := min 0 z) (b := max 0 z) (lt_min (by norm_num) hz.1) (min_le_max)
    (max_lt (by norm_num) hz.2)
  have h1 : Tendsto (fun ρ ↦ ∫ r in (0 : ℝ)..ρ, qOneFormRho periodicTwoHorizonSigma 0 (r, 0))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_zero_of_abs_le (L := 0) (C := Cp) fun ρ hρ ↦ ?_
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ρ)
      (f := fun r ↦ qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) (C := Cp) fun r hr ↦ by
        rw [uIoc_of_le hρ.1.le] at hr; simpa [Real.norm_eq_abs] using hp_bd r ⟨hr.1,
          hr.2.trans hρ.2⟩
    simpa [Real.norm_eq_abs, abs_of_pos hρ.1] using hni
  have h2 : Tendsto (fun ρ ↦ ∫ t in (0 : ℝ)..z, qOneFormZ periodicTwoHorizonSigma 0 (ρ, t))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_zero_of_abs_le (L := 0) (C := (Cz ^ 2 / 2) * |z|) fun ρ hρ ↦ ?_
    have hpt : ∀ t ∈ uIoc (0 : ℝ) z,
        ‖qOneFormZ periodicTwoHorizonSigma 0 (ρ, t)‖ ≤ (Cz ^ 2 / 2) * ρ := fun t ht ↦ by
      have ht_mem : t ∈ Icc (min 0 z) (max 0 z) := by
        rcases le_or_gt (0 : ℝ) z with hz0 | hz0
        · rw [min_eq_left hz0, max_eq_right hz0]; rw [uIoc_of_le hz0] at ht; exact ⟨ht.1.le, ht.2⟩
        · rw [min_eq_right hz0.le, max_eq_left hz0.le]
          rw [uIoc_of_ge hz0.le] at ht; exact ⟨ht.1.le, ht.2⟩
      have hb := hz_bd ρ hρ t ht_mem
      rw [Real.norm_eq_abs, qOneFormZ_zero_omega, abs_mul,
        abs_of_pos (div_pos hρ.1 (by norm_num : (0 : ℝ) < 2)), abs_mul]
      have hmul := mul_le_mul hb.2 hb.1 (abs_nonneg _) hCz0
      have hsq_le : ρ * ρ ≤ ρ := by nlinarith [hρ.1, hρ.2]
      calc ρ / 2 * (|partialZ periodicTwoHorizonSigma (ρ, t)| *
            |partialRho periodicTwoHorizonSigma (ρ, t)|)
          ≤ ρ / 2 * (Cz * (Cz * ρ)) := mul_le_mul_of_nonneg_left hmul (div_pos hρ.1 two_pos).le
        _ = (Cz ^ 2 / 2) * (ρ * ρ) := by ring
        _ ≤ (Cz ^ 2 / 2) * ρ :=
            mul_le_mul_of_nonneg_left hsq_le (div_nonneg (sq_nonneg Cz) two_pos.le)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero] at hni
    rw [sub_zero]
    exact hni.trans_eq (by ring)
  have hev : (fun ρ ↦ periodicTwoHorizonQ (ρ, z)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ (∫ r in (0 : ℝ)..ρ, qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) +
        ∫ t in (0 : ℝ)..z, qOneFormZ periodicTwoHorizonSigma 0 (ρ, t) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
    rw [periodicTwoHorizonQ, rectPotential_apply]
    have hint1 : IntervalIntegrable (fun r ↦ qOneFormRho periodicTwoHorizonSigma 0 (r, 0))
        volume 0 ρ :=
      hp_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hρ.1.le, hρ.2⟩)))
    have hint2 : IntervalIntegrable (fun r ↦ qOneFormRho periodicTwoHorizonSigma 0 (r, 0))
        volume ρ 1 :=
      hp_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hρ.1.le, hρ.2⟩)))
    have hsp := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsym : ∫ r in (1 : ℝ)..ρ, qOneFormRho periodicTwoHorizonSigma 0 (r, 0) =
        -(∫ r in ρ..1, qOneFormRho periodicTwoHorizonSigma 0 (r, 0)) :=
      intervalIntegral.integral_symm ρ 1
    linarith
  simpa using (h1.add h2).congr' hev.symm

private def gammaHIntegrand (r z : ℝ) : ℝ :=
  (r / 4) * ((partialRho periodicTwoHorizonSigma (r, z) + 2 / r) ^ 2 -
    partialZ periodicTwoHorizonSigma (r, z) ^ 2)

private lemma gammaHIntegrand_cont_r (z : ℝ) :
    ContinuousOn (fun r ↦ gammaHIntegrand r z) (Ioc 0 1) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ partialRho periodicTwoHorizonSigma (r, z)) (Ioc 0 1) :=
    partialRho_twoHorizon_cd.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ hr.1
  have h2 : ContinuousOn (fun r : ℝ ↦ partialZ periodicTwoHorizonSigma (r, z)) (Ioc 0 1) :=
    partialZ_twoHorizon_cd.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ hr.1
  have hinv : ContinuousOn (fun r : ℝ ↦ 2 / r) (Ioc 0 1) :=
    continuousOn_const.div continuousOn_id fun r hr ↦ hr.1.ne'
  exact (continuousOn_id.div_const 4).mul (((h1.add hinv).pow 2).sub (h2.pow 2))

private lemma gammaHIntegrand_cont_z {r : ℝ} (hr : 0 < r) :
    Continuous (fun z ↦ gammaHIntegrand r z) := by
  have h1 : Continuous (fun z : ℝ ↦ partialRho periodicTwoHorizonSigma (r, z)) :=
    partialRho_twoHorizon_cd.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ hr
  have h2 : Continuous (fun z : ℝ ↦ partialZ periodicTwoHorizonSigma (r, z)) :=
    partialZ_twoHorizon_cd.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ hr
  exact continuous_const.mul (((h1.add continuous_const).pow 2).sub (h2.pow 2))

private lemma gammaHIntegrand_bounds_Icc {a b : ℝ} (ha : -3 < a) (hab : a ≤ b) (hb : b < -1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Icc a b, |gammaHIntegrand r z| ≤ M := by
  obtain ⟨C, hC0, hbd⟩ := horizon_periodicTwoHorizonSigma_bounds_Icc ha hab hb
  refine ⟨C ^ 2 / 2, by positivity, fun r hr z hz ↦ ?_⟩
  have h1 := hbd r hr z hz
  exact abs_quarter_mul_sq_sub_sq_le hr (h1.1.trans (mul_le_of_le_one_right hC0 hr.2)) h1.2

private lemma intervalIntegrable_gammaHIntegrand {z : ℝ} (hz : z ∈ Ioo (-3 : ℝ) (-1)) :
    IntervalIntegrable (fun r ↦ gammaHIntegrand r z) volume 0 1 := by
  obtain ⟨M, _, hbd⟩ := gammaHIntegrand_bounds_Icc hz.1 le_rfl hz.2
  exact intervalIntegrable_of_continuousOn_Ioc_bounded (gammaHIntegrand_cont_r z)
    fun r hr ↦ hbd r hr z ⟨le_rfl, le_rfl⟩

/-- Horizon boundary limit $\gamma_H(i, z) = \lim_{\rho \to 0^+} \gamma(\rho, z)$ on $H_i$ for
the static two-horizon periodic solution. -/
def periodicTwoHorizonGammaH (i : Fin 2) (z : ℝ) : ℝ :=
  let z' : ℝ := if i = 0 then z else -z
  wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z') -
    ∫ r in (0 : ℝ)..1,
      (r / 4) * ((partialRho periodicTwoHorizonSigma (r, z') + 2 / r) ^ 2 -
        partialZ periodicTwoHorizonSigma (r, z') ^ 2)

theorem tendsto_wlpGamma_periodicTwoHorizon (i : Fin 2) {z : ℝ}
    (hz : z ∈ Ioo (southPole periodicHorizonsTwoWitness i)
      (northPole periodicHorizonsTwoWitness i)) :
    Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z))
      (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH i z)) := by
  have hlim0 : ∀ w ∈ Ioo (-3 : ℝ) (-1),
      Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, w))
        (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 0 w)) := by
    intro w hw
    obtain ⟨M, _, hbd⟩ := gammaHIntegrand_bounds_Icc hw.1 le_rfl hw.2
    have hf_bd : ∀ r ∈ Ioc (0 : ℝ) 1, |gammaHIntegrand r w| ≤ M :=
      fun r hr ↦ hbd r hr w ⟨le_rfl, le_rfl⟩
    have hf_int : IntervalIntegrable (fun r ↦ gammaHIntegrand r w) volume 0 1 :=
      intervalIntegrable_gammaHIntegrand hw
    have hderiv : ∀ r : ℝ, 0 < r →
        HasDerivAt (fun x ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (x, w))
          (gammaHIntegrand r w) r := fun r hr ↦ by
      have hdq := (contDiffOn_periodicTwoHorizonQ.differentiableAt_fst
        isOpen_meridionalHalfPlane (by norm_num)
        (show (r, w) ∈ meridionalHalfPlane from hr)).hasDerivAt
      have hdσ := (contDiffOn_periodicTwoHorizonSigma.differentiableAt_fst
        isOpen_meridionalHalfPlane (by norm_num)
        (show (r, w) ∈ meridionalHalfPlane from hr)).hasDerivAt
      have hdl := Real.hasDerivAt_log hr.ne'
      have hquad := ((isQQuadratureOn_def _ _ _ _).mp
        isQQuadratureOn_periodicTwoHorizonQ (r, w) hr).1
      rw [partialRho_def] at hquad
      have hq_eq : deriv (fun x ↦ periodicTwoHorizonQ (x, w)) r =
          (r / 4) * (partialRho periodicTwoHorizonSigma (r, w) ^ 2 -
            partialZ periodicTwoHorizonSigma (r, w) ^ 2) := by
        rw [hquad, qOneFormRho_zero_omega]
      have heq_fn : (fun x ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (x, w)) =
          fun x ↦ periodicTwoHorizonQ (x, w) + Real.log x + periodicTwoHorizonSigma (x, w) :=
        funext fun x ↦ wlpGamma_def _ _ (x, w)
      rw [heq_fn]
      refine ((hdq.fun_add hdl).fun_add hdσ).congr_deriv ?_
      rw [hq_eq, ← partialRho_def]
      dsimp [gammaHIntegrand]
      field_simp [hr.ne']
      ring
    have hev : (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, w)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, w) -
          ∫ r in ρ..1, gammaHIntegrand r w := by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with ρ hρ
      have hint_ρ1 : IntervalIntegrable (fun r ↦ gammaHIntegrand r w) volume ρ 1 :=
        hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hρ.1.le, hρ.2⟩)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ρ) (b := 1)
        (fun r hr ↦ by
          rw [uIcc_of_le hρ.2] at hr
          exact hderiv r (lt_of_lt_of_le hρ.1 hr.1)) hint_ρ1
      linarith
    have hlim_int := tendsto_integral_sub_one_of_bounded hf_int hf_bd
    have hsub := (tendsto_const_nhds
      (x := wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, w))).sub hlim_int
    simpa [periodicTwoHorizonGammaH, gammaHIntegrand] using hsub.congr' hev.symm
  have hpole := periodicHorizons_two_witness_poles
  fin_cases i
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 0)
      (northPole periodicHorizonsTwoWitness 0) at hz
    change Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z))
      (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 0 z))
    rw [hpole.1, hpole.2.1] at hz
    exact hlim0 z hz
  · change z ∈ Ioo (southPole periodicHorizonsTwoWitness 1)
      (northPole periodicHorizonsTwoWitness 1) at hz
    change Tendsto (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z))
      (𝓝[>] 0) (𝓝 (periodicTwoHorizonGammaH 1 z))
    rw [hpole.2.2.1, hpole.2.2.2.1] at hz
    have hneg : -z ∈ Ioo (-3 : ℝ) (-1) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hev : (fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, z)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (ρ, -z) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      rw [wlpGamma_def, wlpGamma_def, periodicTwoHorizonQ_neg_z hρ]
      have hσ : periodicTwoHorizonSigma (ρ, -z) = periodicTwoHorizonSigma (ρ, z) := by
        simpa using ((isZEvenAt_def _ _).mp isZEvenAt_periodicTwoHorizonSigma_zero ρ z).symm
      rw [hσ]
    have heq_lim : periodicTwoHorizonGammaH 1 z = periodicTwoHorizonGammaH 0 (-z) := by
      simp [periodicTwoHorizonGammaH]
    rw [heq_lim]
    exact (hlim0 (-z) hneg).congr' hev.symm

private lemma continuous_wlpGamma_one :
    Continuous (fun z : ℝ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z)) := by
  have hq : Continuous (fun z : ℝ ↦ periodicTwoHorizonQ (1, z)) :=
    contDiffOn_periodicTwoHorizonQ.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ show (1 : ℝ) > 0 from one_pos
  have hσ : Continuous (fun z : ℝ ↦ periodicTwoHorizonSigma (1, z)) :=
    contDiffOn_periodicTwoHorizonSigma.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ show (1 : ℝ) > 0 from one_pos
  have heq : (fun z : ℝ ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z)) =
      fun z ↦ periodicTwoHorizonQ (1, z) + Real.log 1 + periodicTwoHorizonSigma (1, z) :=
    funext fun _ ↦ wlpGamma_def _ _ _
  rw [heq]
  exact (hq.add continuous_const).add hσ

private lemma continuousOn_periodicTwoHorizonGammaH :
    ContinuousOn (periodicTwoHorizonGammaH 0) (Ioo (-3 : ℝ) (-1)) := by
  intro z₀ hz₀
  have hz_mem : z₀ ∈ Ioo ((-3 + z₀) / 2) ((z₀ + -1) / 2) :=
    ⟨by linarith [hz₀.1], by linarith [hz₀.2]⟩
  obtain ⟨M, _, hbd⟩ := gammaHIntegrand_bounds_Icc
    (a := (-3 + z₀) / 2) (b := (z₀ + -1) / 2)
    (by linarith [hz₀.1]) (by linarith [hz₀.1, hz₀.2]) (by linarith [hz₀.2])
  have hint_cont : ContinuousAt (fun z ↦ ∫ r in (0 : ℝ)..1, gammaHIntegrand r z) z₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (F := fun z r ↦ gammaHIntegrand r z) (bound := fun _ ↦ M)
      (Eventually.of_forall fun z ↦ by
        rw [uIoc_of_le zero_le_one]
        exact (gammaHIntegrand_cont_r z).aestronglyMeasurable measurableSet_Ioc) ?_
      intervalIntegrable_const (Eventually.of_forall fun r hr ↦ by
        rw [uIoc_of_le zero_le_one] at hr; exact (gammaHIntegrand_cont_z hr.1).continuousAt)
    filter_upwards [isOpen_Ioo.mem_nhds hz_mem] with z hz
    refine Eventually.of_forall fun r hr ↦ ?_
    rw [uIoc_of_le zero_le_one] at hr; rw [Real.norm_eq_abs]; exact hbd r hr z ⟨hz.1.le, hz.2.le⟩
  change ContinuousWithinAt (fun z ↦ wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z) -
    ∫ r in (0 : ℝ)..1, gammaHIntegrand r z) (Ioo (-3 : ℝ) (-1)) z₀
  exact (continuous_wlpGamma_one.continuousAt.sub hint_cont).continuousWithinAt

private lemma intervalIntegrable_half_r_div_sq_add_sq {c : ℝ} (hc0 : 0 < c) :
    IntervalIntegrable (fun r : ℝ ↦ (1 / 2) * (r / (r ^ 2 + c ^ 2))) volume 0 1 :=
  (continuous_const.mul (continuous_id.div ((continuous_pow 2).add continuous_const)
    fun r ↦ (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hc0)).ne')).intervalIntegrable
    0 1

private lemma integral_half_r_div_sq_add_sq_le {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    (∫ r in (0 : ℝ)..1, (1 / 2) * (r / (r ^ 2 + c ^ 2))) ≤
      (1 / 4) * Real.log 5 - (1 / 2) * Real.log c := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (1 / 4) * Real.log (x ^ 2 + c ^ 2))
        ((1 / 2) * (r / (r ^ 2 + c ^ 2))) r := fun r _ ↦ by
    have hden : r ^ 2 + c ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hc0)).ne'
    have hd := ((hasDerivAt_pow 2 r).add_const (c ^ 2)).log hden
    refine (hd.const_mul (1 / 4 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hden]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_half_r_div_sq_add_sq hc0)]
  have h0 : (1 / 4 : ℝ) * Real.log ((0 : ℝ) ^ 2 + c ^ 2) = (1 / 2) * Real.log c := by
    rw [zero_pow two_ne_zero, zero_add, Real.log_pow]; push_cast; ring
  have h1 : Real.log (1 + c ^ 2) ≤ Real.log 5 :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [one_pow, h0]; linarith [h1]

private lemma exists_exp_periodicTwoHorizonGammaH_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Ioo (-3 : ℝ) (-1),
      Real.exp (periodicTwoHorizonGammaH 0 z) ≤
        C * ((z + 3) ^ (-(1 / 2 : ℝ)) + (-1 - z) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (continuous_wlpGamma_one.continuousOn : ContinuousOn _ (Icc (-3 : ℝ) (-1)))
  obtain ⟨C₂, hC₂, hb₂⟩ := axis_periodicRod_bounds (L := 8) (m := 1) (a := 3) (b := 5)
    (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
  set C_E : ℝ := (∑' n : ℕ, (1 / 9 : ℝ) / ((n : ℝ) + 1) ^ 2) + C₂
  have _hCE : 0 ≤ C_E := add_nonneg (tsum_nonneg fun _ ↦ by positivity) hC₂
  set K : ℝ := M₀ + (1 / 2) * Real.log 5 + C_E ^ 2 / 2
  refine ⟨Real.exp K, (Real.exp_pos K).le, fun z hz ↦ ?_⟩
  set a : ℝ := z + 3
  set b : ℝ := -1 - z
  have ha0 : 0 < a := by dsimp [a]; linarith [hz.1]
  have ha2 : a < 2 := by dsimp [a]; linarith [hz.2]
  have hb0 : 0 < b := by dsimp [b]; linarith [hz.2]
  have hb2 : b < 2 := by dsimp [b]; linarith [hz.1]
  have hM₀_z : wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z) ≤ M₀ :=
    hM₀ ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
  let g : ℝ → ℝ := fun r ↦
    (1 / 2) * (r / (r ^ 2 + a ^ 2)) + (1 / 2) * (r / (r ^ 2 + b ^ 2)) + C_E ^ 2 / 2
  have hpt : ∀ r ∈ Ioo (0 : ℝ) 1, -gammaHIntegrand r z ≤ g r := fun r hr ↦ by
    have hrIoc : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
    set E : ℝ := (∑' n : ℕ, partialZ (periodicRodTerm 8 1 n) (r, z + 2)) +
      partialZ (periodicRod 8 1) (r, z - 2)
    have hE_bd : |E| ≤ C_E := by
      have htail := (periodicRod8_tail_bounds hrIoc
        (w := z + 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩).2
      have hax : |partialZ (periodicRod 8 1) (r, z - 2)| ≤ C₂ := by
        rw [show z - 2 = -(2 - z) by ring, partialZ_periodicRod_neg_z hr.1, abs_neg]
        exact (hb₂ r hrIoc (2 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩).2
      exact (abs_add_le _ _).trans (add_le_add htail hax)
    have hσz : partialZ periodicTwoHorizonSigma (r, z) =
        ((rodRPlus 1 (r, z + 2))⁻¹ - (rodRMinus 1 (r, z + 2))⁻¹) + E := by
      rw [partialZ_periodicTwoHorizonSigma hr.1,
        partialZ_periodicRod (by norm_num) one_pos hr.1, partialZ_rodPot 1 hr.1]
      dsimp [E]; ring
    have hσz_sq : partialZ periodicTwoHorizonSigma (r, z) ^ 2 ≤
        2 * ((r ^ 2 + a ^ 2)⁻¹ + (r ^ 2 + b ^ 2)⁻¹) + 2 * C_E ^ 2 := by
      rw [hσz]
      have hp_inv : 0 ≤ (rodRPlus 1 (r, z + 2))⁻¹ := (inv_pos.mpr (rodRPlus_pos hr.1)).le
      have hm_inv : 0 ≤ (rodRMinus 1 (r, z + 2))⁻¹ := (inv_pos.mpr (rodRMinus_pos hr.1)).le
      have h1 : (rodRPlus 1 (r, z + 2))⁻¹ ^ 2 = (r ^ 2 + a ^ 2)⁻¹ := by
        rw [show (rodRPlus 1 (r, z + 2))⁻¹ ^ 2 = (rodRPlus 1 (r, z + 2) ^ 2)⁻¹ by ring,
          rodRPlus_sq]; dsimp [a]; ring_nf
      have h2 : (rodRMinus 1 (r, z + 2))⁻¹ ^ 2 = (r ^ 2 + b ^ 2)⁻¹ := by
        rw [show (rodRMinus 1 (r, z + 2))⁻¹ ^ 2 = (rodRMinus 1 (r, z + 2) ^ 2)⁻¹ by ring,
          rodRMinus_sq]; dsimp [b]; ring_nf
      have hE_sq : E ^ 2 ≤ C_E ^ 2 := sq_le_sq' (abs_le.mp hE_bd).1 (abs_le.mp hE_bd).2
      nlinarith [mul_nonneg hp_inv hm_inv,
        sq_nonneg (((rodRPlus 1 (r, z + 2))⁻¹ - (rodRMinus 1 (r, z + 2))⁻¹) - E)]
    have hr4 : 0 ≤ r / 4 := div_nonneg hr.1.le (by norm_num)
    have hneg_le : -gammaHIntegrand r z ≤
        (r / 4) * partialZ periodicTwoHorizonSigma (r, z) ^ 2 := by
      dsimp [gammaHIntegrand]
      nlinarith [mul_nonneg hr4 (sq_nonneg (partialRho periodicTwoHorizonSigma (r, z) + 2 / r))]
    have hr_mul := hneg_le.trans (mul_le_mul_of_nonneg_left hσz_sq hr4)
    have hr_eq : (r / 4) * (2 * ((r ^ 2 + a ^ 2)⁻¹ + (r ^ 2 + b ^ 2)⁻¹) + 2 * C_E ^ 2) =
        (1 / 2) * (r / (r ^ 2 + a ^ 2)) + (1 / 2) * (r / (r ^ 2 + b ^ 2)) +
          (r / 2) * C_E ^ 2 := by ring
    have hr_const : (r / 2) * C_E ^ 2 ≤ C_E ^ 2 / 2 := by nlinarith [hr.2, sq_nonneg C_E]
    dsimp [g]; linarith
  have ha_int := intervalIntegrable_half_r_div_sq_add_sq ha0
  have hb_int := intervalIntegrable_half_r_div_sq_add_sq hb0
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_gammaHIntegrand hz).neg ((ha_int.add hb_int).add intervalIntegrable_const)
    hpt
  rw [show (∫ u in (0 : ℝ)..1, (-fun r ↦ gammaHIntegrand r z) u) =
      -(∫ r in (0 : ℝ)..1, gammaHIntegrand r z) from intervalIntegral.integral_neg,
    intervalIntegral.integral_add (ha_int.add hb_int) intervalIntegrable_const,
    intervalIntegral.integral_add ha_int hb_int, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, one_smul] at hmono
  have hγ_le : periodicTwoHorizonGammaH 0 z ≤
      K - (1 / 2) * Real.log a - (1 / 2) * Real.log b := by
    change wlpGamma periodicTwoHorizonQ periodicTwoHorizonSigma (1, z) -
      ∫ r in (0 : ℝ)..1, gammaHIntegrand r z ≤ _
    dsimp [K]
    linarith [hM₀_z, hmono, integral_half_r_div_sq_add_sq_le ha0 ha2,
      integral_half_r_div_sq_add_sq_le hb0 hb2]
  have hexp_le : Real.exp (periodicTwoHorizonGammaH 0 z) ≤
      Real.exp K * (a ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr hγ_le
    rw [show a ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * Real.log a) by
        rw [Real.rpow_def_of_pos ha0, mul_comm],
      show b ^ (-(1 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ) * Real.log b) by
        rw [Real.rpow_def_of_pos hb0, mul_comm], ← Real.exp_add, ← Real.exp_add]
    exact h1.trans_eq (by congr 1; ring)
  have hrpow_le : a ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) ≤
      a ^ (-(1 / 2 : ℝ)) + b ^ (-(1 / 2 : ℝ)) := by
    have ha_nn : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha0.le _
    have hb_nn : 0 ≤ b ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hb0.le _
    rcases le_or_gt (1 : ℝ) a with ha1 | ha1
    · have ha_le1 : a ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos one_pos ha1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      nlinarith
    · have hb1 : (1 : ℝ) ≤ b := by dsimp [a, b] at *; linarith
      have hb_le1 : b ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos one_pos hb1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      nlinarith
  exact hexp_le.trans (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos K).le)

/-- Exponential of the horizon limit $\gamma_H(i, \cdot)$ is interval-integrable on
`[southPole ph i, northPole ph i]` for `periodicHorizonsTwoWitness`. -/
theorem intervalIntegrable_exp_periodicTwoHorizonGammaH (i : Fin 2) :
    IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH i z)) volume
      (southPole periodicHorizonsTwoWitness i)
      (northPole periodicHorizonsTwoWitness i) := by
  have hint0 : IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 z))
      volume (-3) (-1) := by
    obtain ⟨C, _, hbd⟩ := exists_exp_periodicTwoHorizonGammaH_bound
    have h_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 2 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h_left : IntervalIntegrable (fun z : ℝ ↦ (z + 3) ^ (-(1 / 2 : ℝ)))
        volume (-3) (-1) := by
      convert h_rpow.comp_add_right 3 using 1 <;> norm_num
    have h_right : IntervalIntegrable (fun z : ℝ ↦ (-1 - z) ^ (-(1 / 2 : ℝ)))
        volume (-3) (-1) := by
      convert (h_rpow.comp_sub_left (-1)).symm using 1 <;> norm_num
    have hdom_int : IntervalIntegrable
        (fun z : ℝ ↦ C * ((z + 3) ^ (-(1 / 2 : ℝ)) + (-1 - z) ^ (-(1 / 2 : ℝ))))
        volume (-3) (-1) :=
      (h_left.add h_right).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hdom_int ⊢
    refine Integrable.mono' hdom_int
      (continuousOn_periodicTwoHorizonGammaH.rexp.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hbd z hz
  have hpole := periodicHorizons_two_witness_poles
  fin_cases i
  · change IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 z)) volume
      (southPole periodicHorizonsTwoWitness 0) (northPole periodicHorizonsTwoWitness 0)
    rw [hpole.1, hpole.2.1]; exact hint0
  · change IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH 1 z)) volume
      (southPole periodicHorizonsTwoWitness 1) (northPole periodicHorizonsTwoWitness 1)
    rw [hpole.2.2.1, hpole.2.2.2.1]
    have heq : (fun z : ℝ ↦ Real.exp (periodicTwoHorizonGammaH 1 z)) =
        fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 (-z)) := by
      ext z; simp [periodicTwoHorizonGammaH]
    rw [heq]
    have hneg := (IntervalIntegrable.iff_comp_neg (f := fun z ↦
      Real.exp (periodicTwoHorizonGammaH 0 z)) (a := (-3 : ℝ)) (b := (-1 : ℝ))).mp hint0
    simpa using hneg.symm

/-- Positivity of the horizon area of `H_0` for `periodicTwoHorizonGammaH`. -/
theorem horizonArea_periodicTwoHorizonGammaH_pos :
    0 < horizonArea (periodicTwoHorizonGammaH 0)
      (southPole periodicHorizonsTwoWitness 0)
      (northPole periodicHorizonsTwoWitness 0) := by
  have hpole := periodicHorizons_two_witness_poles
  have hInt : IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 z))
      volume (-3) (-1) := by
    have h := intervalIntegrable_exp_periodicTwoHorizonGammaH 0
    rwa [hpole.1, hpole.2.1] at h
  rw [hpole.1, hpole.2.1, horizonArea_def]
  refine mul_pos (by positivity) ?_
  have hsub : ∀ u v : ℝ, -3 ≤ u → u ≤ v → v ≤ -1 →
      IntervalIntegrable (fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 z)) volume u v :=
    fun u v hu huv hv ↦ hInt.mono_set (by
      rw [uIcc_of_le huv, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc hu hv)
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (-3) (-2.5) le_rfl (by norm_num) (by norm_num))
    (hsub (-2.5) (-1.5) (by norm_num) (by norm_num) (by norm_num))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (-3) (-1.5) le_rfl (by norm_num) (by norm_num))
    (hsub (-1.5) (-1) (by norm_num) (by norm_num) le_rfl)
  have hi1 : 0 ≤ ∫ z in (-3 : ℝ)..(-2.5), Real.exp (periodicTwoHorizonGammaH 0 z) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (Real.exp_pos _).le
  have hi3 : 0 ≤ ∫ z in (-1.5 : ℝ)..(-1), Real.exp (periodicTwoHorizonGammaH 0 z) :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (Real.exp_pos _).le
  have hi2 : 0 < ∫ z in (-2.5 : ℝ)..(-1.5), Real.exp (periodicTwoHorizonGammaH 0 z) :=
    intervalIntegral.integral_pos (by norm_num)
      ((continuousOn_periodicTwoHorizonGammaH.mono fun z hz ↦
        ⟨by linarith [hz.1], by linarith [hz.2]⟩).rexp)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨-2, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩
  linarith [hsp1, hsp2, hi1, hi2, hi3]

theorem horizonArea_periodicTwoHorizonGammaH_eq :
    horizonArea (periodicTwoHorizonGammaH 1)
        (southPole periodicHorizonsTwoWitness 1)
        (northPole periodicHorizonsTwoWitness 1) =
      horizonArea (periodicTwoHorizonGammaH 0)
        (southPole periodicHorizonsTwoWitness 0)
        (northPole periodicHorizonsTwoWitness 0) := by
  have hpole := periodicHorizons_two_witness_poles
  rw [hpole.1, hpole.2.1, hpole.2.2.1, hpole.2.2.2.1, horizonArea_def, horizonArea_def]
  congr 1
  have heq : (fun z ↦ Real.exp (periodicTwoHorizonGammaH 1 z)) =
      fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 (-z)) := by
    ext z
    simp [periodicTwoHorizonGammaH]
  rw [heq]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun z ↦ Real.exp (periodicTwoHorizonGammaH 0 z)) (a := (1 : ℝ)) (b := 3)
  simpa using hcomp

/-- **Joint non-vacuity witness**: the explicit static two-horizon potential
`(periodicTwoHorizonSigma, 0, periodicTwoHorizonQ)` jointly inhabits
`IsPeriodicStationaryAxisymmetric` on `periodicHorizonsTwoWitness` (with equal horizon areas
and $J = 0$), `IsReducedEinsteinOn`, and $z$-evenness around $0$, $-2$, $+2$, and every lifted
horizon center `cyclicCenter`. -/
theorem stationary_two_horizon_nonvacuity :
    let A0 : ℝ := horizonArea (periodicTwoHorizonGammaH 0)
      (southPole periodicHorizonsTwoWitness 0) (northPole periodicHorizonsTwoWitness 0)
    IsPeriodicStationaryAxisymmetric periodicHorizonsTwoWitness (fun _ ↦ A0) (fun _ ↦ 0)
        (fun _ ↦ 0) periodicTwoHorizonGammaH periodicTwoHorizonSigma (fun _ ↦ 0)
        periodicTwoHorizonQ ∧
      IsReducedEinsteinOn periodicTwoHorizonSigma (fun _ ↦ 0) meridionalHalfPlane ∧
      IsZEvenAt periodicTwoHorizonSigma 0 ∧
      IsZEvenAt periodicTwoHorizonSigma (-2) ∧
      IsZEvenAt periodicTwoHorizonSigma 2 ∧
      (∀ k : ℤ, IsZEvenAt periodicTwoHorizonSigma
        (cyclicCenter periodicHorizonsTwoWitness k)) ∧
      (∀ z ∈ Ioo (axisLeft periodicHorizonsTwoWitness 0)
        (axisRight periodicHorizonsTwoWitness 0),
          Tendsto (fun ρ ↦ periodicTwoHorizonQ (ρ, z)) (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  have h0ρ : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := by ext q; rw [partialRho_def]; simp
  have hω_cd : ContDiffOn ℝ 2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) meridionalHalfPlane := contDiffOn_const
  have hq_cd1 : ContDiffOn ℝ 1 periodicTwoHorizonQ meridionalHalfPlane :=
    contDiffOn_periodicTwoHorizonQ.of_le (by norm_num)
  have hJT : totalAngularMomentum (N := 2) (fun _ ↦ 0) = 0 :=
    totalAngularMomentum_zero 2
  have hax0 : ∀ z ∈ Ioo (axisLeft periodicHorizonsTwoWitness 0)
      (axisRight periodicHorizonsTwoWitness 0),
      Tendsto (fun ρ ↦ periodicTwoHorizonQ (ρ, z)) (𝓝[>] 0) (𝓝 0) := fun z hz ↦ by
    have hpole := periodicHorizons_two_witness_poles
    rw [hpole.2.2.2.2.1, hpole.2.2.2.2.2] at hz
    exact tendsto_periodicTwoHorizonQ_axis hz
  rw [isPeriodicStationaryAxisymmetric_def]
  refine ⟨⟨contDiffOn_periodicTwoHorizonSigma, hω_cd, hq_cd1, ?_, ?_, ?_, ?_, ?_, ?_,
      isQQuadratureOn_periodicTwoHorizonQ, hax0, ?_, ?_⟩,
      isReducedEinsteinOn_periodicTwoHorizonSigma,
      isZEvenAt_periodicTwoHorizonSigma_zero,
      isZEvenAt_periodicTwoHorizonSigma_neg_two,
      isZEvenAt_periodicTwoHorizonSigma_two,
      isZEvenAt_periodicTwoHorizonSigma_cyclicCenter, hax0⟩
  · intro ρ z _
    rw [periodicHorizons_two_witness_L]
    exact periodicTwoHorizonSigma_add_period ρ z
  · intro ρ z _
    simp [hJT]
  · intro k
    simp [hJT]
  · intro i
    norm_num
  · intro i z hz
    refine ⟨tendsto_horizon_mul_partialRho_periodicTwoHorizonSigma i hz, ?_⟩
    rw [h0ρ]
    exact tendsto_const_nhds
  · intro k z hz
    refine ⟨tendsto_axis_partialRho_periodicTwoHorizonSigma k hz, tendsto_const_nhds⟩
  · intro i z hz
    exact tendsto_wlpGamma_periodicTwoHorizon i hz
  · intro i
    refine ⟨intervalIntegrable_exp_periodicTwoHorizonGammaH i, ?_⟩
    fin_cases i
    · dsimp
    · exact horizonArea_periodicTwoHorizonGammaH_eq

end TwoHorizonQAndNonVacuity

end Papers.arxiv_2602_22501

end

