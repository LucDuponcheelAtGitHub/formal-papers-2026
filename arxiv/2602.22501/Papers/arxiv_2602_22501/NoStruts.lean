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

public import Papers.arxiv_2602_22501.PeriodicTwoHorizon

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absence of Axis Struts for Symmetric Periodic Multi-Horizon Data (`Proposition 1`)

Formalizes **Proposition 1** (`double_periodic_Kerr.tex:305-327`),
establishing regularity along every axis component ($q(\rho, z) \to 0$ as $\rho \to 0^+$) for
periodic stationary and axisymmetric multi-horizon black hole data with reflection symmetries.

## Main declarations

* `Papers.arxiv_2602_22501.IsZEvenOnHalfPlane`, `IsZOddOnHalfPlane`,
  `IsZShiftedOddOnHalfPlane`: $z$-reflection parities restricted to $\{\rho > 0\}$ with
  partial-derivative and cyclic-lift transfer lemmas.
* `Papers.arxiv_2602_22501.q_const_on_axis_component_of_tendsto_integral`,
  `tendsto_integral_qOneFormZ_zero_of_bounds`, `q_rect_three_segment_identity`: axis constancy
  and rectangular contour integral identity for the $q$ $1$-form.
* `Papers.arxiv_2602_22501.qOneFormRho_reflect_of_even_even`,
  `qOneFormZ_reflect_of_even_even`, `qOneFormRho_reflect_of_even_shiftedOdd`,
  `qOneFormZ_reflect_of_even_shiftedOdd`, `q_eq_of_center_symmetry`: reflection laws for the
  $q$ $1$-form and induced $z$-evenness of $q$ around horizon centers.
* `Papers.arxiv_2602_22501.equidistant_centers_of_sigma_even`,
  `centerMidpoint_mem_Ioo_of_equal_mass`: equidistant spacing and equal-mass midpoint containment.
* `Papers.arxiv_2602_22501.prop_no_struts_shifted_odd`, `prop_no_struts_odd`,
  `prop_no_struts_even_midpoints_odd_N`, `prop_no_struts_even_midpoints_energy`: full
  no-struts theorems for center-odd / shifted-odd data, odd-$N$ midpoint-even data, and arbitrary
  $N$ midpoint-even Einstein data via the `REE2` energy-flux divergence identity.
* `Papers.arxiv_2602_22501.midpoint_even_symmetry_alone_not_vanishing`,
  `prop_no_struts_nonvacuity`: analytic counterexample showing `REE2` cannot be omitted in the
  even-$N$ midpoint-even case, and joint non-vacuity wiring through `periodicHorizonsTwoWitness`.

## Source correspondence

* `double_periodic_Kerr.tex:283-327`: reflection parities, contour
  cancellation around each horizon, and vanishing of the conical defect function $q$ on the axis.

## Formalization Notes

* Line 309 (`prop_no_struts`): in the midpoint-even case with even $N$ (such as $N = 2$
  counter-rotating black holes), $\sigma$-evenness at centers $z_i$ and $\omega$-evenness at
  midpoints $(z_{i+1} + z_i)/2$ do not algebraically force $\omega$ to be shifted-odd around $z_i$
  or make $\int_{\mu_0}^{\mu_1} q_z\,dz$ vanish (`midpoint_even_symmetry_alone_not_vanishing`);
  the full reduced Einstein equation (`REE2`) together with vanishing boundary energy flux is
  used to obtain shifted-odd symmetry around each $z_k$ (`prop_no_struts_even_midpoints_energy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Half-Plane Reflection Symmetries, Period Shifts, and Center Spacing -/

section HalfPlaneReflections

/-- $f$ is $z$-even on the meridional half-plane $\{\rho > 0\}$ with respect to $z_0$:
$f(\rho, z_0 + \delta) = f(\rho, z_0 - \delta)$ for all $\rho > 0$ and $\delta \in \mathbb{R}$. -/
def IsZEvenOnHalfPlane (f : ℝ × ℝ → ℝ) (z₀ : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) = f (ρ, z₀ - δ)

theorem isZEvenOnHalfPlane_def (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZEvenOnHalfPlane f z₀ ↔ ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) = f (ρ, z₀ - δ) := Iff.rfl

/-- $f$ is $z$-odd on $\{\rho > 0\}$ with respect to $z_0$. -/
def IsZOddOnHalfPlane (f : ℝ × ℝ → ℝ) (z₀ : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) = -f (ρ, z₀ - δ)

theorem isZOddOnHalfPlane_def (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddOnHalfPlane f z₀ ↔ ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) = -f (ρ, z₀ - δ) := Iff.rfl

/-- $f$ is shifted $z$-odd on $\{\rho > 0\}$ around $z_0$ with shift value $C$:
$f(\rho, z_0 + \delta) + f(\rho, z_0 - \delta) = 2 C$ on $\{\rho > 0\}$. -/
def IsZShiftedOddOnHalfPlane (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) : Prop :=
  ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) + f (ρ, z₀ - δ) = 2 * C

theorem isZShiftedOddOnHalfPlane_def (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) :
    IsZShiftedOddOnHalfPlane f z₀ C ↔
      ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) + f (ρ, z₀ - δ) = 2 * C := Iff.rfl

theorem IsZEvenAt.toHalfPlane {f : ℝ × ℝ → ℝ} {z₀ : ℝ} (hf : IsZEvenAt f z₀) :
    IsZEvenOnHalfPlane f z₀ := fun ρ δ _ ↦ (isZEvenAt_def f z₀).mp hf ρ δ

theorem IsZOddAt.toHalfPlane {f : ℝ × ℝ → ℝ} {z₀ : ℝ} (hf : IsZOddAt f z₀) :
    IsZOddOnHalfPlane f z₀ := fun ρ δ _ ↦ (isZOddAt_def f z₀).mp hf ρ δ

theorem IsZShiftedOddAt.toHalfPlane {f : ℝ × ℝ → ℝ} {z₀ C : ℝ} (hf : IsZShiftedOddAt f z₀ C) :
    IsZShiftedOddOnHalfPlane f z₀ C := fun ρ δ _ ↦ (isZShiftedOddAt_def f z₀ C).mp hf ρ δ

theorem isZEvenOnHalfPlane_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZEvenOnHalfPlane f z₀ ↔ ∀ ρ z : ℝ, 0 < ρ → f (ρ, 2 * z₀ - z) = f (ρ, z) :=
  ⟨fun h ρ x hρ ↦ by simpa [show z₀ + (z₀ - x) = 2 * z₀ - x by ring] using h ρ (z₀ - x) hρ,
   fun h ρ x hρ ↦ by simpa [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] using h ρ (z₀ - x) hρ⟩

theorem isZOddOnHalfPlane_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddOnHalfPlane f z₀ ↔ ∀ ρ z : ℝ, 0 < ρ → f (ρ, 2 * z₀ - z) = -f (ρ, z) :=
  ⟨fun h ρ x hρ ↦ by simpa [show z₀ + (z₀ - x) = 2 * z₀ - x by ring] using h ρ (z₀ - x) hρ,
   fun h ρ x hρ ↦ by
     have hx := h ρ (z₀ - x) hρ; rw [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] at hx; linarith⟩

theorem isZShiftedOddOnHalfPlane_iff_reflect (f : ℝ × ℝ → ℝ) (z₀ C : ℝ) :
    IsZShiftedOddOnHalfPlane f z₀ C ↔
      ∀ ρ z : ℝ, 0 < ρ → f (ρ, 2 * z₀ - z) + f (ρ, z) = 2 * C :=
  ⟨fun h ρ x hρ ↦ by simpa [show z₀ + (z₀ - x) = 2 * z₀ - x by ring] using h ρ (z₀ - x) hρ,
   fun h ρ x hρ ↦ by simpa [show 2 * z₀ - (z₀ - x) = z₀ + x by ring] using h ρ (z₀ - x) hρ⟩

theorem isZOddOnHalfPlane_iff_isZShiftedOddOnHalfPlane_zero (f : ℝ × ℝ → ℝ) (z₀ : ℝ) :
    IsZOddOnHalfPlane f z₀ ↔ IsZShiftedOddOnHalfPlane f z₀ 0 :=
  ⟨fun h ρ δ hρ ↦ by rw [h ρ δ hρ]; ring, fun h ρ δ hρ ↦ by linarith only [h ρ δ hρ]⟩

private lemma deriv_const_sub_const_mul {g : ℝ → ℝ} {s C x : ℝ} (_hs : s ≠ 0) :
    deriv (fun t ↦ C - s * g t) x = -s * deriv g x := by
  rw [deriv_const_sub, deriv_const_mul_field]
  ring

private lemma partialRho_reflect_of_sum_const {f : ℝ × ℝ → ℝ} {z₀ s C : ℝ} (hs : s ≠ 0)
    (hf : ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) + s * f (ρ, z₀ - δ) = C)
    {ρ δ : ℝ} (hρ : 0 < ρ) :
    partialRho f (ρ, z₀ + δ) = -s * partialRho f (ρ, z₀ - δ) := by
  have hfun : (fun r ↦ f (r, z₀ + δ)) =ᶠ[𝓝 ρ] fun r ↦ C - s * f (r, z₀ - δ) := by
    filter_upwards [eventually_gt_nhds hρ] with r hr; linarith only [hf r δ hr]
  rw [partialRho_def, partialRho_def, hfun.deriv_eq]; exact deriv_const_sub_const_mul hs

private lemma partialZ_reflect_of_sum_const {f : ℝ × ℝ → ℝ} {z₀ s C : ℝ} (hs : s ≠ 0)
    (hf : ∀ ρ δ : ℝ, 0 < ρ → f (ρ, z₀ + δ) + s * f (ρ, z₀ - δ) = C)
    {ρ δ : ℝ} (hρ : 0 < ρ) :
    partialZ f (ρ, z₀ + δ) = s * partialZ f (ρ, z₀ - δ) := by
  have href : (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ C - s * f (ρ, z₀ - δ - z) := by
    ext z; have := hf ρ (δ + z) hρ
    rw [show z₀ + (δ + z) = z₀ + δ + z by ring,
      show z₀ - (δ + z) = z₀ - δ - z by ring] at this; linarith only [this]
  have h1 : deriv (fun z ↦ f (ρ, z)) (z₀ + δ) = deriv (fun z ↦ f (ρ, z₀ + δ + z)) 0 := by
    rw [show (fun z ↦ f (ρ, z₀ + δ + z)) = fun z ↦ f (ρ, z + (z₀ + δ)) by ext z; ring_nf,
      deriv_comp_add_const (fun u ↦ f (ρ, u)) (z₀ + δ) 0, zero_add]
  have h2 : deriv (fun z ↦ f (ρ, z)) (z₀ - δ) = -deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 := by
    have hd : deriv (fun z ↦ f (ρ, z₀ - δ - z)) 0 = -deriv (fun z ↦ f (ρ, z)) (z₀ - δ) := by
      simpa using deriv_comp_const_sub (fun z ↦ f (ρ, z)) (z₀ - δ) 0
    linarith only [hd]
  rw [partialZ_def, partialZ_def]; dsimp only
  rw [h1, h2, href, deriv_const_sub_const_mul hs]; ring

theorem IsZEvenOnHalfPlane.partialRho {f : ℝ × ℝ → ℝ} {z₀ : ℝ}
    (hf : IsZEvenOnHalfPlane f z₀) : IsZEvenOnHalfPlane (partialRho f) z₀ := fun _ _ hρ ↦ by
  simpa using partialRho_reflect_of_sum_const (s := -1) (C := 0) (by norm_num)
    (fun r d hr ↦ by linarith only [hf r d hr]) hρ

theorem IsZEvenOnHalfPlane.partialZ {f : ℝ × ℝ → ℝ} {z₀ : ℝ}
    (hf : IsZEvenOnHalfPlane f z₀) : IsZOddOnHalfPlane (partialZ f) z₀ := fun _ _ hρ ↦ by
  simpa using partialZ_reflect_of_sum_const (s := -1) (C := 0) (by norm_num)
    (fun r d hr ↦ by linarith only [hf r d hr]) hρ

theorem IsZShiftedOddOnHalfPlane.partialRho {f : ℝ × ℝ → ℝ} {z₀ C : ℝ}
    (hf : IsZShiftedOddOnHalfPlane f z₀ C) : IsZOddOnHalfPlane (partialRho f) z₀ :=
  fun _ _ hρ ↦ by
    simpa using partialRho_reflect_of_sum_const (s := 1) (C := 2 * C) one_ne_zero
      (fun r d hr ↦ by simpa using hf r d hr) hρ

theorem IsZShiftedOddOnHalfPlane.partialZ {f : ℝ × ℝ → ℝ} {z₀ C : ℝ}
    (hf : IsZShiftedOddOnHalfPlane f z₀ C) : IsZEvenOnHalfPlane (partialZ f) z₀ :=
  fun _ _ hρ ↦ by
    simpa using partialZ_reflect_of_sum_const (s := 1) (C := 2 * C) one_ne_zero
      (fun r d hr ↦ by simpa using hf r d hr) hρ

private lemma add_int_period_eq {f : ℝ × ℝ → ℝ} {L s : ℝ}
    (hper : ∀ ρ z : ℝ, 0 < ρ → f (ρ, z + L) = f (ρ, z) + s)
    {ρ : ℝ} (hρ : 0 < ρ) (q : ℤ) (z : ℝ) :
    f (ρ, z + (q : ℝ) * L) = f (ρ, z) + (q : ℝ) * s := by
  induction q using Int.induction_on generalizing z with
  | zero => simp
  | succ q ih =>
    push_cast at ih ⊢
    rw [show z + ((q : ℝ) + 1) * L = (z + L) + (q : ℝ) * L by ring, ih (z + L), hper ρ z hρ]; ring
  | pred q ih =>
    push_cast at ih ⊢
    have h1 := hper ρ (z - L) hρ; rw [sub_add_cancel] at h1
    rw [show z + (-(q : ℝ) - 1) * L = (z - L) + (-(q : ℝ)) * L by ring, ih (z - L)]
    linarith only [h1]

/-- Extending half-plane $z$-evenness from the fundamental centers `ph.zc i` ($i : \mathrm{Fin}\,N$)
to all integer lifts `cyclicCenter ph k` ($k \in \mathbb{Z}$) via $L$-periodicity on $\{\rho > 0\}$.
-/
theorem isZEvenOnHalfPlane_cyclicCenter_of_fin {N : ℕ} (ph : PeriodicHorizons N)
    {σ : ℝ × ℝ → ℝ} (hper : ∀ ρ z : ℝ, 0 < ρ → σ (ρ, z + ph.L) = σ (ρ, z))
    (heven : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i)) :
    ∀ k : ℤ, IsZEvenOnHalfPlane σ (cyclicCenter ph k) := fun k ρ δ hρ ↦ by
  rw [cyclicCenter_def]
  have hp : ∀ r z : ℝ, 0 < r → σ (r, z + ph.L) = σ (r, z) + 0 := fun r z hr ↦ by
    simpa using hper r z hr
  rw [show ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L + δ =
      (ph.zc (cyclicMod ph k) + δ) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L by ring,
    show ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L - δ =
      (ph.zc (cyclicMod ph k) - δ) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L by ring,
    add_int_period_eq hp hρ, add_int_period_eq hp hρ, heven (cyclicMod ph k) ρ δ hρ]

/-- Extending shifted $z$-oddness from `ph.zc i` ($i : \mathrm{Fin}\,N$) to all `cyclicCenter ph k`
($k \in \mathbb{Z}$) when $\omega(\rho, z + L) = \omega(\rho, z) + s$ on $\{\rho > 0\}$. -/
theorem isZShiftedOddOnHalfPlane_cyclicCenter_of_fin {N : ℕ} (ph : PeriodicHorizons N)
    {ω : ℝ × ℝ → ℝ} {s : ℝ} (hper : ∀ ρ z : ℝ, 0 < ρ → ω (ρ, z + ph.L) = ω (ρ, z) + s)
    (hodd : ∀ i : Fin N, ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω (ph.zc i) C) :
    ∀ k : ℤ, ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) C := fun k ↦ by
  obtain ⟨C, hC⟩ := hodd (cyclicMod ph k)
  refine ⟨C + ((k / (N : ℤ) : ℤ) : ℝ) * s, fun ρ δ hρ ↦ ?_⟩
  rw [cyclicCenter_def]; have hsum := hC ρ δ hρ
  rw [show ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L + δ =
      (ph.zc (cyclicMod ph k) + δ) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L by ring,
    show ph.zc (cyclicMod ph k) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L - δ =
      (ph.zc (cyclicMod ph k) - δ) + ((k / (N : ℤ) : ℤ) : ℝ) * ph.L by ring,
    add_int_period_eq hper hρ, add_int_period_eq hper hρ]; linarith only [hsum]

/-- Under equal horizon half-lengths $m_i = m_0$, every center midpoint
$(z_k + z_{k+1}) / 2$ lies strictly inside the open axis component
$(z_k + m_k, z_{k+1} - m_{k+1})$. -/
theorem centerMidpoint_mem_Ioo_of_equal_mass {N : ℕ} (ph : PeriodicHorizons N)
    (hm : ∀ i : Fin N, ph.m i = ph.m ⟨0, ph.hn⟩) (k : ℤ) :
    (cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2 ∈
      Ioo (cyclicCenter ph k + cyclicMass ph k)
        (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) := by
  have hord := cyclicNorth_lt_cyclicSouth_succ ph k
  simp_rw [cyclicMass_def, hm] at hord ⊢; exact ⟨by linarith, by linarith⟩

private lemma axis0_eq_cyclic0 {N : ℕ} (ph : PeriodicHorizons N) :
    axisLeft ph ⟨0, ph.hn⟩ = cyclicCenter ph 0 + cyclicMass ph 0 ∧
    axisRight ph ⟨0, ph.hn⟩ = cyclicCenter ph 1 - cyclicMass ph 1 := by
  have h0z : (0 : ℤ) = ((⟨0, ph.hn⟩ : Fin N) : ℤ) := rfl
  refine ⟨by rw [axisLeft_def, northPole_def, h0z, cyclicCenter_natCast, cyclicMass_natCast], ?_⟩
  by_cases h1 : (0 : ℕ) + 1 < N
  · have h1z : (1 : ℤ) = ((⟨0 + 1, h1⟩ : Fin N) : ℤ) := rfl
    rw [axisRight_lt ph h1, southPole_def, h1z, cyclicCenter_natCast, cyclicMass_natCast]
  · have hN1 : N = 1 := by have := ph.hn; omega
    rw [axisRight_last ph h1, southPole_def, ← cyclicCenter_natCast ph ⟨0, ph.hn⟩,
      ← cyclicMass_natCast ph ⟨0, ph.hn⟩, ← h0z,
      show (1 : ℤ) = 0 + (N : ℤ) by subst hN1; norm_num,
      cyclicCenter_add_period, cyclicMass_add_period]; ring

private lemma horizon_partialRho_lim_all {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q) (j : ℤ)
    {z : ℝ} (hz : z ∈ Ioo (cyclicCenter ph j - cyclicMass ph j)
      (cyclicCenter ph j + cyclicMass ph j)) :
    Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 (-2)) := by
  rcases (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat with
    ⟨_, _, _, hσ_per, _, _, _, hH_bc, _, _, _, _, _⟩
  let i : Fin N := cyclicMod ph j; let qj : ℤ := j / (N : ℤ); let z' : ℝ := z - (qj : ℝ) * ph.L
  have hz' : z' ∈ Ioo (southPole ph i) (northPole ph i) := by
    rw [southPole_def, northPole_def]; rw [cyclicCenter_def, cyclicMass_def] at hz
    exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hev : (fun ρ ↦ ρ * partialRho σ (ρ, z)) =ᶠ[𝓝[>] 0] fun ρ ↦ ρ * partialRho σ (ρ, z') := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [show partialRho σ (ρ, z) = partialRho σ (ρ, z') by
      rw [show z = z' + (qj : ℝ) * ph.L by dsimp [z']; ring, partialRho_def, partialRho_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [eventually_gt_nhds (mem_Ioi.mp hρ)] with r hr
        have h1 := add_int_period_eq (f := σ) (L := ph.L) (s := 0)
          (fun a b ha ↦ by rw [hσ_per a b ha, add_zero]) hr qj z'
        simpa using h1)]
  exact (hH_bc i z' hz').1.congr' hev.symm

private lemma ioo_disjoint_le (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (hdisj : ∀ x ∈ Ioo a b, x ∉ Ioo c d) : b ≤ c ∨ d ≤ a := by
  by_contra! h
  have h1 : max a c < min b d := max_lt (lt_min hab h.2) (lt_min h.1 hcd)
  exact hdisj ((max a c + min b d) / 2)
    ⟨by linarith [le_max_left a c], by linarith [min_le_left b d]⟩
    ⟨by linarith [le_max_right a c], by linarith [min_le_right b d]⟩

/-- **Center-reflection geometry (`:315`)**: $\sigma$-evenness at every horizon center $z_i$
together with `Definition 1` forces reflection symmetry of adjacent axis gaps and horizon
half-lengths ($2 z_k - (z_{k+1} - m_{k+1}) = z_{k-1} + m_{k-1}$ and $m_{k+1} = m_{k-1}$),
and hence equidistant centers $z_{k+1} - z_k = L / N$ for all $k \in \mathbb{Z}$. -/
theorem equidistant_centers_of_sigma_even {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hσ_even : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i)) :
    (∀ k : ℤ, 2 * cyclicCenter ph k - (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) =
      cyclicCenter ph (k - 1) + cyclicMass ph (k - 1)) ∧
    (∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph (k - 1)) ∧
    (∀ k : ℤ, cyclicCenter ph (k + 1) - cyclicCenter ph k = ph.L / N) := by
  have hstat' := (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat
  have hσρ_cyc : ∀ k : ℤ, IsZEvenOnHalfPlane (partialRho σ) (cyclicCenter ph k) :=
    fun k ↦ (isZEvenOnHalfPlane_cyclicCenter_of_fin ph hstat'.2.2.2.1 hσ_even k).partialRho
  have hm_pos : ∀ j : ℤ, 0 < cyclicMass ph j := fun j ↦ by rw [cyclicMass_def]; exact ph.hm _
  have hgap_disj : ∀ (k j₁ j₂ : ℤ),
      2 * cyclicCenter ph k - (cyclicCenter ph j₁ + cyclicMass ph j₁) ≤
        cyclicCenter ph j₂ - cyclicMass ph j₂ ∨
      cyclicCenter ph j₂ + cyclicMass ph j₂ ≤
        2 * cyclicCenter ph k - (cyclicCenter ph (j₁ + 1) - cyclicMass ph (j₁ + 1)) := by
    intro k j₁ j₂
    refine ioo_disjoint_le
      (2 * cyclicCenter ph k - (cyclicCenter ph (j₁ + 1) - cyclicMass ph (j₁ + 1)))
      (2 * cyclicCenter ph k - (cyclicCenter ph j₁ + cyclicMass ph j₁))
      (cyclicCenter ph j₂ - cyclicMass ph j₂) (cyclicCenter ph j₂ + cyclicMass ph j₂)
      (by linarith only [cyclicNorth_lt_cyclicSouth_succ ph j₁]) (by linarith only [hm_pos j₂])
      fun w hw hhor ↦ ?_
    set z := 2 * cyclicCenter ph k - w
    have hz : z ∈ Ioo (cyclicCenter ph j₁ + cyclicMass ph j₁)
        (cyclicCenter ph (j₁ + 1) - cyclicMass ph (j₁ + 1)) :=
      ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
    have h1 : Tendsto (fun ρ ↦ ρ * partialRho σ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousWithinAt_id.tendsto).mul (hstat'.2.2.2.2.2.2.2.2.1 j₁ z hz).1
    have hev : (fun ρ ↦ ρ * partialRho σ (ρ, 2 * cyclicCenter ph k - z)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ρ * partialRho σ (ρ, z) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [(isZEvenOnHalfPlane_iff_reflect _ (cyclicCenter ph k)).mp (hσρ_cyc k)
        ρ z (mem_Ioi.mp hρ)]
    have hhor' : 2 * cyclicCenter ph k - z ∈ Ioo (cyclicCenter ph j₂ - cyclicMass ph j₂)
        (cyclicCenter ph j₂ + cyclicMass ph j₂) := by simpa [z, sub_sub_cancel] using hhor
    have hne : (-2 : ℝ) = 0 :=
      tendsto_nhds_unique ((horizon_partialRho_lim_all ph hstat j₂ hhor').congr' hev) h1
    norm_num at hne
  have hs_eq : ∀ k : ℤ,
      2 * cyclicCenter ph k - (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) =
        cyclicCenter ph (k - 1) + cyclicMass ph (k - 1) := fun k ↦ by
    have hgap1 := cyclicNorth_lt_cyclicSouth_succ ph k
    have hgap0 := cyclicNorth_lt_cyclicSouth_succ ph (k - 1); rw [sub_add_cancel] at hgap0
    rcases hgap_disj k k (k - 1) with hbad | h1
    · linarith only [hbad, hgap0, hm_pos (k - 1)]
    · have hd2 := hgap_disj k (k - 1) (k + 1); rw [sub_add_cancel] at hd2
      rcases hd2 with h2 | h2 <;> linarith only [h1, h2, hgap1, hm_pos (k + 1)]
  have hm_eq : ∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph (k - 1) := fun k ↦ by
    have hsk := hs_eq k
    have hgap2 := cyclicNorth_lt_cyclicSouth_succ ph (k - 2)
    have hgap3 := cyclicNorth_lt_cyclicSouth_succ ph (k + 1)
    have hd1 := hgap_disj k (k - 2) (k + 1); have hd2 := hgap_disj k (k + 1) (k - 1)
    rw [show (k - 2) + 1 = k - 1 by ring] at hgap2 hd1
    rw [show (k + 1) + 1 = k + 2 by ring] at hgap3 hd2
    rcases hd1 with hbad | hlo
    · linarith only [hbad, hsk, hgap2, hm_pos (k - 1)]
    · rcases hd2 with hhi | hhi <;> linarith only [hlo, hhi, hsk, hgap3, hm_pos (k + 1)]
  exact ⟨hs_eq, hm_eq, equidistant_centers_of_center_reflections ph
    (fun k ↦ by linarith only [hs_eq k]) hm_eq⟩

private lemma period_two_step_mul {f : ℤ → ℝ} (h2 : ∀ k : ℤ, f (k + 2) = f k)
    (m : ℕ) (t : ℤ) : f (t + (2 * m : ℕ)) = f t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [show t + ((2 * (m + 1) : ℕ) : ℤ) = (t + 2) + ((2 * m : ℕ) : ℤ) by push_cast; ring,
      ih (t + 2), h2]

private lemma period_two_odd_N_step {N : ℕ} (hodd : Odd N) (f : ℤ → ℝ)
    (hper : ∀ k : ℤ, f (k + N) = f k) (h2 : ∀ k : ℤ, f (k + 2) = f k) (k : ℤ) :
    f (k + 1) = f k := by
  obtain ⟨m, rfl⟩ := hodd; have h1 := hper k
  rw [show k + ((2 * m + 1 : ℕ) : ℤ) = (k + 1) + ((2 * m : ℕ) : ℤ) by push_cast; ring,
    period_two_step_mul h2 m (k + 1)] at h1; exact h1

/-- When $N$ is odd, alternating mass equality $m_{k+1} = m_{k-1}$ together with $N$-periodicity
forces all horizon half-lengths $m_i$ to be equal. -/
theorem equal_mass_of_sigma_even_odd_N {N : ℕ} (ph : PeriodicHorizons N) (hodd : Odd N)
    (hm_alt : ∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph (k - 1)) :
    ∀ i : Fin N, ph.m i = ph.m ⟨0, ph.hn⟩ := by
  have hstep : ∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph k :=
    period_two_odd_N_step hodd (cyclicMass ph) (cyclicMass_add_period ph) fun k ↦ by
      simpa [show k + 1 + 1 = k + 2 by ring, sub_add_cancel] using hm_alt (k + 1)
  have hconst : ∀ n : ℕ, cyclicMass ph (n : ℤ) = cyclicMass ph 0 := fun n ↦ by
    induction n with | zero => rfl | succ n ih => push_cast; rw [hstep (n : ℤ), ih]
  intro i
  rw [← cyclicMass_natCast ph i, ← cyclicMass_natCast ph ⟨0, ph.hn⟩]
  exact hconst i.1

end HalfPlaneReflections

/-! ### 2. Axis Constancy, Rectangular Contour Identity, and `q` 1-Form Reflections -/

section ContourAndReflections

private lemma mem_uIcc_pos {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ uIcc a b) : 0 < r :=
  (lt_min ha hb).trans_le ((mem_uIcc.mp hr).elim (fun h ↦ (min_le_left _ _).trans h.1)
    (fun h ↦ (min_le_right _ _).trans h.1))

private lemma integral_qOneFormZ_eq_sub {σ ω q : ℝ × ℝ → ℝ}
    (hq_cd : ContDiffOn ℝ 1 q meridionalHalfPlane)
    (hq_quad : IsQQuadratureOn σ ω q meridionalHalfPlane)
    {ρ z₁ z₂ : ℝ} (hρ : 0 < ρ) :
    ∫ z in z₁..z₂, qOneFormZ σ ω (ρ, z) = q (ρ, z₂) - q (ρ, z₁) := by
  have hcd0 : ContDiffOn ℝ 0 (_root_.partialSnd q) meridionalHalfPlane := by
    have := hq_cd.partialSnd (n := 0) isOpen_meridionalHalfPlane; simpa using this
  have hcont : Continuous (fun z ↦ qOneFormZ σ ω (ρ, z)) :=
    (hcd0.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ hρ).congr
      fun z ↦ ((isQQuadratureOn_def _ _ _ _).mp hq_quad (ρ, z) hρ).2
  have hderiv : ∀ z ∈ uIcc z₁ z₂, HasDerivAt (fun t ↦ q (ρ, t)) (qOneFormZ σ ω (ρ, z)) z :=
    fun z _ ↦ by
      have hd := (hq_cd.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
        (show (ρ, z) ∈ meridionalHalfPlane from hρ)).hasDerivAt
      rwa [← partialZ_def, ((isQQuadratureOn_def _ _ _ _).mp hq_quad (ρ, z) hρ).2] at hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable z₁ z₂)

private lemma integral_qOneFormRho_eq_sub {σ ω q : ℝ × ℝ → ℝ}
    (hq_cd : ContDiffOn ℝ 1 q meridionalHalfPlane)
    (hq_quad : IsQQuadratureOn σ ω q meridionalHalfPlane)
    {ρ₀ ρ₁ z : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁) :
    ∫ r in ρ₀..ρ₁, qOneFormRho σ ω (r, z) = q (ρ₁, z) - q (ρ₀, z) := by
  have hcd0 : ContDiffOn ℝ 0 (_root_.partialFst q) meridionalHalfPlane := by
    have := hq_cd.partialFst (n := 0) isOpen_meridionalHalfPlane; simpa using this
  have hcont : ContinuousOn (fun r ↦ qOneFormRho σ ω (r, z)) (uIcc ρ₀ ρ₁) :=
    (hcd0.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hr ↦ mem_uIcc_pos hρ₀ hρ₁ hr).congr
      fun r hr ↦ ((isQQuadratureOn_def _ _ _ _).mp hq_quad (r, z)
        (mem_uIcc_pos hρ₀ hρ₁ hr)).1.symm
  have hderiv : ∀ r ∈ uIcc ρ₀ ρ₁, HasDerivAt (fun s ↦ q (s, z)) (qOneFormRho σ ω (r, z)) r :=
    fun r hr ↦ by
      have hrm : (r, z) ∈ meridionalHalfPlane := mem_uIcc_pos hρ₀ hρ₁ hr
      have hd := (hq_cd.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hrm).hasDerivAt
      rwa [← partialRho_def, ((isQQuadratureOn_def _ _ _ _).mp hq_quad (r, z) hrm).1] at hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- **Axis constancy (`:317`)**: if $q$ solves `Eq. (14)` on $\{\rho > 0\}$, the axial
integral $\int_{z_1}^{z_2} q_z(\rho, z)\,dz \to 0$ as $\rho \to 0^+$, and $q(\rho, z_1) \to q_1$,
$q(\rho, z_2) \to q_2$, then $q_1 = q_2$. -/
theorem q_const_on_axis_component_of_tendsto_integral
    {σ ω q : ℝ × ℝ → ℝ} {z₁ z₂ q₁ q₂ : ℝ}
    (hq_cd : ContDiffOn ℝ 1 q meridionalHalfPlane)
    (hq_quad : IsQQuadratureOn σ ω q meridionalHalfPlane)
    (hint : Tendsto (fun ρ ↦ ∫ z in z₁..z₂, qOneFormZ σ ω (ρ, z)) (𝓝[>] 0) (𝓝 0))
    (hq₁ : Tendsto (fun ρ ↦ q (ρ, z₁)) (𝓝[>] 0) (𝓝 q₁))
    (hq₂ : Tendsto (fun ρ ↦ q (ρ, z₂)) (𝓝[>] 0) (𝓝 q₂)) :
    q₁ = q₂ := by
  have hev : (fun ρ ↦ ∫ z in z₁..z₂, qOneFormZ σ ω (ρ, z)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ q (ρ, z₂) - q (ρ, z₁) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact integral_qOneFormZ_eq_sub hq_cd hq_quad (mem_Ioi.mp hρ)
  have heq : q₂ - q₁ = 0 := tendsto_nhds_unique ((hq₂.sub hq₁).congr' hev.symm) hint
  linarith only [heq]

/-- Uniform linear-$O(\rho)$ vanishing bound for $\int_{z_1}^{z_2} q_z(\rho, z)\,dz$ as
$\rho \to 0^+$. -/
theorem tendsto_integral_qOneFormZ_zero_of_bounds
    {σ ω : ℝ × ℝ → ℝ} {z₁ z₂ C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hz : z₁ ≤ z₂)
    (hbd : ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc z₁ z₂, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ) :
    Tendsto (fun ρ ↦ ∫ z in z₁..z₂, qOneFormZ σ ω (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := C * (z₂ - z₁)
  have hlin : ∀ a : ℝ, Tendsto (fun ρ : ℝ ↦ a * ρ) (𝓝[>] 0) (𝓝 0) := fun a ↦ by
    have hc : Continuous (fun ρ : ℝ ↦ a * ρ) := continuous_const.mul continuous_id
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlin (-K)) (hlin K) ?_ ?_ <;>
  · filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ
    have hpt : ∀ z ∈ uIoc z₁ z₂, ‖qOneFormZ σ ω (ρ, z)‖ ≤ C * ρ := fun z hzm ↦ by
      rw [uIoc_of_le hz] at hzm
      simpa [Real.norm_eq_abs] using hbd ρ hρ z ⟨hzm.1.le, hzm.2⟩
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hz)] at hni
    have habs := abs_le.mp hni
    rw [show C * ρ * (z₂ - z₁) = K * ρ by dsimp [K]; ring] at habs
    linarith only [habs.1, habs.2]

/-- **Three-segment contour identity (`:319-325`)**: for any $\rho_0, \rho_1 > 0$ and
$z_a, z_b \in \mathbb{R}$,
$$q(\rho_0, z_b) - q(\rho_0, z_a) = \int_{\rho_0}^{\rho_1} q_\rho(r, z_a)\,dr +
\int_{z_a}^{z_b} q_z(\rho_1, z)\,dz - \int_{\rho_0}^{\rho_1} q_\rho(r, z_b)\,dr.$$ -/
theorem q_rect_three_segment_identity
    {σ ω q : ℝ × ℝ → ℝ} {ρ₀ ρ₁ z_a z_b : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (hq_cd : ContDiffOn ℝ 1 q meridionalHalfPlane)
    (hq_quad : IsQQuadratureOn σ ω q meridionalHalfPlane) :
    q (ρ₀, z_b) - q (ρ₀, z_a) =
      (∫ r in ρ₀..ρ₁, qOneFormRho σ ω (r, z_a)) +
      (∫ z in z_a..z_b, qOneFormZ σ ω (ρ₁, z)) -
      (∫ r in ρ₀..ρ₁, qOneFormRho σ ω (r, z_b)) := by
  rw [integral_qOneFormRho_eq_sub hq_cd hq_quad hρ₀ hρ₁,
    integral_qOneFormZ_eq_sub hq_cd hq_quad hρ₁,
    integral_qOneFormRho_eq_sub hq_cd hq_quad hρ₀ hρ₁]; ring

private lemma qOneFormRho_reflect_gen {σ ω : ℝ × ℝ → ℝ} {z₀ r z sω : ℝ}
    (hσeq : σ (r, 2 * z₀ - z) = σ (r, z))
    (hσρ : partialRho σ (r, 2 * z₀ - z) = partialRho σ (r, z))
    (hσz : partialZ σ (r, 2 * z₀ - z) = -partialZ σ (r, z))
    (hωρ : partialRho ω (r, 2 * z₀ - z) = sω * partialRho ω (r, z))
    (hωz : partialZ ω (r, 2 * z₀ - z) = -sω * partialZ ω (r, z)) (hs : sω ^ 2 = 1) :
    qOneFormRho σ ω (r, 2 * z₀ - z) = qOneFormRho σ ω (r, z) := by
  rw [qOneFormRho_def, qOneFormRho_def, wlpEta_apply, wlpEta_apply, hσeq, hσρ, hσz, hωρ, hωz]
  linear_combination (r / (4 * (r ^ 2 * Real.exp (σ (r, z))) ^ 2) *
    (partialRho ω (r, z) ^ 2 - partialZ ω (r, z) ^ 2)) * hs

private lemma qOneFormZ_reflect_gen {σ ω : ℝ × ℝ → ℝ} {z₀ r z sω : ℝ}
    (hσeq : σ (r, 2 * z₀ - z) = σ (r, z))
    (hσρ : partialRho σ (r, 2 * z₀ - z) = partialRho σ (r, z))
    (hσz : partialZ σ (r, 2 * z₀ - z) = -partialZ σ (r, z))
    (hωρ : partialRho ω (r, 2 * z₀ - z) = sω * partialRho ω (r, z))
    (hωz : partialZ ω (r, 2 * z₀ - z) = -sω * partialZ ω (r, z)) (hs : sω ^ 2 = 1) :
    qOneFormZ σ ω (r, 2 * z₀ - z) = -qOneFormZ σ ω (r, z) := by
  rw [qOneFormZ_def, qOneFormZ_def, wlpEta_apply, wlpEta_apply, hσeq, hσρ, hσz, hωρ, hωz]
  linear_combination (-r / 2 * (partialZ ω (r, z) * partialRho ω (r, z) /
    (r ^ 2 * Real.exp (σ (r, z))) ^ 2)) * hs

theorem qOneFormRho_reflect_of_even_even_onHalfPlane {σ ω : ℝ × ℝ → ℝ} {z₀ r z : ℝ} (hr : 0 < r)
    (hσ : IsZEvenOnHalfPlane σ z₀) (hω : IsZEvenOnHalfPlane ω z₀) :
    qOneFormRho σ ω (r, 2 * z₀ - z) = qOneFormRho σ ω (r, z) :=
  qOneFormRho_reflect_gen (sω := 1) ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ r z hr)
    ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ.partialRho r z hr)
    ((isZOddOnHalfPlane_iff_reflect _ z₀).mp hσ.partialZ r z hr)
    (by simpa using (isZEvenOnHalfPlane_iff_reflect _ z₀).mp hω.partialRho r z hr)
    (by simpa using (isZOddOnHalfPlane_iff_reflect _ z₀).mp hω.partialZ r z hr) (one_pow 2)

theorem qOneFormZ_reflect_of_even_even_onHalfPlane {σ ω : ℝ × ℝ → ℝ} {z₀ r z : ℝ} (hr : 0 < r)
    (hσ : IsZEvenOnHalfPlane σ z₀) (hω : IsZEvenOnHalfPlane ω z₀) :
    qOneFormZ σ ω (r, 2 * z₀ - z) = -qOneFormZ σ ω (r, z) :=
  qOneFormZ_reflect_gen (sω := 1) ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ r z hr)
    ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ.partialRho r z hr)
    ((isZOddOnHalfPlane_iff_reflect _ z₀).mp hσ.partialZ r z hr)
    (by simpa using (isZEvenOnHalfPlane_iff_reflect _ z₀).mp hω.partialRho r z hr)
    (by simpa using (isZOddOnHalfPlane_iff_reflect _ z₀).mp hω.partialZ r z hr) (one_pow 2)

theorem qOneFormRho_reflect_of_even_shiftedOdd_onHalfPlane {σ ω : ℝ × ℝ → ℝ} {z₀ C r z : ℝ}
    (hr : 0 < r) (hσ : IsZEvenOnHalfPlane σ z₀) (hω : IsZShiftedOddOnHalfPlane ω z₀ C) :
    qOneFormRho σ ω (r, 2 * z₀ - z) = qOneFormRho σ ω (r, z) :=
  qOneFormRho_reflect_gen (sω := -1) ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ r z hr)
    ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ.partialRho r z hr)
    ((isZOddOnHalfPlane_iff_reflect _ z₀).mp hσ.partialZ r z hr)
    (by simpa using (isZOddOnHalfPlane_iff_reflect _ z₀).mp hω.partialRho r z hr)
    (by simpa using (isZEvenOnHalfPlane_iff_reflect _ z₀).mp hω.partialZ r z hr) (by norm_num)

theorem qOneFormZ_reflect_of_even_shiftedOdd_onHalfPlane {σ ω : ℝ × ℝ → ℝ} {z₀ C r z : ℝ}
    (hr : 0 < r) (hσ : IsZEvenOnHalfPlane σ z₀) (hω : IsZShiftedOddOnHalfPlane ω z₀ C) :
    qOneFormZ σ ω (r, 2 * z₀ - z) = -qOneFormZ σ ω (r, z) :=
  qOneFormZ_reflect_gen (sω := -1) ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ r z hr)
    ((isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ.partialRho r z hr)
    ((isZOddOnHalfPlane_iff_reflect _ z₀).mp hσ.partialZ r z hr)
    (by simpa using (isZOddOnHalfPlane_iff_reflect _ z₀).mp hω.partialRho r z hr)
    (by simpa using (isZEvenOnHalfPlane_iff_reflect _ z₀).mp hω.partialZ r z hr) (by norm_num)

theorem qOneFormRho_reflect_of_even_even {σ ω : ℝ × ℝ → ℝ} {z₀ r z : ℝ}
    (hσ : IsZEvenAt σ z₀) (hω : IsZEvenAt ω z₀) :
    qOneFormRho σ ω (r, 2 * z₀ - z) = qOneFormRho σ ω (r, z) :=
  qOneFormRho_reflect_gen (sω := 1) ((isZEvenAt_iff_reflect _ z₀).mp hσ r z)
    ((isZEvenAt_iff_reflect _ z₀).mp hσ.partialRho r z)
    ((isZOddAt_iff_reflect _ z₀).mp hσ.partialZ r z)
    (by simpa using (isZEvenAt_iff_reflect _ z₀).mp hω.partialRho r z)
    (by simpa using (isZOddAt_iff_reflect _ z₀).mp hω.partialZ r z) (one_pow 2)

theorem qOneFormZ_reflect_of_even_even {σ ω : ℝ × ℝ → ℝ} {z₀ r z : ℝ}
    (hσ : IsZEvenAt σ z₀) (hω : IsZEvenAt ω z₀) :
    qOneFormZ σ ω (r, 2 * z₀ - z) = -qOneFormZ σ ω (r, z) :=
  qOneFormZ_reflect_gen (sω := 1) ((isZEvenAt_iff_reflect _ z₀).mp hσ r z)
    ((isZEvenAt_iff_reflect _ z₀).mp hσ.partialRho r z)
    ((isZOddAt_iff_reflect _ z₀).mp hσ.partialZ r z)
    (by simpa using (isZEvenAt_iff_reflect _ z₀).mp hω.partialRho r z)
    (by simpa using (isZOddAt_iff_reflect _ z₀).mp hω.partialZ r z) (one_pow 2)

theorem qOneFormRho_reflect_of_even_shiftedOdd {σ ω : ℝ × ℝ → ℝ} {z₀ C r z : ℝ}
    (hσ : IsZEvenAt σ z₀) (hω : IsZShiftedOddAt ω z₀ C) :
    qOneFormRho σ ω (r, 2 * z₀ - z) = qOneFormRho σ ω (r, z) :=
  qOneFormRho_reflect_gen (sω := -1) ((isZEvenAt_iff_reflect _ z₀).mp hσ r z)
    ((isZEvenAt_iff_reflect _ z₀).mp hσ.partialRho r z)
    ((isZOddAt_iff_reflect _ z₀).mp hσ.partialZ r z)
    (by simpa using (isZOddAt_iff_reflect _ z₀).mp hω.partialRho r z)
    (by simpa using (isZEvenAt_iff_reflect _ z₀).mp hω.partialZ r z) (by norm_num)

theorem qOneFormZ_reflect_of_even_shiftedOdd {σ ω : ℝ × ℝ → ℝ} {z₀ C r z : ℝ}
    (hσ : IsZEvenAt σ z₀) (hω : IsZShiftedOddAt ω z₀ C) :
    qOneFormZ σ ω (r, 2 * z₀ - z) = -qOneFormZ σ ω (r, z) :=
  qOneFormZ_reflect_gen (sω := -1) ((isZEvenAt_iff_reflect _ z₀).mp hσ r z)
    ((isZEvenAt_iff_reflect _ z₀).mp hσ.partialRho r z)
    ((isZOddAt_iff_reflect _ z₀).mp hσ.partialZ r z)
    (by simpa using (isZOddAt_iff_reflect _ z₀).mp hω.partialRho r z)
    (by simpa using (isZEvenAt_iff_reflect _ z₀).mp hω.partialZ r z) (by norm_num)

/-- **Contour reflection symmetry for $q$ (`:319-325`)**: if $\sigma$ is $z$-even at $z_0$ and
$\omega$ is either $z$-even or shifted $z$-odd at $z_0$ on $\{\rho > 0\}$, then
$q(\rho, z_0 + \delta) = q(\rho, z_0 - \delta)$ for all $\rho > 0$ and $\delta \in \mathbb{R}$. -/
theorem q_eq_of_center_symmetry {σ ω q : ℝ × ℝ → ℝ} {z₀ : ℝ}
    (hq_cd : ContDiffOn ℝ 1 q meridionalHalfPlane)
    (hq_quad : IsQQuadratureOn σ ω q meridionalHalfPlane)
    (hσ : IsZEvenOnHalfPlane σ z₀)
    (hω : IsZEvenOnHalfPlane ω z₀ ∨ ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω z₀ C) :
    IsZEvenOnHalfPlane q z₀ := by
  intro ρ δ hρ
  have hqρ : ∀ r > 0, qOneFormRho σ ω (r, z₀ + δ) = qOneFormRho σ ω (r, z₀ - δ) := fun r hr ↦ by
    rw [show z₀ + δ = 2 * z₀ - (z₀ - δ) by ring]
    exact hω.elim (qOneFormRho_reflect_of_even_even_onHalfPlane hr hσ)
      fun ⟨_, hωo⟩ ↦ qOneFormRho_reflect_of_even_shiftedOdd_onHalfPlane hr hσ hωo
  have hqz : ∀ z : ℝ, qOneFormZ σ ω (1, 2 * z₀ - z) = -qOneFormZ σ ω (1, z) := fun z ↦
    hω.elim (qOneFormZ_reflect_of_even_even_onHalfPlane one_pos hσ)
      fun ⟨_, hωo⟩ ↦ qOneFormZ_reflect_of_even_shiftedOdd_onHalfPlane one_pos hσ hωo
  have hrect := q_rect_three_segment_identity hρ one_pos hq_cd hq_quad (z_a := z₀ - δ)
    (z_b := z₀ + δ)
  have hrad : ∫ r in ρ..1, qOneFormRho σ ω (r, z₀ + δ) =
      ∫ r in ρ..1, qOneFormRho σ ω (r, z₀ - δ) :=
    intervalIntegral.integral_congr fun r hr ↦ hqρ r (mem_uIcc_pos hρ one_pos hr)
  have hvert : ∫ z in (z₀ - δ)..(z₀ + δ), qOneFormZ σ ω (1, z) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z ↦ qOneFormZ σ ω (1, z)) (2 * z₀) (a := z₀ - δ) (b := z₀ + δ)
    rw [show 2 * z₀ - (z₀ + δ) = z₀ - δ by ring, show 2 * z₀ - (z₀ - δ) = z₀ + δ by ring,
      intervalIntegral.integral_congr fun z _ ↦ hqz z, intervalIntegral.integral_neg] at hcomp
    linarith only [hcomp]
  linarith only [hrect, hrad, hvert]

end ContourAndReflections

/-! ### 3. Main No-Struts Theorems (Shifted-Odd, Odd, and Odd-N Midpoint-Even) -/

section MainNoStruts

private def cyclicAxisMid {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) : ℝ :=
  ((cyclicCenter ph k + cyclicMass ph k) + (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1))) / 2

private lemma cyclicAxisMid_mem_Ioo {N : ℕ} (ph : PeriodicHorizons N) (k : ℤ) :
    cyclicAxisMid ph k ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)) := by
  have hlt := cyclicNorth_lt_cyclicSouth_succ ph k
  dsimp [cyclicAxisMid]; exact ⟨by linarith only [hlt], by linarith only [hlt]⟩

private lemma tendsto_q_on_axis_of_midpoints {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter ph k + cyclicMass ph k < a → a ≤ b →
      b < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ)
    (z_k : ℤ → ℝ)
    (hz_mem : ∀ k : ℤ, z_k k ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)))
    (hq_eq : ∀ k : ℤ, ∀ ρ > 0, q (ρ, z_k k) = q (ρ, z_k (k - 1))) :
    ∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  rcases (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat with
    ⟨_, _, hq_cd, _, _, _, _, _, _, hq_quad, hq_ax0, _, _⟩
  have hlim0 : Tendsto (fun ρ ↦ q (ρ, z_k 0)) (𝓝[>] 0) (𝓝 0) :=
    hq_ax0 _ (by have hax := axis0_eq_cyclic0 ph; rw [hax.1, hax.2]; exact hz_mem 0)
  have hlim_mid : ∀ k : ℤ, Tendsto (fun ρ ↦ q (ρ, z_k k)) (𝓝[>] 0) (𝓝 0) := fun k ↦ by
    induction k using Int.induction_on with
    | zero => exact hlim0
    | succ k ih =>
      refine ih.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ρ hρ
      simpa [add_sub_cancel_right] using (hq_eq ((k : ℤ) + 1) ρ (mem_Ioi.mp hρ)).symm
    | pred k ih =>
      refine ih.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact hq_eq (-(k : ℤ)) ρ (mem_Ioi.mp hρ)
  intro k z hz
  have hzm := hz_mem k
  obtain ⟨C, ρ₀, hρ₀, hbd⟩ := haxis_bd k (min (z_k k) z) (max (z_k k) z)
    (lt_min hzm.1 hz.1) min_le_max (max_lt hzm.2 hz.2)
  have hint0 := tendsto_integral_qOneFormZ_zero_of_bounds hρ₀ min_le_max hbd
  have hint_seg : Tendsto (fun ρ ↦ ∫ t in (z_k k)..z, qOneFormZ σ ω (ρ, t)) (𝓝[>] 0) (𝓝 0) := by
    rcases le_total (z_k k) z with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hint0
    · rw [min_eq_right hle, max_eq_left hle] at hint0
      simpa only [neg_zero, intervalIntegral.integral_symm z (z_k k)] using hint0.neg
  have hev : (fun ρ ↦ q (ρ, z)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ q (ρ, z_k k) + ∫ t in (z_k k)..z, qOneFormZ σ ω (ρ, t) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [integral_qOneFormZ_eq_sub hq_cd hq_quad (mem_Ioi.mp hρ)]; ring
  simpa using ((hlim_mid k).add hint_seg).congr' hev.symm

/-- **Proposition 1 (`:305-327`, shifted-odd / center-odd branch)**:
given `Definition 1` data with $\sigma$ $z$-even around every center $z_i$ ($i : \mathrm{Fin}\,N$),
$\omega$ shifted-$z$-odd around every lifted center $z_k$ ($k \in \mathbb{Z}$), and $O(\rho)$
axial $1$-form decay on compact subintervals of each axis component, $q(\rho, z) \to 0$ as
$\rho \to 0^+$ on every axis component $\mathcal{A}_k$. -/
theorem prop_no_struts_shifted_odd {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hσ_even : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i))
    (hω_odd : ∀ k : ℤ, ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) C)
    (haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter ph k + cyclicMass ph k < a → a ≤ b →
      b < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ) :
    ∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  have hstat' := (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat
  have hσ_cyc := isZEvenOnHalfPlane_cyclicCenter_of_fin ph hstat'.2.2.2.1 hσ_even
  have hs_eq := (equidistant_centers_of_sigma_even ph hstat hσ_even).1
  refine tendsto_q_on_axis_of_midpoints ph hstat haxis_bd (cyclicAxisMid ph)
    (cyclicAxisMid_mem_Ioo ph) fun k ρ hρ ↦ ?_
  have hq_sym := q_eq_of_center_symmetry hstat'.2.2.1 hstat'.2.2.2.2.2.2.2.2.2.1
    (hσ_cyc k) (Or.inr (hω_odd k))
  let δ := cyclicAxisMid ph k - cyclicCenter ph k
  have hplus : cyclicCenter ph k + δ = cyclicAxisMid ph k := by dsimp [δ]; ring
  have hminus : cyclicCenter ph k - δ = cyclicAxisMid ph (k - 1) := by
    dsimp [δ, cyclicAxisMid]; rw [sub_add_cancel]; linarith only [hs_eq k]
  simpa [hplus, hminus] using hq_sym ρ δ hρ

/-- **Proposition 1 (`:305-327`, center-odd branch)**:
given `Definition 1` data with $\sigma$ $z$-even and $\omega$ $z$-odd around every fundamental
horizon center $z_i$ ($i : \mathrm{Fin}\,N$), plus $O(\rho)$ axial $1$-form decay on compact
subintervals of each axis component, the centers are equidistant ($z_{k+1} - z_k = L / N$),
$\omega$ is shifted-$z$-odd around every $z_k$, and $q(\rho, z) \to 0$ on every axis component. -/
theorem prop_no_struts_odd {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hσ_even : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i))
    (hω_odd : ∀ i : Fin N, IsZOddOnHalfPlane ω (ph.zc i))
    (haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter ph k + cyclicMass ph k < a → a ≤ b →
      b < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ) :
    (∀ k : ℤ, cyclicCenter ph (k + 1) - cyclicCenter ph k = ph.L / N) ∧
    (∀ k : ℤ, ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) C) ∧
    (∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0)) := by
  have hstat' := (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat
  have hω_shifted : ∀ k : ℤ, ∃ C : ℝ, IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) C :=
    isZShiftedOddOnHalfPlane_cyclicCenter_of_fin ph hstat'.2.2.2.2.1 fun i ↦
      ⟨0, (isZOddOnHalfPlane_iff_isZShiftedOddOnHalfPlane_zero ω (ph.zc i)).mp (hω_odd i)⟩
  exact ⟨(equidistant_centers_of_sigma_even ph hstat hσ_even).2.2, hω_shifted,
    prop_no_struts_shifted_odd ph hstat hσ_even hω_shifted haxis_bd⟩

private lemma omega_step2_of_midpoint_even {N : ℕ} (ph : PeriodicHorizons N) {ω : ℝ × ℝ → ℝ}
    (heqdist : ∀ k : ℤ, cyclicCenter ph (k + 1) - cyclicCenter ph k = ph.L / N)
    (hω_mid : ∀ k : ℤ, IsZEvenOnHalfPlane ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2))
    {ρ z : ℝ} (hρ : 0 < ρ) : ω (ρ, z + 2 * (ph.L / N)) = ω (ρ, z) := by
  let μ0 := (cyclicCenter ph 0 + cyclicCenter ph 1) / 2
  let μ1 := (cyclicCenter ph 1 + cyclicCenter ph 2) / 2
  have h2μ : 2 * μ1 - 2 * μ0 = 2 * (ph.L / N) := by
    dsimp [μ0, μ1]; linarith only [heqdist 0, heqdist 1]
  have h0 := (isZEvenOnHalfPlane_iff_reflect ω μ0).mp (hω_mid 0) ρ z hρ
  have h1 := (isZEvenOnHalfPlane_iff_reflect ω μ1).mp (hω_mid 1) ρ (2 * μ0 - z) hρ
  rw [show 2 * μ1 - (2 * μ0 - z) = z + (2 * μ1 - 2 * μ0) by ring, h2μ] at h1
  linarith only [h0, h1]

private lemma alternating_constants_of_midpoint_even {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hm_alt : ∀ k : ℤ, cyclicMass ph (k + 1) = cyclicMass ph (k - 1))
    (heqdist : ∀ k : ℤ, cyclicCenter ph (k + 1) - cyclicCenter ph k = ph.L / N)
    (hω_mid : ∀ k : ℤ, IsZEvenOnHalfPlane ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2)) :
    (∀ k : ℤ, c (k + 1) = c (k - 1)) ∧ totalAngularMomentum J = 0 := by
  have hstat' := (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat
  have hc_per := hstat'.2.2.2.2.2.1; have hAx_bc := hstat'.2.2.2.2.2.2.2.2.1
  have hc_alt : ∀ k : ℤ, c (k + 1) = c (k - 1) := fun k ↦ by
    have hmid_step : cyclicAxisMid ph (k + 1) = cyclicAxisMid ph (k - 1) + 2 * (ph.L / N) := by
      have hck : cyclicCenter ph ((k - 1 : ℤ) + 1) = cyclicCenter ph k := by rw [sub_add_cancel]
      have hmk : cyclicMass ph ((k - 1 : ℤ) + 1) = cyclicMass ph k := by rw [sub_add_cancel]
      have hm2 : cyclicMass ph (k + 1 + 1) = cyclicMass ph k := by
        simpa [add_sub_cancel_right] using hm_alt (k + 1)
      dsimp [cyclicAxisMid]
      linarith only [heqdist (k - 1), heqdist k, heqdist (k + 1), hck, hmk, hm_alt k, hm2]
    have hev : (fun ρ ↦ ω (ρ, cyclicAxisMid ph (k + 1))) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ω (ρ, cyclicAxisMid ph (k - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [hmid_step]; exact omega_step2_of_midpoint_even ph heqdist hω_mid (mem_Ioi.mp hρ)
    exact tendsto_nhds_unique ((hAx_bc (k + 1) (cyclicAxisMid ph (k + 1))
        (cyclicAxisMid_mem_Ioo ph (k + 1))).2.congr' hev)
      (hAx_bc (k - 1) (cyclicAxisMid ph (k - 1)) (cyclicAxisMid_mem_Ioo ph (k - 1))).2
  refine ⟨hc_alt, ?_⟩
  rcases Nat.even_or_odd N with ⟨m, _⟩ | ⟨m, hm_odd⟩
  · have hcN := hc_per 0; have hN_eq : (N : ℤ) = (2 * m : ℕ) := by omega
    have hper := period_two_step_mul (fun s ↦ by
      simpa [show s + 1 + 1 = s + 2 by ring, sub_add_cancel] using hc_alt (s + 1)) m 0
    rw [← hN_eq, zero_add] at hper; rw [zero_add] at hcN; linarith only [hcN, hper]
  · exact (alternating_spins_of_midpoint_even ph hstat'.2.2.2.2.2.2.1 hc_per hc_alt).2
      ⟨m, hm_odd⟩ |>.1

/-- **Proposition 1 (`:305-327`, odd-$N$ midpoint-even branch)**:
for odd $N$, `Definition 1` data that is $\sigma$-even around every center $z_i$ and $\omega$-even
around every center midpoint $(z_k + z_{k+1}) / 2$ automatically satisfies $J_T = 0$, $J_i = 0$
for all $i$, $\omega$-evenness around every center $z_k$ on $\{\rho > 0\}$, and $q(\rho, z) \to 0$
on every axis component $\mathcal{A}_k$ (with no additional PDE uniqueness needed). -/
theorem prop_no_struts_even_midpoints_odd_N {N : ℕ} (ph : PeriodicHorizons N) (hodd : Odd N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hσ_even : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i))
    (hω_mid : ∀ k : ℤ, IsZEvenOnHalfPlane ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2))
    (haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter ph k + cyclicMass ph k < a → a ≤ b →
      b < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ) :
    totalAngularMomentum J = 0 ∧
    (∀ i : Fin N, J i = 0) ∧
    (∀ k : ℤ, IsZEvenOnHalfPlane ω (cyclicCenter ph k)) ∧
    (∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0)) := by
  have hstat' := (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat
  have ⟨_, hm_alt, heqdist⟩ := equidistant_centers_of_sigma_even ph hstat hσ_even
  have hm := equal_mass_of_sigma_even_odd_N ph hodd hm_alt
  have ⟨hc_alt, hJT⟩ := alternating_constants_of_midpoint_even ph hstat hm_alt heqdist hω_mid
  have hJ_all : ∀ i : Fin N, J i = 0 :=
    (alternating_spins_of_midpoint_even ph hstat'.2.2.2.2.2.2.1
      hstat'.2.2.2.2.2.1 hc_alt).2 hodd |>.2
  let d : ℝ := ph.L / N
  have hω_per_0 : ∀ ρ z : ℝ, 0 < ρ → ω (ρ, z + ph.L) = ω (ρ, z) := fun ρ z hρ ↦ by
    rw [hstat'.2.2.2.2.1 ρ z hρ, hJT, mul_zero, add_zero]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ph.hn.ne'
  have hω_step1 : ∀ ρ z : ℝ, 0 < ρ → ω (ρ, z + d) = ω (ρ, z) := fun ρ z hρ ↦ by
    simpa using period_two_odd_N_step hodd (fun k : ℤ ↦ ω (ρ, z + (k : ℝ) * d))
      (fun k ↦ by
        rw [show z + ((k + (N : ℤ) : ℤ) : ℝ) * d = (z + (k : ℝ) * d) + ph.L by
          push_cast; dsimp [d]; field_simp [hN0]; ring]
        exact hω_per_0 ρ (z + (k : ℝ) * d) hρ)
      (fun k ↦ by
        rw [show z + ((k + 2 : ℤ) : ℝ) * d = (z + (k : ℝ) * d) + 2 * d by push_cast; ring]
        exact omega_step2_of_midpoint_even ph heqdist hω_mid hρ) 0
  have hω_cyc : ∀ k : ℤ, IsZEvenOnHalfPlane ω (cyclicCenter ph k) := fun k ↦ by
    rw [isZEvenOnHalfPlane_iff_reflect]; intro ρ z hρ
    let μk := (cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2
    have h1 := hω_step1 ρ (2 * μk - z - d) hρ; rw [sub_add_cancel] at h1
    rw [show 2 * cyclicCenter ph k - z = 2 * μk - z - d by dsimp [μk, d]; linarith only [heqdist k],
      ← h1]
    exact (isZEvenOnHalfPlane_iff_reflect ω μk).mp (hω_mid k) ρ z hρ
  refine ⟨hJT, hJ_all, hω_cyc, tendsto_q_on_axis_of_midpoints ph hstat haxis_bd
    (fun k ↦ (cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2)
    (centerMidpoint_mem_Ioo_of_equal_mass ph hm) fun k ρ hρ ↦ ?_⟩
  have hq_sym := q_eq_of_center_symmetry hstat'.2.2.1 hstat'.2.2.2.2.2.2.2.2.2.1
    (isZEvenOnHalfPlane_cyclicCenter_of_fin ph hstat'.2.2.2.1 hσ_even k) (Or.inl (hω_cyc k))
  have hck : cyclicCenter ph ((k - 1 : ℤ) + 1) = cyclicCenter ph k := by rw [sub_add_cancel]
  have hplus : cyclicCenter ph k + d / 2 = (cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2 := by
    dsimp [d]; linarith only [heqdist k]
  have hminus : cyclicCenter ph k - d / 2 = (cyclicCenter ph (k - 1) + cyclicCenter ph k) / 2 := by
    dsimp [d]; linarith only [heqdist (k - 1), hck]
  have hq_eq := hq_sym ρ (d / 2) hρ; rw [hplus, hminus] at hq_eq; rwa [sub_add_cancel]

end MainNoStruts

/-! ### 4. Arbitrary-N Midpoint-Even Energy Method via `REE2` -/

section EnergyMethod

/-- Reflected twist-potential difference around the $k$-th horizon center
$z_k = \mathrm{cyclicCenter}\,ph\,k$:
$W_k(\rho, z) = \omega(\rho, z) + \omega(\rho, 2 z_k - z) - (c_k + c_{k-1})$. -/
def reflectedTwistDiff {N : ℕ} (ph : PeriodicHorizons N) (c : ℤ → ℝ)
    (ω : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) : ℝ :=
  ω p + ω (p.1, 2 * cyclicCenter ph k - p.2) - (c k + c (k - 1))

theorem reflectedTwistDiff_def {N : ℕ} (ph : PeriodicHorizons N) (c : ℤ → ℝ)
    (ω : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    reflectedTwistDiff ph c ω k p =
      ω p + ω (p.1, 2 * cyclicCenter ph k - p.2) - (c k + c (k - 1)) := by rfl

private lemma contDiffOn_reflectedTwistDiff {N : ℕ} (ph : PeriodicHorizons N) (c : ℤ → ℝ)
    {ω : ℝ × ℝ → ℝ} (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane) (k : ℤ) :
    ContDiffOn ℝ 2 (reflectedTwistDiff ph c ω k) meridionalHalfPlane :=
  ((hω.add (hω.comp (contDiffOn_fst.prodMk (contDiffOn_const.sub contDiffOn_snd))
    fun _ hq ↦ hq)).sub contDiffOn_const).congr fun p _ ↦ reflectedTwistDiff_def _ _ _ _ p

private lemma reflectedTwistDiff_add_period {N : ℕ} (ph : PeriodicHorizons N) (c : ℤ → ℝ)
    {J : Fin N → ℝ} {ω : ℝ × ℝ → ℝ}
    (hω_per : ∀ ρ z : ℝ, 0 < ρ → ω (ρ, z + ph.L) = ω (ρ, z) + 8 * totalAngularMomentum J)
    (k : ℤ) {ρ z : ℝ} (hρ : 0 < ρ) :
    reflectedTwistDiff ph c ω k (ρ, z + ph.L) = reflectedTwistDiff ph c ω k (ρ, z) := by
  have h1 := hω_per ρ z hρ; have h2 := hω_per ρ (2 * cyclicCenter ph k - (z + ph.L)) hρ
  rw [show 2 * cyclicCenter ph k - (z + ph.L) + ph.L = 2 * cyclicCenter ph k - z by ring] at h2
  rw [reflectedTwistDiff_def, reflectedTwistDiff_def, h1]; dsimp only; linarith only [h2]

private lemma isREE2At_reflectedTwistDiff {N : ℕ} (ph : PeriodicHorizons N) (c : ℤ → ℝ)
    {σ ω : ℝ × ℝ → ℝ} (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane) (k : ℤ)
    (hσ_even : IsZEvenOnHalfPlane σ (cyclicCenter ph k))
    (hree2 : ∀ p ∈ meridionalHalfPlane, IsREE2At σ ω p) :
    ∀ p ∈ meridionalHalfPlane, IsREE2At σ (reflectedTwistDiff ph c ω k) p := fun p hp ↦ by
  set z₀ : ℝ := cyclicCenter ph k
  let ωr : ℝ × ℝ → ℝ := fun q ↦ ω (q.1, 2 * z₀ - q.2)
  have hωr_cd : ContDiffOn ℝ 2 ωr meridionalHalfPlane :=
    hω.comp (contDiffOn_fst.prodMk (contDiffOn_const.sub contDiffOn_snd)) fun _ hq ↦ hq
  have hωr_z : ∀ r z : ℝ, partialZ ωr (r, z) = -partialZ ω (r, 2 * z₀ - z) := fun r z ↦ by
    rw [partialZ_def, partialZ_def]; simpa using deriv_comp_const_sub (fun t ↦ ω (r, t)) (2 * z₀) z
  have hωr_zz : partialZ (partialZ ωr) p = partialZ (partialZ ω) (p.1, 2 * z₀ - p.2) := by
    have hd := (hω.partialSnd (n := 1) isOpen_meridionalHalfPlane).differentiableAt_snd
      isOpen_meridionalHalfPlane le_rfl (show (p.1, 2 * z₀ - p.2) ∈ meridionalHalfPlane from hp)
    have h1 := ((hd.hasDerivAt.comp p.2 ((hasDerivAt_const p.2 (2 * z₀)).sub
      (hasDerivAt_id p.2))).neg).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ hωr_z p.1 t)
    have hps : partialSnd ω = partialZ ω := rfl
    rw [partialZ_def, h1.deriv, hps, partialZ_def]; dsimp only; ring
  have hree_r : IsREE2At σ ωr p := by
    have href := hree2 (p.1, 2 * z₀ - p.2) hp
    rw [isREE2At_def, axisymmetricLaplacian_def] at href ⊢
    rw [(isZEvenOnHalfPlane_iff_reflect _ z₀).mp hσ_even.partialRho p.1 p.2 hp,
      (isZOddOnHalfPlane_iff_reflect _ z₀).mp hσ_even.partialZ p.1 p.2 hp] at href
    rw [show partialRho (partialRho ωr) p = partialRho (partialRho ω) (p.1, 2 * z₀ - p.2) from rfl,
      show partialRho ωr p = partialRho ω (p.1, 2 * z₀ - p.2) from rfl, hωr_z p.1 p.2, hωr_zz]
    linear_combination href
  have hsum : IsREE2At σ (ω + ωr) p := by
    have hcd1 := hω.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)
    have hcd2 := hωr_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)
    have h1 := (isREE2At_def _ _ _).mp (hree2 p hp); have h2 := (isREE2At_def _ _ _).mp hree_r
    rw [isREE2At_def, axisymmetricLaplacian_add hcd1 hcd2,
      partialRho_add (hcd1.differentiableAt (by norm_num)) (hcd2.differentiableAt (by norm_num)),
      partialZ_add (hcd1.differentiableAt (by norm_num)) (hcd2.differentiableAt (by norm_num))]
    linear_combination h1 + h2
  have hρ_eq : partialRho (reflectedTwistDiff ph c ω k) = partialRho (ω + ωr) := by
    ext q; rw [partialRho_def, partialRho_def]
    exact deriv_sub_const (f := fun r ↦ ω (r, q.2) + ω (r, 2 * z₀ - q.2)) (c k + c (k - 1))
  have hz_eq : partialZ (reflectedTwistDiff ph c ω k) = partialZ (ω + ωr) := by
    ext q; rw [partialZ_def, partialZ_def]
    exact deriv_sub_const (f := fun z ↦ ω (q.1, z) + ω (q.1, 2 * z₀ - z)) (c k + c (k - 1))
  rw [isREE2At_def, axisymmetricLaplacian_def, hρ_eq, hz_eq]
  simpa only [isREE2At_def, axisymmetricLaplacian_def] using hsum

private lemma contDiffOn_invEtaSq {σ : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ meridionalHalfPlane) :
    ContDiffOn ℝ 1 (fun q ↦ q.1 / wlpEta σ q ^ 2) meridionalHalfPlane :=
  contDiffOn_fst.div
    ((((contDiffOn_fst.pow 2).mul hσ.exp).congr fun q _ ↦ wlpEta_def σ q).pow 2)
    fun q hq ↦ pow_ne_zero 2 (wlpEta_ne_zero (show 0 < q.1 from hq).ne')

/-- Divergence identity for any $(C^1, C^2)$ solution $(\sigma, W)$ of `Eq. (10)` on
`meridionalHalfPlane`:
$$\frac{\rho}{\eta^2}((\partial_\rho W)^2 + (\partial_z W)^2) =
\partial_\rho\left(W \frac{\rho}{\eta^2}\partial_\rho W\right) +
\partial_z\left(W \frac{\rho}{\eta^2}\partial_z W\right).$$ -/
theorem ree2_energy_divergence_eq {σ W : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ meridionalHalfPlane)
    (hW : ContDiffOn ℝ 2 W meridionalHalfPlane)
    (hree2 : ∀ p ∈ meridionalHalfPlane, IsREE2At σ W p)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    (p.1 / wlpEta σ p ^ 2) * (partialRho W p ^ 2 + partialZ W p ^ 2) =
      partialRho (fun q ↦ W q * (q.1 / wlpEta σ q ^ 2) * partialRho W q) p +
      partialZ (fun q ↦ W q * (q.1 / wlpEta σ q ^ 2) * partialZ W q) p := by
  let A : ℝ × ℝ → ℝ := fun q ↦ q.1 * partialRho W q / wlpEta σ q ^ 2
  let B : ℝ × ℝ → ℝ := fun q ↦ q.1 * partialZ W q / wlpEta σ q ^ 2
  have hinv := contDiffOn_invEtaSq hσ
  have hW1 : ContDiffOn ℝ 1 W meridionalHalfPlane := hW.of_le (by norm_num)
  have hA : ContDiffOn ℝ 1 A meridionalHalfPlane :=
    (hinv.mul (hW.partialFst (n := 1) isOpen_meridionalHalfPlane)).congr fun q _ ↦ by
      change q.1 * partialFst W q / wlpEta σ q ^ 2 = (q.1 / wlpEta σ q ^ 2) * partialFst W q; ring
  have hB : ContDiffOn ℝ 1 B meridionalHalfPlane :=
    (hinv.mul (hW.partialSnd (n := 1) isOpen_meridionalHalfPlane)).congr fun q _ ↦ by
      change q.1 * partialSnd W q / wlpEta σ q ^ 2 = (q.1 / wlpEta σ q ^ 2) * partialSnd W q; ring
  have hint := (isOmegaQuadrature_integrable_iff isOpen_meridionalHalfPlane Subset.rfl hσ hW hp).mpr
    (hree2 p hp)
  change partialFst A p = partialSnd (fun q ↦ -B q) p at hint
  rw [partialSnd_neg] at hint; have hdiv0 : partialFst A p + partialSnd B p = 0 := by linarith
  have hWA : (fun q ↦ W q * (q.1 / wlpEta σ q ^ 2) * partialRho W q) = fun q ↦ W q * A q :=
    funext fun q ↦ by dsimp [A]; ring
  have hWB : (fun q ↦ W q * (q.1 / wlpEta σ q ^ 2) * partialZ W q) = fun q ↦ W q * B q :=
    funext fun q ↦ by dsimp [B]; ring
  rw [hWA, hWB]
  change _ = partialFst (fun q ↦ W q * A q) p + partialSnd (fun q ↦ W q * B q) p
  rw [partialFst_mul (hW1.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp)
      (hA.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp),
    partialSnd_mul (hW1.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp)
      (hB.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp),
    show (partialFst W p * A p + W p * partialFst A p) +
        (partialSnd W p * B p + W p * partialSnd B p) =
      (partialFst W p * A p + partialSnd W p * B p) + W p * (partialFst A p + partialSnd B p) by
      ring, hdiv0, mul_zero, add_zero]
  change (p.1 / wlpEta σ p ^ 2) * (partialFst W p ^ 2 + partialSnd W p ^ 2) =
    partialFst W p * (p.1 * partialFst W p / wlpEta σ p ^ 2) +
    partialSnd W p * (p.1 * partialSnd W p / wlpEta σ p ^ 2); ring

private lemma rect_integrableOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) : IntegrableOn g (uIoc a b ×ˢ uIoc c d) :=
  (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono (uIoc_of_le hab ▸ Ioc_subset_Icc_self) (uIoc_of_le hcd ▸ Ioc_subset_Icc_self))

private lemma rect_integrable_fst {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun ρ ↦ ∫ z in c..d, g (ρ, z)) volume a b := by
  have hint := rect_integrableOn hab hcd hg
  rw [uIoc_of_le hab, uIoc_of_le hcd, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hint
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd]; exact hint.integral_prod_left

private lemma ree2_energy_rect_identity {σ W : ℝ × ℝ → ℝ} {L ε R : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hεR : ε ≤ R)
    (hσ : ContDiffOn ℝ 1 σ meridionalHalfPlane) (hW : ContDiffOn ℝ 2 W meridionalHalfPlane)
    (hree2 : ∀ p ∈ meridionalHalfPlane, IsREE2At σ W p)
    (hσ_per : ∀ ρ z : ℝ, 0 < ρ → σ (ρ, z + L) = σ (ρ, z))
    (hW_per : ∀ ρ z : ℝ, 0 < ρ → W (ρ, z + L) = W (ρ, z)) :
    (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L,
        (ρ / wlpEta σ (ρ, z) ^ 2) * (partialRho W (ρ, z) ^ 2 + partialZ W (ρ, z) ^ 2)) =
      (∫ z in (0 : ℝ)..L, W (R, z) * (R / wlpEta σ (R, z) ^ 2) * partialRho W (R, z)) -
      (∫ z in (0 : ℝ)..L, W (ε, z) * (ε / wlpEta σ (ε, z) ^ 2) * partialRho W (ε, z)) := by
  let invEta : ℝ × ℝ → ℝ := fun q ↦ q.1 / wlpEta σ q ^ 2
  let Fρ : ℝ × ℝ → ℝ := fun q ↦ W q * invEta q * partialRho W q
  let Fz : ℝ × ℝ → ℝ := fun q ↦ W q * invEta q * partialZ W q
  let dens : ℝ × ℝ → ℝ := fun q ↦ invEta q * (partialRho W q ^ 2 + partialZ W q ^ 2)
  have hW1 : ContDiffOn ℝ 1 W meridionalHalfPlane := hW.of_le (by norm_num)
  have hFρ_cd : ContDiffOn ℝ 1 Fρ meridionalHalfPlane :=
    (hW1.mul (contDiffOn_invEtaSq hσ)).mul (hW.partialFst (n := 1) isOpen_meridionalHalfPlane)
  have hFz_cd : ContDiffOn ℝ 1 Fz meridionalHalfPlane :=
    (hW1.mul (contDiffOn_invEtaSq hσ)).mul (hW.partialSnd (n := 1) isOpen_meridionalHalfPlane)
  have hFρ_cR : ContinuousOn (partialRho Fρ) (Icc ε R ×ˢ Icc (0 : ℝ) L) :=
    (hFρ_cd.partialFst (n := 0) isOpen_meridionalHalfPlane).continuousOn.mono
      fun _ hq ↦ lt_of_lt_of_le hε hq.1.1
  have hFz_cR : ContinuousOn (partialZ Fz) (Icc ε R ×ˢ Icc (0 : ℝ) L) :=
    (hFz_cd.partialSnd (n := 0) isOpen_meridionalHalfPlane).continuousOn.mono
      fun _ hq ↦ lt_of_lt_of_le hε hq.1.1
  have hdens_split : (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, dens (ρ, z)) =
      (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, partialRho Fρ (ρ, z)) +
      (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, partialZ Fz (ρ, z)) := by
    have hin : ∀ ρ ∈ uIcc ε R, (∫ z in (0 : ℝ)..L, dens (ρ, z)) =
        (∫ z in (0 : ℝ)..L, partialRho Fρ (ρ, z)) +
        (∫ z in (0 : ℝ)..L, partialZ Fz (ρ, z)) := fun ρ hρ ↦ by
      rw [uIcc_of_le hεR] at hρ
      rw [intervalIntegral.integral_congr fun z _ ↦
        ree2_energy_divergence_eq hσ hW hree2 (lt_of_lt_of_le hε hρ.1)]
      exact intervalIntegral.integral_add
        ((hFρ_cR.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hz ↦ ⟨hρ, hz⟩).intervalIntegrable_of_Icc hL.le)
        ((hFz_cR.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hz ↦ ⟨hρ, hz⟩).intervalIntegrable_of_Icc hL.le)
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_add
      (rect_integrable_fst hεR hL.le hFρ_cR) (rect_integrable_fst hεR hL.le hFz_cR)]
  have hFz_per : ∀ ρ : ℝ, 0 < ρ → Fz (ρ, L) = Fz (ρ, 0) := fun ρ hρ ↦ by
    have hWz_eq : partialZ W (ρ, L) = partialZ W (ρ, 0) := by
      rw [partialZ_def, partialZ_def]
      have hcomp := deriv_comp_add_const (fun t ↦ W (ρ, t)) L 0
      simp_rw [hW_per ρ _ hρ, zero_add] at hcomp; exact hcomp.symm
    dsimp [Fz, invEta]
    rw [show W (ρ, L) = W (ρ, 0) by simpa using hW_per ρ 0 hρ,
      show wlpEta σ (ρ, L) = wlpEta σ (ρ, 0) by
        rw [wlpEta_apply, wlpEta_apply, ← zero_add L, hσ_per ρ 0 hρ], hWz_eq]
  have hzt_zero : (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, partialZ Fz (ρ, z)) = 0 := by
    have h0 : ∀ ρ ∈ uIcc ε R, (∫ z in (0 : ℝ)..L, partialZ Fz (ρ, z)) = 0 := fun ρ hρ ↦ by
      rw [uIcc_of_le hεR] at hρ; have hρ0 : 0 < ρ := lt_of_lt_of_le hε hρ.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Fz (ρ, t))
          (f' := fun z ↦ partialZ Fz (ρ, z))
          (fun z _ ↦ by
            rw [partialZ_def]
            exact (hFz_cd.differentiableAt_snd isOpen_meridionalHalfPlane
              le_rfl (show (ρ, z) ∈ meridionalHalfPlane from hρ0)).hasDerivAt)
          ((hFz_cR.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hz ↦ ⟨hρ, hz⟩).intervalIntegrable_of_Icc hL.le), hFz_per ρ hρ0, sub_self]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun ρ z ↦ partialRho Fρ (ρ, z)) (a := ε) (b := R) (c := (0 : ℝ)) (d := L)
    (rect_integrableOn hεR hL.le hFρ_cR)
  have hrho_eq : (∫ z in (0 : ℝ)..L, ∫ ρ in ε..R, partialRho Fρ (ρ, z)) =
      (∫ z in (0 : ℝ)..L, Fρ (R, z)) - (∫ z in (0 : ℝ)..L, Fρ (ε, z)) := by
    have hslice : ∀ z ∈ uIcc (0 : ℝ) L,
        (∫ ρ in ε..R, partialRho Fρ (ρ, z)) = Fρ (R, z) - Fρ (ε, z) := fun z hz ↦ by
      rw [uIcc_of_le hL.le] at hz
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ Fρ (r, z))
        (f' := fun ρ ↦ partialRho Fρ (ρ, z))
        (fun ρ hρ ↦ by
          rw [uIcc_of_le hεR] at hρ; rw [partialRho_def]
          exact (hFρ_cd.differentiableAt_fst isOpen_meridionalHalfPlane
            le_rfl (show (ρ, z) ∈ meridionalHalfPlane from lt_of_lt_of_le hε hρ.1)).hasDerivAt)
        ((hFρ_cR.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hρ ↦ ⟨hρ, hz⟩).intervalIntegrable_of_Icc hεR)
    have hF_slice : ∀ r > 0, ContinuousOn (fun z ↦ Fρ (r, z)) (Icc 0 L) := fun r hr ↦
      hFρ_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ hr
    rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_sub
      ((hF_slice R (lt_of_lt_of_le hε hεR)).intervalIntegrable_of_Icc hL.le)
      ((hF_slice ε hε).intervalIntegrable_of_Icc hL.le)]
  rw [hdens_split, hzt_zero, add_zero, hswap, hrho_eq]

private lemma integral_ge_sub_interval_const {g : ℝ → ℝ} {a b c d m : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hnonneg : ∀ x ∈ Icc a d, 0 ≤ g x) (hsub : ∀ x ∈ Icc b c, m ≤ g x)
    (hint : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ d → IntervalIntegrable g volume u v) :
    m * (c - b) ≤ ∫ x in a..d, g x := by
  have h1 : 0 ≤ ∫ x in a..b, g x := intervalIntegral.integral_nonneg hab fun x hx ↦
    hnonneg x ⟨hx.1, hx.2.trans (hbc.trans hcd)⟩
  have h2 : 0 ≤ ∫ x in c..d, g x := intervalIntegral.integral_nonneg hcd fun x hx ↦
    hnonneg x ⟨(hab.trans hbc).trans hx.1, hx.2⟩
  have hm : m * (c - b) ≤ ∫ x in b..c, g x := by
    rw [← show (∫ _ in b..c, m) = m * (c - b) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    exact intervalIntegral.integral_mono_on hbc intervalIntegrable_const (hint b c hab hbc hcd) hsub
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a b le_rfl hab (hbc.trans hcd)) (hint b c hab hbc hcd)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hint a c le_rfl (hab.trans hbc) hcd) (hint c d (hab.trans hbc) hcd le_rfl)
  linarith only [h1, h2, hm, hs1, hs2]

private lemma grad_eq_zero_of_ree2_periodic_vanishing_flux {σ W : ℝ × ℝ → ℝ} {L : ℝ}
    (hL : 0 < L)
    (hσ : ContDiffOn ℝ 1 σ meridionalHalfPlane) (hW : ContDiffOn ℝ 2 W meridionalHalfPlane)
    (hree2 : ∀ p ∈ meridionalHalfPlane, IsREE2At σ W p)
    (hσ_per : ∀ ρ z : ℝ, 0 < ρ → σ (ρ, z + L) = σ (ρ, z))
    (hW_per : ∀ ρ z : ℝ, 0 < ρ → W (ρ, z + L) = W (ρ, z))
    (hflux_eps : Tendsto (fun ε ↦ ∫ z in (0 : ℝ)..L,
        W (ε, z) * (ε / wlpEta σ (ε, z) ^ 2) * partialRho W (ε, z)) (𝓝[>] 0) (𝓝 0))
    (hflux_R : Tendsto (fun R ↦ ∫ z in (0 : ℝ)..L,
        W (R, z) * (R / wlpEta σ (R, z) ^ 2) * partialRho W (R, z)) atTop (𝓝 0)) :
    ∀ p ∈ meridionalHalfPlane, partialRho W p = 0 ∧ partialZ W p = 0 := by
  let dens : ℝ × ℝ → ℝ := fun q ↦
    (q.1 / wlpEta σ q ^ 2) * (partialRho W q ^ 2 + partialZ W q ^ 2)
  have hdens_cont : ContinuousOn dens meridionalHalfPlane :=
    (contDiffOn_invEtaSq hσ).continuousOn.mul
      (((hW.partialFst (n := 1) isOpen_meridionalHalfPlane).continuousOn.pow 2).add
        ((hW.partialSnd (n := 1) isOpen_meridionalHalfPlane).continuousOn.pow 2))
  have hdens_nonneg : ∀ q ∈ meridionalHalfPlane, 0 ≤ dens q := fun q hq ↦
    mul_nonneg (div_nonneg (show 0 < q.1 from hq).le (sq_nonneg _))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hdens_per : ∀ ρ z : ℝ, 0 < ρ → dens (ρ, z + L) = dens (ρ, z) := fun ρ z hρ ↦ by
    have hWρ : partialRho W (ρ, z + L) = partialRho W (ρ, z) := by
      rw [partialRho_def, partialRho_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [eventually_gt_nhds hρ] with r hr; exact hW_per r z hr)
    have hWz : partialZ W (ρ, z + L) = partialZ W (ρ, z) := by
      rw [partialZ_def, partialZ_def]
      have hcomp := deriv_comp_add_const (fun t ↦ W (ρ, t)) L z
      simp_rw [hW_per ρ _ hρ] at hcomp; exact hcomp.symm
    dsimp [dens]; rw [show wlpEta σ (ρ, z + L) = wlpEta σ (ρ, z) by
      rw [wlpEta_apply, wlpEta_apply, hσ_per ρ z hρ], hWρ, hWz]
  have hdens_zero : ∀ p ∈ meridionalHalfPlane, dens p = 0 := by
    rintro ⟨ρ₀, z₀⟩ hρ₀; by_contra hne
    have hρ₀_pos : 0 < ρ₀ := hρ₀
    set m : ℤ := ⌊z₀ / L⌋; set z' : ℝ := z₀ - (m : ℝ) * L
    have hz'_lo : 0 ≤ z' := sub_nonneg.mpr ((le_div_iff₀ hL).mp (Int.floor_le (z₀ / L)))
    have hz'_hi : z' ≤ L := by
      have hlt := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z₀ / L))
      dsimp [z']; linarith only [hlt]
    have hp'_eq : dens (ρ₀, z') = dens (ρ₀, z₀) := by
      have h1 := add_int_period_eq (f := dens) (s := 0)
        (fun r t hr ↦ by simpa using hdens_per r t hr) hρ₀_pos m z'
      rw [show z₀ = z' + (m : ℝ) * L by dsimp [z']; ring]; simpa using h1.symm
    have hpos : 0 < dens (ρ₀, z') := by
      rw [hp'_eq]; exact lt_of_le_of_ne (hdens_nonneg (ρ₀, z₀) hρ₀) (Ne.symm hne)
    set c₀ : ℝ := dens (ρ₀, z') / 2; have hc₀ : 0 < c₀ := half_pos hpos
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp
      (hdens_cont.continuousAt (isOpen_meridionalHalfPlane.mem_nhds
        (show (ρ₀, z') ∈ meridionalHalfPlane from hρ₀_pos))) c₀ hc₀
    set δ : ℝ := min (δ₀ / 2) (min (ρ₀ / 2) (L / 2))
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hρ₀_pos) (half_pos hL))
    have hδ_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    have hδ_ρ₀ : δ ≤ ρ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_L : δ ≤ L / 2 := (min_le_right _ _).trans (min_le_right _ _)
    set ρ_lo := ρ₀ - δ; set ρ_hi := ρ₀ + δ; set u := max 0 (z' - δ); set v := min L (z' + δ)
    have hρ_lo : 0 < ρ_lo := by dsimp [ρ_lo]; linarith only [hδ_ρ₀, hρ₀_pos]
    have hρ_lohi : ρ_lo ≤ ρ_hi := by dsimp [ρ_lo, ρ_hi]; linarith only [hδ]
    have h0u : 0 ≤ u := le_max_left _ _; have hvL : v ≤ L := min_le_left _ _
    have huv_gap : δ ≤ v - u := by
      dsimp [u, v]; rcases le_total z' (L / 2) with hle | hle
      · rw [min_eq_right (by linarith only [hle, hδ_L])]
        linarith only [max_le hz'_lo (by linarith only [hδ] : z' - δ ≤ z')]
      · rw [max_eq_right (by linarith only [hle, hδ_L])]
        linarith only [le_min hz'_hi (by linarith only [hδ] : z' ≤ z' + δ)]
    have huv : u ≤ v := by linarith only [hδ, huv_gap]
    have hge_c₀ : ∀ ρ ∈ Icc ρ_lo ρ_hi, ∀ z ∈ Icc u v, c₀ ≤ dens (ρ, z) := fun ρ hρ z hz ↦ by
      have hd1 : dist ρ ρ₀ ≤ δ := by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith only [hρ.1, hρ.2]
      have hd2 : dist z z' ≤ δ := by
        rw [Real.dist_eq, abs_le]; constructor <;>
          linarith only [(le_max_right 0 (z' - δ)).trans hz.1, hz.2.trans (min_le_right L (z' + δ))]
      have hdiff := hball (x := (ρ, z))
        (by rw [Prod.dist_eq]; exact (max_le hd1 hd2).trans_lt hδ_δ₀)
      rw [Real.dist_eq, abs_lt] at hdiff; dsimp [c₀] at hdiff ⊢; linarith only [hdiff.1]
    set η : ℝ := c₀ * (2 * δ) * δ; have hη : 0 < η := by positivity
    have hIoc : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 ρ_lo := Ioc_mem_nhdsGT hρ_lo
    obtain ⟨ε, hε_mem, hε_bd⟩ := (hIoc.and ((Metric.tendsto_nhds.mp hflux_eps) (η / 2)
      (half_pos hη) |>.mono fun _ h ↦ by simpa only [Real.dist_eq, sub_zero] using h)).exists
    obtain ⟨R, hR_ge, hR_bd⟩ := ((eventually_ge_atTop ρ_hi).and ((Metric.tendsto_nhds.mp hflux_R)
      (η / 2) (half_pos hη) |>.mono fun _ h ↦ by
        simpa only [Real.dist_eq, sub_zero] using h)).exists
    have hε : 0 < ε := hε_mem.1; have hε_le : ε ≤ ρ_lo := hε_mem.2
    have hεR : ε ≤ R := hε_le.trans (hρ_lohi.trans hR_ge)
    have hup : (∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, dens (ρ, z)) < η := by
      have hrect := ree2_energy_rect_identity hL hε hεR hσ hW hree2 hσ_per hW_per
      linarith only [hrect, (abs_lt.mp hR_bd).2, (abs_lt.mp hε_bd).1]
    have hdens_cR : ContinuousOn dens (Icc ε R ×ˢ Icc (0 : ℝ) L) :=
      hdens_cont.mono fun q hq ↦ lt_of_lt_of_le hε hq.1.1
    have hlow_z : ∀ ρ ∈ Icc ρ_lo ρ_hi, c₀ * δ ≤ ∫ z in (0 : ℝ)..L, dens (ρ, z) := fun ρ hρ ↦ by
      have hρ' : ρ ∈ Icc ε R := ⟨hε_le.trans hρ.1, hρ.2.trans hR_ge⟩
      have hlow := integral_ge_sub_interval_const h0u huv hvL
        (fun z _ ↦ hdens_nonneg (ρ, z) (lt_of_lt_of_le hε hρ'.1)) (hge_c₀ ρ hρ)
        fun a b ha hab hb ↦
          (hdens_cR.comp (continuousOn_const.prodMk continuousOn_id)
            fun z (hz : z ∈ Icc a b) ↦
              ⟨hρ', ⟨ha.trans hz.1, hz.2.trans hb⟩⟩).intervalIntegrable_of_Icc hab
      linarith only [hlow, mul_le_mul_of_nonneg_left huv_gap hc₀.le]
    have hlow_rho : η ≤ ∫ ρ in ε..R, ∫ z in (0 : ℝ)..L, dens (ρ, z) := by
      have hlow := integral_ge_sub_interval_const hε_le hρ_lohi hR_ge
        (fun ρ hρ ↦ intervalIntegral.integral_nonneg hL.le fun z _ ↦
          hdens_nonneg (ρ, z) (lt_of_lt_of_le hε hρ.1)) hlow_z
        fun a b ha hab hb ↦ (rect_integrable_fst hεR hL.le hdens_cR).mono_set
          (by rw [uIcc_of_le hab, uIcc_of_le hεR]; exact Icc_subset_Icc ha hb)
      rw [show (c₀ * δ) * (ρ_hi - ρ_lo) = η by dsimp [η, ρ_hi, ρ_lo]; ring] at hlow; exact hlow
    linarith only [hup, hlow_rho]
  intro p hp
  have hsq : partialRho W p ^ 2 + partialZ W p ^ 2 = 0 :=
    (mul_eq_zero.mp (hdens_zero p hp)).resolve_left
      (div_pos hp (pow_pos (wlpEta_pos (show 0 < p.1 from hp).ne') 2)).ne'
  exact ⟨by nlinarith [hsq, sq_nonneg (partialZ W p)],
    by nlinarith [hsq, sq_nonneg (partialRho W p)]⟩

/-- **Proposition 1 (`:305-327`, arbitrary-$N$ midpoint-even energy branch)**:
given `Definition 1` data solving Eq. (10) (`IsReducedEinsteinOn`), $\sigma$ $z$-even
around every center $z_i$, $\omega$ $z$-even around every center midpoint $(z_k + z_{k+1})/2$,
vanishing radial energy flux as $\varepsilon \to 0^+$ and $R \to +\infty$ for
`reflectedTwistDiff ph c ω k`, and $O(\rho)$ axial $1$-form decay on compact subintervals of each
axis component, we obtain $J_T = 0$, alternating axis constants $c_{k+1} = c_{k-1}$,
shifted-$z$-odd symmetry of $\omega$ around every center $z_k$, and $q(\rho, z) \to 0$ on every
axis component $\mathcal{A}_k$. -/
theorem prop_no_struts_even_midpoints_energy {N : ℕ} (ph : PeriodicHorizons N)
    {A J : Fin N → ℝ} {c : ℤ → ℝ} {γH : Fin N → ℝ → ℝ} {σ ω q : ℝ × ℝ → ℝ}
    (hstat : IsPeriodicStationaryAxisymmetric ph A J c γH σ ω q)
    (hree : IsReducedEinsteinOn σ ω meridionalHalfPlane)
    (hσ_even : ∀ i : Fin N, IsZEvenOnHalfPlane σ (ph.zc i))
    (hω_mid : ∀ k : ℤ, IsZEvenOnHalfPlane ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2))
    (hflux_eps : ∀ k : ℤ,
      Tendsto (fun ε ↦ ∫ z in (0 : ℝ)..ph.L,
        reflectedTwistDiff ph c ω k (ε, z) * (ε / wlpEta σ (ε, z) ^ 2) *
          partialRho (reflectedTwistDiff ph c ω k) (ε, z))
        (𝓝[>] 0) (𝓝 0))
    (hflux_R : ∀ k : ℤ,
      Tendsto (fun R ↦ ∫ z in (0 : ℝ)..ph.L,
        reflectedTwistDiff ph c ω k (R, z) * (R / wlpEta σ (R, z) ^ 2) *
          partialRho (reflectedTwistDiff ph c ω k) (R, z))
        atTop (𝓝 0))
    (haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter ph k + cyclicMass ph k < a → a ≤ b →
      b < cyclicCenter ph (k + 1) - cyclicMass ph (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b, |qOneFormZ σ ω (ρ, z)| ≤ C * ρ) :
    totalAngularMomentum J = 0 ∧
    (∀ k : ℤ, c (k + 1) = c (k - 1)) ∧
    (∀ k : ℤ, IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) ((c k + c (k - 1)) / 2)) ∧
    (∀ k : ℤ, ∀ z ∈ Ioo (cyclicCenter ph k + cyclicMass ph k)
      (cyclicCenter ph (k + 1) - cyclicMass ph (k + 1)),
      Tendsto (fun ρ ↦ q (ρ, z)) (𝓝[>] 0) (𝓝 0)) := by
  rcases (isPeriodicStationaryAxisymmetric_def _ _ _ _ _ _ _ _).mp hstat with
    ⟨hσ_cd, hω_cd, _, hσ_per, hω_per, _, _, _, hAx_bc, _, _, _, _⟩
  have ⟨hs_eq, hm_alt, heqdist⟩ := equidistant_centers_of_sigma_even ph hstat hσ_even
  have ⟨hc_alt, hJT⟩ := alternating_constants_of_midpoint_even ph hstat hm_alt heqdist hω_mid
  have hσ_cyc := isZEvenOnHalfPlane_cyclicCenter_of_fin ph hσ_per hσ_even
  have hree2 : ∀ p ∈ meridionalHalfPlane, IsREE2At σ ω p := fun p hp ↦
    ((isReducedEinsteinOn_def σ ω meridionalHalfPlane).mp hree p hp).2
  have hω_shifted : ∀ k : ℤ,
      IsZShiftedOddOnHalfPlane ω (cyclicCenter ph k) ((c k + c (k - 1)) / 2) := fun k ↦ by
    let W := reflectedTwistDiff ph c ω k
    have hW_cd := contDiffOn_reflectedTwistDiff ph c hω_cd k
    have hW_cd1 : ContDiffOn ℝ 1 W meridionalHalfPlane := hW_cd.of_le (by norm_num)
    have hW_grad := grad_eq_zero_of_ree2_periodic_vanishing_flux ph.hL (hσ_cd.of_le (by norm_num))
      hW_cd (isREE2At_reflectedTwistDiff ph c hω_cd k (hσ_cyc k) hree2) hσ_per
      (fun ρ z hρ ↦ reflectedTwistDiff_add_period ph c hω_per k hρ) (hflux_eps k) (hflux_R k)
    let ak := cyclicAxisMid ph k
    let aprev := cyclicAxisMid ph (k - 1)
    have haprev_mem : aprev ∈ Ioo (cyclicCenter ph (k - 1) + cyclicMass ph (k - 1))
        (cyclicCenter ph (k - 1 + 1) - cyclicMass ph (k - 1 + 1)) := by
      simpa [aprev, sub_add_cancel] using cyclicAxisMid_mem_Ioo ph (k - 1)
    have href_mid : 2 * cyclicCenter ph k - ak = aprev := by
      dsimp [ak, aprev, cyclicAxisMid]; rw [sub_add_cancel]; linarith only [hs_eq k]
    have hW_eq : (fun ρ ↦ W (ρ, ak)) = fun ρ ↦ ω (ρ, ak) + ω (ρ, aprev) - (c k + c (k - 1)) :=
      funext fun ρ ↦ by dsimp [W]; rw [reflectedTwistDiff_def, href_mid]
    have hW_lim : Tendsto (fun ρ ↦ W (ρ, ak)) (𝓝[>] 0) (𝓝 0) := by
      rw [hW_eq]
      simpa [sub_self] using (((hAx_bc k ak (cyclicAxisMid_mem_Ioo ph k)).2).add
        ((hAx_bc (k - 1) aprev haprev_mem).2)).sub_const (c k + c (k - 1))
    have hW_zero : ∀ ρ z : ℝ, 0 < ρ → W (ρ, z) = 0 := fun ρ z hρ ↦ by
      have hW_z : W (ρ, z) = W (ρ, ak) := sub_eq_zero.mp <|
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ W (ρ, t))
          (f' := fun _ ↦ (0 : ℝ)) (fun t _ ↦ by
            have := (hW_cd1.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
              (show (ρ, t) ∈ meridionalHalfPlane from hρ)).hasDerivAt
            rwa [← partialZ_def, (hW_grad (ρ, t) hρ).2] at this)
          intervalIntegrable_const).symm.trans intervalIntegral.integral_zero
      have hW_rho : ∀ r : ℝ, 0 < r → W (r, ak) = W (ρ, ak) := fun r hr ↦ sub_eq_zero.mp <|
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ W (x, ak))
          (f' := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
            have hx0 := mem_uIcc_pos hρ hr hx
            have := (hW_cd1.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl
              (show (x, ak) ∈ meridionalHalfPlane from hx0)).hasDerivAt
            rwa [← partialRho_def, (hW_grad (x, ak) hx0).1] at this)
          intervalIntegrable_const).symm.trans intervalIntegral.integral_zero
      have hev : (fun r ↦ W (r, ak)) =ᶠ[𝓝[>] 0] fun _ ↦ W (ρ, ak) := by
        filter_upwards [self_mem_nhdsWithin] with r hr; exact hW_rho r (mem_Ioi.mp hr)
      linarith only [tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hW_lim, hW_z]
    rw [isZShiftedOddOnHalfPlane_iff_reflect]; intro ρ z hρ
    have hw0 := hW_zero ρ z hρ; dsimp [W] at hw0; rw [reflectedTwistDiff_def] at hw0
    dsimp only at hw0; linarith only [hw0]
  exact ⟨hJT, hc_alt, hω_shifted, prop_no_struts_shifted_odd ph hstat hσ_even
    (fun k ↦ ⟨(c k + c (k - 1)) / 2, hω_shifted k⟩) haxis_bd⟩

end EnergyMethod

/-! ### 5. Counterexample to Symmetry-Only Even-N Claim and Non-Vacuity -/

section CounterexampleAndNonVacuity

/-- **Erratum witness for `Proposition 1` (`:309`)**: for $N = 2$ ($L = 8$, $z_0 = -2$, $z_1 = 2$),
$\sigma = 0$ is $8$-periodic and $z$-even at each horizon center, while
$\omega(\rho, z) = \rho^4 (\cos(\pi z / 4) + \cos(\pi z / 2))$ is $C^2$, $8$-periodic, vanishes
with $\partial_\rho\omega \to 0$ at $\rho \to 0^+$, and is $z$-even around every center midpoint
$(z_k + z_{k+1}) / 2$. Nevertheless $\omega$ fails shifted-$z$-oddness around $z_0 = -2$, and the
vertical contour integral $\int_0^4 q_z(1, z)\,dz = -4 \neq 0$, showing that `REE2` cannot be
omitted in the even-$N$ midpoint-even branch. -/
theorem midpoint_even_symmetry_alone_not_vanishing :
    let ph := periodicHorizonsTwoWitness
    let σ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ω : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 * (Real.cos (Real.pi * p.2 / 4) +
      Real.cos (Real.pi * p.2 / 2))
    (ContDiffOn ℝ 2 σ meridionalHalfPlane ∧ ContDiffOn ℝ 2 ω meridionalHalfPlane) ∧
    (∀ ρ z : ℝ, 0 < ρ → σ (ρ, z + ph.L) = σ (ρ, z) ∧ ω (ρ, z + ph.L) = ω (ρ, z)) ∧
    (∀ z : ℝ, Tendsto (fun ρ ↦ ω (ρ, z)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ρ ↦ partialRho ω (ρ, z)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i : Fin 2, IsZEvenAt σ (ph.zc i)) ∧
    (∀ k : ℤ, IsZEvenAt ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2)) ∧
    (∀ C : ℝ, ¬ IsZShiftedOddAt ω (ph.zc 0) C) ∧
    (∫ z in (0 : ℝ)..4, qOneFormZ σ ω (1, z)) = -4 := by
  dsimp only; set ph := periodicHorizonsTwoWitness
  let σ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let ω : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 * (Real.cos (Real.pi * p.2 / 4) +
    Real.cos (Real.pi * p.2 / 2))
  have hωρ : ∀ ρ z : ℝ, partialRho ω (ρ, z) =
      4 * ρ ^ 3 * (Real.cos (Real.pi * z / 4) + Real.cos (Real.pi * z / 2)) := fun ρ z ↦ by
    rw [partialRho_def]
    simp [ω, ((hasDerivAt_pow 4 ρ).mul_const
      (Real.cos (Real.pi * z / 4) + Real.cos (Real.pi * z / 2))).deriv]
  have hωz : ∀ ρ z : ℝ, partialZ ω (ρ, z) =
      ρ ^ 4 * (-(Real.pi / 4) * Real.sin (Real.pi * z / 4) -
        (Real.pi / 2) * Real.sin (Real.pi * z / 2)) := fun ρ z ↦ by
    have hd1 : HasDerivAt (fun t ↦ Real.cos (Real.pi * t / 4))
        (-(Real.pi / 4) * Real.sin (Real.pi * z / 4)) z := by
      simpa [mul_comm, mul_neg] using (((hasDerivAt_id z).const_mul Real.pi).div_const 4).cos
    have hd2 : HasDerivAt (fun t ↦ Real.cos (Real.pi * t / 2))
        (-(Real.pi / 2) * Real.sin (Real.pi * z / 2)) z := by
      simpa [mul_comm, mul_neg] using (((hasDerivAt_id z).const_mul Real.pi).div_const 2).cos
    rw [partialZ_def]; exact ((hd1.add hd2).const_mul (ρ ^ 4)).congr_deriv (by ring) |>.deriv
  have hmid_even : ∀ k : ℤ,
      IsZEvenAt ω ((cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2) := fun k ↦ by
    have hex_m : ∃ m : ℤ, (cyclicCenter ph k + cyclicCenter ph (k + 1)) / 2 = 4 * (m : ℝ) := by
      set r : ℤ := k % 2; set q : ℤ := k / 2
      have := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos k two_pos
      rcases show r = 0 ∨ r = 1 by omega with hr | hr
      · refine ⟨2 * q, ?_⟩
        rw [cyclicCenter_periodicHorizons_two_witness_even hr,
          cyclicCenter_periodicHorizons_two_witness_odd (by omega), show (k + 1) / 2 = q by omega]
        push_cast; ring
      · refine ⟨2 * q + 1, ?_⟩
        rw [cyclicCenter_periodicHorizons_two_witness_odd hr,
          cyclicCenter_periodicHorizons_two_witness_even (by omega),
          show (k + 1) / 2 = q + 1 by omega]; push_cast; ring
    obtain ⟨m, hm⟩ := hex_m; rw [isZEvenAt_def]; intro ρ δ; rw [hm]; dsimp [ω]
    rw [show Real.pi * (4 * (m : ℝ) + δ) / 4 = Real.pi * δ / 4 + (m : ℝ) * Real.pi by ring,
      show Real.pi * (4 * (m : ℝ) - δ) / 4 = -(Real.pi * δ / 4) + (m : ℝ) * Real.pi by ring,
      show Real.pi * (4 * (m : ℝ) + δ) / 2 =
        Real.pi * δ / 2 + ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      show Real.pi * (4 * (m : ℝ) - δ) / 2 =
        -(Real.pi * δ / 2) + ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi,
      Real.cos_add_int_mul_pi, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_neg]
  have hnot_odd : ∀ C : ℝ, ¬ IsZShiftedOddAt ω (ph.zc 0) C := fun C h ↦ by
    rw [isZShiftedOddAt_def] at h; have h0 := h 1 0; have h2 := h 1 2
    rw [periodicHorizons_two_witness_zc_zero] at h0 h2; dsimp [ω] at h0 h2
    rw [show -2 + (0 : ℝ) = -2 by ring, show -2 - (0 : ℝ) = -2 by ring,
      show Real.pi * -2 / 4 = -(Real.pi / 2) by ring,
      show Real.pi * -2 / 2 = -Real.pi by ring] at h0
    rw [show -2 + (2 : ℝ) = 0 by ring, show -2 - (2 : ℝ) = -4 by ring,
      show Real.pi * -4 / 4 = -Real.pi by ring,
      show Real.pi * -4 / 2 = -(2 * Real.pi) by ring] at h2
    simp only [one_pow, one_mul, mul_zero, zero_div, Real.cos_neg, Real.cos_pi_div_two,
      Real.cos_pi, Real.cos_zero, Real.cos_two_pi] at h0 h2
    linarith only [h0, h2]
  have hint_eq : (∫ z in (0 : ℝ)..4, qOneFormZ σ ω (1, z)) = -4 := by
    have hq_eq : ∀ z : ℝ, qOneFormZ σ ω (1, z) =
        -2 * (Real.cos (Real.pi * z / 4) + Real.cos (Real.pi * z / 2)) *
          ((Real.pi / 4) * Real.sin (Real.pi * z / 4) +
            (Real.pi / 2) * Real.sin (Real.pi * z / 2)) := fun z ↦ by
      rw [qOneFormZ_def, show partialRho σ (1, z) = 0 by rw [partialRho_def]; simp [σ],
        show partialZ σ (1, z) = 0 by rw [partialZ_def]; simp [σ],
        show wlpEta σ (1, z) = 1 by simp [wlpEta_apply, σ], hωρ, hωz]; ring
    let u : ℝ → ℝ := fun z ↦ Real.cos (Real.pi * z / 4)
    let F : ℝ → ℝ := fun z ↦ 4 * u z ^ 4 + 4 * u z ^ 3 - 3 * u z ^ 2 - 2 * u z
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 4, HasDerivAt F (qOneFormZ σ ω (1, z)) z := fun z _ ↦ by
      have hu : HasDerivAt u (-(Real.pi / 4) * Real.sin (Real.pi * z / 4)) z := by
        simpa [u, mul_comm, mul_neg] using (((hasDerivAt_id z).const_mul Real.pi).div_const 4).cos
      refine (((((hu.pow 4).const_mul 4).add ((hu.pow 3).const_mul 4)).sub
        ((hu.pow 2).const_mul 3)).sub (hu.const_mul 2)).congr_deriv ?_
      rw [hq_eq, show Real.pi * z / 2 = 2 * (Real.pi * z / 4) by ring,
        Real.cos_two_mul, Real.sin_two_mul]; dsimp [u]; ring
    have hcont : Continuous (fun z : ℝ ↦ qOneFormZ σ ω (1, z)) := by simp_rw [hq_eq]; continuity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 4)]
    have hu4 : u 4 = -1 := by
      dsimp [u]; rw [show Real.pi * 4 / 4 = Real.pi by ring, Real.cos_pi]
    dsimp [F]; rw [show u 0 = 1 by simp [u], hu4]; norm_num
  refine ⟨⟨contDiffOn_const, (contDiffOn_fst.pow 4).mul
      (((contDiffOn_const.mul contDiffOn_snd).div_const 4).cos.add
        ((contDiffOn_const.mul contDiffOn_snd).div_const 2).cos)⟩,
    fun ρ z _ ↦ ⟨rfl, ?_⟩, fun z ↦ ⟨?_, ?_⟩,
    fun i ↦ (isZEvenAt_def _ _).mpr fun _ _ ↦ rfl, hmid_even, hnot_odd, hint_eq⟩
  · rw [periodicHorizons_two_witness_L]
    rw [show Real.pi * (z + 8) / 4 = Real.pi * z / 4 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      show Real.pi * (z + 8) / 2 = Real.pi * z / 2 + (4 : ℤ) * Real.pi by push_cast; ring,
      Real.cos_add_int_mul_pi]; norm_num
  · exact tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using ((continuous_pow 4 (M := ℝ)).mul_const _).tendsto 0
  · rw [show (fun ρ : ℝ ↦ partialRho (fun p : ℝ × ℝ ↦ p.1 ^ 4 * (Real.cos (Real.pi * p.2 / 4) +
        Real.cos (Real.pi * p.2 / 2))) (ρ, z)) = fun ρ : ℝ ↦
      4 * ρ ^ 3 * (Real.cos (Real.pi * z / 4) + Real.cos (Real.pi * z / 2)) from funext (hωρ · z)]
    exact tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using (((continuous_pow 3 (M := ℝ)).const_mul 4).mul_const _).tendsto 0

/-- **Joint non-vacuity wiring for Proposition 1**: instantiates
`prop_no_struts_even_midpoints_energy` on the explicit two-horizon static periodic solution
`(periodicHorizonsTwoWitness, periodicTwoHorizonSigma, 0, periodicTwoHorizonQ)`, proving
$q(\rho, z) \to 0$ as $\rho \to 0^+$ on every axis component $k \in \mathbb{Z}$. -/
theorem prop_no_struts_nonvacuity :
    ∀ k : ℤ, ∀ z ∈ Ioo
      (cyclicCenter periodicHorizonsTwoWitness k + cyclicMass periodicHorizonsTwoWitness k)
      (cyclicCenter periodicHorizonsTwoWitness (k + 1) -
        cyclicMass periodicHorizonsTwoWitness (k + 1)),
      Tendsto (fun ρ ↦ periodicTwoHorizonQ (ρ, z)) (𝓝[>] 0) (𝓝 0) := by
  rcases stationary_two_horizon_nonvacuity with ⟨hstat, hree, _, hσ_neg2, hσ_2, _, _⟩
  have hσ_even : ∀ i : Fin 2, IsZEvenOnHalfPlane periodicTwoHorizonSigma
      (periodicHorizonsTwoWitness.zc i) := fun i ↦ by
    fin_cases i
    · simpa [periodicHorizons_two_witness_zc_zero] using hσ_neg2.toHalfPlane
    · simpa [periodicHorizons_two_witness_zc_one] using hσ_2.toHalfPlane
  have hflux0 : ∀ (k : ℤ) (r : ℝ),
      (∫ z in (0 : ℝ)..periodicHorizonsTwoWitness.L,
        reflectedTwistDiff periodicHorizonsTwoWitness (fun _ ↦ 0) (fun _ ↦ 0) k (r, z) *
          (r / wlpEta periodicTwoHorizonSigma (r, z) ^ 2) * partialRho (reflectedTwistDiff
            periodicHorizonsTwoWitness (fun _ ↦ 0) (fun _ ↦ 0) k) (r, z)) = 0 :=
    fun _ _ ↦ by simp [reflectedTwistDiff_def]
  have haxis_bd : ∀ k : ℤ, ∀ a b : ℝ,
      cyclicCenter periodicHorizonsTwoWitness k + cyclicMass periodicHorizonsTwoWitness k < a →
      a ≤ b →
      b < cyclicCenter periodicHorizonsTwoWitness (k + 1) -
        cyclicMass periodicHorizonsTwoWitness (k + 1) →
      ∃ C : ℝ, ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ z ∈ Icc a b,
        |qOneFormZ periodicTwoHorizonSigma (fun _ ↦ 0) (ρ, z)| ≤ C * ρ := by
    intro k a b ha hab hb
    set r : ℤ := k % 2; set qk : ℤ := k / 2; set a' := a - (qk : ℝ) * 8
    set b' := b - (qk : ℝ) * 8
    have := Int.emod_nonneg k (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos k two_pos
    have ha'b' : a' ≤ b' := by dsimp [a', b']; linarith only [hab]
    have hex : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ z' ∈ Icc a' b',
        |partialRho periodicTwoHorizonSigma (ρ, z')| ≤ C * ρ ∧
        |partialZ periodicTwoHorizonSigma (ρ, z')| ≤ C := by
      rcases show r = 0 ∨ r = 1 by omega with hr | hr
      · rw [cyclicCenter_periodicHorizons_two_witness_even hr,
          cyclicMass_periodicHorizons_two_witness] at ha
        rw [cyclicCenter_periodicHorizons_two_witness_odd (by omega),
          show (k + 1) / 2 = qk by omega, cyclicMass_periodicHorizons_two_witness] at hb
        exact axis_gap_periodicTwoHorizonSigma_bounds
          (by dsimp [a']; linarith only [ha]) ha'b' (by dsimp [b']; linarith only [hb])
      · rw [cyclicCenter_periodicHorizons_two_witness_odd hr,
          cyclicMass_periodicHorizons_two_witness] at ha
        rw [cyclicCenter_periodicHorizons_two_witness_even (by omega),
          show (k + 1) / 2 = qk + 1 by omega, cyclicMass_periodicHorizons_two_witness] at hb
        push_cast at hb
        obtain ⟨C1, hC1, hb1⟩ := axis_periodicRod_bounds (L := 8) (m := 1) (a := a' + 2)
          (b := b' + 2) (by norm_num) one_pos (by dsimp [a']; linarith only [ha])
          (by linarith only [ha'b']) (by dsimp [b']; linarith only [hb])
        obtain ⟨C2, hC2, hb2⟩ := axis_periodicRod_bounds (L := 8) (m := 1) (a := a' - 2)
          (b := b' - 2) (by norm_num) one_pos (by dsimp [a']; linarith only [ha])
          (by linarith only [ha'b']) (by dsimp [b']; linarith only [hb])
        refine ⟨C1 + C2, add_nonneg hC1 hC2, fun ρ hρ z' hz' ↦ ?_⟩
        have h1 := hb1 ρ hρ (z' + 2) ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
        have h2 := hb2 ρ hρ (z' - 2) ⟨by linarith only [hz'.1], by linarith only [hz'.2]⟩
        rw [partialRho_periodicTwoHorizonSigma hρ.1, partialZ_periodicTwoHorizonSigma hρ.1]
        exact ⟨(abs_add_le _ _).trans ((add_le_add h1.1 h2.1).trans_eq (by ring)),
          (abs_add_le _ _).trans (add_le_add h1.2 h2.2)⟩
    obtain ⟨C, hC0, hbd⟩ := hex
    refine ⟨C ^ 2 / 2, 1, one_pos, fun ρ hρ z hz ↦ ?_⟩
    have hbd' := hbd ρ hρ (z - (qk : ℝ) * 8)
      ⟨by dsimp [a']; linarith only [hz.1], by dsimp [b']; linarith only [hz.2]⟩
    have hdρ : partialRho periodicTwoHorizonSigma (ρ, z) =
        partialRho periodicTwoHorizonSigma (ρ, z - (qk : ℝ) * 8) := by
      rw [partialRho_def, partialRho_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [eventually_gt_nhds hρ.1] with r0 _
        simpa [sub_add_cancel] using periodicTwoHorizonSigma_add_int_period r0 qk (z - qk * 8))
    have hdz : partialZ periodicTwoHorizonSigma (ρ, z) =
        partialZ periodicTwoHorizonSigma (ρ, z - (qk : ℝ) * 8) := by
      rw [partialZ_def, partialZ_def]
      simpa [periodicTwoHorizonSigma_add_int_period ρ qk, sub_add_cancel] using
        (deriv_comp_add_const (fun t ↦ periodicTwoHorizonSigma (ρ, t))
          ((qk : ℝ) * 8) (z - (qk : ℝ) * 8)).symm
    rw [qOneFormZ_def, show partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (ρ, z) = 0 by
        rw [partialRho_def]; simp,
      show partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (ρ, z) = 0 by rw [partialZ_def]; simp,
      zero_mul, zero_div, add_zero, hdρ, hdz, abs_mul, abs_of_pos (div_pos hρ.1 two_pos), abs_mul]
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul hbd'.2 hbd'.1 (abs_nonneg _) hC0)
      (div_pos hρ.1 two_pos).le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hρ.1.le hρ.2)
        (div_nonneg (sq_nonneg C) zero_le_two))
  exact (prop_no_struts_even_midpoints_energy periodicHorizonsTwoWitness hstat hree hσ_even
    (fun _ _ _ _ ↦ rfl) (fun k ↦ by simp_rw [hflux0 k]; exact tendsto_const_nhds)
    (fun k ↦ by simp_rw [hflux0 k]; exact tendsto_const_nhds) haxis_bd).2.2.2

end CounterexampleAndNonVacuity

end Papers.arxiv_2602_22501

end
