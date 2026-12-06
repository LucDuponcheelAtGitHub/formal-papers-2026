module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2608_13105.HarmonicOrbits

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Harmonic Potential Scattering Integral and Finite-Speed Series (§§4.2–4.3)

Formalizes Section 4.2 and the $\mathbf{J}_v$ series expansion and
critical-velocity convergence analysis of Section 4.3 of
`arXiv:2608.13105v1` (`Tomography.tex:695–777`) for $\mathbf{F}(\mathbf{x}) = -2\mathbf{x}$.

## Main declarations

- Infinite-speed chord integral: `harmonicChordS`, `harmonicChordS_sin`,
  `abs_harmonicChordS_le_one`, `harmonicChordS_peak`, `harmonic_infVectorRayIntegral`.
- Exact finite-speed chord orbit: `harmonicChordOrbit`, `harmonicChordB`,
  `hasDerivAt_harmonicChordOrbit`, `hasDerivAt_deriv_harmonicChordOrbit`,
  `harmonicChordOrbit_bdy`, `harmonicChord_speed_sq_eq`,
  `harmonicChord_quartic_and_discriminant`, `harmonicChordTanSq`, `harmonicChordTan`,
  `harmonicChordTime`, `harmonicChordTan_sq_eq`, `harmonicChordTan_quartic`,
  `harmonicChordTime_pos`, `harmonicChordOrbit_harmonicChordTime`.
- Momentum change and exact $\mathbf{J}_v$: `harmonicChordOrbit_delta_v`, `harmonicExactJv`,
  `harmonicExactJv_eq_epsilon_form`, `harmonicExactJv_eq_vectorRayIntegral`,
  `harmonicExactJv_zero_impact`, `harmonicChordOrbit_zero_impact`,
  `harmonicExactJv_tendsto_atTop`.
- $O(v^{-8})$ series and critical velocity $v_c = \sqrt{2}$:
  `harmonicExactJv_series_bound_of_disc`, `harmonicExactJv_series_bound`,
  `harmonicExactJv_order_two_tendsto`, `harmonicExactJv_order_four_tendsto`,
  `harmonic_series_discriminant_iff`, `harmonic_criticalVelocity_bound`,
  `harmonic_criticalVelocity_peak`, `harmonic_series_uniform_discriminant`,
  `iteratedDeriv_halfArcsin_eq`, `harmonic_series_converges_of_disc`,
  `harmonic_series_converges_above_critical`, `harmonic_series_diverges_below_critical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13105

open Filter InnerProductSpace MeasureTheory Real Set Topology

section HarmonicChordInfinite

/-- Dimensionless impact-parameter coordinate $s(\rho) = 2\rho\sqrt{1 - \rho^2}$
(`Tomography.tex:710`). -/
noncomputable def harmonicChordS (ρ : ℝ) : ℝ := 2 * ρ * Real.sqrt (1 - ρ ^ 2)

theorem harmonicChordS_def :
    harmonicChordS = fun ρ : ℝ ↦ 2 * ρ * Real.sqrt (1 - ρ ^ 2) := by rfl

@[simp, grind =] theorem harmonicChordS_apply (ρ : ℝ) :
    harmonicChordS ρ = 2 * ρ * Real.sqrt (1 - ρ ^ 2) := by rfl

/-- Relation $s(\rho) = \rho\,L(\rho)$ between `harmonicChordS` and `chordLength`. -/
theorem harmonicChordS_eq_mul_chordLength (ρ : ℝ) : harmonicChordS ρ = ρ * chordLength ρ := by
  rw [harmonicChordS_apply, chordLength_apply]; ring

/-- At $\rho = \sin\alpha$ ($\alpha \in [-\pi/2, \pi/2]$), $s = \sin(2\alpha)$
(`Tomography.tex:710`). -/
theorem harmonicChordS_sin {α : ℝ} (h1 : -(Real.pi / 2) ≤ α) (h2 : α ≤ Real.pi / 2) :
    harmonicChordS (Real.sin α) = Real.sin (2 * α) := by
  rw [harmonicChordS_apply, ← Real.cos_eq_sqrt_one_sub_sin_sq h1 h2, Real.sin_two_mul]

/-- Uniform bound $|s(\rho)| \le 1$ on $\mathbb{R}$ (`Tomography.tex:777`). -/
theorem abs_harmonicChordS_le_one (ρ : ℝ) : |harmonicChordS ρ| ≤ 1 := by
  by_cases hρ : |ρ| ≤ 1
  · have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    have hsq : harmonicChordS ρ ^ 2 ≤ 1 := by
      rw [harmonicChordS_apply, mul_pow, mul_pow, Real.sq_sqrt h1]
      nlinarith [sq_nonneg (2 * ρ ^ 2 - 1)]
    exact abs_le.mpr ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  · have h1 : 1 - ρ ^ 2 ≤ 0 := by nlinarith [sq_abs ρ, abs_nonneg ρ, not_le.mp hρ]
    simp [harmonicChordS_apply, Real.sqrt_eq_zero_of_nonpos h1]

/-- Peak value $s(1/\sqrt{2}) = 1$ (`Tomography.tex:777`). -/
theorem harmonicChordS_peak : harmonicChordS (1 / Real.sqrt 2) = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [harmonicChordS_apply, show (1 : ℝ) - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
      rw [div_pow, one_pow, hsq]; norm_num, Real.sqrt_sq (by positivity)]
  field_simp; exact hsq.symm

/-- Infinite-speed vector ray integral $\mathbf{J}_\infty(L) = -2 s \mathbf{n}$ for
$\mathbf{F}(\mathbf{x}) = -2\mathbf{x}$ (`Tomography.tex:706–708`). -/
theorem harmonic_infVectorRayIntegral (θ ρ : ℝ) :
    infVectorRayIntegral harmonicForce (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) =
      (-2 * harmonicChordS ρ) • unitNormal θ := by
  rw [infVectorRayIntegral_apply]
  have hfn : (fun s : ℝ ↦ harmonicForce (chordEntry θ ρ + s • unitTangent θ)) =
      fun s ↦ (-2 * ρ) • unitNormal θ + (-2 * (s - chordLength ρ / 2)) • unitTangent θ := by
    ext1 s; rw [harmonicForce_apply, chordEntry_apply]; module
  have hint : IntervalIntegrable (fun s : ℝ ↦ -2 * (s - chordLength ρ / 2)) volume 0
      (chordLength ρ) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hs : ∫ s in (0 : ℝ)..chordLength ρ, (-2 * (s - chordLength ρ / 2)) = 0 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) (chordLength ρ),
        HasDerivAt (fun t : ℝ ↦ -(t - chordLength ρ / 2) ^ 2)
          (-2 * (s - chordLength ρ / 2)) s := fun s _ ↦ by
      convert (((hasDerivAt_id' s).sub_const _).pow 2).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
  have h2 : IntervalIntegrable
      (fun s : ℝ ↦ (-2 * (s - chordLength ρ / 2)) • unitTangent θ) volume 0 (chordLength ρ) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).smul
      continuous_const).intervalIntegrable _ _
  have hi2 : (∫ s in (0 : ℝ)..chordLength ρ,
      (-2 * (s - chordLength ρ / 2)) • unitTangent θ) = 0 := by
    rw [intervalIntegral.integral_smul_const, hs, zero_smul]
  rw [hfn, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) h2, hi2,
    add_zero, intervalIntegral.integral_const, sub_zero, smul_smul,
    harmonicChordS_eq_mul_chordLength]
  congr 1; ring

end HarmonicChordInfinite

section HarmonicChordFiniteSpeed

/-- General harmonic chord trajectory $\mathbf{x}(t) = \cos(\sqrt{2} t) \mathbf{A} +
\sin(\sqrt{2} t) \mathbf{B}$ (`Tomography.tex:714`). -/
noncomputable def harmonicChordOrbit (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) := Real.cos (Real.sqrt 2 * t) • A + Real.sin (Real.sqrt 2 * t) • B

theorem harmonicChordOrbit_def : harmonicChordOrbit = fun A B t ↦
    Real.cos (Real.sqrt 2 * t) • A + Real.sin (Real.sqrt 2 * t) • B := by rfl

@[simp, grind =] theorem harmonicChordOrbit_apply (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    harmonicChordOrbit A B t =
      Real.cos (Real.sqrt 2 * t) • A + Real.sin (Real.sqrt 2 * t) • B := by rfl

/-- Boundary coefficient $\mathbf{B} = (\mathbf{x}_{\mathrm{out}} - \cos(\sqrt{2} T)
\mathbf{x}_{\mathrm{in}}) / \sin(\sqrt{2} T)$ (`Tomography.tex:719`). -/
noncomputable def harmonicChordB (θ ρ T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin (Real.sqrt 2 * T))⁻¹ •
    (chordExit θ ρ - Real.cos (Real.sqrt 2 * T) • chordEntry θ ρ)

theorem harmonicChordB_def : harmonicChordB = fun θ ρ T ↦ (Real.sin (Real.sqrt 2 * T))⁻¹ •
    (chordExit θ ρ - Real.cos (Real.sqrt 2 * T) • chordEntry θ ρ) := by rfl

@[simp, grind =] theorem harmonicChordB_apply (θ ρ T : ℝ) : harmonicChordB θ ρ T =
    (Real.sin (Real.sqrt 2 * T))⁻¹ •
      (chordExit θ ρ - Real.cos (Real.sqrt 2 * T) • chordEntry θ ρ) := by rfl

private lemma hasDerivAt_cos_sin_sqrt2' (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (Real.sqrt 2 * s))
        (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) t ∧
      HasDerivAt (fun s : ℝ ↦ Real.sin (Real.sqrt 2 * s))
        (Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ Real.sqrt 2 * s) (Real.sqrt 2) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
  exact ⟨by simpa [Function.comp_def, mul_comm, mul_neg] using (Real.hasDerivAt_cos _).comp t hl,
    by simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin _).comp t hl⟩

/-- First derivative of `harmonicChordOrbit`. -/
theorem hasDerivAt_harmonicChordOrbit (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (harmonicChordOrbit A B)
      ((-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) • A +
        (Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) • B) t := by
  obtain ⟨hc, hs⟩ := hasDerivAt_cos_sin_sqrt2' t; exact (hc.smul_const A).add (hs.smul_const B)

/-- Derivative evaluation for `harmonicChordOrbit`. -/
theorem deriv_harmonicChordOrbit (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (harmonicChordOrbit A B) t =
      (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)) • A +
        (Real.sqrt 2 * Real.cos (Real.sqrt 2 * t)) • B :=
  (hasDerivAt_harmonicChordOrbit A B t).deriv

/-- Harmonic oscillator equation $\ddot{\mathbf{x}}(t) = -2 \mathbf{x}(t)$ for
`harmonicChordOrbit`. -/
theorem hasDerivAt_deriv_harmonicChordOrbit (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (deriv (harmonicChordOrbit A B)) (harmonicForce (harmonicChordOrbit A B t)) t := by
  rw [show deriv (harmonicChordOrbit A B) = fun s : ℝ ↦
      (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * s)) • A +
        (Real.sqrt 2 * Real.cos (Real.sqrt 2 * s)) • B from
    funext (deriv_harmonicChordOrbit A B)]
  obtain ⟨hc, hs⟩ := hasDerivAt_cos_sin_sqrt2' t
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hd := ((hs.const_mul (-Real.sqrt 2)).smul_const A).add
    ((hc.const_mul (Real.sqrt 2)).smul_const B)
  convert hd using 1
  rw [harmonicForce_apply, harmonicChordOrbit_apply, smul_add, smul_smul, smul_smul]
  congr 1
  · rw [show (-Real.sqrt 2 * (Real.sqrt 2 * Real.cos (Real.sqrt 2 * t))) =
      -(Real.sqrt 2 * Real.sqrt 2) * Real.cos (Real.sqrt 2 * t) by ring, hsq, neg_mul]
  · rw [show (Real.sqrt 2 * (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * t))) =
      -(Real.sqrt 2 * Real.sqrt 2) * Real.sin (Real.sqrt 2 * t) by ring, hsq, neg_mul]

/-- Boundary values $\mathbf{x}(0) = \mathbf{x}_{\mathrm{in}}$ and $\mathbf{x}(T) =
\mathbf{x}_{\mathrm{out}}$ (`Tomography.tex:716–719`). -/
theorem harmonicChordOrbit_bdy {θ ρ T : ℝ} (hsin : Real.sin (Real.sqrt 2 * T) ≠ 0) :
    harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T) 0 = chordEntry θ ρ ∧
      harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T) T = chordExit θ ρ := by
  refine ⟨by simp, ?_⟩
  rw [harmonicChordOrbit_apply, harmonicChordB_apply, smul_smul, mul_inv_cancel₀ hsin, one_smul]
  module

/-- Decomposition of $\mathbf{x}_{\mathrm{out}} - \cos(\sqrt{2} T)\mathbf{x}_{\mathrm{in}}$
in `(unitNormal θ, unitTangent θ)` (`Tomography.tex:724`). -/
theorem chordExit_sub_cos_chordEntry (θ ρ T : ℝ) :
    chordExit θ ρ - Real.cos (Real.sqrt 2 * T) • chordEntry θ ρ =
      ((1 - Real.cos (Real.sqrt 2 * T)) * ρ) • unitNormal θ +
        ((chordLength ρ / 2) * (1 + Real.cos (Real.sqrt 2 * T))) • unitTangent θ := by
  rw [chordExit_apply, chordEntry_apply]; module

private lemma half_angle_sin_cos_tan {u : ℝ} (hc : Real.cos u ≠ 0) (hs : Real.sin (2 * u) ≠ 0) :
    (1 - Real.cos (2 * u)) / Real.sin (2 * u) = Real.tan u ∧
      (1 + Real.cos (2 * u)) / Real.sin (2 * u) = (Real.tan u)⁻¹ := by
  have h2s : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hsu : Real.sin u ≠ 0 := fun h0 ↦ hs <| by rw [h2s, h0]; ring
  refine ⟨?_, ?_⟩
  · rw [Real.cos_two_mul', h2s, Real.tan_eq_sin_div_cos]; field_simp [hc, hsu]
    rw [Real.cos_sq' u]; ring
  · rw [Real.cos_two_mul', h2s, Real.tan_eq_sin_div_cos]; field_simp [hc, hsu]
    rw [Real.sin_sq u]; ring

private lemma harmonicChordB_tan {θ ρ T : ℝ} (hc : Real.cos (Real.sqrt 2 * T / 2) ≠ 0)
    (hsin : Real.sin (Real.sqrt 2 * T) ≠ 0) :
    let t := Real.tan (Real.sqrt 2 * T / 2)
    harmonicChordB θ ρ T =
      (ρ * t) • unitNormal θ + (Real.sqrt (1 - ρ ^ 2) / t) • unitTangent θ := by
  intro t
  have h2u : 2 * (Real.sqrt 2 * T / 2) = Real.sqrt 2 * T := by ring
  obtain ⟨h1, h2⟩ := half_angle_sin_cos_tan hc (h2u.symm ▸ hsin)
  rw [h2u] at h1 h2
  have hL : chordLength ρ / 2 = Real.sqrt (1 - ρ ^ 2) := by rw [chordLength_apply]; ring
  rw [harmonicChordB_apply, chordExit_sub_cos_chordEntry, smul_add, smul_smul, smul_smul]
  dsimp only [t]; congr 1
  · congr 1
    rw [show (Real.sin (Real.sqrt 2 * T))⁻¹ * ((1 - Real.cos (Real.sqrt 2 * T)) * ρ) =
      ρ * ((1 - Real.cos (Real.sqrt 2 * T)) / Real.sin (Real.sqrt 2 * T)) by ring, h1]
  · congr 1
    rw [show (Real.sin (Real.sqrt 2 * T))⁻¹ *
        (chordLength ρ / 2 * (1 + Real.cos (Real.sqrt 2 * T))) =
      chordLength ρ / 2 * ((1 + Real.cos (Real.sqrt 2 * T)) / Real.sin (Real.sqrt 2 * T)) by ring,
      hL, h2]
    exact (div_eq_mul_inv _ _).symm

/-- Initial speed squared $v^2 = 2\bigl(\rho^2 t^2 + (1 - \rho^2)/t^2\bigr)$ in terms of
$t = \tan(\sqrt{2} T / 2)$ (`Tomography.tex:732`). -/
theorem harmonicChord_speed_sq_eq {θ ρ T : ℝ} (hρ : |ρ| ≤ 1)
    (hc : Real.cos (Real.sqrt 2 * T / 2) ≠ 0) (hsin : Real.sin (Real.sqrt 2 * T) ≠ 0) :
    let t := Real.tan (Real.sqrt 2 * T / 2)
    let v_in := deriv (harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T)) 0
    ‖v_in‖ ^ 2 = 2 * (ρ ^ 2 * t ^ 2 + (1 - ρ ^ 2) / t ^ 2) := by
  intro t v_in
  have hv_eq : v_in = Real.sqrt 2 • harmonicChordB θ ρ T := by
    simp [v_in, deriv_harmonicChordOrbit]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqρ : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  rw [hv_eq, harmonicChordB_tan hc hsin, smul_add, smul_smul, smul_smul, norm_add_sq_real,
    inner_smul_left, inner_smul_right, inner_unitNormal_unitTangent, mul_zero, mul_zero,
    mul_zero, add_zero, norm_smul, norm_smul, norm_unitNormal, norm_unitTangent, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, mul_pow, div_pow,
    hsq2, hsqρ]
  dsimp only [t]; ring

/-- Quartic equation $2 \rho^2 t^4 - v^2 t^2 + 2(1 - \rho^2) = 0$ and discriminant factorization
$\Delta = v^4 - 4 s^2$ (`Tomography.tex:736–738`). -/
theorem harmonicChord_quartic_and_discriminant {ρ t v : ℝ} (hρ : |ρ| ≤ 1) (ht : t ≠ 0)
    (hv : v ^ 2 = 2 * (ρ ^ 2 * t ^ 2 + (1 - ρ ^ 2) / t ^ 2)) :
    2 * ρ ^ 2 * t ^ 4 - v ^ 2 * t ^ 2 + 2 * (1 - ρ ^ 2) = 0 ∧
      v ^ 4 - 16 * ρ ^ 2 * (1 - ρ ^ 2) = v ^ 4 - 4 * harmonicChordS ρ ^ 2 := by
  refine ⟨by have hm := congrArg (· * t ^ 2) hv; field_simp at hm; linarith, ?_⟩
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [harmonicChordS_apply, mul_pow, mul_pow, Real.sq_sqrt h1]; ring

/-- Physical squared half-angle tangent $t^2 = (v^2 - \sqrt{v^4 - 4 s^2}) / (4 \rho^2)$
(`Tomography.tex:740`). -/
noncomputable def harmonicChordTanSq (ρ v : ℝ) : ℝ :=
  (v ^ 2 - Real.sqrt (v ^ 4 - 4 * harmonicChordS ρ ^ 2)) / (4 * ρ ^ 2)

theorem harmonicChordTanSq_def : harmonicChordTanSq = fun ρ v : ℝ ↦
    (v ^ 2 - Real.sqrt (v ^ 4 - 4 * harmonicChordS ρ ^ 2)) / (4 * ρ ^ 2) := by rfl

@[simp, grind =] theorem harmonicChordTanSq_apply (ρ v : ℝ) : harmonicChordTanSq ρ v =
    (v ^ 2 - Real.sqrt (v ^ 4 - 4 * harmonicChordS ρ ^ 2)) / (4 * ρ ^ 2) := by rfl

/-- Physical half-angle tangent $t = \frac{v \sin(\beta/2)}{\sqrt{2}\rho}$ with
$\beta = \arcsin(2s/v^2)$ (`Tomography.tex:743, 751`). -/
noncomputable def harmonicChordTan (ρ v : ℝ) : ℝ :=
  v * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2) / (Real.sqrt 2 * ρ)

theorem harmonicChordTan_def : harmonicChordTan = fun ρ v : ℝ ↦
    v * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2) / (Real.sqrt 2 * ρ) := by rfl

@[simp, grind =] theorem harmonicChordTan_apply (ρ v : ℝ) : harmonicChordTan ρ v =
    v * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2) / (Real.sqrt 2 * ρ) := by rfl

/-- Transit time $T(\rho, v) = \sqrt{2}\arctan t$ (`Tomography.tex:730, 751`). -/
noncomputable def harmonicChordTime (ρ v : ℝ) : ℝ :=
  Real.sqrt 2 * Real.arctan (harmonicChordTan ρ v)

theorem harmonicChordTime_def :
    harmonicChordTime = fun ρ v : ℝ ↦ Real.sqrt 2 * Real.arctan (harmonicChordTan ρ v) := by rfl

@[simp, grind =] theorem harmonicChordTime_apply (ρ v : ℝ) :
    harmonicChordTime ρ v = Real.sqrt 2 * Real.arctan (harmonicChordTan ρ v) := by rfl

/-- Equivalence `harmonicChordTan ρ v ^ 2 = harmonicChordTanSq ρ v` on $0 < v$, $\rho \ne 0$,
and $2|s(\rho)| \le v^2$ (`Tomography.tex:740–751`). -/
theorem harmonicChordTan_sq_eq {ρ v : ℝ} (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    harmonicChordTan ρ v ^ 2 = harmonicChordTanSq ρ v := by
  set s := harmonicChordS ρ; set u := 2 * s / v ^ 2
  have hu1 : |u| ≤ 1 := by
    dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv)]
    exact div_le_one_of_le₀ hdisc (sq_nonneg v)
  have h1u : 0 ≤ 1 - u ^ 2 := by rw [← sq_abs u]; nlinarith [hu1, abs_nonneg u]
  have hsin_sq : Real.sin (Real.arcsin u / 2) ^ 2 = (1 - Real.cos (Real.arcsin u)) / 2 := by
    rw [← sq_abs, Real.abs_sin_half, Real.sq_sqrt (by linarith [Real.cos_le_one (Real.arcsin u)])]
  have hv2_sqrt : v ^ 2 * Real.sqrt (1 - u ^ 2) = Real.sqrt (v ^ 4 - 4 * s ^ 2) := by
    rw [← Real.sqrt_sq (sq_nonneg v), ← Real.sqrt_mul' ((v ^ 2) ^ 2) h1u]
    congr 1; dsimp [u]; field_simp [hv.ne']; ring
  set w := Real.sqrt (1 - u ^ 2)
  have halg : v ^ 2 * ((1 - w) / 2) / (2 * ρ ^ 2) = (v ^ 2 - v ^ 2 * w) / (4 * ρ ^ 2) := by
    field_simp [hρ0]; ring
  rw [harmonicChordTan_apply, harmonicChordTanSq_apply, div_pow, mul_pow, hsin_sq,
    Real.cos_arcsin, mul_pow, Real.sq_sqrt (by norm_num)]
  change v ^ 2 * ((1 - w) / 2) / (2 * ρ ^ 2) = (v ^ 2 - Real.sqrt (v ^ 4 - 4 * s ^ 2)) / (4 * ρ ^ 2)
  rw [halg, hv2_sqrt]

/-- The squared physical root solves $2\rho^2 t^4 - v^2 t^2 + 2(1 - \rho^2) = 0$
(`Tomography.tex:736–751`). -/
theorem harmonicChordTan_quartic {ρ v : ℝ} (hρ : |ρ| ≤ 1) (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    2 * ρ ^ 2 * harmonicChordTan ρ v ^ 4 - v ^ 2 * harmonicChordTan ρ v ^ 2 +
      2 * (1 - ρ ^ 2) = 0 := by
  set t := harmonicChordTan ρ v
  have hdisc_nn : 0 ≤ v ^ 4 - 4 * harmonicChordS ρ ^ 2 := by
    have h1 : (2 * |harmonicChordS ρ|) ^ 2 ≤ (v ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdisc 2
    rw [mul_pow, sq_abs] at h1; linarith
  have hD_sq : Real.sqrt (v ^ 4 - 4 * harmonicChordS ρ ^ 2) ^ 2 =
      v ^ 4 - 4 * harmonicChordS ρ ^ 2 := Real.sq_sqrt hdisc_nn
  have hs_sq : 4 * harmonicChordS ρ ^ 2 = 16 * ρ ^ 2 * (1 - ρ ^ 2) := by
    have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    rw [harmonicChordS_apply, mul_pow, mul_pow, Real.sq_sqrt h1]; ring
  have htot : Real.sqrt (v ^ 4 - 4 * harmonicChordS ρ ^ 2) ^ 2 =
      v ^ 4 - 16 * ρ ^ 2 * (1 - ρ ^ 2) := by linarith [hD_sq, hs_sq]
  rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, harmonicChordTan_sq_eq hρ0 hv hdisc,
    harmonicChordTanSq_apply]
  field_simp [hρ0]; linear_combination 2 * htot

/-- Positivity of `harmonicChordTan ρ v` for $0 < |\rho| < 1$, $v > 0$, and
$2|s(\rho)| \le v^2$. -/
theorem harmonicChordTan_pos {ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    0 < harmonicChordTan ρ v := by
  set u := 2 * harmonicChordS ρ / v ^ 2
  have hu1 : |u| ≤ 1 := by
    dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv)]
    exact div_le_one_of_le₀ hdisc (sq_nonneg v)
  have hβ := Real.arcsin_mem_Icc u
  have hc_pos : 0 < Real.cos (Real.arcsin u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
  have hsin_β : 2 * Real.sin (Real.arcsin u / 2) * Real.cos (Real.arcsin u / 2) = u := by
    rw [← Real.sin_two_mul, show 2 * (Real.arcsin u / 2) = Real.arcsin u by ring,
      Real.sin_arcsin (abs_le.mp hu1).1 (abs_le.mp hu1).2]
  have hsin_eq : Real.sin (Real.arcsin u / 2) = u / (2 * Real.cos (Real.arcsin u / 2)) :=
    eq_div_of_mul_eq (by positivity) (by linarith only [hsin_β])
  have htan_eq : harmonicChordTan ρ v =
      Real.sqrt 2 * Real.sqrt (1 - ρ ^ 2) / (v * Real.cos (Real.arcsin u / 2)) := by
    rw [harmonicChordTan_apply, show 2 * harmonicChordS ρ / v ^ 2 = u from rfl, hsin_eq]
    dsimp only [u]; rw [harmonicChordS_apply]
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hv.ne', hρ0, hc_pos.ne', hsq2]; rw [Real.sq_sqrt (by norm_num)]; ring
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_abs ρ, abs_nonneg ρ])
  rw [htan_eq]; positivity

/-- Positivity of `harmonicChordTime ρ v` for $0 < |\rho| < 1$, $v > 0$, and
$2|s(\rho)| \le v^2$. -/
theorem harmonicChordTime_pos {ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    0 < harmonicChordTime ρ v :=
  mul_pos (by positivity) (Real.arctan_pos.mpr (harmonicChordTan_pos hρ hρ0 hv hdisc))

private lemma sqrt2_mul_harmonicChordTime_div_two (ρ v : ℝ) :
    Real.sqrt 2 * harmonicChordTime ρ v / 2 = Real.arctan (harmonicChordTan ρ v) := by
  rw [harmonicChordTime_apply, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring

/-- Half-angle tangent identity $\tan(\sqrt{2}\,T / 2) = \mathrm{harmonicChordTan}\,\rho\,v$
(`Tomography.tex:730, 751`). -/
theorem harmonicChordTime_tan_eq (ρ v : ℝ) :
    Real.tan (Real.sqrt 2 * harmonicChordTime ρ v / 2) = harmonicChordTan ρ v := by
  rw [sqrt2_mul_harmonicChordTime_div_two, Real.tan_arctan]

/-- Nonvanishing of $\cos(\sqrt{2}\,T / 2)$ at $T = \mathrm{harmonicChordTime}\,\rho\,v$. -/
theorem harmonicChordTime_cos_half_ne_zero (ρ v : ℝ) :
    Real.cos (Real.sqrt 2 * harmonicChordTime ρ v / 2) ≠ 0 := by
  rw [sqrt2_mul_harmonicChordTime_div_two]; exact (Real.cos_arctan_pos _).ne'

/-- Nonvanishing of $\sin(\sqrt{2}\,T)$ at $T = \mathrm{harmonicChordTime}\,\rho\,v$ for
$0 < |\rho| < 1$, $v > 0$, and $2|s(\rho)| \le v^2$. -/
theorem harmonicChordTime_sin_ne_zero {ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    Real.sin (Real.sqrt 2 * harmonicChordTime ρ v) ≠ 0 := by
  have ht : 0 < harmonicChordTan ρ v := harmonicChordTan_pos hρ hρ0 hv hdisc
  rw [show Real.sqrt 2 * harmonicChordTime ρ v =
      2 * (Real.sqrt 2 * harmonicChordTime ρ v / 2) by ring,
    sqrt2_mul_harmonicChordTime_div_two, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  positivity

/-- Boundary conditions and initial speed $\|\dot{\mathbf{x}}(0)\| = v$ for `harmonicChordOrbit`
at $T = \mathrm{harmonicChordTime}\,\rho\,v$ (`Tomography.tex:716–751`). -/
theorem harmonicChordOrbit_harmonicChordTime {θ ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0)
    (hv : 0 < v) (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let T := harmonicChordTime ρ v
    let x := harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T)
    x 0 = chordEntry θ ρ ∧ x T = chordExit θ ρ ∧ ‖deriv x 0‖ = v := by
  intro T x
  have hc := harmonicChordTime_cos_half_ne_zero ρ v
  have hsin := harmonicChordTime_sin_ne_zero hρ hρ0 hv hdisc
  refine ⟨(harmonicChordOrbit_bdy hsin).1, (harmonicChordOrbit_bdy hsin).2, ?_⟩
  have ht_pos : 0 < harmonicChordTan ρ v := harmonicChordTan_pos hρ hρ0 hv hdisc
  have hq := harmonicChordTan_quartic hρ.le hρ0 hv hdisc
  have hsp : 2 * (ρ ^ 2 * harmonicChordTan ρ v ^ 2 +
      (1 - ρ ^ 2) / harmonicChordTan ρ v ^ 2) = v ^ 2 := by
    field_simp [ht_pos.ne'] at hq ⊢; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) hv.le).mp <| by
    dsimp [x, T]; rw [harmonicChord_speed_sq_eq hρ.le hc hsin, harmonicChordTime_tan_eq, hsp]

/-- Momentum change per unit mass $\Delta \mathbf{v} = \dot{\mathbf{x}}(T) - \dot{\mathbf{x}}(0) =
-2\sqrt{2}\,\rho \tan(\sqrt{2} T / 2)\,\mathbf{n}(\theta)$: the tangential component cancels
identically (`Tomography.tex:756–757`). -/
theorem harmonicChordOrbit_delta_v {θ ρ T : ℝ} (hc : Real.cos (Real.sqrt 2 * T / 2) ≠ 0)
    (hsin : Real.sin (Real.sqrt 2 * T) ≠ 0) :
    let x := harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T)
    deriv x T - deriv x 0 =
      (-2 * Real.sqrt 2 * ρ * Real.tan (Real.sqrt 2 * T / 2)) • unitNormal θ := by
  intro x; set u := Real.sqrt 2 * T / 2
  have h2u : Real.sqrt 2 * T = 2 * u := by dsimp [u]; ring
  have hsu : Real.sin u ≠ 0 := fun h0 ↦ hsin <| by rw [h2u, Real.sin_two_mul, h0]; ring
  have hx0 : deriv x 0 = Real.sqrt 2 • harmonicChordB θ ρ T := by
    simp [x, deriv_harmonicChordOrbit]
  have hxT : deriv x T = (-Real.sqrt 2 * Real.sin (Real.sqrt 2 * T)) • chordEntry θ ρ +
      (Real.sqrt 2 * Real.cos (Real.sqrt 2 * T)) • harmonicChordB θ ρ T :=
    deriv_harmonicChordOrbit _ _ T
  have hE : chordEntry θ ρ = ρ • unitNormal θ - Real.sqrt (1 - ρ ^ 2) • unitTangent θ := by
    rw [chordEntry_apply, chordLength_apply]; congr 2; ring
  have hsub : deriv x T - deriv x 0 =
      (-Real.sqrt 2 * Real.sin (2 * u) * ρ +
          Real.sqrt 2 * (Real.cos (2 * u) - 1) * (ρ * Real.tan u)) • unitNormal θ +
        (Real.sqrt 2 * Real.sin (2 * u) * Real.sqrt (1 - ρ ^ 2) +
          Real.sqrt 2 * (Real.cos (2 * u) - 1) * (Real.sqrt (1 - ρ ^ 2) / Real.tan u)) •
          unitTangent θ := by
    rw [hxT, hx0, harmonicChordB_tan hc hsin, hE, ← h2u]; module
  have hcn : -Real.sqrt 2 * Real.sin (2 * u) * ρ +
      Real.sqrt 2 * (Real.cos (2 * u) - 1) * (ρ * Real.tan u) =
      -2 * Real.sqrt 2 * ρ * Real.tan u := by
    rw [Real.sin_two_mul, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
    field_simp [hc]; rw [Real.cos_sq' u]; ring
  have hct : Real.sqrt 2 * Real.sin (2 * u) * Real.sqrt (1 - ρ ^ 2) +
      Real.sqrt 2 * (Real.cos (2 * u) - 1) * (Real.sqrt (1 - ρ ^ 2) / Real.tan u) = 0 := by
    rw [Real.sin_two_mul, Real.cos_two_mul', Real.tan_eq_sin_div_cos]
    field_simp [hc, hsu]; rw [Real.cos_sq' u]; ring
  rw [hsub, hcn, hct, zero_smul, add_zero]

/-- Exact finite-speed vector ray integral $\mathbf{J}_v(\theta, \rho, v) =
-2 v^2 \sin\bigl(\frac{1}{2}\arcsin\frac{2s(\rho)}{v^2}\bigr)\,\mathbf{n}(\theta)$
(`Tomography.tex:763`). -/
noncomputable def harmonicExactJv (θ ρ v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-2 * v ^ 2 * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2)) • unitNormal θ

theorem harmonicExactJv_def : harmonicExactJv = fun θ ρ v : ℝ ↦
    (-2 * v ^ 2 * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2)) •
      unitNormal θ := by rfl

@[simp, grind =] theorem harmonicExactJv_apply (θ ρ v : ℝ) : harmonicExactJv θ ρ v =
    (-2 * v ^ 2 * Real.sin (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2)) •
      unitNormal θ := by rfl

/-- Perturbative-parameter form $\mathbf{J}_v = -\frac{2}{\varepsilon}
\sin\bigl(\frac{1}{2}\arcsin(2\varepsilon s)\bigr)\,\mathbf{n}(\theta)$ with
$\varepsilon = 1/v^2$ (`Tomography.tex:764–766`). -/
theorem harmonicExactJv_eq_epsilon_form (θ ρ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    harmonicExactJv θ ρ v =
      (-(2 / (1 / v ^ 2)) *
        Real.sin (Real.arcsin (2 * (1 / v ^ 2) * harmonicChordS ρ) / 2)) • unitNormal θ := by
  rw [harmonicExactJv_apply]; congr 1
  rw [show 2 / (1 / v ^ 2) = 2 * v ^ 2 by field_simp,
    show 2 * (1 / v ^ 2) * harmonicChordS ρ = 2 * harmonicChordS ρ / v ^ 2 by field_simp, neg_mul]

/-- Exact finite-speed ray integral $\mathbf{J}_v = v (\mathbf{v}_{\mathrm{out}} -
\mathbf{v}_{\mathrm{in}})$ along the harmonic chord orbit at
$T = \mathrm{harmonicChordTime}\,\rho\,v$ (`Tomography.tex:761–763`), together with endpoint
and initial-speed conditions for $0 < |\rho| < 1$, $v > 0$, and $2|s(\rho)| \le v^2$. -/
theorem harmonicExactJv_eq_vectorRayIntegral {θ ρ v : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0)
    (hv : 0 < v) (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let T := harmonicChordTime ρ v
    let x := harmonicChordOrbit (chordEntry θ ρ) (harmonicChordB θ ρ T)
    x 0 = chordEntry θ ρ ∧ x T = chordExit θ ρ ∧ ‖deriv x 0‖ = v ∧
      vectorRayIntegral 1 v (deriv x 0) (deriv x T) = harmonicExactJv θ ρ v := by
  intro T x
  obtain ⟨hx0, hxT, hsp⟩ := harmonicChordOrbit_harmonicChordTime hρ hρ0 hv hdisc
  have hc := harmonicChordTime_cos_half_ne_zero ρ v
  have hsin := harmonicChordTime_sin_ne_zero hρ hρ0 hv hdisc
  refine ⟨hx0, hxT, hsp, ?_⟩
  rw [vectorRayIntegral_apply, one_mul, harmonicChordOrbit_delta_v hc hsin,
    harmonicChordTime_tan_eq, harmonicChordTan_apply, harmonicExactJv_apply, smul_smul]
  congr 1; have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  field_simp [hρ0, hsq2]

/-- Zero-impact ($\rho = 0$) limit: $\mathbf{J}_v(\theta, 0, v) = \mathbf{0}$ and straight-diameter
velocity $\mathbf{v}_{\mathrm{in}} = \mathbf{v}_{\mathrm{out}} = v\,\boldsymbol{\tau}(\theta)$
satisfies $\Delta\mathbf{v} = \mathbf{0}$ (`Tomography.tex:763`). -/
theorem harmonicExactJv_zero_impact (θ v : ℝ) :
    harmonicExactJv θ 0 v = 0 ∧
      let v_in : EuclideanSpace ℝ (Fin 2) := v • unitTangent θ
      let v_out : EuclideanSpace ℝ (Fin 2) := v_in
      v_out - v_in = 0 ∧ vectorRayIntegral 1 v v_in v_out = harmonicExactJv θ 0 v :=
  ⟨by simp [harmonicExactJv_apply], by simp⟩

/-- Realization of the zero-impact ($\rho = 0$) radial orbit via `harmonicChordOrbit` at
$T_0 = \sqrt{2}\arctan(\sqrt{2}/v)$, with $\dot{\mathbf{x}}(0) = \dot{\mathbf{x}}(T_0) =
v\,\boldsymbol{\tau}(\theta)$. -/
theorem harmonicChordOrbit_zero_impact (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    let T₀ := Real.sqrt 2 * Real.arctan (Real.sqrt 2 / v)
    let x := harmonicChordOrbit (chordEntry θ 0) (harmonicChordB θ 0 T₀)
    0 < T₀ ∧ x 0 = chordEntry θ 0 ∧ x T₀ = chordExit θ 0 ∧
      deriv x 0 = v • unitTangent θ ∧ deriv x T₀ = deriv x 0 ∧
      deriv x T₀ - deriv x 0 = 0 ∧
      vectorRayIntegral 1 v (deriv x 0) (deriv x T₀) = harmonicExactJv θ 0 v := by
  intro T₀ x
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hT0 : 0 < T₀ := mul_pos hsq2 (Real.arctan_pos.mpr (by positivity))
  have hhalf : Real.sqrt 2 * T₀ / 2 = Real.arctan (Real.sqrt 2 / v) := by
    dsimp [T₀]; rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]; ring
  have hc : Real.cos (Real.sqrt 2 * T₀ / 2) ≠ 0 := by
    rw [hhalf]; exact (Real.cos_arctan_pos _).ne'
  have hsin : Real.sin (Real.sqrt 2 * T₀) ≠ 0 := by
    rw [show Real.sqrt 2 * T₀ = 2 * (Real.sqrt 2 * T₀ / 2) by ring, hhalf,
      Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]; positivity
  have hbdy := harmonicChordOrbit_bdy (θ := θ) (ρ := 0) (T := T₀) hsin
  have hv_in : deriv x 0 = v • unitTangent θ := by
    have hB := harmonicChordB_tan (θ := θ) (ρ := 0) (T := T₀) hc hsin
    rw [show deriv x 0 = Real.sqrt 2 • harmonicChordB θ 0 T₀ by simp [x, deriv_harmonicChordOrbit],
      hB, hhalf, Real.tan_arctan, zero_mul, zero_smul, zero_add,
      show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, Real.sqrt_one, smul_smul,
      show Real.sqrt 2 * (1 / (Real.sqrt 2 / v)) = v by field_simp [hsq2.ne']]
  have hdv : deriv x T₀ - deriv x 0 = 0 := by rw [harmonicChordOrbit_delta_v hc hsin]; simp
  refine ⟨hT0, hbdy.1, hbdy.2, hv_in, sub_eq_zero.mp hdv, hdv, ?_⟩
  rw [vectorRayIntegral_apply, one_mul, hdv, smul_zero, (harmonicExactJv_zero_impact θ v).1]

private lemma harmonicExactJv_eq_div_cos {θ ρ v : ℝ} (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    harmonicExactJv θ ρ v =
      (-2 * harmonicChordS ρ / Real.cos (Real.arcsin (2 * harmonicChordS ρ / v ^ 2) / 2)) •
        unitNormal θ := by
  set s := harmonicChordS ρ; set u := 2 * s / v ^ 2
  have hu1 : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv)]
    exact div_le_one_of_le₀ hdisc (sq_nonneg v)
  have hβ := Real.arcsin_mem_Icc u
  have hc_pos : 0 < Real.cos (Real.arcsin u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
  have hsin_β : 2 * Real.sin (Real.arcsin u / 2) * Real.cos (Real.arcsin u / 2) = u := by
    rw [← Real.sin_two_mul, show 2 * (Real.arcsin u / 2) = Real.arcsin u by ring,
      Real.sin_arcsin (abs_le.mp hu1).1 (abs_le.mp hu1).2]
  have hsin_eq : Real.sin (Real.arcsin u / 2) = u / (2 * Real.cos (Real.arcsin u / 2)) :=
    eq_div_of_mul_eq (by positivity) (by linarith only [hsin_β])
  rw [harmonicExactJv_apply]; congr 1
  change -2 * v ^ 2 * Real.sin (Real.arcsin u / 2) = -2 * s / Real.cos (Real.arcsin u / 2)
  rw [hsin_eq]; dsimp only [u]; field_simp [hc_pos.ne', hv.ne']

/-- Infinite-speed limit $\lim_{v \to \infty} \mathbf{J}_v(\theta, \rho, v) =
\mathbf{J}_\infty(L)$ (`Tomography.tex:767`). -/
theorem harmonicExactJv_tendsto_atTop (θ ρ : ℝ) :
    Tendsto (fun v : ℝ ↦ harmonicExactJv θ ρ v) atTop
      (𝓝 (infVectorRayIntegral harmonicForce (chordEntry θ ρ) (unitTangent θ)
        (chordLength ρ))) := by
  rw [harmonic_infVectorRayIntegral]; set s := harmonicChordS ρ
  have hu_lim : Tendsto (fun v : ℝ ↦ 2 * s / v ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have harc : Tendsto (fun v : ℝ ↦ Real.arcsin (2 * s / v ^ 2) / 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = Real.arcsin 0 / 2 by simp]
    exact ((Real.continuous_arcsin.tendsto 0).comp hu_lim).div_const 2
  have hcos_lim : Tendsto (fun v : ℝ ↦ Real.cos (Real.arcsin (2 * s / v ^ 2) / 2))
      atTop (𝓝 1) := by
    rw [show (1 : ℝ) = Real.cos 0 by simp]; exact (Real.continuous_cos.tendsto 0).comp harc
  have hcoeff : Tendsto (fun v : ℝ ↦ -2 * s / Real.cos (Real.arcsin (2 * s / v ^ 2) / 2))
      atTop (𝓝 (-2 * s)) := by
    have h := (tendsto_const_nhds (x := -2 * s)).div hcos_lim one_ne_zero
    rwa [div_one] at h
  refine (hcoeff.smul_const (unitNormal θ)).congr' ?_
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (2 * |s|))] with v hv
  exact (harmonicExactJv_eq_div_cos hv.1 hv.2).symm

end HarmonicChordFiniteSpeed

section HarmonicSeriesAndCriticalVelocity

private lemma abs_inv_cos_half_arcsin_sub_bound {u : ℝ} (hu : |u| ≤ 1) :
    |1 / Real.cos (Real.arcsin u / 2) - (1 + u ^ 2 / 8)| ≤ (7 / 16 : ℝ) * u ^ 4 := by
  have hβ := Real.arcsin_mem_Icc u
  set c := Real.cos (Real.arcsin u / 2); set r := Real.sqrt (1 - u ^ 2); set h := 1 - r
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
  have hinv_ge : 1 ≤ 1 / c := (one_le_div hc_pos).mpr (Real.cos_le_one _)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg u])
  have hr_sq : r ^ 2 = 1 - u ^ 2 :=
    Real.sq_sqrt (by rw [← sq_abs u]; nlinarith only [hu, abs_nonneg u])
  have hh_nn : 0 ≤ h := by linarith
  have hh_le : h ≤ 1 := by linarith
  have hh_le_u2 : h ≤ u ^ 2 := by
    have hmul : h * (1 + r) = u ^ 2 := by dsimp [h]; linarith only [hr_sq]
    exact hmul ▸ le_mul_of_one_le_right hh_nn (by linarith)
  have hc_sq : c ^ 2 = (1 + r) / 2 := by
    dsimp only [c]
    rw [Real.cos_half (by linarith [hβ.1, Real.pi_pos]) (by linarith [hβ.2, Real.pi_pos]),
      Real.cos_arcsin, Real.sq_sqrt (by positivity)]
  have hdiff_sq : (1 / c) ^ 2 - (1 + u ^ 2 / 8) ^ 2 =
      h ^ 2 * (56 - 4 * h - 6 * h ^ 2 + h ^ 3) / (64 * (1 + r)) := by
    rw [div_pow, one_pow, hc_sq, div_div_eq_mul_div, one_mul,
      show u ^ 2 = 2 * h - h ^ 2 by dsimp [h]; linarith only [hr_sq],
      show r = 1 - h by dsimp [h]; ring]
    field_simp [show (1 : ℝ) + (1 - h) ≠ 0 by linarith only [hh_le]]; ring
  have hh2_le1 : h ^ 2 ≤ 1 := by nlinarith only [hh_nn, hh_le]
  have hh3_le_h : h ^ 3 ≤ h := by nlinarith only [hh_nn, hh2_le1]
  have hpoly_nn : 0 ≤ 56 - 4 * h - 6 * h ^ 2 + h ^ 3 := by
    linarith only [hh_le, hh2_le1, pow_nonneg hh_nn 3]
  have hpoly_le : 56 - 4 * h - 6 * h ^ 2 + h ^ 3 ≤ 56 := by
    linarith only [hh_nn, sq_nonneg h, hh3_le_h]
  have hh2_le : h ^ 2 ≤ u ^ 4 := by
    simpa only [show (u ^ 2) ^ 2 = u ^ 4 by ring] using pow_le_pow_left₀ hh_nn hh_le_u2 2
  have hsq_nn : 0 ≤ (1 / c) ^ 2 - (1 + u ^ 2 / 8) ^ 2 := by rw [hdiff_sq]; positivity
  have hsq_le : (1 / c) ^ 2 - (1 + u ^ 2 / 8) ^ 2 ≤ (7 / 8 : ℝ) * u ^ 4 := by
    rw [hdiff_sq]
    have hnum := mul_le_mul hh2_le hpoly_le hpoly_nn (by positivity)
    have h1 := div_le_div_of_nonneg_right hnum (by linarith only [hr_nn] : 0 ≤ 64 * (1 + r))
    have h2 := div_le_div_of_nonneg_left (mul_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4)
      (by norm_num : (0 : ℝ) ≤ 56)) (by norm_num : (0 : ℝ) < 64)
      (by linarith only [hr_nn] : (64 : ℝ) ≤ 64 * (1 + r))
    exact h1.trans (h2.trans_eq (by ring))
  have hsum_ge : 2 ≤ 1 / c + (1 + u ^ 2 / 8) := by linarith only [hinv_ge, sq_nonneg u]
  have hfact : (1 / c) ^ 2 - (1 + u ^ 2 / 8) ^ 2 =
      (1 / c - (1 + u ^ 2 / 8)) * (1 / c + (1 + u ^ 2 / 8)) := by ring
  have hdiff_nn : 0 ≤ 1 / c - (1 + u ^ 2 / 8) :=
    nonneg_of_mul_nonneg_left (hfact ▸ hsq_nn) (by linarith only [hsum_ge])
  have hm := mul_le_mul_of_nonneg_left hsum_ge hdiff_nn
  rw [abs_of_nonneg hdiff_nn]; linarith only [hm, hfact, hsq_le]

/-- Sharp $O(v^{-8})$ series bound on the full convergence disk $2|s(\rho)| \le v^2$
(`Tomography.tex:773, 777`). -/
theorem harmonicExactJv_series_bound_of_disc (θ : ℝ) {ρ v : ℝ} (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let Jinf := (-2 * harmonicChordS ρ) • unitNormal θ
    let Jinf3 := (-8 * harmonicChordS ρ ^ 3) • unitNormal θ
    ‖harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)‖ ≤
      14 * |harmonicChordS ρ| ^ 5 / v ^ 8 := by
  intro Jinf Jinf3
  set s := harmonicChordS ρ; set u := 2 * s / v ^ 2
  have hu1 : |u| ≤ 1 := by
    dsimp [u]; rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv)]
    exact div_le_one_of_le₀ hdisc (sq_nonneg v)
  have hβ := Real.arcsin_mem_Icc u
  have hc_pos : 0 < Real.cos (Real.arcsin u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2, Real.pi_pos]⟩
  have hdiff_eq : harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3) =
      (-2 * s * (1 / Real.cos (Real.arcsin u / 2) - (1 + u ^ 2 / 8))) • unitNormal θ := by
    rw [harmonicExactJv_eq_div_cos hv hdisc]; dsimp only [Jinf, Jinf3]
    rw [smul_smul, ← add_smul, ← sub_smul]; congr 1; dsimp [s, u]
    field_simp [hv.ne', hc_pos.ne']; ring
  rw [hdiff_eq, norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_neg, abs_of_pos two_pos]
  have hu4 : u ^ 4 = 16 * |s| ^ 4 / v ^ 8 := by
    have hs4 : s ^ 4 = |s| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    dsimp [u]; rw [div_pow, mul_pow, hs4]; ring
  calc 2 * |s| * |1 / Real.cos (Real.arcsin u / 2) - (1 + u ^ 2 / 8)|
      ≤ 2 * |s| * ((7 / 16 : ℝ) * u ^ 4) := by gcongr; exact abs_inv_cos_half_arcsin_sub_bound hu1
    _ = 14 * |s| ^ 5 / v ^ 8 := by rw [hu4]; ring

/-- Uniform $O(v^{-8})$ series expansion $\mathbf{J}_v = \mathbf{J}_\infty +
\frac{1}{8 v^4}\mathbf{J}_\infty^3 + O(v^{-8})$ for all $v \ge \sqrt{2}$
(`Tomography.tex:773, 777`). -/
theorem harmonicExactJv_series_bound (θ ρ : ℝ) {v : ℝ} (hv : Real.sqrt 2 ≤ v) :
    let Jinf := (-2 * harmonicChordS ρ) • unitNormal θ
    let Jinf3 := (-8 * harmonicChordS ρ ^ 3) • unitNormal θ
    ‖harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)‖ ≤ 14 / v ^ 8 := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < Real.sqrt 2).trans_le hv
  have hv2 : 2 ≤ v ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith only [hv, this, Real.sqrt_nonneg 2]
  have hs5 : |harmonicChordS ρ| ^ 5 ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (abs_harmonicChordS_le_one ρ)
  exact (harmonicExactJv_series_bound_of_disc θ hv0
    (by linarith only [hv2, abs_harmonicChordS_le_one ρ])).trans
    (div_le_div_of_nonneg_right (by linarith only [hs5]) (pow_nonneg hv0.le 8))

/-- Vanishing of the $O(v^{-2})$ term:
$\lim_{v \to \infty} v^2 (\mathbf{J}_v - \mathbf{J}_\infty) = \mathbf{0}$
(`Tomography.tex:771`). -/
theorem harmonicExactJv_order_two_tendsto (θ ρ : ℝ) :
    Tendsto (fun v : ℝ ↦
        v ^ 2 • (harmonicExactJv θ ρ v - (-2 * harmonicChordS ρ) • unitNormal θ))
      atTop (𝓝 0) := by
  set Jinf := (-2 * harmonicChordS ρ) • unitNormal θ
  set Jinf3 := (-8 * harmonicChordS ρ ^ 3) • unitNormal θ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun v : ℝ ↦ 14 / v ^ 6 + ‖Jinf3‖ / (8 * v ^ 2)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (14 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 6 ≠ 0))).add
      ((tendsto_const_nhds (x := ‖Jinf3‖)).div_atTop
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 8)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (Real.sqrt 2)] with v hv
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < Real.sqrt 2).trans_le hv
  have hsp : v ^ 2 • (harmonicExactJv θ ρ v - Jinf) =
      v ^ 2 • (harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)) +
        (1 / (8 * v ^ 2)) • Jinf3 := by
    simp only [smul_sub, smul_add, smul_smul,
      show v ^ 2 * (1 / (8 * v ^ 4)) = 1 / (8 * v ^ 2) by field_simp [hv0.ne']]; module
  rw [hsp]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg v), Real.norm_of_nonneg (by positivity)]
  calc v ^ 2 * ‖harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)‖ +
        1 / (8 * v ^ 2) * ‖Jinf3‖
      ≤ v ^ 2 * (14 / v ^ 8) + 1 / (8 * v ^ 2) * ‖Jinf3‖ := by
        gcongr; exact harmonicExactJv_series_bound θ ρ hv
    _ = 14 / v ^ 6 + ‖Jinf3‖ / (8 * v ^ 2) := by field_simp [hv0.ne']

/-- Exact $v^{-4}$ coefficient:
$\lim_{v \to \infty} v^4 (\mathbf{J}_v - \mathbf{J}_\infty) = \frac{1}{8}\mathbf{J}_\infty^3$
(`Tomography.tex:771–773`). -/
theorem harmonicExactJv_order_four_tendsto (θ ρ : ℝ) :
    Tendsto (fun v : ℝ ↦
        v ^ 4 • (harmonicExactJv θ ρ v - (-2 * harmonicChordS ρ) • unitNormal θ))
      atTop (𝓝 ((1 / 8 : ℝ) • ((-8 * harmonicChordS ρ ^ 3) • unitNormal θ))) := by
  set Jinf := (-2 * harmonicChordS ρ) • unitNormal θ
  set Jinf3 := (-8 * harmonicChordS ρ ^ 3) • unitNormal θ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (14 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0)))
  filter_upwards [eventually_ge_atTop (Real.sqrt 2)] with v hv
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < Real.sqrt 2).trans_le hv
  have hsp : v ^ 4 • (harmonicExactJv θ ρ v - Jinf) - (1 / 8 : ℝ) • Jinf3 =
      v ^ 4 • (harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)) := by
    simp only [smul_sub, smul_add, smul_smul,
      show v ^ 4 * (1 / (8 * v ^ 4)) = 1 / 8 by field_simp [hv0.ne']]; module
  rw [hsp, norm_smul, Real.norm_of_nonneg (pow_nonneg hv0.le 4)]
  calc v ^ 4 * ‖harmonicExactJv θ ρ v - (Jinf + (1 / (8 * v ^ 4)) • Jinf3)‖
      ≤ v ^ 4 * (14 / v ^ 8) := by gcongr; exact harmonicExactJv_series_bound θ ρ hv
    _ = 14 / v ^ 4 := by field_simp [hv0.ne']

/-- Convergence criterion $2|s(\rho)|/v^2 \le 1 \iff \sqrt{2|s(\rho)|} \le v$ ($v > 0$,
`Tomography.tex:777`). -/
theorem harmonic_series_discriminant_iff {ρ v : ℝ} (hv : 0 < v) :
    2 * |harmonicChordS ρ| / v ^ 2 ≤ 1 ↔ Real.sqrt (2 * |harmonicChordS ρ|) ≤ v := by
  rw [div_le_one (sq_pos_of_pos hv), Real.sqrt_le_left hv.le]

/-- Global bound $\sqrt{2|s(\rho)|} \le \sqrt{2}$ across all chords (`Tomography.tex:777`). -/
theorem harmonic_criticalVelocity_bound (ρ : ℝ) :
    Real.sqrt (2 * |harmonicChordS ρ|) ≤ Real.sqrt 2 :=
  Real.sqrt_le_sqrt (by linarith only [abs_harmonicChordS_le_one ρ])

/-- Critical velocity $v_c = \sqrt{2}$ attained at $\rho = 1/\sqrt{2}$
(`Tomography.tex:777`). -/
theorem harmonic_criticalVelocity_peak :
    Real.sqrt (2 * |harmonicChordS (1 / Real.sqrt 2)|) = Real.sqrt 2 := by
  rw [harmonicChordS_peak, abs_one, mul_one]

/-- Uniform convergence bound $2|s(\rho)|/v^2 < 1$ above $v_c = \sqrt{2}$
(`Tomography.tex:777`). -/
theorem harmonic_series_uniform_discriminant {v : ℝ} (hv : Real.sqrt 2 < v) (ρ : ℝ) :
    2 * |harmonicChordS ρ| / v ^ 2 < 1 := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < Real.sqrt 2).trans hv
  have hv2 : 2 < v ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith only [hv, this, Real.sqrt_nonneg 2]
  rw [div_lt_one (sq_pos_of_pos hv0)]; linarith only [hv2, abs_harmonicChordS_le_one ρ]

private lemma sin_half_arcsin_eq {x : ℝ} (hx : |x| ≤ 1) :
    Real.sin (Real.arcsin x / 2) = (Real.sqrt (1 + x) - Real.sqrt (1 - x)) / 2 := by
  set β := Real.arcsin x
  have hβ := Real.arcsin_mem_Icc x
  have hsinβ : Real.sin β = x := Real.sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2
  have hsin2 : 2 * Real.sin (β / 2) * Real.cos (β / 2) = x := by
    rw [← Real.sin_two_mul, show 2 * (β / 2) = β by ring, hsinβ]
  have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); linarith
  have hp : Real.cos (β / 2) + Real.sin (β / 2) =
      Real.sqrt 2 * Real.cos (Real.pi / 4 - β / 2) := by
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    calc Real.cos (β / 2) + Real.sin (β / 2)
        = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * Real.cos (β / 2) +
            (Real.sqrt 2 * (Real.sqrt 2 / 2)) * Real.sin (β / 2) := by
            rw [hsq2, one_mul, one_mul]
      _ = Real.sqrt 2 * (Real.sqrt 2 / 2 * Real.cos (β / 2) +
            Real.sqrt 2 / 2 * Real.sin (β / 2)) := by ring
  have hm : Real.cos (β / 2) - Real.sin (β / 2) =
      Real.sqrt 2 * Real.cos (Real.pi / 4 + β / 2) := by
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
    calc Real.cos (β / 2) - Real.sin (β / 2)
        = (Real.sqrt 2 * (Real.sqrt 2 / 2)) * Real.cos (β / 2) -
            (Real.sqrt 2 * (Real.sqrt 2 / 2)) * Real.sin (β / 2) := by
            rw [hsq2, one_mul, one_mul]
      _ = Real.sqrt 2 * (Real.sqrt 2 / 2 * Real.cos (β / 2) -
            Real.sqrt 2 / 2 * Real.sin (β / 2)) := by ring
  have hp_nn : 0 ≤ Real.cos (β / 2) + Real.sin (β / 2) := by
    rw [hp]
    refine mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      linarith [hβ.1, hβ.2, Real.pi_pos]
  have hm_nn : 0 ≤ Real.cos (β / 2) - Real.sin (β / 2) := by
    rw [hm]
    refine mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      linarith [hβ.1, hβ.2, Real.pi_pos]
  have h1 : (Real.cos (β / 2) + Real.sin (β / 2)) ^ 2 = 1 + x := by
    linear_combination Real.sin_sq_add_cos_sq (β / 2) + hsin2
  have h2 : (Real.cos (β / 2) - Real.sin (β / 2)) ^ 2 = 1 - x := by
    linear_combination Real.sin_sq_add_cos_sq (β / 2) - hsin2
  rw [← h1, ← h2, Real.sqrt_sq hp_nn, Real.sqrt_sq hm_nn]; ring

open scoped Nat

private noncomputable def halfArcsinSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ
    (fun k : ℕ ↦ if Odd k then Ring.choose (1 / 2 : ℝ) k else 0)

private lemma hasFPowerSeriesOnBall_halfArcsin :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ Real.sin (Real.arcsin x / 2)) halfArcsinSeries 0 1 := by
  have hp1 : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ))
      (binomialSeries ℝ (1 / 2 : ℝ)) 0 1 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
  have hp1' : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x) ^ (1 / 2 : ℝ))
      (binomialSeries ℝ (1 / 2 : ℝ)) ((-1 : ℝ →L[ℝ] ℝ) 0) 1 := by simpa using hp1
  have hp2_raw := hp1'.compContinuousLinearMap (u := (-1 : ℝ →L[ℝ] ℝ)) (x := (0 : ℝ))
  have hnorm : 1 / ‖(-1 : ℝ →L[ℝ] ℝ)‖ₑ = 1 := by simp
  rw [hnorm] at hp2_raw
  have hser : (1 / 2 : ℝ) • (binomialSeries ℝ (1 / 2 : ℝ) -
      (binomialSeries ℝ (1 / 2 : ℝ)).compContinuousLinearMap (-1 : ℝ →L[ℝ] ℝ)) =
      halfArcsinSeries := by
    rw [binomialSeries,
      show (-1 : ℝ →L[ℝ] ℝ) = -ContinuousLinearMap.id ℝ ℝ by rfl,
      FormalMultilinearSeries.ofScalars_comp_neg_id,
      ← FormalMultilinearSeries.ofScalars_sub,
      ← FormalMultilinearSeries.ofScalars_smul,
      halfArcsinSeries, FormalMultilinearSeries.ofScalars_series_eq_iff]
    ext k
    rcases Nat.even_or_odd k with hk | hk
    · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
      simp [hk.neg_one_pow, hno]
    · simp [hk.neg_one_pow, hk]; ring
  have hcomb := (hp1.sub hp2_raw).const_smul (c := (1 / 2 : ℝ))
  rw [hser] at hcomb
  refine hcomb.congr fun x hx ↦ ?_
  have hx_lt : |x| < 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hx
    exact hx
  have hneg : (-1 : ℝ →L[ℝ] ℝ) x = -x := rfl
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, hneg, smul_eq_mul]
  rw [sin_half_arcsin_eq hx_lt.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← sub_eq_add_neg]
  ring

/-- Maclaurin coefficients of $\sin(\frac{1}{2}\arcsin x)$ at $x = 0$
(`Tomography.tex:771–777`). -/
theorem iteratedDeriv_halfArcsin_eq (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ Real.sin (Real.arcsin x / 2)) 0 / (k ! : ℝ) =
      if Odd k then Ring.choose (1 / 2 : ℝ) k else 0 := by
  have hana : AnalyticAt ℝ (fun x : ℝ ↦ Real.sin (Real.arcsin x / 2)) 0 :=
    ⟨halfArcsinSeries, hasFPowerSeriesOnBall_halfArcsin.hasFPowerSeriesAt⟩
  have heq := hana.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hasFPowerSeriesOnBall_halfArcsin.hasFPowerSeriesAt
  rw [halfArcsinSeries, FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  exact congrFun heq k

private lemma choose_half_succ (n : ℕ) :
    Ring.choose (1 / 2 : ℝ) (n + 1) =
      ((1 / 2 : ℝ) - (n : ℝ)) / (n + 1 : ℝ) * Ring.choose (1 / 2 : ℝ) n := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
    _root_.descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn, hn1]

private lemma abs_choose_half_inv_sq_bound :
    ∀ n : ℕ, 1 ≤ n →
      ((2 * (n : ℝ) - 1) * |Ring.choose (1 / 2 : ℝ) n|) ^ 2 * (2 * (n : ℝ) + 1) ≤ 1
  | 0, h => absurd h (by omega)
  | 1, _ => by
    norm_num [Ring.choose_one_right]
  | n + 2, _ => by
    have ih := abs_choose_half_inv_sq_bound (n + 1) (by omega)
    set m : ℕ := n + 1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hrec : Ring.choose (1 / 2 : ℝ) (m + 1) =
        -((2 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) * Ring.choose (1 / 2 : ℝ) m := by
      rw [choose_half_succ]
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    have hnum_nn : 0 ≤ (2 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
      have : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
      positivity
    have habs : |Ring.choose (1 / 2 : ℝ) (m + 1)| =
        (2 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * |Ring.choose (1 / 2 : ℝ) m| := by
      rw [hrec, abs_mul, abs_neg, abs_of_nonneg hnum_nn]
    have hm2 : ((n + 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast [m]; ring
    rw [hm2, habs]
    have hmul :
        ((2 * ((m : ℝ) + 1) - 1) *
            ((2 * (m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) * |Ring.choose (1 / 2 : ℝ) m|)) ^ 2 *
          (2 * ((m : ℝ) + 1) + 1) =
        (((2 * (m : ℝ) - 1) * |Ring.choose (1 / 2 : ℝ) m|) ^ 2 * (2 * (m : ℝ) + 1)) *
          ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) ^ 2) := by
      have hden : 2 * ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hmul]
    have hfac_le : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only
    have hfac_nn : 0 ≤ (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) ^ 2 := by
      positivity
    calc _ ≤ 1 * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_right ih hfac_nn
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hfac_le zero_le_one
      _ = 1 := mul_one 1

private lemma abs_choose_half_le {n : ℕ} (hn : 1 ≤ n) :
    |Ring.choose (1 / 2 : ℝ) n| ≤ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2 : (n : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  have hcub : (n : ℝ) ^ 3 ≤ (2 * (n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 1) := by
    have hsq : (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) - 1) ^ 2 := pow_le_pow_left₀ hn_pos.le h1 2
    nlinarith [sq_nonneg (n : ℝ), hn_pos]
  have hbound := abs_choose_half_inv_sq_bound n hn
  have hpow : (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) ^ 3 := by
    rw [inv_pow, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hsq : |Ring.choose (1 / 2 : ℝ) n| ^ 2 ≤ (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) ^ 2 := by
    rw [hpow, le_div_iff₀ (by positivity)]
    have hle : |Ring.choose (1 / 2 : ℝ) n| ^ 2 * (n : ℝ) ^ 3 ≤
        ((2 * (n : ℝ) - 1) * |Ring.choose (1 / 2 : ℝ) n|) ^ 2 * (2 * (n : ℝ) + 1) := by
      rw [mul_pow]
      nlinarith [hcub, sq_nonneg |Ring.choose (1 / 2 : ℝ) n|]
    exact hle.trans hbound
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

private lemma halfArcsin_coeff_abs_le (k : ℕ) :
    |(if Odd k then Ring.choose (1 / 2 : ℝ) k else 0)| ≤
      if k = 0 then (0 : ℝ) else ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    split_ifs with hodd
    · exact abs_choose_half_le hk1
    · rw [abs_zero]; positivity

private lemma summable_halfArcsin_bound :
    Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
  Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
    (fun k ↦ by split_ifs <;> first | positivity | exact le_rfl)
    (Real.summable_nat_rpow_inv.mpr (by norm_num))

private lemma hasSum_halfArcsin_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦ (if Odd k then Ring.choose (1 / 2 : ℝ) k else 0) * x ^ k)
      (Real.sin (Real.arcsin x / 2)) ∧
    Summable (fun k : ℕ ↦ ‖(if Odd k then Ring.choose (1 / 2 : ℝ) k else 0) * x ^ k‖) := by
  set c : ℕ → ℝ := fun k ↦ if Odd k then Ring.choose (1 / 2 : ℝ) k else 0
  set bound : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hbound : ∀ {y : ℝ}, |y| ≤ 1 → ∀ k : ℕ, ‖c k * y ^ k‖ ≤ bound k := by
    intro y hy k
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c k| * |y| ^ k ≤ |c k| * 1 ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy k) (abs_nonneg _)
      _ = |c k| := by rw [one_pow, mul_one]
      _ ≤ bound k := halfArcsin_coeff_abs_le k
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖c k * x ^ k‖) :=
    summable_halfArcsin_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound hx)
  have hsum_val : Summable (fun k : ℕ ↦ c k * x ^ k) := hnorm_sum.of_norm
  let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := fun n ↦ by
    dsimp [t]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have ht_lt : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have ht_lim : Tendsto t atTop (𝓝 1) := by
    simpa [t] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htsum_eq : ∀ n : ℕ,
      (∑' k : ℕ, c k * (t n * x) ^ k) = Real.sin (Real.arcsin (t n * x) / 2) := by
    intro n
    have hy_lt : |t n * x| < 1 := by
      rw [abs_mul, abs_of_nonneg (ht_nonneg n)]
      exact (mul_le_mul_of_nonneg_left hx (ht_nonneg n)).trans_lt (by simpa using ht_lt n)
    have heball : t n * x ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact hy_lt
    have hs := hasFPowerSeriesOnBall_halfArcsin.hasSum heball
    simp only [zero_add, halfArcsinSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul] at hs
    exact hs.tsum_eq
  have ht_lim_tsum : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, c k * (t n * x) ^ k) atTop
      (𝓝 (∑' k : ℕ, c k * x ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence summable_halfArcsin_bound ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ ↦ t n * x) atTop (𝓝 (1 * x)) :=
        ht_lim.mul tendsto_const_nhds
      rw [one_mul] at h1
      exact tendsto_const_nhds.mul (h1.pow k)
    · refine Eventually.of_forall fun n k ↦ hbound ?_ k
      rw [abs_mul, abs_of_nonneg (ht_nonneg n)]
      exact (mul_le_mul_of_nonneg_left hx (ht_nonneg n)).trans (by linarith [ht_lt n])
  have ht_lim_sin : Tendsto (fun n : ℕ ↦ Real.sin (Real.arcsin (t n * x) / 2)) atTop
      (𝓝 (Real.sin (Real.arcsin x / 2))) := by
    have h1 : Tendsto (fun n : ℕ ↦ t n * x) atTop (𝓝 (1 * x)) := ht_lim.mul tendsto_const_nhds
    rw [one_mul] at h1
    exact ((Real.continuous_sin.tendsto _).comp
      (((Real.continuous_arcsin.tendsto _).comp h1).div_const 2))
  have heq : ∑' k : ℕ, c k * x ^ k = Real.sin (Real.arcsin x / 2) :=
    tendsto_nhds_unique (ht_lim_tsum.congr (fun n ↦ htsum_eq n)) ht_lim_sin
  exact ⟨heq ▸ hsum_val.hasSum, hnorm_sum⟩

/-- Absolute convergence of the Maclaurin series of $\sin(\frac{1}{2}\arcsin(2s/v^2))$ and the
vector ray-integral series for $\mathbf{J}_v$ on the full convergence disk $2|s(\rho)| \le v^2$
(`Tomography.tex:777`). -/
theorem harmonic_series_converges_of_disc (θ : ℝ) {ρ v : ℝ} (hv : 0 < v)
    (hdisc : 2 * |harmonicChordS ρ| ≤ v ^ 2) :
    let x := 2 * harmonicChordS ρ / v ^ 2
    HasSum (fun k : ℕ ↦
        (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k)
      (Real.sin (Real.arcsin x / 2)) ∧
    HasSum (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1))
      (Real.sin (Real.arcsin x / 2)) ∧
    HasSum (fun k : ℕ ↦
        (-2 * v ^ 2 *
          (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
            x ^ k) • unitNormal θ)
      (harmonicExactJv θ ρ v) ∧
    HasSum (fun m : ℕ ↦
        (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1)) • unitNormal θ)
      (harmonicExactJv θ ρ v) ∧
    Summable (fun k : ℕ ↦
      ‖(iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k‖) := by
  intro x
  have hx1 : |x| ≤ 1 := by
    dsimp [x]
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv)]
    exact div_le_one_of_le₀ hdisc (sq_nonneg v)
  obtain ⟨hsum_c, hnorm_c⟩ := hasSum_halfArcsin_of_abs_le_one hx1
  have hsum_k : HasSum (fun k : ℕ ↦
      (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k)
      (Real.sin (Real.arcsin x / 2)) := by
    refine hsum_c.congr_fun fun k ↦ ?_
    rw [iteratedDeriv_halfArcsin_eq]
  have hsum_m : HasSum (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1))
      (Real.sin (Real.arcsin x / 2)) := by
    let g : ℕ → ℕ := fun m ↦ 2 * m + 1
    have hg : Function.Injective g := fun m₁ m₂ h ↦ by dsimp [g] at h; omega
    have h0 : ∀ k ∉ Set.range g,
        (if Odd k then Ring.choose (1 / 2 : ℝ) k else 0) * x ^ k = 0 := by
      intro k hk
      have hne : ¬ Odd k := by
        rintro ⟨m, rfl⟩
        exact hk ⟨m, rfl⟩
      simp [hne]
    have hcomp := (hg.hasSum_iff h0).mpr hsum_c
    refine hcomp.congr_fun fun m ↦ ?_
    dsimp [Function.comp_def, g]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h]
  have hvec_k : HasSum (fun k : ℕ ↦
      (-2 * v ^ 2 *
        (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
          x ^ k) • unitNormal θ)
      (harmonicExactJv θ ρ v) := by
    rw [harmonicExactJv_apply]
    refine ((hsum_k.mul_left (-2 * v ^ 2)).smul_const (unitNormal θ)).congr_fun fun k ↦ ?_
    congr 1; ring
  have hvec_m : HasSum (fun m : ℕ ↦
      (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1)) • unitNormal θ)
      (harmonicExactJv θ ρ v) := by
    rw [harmonicExactJv_apply]
    refine ((hsum_m.mul_left (-2 * v ^ 2)).smul_const (unitNormal θ)).congr_fun fun m ↦ ?_
    congr 1; ring
  have hnorm_k : Summable (fun k : ℕ ↦
      ‖(iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k‖) := by
    refine hnorm_c.congr fun k ↦ ?_
    rw [iteratedDeriv_halfArcsin_eq]
  exact ⟨hsum_k, hsum_m, hvec_k, hvec_m, hnorm_k⟩

/-- Uniform convergence of the Maclaurin series and $\mathbf{J}_v$ expansion across all
chords $(\theta, \rho)$ for $v > v_c = \sqrt{2}$ (`Tomography.tex:777`). -/
theorem harmonic_series_converges_above_critical {v : ℝ} (hv : Real.sqrt 2 < v) :
    (∀ θ ρ : ℝ,
      let x := 2 * harmonicChordS ρ / v ^ 2
      HasSum (fun k : ℕ ↦
          (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k)
        (Real.sin (Real.arcsin x / 2)) ∧
      HasSum (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1))
        (Real.sin (Real.arcsin x / 2)) ∧
      HasSum (fun m : ℕ ↦
          (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1)) • unitNormal θ)
        (harmonicExactJv θ ρ v) ∧
      Summable (fun k : ℕ ↦
        ‖(iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) * x ^ k‖)) ∧
    TendstoUniformly
      (fun N : ℕ ↦ fun p : ℝ × ℝ ↦
        ∑ k ∈ Finset.range N,
          (-2 * v ^ 2 *
            (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
              (2 * harmonicChordS p.2 / v ^ 2) ^ k) • unitNormal p.1)
      (fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v) atTop ∧
    TendstoUniformly
      (fun N : ℕ ↦ fun p : ℝ × ℝ ↦
        ∑ m ∈ Finset.range N,
          (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
            (2 * harmonicChordS p.2 / v ^ 2) ^ (2 * m + 1)) • unitNormal p.1)
      (fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v) atTop := by
  have hv0 : 0 < v := (by positivity : (0 : ℝ) < Real.sqrt 2).trans hv
  have hdisc : ∀ ρ : ℝ, 2 * |harmonicChordS ρ| ≤ v ^ 2 := fun ρ ↦ by
    have hlt := harmonic_series_uniform_discriminant hv ρ
    rw [div_lt_one (sq_pos_of_pos hv0)] at hlt
    exact hlt.le
  set bound : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hbound_vec : Summable (fun k : ℕ ↦ (2 * v ^ 2) * bound k) :=
    summable_halfArcsin_bound.mul_left (2 * v ^ 2)
  have hbound_odd : Summable (fun m : ℕ ↦ (2 * v ^ 2) * bound (2 * m + 1)) :=
    hbound_vec.comp_injective fun m₁ m₂ h ↦ by omega
  have hx_le : ∀ ρ : ℝ, |2 * harmonicChordS ρ / v ^ 2| ≤ 1 := fun ρ ↦ by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hv0)]
    exact div_le_one_of_le₀ (hdisc ρ) (sq_nonneg v)
  have hk_unif : TendstoUniformly
      (fun N : ℕ ↦ fun p : ℝ × ℝ ↦
        ∑ k ∈ Finset.range N,
          (-2 * v ^ 2 *
            (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
              (2 * harmonicChordS p.2 / v ^ 2) ^ k) • unitNormal p.1)
      (fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v) atTop := by
    have hts := tendstoUniformly_tsum_nat hbound_vec (f := fun k (p : ℝ × ℝ) ↦
      (-2 * v ^ 2 *
        (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
          (2 * harmonicChordS p.2 / v ^ 2) ^ k) • unitNormal p.1) fun k p ↦ by
      have habs2 : |-2 * v ^ 2| = 2 * v ^ 2 := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      rw [norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, habs2,
        iteratedDeriv_halfArcsin_eq, abs_pow]
      have hc : |(if Odd k then Ring.choose (1 / 2 : ℝ) k else 0)| ≤ bound k :=
        halfArcsin_coeff_abs_le k
      calc 2 * v ^ 2 * |(if Odd k then Ring.choose (1 / 2 : ℝ) k else 0)| *
            |2 * harmonicChordS p.2 / v ^ 2| ^ k
          ≤ 2 * v ^ 2 * bound k * 1 ^ k := by
            gcongr; exact hx_le p.2
        _ = 2 * v ^ 2 * bound k := by rw [one_pow, mul_one]
    have hlim : (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
        (-2 * v ^ 2 *
          (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
            (2 * harmonicChordS p.2 / v ^ 2) ^ k) • unitNormal p.1) =
        fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v := by
      ext1 p
      exact (harmonic_series_converges_of_disc p.1 hv0 (hdisc p.2)).2.2.1.tsum_eq
    rwa [hlim] at hts
  have hm_unif : TendstoUniformly
      (fun N : ℕ ↦ fun p : ℝ × ℝ ↦
        ∑ m ∈ Finset.range N,
          (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
            (2 * harmonicChordS p.2 / v ^ 2) ^ (2 * m + 1)) • unitNormal p.1)
      (fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v) atTop := by
    have hts := tendstoUniformly_tsum_nat hbound_odd (f := fun m (p : ℝ × ℝ) ↦
      (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
        (2 * harmonicChordS p.2 / v ^ 2) ^ (2 * m + 1)) • unitNormal p.1) fun m p ↦ by
      have habs2 : |-2 * v ^ 2| = 2 * v ^ 2 := by
        rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      rw [norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, habs2, abs_pow]
      have hc : |Ring.choose (1 / 2 : ℝ) (2 * m + 1)| ≤ bound (2 * m + 1) := by
        dsimp [bound]
        exact abs_choose_half_le (by omega)
      calc 2 * v ^ 2 * |Ring.choose (1 / 2 : ℝ) (2 * m + 1)| *
            |2 * harmonicChordS p.2 / v ^ 2| ^ (2 * m + 1)
          ≤ 2 * v ^ 2 * bound (2 * m + 1) * 1 ^ (2 * m + 1) := by
            gcongr; exact hx_le p.2
        _ = 2 * v ^ 2 * bound (2 * m + 1) := by rw [one_pow, mul_one]
    have hlim : (fun p : ℝ × ℝ ↦ ∑' m : ℕ,
        (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
          (2 * harmonicChordS p.2 / v ^ 2) ^ (2 * m + 1)) • unitNormal p.1) =
        fun p : ℝ × ℝ ↦ harmonicExactJv p.1 p.2 v := by
      ext1 p
      exact (harmonic_series_converges_of_disc p.1 hv0 (hdisc p.2)).2.2.2.1.tsum_eq
    rwa [hlim] at hts
  refine ⟨fun θ ρ ↦ ?_, hk_unif, hm_unif⟩
  have h := harmonic_series_converges_of_disc θ hv0 (hdisc ρ)
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma choose_half_odd_pos : ∀ m : ℕ, 0 < Ring.choose (1 / 2 : ℝ) (2 * m + 1)
  | 0 => by norm_num [Ring.choose_one_right]
  | m + 1 => by
    have ih := choose_half_odd_pos m
    have hrec : Ring.choose (1 / 2 : ℝ) (2 * (m + 1) + 1) =
        Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
          ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3)) /
          ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, choose_half_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, choose_half_succ]
      push_cast
      have h1 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
      have h3 : (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6) ≠ 0 := by positivity
      field_simp [h1, h2, h3]; ring
    rw [hrec]; positivity

private lemma not_summable_halfArcsin_odd_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) :
    ¬ Summable (fun m : ℕ ↦ Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1)) := by
  set f : ℕ → ℝ := fun m ↦ Ring.choose (1 / 2 : ℝ) (2 * m + 1) * x ^ (2 * m + 1)
  have hx2 : 1 < x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  set δ : ℝ := x ^ 2 - 1
  have hδ : 0 < δ := sub_pos.mpr hx2
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (45 / (16 * δ)))
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := (le_max_left _ _).trans hM
    exact_mod_cast this
  have hMδ : 45 / (16 * δ) ≤ (M : ℝ) := (le_max_right _ _).trans hM
  have hstep : ∀ m : ℕ, M ≤ m → |f m| ≤ |f (m + 1)| := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM1.trans hm
    have hmM : 45 / (16 * δ) ≤ (m : ℝ) := hMδ.trans (by exact_mod_cast hm)
    have hmulδ : 45 ≤ 16 * (m : ℝ) * δ := by
      have h16δ : 0 < 16 * δ := by positivity
      calc (45 : ℝ) = 16 * δ * (45 / (16 * δ)) := by field_simp
        _ ≤ 16 * δ * (m : ℝ) := mul_le_mul_of_nonneg_left hmM h16δ.le
        _ = 16 * (m : ℝ) * δ := by ring
    have hpoly : (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6) ≤
        (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2 := by
      have h1 : (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2 -
          (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6) =
          (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * δ - (24 * (m : ℝ) + 21) := by
        dsimp [δ]; ring
      have h2 : 16 * (m : ℝ) ^ 2 ≤ (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) := by
        nlinarith [show (0 : ℝ) ≤ (m : ℝ) by linarith]
      have h3 : 45 * (m : ℝ) ≤ (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * δ := by
        calc 45 * (m : ℝ) = (m : ℝ) * 45 := by ring
          _ ≤ (m : ℝ) * (16 * (m : ℝ) * δ) := mul_le_mul_of_nonneg_left hmulδ (by linarith)
          _ = 16 * (m : ℝ) ^ 2 * δ := by ring
          _ ≤ (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * δ :=
              mul_le_mul_of_nonneg_right h2 hδ.le
      have h4 : 24 * (m : ℝ) + 21 ≤ 45 * (m : ℝ) := by linarith
      linarith
    have hrec : f (m + 1) = f m * ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2) /
        ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6)) := by
      dsimp [f]
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, choose_half_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, choose_half_succ]
      push_cast; rw [show 2 * m + 1 + 2 = (2 * m + 1) + 2 by ring, pow_add]
      have h1 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
      have h3 : (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6) ≠ 0 := by positivity
      field_simp [h1, h2, h3]; ring
    have hden_pos : 0 < (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6) := by positivity
    have hratio_ge : 1 ≤ ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2) /
        ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6)) :=
      (one_le_div hden_pos).mpr hpoly
    have hratio_nn : 0 ≤ ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2) /
        ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6)) := by positivity
    calc |f m| = |f m| * 1 := (mul_one _).symm
      _ ≤ |f m| * (((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2) /
            ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6))) :=
          mul_le_mul_of_nonneg_left hratio_ge (abs_nonneg _)
      _ = |f m| * |((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) * x ^ 2) /
            ((4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 6))| := by
          rw [abs_of_nonneg hratio_nn]
      _ = |f (m + 1)| := by rw [← abs_mul, ← mul_div_assoc, ← hrec]
  have hge : ∀ m : ℕ, M ≤ m → |f M| ≤ |f m| := fun m hm ↦ by
    induction hm with
    | refl => exact le_rfl
    | @step k hk ih => exact ih.trans (hstep k hk)
  have hfM_pos : 0 < |f M| := by
    dsimp [f]; rw [abs_mul, abs_pow]
    have hx_pos : 0 < |x| := by linarith
    exact mul_pos (abs_pos.mpr (choose_half_odd_pos M).ne') (pow_pos hx_pos _)
  intro hs
  have hlim : Tendsto (fun m : ℕ ↦ |f m|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (hs.tendsto_atTop_zero.abs)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) |f M| hfM_pos
  have hbad := hN (max M N) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_abs] at hbad
  exact absurd (hge (max M N) (le_max_left _ _)) (not_le_of_gt hbad)

/-- Divergence of the Maclaurin series of $\sin(\frac{1}{2}\arcsin(2s/v^2))$ and the
perturbative $\mathbf{J}_v$ series on a nonempty open set of chords around $\rho = 1/\sqrt{2}$
for $0 < v < v_c = \sqrt{2}$ (`Tomography.tex:777`). -/
theorem harmonic_series_diverges_below_critical {v : ℝ} (hv0 : 0 < v) (hv : v < Real.sqrt 2) :
    1 < 2 * harmonicChordS (1 / Real.sqrt 2) / v ^ 2 ∧
      ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ U ⊆ Set.Ioo (-1 : ℝ) 1 ∧ (1 / Real.sqrt 2) ∈ U ∧
        ∀ ρ ∈ U, 1 < 2 * harmonicChordS ρ / v ^ 2 ∧
          ¬ Summable (fun k : ℕ ↦
            (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
              (2 * harmonicChordS ρ / v ^ 2) ^ k) ∧
          ¬ Summable (fun m : ℕ ↦
            Ring.choose (1 / 2 : ℝ) (2 * m + 1) * (2 * harmonicChordS ρ / v ^ 2) ^ (2 * m + 1)) ∧
          ∀ θ : ℝ, ¬ Summable (fun m : ℕ ↦
            (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
              (2 * harmonicChordS ρ / v ^ 2) ^ (2 * m + 1)) • unitNormal θ) := by
  have hv2 : v ^ 2 < 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith only [hv0, hv, this]
  have hpeak : 1 < 2 * harmonicChordS (1 / Real.sqrt 2) / v ^ 2 := by
    rw [harmonicChordS_peak, mul_one, one_lt_div (sq_pos_of_pos hv0)]; exact hv2
  refine ⟨hpeak, ?_⟩
  let U : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ (fun ρ : ℝ ↦ 2 * harmonicChordS ρ / v ^ 2) ⁻¹' Set.Ioi 1
  have hcont : Continuous (fun ρ : ℝ ↦ 2 * harmonicChordS ρ / v ^ 2) := by
    simp_rw [harmonicChordS_def]; fun_prop
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_Ioi.preimage hcont)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpeak_mem : (1 / Real.sqrt 2) ∈ U := by
    refine ⟨⟨?_, ?_⟩, hpeak⟩
    · have : 0 < 1 / Real.sqrt 2 := by positivity
      linarith
    · exact div_lt_one (by positivity) |>.mpr hsqrt2_gt1
  refine ⟨U, hU_open, ⟨1 / Real.sqrt 2, hpeak_mem⟩, Set.inter_subset_left, hpeak_mem, ?_⟩
  intro ρ hρ
  have hgt : 1 < 2 * harmonicChordS ρ / v ^ 2 := hρ.2
  have habs : 1 < |2 * harmonicChordS ρ / v ^ 2| := lt_abs.mpr (Or.inl hgt)
  have hodd_div : ¬ Summable (fun m : ℕ ↦
      Ring.choose (1 / 2 : ℝ) (2 * m + 1) * (2 * harmonicChordS ρ / v ^ 2) ^ (2 * m + 1)) :=
    not_summable_halfArcsin_odd_of_one_lt_abs habs
  have hmac_div : ¬ Summable (fun k : ℕ ↦
      (iteratedDeriv k (fun u : ℝ ↦ Real.sin (Real.arcsin u / 2)) 0 / (k ! : ℝ)) *
        (2 * harmonicChordS ρ / v ^ 2) ^ k) := by
    intro hs
    have hsub := hs.comp_injective (fun m₁ m₂ (h : 2 * m₁ + 1 = 2 * m₂ + 1) ↦ by omega)
    apply hodd_div
    refine hsub.congr fun m ↦ ?_
    dsimp [Function.comp_def]
    rw [iteratedDeriv_halfArcsin_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h]
  have hvec_div : ∀ θ : ℝ, ¬ Summable (fun m : ℕ ↦
      (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
        (2 * harmonicChordS ρ / v ^ 2) ^ (2 * m + 1)) • unitNormal θ) := by
    intro θ hs
    have hcoeff_sum : Summable (fun m : ℕ ↦
        (-2 * v ^ 2 * Ring.choose (1 / 2 : ℝ) (2 * m + 1) *
          (2 * harmonicChordS ρ / v ^ 2) ^ (2 * m + 1))) := by
      have hi := (innerSL ℝ (unitNormal θ)).summable hs
      refine hi.congr fun m ↦ ?_
      simp [real_inner_smul_right]
    apply hodd_div
    refine (hcoeff_sum.mul_left (-2 * v ^ 2)⁻¹).congr fun m ↦ ?_
    have hv2_ne : (-2 * v ^ 2) ≠ 0 := by nlinarith only [hv0]
    field_simp [hv2_ne]
  exact ⟨hgt, hmac_div, hodd_div, hvec_div⟩

end HarmonicSeriesAndCriticalVelocity

end Papers.arxiv_2608_13105
