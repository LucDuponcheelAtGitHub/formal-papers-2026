module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Oscillatory Integral and Two-Dimensional Weyl Equidistribution (`lem_oscint`)

This module formalizes the drift phase `f(x) = x / 2 + √x`, proves the oscillatory integral
estimate `lem_oscint`, and derives continuous two-dimensional Weyl equidistribution on
`UnitAddTorus (Fin 2)` and box-volume limits from Subsection 9.3
(`sections/integers_A2.tex`, `\label{IA:lem:oscint}` and lines
715–744) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`), under standard Lean axioms:

* **Drift phase and explicit inverse (`driftPhase`, `driftPhaseInv`)**:
  `f(x) = x / 2 + √x` is continuous and strictly increasing on `[0, ∞)` with explicit inverse
  `f⁻¹(y) = (√(2y + 1) - 1)²`.
* **Oscillatory integral estimate (`lem_oscint`)**: for `θ' > 0` and `(h, k) ∈ ℤ² \ {(0, 0)}`,
  `(1 / L) * ∫ x in 0..L, exp(2πi (h f(x) + k θ' x)) → 0` as `L → ∞`.
* **Continuous 2D Weyl equidistribution (`tendsto_driftTorusCurve_integral`,
  `tendsto_driftTorusCurve_integral_real`)**: for `Ψ(x) = (f(x) mod 1, θ' x mod 1)` on
  `UnitAddTorus (Fin 2)` and every continuous `P` on `UnitAddTorus (Fin 2)`,
  `(1 / L) * ∫ x in 0..L, P(Ψ(x)) → ∫_{𝕋²} P` via Stone–Weierstrass density of Fourier monomials
  (`UnitAddTorus.span_mFourier_closure_eq_top`).
* **Box volume asymptotics (`tendsto_volume_driftFractSet`, `tendsto_volume_driftLinearBoxSet`)**:
  for `0 < c < 1` and `0 ≤ a < b ≤ 1`,
  `volume.real ({x ≥ 0 : {f(x)} ∈ [0, c)} ∩ [0, L]) / L → c` and
  `volume.real ({x ≥ 0 : {f(x)} ∈ [0, c) ∧ {θ' x} ∈ (a, b)} ∩ [0, L]) / L → c * (b - a)`.

## Main declarations

* `Papers.arxiv_2610_39637.driftPhase`, `Papers.arxiv_2610_39637.driftPhaseInv`:
  the phase `f(x) = x / 2 + √x` and its explicit inverse `(√(2y + 1) - 1)²` on `[0, ∞)`.
* `Papers.arxiv_2610_39637.lem_oscint`: oscillatory integral decay.
* `Papers.arxiv_2610_39637.driftTorusCurve`,
  `Papers.arxiv_2610_39637.tendsto_driftTorusCurve_integral`: continuous 2D Weyl
  equidistribution on `UnitAddTorus (Fin 2)`.
* `Papers.arxiv_2610_39637.tendsto_volume_driftFractSet`,
  `Papers.arxiv_2610_39637.tendsto_volume_driftLinearBoxSet`: Lebesgue density limits for the
  boxes `[0, c) × 𝕋` and `[0, c) × (a, b)`.

## Source correspondence

* `sections/integers_A2.tex` (`\label{IA:lem:oscint}`, lines
  707–744): `driftPhase`, `lem_oscint`, `tendsto_driftTorusCurve_integral`,
  `tendsto_volume_driftFractSet`, `tendsto_volume_driftLinearBoxSet`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Drift Phase `f(x) = x / 2 + √x` and Its Explicit Inverse on `[0, ∞)` -/

/-- The drift phase `f(x) = x / 2 + √x` from Subsection 9.3. -/
noncomputable def driftPhase (x : ℝ) : ℝ :=
  x / 2 + Real.sqrt x

theorem driftPhase_def (x : ℝ) : driftPhase x = x / 2 + Real.sqrt x := by
  rfl

@[simp]
theorem driftPhase_zero : driftPhase 0 = 0 := by
  simp [driftPhase_def]

theorem driftPhase_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ driftPhase x := by
  rw [driftPhase_def]
  positivity

theorem continuous_driftPhase : Continuous driftPhase :=
  (continuous_id.div_const 2).add Real.continuous_sqrt

theorem strictMonoOn_driftPhase : StrictMonoOn driftPhase (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [driftPhase_def, driftPhase_def]
  have hs : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx hxy
  linarith

/-- Explicit inverse `f⁻¹(y) = (√(2y + 1) - 1)²` of `driftPhase` on `[0, ∞)`. -/
noncomputable def driftPhaseInv (y : ℝ) : ℝ :=
  (Real.sqrt (2 * y + 1) - 1) ^ 2

theorem driftPhaseInv_def (y : ℝ) :
    driftPhaseInv y = (Real.sqrt (2 * y + 1) - 1) ^ 2 := by
  rfl

@[simp]
theorem driftPhaseInv_zero : driftPhaseInv 0 = 0 := by
  simp [driftPhaseInv_def]

theorem driftPhaseInv_nonneg (y : ℝ) : 0 ≤ driftPhaseInv y :=
  sq_nonneg _

theorem continuous_driftPhaseInv : Continuous driftPhaseInv :=
  (((continuous_const.mul continuous_id).add continuous_const).sqrt.sub continuous_const).pow 2

theorem driftPhase_driftPhaseInv {y : ℝ} (hy : 0 ≤ y) :
    driftPhase (driftPhaseInv y) = y := by
  rw [driftPhase_def, driftPhaseInv_def]
  have h1 : 1 ≤ 2 * y + 1 := by linarith
  have hs1 : 1 ≤ Real.sqrt (2 * y + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)
  have hsq : Real.sqrt ((Real.sqrt (2 * y + 1) - 1) ^ 2) = Real.sqrt (2 * y + 1) - 1 :=
    Real.sqrt_sq (by linarith)
  rw [hsq]
  have hsq2 : Real.sqrt (2 * y + 1) ^ 2 = 2 * y + 1 := Real.sq_sqrt (by linarith)
  nlinarith

theorem driftPhaseInv_driftPhase {x : ℝ} (hx : 0 ≤ x) :
    driftPhaseInv (driftPhase x) = x := by
  rw [driftPhaseInv_def, driftPhase_def]
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hinside : 2 * (x / 2 + Real.sqrt x) + 1 = (Real.sqrt x + 1) ^ 2 := by nlinarith
  rw [hinside, Real.sqrt_sq (by positivity), add_sub_cancel_right, hsqx]

theorem strictMonoOn_driftPhaseInv : StrictMonoOn driftPhaseInv (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hmono : driftPhase (driftPhaseInv y₂) ≤ driftPhase (driftPhaseInv y₁) :=
    strictMonoOn_driftPhase.monotoneOn (driftPhaseInv_nonneg y₂) (driftPhaseInv_nonneg y₁) hle
  rw [driftPhase_driftPhaseInv hy₂, driftPhase_driftPhaseInv hy₁] at hmono
  linarith

theorem driftPhase_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    driftPhase x ≤ y ↔ x ≤ driftPhaseInv y := by
  constructor
  · intro h
    calc x = driftPhaseInv (driftPhase x) := (driftPhaseInv_driftPhase hx).symm
      _ ≤ driftPhaseInv y :=
        strictMonoOn_driftPhaseInv.monotoneOn (driftPhase_nonneg hx) hy h
  · intro h
    calc driftPhase x ≤ driftPhase (driftPhaseInv y) :=
          strictMonoOn_driftPhase.monotoneOn hx (driftPhaseInv_nonneg y) h
      _ = y := driftPhase_driftPhaseInv hy

theorem le_driftPhase_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ≤ driftPhase x ↔ driftPhaseInv y ≤ x := by
  constructor
  · intro h
    calc driftPhaseInv y ≤ driftPhaseInv (driftPhase x) :=
          strictMonoOn_driftPhaseInv.monotoneOn hy (driftPhase_nonneg hx) h
      _ = x := driftPhaseInv_driftPhase hx
  · intro h
    calc y = driftPhase (driftPhaseInv y) := (driftPhase_driftPhaseInv hy).symm
      _ ≤ driftPhase x :=
        strictMonoOn_driftPhase.monotoneOn (driftPhaseInv_nonneg y) hx h

theorem driftPhase_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    driftPhase x < y ↔ x < driftPhaseInv y := by
  rw [← not_le, le_driftPhase_iff hx hy, not_le]

/-! ### 2. Oscillatory Integral Estimate (`lem_oscint`) -/

/-- Additive character `e(y) = exp(2πi y)` on `ℝ`. -/
private noncomputable def expTurn (y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))

private theorem norm_expTurn (y : ℝ) : ‖expTurn y‖ = 1 := by
  dsimp [expTurn]
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * y)

private theorem continuous_expTurn : Continuous expTurn := by
  unfold expTurn
  fun_prop

private theorem hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ (g t : ℂ)) (g' : ℂ) x :=
  hg.ofReal_comp

private theorem hasDerivAt_expTurn_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ expTurn (g t))
      (2 * (Real.pi : ℂ) * Complex.I * (g' : ℂ) * expTurn (g x)) x := by
  unfold expTurn
  have hc : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (g t : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (g' : ℂ)) x :=
    (hasDerivAt_ofReal_comp hg).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact hc.cexp.congr_deriv (by ring)

private theorem two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem norm_two_pi_I : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

/-- Case `h = 0`, `γ ≠ 0` of `lem_oscint`. -/
private theorem tendsto_oscint_linear {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun L : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, expTurn (γ * x))
      atTop (𝓝 0) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (γ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine squeeze_zero_norm' ?_
    (show Tendsto (fun L : ℝ ↦ (2 / ‖c‖) / L) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let F : ℝ → ℂ := fun x ↦ expTurn (γ * x) / c
  have hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt F (expTurn (γ * x)) x := by
    intro x _
    have hd := (hasDerivAt_expTurn_comp ((hasDerivAt_id x).const_mul γ)).div_const c
    simp only [id_eq] at hd
    convert hd using 1
    dsimp [c]
    push_cast
    field_simp [two_pi_I_ne_zero, Complex.ofReal_ne_zero.mpr hγ]
  have hcont : ContinuousOn F (Set.Icc 0 L) :=
    ((continuous_expTurn.comp (continuous_const.mul continuous_id)).div_const c).continuousOn
  have hint : IntervalIntegrable (fun x ↦ expTurn (γ * x)) volume 0 L :=
    (continuous_expTurn.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hcont hderiv hint]
  have hFL : ‖F L - F 0‖ ≤ 2 / ‖c‖ := by
    calc ‖F L - F 0‖ ≤ ‖F L‖ + ‖F 0‖ := norm_sub_le _ _
      _ = 1 / ‖c‖ + 1 / ‖c‖ := by simp [F, norm_expTurn]
      _ = 2 / ‖c‖ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hFL hL.le

/-- Case `γ = 0`, `h ≠ 0` of `lem_oscint` via the exact antiderivative
`(2 √x / c - 2 / c²) exp(c √x)`. -/
private theorem tendsto_oscint_sqrt {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun L : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, expTurn ((h : ℝ) * Real.sqrt x))
      atTop (𝓝 0) := by
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)
  have hc : c ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hh)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hbound_tend : Tendsto (fun L : ℝ ↦
      (2 / ‖c‖) * (1 / Real.sqrt L) + (4 / ‖c‖ ^ 2) / L) atTop (𝓝 0) := by
    have hs : Tendsto (fun L : ℝ ↦ (2 / ‖c‖) * (1 / Real.sqrt L)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun L : ℝ ↦ 1 / Real.sqrt L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      simpa only [mul_zero] using tendsto_const_nhds.mul h0
    have hl : Tendsto (fun L : ℝ ↦ (4 / ‖c‖ ^ 2) / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using hs.add hl
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let F : ℝ → ℂ :=
    fun x ↦ (2 * (Real.sqrt x : ℂ) / c - 2 / c ^ 2) * expTurn ((h : ℝ) * Real.sqrt x)
  have hcont : ContinuousOn F (Set.Icc 0 L) := by
    have hc1 : Continuous (fun x : ℝ ↦ 2 * (Real.sqrt x : ℂ) / c - 2 / c ^ 2) :=
      ((continuous_const.mul
        (Complex.continuous_ofReal.comp Real.continuous_sqrt)).div_const c).sub
        continuous_const
    have hc2 : Continuous (fun x : ℝ ↦ expTurn ((h : ℝ) * Real.sqrt x)) :=
      continuous_expTurn.comp (continuous_const.mul Real.continuous_sqrt)
    exact (hc1.mul hc2).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt F (expTurn ((h : ℝ) * Real.sqrt x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hs_pos : (Real.sqrt x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx.1).ne'
    have hds_real : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0
    have hds_c : HasDerivAt (fun t : ℝ ↦ (Real.sqrt t : ℂ))
        ((1 / (2 * Real.sqrt x) : ℝ) : ℂ) x :=
      hasDerivAt_ofReal_comp hds_real
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (Real.sqrt t : ℂ) / c - 2 / c ^ 2)
        ((2 * ((1 / (2 * Real.sqrt x) : ℝ) : ℂ)) / c) x :=
      ((hds_c.const_mul 2).div_const c).sub_const (2 / c ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ expTurn ((h : ℝ) * Real.sqrt t))
        (2 * (Real.pi : ℂ) * Complex.I * (((h : ℝ) * (1 / (2 * Real.sqrt x)) : ℝ) : ℂ) *
          expTurn ((h : ℝ) * Real.sqrt x)) x :=
      hasDerivAt_expTurn_comp (hds_real.const_mul (h : ℝ))
    have hmul := hd1.mul hd2
    convert hmul using 1
    have hc_eq : 2 * (Real.pi : ℂ) * Complex.I *
        (((h : ℝ) * (1 / (2 * Real.sqrt x)) : ℝ) : ℂ) = c / (2 * (Real.sqrt x : ℂ)) := by
      dsimp [c]
      push_cast
      field_simp [hs_pos]
    rw [hc_eq]
    push_cast
    field_simp [hc, hs_pos]
    ring
  have hint : IntervalIntegrable (fun x ↦ expTurn ((h : ℝ) * Real.sqrt x)) volume 0 L :=
    (continuous_expTurn.comp (continuous_const.mul Real.continuous_sqrt)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hcont hderiv hint]
  have hF0 : ‖F 0‖ ≤ 2 / ‖c‖ ^ 2 := by
    simp [F, norm_expTurn, norm_pow]
  have hFL : ‖F L‖ ≤ 2 * Real.sqrt L / ‖c‖ + 2 / ‖c‖ ^ 2 := by
    dsimp [F]
    rw [norm_mul, norm_expTurn, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg L), norm_div, Complex.norm_ofNat, norm_pow]
  have hsub : ‖F L - F 0‖ ≤ 2 * Real.sqrt L / ‖c‖ + 4 / ‖c‖ ^ 2 := by
    calc ‖F L - F 0‖ ≤ ‖F L‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ (2 * Real.sqrt L / ‖c‖ + 2 / ‖c‖ ^ 2) + 2 / ‖c‖ ^ 2 := add_le_add hFL hF0
      _ = 2 * Real.sqrt L / ‖c‖ + 4 / ‖c‖ ^ 2 := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L),
    one_div_mul_eq_div]
  calc ‖F L - F 0‖ / L ≤ (2 * Real.sqrt L / ‖c‖ + 4 / ‖c‖ ^ 2) / L :=
        div_le_div_of_nonneg_right hsub hL.le
    _ = (2 / ‖c‖) * (Real.sqrt L / L) + (4 / ‖c‖ ^ 2) / L := by ring
    _ = (2 / ‖c‖) * (1 / Real.sqrt L) + (4 / ‖c‖ ^ 2) / L := by
        have hsL : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
        congr 2
        rw [div_eq_div_iff hL.ne' hsL, one_mul, hsq]

/-- Case `h ≠ 0` and `γ ≠ 0` of `lem_oscint` via splitting at `x₀ = (h / γ)² + 1` and integrating
by parts against `1 / (2πi ψ'(x))`. -/
private theorem tendsto_oscint_mixed {h : ℤ} {γ : ℝ} (_hh : h ≠ 0) (hγ : γ ≠ 0) :
    Tendsto
      (fun L : ℝ ↦
        ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, expTurn (γ * x + (h : ℝ) * Real.sqrt x))
      atTop (𝓝 0) := by
  set x₀ : ℝ := ((h : ℝ) / γ) ^ 2 + 1
  have hx₀_ge1 : 1 ≤ x₀ := by
    dsimp [x₀]
    linarith [sq_nonneg ((h : ℝ) / γ)]
  have hx₀_pos : 0 < x₀ := by linarith
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  set M : ℝ := x₀ + 4 / (Real.pi * |γ|)
  refine squeeze_zero_norm' ?_
    (show Tendsto (fun L : ℝ ↦ M / L) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop x₀] with L hL
  have hL_pos : 0 < L := lt_of_lt_of_le hx₀_pos hL
  let ψ : ℝ → ℝ := fun x ↦ γ * x + (h : ℝ) * Real.sqrt x
  let ψ' : ℝ → ℝ := fun x ↦ γ + (h : ℝ) / (2 * Real.sqrt x)
  let q : ℝ → ℝ := fun x ↦ 1 / ψ' x
  let q' : ℝ → ℝ := fun x ↦ ((h : ℝ) / (4 * x * Real.sqrt x)) / (ψ' x) ^ 2
  have hψ'_lb : ∀ x ≥ x₀, |γ| / 2 ≤ |ψ' x| := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
    have hsq_le : ((h : ℝ) / γ) ^ 2 ≤ x := by
      dsimp [x₀] at hx
      linarith
    have hsqrt_ge : |(h : ℝ) / γ| ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hdiv_le : |(h : ℝ) / (2 * Real.sqrt x)| ≤ |γ| / 2 := by
      have h2s : |2 * Real.sqrt x| = 2 * Real.sqrt x := abs_of_pos (by positivity)
      rw [abs_div, h2s, div_le_iff₀ (by positivity)]
      rw [abs_div] at hsqrt_ge
      have := (div_le_iff₀ hγ_pos).mp hsqrt_ge
      linarith
    have htri : |γ| - |(h : ℝ) / (2 * Real.sqrt x)| ≤ |ψ' x| := by
      have := abs_sub_abs_le_abs_sub γ (-(h : ℝ) / (2 * Real.sqrt x))
      have heq : γ - -(h : ℝ) / (2 * Real.sqrt x) = ψ' x := by dsimp [ψ']; ring
      have habs : |-(h : ℝ) / (2 * Real.sqrt x)| = |(h : ℝ) / (2 * Real.sqrt x)| := by
        rw [neg_div, abs_neg]
      rw [heq, habs] at this
      exact this
    linarith
  have hψ'_ne : ∀ x ≥ x₀, ψ' x ≠ 0 := by
    intro x hx h0
    have := hψ'_lb x hx
    rw [h0, abs_zero] at this
    linarith
  have hq_le : ∀ x ≥ x₀, |q x| ≤ 2 / |γ| := by
    intro x hx
    dsimp [q]
    rw [abs_div, abs_one]
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (hψ'_lb x hx)).trans_eq
      (by field_simp)
  have hq_deriv : ∀ x ≥ x₀, HasDerivAt q (q' x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hds : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx_pos.ne'
    have hdψ' : HasDerivAt ψ' (-(h : ℝ) / (4 * x * Real.sqrt x)) x := by
      have heq : ψ' = fun t ↦ γ + ((h : ℝ) / 2) * (Real.sqrt t)⁻¹ := by
        ext t
        dsimp [ψ']
        ring
      rw [heq]
      have hd := ((hds.inv hs_pos.ne').const_mul ((h : ℝ) / 2)).const_add γ
      convert hd using 1
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      field_simp [hs_pos.ne', hx_pos.ne']
      nlinarith
    have hdq := hdψ'.inv (hψ'_ne x hx)
    have hqe : q = fun t ↦ (ψ' t)⁻¹ := by ext t; simp [q]
    rw [hqe]
    convert hdq using 1
    dsimp [q']
    ring
  have hcont_exp : Continuous (fun x ↦ expTurn (ψ x)) :=
    continuous_expTurn.comp
      ((continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt))
  have hsplit : ∫ x in (0 : ℝ)..L, expTurn (ψ x) =
      (∫ x in (0 : ℝ)..x₀, expTurn (ψ x)) + ∫ x in x₀..L, expTurn (ψ x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_exp.intervalIntegrable (μ := volume) 0 x₀)
      (hcont_exp.intervalIntegrable (μ := volume) x₀ L)).symm
  have hb1 : ‖∫ x in (0 : ℝ)..x₀, expTurn (ψ x)‖ ≤ x₀ := by
    have := intervalIntegral.norm_integral_le_of_norm_le hx₀_pos.le
      (f := fun x ↦ expTurn (ψ x)) (g := fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x _ ↦ (norm_expTurn (ψ x)).le)
      (intervalIntegrable_const (μ := volume))
    simpa using this
  let H : ℝ → ℂ := fun x ↦ ((q x : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * expTurn (ψ x)
  let R : ℝ → ℂ := fun x ↦ ((q' x : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) * expTurn (ψ x)
  have hq_cont : ContinuousOn q (Set.Icc x₀ L) := by
    refine continuousOn_const.div ?_ fun x hx ↦ hψ'_ne x hx.1
    refine continuousOn_const.add (continuousOn_const.div ?_ fun x hx ↦ ?_)
    · exact continuousOn_const.mul Real.continuous_sqrt.continuousOn
    · exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (lt_of_lt_of_le hx₀_pos hx.1)).ne'
  have hq'_cont : ContinuousOn q' (Set.Icc x₀ L) := by
    refine (continuousOn_const.div ?_ ?_).div ?_ ?_
    · exact (continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn
    · intro x hx
      have hxp : 0 < x := lt_of_lt_of_le hx₀_pos hx.1
      positivity
    · refine ((continuousOn_const.add (continuousOn_const.div
          (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun x hx ↦ ?_)).pow 2)
      exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (lt_of_lt_of_le hx₀_pos hx.1)).ne'
    · intro x hx
      exact pow_ne_zero 2 (hψ'_ne x hx.1)
  have hH_cont : ContinuousOn H (Set.Icc x₀ L) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq_cont).div_const _).mul hcont_exp.continuousOn
  have hR_cont : ContinuousOn R (Set.Icc x₀ L) :=
    ((Complex.continuous_ofReal.comp_continuousOn hq'_cont).div_const _).mul hcont_exp.continuousOn
  have hH_deriv : ∀ x ∈ Set.Ioo x₀ L, HasDerivAt H (expTurn (ψ x) + R x) x := by
    intro x hx
    have hx_ge : x₀ ≤ x := hx.1.le
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx_ge
    have hdψ : HasDerivAt ψ (ψ' x) x :=
      (((hasDerivAt_id x).const_mul γ).add
        ((Real.hasDerivAt_sqrt hx_pos.ne').const_mul (h : ℝ))).congr_deriv (by dsimp [ψ']; ring)
    have hd1 : HasDerivAt (fun t ↦ ((q t : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I))
        (((q' x : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) x :=
      (hasDerivAt_ofReal_comp (hq_deriv x hx_ge)).div_const _
    have hd2 := hasDerivAt_expTurn_comp hdψ
    have hmul := hd1.mul hd2
    convert hmul using 1
    dsimp [R, q]
    have hne_ψ : (ψ' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hψ'_ne x hx_ge)
    have hne_2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := two_pi_I_ne_zero
    push_cast
    field_simp [hne_ψ, hne_2pi]
    ring
  have hR_int : IntervalIntegrable R volume x₀ L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr
      (hR_cont.integrableOn_compact isCompact_Icc)
  have hftc_H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hH_cont hH_deriv
    ((hcont_exp.intervalIntegrable x₀ L).add hR_int)
  rw [intervalIntegral.integral_add (hcont_exp.intervalIntegrable x₀ L) hR_int] at hftc_H
  have hint_eq : ∫ x in x₀..L, expTurn (ψ x) = (H L - H x₀) - ∫ x in x₀..L, R x :=
    eq_sub_iff_add_eq.mpr hftc_H
  have hH_bound : ‖H L - H x₀‖ ≤ 2 / (Real.pi * |γ|) := by
    have hpt : ∀ x ≥ x₀, ‖H x‖ ≤ 1 / (Real.pi * |γ|) := by
      intro x hx
      dsimp [H]
      rw [norm_mul, norm_expTurn, mul_one, norm_div, norm_two_pi_I, Complex.norm_real,
        Real.norm_eq_abs]
      calc |q x| / (2 * Real.pi) ≤ (2 / |γ|) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (hq_le x hx) (by positivity)
        _ = 1 / (Real.pi * |γ|) := by field_simp
    calc ‖H L - H x₀‖ ≤ ‖H L‖ + ‖H x₀‖ := norm_sub_le _ _
      _ ≤ 1 / (Real.pi * |γ|) + 1 / (Real.pi * |γ|) := add_le_add (hpt L hL) (hpt x₀ le_rfl)
      _ = 2 / (Real.pi * |γ|) := by ring
  have hq'_int_bound : ∫ x in x₀..L, |q' x| ≤ 4 / |γ| := by
    have hq'_int : IntervalIntegrable q' volume x₀ L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr
        (hq'_cont.integrableOn_compact isCompact_Icc)
    have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hq_cont
      (fun x hx ↦ hq_deriv x hx.1.le) hq'_int
    have hq_sum : |q L - q x₀| ≤ 4 / |γ| := by
      calc |q L - q x₀| ≤ |q L| + |q x₀| := abs_sub _ _
        _ ≤ 2 / |γ| + 2 / |γ| := add_le_add (hq_le L hL) (hq_le x₀ le_rfl)
        _ = 4 / |γ| := by ring
    rcases le_or_gt (0 : ℝ) (h : ℝ) with hh0 | hh0
    · have hsign : ∀ x ∈ Set.uIoc x₀ L, |q' x| = q' x := by
        intro x hx
        rw [Set.uIoc_of_le hL] at hx
        have hxp : 0 < x := lt_of_lt_of_le hx₀_pos hx.1.le
        exact abs_of_nonneg (by dsimp [q']; positivity)
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hsign), hftc_q]
      exact (le_abs_self _).trans hq_sum
    · have hsign : ∀ x ∈ Set.uIoc x₀ L, |q' x| = -q' x := by
        intro x hx
        rw [Set.uIoc_of_le hL] at hx
        have hxp : 0 < x := lt_of_lt_of_le hx₀_pos hx.1.le
        have hden : 0 < (4 * x * Real.sqrt x) * (ψ' x) ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero (hψ'_ne x hx.1.le))
        have hneg : q' x ≤ 0 := by
          dsimp [q']
          rw [div_div]
          exact div_nonpos_of_nonpos_of_nonneg hh0.le hden.le
        exact abs_of_nonpos hneg
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hsign),
        intervalIntegral.integral_neg, hftc_q]
      exact (neg_le_abs _).trans hq_sum
  have hR_bound : ‖∫ x in x₀..L, R x‖ ≤ 2 / (Real.pi * |γ|) := by
    have hpt : ∀ x ∈ Set.Ioc x₀ L, ‖R x‖ ≤ |q' x| / (2 * Real.pi) := by
      intro x _
      dsimp [R]
      rw [norm_mul, norm_expTurn, mul_one, norm_div, norm_two_pi_I, Complex.norm_real,
        Real.norm_eq_abs]
    have hq'_abs_int : IntervalIntegrable (fun x ↦ |q' x| / (2 * Real.pi)) volume x₀ L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL).mpr
        (((continuous_abs.comp_continuousOn hq'_cont).div_const _).integrableOn_compact
          isCompact_Icc)
    have hle1 := intervalIntegral.norm_integral_le_of_norm_le hL
      (Eventually.of_forall hpt) hq'_abs_int
    rw [intervalIntegral.integral_div] at hle1
    calc ‖∫ x in x₀..L, R x‖ ≤ (∫ x in x₀..L, |q' x|) / (2 * Real.pi) := hle1
      _ ≤ (4 / |γ|) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hq'_int_bound (by positivity)
      _ = 2 / (Real.pi * |γ|) := by field_simp; ring
  have hb2 : ‖∫ x in x₀..L, expTurn (ψ x)‖ ≤ 4 / (Real.pi * |γ|) := by
    rw [hint_eq]
    calc ‖H L - H x₀ - ∫ x in x₀..L, R x‖
        ≤ ‖H L - H x₀‖ + ‖∫ x in x₀..L, R x‖ := norm_sub_le _ _
      _ ≤ 2 / (Real.pi * |γ|) + 2 / (Real.pi * |γ|) := add_le_add hH_bound hR_bound
      _ = 4 / (Real.pi * |γ|) := by ring
  have htot : ‖∫ x in (0 : ℝ)..L, expTurn (ψ x)‖ ≤ M := by
    rw [hsplit]
    have := (norm_add_le (∫ x in (0 : ℝ)..x₀, expTurn (ψ x))
      (∫ x in x₀..L, expTurn (ψ x))).trans (add_le_add hb1 hb2)
    dsimp [M]
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right htot hL_pos.le

/-- **Oscillatory integral lemma (`lem_oscint`)**: for `θ' > 0` and `(h, k) ∈ ℤ² \ {(0, 0)}`,
`(1 / L) * ∫ x in 0..L, exp(2πi (h * driftPhase x + k * θ' * x)) → 0` as `L → ∞`. -/
theorem lem_oscint {θ' : ℝ} (hθ' : 0 < θ') {h k : ℤ} (hhk : h ≠ 0 ∨ k ≠ 0) :
    Tendsto
      (fun L : ℝ ↦
        ((1 / L : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..L,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((h : ℝ) * driftPhase x + (k : ℝ) * θ' * x : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  set γ : ℝ := (h : ℝ) / 2 + (k : ℝ) * θ'
  have hcongr : ∀ L : ℝ,
      ∫ x in (0 : ℝ)..L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((h : ℝ) * driftPhase x + (k : ℝ) * θ' * x : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..L, expTurn (γ * x + (h : ℝ) * Real.sqrt x) := by
    intro L
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [expTurn, γ, driftPhase]
    congr 1
    push_cast
    ring
  simp_rw [hcongr]
  by_cases hh : h = 0
  · have hk : k ≠ 0 := hhk.resolve_left (not_not.mpr hh)
    have hγ : γ ≠ 0 := by
      dsimp [γ]
      rw [hh, Int.cast_zero, zero_div, zero_add]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hk) hθ'.ne'
    simpa [hh] using tendsto_oscint_linear hγ
  · by_cases hγ : γ = 0
    · simpa [hγ] using tendsto_oscint_sqrt hh
    · exact tendsto_oscint_mixed hh hγ

/-! ### 3. Continuous 2D Weyl Equidistribution on `UnitAddTorus (Fin 2)` -/

/-- Continuous drift-linear trajectory `Ψ(x) = (driftPhase x mod 1, θ' x mod 1)` on
`UnitAddTorus (Fin 2)`. -/
noncomputable def driftTorusCurve (θ' x : ℝ) : UnitAddTorus (Fin 2) :=
  fun i ↦ ((![driftPhase x, θ' * x] i : ℝ) : UnitAddCircle)

theorem driftTorusCurve_def (θ' x : ℝ) :
    driftTorusCurve θ' x = fun i ↦ ((![driftPhase x, θ' * x] i : ℝ) : UnitAddCircle) := by
  rfl

theorem continuous_driftTorusCurve (θ' : ℝ) : Continuous (driftTorusCurve θ') := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' 1).comp continuous_driftPhase
  · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)

private theorem volume_univ_unitAddTorus_two :
    volume (Set.univ : Set (UnitAddTorus (Fin 2))) = 1 := by
  change Measure.pi (fun _ : Fin 2 ↦ (volume : Measure UnitAddCircle)) Set.univ = 1
  rw [Measure.pi_univ]
  simp

private instance instIsProbabilityMeasureUnitAddTorusTwo :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
  ⟨volume_univ_unitAddTorus_two⟩

private theorem integral_fourier_unitAddCircle (m : ℤ) :
    (∫ u : UnitAddCircle, fourier m u) = if m = 0 then 1 else 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0 (fourier m), zero_add]
  split_ifs with hm
  · subst hm
    simp
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero two_pi_I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hcongr : ∀ x : ℝ, fourier m (x : UnitAddCircle) = Complex.exp (c * (x : ℂ)) := by
      intro x
      rw [fourier_coe_apply]
      dsimp [c]
      congr 1
      ring
    simp_rw [hcongr]
    let F : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
    have hcont_fn : Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) := by fun_prop
    have hcont : ContinuousOn F (Set.Icc 0 1) := (hcont_fn.div_const c).continuousOn
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have hd := (((hasDerivAt_ofReal_comp (hasDerivAt_id x)).const_mul c).cexp).div_const c
      simp only [id_eq] at hd
      convert hd using 1
      push_cast
      field_simp [hc]
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 1 :=
      hcont_fn.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
    dsimp [F]
    have hexp1 : Complex.exp c = 1 := by
      have heq : c = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp [c]; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

private theorem integral_mFourier_two (n : Fin 2 → ℤ) :
    (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier n z) = if n = 0 then 1 else 0 := by
  have hprod : (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier n z) =
      ∏ i : Fin 2, ∫ u : UnitAddCircle, fourier (n i) u := by
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod fun i u ↦ fourier (n i) u
  rw [hprod, Fin.prod_univ_two, integral_fourier_unitAddCircle, integral_fourier_unitAddCircle]
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra! hall
      apply hn
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    rcases hne with h0 | h1
    · simp [h0]
    · simp [h1]

private theorem tendsto_driftTorusCurve_mFourier {θ' : ℝ} (hθ' : 0 < θ') (n : Fin 2 → ℤ) :
    Tendsto
      (fun L : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L,
        UnitAddTorus.mFourier n (driftTorusCurve θ' x))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin 2), UnitAddTorus.mFourier n z)) := by
  rw [integral_mFourier_two]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast
    field_simp [hL_ne]
  · simp only [hn, ↓reduceIte]
    have hne : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra! hall
      apply hn
      ext i
      fin_cases i
      · exact hall.1
      · exact hall.2
    refine (lem_oscint hθ' hne).congr fun L ↦ ?_
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [driftTorusCurve_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_two]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring

/-- Continuous 2D Weyl equidistribution on `UnitAddTorus (Fin 2)` for complex test functions. -/
theorem tendsto_driftTorusCurve_integral {θ' : ℝ} (hθ' : 0 < θ')
    (P : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto
      (fun L : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin 2), P z)) := by
  have hspan : ∀ Q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      Tendsto
        (fun L : ℝ ↦ ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x))
        atTop (𝓝 (∫ z : UnitAddTorus (Fin 2), Q z)) := by
    intro Q hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨n, rfl⟩
      exact tendsto_driftTorusCurve_mFourier hθ' n
    · simp
    · intro Q₁ Q₂ _ _ h₁ h₂
      have hi₁ : Integrable Q₁ := Q₁.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      have hi₂ : Integrable Q₂ := Q₂.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      simp_rw [ContinuousMap.add_apply]
      rw [MeasureTheory.integral_add hi₁ hi₂]
      refine (h₁.add h₂).congr fun L ↦ ?_
      have hci₁ : IntervalIntegrable (fun x ↦ Q₁ (driftTorusCurve θ' x)) volume 0 L :=
        (Q₁.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable 0 L
      have hci₂ : IntervalIntegrable (fun x ↦ Q₂ (driftTorusCurve θ' x)) volume 0 L :=
        (Q₂.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable 0 L
      rw [← mul_add, ← intervalIntegral.integral_add hci₁ hci₂]
    · intro a Q₁ _ h₁
      rw [ContinuousMap.coe_smul, Pi.smul_def, MeasureTheory.integral_smul]
      refine (h₁.const_smul a).congr fun L ↦ ?_
      simp only [smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : P ∈ closure (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin 2))) : Set C(UnitAddTorus (Fin 2), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨Q, hQspan, hdist⟩ := hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp (hspan Q hQspan) (ε / 3) (by positivity)
  refine ⟨max L₀ 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hPQ_pt : ∀ z : UnitAddTorus (Fin 2), ‖P z - Q z‖ ≤ ‖P - Q‖ := fun z ↦
    ContinuousMap.norm_coe_le_norm (P - Q) z
  have hiP : Integrable P := P.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hiQ : Integrable Q := Q.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have htorus_diff : ‖(∫ z, P z) - ∫ z, Q z‖ ≤ ‖P - Q‖ := by
    rw [← MeasureTheory.integral_sub hiP hiQ]
    calc ‖∫ z, P z - Q z‖ ≤ ∫ z, ‖P z - Q z‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : UnitAddTorus (Fin 2), ‖P - Q‖ :=
        MeasureTheory.integral_mono ((hiP.sub hiQ).norm) (integrable_const _) hPQ_pt
      _ = ‖P - Q‖ := by simp [MeasureTheory.integral_const, probReal_univ]
  have hciP : IntervalIntegrable (fun x ↦ P (driftTorusCurve θ' x)) volume 0 L :=
    (P.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable 0 L
  have hciQ : IntervalIntegrable (fun x ↦ Q (driftTorusCurve θ' x)) volume 0 L :=
    (Q.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable 0 L
  have hcurve_diff :
      ‖((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x)) -
        ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)‖ ≤ ‖P - Q‖ := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hciP hciQ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hL_pos.le
      (Eventually.of_forall fun x _ ↦ hPQ_pt (driftTorusCurve θ' x))
      (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    calc 1 / L * ‖∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x) - Q (driftTorusCurve θ' x)‖
        ≤ 1 / L * (L * ‖P - Q‖) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖P - Q‖ := by field_simp [hL_pos.ne']
  have hQ_close := hL₀ L (le_trans (le_max_left _ _) hL)
  rw [dist_eq_norm] at hQ_close ⊢
  have hsplit :
      ((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x)) - ∫ z, P z =
        (((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x)) -
            ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)) +
          (((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)) - ∫ z, Q z) -
        ((∫ z, P z) - ∫ z, Q z) := by ring
  rw [hsplit]
  have htri1 := norm_sub_le
    ((((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x)) -
        ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)) +
      (((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)) - ∫ z, Q z))
    ((∫ z, P z) - ∫ z, Q z)
  have htri2 := norm_add_le
    (((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x)) -
      ((1 / L : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x))
    (((1 / L : ℝ) : ℂ) * (∫ x in (0 : ℝ)..L, Q (driftTorusCurve θ' x)) - ∫ z, Q z)
  linarith

/-- Continuous 2D Weyl equidistribution on `UnitAddTorus (Fin 2)` for real test functions. -/
theorem tendsto_driftTorusCurve_integral_real {θ' : ℝ} (hθ' : 0 < θ')
    (P : C(UnitAddTorus (Fin 2), ℝ)) :
    Tendsto
      (fun L : ℝ ↦ (1 / L) * ∫ x in (0 : ℝ)..L, P (driftTorusCurve θ' x))
      atTop (𝓝 (∫ z : UnitAddTorus (Fin 2), P z)) := by
  let Pc : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun z ↦ (P z : ℂ), Complex.continuous_ofReal.comp P.continuous⟩
  have hiPc : Integrable Pc := Pc.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_driftTorusCurve_integral hθ' Pc)
  have htorus : (∫ z : UnitAddTorus (Fin 2), Pc z).re = ∫ z : UnitAddTorus (Fin 2), P z := by
    have hre := (Complex.reCLM.integral_comp_comm hiPc).symm
    simpa [Pc] using hre
  rw [Function.comp_def, htorus] at h
  refine h.congr fun L ↦ ?_
  simp only [Pc, ContinuousMap.coe_mk, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-! ### 4. Trapezoidal Approximations and Box Volume Limits -/

/-- Inner continuous trapezoidal bump supported in `[u, v]` on `[0, 1]`. -/
private noncomputable def innerTrap (u v δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - u) / δ) ((v - t) / δ)))

private theorem continuous_innerTrap (u v δ : ℝ) : Continuous (innerTrap u v δ) := by
  unfold innerTrap
  fun_prop

private theorem innerTrap_nonneg (u v δ t : ℝ) : 0 ≤ innerTrap u v δ t :=
  le_max_left _ _

private theorem innerTrap_le_one (u v δ t : ℝ) : innerTrap u v δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem innerTrap_eq_zero_of_le {u v δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ u) :
    innerTrap u v δ t = 0 := by
  unfold innerTrap
  have h1 : (t - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((t - u) / δ) ((v - t) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

private theorem innerTrap_eq_zero_of_ge {u v δ t : ℝ} (hδ : 0 < δ) (ht : v ≤ t) :
    innerTrap u v δ t = 0 := by
  unfold innerTrap
  have h1 : (v - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((t - u) / δ) ((v - t) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

private theorem integral_innerTrap_ge {u v δ : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hδ : 0 < δ) :
    (v - u) - 2 * δ ≤ ∫ t in (0 : ℝ)..1, innerTrap u v δ t := by
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, innerTrap u v δ t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ innerTrap_nonneg u v δ t
  by_cases hlen : v - u < 2 * δ
  · linarith
  · push Not at hlen
    have hab : u + δ ≤ v - δ := by linarith
    have hc := continuous_innerTrap u v δ
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (u + δ))
      (hc.intervalIntegrable (μ := volume) (u + δ) 1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (u + δ) (v - δ))
      (hc.intervalIntegrable (μ := volume) (v - δ) 1)
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..(u + δ), innerTrap u v δ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ innerTrap_nonneg u v δ t
    have h3 : 0 ≤ ∫ t in (v - δ)..1, innerTrap u v δ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ innerTrap_nonneg u v δ t
    have hmid : ∫ t in (u + δ)..(v - δ), innerTrap u v δ t = (v - u) - 2 * δ := by
      have heq1 : ∀ t ∈ Set.uIcc (u + δ) (v - δ), innerTrap u v δ t = 1 := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        unfold innerTrap
        have ha : 1 ≤ (t - u) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.1])
        have hb : 1 ≤ (v - t) / δ := (le_div_iff₀ hδ).mpr (by linarith [ht.2])
        rw [min_eq_left (le_min ha hb), max_eq_right zero_le_one]
      rw [intervalIntegral.integral_congr heq1, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
      ring
    linarith

private theorem unitAddCircle_coe_fract (x : ℝ) :
    ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-⌊x⌋, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  linarith [Int.floor_add_fract x]

/-- Continuous lift to `UnitAddCircle` of a function on `[0, 1]` satisfying `f 0 = f 1`, together
with its `Int.fract` evaluation and integral formula. -/
private noncomputable def liftPeriodicUnit {f : ℝ → ℝ} (h01 : f 0 = f 1) (hc : Continuous f) :
    C(UnitAddCircle, ℝ) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 f, AddCircle.liftIco_zero_continuous h01 hc.continuousOn⟩

private theorem liftPeriodicUnit_coe_eq_fract {f : ℝ → ℝ} (h01 : f 0 = f 1) (hc : Continuous f)
    (x : ℝ) :
    liftPeriodicUnit h01 hc (x : UnitAddCircle) = f (Int.fract x) := by
  rw [← unitAddCircle_coe_fract]
  exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

private theorem integral_liftPeriodicUnit {f : ℝ → ℝ} (h01 : f 0 = f 1) (hc : Continuous f) :
    (∫ u : UnitAddCircle, liftPeriodicUnit h01 hc u) = ∫ t in (0 : ℝ)..1, f t := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0 (liftPeriodicUnit h01 hc), zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ({1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [compl_mem_ae_iff, Real.volume_singleton]
  filter_upwards [h1] with t ht hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem
  have ht_lt : t < 1 := lt_of_le_of_ne hmem.2 ht
  exact AddCircle.liftIco_zero_coe_apply ⟨hmem.1.le, ht_lt⟩

/-- 1D continuous periodic sandwiching on `UnitAddCircle` simultaneously bounding `(α, β)` from
below and `[α, β)` from above. -/
private theorem exists_circle_interval_sandwich {α β ε : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (hε : 0 < ε) :
    ∃ g_lo g_hi : C(UnitAddCircle, ℝ),
      (∀ u, 0 ≤ g_lo u ∧ g_lo u ≤ 1) ∧
      (∀ u, 0 ≤ g_hi u ∧ g_hi u ≤ 1) ∧
      (∀ x : ℝ, g_lo (x : UnitAddCircle) ≤ (Set.Ioo α β).indicator 1 (Int.fract x)) ∧
      (∀ x : ℝ, (Set.Ico α β).indicator 1 (Int.fract x) ≤ g_hi (x : UnitAddCircle)) ∧
      (β - α) - ε ≤ (∫ u : UnitAddCircle, g_lo u) ∧
      (∫ u : UnitAddCircle, g_hi u) ≤ (β - α) + ε := by
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let flo : ℝ → ℝ := innerTrap α β δ
  have hflo_01 : flo 0 = flo 1 := by
    dsimp [flo]
    rw [innerTrap_eq_zero_of_le hδ hα, innerTrap_eq_zero_of_ge hδ hβ]
  let g_lo := liftPeriodicUnit hflo_01 (continuous_innerTrap α β δ)
  let fhi : ℝ → ℝ := fun t ↦ 1 - innerTrap 0 α δ t - innerTrap β 1 δ t
  have hfhi_cont : Continuous fhi :=
    (continuous_const.sub (continuous_innerTrap 0 α δ)).sub (continuous_innerTrap β 1 δ)
  have hfhi_01 : fhi 0 = fhi 1 := by
    dsimp [fhi]
    rw [innerTrap_eq_zero_of_le hδ le_rfl, innerTrap_eq_zero_of_le hδ (hα.trans hαβ),
      innerTrap_eq_zero_of_ge hδ (hαβ.trans hβ), innerTrap_eq_zero_of_ge hδ le_rfl]
  let g_hi := liftPeriodicUnit hfhi_01 hfhi_cont
  have hfhi_bounds : ∀ t : ℝ, 0 ≤ fhi t ∧ fhi t ≤ 1 := by
    intro t
    dsimp [fhi]
    have h1n := innerTrap_nonneg 0 α δ t
    have h2n := innerTrap_nonneg β 1 δ t
    have h1u := innerTrap_le_one 0 α δ t
    have h2u := innerTrap_le_one β 1 δ t
    rcases le_or_gt α t with hαt | htα
    · rw [innerTrap_eq_zero_of_ge hδ hαt]
      constructor <;> linarith
    · rw [innerTrap_eq_zero_of_le hδ (htα.le.trans hαβ)]
      constructor <;> linarith
  refine ⟨g_lo, g_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [liftPeriodicUnit_coe_eq_fract]
    exact ⟨innerTrap_nonneg α β δ _, innerTrap_le_one α β δ _⟩
  · intro u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    rw [liftPeriodicUnit_coe_eq_fract]
    exact hfhi_bounds _
  · intro x
    rw [liftPeriodicUnit_coe_eq_fract]
    by_cases hmem : Int.fract x ∈ Set.Ioo α β
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact innerTrap_le_one α β δ _
    · rw [Set.indicator_of_notMem hmem]
      rcases le_or_gt (Int.fract x) α with hle | hgt
      · exact (innerTrap_eq_zero_of_le hδ hle).le
      · have hge : β ≤ Int.fract x := not_lt.mp fun hlt ↦ hmem ⟨hgt, hlt⟩
        exact (innerTrap_eq_zero_of_ge hδ hge).le
  · intro x
    rw [liftPeriodicUnit_coe_eq_fract]
    by_cases hmem : Int.fract x ∈ Set.Ico α β
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      dsimp [fhi]
      rw [innerTrap_eq_zero_of_ge hδ hmem.1, innerTrap_eq_zero_of_le hδ hmem.2.le]
      norm_num
    · rw [Set.indicator_of_notMem hmem]
      exact (hfhi_bounds _).1
  · rw [integral_liftPeriodicUnit]
    have hge := integral_innerTrap_ge hα hβ hδ
    dsimp [flo, δ] at hge ⊢
    linarith
  · rw [integral_liftPeriodicUnit]
    have hc1 := (continuous_innerTrap 0 α δ).intervalIntegrable (μ := volume) 0 1
    have hc2 := (continuous_innerTrap β 1 δ).intervalIntegrable (μ := volume) 0 1
    have hint : ∫ t in (0 : ℝ)..1, fhi t =
        1 - (∫ t in (0 : ℝ)..1, innerTrap 0 α δ t) - ∫ t in (0 : ℝ)..1, innerTrap β 1 δ t := by
      dsimp [fhi]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hc1) hc2,
        intervalIntegral.integral_sub intervalIntegrable_const hc1,
        intervalIntegral.integral_const]
      simp
    have hg1 := integral_innerTrap_ge le_rfl (hαβ.trans hβ) hδ
    have hg2 := integral_innerTrap_ge (hα.trans hαβ) le_rfl hδ
    dsimp [δ] at hg1 hg2 hint
    linarith

private theorem intervalIntegral_indicator_one_eq_volume_Icc {S : Set ℝ} (hS : MeasurableSet S)
    {L : ℝ} (hL : 0 ≤ L) :
    (∫ x in (0 : ℝ)..L, S.indicator (1 : ℝ → ℝ) x) = volume.real (S ∩ Set.Icc 0 L) := by
  rw [intervalIntegral.integral_of_le hL, MeasureTheory.setIntegral_indicator hS]
  simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm (Set.Ioc 0 L) S]
  have hdiff : S ∩ Set.Icc 0 L = (S ∩ Set.Ioc 0 L) ∪ (S ∩ {0}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Set.mem_Ioc,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxS, h0, hxL⟩
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · exact Or.inr ⟨hxS, rfl⟩
      · exact Or.inl ⟨hxS, hpos, hxL⟩
    · rintro (⟨hxS, hpos, hxL⟩ | ⟨hxS, rfl⟩)
      · exact ⟨hxS, hpos.le, hxL⟩
      · exact ⟨hxS, le_rfl, hL⟩
  have hnull : volume (S ∩ {0}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  have hunion : volume (S ∩ Set.Icc 0 L) = volume (S ∩ Set.Ioc 0 L) := by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right S Set.Ioc_subset_Icc_self))
    calc volume (S ∩ Set.Icc 0 L) = volume ((S ∩ Set.Ioc 0 L) ∪ (S ∩ {0})) := by rw [hdiff]
      _ ≤ volume (S ∩ Set.Ioc 0 L) + volume (S ∩ {0}) := measure_union_le _ _
      _ = volume (S ∩ Set.Ioc 0 L) := by rw [hnull, add_zero]
  simp only [Measure.real, hunion]

private theorem integral_unitAddCircle_bounds (g : C(UnitAddCircle, ℝ))
    (hg : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    0 ≤ (∫ u : UnitAddCircle, g u) ∧ (∫ u : UnitAddCircle, g u) ≤ 1 := by
  have hig : Integrable g := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ⟨MeasureTheory.integral_nonneg fun u ↦ (hg u).1, ?_⟩
  calc (∫ u : UnitAddCircle, g u) ≤ ∫ _ : UnitAddCircle, (1 : ℝ) :=
        MeasureTheory.integral_mono hig (integrable_const _) fun u ↦ (hg u).2
    _ = 1 := by simp [MeasureTheory.integral_const, Measure.real]

private theorem integral_prod_two_torus (g₁ g₂ : C(UnitAddCircle, ℝ)) :
    (∫ z : UnitAddTorus (Fin 2), g₁ (z 0) * g₂ (z 1)) =
      (∫ u : UnitAddCircle, g₁ u) * ∫ v : UnitAddCircle, g₂ v := by
  have h := MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i : Fin 2 ↦ fun u : UnitAddCircle ↦ (![⇑g₁, ⇑g₂] i : UnitAddCircle → ℝ) u)
  simpa [Fin.prod_univ_two] using h

/-- **2D box Lebesgue density limit (`tendsto_volume_driftLinearBoxSet`)**: for `θ' > 0`,
`0 ≤ c ≤ 1`, and `0 ≤ a ≤ b ≤ 1`, the set
`{x ≥ 0 : {driftPhase x} ∈ [0, c) ∧ {θ' x} ∈ (a, b)}` has asymptotic relative measure
`c * (b - a)` on `[0, L]` as `L → ∞`. -/
theorem tendsto_volume_driftLinearBoxSet {θ' c a b : ℝ} (hθ' : 0 < θ') (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Tendsto
      (fun L : ℝ ↦
        (1 / L) *
          volume.real
            ({x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c ∧
                Int.fract (θ' * x) ∈ Set.Ioo a b} ∩
              Set.Icc 0 L))
      atTop (𝓝 (c * (b - a))) := by
  let S : Set ℝ :=
    {x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c ∧ Int.fract (θ' * x) ∈ Set.Ioo a b}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ici.inter
      ((continuous_driftPhase.measurable (measurable_fract measurableSet_Ico)).inter
        ((continuous_const.mul continuous_id).measurable (measurable_fract measurableSet_Ioo)))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 6
  have hη : 0 < η := by positivity
  obtain ⟨g1_lo, g1_hi, hg1_lo_b, hg1_hi_b, hg1_lo_pt, hg1_hi_pt, hg1_lo_int, hg1_hi_int⟩ :=
    exists_circle_interval_sandwich le_rfl hc0 hc1 hη
  obtain ⟨g2_lo, g2_hi, hg2_lo_b, hg2_hi_b, hg2_lo_pt, hg2_hi_pt, hg2_lo_int, hg2_hi_int⟩ :=
    exists_circle_interval_sandwich ha0 hab hb1 hη
  let P_lo : C(UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun z ↦ g1_lo (z 0) * g2_lo (z 1),
      (g1_lo.continuous.comp (continuous_apply 0)).mul
        (g2_lo.continuous.comp (continuous_apply 1))⟩
  let P_hi : C(UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun z ↦ g1_hi (z 0) * g2_hi (z 1),
      (g1_hi.continuous.comp (continuous_apply 0)).mul
        (g2_hi.continuous.comp (continuous_apply 1))⟩
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_driftTorusCurve_integral_real hθ' P_lo) (ε / 3) (by positivity)
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_driftTorusCurve_integral_real hθ' P_hi) (ε / 3) (by positivity)
  refine ⟨max (max L₁ L₂) 1, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hpt_lo : ∀ x ∈ Set.Icc 0 L, P_lo (driftTorusCurve θ' x) ≤ S.indicator 1 x := by
    intro x hx
    dsimp [P_lo, driftTorusCurve]
    have h1 : g1_lo (driftPhase x : UnitAddCircle) ≤
        (Set.Ico 0 c).indicator 1 (Int.fract (driftPhase x)) :=
      (hg1_lo_pt (driftPhase x)).trans
        (Set.indicator_le_indicator_of_subset Set.Ioo_subset_Ico_self (fun _ ↦ zero_le_one) _)
    have h2 : g2_lo ((θ' * x : ℝ) : UnitAddCircle) ≤
        (Set.Ioo a b).indicator 1 (Int.fract (θ' * x)) := hg2_lo_pt (θ' * x)
    have hm := mul_le_mul h1 h2 (hg2_lo_b _).1
      (by by_cases h : Int.fract (driftPhase x) ∈ Set.Ico 0 c <;> simp [h])
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Pi.one_apply]
      rw [Set.indicator_of_mem hxS.2.1, Set.indicator_of_mem hxS.2.2] at hm
      simpa using hm
    · rw [Set.indicator_of_notMem hxS]
      have hnot : Int.fract (driftPhase x) ∉ Set.Ico 0 c ∨
          Int.fract (θ' * x) ∉ Set.Ioo a b := by
        by_contra! hall
        exact hxS ⟨hx.1, hall.1, hall.2⟩
      rcases hnot with hn1 | hn2
      · rw [Set.indicator_of_notMem hn1, zero_mul] at hm
        exact hm
      · rw [Set.indicator_of_notMem hn2, mul_zero] at hm
        exact hm
  have hpt_hi : ∀ x ∈ Set.Icc 0 L, S.indicator 1 x ≤ P_hi (driftTorusCurve θ' x) := by
    intro x _
    dsimp [P_hi, driftTorusCurve]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Pi.one_apply]
      have h1 := hg1_hi_pt (driftPhase x)
      have h2 := (Set.indicator_le_indicator_of_subset Set.Ioo_subset_Ico_self
        (fun _ ↦ zero_le_one) (Int.fract (θ' * x))).trans (hg2_hi_pt (θ' * x))
      rw [Set.indicator_of_mem hxS.2.1] at h1
      rw [Set.indicator_of_mem hxS.2.2] at h2
      simp only [Pi.one_apply] at h1 h2
      nlinarith
    · rw [Set.indicator_of_notMem hxS]
      exact mul_nonneg (hg1_hi_b _).1 (hg2_hi_b _).1
  have hS_int : IntervalIntegrable (S.indicator (1 : ℝ → ℝ)) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL_pos.le).mpr
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).indicator hS_meas)
  have hPlo_int :=
    (P_lo.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable (μ := volume) 0 L
  have hPhi_int :=
    (P_hi.continuous.comp (continuous_driftTorusCurve θ')).intervalIntegrable (μ := volume) 0 L
  have hint_lo : (1 / L) * (∫ x in (0 : ℝ)..L, P_lo (driftTorusCurve θ' x)) ≤
      (1 / L) * volume.real (S ∩ Set.Icc 0 L) := by
    rw [← intervalIntegral_indicator_one_eq_volume_Icc hS_meas hL_pos.le]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hL_pos.le hPlo_int hS_int hpt_lo) (by positivity)
  have hint_hi : (1 / L) * volume.real (S ∩ Set.Icc 0 L) ≤
      (1 / L) * ∫ x in (0 : ℝ)..L, P_hi (driftTorusCurve θ' x) := by
    rw [← intervalIntegral_indicator_one_eq_volume_Icc hS_meas hL_pos.le]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hL_pos.le hS_int hPhi_int hpt_hi) (by positivity)
  have hb1_lo := integral_unitAddCircle_bounds g1_lo hg1_lo_b
  have hb1_hi := integral_unitAddCircle_bounds g1_hi hg1_hi_b
  have hb2_lo := integral_unitAddCircle_bounds g2_lo hg2_lo_b
  have hb2_hi := integral_unitAddCircle_bounds g2_hi hg2_hi_b
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba1 : b - a ≤ 1 := by linarith
  have hPlo_torus : c * (b - a) - 2 * η ≤ ∫ z : UnitAddTorus (Fin 2), P_lo z := by
    dsimp [P_lo]
    rw [integral_prod_two_torus]
    nlinarith [hg1_lo_int, hg2_lo_int, hb1_lo.1, hb1_lo.2, hb2_lo.1, hb2_lo.2]
  have hPhi_torus : (∫ z : UnitAddTorus (Fin 2), P_hi z) ≤ c * (b - a) + 2 * η := by
    dsimp [P_hi]
    rw [integral_prod_two_torus]
    nlinarith [hg1_hi_int, hg2_hi_int, hb1_hi.1, hb1_hi.2, hb2_hi.1, hb2_hi.2]
  have hc_lo := hL₁ L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
  have hc_hi := hL₂ L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  rw [Real.dist_eq, abs_lt] at hc_lo hc_hi ⊢
  dsimp [η] at hPlo_torus hPhi_torus
  dsimp [S] at hint_lo hint_hi
  constructor <;> linarith

/-- **1D drift box Lebesgue density limit (`tendsto_volume_driftFractSet`)**: for `0 ≤ c ≤ 1`,
`{x ≥ 0 : {driftPhase x} ∈ [0, c)}` has asymptotic relative measure `c` on `[0, L]` as `L → ∞`. -/
theorem tendsto_volume_driftFractSet {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto
      (fun L : ℝ ↦
        (1 / L) *
          volume.real
            ({x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c} ∩ Set.Icc 0 L))
      atTop (𝓝 c) := by
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ Int.fract (driftPhase x) ∈ Set.Ico 0 c}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ici.inter (continuous_driftPhase.measurable (measurable_fract measurableSet_Ico))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨g1_lo, g1_hi, hg1_lo_b, hg1_hi_b, hg1_lo_pt, hg1_hi_pt, hg1_lo_int, hg1_hi_int⟩ :=
    exists_circle_interval_sandwich le_rfl hc0 hc1 hη
  let oneC : C(UnitAddCircle, ℝ) := ⟨fun _ ↦ 1, continuous_const⟩
  let P_lo : C(UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun z ↦ g1_lo (z 0) * oneC (z 1),
      (g1_lo.continuous.comp (continuous_apply 0)).mul (oneC.continuous.comp (continuous_apply 1))⟩
  let P_hi : C(UnitAddTorus (Fin 2), ℝ) :=
    ⟨fun z ↦ g1_hi (z 0) * oneC (z 1),
      (g1_hi.continuous.comp (continuous_apply 0)).mul (oneC.continuous.comp (continuous_apply 1))⟩
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_driftTorusCurve_integral_real zero_lt_one P_lo) (ε / 3) (by positivity)
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_driftTorusCurve_integral_real zero_lt_one P_hi) (ε / 3) (by positivity)
  refine ⟨max (max L₁ L₂) 1, fun L hL ↦ ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hL)
  have hpt_lo : ∀ x ∈ Set.Icc 0 L, P_lo (driftTorusCurve 1 x) ≤ S.indicator 1 x := by
    intro x hx
    dsimp [P_lo, oneC, driftTorusCurve]
    rw [mul_one]
    have h1 := (hg1_lo_pt (driftPhase x)).trans
      (Set.indicator_le_indicator_of_subset Set.Ioo_subset_Ico_self (fun _ ↦ zero_le_one) _)
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Pi.one_apply]
      rw [Set.indicator_of_mem hxS.2] at h1
      simpa using h1
    · rw [Set.indicator_of_notMem hxS]
      have hn1 : Int.fract (driftPhase x) ∉ Set.Ico 0 c := fun h ↦ hxS ⟨hx.1, h⟩
      rwa [Set.indicator_of_notMem hn1] at h1
  have hpt_hi : ∀ x ∈ Set.Icc 0 L, S.indicator 1 x ≤ P_hi (driftTorusCurve 1 x) := by
    intro x _
    dsimp [P_hi, oneC, driftTorusCurve]
    rw [mul_one]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Pi.one_apply]
      have h1 := hg1_hi_pt (driftPhase x)
      rw [Set.indicator_of_mem hxS.2] at h1
      simpa using h1
    · rw [Set.indicator_of_notMem hxS]
      exact (hg1_hi_b _).1
  have hS_int : IntervalIntegrable (S.indicator (1 : ℝ → ℝ)) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL_pos.le).mpr
      ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).indicator hS_meas)
  have hPlo_int :=
    (P_lo.continuous.comp (continuous_driftTorusCurve 1)).intervalIntegrable (μ := volume) 0 L
  have hPhi_int :=
    (P_hi.continuous.comp (continuous_driftTorusCurve 1)).intervalIntegrable (μ := volume) 0 L
  have hint_lo : (1 / L) * (∫ x in (0 : ℝ)..L, P_lo (driftTorusCurve 1 x)) ≤
      (1 / L) * volume.real (S ∩ Set.Icc 0 L) := by
    rw [← intervalIntegral_indicator_one_eq_volume_Icc hS_meas hL_pos.le]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hL_pos.le hPlo_int hS_int hpt_lo) (by positivity)
  have hint_hi : (1 / L) * volume.real (S ∩ Set.Icc 0 L) ≤
      (1 / L) * ∫ x in (0 : ℝ)..L, P_hi (driftTorusCurve 1 x) := by
    rw [← intervalIntegral_indicator_one_eq_volume_Icc hS_meas hL_pos.le]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hL_pos.le hS_int hPhi_int hpt_hi) (by positivity)
  have hPlo_torus : c - η ≤ ∫ z : UnitAddTorus (Fin 2), P_lo z := by
    dsimp [P_lo]
    rw [integral_prod_two_torus]
    have h1 : ∫ u : UnitAddCircle, oneC u = 1 := by
      dsimp [oneC]
      simp [MeasureTheory.integral_const, Measure.real]
    rw [h1, mul_one]
    linarith [hg1_lo_int]
  have hPhi_torus : (∫ z : UnitAddTorus (Fin 2), P_hi z) ≤ c + η := by
    dsimp [P_hi]
    rw [integral_prod_two_torus]
    have h1 : ∫ u : UnitAddCircle, oneC u = 1 := by
      dsimp [oneC]
      simp [MeasureTheory.integral_const, Measure.real]
    rw [h1, mul_one]
    linarith [hg1_hi_int]
  have hc_lo := hL₁ L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))
  have hc_hi := hL₂ L (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL))
  rw [Real.dist_eq, abs_lt] at hc_lo hc_hi ⊢
  dsimp [η] at hPlo_torus hPhi_torus
  dsimp [S] at hint_lo hint_hi
  constructor <;> linarith

end Papers.arxiv_2610_39637

