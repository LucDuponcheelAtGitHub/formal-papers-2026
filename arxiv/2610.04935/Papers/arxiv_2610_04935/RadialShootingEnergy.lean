module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Wang, Zhaoyang Yin, "Normalized
   solutions to critical and supercritical Schrödinger equations in a ball", arXiv:2610.04935,
   https://arxiv.org/abs/2610.04935v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2610_04935.RadialShootingODE
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Radial Shooting Energy Dissipation, Simplicity of Zeros, Scaling, and `C¹` Stability

This module develops the global qualitative and quantitative properties of the radial shooting
solution `radialShootSol N p γ κ y₀` (`N ≥ 3`, `p > 1`, `γ > 0`, `κ ≥ 0`): mechanical energy
monotonicity on `[0, ∞)`, the uniform amplitude bound `|y(r)| ≤ |y₀|` and derivative bound,
interior Cauchy uniqueness and simplicity of all positive zeros for `y₀ ≠ 0`, sign/spatial/amplitude
scaling identities, and locally uniform `C¹([0, L])` continuous dependence on `(γ, κ, y₀)`.

## Main declarations

* `Papers.arxiv_2610_04935.radialShootEnergy`,
  `Papers.arxiv_2610_04935.hasDerivAt_radialShootEnergy`,
  `Papers.arxiv_2610_04935.antitoneOn_radialShootEnergy`: radial mechanical energy and its
  dissipation identity `E'(r) = -((N - 1) / r) y'(r)² ≤ 0` on `(0, ∞)`.
* `Papers.arxiv_2610_04935.abs_radialShootSol_le_init`,
  `Papers.arxiv_2610_04935.abs_deriv_radialShootSol_le`: global uniform bounds on `|y(r)|` and
  `|y'(r)|`.
* `Papers.arxiv_2610_04935.eq_zero_of_radialShootSol_cauchy_pos`,
  `Papers.arxiv_2610_04935.radialShootSol_ne_zero_or_deriv_ne_zero`,
  `Papers.arxiv_2610_04935.deriv_radialShootSol_ne_zero_of_eq_zero`: interior Cauchy uniqueness
  and simplicity of positive zeros when `y₀ ≠ 0`.
* `Papers.arxiv_2610_04935.radialShootSol_neg_init`,
  `Papers.arxiv_2610_04935.radialShootSol_scale_r`,
  `Papers.arxiv_2610_04935.radialShootSol_mul_r`,
  `Papers.arxiv_2610_04935.radialShootSol_div_pos`,
  `Papers.arxiv_2610_04935.radialShootSol_mul_amp`: sign, spatial, and amplitude scaling laws.
* `Papers.arxiv_2610_04935.tendstoUniformlyOn_radialShootSol_c1`: locally uniform `C¹([0, L])`
  continuous dependence on `(γ, κ, y₀)`.

## Source correspondence

* Source: `arXiv:2610.04935v2` (`arXiv:2610.04935`,
  `nlsballradopen20261003.tex`, lines 318–345 `\label{eq:shoot}`,
  lines 587–592, lines 601–658 `\label{eq:besselperturbation}`,
  lines 750–764 `\label{eq:helmholtzA}`, lines 980–986, lines 1017–1070).
* Built under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04935

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### 1. Radial Mechanical Energy, Dissipation, and Uniform Bounds -/

/-- Radial mechanical energy
`E(r) = y'(r)² / 2 + γ y(r)² / 2 + κ |y(r)|^(p + 1) / (p + 1)`
associated with the radial shooting ODE. -/
noncomputable def radialShootEnergy (p γ κ : ℝ) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  (deriv y r) ^ 2 / 2 + γ * (y r) ^ 2 / 2 + κ * |y r| ^ (p + 1) / (p + 1)

theorem radialShootEnergy_def (p γ κ : ℝ) (y : ℝ → ℝ) (r : ℝ) :
    radialShootEnergy p γ κ y r =
      (deriv y r) ^ 2 / 2 + γ * (y r) ^ 2 / 2 + κ * |y r| ^ (p + 1) / (p + 1) := by rfl

/-- Initial radial energy of `radialShootSol N p γ κ y₀` at `r = 0`. -/
theorem radialShootEnergy_radialShootSol_zero {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    radialShootEnergy p γ κ (radialShootSol N p γ κ y₀) 0 =
      γ * y₀ ^ 2 / 2 + κ * |y₀| ^ (p + 1) / (p + 1) := by
  simp [radialShootEnergy_def, radialShootSol_zero hN hp hγ hκ y₀,
    deriv_radialShootSol_zero hN hp hγ hκ y₀]

private lemma contDiff_one_deriv_radialShootSol {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    ContDiff ℝ 1 (deriv (radialShootSol N p γ κ y₀)) :=
  (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1 + 1) (radialShootSol N p γ κ y₀) from
      contDiff_two_radialShootSol hN hp hγ hκ y₀)).2.2

/-- Exact energy dissipation identity `E'(r) = -((N - 1) / r) y'(r)²` for `r > 0`. -/
theorem hasDerivAt_radialShootEnergy {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialShootEnergy p γ κ (radialShootSol N p γ κ y₀))
      (-(((N : ℝ) - 1) / r) * (deriv (radialShootSol N p γ κ y₀) r) ^ 2) r := by
  let y := radialShootSol N p γ κ y₀
  have hy_c1 : ContDiff ℝ 1 y := (contDiff_two_radialShootSol hN hp hγ hκ y₀).of_le one_le_two
  have hdy_c1 := contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀
  have hdy : HasDerivAt y (deriv y r) r := (hy_c1.differentiable one_ne_zero r).hasDerivAt
  have hd2y : HasDerivAt (deriv y) (deriv (deriv y) r) r :=
    (hdy_c1.differentiable one_ne_zero r).hasDerivAt
  have hd1 : HasDerivAt (fun s ↦ (deriv y s) ^ 2 / 2) (deriv y r * deriv (deriv y) r) r :=
    ((hd2y.pow 2).div_const 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s ↦ γ * (y s) ^ 2 / 2) (γ * y r * deriv y r) r :=
    (((hdy.pow 2).const_mul γ).div_const 2).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun s ↦ κ * |y s| ^ (p + 1) / (p + 1))
      (κ * powerNonlin p (y r) * deriv y r) r := by
    have hp_d := (hasDerivAt_abs_rpow_div hp (s := y r)).comp r hdy
    exact ((hp_d.const_mul κ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)
  have hode := radialShootSol_ode hN hp hγ hκ y₀ hr
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  change (deriv y r * deriv (deriv y) r + γ * y r * deriv y r) +
      κ * powerNonlin p (y r) * deriv y r =
    -(((N : ℝ) - 1) / r) * (deriv y r) ^ 2
  linear_combination deriv y r * hode

/-- The radial shooting energy is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_radialShootEnergy {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    AntitoneOn (radialShootEnergy p γ κ (radialShootSol N p γ κ y₀)) (Ici 0) := by
  let y := radialShootSol N p γ κ y₀
  have hy_cont : Continuous y := (contDiff_two_radialShootSol hN hp hγ hκ y₀).continuous
  have hdy_cont : Continuous (deriv y) :=
    (contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀).continuous
  have hp_cont : Continuous (fun s : ℝ ↦ |s| ^ (p + 1) / (p + 1)) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
  have hE_cont : Continuous (radialShootEnergy p γ κ y) := by
    have hc : Continuous (fun r ↦ (deriv y r) ^ 2 / 2 + γ * (y r) ^ 2 / 2 +
        κ * (|y r| ^ (p + 1) / (p + 1))) :=
      (((hdy_cont.pow 2).div_const 2).add (((hy_cont.pow 2).const_mul γ).div_const 2)).add
        ((continuous_const (y := κ)).mul (hp_cont.comp hy_cont))
    exact hc.congr fun r ↦ by dsimp [radialShootEnergy]; ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r ↦ -(((N : ℝ) - 1) / r) * (deriv y r) ^ 2) (convex_Ici (0 : ℝ))
    hE_cont.continuousOn (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · rw [interior_Ici] at hr
    exact (hasDerivAt_radialShootEnergy hN hp hγ hκ y₀ hr).hasDerivWithinAt
  · rw [interior_Ici] at hr
    have hN1 : 0 ≤ (N : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith
    have hnonneg : 0 ≤ ((N : ℝ) - 1) / r * (deriv y r) ^ 2 :=
      mul_nonneg (div_nonneg hN1 hr.le) (sq_nonneg _)
    linarith

/-- Energy bound `E(r) ≤ E(0)` for all `r ≥ 0`. -/
theorem radialShootEnergy_le_init {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radialShootEnergy p γ κ (radialShootSol N p γ κ y₀) r ≤
      radialShootEnergy p γ κ (radialShootSol N p γ κ y₀) 0 :=
  antitoneOn_radialShootEnergy hN hp hγ hκ y₀ (le_rfl : (0 : ℝ) ∈ Ici 0) hr hr

/-- Uniform amplitude bound `|radialShootSol N p γ κ y₀ r| ≤ |y₀|` for all `r ∈ ℝ`. -/
theorem abs_radialShootSol_le_init {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ r : ℝ) :
    |radialShootSol N p γ κ y₀ r| ≤ |y₀| := by
  let y := radialShootSol N p γ κ y₀
  let a : ℝ := |y (|r|)|
  have hy_abs_eq : y (|r|) = y r := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg hr]; exact even_radialShootSol hN hp hγ hκ y₀ r
  change |y r| ≤ |y₀|
  rw [← hy_abs_eq]
  change a ≤ |y₀|
  have hle := radialShootEnergy_le_init hN hp hγ hκ y₀ (abs_nonneg r)
  rw [radialShootEnergy_radialShootSol_zero hN hp hγ hκ y₀, radialShootEnergy_def] at hle
  have hkin : 0 ≤ (deriv y (|r|)) ^ 2 / 2 := by positivity
  have hpot_le : γ * a ^ 2 / 2 + κ * a ^ (p + 1) / (p + 1) ≤
      γ * |y₀| ^ 2 / 2 + κ * |y₀| ^ (p + 1) / (p + 1) := by
    dsimp [a, y] at hle ⊢
    rw [sq_abs, sq_abs]
    linarith
  by_contra! hgt
  have hsq_lt : |y₀| ^ 2 < a ^ 2 :=
    pow_lt_pow_left₀ hgt (abs_nonneg y₀) (by decide)
  have hrpow_le : |y₀| ^ (p + 1) ≤ a ^ (p + 1) :=
    Real.rpow_le_rpow (abs_nonneg y₀) hgt.le (by linarith)
  have hterm1 : γ * |y₀| ^ 2 / 2 < γ * a ^ 2 / 2 := by nlinarith
  have hterm2 : κ * |y₀| ^ (p + 1) / (p + 1) ≤ κ * a ^ (p + 1) / (p + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hκ) (by linarith)
  linarith

/-- Uniform first-derivative bound on `ℝ` derived from initial mechanical energy. -/
theorem abs_deriv_radialShootSol_le {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ r : ℝ) :
    |deriv (radialShootSol N p γ κ y₀) r| ≤
      √(γ * y₀ ^ 2 + 2 * κ * |y₀| ^ (p + 1) / (p + 1)) := by
  let y := radialShootSol N p γ κ y₀
  have hdy_abs_eq : |deriv y (|r|)| = |deriv y r| := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · dsimp [y]; rw [abs_of_neg hr, deriv_radialShootSol_neg hN hp hγ hκ y₀ r, abs_neg]
  rw [← hdy_abs_eq]
  have hle := radialShootEnergy_le_init hN hp hγ hκ y₀ (abs_nonneg r)
  rw [radialShootEnergy_radialShootSol_zero hN hp hγ hκ y₀, radialShootEnergy_def] at hle
  have h1 : 0 ≤ γ * (y (|r|)) ^ 2 / 2 := by positivity
  have h2 : 0 ≤ κ * |y (|r|)| ^ (p + 1) / (p + 1) := by positivity
  have hsq : (deriv y (|r|)) ^ 2 ≤ γ * y₀ ^ 2 + 2 * κ * |y₀| ^ (p + 1) / (p + 1) := by
    dsimp [y] at hle h1 h2 ⊢
    have hhalf : (deriv (radialShootSol N p γ κ y₀) (|r|)) ^ 2 / 2 ≤
        γ * y₀ ^ 2 / 2 + κ * |y₀| ^ (p + 1) / (p + 1) := by linarith
    linarith [show 2 * (κ * |y₀| ^ (p + 1) / (p + 1)) = 2 * κ * |y₀| ^ (p + 1) / (p + 1) by ring]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ### 2. Interior Cauchy Uniqueness and Simplicity of Positive Zeros -/

/-- For zero initial amplitude `y₀ = 0`, `radialShootSol N p γ κ 0` vanishes identically. -/
theorem radialShootSol_zero_init {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) :
    radialShootSol N p γ κ 0 = 0 := by
  symm
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp hγ hκ (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨contDiff_const, fun _ ↦ rfl, rfl, fun r _ ↦ ?_⟩
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := funext fun _ ↦ deriv_const _ (0 : ℝ)
  simp [hd0]

/-- Interior Cauchy uniqueness at a positive radius `r₀ > 0`: if `y(r₀) = 0` and `y'(r₀) = 0`,
then `y₀ = 0`. -/
theorem eq_zero_of_radialShootSol_cauchy_pos {N : ℕ} {p γ κ y₀ r₀ : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hr₀ : 0 < r₀)
    (hy : radialShootSol N p γ κ y₀ r₀ = 0)
    (hdy : deriv (radialShootSol N p γ κ y₀) r₀ = 0) :
    y₀ = 0 := by
  let y := radialShootSol N p γ κ y₀
  have hy_c2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hy_c1 : ContDiff ℝ 1 y := hy_c2.of_le one_le_two
  have hdy_c1 := contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀
  have hzero_Ioo : ∀ a ∈ Ioo 0 r₀, y a = 0 := by
    intro a ha
    let f : ℝ → ℝ × ℝ := fun r ↦ (y r, deriv y r)
    let f' : ℝ → ℝ × ℝ := fun r ↦ (deriv y r, deriv (deriv y) r)
    have hf_cont : ContinuousOn f (Icc a r₀) :=
      (hy_c1.continuous.prodMk hdy_c1.continuous).continuousOn
    have hf_deriv : ∀ r ∈ Ioo a r₀, HasDerivAt f (f' r) r := fun r _ ↦
      (hy_c1.differentiable one_ne_zero r).hasDerivAt.prodMk
        ((hdy_c1.differentiable one_ne_zero r).hasDerivAt)
    have hinit : ‖f r₀‖ ≤ 0 := by simp [f, y, hy, hdy]
    have hN1 : 0 ≤ (N : ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith
    let C₀ : ℝ := ((N : ℝ) - 1) / a + γ + κ * |y₀| ^ (p - 1)
    let K : ℝ := max 1 C₀
    have hK_ge_one : 1 ≤ K := le_max_left _ _
    have hK_ge_C₀ : C₀ ≤ K := le_max_right _ _
    have hbd : ∀ r ∈ Ioo a r₀, ‖f' r‖ ≤ K * ‖f r‖ + 0 := by
      intro r hr
      rw [add_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hy_le_norm : |y r| ≤ ‖f r‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have hdy_le_norm : |deriv y r| ≤ ‖f r‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      refine max_le ?_ ?_
      · calc
          |deriv y r| ≤ 1 * ‖f r‖ := by linarith
          _ ≤ K * ‖f r‖ := mul_le_mul_of_nonneg_right hK_ge_one (norm_nonneg _)
      · have hr_pos : 0 < r := ha.1.trans hr.1
        have hode := radialShootSol_ode hN hp hγ hκ y₀ hr_pos
        have hd2_eq : deriv (deriv y) r =
            -(((N : ℝ) - 1) / r * deriv y r + γ * y r + κ * powerNonlin p (y r)) := by
          dsimp [y]; linarith
        dsimp [f']
        rw [hd2_eq, abs_neg]
        have htri : |((N : ℝ) - 1) / r * deriv y r + γ * y r + κ * powerNonlin p (y r)| ≤
            |((N : ℝ) - 1) / r * deriv y r| + |γ * y r| + |κ * powerNonlin p (y r)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have ht1 : |((N : ℝ) - 1) / r * deriv y r| ≤ (((N : ℝ) - 1) / a) * ‖f r‖ := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hN1 hr_pos.le)]
          exact mul_le_mul (div_le_div_of_nonneg_left hN1 ha.1 hr.1.le) hdy_le_norm
            (abs_nonneg _) (div_nonneg hN1 ha.1.le)
        have ht2 : |γ * y r| ≤ γ * ‖f r‖ := by
          rw [abs_mul, abs_of_pos hγ]
          exact mul_le_mul_of_nonneg_left hy_le_norm hγ.le
        have ht3 : |κ * powerNonlin p (y r)| ≤ (κ * |y₀| ^ (p - 1)) * ‖f r‖ := by
          rw [powerNonlin_def, abs_mul, abs_mul, abs_of_nonneg hκ,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          have hrpow : |y r| ^ (p - 1) ≤ |y₀| ^ (p - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_radialShootSol_le_init hN hp hγ hκ y₀ r)
              (by linarith)
          calc
            κ * (|y r| ^ (p - 1) * |y r|) = (κ * |y r| ^ (p - 1)) * |y r| := by ring
            _ ≤ (κ * |y₀| ^ (p - 1)) * ‖f r‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrpow hκ) hy_le_norm (abs_nonneg _)
                  (mul_nonneg hκ (Real.rpow_nonneg (abs_nonneg _) _))
        calc
          |((N : ℝ) - 1) / r * deriv y r + γ * y r + κ * powerNonlin p (y r)|
            ≤ (((N : ℝ) - 1) / a) * ‖f r‖ + γ * ‖f r‖ + (κ * |y₀| ^ (p - 1)) * ‖f r‖ :=
              htri.trans (add_le_add (add_le_add ht1 ht2) ht3)
          _ = C₀ * ‖f r‖ := by dsimp [C₀]; ring
          _ ≤ K * ‖f r‖ := mul_le_mul_of_nonneg_right hK_ge_C₀ (norm_nonneg _)
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ⟨ha.2.le, le_rfl⟩ hf_cont
      hf_deriv hinit hbd a ⟨le_rfl, ha.2.le⟩
    rw [gronwallBound_ε0_δ0] at hgron
    exact congrArg Prod.fst (norm_le_zero_iff.mp hgron)
  have hcl : (0 : ℝ) ∈ closure (Ioo 0 r₀) := by
    rw [closure_Ioo hr₀.ne]; exact ⟨le_rfl, hr₀.le⟩
  have : (𝓝[Ioo 0 r₀] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have ht1 : Tendsto y (𝓝[Ioo 0 r₀] 0) (𝓝 y₀) := by
    have h0 := (hy_c1.continuous.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo 0 r₀))
    rwa [show y 0 = y₀ from radialShootSol_zero hN hp hγ hκ y₀] at h0
  have ht2 : Tendsto y (𝓝[Ioo 0 r₀] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun a ha ↦ (hzero_Ioo a ha).symm)
  exact tendsto_nhds_unique ht1 ht2

/-- For `y₀ ≠ 0`, `y(r)` and `y'(r)` never vanish simultaneously at any `r > 0`. -/
theorem radialShootSol_ne_zero_or_deriv_ne_zero {N : ℕ} {p γ κ y₀ r : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hy₀ : y₀ ≠ 0) (hr : 0 < r) :
    radialShootSol N p γ κ y₀ r ≠ 0 ∨ deriv (radialShootSol N p γ κ y₀) r ≠ 0 := by
  by_contra! h
  exact hy₀ (eq_zero_of_radialShootSol_cauchy_pos hN hp hγ hκ hr h.1 h.2)

/-- Every positive zero of a nontrivial radial shooting solution (`y₀ ≠ 0`) is simple. -/
theorem deriv_radialShootSol_ne_zero_of_eq_zero {N : ℕ} {p γ κ y₀ r : ℝ}
    (hN : 3 ≤ N) (hp : 1 < p) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hy₀ : y₀ ≠ 0) (hr : 0 < r)
    (hz : radialShootSol N p γ κ y₀ r = 0) :
    deriv (radialShootSol N p γ κ y₀) r ≠ 0 :=
  fun hdz ↦ hy₀ (eq_zero_of_radialShootSol_cauchy_pos hN hp hγ hκ hr hz hdz)

/-! ### 3. Sign, Spatial, and Amplitude Scaling Laws -/

/-- Sign symmetry `radialShootSol N p γ κ (-y₀) = -radialShootSol N p γ κ y₀`. -/
theorem radialShootSol_neg_init {N : ℕ} {p γ κ : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (y₀ : ℝ) :
    radialShootSol N p γ κ (-y₀) = -radialShootSol N p γ κ y₀ := by
  let y := radialShootSol N p γ κ y₀
  have hy2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hy1 : ContDiff ℝ 1 y := hy2.of_le one_le_two
  have hdy_c1 := contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀
  symm
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp hγ hκ (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨hy2.neg, fun r ↦ by dsimp [y]; simp [even_radialShootSol hN hp hγ hκ y₀ r],
    by dsimp [y]; simp [radialShootSol_zero hN hp hγ hκ y₀], fun r hr ↦ ?_⟩
  have hdy_eq : deriv (-y) = -deriv y :=
    funext fun s ↦ ((hy1.differentiable one_ne_zero s).hasDerivAt.neg).deriv
  have hd2_eq : deriv (deriv (-y)) r = -deriv (deriv y) r := by
    rw [hdy_eq]
    exact ((hdy_c1.differentiable one_ne_zero r).hasDerivAt.neg).deriv
  rw [hd2_eq, hdy_eq]
  simp only [Pi.neg_apply, powerNonlin_neg]
  dsimp [y]
  linarith [radialShootSol_ode hN hp hγ hκ y₀ hr]

/-- Spatial dilation `r ↦ y(c r)` (`c > 0`) scales `(γ, κ)` to `(c² γ, c² κ)`. -/
theorem radialShootSol_mul_r {N : ℕ} {p γ κ c : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hc : 0 < c) (y₀ : ℝ) :
    (fun r ↦ radialShootSol N p γ κ y₀ (c * r)) =
      radialShootSol N p (c ^ 2 * γ) (c ^ 2 * κ) y₀ := by
  let y := radialShootSol N p γ κ y₀
  let w : ℝ → ℝ := fun r ↦ y (c * r)
  have hy2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hy1 : ContDiff ℝ 1 y := hy2.of_le one_le_two
  have hdy_c1 := contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp (mul_pos (sq_pos_of_pos hc) hγ)
    (mul_nonneg (sq_nonneg c) hκ) (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨hy2.comp (contDiff_const.mul contDiff_id), ?_, ?_, fun r hr ↦ ?_⟩
  · intro r
    dsimp [w, y]
    rw [mul_neg, even_radialShootSol hN hp hγ hκ y₀ (c * r)]
  · simp [radialShootSol_zero hN hp hγ hκ y₀]
  · have hdw : deriv w = fun s ↦ c * deriv y (c * s) := funext fun s ↦ by
      have hd : HasDerivAt w (c * deriv y (c * s)) s :=
        ((hy1.differentiable one_ne_zero (c * s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)
      exact hd.deriv
    have hd2w : deriv (deriv w) r = c ^ 2 * deriv (deriv y) (c * r) := by
      rw [hdw]
      have hd_in := (hdy_c1.differentiable one_ne_zero (c * r)).hasDerivAt.comp r
        ((hasDerivAt_id r).const_mul c)
      have hd2 : HasDerivAt (fun s ↦ c * deriv y (c * s)) (c ^ 2 * deriv (deriv y) (c * r)) r :=
        (hd_in.const_mul c).congr_deriv (by ring)
      exact hd2.deriv
    have hode := radialShootSol_ode hN hp hγ hκ y₀ (mul_pos hc hr)
    have hdrift : ((N : ℝ) - 1) / r * (c * deriv y (c * r)) =
        c ^ 2 * (((N : ℝ) - 1) / (c * r) * deriv y (c * r)) := by
      have hc_ne : c ≠ 0 := hc.ne'
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp
    rw [hd2w, hdw, hdrift]
    dsimp [w, y] at hode ⊢
    linear_combination c ^ 2 * hode

/-- Spatial rescaling `s ↦ y(s / c)` (`c > 0`) scales `(γ, κ)` to `(γ / c², κ / c²)`. -/
theorem radialShootSol_scale_r {N : ℕ} {p γ κ c : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hc : 0 < c) (y₀ : ℝ) :
    (fun s ↦ radialShootSol N p γ κ y₀ (s / c)) =
      radialShootSol N p (γ / c ^ 2) (κ / c ^ 2) y₀ := by
  have hmul := radialShootSol_mul_r hN hp hγ hκ (inv_pos.mpr hc) y₀
  have h1 : (fun s ↦ radialShootSol N p γ κ y₀ (s / c)) =
      fun s ↦ radialShootSol N p γ κ y₀ (c⁻¹ * s) := by
    ext s; rw [div_eq_inv_mul]
  have h2 : c⁻¹ ^ 2 * γ = γ / c ^ 2 := by rw [inv_pow, div_eq_inv_mul]
  have h3 : c⁻¹ ^ 2 * κ = κ / c ^ 2 := by rw [inv_pow, div_eq_inv_mul]
  rw [h1, hmul, h2, h3]

/-- Amplitude scaling `r ↦ c * y(r)` (`c > 0`) scales `(κ, y₀)` to `(κ / c^(p - 1), c * y₀)`. -/
theorem radialShootSol_mul_amp {N : ℕ} {p γ κ c : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hc : 0 < c) (y₀ : ℝ) :
    (fun r ↦ c * radialShootSol N p γ κ y₀ r) =
      radialShootSol N p γ (κ / c ^ (p - 1)) (c * y₀) := by
  let y := radialShootSol N p γ κ y₀
  let w : ℝ → ℝ := fun r ↦ c * y r
  have hy2 := contDiff_two_radialShootSol hN hp hγ hκ y₀
  have hy1 : ContDiff ℝ 1 y := hy2.of_le one_le_two
  have hdy_c1 := contDiff_one_deriv_radialShootSol hN hp hγ hκ y₀
  have hκ' : 0 ≤ κ / c ^ (p - 1) := div_nonneg hκ (Real.rpow_nonneg hc.le _)
  refine eq_radialShootSol_of_isGlobalRadialShootSol hN hp hγ hκ'
    (isGlobalRadialShootSol_iff.mpr ?_)
  refine ⟨contDiff_const.mul hy2,
    fun r ↦ by dsimp [w, y]; rw [even_radialShootSol hN hp hγ hκ y₀ r],
    by simp [radialShootSol_zero hN hp hγ hκ y₀], fun r hr ↦ ?_⟩
  have hdw : deriv w = fun s ↦ c * deriv y s :=
    funext fun s ↦ ((hy1.differentiable one_ne_zero s).hasDerivAt.const_mul c).deriv
  have hd2w : deriv (deriv w) r = c * deriv (deriv y) r := by
    rw [hdw]
    exact ((hdy_c1.differentiable one_ne_zero r).hasDerivAt.const_mul c).deriv
  have hpow_c : c ^ p = c ^ (p - 1) * c := by
    rw [← Real.rpow_add_one hc.ne']
    ring_nf
  have hcp_ne : c ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hnonlin : κ / c ^ (p - 1) * powerNonlin p (w r) = c * (κ * powerNonlin p (y r)) := by
    dsimp [w]
    rw [powerNonlin_mul_nonneg hp hc.le, hpow_c]
    field_simp
  have hode := radialShootSol_ode hN hp hγ hκ y₀ hr
  rw [hd2w, hdw, hnonlin]
  dsimp [w, y] at hode ⊢
  linear_combination c * hode

/-- Amplitude normalization `s ↦ y_A(s) / A` (`A > 0`) scales `(κ, A)` to `(κ * A^(p - 1), 1)`. -/
theorem radialShootSol_div_pos {N : ℕ} {p γ κ A : ℝ} (hN : 3 ≤ N) (hp : 1 < p)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hA : 0 < A) :
    (fun s ↦ radialShootSol N p γ κ A s / A) =
      radialShootSol N p γ (κ * A ^ (p - 1)) 1 := by
  have hmul := radialShootSol_mul_amp hN hp hγ hκ (inv_pos.mpr hA) A
  have h1 : (fun s ↦ radialShootSol N p γ κ A s / A) =
      fun s ↦ A⁻¹ * radialShootSol N p γ κ A s := by
    ext s; rw [div_eq_inv_mul]
  have h2 : κ / A⁻¹ ^ (p - 1) = κ * A ^ (p - 1) := by
    rw [Real.inv_rpow hA.le, div_inv_eq_mul]
  have h3 : A⁻¹ * A = 1 := inv_mul_cancel₀ hA.ne'
  rw [h1, hmul, h2, h3]

/-! ### 4. Locally Uniform `C¹` Continuous Parameter Dependence -/

/-- Locally uniform `C¹([0, L])` continuous dependence of `radialShootSol N p (Γ i) (K i) (Y₀ i)`
with respect to `(Γ i, K i, Y₀ i) → (γ₀, κ₀, y₀)` (`γ₀ > 0`, `κ₀ ≥ 0`, `K i ≥ 0` eventually). -/
theorem tendstoUniformlyOn_radialShootSol_c1 {ι : Type*} {l : Filter ι} {N : ℕ}
    {p γ₀ κ₀ y₀ : ℝ} (hN : 3 ≤ N) (hp : 1 < p) (hγ₀ : 0 < γ₀) (hκ₀ : 0 ≤ κ₀)
    {Γ K Y₀ : ι → ℝ} (hΓ : Tendsto Γ l (𝓝 γ₀)) (hK : Tendsto K l (𝓝 κ₀))
    (hY₀ : Tendsto Y₀ l (𝓝 y₀)) (hK_nonneg : ∀ᶠ i in l, 0 ≤ K i) {L : ℝ} (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun i r ↦ radialShootSol N p (Γ i) (K i) (Y₀ i) r)
      (radialShootSol N p γ₀ κ₀ y₀) l (Icc 0 L) ∧
    TendstoUniformlyOn (fun i r ↦ deriv (radialShootSol N p (Γ i) (K i) (Y₀ i)) r)
      (deriv (radialShootSol N p γ₀ κ₀ y₀)) l (Icc 0 L) := by
  let B : ℝ := |y₀| + 1
  have hB : 0 ≤ B := by positivity
  let C : ℝ := γ₀ + κ₀ * p * B ^ (p - 1)
  let η : ι → ℝ := fun i ↦ |Γ i - γ₀| * B + |K i - κ₀| * B ^ p
  let ε_i : ι → ℝ := fun i ↦ |Y₀ i - y₀| + L ^ 2 * η i
  let b_i : ι → ℝ := fun i ↦ ε_i i * L * Real.exp (C * L ^ 2)
  have ht_Γ : Tendsto (fun i ↦ |Γ i - γ₀|) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hΓ)
  have ht_K : Tendsto (fun i ↦ |K i - κ₀|) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hK)
  have ht_Y : Tendsto (fun i ↦ |Y₀ i - y₀|) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hY₀)
  have ht_η : Tendsto η l (𝓝 0) := by
    simpa [η] using (ht_Γ.mul_const B).add (ht_K.mul_const (B ^ p))
  have ht_ε : Tendsto ε_i l (𝓝 0) := by
    simpa [ε_i] using ht_Y.add (tendsto_const_nhds.mul ht_η)
  have ht_b : Tendsto b_i l (𝓝 0) := by
    simpa [b_i] using (ht_ε.mul_const L).mul_const (Real.exp (C * L ^ 2))
  have ht_ub₀ : Tendsto (fun i ↦ ε_i i + C * L * b_i i) l (𝓝 0) := by
    simpa using ht_ε.add (tendsto_const_nhds.mul ht_b)
  have ht_ub₁ : Tendsto (fun i ↦ L * η i + C * b_i i) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ht_η).add (tendsto_const_nhds.mul ht_b)
  have hev_Γ : ∀ᶠ i in l, 0 < Γ i := hΓ.eventually (lt_mem_nhds hγ₀)
  have hev_Y : ∀ᶠ i in l, |Y₀ i| ≤ B := by
    filter_upwards [ht_Y.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have htri : |Y₀ i| ≤ |Y₀ i - y₀| + |y₀| := by
      simpa using abs_add_le (Y₀ i - y₀) y₀
    dsimp [B]
    linarith
  have hev_stab : ∀ᶠ i in l,
      (∀ s ∈ Icc 0 L,
        |radialShootSol N p (Γ i) (K i) (Y₀ i) s - radialShootSol N p γ₀ κ₀ y₀ s| ≤
          ε_i i + C * L * b_i i) ∧
      (∀ s ∈ Icc 0 L,
        |deriv (radialShootSol N p (Γ i) (K i) (Y₀ i)) s -
            deriv (radialShootSol N p γ₀ κ₀ y₀) s| ≤
          L * η i + C * b_i i) := by
    filter_upwards [hev_Γ, hK_nonneg, hev_Y] with i hΓi hKi hYi
    exact radialShootSol_stability_on_Icc hN hp hΓi hKi hγ₀ hκ₀ hL hB
      (fun τ _ ↦ (abs_radialShootSol_le_init hN hp hΓi hKi (Y₀ i) τ).trans hYi)
      (fun τ _ ↦ (abs_radialShootSol_le_init hN hp hγ₀ hκ₀ y₀ τ).trans (by dsimp [B]; linarith))
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_⟩
  · filter_upwards [hev_stab, ht_ub₀.eventually (gt_mem_nhds hδ)] with i hst hlt s hs
    rw [Real.dist_eq, abs_sub_comm]
    exact (hst.1 s hs).trans_lt hlt
  · filter_upwards [hev_stab, ht_ub₁.eventually (gt_mem_nhds hδ)] with i hst hlt s hs
    rw [Real.dist_eq, abs_sub_comm]
    exact (hst.2 s hs).trans_lt hlt

end Papers.arxiv_2610_04935
