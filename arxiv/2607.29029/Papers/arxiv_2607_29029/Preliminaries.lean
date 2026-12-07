module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Preliminaries and Riemann Solutions for Nonautonomous Langmuir Chromatography

This module develops the analytical foundations, characteristic eigenstructure, elementary wave
curves, Rankine–Hugoniot jump relations, initial data, and explicit Riemann solutions for the
nonautonomous two-component chromatography system of Langmuir isotherm under standard Lean
axioms.

Given a continuous logarithmic capacity rate `σ : ℝ → ℝ`, the time-dependent damping factor
`h(t) = exp(-∫_0^t σ(s) ds)` and rescaled time `Λ(t) = ∫_0^t h(s)⁻¹ ds` transform the
nonautonomous balance system into an autonomous conservative system in `(V, W) = (v / h, w / h)`
with respect to `(x, Λ(t))`. We establish strict hyperbolicity and genuine nonlinearity of the
first characteristic field for `V > 0`, linear degeneracy of the second characteristic field,
pointwise PDE satisfaction inside 1-rarefaction fans, Rankine–Hugoniot identities across 1-shocks,
2-contact discontinuities, and delta shocks, and the global Riemann solution formulas together
with measurability, nonnegativity, and compact-set uniform bounds.

## Main declarations

* `Papers.arxiv_2607_29029.dampingFactor`, `Papers.arxiv_2607_29029.rescaledTime`:
  the damping factor `h(t) = exp(-∫_0^t σ(s) ds)` and rescaled time `Λ(t) = ∫_0^t h(s)⁻¹ ds`.
* `Papers.arxiv_2607_29029.langmuirFluxV`, `Papers.arxiv_2607_29029.langmuirFluxW`,
  `Papers.arxiv_2607_29029.auxFluxV`, `Papers.arxiv_2607_29029.auxFluxW`:
  physical and rescaled Langmuir isotherm fluxes and smooth PDE equivalence
  `Papers.arxiv_2607_29029.classicalBalance_iff_auxConservative`.
* `Papers.arxiv_2607_29029.auxJacobian`, `Papers.arxiv_2607_29029.charSpeed1`,
  `Papers.arxiv_2607_29029.charSpeed2`, `Papers.arxiv_2607_29029.rightEigvec1`,
  `Papers.arxiv_2607_29029.rightEigvec2`: quasilinear matrix, characteristic speeds, right
  eigenvectors, strict hyperbolicity, genuine nonlinearity, and linear degeneracy.
* `Papers.arxiv_2607_29029.charCurve1`, `Papers.arxiv_2607_29029.shockCurve1`,
  `Papers.arxiv_2607_29029.contactCurve2`, `Papers.arxiv_2607_29029.rarefactionStateV`:
  elementary wave trajectories, rarefaction profile, pointwise PDE derivatives, and
  Rankine–Hugoniot jump identities.
* `Papers.arxiv_2607_29029.riemannInitV`, `Papers.arxiv_2607_29029.riemannInitW`,
  `Papers.arxiv_2607_29029.perturbedInitV`, `Papers.arxiv_2607_29029.perturbedInitW`:
  piecewise constant Riemann and three-state perturbed Riemann initial data.
* `Papers.arxiv_2607_29029.riemannSolV`, `Papers.arxiv_2607_29029.riemannSolWReg`,
  `Papers.arxiv_2607_29029.riemannDeltaWeight`: exact Riemann solution components covering
  `R₁ + J₂`, `J₂`, `S₁ + J₂`, and nonclassical delta-shock waves `δS`.

## Source correspondence

* Eq. (1) — `langmuirFluxV`, `langmuirFluxW`, `dampingFactor`,
  `classicalBalance_iff_auxConservative`.
* Eq. (2) — `perturbedInitV`, `perturbedInitW`.
* Section 2 — rescaled time `rescaledTime`, eigenstructure `auxJacobian`, `charSpeed1`,
  `charSpeed2`, `rightEigvec1`, `rightEigvec2`, and elementary wave curves.
* Eq. (3) — `auxFluxV`, `auxFluxW`, `classicalBalance_iff_auxConservative`,
  `auxConservative_iff_quasilinear`.
* 1-shock `S₁` (`main.tex`, line 178) — `shockCurve1`, `hasDerivAt_shockCurve1_rescaledTime`,
  `rankineHugoniot_auxFluxV`, `rankineHugoniot_auxFluxW_shock`.
* 2-contact discontinuity `J₂` (`main.tex`, line 187) — `contactCurve2`,
  `hasDerivAt_contactCurve2_rescaledTime`, `rankineHugoniot_auxFluxW_contact`.
* Eq. (4) — `riemannInitV`, `riemannInitW`.
* Eq. (5) — `riemannSolV`, `riemannSolWReg`, `riemannSolV_of_shock_left`,
  `riemannSolWReg_of_shock_mid`, `riemannSolWReg_of_shock_right`.
* delta-shock Riemann solution (`main.tex`, line 227) — `riemannSolV`, `riemannSolWReg`,
  `riemannDeltaWeight`, `riemannSolV_on_deltaShock`, `rankineHugoniot_deltaShock_w`,
  `hasDerivAt_riemannDeltaWeight_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29029

/-! ### Damping factor and rescaled time -/

/-- Time-dependent damping factor `h(t) = exp(-∫ s in 0..t, σ s)` associated with `σ`. -/
noncomputable def dampingFactor (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, σ s)

theorem dampingFactor_def (σ : ℝ → ℝ) (t : ℝ) :
    dampingFactor σ t = Real.exp (-∫ s in (0 : ℝ)..t, σ s) := by rfl

@[simp] theorem dampingFactor_zero (σ : ℝ → ℝ) : dampingFactor σ 0 = 1 := by simp [dampingFactor]

/-- The damping factor `h(t)` is strictly positive for all `t : ℝ`. -/
theorem dampingFactor_pos (σ : ℝ → ℝ) (t : ℝ) : 0 < dampingFactor σ t := Real.exp_pos _

/-- The damping factor `h(t)` is nonnegative for all `t : ℝ`. -/
theorem dampingFactor_nonneg (σ : ℝ → ℝ) (t : ℝ) : 0 ≤ dampingFactor σ t :=
  (dampingFactor_pos σ t).le

/-- The damping factor `h(t)` is nonzero for all `t : ℝ`. -/
theorem dampingFactor_ne_zero (σ : ℝ → ℝ) (t : ℝ) : dampingFactor σ t ≠ 0 :=
  (dampingFactor_pos σ t).ne'

/-- The reciprocal `(h(t))⁻¹` equals `exp(∫ s in 0..t, σ s)`. -/
theorem inv_dampingFactor_eq_exp (σ : ℝ → ℝ) (t : ℝ) :
    (dampingFactor σ t)⁻¹ = Real.exp (∫ s in (0 : ℝ)..t, σ s) := by
  rw [dampingFactor, ← Real.exp_neg, neg_neg]

/-- The reciprocal `(h(t))⁻¹` is strictly positive for all `t : ℝ`. -/
theorem inv_dampingFactor_pos (σ : ℝ → ℝ) (t : ℝ) : 0 < (dampingFactor σ t)⁻¹ :=
  inv_pos.mpr (dampingFactor_pos σ t)

/-- For continuous `σ`, `dampingFactor σ` satisfies `h'(t) = -σ(t) h(t)` for all `t : ℝ`. -/
theorem hasDerivAt_dampingFactor {σ : ℝ → ℝ} (hσ : Continuous σ) (t : ℝ) :
    HasDerivAt (dampingFactor σ) (-σ t * dampingFactor σ t) t := by
  have hint : HasDerivAt (fun u ↦ -∫ s in (0 : ℝ)..u, σ s) (-σ t) t :=
    (hσ.integral_hasStrictDerivAt 0 t).hasDerivAt.neg
  have hexp : HasDerivAt (dampingFactor σ)
      (Real.exp (-∫ s in (0 : ℝ)..t, σ s) * -σ t) t := HasDerivAt.exp hint
  exact hexp.congr_deriv (by rw [dampingFactor]; ring)

/-- Derivative formula `deriv (dampingFactor σ) t = -σ t * dampingFactor σ t`. -/
theorem deriv_dampingFactor {σ : ℝ → ℝ} (hσ : Continuous σ) (t : ℝ) :
    deriv (dampingFactor σ) t = -σ t * dampingFactor σ t :=
  (hasDerivAt_dampingFactor hσ t).deriv

/-- For continuous `σ`, `dampingFactor σ` is continuous on `ℝ`. -/
theorem continuous_dampingFactor {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (dampingFactor σ) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_dampingFactor hσ t).differentiableAt

/-- For continuous `σ`, the reciprocal `(dampingFactor σ)⁻¹` has derivative `σ(t) h(t)⁻¹`. -/
theorem hasDerivAt_inv_dampingFactor {σ : ℝ → ℝ} (hσ : Continuous σ) (t : ℝ) :
    HasDerivAt (fun s ↦ (dampingFactor σ s)⁻¹) (σ t * (dampingFactor σ t)⁻¹) t := by
  have hd := HasDerivAt.fun_inv (hasDerivAt_dampingFactor hσ t) (dampingFactor_ne_zero σ t)
  have hne := dampingFactor_ne_zero σ t
  exact hd.congr_deriv (by field_simp)

/-- If `σ` is continuous and nonnegative on `[0, ∞)`, then `dampingFactor σ t ≤ 1` for `0 ≤ t`. -/
theorem dampingFactor_le_one_of_nonneg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_nn : ∀ s ≥ 0, 0 ≤ σ s) {t : ℝ} (ht : 0 ≤ t) : dampingFactor σ t ≤ 1 := by
  have hcont : Continuous (fun s ↦ -σ s * dampingFactor σ s) :=
    hσ.neg.mul (continuous_dampingFactor hσ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_dampingFactor hσ s) (hcont.intervalIntegrable 0 t)
  have hnonpos : ∫ s in (0 : ℝ)..t, (-σ s * dampingFactor σ s) ≤ 0 := by
    simp only [neg_mul, intervalIntegral.integral_neg, Left.neg_nonpos_iff]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (hσ_nn s hs.1) (dampingFactor_nonneg σ s)
  rw [dampingFactor_zero] at hftc
  linarith

/-- If `σ` is continuous and nonnegative on `[0, ∞)`, then `1 ≤ (dampingFactor σ t)⁻¹` for
`0 ≤ t`. -/
theorem one_le_inv_dampingFactor_of_nonneg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_nn : ∀ s ≥ 0, 0 ≤ σ s) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ (dampingFactor σ t)⁻¹ :=
  (one_le_inv₀ (dampingFactor_pos σ t)).mpr (dampingFactor_le_one_of_nonneg hσ hσ_nn ht)

/-- Rescaled time variable `Λ(t) = ∫ s in 0..t, (h(s))⁻¹`. -/
noncomputable def rescaledTime (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (dampingFactor σ s)⁻¹

theorem rescaledTime_def (σ : ℝ → ℝ) (t : ℝ) :
    rescaledTime σ t = ∫ s in (0 : ℝ)..t, (dampingFactor σ s)⁻¹ := by rfl

@[simp] theorem rescaledTime_zero (σ : ℝ → ℝ) : rescaledTime σ 0 = 0 := by simp [rescaledTime]

/-- For continuous `σ`, `rescaledTime σ` has derivative `(dampingFactor σ t)⁻¹` at every `t`. -/
theorem hasDerivAt_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) (t : ℝ) :
    HasDerivAt (rescaledTime σ) (dampingFactor σ t)⁻¹ t :=
  (((continuous_dampingFactor hσ).inv₀ (dampingFactor_ne_zero σ)).integral_hasStrictDerivAt
    0 t).hasDerivAt

/-- Derivative formula `deriv (rescaledTime σ) t = (dampingFactor σ t)⁻¹`. -/
theorem deriv_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) (t : ℝ) :
    deriv (rescaledTime σ) t = (dampingFactor σ t)⁻¹ :=
  (hasDerivAt_rescaledTime hσ t).deriv

/-- For continuous `σ`, `rescaledTime σ` is continuous on `ℝ`. -/
theorem continuous_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (rescaledTime σ) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_rescaledTime hσ t).differentiableAt

/-- For continuous `σ`, `rescaledTime σ` is strictly increasing on all of `ℝ`. -/
theorem strictMono_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) :
    StrictMono (rescaledTime σ) :=
  strictMono_of_deriv_pos fun t ↦ by rw [deriv_rescaledTime hσ t]; exact inv_dampingFactor_pos σ t

/-- For continuous `σ`, `0 < rescaledTime σ t` holds if and only if `0 < t`. -/
theorem rescaledTime_pos_iff {σ : ℝ → ℝ} (hσ : Continuous σ) {t : ℝ} :
    0 < rescaledTime σ t ↔ 0 < t := by
  simpa only [rescaledTime_zero] using (strictMono_rescaledTime hσ).lt_iff_lt (a := 0) (b := t)

/-- For continuous `σ`, `0 ≤ rescaledTime σ t` holds if and only if `0 ≤ t`. -/
theorem rescaledTime_nonneg_iff {σ : ℝ → ℝ} (hσ : Continuous σ) {t : ℝ} :
    0 ≤ rescaledTime σ t ↔ 0 ≤ t := by
  simpa only [rescaledTime_zero] using (strictMono_rescaledTime hσ).le_iff_le (a := 0) (b := t)

/-- For continuous `σ`, `rescaledTime σ t = 0` holds if and only if `t = 0`. -/
theorem rescaledTime_eq_zero_iff {σ : ℝ → ℝ} (hσ : Continuous σ) {t : ℝ} :
    rescaledTime σ t = 0 ↔ t = 0 := by
  simpa only [rescaledTime_zero] using
    (strictMono_rescaledTime hσ).injective.eq_iff (a := t) (b := 0)

/-- Difference of rescaled times as `∫ s in t₁..t₂, (dampingFactor σ s)⁻¹`. -/
theorem rescaledTime_sub_eq_intervalIntegral {σ : ℝ → ℝ} (hσ : Continuous σ) (t₁ t₂ : ℝ) :
    rescaledTime σ t₂ - rescaledTime σ t₁ = ∫ s in t₁..t₂, (dampingFactor σ s)⁻¹ := by
  have hinv : Continuous (fun s ↦ (dampingFactor σ s)⁻¹) :=
    (continuous_dampingFactor hσ).inv₀ (dampingFactor_ne_zero σ)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hinv.intervalIntegrable (μ := MeasureTheory.volume) 0 t₁)
    (hinv.intervalIntegrable (μ := MeasureTheory.volume) t₁ t₂)
  simp only [rescaledTime] at *; linarith

/-- Under nonnegative damping `0 ≤ σ` on `[0, ∞)`, `t ≤ rescaledTime σ t` for all `0 ≤ t`. -/
theorem le_rescaledTime_of_nonneg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_nn : ∀ s ≥ 0, 0 ≤ σ s) {t : ℝ} (ht : 0 ≤ t) : t ≤ rescaledTime σ t := by
  have hinv : Continuous (fun s ↦ (dampingFactor σ s)⁻¹) :=
    (continuous_dampingFactor hσ).inv₀ (dampingFactor_ne_zero σ)
  have hmono := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hinv.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    fun s hs ↦ one_le_inv_dampingFactor_of_nonneg hσ hσ_nn hs.1
  simpa [rescaledTime] using hmono

/-- Under nonnegative damping `0 ≤ σ` on `[0, ∞)`, `rescaledTime σ` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_rescaledTime_atTop_of_nonneg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ_nn : ∀ s ≥ 0, 0 ≤ σ s) :
    Filter.Tendsto (rescaledTime σ) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact le_rescaledTime_of_nonneg hσ hσ_nn ht

/-- Whenever `σ` is continuous and `rescaledTime σ` tends to `+∞`, every `0 ≤ τ` is attained at a
unique `0 ≤ t`. -/
theorem existsUnique_nonneg_rescaledTime_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Filter.Tendsto (rescaledTime σ) Filter.atTop Filter.atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃! t : ℝ, 0 ≤ t ∧ rescaledTime σ t = τ := by
  rcases ((Filter.eventually_ge_atTop 0).and (hΛ.eventually_ge_atTop τ)).exists with
    ⟨T, hT0, hTτ⟩
  have hivt : τ ∈ Set.Icc (rescaledTime σ 0) (rescaledTime σ T) := by
    rw [rescaledTime_zero]; exact ⟨hτ, hTτ⟩
  rcases intermediate_value_Icc hT0 (continuous_rescaledTime hσ).continuousOn hivt with
    ⟨t, htIcc, ht_eq⟩
  exact ⟨t, ⟨htIcc.1, ht_eq⟩, fun t' ht' ↦
    (strictMono_rescaledTime hσ).injective (ht'.2.trans ht_eq.symm)⟩

/-- Whenever `σ` is continuous and `rescaledTime σ` tends to `+∞`, every `0 < τ` is attained at a
unique `0 < t`. -/
theorem existsUnique_pos_rescaledTime_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hΛ : Filter.Tendsto (rescaledTime σ) Filter.atTop Filter.atTop) {τ : ℝ} (hτ : 0 < τ) :
    ∃! t : ℝ, 0 < t ∧ rescaledTime σ t = τ := by
  rcases existsUnique_nonneg_rescaledTime_eq hσ hΛ hτ.le with ⟨t, ⟨_, ht_eq⟩, huniq⟩
  exact ⟨t, ⟨(rescaledTime_pos_iff hσ).mp (ht_eq ▸ hτ), ht_eq⟩,
    fun t' ht' ↦ huniq t' ⟨ht'.1.le, ht'.2⟩⟩

/-! ### Langmuir fluxes, auxiliary conservative system, and quasilinear eigenstructure -/

/-- First-component Langmuir isotherm flux `v / (h + v)` of the nonautonomous balance system. -/
noncomputable def langmuirFluxV (h v : ℝ) : ℝ := v / (h + v)

/-- Second-component Langmuir isotherm flux `w / (h + v)` of the nonautonomous balance system. -/
noncomputable def langmuirFluxW (h v w : ℝ) : ℝ := w / (h + v)

/-- First-component flux `V / (1 + V)` of the rescaled conservative system. -/
noncomputable def auxFluxV (V : ℝ) : ℝ := V / (1 + V)

/-- Second-component flux `W / (1 + V)` of the rescaled conservative system. -/
noncomputable def auxFluxW (V W : ℝ) : ℝ := W / (1 + V)

theorem langmuirFluxV_def (h v : ℝ) : langmuirFluxV h v = v / (h + v) := by rfl
theorem langmuirFluxW_def (h v w : ℝ) : langmuirFluxW h v w = w / (h + v) := by rfl
theorem auxFluxV_def (V : ℝ) : auxFluxV V = V / (1 + V) := by rfl
theorem auxFluxW_def (V W : ℝ) : auxFluxW V W = W / (1 + V) := by rfl

@[simp] theorem langmuirFluxV_zero_right (h : ℝ) : langmuirFluxV h 0 = 0 := by simp [langmuirFluxV]
@[simp] theorem langmuirFluxW_zero_right (h v : ℝ) : langmuirFluxW h v 0 = 0 := by
  simp [langmuirFluxW]
@[simp] theorem auxFluxV_zero : auxFluxV 0 = 0 := by simp [auxFluxV]
@[simp] theorem auxFluxW_zero_right (V : ℝ) : auxFluxW V 0 = 0 := by simp [auxFluxW]

/-- Scale invariance of the first Langmuir flux under `v = h * V` for `h ≠ 0`. -/
theorem langmuirFluxV_mul_eq {h : ℝ} (hh : h ≠ 0) (V : ℝ) :
    langmuirFluxV h (h * V) = auxFluxV V := by
  rw [langmuirFluxV, auxFluxV, show h + h * V = h * (1 + V) by ring]
  exact mul_div_mul_left V (1 + V) hh

/-- Scale invariance of the second Langmuir flux under `(v, w) = (h * V, h * W)` for `h ≠ 0`. -/
theorem langmuirFluxW_mul_eq {h : ℝ} (hh : h ≠ 0) (V W : ℝ) :
    langmuirFluxW h (h * V) (h * W) = auxFluxW V W := by
  rw [langmuirFluxW, auxFluxW, show h + h * V = h * (1 + V) by ring]
  exact mul_div_mul_left W (1 + V) hh

/-- Expressing `langmuirFluxV h v` via `v / h` when `h ≠ 0`. -/
theorem langmuirFluxV_eq_auxFluxV_div {h : ℝ} (hh : h ≠ 0) (v : ℝ) :
    langmuirFluxV h v = auxFluxV (v / h) := by
  rw [← langmuirFluxV_mul_eq hh (v / h), mul_div_cancel₀ v hh]

/-- Expressing `langmuirFluxW h v w` via `(v / h, w / h)` when `h ≠ 0`. -/
theorem langmuirFluxW_eq_auxFluxW_div {h : ℝ} (hh : h ≠ 0) (v w : ℝ) :
    langmuirFluxW h v w = auxFluxW (v / h) (w / h) := by
  rw [← langmuirFluxW_mul_eq hh (v / h) (w / h), mul_div_cancel₀ v hh, mul_div_cancel₀ w hh]

/-- Derivative of the auxiliary flux `auxFluxV V = V / (1 + V)` for `1 + V ≠ 0`. -/
theorem hasDerivAt_auxFluxV {V : ℝ} (hV : 1 + V ≠ 0) :
    HasDerivAt auxFluxV (1 / (1 + V) ^ 2) V := by
  have hd : HasDerivAt auxFluxV ((1 * (1 + V) - V * 1) / (1 + V) ^ 2) V :=
    HasDerivAt.fun_div (hasDerivAt_id' V) ((hasDerivAt_id' V).const_add 1) hV
  exact hd.congr_deriv (by ring)

/-- Spatial chain rule for `y ↦ auxFluxV (u y)` at a point where `1 + u x ≠ 0`. -/
theorem hasDerivAt_auxFluxV_comp {u : ℝ → ℝ} {x u' : ℝ} (hu : HasDerivAt u u' x)
    (h1u : 1 + u x ≠ 0) :
    HasDerivAt (fun y ↦ auxFluxV (u y)) (u' / (1 + u x) ^ 2) x :=
  (HasDerivAt.comp x (hasDerivAt_auxFluxV h1u) hu).congr_deriv (by ring)

/-- Spatial chain rule for `y ↦ auxFluxW (u y) (q y)` at a point where `1 + u x ≠ 0`. -/
theorem hasDerivAt_auxFluxW_comp {u q : ℝ → ℝ} {x u' q' : ℝ} (hu : HasDerivAt u u' x)
    (hq : HasDerivAt q q' x) (h1u : 1 + u x ≠ 0) :
    HasDerivAt (fun y ↦ auxFluxW (u y) (q y))
      (-q x / (1 + u x) ^ 2 * u' + q' / (1 + u x)) x :=
  (HasDerivAt.fun_div hq (hu.const_add 1) h1u).congr_deriv (by field_simp; ring)

private lemma balance_eq_iff_aux {σ : ℝ → ℝ} (hσ : Continuous σ) {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hx : ℝ) :
    deriv f t + hx = -σ t * f t ↔
      deriv (fun s ↦ f s / dampingFactor σ s) t + 1 / dampingFactor σ t * hx = 0 := by
  have hne := dampingFactor_ne_zero σ t
  have hd_quot := HasDerivAt.fun_div hf.hasDerivAt (hasDerivAt_dampingFactor hσ t) hne
  have hrel : deriv f t + σ t * f t =
      dampingFactor σ t * deriv (fun s ↦ f s / dampingFactor σ s) t := by
    rw [hd_quot.deriv]; field_simp; ring
  constructor <;> intro h
  · have hsum : dampingFactor σ t * deriv (fun s ↦ f s / dampingFactor σ s) t + hx = 0 := by
      linarith
    have hmul := congrArg (fun z ↦ (dampingFactor σ t)⁻¹ * z) hsum
    simp only [mul_zero] at hmul; field_simp at hmul ⊢; linarith
  · field_simp at h; linarith

/-- Pointwise equivalence between classical smooth solutions `(v, w)` of the nonautonomous balance
system and classical solutions `(V, W) = (v / h, w / h)` of the auxiliary conservative system. -/
theorem classicalBalance_iff_auxConservative {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv_t : DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hw_t : DifferentiableAt ℝ (fun s ↦ w x s) t) :
    (deriv (fun s ↦ v x s) t +
        deriv (fun y ↦ langmuirFluxV (dampingFactor σ t) (v y t)) x = -σ t * v x t ∧
      deriv (fun s ↦ w x s) t +
        deriv (fun y ↦ langmuirFluxW (dampingFactor σ t) (v y t) (w y t)) x = -σ t * w x t) ↔
    (deriv (fun s ↦ v x s / dampingFactor σ s) t +
        1 / dampingFactor σ t *
          deriv (fun y ↦ auxFluxV (v y t / dampingFactor σ t)) x = 0 ∧
      deriv (fun s ↦ w x s / dampingFactor σ s) t +
        1 / dampingFactor σ t *
          deriv (fun y ↦ auxFluxW (v y t / dampingFactor σ t) (w y t / dampingFactor σ t)) x =
        0) := by
  have hne := dampingFactor_ne_zero σ t
  have hfv : (fun y ↦ langmuirFluxV (dampingFactor σ t) (v y t)) =
      fun y ↦ auxFluxV (v y t / dampingFactor σ t) :=
    funext fun y ↦ langmuirFluxV_eq_auxFluxV_div hne (v y t)
  have hfw : (fun y ↦ langmuirFluxW (dampingFactor σ t) (v y t) (w y t)) =
      fun y ↦ auxFluxW (v y t / dampingFactor σ t) (w y t / dampingFactor σ t) :=
    funext fun y ↦ langmuirFluxW_eq_auxFluxW_div hne (v y t) (w y t)
  rw [hfv, hfw]
  exact and_congr (balance_eq_iff_aux hσ hv_t _) (balance_eq_iff_aux hσ hw_t _)

/-- Quasilinear flux Jacobian matrix of the auxiliary conservative system in `(V, W)`. -/
noncomputable def auxJacobian (h V W : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / (h * (1 + V) ^ 2), 0],
              ![-W / (h * (1 + V) ^ 2), 1 / (h * (1 + V))]]

/-- First characteristic speed `λ₁(h, V) = 1 / ((1 + V) ^ 2 * h)`. -/
noncomputable def charSpeed1 (h V : ℝ) : ℝ := 1 / ((1 + V) ^ 2 * h)

/-- Second characteristic speed `λ₂(h, V) = 1 / ((1 + V) * h)`. -/
noncomputable def charSpeed2 (h V : ℝ) : ℝ := 1 / ((1 + V) * h)

/-- First right eigenvector `r₁(V, W) = ![V, W]` of `auxJacobian`. -/
def rightEigvec1 (V W : ℝ) : Fin 2 → ℝ := ![V, W]

/-- Second right eigenvector `r₂ = ![0, 1]` of `auxJacobian`. -/
def rightEigvec2 : Fin 2 → ℝ := ![0, 1]

theorem auxJacobian_def (h V W : ℝ) :
    auxJacobian h V W =
      Matrix.of ![![1 / (h * (1 + V) ^ 2), 0],
                  ![-W / (h * (1 + V) ^ 2), 1 / (h * (1 + V))]] := by rfl
theorem charSpeed1_def (h V : ℝ) : charSpeed1 h V = 1 / ((1 + V) ^ 2 * h) := by rfl
theorem charSpeed2_def (h V : ℝ) : charSpeed2 h V = 1 / ((1 + V) * h) := by rfl
theorem rightEigvec1_def (V W : ℝ) : rightEigvec1 V W = ![V, W] := by rfl
theorem rightEigvec2_def : rightEigvec2 = ![0, 1] := by rfl

/-- Right-eigenvector equation `auxJacobian h V W *ᵥ rightEigvec1 V W = charSpeed1 h V • r₁`. -/
theorem auxJacobian_mulVec_rightEigvec1 {h V : ℝ} (hh : h ≠ 0) (hV : 1 + V ≠ 0) (W : ℝ) :
    (auxJacobian h V W).mulVec (rightEigvec1 V W) = charSpeed1 h V • rightEigvec1 V W := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [auxJacobian, rightEigvec1, charSpeed1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul]
  constructor <;> (field_simp; ring)

/-- Right-eigenvector equation `auxJacobian h V W *ᵥ rightEigvec2 = charSpeed2 h V • r₂`. -/
theorem auxJacobian_mulVec_rightEigvec2 (h V W : ℝ) :
    (auxJacobian h V W).mulVec rightEigvec2 = charSpeed2 h V • rightEigvec2 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [auxJacobian, rightEigvec2, charSpeed2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul]
  exact ⟨by ring, by rw [mul_comm (1 + V) h]; ring⟩

/-- Equivalence between the auxiliary conservative PDE and the quasilinear matrix form in
`auxJacobian` for spatially differentiable `(V, W)` with `1 + V(x, t) ≠ 0`. -/
theorem auxConservative_iff_quasilinear {h : ℝ} {V W : ℝ → ℝ → ℝ} {x t : ℝ}
    (h1V : 1 + V x t ≠ 0)
    (hV_x : DifferentiableAt ℝ (fun y ↦ V y t) x)
    (hW_x : DifferentiableAt ℝ (fun y ↦ W y t) x) :
    (deriv (fun s ↦ V x s) t + 1 / h * deriv (fun y ↦ auxFluxV (V y t)) x = 0 ∧
      deriv (fun s ↦ W x s) t + 1 / h * deriv (fun y ↦ auxFluxW (V y t) (W y t)) x = 0) ↔
    ![deriv (fun s ↦ V x s) t, deriv (fun s ↦ W x s) t] +
      (auxJacobian h (V x t) (W x t)).mulVec
        ![deriv (fun y ↦ V y t) x, deriv (fun y ↦ W y t) x] = 0 := by
  rw [(hasDerivAt_auxFluxV_comp hV_x.hasDerivAt h1V).deriv,
    (hasDerivAt_auxFluxW_comp hV_x.hasDerivAt hW_x.hasDerivAt h1V).deriv, funext_iff,
    Fin.forall_fin_two]
  simp only [Fin.isValue, Pi.add_apply, Pi.zero_apply, auxJacobian, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_eq_mul_inv, mul_inv_rev]
  refine and_congr ?_ ?_ <;> constructor <;> intro h0 <;> (convert h0 using 1; ring)

/-- Positivity of `charSpeed1 h V` for `0 < h` and `-1 < V`. -/
theorem charSpeed1_pos {h V : ℝ} (hh : 0 < h) (hV : -1 < V) : 0 < charSpeed1 h V :=
  one_div_pos.mpr (mul_pos (sq_pos_of_pos (by linarith)) hh)

/-- Positivity of `charSpeed2 h V` for `0 < h` and `-1 < V`. -/
theorem charSpeed2_pos {h V : ℝ} (hh : 0 < h) (hV : -1 < V) : 0 < charSpeed2 h V :=
  one_div_pos.mpr (mul_pos (by linarith) hh)

/-- Strict hyperbolicity `charSpeed1 h V < charSpeed2 h V` whenever `0 < h` and `0 < V`. -/
theorem charSpeed1_lt_charSpeed2 {h V : ℝ} (hh : 0 < h) (hV : 0 < V) :
    charSpeed1 h V < charSpeed2 h V :=
  one_div_lt_one_div_of_lt (mul_pos (by linarith) hh) (mul_lt_mul_of_pos_right (by nlinarith) hh)

@[simp] theorem charSpeed1_zero_right (h : ℝ) : charSpeed1 h 0 = 1 / h := by simp [charSpeed1]
@[simp] theorem charSpeed2_zero_right (h : ℝ) : charSpeed2 h 0 = 1 / h := by simp [charSpeed2]

/-- Coincidence of the two characteristic speeds along the singular boundary `V = 0`. -/
theorem charSpeed1_zero_eq_charSpeed2_zero (h : ℝ) : charSpeed1 h 0 = charSpeed2 h 0 := by simp

/-- Derivative of `u ↦ charSpeed1 h u` at any state with `1 + V ≠ 0`. -/
theorem hasDerivAt_charSpeed1 (h : ℝ) {V : ℝ} (hV : 1 + V ≠ 0) :
    HasDerivAt (fun u ↦ charSpeed1 h u) (-2 / ((1 + V) ^ 3 * h)) V := by
  have hsq : HasDerivAt (fun u ↦ (1 + u) ^ 2) (((2 : ℕ) : ℝ) * (1 + V) ^ (2 - 1) * 1) V :=
    HasDerivAt.fun_pow ((hasDerivAt_id' V).const_add 1) 2
  have hdiv : HasDerivAt (fun u ↦ charSpeed1 h u)
      ((0 * ((1 + V) ^ 2 * h) -
        1 * ((((2 : ℕ) : ℝ) * (1 + V) ^ (2 - 1) * 1) * h)) / ((1 + V) ^ 2 * h) ^ 2) V := by
    by_cases hh : h = 0
    · subst hh; simpa [charSpeed1] using hasDerivAt_const V (0 : ℝ)
    · exact HasDerivAt.fun_div (hasDerivAt_const V 1) (hsq.mul_const h)
        (mul_ne_zero (pow_ne_zero 2 hV) hh)
  refine hdiv.congr_deriv ?_
  by_cases hh : h = 0
  · subst hh; simp
  · field_simp; ring

/-- Derivative formula `deriv (fun u ↦ charSpeed1 h u) V = -2 / ((1 + V) ^ 3 * h)`. -/
theorem deriv_charSpeed1 (h : ℝ) {V : ℝ} (hV : 1 + V ≠ 0) :
    deriv (fun u ↦ charSpeed1 h u) V = -2 / ((1 + V) ^ 3 * h) :=
  (hasDerivAt_charSpeed1 h hV).deriv

/-- Explicit genuine-nonlinearity product `V * ∂_V λ₁ = -2 * V / ((1 + V) ^ 3 * h)`. -/
theorem mul_deriv_charSpeed1 (h : ℝ) {V : ℝ} (hV : 1 + V ≠ 0) :
    V * deriv (fun u ↦ charSpeed1 h u) V = -2 * V / ((1 + V) ^ 3 * h) := by
  rw [deriv_charSpeed1 h hV]; ring

/-- Full directional derivative `∇λ₁ · r₁ = -2 * V / ((1 + V) ^ 3 * h)` for `1 + V ≠ 0`. -/
theorem charSpeed1_directionalDeriv_rightEigvec1 (h W : ℝ) {V : ℝ} (hV : 1 + V ≠ 0) :
    V * deriv (fun u ↦ charSpeed1 h u) V + W * deriv (fun _ : ℝ ↦ charSpeed1 h V) W =
      -2 * V / ((1 + V) ^ 3 * h) := by
  rw [deriv_const, mul_zero, add_zero, mul_deriv_charSpeed1 h hV]

/-- Strict negativity of `V * ∂_V λ₁` for `0 < h` and `0 < V`. -/
theorem mul_deriv_charSpeed1_neg {h V : ℝ} (hh : 0 < h) (hV : 0 < V) :
    V * deriv (fun u ↦ charSpeed1 h u) V < 0 := by
  rw [mul_deriv_charSpeed1 h (by linarith : 1 + V ≠ 0)]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos (pow_pos (by linarith) 3) hh)

/-- Genuine nonlinearity `V * ∂_V λ₁ ≠ 0` of the first characteristic field for `0 < h`, `0 < V`. -/
theorem mul_deriv_charSpeed1_ne_zero {h V : ℝ} (hh : 0 < h) (hV : 0 < V) :
    V * deriv (fun u ↦ charSpeed1 h u) V ≠ 0 :=
  (mul_deriv_charSpeed1_neg hh hV).ne

/-- Linear degeneracy `∇λ₂ · r₂ = 0` of the second characteristic field for all `(h, V, W)`. -/
theorem charSpeed2_linearly_degenerate (h V W : ℝ) :
    0 * deriv (fun u ↦ charSpeed2 h u) V + 1 * deriv (fun _ : ℝ ↦ charSpeed2 h V) W = 0 := by
  rw [deriv_const]; ring

/-! ### Elementary wave trajectories, rarefaction state, and Rankine–Hugoniot identities -/

/-- First-family characteristic ray `x₀ + τ / (1 + v) ^ 2` in rescaled time `τ`. -/
noncomputable def charCurve1 (x₀ v τ : ℝ) : ℝ := x₀ + τ / (1 + v) ^ 2

/-- First-family shock trajectory `x₀ + τ / ((1 + v₁) * (1 + v₂))` in rescaled time `τ`. -/
noncomputable def shockCurve1 (x₀ v₁ v₂ τ : ℝ) : ℝ := x₀ + τ / ((1 + v₁) * (1 + v₂))

/-- Second-family contact and delta-shock trajectory `x₀ + τ / (1 + v)` in rescaled time `τ`. -/
noncomputable def contactCurve2 (x₀ v τ : ℝ) : ℝ := x₀ + τ / (1 + v)

theorem charCurve1_def (x₀ v τ : ℝ) : charCurve1 x₀ v τ = x₀ + τ / (1 + v) ^ 2 := by rfl
theorem shockCurve1_def (x₀ v₁ v₂ τ : ℝ) :
    shockCurve1 x₀ v₁ v₂ τ = x₀ + τ / ((1 + v₁) * (1 + v₂)) := by rfl
theorem contactCurve2_def (x₀ v τ : ℝ) : contactCurve2 x₀ v τ = x₀ + τ / (1 + v) := by rfl

@[simp] theorem charCurve1_zero (x₀ v : ℝ) : charCurve1 x₀ v 0 = x₀ := by simp [charCurve1]
@[simp] theorem shockCurve1_zero (x₀ v₁ v₂ : ℝ) : shockCurve1 x₀ v₁ v₂ 0 = x₀ := by
  simp [shockCurve1]
@[simp] theorem contactCurve2_zero (x₀ v : ℝ) : contactCurve2 x₀ v 0 = x₀ := by
  simp [contactCurve2]
@[simp] theorem shockCurve1_self (x₀ v τ : ℝ) : shockCurve1 x₀ v v τ = charCurve1 x₀ v τ := by
  simp only [shockCurve1, charCurve1, sq]
@[simp] theorem shockCurve1_zero_left (x₀ v τ : ℝ) :
    shockCurve1 x₀ 0 v τ = contactCurve2 x₀ v τ := by simp [shockCurve1, contactCurve2]
@[simp] theorem charCurve1_zero_state (x₀ τ : ℝ) :
    charCurve1 x₀ 0 τ = contactCurve2 x₀ 0 τ := by simp [charCurve1, contactCurve2]

/-- Symmetry of `shockCurve1` in `v₁` and `v₂`. -/
theorem shockCurve1_comm (x₀ v₁ v₂ τ : ℝ) :
    shockCurve1 x₀ v₁ v₂ τ = shockCurve1 x₀ v₂ v₁ τ := by
  simp only [shockCurve1, mul_comm (1 + v₁) (1 + v₂)]

/-- Physical-time ODE `dx/dt = charSpeed1 (dampingFactor σ t) v` for `charCurve1`. -/
theorem hasDerivAt_charCurve1_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) (x₀ v t : ℝ) :
    HasDerivAt (fun s ↦ charCurve1 x₀ v (rescaledTime σ s))
      (charSpeed1 (dampingFactor σ t) v) t :=
  (((hasDerivAt_rescaledTime hσ t).div_const ((1 + v) ^ 2)).const_add x₀).congr_deriv
    (by rw [charSpeed1, inv_eq_one_div, div_div, mul_comm])

/-- Physical-time ODE `dx/dt = 1 / ((1 + v₁) * (1 + v₂) * h(t))` for `shockCurve1`. -/
theorem hasDerivAt_shockCurve1_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) (x₀ v₁ v₂ t : ℝ) :
    HasDerivAt (fun s ↦ shockCurve1 x₀ v₁ v₂ (rescaledTime σ s))
      (1 / ((1 + v₁) * (1 + v₂) * dampingFactor σ t)) t :=
  (((hasDerivAt_rescaledTime hσ t).div_const ((1 + v₁) * (1 + v₂))).const_add x₀).congr_deriv
    (by rw [inv_eq_one_div, div_div, mul_comm])

/-- Physical-time ODE `dx/dt = charSpeed2 (dampingFactor σ t) v` for `contactCurve2`. -/
theorem hasDerivAt_contactCurve2_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ) (x₀ v t : ℝ) :
    HasDerivAt (fun s ↦ contactCurve2 x₀ v (rescaledTime σ s))
      (charSpeed2 (dampingFactor σ t) v) t :=
  (((hasDerivAt_rescaledTime hσ t).div_const (1 + v)).const_add x₀).congr_deriv
    (by rw [charSpeed2, inv_eq_one_div, div_div, mul_comm])

/-- Fan spreading: for `-1 < v₂ < v₁` and `0 < τ`, `charCurve1 x₀ v₁ τ < charCurve1 x₀ v₂ τ`. -/
theorem charCurve1_lt_charCurve1 {x₀ v₁ v₂ τ : ℝ} (hv₂ : -1 < v₂) (hv : v₂ < v₁)
    (hτ : 0 < τ) : charCurve1 x₀ v₁ τ < charCurve1 x₀ v₂ τ := by
  simp only [charCurve1, add_lt_add_iff_left]
  exact div_lt_div_of_pos_left hτ (sq_pos_of_pos (by linarith)) (by nlinarith)

/-- Separation between 1-characteristic ray and 2-contact curve for `0 < v` and `0 < τ`. -/
theorem charCurve1_lt_contactCurve2 {x₀ v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) :
    charCurve1 x₀ v τ < contactCurve2 x₀ v τ := by
  simp only [charCurve1, contactCurve2, add_lt_add_iff_left]
  exact div_lt_div_of_pos_left hτ (by linarith) (by nlinarith)

/-- Separation `shockCurve1 x₀ v₁ v₂ τ < contactCurve2 x₀ v₂ τ` for `0 < v₁`, `-1 < v₂`,
and `0 < τ`. -/
theorem shockCurve1_lt_contactCurve2_right {x₀ v₁ v₂ τ : ℝ} (hv₁ : 0 < v₁) (hv₂ : -1 < v₂)
    (hτ : 0 < τ) : shockCurve1 x₀ v₁ v₂ τ < contactCurve2 x₀ v₂ τ := by
  simp only [shockCurve1, contactCurve2, add_lt_add_iff_left]
  exact div_lt_div_of_pos_left hτ (by linarith) (by nlinarith)

/-- Lax entropy ordering `charCurve1 x₀ v₂ τ < shockCurve1 x₀ v₁ v₂ τ < charCurve1 x₀ v₁ τ`
for `-1 < v₁ < v₂` and `0 < τ`. -/
theorem charCurve1_lt_shockCurve1_lt_charCurve1 {x₀ v₁ v₂ τ : ℝ} (hv₁ : -1 < v₁)
    (hv : v₁ < v₂) (hτ : 0 < τ) :
    charCurve1 x₀ v₂ τ < shockCurve1 x₀ v₁ v₂ τ ∧
      shockCurve1 x₀ v₁ v₂ τ < charCurve1 x₀ v₁ τ := by
  have h1 : 0 < 1 + v₁ := by linarith
  have h2 : 0 < 1 + v₂ := by linarith
  simp only [charCurve1, shockCurve1, add_lt_add_iff_left]
  exact ⟨div_lt_div_of_pos_left hτ (mul_pos h1 h2) (by nlinarith),
    div_lt_div_of_pos_left hτ (sq_pos_of_pos h1) (by nlinarith)⟩

/-- Rescaled rarefaction profile `V(x, τ) = √(τ / (x - x₀)) - 1` centered at `x₀`. -/
noncomputable def rarefactionStateV (x₀ x τ : ℝ) : ℝ := Real.sqrt (τ / (x - x₀)) - 1

theorem rarefactionStateV_def (x₀ x τ : ℝ) :
    rarefactionStateV x₀ x τ = Real.sqrt (τ / (x - x₀)) - 1 := by rfl

@[simp] theorem one_add_rarefactionStateV (x₀ x τ : ℝ) :
    1 + rarefactionStateV x₀ x τ = Real.sqrt (τ / (x - x₀)) := by simp [rarefactionStateV]

/-- Boundary matching `rarefactionStateV x₀ (charCurve1 x₀ v τ) τ = v` for `0 ≤ v` and `0 < τ`. -/
theorem rarefactionStateV_charCurve1 (x₀ : ℝ) {v τ : ℝ} (hv : 0 ≤ v) (hτ : 0 < τ) :
    rarefactionStateV x₀ (charCurve1 x₀ v τ) τ = v := by
  have h1v : 0 < 1 + v := by linarith
  have hdiv : τ / (charCurve1 x₀ v τ - x₀) = (1 + v) ^ 2 := by
    simp only [charCurve1, add_sub_cancel_left]
    have hτ0 := hτ.ne'; have hsq0 := (sq_pos_of_pos h1v).ne'; field_simp
  rw [rarefactionStateV, hdiv, Real.sqrt_sq h1v.le]; ring

/-- Fan state bounds `v₂ ≤ rarefactionStateV x₀ x τ ≤ v₁` across the 1-rarefaction sector
`charCurve1 x₀ v₁ τ ≤ x ≤ charCurve1 x₀ v₂ τ` for `0 ≤ v₂ ≤ v₁` and `0 < τ`. -/
theorem rarefactionStateV_bounds {x₀ v₁ v₂ x τ : ℝ} (hx₁ : charCurve1 x₀ v₁ τ ≤ x)
    (hx₂ : x ≤ charCurve1 x₀ v₂ τ) (hv₂ : 0 ≤ v₂) (hv : v₂ ≤ v₁) (hτ : 0 < τ) :
    v₂ ≤ rarefactionStateV x₀ x τ ∧ rarefactionStateV x₀ x τ ≤ v₁ := by
  have h1v₂ : 0 < 1 + v₂ := by linarith
  have h1v₁ : 0 < 1 + v₁ := by linarith
  have hsub₁ : τ / (1 + v₁) ^ 2 ≤ x - x₀ := by simp only [charCurve1] at hx₁; linarith
  have hsub₂ : x - x₀ ≤ τ / (1 + v₂) ^ 2 := by simp only [charCurve1] at hx₂; linarith
  have hx_pos : 0 < x - x₀ := (div_pos hτ (sq_pos_of_pos h1v₁)).trans_le hsub₁
  have hlo : 1 + v₂ ≤ Real.sqrt (τ / (x - x₀)) := by
    rw [← Real.sqrt_sq h1v₂.le]; refine Real.sqrt_le_sqrt (le_div_iff₀ hx_pos |>.mpr ?_)
    linarith [(le_div_iff₀ (sq_pos_of_pos h1v₂)).mp hsub₂]
  have hhi : Real.sqrt (τ / (x - x₀)) ≤ 1 + v₁ := by
    rw [← Real.sqrt_sq h1v₁.le]; refine Real.sqrt_le_sqrt (div_le_iff₀ hx_pos |>.mpr ?_)
    linarith [(div_le_iff₀ (sq_pos_of_pos h1v₁)).mp hsub₁]
  simp only [rarefactionStateV]; exact ⟨by linarith, by linarith⟩

/-- Spatial derivative of `rarefactionStateV x₀ · τ` on `x₀ < x` for `0 < τ`. -/
theorem hasDerivAt_rarefactionStateV_x {x₀ x τ : ℝ} (hx : x₀ < x) (hτ : 0 < τ) :
    HasDerivAt (fun y ↦ rarefactionStateV x₀ y τ)
      (-(1 + rarefactionStateV x₀ x τ) ^ 3 / (2 * τ)) x := by
  have hsub_pos : 0 < x - x₀ := sub_pos.mpr hx
  have hq_pos : 0 < τ / (x - x₀) := div_pos hτ hsub_pos
  have hd_div := HasDerivAt.fun_div (hasDerivAt_const x τ) ((hasDerivAt_id' x).sub_const x₀)
    hsub_pos.ne'
  refine ((hd_div.sqrt hq_pos.ne').sub_const 1).congr_deriv ?_
  rw [one_add_rarefactionStateV]
  have hsq' : (x - x₀) * Real.sqrt (τ / (x - x₀)) ^ 2 = τ := by
    rw [Real.sq_sqrt hq_pos.le, mul_div_cancel₀ _ hsub_pos.ne']
  have hsq4 : (x - x₀) ^ 2 * Real.sqrt (τ / (x - x₀)) ^ 4 = τ ^ 2 := by
    calc (x - x₀) ^ 2 * Real.sqrt (τ / (x - x₀)) ^ 4
        = ((x - x₀) * Real.sqrt (τ / (x - x₀)) ^ 2) ^ 2 := by ring
      _ = τ ^ 2 := by rw [hsq']
  have hsqrt_ne := (Real.sqrt_pos.mpr hq_pos).ne'
  have hτ0 := hτ.ne'; have hx0 := hsub_pos.ne'
  field_simp; linarith [hsq4]

/-- Rescaled-time derivative of `rarefactionStateV x₀ x ·` on `x₀ < x` and `0 < τ`. -/
theorem hasDerivAt_rarefactionStateV_tau {x₀ x τ : ℝ} (hx : x₀ < x) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ rarefactionStateV x₀ x s)
      ((1 + rarefactionStateV x₀ x τ) / (2 * τ)) τ := by
  have hsub_pos : 0 < x - x₀ := sub_pos.mpr hx
  have hq_pos : 0 < τ / (x - x₀) := div_pos hτ hsub_pos
  refine ((((hasDerivAt_id' τ).div_const (x - x₀)).sqrt hq_pos.ne').sub_const 1).congr_deriv ?_
  rw [one_add_rarefactionStateV]
  have hsq' : (x - x₀) * Real.sqrt (τ / (x - x₀)) ^ 2 = τ := by
    rw [Real.sq_sqrt hq_pos.le, mul_div_cancel₀ _ hsub_pos.ne']
  have hsqrt_ne := (Real.sqrt_pos.mpr hq_pos).ne'
  have hτ0 := hτ.ne'; have hx0 := hsub_pos.ne'
  field_simp; linarith [hsq']

/-- Spatial derivative of `y ↦ auxFluxV (rarefactionStateV x₀ y τ)` for `x₀ < x` and `0 < τ`. -/
theorem hasDerivAt_auxFluxV_rarefactionStateV_x {x₀ x τ : ℝ} (hx : x₀ < x) (hτ : 0 < τ) :
    HasDerivAt (fun y ↦ auxFluxV (rarefactionStateV x₀ y τ))
      (-(1 + rarefactionStateV x₀ x τ) / (2 * τ)) x := by
  have h1V : 1 + rarefactionStateV x₀ x τ ≠ 0 := by
    rw [one_add_rarefactionStateV]; exact (Real.sqrt_pos.mpr (div_pos hτ (sub_pos.mpr hx))).ne'
  have hτ0 := hτ.ne'
  exact (hasDerivAt_auxFluxV_comp (hasDerivAt_rarefactionStateV_x hx hτ) h1V).congr_deriv
    (by field_simp)

/-- Pointwise satisfaction of the rescaled conservative PDE by `(V, c * V)` inside the
1-rarefaction fan for `x₀ < x` and `0 < t`. -/
theorem rarefactionStateV_auxConservative_eq {σ : ℝ → ℝ} (hσ : Continuous σ) (c : ℝ)
    {x₀ x t : ℝ} (hx : x₀ < x) (ht : 0 < t) :
    deriv (fun s ↦ rarefactionStateV x₀ x (rescaledTime σ s)) t +
        1 / dampingFactor σ t *
          deriv (fun y ↦ auxFluxV (rarefactionStateV x₀ y (rescaledTime σ t))) x = 0 ∧
      deriv (fun s ↦ c * rarefactionStateV x₀ x (rescaledTime σ s)) t +
        1 / dampingFactor σ t *
          deriv (fun y ↦ auxFluxW (rarefactionStateV x₀ y (rescaledTime σ t))
            (c * rarefactionStateV x₀ y (rescaledTime σ t))) x = 0 := by
  have hτ : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht
  have hd_t : HasDerivAt (fun s ↦ rarefactionStateV x₀ x (rescaledTime σ s))
      ((1 + rarefactionStateV x₀ x (rescaledTime σ t)) / (2 * rescaledTime σ t) *
        (dampingFactor σ t)⁻¹) t :=
    HasDerivAt.comp t (hasDerivAt_rarefactionStateV_tau hx hτ) (hasDerivAt_rescaledTime hσ t)
  have hd_x := hasDerivAt_auxFluxV_rarefactionStateV_x hx hτ
  have hfw : (fun y ↦ auxFluxW (rarefactionStateV x₀ y (rescaledTime σ t))
      (c * rarefactionStateV x₀ y (rescaledTime σ t))) =
      fun y ↦ c * auxFluxV (rarefactionStateV x₀ y (rescaledTime σ t)) :=
    funext fun y ↦ by simp only [auxFluxW, auxFluxV, mul_div_assoc]
  exact ⟨by rw [hd_t.deriv, hd_x.deriv]; ring,
    by rw [(hd_t.const_mul c).deriv, hfw, (hd_x.const_mul c).deriv]; ring⟩

/-- Rankine–Hugoniot identity for `auxFluxV` across a 1-shock with `-1 < v₁` and `-1 < v₂`. -/
theorem rankineHugoniot_auxFluxV {v₁ v₂ : ℝ} (hv₁ : -1 < v₁) (hv₂ : -1 < v₂) :
    auxFluxV v₂ - auxFluxV v₁ = (v₂ - v₁) * (1 / ((1 + v₁) * (1 + v₂))) := by
  have h1 : 1 + v₁ ≠ 0 := by linarith
  have h2 : 1 + v₂ ≠ 0 := by linarith
  rw [auxFluxV, auxFluxV]; field_simp; ring

/-- Rankine–Hugoniot identity for `auxFluxW` across a 1-shock with `0 < v₁` and `-1 < v₂`. -/
theorem rankineHugoniot_auxFluxW_shock {v₁ v₂ : ℝ} (w₁ : ℝ) (hv₁ : 0 < v₁) (hv₂ : -1 < v₂) :
    auxFluxW v₂ (v₂ * w₁ / v₁) - auxFluxW v₁ w₁ =
      (v₂ * w₁ / v₁ - w₁) * (1 / ((1 + v₁) * (1 + v₂))) := by
  have hv₁0 := hv₁.ne'
  have h1 : 1 + v₁ ≠ 0 := by linarith
  have h2 : 1 + v₂ ≠ 0 := by linarith
  rw [auxFluxW, auxFluxW]; field_simp; ring

/-- Rankine–Hugoniot identity across a 2-contact discontinuity at constant `v`. -/
theorem rankineHugoniot_auxFluxW_contact (v w₁ w₂ : ℝ) :
    auxFluxW v w₂ - auxFluxW v w₁ = (w₂ - w₁) * (1 / (1 + v)) := by
  simp only [auxFluxW]; ring

/-- Physical-variable Rankine–Hugoniot identity for `langmuirFluxV` across a 1-shock. -/
theorem rankineHugoniot_langmuirFluxV_shock {h v₁ v₂ : ℝ} (hh : 0 < h) (hv₁ : -1 < v₁)
    (hv₂ : -1 < v₂) :
    langmuirFluxV h (h * v₂) - langmuirFluxV h (h * v₁) =
      (h * v₂ - h * v₁) * (1 / ((1 + v₁) * (1 + v₂) * h)) := by
  have hh0 := hh.ne'
  rw [langmuirFluxV_mul_eq hh0, langmuirFluxV_mul_eq hh0, rankineHugoniot_auxFluxV hv₁ hv₂]
  field_simp

/-- Physical-variable Rankine–Hugoniot identity for `langmuirFluxW` across a 1-shock. -/
theorem rankineHugoniot_langmuirFluxW_shock {h v₁ v₂ : ℝ} (w₁ : ℝ) (hh : 0 < h) (hv₁ : 0 < v₁)
    (hv₂ : -1 < v₂) :
    langmuirFluxW h (h * v₂) (h * (v₂ * w₁ / v₁)) - langmuirFluxW h (h * v₁) (h * w₁) =
      (h * (v₂ * w₁ / v₁) - h * w₁) * (1 / ((1 + v₁) * (1 + v₂) * h)) := by
  have hh0 := hh.ne'
  rw [langmuirFluxW_mul_eq hh0, langmuirFluxW_mul_eq hh0,
    rankineHugoniot_auxFluxW_shock w₁ hv₁ hv₂]
  field_simp

/-- Physical-variable Rankine–Hugoniot identity for `langmuirFluxW` across a 2-contact jump. -/
theorem rankineHugoniot_langmuirFluxW_contact {h : ℝ} (v w₁ w₂ : ℝ) (hh : 0 < h) :
    langmuirFluxW h (h * v) (h * w₂) - langmuirFluxW h (h * v) (h * w₁) =
      (h * w₂ - h * w₁) * (1 / ((1 + v) * h)) := by
  have hh0 := hh.ne'
  rw [langmuirFluxW_mul_eq hh0, langmuirFluxW_mul_eq hh0, rankineHugoniot_auxFluxW_contact]
  field_simp

/-- Vanishing first-component Rankine–Hugoniot residual across a delta shock with `v_- = 0`. -/
theorem rankineHugoniot_deltaShock_v {h vPlus : ℝ} (hh : 0 < h) (hv : 0 ≤ vPlus) :
    (langmuirFluxV h 0 - langmuirFluxV h (h * vPlus)) -
      (0 - h * vPlus) * (1 / ((1 + vPlus) * h)) = 0 := by
  have hh0 := hh.ne'; have h1v : 1 + vPlus ≠ 0 := by linarith
  rw [langmuirFluxV_zero_right, langmuirFluxV_mul_eq hh0, auxFluxV]; field_simp; ring

/-- Generalized Rankine–Hugoniot bulk jump residual for `langmuirFluxW` across a delta shock
connecting `(0, h * wMinus)` and `(h * vPlus, h * wPlus)` for `0 < h` and `0 ≤ vPlus`. -/
theorem rankineHugoniot_deltaShock_w {h vPlus : ℝ} (wMinus wPlus : ℝ) (hh : 0 < h)
    (hv : 0 ≤ vPlus) :
    (langmuirFluxW h 0 (h * wMinus) - langmuirFluxW h (h * vPlus) (h * wPlus)) -
      (h * wMinus - h * wPlus) * (1 / ((1 + vPlus) * h)) =
      wMinus * vPlus / (1 + vPlus) := by
  have hh0 := hh.ne'; have h1v : 1 + vPlus ≠ 0 := by linarith
  have hleft : langmuirFluxW h 0 (h * wMinus) = wMinus := by
    simpa [auxFluxW] using langmuirFluxW_mul_eq hh0 0 wMinus
  rw [hleft, langmuirFluxW_mul_eq hh0, auxFluxW]; field_simp; ring

/-! ### Initial data and exact Riemann solutions -/

/-- Piecewise constant initial datum `v(x, 0)` for the Riemann problem with jump at `x = 0`. -/
noncomputable def riemannInitV (vMinus vPlus x : ℝ) : ℝ := if x < 0 then vMinus else vPlus

/-- Piecewise constant initial datum `w(x, 0)` for the Riemann problem with jump at `x = 0`. -/
noncomputable def riemannInitW (wMinus wPlus x : ℝ) : ℝ := if x < 0 then wMinus else wPlus

/-- Three-state perturbed Riemann initial datum `v(x, 0)` with jumps at `x = ±ε`. -/
noncomputable def perturbedInitV (vMinus vMid vPlus ε x : ℝ) : ℝ :=
  if x < -ε then vMinus else if x < ε then vMid else vPlus

/-- Three-state perturbed Riemann initial datum `w(x, 0)` with jumps at `x = ±ε`. -/
noncomputable def perturbedInitW (wMinus wMid wPlus ε x : ℝ) : ℝ :=
  if x < -ε then wMinus else if x < ε then wMid else wPlus

theorem riemannInitV_def (vMinus vPlus x : ℝ) :
    riemannInitV vMinus vPlus x = if x < 0 then vMinus else vPlus := by rfl
theorem riemannInitW_def (wMinus wPlus x : ℝ) :
    riemannInitW wMinus wPlus x = if x < 0 then wMinus else wPlus := by rfl
theorem perturbedInitV_def (vMinus vMid vPlus ε x : ℝ) :
    perturbedInitV vMinus vMid vPlus ε x =
      if x < -ε then vMinus else if x < ε then vMid else vPlus := by rfl
theorem perturbedInitW_def (wMinus wMid wPlus ε x : ℝ) :
    perturbedInitW wMinus wMid wPlus ε x =
      if x < -ε then wMinus else if x < ε then wMid else wPlus := by rfl

theorem riemannInitV_of_lt_zero (vMinus vPlus : ℝ) {x : ℝ} (hx : x < 0) :
    riemannInitV vMinus vPlus x = vMinus := by simp [riemannInitV, hx]
theorem riemannInitV_of_nonneg (vMinus vPlus : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    riemannInitV vMinus vPlus x = vPlus := by simp [riemannInitV, not_lt.mpr hx]
theorem riemannInitW_of_lt_zero (wMinus wPlus : ℝ) {x : ℝ} (hx : x < 0) :
    riemannInitW wMinus wPlus x = wMinus := by simp [riemannInitW, hx]
theorem riemannInitW_of_nonneg (wMinus wPlus : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    riemannInitW wMinus wPlus x = wPlus := by simp [riemannInitW, not_lt.mpr hx]

theorem perturbedInitV_of_lt_neg (vMinus vMid vPlus ε : ℝ) {x : ℝ} (hx : x < -ε) :
    perturbedInitV vMinus vMid vPlus ε x = vMinus := by simp [perturbedInitV, hx]
theorem perturbedInitV_of_mem_Ico (vMinus vMid vPlus ε : ℝ) {x : ℝ} (hx₁ : -ε ≤ x) (hx₂ : x < ε) :
    perturbedInitV vMinus vMid vPlus ε x = vMid := by simp [perturbedInitV, not_lt.mpr hx₁, hx₂]
theorem perturbedInitV_of_ge (vMinus vMid vPlus ε : ℝ) {x : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ x) :
    perturbedInitV vMinus vMid vPlus ε x = vPlus := by
  simp [perturbedInitV, not_lt.mpr (by linarith : -ε ≤ x), not_lt.mpr hx]

theorem perturbedInitW_of_lt_neg (wMinus wMid wPlus ε : ℝ) {x : ℝ} (hx : x < -ε) :
    perturbedInitW wMinus wMid wPlus ε x = wMinus := by simp [perturbedInitW, hx]
theorem perturbedInitW_of_mem_Ico (wMinus wMid wPlus ε : ℝ) {x : ℝ} (hx₁ : -ε ≤ x) (hx₂ : x < ε) :
    perturbedInitW wMinus wMid wPlus ε x = wMid := by simp [perturbedInitW, not_lt.mpr hx₁, hx₂]
theorem perturbedInitW_of_ge (wMinus wMid wPlus ε : ℝ) {x : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ x) :
    perturbedInitW wMinus wMid wPlus ε x = wPlus := by
  simp [perturbedInitW, not_lt.mpr (by linarith : -ε ≤ x), not_lt.mpr hx]

/-- Outside `[-ε, ε]`, `perturbedInitV` coincides identically with `riemannInitV`. -/
theorem perturbedInitV_eq_riemannInitV_of_lt_abs (vMinus vMid vPlus : ℝ) {ε x : ℝ}
    (hε : 0 ≤ ε) (hx : ε < |x|) :
    perturbedInitV vMinus vMid vPlus ε x = riemannInitV vMinus vPlus x := by
  rcases lt_or_ge x 0 with hneg | hnn
  · rw [abs_of_neg hneg] at hx
    rw [perturbedInitV_of_lt_neg _ _ _ _ (by linarith), riemannInitV_of_lt_zero _ _ hneg]
  · rw [abs_of_nonneg hnn] at hx
    rw [perturbedInitV_of_ge _ _ _ _ hε hx.le, riemannInitV_of_nonneg _ _ hnn]

/-- Outside `[-ε, ε]`, `perturbedInitW` coincides identically with `riemannInitW`. -/
theorem perturbedInitW_eq_riemannInitW_of_lt_abs (wMinus wMid wPlus : ℝ) {ε x : ℝ}
    (hε : 0 ≤ ε) (hx : ε < |x|) :
    perturbedInitW wMinus wMid wPlus ε x = riemannInitW wMinus wPlus x := by
  rcases lt_or_ge x 0 with hneg | hnn
  · rw [abs_of_neg hneg] at hx
    rw [perturbedInitW_of_lt_neg _ _ _ _ (by linarith), riemannInitW_of_lt_zero _ _ hneg]
  · rw [abs_of_nonneg hnn] at hx
    rw [perturbedInitW_of_ge _ _ _ _ hε hx.le, riemannInitW_of_nonneg _ _ hnn]

/-- Borel measurability of `riemannInitV vMinus vPlus`. -/
theorem measurable_riemannInitV (vMinus vPlus : ℝ) : Measurable (riemannInitV vMinus vPlus) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

/-- Borel measurability of `riemannInitW wMinus wPlus`. -/
theorem measurable_riemannInitW (wMinus wPlus : ℝ) : Measurable (riemannInitW wMinus wPlus) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

/-- Borel measurability of `perturbedInitV vMinus vMid vPlus ε`. -/
theorem measurable_perturbedInitV (vMinus vMid vPlus ε : ℝ) :
    Measurable (perturbedInitV vMinus vMid vPlus ε) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

/-- Borel measurability of `perturbedInitW wMinus wMid wPlus ε`. -/
theorem measurable_perturbedInitW (wMinus wMid wPlus ε : ℝ) :
    Measurable (perturbedInitW wMinus wMid wPlus ε) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

/-- Exact first-component physical Riemann solution `v(x, t)` for all `0 ≤ vMinus`, `0 ≤ vPlus`,
taking the right-limit value `h(t) * vPlus` on the delta-shock curve `x = contactCurve2 0 vPlus τ`
when `vMinus = 0 < vPlus`. -/
noncomputable def riemannSolV (σ : ℝ → ℝ) (vMinus vPlus x t : ℝ) : ℝ :=
  let h := dampingFactor σ t
  let τ := rescaledTime σ t
  if vPlus < vMinus then
    if x < charCurve1 0 vMinus τ then h * vMinus
    else if x < charCurve1 0 vPlus τ then h * rarefactionStateV 0 x τ
    else h * vPlus
  else
    if x < shockCurve1 0 vMinus vPlus τ then h * vMinus else h * vPlus

/-- Regular bulk part `w_reg(x, t)` of the second-component physical Riemann solution across
`R₁ + J₂` (`vPlus < vMinus`), `J₂` (`vMinus = vPlus`), `S₁ + J₂` (`0 < vMinus < vPlus`), and
`δS` (`0 = vMinus < vPlus`). -/
noncomputable def riemannSolWReg (σ : ℝ → ℝ) (vMinus wMinus vPlus wPlus x t : ℝ) : ℝ :=
  let h := dampingFactor σ t
  let τ := rescaledTime σ t
  if vPlus < vMinus then
    if x < charCurve1 0 vMinus τ then h * wMinus
    else if x < charCurve1 0 vPlus τ then h * (wMinus / vMinus * rarefactionStateV 0 x τ)
    else if x < contactCurve2 0 vPlus τ then h * (vPlus * wMinus / vMinus)
    else h * wPlus
  else if vMinus = vPlus then
    if x < contactCurve2 0 vPlus τ then h * wMinus else h * wPlus
  else if vMinus = 0 then
    if x < contactCurve2 0 vPlus τ then h * wMinus else h * wPlus
  else
    if x < shockCurve1 0 vMinus vPlus τ then h * wMinus
    else if x < contactCurve2 0 vPlus τ then h * (vPlus * wMinus / vMinus)
    else h * wPlus

/-- Singular Dirac-delta weight `α(t)` carried along `x = contactCurve2 0 vPlus (rescaledTime σ t)`
in the second component when `vMinus = 0 < vPlus` and `0 ≤ t`, and zero otherwise. -/
noncomputable def riemannDeltaWeight (σ : ℝ → ℝ) (vMinus wMinus vPlus t : ℝ) : ℝ :=
  if vMinus = 0 ∧ 0 < vPlus ∧ 0 ≤ t then
    dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t
  else 0

theorem riemannSolV_def (σ : ℝ → ℝ) (vMinus vPlus x t : ℝ) :
    riemannSolV σ vMinus vPlus x t =
      if vPlus < vMinus then
        if x < charCurve1 0 vMinus (rescaledTime σ t) then dampingFactor σ t * vMinus
        else if x < charCurve1 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * rarefactionStateV 0 x (rescaledTime σ t)
        else dampingFactor σ t * vPlus
      else
        if x < shockCurve1 0 vMinus vPlus (rescaledTime σ t) then dampingFactor σ t * vMinus
        else dampingFactor σ t * vPlus := by rfl

theorem riemannSolWReg_def (σ : ℝ → ℝ) (vMinus wMinus vPlus wPlus x t : ℝ) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
      if vPlus < vMinus then
        if x < charCurve1 0 vMinus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else if x < charCurve1 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (wMinus / vMinus * rarefactionStateV 0 x (rescaledTime σ t))
        else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (vPlus * wMinus / vMinus)
        else dampingFactor σ t * wPlus
      else if vMinus = vPlus then
        if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else dampingFactor σ t * wPlus
      else if vMinus = 0 then
        if x < contactCurve2 0 vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else dampingFactor σ t * wPlus
      else
        if x < shockCurve1 0 vMinus vPlus (rescaledTime σ t) then dampingFactor σ t * wMinus
        else if x < contactCurve2 0 vPlus (rescaledTime σ t) then
          dampingFactor σ t * (vPlus * wMinus / vMinus)
        else dampingFactor σ t * wPlus := by rfl

theorem riemannDeltaWeight_def (σ : ℝ → ℝ) (vMinus wMinus vPlus t : ℝ) :
    riemannDeltaWeight σ vMinus wMinus vPlus t =
      if vMinus = 0 ∧ 0 < vPlus ∧ 0 ≤ t then
        dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t
      else 0 := by rfl

@[simp] theorem riemannSolV_zero (σ : ℝ → ℝ) (vMinus vPlus x : ℝ) :
    riemannSolV σ vMinus vPlus x 0 = riemannInitV vMinus vPlus x := by
  simp only [riemannSolV, riemannInitV, dampingFactor_zero, rescaledTime_zero, charCurve1_zero,
    shockCurve1_zero, one_mul]; split_ifs <;> rfl

@[simp] theorem riemannSolWReg_zero (σ : ℝ → ℝ) (vMinus wMinus vPlus wPlus x : ℝ) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x 0 = riemannInitW wMinus wPlus x := by
  simp only [riemannSolWReg, riemannInitW, dampingFactor_zero, rescaledTime_zero, charCurve1_zero,
    shockCurve1_zero, contactCurve2_zero, one_mul]; split_ifs <;> rfl

@[simp] theorem riemannDeltaWeight_zero (σ : ℝ → ℝ) (vMinus wMinus vPlus : ℝ) :
    riemannDeltaWeight σ vMinus wMinus vPlus 0 = 0 := by simp [riemannDeltaWeight]

/-! #### Wave-region evaluation lemmas -/

theorem riemannSolV_of_rare_left (σ : ℝ → ℝ) {vMinus vPlus x t : ℝ} (hv : vPlus < vMinus)
    (hx : x < charCurve1 0 vMinus (rescaledTime σ t)) :
    riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vMinus := by simp [riemannSolV, hv, hx]

/-- Inside `[g(t; v_-), g(t; v_+)]` for `0 ≤ vPlus < vMinus` and `0 < rescaledTime σ t`,
`riemannSolV` equals `h(t) * rarefactionStateV 0 x (rescaledTime σ t)`. -/
theorem riemannSolV_of_rare_fan (σ : ℝ → ℝ) {vMinus vPlus x t : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus < vMinus) (hτ : 0 < rescaledTime σ t)
    (hx₁ : charCurve1 0 vMinus (rescaledTime σ t) ≤ x)
    (hx₂ : x ≤ charCurve1 0 vPlus (rescaledTime σ t)) :
    riemannSolV σ vMinus vPlus x t =
      dampingFactor σ t * rarefactionStateV 0 x (rescaledTime σ t) := by
  simp only [riemannSolV, hv, ↓reduceIte, not_lt.mpr hx₁]
  rcases lt_or_eq_of_le hx₂ with hlt | rfl
  · simp [hlt]
  · simp only [lt_irrefl, ↓reduceIte]; rw [rarefactionStateV_charCurve1 0 hvPlus hτ]

theorem riemannSolV_of_rare_right (σ : ℝ → ℝ) {vMinus vPlus x t : ℝ} (hv : vPlus < vMinus)
    (hx₁ : charCurve1 0 vMinus (rescaledTime σ t) ≤ x)
    (hx₂ : charCurve1 0 vPlus (rescaledTime σ t) ≤ x) :
    riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vPlus := by
  simp [riemannSolV, hv, not_lt.mpr hx₁, not_lt.mpr hx₂]

theorem riemannSolWReg_of_rare_left (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : vPlus < vMinus) (hx : x < charCurve1 0 vMinus (rescaledTime σ t)) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wMinus := by
  simp [riemannSolWReg, hv, hx]

theorem riemannSolWReg_of_rare_fan (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : vPlus < vMinus)
    (hx₁ : charCurve1 0 vMinus (rescaledTime σ t) ≤ x)
    (hx₂ : x < charCurve1 0 vPlus (rescaledTime σ t)) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
      dampingFactor σ t * (wMinus / vMinus * rarefactionStateV 0 x (rescaledTime σ t)) := by
  simp [riemannSolWReg, hv, not_lt.mpr hx₁, hx₂]

theorem riemannSolWReg_of_rare_mid (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : vPlus < vMinus)
    (hx₁ : charCurve1 0 vMinus (rescaledTime σ t) ≤ x)
    (hx₂ : charCurve1 0 vPlus (rescaledTime σ t) ≤ x)
    (hx₃ : x < contactCurve2 0 vPlus (rescaledTime σ t)) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
      dampingFactor σ t * (vPlus * wMinus / vMinus) := by
  simp [riemannSolWReg, hv, not_lt.mpr hx₁, not_lt.mpr hx₂, hx₃]

theorem riemannSolWReg_of_rare_right (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : vPlus < vMinus)
    (hx₁ : charCurve1 0 vMinus (rescaledTime σ t) ≤ x)
    (hx₂ : charCurve1 0 vPlus (rescaledTime σ t) ≤ x)
    (hx₃ : contactCurve2 0 vPlus (rescaledTime σ t) ≤ x) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wPlus := by
  simp [riemannSolWReg, hv, not_lt.mpr hx₁, not_lt.mpr hx₂, not_lt.mpr hx₃]

theorem riemannSolV_of_eq (σ : ℝ → ℝ) (v x t : ℝ) :
    riemannSolV σ v v x t = dampingFactor σ t * v := by
  simp only [riemannSolV, lt_irrefl, ↓reduceIte]; split_ifs <;> rfl

theorem riemannSolWReg_of_eq_left (σ : ℝ → ℝ) (v wMinus wPlus : ℝ) {x t : ℝ}
    (hx : x < contactCurve2 0 v (rescaledTime σ t)) :
    riemannSolWReg σ v wMinus v wPlus x t = dampingFactor σ t * wMinus := by
  simp [riemannSolWReg, hx]

theorem riemannSolWReg_of_eq_right (σ : ℝ → ℝ) (v wMinus wPlus : ℝ) {x t : ℝ}
    (hx : contactCurve2 0 v (rescaledTime σ t) ≤ x) :
    riemannSolWReg σ v wMinus v wPlus x t = dampingFactor σ t * wPlus := by
  simp [riemannSolWReg, not_lt.mpr hx]

theorem riemannSolV_of_shock_left (σ : ℝ → ℝ) {vMinus vPlus x t : ℝ} (hv : vMinus ≤ vPlus)
    (hx : x < shockCurve1 0 vMinus vPlus (rescaledTime σ t)) :
    riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vMinus := by
  simp [riemannSolV, not_lt.mpr hv, hx]

theorem riemannSolV_of_shock_right (σ : ℝ → ℝ) {vMinus vPlus x t : ℝ} (hv : vMinus ≤ vPlus)
    (hx : shockCurve1 0 vMinus vPlus (rescaledTime σ t) ≤ x) :
    riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vPlus := by
  simp [riemannSolV, not_lt.mpr hv, not_lt.mpr hx]

theorem riemannSolWReg_of_shock_left (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv₀ : 0 < vMinus) (hv : vMinus < vPlus)
    (hx : x < shockCurve1 0 vMinus vPlus (rescaledTime σ t)) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wMinus := by
  simp [riemannSolWReg, not_lt.mpr hv.le, hv.ne, hv₀.ne', hx]

theorem riemannSolWReg_of_shock_mid (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv₀ : 0 < vMinus) (hv : vMinus < vPlus)
    (hx₁ : shockCurve1 0 vMinus vPlus (rescaledTime σ t) ≤ x)
    (hx₂ : x < contactCurve2 0 vPlus (rescaledTime σ t)) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
      dampingFactor σ t * (vPlus * wMinus / vMinus) := by
  simp [riemannSolWReg, not_lt.mpr hv.le, hv.ne, hv₀.ne', not_lt.mpr hx₁, hx₂]

theorem riemannSolWReg_of_shock_right (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv₀ : 0 < vMinus) (hv : vMinus < vPlus)
    (hx₁ : shockCurve1 0 vMinus vPlus (rescaledTime σ t) ≤ x)
    (hx₂ : contactCurve2 0 vPlus (rescaledTime σ t) ≤ x) :
    riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wPlus := by
  simp [riemannSolWReg, not_lt.mpr hv.le, hv.ne, hv₀.ne', not_lt.mpr hx₁, not_lt.mpr hx₂]

theorem riemannSolV_of_deltaShock_left (σ : ℝ → ℝ) {vPlus x t : ℝ} (hv : 0 ≤ vPlus)
    (hx : x < contactCurve2 0 vPlus (rescaledTime σ t)) :
    riemannSolV σ 0 vPlus x t = 0 := by
  simp [riemannSolV, not_lt.mpr hv, shockCurve1_zero_left, hx]

theorem riemannSolV_of_deltaShock_right (σ : ℝ → ℝ) {vPlus x t : ℝ} (hv : 0 ≤ vPlus)
    (hx : contactCurve2 0 vPlus (rescaledTime σ t) ≤ x) :
    riemannSolV σ 0 vPlus x t = dampingFactor σ t * vPlus := by
  simp [riemannSolV, not_lt.mpr hv, shockCurve1_zero_left, not_lt.mpr hx]

/-- Exact delta-shock curve assignment `v_δ(t) = dampingFactor σ t * vPlus` along
`x = contactCurve2 0 vPlus (rescaledTime σ t)` when `vMinus = 0` and `0 ≤ vPlus`. -/
theorem riemannSolV_on_deltaShock (σ : ℝ → ℝ) {vPlus : ℝ} (hv : 0 ≤ vPlus) (t : ℝ) :
    riemannSolV σ 0 vPlus (contactCurve2 0 vPlus (rescaledTime σ t)) t =
      dampingFactor σ t * vPlus :=
  riemannSolV_of_deltaShock_right σ hv le_rfl

theorem riemannSolWReg_of_deltaShock_left (σ : ℝ → ℝ) {vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : 0 ≤ vPlus) (hx : x < contactCurve2 0 vPlus (rescaledTime σ t)) :
    riemannSolWReg σ 0 wMinus vPlus wPlus x t = dampingFactor σ t * wMinus := by
  simp only [riemannSolWReg, not_lt.mpr hv, ↓reduceIte, hx]; split_ifs <;> rfl

theorem riemannSolWReg_of_deltaShock_right (σ : ℝ → ℝ) {vPlus : ℝ} (wMinus wPlus : ℝ)
    {x t : ℝ} (hv : 0 ≤ vPlus) (hx : contactCurve2 0 vPlus (rescaledTime σ t) ≤ x) :
    riemannSolWReg σ 0 wMinus vPlus wPlus x t = dampingFactor σ t * wPlus := by
  simp only [riemannSolWReg, not_lt.mpr hv, ↓reduceIte, not_lt.mpr hx]; split_ifs <;> rfl

theorem riemannDeltaWeight_of_deltaShock (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus : ℝ) {t : ℝ}
    (hvMinus : vMinus = 0) (hvPlus : 0 < vPlus) (ht : 0 ≤ t) :
    riemannDeltaWeight σ vMinus wMinus vPlus t =
      dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t := by
  simp [riemannDeltaWeight, hvMinus, hvPlus, ht]

theorem riemannDeltaWeight_of_classical (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (wMinus : ℝ) (t : ℝ)
    (h : vMinus ≠ 0 ∨ vPlus ≤ 0) :
    riemannDeltaWeight σ vMinus wMinus vPlus t = 0 := by
  rcases h with hne | hle <;> simp [riemannDeltaWeight, *]

/-- Continuity of `riemannDeltaWeight σ vMinus wMinus vPlus` on `ℝ` for continuous `σ`. -/
theorem continuous_riemannDeltaWeight {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vPlus : ℝ) :
    Continuous (riemannDeltaWeight σ vMinus wMinus vPlus) := by
  by_cases hv : vMinus = 0 ∧ 0 < vPlus
  · have hfn : riemannDeltaWeight σ vMinus wMinus vPlus = fun t ↦
        if 0 ≤ t then dampingFactor σ t * (wMinus * vPlus / (1 + vPlus)) * rescaledTime σ t
        else 0 := funext fun t ↦ by simp [riemannDeltaWeight, hv.1, hv.2]
    rw [hfn]
    refine Continuous.if_le (((continuous_dampingFactor hσ).mul continuous_const).mul
      (continuous_rescaledTime hσ)) continuous_const continuous_const continuous_id ?_
    rintro t rfl; simp
  · have hzero : riemannDeltaWeight σ vMinus wMinus vPlus = fun _ ↦ 0 := by
      ext t; simp only [riemannDeltaWeight, ite_eq_right_iff]
      rintro ⟨h1, h2, -⟩; exact False.elim (hv ⟨h1, h2⟩)
    rw [hzero]; exact continuous_const

/-- Generalized Rankine–Hugoniot ODE `α'(t) = -σ(t) α(t) + wMinus * vPlus / (1 + vPlus)` for the
delta-shock weight at `0 < t` when `vMinus = 0 < vPlus`. -/
theorem hasDerivAt_riemannDeltaWeight_pos {σ : ℝ → ℝ} (hσ : Continuous σ) (wMinus : ℝ)
    {vPlus t : ℝ} (hvPlus : 0 < vPlus) (ht : 0 < t) :
    HasDerivAt (riemannDeltaWeight σ 0 wMinus vPlus)
      (-σ t * riemannDeltaWeight σ 0 wMinus vPlus t + wMinus * vPlus / (1 + vPlus)) t := by
  let c := wMinus * vPlus / (1 + vPlus)
  have hd := ((hasDerivAt_dampingFactor hσ t).mul_const c).mul (hasDerivAt_rescaledTime hσ t)
  have hne := dampingFactor_ne_zero σ t
  have hprod : HasDerivAt (fun s ↦ dampingFactor σ s * c * rescaledTime σ s)
      (-σ t * (dampingFactor σ t * c * rescaledTime σ t) + c) t := hd.congr_deriv (by field_simp)
  have heq : riemannDeltaWeight σ 0 wMinus vPlus =ᶠ[nhds t]
      fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact riemannDeltaWeight_of_deltaShock σ wMinus rfl hvPlus hs.le
  rw [riemannDeltaWeight_of_deltaShock σ wMinus rfl hvPlus ht.le]
  exact hprod.congr_of_eventuallyEq heq

/-! #### Measurability, nonnegativity, and uniform compact bounds -/

/-- Joint Borel measurability of `(x, t) ↦ riemannSolV σ vMinus vPlus x t` for continuous `σ`. -/
theorem measurable_uncurry_riemannSolV {σ : ℝ → ℝ} (hσ : Continuous σ) (vMinus vPlus : ℝ) :
    Measurable (Function.uncurry (riemannSolV σ vMinus vPlus)) := by
  have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
    (continuous_dampingFactor hσ).measurable.comp measurable_snd
  have mτ : Measurable (fun p : ℝ × ℝ ↦ rescaledTime σ p.2) :=
    (continuous_rescaledTime hσ).measurable.comp measurable_snd
  have mc1 : ∀ v : ℝ, Measurable (fun p : ℝ × ℝ ↦ charCurve1 0 v (rescaledTime σ p.2)) :=
    fun v ↦ measurable_const.add (mτ.div_const _)
  have ms1 : Measurable (fun p : ℝ × ℝ ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ p.2)) :=
    measurable_const.add (mτ.div_const _)
  have mrare : Measurable (fun p : ℝ × ℝ ↦ rarefactionStateV 0 p.1 (rescaledTime σ p.2)) :=
    (Real.continuous_sqrt.measurable.comp (mτ.div (measurable_fst.sub_const 0))).sub_const 1
  change Measurable fun p : ℝ × ℝ ↦ riemannSolV σ vMinus vPlus p.1 p.2
  simp only [riemannSolV]
  split_ifs
  · exact Measurable.ite (measurableSet_lt measurable_fst (mc1 vMinus)) (mh.mul_const vMinus)
      (Measurable.ite (measurableSet_lt measurable_fst (mc1 vPlus)) (mh.mul mrare)
        (mh.mul_const vPlus))
  · exact Measurable.ite (measurableSet_lt measurable_fst ms1) (mh.mul_const vMinus)
      (mh.mul_const vPlus)

/-- Joint Borel measurability of `(x, t) ↦ riemannSolWReg σ vMinus wMinus vPlus wPlus x t` for
continuous `σ`. -/
theorem measurable_uncurry_riemannSolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vPlus wPlus : ℝ) :
    Measurable (Function.uncurry (riemannSolWReg σ vMinus wMinus vPlus wPlus)) := by
  have mh : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
    (continuous_dampingFactor hσ).measurable.comp measurable_snd
  have mτ : Measurable (fun p : ℝ × ℝ ↦ rescaledTime σ p.2) :=
    (continuous_rescaledTime hσ).measurable.comp measurable_snd
  have mc1 : ∀ v : ℝ, Measurable (fun p : ℝ × ℝ ↦ charCurve1 0 v (rescaledTime σ p.2)) :=
    fun v ↦ measurable_const.add (mτ.div_const _)
  have ms1 : Measurable (fun p : ℝ × ℝ ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ p.2)) :=
    measurable_const.add (mτ.div_const _)
  have mj2 : Measurable (fun p : ℝ × ℝ ↦ contactCurve2 0 vPlus (rescaledTime σ p.2)) :=
    measurable_const.add (mτ.div_const _)
  have mrare : Measurable (fun p : ℝ × ℝ ↦ rarefactionStateV 0 p.1 (rescaledTime σ p.2)) :=
    (Real.continuous_sqrt.measurable.comp (mτ.div (measurable_fst.sub_const 0))).sub_const 1
  change Measurable fun p : ℝ × ℝ ↦ riemannSolWReg σ vMinus wMinus vPlus wPlus p.1 p.2
  simp only [riemannSolWReg]
  split_ifs
  · exact Measurable.ite (measurableSet_lt measurable_fst (mc1 vMinus)) (mh.mul_const wMinus)
      (Measurable.ite (measurableSet_lt measurable_fst (mc1 vPlus))
        (mh.mul (mrare.const_mul (wMinus / vMinus)))
        (Measurable.ite (measurableSet_lt measurable_fst mj2)
          (mh.mul_const (vPlus * wMinus / vMinus)) (mh.mul_const wPlus)))
  · exact Measurable.ite (measurableSet_lt measurable_fst mj2) (mh.mul_const wMinus)
      (mh.mul_const wPlus)
  · exact Measurable.ite (measurableSet_lt measurable_fst mj2) (mh.mul_const wMinus)
      (mh.mul_const wPlus)
  · exact Measurable.ite (measurableSet_lt measurable_fst ms1) (mh.mul_const wMinus)
      (Measurable.ite (measurableSet_lt measurable_fst mj2)
        (mh.mul_const (vPlus * wMinus / vMinus)) (mh.mul_const wPlus))

/-- Borel measurability of `riemannDeltaWeight σ vMinus wMinus vPlus` for continuous `σ`. -/
theorem measurable_riemannDeltaWeight {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vPlus : ℝ) :
    Measurable (riemannDeltaWeight σ vMinus wMinus vPlus) :=
  (continuous_riemannDeltaWeight hσ vMinus wMinus vPlus).measurable

private lemma rescaledTime_pos_of_charCurve1_lt {vMinus vPlus τ : ℝ} (hvPlus : 0 ≤ vPlus)
    (hv : vPlus < vMinus) (hlt : charCurve1 0 vMinus τ < charCurve1 0 vPlus τ) : 0 < τ := by
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le hle with hneg | rfl
  · have hpos := charCurve1_lt_charCurve1 (x₀ := 0) (by linarith) hv (neg_pos.mpr hneg)
    simp only [charCurve1, zero_add, neg_div] at hpos hlt; linarith
  · simp at hlt

/-- Pointwise interval enclosure `h(t) * min vMinus vPlus ≤ riemannSolV ≤ h(t) * max vMinus vPlus`
whenever `0 ≤ vPlus`. -/
theorem riemannSolV_mem_Icc (σ : ℝ → ℝ) (vMinus : ℝ) {vPlus : ℝ} (hvPlus : 0 ≤ vPlus)
    (x t : ℝ) :
    dampingFactor σ t * min vMinus vPlus ≤ riemannSolV σ vMinus vPlus x t ∧
      riemannSolV σ vMinus vPlus x t ≤ dampingFactor σ t * max vMinus vPlus := by
  have hh := dampingFactor_nonneg σ t
  simp only [riemannSolV]
  split_ifs with hv hx₁ hx₂
  · exact ⟨mul_le_mul_of_nonneg_left (min_le_left _ _) hh,
      mul_le_mul_of_nonneg_left (le_max_left _ _) hh⟩
  · have hx_lo : charCurve1 0 vMinus (rescaledTime σ t) ≤ x := not_lt.mp hx₁
    have hτ := rescaledTime_pos_of_charCurve1_lt hvPlus hv (hx_lo.trans_lt hx₂)
    have hbds := rarefactionStateV_bounds hx_lo hx₂.le hvPlus hv.le hτ
    exact ⟨mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hbds.1) hh,
      mul_le_mul_of_nonneg_left (hbds.2.trans (le_max_left _ _)) hh⟩
  all_goals first
    | exact ⟨mul_le_mul_of_nonneg_left (min_le_left _ _) hh,
        mul_le_mul_of_nonneg_left (le_max_left _ _) hh⟩
    | exact ⟨mul_le_mul_of_nonneg_left (min_le_right _ _) hh,
        mul_le_mul_of_nonneg_left (le_max_right _ _) hh⟩

/-- Global nonnegativity `0 ≤ riemannSolV σ vMinus vPlus x t` whenever `0 ≤ vMinus` and
`0 ≤ vPlus`. -/
theorem riemannSolV_nonneg (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 ≤ vPlus) (x t : ℝ) :
    0 ≤ riemannSolV σ vMinus vPlus x t :=
  (mul_nonneg (dampingFactor_nonneg σ t) (le_min hvMinus hvPlus)).trans
    (riemannSolV_mem_Icc σ vMinus hvPlus x t).1

/-- Pointwise spatial bound on `|riemannSolV σ vMinus vPlus x t|` for `0 ≤ vMinus`, `0 ≤ vPlus`. -/
theorem abs_riemannSolV_le (σ : ℝ → ℝ) {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus)
    (hvPlus : 0 ≤ vPlus) (x t : ℝ) :
    |riemannSolV σ vMinus vPlus x t| ≤ dampingFactor σ t * max vMinus vPlus := by
  rw [abs_of_nonneg (riemannSolV_nonneg σ hvMinus hvPlus x t)]
  exact (riemannSolV_mem_Icc σ vMinus hvPlus x t).2

/-- Pointwise spatial bound on `|riemannSolWReg σ vMinus wMinus vPlus wPlus x t|` for
`0 ≤ vPlus`. -/
theorem abs_riemannSolWReg_le (σ : ℝ → ℝ) (vMinus wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ)
    (hvPlus : 0 ≤ vPlus) (x t : ℝ) :
    |riemannSolWReg σ vMinus wMinus vPlus wPlus x t| ≤
      dampingFactor σ t * max |wMinus| (max |wPlus| |vPlus * wMinus / vMinus|) := by
  let B := max |wMinus| (max |wPlus| |vPlus * wMinus / vMinus|)
  have hh := dampingFactor_nonneg σ t
  have hwMinus : |dampingFactor σ t * wMinus| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hh
  have hwPlus : |dampingFactor σ t * wPlus| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hh
  have hwMid : |dampingFactor σ t * (vPlus * wMinus / vMinus)| ≤ dampingFactor σ t * B := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hh
  simp only [riemannSolWReg]
  split_ifs with hv hx₁ hx₂
  · exact hwMinus
  · have hx_lo : charCurve1 0 vMinus (rescaledTime σ t) ≤ x := not_lt.mp hx₁
    have hτ := rescaledTime_pos_of_charCurve1_lt hvPlus hv (hx_lo.trans_lt hx₂)
    have hbds := rarefactionStateV_bounds hx_lo hx₂.le hvPlus hv.le hτ
    have hvMinus_pos : 0 < vMinus := hvPlus.trans_lt hv
    have hr_nn : 0 ≤ rarefactionStateV 0 x (rescaledTime σ t) := hvPlus.trans hbds.1
    have hratio : rarefactionStateV 0 x (rescaledTime σ t) / vMinus ≤ 1 :=
      (div_le_one hvMinus_pos).mpr hbds.2
    have hfan : |dampingFactor σ t *
        (wMinus / vMinus * rarefactionStateV 0 x (rescaledTime σ t))| ≤
        dampingFactor σ t * |wMinus| := by
      rw [show wMinus / vMinus * rarefactionStateV 0 x (rescaledTime σ t) =
          wMinus * (rarefactionStateV 0 x (rescaledTime σ t) / vMinus) by ring,
        abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (div_nonneg hr_nn hvMinus_pos.le)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg wMinus) hratio) hh
    exact hfan.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hh)
  all_goals first | exact hwMinus | exact hwPlus | exact hwMid

private lemma exists_bound_dampingFactor_mul {σ : ℝ → ℝ} (hσ : Continuous σ) (B : ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M ≥ 0, ∀ p ∈ K, dampingFactor σ p.2 * B ≤ M := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ dampingFactor σ p.2 * B) :=
    ((continuous_dampingFactor hσ).comp continuous_snd).mul continuous_const
  rcases hK.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun p hp ↦ ?_⟩
  have hle : dampingFactor σ p.2 * B ≤ C :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC p hp)
  exact hle.trans (le_max_left C 0)

/-- Uniform boundedness of `riemannSolV` on every compact subset `K ⊆ ℝ × ℝ` for continuous `σ`
and `0 ≤ vMinus`, `0 ≤ vPlus`. -/
theorem exists_bound_riemannSolV_of_isCompact {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M ≥ 0, ∀ p ∈ K, |riemannSolV σ vMinus vPlus p.1 p.2| ≤ M := by
  rcases exists_bound_dampingFactor_mul hσ (max vMinus vPlus) hK with ⟨M, hM0, hM⟩
  exact ⟨M, hM0, fun p hp ↦ (abs_riemannSolV_le σ hvMinus hvPlus p.1 p.2).trans (hM p hp)⟩

/-- Uniform boundedness of `riemannSolWReg` on every compact subset `K ⊆ ℝ × ℝ` for continuous `σ`
and `0 ≤ vPlus`. -/
theorem exists_bound_riemannSolWReg_of_isCompact {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus : ℝ) {vPlus : ℝ} (wPlus : ℝ) (hvPlus : 0 ≤ vPlus)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M ≥ 0, ∀ p ∈ K, |riemannSolWReg σ vMinus wMinus vPlus wPlus p.1 p.2| ≤ M := by
  rcases exists_bound_dampingFactor_mul hσ
      (max |wMinus| (max |wPlus| |vPlus * wMinus / vMinus|)) hK with ⟨M, hM0, hM⟩
  exact ⟨M, hM0,
    fun p hp ↦ (abs_riemannSolWReg_le σ vMinus wMinus wPlus hvPlus p.1 p.2).trans (hM p hp)⟩

/-- Uniform boundedness of `riemannDeltaWeight` on every compact time set `K ⊆ ℝ` for continuous
`σ`. -/
theorem exists_bound_riemannDeltaWeight_of_isCompact {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vPlus : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    ∃ M ≥ 0, ∀ t ∈ K, |riemannDeltaWeight σ vMinus wMinus vPlus t| ≤ M := by
  rcases hK.exists_bound_of_continuousOn
      (continuous_riemannDeltaWeight hσ vMinus wMinus vPlus).continuousOn with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have hle : |riemannDeltaWeight σ vMinus wMinus vPlus t| ≤ C := by
    simpa [Real.norm_eq_abs] using hC t ht
  exact hle.trans (le_max_left C 0)

end Papers.arxiv_2607_29029
