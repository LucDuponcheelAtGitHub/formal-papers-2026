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

public import Papers.arxiv_2607_29029.Case5Stability
public import Papers.arxiv_2607_29029.Case6WeakSol
public import Papers.arxiv_2607_29029.Case7Kinematics
public import Papers.arxiv_2607_29029.ClassicalShockInteractions

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Bounded-Growth Damping, Lax–Friedrichs Scheme, Benchmarks, and Case 6 Discrepancy

Formalizes Section 4 under standard Lean axioms:
1. Bounded-growth damping `numericalSigma t = 0.0880 / (1 + max t 0)^2`, exact integral
   `0.0880 * t / (1 + t)`, limiting damping `h(t) → exp(-0.0880) > 0.91`, and `t ≤ Λ(t)`.
2. Adaptive-CFL Lax–Friedrichs scheme: CFL step positivity and bounds,
   componentwise nonnegativity invariance, and discrete finite-volume window balance.
3. Exact Section 4 benchmarks for Case 1 (Eq. (52), `T ∈ {2, 6, 12}`) and Case 7
   (Table 9, `T ∈ {3, 8, 12}`).
4. Weak-solution counterexample for the Case 6 line 1484 weight discrepancy.

## Main declarations

* `Papers.arxiv_2607_29029.numericalSigma`,
  `Papers.arxiv_2607_29029.tendsto_dampingFactor_numericalSigma`,
  `Papers.arxiv_2607_29029.tendsto_inv_dampingFactor_numericalSigma`: bounded-growth damping
  `σ(t) = 0.0880 / (1 + t)^2` and asymptotic damping factor `h(t) → exp(-0.0880)`.
* `Papers.arxiv_2607_29029.lfDt`, `Papers.arxiv_2607_29029.lfStepV`,
  `Papers.arxiv_2607_29029.lfStepW`, `Papers.arxiv_2607_29029.lfIter_nonneg`,
  `Papers.arxiv_2607_29029.lfStepW_window_balance`: adaptive-CFL Lax–Friedrichs step,
  nonnegativity invariance, and discrete finite-volume conservation.
* `Papers.arxiv_2607_29029.case1_benchmark_invariants`,
  `Papers.arxiv_2607_29029.case1_benchmark_profile_time_ordering`,
  `Papers.arxiv_2607_29029.case7_benchmark_invariants`,
  `Papers.arxiv_2607_29029.case7_benchmark_profile_time_ordering`,
  `Papers.arxiv_2607_29029.case6_benchmark_invariants`: exact analytical invariants and profile
  time orderings for the Case 1, Case 6, and Case 7 test data.
* `Papers.arxiv_2607_29029.erroneousCase6Line1484DeltaWeight`,
  `Papers.arxiv_2607_29029.not_isDistributionalWeakSolution_case6_line1484`,
  `Papers.arxiv_2607_29029.not_isCauchyWeakSolution_case6_line1484`: weak-solution refutation
  of the Case 6 line 1484 weight `(4 / 3) * h(t)`.

## Source correspondence

* Bounded-growth damping and Lax–Friedrichs finite-volume scheme: Section 4
  (`main.tex` lines 1112–1140).
* Case 1 benchmark and profile snapshot ordering (`0 < 2 < t₁ < 6 < t₂ < 12`): Section 4.1
  (Eq. (52), `main.tex` lines 1149–1215).
* Case 6 benchmark and erroneous weight display: Section 4.2 (Table 8, `main.tex` lines
  1478–1498, line 1484).
* Case 7 benchmark and profile snapshot ordering (`0 < 3 < t₁ < 8 < t₂ < 12`): Section 4.3
  (Table 9, `main.tex` lines 1510–1615).

## Formalization Notes

* `main.tex`, Case 6 numerical example (line 1484, Table 8 data): prints `(4 / 3) * h(t)`
  instead of `(8 / 3) * h(t)`, refuted by `not_isDistributionalWeakSolution_case6_line1484` and
  `not_isCauchyWeakSolution_case6_line1484`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Bounded-Growth Damping Regime -/

/-- Globally continuous bounded-growth damping rate `σ(t) = 0.0880 / (1 + max t 0) ^ 2` matching
`0.0880 / (1 + t) ^ 2` on `[0, ∞)`. -/
noncomputable def numericalSigma (t : ℝ) : ℝ := (88 / 1000 : ℝ) / (1 + max t 0) ^ 2

theorem numericalSigma_def (t : ℝ) :
    numericalSigma t = (88 / 1000 : ℝ) / (1 + max t 0) ^ 2 := by unfold numericalSigma; rfl

theorem numericalSigma_eq_case5CounterexampleSigma :
    numericalSigma = case5CounterexampleSigma := by
  ext t; rw [numericalSigma_def, case5CounterexampleSigma_def]

theorem numericalSigma_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    numericalSigma t = (88 / 1000 : ℝ) / (1 + t) ^ 2 := by rw [numericalSigma_def, max_eq_left ht]

theorem continuous_numericalSigma : Continuous numericalSigma :=
  numericalSigma_eq_case5CounterexampleSigma ▸ continuous_case5CounterexampleSigma

theorem numericalSigma_pos (t : ℝ) : 0 < numericalSigma t :=
  numericalSigma_eq_case5CounterexampleSigma ▸ case5CounterexampleSigma_pos t

theorem numericalSigma_nonneg (t : ℝ) : 0 ≤ numericalSigma t := (numericalSigma_pos t).le

/-- Exact integral `∫ s in 0..t, numericalSigma s = 0.0880 * t / (1 + t)` for `0 ≤ t`. -/
theorem integral_numericalSigma_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, numericalSigma s = (88 / 1000 : ℝ) * t / (1 + t) := by
  have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := t) fun s hs ↦
    numericalSigma_of_nonneg ((Set.uIcc_of_le ht ▸ hs).1)
  have hcont : ContinuousOn (fun s : ℝ ↦ (88 / 1000 : ℝ) / (1 + s) ^ 2) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun s hs ↦ pow_ne_zero 2 (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun u : ℝ ↦ -(88 / 1000 : ℝ) / (1 + u))
      ((88 / 1000 : ℝ) / (1 + s) ^ 2) s := fun s hs ↦ by
    have h1s : 1 + s ≠ 0 := by linarith [(Set.uIcc_of_le ht ▸ hs).1]
    exact ((hasDerivAt_const s (-(88 / 1000 : ℝ))).div
      ((hasDerivAt_id' s).const_add 1) h1s).congr_deriv (by field_simp [h1s]; ring)
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1t : 1 + t ≠ 0 := by linarith
  field_simp [h1t]; ring

/-- Exact damping factor `h(t) = exp(-0.0880 * t / (1 + t))` for `0 ≤ t`. -/
theorem dampingFactor_numericalSigma_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    dampingFactor numericalSigma t = Real.exp (-((88 / 1000 : ℝ) * t / (1 + t))) := by
  rw [dampingFactor_def, integral_numericalSigma_eq_of_nonneg ht]

/-- Bounded total damping integral `∫_0^∞ numericalSigma s ds = 0.0880`. -/
theorem tendsto_integral_numericalSigma :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, numericalSigma s) atTop (𝓝 (88 / 1000 : ℝ)) := by
  have hev : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, numericalSigma s) =ᶠ[atTop]
      fun t ↦ (88 / 1000 : ℝ) * (1 - (1 + t)⁻¹) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [integral_numericalSigma_eq_of_nonneg ht]
    have h1t : 1 + t ≠ 0 := by linarith
    field_simp [h1t]; ring
  have hlim := (tendsto_const_nhds (x := (88 / 1000 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)))
  rw [sub_zero, mul_one] at hlim
  exact hlim.congr' hev.symm

/-- Asymptotic limit `h(t) → h_∞ := exp(-0.0880)` as `t → ∞`. -/
theorem tendsto_dampingFactor_numericalSigma :
    Tendsto (dampingFactor numericalSigma) atTop (𝓝 (Real.exp (-88 / 1000 : ℝ))) := by
  rw [show dampingFactor numericalSigma = fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, numericalSigma s)
      from funext (dampingFactor_def numericalSigma),
    show (-88 / 1000 : ℝ) = -(88 / 1000 : ℝ) by norm_num]
  exact Real.continuous_exp.continuousAt.tendsto.comp tendsto_integral_numericalSigma.neg

/-- Asymptotic growth ratio `n(t) / n₀ = h(t)⁻¹ → exp(0.0880)` as `t → ∞`. -/
theorem tendsto_inv_dampingFactor_numericalSigma :
    Tendsto (fun t ↦ (dampingFactor numericalSigma t)⁻¹) atTop (𝓝 (Real.exp (88 / 1000 : ℝ))) := by
  rw [show (fun t ↦ (dampingFactor numericalSigma t)⁻¹) =
      fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, numericalSigma s) from
    funext (inv_dampingFactor_eq_exp numericalSigma)]
  exact Real.continuous_exp.continuousAt.tendsto.comp tendsto_integral_numericalSigma

/-- Concrete numerical bounds `0.912 < exp(-0.0880)` and `0.9 < exp(-0.0880)`. -/
theorem exp_neg_numericalTotal_bounds :
    (912 / 1000 : ℝ) < Real.exp (-88 / 1000 : ℝ) ∧ (9 / 10 : ℝ) < Real.exp (-88 / 1000 : ℝ) := by
  have h1 := Real.add_one_lt_exp (by norm_num : (-88 / 1000 : ℝ) ≠ 0)
  exact ⟨by linarith, by linarith⟩

/-- Concrete numerical upper bound `exp(0.0880) < 11 / 10`. -/
theorem exp_numericalTotal_lt : Real.exp (88 / 1000 : ℝ) < 11 / 10 := by
  rw [show Real.exp (88 / 1000 : ℝ) = (Real.exp (-88 / 1000 : ℝ))⁻¹ by
    rw [show (-88 / 1000 : ℝ) = -(88 / 1000 : ℝ) by norm_num, Real.exp_neg, inv_inv]]
  linarith [inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 912 / 1000) |>.mpr
    exp_neg_numericalTotal_bounds.1]

/-- Uniform positive bounds `exp(-0.0880) ≤ h(t) ≤ 1` for `0 ≤ t`. -/
theorem dampingFactor_numericalSigma_bounds {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-88 / 1000 : ℝ) ≤ dampingFactor numericalSigma t ∧
      dampingFactor numericalSigma t ≤ 1 := by
  rw [dampingFactor_numericalSigma_eq_of_nonneg ht]
  have h1t : 0 < 1 + t := by linarith
  have hnn : 0 ≤ (88 / 1000 : ℝ) * t / (1 + t) := by positivity
  have hle : (88 / 1000 : ℝ) * t / (1 + t) ≤ 88 / 1000 := by rw [div_le_iff₀ h1t]; linarith
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_one_iff.mpr (by linarith)⟩

/-- Strict decay `h(t) < 1` for all `0 < t`. -/
theorem dampingFactor_numericalSigma_lt_one {t : ℝ} (ht : 0 < t) :
    dampingFactor numericalSigma t < 1 := by
  rw [dampingFactor_numericalSigma_eq_of_nonneg ht.le, Real.exp_lt_one_iff]
  have h1t : 0 < 1 + t := by linarith
  linarith [show 0 < (88 / 1000 : ℝ) * t / (1 + t) by positivity]

/-- Lower comparison `t ≤ Λ(t)` for `0 ≤ t`. -/
theorem rescaledTime_numericalSigma_ge {t : ℝ} (ht : 0 ≤ t) :
    t ≤ rescaledTime numericalSigma t :=
  le_rescaledTime_of_nonneg continuous_numericalSigma (fun s _ ↦ numericalSigma_nonneg s) ht

/-- Strict lower comparison `t < Λ(t)` for `0 < t`. -/
theorem lt_rescaledTime_numericalSigma {t : ℝ} (ht : 0 < t) :
    t < rescaledTime numericalSigma t := by
  have hcont1 := (continuous_dampingFactor continuous_numericalSigma).inv₀
    (dampingFactor_ne_zero numericalSigma)
  have hpos : 0 < ∫ s in (0 : ℝ)..t, ((dampingFactor numericalSigma s)⁻¹ - 1) := by
    refine intervalIntegral.integral_pos ht (hcont1.sub continuous_const).continuousOn
      (fun s hs ↦ ?_) ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · linarith [one_le_inv_dampingFactor_of_nonneg continuous_numericalSigma
        (fun u _ ↦ numericalSigma_nonneg u) hs.1.le]
    · linarith [(one_lt_inv₀ (dampingFactor_pos numericalSigma (t / 2))).mpr
        (dampingFactor_numericalSigma_lt_one (by linarith))]
  change 0 < ∫ s in (0 : ℝ)..t, ((dampingFactor numericalSigma)⁻¹ s - 1) at hpos
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 t) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hpos
  change 0 < (∫ s in (0 : ℝ)..t, (dampingFactor numericalSigma s)⁻¹) - t at hpos
  rw [rescaledTime_def]; linarith

/-- Upper comparison `Λ(t) ≤ t * exp(0.0880)` for `0 ≤ t`. -/
theorem rescaledTime_numericalSigma_le {t : ℝ} (ht : 0 ≤ t) :
    rescaledTime numericalSigma t ≤ t * Real.exp (88 / 1000 : ℝ) := by
  have hcont := (continuous_dampingFactor continuous_numericalSigma).inv₀
    (dampingFactor_ne_zero numericalSigma)
  have hmono := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
    (intervalIntegrable_const (μ := volume) (c := Real.exp (88 / 1000 : ℝ))) fun s hs ↦ by
      have hinv := inv_anti₀ (Real.exp_pos _) (dampingFactor_numericalSigma_bounds hs.1).1
      rwa [show (-88 / 1000 : ℝ) = -(88 / 1000 : ℝ) by norm_num, Real.exp_neg, inv_inv] at hinv
  simpa [rescaledTime_def] using hmono

/-- Divergence `Λ(t) → +∞` as `t → +∞` under `numericalSigma`. -/
theorem tendsto_rescaledTime_numericalSigma_atTop :
    Tendsto (rescaledTime numericalSigma) atTop atTop :=
  tendsto_rescaledTime_atTop_of_nonneg continuous_numericalSigma fun s _ ↦ numericalSigma_nonneg s

/-! ### 2. Lax–Friedrichs Finite-Volume Scheme -/

/-- Uniform spatial supremum `sup_i 1 / (h + v_i)` appearing in the adaptive CFL denominator. -/
noncomputable def lfMaxInv (h : ℝ) (v : ℤ → ℝ) : ℝ := ⨆ i : ℤ, 1 / (h + v i)

/-- Adaptive Lax–Friedrichs time step `Δt^n = CFL / (σ(t^n) + (1 / Δx) * sup_i (1 / (h + v_i)))`.
-/
noncomputable def lfDt (σ : ℝ → ℝ) (Δx cfl t h : ℝ) (v : ℤ → ℝ) : ℝ :=
  cfl / (σ t + (1 / Δx) * lfMaxInv h v)

/-- Discrete damping update `h^{n+1} = h^n * exp(-σ(t^n) * Δt^n)`. -/
noncomputable def lfStepH (σ : ℝ → ℝ) (t Δt h : ℝ) : ℝ := h * Real.exp (-σ t * Δt)

/-- One Lax–Friedrichs step for the first component `v`. -/
noncomputable def lfStepV (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  (v (i - 1) + v (i + 1)) / 2 - (Δt / (2 * Δx)) *
    (langmuirFluxV h (v (i + 1)) - langmuirFluxV h (v (i - 1))) -
    (Δt / 2) * σ t * (v (i - 1) + v (i + 1))

/-- One Lax–Friedrichs step for the second component `w`. -/
noncomputable def lfStepW (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v w : ℤ → ℝ) (i : ℤ) : ℝ :=
  (w (i - 1) + w (i + 1)) / 2 - (Δt / (2 * Δx)) *
    (langmuirFluxW h (v (i + 1)) (w (i + 1)) - langmuirFluxW h (v (i - 1)) (w (i - 1))) -
    (Δt / 2) * σ t * (w (i - 1) + w (i + 1))

theorem lfMaxInv_def (h : ℝ) (v : ℤ → ℝ) :
    lfMaxInv h v = ⨆ i : ℤ, 1 / (h + v i) := by unfold lfMaxInv; rfl

theorem lfDt_def (σ : ℝ → ℝ) (Δx cfl t h : ℝ) (v : ℤ → ℝ) :
    lfDt σ Δx cfl t h v = cfl / (σ t + (1 / Δx) * lfMaxInv h v) := by unfold lfDt; rfl

theorem lfStepH_def (σ : ℝ → ℝ) (t Δt h : ℝ) :
    lfStepH σ t Δt h = h * Real.exp (-σ t * Δt) := by unfold lfStepH; rfl

theorem lfStepV_def (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    lfStepV σ Δx t Δt h v i = (v (i - 1) + v (i + 1)) / 2 -
      (Δt / (2 * Δx)) * (langmuirFluxV h (v (i + 1)) - langmuirFluxV h (v (i - 1))) -
      (Δt / 2) * σ t * (v (i - 1) + v (i + 1)) := by unfold lfStepV; rfl

theorem lfStepW_def (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    lfStepW σ Δx t Δt h v w i = (w (i - 1) + w (i + 1)) / 2 - (Δt / (2 * Δx)) *
        (langmuirFluxW h (v (i + 1)) (w (i + 1)) - langmuirFluxW h (v (i - 1)) (w (i - 1))) -
      (Δt / 2) * σ t * (w (i - 1) + w (i + 1)) := by unfold lfStepW; rfl

private noncomputable def lfIterState (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    ℝ × ℝ × (ℤ → ℝ) :=
  Nat.rec (0, h₀, v₀) (fun _ s ↦ let Δt := lfDt σ Δx cfl s.1 s.2.1 s.2.2
    (s.1 + Δt, lfStepH σ s.1 Δt s.2.1, lfStepV σ Δx s.1 Δt s.2.1 s.2.2)) n

/-- Recursive Lax–Friedrichs discrete time levels `t^0 = 0`, `t^{n+1} = t^n + Δt^n`. -/
noncomputable def lfIterTime (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) : ℝ :=
  (lfIterState σ Δx cfl h₀ v₀ n).1

/-- Recursive Lax–Friedrichs discrete damping levels `h^n`. -/
noncomputable def lfIterH (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) : ℝ :=
  (lfIterState σ Δx cfl h₀ v₀ n).2.1

/-- Recursive Lax–Friedrichs cell averages `v_i^n`. -/
noncomputable def lfIterV (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) : ℤ → ℝ :=
  (lfIterState σ Δx cfl h₀ v₀ n).2.2

/-- Recursive Lax–Friedrichs cell averages `w_i^n`. -/
noncomputable def lfIterW (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ w₀ : ℤ → ℝ) (n : ℕ) : ℤ → ℝ :=
  Nat.rec w₀ (fun k w ↦ let t := lfIterTime σ Δx cfl h₀ v₀ k; let h := lfIterH σ Δx cfl h₀ v₀ k
    let v := lfIterV σ Δx cfl h₀ v₀ k; lfStepW σ Δx t (lfDt σ Δx cfl t h v) h v w) n

@[simp] theorem lfIterTime_zero (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) :
    lfIterTime σ Δx cfl h₀ v₀ 0 = 0 := by unfold lfIterTime lfIterState; rfl

@[simp] theorem lfIterTime_succ (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    lfIterTime σ Δx cfl h₀ v₀ (n + 1) = lfIterTime σ Δx cfl h₀ v₀ n + lfDt σ Δx cfl
      (lfIterTime σ Δx cfl h₀ v₀ n) (lfIterH σ Δx cfl h₀ v₀ n) (lfIterV σ Δx cfl h₀ v₀ n) := by
  unfold lfIterTime lfIterH lfIterV lfIterState; rfl

theorem lfIterTime_def (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    lfIterTime σ Δx cfl h₀ v₀ n = match n with
      | 0 => 0
      | k + 1 => lfIterTime σ Δx cfl h₀ v₀ k + lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ k)
          (lfIterH σ Δx cfl h₀ v₀ k) (lfIterV σ Δx cfl h₀ v₀ k) := by cases n <;> simp

@[simp] theorem lfIterH_zero (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) :
    lfIterH σ Δx cfl h₀ v₀ 0 = h₀ := by unfold lfIterH lfIterState; rfl

@[simp] theorem lfIterH_succ (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    lfIterH σ Δx cfl h₀ v₀ (n + 1) = lfStepH σ (lfIterTime σ Δx cfl h₀ v₀ n)
      (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ n) (lfIterH σ Δx cfl h₀ v₀ n)
        (lfIterV σ Δx cfl h₀ v₀ n)) (lfIterH σ Δx cfl h₀ v₀ n) := by
  unfold lfIterTime lfIterH lfIterV lfIterState; rfl

theorem lfIterH_def (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    lfIterH σ Δx cfl h₀ v₀ n = match n with
      | 0 => h₀
      | k + 1 => lfStepH σ (lfIterTime σ Δx cfl h₀ v₀ k)
          (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ k) (lfIterH σ Δx cfl h₀ v₀ k)
            (lfIterV σ Δx cfl h₀ v₀ k)) (lfIterH σ Δx cfl h₀ v₀ k) := by cases n <;> simp

@[simp] theorem lfIterV_zero (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (i : ℤ) :
    lfIterV σ Δx cfl h₀ v₀ 0 i = v₀ i := by unfold lfIterV lfIterState; rfl

@[simp] theorem lfIterV_succ (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    lfIterV σ Δx cfl h₀ v₀ (n + 1) i = lfStepV σ Δx (lfIterTime σ Δx cfl h₀ v₀ n)
      (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ n) (lfIterH σ Δx cfl h₀ v₀ n)
        (lfIterV σ Δx cfl h₀ v₀ n)) (lfIterH σ Δx cfl h₀ v₀ n) (lfIterV σ Δx cfl h₀ v₀ n) i := by
  unfold lfIterTime lfIterH lfIterV lfIterState; rfl

theorem lfIterV_def (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ : ℤ → ℝ) (n : ℕ) :
    lfIterV σ Δx cfl h₀ v₀ n = match n with
      | 0 => v₀
      | k + 1 => lfStepV σ Δx (lfIterTime σ Δx cfl h₀ v₀ k)
          (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ k) (lfIterH σ Δx cfl h₀ v₀ k)
            (lfIterV σ Δx cfl h₀ v₀ k))
          (lfIterH σ Δx cfl h₀ v₀ k) (lfIterV σ Δx cfl h₀ v₀ k) := by
  cases n <;> unfold lfIterV lfIterTime lfIterH lfIterState <;> rfl

@[simp] theorem lfIterW_zero (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ w₀ : ℤ → ℝ) (i : ℤ) :
    lfIterW σ Δx cfl h₀ v₀ w₀ 0 i = w₀ i := by unfold lfIterW; rfl

@[simp] theorem lfIterW_succ (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ w₀ : ℤ → ℝ) (n : ℕ) (i : ℤ) :
    lfIterW σ Δx cfl h₀ v₀ w₀ (n + 1) i = lfStepW σ Δx (lfIterTime σ Δx cfl h₀ v₀ n)
      (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ n) (lfIterH σ Δx cfl h₀ v₀ n)
        (lfIterV σ Δx cfl h₀ v₀ n)) (lfIterH σ Δx cfl h₀ v₀ n) (lfIterV σ Δx cfl h₀ v₀ n)
      (lfIterW σ Δx cfl h₀ v₀ w₀ n) i := by unfold lfIterW; rfl

theorem lfIterW_def (σ : ℝ → ℝ) (Δx cfl h₀ : ℝ) (v₀ w₀ : ℤ → ℝ) (n : ℕ) :
    lfIterW σ Δx cfl h₀ v₀ w₀ n = match n with
      | 0 => w₀
      | k + 1 => lfStepW σ Δx (lfIterTime σ Δx cfl h₀ v₀ k)
          (lfDt σ Δx cfl (lfIterTime σ Δx cfl h₀ v₀ k) (lfIterH σ Δx cfl h₀ v₀ k)
            (lfIterV σ Δx cfl h₀ v₀ k)) (lfIterH σ Δx cfl h₀ v₀ k) (lfIterV σ Δx cfl h₀ v₀ k)
          (lfIterW σ Δx cfl h₀ v₀ w₀ k) := by cases n <;> unfold lfIterW <;> rfl

private lemma bddAbove_inv_add {h : ℝ} {v : ℤ → ℝ} (hh : 0 < h) (hv : ∀ i : ℤ, 0 ≤ v i) :
    BddAbove (Set.range fun i : ℤ ↦ 1 / (h + v i)) :=
  ⟨1 / h, by rintro _ ⟨i, rfl⟩; exact one_div_le_one_div_of_le hh (by linarith [hv i])⟩

theorem lfMaxInv_pos {h : ℝ} {v : ℤ → ℝ} (hh : 0 < h) (hv : ∀ i : ℤ, 0 ≤ v i) :
    0 < lfMaxInv h v := by
  rw [lfMaxInv_def]
  exact (one_div_pos.mpr (by linarith [hv 0])).trans_le (le_ciSup (bddAbove_inv_add hh hv) 0)

theorem inv_add_le_lfMaxInv {h : ℝ} {v : ℤ → ℝ} (hh : 0 < h) (hv : ∀ i : ℤ, 0 ≤ v i) (i : ℤ) :
    1 / (h + v i) ≤ lfMaxInv h v := by rw [lfMaxInv_def]; exact le_ciSup (bddAbove_inv_add hh hv) i

/-- Strict positivity of the adaptive CFL time step `lfDt`. -/
theorem lfDt_pos {σ : ℝ → ℝ} {Δx cfl t h : ℝ} {v : ℤ → ℝ} (hσ : 0 ≤ σ t) (hΔx : 0 < Δx)
    (hcfl : 0 < cfl) (hh : 0 < h) (hv : ∀ i : ℤ, 0 ≤ v i) : 0 < lfDt σ Δx cfl t h v := by
  rw [lfDt_def]; have hm := lfMaxInv_pos hh hv; positivity

/-- Adaptive CFL condition `Δt * (σ(t) + 1 / (Δx * (h + v_i))) ≤ 1` for every cell `i : ℤ`. -/
theorem lfDt_mul_cfl_le {σ : ℝ → ℝ} {Δx cfl t h : ℝ} {v : ℤ → ℝ} (hσ : 0 ≤ σ t) (hΔx : 0 < Δx)
    (_hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) (hh : 0 < h) (hv : ∀ i : ℤ, 0 ≤ v i) (i : ℤ) :
    lfDt σ Δx cfl t h v * (σ t + 1 / (Δx * (h + v i))) ≤ 1 := by
  have hm := lfMaxInv_pos hh hv; have hden : 0 < σ t + (1 / Δx) * lfMaxInv h v := by positivity
  have hle : σ t + 1 / (Δx * (h + v i)) ≤ σ t + (1 / Δx) * lfMaxInv h v := by
    rw [show 1 / (Δx * (h + v i)) = (1 / Δx) * (1 / (h + v i)) by simp only [one_div, mul_inv]]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (inv_add_le_lfMaxInv hh hv i) (one_div_pos.mpr hΔx).le) (σ t)
  rw [lfDt_def, div_mul_eq_mul_div, div_le_one hden]
  have hhv : 0 < h + v i := by linarith [hv i]
  exact (mul_le_mul_of_nonneg_right hcfl1 (by positivity)).trans (by linarith)

/-- Convex-like two-neighbor decomposition of `lfStepW`. -/
theorem lfStepW_eq_combo (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    lfStepW σ Δx t Δt h v w i =
      (w (i + 1) / 2) * (1 - Δt * (σ t + 1 / (Δx * (h + v (i + 1))))) +
        (w (i - 1) / 2) * (1 - Δt * σ t + Δt / (Δx * (h + v (i - 1)))) := by
  rw [lfStepW_def, langmuirFluxW_def, langmuirFluxW_def]; simp only [div_eq_mul_inv, mul_inv]; ring

theorem lfStepV_eq_lfStepW_self (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    lfStepV σ Δx t Δt h v i = lfStepW σ Δx t Δt h v v i := by
  rw [lfStepV_def, lfStepW_def, langmuirFluxV_def, langmuirFluxV_def,
    langmuirFluxW_def, langmuirFluxW_def]

/-- Nonnegativity preservation for `lfStepW` under the adaptive CFL time step. -/
theorem lfStepW_nonneg {σ : ℝ → ℝ} {Δx cfl t h : ℝ} {v w : ℤ → ℝ} (hσ : 0 ≤ σ t)
    (hΔx : 0 < Δx) (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) (hh : 0 < h)
    (hv : ∀ i : ℤ, 0 ≤ v i) (hw : ∀ i : ℤ, 0 ≤ w i) (i : ℤ) :
    0 ≤ lfStepW σ Δx t (lfDt σ Δx cfl t h v) h v w i := by
  set Δt := lfDt σ Δx cfl t h v
  have hΔt := lfDt_pos hσ hΔx hcfl0 hh hv
  have hcfl_r := lfDt_mul_cfl_le hσ hΔx hcfl0 hcfl1 hh hv (i + 1)
  have hcfl_l := lfDt_mul_cfl_le hσ hΔx hcfl0 hcfl1 hh hv (i - 1)
  have hl_pos : 0 < Δx * (h + v (i - 1)) := mul_pos hΔx (by linarith [hv (i - 1)])
  have hσΔt : Δt * σ t ≤ 1 := by
    have : 0 ≤ Δt / (Δx * (h + v (i - 1))) := div_nonneg hΔt.le hl_pos.le
    linarith [show Δt * (σ t + 1 / (Δx * (h + v (i - 1)))) =
      Δt * σ t + Δt / (Δx * (h + v (i - 1))) by ring]
  rw [lfStepW_eq_combo]
  exact add_nonneg (mul_nonneg (div_nonneg (hw (i + 1)) zero_le_two) (sub_nonneg.mpr hcfl_r))
    (mul_nonneg (div_nonneg (hw (i - 1)) zero_le_two)
      (add_nonneg (sub_nonneg.mpr hσΔt) (div_nonneg hΔt.le hl_pos.le)))

/-- Nonnegativity preservation for `lfStepV` under the adaptive CFL time step. -/
theorem lfStepV_nonneg {σ : ℝ → ℝ} {Δx cfl t h : ℝ} {v : ℤ → ℝ} (hσ : 0 ≤ σ t)
    (hΔx : 0 < Δx) (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) (hh : 0 < h)
    (hv : ∀ i : ℤ, 0 ≤ v i) (i : ℤ) :
    0 ≤ lfStepV σ Δx t (lfDt σ Δx cfl t h v) h v i := by
  rw [lfStepV_eq_lfStepW_self]; exact lfStepW_nonneg hσ hΔx hcfl0 hcfl1 hh hv hv i

/-- Inductive invariance of `0 ≤ t^n`, `0 < h^n`, `0 ≤ v_i^n`, and `0 ≤ w_i^n` for all `n : ℕ`.
-/
theorem lfIter_nonneg {σ : ℝ → ℝ} (hσ : ∀ t ≥ 0, 0 ≤ σ t) {Δx cfl h₀ : ℝ}
    (hΔx : 0 < Δx) (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) (hh₀ : 0 < h₀)
    {v₀ w₀ : ℤ → ℝ} (hv₀ : ∀ i : ℤ, 0 ≤ v₀ i) (hw₀ : ∀ i : ℤ, 0 ≤ w₀ i) (n : ℕ) :
    0 ≤ lfIterTime σ Δx cfl h₀ v₀ n ∧ 0 < lfIterH σ Δx cfl h₀ v₀ n ∧
      (∀ i : ℤ, 0 ≤ lfIterV σ Δx cfl h₀ v₀ n i) ∧
      (∀ i : ℤ, 0 ≤ lfIterW σ Δx cfl h₀ v₀ w₀ n i) := by
  induction n with
  | zero => exact ⟨le_rfl, hh₀, hv₀, hw₀⟩
  | succ k ih =>
    rcases ih with ⟨ht, hh, hv, hw⟩
    have hσk := hσ _ ht; have hΔt := lfDt_pos hσk hΔx hcfl0 hh hv
    refine ⟨add_nonneg ht hΔt.le, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [lfIterH_succ, lfStepH_def]; exact mul_pos hh (Real.exp_pos _)
    · rw [lfIterV_succ]; exact lfStepV_nonneg hσk hΔx hcfl0 hcfl1 hh hv i
    · rw [lfIterW_succ]; exact lfStepW_nonneg hσk hΔx hcfl0 hcfl1 hh hv hw i

private lemma icc_succ_eq (a : ℤ) (k : ℕ) :
    Finset.Icc a (a + (k + 1 : ℕ)) = insert (a + (k + 1 : ℕ)) (Finset.Icc a (a + (k : ℕ))) ∧
    (a + (k + 1 : ℕ)) ∉ Finset.Icc a (a + (k : ℕ)) :=
  ⟨by ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
   by simp only [Finset.mem_Icc]; omega⟩

private lemma sum_Icc_int_diff (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Icc a (a + n), (f (i + 1) - f (i - 1)) =
      (f (a + n) + f (a + n + 1)) - (f (a - 1) + f a) := by
  induction n with
  | zero => simp only [CharP.cast_eq_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]; ring
  | succ k ih =>
    obtain ⟨hIcc, hnot⟩ := icc_succ_eq a k
    rw [hIcc, Finset.sum_insert hnot, ih]; push_cast
    simp only [← add_assoc, add_sub_cancel_right]; ring

private lemma sum_Icc_int_avg (g : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Icc a (a + n), (g (i - 1) + g (i + 1)) / 2 = (∑ i ∈ Finset.Icc a (a + n), g i) +
      (g (a - 1) - g a - g (a + n) + g (a + n + 1)) / 2 := by
  induction n with
  | zero => simp only [CharP.cast_eq_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]; ring
  | succ k ih =>
    obtain ⟨hIcc, hnot⟩ := icc_succ_eq a k
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]; push_cast
    simp only [← add_assoc, add_sub_cancel_right]; ring

/-- Exact discrete finite-volume balance identity for `lfStepW` over `Finset.Icc (-N) N`. -/
theorem lfStepW_window_balance (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v w : ℤ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, lfStepW σ Δx t Δt h v w i =
      (1 - Δt * σ t) * ((∑ i ∈ Finset.Icc (-(N : ℤ)) N, w i) +
          (w (-(N : ℤ) - 1) - w (-(N : ℤ)) - w N + w (N + 1)) / 2) -
        (Δt / (2 * Δx)) *
          ((langmuirFluxW h (v N) (w N) + langmuirFluxW h (v (N + 1)) (w (N + 1))) -
            (langmuirFluxW h (v (-(N : ℤ) - 1)) (w (-(N : ℤ) - 1)) +
              langmuirFluxW h (v (-(N : ℤ))) (w (-(N : ℤ))))) := by
  have heq : (N : ℤ) = -(N : ℤ) + ((2 * N : ℕ) : ℤ) := by push_cast; ring
  have h1 := sum_Icc_int_avg w (-(N : ℤ)) (2 * N)
  have h2 := sum_Icc_int_diff (fun i ↦ langmuirFluxW h (v i) (w i)) (-(N : ℤ)) (2 * N)
  rw [← heq] at h1 h2
  have hstep : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, lfStepW σ Δx t Δt h v w i =
      (1 - Δt * σ t) * ∑ i ∈ Finset.Icc (-(N : ℤ)) N, (w (i - 1) + w (i + 1)) / 2 -
        (Δt / (2 * Δx)) * ∑ i ∈ Finset.Icc (-(N : ℤ)) N,
          (langmuirFluxW h (v (i + 1)) (w (i + 1)) - langmuirFluxW h (v (i - 1)) (w (i - 1))) := by
    simp_rw [lfStepW_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hstep, h1, h2]

/-- Exact discrete finite-volume balance identity for `lfStepV` over `Finset.Icc (-N) N`. -/
theorem lfStepV_window_balance (σ : ℝ → ℝ) (Δx t Δt h : ℝ) (v : ℤ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, lfStepV σ Δx t Δt h v i =
      (1 - Δt * σ t) * ((∑ i ∈ Finset.Icc (-(N : ℤ)) N, v i) +
          (v (-(N : ℤ) - 1) - v (-(N : ℤ)) - v N + v (N + 1)) / 2) -
        (Δt / (2 * Δx)) * ((langmuirFluxV h (v N) + langmuirFluxV h (v (N + 1))) -
          (langmuirFluxV h (v (-(N : ℤ) - 1)) + langmuirFluxV h (v (-(N : ℤ))))) := by
  simp_rw [lfStepV_eq_lfStepW_self, langmuirFluxV_def]
  simpa only [langmuirFluxW_def] using lfStepW_window_balance σ Δx t Δt h v v N

/-! ### 3. Section 4 Exact Benchmarks: Case 1 and Case 7 -/

private lemma lt_of_mul_le_rescaledTime {t u τ : ℝ} (ht : 0 < t)
    (hu : rescaledTime numericalSigma u = τ) (hle : t * (11 / 10) ≤ τ) : t < u :=
  (strictMono_rescaledTime continuous_numericalSigma).lt_iff_lt.mp <| by
    have h1 := rescaledTime_numericalSigma_le ht.le
    have h2 := mul_lt_mul_of_pos_left exp_numericalTotal_lt ht; linarith

private lemma lt_of_rescaledTime_lt {t u τ : ℝ} (hu : 0 ≤ u)
    (ht : rescaledTime numericalSigma t = τ) (hlt : τ < u) : t < u :=
  (strictMono_rescaledTime continuous_numericalSigma).lt_iff_lt.mp <| by
    have := rescaledTime_numericalSigma_ge hu; linarith

/-- Exact Case 1 benchmark interaction invariants and intermediate states for
`(vMinus, wMinus) = (1, 2)`, `(vMid, wMid) = (2, 3)`, `(vPlus, wPlus) = (4, 1)`, `ε = 1 / 2`. -/
theorem case1_benchmark_invariants :
    shockRightTau1 2 4 (1 / 2) = 15 / 4 ∧ shockRightX1 4 (1 / 2) = 3 / 4 ∧
    case1Tau2 1 2 4 (1 / 2) = 10 ∧
    case1Tau2 1 2 4 (1 / 2) - shockRightTau1 2 4 (1 / 2) = 25 / 4 ∧
    case1X2 1 2 4 (1 / 2) = 7 / 6 ∧ intermW1 1 2 2 = 4 ∧ intermW2 2 3 4 = 6 ∧
    intermW3 1 2 4 = 8 ∧ (4 : ℝ) * (2 / 1) = 8 := by
  rw [shockRightTau1_def, shockRightX1_def, case1X2_def, case1Tau2_def,
    intermW1_def, intermW2_def, intermW3_def]; norm_num

/-- Exact Case 1 benchmark interaction-time existence/uniqueness, strict profile ordering
`0 < 2 < t₁ < 6 < t₂ < 12`, Cauchy weak-solution verification, and post-interaction wave profile at
`T = 12`. -/
theorem case1_benchmark_profile_time_ordering :
    (∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime numericalSigma t₁ = shockRightTau1 2 4 (1 / 2)) ∧
    (∃! t₂ : ℝ, 0 < t₂ ∧ rescaledTime numericalSigma t₂ = case1Tau2 1 2 4 (1 / 2)) ∧
    (∀ t₁ t₂ : ℝ,
      0 < t₁ → rescaledTime numericalSigma t₁ = shockRightTau1 2 4 (1 / 2) →
      0 < t₂ → rescaledTime numericalSigma t₂ = case1Tau2 1 2 4 (1 / 2) →
      (0 : ℝ) < 2 ∧ (2 : ℝ) < t₁ ∧ t₁ < 6 ∧ (6 : ℝ) < t₂ ∧ t₂ < 12) ∧
    IsCauchyWeakSolution numericalSigma (perturbedInitV 1 2 4 (1 / 2))
      (perturbedInitW 2 3 1 (1 / 2)) (classicalShockSolV numericalSigma 1 2 4 (1 / 2))
      (classicalShockSolWMeasure continuous_numericalSigma (vMinus := 1) 2 (vMid := 2) 3
        (vPlus := 4) 1 (by norm_num) (by norm_num) (by norm_num) (1 / 2)) ∧
    (∀ x : ℝ,
      classicalShockSolV numericalSigma 1 2 4 (1 / 2) x 12 =
        (if x < case1Shock3X 1 2 4 (1 / 2) (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * 1 else dampingFactor numericalSigma 12 * 4) ∧
      classicalShockSolW numericalSigma 1 2 2 3 4 1 (1 / 2) x 12 =
        (if x < case1Shock3X 1 2 4 (1 / 2) (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * 2
        else if x < j2Star3Curve 2 4 (1 / 2) (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * 8
        else if x < contactCurve2 (1 / 2) 4 (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * 6
        else dampingFactor numericalSigma 12 * 1)) := by
  have hord : ∀ t₁ t₂ : ℝ,
      0 < t₁ → rescaledTime numericalSigma t₁ = shockRightTau1 2 4 (1 / 2) →
      0 < t₂ → rescaledTime numericalSigma t₂ = case1Tau2 1 2 4 (1 / 2) →
      (0 : ℝ) < 2 ∧ (2 : ℝ) < t₁ ∧ t₁ < 6 ∧ (6 : ℝ) < t₂ ∧ t₂ < 12 := fun t₁ t₂ _ ht₁ _ ht₂ ↦
    ⟨by norm_num,
      lt_of_mul_le_rescaledTime (by norm_num) ht₁ (by rw [case1_benchmark_invariants.1]; norm_num),
      lt_of_rescaledTime_lt (by norm_num) ht₁ (by rw [case1_benchmark_invariants.1]; norm_num),
      lt_of_mul_le_rescaledTime (by norm_num) ht₂
        (by rw [case1_benchmark_invariants.2.2.1]; norm_num),
      lt_of_rescaledTime_lt (by norm_num) ht₂ (by rw [case1_benchmark_invariants.2.2.1]; norm_num)⟩
  refine ⟨existsUnique_pos_shockRightTime1 continuous_numericalSigma
      tendsto_rescaledTime_numericalSigma_atTop (vMid := 2) (vPlus := 4) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num),
    existsUnique_pos_case1Time2 continuous_numericalSigma tendsto_rescaledTime_numericalSigma_atTop
      (vMinus := 1) (vMid := 2) (vPlus := 4) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hord, isCauchyWeakSolution_classicalShockSol continuous_numericalSigma 2 3 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), fun x ↦ ?_⟩
  have hτ12 : case1Tau2 1 2 4 (1 / 2) ≤ rescaledTime numericalSigma 12 := by
    rw [case1_benchmark_invariants.2.2.1]
    exact (by norm_num : (10 : ℝ) ≤ 12).trans (rescaledTime_numericalSigma_ge (by norm_num))
  have hW2 : intermW2 2 3 4 = 6 := by rw [intermW2_def]; norm_num
  have hW3 : intermW3 1 2 4 = 8 := by rw [intermW3_def]; norm_num
  simpa only [hW2, hW3] using classicalShockSol_case1_post numericalSigma 2 3 1
    (vMinus := 1) (vMid := 2) (vPlus := 4) (ε := 1 / 2) (x := x) (t := 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hτ12

/-- Exact Case 7 benchmark interaction invariants and parabolic penetration curve for
`(vMinus, wMinus) = (0, 2)`, `(vMid, wMid) = (3, 1)`, `(vPlus, wPlus) = (1, 3)`, `ε = 1 / 2`. -/
theorem case7_benchmark_invariants :
    contactEntryTau 3 (1 / 2) = 16 / 3 ∧ contactEntryX 3 (1 / 2) = 5 / 6 ∧
    contactExitTau 3 1 (1 / 2) = 12 ∧ contactExitX 3 1 (1 / 2) = 7 / 2 ∧
    (∀ t : ℝ, contactPenetrationX 3 (1 / 2) (rescaledTime numericalSigma t) =
      1 / 2 + (Real.sqrt (rescaledTime numericalSigma t) - Real.sqrt 3) ^ 2) := by
  refine ⟨by rw [contactEntryTau_def]; norm_num, by rw [contactEntryX_def]; norm_num,
    by rw [contactExitTau_def]; norm_num, by rw [contactExitX_def]; norm_num, fun t ↦ ?_⟩
  rw [contactPenetrationX_def, show 2 * (1 / 2 : ℝ) * 3 = 3 by norm_num]

/-- Exact Case 7 benchmark exit weight `16 * h(t₂)` and post-exit weight
`(16 + (Λ(t) - 12)) * h(t)`. -/
theorem case7_benchmark_weights {t₂ : ℝ} (ht₂ : rescaledTime numericalSigma t₂ = 12) :
    case7DeltaWeight numericalSigma 2 3 1 (1 / 2) t₂ = 16 * dampingFactor numericalSigma t₂ ∧
    ∀ t : ℝ, 12 ≤ rescaledTime numericalSigma t →
      case7DeltaWeight numericalSigma 2 3 1 (1 / 2) t =
        (16 + (rescaledTime numericalSigma t - 12)) * dampingFactor numericalSigma t := by
  have hpost : ∀ t : ℝ, 12 ≤ rescaledTime numericalSigma t →
      case7DeltaWeight numericalSigma 2 3 1 (1 / 2) t =
        (16 + (rescaledTime numericalSigma t - 12)) * dampingFactor numericalSigma t :=
    fun t ht ↦ by
      have hτ : contactExitTau 3 1 (1 / 2) ≤ rescaledTime numericalSigma t := by
        rwa [case7_benchmark_invariants.2.2.1]
      have hw := (case7Sol_postExit continuous_numericalSigma 2 1 3 (vMid := 3) (vPlus := 1)
        (ε := 1 / 2) (x := 0) (t := t) (by norm_num) (by norm_num) (by norm_num) hτ).2.2.2
      rw [case7_benchmark_invariants.2.2.1] at hw; rw [hw]; ring
  exact ⟨by rw [hpost t₂ ht₂.ge, ht₂, sub_self, add_zero], hpost⟩

/-- Exact Case 7 benchmark interaction-time existence/uniqueness, strict profile ordering
`0 < 3 < t₁ < 8 < t₂ < 12`, and post-exit profile at `T = 12`. -/
theorem case7_benchmark_profile_time_ordering :
    (∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime numericalSigma t₁ = contactEntryTau 3 (1 / 2)) ∧
    (∃! t₂ : ℝ, 0 < t₂ ∧ rescaledTime numericalSigma t₂ = contactExitTau 3 1 (1 / 2)) ∧
    (∀ t₁ t₂ : ℝ,
      0 < t₁ → rescaledTime numericalSigma t₁ = contactEntryTau 3 (1 / 2) →
      0 < t₂ → rescaledTime numericalSigma t₂ = contactExitTau 3 1 (1 / 2) →
      (0 : ℝ) < 3 ∧ (3 : ℝ) < t₁ ∧ t₁ < 8 ∧ (8 : ℝ) < t₂ ∧ t₂ < 12) ∧
    (∀ x : ℝ,
      case7SolV numericalSigma 3 1 (1 / 2) x 12 =
        (if x < contactAfterExitX 3 1 (1 / 2) (rescaledTime numericalSigma 12) then 0
          else dampingFactor numericalSigma 12 * 1) ∧
      case7SolWReg numericalSigma 2 3 1 1 3 (1 / 2) x 12 =
        (if x < contactAfterExitX 3 1 (1 / 2) (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * 2
        else if x < contactCurve2 (1 / 2) 1 (rescaledTime numericalSigma 12) then
          dampingFactor numericalSigma 12 * (1 / 3)
        else dampingFactor numericalSigma 12 * 3)) := by
  have hord : ∀ t₁ t₂ : ℝ,
      0 < t₁ → rescaledTime numericalSigma t₁ = contactEntryTau 3 (1 / 2) →
      0 < t₂ → rescaledTime numericalSigma t₂ = contactExitTau 3 1 (1 / 2) →
      (0 : ℝ) < 3 ∧ (3 : ℝ) < t₁ ∧ t₁ < 8 ∧ (8 : ℝ) < t₂ ∧ t₂ < 12 := fun t₁ t₂ _ ht₁ _ ht₂ ↦ by
    have h12 : rescaledTime numericalSigma t₂ < rescaledTime numericalSigma 12 := by
      have := lt_rescaledTime_numericalSigma (by norm_num : (0 : ℝ) < 12)
      rwa [ht₂, case7_benchmark_invariants.2.2.1]
    exact ⟨by norm_num,
      lt_of_mul_le_rescaledTime (by norm_num) ht₁ (by rw [case7_benchmark_invariants.1]; norm_num),
      lt_of_rescaledTime_lt (by norm_num) ht₁ (by rw [case7_benchmark_invariants.1]; norm_num),
      lt_of_mul_le_rescaledTime (by norm_num) ht₂
        (by rw [case7_benchmark_invariants.2.2.1]; norm_num),
      (strictMono_rescaledTime continuous_numericalSigma).lt_iff_lt.mp h12⟩
  refine ⟨existsUnique_contactEntryTime continuous_numericalSigma
      tendsto_rescaledTime_numericalSigma_atTop (vMid := 3) (ε := 1 / 2)
      (by norm_num) (by norm_num),
    existsUnique_case7_t2 continuous_numericalSigma tendsto_rescaledTime_numericalSigma_atTop
      (vMid := 3) (vPlus := 1) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num),
    hord, fun x ↦ ?_⟩
  have hτ12 : contactExitTau 3 1 (1 / 2) ≤ rescaledTime numericalSigma 12 := by
    rw [case7_benchmark_invariants.2.2.1]
    exact (by norm_num : (12 : ℝ) ≤ 12).trans (rescaledTime_numericalSigma_ge (by norm_num))
  have hpost := case7Sol_postExit continuous_numericalSigma 2 1 3 (vMid := 3) (vPlus := 1)
    (ε := 1 / 2) (x := x) (t := 12) (by norm_num) (by norm_num) (by norm_num) hτ12
  exact ⟨hpost.1, by simpa only [show (1 : ℝ) * 1 / 3 = 1 / 3 by norm_num] using hpost.2.1⟩

/-! ### 4. Case 6 Benchmark and Line 1484 Discrepancy Counterexample -/

/-- Exact Case 6 benchmark interaction invariants and true post-interaction weight constant
`(8 / 3) * h(t) ≠ (4 / 3) * h(t)` for `(0, 2), (1, 1), (3, 1), ε = 1 / 2`. -/
theorem case6_benchmark_invariants :
    case6Tau1 1 3 (1 / 2) = 8 / 3 ∧ case6X1 3 (1 / 2) = 5 / 6 ∧
    (∃! t₁ : ℝ, 0 < t₁ ∧ rescaledTime numericalSigma t₁ = case6Tau1 1 3 (1 / 2)) ∧
    ∀ t₁ : ℝ, rescaledTime numericalSigma t₁ = case6Tau1 1 3 (1 / 2) →
      case6DeltaWeight numericalSigma 2 1 3 (1 / 2) t₁ =
        (8 / 3 : ℝ) * dampingFactor numericalSigma t₁ ∧
      (8 / 3 : ℝ) * dampingFactor numericalSigma t₁ ≠
        (4 / 3 : ℝ) * dampingFactor numericalSigma t₁ := by
  refine ⟨by rw [case6Tau1_def]; norm_num, by rw [case6X1_def]; norm_num,
    existsUnique_case6_t1 continuous_numericalSigma tendsto_rescaledTime_numericalSigma_atTop
      (by norm_num) (by norm_num) (by norm_num), fun t₁ ht₁ ↦ ?_⟩
  have hw := (case6Sol_postInteraction continuous_numericalSigma 2 1 1 (vMid := 1) (vPlus := 3)
    (ε := 1 / 2) (x := 0) (t := t₁) (by norm_num) (by norm_num) (by norm_num) ht₁.ge).2.2.2
  rw [ht₁, sub_self, mul_zero, add_zero,
    show 2 * (1 / 2 : ℝ) * 2 * 1 * ((1 + 3) / 3) = 8 / 3 by norm_num] at hw
  exact ⟨hw, fun heq ↦ by linarith [dampingFactor_pos numericalSigma t₁]⟩

/-- Modified Case 6 singular weight on `(0, 2), (1, 1), (3, 1), ε = 1 / 2` replacing
`(8 / 3) * h(t)` with `(4 / 3) * h(t)` on `τ ≥ case6Tau1 1 3 (1 / 2)`. -/
noncomputable def erroneousCase6Line1484DeltaWeight (t : ℝ) : ℝ :=
  if 0 ≤ t then
    let h := dampingFactor numericalSigma t
    let τ := max (rescaledTime numericalSigma t) 0
    if τ < case6Tau1 1 3 (1 / 2) then h * (2 * 1 / (1 + 1)) * τ
    else (4 / 3 : ℝ) * h + h * (2 * 3 / (1 + 3)) * (τ - case6Tau1 1 3 (1 / 2))
  else 0

theorem erroneousCase6Line1484DeltaWeight_def (t : ℝ) :
    erroneousCase6Line1484DeltaWeight t =
      if 0 ≤ t then
        let h := dampingFactor numericalSigma t
        let τ := max (rescaledTime numericalSigma t) 0
        if τ < case6Tau1 1 3 (1 / 2) then h * (2 * 1 / (1 + 1)) * τ
        else (4 / 3 : ℝ) * h + h * (2 * 3 / (1 + 3)) * (τ - case6Tau1 1 3 (1 / 2))
      else 0 := by unfold erroneousCase6Line1484DeltaWeight; rfl

/-- Exact equivalence between the integral formula with leading coefficient `(4 / 3) * h(t)` and
`erroneousCase6Line1484DeltaWeight` for `t ≥ t₁`. -/
theorem erroneousCase6Line1484DeltaWeight_eq_integral {t₁ t : ℝ} (ht₁ : 0 ≤ t₁)
    (hτ₁ : rescaledTime numericalSigma t₁ = case6Tau1 1 3 (1 / 2)) (hle : t₁ ≤ t) :
    (4 / 3 : ℝ) * dampingFactor numericalSigma t + (2 * 3 / (1 + 3) : ℝ) *
        dampingFactor numericalSigma t * ∫ s in t₁..t, Real.exp ((88 / 1000 : ℝ) * s / (1 + s)) =
      erroneousCase6Line1484DeltaWeight t := by
  have ht0 := ht₁.trans hle
  have hcongr : ∫ s in t₁..t, Real.exp ((88 / 1000 : ℝ) * s / (1 + s)) =
      ∫ s in t₁..t, (dampingFactor numericalSigma s)⁻¹ :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [dampingFactor_numericalSigma_eq_of_nonneg (ht₁.trans (Set.uIcc_of_le hle ▸ hs).1),
        Real.exp_neg, inv_inv]
  have hτ_nn := (rescaledTime_nonneg_iff continuous_numericalSigma).mpr ht0
  have hτ_ge : ¬ rescaledTime numericalSigma t < case6Tau1 1 3 (1 / 2) := by
    rw [← hτ₁, not_lt]; exact (strictMono_rescaledTime continuous_numericalSigma).monotone hle
  rw [hcongr, ← rescaledTime_sub_eq_intervalIntegral continuous_numericalSigma t₁ t, hτ₁,
    erroneousCase6Line1484DeltaWeight_def]
  simp only [ht0, ↓reduceIte, max_eq_left hτ_nn, ite_eq_right_iff.mpr fun h ↦ absurd h hτ_ge]
  ring

theorem isLocallyBoundedCurveWeight_erroneousCase6Line1484 :
    IsLocallyBoundedCurveWeight (Set.Ici 0) (case6DeltaCurve numericalSigma 1 3 (1 / 2))
      erroneousCase6Line1484DeltaWeight := by
  have hσ := continuous_numericalSigma
  have mh : Measurable (dampingFactor numericalSigma) := (continuous_dampingFactor hσ).measurable
  have mτ : Measurable (fun t ↦ max (rescaledTime numericalSigma t) 0) :=
    (continuous_rescaledTime hσ).measurable.max measurable_const
  refine ⟨measurableSet_Ici, Subset.rfl,
    (continuous_case6DeltaCurve hσ (by norm_num) (by norm_num) (1 / 2)).measurable, ?_,
    fun T _ ↦ ?_⟩
  · simp_rw [funext erroneousCase6Line1484DeltaWeight_def]
    exact Measurable.ite measurableSet_Ici
      (Measurable.ite (measurableSet_lt mτ measurable_const) ((mh.mul_const _).mul mτ)
        ((mh.const_mul _).add ((mh.mul_const _).mul (mτ.sub_const _)))) measurable_const
  · obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (continuous_dampingFactor hσ).continuousOn
    obtain ⟨Cτ, hCτ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (continuous_rescaledTime hσ).continuousOn
    let Mh := max Ch 0; let Mτ := max Cτ 0; have hMh0 : 0 ≤ Mh := le_max_right Ch 0
    have hτ1_pos := case6Tau1_pos (vMid := 1) (vPlus := 3) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨max (Mh * Mτ) ((4 / 3 : ℝ) * Mh + Mh * (3 / 2 : ℝ) * (Mτ + case6Tau1 1 3 (1 / 2))),
      le_trans (mul_nonneg hMh0 (le_max_right Cτ 0)) (le_max_left _ _), fun t ht ↦ ?_⟩
    have hh_nn := dampingFactor_nonneg numericalSigma t
    have hh_le : dampingFactor numericalSigma t ≤ Mh :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCh t ht.2)).trans
        (le_max_left Ch 0)
    have hτ_nn := (rescaledTime_nonneg_iff hσ).mpr ht.1
    have hτ_le : rescaledTime numericalSigma t ≤ Mτ :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCτ t ht.2)).trans
        (le_max_left Cτ 0)
    have ht0 : 0 ≤ t := ht.1
    rw [erroneousCase6Line1484DeltaWeight_def]; simp only [ht0, ↓reduceIte, max_eq_left hτ_nn]
    split_ifs with hlt
    · rw [show (2 * 1 / (1 + 1) : ℝ) = 1 by norm_num, mul_one,
        abs_of_nonneg (mul_nonneg hh_nn hτ_nn)]
      exact (mul_le_mul hh_le hτ_le hτ_nn hMh0).trans (le_max_left _ _)
    · have hsub_nn := sub_nonneg.mpr (not_lt.mp hlt)
      rw [show (2 * 3 / (1 + 3) : ℝ) = 3 / 2 by norm_num, abs_of_nonneg (by positivity)]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hh_le (by norm_num : (0 : ℝ) ≤ 3 / 2))
        (by linarith [hτ1_pos] : rescaledTime numericalSigma t - case6Tau1 1 3 (1 / 2) ≤
          Mτ + case6Tau1 1 3 (1 / 2)) hsub_nn (by positivity)
      exact (add_le_add (mul_le_mul_of_nonneg_left hh_le (by norm_num)) h2).trans
        (le_max_right _ _)

/-- Second-component signed Radon measure built with `erroneousCase6Line1484DeltaWeight` on the
Case 6 counterexample data `(0, 2), (1, 1), (3, 1), ε = 1 / 2`. -/
noncomputable def erroneousCase6Line1484WMeasure :
    LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  radonOfSpacetimeFun (case6SolWReg numericalSigma 2 1 1 3 1 (1 / 2))
      (isLocallyBoundedOnHalfPlane_case6SolWReg continuous_numericalSigma 2 1 1
        (by norm_num) (by norm_num) (1 / 2)) +
    radonOfSpacetimeCurve (Set.Ici 0) (case6DeltaCurve numericalSigma 1 3 (1 / 2))
      erroneousCase6Line1484DeltaWeight isLocallyBoundedCurveWeight_erroneousCase6Line1484

theorem erroneousCase6Line1484WMeasure_def :
    erroneousCase6Line1484WMeasure =
      radonOfSpacetimeFun (case6SolWReg numericalSigma 2 1 1 3 1 (1 / 2))
          (isLocallyBoundedOnHalfPlane_case6SolWReg continuous_numericalSigma 2 1 1
            (by norm_num) (by norm_num) (1 / 2)) +
        radonOfSpacetimeCurve (Set.Ici 0) (case6DeltaCurve numericalSigma 1 3 (1 / 2))
          erroneousCase6Line1484DeltaWeight isLocallyBoundedCurveWeight_erroneousCase6Line1484 := by
  unfold erroneousCase6Line1484WMeasure; rfl

/-- The modified Case 6 weight with leading term `(4 / 3) * h(t)` instead of `(8 / 3) * h(t)`
fails to satisfy `IsDistributionalWeakSolution` on `(0, 2), (1, 1), (3, 1), ε = 1 / 2` under
`numericalSigma`, leaving a nonzero jump residual `(4 / 3) * h(t₁) * φ(x₁, t₁) > 0`. -/
theorem not_isDistributionalWeakSolution_case6_line1484 :
    ¬ IsDistributionalWeakSolution numericalSigma
      (case6SolV numericalSigma 1 3 (1 / 2)) erroneousCase6Line1484WMeasure := by
  intro hweak
  have hσ := continuous_numericalSigma
  have hex := existsUnique_case6_t1 hσ tendsto_rescaledTime_numericalSigma_atTop
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 2)
  let t₁ := Classical.choose hex.exists; have ht₁_spec := Classical.choose_spec hex.exists
  have ht₁_pos := ht₁_spec.1; let c : ℝ × ℝ := (case6X1 3 (1 / 2), t₁)
  let bump : ContDiffBump c := ⟨t₁ / 4, t₁ / 2, by linarith, by linarith⟩
  have hsub : tsupport (bump : ℝ × ℝ → ℝ) ⊆ upperHalfPlane := fun p hp ↦ by
    rw [bump.tsupport_eq, Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
    simp only [SetLike.mem_coe, mem_upperHalfPlane]
    linarith [(abs_le.mp (by simpa [c, bump, Real.dist_eq] using hp.2 : |p.2 - t₁| ≤ t₁ / 2)).1]
  let φ : TestFunction upperHalfPlane ℝ ⊤ := ⟨bump, bump.contDiff, bump.hasCompactSupport, hsub⟩
  have hφ_c : φ c = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ × ℝ → ℝ) := φ.contDiff
  have hφ_supp : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hφ_zero : ∀ x : ℝ, φ (x, 0) = 0 := fun x ↦ φ.zero_on_compl (by simp [mem_upperHalfPlane])
  have hv_bdd := isLocallyBoundedOnHalfPlane_case6SolV hσ (vMid := 1) (vPlus := 3)
    (by norm_num) (by norm_num) (1 / 2)
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case6SolV numericalSigma 1 3 (1 / 2) x t :=
    fun x t _ ↦ case6SolV_nonneg _ (by norm_num) (by norm_num) _ x t
  have hnorm_zero := (isCauchyWeakSolution_case6Sol hσ 2 1 1 (vMid := 1) (vPlus := 3) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)).2 (φ : ℝ × ℝ → ℝ) hφ_cd hφ_supp |>.2
  simp only [hφ_zero, mul_zero, integral_zero, add_zero] at hnorm_zero
  have hunnorm_zero : erroneousCase6Line1484WMeasure.borelIntegral (fun p ↦
      partialT φ p.1.1 p.1.2 + (1 / (dampingFactor numericalSigma p.1.2 +
          case6SolV numericalSigma 1 3 (1 / 2) p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2 -
        numericalSigma p.1.2 * φ p.1) = 0 := by
    obtain ⟨_, h2⟩ := (isDistributionalWeakSolution_iff.mp hweak).2.2 φ
    obtain ⟨hm, hs, M, hM⟩ := testOpIntegrand_regularity hσ hv_bdd hv_nn hφ_cd hφ_supp
    let g₂ : ClosedUpperHalfPlane → ℝ := fun p ↦ numericalSigma p.1.2 * φ p.1
    have hg₂_cont : Continuous g₂ := (hσ.comp (continuous_snd.comp continuous_subtype_val)).mul
      (hφ_cd.continuous.comp continuous_subtype_val)
    have hg₂_supp : HasCompactSupport g₂ :=
      (hφ_supp.comp_isClosedEmbedding
        isClosed_closedUpperHalfPlaneSet.isClosedEmbedding_subtypeVal).mul_left
    obtain ⟨M₂, hM₂⟩ := hg₂_cont.bounded_above_of_compact_support hg₂_supp
    let g₀ : ClosedUpperHalfPlane → ℝ := fun p ↦ partialT φ p.1.1 p.1.2 +
      (1 / (dampingFactor numericalSigma p.1.2 +
        case6SolV numericalSigma 1 3 (1 / 2) p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2 - g₂ p
    have hi₀ : ∀ μ : Measure ClosedUpperHalfPlane, [IsLocallyFiniteMeasure μ] → Integrable g₀ μ :=
      LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded hm hs ⟨M, hM⟩
    have hi₂ : ∀ μ : Measure ClosedUpperHalfPlane, [IsLocallyFiniteMeasure μ] → Integrable g₂ μ :=
      LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
        hg₂_cont.measurable hg₂_supp ⟨M₂, fun p ↦ by simpa [Real.norm_eq_abs] using hM₂ p⟩
    have hadd : erroneousCase6Line1484WMeasure.borelIntegral (fun p ↦ g₀ p + g₂ p) =
        erroneousCase6Line1484WMeasure.borelIntegral g₀ +
          erroneousCase6Line1484WMeasure.borelIntegral g₂ := by
      simp only [LocallyFiniteRadonMeasure.borelIntegral_def]
      rw [integral_add (hi₀ _) (hi₂ _), integral_add (hi₀ _) (hi₂ _)]; ring
    have heq : (fun p ↦ g₀ p + g₂ p) = fun p ↦ partialT φ p.1.1 p.1.2 +
        (1 / (dampingFactor numericalSigma p.1.2 +
          case6SolV numericalSigma 1 3 (1 / 2) p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2 :=
      funext fun p ↦ sub_add_cancel _ _
    rw [heq, h2] at hadd; change erroneousCase6Line1484WMeasure.borelIntegral g₀ = 0; linarith
  have hw_bdd := isLocallyBoundedOnHalfPlane_case6SolWReg hσ 2 1 1 (vMid := 1) (vPlus := 3)
    (by norm_num) (by norm_num) (1 / 2)
  have hα_norm := isLocallyBoundedCurveWeight_case6Delta hσ 2 (vMid := 1) (vPlus := 3)
    (by norm_num) (by norm_num) (1 / 2)
  have hα_err := isLocallyBoundedCurveWeight_erroneousCase6Line1484
  rw [erroneousCase6Line1484WMeasure_def,
    borelIntegral_testOp_eq hσ hv_bdd hv_nn hw_bdd hα_err hφ_cd hφ_supp] at hunnorm_zero
  rw [case6SolWMeasure_def,
    borelIntegral_testOp_eq hσ hv_bdd hv_nn hw_bdd hα_norm hφ_cd hφ_supp] at hnorm_zero
  let γ := case6DeltaCurve numericalSigma 1 3 (1 / 2)
  let op : ℝ → ℝ := fun t ↦ partialT φ (γ t) t + (1 / (dampingFactor numericalSigma t +
      case6SolV numericalSigma 1 3 (1 / 2) (γ t) t)) * partialX φ (γ t) t -
    numericalSigma t * φ (γ t, t)
  have hdiff_zero : (∫ t in Set.Ici (0 : ℝ), erroneousCase6Line1484DeltaWeight t * op t) -
      ∫ t in Set.Ici (0 : ℝ), case6DeltaWeight numericalSigma 2 1 3 (1 / 2) t * op t = 0 := by
    linarith
  have hint_err := integrableOn_Ioi_curveTest hσ hv_bdd hv_nn hα_err hφ_cd hφ_supp
  have hint_nm := integrableOn_Ioi_curveTest hσ hv_bdd hv_nn hα_norm hφ_cd hφ_supp
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ← integral_sub hint_err hint_nm] at hdiff_zero
  let Δα : ℝ → ℝ := fun t ↦
    erroneousCase6Line1484DeltaWeight t - case6DeltaWeight numericalSigma 2 1 3 (1 / 2) t
  have hΔα_lt : ∀ {t : ℝ}, 0 ≤ t → t < t₁ → Δα t = 0 := fun {t} ht0 hlt ↦ by
    have hτ_lt : max (rescaledTime numericalSigma t) 0 < case6Tau1 1 3 (1 / 2) := by
      rw [max_eq_left ((rescaledTime_nonneg_iff hσ).mpr ht0), ← ht₁_spec.2]
      exact strictMono_rescaledTime hσ hlt
    have hnot : ¬ ((1 : ℝ) < 3 ∧ case6Tau1 1 3 (1 / 2) ≤ max (rescaledTime numericalSigma t) 0) :=
      fun h ↦ (not_le_of_gt hτ_lt) h.2
    simp only [Δα, erroneousCase6Line1484DeltaWeight_def, case6DeltaWeight_def,
      show (0 : ℝ) < 1 / 2 by norm_num, ht0, and_self, hτ_lt, hnot, ↓reduceIte]; ring
  have hΔα_ge : ∀ {t : ℝ}, t₁ ≤ t → Δα t = -(4 / 3 : ℝ) * dampingFactor numericalSigma t :=
    fun {t} hge ↦ by
      have ht0 := ht₁_pos.le.trans hge
      have hτ_le : case6Tau1 1 3 (1 / 2) ≤ max (rescaledTime numericalSigma t) 0 := by
        rw [max_eq_left ((rescaledTime_nonneg_iff hσ).mpr ht0), ← ht₁_spec.2]
        exact (strictMono_rescaledTime hσ).monotone hge
      have hnot := not_lt.mpr hτ_le
      have hbr : (1 : ℝ) < 3 ∧ case6Tau1 1 3 (1 / 2) ≤ max (rescaledTime numericalSigma t) 0 :=
        ⟨by norm_num, hτ_le⟩
      simp only [Δα, erroneousCase6Line1484DeltaWeight_def, case6DeltaWeight_def,
        show (0 : ℝ) < 1 / 2 by norm_num, ht0, and_self, hnot, hbr, ↓reduceIte]; ring
  let S_Δ : ℝ → ℝ := fun t ↦ Δα t * φ (γ t, t)
  have hcont_φγ : Continuous (fun t ↦ φ (γ t, t)) := hφ_cd.continuous.comp
    ((continuous_case6DeltaCurve hσ (by norm_num) (by norm_num) (1 / 2)).prodMk continuous_id)
  have hlim_left : Tendsto S_Δ (𝓝[<] t₁) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr' <| by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_pos), self_mem_nhdsWithin] with t ht0
        (hlt : t < t₁)
      exact (by simp [S_Δ, hΔα_lt ht0.le hlt] : (0 : ℝ) = S_Δ t)
  have hlim_right : Tendsto S_Δ (𝓝[>] t₁)
      (𝓝 (-(4 / 3 : ℝ) * dampingFactor numericalSigma t₁ * φ (γ t₁, t₁))) :=
    ((((continuous_const (y := -(4 / 3 : ℝ))).mul (continuous_dampingFactor hσ)).mul
      hcont_φγ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t₁ < t); simp [S_Δ, hΔα_ge ht.le]
  obtain ⟨_, T, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hφ_supp
  have hvan : ∃ T₀ > t₁, ∀ t ≥ T₀, S_Δ t = 0 ∧ Δα t * op t = 0 :=
    ⟨max T t₁ + 1, by linarith [le_max_right T t₁], fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hbox (γ t) t (Or.inr fun h ↦ by linarith [h.2, le_max_left T t₁])
      simp [S_Δ, op, h1, h2, h3]⟩
  have hderiv : ∀ t ∈ Set.Ioi 0 \ (({t₁} : Set ℝ) ∪ (∅ : Finset ℝ)),
      HasDerivAt S_Δ (Δα t * op t) t := fun t ⟨ht_pos, ht_ne⟩ ↦ by
    have hne : t ≠ t₁ := by simpa using ht_ne
    rcases hne.lt_or_gt with hlt | hgt
    · rw [hΔα_lt ht_pos.le hlt, zero_mul]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_pos hlt] with s hs; simp [S_Δ, hΔα_lt hs.1.le hs.2]
    · have hγ_ev : γ =ᶠ[𝓝 t] fun s ↦
          case6PostDeltaX 1 3 (1 / 2) (rescaledTime numericalSigma s) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact (case6Sol_postInteraction hσ 2 1 1 (vMid := 1) (vPlus := 3) (ε := 1 / 2)
          (x := 0) (t := s) (by norm_num) (by norm_num) (by norm_num)
          (ht₁_spec.2 ▸ (strictMono_rescaledTime hσ).monotone hs.le)).2.2.1
      have hd_γ : HasDerivAt γ (1 / (dampingFactor numericalSigma t +
          case6SolV numericalSigma 1 3 (1 / 2) (γ t) t)) t := by
        refine ((hasDerivAt_case6PostDeltaX_rescaledTime hσ 1 3 (1 / 2) t).congr_of_eventuallyEq
          hγ_ev).congr_deriv ?_
        have hpost := case6Sol_postInteraction hσ 2 1 1 (vMid := 1) (vPlus := 3) (ε := 1 / 2)
          (x := γ t) (t := t) (by norm_num) (by norm_num) (by norm_num)
          (ht₁_spec.2 ▸ (strictMono_rescaledTime hσ).monotone hgt.le)
        have hγt : γ t = case6PostDeltaX 1 3 (1 / 2) (rescaledTime numericalSigma t) := hpost.2.2.1
        rw [hpost.1, hγt, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, charSpeed2_def]
        have hh_ne := dampingFactor_ne_zero numericalSigma t; field_simp [hh_ne]
      have hd_Δ : HasDerivAt Δα (-numericalSigma t * Δα t) t := by
        have hΔ_ev : Δα =ᶠ[𝓝 t] fun s ↦ -(4 / 3 : ℝ) * dampingFactor numericalSigma s := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; exact hΔα_ge hs.le
        rw [hΔα_ge hgt.le]
        exact ((hasDerivAt_dampingFactor hσ t).const_mul (-(4 / 3 : ℝ))).congr_of_eventuallyEq
          hΔ_ev |>.congr_deriv (by ring)
      exact (hasDerivAt_curveDirac_pairing numericalSigma hφ_cd hd_γ hd_Δ).congr_deriv
        (by dsimp only [op]; ring)
  have hjump := setIntegral_Ioi_eq_jump_of_tendsto ht₁_pos
    ((continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by simp [S_Δ, hΔα_lt ht.1 ht.2])
    ((((continuous_const (y := -(4 / 3 : ℝ))).mul (continuous_dampingFactor hσ)).mul
      hcont_φγ).continuousOn.congr fun t (ht : t₁ < t) ↦ by simp [S_Δ, hΔα_ge ht.le])
    hlim_left hlim_right hvan
    ((Integrable.sub hint_err hint_nm).congr (Eventually.of_forall fun t ↦ (sub_mul _ _ _).symm))
    ∅ hderiv
  have hIoi_eq : (∫ t in Set.Ioi (0 : ℝ), Δα t * op t) = 0 := by
    dsimp only [Δα, op, γ] at hdiff_zero ⊢; simpa [sub_mul] using hdiff_zero
  have hγ_t₁ : (γ t₁, t₁) = c := Prod.ext (by
    have hpost := case6Sol_postInteraction hσ 2 1 1 (vMid := 1) (vPlus := 3) (ε := 1 / 2)
      (x := 0) (t := t₁) (by norm_num) (by norm_num) (by norm_num) ht₁_spec.2.ge
    change case6DeltaCurve numericalSigma 1 3 (1 / 2) t₁ = case6X1 3 (1 / 2)
    rw [hpost.2.2.1, ht₁_spec.2, case6PostDeltaX_at_tau1]) rfl
  rw [hIoi_eq, show S_Δ 0 = 0 by simp [S_Δ, hΔα_lt le_rfl ht₁_pos], add_zero, zero_sub,
    hγ_t₁, hφ_c, mul_one] at hjump
  linarith [mul_pos (by norm_num : (0 : ℝ) < 4 / 3) (dampingFactor_pos numericalSigma t₁)]

/-- Corollary: `erroneousCase6Line1484WMeasure` also fails to be a global Cauchy weak solution on
`(0, 2), (1, 1), (3, 1), ε = 1 / 2` under `numericalSigma`. -/
theorem not_isCauchyWeakSolution_case6_line1484 :
    ¬ IsCauchyWeakSolution numericalSigma
      (perturbedInitV 0 1 3 (1 / 2)) (perturbedInitW 2 1 1 (1 / 2))
      (case6SolV numericalSigma 1 3 (1 / 2)) erroneousCase6Line1484WMeasure :=
  fun hcauchy ↦ not_isDistributionalWeakSolution_case6_line1484
    hcauchy.isDistributionalWeakSolution

end Papers.arxiv_2607_29029
