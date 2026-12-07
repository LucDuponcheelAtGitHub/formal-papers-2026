module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Prasetyo, U. Ubaydillah, H. S. Ramadhan,
   "Bogomol'nyi equations for Kruglov strings", arXiv:2609.08111 (v5),
   https://arxiv.org/abs/2609.08111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_08111.StresslessBPS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Topological BPS String Tension and Section 3.2 `T^t_t` Sign Discrepancy

This module formalizes Section 3.2 of Prasetyo--Ubaydillah--Ramadhan (`main.tex:334-390`),
deriving the total-derivative identity `r * L_eff = -(a (f^2 - 1))'` on stressless BPS solutions,
the topological string tension `-2π ∫_0^∞ r L_eff dr = 2π n`, the negative-branch (`s_f = -1`)
counterpart, the tensor-level `T^t_t = L_eff` sign discrepancy with a concrete `n = 1`
finite-energy Maxwell--Higgs witness, the Hilbert-sign stress tensor repair
`hilbertMixedStressTensor`, and a local non-vacuity witness for the stressless BPS equations.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 3.2 (`\label{sec3}`), lines 334--390.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Filter MeasureTheory Set
open scoped Topology

/-! ### Sec. 3.2 BPS String Tension and `T^t_t` Sign Discrepancy -/

/-- On a stressless BPS solution (`T^r_r = 0`, `f' = a f / r`,
`a' / r = e^2 (f^2 - 1) Y^(1 - σ)`), the radial effective Lagrangian reduces to an exact total
derivative: `r * L_eff = -(a' * (f^2 - 1) + 2 a f f')`. -/
theorem effectiveLagrangian_bps_eq_neg_deriv {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1))
    (hY : 0 < auxY β σ e a' (x 1)) (hf' : f' = a (x 1) * f (x 1) / x 1)
    (ha' : a' / x 1 = e ^ 2 * (f (x 1) ^ 2 - 1) * auxY β σ e a' (x 1) ^ (1 - σ))
    (hTrr :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x = 0) :
    x 1 * effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) =
      -(a' * (f (x 1) ^ 2 - 1) + 2 * a (x 1) * f (x 1) * f') := by
  have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx hf_nonneg hf ha
  dsimp only at hdiag
  rw [hdiag.2.1] at hTrr
  have hLeff : effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) =
      -(kruglovFluxK β σ e a' (x 1) + 2 * f' ^ 2) := by
    linarith [hTrr]
  have hrpow : auxY β σ e a' (x 1) ^ (1 - σ) * auxY β σ e a' (x 1) ^ (σ - 1) = 1 := by
    rw [← Real.rpow_add hY, show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
  have hK : x 1 * kruglovFluxK β σ e a' (x 1) = a' * (f (x 1) ^ 2 - 1) := by
    rw [kruglovFluxK_def]
    calc
      x 1 * ((a' ^ 2 / (e * x 1) ^ 2) * auxY β σ e a' (x 1) ^ (σ - 1)) =
          (a' / e ^ 2) * (a' / x 1) * auxY β σ e a' (x 1) ^ (σ - 1) := by
        field_simp [he, hx]
      _ = (a' / e ^ 2) * (e ^ 2 * (f (x 1) ^ 2 - 1) * auxY β σ e a' (x 1) ^ (1 - σ)) *
            auxY β σ e a' (x 1) ^ (σ - 1) := by
        rw [ha']
      _ = a' * (f (x 1) ^ 2 - 1) *
            (auxY β σ e a' (x 1) ^ (1 - σ) * auxY β σ e a' (x 1) ^ (σ - 1)) := by
        field_simp [he]
      _ = a' * (f (x 1) ^ 2 - 1) := by rw [hrpow, mul_one]
  have hf2 : 2 * x 1 * f' ^ 2 = 2 * a (x 1) * f (x 1) * f' := by
    calc
      2 * x 1 * f' ^ 2 = 2 * x 1 * f' * f' := by ring
      _ = 2 * x 1 * (a (x 1) * f (x 1) / x 1) * f' := by rw [hf']
      _ = 2 * a (x 1) * f (x 1) * f' := by field_simp [hx]
  rw [hLeff]
  calc
    x 1 * -(kruglovFluxK β σ e a' (x 1) + 2 * f' ^ 2) =
        -(x 1 * kruglovFluxK β σ e a' (x 1) + 2 * x 1 * f' ^ 2) := by ring
    _ = -(a' * (f (x 1) ^ 2 - 1) + 2 * a (x 1) * f (x 1) * f') := by rw [hK, hf2]

/-- Radial coordinate specialization of `effectiveLagrangian_bps_eq_neg_deriv` at
`x = ![0, r, 0, 0]`. -/
theorem effectiveLagrangian_bps_eq_neg_deriv_radial {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' r : ℝ} (hr : r ≠ 0)
    (hf_nonneg : 0 ≤ f r) (hf : HasDerivAt f f' r) (ha : HasDerivAt a a' r)
    (hY : 0 < auxY β σ e a' r) (hf' : f' = a r * f r / r)
    (ha' : a' / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e a' r ^ (1 - σ))
    (hTrr :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0) :
    r * effectiveLagrangian β σ e V (f r) f' (a r) a' r =
      -(a' * (f r ^ 2 - 1) + 2 * a r * f r * f') :=
  effectiveLagrangian_bps_eq_neg_deriv (x := ![0, r, 0, 0]) hβ hσ he hr hf_nonneg hf ha hY hf'
    ha' hTrr

private lemma integral_Ioi_bps_tension_aux {n : ℤ} {f a G : ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun r ↦ a r * (f r ^ 2 - 1)) (Set.Ici 0) 0)
    (hf0 : f 0 = 0) (ha0 : a 0 = (n : ℝ))
    (hf_top : Tendsto f atTop (𝓝 1)) (ha_top : Tendsto a atTop (𝓝 0))
    (hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ a s * (f s ^ 2 - 1)) (G r) r)
    (hint : IntegrableOn G (Set.Ioi 0)) :
    ∫ r in Set.Ioi (0 : ℝ), G r = (n : ℝ) := by
  have hF_top : Tendsto (fun r ↦ a r * (f r ^ 2 - 1)) atTop (𝓝 0) := by
    simpa using ha_top.mul ((hf_top.pow 2).sub_const 1)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hF_top
  have hF0 : a 0 * (f 0 ^ 2 - 1) = -(n : ℝ) := by rw [ha0, hf0]; ring
  linarith [hI, hF0]

/-- Topological BPS string tension formula `-2π ∫_0^∞ r L_eff dr = 2π n` derived from the
stressless first-order BPS equations on `(0, ∞)` and asymptotic boundary conditions. -/
theorem bps_string_tension_eq {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun r ↦ a r * (f r ^ 2 - 1)) (Set.Ici 0) 0)
    (hf0 : f 0 = 0) (ha0 : a 0 = (n : ℝ))
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf_top : Tendsto f atTop (𝓝 1))
    (ha_top : Tendsto a atTop (𝓝 0))
    (hbps : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (f' r) r ∧ HasDerivAt a (a' r) r ∧
        0 < auxY β σ e (a' r) r ∧
        f' r = a r * f r / r ∧
        a' r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (a' r) r ^ (1 - σ) ∧
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0)
    (hint : IntegrableOn
      (fun r ↦ -(r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r))
      (Set.Ioi 0)) :
    -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r = 2 * Real.pi * (n : ℝ) := by
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ a s * (f s ^ 2 - 1))
      (-(r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r)) r := by
    intro r hr
    obtain ⟨hf_d, ha_d, hY, hf_eq, ha_eq, hTrr⟩ := hbps r hr
    have hEq := effectiveLagrangian_bps_eq_neg_deriv_radial hβ hσ he hr.ne'
      (hf_nonneg r hr) hf_d ha_d hY hf_eq ha_eq hTrr
    have hf2 : HasDerivAt (fun s ↦ f s ^ 2 - 1) (2 * f r * f' r) r := by
      simpa [mul_comm] using (hf_d.fun_pow 2).sub_const 1
    exact (ha_d.fun_mul hf2).congr_deriv (by rw [hEq]; ring)
  have hI := integral_Ioi_bps_tension_aux hcont hf0 ha0 hf_top ha_top hderiv hint
  rw [integral_neg] at hI
  have hval : ∫ r in Set.Ioi (0 : ℝ),
      r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r = -(n : ℝ) := by linarith [hI]
  rw [hval]
  ring

/-- On a negative-branch stressless BPS solution (`T^r_r = 0`, `f' = -a f / r`,
`a' / r = -e^2 (f^2 - 1) Y^(1 - σ)`), `r * L_eff = a' * (f^2 - 1) + 2 a f f'`. -/
theorem effectiveLagrangian_negative_bps_eq_pos_deriv_radial {n : ℤ} {β γ σ e : ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' r : ℝ} (hr : r ≠ 0)
    (hf_nonneg : 0 ≤ f r) (hf : HasDerivAt f f' r) (ha : HasDerivAt a a' r)
    (hY : 0 < auxY β σ e a' r) (hf' : f' = -(a r * f r / r))
    (ha' : a' / r = -(e ^ 2 * (f r ^ 2 - 1) * auxY β σ e a' r ^ (1 - σ)))
    (hTrr :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0) :
    r * effectiveLagrangian β σ e V (f r) f' (a r) a' r =
      a' * (f r ^ 2 - 1) + 2 * a r * f r * f' := by
  have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    (x := ![0, r, 0, 0]) hβ hσ he hr hf_nonneg hf ha
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hdiag
  rw [hdiag.2.1] at hTrr
  have hrpow : auxY β σ e a' r ^ (1 - σ) * auxY β σ e a' r ^ (σ - 1) = 1 := by
    rw [← Real.rpow_add hY, show (1 - σ) + (σ - 1) = 0 by ring, Real.rpow_zero]
  have hK : r * kruglovFluxK β σ e a' r = -(a' * (f r ^ 2 - 1)) := by
    rw [kruglovFluxK_def]
    calc r * ((a' ^ 2 / (e * r) ^ 2) * auxY β σ e a' r ^ (σ - 1))
        = (a' / e ^ 2) * (a' / r) * auxY β σ e a' r ^ (σ - 1) := by field_simp [he, hr]
      _ = -(a' * (f r ^ 2 - 1)) * (auxY β σ e a' r ^ (1 - σ) * auxY β σ e a' r ^ (σ - 1)) := by
          rw [ha']; field_simp [he]
      _ = -(a' * (f r ^ 2 - 1)) := by rw [hrpow, mul_one]
  have hf2 : 2 * r * f' ^ 2 = -(2 * a r * f r * f') := by
    calc 2 * r * f' ^ 2 = 2 * r * (-(a r * f r / r)) * f' := by rw [← hf']; ring
      _ = -(2 * a r * f r * f') := by field_simp [hr]
  have hLeff : effectiveLagrangian β σ e V (f r) f' (a r) a' r =
      -(kruglovFluxK β σ e a' r + 2 * f' ^ 2) := by linarith [hTrr]
  rw [hLeff]
  linarith [hK, hf2]

/-- Negative-branch (`s_f = -1`) topological BPS string tension formula
`-2π ∫_0^∞ r L_eff dr = -2π n`. -/
theorem bps_string_tension_eq_of_negative_bps {n : ℤ} {β γ σ e : ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun r ↦ a r * (f r ^ 2 - 1)) (Set.Ici 0) 0)
    (hf0 : f 0 = 0) (ha0 : a 0 = (n : ℝ))
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf_top : Tendsto f atTop (𝓝 1))
    (ha_top : Tendsto a atTop (𝓝 0))
    (hbps : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (f' r) r ∧ HasDerivAt a (a' r) r ∧
        0 < auxY β σ e (a' r) r ∧
        f' r = -(a r * f r / r) ∧
        a' r / r = -(e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (a' r) r ^ (1 - σ)) ∧
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0)
    (hint : IntegrableOn
      (fun r ↦ r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r)
      (Set.Ioi 0)) :
    -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r = -2 * Real.pi * (n : ℝ) := by
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ a s * (f s ^ 2 - 1))
      (r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r) r := by
    intro r hr
    obtain ⟨hf_d, ha_d, hY, hf_eq, ha_eq, hTrr⟩ := hbps r hr
    have hEq := effectiveLagrangian_negative_bps_eq_pos_deriv_radial hβ hσ he hr.ne'
      (hf_nonneg r hr) hf_d ha_d hY hf_eq ha_eq hTrr
    have hf2 : HasDerivAt (fun s ↦ f s ^ 2 - 1) (2 * f r * f' r) r := by
      simpa [mul_comm] using (hf_d.fun_pow 2).sub_const 1
    exact (ha_d.fun_mul hf2).congr_deriv (by rw [hEq]; ring)
  rw [integral_Ioi_bps_tension_aux hcont hf0 ha0 hf_top ha_top hderiv hint]

/-- Tensor-level `T^t_t` sign discrepancy: on any smooth radial profile `(f, a)` with `f ≥ 0` on
`(0, ∞)`, `mixedStressTensor ... 0 0 = L_eff` implies `2π ∫_0^∞ r T^t_t dr = 2π ∫_0^∞ r L_eff dr`,
which differs from `-2π ∫_0^∞ r L_eff dr` whenever the radial Lagrangian integral is nonzero. -/
theorem mixedStressTensor_t_t_sign_discrepancy {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (ha : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt a (a' r) r) :
    2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] =
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r ∧
    (∫ r in Set.Ioi (0 : ℝ), r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r ≠ 0 →
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
          r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
            β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] ≠
        -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
          r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r) := by
  have hcongr : EqOn
      (fun r ↦ r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0])
      (fun r ↦ r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r) (Set.Ioi 0) := by
    intro r hr
    have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
      (x := ![0, r, 0, 0]) hβ hσ he hr.ne' (hf_nonneg r hr) (hf r hr) (ha r hr)
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hdiag
    dsimp only
    rw [hdiag.1]
  have hTt_eq : 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] =
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  refine ⟨hTt_eq, fun hne heq ↦ ?_⟩
  rw [hTt_eq] at heq
  have hzero : 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r = 0 := by linarith [heq]
  exact hne ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero))

/-- Sign discrepancy in the paper's `T^t_t` integral on stressless BPS solutions: since
`mixedStressTensor ... 0 0 = L_eff` on `(0, ∞)`, integrating `2π r T^t_t` gives `-2π n`, which
differs from `-2π ∫_0^∞ r L_eff dr = 2π n` whenever `n ≠ 0`. -/
theorem bps_tension_t_t_sign_discrepancy {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun r ↦ a r * (f r ^ 2 - 1)) (Set.Ici 0) 0)
    (hf0 : f 0 = 0) (ha0 : a 0 = (n : ℝ))
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf_top : Tendsto f atTop (𝓝 1))
    (ha_top : Tendsto a atTop (𝓝 0))
    (hbps : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (f' r) r ∧ HasDerivAt a (a' r) r ∧
        0 < auxY β σ e (a' r) r ∧
        f' r = a r * f r / r ∧
        a' r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (a' r) r ^ (1 - σ) ∧
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0)
    (hint : IntegrableOn
      (fun r ↦ -(r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r))
      (Set.Ioi 0)) :
    2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] =
      -2 * Real.pi * (n : ℝ) ∧
    (n ≠ 0 →
      2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
          r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
            β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] ≠
        -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
          r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r) := by
  have hLeff := bps_string_tension_eq hβ hσ he hcont hf0 ha0 hf_nonneg hf_top ha_top hbps hint
  have hdisc := mixedStressTensor_t_t_sign_discrepancy (n := n) (β := β) (γ := γ) (σ := σ)
    (e := e) hβ hσ he (V := V) (f := f) (f' := f') (a := a) (a' := a') hf_nonneg
    (fun r hr ↦ (hbps r hr).1) (fun r hr ↦ (hbps r hr).2.1)
  have hTt_val : 2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] =
      -2 * Real.pi * (n : ℝ) := by rw [hdisc.1]; linarith [hLeff]
  refine ⟨hTt_val, fun hn heq ↦ ?_⟩
  rw [hTt_val, hLeff] at heq
  have hzero : 4 * Real.pi * (n : ℝ) = 0 := by linarith [heq]
  exact hn (Int.cast_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)))

/-- Concrete `n = 1` finite-energy Maxwell--Higgs test-profile witness (`β = 1`, `γ = 1/2`,
`σ = 1`, `e = 1`, `V(y) = (1/2) (y^2 - 1)^2`) demonstrating
`mixedStressTensor_t_t_sign_discrepancy`:
`2π ∫_0^∞ r T^t_t dr = -(8/3) π ≠ (8/3) π = -2π ∫_0^∞ r L_eff dr`. -/
theorem bps_tension_t_t_sign_discrepancy_witness :
    let V : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ^ 2 - 1) ^ 2;
    let f : ℝ → ℝ := fun r ↦ r ^ 2 / (r ^ 2 + 1);
    let f' : ℝ → ℝ := fun r ↦ 2 * r / (r ^ 2 + 1) ^ 2;
    let a : ℝ → ℝ := fun r ↦ 1 / (r ^ 2 + 1);
    let a' : ℝ → ℝ := fun r ↦ -2 * r / (r ^ 2 + 1) ^ 2;
    2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          1 (1 / 2) 1 1 V (nielsenOlesenA 1 1 a) (nielsenOlesenPhi 1 f) 0 0 ![0, r, 0, 0] =
      -(8 / 3 : ℝ) * Real.pi ∧
    -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * effectiveLagrangian 1 1 1 V (f r) (f' r) (a r) (a' r) r = (8 / 3 : ℝ) * Real.pi ∧
    2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          1 (1 / 2) 1 1 V (nielsenOlesenA 1 1 a) (nielsenOlesenPhi 1 f) 0 0 ![0, r, 0, 0] ≠
      -2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * effectiveLagrangian 1 1 1 V (f r) (f' r) (a r) (a' r) r := by
  let V : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ^ 2 - 1) ^ 2
  let f : ℝ → ℝ := fun r ↦ r ^ 2 / (r ^ 2 + 1)
  let f' : ℝ → ℝ := fun r ↦ 2 * r / (r ^ 2 + 1) ^ 2
  let a : ℝ → ℝ := fun r ↦ 1 / (r ^ 2 + 1)
  let a' : ℝ → ℝ := fun r ↦ -2 * r / (r ^ 2 + 1) ^ 2
  let F : ℝ → ℝ :=
    fun r ↦ -(1 / (r ^ 2 + 1)) - 3 / (4 * (r ^ 2 + 1) ^ 2) + 5 / (12 * (r ^ 2 + 1) ^ 3)
  let g : ℝ → ℝ := fun r ↦ r * (2 * r ^ 4 + 7 * r ^ 2 + 5 / 2) / (r ^ 2 + 1) ^ 4
  have hden : ∀ r : ℝ, r ^ 2 + 1 ≠ 0 := fun r ↦ by positivity
  have ha_deriv : ∀ r : ℝ, HasDerivAt a (a' r) r := fun r ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const 1
    exact ((hasDerivAt_const r (1 : ℝ)).fun_div hq (hden r)).congr_deriv (by dsimp [a']; ring)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (f' r) r := fun r ↦ by
    have h1 : f = fun s : ℝ ↦ 1 - a s := by
      ext s; dsimp [f, a]; have hs := hden s; field_simp; ring
    rw [h1]
    exact ((hasDerivAt_const r (1 : ℝ)).fun_sub (ha_deriv r)).congr_deriv
      (by dsimp [a', f']; ring)
  have ha_top : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_add (tendsto_pow_atTop (by decide : 2 ≠ 0)) tendsto_const_nhds)
  have hF_eq : F = fun r ↦ -a r - (3 / 4 : ℝ) * a r ^ 2 + (5 / 12 : ℝ) * a r ^ 3 := by
    ext r; dsimp [F, a]; have hd := hden r; field_simp
  have hca : Continuous a :=
    continuous_const.div (continuous_pow 2 |>.add continuous_const) hden
  have hcont_F : Continuous F := by
    rw [hF_eq]
    exact (hca.neg.sub (continuous_const.mul (hca.pow 2))).add (continuous_const.mul (hca.pow 3))
  have hF_top : Tendsto F atTop (𝓝 0) := by
    rw [hF_eq]
    simpa using (ha_top.neg.sub ((ha_top.pow 2).const_mul (3 / 4))).add
      ((ha_top.pow 3).const_mul (5 / 12))
  have hderiv_F : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F (g r) r := fun r _ ↦ by
    rw [hF_eq]
    have hF_d :=
      ((ha_deriv r).fun_neg.fun_sub (((ha_deriv r).fun_pow 2).const_mul (3 / 4))).fun_add
        (((ha_deriv r).fun_pow 3).const_mul (5 / 12))
    exact hF_d.congr_deriv (by dsimp [a, a', g]; have hd := hden r; field_simp; ring)
  have hint_g : IntegrableOn g (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv_F
      (fun r hr ↦ by have hr0 : 0 ≤ r := hr.le; dsimp [g]; positivity) hF_top
  have heq_on : Set.EqOn g
      (fun r ↦ -(r * effectiveLagrangian 1 1 1 V (f r) (f' r) (a r) (a' r) r)) (Set.Ioi 0) := by
    intro r hr
    dsimp only [g]
    rw [effectiveLagrangian_def, auxY_def, Real.rpow_one]
    dsimp [V, f, f', a, a']
    have hr0 := hr.ne'; have hd := hden r; field_simp; ring
  have hI_g : ∫ r in Set.Ioi (0 : ℝ), g r = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_F.continuousWithinAt
      (fun r hr ↦ hderiv_F r hr.le) hint_g hF_top
  have hI_neg :
      ∫ r in Set.Ioi (0 : ℝ), -(r * effectiveLagrangian 1 1 1 V (f r) (f' r) (a r) (a' r) r) =
        4 / 3 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi heq_on, hI_g]
    norm_num [F]
  have hI_pos :
      ∫ r in Set.Ioi (0 : ℝ), r * effectiveLagrangian 1 1 1 V (f r) (f' r) (a r) (a' r) r =
        -(4 / 3 : ℝ) := by
    rw [integral_neg] at hI_neg; linarith [hI_neg]
  have hdisc := mixedStressTensor_t_t_sign_discrepancy (n := 1) (β := 1) (γ := 1 / 2) (σ := 1)
    (e := 1) one_ne_zero one_ne_zero one_ne_zero (V := V) (f := f) (f' := f') (a := a)
    (a' := a') (fun r _ ↦ div_nonneg (sq_nonneg r) (by positivity))
    (fun r _ ↦ hf_deriv r) (fun r _ ↦ ha_deriv r)
  refine ⟨by rw [hdisc.1, hI_pos]; ring, by rw [hI_pos]; ring,
    hdisc.2 (by rw [hI_pos]; norm_num)⟩

/-- Hilbert-sign mixed energy--momentum tensor `T_Hilbert^μ_ν = -T^μ_ν` (matching the standard
Hilbert energy-density sign `T_Hilbert^t_t = -L_eff` in Section 3.2). -/
def hilbertMixedStressTensor (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  -mixedStressTensor g gInv β γ σ e V A φ μ ν x

/-- Definitional unfolding of `hilbertMixedStressTensor`. -/
theorem hilbertMixedStressTensor_def :
    hilbertMixedStressTensor = fun g gInv β γ σ e V A φ μ ν x ↦
      -mixedStressTensor g gInv β γ σ e V A φ μ ν x := by rfl

/-- Pointwise evaluation of `hilbertMixedStressTensor`. -/
@[simp]
theorem hilbertMixedStressTensor_apply (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    hilbertMixedStressTensor g gInv β γ σ e V A φ μ ν x =
      -mixedStressTensor g gInv β γ σ e V A φ μ ν x := by rfl

/-- Diagonal components of `hilbertMixedStressTensor` on the Nielsen--Olesen ansatz. -/
theorem hilbertMixedStressTensor_diag {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1)) :
    let T := hilbertMixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
    let Leff := effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1)
    let K := kruglovFluxK β σ e a' (x 1)
    T 0 0 x = -Leff ∧
    T 1 1 x = -(Leff + K + 2 * f' ^ 2) ∧
    T 2 2 x = -(Leff + K + 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2) ∧
    T 3 3 x = -Leff := by
  have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx hf_nonneg hf ha
  simp only [hilbertMixedStressTensor_apply, hdiag.1, hdiag.2.1, hdiag.2.2.1, hdiag.2.2.2,
    and_self]

/-- With the Hilbert sign `hilbertMixedStressTensor = -mixedStressTensor`, the topological BPS
string tension satisfies `2π ∫_0^∞ r T_Hilbert^t_t dr = 2π n`. -/
theorem hilbert_bps_string_tension_eq {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    (hcont : ContinuousWithinAt (fun r ↦ a r * (f r ^ 2 - 1)) (Set.Ici 0) 0)
    (hf0 : f 0 = 0) (ha0 : a 0 = (n : ℝ))
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf_top : Tendsto f atTop (𝓝 1))
    (ha_top : Tendsto a atTop (𝓝 0))
    (hbps : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (f' r) r ∧ HasDerivAt a (a' r) r ∧
        0 < auxY β σ e (a' r) r ∧
        f' r = a r * f r / r ∧
        a' r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (a' r) r ^ (1 - σ) ∧
        hilbertMixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0)
    (hint : IntegrableOn
      (fun r ↦ -(r * effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r))
      (Set.Ioi 0)) :
    2 * Real.pi * ∫ r in Set.Ioi (0 : ℝ),
        r * hilbertMixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0] =
      2 * Real.pi * (n : ℝ) := by
  have hbps' : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (f' r) r ∧ HasDerivAt a (a' r) r ∧
        0 < auxY β σ e (a' r) r ∧
        f' r = a r * f r / r ∧
        a' r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (a' r) r ^ (1 - σ) ∧
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0 :=
    fun r hr ↦ let ⟨h1, h2, h3, h4, h5, h6⟩ := hbps r hr
      ⟨h1, h2, h3, h4, h5, neg_eq_zero.mp (by simpa using h6)⟩
  have hdisc := (bps_tension_t_t_sign_discrepancy hβ hσ he hcont hf0 ha0 hf_nonneg hf_top
    ha_top hbps' hint).1
  have hfn :
      (fun r ↦ r * hilbertMixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0]) =
      fun r ↦ -(r * mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 ![0, r, 0, 0]) := by
    ext r; simp [hilbertMixedStressTensor_apply]
  rw [hfn, integral_neg]
  linarith [hdisc]

/-- Local non-vacuity witness at `n = 1, β = 1, γ = 1/2, σ = 1, e = 1, r = 1`:
`V(y) = (1/2) (y^2 - 1)^2`, `f(s) = (1/2) s`, `a(s) = 1 - (3/8)(s^2 - 1)` satisfies `T^r_r = 0`,
`T^θ_θ = 0`, `V(f 1) = bpsPotentialOfY 1 1 Y`, the constitutive relation, and
`deriv V (f 1) = 2 * f 1 * (deriv a 1 / 1)`. -/
theorem stressless_bps_local_witness :
    let V : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ^ 2 - 1) ^ 2;
    let f : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s;
    let a : ℝ → ℝ := fun s ↦ 1 - (3 / 8 : ℝ) * (s ^ 2 - 1);
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        1 (1 / 2) 1 1 V (nielsenOlesenA 1 1 a) (nielsenOlesenPhi 1 f) 1 1 ![0, 1, 0, 0] = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        1 (1 / 2) 1 1 V (nielsenOlesenA 1 1 a) (nielsenOlesenPhi 1 f) 2 2 ![0, 1, 0, 0] = 0 ∧
      V (f 1) = bpsPotentialOfY 1 1 (auxY 1 1 1 (deriv a 1) 1) ∧
      (1 * 1 ^ 2 / (2 * 1)) * (f 1 ^ 2 - 1) ^ 2 =
        (auxY 1 1 1 (deriv a 1) 1 - 1) *
          auxY 1 1 1 (deriv a 1) 1 ^ (2 * (1 : ℝ) - 2) ∧
      deriv V (f 1) = 2 * f 1 * (deriv a 1 / 1) := by
  intro V f a
  have hf1 : HasDerivAt f (1 / 2) 1 := by
    simpa [f] using (hasDerivAt_id (1 : ℝ)).const_mul (1 / 2 : ℝ)
  have ha1 : HasDerivAt a (-(3 / 4)) 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * (1 : ℝ)) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).sub_const 1
    exact ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (h1.const_mul (3 / 8 : ℝ))).congr_deriv
      (by norm_num)
  have hV1 : HasDerivAt V (-(3 / 4)) (f 1) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * f 1) (f 1) := by
      simpa using (hasDerivAt_pow 2 (f 1)).sub_const 1
    exact ((h1.fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num [f])
  have hdiag := mixedStressTensor_diag (n := 1) (β := 1) (γ := 1 / 2) (σ := 1) (V := V)
    (x := ![0, 1, 0, 0]) one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    (by norm_num [f]) hf1 ha1
  refine ⟨by rw [hdiag.2.1, effectiveLagrangian_def, kruglovFluxK_def, auxY_def]; norm_num [f, a,
    V],
    by rw [hdiag.2.2.1, effectiveLagrangian_def, kruglovFluxK_def, auxY_def]; norm_num [f, a, V],
    by rw [ha1.deriv, bpsPotentialOfY_def, auxY_def]; norm_num [f, V],
    by rw [ha1.deriv, auxY_def]; norm_num [f],
    by rw [hV1.deriv, ha1.deriv]; norm_num [f]⟩

end Papers.arxiv_2609_08111
end
