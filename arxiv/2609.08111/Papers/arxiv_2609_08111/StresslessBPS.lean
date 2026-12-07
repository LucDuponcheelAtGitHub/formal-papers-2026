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

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2609_08111.Model
public import Papers.arxiv_2609_08111.StressTensor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stressless Reduction, Radial Euler--Lagrange Equations, and First-Order Gauge Equation

This module formalizes the stressless reduction of the Kruglov--Higgs system to first-order
Bogomol'nyi equations, the radial Higgs and gauge Euler--Lagrange equations via
`TauCeti.eulerLagrange1D`, the first-integral derivation of the integration constants
`C_a = ± 1` and first-order gauge equations from asymptotic boundary conditions, and the
algebraic constitutive relation.

## Main declarations

* `stressless_iff_sum_sub`, `stressless_diff_iff`, `stressless_higgs_firstOrder`,
  `bpsPotentialOfY`, `kruglovFluxK_sub_Y_pow_eq`, `stressless_potential_eq`,
  `stressless_potential_eq_of_stressless`:
  stressless reduction `T^r_r = T^θ_θ = 0` yielding `f' = ± a f / r` and `V(f) = bpsPotentialOfY`.
* `higgsRadialLagrangian`, `eulerLagrange1D_higgs_eq`, `eulerLagrange1D_higgs`,
  `eulerLagrange1D_higgs_on_positive_bps`, `eulerLagrange1D_higgs_on_negative_bps`:
  radial Higgs Euler--Lagrange equation and its reduction `V_f = ± 2 f (a' / r)`.
* `gaugeRadialLagrangian`, `eulerLagrange1D_gauge_eq`, `eulerLagrange1D_gauge`,
  `deriv_gauge_first_integral_eq_zero`, `gauge_first_integral_of_positive_bps`,
  `tendsto_gaugeFlux_of_tendsto_magneticField`, `gauge_first_integral_const_eq_neg_one`,
  `gauge_firstOrder_of_positive_bps`, `deriv_gauge_first_integral_neg_eq_zero`,
  `gauge_first_integral_of_negative_bps`, `gauge_first_integral_const_eq_pos_one`,
  `gauge_firstOrder_of_negative_bps`:
  radial gauge Euler--Lagrange equation, first integrals on `(0, ∞)`, boundary evaluations
  `C_a = ± 1`, and the positive/negative first-order gauge equations
  `a' / r = ± e^2 (f^2 - 1) Y^(1 - σ)`.
* `constitutive_relation_of_bps`:
  algebraic constitutive relation `(β e^2 / (2σ)) (f^2 - 1)^2 = (Y - 1) Y^(2σ - 2)`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 3.1 (`\label{sec3}`): stressless reduction (`\label{T+T}`, `\label{T-T}`,
    `\label{eq:f'}`, `\label{eq:V}`), Euler--Lagrange consistency (`\label{eq:V'}`,
    `\label{eq:a'}`), and constitutive relation (`\label{eq:findX}`).

## Formalization notes

* Analytic derivative consistency and converse Bogomol'nyi sufficiency live in
  `BPSSufficiency.lean`, while the Section 3.2 BPS string tension evaluation and the
  `T^t_t = L_eff` sign discrepancy live in `StringTension.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open Filter Set
open scoped Topology

/-! ### Stressless Reduction to First-Order Equations and Potential -/

/-- Equivalence between vanishing of two real components and vanishing of their sum and
difference. -/
theorem stressless_iff_sum_sub (Tr Tθ : ℝ) :
    Tr = 0 ∧ Tθ = 0 ↔ Tr + Tθ = 0 ∧ Tr - Tθ = 0 := by
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- On the Nielsen--Olesen ansatz, `T^r_r = T^θ_θ` holds if and only if
`f' ^ 2 = (a r * f r / r) ^ 2`. -/
theorem stressless_diff_iff {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1)) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x =
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x ↔
      f' ^ 2 = (a (x 1) * f (x 1) / x 1) ^ 2 := by
  have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx hf_nonneg hf ha
  dsimp only at hdiag
  rw [hdiag.2.1, hdiag.2.2.1]
  have hsq : 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 =
      2 * (a (x 1) * f (x 1) / x 1) ^ 2 := by ring
  rw [hsq]
  constructor <;> intro h <;> linarith

/-- The stressless condition `T^r_r = 0 ∧ T^θ_θ = 0` forces the first-order Higgs relation
`f' = a r * f r / r ∨ f' = -(a r * f r / r)`. -/
theorem stressless_higgs_firstOrder {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1))
    (hstress :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x = 0) :
    f' = a (x 1) * f (x 1) / x 1 ∨ f' = -(a (x 1) * f (x 1) / x 1) := by
  have hdiff : f' ^ 2 = (a (x 1) * f (x 1) / x 1) ^ 2 :=
    (stressless_diff_iff (β := β) (γ := γ) (σ := σ) (V := V) hβ hσ he hx hf_nonneg hf ha).mp
      (by rw [hstress.1, hstress.2])
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hdiff

/-- BPS Higgs potential expressed as a function of the auxiliary gauge variable `Y`. -/
def bpsPotentialOfY (β σ Y : ℝ) : ℝ :=
  ((2 * σ - 1) * Y ^ σ - 2 * σ * Y ^ (σ - 1) + 1) / β

/-- Definitional unfolding of `bpsPotentialOfY`. -/
theorem bpsPotentialOfY_def (β σ Y : ℝ) :
    bpsPotentialOfY β σ Y = ((2 * σ - 1) * Y ^ σ - 2 * σ * Y ^ (σ - 1) + 1) / β := by rfl

/-- Algebraic identity expressing `kruglovFluxK + (1 / β) * (1 - Y ^ σ)` as
`bpsPotentialOfY β σ Y` whenever `Y > 0`. -/
theorem kruglovFluxK_sub_Y_pow_eq {β σ e a' r : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (hY : 0 < auxY β σ e a' r) :
    kruglovFluxK β σ e a' r + (1 / β) * (1 - auxY β σ e a' r ^ σ) =
      bpsPotentialOfY β σ (auxY β σ e a' r) := by
  set Y : ℝ := auxY β σ e a' r
  have hY_def : Y - 1 = (β / σ) * (a' ^ 2 / (2 * (e * r) ^ 2)) := by
    dsimp [Y]
    rw [auxY_def]
    ring
  have hK_alg : a' ^ 2 / (e * r) ^ 2 = (2 * σ / β) * (Y - 1) := by
    calc
      a' ^ 2 / (e * r) ^ 2 = (2 * σ / β) * ((β / σ) * (a' ^ 2 / (2 * (e * r) ^ 2))) := by
        field_simp [hβ, hσ]
      _ = (2 * σ / β) * (Y - 1) := by rw [← hY_def]
  have hpow : Y * Y ^ (σ - 1) = Y ^ σ := by
    calc
      Y * Y ^ (σ - 1) = Y ^ (1 : ℝ) * Y ^ (σ - 1) := by rw [Real.rpow_one]
      _ = Y ^ (1 + (σ - 1)) := (Real.rpow_add hY 1 (σ - 1)).symm
      _ = Y ^ σ := by ring_nf
  rw [kruglovFluxK_def]
  change (a' ^ 2 / (e * r) ^ 2) * Y ^ (σ - 1) + (1 / β) * (1 - Y ^ σ) = bpsPotentialOfY β σ Y
  rw [hK_alg, bpsPotentialOfY_def]
  have hlin : (2 * σ / β) * (Y - 1) * Y ^ (σ - 1) =
      (2 * σ / β) * (Y * Y ^ (σ - 1) - Y ^ (σ - 1)) := by ring
  rw [hlin, hpow]
  field_simp [hβ]
  ring

/-- When `T^r_r + T^θ_θ = 0` and `f' ^ 2 = (a r * f r / r) ^ 2` with `Y > 0`, the Higgs
potential satisfies `V (f r) = bpsPotentialOfY β σ Y`. -/
theorem stressless_potential_eq {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1))
    (hY : 0 < auxY β σ e a' (x 1))
    (hsum :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x +
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x = 0)
    (hfo : f' ^ 2 = (a (x 1) * f (x 1) / x 1) ^ 2) :
    V (f (x 1)) = bpsPotentialOfY β σ (auxY β σ e a' (x 1)) := by
  have hdiag := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx hf_nonneg hf ha
  dsimp only at hdiag
  rw [hdiag.2.1, hdiag.2.2.1, effectiveLagrangian_def] at hsum
  have hsq1 : a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 = f' ^ 2 := by
    rw [hfo]
    ring
  have hsq2 : 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 = 2 * f' ^ 2 := by
    rw [hfo]
    ring
  have hV_eq : V (f (x 1)) =
      kruglovFluxK β σ e a' (x 1) + (1 / β) * (1 - auxY β σ e a' (x 1) ^ σ) := by
    linarith [hsum, hsq1, hsq2]
  rw [hV_eq, kruglovFluxK_sub_Y_pow_eq hβ hσ hY]

/-- Combined stressless reduction: `T^r_r = 0 ∧ T^θ_θ = 0` yields both the first-order Higgs
branch `f' = ± a f / r` and `V (f r) = bpsPotentialOfY β σ Y`. -/
theorem stressless_potential_eq_of_stressless {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1))
    (hY : 0 < auxY β σ e a' (x 1))
    (hstress :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x = 0 ∧
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x = 0) :
    (f' = a (x 1) * f (x 1) / x 1 ∨ f' = -(a (x 1) * f (x 1) / x 1)) ∧
      V (f (x 1)) = bpsPotentialOfY β σ (auxY β σ e a' (x 1)) := by
  have hbranch := stressless_higgs_firstOrder (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx hf_nonneg hf ha hstress
  have hfo : f' ^ 2 = (a (x 1) * f (x 1) / x 1) ^ 2 := by
    rcases hbranch with h | h
    · rw [h]
    · rw [h]; ring
  have hsum :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x +
        mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
          β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x = 0 := by
    rw [hstress.1, hstress.2, add_zero]
  exact ⟨hbranch, stressless_potential_eq hβ hσ he hx hf_nonneg hf ha hY hsum hfo⟩

/-! ### Euler--Lagrange Equations via `TauCeti.eulerLagrange1D` -/

/-- Radial Lagrangian for varying the Higgs profile `f` with gauge profile `(a, a')` fixed. -/
def higgsRadialLagrangian (β σ e : ℝ) (V : ℝ → ℝ) (a a' : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, r) ↦ r * effectiveLagrangian β σ e V q v (a r) (a' r) r

/-- Definitional unfolding of `higgsRadialLagrangian`. -/
theorem higgsRadialLagrangian_def (β σ e : ℝ) (V : ℝ → ℝ) (a a' : ℝ → ℝ) :
    higgsRadialLagrangian β σ e V a a' =
      fun (v, q, r) ↦ r * effectiveLagrangian β σ e V q v (a r) (a' r) r := by rfl

/-- Pointwise evaluation of `higgsRadialLagrangian`. -/
@[simp]
theorem higgsRadialLagrangian_apply (β σ e : ℝ) (V : ℝ → ℝ) (a a' : ℝ → ℝ) (v q r : ℝ) :
    higgsRadialLagrangian β σ e V a a' (v, q, r) =
      r * effectiveLagrangian β σ e V q v (a r) (a' r) r := by rfl

private lemma lagrangianMomentum_higgsRadial (β σ e : ℝ) (V : ℝ → ℝ) (a a' f : ℝ → ℝ) (s : ℝ) :
    TauCeti.lagrangianMomentum (higgsRadialLagrangian β σ e V a a') f s =
      -(2 * s * deriv f s) := by
  rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
  have hfn : (fun w : ℝ ↦ higgsRadialLagrangian β σ e V a a' (w, f s, s)) =
      fun w : ℝ ↦ s * (-w ^ 2) + s * (-a s ^ 2 * f s ^ 2 / s ^ 2 - V (f s) +
        (1 / β) * (1 - auxY β σ e (a' s) s ^ σ)) := by
    ext w
    rw [higgsRadialLagrangian_apply, effectiveLagrangian_def]
    ring
  have hd : HasDerivAt (fun w : ℝ ↦ s * (-w ^ 2) + s * (-a s ^ 2 * f s ^ 2 / s ^ 2 - V (f s) +
      (1 / β) * (1 - auxY β σ e (a' s) s ^ σ))) (s * (-(2 * deriv f s))) (deriv f s) := by
    have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * deriv f s) (deriv f s) := by
      simpa using hasDerivAt_pow 2 (deriv f s)
    exact (hpow.neg.const_mul s).add_const _
  rw [hfn, hd.deriv]
  ring

/-- Pointwise formula for `TauCeti.eulerLagrange1D` on `higgsRadialLagrangian`. -/
theorem eulerLagrange1D_higgs_eq {β σ e : ℝ} {V : ℝ → ℝ} {a a' f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hV : DifferentiableAt ℝ V (f r)) :
    TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a a') f r =
      -(deriv (fun s ↦ 2 * s * deriv f s) r - 2 * a r ^ 2 * f r / r - r * deriv V (f r)) := by
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hm : TauCeti.lagrangianMomentum (higgsRadialLagrangian β σ e V a a') f =
      fun s ↦ -(2 * s * deriv f s) :=
    funext (lagrangianMomentum_higgsRadial β σ e V a a' f)
  have hpos_fn : (fun q : ℝ ↦ higgsRadialLagrangian β σ e V a a' (deriv f r, q, r)) =
      fun q : ℝ ↦ -(r * a r ^ 2 / r ^ 2) * q ^ 2 - r * V q +
        r * (-(deriv f r ^ 2) + (1 / β) * (1 - auxY β σ e (a' r) r ^ σ)) := by
    ext q
    rw [higgsRadialLagrangian_apply, effectiveLagrangian_def]
    ring
  have hpos_d : HasDerivAt
      (fun q : ℝ ↦ -(r * a r ^ 2 / r ^ 2) * q ^ 2 - r * V q +
        r * (-(deriv f r ^ 2) + (1 / β) * (1 - auxY β σ e (a' r) r ^ σ)))
      (-(r * a r ^ 2 / r ^ 2) * (2 * f r) - r * deriv V (f r)) (f r) := by
    have hq2 : HasDerivAt (fun q : ℝ ↦ -(r * a r ^ 2 / r ^ 2) * q ^ 2)
        (-(r * a r ^ 2 / r ^ 2) * (2 * f r)) (f r) := by
      simpa using (hasDerivAt_pow 2 (f r)).const_mul (-(r * a r ^ 2 / r ^ 2))
    have hrV : HasDerivAt (fun q : ℝ ↦ r * V q) (r * deriv V (f r)) (f r) :=
      hV.hasDerivAt.const_mul r
    exact (hq2.sub hrV).add_const _
  rw [hm, deriv.fun_neg, hpos_fn, hpos_d.deriv]
  field_simp [hr]
  ring

/-- Vanishing of the Higgs radial Euler--Lagrange expression holds if and only if
`(2 r f')' - 2 a^2 f / r - r V_f = 0`. -/
theorem eulerLagrange1D_higgs {β σ e : ℝ} {V : ℝ → ℝ} {a a' f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hV : DifferentiableAt ℝ V (f r)) :
    TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a a') f r = 0 ↔
      deriv (fun s ↦ 2 * s * deriv f s) r - 2 * a r ^ 2 * f r / r - r * deriv V (f r) = 0 := by
  rw [eulerLagrange1D_higgs_eq hr hV, neg_eq_zero]

/-- On the positive BPS Higgs branch `f' = a f / r` on `(0, ∞)`, the Higgs Euler--Lagrange
equation is equivalent to `deriv V (f r) = 2 * f r * (da / r)`. -/
theorem eulerLagrange1D_higgs_on_positive_bps {β σ e : ℝ} {V : ℝ → ℝ} {a a' f : ℝ → ℝ}
    {r da : ℝ} (hr : 0 < r) (hV : DifferentiableAt ℝ V (f r))
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (ha : HasDerivAt a da r) :
    TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a a') f r = 0 ↔
      deriv V (f r) = 2 * f r * (da / r) := by
  have hr_ne : r ≠ 0 := hr.ne'
  rw [eulerLagrange1D_higgs hr_ne hV]
  have hev : (fun s ↦ 2 * s * deriv f s) =ᶠ[𝓝 r] fun s ↦ 2 * a s * f s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hs_ne : s ≠ 0 := hs.ne'
    rw [(hf s hs).deriv]
    field_simp [hs_ne]
  have hmul : HasDerivAt (fun s ↦ 2 * a s * f s)
      (2 * (da * f r + a r * (a r * f r / r))) r := by
    simpa [mul_assoc] using (ha.fun_mul (hf r hr)).const_mul 2
  rw [hev.deriv_eq, hmul.deriv]
  have halg : 2 * (da * f r + a r * (a r * f r / r)) - 2 * a r ^ 2 * f r / r -
      r * deriv V (f r) = r * (2 * f r * (da / r) - deriv V (f r)) := by
    field_simp [hr_ne]
    ring
  rw [halg, mul_eq_zero, or_iff_right hr_ne, sub_eq_zero, eq_comm]

/-- On the negative BPS Higgs branch `f' = -a f / r` on `(0, ∞)`, the Higgs Euler--Lagrange
equation is equivalent to `deriv V (f r) = -2 * f r * (da / r)`. -/
theorem eulerLagrange1D_higgs_on_negative_bps {β σ e : ℝ} {V : ℝ → ℝ} {a a' f : ℝ → ℝ}
    {r da : ℝ} (hr : 0 < r) (hV : DifferentiableAt ℝ V (f r))
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-(a s * f s / s)) s)
    (ha : HasDerivAt a da r) :
    TauCeti.eulerLagrange1D (higgsRadialLagrangian β σ e V a a') f r = 0 ↔
      deriv V (f r) = -(2 * f r * (da / r)) := by
  have hr_ne : r ≠ 0 := hr.ne'
  rw [eulerLagrange1D_higgs hr_ne hV]
  have hev : (fun s ↦ 2 * s * deriv f s) =ᶠ[𝓝 r] fun s ↦ -(2 * a s * f s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hs_ne : s ≠ 0 := hs.ne'
    rw [(hf s hs).deriv]
    field_simp [hs_ne]
  have hmul : HasDerivAt (fun s ↦ -(2 * a s * f s))
      (-(2 * (da * f r + a r * (-(a r * f r / r))))) r := by
    simpa [mul_assoc] using ((ha.fun_mul (hf r hr)).const_mul 2).fun_neg
  rw [hev.deriv_eq, hmul.deriv]
  have halg : -(2 * (da * f r + a r * (-(a r * f r / r)))) - 2 * a r ^ 2 * f r / r -
      r * deriv V (f r) = -r * (deriv V (f r) + 2 * f r * (da / r)) := by
    field_simp [hr_ne]
    ring
  rw [halg, mul_eq_zero, neg_eq_zero, or_iff_right hr_ne, add_eq_zero_iff_eq_neg]

/-- Radial Lagrangian for varying the gauge profile `a` with Higgs profile `(f, f')` fixed. -/
def gaugeRadialLagrangian (β σ e : ℝ) (V : ℝ → ℝ) (f f' : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun (v, q, r) ↦ r * effectiveLagrangian β σ e V (f r) (f' r) q v r

/-- Definitional unfolding of `gaugeRadialLagrangian`. -/
theorem gaugeRadialLagrangian_def (β σ e : ℝ) (V : ℝ → ℝ) (f f' : ℝ → ℝ) :
    gaugeRadialLagrangian β σ e V f f' =
      fun (v, q, r) ↦ r * effectiveLagrangian β σ e V (f r) (f' r) q v r := by rfl

/-- Pointwise evaluation of `gaugeRadialLagrangian`. -/
@[simp]
theorem gaugeRadialLagrangian_apply (β σ e : ℝ) (V : ℝ → ℝ) (f f' : ℝ → ℝ) (v q r : ℝ) :
    gaugeRadialLagrangian β σ e V f f' (v, q, r) =
      r * effectiveLagrangian β σ e V (f r) (f' r) q v r := by rfl

private lemma lagrangianMomentum_gaugeRadial_at {β σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0)
    (he : e ≠ 0) (V : ℝ → ℝ) (f f' a : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hYs : 0 < auxY β σ e (deriv a s) s) :
    TauCeti.lagrangianMomentum (gaugeRadialLagrangian β σ e V f f') a s =
      -((deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) := by
  rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
  have hfn : (fun w : ℝ ↦ gaugeRadialLagrangian β σ e V f f' (w, a s, s)) =
      fun w : ℝ ↦ s * (-(f' s ^ 2) - a s ^ 2 * f s ^ 2 / s ^ 2 - V (f s) + 1 / β) -
        (s / β) * auxY β σ e w s ^ σ := by
    ext w
    rw [gaugeRadialLagrangian_apply, effectiveLagrangian_def]
    ring
  have hY_deriv : HasDerivAt (fun w : ℝ ↦ auxY β σ e w s)
      ((β / σ) * (2 * deriv a s / (2 * (e * s) ^ 2))) (deriv a s) := by
    have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (2 * (e * s) ^ 2))
        (2 * deriv a s / (2 * (e * s) ^ 2)) (deriv a s) := by
      simpa using (hasDerivAt_pow 2 (deriv a s)).div_const (2 * (e * s) ^ 2)
    simpa [auxY_def] using (hsq.const_mul (β / σ)).const_add 1
  have hrpow : HasDerivAt (fun w : ℝ ↦ auxY β σ e w s ^ σ)
      (σ * auxY β σ e (deriv a s) s ^ (σ - 1) *
        ((β / σ) * (2 * deriv a s / (2 * (e * s) ^ 2)))) (deriv a s) := by
    have hd := hY_deriv.rpow_const (p := σ) (Or.inl hYs.ne')
    refine hd.congr_deriv ?_
    ring
  have htot : HasDerivAt
      (fun w : ℝ ↦ s * (-(f' s ^ 2) - a s ^ 2 * f s ^ 2 / s ^ 2 - V (f s) + 1 / β) -
        (s / β) * auxY β σ e w s ^ σ)
      (-((s / β) * (σ * auxY β σ e (deriv a s) s ^ (σ - 1) *
        ((β / σ) * (2 * deriv a s / (2 * (e * s) ^ 2)))))) (deriv a s) := by
    simpa using (hrpow.const_mul (s / β)).const_sub _
  rw [hfn, htot.deriv]
  field_simp [hβ, hσ, he, hs]

/-- Pointwise formula for `TauCeti.eulerLagrange1D` on `gaugeRadialLagrangian` whenever
`auxY β σ e (deriv a r) r > 0` and `deriv a` is continuous at `r`. -/
theorem eulerLagrange1D_gauge_eq {β σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f f' a : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hY : 0 < auxY β σ e (deriv a r) r) (hca' : ContinuousAt (deriv a) r) :
    TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f f') a r =
      -(deriv (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) r -
        2 * a r * f r ^ 2 / r) := by
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hcontY : ContinuousAt (fun s ↦ auxY β σ e (deriv a s) s) r := by
    have hden : (2 : ℝ) * (e * r) ^ 2 ≠ 0 := by positivity
    have hsub : ContinuousAt (fun s ↦ deriv a s ^ 2 / (2 * (e * s) ^ 2)) r :=
      (hca'.pow 2).div ((continuousAt_const.mul continuousAt_id |>.pow 2).const_mul 2) hden
    have haux : (fun s ↦ auxY β σ e (deriv a s) s) =
        fun s ↦ 1 + (β / σ) * (deriv a s ^ 2 / (2 * (e * s) ^ 2)) := by
      ext s; rw [auxY_def]
    rw [haux]
    exact continuousAt_const.add (continuousAt_const.mul hsub)
  have hm_ev : TauCeti.lagrangianMomentum (gaugeRadialLagrangian β σ e V f f') a =ᶠ[𝓝 r]
      fun s ↦ -((deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hr, hcontY.eventually (isOpen_Ioi.mem_nhds hY)] with
      s hs hYs
    exact lagrangianMomentum_gaugeRadial_at hβ hσ he V f f' a hs hYs
  have hpos_fn : (fun q : ℝ ↦ gaugeRadialLagrangian β σ e V f f' (deriv a r, q, r)) =
      fun q : ℝ ↦ -(r * f r ^ 2 / r ^ 2) * q ^ 2 +
        r * (-(f' r ^ 2) - V (f r) + (1 / β) * (1 - auxY β σ e (deriv a r) r ^ σ)) := by
    ext q
    rw [gaugeRadialLagrangian_apply, effectiveLagrangian_def]
    ring
  have hpos_d : HasDerivAt
      (fun q : ℝ ↦ -(r * f r ^ 2 / r ^ 2) * q ^ 2 +
        r * (-(f' r ^ 2) - V (f r) + (1 / β) * (1 - auxY β σ e (deriv a r) r ^ σ)))
      (-(r * f r ^ 2 / r ^ 2) * (2 * a r)) (a r) := by
    simpa using ((hasDerivAt_pow 2 (a r)).const_mul (-(r * f r ^ 2 / r ^ 2))).add_const
      (r * (-(f' r ^ 2) - V (f r) + (1 / β) * (1 - auxY β σ e (deriv a r) r ^ σ)))
  rw [hm_ev.deriv_eq, deriv.fun_neg, hpos_fn, hpos_d.deriv]
  field_simp [hr]
  ring

/-- Vanishing of the gauge radial Euler--Lagrange expression holds if and only if
`d/dr ((a' / (e^2 r)) * Y^(σ - 1)) = 2 a f^2 / r`. -/
theorem eulerLagrange1D_gauge {β σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f f' a : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hY : 0 < auxY β σ e (deriv a r) r) (hca' : ContinuousAt (deriv a) r) :
    TauCeti.eulerLagrange1D (gaugeRadialLagrangian β σ e V f f') a r = 0 ↔
      deriv (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1)) r =
        2 * a r * f r ^ 2 / r := by
  rw [eulerLagrange1D_gauge_eq hβ hσ he hr hY hca', neg_eq_zero, sub_eq_zero]

/-! ### First Integral of the Gauge Equation and Constitutive Relation -/

/-- On `(0, ∞)`, if the gauge Euler--Lagrange flux has derivative `2 a f^2 / s` and
`f' = a f / s`, then the first-integral quantity `(a' / (e^2 s)) * Y^(σ - 1) - f^2` has
zero derivative at every `s > 0`. -/
theorem deriv_gauge_first_integral_eq_zero {β σ e : ℝ} {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s) :
    ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) - f t ^ 2)
        s = 0 := by
  intro s hs
  have hf2 : HasDerivAt (fun t ↦ f t ^ 2) (2 * f s * (a s * f s / s)) s := by
    simpa [mul_comm] using (hf s hs).fun_pow 2
  have hsub := (hg s hs).fun_sub hf2
  rw [hsub.deriv]
  ring

/-- Integration of the gauge Euler--Lagrange equation on `(0, ∞)` using the positive Higgs
branch `f' = a f / s`: `(a' / (e^2 r)) * Y^(σ - 1) - f^2` is constant on `(0, ∞)`. -/
theorem gauge_first_integral_of_positive_bps {β σ e : ℝ} {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s) :
    ∃ C_a : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) - f r ^ 2 = C_a := by
  have hdiff : DifferentiableOn ℝ
      (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) - f t ^ 2)
      (Set.Ioi 0) := by
    intro s hs
    exact ((hg s hs).fun_sub ((hf s hs).fun_pow 2)).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn
      (deriv (fun t ↦
        (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) - f t ^ 2))
      0 (Set.Ioi 0) := by
    intro s hs
    exact deriv_gauge_first_integral_eq_zero hg hf s hs
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hzero

/-- If the axial magnetic field `B(r) = -a'(r) / (e r)` vanishes as `r → ∞`, then the gauge
Euler--Lagrange flux `(a'(r) / (e^2 r)) * Y(r)^(σ - 1)` also vanishes as `r → ∞`. -/
theorem tendsto_gaugeFlux_of_tendsto_magneticField {β σ e : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0)
    {a : ℝ → ℝ} (hB_top : Tendsto (fun r ↦ magneticField e (deriv a r) r) atTop (𝓝 0)) :
    Tendsto (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun s ↦ -(magneticField e (deriv a s) s) / e) atTop (𝓝 0) := by
    simpa using hB_top.neg.div_const e
  have hbase : Tendsto
      (fun s ↦ 1 + (β / (2 * σ)) * magneticField e (deriv a s) s ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.mul (hB_top.pow 2))
  have hpow : Tendsto
      (fun s ↦ (1 + (β / (2 * σ)) * magneticField e (deriv a s) s ^ 2) ^ (σ - 1))
      atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hprod : Tendsto
      (fun s ↦ (-(magneticField e (deriv a s) s) / e) *
        (1 + (β / (2 * σ)) * magneticField e (deriv a s) s ^ 2) ^ (σ - 1))
      atTop (𝓝 0) := by
    simpa using h1.mul hpow
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
  rw [magneticField_def, auxY_def]
  have hdiv : -(-deriv a s / (e * s)) / e = deriv a s / (e ^ 2 * s) := by field_simp [he, hs]
  have hY : 1 + (β / (2 * σ)) * (-deriv a s / (e * s)) ^ 2 =
      1 + (β / σ) * (deriv a s ^ 2 / (2 * (e * s) ^ 2)) := by
    field_simp [hσ, he, hs]
  rw [hdiv, hY]

/-- Asymptotic boundary conditions `f → 1` and `B(r) → 0` fix the integration constant `C_a = -1`
and yield `a' / r = e^2 (f^2 - 1) Y^(1 - σ)` whenever `Y > 0`. -/
theorem gauge_first_integral_const_eq_neg_one {β σ e C_a : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0)
    {f a : ℝ → ℝ}
    (hconst : ∀ r ∈ Set.Ioi (0 : ℝ),
      (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) - f r ^ 2 = C_a)
    (hf_top : Tendsto f atTop (𝓝 1))
    (hB_top : Tendsto (fun r ↦ magneticField e (deriv a r) r) atTop (𝓝 0)) :
    C_a = -1 ∧ ∀ r ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a r) r →
      deriv a r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ) := by
  have hg_top := tendsto_gaugeFlux_of_tendsto_magneticField (β := β) hσ he hB_top
  have hlim : Tendsto
      (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1) - f s ^ 2)
      atTop (𝓝 (-1)) := by
    simpa using hg_top.sub (hf_top.pow 2)
  have hev : Tendsto
      (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1) - f s ^ 2)
      atTop (𝓝 C_a) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact (hconst r hr).symm)
  have hCa : C_a = -1 := tendsto_nhds_unique hev hlim
  refine ⟨hCa, fun r hr hY ↦ ?_⟩
  have hrel := hconst r hr
  rw [hCa] at hrel
  have hrpow : auxY β σ e (deriv a r) r ^ (σ - 1) * auxY β σ e (deriv a r) r ^ (1 - σ) = 1 := by
    rw [← Real.rpow_add hY, show (σ - 1) + (1 - σ) = 0 by ring, Real.rpow_zero]
  have hrel' : (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) = f r ^ 2 - 1 := by
    linarith [hrel]
  have h1 : deriv a r / r = (deriv a r / (e ^ 2 * r)) * e ^ 2 := by
    field_simp [he, hr.ne']
  calc deriv a r / r
      = (deriv a r / (e ^ 2 * r)) * e ^ 2 *
          (auxY β σ e (deriv a r) r ^ (σ - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) := by
        rw [hrpow, mul_one, h1]
    _ = (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) *
          (e ^ 2 * auxY β σ e (deriv a r) r ^ (1 - σ)) := by ring
    _ = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ) := by rw [hrel']; ring

/-- End-to-end derivation of the first-order gauge Bogomol'nyi equation
`a' / r = e^2 (f^2 - 1) Y^(1 - σ)` from the gauge Euler--Lagrange equation, positive Higgs
branch, and asymptotic boundary conditions. -/
theorem gauge_firstOrder_of_positive_bps {β σ e : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0) {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (a s * f s / s) s)
    (hf_top : Tendsto f atTop (𝓝 1))
    (hB_top : Tendsto (fun r ↦ magneticField e (deriv a r) r) atTop (𝓝 0)) :
    ∀ r ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a r) r →
      deriv a r / r = e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ) := by
  obtain ⟨C_a, hconst⟩ := gauge_first_integral_of_positive_bps hg hf
  exact (gauge_first_integral_const_eq_neg_one hσ he hconst hf_top hB_top).2

/-- On `(0, ∞)`, on the negative Higgs branch `f' = -a f / s`, the first-integral quantity
`(a' / (e^2 s)) * Y^(σ - 1) + f^2` has zero derivative at every `s > 0`. -/
theorem deriv_gauge_first_integral_neg_eq_zero {β σ e : ℝ} {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-(a s * f s / s)) s) :
    ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) + f t ^ 2)
        s = 0 := by
  intro s hs
  have hf2 : HasDerivAt (fun t ↦ f t ^ 2) (2 * f s * (-(a s * f s / s))) s := by
    simpa [mul_comm] using (hf s hs).fun_pow 2
  rw [((hg s hs).fun_add hf2).deriv]
  ring

/-- Integration of the gauge Euler--Lagrange equation on `(0, ∞)` using the negative Higgs
branch `f' = -a f / s`: `(a' / (e^2 r)) * Y^(σ - 1) + f^2` is constant on `(0, ∞)`. -/
theorem gauge_first_integral_of_negative_bps {β σ e : ℝ} {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-(a s * f s / s)) s) :
    ∃ C_a : ℝ, ∀ r ∈ Set.Ioi (0 : ℝ),
      (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) + f r ^ 2 = C_a := by
  have hdiff : DifferentiableOn ℝ
      (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) + f t ^ 2)
      (Set.Ioi 0) :=
    fun s hs ↦ ((hg s hs).fun_add ((hf s hs).fun_pow 2)).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn
      (deriv (fun t ↦
        (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1) + f t ^ 2))
      0 (Set.Ioi 0) :=
    fun s hs ↦ deriv_gauge_first_integral_neg_eq_zero hg hf s hs
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hdiff hzero

/-- Negative-branch boundary evaluation (`f → 1`, `B(r) → 0`): `C_a = 1` and
`a' / r = -e^2 (f^2 - 1) Y^(1 - σ)` whenever `Y > 0`. -/
theorem gauge_first_integral_const_eq_pos_one {β σ e C_a : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0)
    {f a : ℝ → ℝ}
    (hconst : ∀ r ∈ Set.Ioi (0 : ℝ),
      (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) + f r ^ 2 = C_a)
    (hf_top : Tendsto f atTop (𝓝 1))
    (hB_top : Tendsto (fun r ↦ magneticField e (deriv a r) r) atTop (𝓝 0)) :
    C_a = 1 ∧ ∀ r ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a r) r →
      deriv a r / r = -(e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) := by
  have hg_top := tendsto_gaugeFlux_of_tendsto_magneticField (β := β) hσ he hB_top
  have hlim : Tendsto
      (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1) + f s ^ 2)
      atTop (𝓝 1) := by
    simpa using hg_top.add (hf_top.pow 2)
  have hev : Tendsto
      (fun s ↦ (deriv a s / (e ^ 2 * s)) * auxY β σ e (deriv a s) s ^ (σ - 1) + f s ^ 2)
      atTop (𝓝 C_a) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact (hconst r hr).symm)
  have hCa : C_a = 1 := tendsto_nhds_unique hev hlim
  refine ⟨hCa, fun r hr hY ↦ ?_⟩
  have hrel := hconst r hr
  rw [hCa] at hrel
  have hrpow : auxY β σ e (deriv a r) r ^ (σ - 1) * auxY β σ e (deriv a r) r ^ (1 - σ) = 1 := by
    rw [← Real.rpow_add hY, show (σ - 1) + (1 - σ) = 0 by ring, Real.rpow_zero]
  have hrel' :
      (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) = -(f r ^ 2 - 1) := by
    linarith [hrel]
  have h1 : deriv a r / r = (deriv a r / (e ^ 2 * r)) * e ^ 2 := by
    field_simp [he, hr.ne']
  calc deriv a r / r
      = (deriv a r / (e ^ 2 * r)) * e ^ 2 *
          (auxY β σ e (deriv a r) r ^ (σ - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) := by
        rw [hrpow, mul_one, h1]
    _ = (deriv a r / (e ^ 2 * r)) * auxY β σ e (deriv a r) r ^ (σ - 1) *
          (e ^ 2 * auxY β σ e (deriv a r) r ^ (1 - σ)) := by ring
    _ = -(e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) := by rw [hrel']; ring

/-- End-to-end derivation of the negative-branch first-order gauge Bogomol'nyi equation
`a' / r = -e^2 (f^2 - 1) Y^(1 - σ)`. -/
theorem gauge_firstOrder_of_negative_bps {β σ e : ℝ} (hσ : σ ≠ 0) (he : e ≠ 0) {f a : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t ↦ (deriv a t / (e ^ 2 * t)) * auxY β σ e (deriv a t) t ^ (σ - 1))
        (2 * a s * f s ^ 2 / s) s)
    (hf : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt f (-(a s * f s / s)) s)
    (hf_top : Tendsto f atTop (𝓝 1))
    (hB_top : Tendsto (fun r ↦ magneticField e (deriv a r) r) atTop (𝓝 0)) :
    ∀ r ∈ Set.Ioi (0 : ℝ), 0 < auxY β σ e (deriv a r) r →
      deriv a r / r = -(e ^ 2 * (f r ^ 2 - 1) * auxY β σ e (deriv a r) r ^ (1 - σ)) := by
  obtain ⟨C_a, hconst⟩ := gauge_first_integral_of_negative_bps hg hf
  exact (gauge_first_integral_const_eq_pos_one hσ he hconst hf_top hB_top).2

/-- Combining the definition of `Y = auxY β σ e a' r` with the first-order gauge equation
`a' / r = e^2 (f^2 - 1) Y^(1 - σ)` yields the algebraic constitutive relation
`(β e^2 / (2σ)) (f^2 - 1)^2 = (Y - 1) Y^(2σ - 2)`. -/
theorem constitutive_relation_of_bps {β σ e fVal a' r : ℝ} (he : e ≠ 0) (hr : r ≠ 0)
    (hσ : σ ≠ 0) (hY : 0 < auxY β σ e a' r)
    (ha' : a' / r = e ^ 2 * (fVal ^ 2 - 1) * auxY β σ e a' r ^ (1 - σ)) :
    (β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2 =
      (auxY β σ e a' r - 1) * auxY β σ e a' r ^ (2 * σ - 2) := by
  set Y : ℝ := auxY β σ e a' r
  have hY_sub : Y - 1 = (β / σ) * ((a' / r) ^ 2 / (2 * e ^ 2)) := by
    dsimp [Y]
    rw [auxY_def]
    field_simp [hr, he]
    ring
  rw [ha'] at hY_sub
  have hY_alg : (Y - 1) =
      (β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2 * (Y ^ (1 - σ) * Y ^ (1 - σ)) := by
    calc
      Y - 1 = (β / σ) * ((e ^ 2 * (fVal ^ 2 - 1) * Y ^ (1 - σ)) ^ 2 / (2 * e ^ 2)) := hY_sub
      _ = (β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2 * (Y ^ (1 - σ) * Y ^ (1 - σ)) := by
        field_simp [hσ, he]
  have hrpow : (Y ^ (1 - σ) * Y ^ (1 - σ)) * Y ^ (2 * σ - 2) = 1 := by
    rw [← Real.rpow_add hY, ← Real.rpow_add hY,
      show (1 - σ) + (1 - σ) + (2 * σ - 2) = 0 by ring, Real.rpow_zero]
  calc
    (β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2 =
        ((β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2) *
          ((Y ^ (1 - σ) * Y ^ (1 - σ)) * Y ^ (2 * σ - 2)) := by
      rw [hrpow, mul_one]
    _ = ((β * e ^ 2 / (2 * σ)) * (fVal ^ 2 - 1) ^ 2 * (Y ^ (1 - σ) * Y ^ (1 - σ))) *
          Y ^ (2 * σ - 2) := by ring
    _ = (Y - 1) * Y ^ (2 * σ - 2) := by rw [← hY_alg]

end Papers.arxiv_2609_08111
end
