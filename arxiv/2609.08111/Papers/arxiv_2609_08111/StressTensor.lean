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

public import Papers.arxiv_2609_08111.Model

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Diagonal

/-!
# Covariant Stress-Energy Tensor and Radial Conservation Law

This module formalizes the covariant energy--momentum tensor components `T_{μν}` and mixed
components `T^μ_ν` for the four-dimensional Abelian Kruglov--Higgs system, their evaluation on
the static cylindrically symmetric Nielsen--Olesen ansatz, the radial covariant conservation law
`∇_μ T^μ_r = (1/r) ((r T^r_r)' - T^θ_θ)`, and the equivalence with the exact variational
Kruglov stress tensor when `𝒢 = 0`.

## Main declarations

* `stressTensorHiggs`, `stressTensorKruglov`, `stressTensor`, `mixedStressTensor`:
  Higgs, Kruglov gauge, total, and mixed energy--momentum tensor components.
* `mixedStressTensor_off_diag`, `mixedStressTensor_diag`: evaluation of all off-diagonal and
  diagonal components of `T^μ_ν` on the Nielsen--Olesen ansatz.
* `covariantDivMixed`, `covariantDivMixed_radial`, `stressless_implies_covariantDiv_zero`,
  `mixedStressTensor_covariantDiv_radial`, `stressless_mixedStressTensor_covariantDiv_zero`:
  covariant conservation law `(r T^r_r)' = T^θ_θ` and sufficiency of `T^r_r = T^θ_θ = 0`
  wired directly to `mixedStressTensor`.
* `stressTensorKruglovExact`, `stressTensorKruglov_eq_exact_of_dualZero`,
  `stressTensorKruglov_ansatz_eq_exact`: exact variational Kruglov stress tensor retaining the
  `-β γ 𝒢^2 / (2σ)` term in the prefactor base and its agreement with `stressTensorKruglov`
  whenever `𝒢 = 0`.

## Source correspondence

* `main.tex` (`arXiv:2609.08111v5`):
  - Section 3.1: Radial conservation law, stressless condition (`\label{stressless}`),
    energy--momentum tensor components, and auxiliary quantities `K`, `Y` (`\label{eq:X}`).

## Formalization notes

* Note that the paper defines `T_{\mu\nu} = g_{\mu\nu} \mathcal{L} - ...` (opposite overall sign to
  standard Hilbert conventions), which produces `T^t_t = \mathcal{L}_{\mathrm{eff}}` as stated.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_08111

open scoped Topology

private lemma exp_phase_conj_mul_self (n : ℤ) (θ : ℝ) :
    star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
  have harg : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm : Complex.normSq (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) = 1 := by
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [← Complex.ofReal_one, ← hnorm, Complex.normSq_eq_conj_mul_self]
  rfl

private lemma norm_sq_gaugeCovDeriv_1 {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) :
    (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
      gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x).re = f' ^ 2 := by
  rw [gaugeCovDeriv_ansatz he hf 1]
  simp only [↓reduceIte]
  have hs : star ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
      ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) =
      (f' : ℂ) ^ 2 * (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, sq]; ring
  rw [hs, exp_phase_conj_mul_self, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_sq_gaugeCovDeriv_2 {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) :
    (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
      gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x).re =
      a (x 1) ^ 2 * f (x 1) ^ 2 := by
  rw [gaugeCovDeriv_ansatz he hf 2]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hI : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hs : star (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
      (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
        Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) =
      ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
        (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc
      (starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          ((f (x 1) : ℂ) * ((a (x 1) : ℂ) * -Complex.I)) *
          (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I))
        = (-Complex.I * Complex.I) * ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
            ((starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by ring
      _ = ((a (x 1) : ℂ) ^ 2 * (f (x 1) : ℂ) ^ 2) *
            (star (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by
            rw [hI, one_mul]; rfl
  rw [hs, exp_phase_conj_mul_self, mul_one]
  norm_cast

/-! ### Energy--Momentum Tensor Components and Radial Conservation -/

/-- Higgs part of the energy--momentum tensor `T_{μν}^{Higgs}`. -/
def stressTensorHiggs (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (V : ℝ → ℝ) (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  g x μ ν * higgsLagrangian gInv V e A φ x -
    (star (gaugeCovDeriv e A φ μ x) * gaugeCovDeriv e A φ ν x +
      star (gaugeCovDeriv e A φ ν x) * gaugeCovDeriv e A φ μ x).re

theorem stressTensorHiggs_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (V : ℝ → ℝ) (e : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    stressTensorHiggs g gInv V e A φ μ ν x =
      g x μ ν * higgsLagrangian gInv V e A φ x -
        (star (gaugeCovDeriv e A φ μ x) * gaugeCovDeriv e A φ ν x +
          star (gaugeCovDeriv e A φ ν x) * gaugeCovDeriv e A φ μ x).re := by rfl

/-- Kruglov gauge part of the energy--momentum tensor `T_{μν}^{Kruglov}` (as in source Eq. (224),
dropping the `𝒢^2` term inside the prefactor base). -/
def stressTensorKruglov (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  g x μ ν * kruglovLagrangian β γ σ (maxwellInvariantF gInv A x) (dualInvariantG g A x) +
    (1 + β * maxwellInvariantF gInv A x / σ) ^ (σ - 1) *
      ((∑ α : Fin 4, ∑ beta : Fin 4,
          fieldStrength A μ α x * fieldStrength A ν beta x * gInv x α beta) -
        γ * (dualInvariantG g A x) ^ 2 * g x μ ν)

theorem stressTensorKruglov_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    stressTensorKruglov g gInv β γ σ A μ ν x =
      g x μ ν * kruglovLagrangian β γ σ (maxwellInvariantF gInv A x) (dualInvariantG g A x) +
        (1 + β * maxwellInvariantF gInv A x / σ) ^ (σ - 1) *
          ((∑ α : Fin 4, ∑ beta : Fin 4,
              fieldStrength A μ α x * fieldStrength A ν beta x * gInv x α beta) -
            γ * (dualInvariantG g A x) ^ 2 * g x μ ν) := by rfl

/-- Total covariant energy--momentum tensor `T_{μν}`. -/
def stressTensor (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  stressTensorHiggs g gInv V e A φ μ ν x + stressTensorKruglov g gInv β γ σ A μ ν x

theorem stressTensor_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    stressTensor g gInv β γ σ e V A φ μ ν x =
      stressTensorHiggs g gInv V e A φ μ ν x +
        stressTensorKruglov g gInv β γ σ A μ ν x := by rfl

/-- Mixed energy--momentum tensor `T^μ_ν = g^{μα} T_{αν}`. -/
def mixedStressTensor (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ α : Fin 4, gInv x μ α * stressTensor g gInv β γ σ e V A φ α ν x

theorem mixedStressTensor_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ e : ℝ) (V : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (φ : (Fin 4 → ℝ) → ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    mixedStressTensor g gInv β γ σ e V A φ μ ν x =
      ∑ α : Fin 4, gInv x μ α * stressTensor g gInv β γ σ e V A φ α ν x := by rfl

private lemma cross_gaugeCovDeriv_12_re {n : ℤ} {e : ℝ} (he : e ≠ 0) {f a : ℝ → ℝ} {f' : ℝ}
    {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1)) :
    (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
        gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x +
      star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
        gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x).re = 0 := by
  rw [gaugeCovDeriv_ansatz he hf 1, gaugeCovDeriv_ansatz he hf 2]
  simp only [↓reduceIte, Fin.reduceEq]
  have hzero :
      star ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) +
        star (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) = 0 := by
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc
      (starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) * (f' : ℂ) *
          (Complex.I * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) +
        (starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
          ((f (x 1) : ℂ) * ((a (x 1) : ℂ) * -Complex.I)) *
          ((f' : ℂ) * Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I))
        = (Complex.I - Complex.I) * (f' : ℂ) * (a (x 1) : ℂ) * (f (x 1) : ℂ) *
            ((starRingEnd ℂ) (Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) *
              Complex.exp ((n : ℂ) * (x 2 : ℂ) * Complex.I)) := by ring
      _ = 0 := by simp
  rw [hzero, Complex.zero_re]

private lemma off_diag_stressTensor_zero {n : ℤ} {β γ σ e : ℝ} (he : e ≠ 0) {V : ℝ → ℝ}
    {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hf : HasDerivAt f f' (x 1))
    (ha : HasDerivAt a a' (x 1)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    stressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν x = 0 := by
  have hD := fun κ ↦ gaugeCovDeriv_ansatz (n := n) he (a := a) hf κ
  have hF := fun κ lam ↦ fieldStrength_ansatz (n := n) he ha κ lam
  have hcross := cross_gaugeCovDeriv_12_re (n := n) he (a := a) hf
  have hcross' :
      (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x +
        star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x).re = 0 := by
    simpa [add_comm] using hcross
  rw [stressTensor_def, stressTensorHiggs_def, stressTensorKruglov_def, cylMetricAt_def]
  have hdiag0 : cylMetric (x 1) μ ν = 0 := by
    rw [cylMetric_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hμν]
  rw [hdiag0]
  have hhiggs : (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x) *
        gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) ν x +
      star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) ν x) *
        gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ x).re = 0 := by
    fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hμν
    · simp [hD]
    · simp [hD]
    · simp [hD]
    · simp [hD]
    · exact hcross
    · simp [hD]
    · simp [hD]
    · exact hcross'
    · simp [hD]
    · simp [hD]
    · simp [hD]
    · simp [hD]
  have hgauge : ∑ α : Fin 4, ∑ b : Fin 4,
      fieldStrength (nielsenOlesenA n e a) μ α x *
        fieldStrength (nielsenOlesenA n e a) ν b x * cylMetricInv (x 1) α b = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hF, cylMetricInv_apply]
    fin_cases μ <;> fin_cases ν <;> try exact absurd rfl hμν
    all_goals simp
  rw [hhiggs, hgauge]
  ring

/-- Off-diagonal components of the mixed energy--momentum tensor `T^μ_ν` vanish on the ansatz. -/
theorem mixedStressTensor_off_diag {n : ℤ} {β γ σ e : ℝ}
    (he : e ≠ 0) {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν x = 0 := by
  rw [mixedStressTensor_def]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  by_cases hμα : μ = α
  · subst hμα
    rw [off_diag_stressTensor_zero he hf ha hμν, mul_zero]
  · simp [cylMetricInv_apply, hμα]

/-- Explicit formulas for all four diagonal components of `T^μ_ν` on the Nielsen--Olesen ansatz
(for `r = x 1 ≠ 0`, `f(r) ≥ 0`, `β ≠ 0`, `σ ≠ 0`, `e ≠ 0`). -/
theorem mixedStressTensor_diag {n : ℤ} {β γ σ e : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0)
    {V : ℝ → ℝ} {f a : ℝ → ℝ} {f' a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0)
    (hf_nonneg : 0 ≤ f (x 1)) (hf : HasDerivAt f f' (x 1)) (ha : HasDerivAt a a' (x 1)) :
    let T := mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f)
    let Leff := effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1)
    let K := kruglovFluxK β σ e a' (x 1)
    T 0 0 x = Leff ∧
    T 1 1 x = Leff + K + 2 * f' ^ 2 ∧
    T 2 2 x = Leff + K + 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 ∧
    T 3 3 x = Leff := by
  have hkin := higgsKineticTerm_ansatz (n := n) he (a := a) hx hf
  have hnorm := norm_nielsenOlesenPhi (n := n) hf_nonneg
  have hF := (maxwellInvariantF_ansatz (n := n) he hx ha).2.2
  have hG := dualInvariantG_ansatz (n := n) he hx ha
  have hL : higgsLagrangian (fun y ↦ cylMetricInv (y 1)) V e
        (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x +
        kruglovLagrangian β γ σ
          (maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x)
          (dualInvariantG cylMetricAt (nielsenOlesenA n e a) x) =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) := by
    rw [higgsLagrangian_def, kruglovLagrangian_def, effectiveLagrangian_def, hkin, hnorm, hF, hG,
      auxY_def]
    congr 1
    field_simp [hβ, hσ]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, sub_zero]
  have hD := fun κ ↦ gaugeCovDeriv_ansatz (n := n) he (a := a) hf κ
  have hFs := fun κ lam ↦ fieldStrength_ansatz (n := n) he ha κ lam
  have h1 := norm_sq_gaugeCovDeriv_1 (n := n) he (a := a) hf
  have h2 := norm_sq_gaugeCovDeriv_2 (n := n) he (a := a) hf
  have hY : 1 + β * maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x / σ =
      auxY β σ e a' (x 1) := by
    rw [hF, auxY_def]; ring
  have hL0 := hG ▸ hL
  have hinv1 : cylMetricInv (x 1) 1 1 = -1 := by simp [cylMetricInv_apply]
  have hinv2 : cylMetricInv (x 1) 2 2 = -(x 1 ^ 2)⁻¹ := by simp [cylMetricInv_apply]
  have hg1 : cylMetric (x 1) 1 1 = -1 := by simp [cylMetric_apply]
  have hg2 : cylMetric (x 1) 2 2 = -x 1 ^ 2 := by simp [cylMetric_apply]
  have hT0 : mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 0 0 x =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) := by
    rw [mixedStressTensor_def, Fin.sum_univ_four]
    simp [cylMetricInv_apply, stressTensor_def, stressTensorHiggs_def, stressTensorKruglov_def,
      cylMetricAt_def, cylMetric_apply, hD, hFs, hG]
    linarith [hL0]
  have hT3 : mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 3 3 x =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) := by
    rw [mixedStressTensor_def, Fin.sum_univ_four]
    simp [cylMetricInv_apply, stressTensor_def, stressTensorHiggs_def, stressTensorKruglov_def,
      cylMetricAt_def, cylMetric_apply, hD, hFs, hG]
    linarith [hL0]
  have hT1 : mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 x =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) +
        kruglovFluxK β σ e a' (x 1) + 2 * f' ^ 2 := by
    rw [mixedStressTensor_def, Finset.sum_eq_single 1
      (fun α _ hα ↦ by simp [cylMetricInv_apply, hα.symm]) (fun h ↦ absurd (Finset.mem_univ 1) h)]
    rw [hinv1, stressTensor_def, stressTensorHiggs_def, stressTensorKruglov_def, cylMetricAt_def,
      hg1, hG, hY]
    have hK : ∑ α : Fin 4, ∑ b : Fin 4,
        fieldStrength (nielsenOlesenA n e a) 1 α x *
          fieldStrength (nielsenOlesenA n e a) 1 b x * cylMetricInv (x 1) α b =
        -(a' ^ 2 / (e * x 1) ^ 2) := by
      simp [hFs, cylMetricInv_apply]; ring
    have hD1 : (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x +
        star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 x).re = 2 * f' ^ 2 := by
      rw [Complex.add_re, h1]; ring
    rw [hD1, hK, kruglovFluxK_def]
    linarith [hL0]
  have hT2 : mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x =
      effectiveLagrangian β σ e V (f (x 1)) f' (a (x 1)) a' (x 1) +
        kruglovFluxK β σ e a' (x 1) + 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 := by
    rw [mixedStressTensor_def, Finset.sum_eq_single 2
      (fun α _ hα ↦ by simp [cylMetricInv_apply, hα.symm]) (fun h ↦ absurd (Finset.mem_univ 2) h)]
    rw [hinv2, stressTensor_def, stressTensorHiggs_def, stressTensorKruglov_def, cylMetricAt_def,
      hg2, hG, hY]
    have hK : ∑ α : Fin 4, ∑ b : Fin 4,
        fieldStrength (nielsenOlesenA n e a) 2 α x *
          fieldStrength (nielsenOlesenA n e a) 2 b x * cylMetricInv (x 1) α b =
        -(a' ^ 2 / e ^ 2) := by
      simp [hFs, cylMetricInv_apply]; ring
    have hD2 : (star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x +
        star (gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x) *
          gaugeCovDeriv e (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 x).re =
        2 * a (x 1) ^ 2 * f (x 1) ^ 2 := by
      rw [Complex.add_re, h2]; ring
    rw [hD2, hK, kruglovFluxK_def]
    have hlhs : -((x 1 ^ 2)⁻¹) *
        (-(x 1 ^ 2) * (higgsLagrangian (fun y ↦ cylMetricInv (y 1)) V e
            (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x) -
          2 * a (x 1) ^ 2 * f (x 1) ^ 2 +
          (-(x 1 ^ 2) * kruglovLagrangian β γ σ
            (maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x) 0 +
            auxY β σ e a' (x 1) ^ (σ - 1) * (-(a' ^ 2 / e ^ 2) - γ * 0 ^ 2 * -(x 1 ^ 2)))) =
        (higgsLagrangian (fun y ↦ cylMetricInv (y 1)) V e
            (nielsenOlesenA n e a) (nielsenOlesenPhi n f) x +
          kruglovLagrangian β γ σ
            (maxwellInvariantF (fun y ↦ cylMetricInv (y 1)) (nielsenOlesenA n e a) x) 0) +
          a' ^ 2 / (e * x 1) ^ 2 * auxY β σ e a' (x 1) ^ (σ - 1) +
          2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 := by
      field_simp [hx]
      ring
    rw [hlhs, hG.symm, hL]
  exact ⟨hT0, hT1, hT2, hT3⟩

/-- Covariant divergence `∇_μ T^μ_ν` of a `(1,1)`-tensor field `T^μ_ν` with respect to the
cylindrical Levi-Civita connection `cylChristoffel`. -/
def covariantDivMixed (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4,
    (partialReal (fun y ↦ T y μ ν) μ x +
      ∑ α : Fin 4, cylChristoffel x μ μ α * T x α ν -
      ∑ α : Fin 4, cylChristoffel x α μ ν * T x μ α)

theorem covariantDivMixed_def (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ν : Fin 4) (x : Fin 4 → ℝ) :
    covariantDivMixed T ν x =
      ∑ μ : Fin 4,
        (partialReal (fun y ↦ T y μ ν) μ x +
          ∑ α : Fin 4, cylChristoffel x μ μ α * T x α ν -
          ∑ α : Fin 4, cylChristoffel x α μ ν * T x μ α) := by rfl

/-- Radial covariant conservation identity: for any static cylindrically symmetric diagonal
tensor `T^μ_ν(r) = diag(T0(r), Tr(r), Tθ(r), Tz(r))`, `∇_μ T^μ_r = (1/r) * ((r T^r_r)' - T^θ_θ)`.
Hence `∇_μ T^μ_r = 0 ↔ (r T^r_r)' = T^θ_θ`. -/
theorem covariantDivMixed_radial {T0 Tr Tθ Tz : ℝ → ℝ} {dTr : ℝ} {x : Fin 4 → ℝ}
    (hx : x 1 ≠ 0) (hTr : HasDerivAt Tr dTr (x 1)) :
    let T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun y ↦ Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]
    HasDerivAt (fun r ↦ r * Tr r) (Tr (x 1) + x 1 * dTr) (x 1) ∧
      covariantDivMixed T 1 x = (1 / x 1) * ((Tr (x 1) + x 1 * dTr) - Tθ (x 1)) := by
  have hmul : HasDerivAt (fun r ↦ r * Tr r) (1 * Tr (x 1) + x 1 * dTr) (x 1) :=
    (hasDerivAt_id (x 1)).mul hTr
  rw [one_mul] at hmul
  refine ⟨hmul, ?_⟩
  rw [covariantDivMixed_def, Fin.sum_univ_four]
  have hchr := fun κ μ ν ↦ cylChristoffel_eq hx κ μ ν
  have hp0 : partialReal (fun y ↦ (Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]) 0 1)
      0 x = 0 := by
    rw [partialReal_def]
    have : (fun s : ℝ ↦
        Matrix.diagonal ![T0 (Function.update x 0 s 1), Tr (Function.update x 0 s 1),
          Tθ (Function.update x 0 s 1), Tz (Function.update x 0 s 1)] 0 1) = fun _ ↦ 0 := by
      ext s; rw [Matrix.diagonal_apply]; simp
    rw [this, deriv_const']
  have hp2 : partialReal (fun y ↦ (Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]) 2 1)
      2 x = 0 := by
    rw [partialReal_def]
    have : (fun s : ℝ ↦
        Matrix.diagonal ![T0 (Function.update x 2 s 1), Tr (Function.update x 2 s 1),
          Tθ (Function.update x 2 s 1), Tz (Function.update x 2 s 1)] 2 1) = fun _ ↦ 0 := by
      ext s; rw [Matrix.diagonal_apply]; simp
    rw [this, deriv_const']
  have hp3 : partialReal (fun y ↦ (Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]) 3 1)
      3 x = 0 := by
    rw [partialReal_def]
    have : (fun s : ℝ ↦
        Matrix.diagonal ![T0 (Function.update x 3 s 1), Tr (Function.update x 3 s 1),
          Tθ (Function.update x 3 s 1), Tz (Function.update x 3 s 1)] 3 1) = fun _ ↦ 0 := by
      ext s; rw [Matrix.diagonal_apply]; simp
    rw [this, deriv_const']
  have hp1 : partialReal (fun y ↦ (Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]) 1 1)
      1 x = dTr := by
    rw [partialReal_def]
    have hfn : (fun s : ℝ ↦
        Matrix.diagonal ![T0 (Function.update x 1 s 1), Tr (Function.update x 1 s 1),
          Tθ (Function.update x 1 s 1), Tz (Function.update x 1 s 1)] 1 1) = Tr := by
      ext s; rw [Matrix.diagonal_apply]; simp
    rw [hfn, hTr.deriv]
  rw [hp0, hp1, hp2, hp3]
  simp [hchr, Matrix.diagonal_apply]
  field_simp [hx]
  ring

/-- Stressless condition `T^r_r = 0` and `T^θ_θ = 0` implies `∇_μ T^μ_r = 0`. -/
theorem stressless_implies_covariantDiv_zero {T0 Tr Tθ Tz : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x 1 ≠ 0) (hTr_zero : ∀ r, Tr r = 0) (hTθ_zero : Tθ (x 1) = 0) :
    covariantDivMixed
      (fun y ↦ Matrix.diagonal ![T0 (y 1), Tr (y 1), Tθ (y 1), Tz (y 1)]) 1 x = 0 := by
  have hd : HasDerivAt Tr 0 (x 1) := by
    have : Tr = fun _ ↦ 0 := funext hTr_zero
    rw [this]
    exact hasDerivAt_const (x 1) 0
  have hcov := (covariantDivMixed_radial (T0 := T0) (Tθ := Tθ) (Tz := Tz) hx hd).2
  rw [hcov, hTr_zero (x 1), hTθ_zero]
  simp

/-- Radial covariant conservation law directly for `mixedStressTensor` on the Nielsen--Olesen
ansatz: for `0 < x 1` and smooth profiles `(f, a)` on `(0, ∞)`,
`∇_μ T^μ_r = (1 / r) * ((r T^r_r)' - T^θ_θ)`. -/
theorem mixedStressTensor_covariantDiv_radial {n : ℤ} {β γ σ e dTr : ℝ} (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : 0 < x 1) (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (ha : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt a (a' r) r)
    (hTr : HasDerivAt (fun r ↦ effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r +
      kruglovFluxK β σ e (a' r) r + 2 * f' r ^ 2) dTr (x 1)) :
    let T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun y μ ν ↦ mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y
    let Leff := fun r ↦ effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r
    let Tr := fun r ↦ Leff r + kruglovFluxK β σ e (a' r) r + 2 * f' r ^ 2
    let Tθ := fun r ↦ Leff r + kruglovFluxK β σ e (a' r) r + 2 * a r ^ 2 * f r ^ 2 / r ^ 2
    HasDerivAt (fun r ↦ r * Tr r) (Tr (x 1) + x 1 * dTr) (x 1) ∧
      covariantDivMixed T 1 x = (1 / x 1) * ((Tr (x 1) + x 1 * dTr) - Tθ (x 1)) := by
  intro T Leff Tr Tθ
  let Tdiag : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun y ↦ Matrix.diagonal ![Leff (y 1), Tr (y 1), Tθ (y 1), Leff (y 1)]
  have hdiag_rad := covariantDivMixed_radial (T0 := Leff) (Tr := Tr) (Tθ := Tθ) (Tz := Leff)
    hx.ne' hTr
  refine ⟨hdiag_rad.1, ?_⟩
  have hTeq_pt : ∀ μ ν : Fin 4, T x μ ν = Tdiag x μ ν := by
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hd := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
        hβ hσ he hx.ne' (hf_nonneg (x 1) hx) (hf (x 1) hx) (ha (x 1) hx)
      fin_cases μ
      · simpa [T, Tdiag, Leff] using hd.1
      · simpa [T, Tdiag, Leff, Tr] using hd.2.1
      · simpa [T, Tdiag, Leff, Tθ] using hd.2.2.1
      · simpa [T, Tdiag, Leff] using hd.2.2.2
    · have hoff := mixedStressTensor_off_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
        he (hf (x 1) hx) (ha (x 1) hx) hμν
      dsimp [T]
      rw [hoff]
      simp [Tdiag, hμν]
  have hp_off : ∀ μ : Fin 4, μ ≠ 1 → partialReal (fun y ↦ T y μ 1) μ x = 0 := by
    intro μ hμ1
    rw [partialReal_def]
    have hfn : (fun s : ℝ ↦ T (Function.update x μ s) μ 1) = fun _ ↦ 0 := by
      ext s
      have hupd1 : Function.update x μ s 1 = x 1 := Function.update_of_ne (Ne.symm hμ1) s x
      have hfr := hf (x 1) hx
      have har := ha (x 1) hx
      rw [← hupd1] at hfr har
      exact mixedStressTensor_off_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
        he hfr har hμ1
    rw [hfn, deriv_const']
  have hp_diag : partialReal (fun y ↦ T y 1 1) 1 x = dTr := by
    rw [partialReal_def]
    have hev : (fun s : ℝ ↦ T (Function.update x 1 s) 1 1) =ᶠ[𝓝 (x 1)] Tr := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      have hupd1 : Function.update x 1 s 1 = s := Function.update_self 1 s x
      have hfs := hf s hs
      have has := ha s hs
      have hfnns := hf_nonneg s hs
      rw [← hupd1] at hfs has hfnns
      have hd := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
        hβ hσ he (by rw [hupd1]; exact hs.ne') hfnns hfs has
      simpa [T, Leff, Tr, hupd1] using hd.2.1
    exact (hTr.congr_of_eventuallyEq hev).deriv
  have hp_diag' : partialReal (fun y ↦ Tdiag y 1 1) 1 x = dTr := by
    rw [partialReal_def]
    have hfn : (fun s : ℝ ↦ Tdiag (Function.update x 1 s) 1 1) = Tr := by
      ext s
      simp [Tdiag]
    rw [hfn, hTr.deriv]
  have hp_diag_off : ∀ μ : Fin 4, μ ≠ 1 → partialReal (fun y ↦ Tdiag y μ 1) μ x = 0 := by
    intro μ hμ1
    rw [partialReal_def]
    have hfn : (fun s : ℝ ↦ Tdiag (Function.update x μ s) μ 1) = fun _ ↦ 0 := by
      ext s
      simp [Tdiag, hμ1]
    rw [hfn, deriv_const']
  have hcov_eq : covariantDivMixed T 1 x = covariantDivMixed Tdiag 1 x := by
    rw [covariantDivMixed_def, covariantDivMixed_def]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hpart : partialReal (fun y ↦ T y μ 1) μ x = partialReal (fun y ↦ Tdiag y μ 1) μ x := by
      by_cases hμ1 : μ = 1
      · subst hμ1; rw [hp_diag, hp_diag']
      · rw [hp_off μ hμ1, hp_diag_off μ hμ1]
    have hs1 : ∑ α : Fin 4, cylChristoffel x μ μ α * T x α 1 =
        ∑ α : Fin 4, cylChristoffel x μ μ α * Tdiag x α 1 :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hTeq_pt α 1]
    have hs2 : ∑ α : Fin 4, cylChristoffel x α μ 1 * T x μ α =
        ∑ α : Fin 4, cylChristoffel x α μ 1 * Tdiag x μ α :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hTeq_pt μ α]
    rw [hpart, hs1, hs2]
  rw [hcov_eq]
  exact hdiag_rad.2

/-- Stressless sufficiency directly for `mixedStressTensor`: if `T^r_r = 0` on `(0, ∞)` and
`T^θ_θ(x) = 0` at `x` with `0 < x 1`, then the radial covariant divergence vanishes at `x`. -/
theorem stressless_mixedStressTensor_covariantDiv_zero {n : ℤ} {β γ σ e : ℝ}
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (he : e ≠ 0) {V : ℝ → ℝ} {f f' a a' : ℝ → ℝ}
    {x : Fin 4 → ℝ} (hx : 0 < x 1)
    (hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r)
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (ha : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt a (a' r) r)
    (hTr_zero : ∀ r ∈ Set.Ioi (0 : ℝ),
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 1 1 ![0, r, 0, 0] = 0)
    (hTθ_zero :
      mixedStressTensor cylMetricAt (fun y ↦ cylMetricInv (y 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) 2 2 x = 0) :
    covariantDivMixed
      (fun y μ ν ↦ mixedStressTensor cylMetricAt (fun z ↦ cylMetricInv (z 1))
        β γ σ e V (nielsenOlesenA n e a) (nielsenOlesenPhi n f) μ ν y) 1 x = 0 := by
  let Tr : ℝ → ℝ := fun r ↦
    effectiveLagrangian β σ e V (f r) (f' r) (a r) (a' r) r +
      kruglovFluxK β σ e (a' r) r + 2 * f' r ^ 2
  have hTr_on : ∀ r ∈ Set.Ioi (0 : ℝ), Tr r = 0 := by
    intro r hr
    have hd := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
      (x := ![0, r, 0, 0]) hβ hσ he hr.ne' (hf_nonneg r hr) (hf r hr) (ha r hr)
    simpa [Tr] using hd.2.1.symm.trans (hTr_zero r hr)
  have hTr_deriv : HasDerivAt Tr 0 (x 1) := by
    have hev : Tr =ᶠ[𝓝 (x 1)] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hx] with r hr
      exact hTr_on r hr
    exact (hasDerivAt_const (x 1) 0).congr_of_eventuallyEq hev
  have hcov := (mixedStressTensor_covariantDiv_radial (n := n) (γ := γ)
    hβ hσ he hx hf_nonneg hf ha hTr_deriv).2
  have hdx := mixedStressTensor_diag (n := n) (β := β) (γ := γ) (σ := σ) (V := V)
    hβ hσ he hx.ne' (hf_nonneg (x 1) hx) (hf (x 1) hx) (ha (x 1) hx)
  have hTθ_eq :
      effectiveLagrangian β σ e V (f (x 1)) (f' (x 1)) (a (x 1)) (a' (x 1)) (x 1) +
        kruglovFluxK β σ e (a' (x 1)) (x 1) + 2 * a (x 1) ^ 2 * f (x 1) ^ 2 / x 1 ^ 2 = 0 := by
    simpa using hdx.2.2.1.symm.trans hTθ_zero
  have hTr_eq :
      effectiveLagrangian β σ e V (f (x 1)) (f' (x 1)) (a (x 1)) (a' (x 1)) (x 1) +
        kruglovFluxK β σ e (a' (x 1)) (x 1) + 2 * f' (x 1) ^ 2 = 0 := hTr_on (x 1) hx
  dsimp only at hcov
  rw [hcov, hTr_eq, hTθ_eq]
  simp

/-! ### Exact Variational Kruglov Stress Tensor Equivalence when `𝒢 = 0` -/

/-- Exact variational Kruglov gauge part of the energy--momentum tensor
`T_{μν}^{Kruglov,exact}`, retaining the `-β γ 𝒢^2 / (2σ)` term inside the prefactor base. -/
def stressTensorKruglovExact (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  g x μ ν * kruglovLagrangian β γ σ (maxwellInvariantF gInv A x) (dualInvariantG g A x) +
    (1 + β * maxwellInvariantF gInv A x / σ -
        β * γ * (dualInvariantG g A x) ^ 2 / (2 * σ)) ^ (σ - 1) *
      ((∑ α : Fin 4, ∑ beta : Fin 4,
          fieldStrength A μ α x * fieldStrength A ν beta x * gInv x α beta) -
        γ * (dualInvariantG g A x) ^ 2 * g x μ ν)

theorem stressTensorKruglovExact_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (β γ σ : ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    stressTensorKruglovExact g gInv β γ σ A μ ν x =
      g x μ ν * kruglovLagrangian β γ σ (maxwellInvariantF gInv A x) (dualInvariantG g A x) +
        (1 + β * maxwellInvariantF gInv A x / σ -
            β * γ * (dualInvariantG g A x) ^ 2 / (2 * σ)) ^ (σ - 1) *
          ((∑ α : Fin 4, ∑ beta : Fin 4,
              fieldStrength A μ α x * fieldStrength A ν beta x * gInv x α beta) -
            γ * (dualInvariantG g A x) ^ 2 * g x μ ν) := by rfl

/-- Whenever `𝒢 = 0`, `stressTensorKruglov` (source Eq. (224)) coincides with the exact
variational tensor `stressTensorKruglovExact`. -/
theorem stressTensorKruglov_eq_exact_of_dualZero
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {β γ σ : ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → ℝ} {μ ν : Fin 4} {x : Fin 4 → ℝ}
    (hG : dualInvariantG g A x = 0) :
    stressTensorKruglov g gInv β γ σ A μ ν x =
      stressTensorKruglovExact g gInv β γ σ A μ ν x := by
  rw [stressTensorKruglov_def, stressTensorKruglovExact_def, hG]
  simp

/-- On the Nielsen--Olesen ansatz (`e ≠ 0`, `x 1 ≠ 0`), `stressTensorKruglov` equals
`stressTensorKruglovExact`. -/
theorem stressTensorKruglov_ansatz_eq_exact {n : ℤ} {β γ σ e : ℝ} (he : e ≠ 0)
    {a : ℝ → ℝ} {a' : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (ha : HasDerivAt a a' (x 1))
    {μ ν : Fin 4} :
    stressTensorKruglov cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ (nielsenOlesenA n e a) μ ν x =
    stressTensorKruglovExact cylMetricAt (fun y ↦ cylMetricInv (y 1))
      β γ σ (nielsenOlesenA n e a) μ ν x :=
  stressTensorKruglov_eq_exact_of_dualZero (dualInvariantG_ansatz he hx ha)

end Papers.arxiv_2609_08111
end
