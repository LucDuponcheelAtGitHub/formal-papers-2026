module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_05804.Characteristics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Changeover Time and Quantitative Two-Phase Characteristic Flow Estimates

This module formalizes the critical changeover time $t_{\rm c} = -\alpha^{-1}\log\theta$, the
rescaled characteristic ODE in $\tau = t / t_{\rm c}$, the two-phase approximate characteristic
system, and quantitative Duhamel / integrating-factor perturbation bounds comparing the exact
backward characteristic flow against the two-phase approximation in Appendix A of Conrad J. Burden,
*Multi-type branching diffusions with small mutation rates* (`arXiv:2610.05804`), under standard
Lean axioms.

## Main declarations

* `criticalTime`, `criticalTime_pos`,
  `exp_neg_mul_criticalTime`, `fellerMu_criticalTime`,
  `lt_criticalTime_iff`: critical changeover time
  $t_{\rm c} = -\alpha^{-1}\log\theta$ and scale identities at $t = t_{\rm c}$.
* `criticalTime_smul_charVectorField`,
  `criticalTime_smul_charVectorField_ne_plus`: rescaled characteristic vector
  field in $\tau = t / t_{\rm c}$ and concrete witness for the sign discrepancy in the Appendix A
  display.
* `approxCharVectorField`, `hasDerivAt_approxCharPhaseTwo`,
  `abs_boundaryMatch_fellerMu_criticalTime_le`,
  `isBigO_boundaryMatch_fellerMu_criticalTime`: two-phase approximate
  characteristic vector field, Phase-2 matrix-exponential solution, and $\mathcal{O}(\theta)$
  boundary-matching error at $t = t_{\rm c}$.
* `maxCoord_le_of_forall_le`,
  `abs_exp_neg_sum_sub_le`, `abs_exp_neg_sub_exp_neg_ge`,
  `backwardCharCurve_postCritical_bound`,
  `backwardCharCurve_integratingFactor_rep`,
  `backwardCharCurve_integratingFactor_bound`,
  `backwardCharInit_postCritical_approx_bound`,
  `symmTwoAllele_zero_gamma_gap`: Laplace-exponent Lipschitz bounds, uniform
  post-critical Phase-2 error bound on $[t_{\rm c}, T]$, exact integrating-factor representation
  and bound on $[0, T]$, combined two-phase $\mathcal{O}(\theta |\log\theta|)$ initial-value error
  bound, and unperturbed two-allele trajectory separation on $[1, t_{\rm c}]$.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 3 (Eq. (13), line 283) and Appendix A (lines
  672–716): all declarations above.

## Formalization Notes

In the unnumbered display on Appendix A line 675, factoring
$\frac{1}{2} t_{\rm c} = -(2\alpha)^{-1}\log\theta$ out of
$\frac{1}{2} t_{\rm c} e^{-\alpha t_{\rm c}\tau}\phi_j^2 -
\frac{1}{2} t_{\rm c}\theta \sum_i Q_{ji}\phi_i$ yields
$-(2\alpha)^{-1}\log\theta \{\theta^\tau \phi_j^2 - \theta \sum_i Q_{ji}\phi_i\}$ with a minus sign
before $\theta \sum_i Q_{ji}\phi_i$ rather than a plus sign
(`criticalTime_smul_charVectorField`, witness
`criticalTime_smul_charVectorField_ne_plus`). Equation (27)
immediately below returns to unrescaled time $t$ and is unaffected.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2610_05804

open ProbabilityTheory

/-! ## Section 1: Critical Changeover Time and Two-Phase Approximate Characteristics -/

section CriticalTime

/-- Critical changeover time $t_{\rm c} = -\alpha^{-1}\log\theta$ separating the genetic-drift
phase ($t < t_{\rm c}$) and mutation phase ($t > t_{\rm c}$) in the supercritical branching
diffusion (Eq. (13), line 283). -/
noncomputable def criticalTime (α θ : ℝ) : ℝ :=
  -α⁻¹ * Real.log θ

/-- Definitional expansion of `criticalTime`. -/
theorem criticalTime_def (α θ : ℝ) : criticalTime α θ = -α⁻¹ * Real.log θ := by rfl

@[simp, grind =] theorem criticalTime_one (α : ℝ) : criticalTime α 1 = 0 := by
  simp [criticalTime_def]

/-- Positivity of `criticalTime α θ` for supercritical `0 < α` and `θ ∈ (0, 1)`. -/
@[simp] theorem criticalTime_pos {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioo 0 1) :
    0 < criticalTime α θ := by
  rw [criticalTime_def]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hα)) (Real.log_neg hθ.1 hθ.2)

/-- Exponential calibration identity `exp (-α * criticalTime α θ) = θ` for `0 < α` and `0 < θ`. -/
theorem exp_neg_mul_criticalTime {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    Real.exp (-α * criticalTime α θ) = θ := by
  rw [criticalTime_def]
  have hα0 : α ≠ 0 := hα.ne'
  have harg : -α * (-α⁻¹ * Real.log θ) = Real.log θ := by field_simp
  rw [harg, Real.exp_log hθ]

@[simp] theorem exp_neg_mul_criticalTime' {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    Real.exp (-(α * criticalTime α θ)) = θ := by
  simpa [neg_mul] using exp_neg_mul_criticalTime hα hθ

/-- Exact evaluation of `fellerMu α (criticalTime α θ) = 2 * α / (1 - θ)` for `0 < α` and
`θ ∈ (0, 1)`. -/
@[simp] theorem fellerMu_criticalTime {α θ : ℝ} (hα : 0 < α) (hθ : θ ∈ Set.Ioo 0 1) :
    fellerMu α (criticalTime α θ) = 2 * α / (1 - θ) := by
  rw [fellerMu_of_ne_zero hα.ne', criticalTime_def]
  have hα0 : α ≠ 0 := hα.ne'
  have harg : α * (-α⁻¹ * Real.log θ) = -Real.log θ := by field_simp
  rw [harg, Real.exp_neg, Real.exp_log hθ.1]
  have hθ0 : θ ≠ 0 := hθ.1.ne'
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
  field_simp

/-- Pre-critical time characterization: for `0 < α` and `0 < θ`, `t < criticalTime α θ` holds
if and only if `θ < exp (-α * t)`. -/
theorem lt_criticalTime_iff {α t θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    t < criticalTime α θ ↔ θ < Real.exp (-α * t) := by
  rw [criticalTime_def, ← Real.log_lt_iff_lt_exp hθ]
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h hα
    have hα0 : α ≠ 0 := hα.ne'
    have hrhs : α * (-α⁻¹ * Real.log θ) = -Real.log θ := by field_simp
    rw [hrhs] at hmul; linarith
  · have h1 : α * t < -Real.log θ := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα)
    have hα0 : α ≠ 0 := hα.ne'
    calc t = α⁻¹ * (α * t) := by field_simp
      _ < α⁻¹ * -Real.log θ := hmul
      _ = -α⁻¹ * Real.log θ := by ring

/-- Rescaled characteristic vector field identity in $\tau = t / t_{\rm c}$ (Appendix A,
lines 673–676, with the corrected minus sign inside the braces): for `0 < α` and `θ > 0`,
`(criticalTime α θ • charVectorField α (mutationRateMatrix θ Q) (criticalTime α θ * τ) φ) j =
-(2 * α)⁻¹ * log θ * (θ ^ τ * (φ j) ^ 2 - θ * ∑ i, Q j i * φ i)`. -/
theorem criticalTime_smul_charVectorField {d : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ) (φ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (criticalTime α θ • charVectorField α (mutationRateMatrix θ Q) (criticalTime α θ * τ) φ) j =
      -(2 * α)⁻¹ * Real.log θ * (θ ^ τ * (φ j) ^ 2 - θ * ∑ i, Q j i * φ i) := by
  simp only [PiLp.smul_apply, smul_eq_mul, charVectorField_apply, mutationRateMatrix_apply]
  have hexp : Real.exp (-α * (criticalTime α θ * τ)) = θ ^ τ := by
    rw [Real.rpow_def_of_pos hθ τ, criticalTime_def]
    congr 1; have hα0 : α ≠ 0 := hα.ne'; field_simp
  have hsum : (∑ i : Fin d, θ / 2 * Q j i * φ i) = (θ / 2) * ∑ i : Fin d, Q j i * φ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, hsum, criticalTime_def]; ring

/-- Concrete witness for the sign slip in Appendix A line 675: at `d = 2`, `α = 1`,
`θ = exp (-2) ∈ (0, 1)`, `τ = 0`, `φ = (0, 1)`, and a jump generator with `Q 0 1 = 1`,
the rescaled vector field does not equal the `+`-sign expression printed on line 675. -/
theorem criticalTime_smul_charVectorField_ne_plus :
    let θ : ℝ := Real.exp (-2)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 1
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    (criticalTime 1 θ • charVectorField 1 (mutationRateMatrix θ Q) (criticalTime 1 θ * 0) φ) 0 ≠
      -(2 * (1 : ℝ))⁻¹ * Real.log θ * (θ ^ (0 : ℝ) * (φ 0) ^ 2 + θ * ∑ i, Q 0 i * φ i) := by
  intro θ Q φ
  rw [criticalTime_smul_charVectorField zero_lt_one (Real.exp_pos _) Q 0 φ 0]
  have hlog : Real.log θ = -2 := Real.log_exp (-2)
  have hsum : ∑ i : Fin 2, Q 0 i * φ i = 1 := by simp [Q, φ, Fin.sum_univ_two]
  have hφ0 : φ 0 = 0 := rfl
  rw [hlog, hsum, hφ0]
  intro h
  linarith [Real.exp_pos (-2)]

/-- Two-phase approximate characteristic vector field (Eq. (27), lines 680–684):
pure genetic-drift Riccati field `(1 / 2) * exp (-α * s) * (ψ j) ^ 2` for `s < tc`, and pure
mutation linear field `-∑ i, γ j i * ψ i` for `tc ≤ s`. -/
noncomputable def approxCharVectorField {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (tc s : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if s < tc then WithLp.toLp 2 fun j ↦ (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ j) ^ 2
  else WithLp.toLp 2 fun j ↦ -∑ i, γ j i * ψ i

/-- Definitional expansion of `approxCharVectorField`. -/
theorem approxCharVectorField_def {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (tc s : ℝ) (ψ : EuclideanSpace ℝ (Fin d)) :
    approxCharVectorField α γ tc s ψ =
      if s < tc then WithLp.toLp 2 fun j ↦ (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ j) ^ 2
      else WithLp.toLp 2 fun j ↦ -∑ i, γ j i * ψ i := by rfl

@[simp, grind =] theorem approxCharVectorField_of_lt {d : ℕ} (α : ℝ)
    (γ : Matrix (Fin d) (Fin d) ℝ) {tc s : ℝ} (hs : s < tc) (ψ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    approxCharVectorField α γ tc s ψ j = (1 / 2 : ℝ) * Real.exp (-α * s) * (ψ j) ^ 2 := by
  simp [approxCharVectorField_def, hs]

@[simp, grind =] theorem approxCharVectorField_of_le {d : ℕ} (α : ℝ)
    (γ : Matrix (Fin d) (Fin d) ℝ) {tc s : ℝ} (hs : tc ≤ s) (ψ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    approxCharVectorField α γ tc s ψ j = -∑ i, γ j i * ψ i := by
  simp [approxCharVectorField_def, not_lt.mpr hs]

/-- Exact Phase-2 solution of the approximate characteristic ODE (Eq. (27),
lines 711–715): `s ↦ WithLp.toLp 2 (exp ((t - s) • γ) *ᵥ φ)` solves
`dψ/ds = approxCharVectorField α γ tc s (ψ s)` for all `s ≥ tc`, takes terminal value `φ` at
`s = t`, and matches `c = exp ((t - tc) • γ) *ᵥ φ` at `s = tc`. -/
theorem hasDerivAt_approxCharPhaseTwo {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ)
    (t tc : ℝ) (φ : EuclideanSpace ℝ (Fin d)) :
    let ψ : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ WithLp.toLp 2 (NormedSpace.exp ((t - s) • γ) *ᵥ φ)
    (∀ s, tc ≤ s → HasDerivAt ψ (approxCharVectorField α γ tc s (ψ s)) s) ∧
      ψ t = φ ∧
      ψ tc = WithLp.toLp 2 (NormedSpace.exp ((t - tc) • γ) *ᵥ φ) := by
  intro ψ
  refine ⟨fun s hs ↦ ?_, ?_, rfl⟩
  · have hcoord : ∀ j : Fin d, HasDerivAt (fun u ↦ ψ u j)
        (approxCharVectorField α γ tc s (ψ s) j) s := fun j ↦ by
      rw [approxCharVectorField_of_le α γ hs]
      have hentry : ∀ i : Fin d,
          HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • γ) j i * φ i)
            ((-(γ * NormedSpace.exp ((t - s) • γ))) j i * φ i) s := fun i ↦ by
        have h1 : HasDerivAt (fun w : ℝ ↦ NormedSpace.exp (w • γ) j i)
            ((γ * NormedSpace.exp ((t - s) • γ)) j i) (t - s) :=
          HasFDerivAtFilter.of_isLittleOTVS
            (((Matrix.hasDerivAt_exp_smul_left γ (t - s)).isLittleOTVS.proj j).proj i)
        have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((t - u) • γ) j i)
            ((-(γ * NormedSpace.exp ((t - s) • γ))) j i) s := by
          have hc := h1.comp s ((hasDerivAt_id' s).const_sub t)
          exact hc.congr_deriv (by simp)
        exact h2.mul_const (φ i)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hentry i
      have hfun : (fun u : ℝ ↦ ψ u j) =
          fun u : ℝ ↦ ∑ i : Fin d, NormedSpace.exp ((t - u) • γ) j i * φ i :=
        funext fun u ↦ by simp [ψ, Matrix.mulVec, dotProduct]
      rw [hfun]
      refine hsum.congr_deriv ?_
      simp only [Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib,
        Finset.sum_mul, ψ, Matrix.mulVec, dotProduct]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.2 hcoord)
  · ext j
    change (NormedSpace.exp ((t - t) • γ) *ᵥ φ) j = φ j
    simp

/-- Quantitative boundary-matching bound at `tc = criticalTime α θ` (Eq. (28),
line 708): replacing `fellerMu α (criticalTime α θ) = 2 * α / (1 - θ)` by `2 * α` incurs error at
most `(c ^ 2 / (2 * α)) * θ` for all `θ ∈ (0, 1)` and `0 ≤ c`. -/
theorem abs_boundaryMatch_fellerMu_criticalTime_le {α c θ : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (hθ : θ ∈ Set.Ioo 0 1) :
    |c / (1 + c / fellerMu α (criticalTime α θ)) - c / (1 + c / (2 * α))| ≤
      (c ^ 2 / (2 * α)) * θ := by
  rw [fellerMu_criticalTime hα hθ]
  have hθ_pos : 0 < θ := hθ.1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hd1_ge : 1 ≤ 1 + c / (2 * α / (1 - θ)) := by
    linarith [show 0 ≤ c / (2 * α / (1 - θ)) by positivity]
  have hd2_ge : 1 ≤ 1 + c / (2 * α) := by
    linarith [show 0 ≤ c / (2 * α) by positivity]
  have hd1 : 0 < 1 + c / (2 * α / (1 - θ)) := by linarith
  have hd2 : 0 < 1 + c / (2 * α) := by linarith
  have hα0 : 2 * α ≠ 0 := by positivity
  have h1θ0 : 1 - θ ≠ 0 := h1θ.ne'
  have hd10 : 1 + c / (2 * α / (1 - θ)) ≠ 0 := hd1.ne'
  have hd20 : 1 + c / (2 * α) ≠ 0 := hd2.ne'
  have hdiff : c / (1 + c / (2 * α / (1 - θ))) - c / (1 + c / (2 * α)) =
      (c ^ 2 * θ / (2 * α)) /
        ((1 + c / (2 * α / (1 - θ))) * (1 + c / (2 * α))) := by
    field_simp; ring
  have hprod_ge : 1 ≤ (1 + c / (2 * α / (1 - θ))) * (1 + c / (2 * α)) := by nlinarith
  rw [hdiff, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) hprod_ge).trans_eq (by ring)

/-- Asymptotic $\mathcal{O}(\theta)$ form of the boundary-matching approximation
(Eq. (28), line 708) for `0 < α` and `0 ≤ c`. -/
theorem isBigO_boundaryMatch_fellerMu_criticalTime {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    (fun θ ↦ c / (1 + c / fellerMu α (criticalTime α θ)) - c / (1 + c / (2 * α))) =O[𝓝[>] 0]
      id := by
  refine IsBigO.of_bound (c ^ 2 / (2 * α)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hθ.1.le]
  exact abs_boundaryMatch_fellerMu_criticalTime_le hα hc hθ

end CriticalTime

/-! ## Section 2: Quantitative Post-Critical and Integrating-Factor Flow Estimates -/

section FlowComparison

/-- Upper bound criterion for `maxCoord`: if `0 ≤ M` and every coordinate of `ψ` is at most `M`,
then `maxCoord ψ ≤ M`. -/
theorem maxCoord_le_of_forall_le {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hM : 0 ≤ M) (hψ : ∀ i, ψ i ≤ M) : maxCoord ψ ≤ M := by
  have hfold : ∀ s : Finset (Fin d), s.fold max 0 ψ ≤ M := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact hM
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact max_le (hψ a) ih
  rw [maxCoord_def]; exact hfold Finset.univ

private lemma hasDerivAt_euclid_coord {d : ℕ} {ψ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {r : ℝ} (h : HasDerivAt ψ v r) (k : Fin d) :
    HasDerivAt (fun u ↦ ψ u k) (v k) r := by
  change HasDerivAt ((EuclideanSpace.proj k) ∘ ψ) ((EuclideanSpace.proj k) v) r
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt r h

private lemma integral_const_mul_exp_neg {α C a b : ℝ} (hα : α ≠ 0) :
    ∫ r in a..b, C * Real.exp (-α * r) =
      (C / α) * (Real.exp (-α * a) - Real.exp (-α * b)) := by
  let F : ℝ → ℝ := fun r ↦ -(C / α) * Real.exp (-α * r)
  have hFd : ∀ r ∈ Set.uIcc a b, HasDerivAt F (C * Real.exp (-α * r)) r := fun r _ ↦ by
    have hd : HasDerivAt F (-(C / α) * (Real.exp (-α * r) * (-α * 1))) r :=
      (((hasDerivAt_id' r).const_mul (-α)).exp).const_mul (-(C / α))
    exact hd.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
    ((by fun_prop : Continuous fun r : ℝ ↦ C * Real.exp (-α * r)).intervalIntegrable a b)]
  dsimp only [F]; ring

/-- Uniform Phase-2 comparison bound on `[tc, T]`: for `0 < α`, a Markov generator `γ`,
`0 ≤ tc ≤ T`, and nonnegative `φ`, the exact backward characteristic value
`backwardCharCurve α γ T φ tc` lies below `exp ((T - tc) • γ) *ᵥ φ` by at most
`((maxCoord φ) ^ 2 / (2 * α)) * exp (-α * tc)` in every coordinate, uniformly for all `T ≥ tc`. -/
theorem backwardCharCurve_postCritical_bound {d : ℕ} {α : ℝ} (hα : 0 < α)
    {γ : Matrix (Fin d) (Fin d) ℝ} (hγ : γ.IsMarkovGenerator) {tc T : ℝ} (htc : 0 ≤ tc)
    (ht : tc ≤ T) {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (i : Fin d) :
    0 ≤ (NormedSpace.exp ((T - tc) • γ) *ᵥ φ) i - backwardCharCurve α γ T φ tc i ∧
      (NormedSpace.exp ((T - tc) • γ) *ᵥ φ) i - backwardCharCurve α γ T φ tc i ≤
        ((maxCoord φ) ^ 2 / (2 * α)) * Real.exp (-α * tc) := by
  have hT : 0 ≤ T := htc.trans ht
  have hspec := isBackwardCharCurve_iff.mp (backwardCharCurve_spec α hγ hT hφ)
  set ψ := backwardCharCurve α γ T φ
  set M : ℝ := maxCoord φ
  have hM : 0 ≤ M := maxCoord_nonneg φ
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hterm : ψ tc = φ := hspec.2.1
    simp only [sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, hterm, le_rfl,
      true_and]
    positivity
  · let g : ℝ → ℝ := fun r ↦ ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * ψ r k
    let g' : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * Real.exp (-α * r) *
      ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2
    have hsub_Icc : Set.Icc tc T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left htc
    have hψ_cont : ∀ k : Fin d, ContinuousOn (fun r ↦ ψ r k) (Set.Icc tc T) := fun k ↦
      ((EuclideanSpace.proj k).continuous.comp_continuousOn hspec.1).mono hsub_Icc
    have hexp_cont : ∀ k : Fin d,
        Continuous (fun r : ℝ ↦ NormedSpace.exp ((r - tc) • γ) i k) := fun k ↦
      (continuous_apply_apply i k).comp
        ((Matrix.continuous_exp_smul γ).comp (continuous_id.sub continuous_const))
    have hg_cont : ContinuousOn g (Set.Icc tc T) :=
      continuousOn_finsetSum Finset.univ fun k _ ↦
        (hexp_cont k).continuousOn.mul (hψ_cont k)
    have hg'_cont : ContinuousOn g' (Set.Icc tc T) :=
      ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum Finset.univ fun k _ ↦
        (hexp_cont k).continuousOn.mul ((hψ_cont k).pow 2))
    have hg_deriv : ∀ r ∈ Set.Ioo tc T, HasDerivAt g (g' r) r := fun r hr ↦ by
      have hr0 : r ∈ Set.Ioo 0 T := ⟨htc.trans_lt hr.1, hr.2⟩
      have hsum_d : HasDerivAt g (∑ k : Fin d,
          ((NormedSpace.exp ((r - tc) • γ) * γ) i k * ψ r k +
            NormedSpace.exp ((r - tc) • γ) i k * charVectorField α γ r (ψ r) k)) r := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have h1 : HasDerivAt (fun w : ℝ ↦ NormedSpace.exp (w • γ) i k)
            ((NormedSpace.exp ((r - tc) • γ) * γ) i k) (r - tc) :=
          HasFDerivAtFilter.of_isLittleOTVS
            (((Matrix.hasDerivAt_exp_smul γ (r - tc)).isLittleOTVS.proj i).proj k)
        have hik : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((u - tc) • γ) i k)
            ((NormedSpace.exp ((r - tc) • γ) * γ) i k) r := by
          have hc := h1.comp r ((hasDerivAt_id' r).sub_const tc)
          exact hc.congr_deriv (by ring)
        exact hik.mul (hasDerivAt_euclid_coord (hspec.2.2.2.2 r hr0) k)
      refine hsum_d.congr_deriv ?_
      simp only [g', charVectorField_apply, Matrix.mul_apply]
      have hcancel : (∑ k : Fin d,
          ((∑ m : Fin d, NormedSpace.exp ((r - tc) • γ) i m * γ m k) * ψ r k -
            NormedSpace.exp ((r - tc) • γ) i k * ∑ j : Fin d, γ k j * ψ r j)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hswap : (∑ k : Fin d,
            (∑ m : Fin d, NormedSpace.exp ((r - tc) • γ) i m * γ m k) * ψ r k) =
            ∑ m : Fin d, NormedSpace.exp ((r - tc) • γ) i m * ∑ k : Fin d, γ m k * ψ r k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hswap, sub_self]
      have hquad : (∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k *
          ((1 / 2 : ℝ) * Real.exp (-α * r) * (ψ r k) ^ 2)) =
          (1 / 2 : ℝ) * Real.exp (-α * r) *
            ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hsplit_sum : (∑ k : Fin d,
          ((∑ m : Fin d, NormedSpace.exp ((r - tc) • γ) i m * γ m k) * ψ r k +
            NormedSpace.exp ((r - tc) • γ) i k *
              ((1 / 2 : ℝ) * Real.exp (-α * r) * (ψ r k) ^ 2 - ∑ j : Fin d, γ k j * ψ r j))) =
          (∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k *
            ((1 / 2 : ℝ) * Real.exp (-α * r) * (ψ r k) ^ 2)) +
          (∑ k : Fin d,
            ((∑ m : Fin d, NormedSpace.exp ((r - tc) • γ) i m * γ m k) * ψ r k -
              NormedSpace.exp ((r - tc) • γ) i k * ∑ j : Fin d, γ k j * ψ r j)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit_sum, hcancel, add_zero, hquad]
    have hftc : ∫ r in tc..T, g' r = g T - g tc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hg_cont hg_deriv
        (hg'_cont.intervalIntegrable_of_Icc hlt.le)
    have hgT : g T = (NormedSpace.exp ((T - tc) • γ) *ᵥ φ) i := by
      simp [g, hspec.2.1, Matrix.mulVec, dotProduct]
    have hgtc : g tc = ψ tc i := by
      have h1 : g tc = ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ψ tc) i := by
        simp [g, Matrix.mulVec, dotProduct]
      simpa using h1
    have hg'_bounds : ∀ r ∈ Set.Icc tc T,
        0 ≤ g' r ∧ g' r ≤ ((1 / 2 : ℝ) * M ^ 2) * Real.exp (-α * r) := fun r hr ↦ by
      have hstoch := Matrix.isStochasticMatrix_exp_smul hγ (sub_nonneg.mpr hr.1)
      have hbox := mem_nonnegBox.mp (hspec.2.2.1 r (hsub_Icc hr))
      have hnn : 0 ≤ ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hstoch.nonneg i k) (sq_nonneg _)
      have hle : (∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2) ≤ M ^ 2 := by
        calc (∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2)
          _ ≤ ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * M ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [(hbox k).1, hM]) (hbox k).2) (hstoch.nonneg i k)
          _ = (∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k) * M ^ 2 :=
              (Finset.sum_mul _ _ _).symm
          _ = M ^ 2 := by rw [hstoch.row_sum i, one_mul]
      refine ⟨mul_nonneg (by positivity) hnn, ?_⟩
      calc (1 / 2 : ℝ) * Real.exp (-α * r) *
              ∑ k : Fin d, NormedSpace.exp ((r - tc) • γ) i k * (ψ r k) ^ 2
        _ ≤ (1 / 2 : ℝ) * Real.exp (-α * r) * M ^ 2 :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = ((1 / 2 : ℝ) * M ^ 2) * Real.exp (-α * r) := by ring
    rw [← hgT, ← hgtc, ← hftc]
    refine ⟨intervalIntegral.integral_nonneg hlt.le fun r hr ↦ (hg'_bounds r hr).1, ?_⟩
    have hint_le : ∫ r in tc..T, g' r ≤
        ∫ r in tc..T, ((1 / 2 : ℝ) * M ^ 2) * Real.exp (-α * r) :=
      intervalIntegral.integral_mono_on hlt.le
        (hg'_cont.intervalIntegrable_of_Icc hlt.le)
        ((by fun_prop : Continuous fun r : ℝ ↦
          ((1 / 2 : ℝ) * M ^ 2) * Real.exp (-α * r)).intervalIntegrable tc T)
        fun r hr ↦ (hg'_bounds r hr).2
    refine hint_le.trans ?_
    rw [integral_const_mul_exp_neg hα.ne',
      show (1 / 2 : ℝ) * M ^ 2 / α = M ^ 2 / (2 * α) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-α * T)]) (by positivity)

/-- Exact Duhamel / integrating-factor representation comparing `backwardCharCurve α γ T c₁`
(`γ = mutationRateMatrix θ Q`) against the unperturbed curve `backwardCharCurve α 0 T c₀` on
`[0, T]`: for every `i : Fin d`, there exists a continuous weight `W : ℝ → ℝ` with `W 0 = 1`
and `0 < W u / W r ≤ 1` for `0 ≤ r ≤ u ≤ T` (and `exp (-max (maxCoord c₁) (maxCoord c₀) / α) ≤ W u`
when `0 < α`) such that for all `r ∈ [0, T]`, `ψ₁ r i - ψ₀ r i = (W T / W r) * (c₁ i - c₀ i) +
(θ / 2) * ∫ u in r..T, (W u / W r) * ∑ j, Q i j * ψ₁ u j`. -/
theorem backwardCharCurve_integratingFactor_rep {d : ℕ} (α : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T)
    {c₁ c₀ : EuclideanSpace ℝ (Fin d)} (hc₁ : ∀ j, 0 ≤ c₁ j) (hc₀ : ∀ j, 0 ≤ c₀ j)
    (i : Fin d) :
    ∃ W : ℝ → ℝ, Continuous W ∧ W 0 = 1 ∧
      (∀ r u, 0 ≤ r → r ≤ u → u ≤ T → 0 < W u / W r ∧ W u / W r ≤ 1) ∧
      (0 < α → ∀ u ∈ Set.Icc 0 T,
        Real.exp (-max (maxCoord c₁) (maxCoord c₀) / α) ≤ W u) ∧
      ∀ r ∈ Set.Icc 0 T,
        backwardCharCurve α (mutationRateMatrix θ Q) T c₁ r i -
          backwardCharCurve α 0 T c₀ r i =
          (W T / W r) * (c₁ i - c₀ i) +
            (θ / 2) * ∫ u in r..T, (W u / W r) *
              ∑ j : Fin d, Q i j * backwardCharCurve α (mutationRateMatrix θ Q) T c₁ u j := by
  have hγ : (mutationRateMatrix θ Q).IsMarkovGenerator := isMarkovGenerator_mutationRateMatrix hθ hQ
  have hspec₁ := isBackwardCharCurve_iff.mp (backwardCharCurve_spec α hγ hT hc₁)
  have hspec₀ :=
    isBackwardCharCurve_iff.mp (backwardCharCurve_spec α Matrix.isMarkovGenerator_zero hT hc₀)
  set ψ₁ := backwardCharCurve α (mutationRateMatrix θ Q) T c₁
  set ψ₀ := backwardCharCurve α 0 T c₀
  let clampT : ℝ → ℝ := fun r ↦ min (max r 0) T
  have hclamp_mem : ∀ r : ℝ, clampT r ∈ Set.Icc 0 T := fun r ↦
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hclamp_eq : ∀ r ∈ Set.Icc 0 T, clampT r = r := fun r hr ↦ by
    simp [clampT, max_eq_left hr.1, min_eq_left hr.2]
  have hclamp_cont : Continuous clampT := (continuous_id.max continuous_const).min continuous_const
  let A : ℝ → ℝ := fun r ↦
    (1 / 2 : ℝ) * Real.exp (-α * clampT r) * (ψ₁ (clampT r) i + ψ₀ (clampT r) i)
  have hA_cont : Continuous A := by
    have h1 : Continuous (fun r : ℝ ↦ ψ₁ (clampT r) i) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hspec₁.1).comp_continuous
        hclamp_cont hclamp_mem
    have h0 : Continuous (fun r : ℝ ↦ ψ₀ (clampT r) i) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hspec₀.1).comp_continuous
        hclamp_cont hclamp_mem
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul hclamp_cont))).mul (h1.add h0)
  have hA_nonneg : ∀ r : ℝ, 0 ≤ A r := fun r ↦ by
    have hb1 := mem_nonnegBox.mp (hspec₁.2.2.1 (clampT r) (hclamp_mem r)) i
    have hb0 := mem_nonnegBox.mp (hspec₀.2.2.1 (clampT r) (hclamp_mem r)) i
    exact mul_nonneg (by positivity) (add_nonneg hb1.1 hb0.1)
  let F : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, A u
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (A r) r := fun r ↦
    (hA_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  let W : ℝ → ℝ := fun r ↦ Real.exp (-F r)
  have hW_deriv : ∀ r : ℝ, HasDerivAt W (-W r * A r) r := fun r ↦ by
    have hd : HasDerivAt W (Real.exp (-F r) * -A r) r := (hF_deriv r).neg.exp
    exact hd.congr_deriv (by dsimp only [W]; ring)
  have hW_cont : Continuous W := Differentiable.continuous fun r ↦ (hW_deriv r).differentiableAt
  have hW0 : W 0 = 1 := by simp [W, F]
  have hW_ratio : ∀ r u, 0 ≤ r → r ≤ u → u ≤ T → 0 < W u / W r ∧ W u / W r ≤ 1 := by
    intro r u _ hru _
    have hdiv : W u / W r = Real.exp (-(F u - F r)) := by
      simp only [W, ← Real.exp_sub]; congr 1; ring
    have hadj : F r + ∫ v in r..u, A v = F u :=
      intervalIntegral.integral_add_adjacent_intervals (hA_cont.intervalIntegrable 0 r)
        (hA_cont.intervalIntegrable r u)
    have hdiff_nn : 0 ≤ F u - F r := by
      rw [show F u - F r = ∫ v in r..u, A v by linarith]
      exact intervalIntegral.integral_nonneg hru fun v _ ↦ hA_nonneg v
    rw [hdiv]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hdiff_nn)⟩
  have hW_lower : 0 < α → ∀ u ∈ Set.Icc 0 T,
      Real.exp (-max (maxCoord c₁) (maxCoord c₀) / α) ≤ W u := by
    intro hα u hu
    set M : ℝ := max (maxCoord c₁) (maxCoord c₀)
    have hFu_le : F u ≤ M / α := by
      have hA_le : ∀ v ∈ Set.Icc 0 u, A v ≤ M * Real.exp (-α * v) := fun v hv ↦ by
        have hvT : v ∈ Set.Icc 0 T := ⟨hv.1, hv.2.trans hu.2⟩
        have hb1 : ψ₁ v i ≤ M :=
          (mem_nonnegBox.mp (hspec₁.2.2.1 v hvT) i).2.trans
            (le_max_left (maxCoord c₁) (maxCoord c₀))
        have hb0 : ψ₀ v i ≤ M :=
          (mem_nonnegBox.mp (hspec₀.2.2.1 v hvT) i).2.trans
            (le_max_right (maxCoord c₁) (maxCoord c₀))
        have hAv : A v = (1 / 2 : ℝ) * Real.exp (-α * v) * (ψ₁ v i + ψ₀ v i) := by
          dsimp only [A]; rw [hclamp_eq v hvT]
        rw [hAv]
        calc (1 / 2 : ℝ) * Real.exp (-α * v) * (ψ₁ v i + ψ₀ v i)
          _ ≤ (1 / 2 : ℝ) * Real.exp (-α * v) * (2 * M) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = M * Real.exp (-α * v) := by ring
      have hint_le : F u ≤ ∫ v in (0 : ℝ)..u, M * Real.exp (-α * v) :=
        intervalIntegral.integral_mono_on hu.1 (hA_cont.intervalIntegrable 0 u)
          ((by fun_prop : Continuous fun v : ℝ ↦ M * Real.exp (-α * v)).intervalIntegrable 0 u)
          hA_le
      have hM_nn : 0 ≤ M := (maxCoord_nonneg c₁).trans (le_max_left _ _)
      refine hint_le.trans ?_
      rw [integral_const_mul_exp_neg hα.ne', mul_zero, Real.exp_zero]
      exact mul_le_of_le_one_right (div_nonneg hM_nn hα.le) (by linarith [Real.exp_pos (-α * u)])
    rw [neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg hFu_le)
  refine ⟨W, hW_cont, hW0, hW_ratio, hW_lower, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hWr0 : W r ≠ 0 := (Real.exp_pos _).ne'
    simp [ψ₁, ψ₀, hspec₁.2.1, hspec₀.2.1, div_self hWr0]
  · let G : ℝ → ℝ := fun u ↦ W u * (ψ₁ u i - ψ₀ u i)
    let G' : ℝ → ℝ := fun u ↦ -(θ / 2) * W u * ∑ j : Fin d, Q i j * ψ₁ u j
    have hsub : Set.Icc r T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left hr.1
    have hψ₁_cont : ∀ j : Fin d, ContinuousOn (fun u ↦ ψ₁ u j) (Set.Icc r T) := fun j ↦
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hspec₁.1).mono hsub
    have hψ₀_cont : ContinuousOn (fun u ↦ ψ₀ u i) (Set.Icc r T) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hspec₀.1).mono hsub
    have hG_cont : ContinuousOn G (Set.Icc r T) :=
      hW_cont.continuousOn.mul ((hψ₁_cont i).sub hψ₀_cont)
    have hG'_cont : ContinuousOn G' (Set.Icc r T) :=
      (continuousOn_const.mul hW_cont.continuousOn).mul
        (continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.mul (hψ₁_cont j))
    have hG_deriv : ∀ u ∈ Set.Ioo r T, HasDerivAt G (G' u) u := fun u hu ↦ by
      have hu0 : u ∈ Set.Ioo 0 T := ⟨hr.1.trans_lt hu.1, hu.2⟩
      have hd1 := hasDerivAt_euclid_coord (hspec₁.2.2.2.2 u hu0) i
      have hd0 := hasDerivAt_euclid_coord (hspec₀.2.2.2.2 u hu0) i
      have hprod : HasDerivAt G
          (-W u * A u * (ψ₁ u i - ψ₀ u i) +
            W u * (charVectorField α (mutationRateMatrix θ Q) u (ψ₁ u) i -
              charVectorField α 0 u (ψ₀ u) i)) u :=
        (hW_deriv u).mul (hd1.sub hd0)
      refine hprod.congr_deriv ?_
      have hAu : A u = (1 / 2 : ℝ) * Real.exp (-α * u) * (ψ₁ u i + ψ₀ u i) := by
        dsimp only [A]; rw [hclamp_eq u (Ioo_subset_Icc_self hu0)]
      simp only [G', charVectorField_apply, mutationRateMatrix_apply, Matrix.zero_apply,
        zero_mul, Finset.sum_const_zero, sub_zero, hAu]
      have hsum : (∑ j : Fin d, θ / 2 * Q i j * ψ₁ u j) =
          (θ / 2) * ∑ j : Fin d, Q i j * ψ₁ u j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    have hftc : ∫ u in r..T, G' u = G T - G r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hG_cont hG_deriv
        (hG'_cont.intervalIntegrable_of_Icc hlt.le)
    have hGT : G T = W T * (c₁ i - c₀ i) := by simp [G, ψ₁, ψ₀, hspec₁.2.1, hspec₀.2.1]
    have hWr : W r ≠ 0 := (Real.exp_pos _).ne'
    have hint_pull : ∫ u in r..T, G' u =
        -(θ / 2) * W r * ∫ u in r..T, (W u / W r) * ∑ j : Fin d, Q i j * ψ₁ u j := by
      have hfun : G' = fun u ↦ (-(θ / 2) * W r) *
          ((W u / W r) * ∑ j : Fin d, Q i j * ψ₁ u j) := funext fun u ↦ by
        dsimp only [G']; field_simp
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hGT, hint_pull] at hftc
    dsimp only [G] at hftc
    have hlin : W r * (ψ₁ r i - ψ₀ r i) =
        W r * ((W T / W r) * (c₁ i - c₀ i) +
          (θ / 2) * ∫ u in r..T, (W u / W r) * ∑ j : Fin d, Q i j * ψ₁ u j) := by
      have hw1 : W r * (W T / W r) = W T := mul_div_cancel₀ _ hWr
      linarith [show W r * ((W T / W r) * (c₁ i - c₀ i)) = W T * (c₁ i - c₀ i) by
        rw [← mul_assoc, hw1]]
    exact mul_left_cancel₀ hWr hlin

/-- Quantitative integrating-factor perturbation bound on `[0, T]`: for `0 ≤ θ`, a Markov
generator `Q`, `0 ≤ T`, nonnegative terminal vectors `c₁, c₀`, and `r ∈ [0, T]`,
`|ψ₁ r i - ψ₀ r i| ≤ |c₁ i - c₀ i| + (θ / 2) * (T - r) * (∑ j, |Q i j|) * maxCoord c₁`. -/
theorem backwardCharCurve_integratingFactor_bound {d : ℕ} (α : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {T : ℝ} (hT : 0 ≤ T)
    {c₁ c₀ : EuclideanSpace ℝ (Fin d)} (hc₁ : ∀ j, 0 ≤ c₁ j) (hc₀ : ∀ j, 0 ≤ c₀ j)
    {r : ℝ} (hr : r ∈ Set.Icc 0 T) (i : Fin d) :
    |backwardCharCurve α (mutationRateMatrix θ Q) T c₁ r i -
        backwardCharCurve α 0 T c₀ r i| ≤
      |c₁ i - c₀ i| + (θ / 2) * (T - r) * (∑ j, |Q i j|) * maxCoord c₁ := by
  obtain ⟨W, _, _, hW_ratio, _, hrep⟩ :=
    backwardCharCurve_integratingFactor_rep α hθ hQ hT hc₁ hc₀ i
  have hγ : (mutationRateMatrix θ Q).IsMarkovGenerator := isMarkovGenerator_mutationRateMatrix hθ hQ
  rw [hrep r hr]
  have hrT := hW_ratio r T hr.1 hr.2 le_rfl
  have hterm1 : |(W T / W r) * (c₁ i - c₀ i)| ≤ |c₁ i - c₀ i| := by
    rw [abs_mul, abs_of_pos hrT.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hrT.2
  have hint_bound : |∫ u in r..T, (W u / W r) *
      ∑ j : Fin d, Q i j * backwardCharCurve α (mutationRateMatrix θ Q) T c₁ u j| ≤
      ((∑ j : Fin d, |Q i j|) * maxCoord c₁) * (T - r) := by
    have hpt : ∀ u ∈ Set.uIoc r T, ‖(W u / W r) *
        ∑ j : Fin d, Q i j * backwardCharCurve α (mutationRateMatrix θ Q) T c₁ u j‖ ≤
        (∑ j : Fin d, |Q i j|) * maxCoord c₁ := fun u hu ↦ by
      rw [Set.uIoc_of_le hr.2] at hu
      have hu_Icc : u ∈ Set.Icc 0 T := ⟨hr.1.trans hu.1.le, hu.2⟩
      have hWu := hW_ratio r u hr.1 hu.1.le hu.2
      have hbox := mem_nonnegBox.mp (backwardCharCurve_mem_box α hγ hT hc₁ hu_Icc)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hWu.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hWu.2).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hbox j).1]
      exact mul_le_mul_of_nonneg_left (hbox j).2 (abs_nonneg _)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hnorm
  have hterm2 : |(θ / 2) * ∫ u in r..T, (W u / W r) *
      ∑ j : Fin d, Q i j * backwardCharCurve α (mutationRateMatrix θ Q) T c₁ u j| ≤
      (θ / 2) * (T - r) * (∑ j, |Q i j|) * maxCoord c₁ := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hθ zero_le_two)]
    exact (mul_le_mul_of_nonneg_left hint_bound (div_nonneg hθ zero_le_two)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Combined two-phase initial-value error bound for `T ≥ criticalTime α θ` and
`θ ∈ (0, exp (-1))`: the exact initial value `backwardCharInit α (mutationRateMatrix θ Q) T φ i`
differs from the two-phase approximation `c_approx i / (1 + c_approx i / (2 * α))` (where
`c_approx = exp ((T - tc) • γ) *ᵥ φ`) by at most
`((maxCoord φ) ^ 2 / α + ((∑ j, |Q i j|) * maxCoord φ) / (2 * α)) * (θ * |log θ|)`. -/
theorem backwardCharInit_postCritical_approx_bound {d : ℕ} {α : ℝ} (hα : 0 < α)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) {θ T : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.exp (-1))) (hT_ge : criticalTime α θ ≤ T)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ i, 0 ≤ φ i) (i : Fin d) :
    let γ := mutationRateMatrix θ Q
    let tc := criticalTime α θ
    let c_approx := (NormedSpace.exp ((T - tc) • γ) *ᵥ φ) i
    |backwardCharInit α γ T φ i - c_approx / (1 + c_approx / (2 * α))| ≤
      ((maxCoord φ) ^ 2 / α + ((∑ j, |Q i j|) * maxCoord φ) / (2 * α)) *
        (θ * |Real.log θ|) := by
  intro γ tc c_approx_i
  set M : ℝ := maxCoord φ
  have hθ_nn : 0 ≤ θ := hθ.1.le
  have hθ_Ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hθ.1, hθ.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have hlog_lt : Real.log θ < -1 := by
    have h := Real.log_lt_log hθ.1 hθ.2
    rwa [Real.log_exp] at h
  have habs_log : |Real.log θ| = -Real.log θ := abs_of_neg (by linarith)
  have hθ_le_θlog : θ ≤ θ * |Real.log θ| := le_mul_of_one_le_right hθ_nn (by linarith)
  have hγ : γ.IsMarkovGenerator := isMarkovGenerator_mutationRateMatrix hθ_nn hQ
  have htc_pos : 0 < tc := criticalTime_pos hα hθ_Ioo1
  have hT_nn : 0 ≤ T := htc_pos.le.trans hT_ge
  set c_exact : EuclideanSpace ℝ (Fin d) := backwardCharCurve α γ T φ tc
  set c_approx : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (NormedSpace.exp ((T - tc) • γ) *ᵥ φ)
  have hc_exact_box : ∀ k, 0 ≤ c_exact k ∧ c_exact k ≤ M :=
    mem_nonnegBox.mp (backwardCharCurve_mem_box α hγ hT_nn hφ ⟨htc_pos.le, hT_ge⟩)
  have hstoch : IsStochasticMatrix (NormedSpace.exp ((T - tc) • γ)) :=
    Matrix.isStochasticMatrix_exp_smul hγ (sub_nonneg.mpr hT_ge)
  have hc_approx_nn : ∀ k : Fin d, 0 ≤ c_approx k := fun k ↦ by
    change 0 ≤ ∑ j : Fin d, NormedSpace.exp ((T - tc) • γ) k j * φ j
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hstoch.nonneg k j) (hφ j)
  have hc_approx_le : ∀ k : Fin d, c_approx k ≤ M := fun k ↦ by
    calc (NormedSpace.exp ((T - tc) • γ) *ᵥ φ) k
      _ = ∑ j : Fin d, NormedSpace.exp ((T - tc) • γ) k j * φ j := rfl
      _ ≤ ∑ j : Fin d, NormedSpace.exp ((T - tc) • γ) k j * M :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (coord_le_maxCoord φ j) (hstoch.nonneg k j)
      _ = (∑ j : Fin d, NormedSpace.exp ((T - tc) • γ) k j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hstoch.row_sum k, one_mul]
  have hmax_ce : maxCoord c_exact ≤ M :=
    maxCoord_le_of_forall_le (maxCoord_nonneg φ) fun k ↦ (hc_exact_box k).2
  have hcocycle : backwardCharInit α γ T φ = backwardCharInit α γ tc c_exact := by
    rw [backwardCharInit_def, backwardCharInit_def]
    exact backwardCharCurve_cocycle α hγ htc_pos.le hT_ge hφ ⟨le_rfl, htc_pos.le⟩
  rw [hcocycle]
  have hstep2 := backwardCharCurve_postCritical_bound hα hγ htc_pos.le hT_ge hφ i
  rw [exp_neg_mul_criticalTime hα hθ.1] at hstep2
  have hc_diff : |c_exact i - c_approx i| ≤ (M ^ 2 / (2 * α)) * θ := by
    rw [abs_sub_comm, abs_of_nonneg hstep2.1]; exact hstep2.2
  have hstep3 := backwardCharCurve_integratingFactor_bound α hθ_nn hQ htc_pos.le
    (fun j ↦ (hc_exact_box j).1) hc_approx_nn ⟨le_rfl, htc_pos.le⟩ i
  simp only [sub_zero, ← backwardCharInit_def] at hstep3
  rw [(backwardCharCurve_zero_gamma α htc_pos hc_approx_nn).2 i] at hstep3
  have hbm := abs_boundaryMatch_fellerMu_criticalTime_le hα (hc_approx_nn i) hθ_Ioo1
  have hbm' : |c_approx i / (1 + c_approx i / fellerMu α tc) -
      c_approx i / (1 + c_approx i / (2 * α))| ≤ (M ^ 2 / (2 * α)) * θ := by
    refine hbm.trans ?_
    have hsq : (c_approx i) ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [hc_approx_nn i, maxCoord_nonneg φ]) (hc_approx_le i)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity)) hθ_nn
  have htc_eq : tc = α⁻¹ * |Real.log θ| := by
    rw [habs_log]; simp only [tc, criticalTime_def]; ring
  have hmid_le : (θ / 2) * tc * (∑ j, |Q i j|) * maxCoord c_exact ≤
      (((∑ j, |Q i j|) * M) / (2 * α)) * (θ * |Real.log θ|) := by
    have hsum_nn : 0 ≤ ∑ j : Fin d, |Q i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc (θ / 2) * tc * (∑ j, |Q i j|) * maxCoord c_exact
      _ ≤ (θ / 2) * tc * (∑ j, |Q i j|) * M :=
          mul_le_mul_of_nonneg_left hmax_ce
            (mul_nonneg (mul_nonneg (div_nonneg hθ_nn zero_le_two) htc_pos.le) hsum_nn)
      _ = (((∑ j, |Q i j|) * M) / (2 * α)) * (θ * |Real.log θ|) := by rw [htc_eq]; ring
  have htri : |backwardCharInit α γ tc c_exact i - c_approx i / (1 + c_approx i / (2 * α))| ≤
      |backwardCharInit α γ tc c_exact i - c_approx i / (1 + c_approx i / fellerMu α tc)| +
        |c_approx i / (1 + c_approx i / fellerMu α tc) -
          c_approx i / (1 + c_approx i / (2 * α))| := abs_sub_le _ _ _
  have hM_term : 2 * ((M ^ 2 / (2 * α)) * θ) ≤ (M ^ 2 / α) * (θ * |Real.log θ|) := by
    have h1 : 2 * ((M ^ 2 / (2 * α)) * θ) = (M ^ 2 / α) * θ := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hθ_le_θlog (by positivity)
  change |backwardCharInit α γ tc c_exact i - c_approx i / (1 + c_approx i / (2 * α))| ≤ _
  linarith [htri, hstep3, hc_diff, hmid_le, hbm', hM_term]

private lemma abs_exp_neg_sub_exp_neg_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have haux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexp1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    have hsub_nn : 0 ≤ 1 - Real.exp (-(b - a)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hsub_le : 1 - Real.exp (-(b - a)) ≤ b - a := by
      linarith [Real.add_one_le_exp (-(b - a))]
    rw [h1]
    exact (mul_le_mul hexp1 hsub_le hsub_nn zero_le_one).trans_eq (one_mul _)
  rcases le_total u v with huv | hvu
  · have hpos : 0 ≤ Real.exp (-u) - Real.exp (-v) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonneg hpos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact haux hu huv
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact haux hv hvu

/-- Nonnegative Laplace-exponent upper Lipschitz bound: for `0 ≤ x₀ i`, `0 ≤ a i`, and `0 ≤ b i`,
`|exp (-∑ i, x₀ i * a i) - exp (-∑ i, x₀ i * b i)| ≤ ∑ i, x₀ i * |a i - b i|`. -/
theorem abs_exp_neg_sum_sub_le {d : ℕ} {x₀ a b : Fin d → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |Real.exp (-∑ i, x₀ i * a i) - Real.exp (-∑ i, x₀ i * b i)| ≤
      ∑ i, x₀ i * |a i - b i| := by
  have hu : 0 ≤ ∑ i, x₀ i * a i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx₀ i) (ha i)
  have hv : 0 ≤ ∑ i, x₀ i * b i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx₀ i) (hb i)
  refine (abs_exp_neg_sub_exp_neg_le hu hv).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hx₀ i)]

/-- Bounded Laplace-exponent lower Lipschitz bound: for `u ≤ B` and `v ≤ B`,
`exp (-B) * |u - v| ≤ |exp (-u) - exp (-v)|`. -/
theorem abs_exp_neg_sub_exp_neg_ge {u v B : ℝ} (hu : u ≤ B) (hv : v ≤ B) :
    Real.exp (-B) * |u - v| ≤ |Real.exp (-u) - Real.exp (-v)| := by
  have haux : ∀ {a b : ℝ}, a ≤ b → b ≤ B →
      Real.exp (-B) * (b - a) ≤ Real.exp (-a) - Real.exp (-b) := by
    intro a b hab hbB
    have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-b) * (Real.exp (b - a) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hexpB : Real.exp (-B) ≤ Real.exp (-b) := Real.exp_le_exp.mpr (by linarith)
    have hba : b - a ≤ Real.exp (b - a) - 1 := by linarith [Real.add_one_le_exp (b - a)]
    rw [h1]
    exact mul_le_mul hexpB hba (sub_nonneg.mpr hab) (Real.exp_pos _).le
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    exact haux huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu), abs_sub_comm (Real.exp (-u)),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    exact haux hvu hu

/-- Unperturbed (`γ = 0`) two-allele trajectory separation on `[1, criticalTime 1 θ]` for terminal
data `φ = (2, 1)` and `θ ∈ (0, exp (-2))`: `4 / 3 ≤ ψ₀ r 0` and `ψ₀ r 1 ≤ 1`. -/
theorem symmTwoAllele_zero_gamma_gap {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.exp (-2))) :
    let tc : ℝ := criticalTime 1 θ
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    ∀ r ∈ Set.Icc 1 tc,
      4 / 3 ≤ backwardCharCurve 1 0 tc φ r 0 ∧ backwardCharCurve 1 0 tc φ r 1 ≤ 1 := by
  intro tc φ r hr
  have hφ : ∀ i : Fin 2, 0 ≤ φ i := fun i ↦ by fin_cases i <;> norm_num [φ]
  have hθ_Ioo1 : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hθ.1, hθ.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have htc_pos : 0 < tc := criticalTime_pos zero_lt_one hθ_Ioo1
  have htc_eq : tc = -Real.log θ := by simp [tc, criticalTime_def]
  have hr_pos : 0 < r := by linarith [hr.1]
  have hinv_diff : (fellerMu 1 tc)⁻¹ - (fellerMu 1 r)⁻¹ = (Real.exp (-r) - θ) / 2 := by
    rw [fellerMu_criticalTime zero_lt_one hθ_Ioo1, fellerMu_inv 1 hr_pos,
      fellerBeta_of_ne_zero one_ne_zero r]
    have hexp : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; norm_num
    have h1 : Real.exp (-1 * r) * ((Real.exp (1 * r) - 1) / (2 * 1)) =
        (1 - Real.exp (-r)) / 2 := by
      calc Real.exp (-1 * r) * ((Real.exp (1 * r) - 1) / (2 * 1))
        _ = (Real.exp (-r) * Real.exp r - Real.exp (-r)) / 2 := by
            rw [neg_one_mul, one_mul]; ring
        _ = (1 - Real.exp (-r)) / 2 := by rw [hexp]
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ_Ioo1.2.ne'
    rw [h1]; field_simp; ring
  have hexp_ge_θ : θ ≤ Real.exp (-r) := by
    have h : Real.log θ ≤ -r := by linarith [hr.2, htc_eq]
    simpa [Real.exp_log hθ.1] using Real.exp_le_exp.mpr h
  have hexp_le_half : Real.exp (-r) ≤ 1 / 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he1
    exact (Real.exp_le_exp.mpr (by linarith [hr.1])).trans hinv
  have hz0 := (backwardCharCurve_zero_gamma 1 htc_pos hφ).1 r ⟨hr_pos, hr.2⟩ 0
  have hz1 := (backwardCharCurve_zero_gamma 1 htc_pos hφ).1 r ⟨hr_pos, hr.2⟩ 1
  have hφ0 : φ 0 = 2 := rfl; have hφ1 : φ 1 = 1 := rfl
  rw [hz0, hφ0, hinv_diff]
  refine ⟨?_, ?_⟩
  · have hden_pos : 0 < 1 + 2 * ((Real.exp (-r) - θ) / 2) := by linarith
    have hden_le : 1 + 2 * ((Real.exp (-r) - θ) / 2) ≤ 3 / 2 := by linarith [hθ.1]
    calc (4 / 3 : ℝ) = (2 : ℝ) / (3 / 2 : ℝ) := by norm_num
      _ ≤ 2 / (1 + 2 * ((Real.exp (-r) - θ) / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  · rw [hz1, hφ1, hinv_diff]
    exact div_le_self zero_le_one (by linarith)

end FlowComparison

end Papers.arxiv_2610_05804

