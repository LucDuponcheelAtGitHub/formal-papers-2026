module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, "A Mathematical Study of
   an SIS Epidemic Model: Global Asymptotic Stability Analysis and Construction of Nonstandard
   Numerical Schemes", arXiv:2609.29567v1, https://arxiv.org/abs/2609.29567v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29567.Model

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second-Order Dynamically Consistent NSFD Schemes and Numerical Parameter Witnesses

This module formalizes Section 3.2 and the analytical parameter and equilibrium witnesses of
Section 4 of Manh Tuan Hoang, *A Mathematical Study of an SIS Epidemic Model: Global Asymptotic
Stability Analysis and Construction of Nonstandard Numerical Schemes* (`arXiv:2609.29567v1`),
constructing a family of second-order accurate, positivity-preserving nonstandard finite
difference (NSFD) schemes for the SIS epidemic model with saturating contact rate.

## Main declarations

* `Papers.arxiv_2609_29567.IsNSFD2Step`, `Papers.arxiv_2609_29567.nsfd2Step`,
  `Papers.arxiv_2609_29567.nsfd2Iter`, `Papers.arxiv_2609_29567.isNSFD2Step_iff_eq_nsfd2Step`:
  implicit and explicit forms of the second-order NSFD discretization.
* `Papers.arxiv_2609_29567.nsfd2Step_nonneg`, `Papers.arxiv_2609_29567.nsfd2Iter_nonneg`,
  `Papers.arxiv_2609_29567.nsfd2Step_eq_self_iff_sisField_eq_zero`: Theorem 3.2 establishing
  positivity preservation in $\mathbb{R}_+^2$ for $\tau_1, \tau_2 \ge 0$ and exact equilibrium
  preservation.
* `Papers.arxiv_2609_29567.nsfd2D1`, `Papers.arxiv_2609_29567.nsfd2D2`,
  `Papers.arxiv_2609_29567.nsfd2_localTruncationError_isBigO`: Theorem 3.3 proving
  $\mathcal{O}(\Delta t^3)$ one-step local truncation error along $C^3$ trajectories when
  $\partial_{\Delta t}^2 \Phi_i(0, S, I) = D_i(S, I)$.
* `Papers.arxiv_2609_29567.expDenom2`, `Papers.arxiv_2609_29567.expDenom2_pos`,
  `Papers.arxiv_2609_29567.contDiff_expDenom2`, `Papers.arxiv_2609_29567.deriv_expDenom2_zero`,
  `Papers.arxiv_2609_29567.deriv_deriv_expDenom2_zero`: Remark 3.4 smooth exponential
  denominator realization.
* `Papers.arxiv_2609_29567.example1Params`, `Papers.arxiv_2609_29567.example2Params`,
  `Papers.arxiv_2609_29567.example3Set1Params`, `Papers.arxiv_2609_29567.example3Set2Params`,
  `Papers.arxiv_2609_29567.one_lt_basicReproNumber_example2`,
  `Papers.arxiv_2609_29567.basicReproNumber_example3Set1_lt_one`,
  `Papers.arxiv_2609_29567.one_lt_basicReproNumber_example3Set2`: Section 4 parameter sets and
  rigorous basic reproduction number threshold witnesses.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567v1`):
  - Section 3.2 (Eqs. (3.8)–(3.16), lines 519–667): `IsNSFD2Step`,
    `nsfd2Step`, `nsfd2Iter`, Theorem 3.2, Theorem 3.3, and Remark 3.4.
  - Section 4 (Examples 4.1–4.3, lines 673–984): `example1Params`, `example2Params`,
    `example3Set1Params`, `example3Set2Params`, and $\mathcal{R}_0$ threshold proofs.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology Asymptotics

namespace Papers.arxiv_2609_29567

/-! ### 1. Implicit and Explicit Second-Order NSFD Discretization -/

/-- Implicit one-step relation of the second-order NSFD scheme:
`(S_{k+1} - S_k) / Φ₁ = Λ - β S_{k+1} I_k / h(S_k + I_k) - μ S_{k+1} + γ I_k + τ₁ (S_k - S_{k+1})`
and `(I_{k+1} - I_k) / Φ₂ = β S_k I_k / h(S_k + I_k) - (μ + δ + γ) I_{k+1} + τ₂ (I_k - I_{k+1})`. -/
@[expose]
noncomputable def IsNSFD2Step (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x xNext : ℝ × ℝ) : Prop :=
  (xNext.1 - x.1) / Φ₁ =
    p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
      p.μ * xNext.1 + p.γ * x.2 + τ₁ * x.1 - τ₁ * xNext.1 ∧
  (xNext.2 - x.2) / Φ₂ =
    p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) -
      (p.μ + p.δ + p.γ) * xNext.2 + τ₂ * x.2 - τ₂ * xNext.2

theorem isNSFD2Step_def (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x xNext : ℝ × ℝ) :
    IsNSFD2Step p τ₁ τ₂ Φ₁ Φ₂ x xNext =
      ((xNext.1 - x.1) / Φ₁ =
          p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
            p.μ * xNext.1 + p.γ * x.2 + τ₁ * x.1 - τ₁ * xNext.1 ∧
        (xNext.2 - x.2) / Φ₂ =
          p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) -
            (p.μ + p.δ + p.γ) * xNext.2 + τ₂ * x.2 - τ₂ * xNext.2) :=
  rfl

@[simp] theorem isNSFD2Step_iff (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x xNext : ℝ × ℝ) :
    IsNSFD2Step p τ₁ τ₂ Φ₁ Φ₂ x xNext ↔
      (xNext.1 - x.1) / Φ₁ =
        p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
          p.μ * xNext.1 + p.γ * x.2 + τ₁ * x.1 - τ₁ * xNext.1 ∧
      (xNext.2 - x.2) / Φ₂ =
        p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) -
          (p.μ + p.δ + p.γ) * xNext.2 + τ₂ * x.2 - τ₂ * xNext.2 :=
  Iff.rfl

/-- Explicit one-step update map `(S_k, I_k) ↦ (S_{k+1}, I_{k+1})` of the second-order NSFD
scheme. -/
@[expose] noncomputable def nsfd2Step (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (((1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2) /
     (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁),
   ((1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2))) /
     (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂))

theorem nsfd2Step_def (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) :
    nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ = fun x ↦
      (((1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2) /
         (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁),
       ((1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2))) /
         (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂)) :=
  rfl

@[simp] theorem nsfd2Step_fst (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x : ℝ × ℝ) :
    (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 =
      ((1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2) /
        (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁) :=
  rfl

@[simp] theorem nsfd2Step_snd (p : SISParams) (τ₁ τ₂ Φ₁ Φ₂ : ℝ) (x : ℝ × ℝ) :
    (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2 =
      ((1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2))) /
        (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂) :=
  rfl

/-- Discrete trajectory `k ↦ (S_k, I_k)` generated by iterating `nsfd2Step` with state-dependent
denominator functions `Φ₁, Φ₂ : ℝ → ℝ → ℝ` from initial state `x₀`. -/
@[expose] noncomputable def nsfd2Iter (p : SISParams) (τ₁ τ₂ : ℝ) (Φ₁ Φ₂ : ℝ → ℝ → ℝ)
    (x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 =>
    let xk := nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ k
    nsfd2Step p τ₁ τ₂ (Φ₁ xk.1 xk.2) (Φ₂ xk.1 xk.2) xk

@[simp] theorem nsfd2Iter_zero (p : SISParams) (τ₁ τ₂ : ℝ) (Φ₁ Φ₂ : ℝ → ℝ → ℝ)
    (x₀ : ℝ × ℝ) :
    nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ 0 = x₀ :=
  rfl

@[simp] theorem nsfd2Iter_succ (p : SISParams) (τ₁ τ₂ : ℝ) (Φ₁ Φ₂ : ℝ → ℝ → ℝ)
    (x₀ : ℝ × ℝ) (k : ℕ) :
    nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ (k + 1) =
      let xk := nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ k
      nsfd2Step p τ₁ τ₂ (Φ₁ xk.1 xk.2) (Φ₂ xk.1 xk.2) xk :=
  rfl

private theorem nsfd2_denomS_pos {p : SISParams} {τ₁ Φ₁ : ℝ} {x : ℝ × ℝ}
    (hτ₁ : 0 ≤ τ₁) (hΦ₁ : 0 < Φ₁) (hx : x ∈ nonnegQuadrant) :
    0 < 1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁ := by
  have hβ : 0 < p.β := p.β_pos
  have hμ : 0 < p.μ := p.μ_pos
  have hden : 0 < satDenom p.b (x.1 + x.2) :=
    satDenom_pos p.b_pos (by linarith [hx.1, hx.2])
  have hI : 0 ≤ x.2 := hx.2
  positivity

private theorem nsfd2_denomI_pos {p : SISParams} {τ₂ Φ₂ : ℝ}
    (hτ₂ : 0 ≤ τ₂) (hΦ₂ : 0 < Φ₂) :
    0 < 1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂ := by
  have hμ : 0 < p.μ := p.μ_pos
  have hγ : 0 ≤ p.γ := p.γ_nonneg
  have hδ : 0 < p.δ := p.δ_pos
  positivity

/-- Equivalence between the implicit second-order NSFD relation and the
explicit update for `Φ₁, Φ₂ > 0`, `τ₁, τ₂ ≥ 0`, and `x ∈ ℝ₊²`. -/
theorem isNSFD2Step_iff_eq_nsfd2Step {p : SISParams} {τ₁ τ₂ Φ₁ Φ₂ : ℝ} {x xNext : ℝ × ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hx : x ∈ nonnegQuadrant) :
    IsNSFD2Step p τ₁ τ₂ Φ₁ Φ₂ x xNext ↔ xNext = nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x := by
  have hdS : 1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁ ≠ 0 :=
    (nsfd2_denomS_pos hτ₁ hΦ₁ hx).ne'
  have hdI : 1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂ ≠ 0 :=
    (nsfd2_denomI_pos hτ₂ hΦ₂).ne'
  rw [isNSFD2Step_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hΦ₁.ne'] at h1
    rw [div_eq_iff hΦ₂.ne'] at h2
    refine Prod.ext ?_ ?_
    · rw [nsfd2Step_fst, eq_div_iff hdS]
      have hmul : xNext.1 * (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) +
          Φ₁ * p.μ + Φ₁ * τ₁) - ((1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2) =
          (xNext.1 - x.1) - Φ₁ *
            (p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
              p.μ * xNext.1 + p.γ * x.2 + τ₁ * x.1 - τ₁ * xNext.1) := by ring
      linarith
    · rw [nsfd2Step_snd, eq_div_iff hdI]
      have hmul : xNext.2 * (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂) -
          ((1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2))) =
          (xNext.2 - x.2) - Φ₂ *
            (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) -
              (p.μ + p.δ + p.γ) * xNext.2 + τ₂ * x.2 - τ₂ * xNext.2) := by ring
      linarith
  · intro heq; subst heq
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hΦ₁.ne']
      have hS1 : (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 *
          (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁) =
          (1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2 := by
        rw [nsfd2Step_fst, div_mul_cancel₀ _ hdS]
      have hmul : (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 *
          (1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁) -
          ((1 + Φ₁ * τ₁) * x.1 + Φ₁ * p.Λ + Φ₁ * p.γ * x.2) =
          ((nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 - x.1) - Φ₁ *
            (p.Λ - p.β * (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 * x.2 / satDenom p.b (x.1 + x.2) -
              p.μ * (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1 + p.γ * x.2 +
              τ₁ * x.1 - τ₁ * (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).1) := by ring
      linarith
    · rw [div_eq_iff hΦ₂.ne']
      have hI1 : (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2 * (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂) =
          (1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2)) := by
        rw [nsfd2Step_snd, div_mul_cancel₀ _ hdI]
      have hmul : (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2 * (1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂) -
          ((1 + Φ₂ * τ₂) * x.2 + Φ₂ * (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2))) =
          ((nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2 - x.2) - Φ₂ *
            (p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2) -
              (p.μ + p.δ + p.γ) * (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2 +
              τ₂ * x.2 - τ₂ * (nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x).2) := by ring
      linarith

/-! ### 2. Positivity Preservation (Theorem 3.2) and Equilibrium Preservation -/

/-- One-step positivity preservation: if `0 ≤ τ₁`, `0 ≤ τ₂`, `0 < Φ₁`,
`0 < Φ₂`, and `x ∈ nonnegQuadrant`, then `nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x ∈ nonnegQuadrant`. -/
theorem nsfd2Step_nonneg {p : SISParams} {τ₁ τ₂ Φ₁ Φ₂ : ℝ} {x : ℝ × ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂)
    (hx : x ∈ nonnegQuadrant) :
    nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x ∈ nonnegQuadrant := by
  have hden : 0 < satDenom p.b (x.1 + x.2) :=
    satDenom_pos p.b_pos (by linarith [hx.1, hx.2])
  have hdS : 0 < 1 + Φ₁ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + Φ₁ * p.μ + Φ₁ * τ₁ :=
    nsfd2_denomS_pos hτ₁ hΦ₁ hx
  have hdI : 0 < 1 + Φ₂ * (p.μ + p.γ + p.δ) + Φ₂ * τ₂ := nsfd2_denomI_pos hτ₂ hΦ₂
  have hS0 : 0 ≤ x.1 := hx.1; have hI0 : 0 ≤ x.2 := hx.2
  have hΛ : 0 < p.Λ := p.Λ_pos; have hγ : 0 ≤ p.γ := p.γ_nonneg; have hβ : 0 < p.β := p.β_pos
  refine ⟨?_, ?_⟩
  · rw [nsfd2Step_fst]; positivity
  · rw [nsfd2Step_snd]; positivity

/-- **Theorem 3.2**: for arbitrary `x₀ ∈ nonnegQuadrant`, if `0 ≤ τ₁`,
`0 ≤ τ₂`, and `Φ₁, Φ₂` remain strictly positive on `nonnegQuadrant`, then
`nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ k ∈ nonnegQuadrant` for all `k : ℕ`. -/
theorem nsfd2Iter_nonneg {p : SISParams} {τ₁ τ₂ : ℝ} {Φ₁ Φ₂ : ℝ → ℝ → ℝ} {x₀ : ℝ × ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hΦ₁ : ∀ x ∈ nonnegQuadrant, 0 < Φ₁ x.1 x.2)
    (hΦ₂ : ∀ x ∈ nonnegQuadrant, 0 < Φ₂ x.1 x.2)
    (hx₀ : x₀ ∈ nonnegQuadrant) (k : ℕ) :
    nsfd2Iter p τ₁ τ₂ Φ₁ Φ₂ x₀ k ∈ nonnegQuadrant := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    exact nsfd2Step_nonneg hτ₁ hτ₂ (hΦ₁ _ ih) (hΦ₂ _ ih) ih

/-- Equilibrium preservation for the second-order NSFD scheme (Section 3.2, line 556): for
`Φ₁, Φ₂ > 0`, `τ₁, τ₂ ≥ 0`, and `x ∈ nonnegQuadrant`, `nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x = x` if and
only if `sisField p x = 0`. -/
theorem nsfd2Step_eq_self_iff_sisField_eq_zero {p : SISParams} {τ₁ τ₂ Φ₁ Φ₂ : ℝ} {x : ℝ × ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (hx : x ∈ nonnegQuadrant) :
    nsfd2Step p τ₁ τ₂ Φ₁ Φ₂ x = x ↔ sisField p x = 0 := by
  rw [eq_comm, ← isNSFD2Step_iff_eq_nsfd2Step hΦ₁ hΦ₂ hτ₁ hτ₂ hx, isNSFD2Step_iff, Prod.ext_iff]
  simp only [sub_self, zero_div, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [sisField_fst]; linarith
    · rw [sisField_snd]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [sisField_fst] at h1; linarith
    · rw [sisField_snd] at h2; linarith

/-! ### 3. Second-Order Local Truncation Error (`O(h^3)`, Theorem 3.3) and Remark 3.4 -/

/-- Auxiliary target second derivative `D₁(S, I)` for the first denominator function in
Eq. (3.12). -/
noncomputable def nsfd2D1 (p : SISParams) (τ₁ S I : ℝ) : ℝ :=
  let dFS := deriv (fun s ↦ (sisField p (s, I)).1) S
  let dFI := deriv (fun i ↦ (sisField p (S, i)).1) I
  2 * (p.β * I / satDenom p.b (S + I) + p.μ + τ₁) +
    dFS + dFI * ((sisField p (S, I)).2 / (sisField p (S, I)).1)

/-- Auxiliary target second derivative `D₂(S, I)` for the second denominator function in
Eq. (3.12). -/
noncomputable def nsfd2D2 (p : SISParams) (τ₂ S I : ℝ) : ℝ :=
  let dGS := deriv (fun s ↦ (sisField p (s, I)).2) S
  let dGI := deriv (fun i ↦ (sisField p (S, i)).2) I
  2 * (p.δ + p.γ + p.μ + τ₂) +
    dGS * ((sisField p (S, I)).1 / (sisField p (S, I)).2) + dGI

private theorem hasFDerivAt_sisField_incidence {p : SISParams} {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ nonnegQuadrant) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun x : ℝ × ℝ ↦ p.β * x.1 * x.2 / satDenom p.b (x.1 + x.2)) L x₀ := by
  have hb := p.b_pos
  have hN0 : 0 ≤ x₀.1 + x₀.2 := by linarith [hx₀.1, hx₀.2]
  have hrad : 0 < 1 + 2 * p.b * (x₀.1 + x₀.2) := by nlinarith
  have hsum : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x₀ :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  have hden_inv1 : HasFDerivAt (fun N : ℝ ↦ (satDenom p.b N)⁻¹) _ (x₀.1 + x₀.2) :=
    ((hasDerivAt_satDenom hb hrad).inv (satDenom_ne_zero hb hN0)).hasFDerivAt
  have hden_inv : HasFDerivAt (fun x : ℝ × ℝ ↦ (satDenom p.b (x.1 + x.2))⁻¹) _ x₀ :=
    HasFDerivAt.comp (g := fun N : ℝ ↦ (satDenom p.b N)⁻¹) x₀ hden_inv1 hsum
  have hnum : HasFDerivAt (fun x : ℝ × ℝ ↦ p.β * x.1 * x.2)
      ((p.β * x₀.1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        x₀.2 • (p.β • ContinuousLinearMap.fst ℝ ℝ ℝ)) x₀ :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x₀)).const_mul p.β).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x₀))
  simpa only [div_eq_mul_inv] using ⟨_, hnum.mul hden_inv⟩

private theorem hasFDerivAt_sisField_fst {p : SISParams} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ nonnegQuadrant) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun x : ℝ × ℝ ↦ (sisField p x).1) L x₀ := by
  obtain ⟨L, hL⟩ := hasFDerivAt_sisField_incidence hx₀
  refine ⟨_, ((hasFDerivAt_const p.Λ x₀).sub hL).sub (hasFDerivAt_fst.const_mul p.μ) |>.add
    (hasFDerivAt_snd.const_mul p.γ)⟩

private theorem hasFDerivAt_sisField_snd {p : SISParams} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ nonnegQuadrant) :
    ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun x : ℝ × ℝ ↦ (sisField p x).2) L x₀ := by
  obtain ⟨L, hL⟩ := hasFDerivAt_sisField_incidence hx₀
  exact ⟨_, hL.sub (hasFDerivAt_snd.const_mul (p.μ + p.δ + p.γ))⟩

private theorem second_deriv_ode_comp {p : SISParams} {f : ℝ × ℝ → ℝ} {S I : ℝ → ℝ} {t_k : ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f L (S t_k, I t_k))
    (hS_diff : DifferentiableAt ℝ S t_k) (hI_diff : DifferentiableAt ℝ I t_k)
    (hS_ode : deriv S t_k = (sisField p (S t_k, I t_k)).1)
    (hI_ode : deriv I t_k = (sisField p (S t_k, I t_k)).2) :
    HasDerivAt (fun t ↦ f (S t, I t))
      (deriv (fun s ↦ f (s, I t_k)) (S t_k) * (sisField p (S t_k, I t_k)).1 +
        deriv (fun i ↦ f (S t_k, i)) (I t_k) * (sisField p (S t_k, I t_k)).2) t_k := by
  have hdS : deriv (fun s ↦ f (s, I t_k)) (S t_k) = L (1, 0) := by
    have h1 : HasDerivAt (fun s ↦ f (s, I t_k)) (L (1, 0)) (S t_k) :=
      hf.comp_hasDerivAt (S t_k)
        ((hasDerivAt_id (S t_k)).prodMk (hasDerivAt_const (S t_k) (I t_k)))
    exact h1.deriv
  have hdI : deriv (fun i ↦ f (S t_k, i)) (I t_k) = L (0, 1) := by
    have h1 : HasDerivAt (fun i ↦ f (S t_k, i)) (L (0, 1)) (I t_k) :=
      hf.comp_hasDerivAt (I t_k)
        ((hasDerivAt_const (I t_k) (S t_k)).prodMk (hasDerivAt_id (I t_k)))
    exact h1.deriv
  have hcomp : HasDerivAt (fun t ↦ f (S t, I t)) (L (deriv S t_k, deriv I t_k)) t_k :=
    hf.comp_hasDerivAt t_k (hS_diff.hasDerivAt.prodMk hI_diff.hasDerivAt)
  have hlin : L ((sisField p (S t_k, I t_k)).1, (sisField p (S t_k, I t_k)).2) =
      L (1, 0) * (sisField p (S t_k, I t_k)).1 + L (0, 1) * (sisField p (S t_k, I t_k)).2 := by
    have hde : ((sisField p (S t_k, I t_k)).1, (sisField p (S t_k, I t_k)).2) =
        (sisField p (S t_k, I t_k)).1 • (1, (0 : ℝ)) +
          (sisField p (S t_k, I t_k)).2 • ((0 : ℝ), 1) := by ext <;> simp
    rw [hde, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hdS, hdI, ← hlin, ← hS_ode, ← hI_ode]
  exact hcomp

private theorem sub_isBigO_cube_of_deriv_eq {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0)
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0)
    (h2 : deriv (deriv f) 0 = deriv (deriv g) 0) :
    (fun h ↦ f h - g h) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  have hexp : ∀ u : ℝ → ℝ, ContDiffAt ℝ 3 u 0 →
      (fun h ↦ u h - (u 0 + h * deriv u 0 + (h ^ 2 / 2) * deriv (deriv u) 0)) =O[𝓝 0]
        (fun h ↦ h ^ 3) := by
    intro u hu
    obtain ⟨s, hs_nhds, hs_cd⟩ := hu.contDiffOn le_rfl (by simp)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
    have hball_cd : ContDiffOn ℝ 3 u (Metric.ball 0 r) := hs_cd.mono hr_sub
    have htay := (taylor_isLittleO (convex_ball 0 r) (Metric.mem_ball_self hr_pos) hball_cd).isBigO
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr_pos)] at htay
    have heval : ∀ h : ℝ, taylorWithinEval u 3 (Metric.ball 0 r) 0 h =
        u 0 + h * deriv u 0 + (h ^ 2 / 2) * deriv (deriv u) 0 +
          (h ^ 3 / 6) * iteratedDeriv 3 u 0 := by
      intro h
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have hid0 : iteratedDerivWithin 0 u (Metric.ball 0 r) 0 = u 0 := by
        simp [iteratedDerivWithin_zero]
      have hid1 : iteratedDerivWithin 1 u (Metric.ball 0 r) 0 = deriv u 0 := by
        rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos),
          iteratedDeriv_one]
      have hid2 : iteratedDerivWithin 2 u (Metric.ball 0 r) 0 = deriv (deriv u) 0 := by
        rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos),
          iteratedDeriv_succ, iteratedDeriv_one]
      have hid3 : iteratedDerivWithin 3 u (Metric.ball 0 r) 0 = iteratedDeriv 3 u 0 :=
        iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, hid0,
        sub_zero, Nat.factorial_one, pow_one, hid1, smul_eq_mul, Nat.factorial_two,
        Nat.cast_ofNat, hid2, hid3]
      norm_num; ring
    have hcub : (fun h ↦ (h ^ 3 / 6) * iteratedDeriv 3 u 0) =O[𝓝 0] (fun h ↦ (h - 0) ^ 3) := by
      have hc : (fun _ : ℝ ↦ iteratedDeriv 3 u 0 / 6) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
        isBigO_const_of_ne one_ne_zero |>.mpr isBoundedUnder_const
      simpa [sub_zero, div_mul_eq_mul_div, mul_comm, mul_div_assoc] using
        hc.mul (isBigO_refl (fun h ↦ h ^ 3) _)
    refine (htay.add hcub).congr' ?_ (Eventually.of_forall fun _ ↦ by ring)
    filter_upwards with h; rw [heval]; ring
  have hsub := (hexp f hf).sub (hexp g hg)
  refine hsub.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with h; rw [h0, h1, h2]; ring

private theorem rational_step_derivs {Φ : ℝ → ℝ} (hΦ_c3 : ContDiff ℝ 3 Φ)
    (hΦ0 : Φ 0 = 0) (hΦ1 : deriv Φ 0 = 1) (S₀ A B F₀ D : ℝ) (hΦ2 : deriv (deriv Φ) 0 = D)
    (hAB : A - B * S₀ = F₀) :
    ContDiffAt ℝ 3 (fun h ↦ (S₀ + A * Φ h) / (1 + B * Φ h)) 0 ∧
      (S₀ + A * Φ 0) / (1 + B * Φ 0) = S₀ ∧
      deriv (fun h ↦ (S₀ + A * Φ h) / (1 + B * Φ h)) 0 = F₀ ∧
      deriv (deriv (fun h ↦ (S₀ + A * Φ h) / (1 + B * Φ h))) 0 = F₀ * (D - 2 * B) := by
  let ψ : ℝ → ℝ := fun h ↦ (S₀ + A * Φ h) / (1 + B * Φ h)
  have hden_c3 : ContDiff ℝ 3 (fun h ↦ 1 + B * Φ h) :=
    contDiff_const.add (contDiff_const.mul hΦ_c3)
  have hnum_c3 : ContDiff ℝ 3 (fun h ↦ S₀ + A * Φ h) :=
    contDiff_const.add (contDiff_const.mul hΦ_c3)
  have hden0 : 1 + B * Φ 0 ≠ 0 := by simp [hΦ0]
  have hψ_c3 : ContDiffAt ℝ 3 ψ 0 := hnum_c3.contDiffAt.div hden_c3.contDiffAt hden0
  have hψ0 : ψ 0 = S₀ := by simp [ψ, hΦ0]
  have hΦ_d1 : ∀ h : ℝ, HasDerivAt Φ (deriv Φ h) h := fun h ↦
    ((hΦ_c3.differentiable (by norm_num)).differentiableAt).hasDerivAt
  have hΦ'_c2 : ContDiff ℝ 2 (deriv Φ) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hΦ_c3).2.2
  have hΦ_d2 : ∀ h : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) h) h := fun h ↦
    ((hΦ'_c2.differentiable (by norm_num)).differentiableAt).hasDerivAt
  have hev_ne : ∀ᶠ h in 𝓝 0, 1 + B * Φ h ≠ 0 :=
    (hden_c3.continuous.continuousAt.tendsto).eventually_ne hden0
  have hψ_der : ∀ᶠ h in 𝓝 0, deriv ψ h = F₀ * deriv Φ h / (1 + B * Φ h) ^ 2 := by
    filter_upwards [hev_ne] with h hne
    have hnum_d : HasDerivAt (fun s ↦ S₀ + A * Φ s) (A * deriv Φ h) h := by
      simpa using ((hΦ_d1 h).const_mul A).const_add S₀
    have hden_d : HasDerivAt (fun s ↦ 1 + B * Φ s) (B * deriv Φ h) h := by
      simpa using ((hΦ_d1 h).const_mul B).const_add (1 : ℝ)
    have hd := (hnum_d.div hden_d hne).deriv
    change deriv ((fun s ↦ S₀ + A * Φ s) / fun s ↦ 1 + B * Φ s) h = _
    rw [hd]
    have hnum_eq : A * deriv Φ h * (1 + B * Φ h) - (S₀ + A * Φ h) * (B * deriv Φ h) =
        F₀ * deriv Φ h := by linear_combination deriv Φ h * hAB
    rw [hnum_eq]
  have hψ1 : deriv ψ 0 = F₀ := by rw [hψ_der.self_of_nhds, hΦ0, hΦ1]; norm_num
  have hψ2 : deriv (deriv ψ) 0 = F₀ * (D - 2 * B) := by
    rw [Filter.EventuallyEq.deriv_eq hψ_der]
    have hnum2 : HasDerivAt (fun h ↦ F₀ * deriv Φ h) (F₀ * deriv (deriv Φ) 0) 0 :=
      (hΦ_d2 0).const_mul F₀
    have hb : HasDerivAt (fun h ↦ 1 + B * Φ h) (B * deriv Φ 0) 0 := by
      simpa using ((hΦ_d1 0).const_mul B).const_add (1 : ℝ)
    have hden2 : HasDerivAt (fun h ↦ (1 + B * Φ h) ^ 2)
        (2 * (1 + B * Φ 0) ^ 1 * (B * deriv Φ 0)) 0 := hb.pow 2
    have hd2 := (hnum2.div hden2 (by simp [hΦ0])).deriv
    change deriv ((fun h ↦ F₀ * deriv Φ h) / fun h ↦ (1 + B * Φ h) ^ 2) 0 = _
    rw [hd2, hΦ0, hΦ1, hΦ2]; norm_num; ring
  exact ⟨hψ_c3, hψ0, hψ1, hψ2⟩

/-- **Theorem 3.3** (Eq. (3.12)): along any $C^3$ solution
`(S(t), I(t))` of `sisField p` near `t_k` with `x_k = (S(t_k), I(t_k)) ∈ nonnegQuadrant` and
`(sisField p x_k).1 ≠ 0`, `(sisField p x_k).2 ≠ 0`, if the denominator functions satisfy
`Φ_i(0, S_k, I_k) = 0`, `∂_h Φ_i(0, S_k, I_k) = 1`, and `∂_h^2 Φ_i(0, S_k, I_k) = D_i(S_k, I_k)`,
then the one-step local truncation error is `O(h^3)` as `h → 0`. -/
theorem nsfd2_localTruncationError_isBigO {p : SISParams} {τ₁ τ₂ : ℝ}
    {Φ₁ Φ₂ : ℝ → ℝ → ℝ → ℝ} {S I : ℝ → ℝ} {t_k : ℝ}
    (hS_c3 : ContDiff ℝ 3 S) (hI_c3 : ContDiff ℝ 3 I)
    (hS_ode : ∀ᶠ t in 𝓝 t_k, deriv S t = (sisField p (S t, I t)).1)
    (hI_ode : ∀ᶠ t in 𝓝 t_k, deriv I t = (sisField p (S t, I t)).2)
    (hx_nonneg : (S t_k, I t_k) ∈ nonnegQuadrant)
    (hF_ne : (sisField p (S t_k, I t_k)).1 ≠ 0)
    (hG_ne : (sisField p (S t_k, I t_k)).2 ≠ 0)
    (hΦ₁_c3 : ContDiff ℝ 3 (fun h ↦ Φ₁ h (S t_k) (I t_k)))
    (hΦ₂_c3 : ContDiff ℝ 3 (fun h ↦ Φ₂ h (S t_k) (I t_k)))
    (hΦ₁_0 : Φ₁ 0 (S t_k) (I t_k) = 0)
    (hΦ₂_0 : Φ₂ 0 (S t_k) (I t_k) = 0)
    (hΦ₁_d1 : deriv (fun h ↦ Φ₁ h (S t_k) (I t_k)) 0 = 1)
    (hΦ₂_d1 : deriv (fun h ↦ Φ₂ h (S t_k) (I t_k)) 0 = 1)
    (hΦ₁_d2 : deriv (deriv (fun h ↦ Φ₁ h (S t_k) (I t_k))) 0 = nsfd2D1 p τ₁ (S t_k) (I t_k))
    (hΦ₂_d2 : deriv (deriv (fun h ↦ Φ₂ h (S t_k) (I t_k))) 0 = nsfd2D2 p τ₂ (S t_k) (I t_k)) :
    (fun h ↦ nsfd2Step p τ₁ τ₂ (Φ₁ h (S t_k) (I t_k)) (Φ₂ h (S t_k) (I t_k))
      (S t_k, I t_k) - (S (t_k + h), I (t_k + h))) =O[𝓝 0] (fun h ↦ h ^ 3) := by
  let S_k := S t_k
  let I_k := I t_k
  let F_k := (sisField p (S_k, I_k)).1
  let G_k := (sisField p (S_k, I_k)).2
  let gS : ℝ → ℝ := fun h ↦ S (t_k + h)
  let gI : ℝ → ℝ := fun h ↦ I (t_k + h)
  have hgS_c3 : ContDiff ℝ 3 gS := hS_c3.comp (contDiff_const.add contDiff_id)
  have hgI_c3 : ContDiff ℝ 3 gI := hI_c3.comp (contDiff_const.add contDiff_id)
  have hS_diff : ∀ t, DifferentiableAt ℝ S t := fun t ↦
    (hS_c3.differentiable (by norm_num)).differentiableAt
  have hI_diff : ∀ t, DifferentiableAt ℝ I t := fun t ↦
    (hI_c3.differentiable (by norm_num)).differentiableAt
  have hgS_d1 : deriv gS 0 = F_k := by
    have hd : HasDerivAt (S ∘ fun x : ℝ ↦ t_k + x) (deriv S (t_k + 0) * 1) 0 :=
      (hS_diff (t_k + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add t_k)
    simpa [gS, Function.comp_def, hS_ode.self_of_nhds, S_k, I_k, F_k] using hd.deriv
  have hgI_d1 : deriv gI 0 = G_k := by
    have hd : HasDerivAt (I ∘ fun x : ℝ ↦ t_k + x) (deriv I (t_k + 0) * 1) 0 :=
      (hI_diff (t_k + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add t_k)
    simpa [gI, Function.comp_def, hI_ode.self_of_nhds, S_k, I_k, G_k] using hd.deriv
  obtain ⟨L₁, hL₁⟩ := hasFDerivAt_sisField_fst hx_nonneg
  obtain ⟨L₂, hL₂⟩ := hasFDerivAt_sisField_snd hx_nonneg
  have hS_d2 : deriv (deriv S) t_k =
      deriv (fun s ↦ (sisField p (s, I_k)).1) S_k * F_k +
        deriv (fun i ↦ (sisField p (S_k, i)).1) I_k * G_k := by
    rw [Filter.EventuallyEq.deriv_eq hS_ode]
    exact (second_deriv_ode_comp hL₁ (hS_diff t_k) (hI_diff t_k)
      hS_ode.self_of_nhds hI_ode.self_of_nhds).deriv
  have hI_d2 : deriv (deriv I) t_k =
      deriv (fun s ↦ (sisField p (s, I_k)).2) S_k * F_k +
        deriv (fun i ↦ (sisField p (S_k, i)).2) I_k * G_k := by
    rw [Filter.EventuallyEq.deriv_eq hI_ode]
    exact (second_deriv_ode_comp hL₂ (hS_diff t_k) (hI_diff t_k)
      hS_ode.self_of_nhds hI_ode.self_of_nhds).deriv
  have hgS_d2 : deriv (deriv gS) 0 = deriv (deriv S) t_k := by
    have hev : deriv gS =ᶠ[𝓝 0] fun h ↦ deriv S (t_k + h) := by
      filter_upwards with h
      have hd : HasDerivAt (S ∘ fun x : ℝ ↦ t_k + x) (deriv S (t_k + h) * 1) h :=
        (hS_diff (t_k + h)).hasDerivAt.comp h ((hasDerivAt_id h).const_add t_k)
      simpa [gS, Function.comp_def] using hd.deriv
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hS'_c2 : ContDiff ℝ 2 (deriv S) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hS_c3).2.2
    have hS'_diff : ∀ t, DifferentiableAt ℝ (deriv S) t := fun t ↦
      (hS'_c2.differentiable (by norm_num)).differentiableAt
    have hd2 : HasDerivAt (deriv S ∘ fun x : ℝ ↦ t_k + x) (deriv (deriv S) (t_k + 0) * 1) 0 :=
      (hS'_diff (t_k + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add t_k)
    simpa [Function.comp_def] using hd2.deriv
  have hgI_d2 : deriv (deriv gI) 0 = deriv (deriv I) t_k := by
    have hev : deriv gI =ᶠ[𝓝 0] fun h ↦ deriv I (t_k + h) := by
      filter_upwards with h
      have hd : HasDerivAt (I ∘ fun x : ℝ ↦ t_k + x) (deriv I (t_k + h) * 1) h :=
        (hI_diff (t_k + h)).hasDerivAt.comp h ((hasDerivAt_id h).const_add t_k)
      simpa [gI, Function.comp_def] using hd.deriv
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hI'_c2 : ContDiff ℝ 2 (deriv I) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hI_c3).2.2
    have hI'_diff : ∀ t, DifferentiableAt ℝ (deriv I) t := fun t ↦
      (hI'_c2.differentiable (by norm_num)).differentiableAt
    have hd2 : HasDerivAt (deriv I ∘ fun x : ℝ ↦ t_k + x) (deriv (deriv I) (t_k + 0) * 1) 0 :=
      (hI'_diff (t_k + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add t_k)
    simpa [Function.comp_def] using hd2.deriv
  let A₁ := τ₁ * S_k + p.Λ + p.γ * I_k
  let B₁ := p.β * I_k / satDenom p.b (S_k + I_k) + p.μ + τ₁
  have hAB₁ : A₁ - B₁ * S_k = F_k := by dsimp [A₁, B₁, F_k, sisField_fst]; ring
  obtain ⟨hFD_c3, hFD0, hFD1, hFD2⟩ :=
    rational_step_derivs hΦ₁_c3 hΦ₁_0 hΦ₁_d1 S_k A₁ B₁ F_k (nsfd2D1 p τ₁ S_k I_k) hΦ₁_d2 hAB₁
  have hFD_pt : ∀ h : ℝ, (nsfd2Step p τ₁ τ₂ (Φ₁ h S_k I_k) (Φ₂ h S_k I_k) (S_k, I_k)).1 =
      (S_k + A₁ * Φ₁ h S_k I_k) / (1 + B₁ * Φ₁ h S_k I_k) := fun h ↦ by
    simp only [nsfd2Step_fst, A₁, B₁]; ring
  have hFD_d2_match :
      deriv (deriv (fun h ↦ (S_k + A₁ * Φ₁ h S_k I_k) / (1 + B₁ * Φ₁ h S_k I_k))) 0 =
        deriv (deriv gS) 0 := by
    rw [hFD2, hgS_d2, hS_d2]
    dsimp [nsfd2D1, B₁]
    have hdiv : F_k * ((sisField p (S_k, I_k)).2 / (sisField p (S_k, I_k)).1) = G_k :=
      mul_div_cancel₀ G_k hF_ne
    calc F_k * (2 * (p.β * I_k / satDenom p.b (S_k + I_k) + p.μ + τ₁) +
          deriv (fun s ↦ (sisField p (s, I_k)).1) S_k +
          deriv (fun i ↦ (sisField p (S_k, i)).1) I_k *
            ((sisField p (S_k, I_k)).2 / (sisField p (S_k, I_k)).1) -
          2 * (p.β * I_k / satDenom p.b (S_k + I_k) + p.μ + τ₁))
        = deriv (fun s ↦ (sisField p (s, I_k)).1) S_k * F_k +
            deriv (fun i ↦ (sisField p (S_k, i)).1) I_k *
              (F_k * ((sisField p (S_k, I_k)).2 / (sisField p (S_k, I_k)).1)) := by ring
      _ = deriv (fun s ↦ (sisField p (s, I_k)).1) S_k * F_k +
            deriv (fun i ↦ (sisField p (S_k, i)).1) I_k * G_k := by rw [hdiv]
  have hS_err : (fun h ↦ (nsfd2Step p τ₁ τ₂ (Φ₁ h S_k I_k) (Φ₂ h S_k I_k) (S_k, I_k)).1 -
      S (t_k + h)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    simp_rw [hFD_pt]
    exact sub_isBigO_cube_of_deriv_eq hFD_c3 hgS_c3.contDiffAt
      (by simpa [gS, S_k] using hFD0) (by rw [hFD1, hgS_d1]) hFD_d2_match
  let A₂ := τ₂ * I_k + p.β * S_k * I_k / satDenom p.b (S_k + I_k)
  let B₂ := p.μ + p.γ + p.δ + τ₂
  have hAB₂ : A₂ - B₂ * I_k = G_k := by dsimp [A₂, B₂, G_k, sisField_snd]; ring
  obtain ⟨hGD_c3, hGD0, hGD1, hGD2⟩ :=
    rational_step_derivs hΦ₂_c3 hΦ₂_0 hΦ₂_d1 I_k A₂ B₂ G_k (nsfd2D2 p τ₂ S_k I_k) hΦ₂_d2 hAB₂
  have hGD_pt : ∀ h : ℝ, (nsfd2Step p τ₁ τ₂ (Φ₁ h S_k I_k) (Φ₂ h S_k I_k) (S_k, I_k)).2 =
      (I_k + A₂ * Φ₂ h S_k I_k) / (1 + B₂ * Φ₂ h S_k I_k) := fun h ↦ by
    simp only [nsfd2Step_snd, A₂, B₂]; ring
  have hGD_d2_match :
      deriv (deriv (fun h ↦ (I_k + A₂ * Φ₂ h S_k I_k) / (1 + B₂ * Φ₂ h S_k I_k))) 0 =
        deriv (deriv gI) 0 := by
    rw [hGD2, hgI_d2, hI_d2]
    dsimp [nsfd2D2, B₂]
    have hdiv : G_k * ((sisField p (S_k, I_k)).1 / (sisField p (S_k, I_k)).2) = F_k :=
      mul_div_cancel₀ F_k hG_ne
    calc G_k * (2 * (p.δ + p.γ + p.μ + τ₂) +
          deriv (fun s ↦ (sisField p (s, I_k)).2) S_k *
            ((sisField p (S_k, I_k)).1 / (sisField p (S_k, I_k)).2) +
          deriv (fun i ↦ (sisField p (S_k, i)).2) I_k -
          2 * (p.μ + p.γ + p.δ + τ₂))
        = deriv (fun s ↦ (sisField p (s, I_k)).2) S_k *
            (G_k * ((sisField p (S_k, I_k)).1 / (sisField p (S_k, I_k)).2)) +
            deriv (fun i ↦ (sisField p (S_k, i)).2) I_k * G_k := by ring
      _ = deriv (fun s ↦ (sisField p (s, I_k)).2) S_k * F_k +
            deriv (fun i ↦ (sisField p (S_k, i)).2) I_k * G_k := by rw [hdiv]
  have hI_err : (fun h ↦ (nsfd2Step p τ₁ τ₂ (Φ₁ h S_k I_k) (Φ₂ h S_k I_k) (S_k, I_k)).2 -
      I (t_k + h)) =O[𝓝 0] (fun h ↦ h ^ 3) := by
    simp_rw [hGD_pt]
    exact sub_isBigO_cube_of_deriv_eq hGD_c3 hgI_c3.contDiffAt
      (by simpa [gI, I_k] using hGD0) (by rw [hGD1, hgI_d1]) hGD_d2_match
  rw [isBigO_iff] at hS_err hI_err ⊢
  obtain ⟨C₁, hC₁⟩ := hS_err
  obtain ⟨C₂, hC₂⟩ := hI_err
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with h h1 h2
  rw [Prod.norm_def, max_le_iff]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- **Remark 3.4**: canonical exponential denominator function
`expDenom2 D h = (exp (D * h) - 1) / D` for `D ≠ 0` and `h` for `D = 0`. -/
@[expose] noncomputable def expDenom2 (D h : ℝ) : ℝ :=
  if D = 0 then h else (Real.exp (D * h) - 1) / D

theorem expDenom2_def (D h : ℝ) :
    expDenom2 D h = if D = 0 then h else (Real.exp (D * h) - 1) / D :=
  rfl

@[simp] theorem expDenom2_apply (D h : ℝ) :
    expDenom2 D h = if D = 0 then h else (Real.exp (D * h) - 1) / D :=
  rfl

theorem expDenom2_zero (h : ℝ) : expDenom2 0 h = h :=
  ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0

theorem expDenom2_pos {D h : ℝ} (hh : 0 < h) : 0 < expDenom2 D h := by
  rw [expDenom2_apply]
  split_ifs with hD
  · exact hh
  · rcases lt_trichotomy D 0 with hneg | rfl | hpos
    · have hexp : Real.exp (D * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      exact div_pos_of_neg_of_neg (by linarith) hneg
    · exact absurd rfl hD
    · have hexp : 1 < Real.exp (D * h) := Real.one_lt_exp_iff.mpr (by nlinarith)
      exact div_pos (by linarith) hpos

theorem contDiff_expDenom2 (D : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (expDenom2 D) := by
  by_cases hD : D = 0
  · subst D
    have heq : expDenom2 0 = id := by ext h; exact expDenom2_zero h
    rw [heq]
    exact contDiff_id
  · have heq : expDenom2 D = fun h ↦ (Real.exp (D * h) - 1) / D := by
      ext h; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hD
    rw [heq]
    exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
      contDiff_const).div_const D)

theorem deriv_expDenom2_zero (D : ℝ) :
    deriv (expDenom2 D) 0 = 1 := by
  by_cases hD : D = 0
  · subst D
    have heq : expDenom2 0 = id := by ext h; exact expDenom2_zero h
    rw [heq]
    exact congrFun (deriv_id'' (𝕜 := ℝ)) 0
  · have heq : expDenom2 D = fun h ↦ (Real.exp (D * h) - 1) / D := by
      ext h; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hD
    rw [heq]
    have hd : HasDerivAt (fun h ↦ (Real.exp (D * h) - 1) / D)
        ((Real.exp (D * 0) * D - 0) / D) 0 := by
      have h1 : HasDerivAt (fun h ↦ D * h) (D * 1) 0 := (hasDerivAt_id 0).const_mul D
      have h2 : HasDerivAt (fun h ↦ Real.exp (D * h)) (Real.exp (D * 0) * (D * 1)) 0 :=
        (Real.hasDerivAt_exp (D * 0)).comp 0 h1
      simpa using (h2.sub_const (1 : ℝ)).div_const D
    rw [hd.deriv]
    field_simp [hD]
    simp

theorem deriv_deriv_expDenom2_zero (D : ℝ) :
    deriv (deriv (expDenom2 D)) 0 = D := by
  by_cases hD : D = 0
  · subst D
    have heq : deriv (expDenom2 0) = fun _ ↦ (1 : ℝ) := by
      ext h
      have h0 : expDenom2 0 = id := by ext t; exact expDenom2_zero t
      rw [h0]
      exact congrFun (deriv_id'' (𝕜 := ℝ)) h
    rw [heq, deriv_const']
  · have heq1 : deriv (expDenom2 D) = fun h ↦ Real.exp (D * h) := by
      ext h
      have heq : expDenom2 D = fun t ↦ (Real.exp (D * t) - 1) / D := by
        ext t; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hD
      rw [heq]
      have hd : HasDerivAt (fun t ↦ (Real.exp (D * t) - 1) / D)
          ((Real.exp (D * h) * D - 0) / D) h := by
        have h1 : HasDerivAt (fun t ↦ D * t) (D * 1) h := (hasDerivAt_id h).const_mul D
        have h2 : HasDerivAt (fun t ↦ Real.exp (D * t)) (Real.exp (D * h) * (D * 1)) h :=
          (Real.hasDerivAt_exp (D * h)).comp h h1
        simpa using (h2.sub_const (1 : ℝ)).div_const D
      rw [hd.deriv]
      field_simp [hD]
      ring
    rw [heq1]
    have hd2 : HasDerivAt (fun h ↦ Real.exp (D * h)) (Real.exp (D * 0) * (D * 1)) 0 :=
      (Real.hasDerivAt_exp (D * 0)).comp 0 ((hasDerivAt_id 0).const_mul D)
    rw [hd2.deriv]
    simp

/-! ### 4. Section 4 Numerical Example Parameter and Equilibrium Witnesses -/

/-- Parameter set from Section 4, Example 4.1 (line 680):
`Λ = 100, μ = 2.5 × 10⁻⁴, γ = 0.7, δ = 10⁻⁵, β = 0.05, b = 0.05`. -/
noncomputable def example1Params : SISParams :=
  ⟨100, 2.5e-4, 1e-5, 0.7, 0.05, 0.05,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Parameter set from Section 4, Example 4.2 (line 837):
`Λ = 100, μ = 2.5 × 10⁻⁴, γ = 0.95, δ = 10⁻⁵, β = 0.18, b = 0.05` (`ℛ₀ ≈ 3.7507 > 1`). -/
noncomputable def example2Params : SISParams :=
  ⟨100, 2.5e-4, 1e-5, 0.95, 0.18, 0.05,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Verification that `ℛ₀ > 1` for Example 4.2 (`example2Params`, line 843), guaranteeing
existence and uniqueness of the positive endemic equilibrium `E_*`. -/
theorem one_lt_basicReproNumber_example2 :
    1 < basicReproNumber example2Params := by
  rw [one_lt_basicReproNumber_iff]
  have hsqrt : Real.sqrt 40001 < 201 := by
    rw [Real.sqrt_lt'] <;> norm_num
  have hden_lt : satDenom example2Params.b (example2Params.Λ / example2Params.μ) < 20202 := by
    have heq : 1 + 2 * example2Params.b * (example2Params.Λ / example2Params.μ) = 40001 := by
      dsimp [example2Params]; norm_num
    rw [satDenom_apply, heq]
    dsimp [example2Params] at hsqrt ⊢
    linarith
  have hden_pos : 0 < satDenom example2Params.b (example2Params.Λ / example2Params.μ) :=
    satDenom_pos example2Params.b_pos (by dsimp [example2Params]; norm_num)
  rw [satRatio_apply, ← mul_div_assoc, lt_div_iff₀ hden_pos]
  dsimp [example2Params] at hden_lt ⊢
  nlinarith

/-- Parameter set 1 from Section 4, Example 4.3, Table 4 (lines 931–939):
`Λ = 100, μ = 0.02, γ = 0.2, δ = 0.025, b = 0.5, β = 0.1` (`ℛ₀ ≈ 0.79 < 1`, `E₀ = (5000, 0)`). -/
noncomputable def example3Set1Params : SISParams :=
  ⟨100, 0.02, 0.025, 0.2, 0.1, 0.5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem dfe_example3Set1Params :
    dfe example3Set1Params = (5000, 0) := by
  ext
  · simp [example3Set1Params]; norm_num
  · simp

/-- Verification that `ℛ₀ < 1` for Example 4.3 Set 1 (`example3Set1Params`, Table 4). -/
theorem basicReproNumber_example3Set1_lt_one :
    basicReproNumber example3Set1Params < 1 := by
  rw [basicReproNumber_lt_one_iff]
  have hsqrt : (70 : ℝ) < Real.sqrt 5001 := by
    rw [Real.lt_sqrt] <;> norm_num
  have hden_gt : 2571 < satDenom example3Set1Params.b
      (example3Set1Params.Λ / example3Set1Params.μ) := by
    have heq : 1 + 2 * example3Set1Params.b *
        (example3Set1Params.Λ / example3Set1Params.μ) = 5001 := by
      dsimp [example3Set1Params]; norm_num
    rw [satDenom_apply, heq]
    dsimp [example3Set1Params] at hsqrt ⊢
    linarith
  have hden_pos : 0 < satDenom example3Set1Params.b
      (example3Set1Params.Λ / example3Set1Params.μ) :=
    satDenom_pos example3Set1Params.b_pos (by dsimp [example3Set1Params]; norm_num)
  rw [satRatio_apply, ← mul_div_assoc, div_lt_iff₀ hden_pos]
  dsimp [example3Set1Params] at hden_gt ⊢
  nlinarith

/-- Parameter set 2 from Section 4, Example 4.3, Table 4 (lines 941–949):
`Λ = 100, μ = 0.02, γ = 0.2, δ = 0.025, b = 0.5, β = 0.2` (`ℛ₀ ≈ 1.59 > 1`). -/
noncomputable def example3Set2Params : SISParams :=
  ⟨100, 0.02, 0.025, 0.2, 0.2, 0.5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Verification that `ℛ₀ > 1` for Example 4.3 Set 2 (`example3Set2Params`, Table 4), guaranteeing
existence and uniqueness of the positive endemic equilibrium `E_*`. -/
theorem one_lt_basicReproNumber_example3Set2 :
    1 < basicReproNumber example3Set2Params := by
  rw [one_lt_basicReproNumber_iff]
  have hsqrt : Real.sqrt 5001 < 71 := by
    rw [Real.sqrt_lt'] <;> norm_num
  have hden_lt : satDenom example3Set2Params.b
      (example3Set2Params.Λ / example3Set2Params.μ) < 2572 := by
    have heq : 1 + 2 * example3Set2Params.b *
        (example3Set2Params.Λ / example3Set2Params.μ) = 5001 := by
      dsimp [example3Set2Params]; norm_num
    rw [satDenom_apply, heq]
    dsimp [example3Set2Params] at hsqrt ⊢
    linarith
  have hden_pos : 0 < satDenom example3Set2Params.b
      (example3Set2Params.Λ / example3Set2Params.μ) :=
    satDenom_pos example3Set2Params.b_pos (by dsimp [example3Set2Params]; norm_num)
  rw [satRatio_apply, ← mul_div_assoc, lt_div_iff₀ hden_pos]
  dsimp [example3Set2Params] at hden_lt ⊢
  nlinarith

end Papers.arxiv_2609_29567
