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
# First-Order Dynamically Consistent NSFD Schemes for the SIS Model

This module formalizes Section 3.1 of Manh Tuan Hoang, *A Mathematical Study of an SIS Epidemic
Model: Global Asymptotic Stability Analysis and Construction of Nonstandard Numerical Schemes*
(`arXiv:2609.29567v1`), constructing and analyzing Mickens' family of first-order nonstandard finite
difference (NSFD) schemes for the SIS epidemic model with saturating contact rate.

## Main declarations

* `Papers.arxiv_2609_29567.IsNSFD1Step`, `Papers.arxiv_2609_29567.nsfd1Step`,
  `Papers.arxiv_2609_29567.nsfd1Iter`, `Papers.arxiv_2609_29567.isNSFD1Step_iff_eq_nsfd1Step`:
  implicit and explicit forms of the first-order NSFD discretization.
* `Papers.arxiv_2609_29567.nsfd1Step_nonneg`, `Papers.arxiv_2609_29567.nsfd1Iter_nonneg`,
  `Papers.arxiv_2609_29567.nsfd1Iter_nonneg_of_lt_inv_gamma`: Theorem 3.1 establishing
  positivity preservation in $\mathbb{R}_+^2$ whenever $0 < \phi(h)$ and $\phi(h) < \gamma^{-1}$.
* `Papers.arxiv_2609_29567.nsfd1Step_eq_self_iff_sisField_eq_zero`: exact preservation of the
  continuous-time equilibrium set (DFE $E_0$ and, when $\mathcal{R}_0 > 1$, DEE $E_*$).
* `Papers.arxiv_2609_29567.expPhi1`, `Papers.arxiv_2609_29567.expPhi1_pos`,
  `Papers.arxiv_2609_29567.expPhi1_lt_inv`, `Papers.arxiv_2609_29567.expPhi1_lt_of_inv_lt`,
  `Papers.arxiv_2609_29567.not_expPhi1_lt_of_gt_threshold`: properties of the exponential
  denominator function $\phi(h) = (1 - e^{-ch})/c$ and counterexample to the source misprint
  $c > 1/\phi_{\mathrm{DC}}^{-1}$.
* `Papers.arxiv_2609_29567.nsfd1_localTruncationError_isBigO`: $\mathcal{O}(\Delta t^2)$ local
  truncation error along $C^2$ trajectories when $\phi(h) = h + \mathcal{O}(h^2)$.

## Source correspondence

- Compiled source: `Hoang_BookChapter_August2026.tex`
  (`arXiv:2609.29567v1`), Section 3.1 (Eqs. (3.1)–(3.7), lines 431–518).

## Formalization Notes

- Unnumbered display after Eq. (3.7) (line 510): writes $c > 1 / \phi_{\mathrm{DC}}^{-1}$ (i.e.,
  $c > \phi_{\mathrm{DC}}$) instead of $c > \phi_{\mathrm{DC}}^{-1}$ (with exact iff condition
  $c \ge \phi_{\mathrm{DC}}^{-1}$); `not_expPhi1_lt_of_gt_threshold` proves that whenever
  $0 < \phi_{\mathrm{DC}} < 1$, choosing $c = 1 > 1 / \phi_{\mathrm{DC}}^{-1}$ violates
  $\phi(h) < \phi_{\mathrm{DC}}$ for $h = \log(2 / (1 - \phi_{\mathrm{DC}})) > 0$.
-/

public section

open Filter Metric Set Topology Asymptotics

namespace Papers.arxiv_2609_29567

/-! ### 1. Implicit and Explicit First-Order NSFD Discretization -/

/-- Implicit one-step relation of the first-order NSFD scheme:
`(S_{k+1} - S_k) / ϕ = Λ - β S_{k+1} I_k / h(S_k + I_k) - μ S_{k+1} + γ I_k` and
`(I_{k+1} - I_k) / ϕ = β S_{k+1} I_k / h(S_k + I_k) - (μ + δ) I_{k+1} - γ I_k`. -/
@[expose] noncomputable def IsNSFD1Step (p : SISParams) (ϕ : ℝ) (x xNext : ℝ × ℝ) : Prop :=
  (xNext.1 - x.1) / ϕ =
    p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - p.μ * xNext.1 + p.γ * x.2 ∧
  (xNext.2 - x.2) / ϕ =
    p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - (p.μ + p.δ) * xNext.2 - p.γ * x.2

theorem isNSFD1Step_def (p : SISParams) (ϕ : ℝ) (x xNext : ℝ × ℝ) :
    IsNSFD1Step p ϕ x xNext =
      ((xNext.1 - x.1) / ϕ =
          p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - p.μ * xNext.1 + p.γ * x.2 ∧
        (xNext.2 - x.2) / ϕ =
          p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - (p.μ + p.δ) * xNext.2 - p.γ * x.2) :=
  rfl

@[simp] theorem isNSFD1Step_iff (p : SISParams) (ϕ : ℝ) (x xNext : ℝ × ℝ) :
    IsNSFD1Step p ϕ x xNext ↔
      (xNext.1 - x.1) / ϕ =
        p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - p.μ * xNext.1 + p.γ * x.2 ∧
      (xNext.2 - x.2) / ϕ =
        p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) - (p.μ + p.δ) * xNext.2 - p.γ * x.2 :=
  Iff.rfl

/-- Explicit one-step update map `(S_k, I_k) ↦ (S_{k+1}, I_{k+1})` of the first-order
NSFD scheme. -/
@[expose] noncomputable def nsfd1Step (p : SISParams) (ϕ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let sNext := (x.1 + ϕ * p.Λ + ϕ * p.γ * x.2) /
    (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ)
  let iNext := ((1 - ϕ * p.γ) * x.2 + ϕ * (p.β * sNext * x.2 / satDenom p.b (x.1 + x.2))) /
    (1 + ϕ * (p.μ + p.δ))
  (sNext, iNext)

theorem nsfd1Step_def (p : SISParams) (ϕ : ℝ) :
    nsfd1Step p ϕ = fun x ↦
      let sNext := (x.1 + ϕ * p.Λ + ϕ * p.γ * x.2) /
        (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ)
      let iNext := ((1 - ϕ * p.γ) * x.2 + ϕ * (p.β * sNext * x.2 / satDenom p.b (x.1 + x.2))) /
        (1 + ϕ * (p.μ + p.δ))
      (sNext, iNext) :=
  rfl

@[simp] theorem nsfd1Step_fst (p : SISParams) (ϕ : ℝ) (x : ℝ × ℝ) :
    (nsfd1Step p ϕ x).1 = (x.1 + ϕ * p.Λ + ϕ * p.γ * x.2) /
      (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ) :=
  rfl

@[simp] theorem nsfd1Step_snd (p : SISParams) (ϕ : ℝ) (x : ℝ × ℝ) :
    (nsfd1Step p ϕ x).2 = ((1 - ϕ * p.γ) * x.2 +
      ϕ * (p.β * (nsfd1Step p ϕ x).1 * x.2 / satDenom p.b (x.1 + x.2))) /
        (1 + ϕ * (p.μ + p.δ)) :=
  rfl

/-- Discrete trajectory `k ↦ (S_k, I_k)` generated by iterating `nsfd1Step p ϕ` from `x₀`. -/
@[expose] noncomputable def nsfd1Iter (p : SISParams) (ϕ : ℝ) (x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 => nsfd1Step p ϕ (nsfd1Iter p ϕ x₀ k)

@[simp] theorem nsfd1Iter_zero (p : SISParams) (ϕ : ℝ) (x₀ : ℝ × ℝ) :
    nsfd1Iter p ϕ x₀ 0 = x₀ :=
  rfl

@[simp] theorem nsfd1Iter_succ (p : SISParams) (ϕ : ℝ) (x₀ : ℝ × ℝ) (k : ℕ) :
    nsfd1Iter p ϕ x₀ (k + 1) = nsfd1Step p ϕ (nsfd1Iter p ϕ x₀ k) :=
  rfl

private theorem nsfd1_denomS_pos {p : SISParams} {ϕ : ℝ} {x : ℝ × ℝ}
    (hϕ : 0 < ϕ) (hx : x ∈ nonnegQuadrant) :
    0 < 1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ := by
  have hβ : 0 < p.β := p.β_pos
  have hμ : 0 < p.μ := p.μ_pos
  have hden : 0 < satDenom p.b (x.1 + x.2) :=
    satDenom_pos p.b_pos (by linarith [hx.1, hx.2])
  have hI : 0 ≤ x.2 := hx.2
  positivity

private theorem nsfd1_denomI_pos {p : SISParams} {ϕ : ℝ} (hϕ : 0 < ϕ) :
    0 < 1 + ϕ * (p.μ + p.δ) := by
  have hμ : 0 < p.μ := p.μ_pos
  have hδ : 0 < p.δ := p.δ_pos
  positivity

/-- Equivalence between the implicit first-order NSFD relation and the
explicit update for `ϕ > 0` and `(S_k, I_k) ∈ ℝ₊²`. -/
theorem isNSFD1Step_iff_eq_nsfd1Step {p : SISParams} {ϕ : ℝ} {x xNext : ℝ × ℝ}
    (hϕ : 0 < ϕ) (hx : x ∈ nonnegQuadrant) :
    IsNSFD1Step p ϕ x xNext ↔ xNext = nsfd1Step p ϕ x := by
  have hden : satDenom p.b (x.1 + x.2) ≠ 0 :=
    satDenom_ne_zero p.b_pos (by linarith [hx.1, hx.2])
  have hdS : 1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ ≠ 0 :=
    (nsfd1_denomS_pos hϕ hx).ne'
  have hdI : 1 + ϕ * (p.μ + p.δ) ≠ 0 := (nsfd1_denomI_pos hϕ).ne'
  rw [isNSFD1Step_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hϕ.ne'] at h1 h2
    have hs : xNext.1 = (nsfd1Step p ϕ x).1 := by
      rw [nsfd1Step_fst, eq_div_iff hdS]
      have hmul : xNext.1 * (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ) -
          (x.1 + ϕ * p.Λ + ϕ * p.γ * x.2) =
          (xNext.1 - x.1) - ϕ *
            (p.Λ - p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
              p.μ * xNext.1 + p.γ * x.2) := by
        field_simp [hden]; ring
      linarith
    have hi : xNext.2 = (nsfd1Step p ϕ x).2 := by
      rw [nsfd1Step_snd, ← hs, eq_div_iff hdI]
      have hmul : xNext.2 * (1 + ϕ * (p.μ + p.δ)) -
          ((1 - ϕ * p.γ) * x.2 + ϕ * (p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2))) =
          (xNext.2 - x.2) - ϕ *
            (p.β * xNext.1 * x.2 / satDenom p.b (x.1 + x.2) -
              (p.μ + p.δ) * xNext.2 - p.γ * x.2) := by
        ring
      linarith
    exact Prod.ext hs hi
  · intro heq
    subst heq
    refine ⟨?_, ?_⟩
    · rw [div_eq_iff hϕ.ne']
      have hS1 : (nsfd1Step p ϕ x).1 *
          (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ) =
          x.1 + ϕ * p.Λ + ϕ * p.γ * x.2 := by
        rw [nsfd1Step_fst, div_mul_cancel₀ _ hdS]
      have hmul : (nsfd1Step p ϕ x).1 *
          (1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ) -
          (x.1 + ϕ * p.Λ + ϕ * p.γ * x.2) =
          ((nsfd1Step p ϕ x).1 - x.1) - ϕ *
            (p.Λ - p.β * (nsfd1Step p ϕ x).1 * x.2 / satDenom p.b (x.1 + x.2) -
              p.μ * (nsfd1Step p ϕ x).1 + p.γ * x.2) := by
        field_simp [hden]; ring
      linarith
    · rw [div_eq_iff hϕ.ne']
      have hI1 : (nsfd1Step p ϕ x).2 * (1 + ϕ * (p.μ + p.δ)) =
          (1 - ϕ * p.γ) * x.2 +
            ϕ * (p.β * (nsfd1Step p ϕ x).1 * x.2 / satDenom p.b (x.1 + x.2)) := by
        rw [nsfd1Step_snd, div_mul_cancel₀ _ hdI]
      linarith

/-! ### 2. Positivity Preservation (Theorem 3.1) and Equilibrium Preservation -/

/-- One-step positivity preservation: if `0 < ϕ`, `ϕ * γ < 1`, and
`x ∈ nonnegQuadrant`, then `nsfd1Step p ϕ x ∈ nonnegQuadrant`. -/
theorem nsfd1Step_nonneg {p : SISParams} {ϕ : ℝ} {x : ℝ × ℝ}
    (hϕ : 0 < ϕ) (hϕγ : ϕ * p.γ < 1) (hx : x ∈ nonnegQuadrant) :
    nsfd1Step p ϕ x ∈ nonnegQuadrant := by
  have hden : 0 < satDenom p.b (x.1 + x.2) :=
    satDenom_pos p.b_pos (by linarith [hx.1, hx.2])
  have hdS : 0 < 1 + ϕ * (p.β * x.2 / satDenom p.b (x.1 + x.2)) + ϕ * p.μ :=
    nsfd1_denomS_pos hϕ hx
  have hdI : 0 < 1 + ϕ * (p.μ + p.δ) := nsfd1_denomI_pos hϕ
  have hS : 0 ≤ (nsfd1Step p ϕ x).1 := by
    rw [nsfd1Step_fst]
    have hΛ : 0 < p.Λ := p.Λ_pos
    have hγ : 0 ≤ p.γ := p.γ_nonneg
    have hS0 : 0 ≤ x.1 := hx.1
    have hI0 : 0 ≤ x.2 := hx.2
    positivity
  have hI : 0 ≤ (nsfd1Step p ϕ x).2 := by
    rw [nsfd1Step_snd]
    have hβ : 0 < p.β := p.β_pos
    have hI0 : 0 ≤ x.2 := hx.2
    have h1 : 0 < 1 - ϕ * p.γ := sub_pos.mpr hϕγ
    positivity
  exact ⟨hS, hI⟩

/-- **Theorem 3.1**: for arbitrary `x₀ ∈ nonnegQuadrant`, if `0 < ϕ` and
`ϕ * γ < 1`, then `nsfd1Iter p ϕ x₀ k ∈ nonnegQuadrant` for all `k : ℕ`. -/
theorem nsfd1Iter_nonneg {p : SISParams} {ϕ : ℝ} {x₀ : ℝ × ℝ}
    (hϕ : 0 < ϕ) (hϕγ : ϕ * p.γ < 1) (hx₀ : x₀ ∈ nonnegQuadrant) (k : ℕ) :
    nsfd1Iter p ϕ x₀ k ∈ nonnegQuadrant := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact nsfd1Step_nonneg hϕ hϕγ ih

/-- Corollary of Theorem 3.1: when `γ > 0` and `0 < ϕ < γ⁻¹`, all iterates
remain in `nonnegQuadrant`. -/
theorem nsfd1Iter_nonneg_of_lt_inv_gamma {p : SISParams} {ϕ : ℝ} {x₀ : ℝ × ℝ}
    (hγ : 0 < p.γ) (hϕ : 0 < ϕ) (hϕ_lt : ϕ < p.γ⁻¹) (hx₀ : x₀ ∈ nonnegQuadrant) (k : ℕ) :
    nsfd1Iter p ϕ x₀ k ∈ nonnegQuadrant := by
  have hϕγ : ϕ * p.γ < 1 := by
    have hmul := mul_lt_mul_of_pos_right hϕ_lt hγ
    rwa [inv_mul_cancel₀ hγ.ne'] at hmul
  exact nsfd1Iter_nonneg hϕ hϕγ hx₀ k

/-- Equilibrium preservation for the first-order NSFD scheme (Section 3.1, line 492): for `ϕ > 0`
and `x ∈ nonnegQuadrant`, `nsfd1Step p ϕ x = x` if and only if `sisField p x = 0`. -/
theorem nsfd1Step_eq_self_iff_sisField_eq_zero {p : SISParams} {ϕ : ℝ} {x : ℝ × ℝ}
    (hϕ : 0 < ϕ) (hx : x ∈ nonnegQuadrant) :
    nsfd1Step p ϕ x = x ↔ sisField p x = 0 := by
  rw [eq_comm, ← isNSFD1Step_iff_eq_nsfd1Step hϕ hx, isNSFD1Step_iff, Prod.ext_iff]
  simp only [sub_self, zero_div, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [sisField_snd]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rw [sisField_snd] at h2
    linarith

/-- The disease-free equilibrium `dfe p = (Λ / μ, 0)` is a fixed point of `nsfd1Step p ϕ` for
every `ϕ > 0`. -/
theorem nsfd1Step_dfe {p : SISParams} {ϕ : ℝ} (hϕ : 0 < ϕ) :
    nsfd1Step p ϕ (dfe p) = dfe p := by
  have hx : dfe p ∈ nonnegQuadrant := ⟨div_nonneg p.Λ_pos.le p.μ_pos.le, le_rfl⟩
  rw [nsfd1Step_eq_self_iff_sisField_eq_zero hϕ hx]
  exact sisField_dfe p

/-- For `ϕ > 0`, `nsfd1Step p ϕ` admits a unique positive fixed point `(S_*, I_*)` (`S_* > 0`,
`I_* > 0`) if and only if `1 < basicReproNumber p`, in which case that fixed point equals
`dee p`. -/
theorem existsUnique_pos_nsfd1Step_fixedPoint_iff {p : SISParams} {ϕ : ℝ} (hϕ : 0 < ϕ) :
    (∃! E : ℝ × ℝ, 0 < E.1 ∧ 0 < E.2 ∧ nsfd1Step p ϕ E = E) ↔ 1 < basicReproNumber p := by
  rw [← existsUnique_dee_iff p]
  refine existsUnique_congr fun E ↦ ?_
  constructor
  · rintro ⟨hS, hI, hfix⟩
    exact ⟨hS, hI, (nsfd1Step_eq_self_iff_sisField_eq_zero hϕ ⟨hS.le, hI.le⟩).mp hfix⟩
  · rintro ⟨hS, hI, heq⟩
    exact ⟨hS, hI, (nsfd1Step_eq_self_iff_sisField_eq_zero hϕ ⟨hS.le, hI.le⟩).mpr heq⟩

/-! ### 3. Exponential Denominator Function and Threshold Condition -/

/-- Exponential denominator function `ϕ(h) = (1 - exp (-c * h)) / c` (Section 3.1, line 510). -/
@[expose] noncomputable def expPhi1 (c h : ℝ) : ℝ :=
  (1 - Real.exp (-c * h)) / c

theorem expPhi1_def (c h : ℝ) :
    expPhi1 c h = (1 - Real.exp (-c * h)) / c :=
  rfl

@[simp] theorem expPhi1_apply (c h : ℝ) :
    expPhi1 c h = (1 - Real.exp (-c * h)) / c :=
  rfl

theorem expPhi1_pos {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    0 < expPhi1 c h := by
  rw [expPhi1_apply]
  have hneg : -c * h < 0 := by nlinarith
  have hexp : Real.exp (-c * h) < 1 := Real.exp_lt_one_iff.mpr hneg
  exact div_pos (sub_pos.mpr hexp) hc

theorem expPhi1_lt_inv {c h : ℝ} (hc : 0 < c) (_hh : 0 < h) :
    expPhi1 c h < c⁻¹ := by
  rw [expPhi1_apply, ← one_div]
  have hexp : 0 < Real.exp (-c * h) := Real.exp_pos _
  exact div_lt_div_of_pos_right (by linarith) hc

/-- Sufficient threshold condition `c > ϕ_DC⁻¹` ensuring `expPhi1 c h < ϕ_DC` for all `h > 0`. -/
theorem expPhi1_lt_of_inv_lt {ϕ_DC c h : ℝ} (hϕ : 0 < ϕ_DC) (hc : ϕ_DC⁻¹ < c) (hh : 0 < h) :
    expPhi1 c h < ϕ_DC := by
  have hc_pos : 0 < c := lt_trans (inv_pos.mpr hϕ) hc
  exact lt_trans (expPhi1_lt_inv hc_pos hh) (inv_lt_of_inv_lt₀ hϕ hc)

/-- Counterexample to the source misprint `c > 1 / ϕ_DC⁻¹` (`c > ϕ_DC`) in line 510: whenever
`0 < ϕ_DC < 1`, there exist `c > 1 / ϕ_DC⁻¹` and `h > 0` such that `¬ expPhi1 c h < ϕ_DC`. -/
theorem not_expPhi1_lt_of_gt_threshold {ϕ_DC : ℝ} (h0 : 0 < ϕ_DC) (h1 : ϕ_DC < 1) :
    ∃ c h : ℝ, 0 < c ∧ 0 < h ∧ (1 / ϕ_DC⁻¹ < c) ∧ ¬ expPhi1 c h < ϕ_DC := by
  refine ⟨1, Real.log (2 / (1 - ϕ_DC)), zero_lt_one, ?_, ?_, ?_⟩
  · apply Real.log_pos
    rw [one_lt_div (by linarith)]
    linarith
  · rw [one_div, inv_inv]
    exact h1
  · rw [expPhi1_apply, div_one, neg_one_mul, Real.exp_neg,
      Real.exp_log (div_pos two_pos (by linarith)), inv_div]
    linarith

/-! ### 4. First-Order Local Truncation Error (`O(h^2)`) -/

private theorem isBigO_mul_const_of_isBigO {f g : ℝ → ℝ} (h : f =O[𝓝 0] g) (c : ℝ) :
    (fun x ↦ f x * c) =O[𝓝 0] g := by
  refine (h.const_mul_left c).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with x
  ring

private theorem taylor2_sub_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t₀ : ℝ) :
    (fun h ↦ f (t₀ + h) - (f t₀ + h * deriv f t₀)) =O[𝓝 0] (fun h ↦ h ^ 2) := by
  let g : ℝ → ℝ := fun h ↦ f (t₀ + h)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  have htay : (fun h ↦ g h - taylorWithinEval g 2 univ 0 h) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa using (taylor_isLittleO_univ (x₀ := 0) (n := 2) hg).isBigO
  have hd0 : deriv g 0 = deriv f t₀ := by
    have h1 : HasDerivAt (f ∘ fun h : ℝ ↦ t₀ + h) (deriv f (t₀ + 0) * 1) 0 :=
      (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp 0
        ((hasDerivAt_id 0).const_add t₀)
    simpa [g, Function.comp_def] using h1.deriv
  have heval : ∀ h : ℝ, taylorWithinEval g 2 univ 0 h =
      f t₀ + h * deriv f t₀ + (h ^ 2 / 2) * iteratedDeriv 2 g 0 := by
    intro h
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      sub_zero, Nat.factorial_one, pow_one,
      iteratedDerivWithin_univ, iteratedDeriv_one, smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat]
    have h0g : iteratedDeriv 0 g 0 = f t₀ := by simp [g]
    rw [h0g, hd0]
    ring
  have hquad : (fun h ↦ (h ^ 2 / 2) * iteratedDeriv 2 g 0) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    have hc : (fun _ : ℝ ↦ iteratedDeriv 2 g 0 / 2) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      isBigO_const_of_ne one_ne_zero |>.mpr isBoundedUnder_const
    simpa [div_mul_eq_mul_div, mul_comm, mul_div_assoc] using hc.mul (isBigO_refl (fun h ↦ h ^ 2) _)
  have hsum := htay.add hquad
  refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards with h
  rw [heval]
  dsimp only [g]
  ring

private theorem sq_isBigO_id_nhds_zero : (fun h : ℝ ↦ h ^ 2) =O[𝓝 0] id := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [mem_ball, Real.dist_eq, sub_zero] at hh
  simp only [Real.norm_eq_abs, id_eq, one_mul, sq]
  rw [abs_mul]
  nlinarith [abs_nonneg h]

private theorem isBigO_id_of_sub_id_isBigO_sq {ϕ : ℝ → ℝ}
    (hϕ : (fun h ↦ ϕ h - h) =O[𝓝 0] (fun h ↦ h ^ 2)) :
    ϕ =O[𝓝 0] id := by
  have h1 : (fun h ↦ ϕ h - h) =O[𝓝 0] id := hϕ.trans sq_isBigO_id_nhds_zero
  have h2 : (id : ℝ → ℝ) =O[𝓝 0] id := isBigO_refl id (𝓝 0)
  simpa using h1.add h2

private theorem tendsto_zero_of_isBigO_id {ϕ : ℝ → ℝ} (hϕ : ϕ =O[𝓝 0] id) :
    Tendsto ϕ (𝓝 0) (𝓝 0) :=
  hϕ.trans_tendsto tendsto_id

private theorem inv_one_add_mul_isBigO_one {ϕ : ℝ → ℝ} (hϕ0 : Tendsto ϕ (𝓝 0) (𝓝 0)) (c : ℝ) :
    (fun h ↦ (1 + ϕ h * c)⁻¹) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hlim : Tendsto (fun h ↦ 1 + ϕ h * c) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hϕ0.mul tendsto_const_nhds)
  have hev : ∀ᶠ h in 𝓝 0, 1 / 2 < 1 + ϕ h * c :=
    (tendsto_order.mp hlim).1 (1 / 2) (by norm_num)
  rw [isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [hev] with h hh
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), Real.norm_eq_abs, abs_one, mul_one]
  rw [inv_le_comm₀ (by linarith) zero_lt_two]
  linarith

/-- First-order consistency (Section 3.1, line 518): along any $C^2$ trajectory `(S(t), I(t))`
solving `sisField p` at `x_k = (S(t_k), I(t_k)) ∈ nonnegQuadrant`, if the denominator function
satisfies `ϕ(h) - h = O(h^2)` as `h → 0`, then the one-step local truncation error satisfies
`nsfd1Step p (ϕ h) x_k - (S(t_k + h), I(t_k + h)) = O(h^2)` as `h → 0`. -/
theorem nsfd1_localTruncationError_isBigO {p : SISParams} {S I : ℝ → ℝ} {t_k : ℝ}
    (hS_c2 : ContDiff ℝ 2 S) (hI_c2 : ContDiff ℝ 2 I)
    (hS_ode : deriv S t_k = (sisField p (S t_k, I t_k)).1)
    (hI_ode : deriv I t_k = (sisField p (S t_k, I t_k)).2)
    (_hx_nonneg : (S t_k, I t_k) ∈ nonnegQuadrant)
    {ϕ : ℝ → ℝ} (hϕ : (fun h ↦ ϕ h - h) =O[𝓝 0] (fun h ↦ h ^ 2)) :
    (fun h ↦ nsfd1Step p (ϕ h) (S t_k, I t_k) - (S (t_k + h), I (t_k + h))) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
  let S_k := S t_k
  let I_k := I t_k
  let den := satDenom p.b (S_k + I_k)
  let F_k := (sisField p (S_k, I_k)).1
  let G_k := (sisField p (S_k, I_k)).2
  have hϕ_id : ϕ =O[𝓝 0] id := isBigO_id_of_sub_id_isBigO_sq hϕ
  have hϕ_zero : Tendsto ϕ (𝓝 0) (𝓝 0) := tendsto_zero_of_isBigO_id hϕ_id
  have hid_mul_ϕ : (fun h ↦ h * ϕ h) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa [sq] using (isBigO_refl (id : ℝ → ℝ) (𝓝 0)).mul hϕ_id
  let a := p.β * I_k / den + p.μ
  have hinvS := inv_one_add_mul_isBigO_one hϕ_zero a
  have hlimS : Tendsto (fun h ↦ 1 + ϕ h * a) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hϕ_zero.mul tendsto_const_nhds)
  have hevS_ne : ∀ᶠ h in 𝓝 0, 1 + ϕ h * a ≠ 0 :=
    ((tendsto_order.mp hlimS).1 (1 / 2) (by norm_num)).mono fun h hh ↦ by linarith
  have hS_step : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).1 - (S_k + h * F_k)) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
    have hnum : (fun h ↦ (ϕ h - h) * F_k - a * F_k * (h * ϕ h)) =O[𝓝 0] (fun h ↦ h ^ 2) :=
      (isBigO_mul_const_of_isBigO hϕ F_k).sub (hid_mul_ϕ.const_mul_left (a * F_k))
    refine (hnum.mul hinvS).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards [hevS_ne] with h hne
    have hden_eq : 1 + ϕ h * (p.β * I_k / den) + ϕ h * p.μ = 1 + ϕ h * a := by
      dsimp only [a]; ring
    rw [nsfd1Step_fst]
    dsimp only [S_k, I_k, den] at hden_eq hne ⊢
    rw [hden_eq]
    dsimp only [a, F_k, sisField_fst] at hne ⊢
    field_simp [hne]
    ring
  have hS_tay : (fun h ↦ S (t_k + h) - (S_k + h * F_k)) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa [S_k, F_k, hS_ode] using taylor2_sub_isBigO hS_c2 t_k
  have hS_err : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).1 - S (t_k + h)) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
    simpa using hS_step.sub hS_tay
  have hdS_id : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).1 - S_k) =O[𝓝 0] id := by
    have h1 : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).1 - (S_k + h * F_k)) =O[𝓝 0] id :=
      hS_step.trans sq_isBigO_id_nhds_zero
    have h2 : (fun h ↦ h * F_k) =O[𝓝 0] id :=
      isBigO_mul_const_of_isBigO (isBigO_refl (id : ℝ → ℝ) (𝓝 0)) F_k
    refine (h1.add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with h
    ring
  have hϕ_dS : (fun h ↦ ϕ h * ((nsfd1Step p (ϕ h) (S_k, I_k)).1 - S_k)) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
    simpa [sq] using hϕ_id.mul hdS_id
  let m := p.μ + p.δ
  have hinvI := inv_one_add_mul_isBigO_one hϕ_zero m
  have hlimI : Tendsto (fun h ↦ 1 + ϕ h * m) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hϕ_zero.mul tendsto_const_nhds)
  have hevI_ne : ∀ᶠ h in 𝓝 0, 1 + ϕ h * m ≠ 0 :=
    ((tendsto_order.mp hlimI).1 (1 / 2) (by norm_num)).mono fun h hh ↦ by linarith
  have hI_step : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).2 - (I_k + h * G_k)) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
    let cI := p.β * I_k / den
    have hnum : (fun h ↦ (ϕ h - h) * G_k - m * G_k * (h * ϕ h) +
        cI * (ϕ h * ((nsfd1Step p (ϕ h) (S_k, I_k)).1 - S_k))) =O[𝓝 0] (fun h ↦ h ^ 2) :=
      ((isBigO_mul_const_of_isBigO hϕ G_k).sub (hid_mul_ϕ.const_mul_left (m * G_k))).add
        (hϕ_dS.const_mul_left cI)
    refine (hnum.mul hinvI).congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
    filter_upwards [hevI_ne] with h hne
    rw [nsfd1Step_snd]
    dsimp only [S_k, I_k, den, m, G_k, cI, sisField_snd] at hne ⊢
    field_simp [hne]
    ring
  have hI_tay : (fun h ↦ I (t_k + h) - (I_k + h * G_k)) =O[𝓝 0] (fun h ↦ h ^ 2) := by
    simpa [I_k, G_k, hI_ode] using taylor2_sub_isBigO hI_c2 t_k
  have hI_err : (fun h ↦ (nsfd1Step p (ϕ h) (S_k, I_k)).2 - I (t_k + h)) =O[𝓝 0]
      (fun h ↦ h ^ 2) := by
    simpa using hI_step.sub hI_tay
  rw [isBigO_iff] at hS_err hI_err ⊢
  obtain ⟨C₁, hC₁⟩ := hS_err
  obtain ⟨C₂, hC₂⟩ := hI_err
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with h h1 h2
  rw [Prod.norm_def, max_le_iff]
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end Papers.arxiv_2609_29567
