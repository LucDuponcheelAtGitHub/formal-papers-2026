module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Linear Operators on
   Polynomials and $K$-Positivity Preserver -- A journey from analysis to algebra and back",
   arXiv:2602.10926 (v1), https://arxiv.org/abs/2602.10926. Original paper copyright (c) 2026
   Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Multi-Index Combinatorics, Iterated Partial Derivatives, and Polynomial Taylor Formula

This module develops the multi-index combinatorial and differential calculus infrastructure on
`Fin n →₀ ℕ` and `MvPolynomial (Fin n) R` used throughout the formalization of
Philipp J. di Dio, *Linear Operators on Polynomials and $K$-Positivity Preserver -- A journey from
analysis to algebra and back* (`arXiv:2602.10926v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.10926».linearMap_ext_monomial_one`: extensionality of `R`-linear maps on
  `MvPolynomial (Fin n) R` via monomials `monomial α 1`.
* `Papers.«arxiv-2602.10926».multiDeg`, `Papers.«arxiv-2602.10926».multiFactorial`,
  `Papers.«arxiv-2602.10926».multiChoose`: total order $|\alpha|$, multi-index factorial $\alpha!$,
  and multi-index binomial coefficient $\binom{\alpha}{\beta}$.
* `Papers.«arxiv-2602.10926».multiChoose_inversion`,
  `Papers.«arxiv-2602.10926».multiChoose_inversion_symm`: binomial (Möbius) inversion on the
  multi-index lattice `Fin n →₀ ℕ`.
* `Papers.«arxiv-2602.10926».multiIndexLe`, `Papers.«arxiv-2602.10926».mem_multiIndexLe`,
  `Papers.«arxiv-2602.10926».multiIndexLe_mono`: finite sets of multi-indices of bounded total
  degree.
* `Papers.«arxiv-2602.10926».iterPDeriv`, `Papers.«arxiv-2602.10926».iterPDeriv_def`,
  `Papers.«arxiv-2602.10926».iterPDeriv_mul`: iterated partial derivative $\partial^\alpha$ and
  its multivariate Leibniz rule.
* `Papers.«arxiv-2602.10926».eval_add_eq_sum_iterPDeriv`,
  `Papers.«arxiv-2602.10926».eval_iterPDeriv_shifted_monomial`: multivariate polynomial Taylor
  expansion and evaluation on shifted monomials.

## Source correspondence

Supports Chapter 3 and downstream Chapters 5, 7, 8, 9, and 10 of
`arXiv:2602.10926v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_10926

open MvPolynomial

/-- Two `R`-linear operators on `MvPolynomial (Fin n) R` are equal if they agree on all monic
monomials `monomial α 1`. -/
theorem linearMap_ext_monomial_one {R : Type*} [CommSemiring R] {n : ℕ}
    {S T : MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R}
    (h : ∀ α : Fin n →₀ ℕ, S (monomial α 1) = T (monomial α 1)) : S = T := by
  refine LinearMap.ext fun p ↦ ?_
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    have hsmul : monomial α a = a • monomial α (1 : R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, h α]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]

/-! ### 1. Multi-Index Combinatorics and Bounded-Degree Index Sets -/

section MultiIndex

variable {n : ℕ}

/-- The total degree (order) $|\alpha| = \sum_{i=1}^n \alpha_i$ of a multi-index
`α : Fin n →₀ ℕ`. -/
@[expose, nolint defsWithUnderscore] def multiDeg (α : Fin n →₀ ℕ) : ℕ :=
  α.sum fun _ k ↦ k

/-- Definitional expansion of `multiDeg`. -/
theorem multiDeg_def (α : Fin n →₀ ℕ) : multiDeg α = α.sum fun _ k ↦ k := by rfl

/-- `multiDeg` expressed as a finite sum over `Fin n`. -/
theorem multiDeg_eq_sum (α : Fin n →₀ ℕ) : multiDeg α = ∑ i : Fin n, α i := by
  rw [multiDeg_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

@[simp, grind =]
theorem multiDeg_zero : multiDeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [multiDeg_def]

@[simp, grind =]
theorem multiDeg_add (α β : Fin n →₀ ℕ) : multiDeg (α + β) = multiDeg α + multiDeg β := by
  simp [multiDeg_eq_sum, Finset.sum_add_distrib]

@[simp, grind =]
theorem multiDeg_single (i : Fin n) (k : ℕ) : multiDeg (Finsupp.single i k) = k := by
  simp [multiDeg_def]

@[simp, grind =]
theorem multiDeg_eq_zero_iff (α : Fin n →₀ ℕ) : multiDeg α = 0 ↔ α = 0 := by
  rw [multiDeg_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext i
    exact h i (Finset.mem_univ i)
  · intro h i _
    simp [h]

/-- Monotonicity of `multiDeg` with respect to the coordinatewise order on `Fin n →₀ ℕ`. -/
theorem multiDeg_le_of_le {α β : Fin n →₀ ℕ} (h : α ≤ β) : multiDeg α ≤ multiDeg β := by
  rw [multiDeg_eq_sum, multiDeg_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ h i

/-- Total degree of a difference `α - β` when `β ≤ α`. -/
theorem multiDeg_sub_of_le {α β : Fin n →₀ ℕ} (h : β ≤ α) :
    multiDeg (α - β) = multiDeg α - multiDeg β := by
  have hadd := multiDeg_add (α - β) β
  rw [tsub_add_cancel_of_le h] at hadd
  omega

/-- Strict monotonicity of `multiDeg` with respect to the strict coordinatewise order on
`Fin n →₀ ℕ`. -/
theorem multiDeg_lt_of_lt {α β : Fin n →₀ ℕ} (h : α < β) : multiDeg α < multiDeg β := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have hex : ∃ i : Fin n, α i < β i := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact le_antisymm (hle i) (hall i)
  obtain ⟨i, hi⟩ := hex
  rw [multiDeg_eq_sum, multiDeg_eq_sum]
  exact Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- The multi-index factorial $\alpha! = \prod_{i=1}^n (\alpha_i)!$ of `α : Fin n →₀ ℕ`. -/
@[nolint defsWithUnderscore]
def multiFactorial (α : Fin n →₀ ℕ) : ℕ :=
  ∏ i : Fin n, (α i).factorial

/-- Definitional expansion of `multiFactorial`. -/
theorem multiFactorial_def (α : Fin n →₀ ℕ) :
    multiFactorial α = ∏ i : Fin n, (α i).factorial := by rfl

@[simp, grind =]
theorem multiFactorial_zero : multiFactorial (0 : Fin n →₀ ℕ) = 1 := by
  simp [multiFactorial_def]

@[simp]
theorem multiFactorial_pos (α : Fin n →₀ ℕ) : 0 < multiFactorial α :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

@[simp]
theorem multiFactorial_ne_zero (α : Fin n →₀ ℕ) : multiFactorial α ≠ 0 :=
  (multiFactorial_pos α).ne'

@[simp, grind =]
theorem multiFactorial_single (i : Fin n) (k : ℕ) :
    multiFactorial (Finsupp.single i k) = k.factorial := by
  rw [multiFactorial_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `multiFactorial` expressed as a `Finsupp.prod`. -/
theorem multiFactorial_eq_finsupp_prod (α : Fin n →₀ ℕ) :
    multiFactorial α = α.prod fun _ k ↦ k.factorial := by
  rw [multiFactorial_def, Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero)]

/-- The multi-index binomial coefficient $\binom{\alpha}{\beta} = \prod_{i=1}^n
\binom{\alpha_i}{\beta_i}$ for `α β : Fin n →₀ ℕ`. -/
@[nolint defsWithUnderscore]
def multiChoose (α β : Fin n →₀ ℕ) : ℕ :=
  ∏ i : Fin n, Nat.choose (α i) (β i)

/-- Definitional expansion of `multiChoose`. -/
theorem multiChoose_def (α β : Fin n →₀ ℕ) :
    multiChoose α β = ∏ i : Fin n, Nat.choose (α i) (β i) := by rfl

@[simp, grind =]
theorem multiChoose_self (α : Fin n →₀ ℕ) : multiChoose α α = 1 := by
  simp [multiChoose_def]

@[simp, grind =]
theorem multiChoose_zero_right (α : Fin n →₀ ℕ) : multiChoose α 0 = 1 := by
  simp [multiChoose_def]

@[simp, grind =]
theorem multiChoose_zero_left (β : Fin n →₀ ℕ) :
    multiChoose 0 β = if β = 0 then 1 else 0 := by
  by_cases h : β = 0
  · subst h; simp
  · rw [ite_eq_right h, multiChoose_def]
    have hex : ∃ i : Fin n, β i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi))

/-- `multiChoose α β` vanishes unless `β ≤ α`. -/
theorem multiChoose_eq_zero_of_not_le {α β : Fin n →₀ ℕ} (h : ¬ β ≤ α) :
    multiChoose α β = 0 := by
  have hex : ∃ i : Fin n, α i < β i := by
    by_contra hall
    push Not at hall
    exact h hall
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- `multiChoose` expressed as a `Finsupp.prod`. -/
theorem multiChoose_eq_finsupp_prod (α β : Fin n →₀ ℕ) :
    multiChoose α β = β.prod fun i k ↦ Nat.choose (α i) k := by
  rw [multiChoose_def, Finsupp.prod_fintype _ _ (fun i ↦ Nat.choose_zero_right (α i))]

/-- Symmetry $\binom{\alpha}{\alpha - \beta} = \binom{\alpha}{\beta}$ when $\beta \le \alpha$. -/
theorem multiChoose_sub_self {α β : Fin n →₀ ℕ} (h : β ≤ α) :
    multiChoose α (α - β) = multiChoose α β := by
  rw [multiChoose_def, multiChoose_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finsupp.tsub_apply, Nat.choose_symm (h i)]

/-- Factorial identity for multi-index binomial coefficients:
$\binom{\alpha}{\beta}\,\beta!\,(\alpha - \beta)! = \alpha!$ whenever $\beta \le \alpha$. -/
theorem multiChoose_mul_multiFactorial {α β : Fin n →₀ ℕ} (h : β ≤ α) :
    multiChoose α β * multiFactorial β * multiFactorial (α - β) = multiFactorial α := by
  rw [multiChoose_def, multiFactorial_def, multiFactorial_def, multiFactorial_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finsupp.tsub_apply, Nat.choose_mul_factorial_mul_factorial (h i)]

/-- Multiplicative binomial identity: for $\gamma \le \beta$,
$\binom{\alpha}{\beta}\binom{\beta}{\gamma} =
\binom{\alpha}{\gamma}\binom{\alpha-\gamma}{\beta-\gamma}$. -/
theorem multiChoose_mul_multiChoose {α β γ : Fin n →₀ ℕ} (hγβ : γ ≤ β) :
    multiChoose α β * multiChoose β γ = multiChoose α γ * multiChoose (α - γ) (β - γ) := by
  rw [multiChoose_def, multiChoose_def, multiChoose_def, multiChoose_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finsupp.tsub_apply, Finsupp.tsub_apply]
    exact Nat.choose_mul (hγβ i)

/-- Alternating binomial sum over the order interval `Iic δ`: equals `1` if `δ = 0`, else `0`. -/
theorem sum_Iic_alternating_multiChoose {R : Type*} [CommRing R] (δ : Fin n →₀ ℕ) :
    ∑ η ∈ Finset.Iic δ, (-1 : R) ^ multiDeg η * (multiChoose δ η : R) =
      if δ = 0 then 1 else 0 := by
  have hprod :
      (∏ i : Fin n, ∑ k ∈ Finset.Iic (δ i), (-1 : R) ^ k * ((δ i).choose k : R)) =
        ∑ η ∈ Finset.Iic δ, (-1 : R) ^ multiDeg η * (multiChoose δ η : R) := by
    rw [Finset.prod_sum]
    refine Finset.sum_bij
      (fun f _ ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ f i (Finset.mem_univ i))) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_Iic]
      intro i
      have hfi := Finset.mem_pi.mp hf i (Finset.mem_univ i)
      simpa using Finset.mem_Iic.mp hfi
    · intro f₁ _ f₂ _ h
      funext i hi
      simpa using DFunLike.congr_fun h i
    · intro η hη
      refine ⟨fun i _ ↦ η i, Finset.mem_pi.mpr fun i _ ↦ ?_, ?_⟩
      · exact Finset.mem_Iic.mpr (Finset.mem_Iic.mp hη i)
      · ext i
        simp
    · intro f _
      rw [multiDeg_eq_sum, multiChoose_def, Nat.cast_prod, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      refine congrArg₂ (· * ·) ?_ ?_
      · congr 1
        rw [← Finset.sum_attach (s := Finset.univ)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      · rw [← Finset.prod_attach (s := Finset.univ)]
        exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hprod]
  have h1d : ∀ m : ℕ, (∑ k ∈ Finset.Iic m, (-1 : R) ^ k * (m.choose k : R)) =
      if m = 0 then 1 else 0 := fun m ↦ by
    have hrange : Finset.Iic m = Finset.range (m + 1) := by
      ext k; simp
    rw [hrange]
    have hz := Int.alternating_sum_range_choose (n := m)
    have hcast := congrArg (Int.cast (R := R)) hz
    push_cast at hcast
    simpa [Int.alternating_sum_range_choose, Nat.cast_choose] using hcast
  simp_rw [h1d]
  by_cases hδ : δ = 0
  · subst hδ
    simp
  · rw [ite_eq_right hδ]
    have hex : ∃ i : Fin n, δ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hδ (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Binomial (Möbius) inversion on the multi-index order lattice `Fin n →₀ ℕ`:
if $t_\alpha = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} c_\beta$ for all $\alpha$, then
$c_\alpha = \sum_{\beta \le \alpha} (-1)^{|\alpha| - |\beta|} \binom{\alpha}{\beta} t_\beta$. -/
theorem multiChoose_inversion {R : Type*} [CommRing R] {t c : (Fin n →₀ ℕ) → R}
    (ht : ∀ α, t α = ∑ β ∈ Finset.Iic α, (multiChoose α β : R) * c β) (α : Fin n →₀ ℕ) :
    c α = ∑ β ∈ Finset.Iic α,
      (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) * t β := by
  have hstep :
      (∑ β ∈ Finset.Iic α,
          (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) * t β) =
        ∑ γ ∈ Finset.Iic α, c γ *
          (∑ β ∈ Finset.Icc γ α,
            (-1 : R) ^ (multiDeg α - multiDeg β) *
              (multiChoose α β : R) * (multiChoose β γ : R)) := by
    simp_rw [ht, Finset.mul_sum]
    calc
      (∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic β,
          (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) *
            ((multiChoose β γ : R) * c γ))
        = ∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic α,
            if γ ≤ β then
              (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) *
                 ((multiChoose β γ : R) * c γ)
            else 0 := by
              refine Finset.sum_congr rfl fun β hβ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext γ
              simp only [Finset.mem_Iic, Finset.mem_filter]
              exact ⟨fun h ↦ ⟨h.trans (Finset.mem_Iic.mp hβ), h⟩, fun h ↦ h.2⟩
      _ = ∑ γ ∈ Finset.Iic α, ∑ β ∈ Finset.Iic α,
            if γ ≤ β then
              (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) *
                ((multiChoose β γ : R) * c γ)
            else 0 := Finset.sum_comm
      _ = ∑ γ ∈ Finset.Iic α, ∑ β ∈ Finset.Icc γ α,
            c γ * ((-1 : R) ^ (multiDeg α - multiDeg β) *
              (multiChoose α β : R) * (multiChoose β γ : R)) := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun β _ ↦ by ring
              ext β
              simp [Finset.mem_Icc, Finset.mem_Iic, and_comm]
  rw [hstep, Finset.sum_eq_single α]
  · simp
  · intro γ hγ hγα
    have hγle : γ ≤ α := Finset.mem_Iic.mp hγ
    have hδne : α - γ ≠ 0 := by
      intro h0
      exact hγα (le_antisymm hγle (tsub_eq_zero_iff_le.mp h0))
    have hinner :
        (∑ β ∈ Finset.Icc γ α,
            (-1 : R) ^ (multiDeg α - multiDeg β) *
              (multiChoose α β : R) * (multiChoose β γ : R)) =
          (multiChoose α γ : R) *
            ∑ η ∈ Finset.Iic (α - γ),
              (-1 : R) ^ multiDeg η * (multiChoose (α - γ) η : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun β _ ↦ α - β) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_Iic]
        have hγβ := (Finset.mem_Icc.mp hβ).1
        intro i
        simp only [Finsupp.tsub_apply]
        exact Nat.sub_le_sub_left (hγβ i) (α i)
      · intro β₁ hβ₁ β₂ hβ₂ h
        have h1 : β₁ ≤ α := (Finset.mem_Icc.mp hβ₁).2
        have h2 : β₂ ≤ α := (Finset.mem_Icc.mp hβ₂).2
        ext i
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.tsub_apply] at hi
        have h1i := h1 i
        have h2i := h2 i
        omega
      · intro η hη
        have hηle : η ≤ α - γ := Finset.mem_Iic.mp hη
        refine ⟨α - η, Finset.mem_Icc.mpr ⟨?_, tsub_le_self⟩, ?_⟩
        · intro i
          have h1 := hηle i
          have h2 := hγle i
          simp only [Finsupp.tsub_apply] at h1 ⊢
          omega
        · ext i
          have h1 := hηle i
          have h2 := hγle i
          simp only [Finsupp.tsub_apply] at h1 ⊢
          omega
      · intro β hβ
        obtain ⟨hγβ, hβα⟩ := Finset.mem_Icc.mp hβ
        have hsub : multiDeg (α - β) = multiDeg α - multiDeg β := multiDeg_sub_of_le hβα
        have hch : multiChoose α β * multiChoose β γ =
            multiChoose α γ * multiChoose (α - γ) (β - γ) := multiChoose_mul_multiChoose hγβ
        have hsym : multiChoose (α - γ) (α - β) = multiChoose (α - γ) (β - γ) := by
          have hβγ : β - γ ≤ α - γ := fun i ↦ by
            simp only [Finsupp.tsub_apply]; exact Nat.sub_le_sub_right (hβα i) (γ i)
          have hsubeq : (α - γ) - (β - γ) = α - β := by
            ext i
            have h1 := hγβ i
            have h2 := hβα i
            simp only [Finsupp.tsub_apply]
            omega
          rw [← hsubeq, multiChoose_sub_self hβγ]
        rw [hsub, hsym, mul_assoc, ← Nat.cast_mul, hch, Nat.cast_mul]
        ring
    rw [hinner, sum_Iic_alternating_multiChoose, ite_eq_right hδne, mul_zero, mul_zero]
  · intro hα
    exact absurd (Finset.mem_Iic.mpr le_rfl) hα

/-- Converse binomial (Möbius) inversion on `Fin n →₀ ℕ`:
if $c_\alpha = \sum_{\beta \le \alpha} (-1)^{|\alpha| - |\beta|} \binom{\alpha}{\beta} t_\beta$
for all $\alpha$, then $t_\alpha = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} c_\beta$. -/
theorem multiChoose_inversion_symm {R : Type*} [CommRing R] {t c : (Fin n →₀ ℕ) → R}
    (hc : ∀ α, c α = ∑ β ∈ Finset.Iic α,
      (-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) * t β) (α : Fin n →₀ ℕ) :
    t α = ∑ β ∈ Finset.Iic α, (multiChoose α β : R) * c β := by
  let t' : (Fin n →₀ ℕ) → R := fun β ↦ (-1 : R) ^ multiDeg β * t β
  let c' : (Fin n →₀ ℕ) → R := fun β ↦ (-1 : R) ^ multiDeg β * c β
  have hc' : ∀ γ, c' γ = ∑ β ∈ Finset.Iic γ, (multiChoose γ β : R) * t' β := fun γ ↦ by
    simp only [c', t', hc γ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hle : multiDeg β ≤ multiDeg γ := multiDeg_le_of_le (Finset.mem_Iic.mp hβ)
    have hpow : (-1 : R) ^ multiDeg γ * (-1 : R) ^ (multiDeg γ - multiDeg β) =
        (-1 : R) ^ multiDeg β := by
      rw [← pow_add]
      have heq : multiDeg γ + (multiDeg γ - multiDeg β) = 2 * (multiDeg γ - multiDeg β) +
          multiDeg β := by omega
      rw [heq, pow_add, pow_mul]
      simp
    calc
      (-1 : R) ^ multiDeg γ *
          ((-1 : R) ^ (multiDeg γ - multiDeg β) * (multiChoose γ β : R) * t β)
        = ((-1 : R) ^ multiDeg γ * (-1 : R) ^ (multiDeg γ - multiDeg β)) *
            (multiChoose γ β : R) * t β := by ring
      _ = (-1 : R) ^ multiDeg β * (multiChoose γ β : R) * t β := by rw [hpow]
      _ = (multiChoose γ β : R) * ((-1 : R) ^ multiDeg β * t β) := by ring
  have hinv := multiChoose_inversion hc' α
  have hmul : (-1 : R) ^ multiDeg α * t' α = t α := by
    simp only [t', ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [← hmul, hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hle : multiDeg β ≤ multiDeg α := multiDeg_le_of_le (Finset.mem_Iic.mp hβ)
  have hpow : (-1 : R) ^ multiDeg α * (-1 : R) ^ (multiDeg α - multiDeg β) *
      (-1 : R) ^ multiDeg β = 1 := by
    rw [← pow_add, ← pow_add]
    have heq : multiDeg α + (multiDeg α - multiDeg β) + multiDeg β = 2 * multiDeg α := by omega
    rw [heq, pow_mul]
    simp
  calc
    (-1 : R) ^ multiDeg α *
        ((-1 : R) ^ (multiDeg α - multiDeg β) * (multiChoose α β : R) *
          ((-1 : R) ^ multiDeg β * c β))
      = ((-1 : R) ^ multiDeg α * (-1 : R) ^ (multiDeg α - multiDeg β) *
          (-1 : R) ^ multiDeg β) * (multiChoose α β : R) * c β := by ring
    _ = (multiChoose α β : R) * c β := by rw [hpow, one_mul]

/-- The finite set of all multi-indices `α : Fin n →₀ ℕ` with total degree `multiDeg α ≤ d`. -/
@[nolint defsWithUnderscore]
noncomputable def multiIndexLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ d))).filter
    fun α ↦ multiDeg α ≤ d

/-- Definitional expansion of `multiIndexLe`. -/
theorem multiIndexLe_def (n d : ℕ) :
    multiIndexLe n d =
      (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ d))).filter
        fun α ↦ multiDeg α ≤ d := by rfl

@[simp, grind =]
theorem mem_multiIndexLe {n d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ multiIndexLe n d ↔ multiDeg α ≤ d := by
  rw [multiIndexLe_def, Finset.mem_filter, Finset.mem_Iic]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun i ↦ ?_, h⟩
    have hev : (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ d)) i = d := by
      simp
    rw [hev]
    calc
      α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = multiDeg α := (multiDeg_eq_sum α).symm
      _ ≤ d := h

/-- Monotonicity of `multiIndexLe` in the degree bound `d`. -/
theorem multiIndexLe_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    multiIndexLe n d₁ ⊆ multiIndexLe n d₂ := fun _ hα ↦
  mem_multiIndexLe.mpr ((mem_multiIndexLe.mp hα).trans h)

@[simp, grind =]
theorem multiIndexLe_zero (n : ℕ) : multiIndexLe n 0 = {0} := by
  ext α
  simp

/-- Every `β ≤ α` belongs to `multiIndexLe n d` when `multiDeg α ≤ d`. -/
theorem Iic_subset_multiIndexLe {n d : ℕ} {α : Fin n →₀ ℕ} (h : multiDeg α ≤ d) :
    Finset.Iic α ⊆ multiIndexLe n d := fun _ hβ ↦
  mem_multiIndexLe.mpr ((multiDeg_le_of_le (Finset.mem_Iic.mp hβ)).trans h)

end MultiIndex

/-! ### 2. Iterated Partial Derivatives and Multivariate Taylor Formula -/

section IterPDeriv

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The iterated partial derivative $\partial^\alpha = \prod_{i=1}^n \partial_i^{\alpha_i}$
on `MvPolynomial (Fin n) R`, defined via the Hasse derivative as
$\alpha! \cdot \mathrm{hasseDeriv}\,\alpha$. -/
@[nolint defsWithUnderscore]
noncomputable def iterPDeriv (α : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R :=
  multiFactorial α • hasseDeriv α

/-- Definitional expansion of `iterPDeriv`. -/
theorem iterPDeriv_def (α : Fin n →₀ ℕ) :
    iterPDeriv (R := R) α = multiFactorial α • hasseDeriv α := by rfl

@[simp, grind =]
theorem iterPDeriv_zero :
    iterPDeriv (R := R) (0 : Fin n →₀ ℕ) = LinearMap.id := by
  rw [iterPDeriv_def, multiFactorial_zero, one_smul, hasseDeriv_zero]

@[simp, grind =]
theorem iterPDeriv_single (i : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) R) :
    iterPDeriv (Finsupp.single i k) p = ((pderiv i).toLinearMap ^ k) p := by
  rw [iterPDeriv_def, multiFactorial_single, LinearMap.smul_apply,
    factorial_smul_hasseDeriv_single]
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_apply_eq_comp, ih]
    rfl

/-- First partial derivative `iterPDeriv (Finsupp.single i 1)` equals `pderiv i`. -/
@[grind =]
theorem iterPDeriv_single_one (i : Fin n) (p : MvPolynomial (Fin n) R) :
    iterPDeriv (Finsupp.single i 1) p = pderiv i p := by
  rw [iterPDeriv_single, pow_one]
  rfl

@[simp, grind =]
theorem iterPDeriv_add (α β : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    iterPDeriv (α + β) p = iterPDeriv α (iterPDeriv β p) := by
  have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) α β) p
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  have hcomb : multiFactorial (α + β) =
      multiFactorial α * (multiFactorial β * α.prod fun j k ↦ (k + β j).choose k) := by
    have hch : (α.prod fun j k ↦ (k + β j).choose k) = multiChoose (α + β) α := by
      rw [multiChoose_eq_finsupp_prod]
      exact Finsupp.prod_congr fun j _ ↦ by simp
    rw [hch]
    have h := multiChoose_mul_multiFactorial (α := α + β) (β := α) le_self_add
    rw [add_tsub_cancel_left] at h
    calc
      multiFactorial (α + β) = multiChoose (α + β) α * multiFactorial α * multiFactorial β :=
        h.symm
      _ = multiFactorial α * (multiFactorial β * multiChoose (α + β) α) := by ring
  rw [iterPDeriv_def, iterPDeriv_def, iterPDeriv_def]
  simp only [LinearMap.smul_apply, map_nsmul, hcomp, smul_smul, hcomb]
  congr 1
  ring

/-- Iterated partial derivatives commute on polynomials. -/
theorem iterPDeriv_comm (α β : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    iterPDeriv α (iterPDeriv β p) = iterPDeriv β (iterPDeriv α p) := by
  rw [← iterPDeriv_add, add_comm, iterPDeriv_add]

@[simp, grind =]
theorem iterPDeriv_monomial (α β : Fin n →₀ ℕ) (a : R) :
    iterPDeriv α (monomial β a) =
      if α ≤ β then
        monomial (β - α) (((multiChoose β α * multiFactorial α : ℕ) : R) * a)
      else 0 := by
  rw [iterPDeriv_def, LinearMap.smul_apply, hasseDeriv_monomial, smul_monomial]
  rw [← multiChoose_eq_finsupp_prod]
  by_cases h : α ≤ β
  · rw [ite_eq_left h, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_mul]
    congr 1
    ring
  · rw [ite_eq_right h, multiChoose_eq_zero_of_not_le h]
    simp

/-- Evaluating `iterPDeriv α` on a matching monomial `monomial α a`. -/
@[grind =]
theorem iterPDeriv_monomial_self (α : Fin n →₀ ℕ) (a : R) :
    iterPDeriv α (monomial α a) = C ((multiFactorial α : R) * a) := by
  rw [iterPDeriv_monomial, ite_eq_left le_rfl, tsub_self, multiChoose_self, one_mul,
    monomial_zero']

/-- Evaluating `iterPDeriv α` on the unit monomial `monomial α 1`. -/
@[grind =]
theorem iterPDeriv_monomial_one_self (α : Fin n →₀ ℕ) :
    iterPDeriv α (monomial α (1 : R)) = C (multiFactorial α : R) := by
  rw [iterPDeriv_monomial_self, mul_one]

/-- `iterPDeriv α` annihilates `monomial β a` when `¬ α ≤ β`. -/
theorem iterPDeriv_monomial_of_not_le {α β : Fin n →₀ ℕ} (h : ¬ α ≤ β) (a : R) :
    iterPDeriv α (monomial β a) = 0 := by
  rw [iterPDeriv_monomial, ite_eq_right h]

/-- Formula for the `β`-th coefficient of `iterPDeriv α p`. -/
theorem coeff_iterPDeriv (α β : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    (iterPDeriv α p).coeff β =
      ((multiChoose (β + α) α * multiFactorial α : ℕ) : R) * p.coeff (β + α) := by
  rw [iterPDeriv_def, LinearMap.smul_apply, MvPolynomial.coeff_smul, hasseDeriv_coeff,
    nsmul_eq_mul]
  have hch : (α.prod fun j k ↦ (β j + k).choose k) = multiChoose (β + α) α := by
    rw [multiChoose_eq_finsupp_prod]
    exact Finsupp.prod_congr fun j _ ↦ by simp
  rw [hch, Nat.cast_mul]
  ring

/-- Any nonzero iterated partial derivative annihilates constant polynomials. -/
theorem iterPDeriv_C {α : Fin n →₀ ℕ} (hα : α ≠ 0) (a : R) :
    iterPDeriv α (C a) = 0 := by
  rw [iterPDeriv_def, LinearMap.smul_apply, hasseDeriv_C hα, smul_zero]

/-- `iterPDeriv α p` vanishes whenever `p.totalDegree < multiDeg α`. -/
theorem iterPDeriv_eq_zero_of_totalDegree_lt {α : Fin n →₀ ℕ} {p : MvPolynomial (Fin n) R}
    (h : p.totalDegree < multiDeg α) : iterPDeriv α p = 0 := by
  ext β
  rw [coeff_iterPDeriv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hzero : p.coeff (β + α) = 0 := by
    by_contra hne
    have hmem : β + α ∈ p.support := mem_support_iff.mpr hne
    have hle : (β + α).sum (fun _ e ↦ e) ≤ p.totalDegree := by
      rw [totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    have hdeg : multiDeg α ≤ (β + α).sum (fun _ e ↦ e) := by
      change multiDeg α ≤ multiDeg (β + α)
      rw [multiDeg_add]
      exact Nat.le_add_left _ _
    omega
  rw [hzero, mul_zero]

/-- Total-degree bound for `iterPDeriv α p`. -/
theorem totalDegree_iterPDeriv_le (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    (iterPDeriv α p).totalDegree ≤ p.totalDegree - multiDeg α := by
  rw [totalDegree]
  refine Finset.sup_le fun β hβ ↦ ?_
  rw [mem_support_iff, coeff_iterPDeriv] at hβ
  have hp : p.coeff (β + α) ≠ 0 := right_ne_zero_of_mul hβ
  have hle : (β + α).sum (fun _ e ↦ e) ≤ p.totalDegree := by
    rw [totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) (mem_support_iff.mpr hp)
  have hsum : (β + α).sum (fun _ e ↦ e) = (β.sum fun _ e ↦ e) + multiDeg α := by
    change multiDeg (β + α) = multiDeg β + multiDeg α
    exact multiDeg_add β α
  omega

/-- Multivariate Leibniz rule for `iterPDeriv`:
$\partial^\alpha(pq) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} \partial^\beta p \cdot
\partial^{\alpha - \beta} q$. -/
theorem iterPDeriv_mul (α : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) R) :
    iterPDeriv α (p * q) =
      ∑ β ∈ Finset.Iic α, (multiChoose α β : R) •
        (iterPDeriv β p * iterPDeriv (α - β) q) := by
  rw [iterPDeriv_def, LinearMap.smul_apply, hasseDeriv_mul, Finset.smul_sum]
  refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Iic]
    rw [Finset.mem_antidiagonal] at hx
    rw [← hx]
    exact le_self_add
  · intro x₁ hx₁ x₂ hx₂ h
    rw [Finset.mem_antidiagonal] at hx₁ hx₂
    exact Prod.ext h (by
      have : x₁.1 + x₁.2 = x₁.1 + x₂.2 := by rw [hx₁, ← hx₂, h]
      exact add_left_cancel this)
  · intro β hβ
    have hβα : β ≤ α := Finset.mem_Iic.mp hβ
    exact ⟨(β, α - β), Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hβα), rfl⟩
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx
    have hsub : α - x.1 = x.2 := by rw [← hx, add_tsub_cancel_left]
    have hle : x.1 ≤ α := by rw [← hx]; exact le_self_add
    rw [hsub, iterPDeriv_def, iterPDeriv_def]
    simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← Nat.cast_mul]
    congr 2
    have h := multiChoose_mul_multiFactorial hle
    rw [hsub] at h
    calc
      multiFactorial α = multiChoose α x.1 * multiFactorial x.1 * multiFactorial x.2 := h.symm
      _ = multiChoose α x.1 * (multiFactorial x.2 * multiFactorial x.1) := by ring

end IterPDeriv

section Taylor

variable {n : ℕ}

/-- Multivariate polynomial Taylor expansion in terms of `iterPDeriv` and `multiFactorial`:
$p(x + y) = \sum_{|\alpha| \le \deg p} \frac{(\partial^\alpha p)(y)}{\alpha!} x^\alpha$. -/
theorem eval_add_eq_sum_iterPDeriv (p : MvPolynomial (Fin n) ℝ) (x y : Fin n → ℝ) :
    eval (x + y) p =
      ∑ α ∈ multiIndexLe n p.totalDegree,
        (eval y (iterPDeriv α p) / (multiFactorial α : ℝ)) * (∏ i : Fin n, (x i) ^ (α i)) := by
  rw [add_comm x y, eval_add_eq_finsum_hasseDeriv]
  rw [finsum_eq_sum_of_support_subset (s := multiIndexLe n p.totalDegree)]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hiter : eval y (iterPDeriv α p) =
        (multiFactorial α : ℝ) * eval y (hasseDeriv α p) := by
      rw [iterPDeriv_def, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul]
    have hne : (multiFactorial α : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    rw [hiter, mul_div_cancel_left₀ _ hne, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  · intro α hα
    rw [Function.mem_support] at hα
    rw [Finset.mem_coe, mem_multiIndexLe]
    by_contra hlt
    push Not at hlt
    have h0 : iterPDeriv α p = 0 := iterPDeriv_eq_zero_of_totalDegree_lt hlt
    have h0' : (multiFactorial α : ℝ) * eval y (hasseDeriv α p) = 0 := by
      have := congrArg (eval y) h0
      rw [iterPDeriv_def, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul, map_zero] at this
      exact this
    have hne : (multiFactorial α : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    have hev : eval y (hasseDeriv α p) = 0 := (mul_eq_zero.mp h0').resolve_left hne
    exact hα (by simp [hev])

/-- Evaluation of `iterPDeriv α` on the shifted monomial $\prod_i (X_i - y_i)^{\beta_i}$ at $y$:
equals $\beta!$ when $\alpha = \beta$ and $0$ otherwise. -/
theorem eval_iterPDeriv_shifted_monomial (α β : Fin n →₀ ℕ) (y : Fin n → ℝ) :
    eval y (iterPDeriv α (∏ i : Fin n, (X i - C (y i)) ^ (β i))) =
      if α = β then (multiFactorial β : ℝ) else 0 := by
  let f : MvPolynomial (Fin n) ℝ := ∏ i : Fin n, (X i - C (y i)) ^ (β i)
  have htaylor : taylor y f = monomial β (1 : ℝ) := by
    simp only [f, map_prod, map_pow, map_sub, taylor_X, taylor_C]
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [add_sub_cancel_right]
  have hcoeff := coeff_taylor y α f
  rw [htaylor, coeff_monomial] at hcoeff
  have hiter : eval y (iterPDeriv α f) = (multiFactorial α : ℝ) * eval y (hasseDeriv α f) := by
    rw [iterPDeriv_def, LinearMap.smul_apply, map_nsmul, nsmul_eq_mul]
  rw [hiter, ← hcoeff]
  by_cases h : α = β
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

end Taylor

end Papers.arxiv_2602_10926
