module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding and Junfeng Li, "An AI Proof of 18-Variable Undecidability for
   Diophantine Equations over Z[i]", arXiv:2606.12776 (2026-06-11),
   https://arxiv.org/abs/2606.12776. Copyright (c) 2026 Yuchen Ding and Junfeng Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode at
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Sec. 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumberTheory.Diophantine.FixedUnknowns

/-!
# Auxiliary Facts for 18-Variable Undecidability over $\mathbb{Z}[i]$

Section 2 of Yuchen Ding and Junfeng Li, *An AI Proof of 18-Variable Undecidability for
Diophantine Equations over $\mathbb Z[i]$* (`arXiv:2606.12776`), exporting the algebraic
reductions over `GaussianInt` ($\mathbb{Z}[i]$), Sun's fixed-variable representation theorem over
$\mathbb{Z}$, and the one-variable nonzero-divisibility gadget `(2 * R + 1) * (3 * R + 1)`.

## Main declarations

- `Papers.arxiv_2606_12776.isSquare_iff_exists_sq`,
  `Papers.arxiv_2606_12776.conjunction_eq_zero_iff`,
  `Papers.arxiv_2606_12776.combineEqListGaussianInt`,
  `Papers.arxiv_2606_12776.eval_combineEqListGaussianInt_eq_zero_iff`,
  `Papers.arxiv_2606_12776.exists_combineEq_gaussianInt_system`,
  `Papers.arxiv_2606_12776.aeval_combineEqList_int_system_iff` (conjunction over
  $\mathbb{Z}[i]$ and finite-system combination with $\mathbb{Z}[i]$ or $\mathbb{Z}$
  coefficients).
- `Papers.arxiv_2606_12776.combining_squares_dvd_iff` (combining two square conditions and one
  divisibility condition via `GaussianInt.combineSquaresDvdPoly`).
- `Papers.arxiv_2606_12776.integer_test_iff`,
  `Papers.arxiv_2606_12776.exists_int_witness_of_isInt` (Diophantine integer test in
  $\mathbb{Z}[i]$ with rational-integer witness option).
- `Papers.arxiv_2606_12776.rationality_criterion` (Matiyasevič–Sun rationality criterion over
  $\mathbb{Q}(i)$).
- `Papers.arxiv_2606_12776.sun_fixed_variable_input` (Sun's $10$-unknown Diophantine input with
  one nonzero variable).
- `Papers.arxiv_2606_12776.nonzeroDivGadget_ne_zero`,
  `Papers.arxiv_2606_12776.exists_dvd_nonzeroDivGadget_int_and_gaussianInt` (one-variable
  nonzero-divisibility gadget $Q(R) = (2 R + 1)(3 R + 1)$).

## Source correspondence

- `zi18.tex`, Section 2 (`Auxiliary facts`):
  - `\label{lem:conjunction}`: `Papers.arxiv_2606_12776.conjunction_eq_zero_iff`,
    `Papers.arxiv_2606_12776.combineEqListGaussianInt`,
    `Papers.arxiv_2606_12776.eval_combineEqListGaussianInt_eq_zero_iff`,
    `Papers.arxiv_2606_12776.exists_combineEq_gaussianInt_system`,
    `Papers.arxiv_2606_12776.aeval_combineEqList_int_system_iff`.
  - `\label{lem:combining}`: `Papers.arxiv_2606_12776.combining_squares_dvd_iff`.
  - `\label{lem:integer-test}`, `\label{eq:int-test-one}`, `\label{eq:int-test-two}`:
    `Papers.arxiv_2606_12776.integer_test_iff`,
    `Papers.arxiv_2606_12776.exists_int_witness_of_isInt`.
  - `\label{lem:rationality}`: `Papers.arxiv_2606_12776.rationality_criterion`.
  - `\label{eq:sun}`: `Papers.arxiv_2606_12776.sun_fixed_variable_input`.
  - `\label{lem:gadget}`: `Papers.arxiv_2606_12776.nonzeroDivGadget_ne_zero`,
    `Papers.arxiv_2606_12776.exists_dvd_nonzeroDivGadget_int_and_gaussianInt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_12776

/-! ### Conjunction over $\mathbb{Z}[i]$ and finite-system combination -/

/-- A Gaussian integer `z` satisfies `IsSquare z` if and only if `z = ξ ^ 2` for some
`ξ : GaussianInt`. -/
theorem isSquare_iff_exists_sq (z : GaussianInt) :
    IsSquare z ↔ ∃ ξ : GaussianInt, z = ξ ^ 2 := by
  simp only [IsSquare, sq]

/-- Conjunction over `GaussianInt`: `X = 0 ∧ Y = 0 ↔ X ^ 2 + 2 * Y ^ 2 = 0`. -/
theorem conjunction_eq_zero_iff (X Y : GaussianInt) :
    X = 0 ∧ Y = 0 ↔ X ^ 2 + 2 * Y ^ 2 = 0 :=
  (GaussianInt.sq_add_two_mul_sq_eq_zero_iff X Y).symm

/-- Recursively combine a finite list of `GaussianInt`-coefficient multivariate polynomials via
`P ^ 2 + 2 * Q ^ 2` without introducing new variables. -/
noncomputable def combineEqListGaussianInt {σ : Type*} :
    List (MvPolynomial σ GaussianInt) → MvPolynomial σ GaussianInt
  | [] => 0
  | [p] => p
  | p :: q :: qs => p ^ 2 + 2 * combineEqListGaussianInt (q :: qs) ^ 2

/-- Structural recursion unfolding of `combineEqListGaussianInt`. -/
theorem combineEqListGaussianInt_def {σ : Type*} (ps : List (MvPolynomial σ GaussianInt)) :
    combineEqListGaussianInt ps =
      match ps with
      | [] => 0
      | [p] => p
      | p :: q :: qs => p ^ 2 + 2 * combineEqListGaussianInt (q :: qs) ^ 2 := by
  rcases ps with _ | ⟨p, _ | ⟨q, qs⟩⟩ <;> rfl

/-- `combineEqListGaussianInt` vanishes at `[]`. -/
@[simp, grind =]
theorem combineEqListGaussianInt_nil {σ : Type*} :
    combineEqListGaussianInt ([] : List (MvPolynomial σ GaussianInt)) = 0 :=
  rfl

/-- `combineEqListGaussianInt` on a singleton `[p]` is `p`. -/
@[simp, grind =]
theorem combineEqListGaussianInt_singleton {σ : Type*} (p : MvPolynomial σ GaussianInt) :
    combineEqListGaussianInt [p] = p :=
  rfl

/-- `combineEqListGaussianInt` combines `p :: q :: qs` via `p ^ 2 + 2 * (...) ^ 2`. -/
@[simp, grind =]
theorem combineEqListGaussianInt_cons_cons {σ : Type*} (p q : MvPolynomial σ GaussianInt)
    (qs : List (MvPolynomial σ GaussianInt)) :
    combineEqListGaussianInt (p :: q :: qs) =
      p ^ 2 + 2 * combineEqListGaussianInt (q :: qs) ^ 2 :=
  rfl

/-- Vanishing of `combineEqListGaussianInt ps` over `GaussianInt` is equivalent to simultaneous
vanishing of every polynomial in `ps`. -/
theorem eval_combineEqListGaussianInt_eq_zero_iff {σ : Type*} (x : σ → GaussianInt)
    (ps : List (MvPolynomial σ GaussianInt)) :
    MvPolynomial.eval x (combineEqListGaussianInt ps) = 0 ↔
      ∀ p ∈ ps, MvPolynomial.eval x p = 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases ps with _ | ⟨q, qs⟩
    · simp
    · rw [combineEqListGaussianInt_cons_cons]
      simp only [map_add, map_pow, map_mul, map_ofNat]
      rw [← conjunction_eq_zero_iff, ih]
      simp

/-- Any finite list of polynomial equations over `GaussianInt` can be combined into a single
polynomial equation over `GaussianInt` without adding new variables. -/
theorem exists_combineEq_gaussianInt_system {σ : Type*} (ps : List (MvPolynomial σ GaussianInt)) :
    ∃ F : MvPolynomial σ GaussianInt, ∀ x : σ → GaussianInt,
      MvPolynomial.eval x F = 0 ↔ ∀ p ∈ ps, MvPolynomial.eval x p = 0 :=
  ⟨combineEqListGaussianInt ps, fun x ↦ eval_combineEqListGaussianInt_eq_zero_iff x ps⟩

/-- Any finite list of polynomial equations with integer coefficients combines via
`MvPolynomial.combineEqList` into a single integer-coefficient polynomial with the same zero locus
over `GaussianInt`. -/
theorem aeval_combineEqList_int_system_iff {σ : Type*} (ps : List (MvPolynomial σ ℤ))
    (x : σ → GaussianInt) :
    MvPolynomial.aeval x (MvPolynomial.combineEqList ps) = 0 ↔
      ∀ p ∈ ps, MvPolynomial.aeval x p = 0 :=
  MvPolynomial.aeval_combineEqList_eq_zero_iff_gaussianInt x ps

/-! ### Combining squares and divisibility, integer test, rationality, Sun input, and gadget -/

/-- Combining two square conditions and one divisibility condition in `GaussianInt` via
`GaussianInt.combineSquaresDvdPoly`. -/
theorem combining_squares_dvd_iff {A₁ A₂ S T : GaussianInt} (hA : A₁ ≠ A₂) (hS : S ≠ 0) :
    IsSquare A₁ ∧ IsSquare A₂ ∧ S ∣ T ↔
      ∃ M : GaussianInt, GaussianInt.combineSquaresDvdPoly A₁ A₂ S T M = 0 :=
  GaussianInt.exists_combineSquaresDvdPoly_eq_zero_iff hA hS

/-- Diophantine integer test in `GaussianInt`: `U.IsInt` holds if and only if there exist
`V, X, Y : GaussianInt` with `V ≠ 0`, `GaussianInt.intTestEq U V Y = 0`, and
`IsSquare (GaussianInt.intTestSq U X Y)`. -/
theorem integer_test_iff (U : GaussianInt) :
    U.IsInt ↔
      ∃ V X Y : GaussianInt,
        V ≠ 0 ∧ GaussianInt.intTestEq U V Y = 0 ∧ IsSquare (GaussianInt.intTestSq U X Y) :=
  GaussianInt.isInt_iff_exists_intTest U

/-- Moreover clause of the integer test: when `U.IsInt`, the witnesses `V, X, Y` (together with a
square root `W` of `GaussianInt.intTestSq U X Y`) can be chosen in `ℤ`. -/
theorem exists_int_witness_of_isInt {U : GaussianInt} (hU : U.IsInt) :
    ∃ V X Y : ℤ,
      V ≠ 0 ∧ GaussianInt.intTestEq U V Y = 0 ∧ IsSquare (GaussianInt.intTestSq U X Y) := by
  obtain ⟨V, X, Y, W, hV, hE, hW⟩ := GaussianInt.exists_int_intTest_of_isInt hU
  exact ⟨V, X, Y, hV, hE, ⟨W, by simpa [sq] using hW⟩⟩

/-- Matiyasevič–Sun rationality criterion over `ℚ(i)`: for `x : Fin n → GaussianInt`,
`GaussianInt.msRatioSum x` lies in `ℚ` (as a subfield of `ℂ`) if and only if every `x k` lies
in `ℤ`. -/
theorem rationality_criterion {n : ℕ} (x : Fin n → GaussianInt) :
    GaussianInt.msRatioSum x ∈ Set.range ((↑) : ℚ → ℂ) ↔ ∀ k : Fin n, (x k).IsInt :=
  GaussianInt.msRatioSum_mem_ratCast_iff x

/-- Sun's fixed-variable form of Matiyasevič's theorem over `ℤ`: there exist a computably
enumerable yet noncomputable set `A ⊆ ℕ` and a polynomial
`P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ` such that `a ∈ A` if and only if `P(a, z₀, …, z₉) = 0`
has an integer solution with `z 9 ≠ 0`. -/
theorem sun_fixed_variable_input :
    ∃ (A : Set ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin 10) ℤ),
      REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧ ∀ a : ℕ,
        a ∈ A ↔ ∃ z : Fin 10 → ℤ, MvPolynomial.eval (Sum.elim ![(a : ℤ)] z) P = 0 ∧ z 9 ≠ 0 :=
  PaperLib.MvPolynomial.exists_noncomputable_rePred_fixedVar_ten_int_nonzero

/-- The one-variable gadget `GaussianInt.nonzeroDivGadget R = (2 * R + 1) * (3 * R + 1)` never
vanishes on `GaussianInt`. -/
theorem nonzeroDivGadget_ne_zero (R : GaussianInt) :
    GaussianInt.nonzeroDivGadget R ≠ 0 :=
  GaussianInt.nonzeroDivGadget_ne_zero R

/-- For every nonzero rational integer `n : ℤ`, there exists `R : ℤ` dividing
`(2 * R + 1) * (3 * R + 1)` in `ℤ`, and hence `(n : GaussianInt)` divides
`GaussianInt.nonzeroDivGadget (R : GaussianInt)` in `GaussianInt`. -/
theorem exists_dvd_nonzeroDivGadget_int_and_gaussianInt {n : ℤ} (hn : n ≠ 0) :
    ∃ R : ℤ,
      n ∣ (2 * R + 1) * (3 * R + 1) ∧
        (n : GaussianInt) ∣ GaussianInt.nonzeroDivGadget (R : GaussianInt) := by
  obtain ⟨R, k, hk⟩ := Int.exists_dvd_nonzeroDivGadget hn
  refine ⟨R, ⟨k, hk⟩, ⟨(k : GaussianInt), ?_⟩⟩
  rw [GaussianInt.nonzeroDivGadget_def]
  exact_mod_cast hk

end Papers.arxiv_2606_12776

end
