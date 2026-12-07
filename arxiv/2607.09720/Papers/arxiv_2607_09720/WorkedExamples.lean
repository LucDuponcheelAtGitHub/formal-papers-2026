module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan D. Djordjevic, Nebojsa C. Dincic,
   Mihailo Djuric, "Commutator-based Solutions to $AXA = XAX$ when $A^n = tA^2$",
   arXiv:2607.09720, https://arxiv.org/abs/2607.09720. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09720.CoupledSystem
public import Papers.arxiv_2607_09720.InvertibleEquations
public import Papers.arxiv_2607_09720.NilpotentYangBaxter

/-!
# Worked Examples for Inhomogeneous and Commutator-Constrained Yang–Baxter Equations

This module formalizes Section 6 of Djordjević, Dinčić, and Djurić, `arXiv:2607.09720`:
1. Complete consistency and parametric solution analysis of the `3 × 3` inhomogeneous
   Yang–Baxter-like matrix equation `ex1A₁ * X * ex1A₁ - X * ex1A₁ * X = B` for
   `ex1A₁ = J₂(0) ⊕ J₁(0)` in both the generic branch `B 1 0 ≠ 0` and the singular
   rank-at-most-one branch `B 1 0 = 0`.
2. Complete end-to-end solution of the `5 × 5` commutator-constrained homogeneous Yang–Baxter-like
   matrix equation for `A = diag(J₂(0), J₁(0), i, -i)` (`A ^ 4 = (-1 : ℂ) • A ^ 2`) and the
   prescribed anti-diagonal block commutator `Y`, both on `Fin 3 ⊕ Fin 2` and on `Fin 5` via
   `finSumFinEquiv`.

## Main declarations

* `Papers.arxiv_2607_09720.ex3_inhom_eq_iff`, `Papers.arxiv_2607_09720.ex3S`,
  `Papers.arxiv_2607_09720.ex3_caseA_consistent_iff`,
  `Papers.arxiv_2607_09720.ex3_caseA_sol_iff`,
  `Papers.arxiv_2607_09720.ex3_caseB_consistent_iff`,
  `Papers.arxiv_2607_09720.ex3_caseB_sol_iff`: nine-equation entrywise characterization,
  consistency conditions, and full solution parameterizations for `inhomYbmeSolSet ex1A₁ B`.
* `Papers.arxiv_2607_09720.ex4A₁`, `Papers.arxiv_2607_09720.ex4A₂`,
  `Papers.arxiv_2607_09720.ex4A`, `Papers.arxiv_2607_09720.ex4Y₂`,
  `Papers.arxiv_2607_09720.ex4Y₃`, `Papers.arxiv_2607_09720.ex4Y`,
  `Papers.arxiv_2607_09720.ex4AFin5`, `Papers.arxiv_2607_09720.ex4YFin5`: the `5 × 5`
  square-cyclic matrix `A` and commutator matrix `Y` in `Fin 3 ⊕ Fin 2` and `Fin 5` coordinates.
* `Papers.arxiv_2607_09720.ex4A_pow_four`, `Papers.arxiv_2607_09720.ex4_hatY₂`,
  `Papers.arxiv_2607_09720.ex4_hatY₃`, `Papers.arxiv_2607_09720.ex4_syl_X₁_iff`,
  `Papers.arxiv_2607_09720.ex4_syl_X₄_iff`, `Papers.arxiv_2607_09720.ex4_commutator_eq_iff`,
  `Papers.arxiv_2607_09720.ex4_coupledRhs_eq_zero`, `Papers.arxiv_2607_09720.ex4_coupled_iff`,
  `Papers.arxiv_2607_09720.ex4_hatY₂_mul_A₂_mul_hatY₃`,
  `Papers.arxiv_2607_09720.ex4_innerInverse_step`, `Papers.arxiv_2607_09720.ex4_inhom_X₁_iff`,
  `Papers.arxiv_2607_09720.ex4_hom_X₄_iff`, `Papers.arxiv_2607_09720.ex4_main_iff`,
  `Papers.arxiv_2607_09720.ex4_main_fin5_iff`: intermediate block steps and final four-parameter
  solution family for `commutatorSolSet ex4A ex4Y` and `commutatorSolSet ex4AFin5 ex4YFin5`.

## Source correspondence

* `Djordjevic_Dincic_Djuric-Manuscript.tex`:
  - Section 6, Example 6.1 (L1357–1458, Eqs. (92)–(99)):
    `ex3_inhom_eq_iff`, `ex3S`, `ex3_caseA_consistent_iff`, `ex3_caseA_sol_iff`,
    `ex3_caseB_consistent_iff`, `ex3_caseB_sol_iff`.
  - Section 6, Example 6.2 (L1460–1616):
    `ex4A₁`, `ex4A₂`, `ex4A`, `ex4Y₂`, `ex4Y₃`, `ex4Y`, `ex4AFin5`, `ex4YFin5`,
    `ex4A_pow_four`, `ex4A_fin5_pow_four`, `ex4_hatY₂`, `ex4_hatY₃`, `ex4_syl_X₁_iff`,
    `ex4_syl_X₄_iff`, `ex4_commutator_eq_iff`, `ex4_coupledRhs_eq_zero`, `ex4_coupled_iff`,
    `ex4_hatY₂_mul_A₂_mul_hatY₃`, `ex4_innerInverse_step`, `ex4_inhom_X₁_iff`,
    `ex4_hatY₃_mul_A₁_mul_hatY₂`, `ex4_hom_X₄_iff`, `ex4_X₄_coupled_inter_iff`,
    `ex4_main_iff`, `ex4_main_fin5_iff`, `ex4_commutatorSolSet_nonempty`,
    `ex4_commutatorSolSet_fin5_nonempty`.

## Formalization notes

* In Example 6.2 (L1583), the `(3, 2)` entry of `\widetilde{X_1}` is printed as `w_{23}`
  while L1585 and L1610 list the free parameter as `w_{32}` / `x_{32}`; `ex4_inhom_X₁_iff` uses
  the consistent parameter name `w₃₂`. Both `ex4_inhom_X₁_iff` and `ex4_hom_X₄_iff` explicitly
  include the standing diagonal commutator constraints `ex4A₁ * X₁ - X₁ * ex4A₁ = 0` and
  `ex4A₂ * X₄ - X₄ * ex4A₂ = 0` stated at L1514.
-/

public section

namespace Papers.arxiv_2607_09720

open Matrix
open scoped ComplexOrder

section WorkedExampleEx3

private lemma ex3_inhom_lhs_eq (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ex1A₁ * X * ex1A₁ - X * ex1A₁ * X =
      !![-X 0 0 * X 1 0, X 1 0 - X 0 0 * X 1 1, -X 0 0 * X 1 2;
         -X 1 0 ^ 2, -X 1 0 * X 1 1, -X 1 0 * X 1 2;
         -X 2 0 * X 1 0, -X 2 0 * X 1 1, -X 2 0 * X 1 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, ex1A₁_apply,
      Matrix.of_apply, Fin.isValue, sq] <;>
    norm_num

/-- Entrywise characterization of the inhomogeneous Yang–Baxter-like matrix equation
`ex1A₁ * X * ex1A₁ - X * ex1A₁ * X = B` for `ex1A₁ = J₂(0) ⊕ 0` on `Fin 3`. -/
theorem ex3_inhom_eq_iff (B X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ inhomYbmeSolSet ex1A₁ B ↔
      B 0 0 = -X 0 0 * X 1 0 ∧ B 0 1 = X 1 0 - X 0 0 * X 1 1 ∧ B 0 2 = -X 0 0 * X 1 2 ∧
      B 1 0 = -X 1 0 ^ 2 ∧ B 1 1 = -X 1 0 * X 1 1 ∧ B 1 2 = -X 1 0 * X 1 2 ∧
      B 2 0 = -X 2 0 * X 1 0 ∧ B 2 1 = -X 2 0 * X 1 1 ∧ B 2 2 = -X 2 0 * X 1 2 := by
  rw [mem_inhomYbmeSolSet_iff, ex3_inhom_lhs_eq]
  constructor
  · intro h
    have e (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) h.symm
    exact ⟨e 0 0, e 0 1, e 0 2, e 1 0, e 1 1, e 1 2, e 2 0, e 2 1, e 2 2⟩
  · rintro ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Auxiliary scalar `s = B 0 1 - B 0 0 * B 1 1 / B 1 0` determining the `(1, 0)` entry of any
solution to `ex1A₁ * X * ex1A₁ - X * ex1A₁ * X = B` when `B 1 0 ≠ 0`. -/
@[expose]
noncomputable def ex3S (B : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  B 0 1 - B 0 0 * B 1 1 / B 1 0

/-- Definitional characterization of `ex3S`. -/
theorem ex3S_def : ex3S = fun B : Matrix (Fin 3) (Fin 3) ℂ ↦ B 0 1 - B 0 0 * B 1 1 / B 1 0 := rfl

@[simp, grind =]
theorem ex3S_apply (B : Matrix (Fin 3) (Fin 3) ℂ) :
    ex3S B = B 0 1 - B 0 0 * B 1 1 / B 1 0 := rfl

private lemma ex3_caseA_mem_of_matrix {B : Matrix (Fin 3) (Fin 3) ℂ}
    (hs2 : ex3S B ^ 2 = -B 1 0) (hb02 : B 0 2 = B 0 0 * B 1 2 / B 1 0)
    (hb21_eq : B 2 1 = B 2 0 * B 1 1 / B 1 0) (hb22 : B 2 2 = B 2 0 * B 1 2 / B 1 0)
    (hs_ne : ex3S B ≠ 0) (α β γ δ : ℂ) :
    !![-(B 0 0 / ex3S B), α, β;
       ex3S B, -(B 1 1 / ex3S B), -(B 1 2 / ex3S B);
       -(B 2 0 / ex3S B), γ, δ] ∈ inhomYbmeSolSet ex1A₁ B := by
  rw [ex3_inhom_eq_iff]
  change B 0 0 = - -(B 0 0 / ex3S B) * ex3S B ∧
    B 0 1 = ex3S B - -(B 0 0 / ex3S B) * -(B 1 1 / ex3S B) ∧
    B 0 2 = - -(B 0 0 / ex3S B) * -(B 1 2 / ex3S B) ∧
    B 1 0 = -ex3S B ^ 2 ∧ B 1 1 = -ex3S B * -(B 1 1 / ex3S B) ∧
    B 1 2 = -ex3S B * -(B 1 2 / ex3S B) ∧ B 2 0 = - -(B 2 0 / ex3S B) * ex3S B ∧
    B 2 1 = - -(B 2 0 / ex3S B) * -(B 1 1 / ex3S B) ∧
    B 2 2 = - -(B 2 0 / ex3S B) * -(B 1 2 / ex3S B)
  have hprod : ∀ a c : ℂ, - -(a / ex3S B) * -(c / ex3S B) = a * c / B 1 0 := fun a c ↦ by
    calc - -(a / ex3S B) * -(c / ex3S B)
        = -(a * c) / ex3S B ^ 2 := by rw [sq]; ring
      _ = -(a * c) / -B 1 0 := by rw [hs2]
      _ = a * c / B 1 0 := neg_div_neg_eq (a * c) (B 1 0)
  refine ⟨by rw [neg_neg, div_mul_cancel₀ _ hs_ne], ?_, by rw [hprod, ← hb02],
    by rw [hs2, neg_neg], by rw [neg_mul_neg, mul_div_cancel₀ _ hs_ne],
    by rw [neg_mul_neg, mul_div_cancel₀ _ hs_ne], by rw [neg_neg, div_mul_cancel₀ _ hs_ne],
    by rw [hprod, ← hb21_eq], by rw [hprod, ← hb22]⟩
  have hsub : (-(B 0 0 / ex3S B)) * (-(B 1 1 / ex3S B)) = -(B 0 0 * B 1 1 / B 1 0) := by
    calc (-(B 0 0 / ex3S B)) * (-(B 1 1 / ex3S B))
        = B 0 0 * B 1 1 / ex3S B ^ 2 := by rw [sq]; ring
      _ = B 0 0 * B 1 1 / -B 1 0 := by rw [hs2]
      _ = -(B 0 0 * B 1 1 / B 1 0) := div_neg (B 0 0 * B 1 1)
  rw [hsub, ex3S_apply]; ring

/-- Consistency characterization for `inhomYbmeSolSet ex1A₁ B` in the generic branch `B 1 0 ≠ 0`.
-/
theorem ex3_caseA_consistent_iff {B : Matrix (Fin 3) (Fin 3) ℂ} (hb21 : B 1 0 ≠ 0) :
    (∃ X, X ∈ inhomYbmeSolSet ex1A₁ B) ↔
      ex3S B ^ 2 = -B 1 0 ∧ B 0 2 = B 0 0 * B 1 2 / B 1 0 ∧
      B 2 1 = B 2 0 * B 1 1 / B 1 0 ∧ B 2 2 = B 2 0 * B 1 2 / B 1 0 := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21_eq, hb22⟩ :=
      (ex3_inhom_eq_iff B X).mp hX
    have hdiv : B 0 0 * B 1 1 / B 1 0 = -(X 0 0 * X 1 1) := by
      rw [div_eq_iff hb21, hb00, hb11, hb10]; ring
    have hs : ex3S B = X 1 0 := by rw [ex3S_apply, hdiv, hb01]; ring
    refine ⟨by rw [hs, hb10, neg_neg], ?_, ?_, ?_⟩
    · rw [eq_div_iff hb21, hb02, hb00, hb12, hb10]; ring
    · rw [eq_div_iff hb21, hb21_eq, hb20, hb11, hb10]; ring
    · rw [eq_div_iff hb21, hb22, hb20, hb12, hb10]; ring
  · rintro ⟨hs2, hb02, hb21_eq, hb22⟩
    have hs_ne : ex3S B ≠ 0 := fun hs0 ↦ hb21 <| by
      rw [hs0, zero_pow two_ne_zero, zero_eq_neg] at hs2; exact hs2
    exact ⟨_, ex3_caseA_mem_of_matrix hs2 hb02 hb21_eq hb22 hs_ne 0 0 0 0⟩

/-- Parametric description of all solutions `X ∈ inhomYbmeSolSet ex1A₁ B` when `B 1 0 ≠ 0` and
the consistency relations hold. -/
theorem ex3_caseA_sol_iff {B : Matrix (Fin 3) (Fin 3) ℂ} (hb21 : B 1 0 ≠ 0)
    (hcons : ex3S B ^ 2 = -B 1 0 ∧ B 0 2 = B 0 0 * B 1 2 / B 1 0 ∧
      B 2 1 = B 2 0 * B 1 1 / B 1 0 ∧ B 2 2 = B 2 0 * B 1 2 / B 1 0) :
    ex3S B ≠ 0 ∧ ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
      X ∈ inhomYbmeSolSet ex1A₁ B ↔
        ∃ α β γ δ : ℂ,
          X = !![-(B 0 0 / ex3S B), α, β;
                 ex3S B, -(B 1 1 / ex3S B), -(B 1 2 / ex3S B);
                 -(B 2 0 / ex3S B), γ, δ] := by
  obtain ⟨hs2, hb02, hb21_eq, hb22⟩ := hcons
  have hs_ne : ex3S B ≠ 0 := fun hs0 ↦ hb21 <| by
    rw [hs0, zero_pow two_ne_zero, zero_eq_neg] at hs2; exact hs2
  refine ⟨hs_ne, fun X ↦ ⟨fun hX ↦ ?_, ?_⟩⟩
  · obtain ⟨hb00, hb01, -, hb10, hb11, hb12, hb20, -, -⟩ := (ex3_inhom_eq_iff B X).mp hX
    have hdiv : B 0 0 * B 1 1 / B 1 0 = -(X 0 0 * X 1 1) := by
      rw [div_eq_iff hb21, hb00, hb11, hb10]; ring
    have hs : X 1 0 = ex3S B := by rw [ex3S_apply, hdiv, hb01]; ring
    have hx00 : X 0 0 = -(B 0 0 / ex3S B) := by
      rw [hb00, hs, neg_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hs_ne]
    have hx11 : X 1 1 = -(B 1 1 / ex3S B) := by
      rw [hb11, hs, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hs_ne]
    have hx12 : X 1 2 = -(B 1 2 / ex3S B) := by
      rw [hb12, hs, neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ hs_ne]
    have hx20 : X 2 0 = -(B 2 0 / ex3S B) := by
      rw [hb20, hs, neg_mul, neg_div, neg_neg, mul_div_cancel_right₀ _ hs_ne]
    refine ⟨X 0 1, X 0 2, X 2 1, X 2 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs, hx00, hx11, hx12, hx20]
  · rintro ⟨α, β, γ, δ, rfl⟩
    exact ex3_caseA_mem_of_matrix hs2 hb02 hb21_eq hb22 hs_ne α β γ δ

/-- Rank-at-most-one outer-product parameterization of all solutions `X ∈ inhomYbmeSolSet ex1A₁ B`
in the singular branch `B 1 0 = 0` under `B 0 0 = B 1 1 = B 1 2 = B 2 0 = 0`. -/
theorem ex3_caseB_sol_iff {B : Matrix (Fin 3) (Fin 3) ℂ} (hb21 : B 1 0 = 0)
    (hb0 : B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 1 2 = 0 ∧ B 2 0 = 0) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ inhomYbmeSolSet ex1A₁ B ↔
      ∃ u v p q α β γ δ : ℂ,
        B 0 1 = -(u * p) ∧ B 0 2 = -(u * q) ∧ B 2 1 = -(v * p) ∧ B 2 2 = -(v * q) ∧
        X = !![u, α, β; 0, p, q; v, γ, δ] := by
  obtain ⟨hb00, hb11, hb12, hb20⟩ := hb0
  constructor
  · intro hX
    obtain ⟨-, hb01, hb02, hb10, -, -, -, hb21_eq, hb22⟩ := (ex3_inhom_eq_iff B X).mp hX
    have hx10 : X 1 0 = 0 := by rw [hb21, zero_eq_neg, sq_eq_zero_iff] at hb10; exact hb10
    refine ⟨X 0 0, X 2 0, X 1 1, X 1 2, X 0 1, X 0 2, X 2 1, X 2 2,
      by rw [hb01, hx10, zero_sub], by rw [hb02, neg_mul], by rw [hb21_eq, neg_mul],
      by rw [hb22, neg_mul], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx10]
  · rintro ⟨u, v, p, q, α, β, γ, δ, hb01, hb02, hb21_eq, hb22, rfl⟩
    rw [ex3_inhom_eq_iff]; dsimp
    simp [hb21, hb00, hb11, hb12, hb20, hb01, hb02, hb21_eq, hb22]

/-- Consistency characterization for `inhomYbmeSolSet ex1A₁ B` in the singular branch `B 1 0 = 0`.
-/
theorem ex3_caseB_consistent_iff {B : Matrix (Fin 3) (Fin 3) ℂ} (hb21 : B 1 0 = 0) :
    (∃ X, X ∈ inhomYbmeSolSet ex1A₁ B) ↔
      B 0 0 = 0 ∧ B 1 1 = 0 ∧ B 1 2 = 0 ∧ B 2 0 = 0 ∧
      B 0 1 * B 2 2 - B 0 2 * B 2 1 = 0 := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21_eq, hb22⟩ :=
      (ex3_inhom_eq_iff B X).mp hX
    have hx10 : X 1 0 = 0 := by rw [hb21, zero_eq_neg, sq_eq_zero_iff] at hb10; exact hb10
    rw [hx10] at hb00 hb01 hb11 hb12 hb20
    refine ⟨by ring_nf at hb00 ⊢; exact hb00, by ring_nf at hb11 ⊢; exact hb11,
      by ring_nf at hb12 ⊢; exact hb12, by ring_nf at hb20 ⊢; exact hb20, ?_⟩
    rw [hb01, hb02, hb21_eq, hb22]; ring
  · rintro ⟨hb00, hb11, hb12, hb20, hdet⟩
    have hfact : ∃ u v p q : ℂ,
        B 0 1 = -(u * p) ∧ B 0 2 = -(u * q) ∧ B 2 1 = -(v * p) ∧ B 2 2 = -(v * q) := by
      by_cases h01 : B 0 1 ≠ 0
      · refine ⟨-1, -(B 2 1 / B 0 1), B 0 1, B 0 2, by ring, by ring, ?_, ?_⟩
        · rw [neg_mul, neg_neg, div_mul_cancel₀ _ h01]
        · rw [neg_mul, neg_neg, div_mul_eq_mul_div, eq_div_iff h01]; linear_combination hdet
      · push Not at h01
        by_cases h02 : B 0 2 ≠ 0
        · have h21 : B 2 1 = 0 := by
            rw [h01, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
            exact hdet.resolve_left h02
          exact ⟨-B 0 2, -B 2 2, 0, 1, by rw [h01]; ring, by ring, by rw [h21]; ring, by ring⟩
        · push Not at h02
          exact ⟨0, -1, B 2 1, B 2 2, by rw [h01]; ring, by rw [h02]; ring, by ring, by ring⟩
    obtain ⟨u, v, p, q, h1, h2, h3, h4⟩ := hfact
    exact ⟨!![u, 0, 0; 0, p, q; v, 0, 0],
      (ex3_caseB_sol_iff hb21 ⟨hb00, hb11, hb12, hb20⟩ _).mpr
        ⟨u, v, p, q, 0, 0, 0, 0, h1, h2, h3, h4, rfl⟩⟩

end WorkedExampleEx3

section WorkedExampleEx4

/-- Nilpotent `3 × 3` diagonal block `A₁ = J₂(0) ⊕ 0` in the `5 × 5` worked example. -/
@[expose] def ex4A₁ : Matrix (Fin 3) (Fin 3) ℂ := ex1A₁

/-- Definitional characterization of `ex4A₁`. -/
theorem ex4A₁_def : ex4A₁ = ex1A₁ := rfl

@[simp, grind =] theorem ex4A₁_apply (i j : Fin 3) :
    ex4A₁ i j = if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := ex1A₁_apply i j

/-- Invertible `2 × 2` core block `A₂ = diag(i, -i)` in the `5 × 5` worked example. -/
@[expose] noncomputable def ex4A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Definitional characterization of `ex4A₂`. -/
theorem ex4A₂_def : ex4A₂ = !![Complex.I, 0; 0, -Complex.I] := rfl

@[simp, grind =] theorem ex4A₂_apply (i j : Fin 2) :
    ex4A₂ i j =
      if i = 0 ∧ j = 0 then Complex.I else if i = 1 ∧ j = 1 then -Complex.I else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex4A₂]

/-- Core–nilpotent block matrix `A = fromBlocks ex4A₁ 0 0 ex4A₂` on `Fin 3 ⊕ Fin 2`. -/
@[expose] noncomputable def ex4A : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ :=
  fromBlocks ex4A₁ 0 0 ex4A₂

/-- Definitional characterization of `ex4A`. -/
theorem ex4A_def : ex4A = fromBlocks ex4A₁ 0 0 ex4A₂ := rfl

@[simp, grind =] theorem ex4A_apply_inl_inl (i j : Fin 3) :
    ex4A (Sum.inl i) (Sum.inl j) = ex4A₁ i j := rfl

@[simp, grind =] theorem ex4A_apply_inl_inr (i : Fin 3) (j : Fin 2) :
    ex4A (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =] theorem ex4A_apply_inr_inl (i : Fin 2) (j : Fin 3) :
    ex4A (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem ex4A_apply_inr_inr (i j : Fin 2) :
    ex4A (Sum.inr i) (Sum.inr j) = ex4A₂ i j := rfl

/-- Upper-right `3 × 2` commutator block `Y₂` in the `5 × 5` worked example. -/
@[expose] noncomputable def ex4Y₂ : Matrix (Fin 3) (Fin 2) ℂ :=
  !![-Complex.I, Complex.I; 0, 0; 0, 0]

/-- Definitional characterization of `ex4Y₂`. -/
theorem ex4Y₂_def : ex4Y₂ = !![-Complex.I, Complex.I; 0, 0; 0, 0] := rfl

@[simp, grind =] theorem ex4Y₂_apply (i : Fin 3) (j : Fin 2) :
    ex4Y₂ i j = if i = 0 then (if j = 0 then -Complex.I else Complex.I) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex4Y₂]

/-- Lower-left `2 × 3` commutator block `Y₃` in the `5 × 5` worked example. -/
@[expose] noncomputable def ex4Y₃ : Matrix (Fin 2) (Fin 3) ℂ := !![0, Complex.I, 0; 0, -1, 0]

/-- Definitional characterization of `ex4Y₃`. -/
theorem ex4Y₃_def : ex4Y₃ = !![0, Complex.I, 0; 0, -1, 0] := rfl

@[simp, grind =] theorem ex4Y₃_apply (i : Fin 2) (j : Fin 3) :
    ex4Y₃ i j = if j = 1 then (if i = 0 then Complex.I else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ex4Y₃]

/-- Anti-diagonal block commutator matrix `Y = fromBlocks 0 ex4Y₂ ex4Y₃ 0` on `Fin 3 ⊕ Fin 2`. -/
@[expose] noncomputable def ex4Y : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ :=
  fromBlocks 0 ex4Y₂ ex4Y₃ 0

/-- Definitional characterization of `ex4Y`. -/
theorem ex4Y_def : ex4Y = fromBlocks 0 ex4Y₂ ex4Y₃ 0 := rfl

@[simp, grind =] theorem ex4Y_apply_inl_inl (i j : Fin 3) :
    ex4Y (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem ex4Y_apply_inl_inr (i : Fin 3) (j : Fin 2) :
    ex4Y (Sum.inl i) (Sum.inr j) = ex4Y₂ i j := rfl

@[simp, grind =] theorem ex4Y_apply_inr_inl (i : Fin 2) (j : Fin 3) :
    ex4Y (Sum.inr i) (Sum.inl j) = ex4Y₃ i j := rfl

@[simp, grind =] theorem ex4Y_apply_inr_inr (i j : Fin 2) :
    ex4Y (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Explicit `5 × 5` matrix representation of `A = diag(J₂(0), J₁(0), i, -i)` on `Fin 5`. -/
@[expose] noncomputable def ex4AFin5 : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, Complex.I, 0; 0, 0, 0, 0, -Complex.I]

/-- Definitional characterization of `ex4AFin5`. -/
theorem ex4A_fin5_def : ex4AFin5 =
    !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0;
       0, 0, 0, Complex.I, 0; 0, 0, 0, 0, -Complex.I] := rfl

/-- Explicit `5 × 5` matrix representation of the prescribed commutator `Y` on `Fin 5`. -/
@[expose] noncomputable def ex4YFin5 : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 0, 0, -Complex.I, Complex.I; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0;
     0, Complex.I, 0, 0, 0; 0, -1, 0, 0, 0]

/-- Definitional characterization of `ex4YFin5`. -/
theorem ex4Y_fin5_def : ex4YFin5 =
    !![0, 0, 0, -Complex.I, Complex.I; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0;
       0, Complex.I, 0, 0, 0; 0, -1, 0, 0, 0] := rfl

/-- Reindexing `ex4AFin5` along `finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5` recovers `ex4A`. -/
theorem ex4A_fin5_submatrix :
    ex4AFin5.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5)
        (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5) = ex4A := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

/-- Reindexing `ex4YFin5` along `finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5` recovers `ex4Y`. -/
theorem ex4Y_fin5_submatrix :
    ex4YFin5.submatrix (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5)
        (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5) = ex4Y := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

/-- The nilpotent block `ex4A₁` has square zero. -/
theorem ex4A₁_sq : ex4A₁ ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The core block `ex4A₂ = diag(i, -i)` satisfies `ex4A₂ ^ 2 = -1`. -/
theorem ex4A₂_sq : ex4A₂ ^ 2 = -1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The core block `ex4A₂ = diag(i, -i)` is invertible with two-sided inverse `-ex4A₂`. -/
theorem isUnit_ex4A₂ : IsUnit ex4A₂ :=
  ⟨⟨ex4A₂, -ex4A₂, by rw [Matrix.mul_neg, ← sq, ex4A₂_sq, neg_neg],
    by rw [Matrix.neg_mul, ← sq, ex4A₂_sq, neg_neg]⟩, rfl⟩

/-- Explicit inverse of `ex4A₂`: `ex4A₂⁻¹ = -ex4A₂ = diag(-i, i)`. -/
theorem ex4A₂_inv : ex4A₂⁻¹ = -ex4A₂ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, ← sq, ex4A₂_sq, neg_neg])

/-- Square-cyclicity of `ex4A` with `n = 4` and `t = -1`: `ex4A ^ 4 = (-1 : ℂ) • ex4A ^ 2`. -/
theorem ex4A_pow_four : ex4A ^ 4 = (-1 : ℂ) • ex4A ^ 2 := by
  have hsq : ex4A ^ 2 = fromBlocks 0 0 0 (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [sq, ex4A_def, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← sq, ex4A₁_sq, ex4A₂_sq]
  rw [show ex4A ^ 4 = ex4A ^ 2 * ex4A ^ 2 by rw [← pow_add], hsq, fromBlocks_multiply,
    Matrix.fromBlocks_smul]
  simp

/-- Square-cyclicity of `ex4AFin5` on `Fin 5`: `ex4AFin5 ^ 4 = (-1 : ℂ) • ex4AFin5 ^ 2`. -/
theorem ex4A_fin5_pow_four : ex4AFin5 ^ 4 = (-1 : ℂ) • ex4AFin5 ^ 2 := by
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  refine Matrix.submatrix_injective e.surjective e.surjective ?_
  dsimp only
  have hreidx (M : Matrix (Fin 5) (Fin 5) ℂ) :
      M.submatrix e e = Matrix.reindexAlgEquiv ℂ ℂ e.symm M := rfl
  rw [hreidx, hreidx, map_pow, map_smul, map_pow, ← hreidx ex4AFin5, ex4A_fin5_submatrix,
    ex4A_pow_four]

/-- Explicit evaluation of the unique upper-right off-diagonal block `hatY₂ ex4A₁ ex4A₂ ex4Y₂`. -/
theorem ex4_hatY₂ : hatY₂ ex4A₁ ex4A₂ ex4Y₂ = !![1, 1; 0, 0; 0, 0] := by
  rw [hatY₂_eq, ex4A₂_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Explicit evaluation of the unique lower-left off-diagonal block `hatY₃ ex4A₁ ex4A₂ ex4Y₃`. -/
theorem ex4_hatY₃ : hatY₃ ex4A₁ ex4A₂ ex4Y₃ = !![0, 1, 0; 0, -Complex.I, 0] := by
  rw [hatY₃_eq, ex4A₂_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Five-parameter characterization of matrices `X₁` commuting with `ex4A₁`. -/
theorem ex4_syl_X₁_iff (X₁ : Matrix (Fin 3) (Fin 3) ℂ) :
    ex4A₁ * X₁ - X₁ * ex4A₁ = 0 ↔
      ∃ x₁₁ x₁₂ x₁₃ x₃₂ x₃₃ : ℂ,
        X₁ = !![x₁₁, x₁₂, x₁₃; 0, x₁₁, 0; 0, x₃₂, x₃₃] := by
  rw [ex4A₁_def, ex1_sylvester_iff]
  simp only [Matrix.zero_apply, neg_zero, zero_add, true_and]
  refine ⟨fun ⟨hx10, hx11, hx12, hx20⟩ ↦ ⟨X₁ 0 0, X₁ 0 1, X₁ 0 2, X₁ 2 1, X₁ 2 2, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hx10, hx11, hx12, hx20]
  · rintro ⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, rfl⟩; simp

/-- Two-parameter diagonal characterization of matrices `X₄` commuting with `ex4A₂`. -/
theorem ex4_syl_X₄_iff (X₄ : Matrix (Fin 2) (Fin 2) ℂ) :
    ex4A₂ * X₄ - X₄ * ex4A₂ = 0 ↔
      ∃ x₄₄ x₅₅ : ℂ, X₄ = !![x₄₄, 0; 0, x₅₅] := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply,
      Matrix.zero_apply, Fin.isValue] at h01 h10
    norm_num at h01 h10
    have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hx01 : X₄ 0 1 = 0 := mul_left_cancel₀ h2i (by linear_combination h01)
    have hx10 : X₄ 1 0 = 0 := mul_left_cancel₀ h2i (by linear_combination -h10)
    refine ⟨X₄ 0 0, X₄ 1 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx01, hx10]
  · rintro ⟨x₄₄, x₅₅, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    all_goals ring

/-- Complete seven-parameter characterization of all solutions `X` to the full commutator equation
`ex4A * X - X * ex4A = ex4Y`. -/
theorem ex4_commutator_eq_iff (X : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
    ex4A * X - X * ex4A = ex4Y ↔
      ∃ x₁₁ x₁₂ x₁₃ x₃₂ x₃₃ x₄₄ x₅₅ : ℂ,
        X = fromBlocks !![x₁₁, x₁₂, x₁₃; 0, x₁₁, 0; 0, x₃₂, x₃₃]
          !![1, 1; 0, 0; 0, 0] !![0, 1, 0; 0, -Complex.I, 0] !![x₄₄, 0; 0, x₅₅] := by
  rw [← Matrix.fromBlocks_toBlocks X, ex4A_def, ex4Y_def, commutator_fromBlocks_eq_iff,
    sylvester_eq_iff_eq_hatY₂ ex4A₁_sq isUnit_ex4A₂,
    sylvester_eq_iff_eq_hatY₃ isUnit_ex4A₂ ex4A₁_sq,
    ex4_hatY₂, ex4_hatY₃, ex4_syl_X₁_iff, ex4_syl_X₄_iff]
  constructor
  · rintro ⟨⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, hX₁⟩, hX₂, hX₃, ⟨x₄₄, x₅₅, hX₄⟩⟩
    exact ⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, x₄₄, x₅₅, by rw [hX₁, hX₂, hX₃, hX₄]⟩
  · rintro ⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, x₄₄, x₅₅, hEq⟩
    rcases Matrix.fromBlocks_inj.mp hEq with ⟨hX₁, hX₂, hX₃, hX₄⟩
    exact ⟨⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, hX₁⟩, hX₂, hX₃, ⟨x₄₄, x₅₅, hX₄⟩⟩

private lemma ex4A₁_mul_hatY₂ : ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂ = 0 := by
  rw [ex4_hatY₂]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma hatY₃_mul_ex4A₁ : hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁ = 0 := by
  rw [ex4_hatY₃]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Vanishing of the right-hand side blocks and stacked vector `coupledRhs`, together with
Moore–Penrose consistency of the coupled off-diagonal linear system for `(ex4A₁, ex4A₂, ex4Y₂,
ex4Y₃)`. -/
theorem ex4_coupledRhs_eq_zero :
    ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ = 0 ∧
      ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁ = 0 ∧
      coupledRhs ex4A₁ ex4A₂ ex4Y₂ ex4Y₃ = 0 ∧
      coupledMatrix ex4A₁ ex4A₂ ex4Y₂ ex4Y₃ *ᵥ
          ((coupledMatrix ex4A₁ ex4A₂ ex4Y₂ ex4Y₃).pinv *ᵥ
            coupledRhs ex4A₁ ex4A₂ ex4Y₂ ex4Y₃) =
        coupledRhs ex4A₁ ex4A₂ ex4Y₂ ex4Y₃ := by
  have h1 : ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ = 0 := by
    rw [ex4A₁_mul_hatY₂, Matrix.zero_mul]
  have h2 : ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁ = 0 := by
    rw [Matrix.mul_assoc, hatY₃_mul_ex4A₁, Matrix.mul_zero]
  have hrhs : coupledRhs ex4A₁ ex4A₂ ex4Y₂ ex4Y₃ = 0 := by ext (i | i) <;> simp [h1, h2]
  exact ⟨h1, h2, hrhs, by simp [hrhs]⟩

/-- Characterization of all pairs `(X₁, X₄)` solving the coupled linear off-diagonal equations:
`X₁` is unconstrained and `X₄` has the one-parameter form `!![h, i * h; h, i * h]`. -/
theorem ex4_coupled_iff (X₁ : Matrix (Fin 3) (Fin 3) ℂ) (X₄ : Matrix (Fin 2) (Fin 2) ℂ) :
    (X₁ * (ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂) + (hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂) * X₄ =
        ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ ∧
      (hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁) * X₁ + X₄ * (ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃) =
        ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁) ↔
      ∃ h : ℂ, X₄ = !![h, Complex.I * h; h, Complex.I * h] := by
  rw [ex4A₁_mul_hatY₂, hatY₃_mul_ex4A₁, Matrix.mul_assoc ex4A₂, hatY₃_mul_ex4A₁]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, ex4_hatY₂, ex4_hatY₃]
  constructor
  · rintro ⟨h1, h2⟩
    have h1_00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 0 0) h1
    have h1_01 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 0 1) h1
    have h2_01 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℂ ↦ M 0 1) h2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply, Matrix.of_apply,
      Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        at h1_00 h1_01 h2_01
    norm_num at h1_00 h1_01 h2_01
    have hx10 : X₄ 1 0 = X₄ 0 0 :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -h1_00)
    have hx01 : X₄ 0 1 = Complex.I * X₄ 0 0 := by linear_combination -h2_01
    have hx11 : X₄ 1 1 = Complex.I * X₄ 0 0 := by
      rw [← hx01]; exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -h1_01)
    refine ⟨X₄ 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx10, hx01, hx11]
  · rintro ⟨h, rfl⟩
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply, Matrix.of_apply,
          Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply, Matrix.of_apply,
          Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
      all_goals ring

/-- Explicit evaluation of the inhomogeneous right-hand side
`hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃`. -/
theorem ex4_hatY₂_mul_A₂_mul_hatY₃ :
    hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃ =
      !![0, Complex.I - 1, 0; 0, 0, 0; 0, 0, 0] := by
  rw [ex4_hatY₂, ex4_hatY₃]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num
  ring

/-- Explicit inner-inverse verification for `M = !![0, x₁₁, 0]` and `M⁻ = !![α; 1 / x₁₁; β]` when
`x₁₁ ≠ 0`, yielding `M * M⁻ = 1` and `!![0, 1 - i, 0] * M⁻ + !![w₁₁] * (1 - M * M⁻) =
!![(1 - i) / x₁₁]`. -/
theorem ex4_innerInverse_step {x₁₁ : ℂ} (hx₁₁ : x₁₁ ≠ 0) (α β w₁₁ : ℂ) :
    let M : Matrix (Fin 1) (Fin 3) ℂ := !![0, x₁₁, 0]
    let M_inv : Matrix (Fin 3) (Fin 1) ℂ := !![α; 1 / x₁₁; β]
    M * M_inv = 1 ∧ IsInnerInverse M M_inv ∧
      M_inv * M = !![0, α * x₁₁, 0; 0, 1, 0; 0, β * x₁₁, 0] ∧
      (!![0, 1 - Complex.I, 0] : Matrix (Fin 1) (Fin 3) ℂ) * M_inv +
          (!![w₁₁] : Matrix (Fin 1) (Fin 1) ℂ) * (1 - M * M_inv) =
        !![(1 - Complex.I) / x₁₁] := by
  intro M M_inv
  have hMM : M * M_inv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_three, mul_inv_cancel₀ hx₁₁]
  have hInner : IsInnerInverse M M_inv := by rw [isInnerInverse_iff, hMM, Matrix.one_mul]
  have hM_invM : M_inv * M = !![0, α * x₁₁, 0; 0, 1, 0; 0, β * x₁₁, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, M_inv, Matrix.mul_apply, inv_mul_cancel₀ hx₁₁]
  refine ⟨hMM, hInner, hM_invM, ?_⟩
  rw [hMM, sub_self, Matrix.mul_zero, add_zero]
  ext i j; fin_cases i; fin_cases j
  simp [M_inv, Matrix.mul_apply, Fin.sum_univ_three, div_eq_mul_inv]

/-- Under `ex4A₁ * X₁ - X₁ * ex4A₁ = 0`, `X₁` solves the inhomogeneous nilpotent Yang–Baxter-like
equation with right-hand side `hatY₂ * ex4A₂ * hatY₃` if and only if its `(0, 0)` and `(1, 1)`
entries equal a common square root `s` of `1 - i`. -/
theorem ex4_inhom_X₁_iff {X₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hSyl : ex4A₁ * X₁ - X₁ * ex4A₁ = 0) :
    X₁ ∈ inhomYbmeSolSet ex4A₁ (hatY₂ ex4A₁ ex4A₂ ex4Y₂ * ex4A₂ * hatY₃ ex4A₁ ex4A₂ ex4Y₃) ↔
      ∃ s w₁₂ w₁₃ w₃₂ w₃₃ : ℂ,
        s ^ 2 = 1 - Complex.I ∧
        X₁ = !![s, w₁₂, w₁₃; 0, s, 0; 0, w₃₂, w₃₃] := by
  rw [ex4_hatY₂_mul_A₂_mul_hatY₃, ex4A₁_def, ex3_inhom_eq_iff]
  constructor
  · intro hInhom
    obtain ⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, rfl⟩ := (ex4_syl_X₁_iff X₁).mp hSyl
    have hb01 := hInhom.2.1; dsimp at hb01
    exact ⟨x₁₁, x₁₂, x₁₃, x₃₂, x₃₃, by linear_combination hb01, rfl⟩
  · rintro ⟨s, w₁₂, w₁₃, w₃₂, w₃₃, hs, rfl⟩
    change (0 : ℂ) = -s * 0 ∧ Complex.I - 1 = 0 - s * s ∧ (0 : ℂ) = -s * 0 ∧
      (0 : ℂ) = -(0 : ℂ) ^ 2 ∧ (0 : ℂ) = -0 * s ∧ (0 : ℂ) = -0 * 0 ∧
      (0 : ℂ) = -0 * 0 ∧ (0 : ℂ) = -0 * s ∧ (0 : ℂ) = -0 * 0
    exact ⟨by ring, by linear_combination hs, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring⟩

/-- Vanishing of the inhomogeneous right-hand side `hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁ *
hatY₂ ex4A₁ ex4A₂ ex4Y₂` for the `X₄` equation. -/
theorem ex4_hatY₃_mul_A₁_mul_hatY₂ :
    hatY₃ ex4A₁ ex4A₂ ex4Y₃ * ex4A₁ * hatY₂ ex4A₁ ex4A₂ ex4Y₂ = 0 := by
  rw [hatY₃_mul_ex4A₁, Matrix.zero_mul]

/-- Under the standing diagonal commutator condition `ex4A₂ * X₄ - X₄ * ex4A₂ = 0`, `X₄` solves
`ex4A₂ * X₄ * ex4A₂ = X₄ * ex4A₂ * X₄` if and only if `X₄` is one of the four matrices `0`,
`ex4A₂`, `!![i, 0; 0, 0]`, or `!![0, 0; 0, -i]`. -/
theorem ex4_hom_X₄_iff {X₄ : Matrix (Fin 2) (Fin 2) ℂ}
    (hSyl : ex4A₂ * X₄ - X₄ * ex4A₂ = 0) :
    X₄ ∈ ybmeSolSet ex4A₂ ↔
      X₄ = 0 ∨ X₄ = ex4A₂ ∨ X₄ = !![Complex.I, 0; 0, 0] ∨ X₄ = !![0, 0; 0, -Complex.I] := by
  rw [commute_mem_ybmeSolSet_iff isUnit_ex4A₂ (sub_eq_zero.mp hSyl)]
  constructor
  · intro hsq
    obtain ⟨a, d, rfl⟩ := (ex4_syl_X₄_iff _).mp hSyl
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hsq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hsq
    rw [sq] at h00 h11
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ex4A₂_apply, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    norm_num at h00 h11
    have ha : a = 0 ∨ a = Complex.I := h00.symm.imp id Eq.symm
    have hd : d = 0 ∨ d = -Complex.I :=
      (mul_eq_zero.mp (show d * (d + Complex.I) = 0 by linear_combination -h11)).imp id
        eq_neg_of_add_eq_zero_left
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · rw [sq]
    · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Intersecting the four commuting homogeneous solutions for `X₄` with the coupled linear
family `!![h, i * h; h, i * h]` forces `X₄ = 0`. -/
theorem ex4_X₄_coupled_inter_iff (X₄ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X₄ = 0 ∨ X₄ = ex4A₂ ∨ X₄ = !![Complex.I, 0; 0, 0] ∨ X₄ = !![0, 0; 0, -Complex.I]) ∧
      ∃ h : ℂ, X₄ = !![h, Complex.I * h; h, Complex.I * h]) ↔
      X₄ = 0 := by
  refine ⟨?_, fun h0 ↦ ⟨Or.inl h0, 0, by rw [h0]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩⟩
  rintro ⟨hsol, h, rfl⟩
  rcases hsol with h0 | hA₂ | hPi | hPni
  · exact h0
  · have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hA₂
    have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hA₂
    simp only [ex4A₂_def, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e00 e10
    exact absurd (e00.symm.trans e10) Complex.I_ne_zero
  · have e00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hPi
    have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hPi
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at e00 e10
    exact absurd (e00.symm.trans e10) Complex.I_ne_zero
  · have e10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hPni
    have e11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hPni
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at e10 e11
    rw [e10, mul_zero, zero_eq_neg] at e11
    exact absurd e11 Complex.I_ne_zero

/-- Complete characterization of `commutatorSolSet ex4A ex4Y` on `Fin 3 ⊕ Fin 2`. -/
theorem ex4_main_iff (X : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) :
    X ∈ commutatorSolSet ex4A ex4Y ↔
      ∃ s x₁₂ x₁₃ x₃₂ x₃₃ : ℂ,
        s ^ 2 = 1 - Complex.I ∧
        X = fromBlocks !![s, x₁₂, x₁₃; 0, s, 0; 0, x₃₂, x₃₃]
          !![1, 1; 0, 0; 0, 0] !![0, 1, 0; 0, -Complex.I, 0] 0 := by
  rw [← Matrix.fromBlocks_toBlocks X, ex4A_def, ex4Y_def,
    mem_commutatorSolSet_fromBlocks_iff ex4A₁_sq isUnit_ex4A₂,
    ex4_hatY₃_mul_A₁_mul_hatY₂, add_zero]
  constructor
  · rintro ⟨hX₂, hX₃, hSyl₁, hSyl₄, hEq₁, hC₁, hC₂, hEq₄⟩
    obtain ⟨s, x₁₂, x₁₃, x₃₂, x₃₃, hs, hX₁_eq⟩ :=
      (ex4_inhom_X₁_iff hSyl₁).mp (mem_inhomYbmeSolSet_iff_eq_add.mpr hEq₁)
    have hCoupled : ∃ h : ℂ, X.toBlocks₂₂ = !![h, Complex.I * h; h, Complex.I * h] :=
      (ex4_coupled_iff X.toBlocks₁₁ X.toBlocks₂₂).mp
        ⟨by simpa only [Matrix.mul_assoc] using hC₁, by simpa only [Matrix.mul_assoc] using hC₂⟩
    have hHom₄ := (ex4_hom_X₄_iff hSyl₄).mp (mem_ybmeSolSet_iff.mpr hEq₄)
    have hX₄_zero : X.toBlocks₂₂ = 0 :=
      (ex4_X₄_coupled_inter_iff X.toBlocks₂₂).mp ⟨hHom₄, hCoupled⟩
    rw [ex4_hatY₂] at hX₂; rw [ex4_hatY₃] at hX₃
    exact ⟨s, x₁₂, x₁₃, x₃₂, x₃₃, hs, by rw [hX₁_eq, hX₂, hX₃, hX₄_zero]⟩
  · rintro ⟨s, x₁₂, x₁₃, x₃₂, x₃₃, hs, hEq⟩
    rcases Matrix.fromBlocks_inj.mp hEq with ⟨hX₁, hX₂, hX₃, hX₄⟩
    have hSyl₁ : ex4A₁ * X.toBlocks₁₁ - X.toBlocks₁₁ * ex4A₁ = 0 :=
      (ex4_syl_X₁_iff _).mpr ⟨s, x₁₂, x₁₃, x₃₂, x₃₃, hX₁⟩
    have hSyl₄ : ex4A₂ * X.toBlocks₂₂ - X.toBlocks₂₂ * ex4A₂ = 0 :=
      (ex4_syl_X₄_iff _).mpr ⟨0, 0, by rw [hX₄]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hInhom₁ := (ex4_inhom_X₁_iff hSyl₁).mpr ⟨s, x₁₂, x₁₃, x₃₂, x₃₃, hs, hX₁⟩
    have hC := (ex4_coupled_iff X.toBlocks₁₁ X.toBlocks₂₂).mpr
      ⟨0, by rw [hX₄]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have hHom₄ := (ex4_hom_X₄_iff hSyl₄).mpr (Or.inl hX₄)
    exact ⟨hX₂.trans ex4_hatY₂.symm, hX₃.trans ex4_hatY₃.symm, hSyl₁, hSyl₄,
      mem_inhomYbmeSolSet_iff_eq_add.mp hInhom₁, by simpa only [Matrix.mul_assoc] using hC.1,
      by simpa only [Matrix.mul_assoc] using hC.2, mem_ybmeSolSet_iff.mp hHom₄⟩

/-- Complete characterization of `commutatorSolSet ex4AFin5 ex4YFin5` on `Fin 5`. -/
theorem ex4_main_fin5_iff (X : Matrix (Fin 5) (Fin 5) ℂ) :
    X ∈ commutatorSolSet ex4AFin5 ex4YFin5 ↔
      ∃ s x₁₂ x₁₃ x₃₂ x₃₃ : ℂ,
        s ^ 2 = 1 - Complex.I ∧
        X = !![s, x₁₂, x₁₃, 1, 1; 0, s, 0, 0, 0; 0, x₃₂, x₃₃, 0, 0;
               0, 1, 0, 0, 0; 0, -Complex.I, 0, 0, 0] := by
  let e : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv
  have h1 : (1 : Matrix (Fin 5) (Fin 5) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hconj := mem_commutatorSolSet_conj_submatrix_iff (Q := (1 : Matrix (Fin 5) (Fin 5) ℂ))
    (A := ex4AFin5) (Y := ex4YFin5) (X := X) isUnit_one e
  simp only [h1, Matrix.one_mul, Matrix.mul_one, e, ex4A_fin5_submatrix,
    ex4Y_fin5_submatrix] at hconj
  rw [← hconj, ex4_main_iff]
  refine exists_congr fun s ↦ exists_congr fun x₁₂ ↦ exists_congr fun x₁₃ ↦
    exists_congr fun x₃₂ ↦ exists_congr fun x₃₃ ↦ and_congr_right fun _ ↦ ?_
  have hsub :
      (!![s, x₁₂, x₁₃, 1, 1; 0, s, 0, 0, 0; 0, x₃₂, x₃₃, 0, 0;
          0, 1, 0, 0, 0; 0, -Complex.I, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℂ).submatrix e e =
        fromBlocks !![s, x₁₂, x₁₃; 0, s, 0; 0, x₃₂, x₃₃]
          !![1, 1; 0, 0; 0, 0] !![0, 1, 0; 0, -Complex.I, 0] 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← hsub]
  exact ⟨fun h ↦ Matrix.submatrix_injective e.surjective e.surjective h, fun h ↦ by rw [h]⟩

/-- Nonemptiness of `commutatorSolSet ex4A ex4Y` over `ℂ`. -/
theorem ex4_commutatorSolSet_nonempty : (commutatorSolSet ex4A ex4Y).Nonempty := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (1 - Complex.I)
  refine ⟨fromBlocks !![s, 0, 0; 0, s, 0; 0, 0, 0]
    !![1, 1; 0, 0; 0, 0] !![0, 1, 0; 0, -Complex.I, 0] 0, ?_⟩
  exact (ex4_main_iff _).mpr ⟨s, 0, 0, 0, 0, by rw [sq, ← hs], rfl⟩

/-- Nonemptiness of `commutatorSolSet ex4AFin5 ex4YFin5` over `ℂ`. -/
theorem ex4_commutatorSolSet_fin5_nonempty : (commutatorSolSet ex4AFin5 ex4YFin5).Nonempty := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (1 - Complex.I)
  refine ⟨!![s, 0, 0, 1, 1; 0, s, 0, 0, 0; 0, 0, 0, 0, 0;
             0, 1, 0, 0, 0; 0, -Complex.I, 0, 0, 0], ?_⟩
  exact (ex4_main_fin5_iff _).mpr ⟨s, 0, 0, 0, 0, by rw [sq, ← hs], rfl⟩

end WorkedExampleEx4

end Papers.arxiv_2607_09720
