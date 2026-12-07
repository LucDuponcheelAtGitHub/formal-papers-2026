module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Generalisations of Question 3.18 on Ordered Polynomial-Sumset Configurations

This module formalizes Subsection 8.2 (`sections/integers_A2.tex`, lines 200–268) of Shisheng Li
and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), resolving both literal interpretations `(F1)` and `(F2)` of Question
§3.3(e) of Kra, Moreira, Richter, and Robertson negatively under standard Lean axioms:

* **Configuration sets and questions (`Question313`, `Question318`, `Question33eF1`,
  `Question33eF2`)**: ordered integer configurations `{c^2 + c' : c < c'}`,
  `{b_i b_j + b_k : i < j < k}`, the base-point extension `{b_k, b_i b_j + b_k : i < j < k}`
  (`(F1)`), and the bivariate integer polynomial-family configuration
  `{p_ℓ(b_i, b_j) + b_k : 1 ≤ ℓ ≤ r, i < j < k}` with `p_ℓ(0, 0) = 0` (`(F2)`), stated on
  `posNatSet` with `Dynamics.upperBanachDensityNat`.
* **Ackelsberg's pronic-residue avoidance construction
  (`ackelsberg_exists_avoiding_prod_and_sq`,
  `ackelsberg_exists_avoiding_orderedProdSumConfig`,
  `ackelsberg_exists_avoiding_orderedSqSumConfig`)**: complete proof under standard Lean axioms
  that for every `ε > 0` there exists `A ⊆ posNatSet` with
  `1 - ε < Dynamics.upperBanachDensityNat A` avoiding all integer shifts `t ∈ ℤ` of both
  `{b_1 b_2 + b_3 : b_1 < b_2 < b_3}` and `{c^2 + c' : c < c'}` over infinite sets, answering
  Questions 3.18 and 3.13 negatively (`not_question318`, `not_question313`).
* **Main proposition (`prop_u33e`, `not_question33eF1`, `not_question33eF2`)**: negative answers
  to `(F1)` and `(F2)` (witnessed by the single polynomial `p₁(x, y) = x y` with `p₁(0, 0) = 0`)
  at upper Banach density `> 1 - ε`.
* **Odd-index thinning and the `p₁(x, y) = x^2` disproof (`exists_odd_index_thinning`,
  `prop_u33e_F2_sq`, `not_question33eF2_via_sq`)**: thinning `B = {b₁ < b₂ < ⋯}` to
  `C = {b₁, b₃, b₅, …}` reduces `{b_i^2 + b_k : i < j < k}` to `{c^2 + c' : c < c'}`, yielding a
  second self-contained disproof of `(F2)` from the `c^2 + c'` avoidance theorem.

## Main declarations

* `Papers.arxiv_2610_39637.orderedSqSumConfig`,
  `Papers.arxiv_2610_39637.orderedProdSumConfig`,
  `Papers.arxiv_2610_39637.orderedProdBaseConfig`,
  `Papers.arxiv_2610_39637.orderedBivariatePolyConfig`,
  `Papers.arxiv_2610_39637.orderedBivariatePolyFamilyConfig`: configuration sets in `ℤ`.
* `Papers.arxiv_2610_39637.Question313`, `Papers.arxiv_2610_39637.Question318`,
  `Papers.arxiv_2610_39637.Question33eF1`, `Papers.arxiv_2610_39637.Question33eF2`:
  formalized question predicates on `posNatSet` and `Dynamics.upperBanachDensityNat`.
* `Papers.arxiv_2610_39637.ackelsberg_exists_avoiding_prod_and_sq`,
  `Papers.arxiv_2610_39637.ackelsberg_exists_avoiding_orderedProdSumConfig`,
  `Papers.arxiv_2610_39637.ackelsberg_exists_avoiding_orderedSqSumConfig`,
  `Papers.arxiv_2610_39637.not_question318`, `Papers.arxiv_2610_39637.not_question313`:
  dense sets avoiding all integer shifts of `{b_1 b_2 + b_3}` and `{c^2 + c'}`.
* `Papers.arxiv_2610_39637.prop_u33e`, `Papers.arxiv_2610_39637.not_question33eF1`,
  `Papers.arxiv_2610_39637.not_question33eF2`: negative answers to `(F1)` and `(F2)` via
  `p₁(x, y) = x y`.
* `Papers.arxiv_2610_39637.exists_odd_index_thinning`,
  `Papers.arxiv_2610_39637.prop_u33e_F2_sq`,
  `Papers.arxiv_2610_39637.not_question33eF2_via_sq`: odd-index subsequence reduction and
  second disproof of `(F2)` via `p₁(x, y) = x^2`.

## Source correspondence

* `sections/integers_A2.tex` (Subsection 8.2, lines 200–268):
  * Question 3.13 (lines 201–209): `orderedSqSumConfig`, `Question313`,
    `ackelsberg_exists_avoiding_orderedSqSumConfig`, `not_question313`.
  * Question 3.18 (lines 211–214, 239–242): `orderedProdSumConfig`, `Question318`,
    `ackelsberg_exists_avoiding_orderedProdSumConfig`, `not_question318`.
  * Question §3.3(e) `(F1)` and `(F2)` (lines 216–230): `orderedProdBaseConfig`,
    `orderedBivariatePolyConfig`, `orderedBivariatePolyFamilyConfig`, `Question33eF1`,
    `Question33eF2`.
  * Proposition 8.7 (lines 231–244): `prop_u33e`, `not_question33eF1`,
    `not_question33eF2`.
  * Odd-index thinning and `p₁(x, y) = x^2` remark (lines 250–266):
    `exists_odd_index_thinning`, `prop_u33e_F2_sq`, `not_question33eF2_via_sq`.

## Formalization Notes

None.
-/

public section

open Finset Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Ordered Polynomial-Sumset Configurations and Shift Bridges -/

section Configurations

/-- The ordered square-plus-linear configuration
`{c^2 + c' : c, c' ∈ C, c < c'} ⊆ ℤ` associated to a subset `C ⊆ ℕ`. -/
@[expose]
def orderedSqSumConfig (C : Set ℕ) : Set ℤ :=
  {w : ℤ | ∃ c ∈ C, ∃ c' ∈ C, c < c' ∧ w = (c : ℤ) ^ 2 + (c' : ℤ)}

theorem orderedSqSumConfig_def (C : Set ℕ) :
    orderedSqSumConfig C =
      {w : ℤ | ∃ c ∈ C, ∃ c' ∈ C, c < c' ∧ w = (c : ℤ) ^ 2 + (c' : ℤ)} :=
  rfl

@[simp, grind =]
lemma mem_orderedSqSumConfig_iff {C : Set ℕ} {w : ℤ} :
    w ∈ orderedSqSumConfig C ↔
      ∃ c ∈ C, ∃ c' ∈ C, c < c' ∧ w = (c : ℤ) ^ 2 + (c' : ℤ) :=
  Iff.rfl

/-- The ordered product-plus-linear configuration
`{b₁ * b₂ + b₃ : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃} ⊆ ℤ` associated to a subset `B ⊆ ℕ`. -/
@[expose]
def orderedProdSumConfig (B : Set ℕ) : Set ℤ :=
  {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
    b₁ < b₂ ∧ b₂ < b₃ ∧ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ)}

theorem orderedProdSumConfig_def (B : Set ℕ) :
    orderedProdSumConfig B =
      {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ)} :=
  rfl

@[simp, grind =]
lemma mem_orderedProdSumConfig_iff {B : Set ℕ} {w : ℤ} :
    w ∈ orderedProdSumConfig B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ) :=
  Iff.rfl

/-- The base-point ordered product-plus-linear configuration
`{b₃, b₁ * b₂ + b₃ : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃} ⊆ ℤ` associated to a subset `B ⊆ ℕ`. -/
@[expose]
def orderedProdBaseConfig (B : Set ℕ) : Set ℤ :=
  {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
    b₁ < b₂ ∧ b₂ < b₃ ∧ (w = (b₃ : ℤ) ∨ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ))}

theorem orderedProdBaseConfig_def (B : Set ℕ) :
    orderedProdBaseConfig B =
      {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ (w = (b₃ : ℤ) ∨ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ))} :=
  rfl

@[simp, grind =]
lemma mem_orderedProdBaseConfig_iff {B : Set ℕ} {w : ℤ} :
    w ∈ orderedProdBaseConfig B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ (w = (b₃ : ℤ) ∨ w = (b₁ : ℤ) * (b₂ : ℤ) + (b₃ : ℤ)) :=
  Iff.rfl

/-- The ordered bivariate-polynomial configuration
`{p(b₁, b₂) + b₃ : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃} ⊆ ℤ` for a bivariate integer polynomial
`p ∈ ℤ[x, y]` and a subset `B ⊆ ℕ`. -/
@[expose]
def orderedBivariatePolyConfig (p : MvPolynomial (Fin 2) ℤ) (B : Set ℕ) : Set ℤ :=
  {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
    b₁ < b₂ ∧ b₂ < b₃ ∧ w = MvPolynomial.eval ![(b₁ : ℤ), (b₂ : ℤ)] p + (b₃ : ℤ)}

theorem orderedBivariatePolyConfig_def (p : MvPolynomial (Fin 2) ℤ) (B : Set ℕ) :
    orderedBivariatePolyConfig p B =
      {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ w = MvPolynomial.eval ![(b₁ : ℤ), (b₂ : ℤ)] p + (b₃ : ℤ)} :=
  rfl

@[simp, grind =]
lemma mem_orderedBivariatePolyConfig_iff {p : MvPolynomial (Fin 2) ℤ} {B : Set ℕ} {w : ℤ} :
    w ∈ orderedBivariatePolyConfig p B ↔
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ w = MvPolynomial.eval ![(b₁ : ℤ), (b₂ : ℤ)] p + (b₃ : ℤ) :=
  Iff.rfl

/-- The joint ordered bivariate-polynomial configuration
`{p_ℓ(b₁, b₂) + b₃ : 1 ≤ ℓ ≤ r, b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃} ⊆ ℤ` for a finite family
`p : Fin r → MvPolynomial (Fin 2) ℤ` and a subset `B ⊆ ℕ`. -/
@[expose]
def orderedBivariatePolyFamilyConfig {r : ℕ} (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (B : Set ℕ) : Set ℤ :=
  ⋃ ℓ : Fin r, orderedBivariatePolyConfig (p ℓ) B

theorem orderedBivariatePolyFamilyConfig_def {r : ℕ} (p : Fin r → MvPolynomial (Fin 2) ℤ)
    (B : Set ℕ) :
    orderedBivariatePolyFamilyConfig p B = ⋃ ℓ : Fin r, orderedBivariatePolyConfig (p ℓ) B :=
  rfl

@[simp, grind =]
lemma mem_orderedBivariatePolyFamilyConfig_iff {r : ℕ} {p : Fin r → MvPolynomial (Fin 2) ℤ}
    {B : Set ℕ} {w : ℤ} :
    w ∈ orderedBivariatePolyFamilyConfig p B ↔
      ∃ ℓ : Fin r, w ∈ orderedBivariatePolyConfig (p ℓ) B :=
  Set.mem_iUnion

/-- For a one-element polynomial family `![p]`, `orderedBivariatePolyFamilyConfig ![p] B`
coincides with `orderedBivariatePolyConfig p B`. -/
theorem orderedBivariatePolyFamilyConfig_singleton (p : MvPolynomial (Fin 2) ℤ) (B : Set ℕ) :
    orderedBivariatePolyFamilyConfig ![p] B = orderedBivariatePolyConfig p B := by
  ext w
  simp only [mem_orderedBivariatePolyFamilyConfig_iff]
  exact ⟨fun ⟨ℓ, hℓ⟩ ↦ by fin_cases ℓ; simpa using hℓ, fun hw ↦ ⟨0, by simpa using hw⟩⟩

/-- Equivalence between `S + t ⊆ T` (`(· + t) '' S ⊆ T`) and `S ⊆ T - t`
(`S ⊆ (· - t) '' T`) for subsets `S, T ⊆ ℤ` and a shift `t ∈ ℤ`. -/
theorem image_add_right_subset_iff_subset_image_sub {S T : Set ℤ} {t : ℤ} :
    (· + t) '' S ⊆ T ↔ S ⊆ (· - t) '' T := by
  constructor
  · intro h x hx
    exact ⟨x + t, h ⟨x, hx, rfl⟩, add_sub_cancel_right x t⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h hx
    dsimp only at hyx ⊢
    rwa [← hyx, sub_add_cancel]

/-- The product-plus-linear configuration `{b₁ * b₂ + b₃ : b₁ < b₂ < b₃}` is contained in the
base-point extension `{b₃, b₁ * b₂ + b₃ : b₁ < b₂ < b₃}`. -/
theorem orderedProdSumConfig_subset_orderedProdBaseConfig (B : Set ℕ) :
    orderedProdSumConfig B ⊆ orderedProdBaseConfig B := by
  rintro w ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h₁₂, h₂₃, rfl⟩
  exact ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h₁₂, h₂₃, Or.inr rfl⟩

/-- Specializing `orderedBivariatePolyConfig` to `p(x, y) = x * y` recovers
`orderedProdSumConfig`. -/
theorem orderedBivariatePolyConfig_mul_eq (B : Set ℕ) :
    orderedBivariatePolyConfig (MvPolynomial.X 0 * MvPolynomial.X 1) B =
      orderedProdSumConfig B := by
  ext w
  simp [orderedBivariatePolyConfig_def, orderedProdSumConfig_def]

/-- Specializing `orderedBivariatePolyConfig` to `p(x, y) = x^2` yields
`{b₁^2 + b₃ : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃}`. -/
theorem orderedBivariatePolyConfig_sq_eq (B : Set ℕ) :
    orderedBivariatePolyConfig (MvPolynomial.X 0 ^ 2) B =
      {w : ℤ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
        b₁ < b₂ ∧ b₂ < b₃ ∧ w = (b₁ : ℤ) ^ 2 + (b₃ : ℤ)} := by
  ext w
  simp [orderedBivariatePolyConfig_def]

end Configurations

/-! ### 2. Formalized Question Predicates -/

section Questions

/-- Whether every subset `A ⊆ ℕ_{≥ 1}` of positive upper Banach density contains a nonnegative
translate `{c^2 + c' : c, c' ∈ C, c < c'} + t` for some infinite `C ⊆ ℕ_{≥ 1}` and `t ≥ 0`. -/
@[expose]
def Question313 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
    ∃ C : Set ℕ, C ⊆ posNatSet ∧ C.Infinite ∧
      ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A

theorem question313_def :
    Question313 =
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ C : Set ℕ, C ⊆ posNatSet ∧ C.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  rfl

@[grind =]
lemma question313_iff :
    Question313 ↔
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ C : Set ℕ, C ⊆ posNatSet ∧ C.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  Iff.rfl

/-- Whether every subset `A ⊆ ℕ_{≥ 1}` of positive upper Banach density satisfies
`{b_i * b_j + b_k : i < j < k} ⊆ A - t` for some infinite `B ⊆ ℕ_{≥ 1}` and `t ≥ 0`. -/
@[expose]
def Question318 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℤ, 0 ≤ t ∧ orderedProdSumConfig B ⊆ (· - t) '' ((Nat.cast : ℕ → ℤ) '' A)

theorem question318_def :
    Question318 =
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ orderedProdSumConfig B ⊆ (· - t) '' ((Nat.cast : ℕ → ℤ) '' A) :=
  rfl

@[grind =]
lemma question318_iff :
    Question318 ↔
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ orderedProdSumConfig B ⊆ (· - t) '' ((Nat.cast : ℕ → ℤ) '' A) :=
  Iff.rfl

/-- Base-point generalisation `(F1)`: whether every subset `A ⊆ ℕ_{≥ 1}` of positive upper Banach
density contains `{b_k, b_i * b_j + b_k : i < j < k} + t` for some infinite `B ⊆ ℕ_{≥ 1}` and
`t ≥ 0`. -/
@[expose]
def Question33eF1 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
      ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedProdBaseConfig B ⊆ (Nat.cast : ℕ → ℤ) '' A

theorem question33eF1_def :
    Question33eF1 =
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedProdBaseConfig B ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  rfl

@[grind =]
lemma question33eF1_iff :
    Question33eF1 ↔
      ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
          ∃ t : ℤ, 0 ≤ t ∧ (· + t) '' orderedProdBaseConfig B ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  Iff.rfl

/-- Polynomial-family generalisation `(F2)`: whether for every nonempty finite family
`p₁, ..., p_r ∈ ℤ[x, y]` with `p_ℓ(0, 0) = 0`, every subset `A ⊆ ℕ_{≥ 1}` of positive upper
Banach density contains `{p_ℓ(b_i, b_j) + b_k : 1 ≤ ℓ ≤ r, i < j < k} + t` for some infinite
`B ⊆ ℕ_{≥ 1}` and `t ≥ 0`. -/
@[expose]
def Question33eF2 : Prop :=
  ∀ (r : ℕ), 1 ≤ r → ∀ (p : Fin r → MvPolynomial (Fin 2) ℤ),
    (∀ ℓ : Fin r, MvPolynomial.eval 0 (p ℓ) = 0) →
    ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
      ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
        ∃ t : ℤ, 0 ≤ t ∧
          (· + t) '' orderedBivariatePolyFamilyConfig p B ⊆ (Nat.cast : ℕ → ℤ) '' A

theorem question33eF2_def :
    Question33eF2 =
      ∀ (r : ℕ), 1 ≤ r → ∀ (p : Fin r → MvPolynomial (Fin 2) ℤ),
        (∀ ℓ : Fin r, MvPolynomial.eval 0 (p ℓ) = 0) →
        ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
          ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
            ∃ t : ℤ, 0 ≤ t ∧
              (· + t) '' orderedBivariatePolyFamilyConfig p B ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  rfl

@[grind =]
lemma question33eF2_iff :
    Question33eF2 ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ (p : Fin r → MvPolynomial (Fin 2) ℤ),
        (∀ ℓ : Fin r, MvPolynomial.eval 0 (p ℓ) = 0) →
        ∀ A : Set ℕ, A ⊆ posNatSet → 0 < Dynamics.upperBanachDensityNat A →
          ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧
            ∃ t : ℤ, 0 ≤ t ∧
              (· + t) '' orderedBivariatePolyFamilyConfig p B ⊆ (Nat.cast : ℕ → ℤ) '' A :=
  Iff.rfl

end Questions

/-! ### 3. Pronic-Residue Counting and Ackelsberg's Avoidance Construction -/

section AckelsbergConstruction

private def pronicResidues (k : ℕ) : Finset ℕ :=
  (Finset.range k).image fun n ↦ (n * n + n) % k

private lemma card_pronicResidues_le (k : ℕ) : (pronicResidues k).card ≤ k :=
  Finset.card_image_le.trans (by simp)

private lemma mem_pronicResidues_of_pos (k n : ℕ) (hk : 0 < k) :
    (n * n + n) % k ∈ pronicResidues k := by
  refine Finset.mem_image.mpr ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod]

private lemma two_mul_card_pronicResidues_le_of_odd {k : ℕ} (hk : Odd k) :
    2 * (pronicResidues k).card ≤ k + 1 := by
  obtain ⟨j, rfl⟩ := hk
  have hsub : pronicResidues (2 * j + 1) ⊆
      (Finset.range (j + 1)).image fun n ↦ (n * n + n) % (2 * j + 1) := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_range] at hn
    by_cases hnj : n ≤ j
    · exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
    · refine Finset.mem_image.mpr ⟨2 * j - n, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      have heq : ((2 * j - n : ℕ) : ZMod (2 * j + 1)) = -1 - (n : ZMod (2 * j + 1)) := by
        have h1 : ((2 * j - n : ℕ) : ZMod (2 * j + 1)) + n + 1 =
            ((2 * j + 1 : ℕ) : ZMod (2 * j + 1)) := by
          rw [← Nat.cast_add, ← Nat.cast_add_one]
          congr 1
          omega
        rw [ZMod.natCast_self] at h1
        linear_combination h1
      rw [heq]
      ring
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_range] at hcard
  omega

private lemma card_pronicResidues_mul_le {k p : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hkp : k.Coprime p) :
    (pronicResidues (k * p)).card ≤ (pronicResidues k).card * (pronicResidues p).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun r ↦ (r % k, r % p)) ?_ ?_
  · intro r hr
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mod_mod_of_dvd _ (Dvd.intro_left k rfl)]
    exact ⟨mem_pronicResidues_of_pos k n hk, mem_pronicResidues_of_pos p n hp⟩
  · intro r hr r' hr' h
    simp only [Prod.mk.injEq] at h
    have hlt : ∀ x ∈ (pronicResidues (k * p) : Set ℕ), x < k * p := by
      intro x hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact Nat.mod_lt _ (Nat.mul_pos hk hp)
    have hm : r ≡ r' [MOD k * p] := (Nat.modEq_and_modEq_iff_modEq_mul hkp).mp ⟨h.1, h.2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt r hr), Nat.mod_eq_of_lt (hlt r' hr')] at hm
    exact hm

private lemma exists_pronicResidues_small (s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 3 ^ s * (pronicResidues k).card ≤ 2 ^ s * k := by
  induction s with
  | zero =>
    exact ⟨1, Nat.one_pos, by simpa using card_pronicResidues_le 1⟩
  | succ s ih =>
    obtain ⟨k, hk, hks⟩ := ih
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (k + 3)
    have hp2 : p ≠ 2 := by omega
    have hpodd : Odd p := hp.odd_of_ne_two hp2
    have hcop : k.Coprime p := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd ↦ by
        have := Nat.le_of_dvd hk hd
        omega
    refine ⟨k * p, Nat.mul_pos hk hp.pos, ?_⟩
    have h1 := card_pronicResidues_mul_le hk hp.pos hcop
    have h2 := two_mul_card_pronicResidues_le_of_odd hpodd
    have h3 : 2 * (3 ^ (s + 1) * (pronicResidues (k * p)).card) ≤
        2 * (2 ^ (s + 1) * (k * p)) := by
      calc 2 * (3 ^ (s + 1) * (pronicResidues (k * p)).card)
          ≤ 2 * (3 ^ (s + 1) * ((pronicResidues k).card * (pronicResidues p).card)) := by gcongr
        _ = 3 * (3 ^ s * (pronicResidues k).card) * (2 * (pronicResidues p).card) := by ring
        _ ≤ 3 * (2 ^ s * k) * (p + 1) := by gcongr
        _ ≤ 2 * (2 ^ (s + 1) * (k * p)) := by
          have hp4 : 3 * (p + 1) ≤ 4 * p := by omega
          calc 3 * (2 ^ s * k) * (p + 1)
              = 2 ^ s * k * (3 * (p + 1)) := by ring
            _ ≤ 2 ^ s * k * (4 * p) := by gcongr
            _ = 2 * (2 ^ (s + 1) * (k * p)) := by ring
    omega

private lemma exists_pronicResidues_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ((pronicResidues k).card : ℝ) < δ * (k : ℝ) := by
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 / 3 : ℝ) < 1)
  obtain ⟨k, hk, hks⟩ := exists_pronicResidues_small s
  refine ⟨k, hk, ?_⟩
  have hks' : (3 : ℝ) ^ s * ((pronicResidues k).card : ℝ) ≤ (2 : ℝ) ^ s * (k : ℝ) := by
    exact_mod_cast hks
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h3 : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
  rw [div_pow] at hs
  calc ((pronicResidues k).card : ℝ)
      = ((3 : ℝ) ^ s * ((pronicResidues k).card : ℝ)) / (3 : ℝ) ^ s := by field_simp
    _ ≤ ((2 : ℝ) ^ s * (k : ℝ)) / (3 : ℝ) ^ s := by gcongr
    _ = ((2 : ℝ) ^ s / (3 : ℝ) ^ s) * (k : ℝ) := by ring
    _ < δ * (k : ℝ) := by gcongr

private lemma le_upperBanachDensityNat_of_frequently {A : Set ℕ} {c : ℝ}
    (h : ∃ᶠ N : ℕ in atTop, c ≤ (Dynamics.natIntervalCount A 0 N : ℝ) / (N : ℝ)) :
    c ≤ Dynamics.upperBanachDensityNat A := by
  have hmax : ∃ᶠ N : ℕ in atTop, c ≤ (Dynamics.maxNatIntervalCount A N : ℝ) / (N : ℝ) :=
    h.mono fun N hN ↦ hN.trans <|
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Dynamics.natIntervalCount_le_maxNatIntervalCount A 0 N))
        (Nat.cast_nonneg N)
  by_contra! hlt
  have hev := (Dynamics.tendsto_maxNatIntervalCount_div A).eventually (gt_mem_nhds hlt)
  obtain ⟨N, hge, hltN⟩ := (hmax.and_eventually hev).exists
  exact not_lt_of_ge hge hltN

private def inPronicCosetUnion (k : ℕ) (z : ℤ) : Prop :=
  ∃ r ∈ pronicResidues k, z ≡ (r : ℤ) [ZMOD (k : ℤ)]

private lemma card_filter_modEq_le (N k : ℕ) (c : ℤ) :
    ((Finset.range N).filter fun m : ℕ ↦ (m : ℤ) ≡ c [ZMOD (k : ℤ)]).card ≤ N / k + 1 := by
  classical
  calc ((Finset.range N).filter fun m : ℕ ↦ (m : ℤ) ≡ c [ZMOD (k : ℤ)]).card
      ≤ (Finset.range (N / k + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m ↦ m / k) ?_ ?_
        · intro m hm
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.le)
        · intro m hm m' hm' hdiv
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm hm'
          have hmod : m ≡ m' [MOD k] := Int.natCast_modEq_iff.mp (hm.2.trans hm'.2.symm)
          have hdiv' : m / k = m' / k := hdiv
          rw [← Nat.div_add_mod m k, ← Nat.div_add_mod m' k, hdiv', hmod]
    _ = N / k + 1 := Finset.card_range _

private lemma card_filter_inPronicCosetUnion_le (N k : ℕ) (t : ℤ)
    [DecidablePred fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)] :
    ((Finset.range N).filter fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)).card ≤
      (pronicResidues k).card * (N / k + 1) := by
  classical
  have hsub : ((Finset.range N).filter fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)) ⊆
      (pronicResidues k).biUnion fun r ↦
        (Finset.range N).filter fun m : ℕ ↦ (m : ℤ) ≡ (r : ℤ) + t [ZMOD (k : ℤ)] := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmN, r, hr, hmr⟩ := hm
    refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hmN, ?_⟩⟩
    have hadd := hmr.add_right t
    rwa [sub_add_cancel] at hadd
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ r ∈ pronicResidues k,
        ((Finset.range N).filter fun m : ℕ ↦ (m : ℤ) ≡ (r : ℤ) + t [ZMOD (k : ℤ)]).card
      ≤ ∑ _r ∈ pronicResidues k, (N / k + 1) :=
        Finset.sum_le_sum fun r _ ↦ card_filter_modEq_le N k _
    _ = (pronicResidues k).card * (N / k + 1) := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma card_filter_inPronicCosetUnion_le_real (N k : ℕ) (hk : 0 < k) (t : ℤ)
    [DecidablePred fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)] :
    (((Finset.range N).filter fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)).card : ℝ) ≤
      ((pronicResidues k).card : ℝ) / (k : ℝ) * (N : ℝ) + (k : ℝ) := by
  have h1 : (((Finset.range N).filter fun m : ℕ ↦
        inPronicCosetUnion k ((m : ℤ) - t)).card : ℝ) ≤
      ((pronicResidues k).card : ℝ) * ((N / k : ℕ) + 1 : ℝ) := by
    exact_mod_cast card_filter_inPronicCosetUnion_le N k t
  have h2 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := Nat.cast_div_le
  have h3 : ((pronicResidues k).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast card_pronicResidues_le k
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  calc (((Finset.range N).filter fun m : ℕ ↦ inPronicCosetUnion k ((m : ℤ) - t)).card : ℝ)
      ≤ ((pronicResidues k).card : ℝ) * ((N / k : ℕ) + 1 : ℝ) := h1
    _ ≤ ((pronicResidues k).card : ℝ) * ((N : ℝ) / (k : ℝ) + 1) := by gcongr
    _ = ((pronicResidues k).card : ℝ) / (k : ℝ) * (N : ℝ) +
          ((pronicResidues k).card : ℝ) := by field_simp
    _ ≤ ((pronicResidues k).card : ℝ) / (k : ℝ) * (N : ℝ) + (k : ℝ) := by linarith

private def natToInt (j : ℕ) : ℤ :=
  if j % 2 = 0 then (j / 2 : ℤ) else -((j / 2 : ℤ) + 1)

private lemma surjective_natToInt : Function.Surjective natToInt := by
  intro t
  by_cases ht : 0 ≤ t
  · refine ⟨2 * t.toNat, ?_⟩
    simp only [natToInt]
    split_ifs with h <;> omega
  · refine ⟨2 * (-t - 1).toNat + 1, ?_⟩
    simp only [natToInt]
    split_ifs with h <;> omega

private noncomputable def ackDelta (ε : ℝ) (j : ℕ) : ℝ :=
  ε / 8 * (1 / 2) ^ (j + 1)

private lemma ackDelta_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < ackDelta ε j := by
  dsimp [ackDelta]
  positivity

private noncomputable def ackModulus {ε : ℝ} (hε : 0 < ε) (j : ℕ) : ℕ :=
  (exists_pronicResidues_lt (ackDelta_pos hε j)).choose

private lemma ackModulus_spec {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    0 < ackModulus hε j ∧
      ((pronicResidues (ackModulus hε j)).card : ℝ) <
        ackDelta ε j * (ackModulus hε j : ℝ) :=
  (exists_pronicResidues_lt (ackDelta_pos hε j)).choose_spec

private noncomputable def ackThreshold {ε : ℝ} (hε : 0 < ε) (j : ℕ) : ℕ :=
  2 ^ j * (∑ i ∈ Finset.range j, ackModulus hε i) + j

private lemma strictMono_ackThreshold {ε : ℝ} (hε : 0 < ε) : StrictMono (ackThreshold hε) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  dsimp only [ackThreshold]
  rw [Finset.sum_range_succ, pow_succ]
  have hle : 2 ^ j * ∑ i ∈ Finset.range j, ackModulus hε i ≤
      2 ^ j * 2 * (∑ i ∈ Finset.range j, ackModulus hε i + ackModulus hε j) := by
    calc 2 ^ j * ∑ i ∈ Finset.range j, ackModulus hε i
        = 2 ^ j * 1 * ∑ i ∈ Finset.range j, ackModulus hε i := by ring
      _ ≤ 2 ^ j * 2 * (∑ i ∈ Finset.range j, ackModulus hε i + ackModulus hε j) := by
          gcongr <;> omega
  omega

private def ackShiftSet {ε : ℝ} (hε : 0 < ε) (j : ℕ) : Set ℕ :=
  {m : ℕ | inPronicCosetUnion (ackModulus hε j) ((m : ℤ) - natToInt j)}

private def ackExceptional {ε : ℝ} (hε : 0 < ε) : Set ℕ :=
  {m : ℕ | ∃ j : ℕ, ackThreshold hε j ≤ m ∧ m ∈ ackShiftSet hε j}

private def ackAvoidingSet {ε : ℝ} (hε : 0 < ε) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ∉ ackExceptional hε}

private lemma ackAvoidingSet_subset_posNatSet {ε : ℝ} (hε : 0 < ε) :
    ackAvoidingSet hε ⊆ posNatSet :=
  fun _ hm ↦ mem_posNatSet_iff.mpr hm.1

private lemma finite_inPronicCosetUnion_inter_shift {ε : ℝ} (hε : 0 < ε) (t : ℤ) :
    ∃ k : ℕ, 0 < k ∧
      {z : ℤ | inPronicCosetUnion k z ∧
        z + t ∈ (Nat.cast : ℕ → ℤ) '' ackAvoidingSet hε}.Finite := by
  obtain ⟨j, htj⟩ := surjective_natToInt t
  refine ⟨ackModulus hε j, (ackModulus_spec hε j).1,
    (Set.finite_Ico (-t) ((ackThreshold hε j : ℤ) - t)).subset ?_⟩
  rintro z ⟨hz, m, hmA, hm⟩
  have hmE : m ∈ ackShiftSet hε j := by
    change inPronicCosetUnion (ackModulus hε j) ((m : ℤ) - natToInt j)
    rw [htj, hm, add_sub_cancel_right]
    exact hz
  have hlt : m < ackThreshold hε j := by
    by_contra hge; exact hmA.2 ⟨j, not_lt.mp hge, hmE⟩
  simp only [Set.mem_Ico]; omega

private lemma natIntervalCount_ackAvoidingSet_lower {ε : ℝ} (hε : 0 < ε) (J : ℕ) :
    (ackThreshold hε (J + 1) : ℝ) - 1 - ε / 8 * (ackThreshold hε (J + 1) : ℝ) -
        (ackThreshold hε (J + 1) : ℝ) / (2 : ℝ) ^ (J + 1) ≤
      (Dynamics.natIntervalCount (ackAvoidingSet hε) 0 (ackThreshold hε (J + 1)) : ℝ) := by
  classical
  set N := ackThreshold hε (J + 1) with hN
  let F := (Finset.range N).filter (· ∈ ackAvoidingSet hε)
  let G := (Finset.range N).filter (· ∈ ackExceptional hε)
  have hW : Dynamics.natIntervalCount (ackAvoidingSet hε) 0 N = F.card := by
    rw [Dynamics.natIntervalCount_def, zero_add, ← Finset.range_eq_Ico]
  have h1 : N ≤ 1 + F.card + G.card := by
    have hsub : Finset.range N ⊆ ({0} ∪ F) ∪ G := fun m hm ↦ by
      by_cases h0 : m = 0
      · simp [h0]
      · by_cases hS : m ∈ ackExceptional hε
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hm, by omega, hS⟩))
    have e1 := Finset.card_le_card hsub
    have e2 := Finset.card_union_le ({0} ∪ F) G
    have e3 := Finset.card_union_le ({0} : Finset ℕ) F
    simp only [Finset.card_singleton] at e3; rw [Finset.card_range] at e1; omega
  have h2 : G ⊆ (Finset.range (J + 1)).biUnion fun j ↦
      (Finset.range N).filter fun m : ℕ ↦
        inPronicCosetUnion (ackModulus hε j) ((m : ℤ) - natToInt j) := fun m hm ↦ by
    obtain ⟨hmN, j, hj, hmE⟩ := Finset.mem_filter.mp hm
    have hjJ : j < J + 1 := by
      by_contra hcon
      have hmono := (strictMono_ackThreshold hε).monotone (not_lt.mp hcon)
      rw [Finset.mem_range] at hmN; omega
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, Finset.mem_filter.mpr ⟨hmN, hmE⟩⟩
  have h3 : (G.card : ℝ) ≤ ∑ j ∈ Finset.range (J + 1),
      (ackDelta ε j * (N : ℝ) + (ackModulus hε j : ℝ)) := by
    have hcard := (Finset.card_le_card h2).trans Finset.card_biUnion_le
    calc (G.card : ℝ)
        ≤ ∑ j ∈ Finset.range (J + 1), (((Finset.range N).filter fun m : ℕ ↦
            inPronicCosetUnion (ackModulus hε j) ((m : ℤ) - natToInt j)).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ ∑ j ∈ Finset.range (J + 1), (ackDelta ε j * (N : ℝ) + (ackModulus hε j : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (card_filter_inPronicCosetUnion_le_real N _ (ackModulus_spec hε j).1 _).trans ?_
          have hk := ackModulus_spec hε j
          have hk0 : (0 : ℝ) < (ackModulus hε j : ℝ) := by exact_mod_cast hk.1
          have hdiv : ((pronicResidues (ackModulus hε j)).card : ℝ) /
              (ackModulus hε j : ℝ) ≤ ackDelta ε j := (div_le_iff₀ hk0).mpr hk.2.le
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          nlinarith
  have h4 : ∑ j ∈ Finset.range (J + 1), ackDelta ε j ≤ ε / 8 := by
    dsimp only [ackDelta]; rw [← Finset.mul_sum]
    have hsum := sum_geometric_two_le (J + 1)
    have hgeom : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      calc ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (j + 1)
          = (1 / 2 : ℝ) * ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (1 / 2 : ℝ) * 2 := by gcongr
        _ = 1 := by norm_num
    calc ε / 8 * ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ (j + 1)
        ≤ ε / 8 * 1 := by gcongr
      _ = ε / 8 := mul_one _
  have h5 : (∑ j ∈ Finset.range (J + 1), (ackModulus hε j : ℝ)) ≤
      (N : ℝ) / (2 : ℝ) ^ (J + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hN_ge : 2 ^ (J + 1) * (∑ i ∈ Finset.range (J + 1), ackModulus hε i) ≤ N := by
      rw [hN]; dsimp only [ackThreshold]; omega
    calc (∑ j ∈ Finset.range (J + 1), (ackModulus hε j : ℝ)) * (2 : ℝ) ^ (J + 1)
        = ((2 ^ (J + 1) * (∑ i ∈ Finset.range (J + 1), ackModulus hε i) : ℕ) : ℝ) := by
            push_cast; ring
      _ ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have h6 : (G.card : ℝ) ≤ ε / 8 * (N : ℝ) + (N : ℝ) / (2 : ℝ) ^ (J + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h3
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have h1' : (N : ℝ) ≤ 1 + (F.card : ℝ) + (G.card : ℝ) := by exact_mod_cast h1
  rw [hW]; linarith

private lemma upperBanachDensityNat_ackAvoidingSet_gt {ε : ℝ} (hε : 0 < ε) :
    1 - ε < Dynamics.upperBanachDensityNat (ackAvoidingSet hε) := by
  have hge : 1 - ε / 2 ≤ Dynamics.upperBanachDensityNat (ackAvoidingSet hε) := by
    apply le_upperBanachDensityNat_of_frequently
    rw [Filter.frequently_atTop]; intro N₀
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 8)
      (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (8 / ε)
    let J := max (max N₀ n₁) n₂
    refine ⟨ackThreshold hε (J + 1), ?_, ?_⟩
    · have h0 : N₀ ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
      exact le_trans (by omega : N₀ ≤ J + 1) ((strictMono_ackThreshold hε).id_le (J + 1))
    · have hc := natIntervalCount_ackAvoidingSet_lower hε J
      set N := ackThreshold hε (J + 1)
      have hNJ : J + 1 ≤ N := (strictMono_ackThreshold hε).id_le (J + 1)
      have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNJ' : ((J + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNJ
      have hJn₂ : (n₂ : ℝ) ≤ (J : ℝ) := by exact_mod_cast le_max_right _ _
      have h1N : (1 : ℝ) ≤ (N : ℝ) * (ε / 8) := by
        have hltN : 8 / ε < (N : ℝ) := by push_cast at hNJ'; linarith
        rw [div_lt_iff₀ hε] at hltN; linarith
      have hpow : (1 / 2 : ℝ) ^ (J + 1) ≤ ε / 8 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
          have h1 := le_max_right N₀ n₁; have h2 := le_max_left (max N₀ n₁) n₂; omega)).trans hn₁.le
      have hdiv : (N : ℝ) / (2 : ℝ) ^ (J + 1) = (N : ℝ) * (1 / 2 : ℝ) ^ (J + 1) := by
        rw [div_eq_mul_inv, one_div, inv_pow]
      rw [le_div_iff₀ hN0]
      have hpowN : (N : ℝ) * (1 / 2 : ℝ) ^ (J + 1) ≤ (N : ℝ) * (ε / 8) := by gcongr
      nlinarith
  linarith

private lemma exists_infinite_mod_class {B : Set ℕ} (hB : B.Infinite) {k : ℕ} (hk : 0 < k) :
    ∃ n < k, {b ∈ B | b % k = n}.Infinite := by
  by_contra! hfin
  exact hB (((Set.finite_lt_nat k).biUnion fun n hn ↦ hfin n hn).subset fun b hb ↦
    Set.mem_biUnion (Nat.mod_lt b hk) ⟨hb, rfl⟩)

private lemma inPronicCosetUnion_of_modEq {k n : ℕ} (hk : 0 < k) {w : ℕ}
    (hw : w ≡ n * n + n [MOD k]) : inPronicCosetUnion k (w : ℤ) :=
  ⟨(n * n + n) % k, mem_pronicResidues_of_pos k n hk,
    Int.natCast_modEq_iff.mpr (hw.trans (Nat.mod_modEq _ _).symm)⟩

private lemma finite_of_orderedProdSumConfig_shift_subset {ε : ℝ} (hε : 0 < ε) (t : ℤ)
    (B : Set ℕ)
    (hB : (· + t) '' orderedProdSumConfig B ⊆ (Nat.cast : ℕ → ℤ) '' ackAvoidingSet hε) :
    B.Finite := by
  by_contra hinf
  obtain ⟨k, hk, hfin⟩ := finite_inPronicCosetUnion_inter_shift hε t
  obtain ⟨n, hn, hB'⟩ := exists_infinite_mod_class hinf hk
  obtain ⟨x, hx⟩ := hB'.nonempty
  obtain ⟨y, hy, hxy⟩ := hB'.exists_gt x
  have hZ : ({z ∈ B | z % k = n} \ {z : ℕ | z ≤ y}).Infinite :=
    hB'.sdiff (Set.finite_le_nat y)
  apply (hZ.image (f := fun z : ℕ ↦ ((x * y + z : ℕ) : ℤ)) ?_) (hfin.subset ?_)
  · intro a _ b _ hab
    simp only [Nat.cast_add, Nat.cast_mul] at hab
    omega
  · rintro _ ⟨z, ⟨⟨hzB, hzk⟩, hzy⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, not_le] at hzy
    refine ⟨inPronicCosetUnion_of_modEq hk (n := n) ?_, ?_⟩
    · have hx' : x ≡ n [MOD k] := by rw [Nat.ModEq, hx.2, Nat.mod_eq_of_lt hn]
      have hy' : y ≡ n [MOD k] := by rw [Nat.ModEq, hy.2, Nat.mod_eq_of_lt hn]
      have hz' : z ≡ n [MOD k] := by rw [Nat.ModEq, hzk, Nat.mod_eq_of_lt hn]
      exact (hx'.mul hy').add hz'
    · refine hB ⟨((x * y + z : ℕ) : ℤ), ⟨x, hx.1, y, hy.1, z, hzB, hxy, hzy, ?_⟩, rfl⟩
      push_cast
      rfl

private lemma finite_of_orderedSqSumConfig_shift_subset {ε : ℝ} (hε : 0 < ε) (t : ℤ)
    (C : Set ℕ)
    (hC : (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' ackAvoidingSet hε) :
    C.Finite := by
  by_contra hinf
  obtain ⟨k, hk, hfin⟩ := finite_inPronicCosetUnion_inter_shift hε t
  obtain ⟨n, hn, hC'⟩ := exists_infinite_mod_class hinf hk
  obtain ⟨x, hx⟩ := hC'.nonempty
  have hZ : ({y ∈ C | y % k = n} \ {y : ℕ | y ≤ x}).Infinite :=
    hC'.sdiff (Set.finite_le_nat x)
  apply (hZ.image (f := fun y : ℕ ↦ ((x ^ 2 + y : ℕ) : ℤ)) ?_) (hfin.subset ?_)
  · intro a _ b _ hab
    simp only [Nat.cast_add, Nat.cast_pow] at hab
    omega
  · rintro _ ⟨y, ⟨⟨hyC, hyk⟩, hxy⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, not_le] at hxy
    refine ⟨inPronicCosetUnion_of_modEq hk (n := n) ?_, ?_⟩
    · have hx' : x ≡ n [MOD k] := by rw [Nat.ModEq, hx.2, Nat.mod_eq_of_lt hn]
      have hy' : y ≡ n [MOD k] := by rw [Nat.ModEq, hyk, Nat.mod_eq_of_lt hn]
      rw [pow_two]
      exact (hx'.mul hx').add hy'
    · refine hC ⟨((x ^ 2 + y : ℕ) : ℤ), ⟨x, hx.1, y, hyC, hxy, ?_⟩, rfl⟩
      push_cast
      rfl

/-- For every `ε > 0`, there exists `A ⊆ ℕ_{≥ 1}` with `d^*(A) > 1 - ε` such that every subset
`B ⊆ ℕ` having a shift `{b₁ * b₂ + b₃ : b₁ < b₂ < b₃} + t ⊆ A` or
`{b₁^2 + b₂ : b₁ < b₂} + t ⊆ A` (`t ∈ ℤ`) is finite. -/
theorem ackelsberg_exists_avoiding_prod_and_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.upperBanachDensityNat A ∧
      (∀ (B : Set ℕ) (t : ℤ),
        (· + t) '' orderedProdSumConfig B ⊆ (Nat.cast : ℕ → ℤ) '' A → B.Finite) ∧
      (∀ (C : Set ℕ) (t : ℤ),
        (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A → C.Finite) :=
  ⟨ackAvoidingSet hε, ackAvoidingSet_subset_posNatSet hε,
    upperBanachDensityNat_ackAvoidingSet_gt hε,
    fun B t hB ↦ finite_of_orderedProdSumConfig_shift_subset hε t B hB,
    fun C t hC ↦ finite_of_orderedSqSumConfig_shift_subset hε t C hC⟩

/-- For every `ε > 0`, there exists `A ⊆ ℕ_{≥ 1}` with `d^*(A) > 1 - ε` such that whenever
`B ⊆ ℕ_{≥ 1}`, `t ∈ ℤ`, and `{b₁ * b₂ + b₃ + t : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃} ⊆ A`, the set `B`
is finite. -/
theorem ackelsberg_exists_avoiding_orderedProdSumConfig {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.upperBanachDensityNat A ∧
      ∀ (B : Set ℕ) (t : ℤ), B ⊆ posNatSet →
        (· + t) '' orderedProdSumConfig B ⊆ (Nat.cast : ℕ → ℤ) '' A → B.Finite := by
  obtain ⟨A, hApos, hd, hprod, -⟩ := ackelsberg_exists_avoiding_prod_and_sq hε
  exact ⟨A, hApos, hd, fun B t _ hB ↦ hprod B t hB⟩

/-- For every `ε > 0`, there exists `A ⊆ ℕ_{≥ 1}` with `d^*(A) > 1 - ε` such that whenever
`C ⊆ ℕ_{≥ 1}`, `t ∈ ℤ`, and `{c^2 + c' + t : c, c' ∈ C, c < c'} ⊆ A`, the set `C` is finite. -/
theorem ackelsberg_exists_avoiding_orderedSqSumConfig {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.upperBanachDensityNat A ∧
      ∀ (C : Set ℕ) (t : ℤ), C ⊆ posNatSet →
        (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A → C.Finite := by
  obtain ⟨A, hApos, hd, -, hsq⟩ := ackelsberg_exists_avoiding_prod_and_sq hε
  exact ⟨A, hApos, hd, fun C t _ hC ↦ hsq C t hC⟩

/-- There exists a subset `A ⊆ ℕ_{≥ 1}` of positive upper Banach density such that no infinite
`B ⊆ ℕ_{≥ 1}` and `t ≥ 0` satisfy `{b_i * b_j + b_k : i < j < k} ⊆ A - t`. -/
theorem not_question318 : ¬ Question318 := by
  intro hQ
  obtain ⟨A, hApos, hd, havoid⟩ :=
    ackelsberg_exists_avoiding_orderedProdSumConfig (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨B, hBpos, hBinf, t, -, hBt⟩ := hQ A hApos (by linarith)
  exact hBinf (havoid B t hBpos (image_add_right_subset_iff_subset_image_sub.mpr hBt))

/-- There exists a subset `A ⊆ ℕ_{≥ 1}` of positive upper Banach density such that no infinite
`C ⊆ ℕ_{≥ 1}` and `t ≥ 0` satisfy `{c^2 + c' : c < c'} + t ⊆ A`. -/
theorem not_question313 : ¬ Question313 := by
  intro hQ
  obtain ⟨A, hApos, hd, havoid⟩ :=
    ackelsberg_exists_avoiding_orderedSqSumConfig (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hCpos, hCinf, t, -, hCt⟩ := hQ A hApos (by linarith)
  exact hCinf (havoid C t hCpos hCt)

end AckelsbergConstruction

/-! ### 4. Negative Resolution of `(F1)` and `(F2)` via `p₁(x, y) = x * y` -/

section MainProposition

/-- For every `ε > 0`, there exists `A ⊆ ℕ_{≥ 1}` with `d^*(A) > 1 - ε` such that for no `t ∈ ℤ`
and no infinite `B ⊆ ℕ_{≥ 1}` does `A - t` contain `{b_k, b_i * b_j + b_k : i < j < k}` or
`{p₁(b_i, b_j) + b_k : i < j < k}` for the one-element family `p₁(x, y) = x * y`. -/
theorem prop_u33e {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.upperBanachDensityNat A ∧
      ∀ (t : ℤ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite →
        ¬ (orderedProdBaseConfig B ⊆ (· - t) '' ((Nat.cast : ℕ → ℤ) '' A)) ∧
        ¬ (orderedBivariatePolyFamilyConfig ![MvPolynomial.X 0 * MvPolynomial.X 1] B ⊆
          (· - t) '' ((Nat.cast : ℕ → ℤ) '' A)) := by
  obtain ⟨A, hApos, hd, havoid⟩ := ackelsberg_exists_avoiding_orderedProdSumConfig hε
  refine ⟨A, hApos, hd, fun t B hBpos hBinf ↦ ⟨fun hF1 ↦ ?_, fun hF2 ↦ ?_⟩⟩
  · have hsub : orderedProdSumConfig B ⊆ (· - t) '' ((Nat.cast : ℕ → ℤ) '' A) :=
      (orderedProdSumConfig_subset_orderedProdBaseConfig B).trans hF1
    exact hBinf (havoid B t hBpos (image_add_right_subset_iff_subset_image_sub.mpr hsub))
  · rw [orderedBivariatePolyFamilyConfig_singleton, orderedBivariatePolyConfig_mul_eq] at hF2
    exact hBinf (havoid B t hBpos (image_add_right_subset_iff_subset_image_sub.mpr hF2))

/-- Base-point generalisation `(F1)` has a negative answer. -/
theorem not_question33eF1 : ¬ Question33eF1 := by
  intro hQ
  obtain ⟨A, hApos, hd, hA⟩ := prop_u33e (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨B, hBpos, hBinf, t, -, hBt⟩ := hQ A hApos (by linarith)
  exact (hA t B hBpos hBinf).1 (image_add_right_subset_iff_subset_image_sub.mp hBt)

/-- Polynomial-family generalisation `(F2)` has a negative answer, witnessed by the one-element
family `p₁(x, y) = x * y` satisfying `p₁(0, 0) = 0`. -/
theorem not_question33eF2 : ¬ Question33eF2 := by
  intro hQ
  obtain ⟨A, hApos, hd, hA⟩ := prop_u33e (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨B, hBpos, hBinf, t, -, hBt⟩ :=
    hQ 1 le_rfl ![MvPolynomial.X 0 * MvPolynomial.X 1]
      (fun ℓ ↦ by fin_cases ℓ; simp) A hApos (by linarith)
  exact (hA t B hBpos hBinf).2 (image_add_right_subset_iff_subset_image_sub.mp hBt)

end MainProposition

/-! ### 5. Odd-Index Thinning and Second Disproof of `(F2)` via `p₁(x, y) = x^2` -/

section OddIndexThinningAndSquareFamily

/-- For any infinite subset `B ⊆ ℕ`, its odd-indexed subsequence
`C = {b₁, b₃, b₅, ...}` (realized as `Set.range fun i ↦ Nat.nth (· ∈ B) (2 * i)`) is an infinite
subset of `B` such that `{c^2 + c' : c, c' ∈ C, c < c'}` is contained in
`{b₁^2 + b₃ : b₁, b₂, b₃ ∈ B, b₁ < b₂ < b₃}`. -/
theorem exists_odd_index_thinning {B : Set ℕ} (hB : B.Infinite) :
    ∃ C ⊆ B, C.Infinite ∧
      orderedSqSumConfig C ⊆ orderedBivariatePolyConfig (MvPolynomial.X 0 ^ 2) B := by
  have hBpred : (Set.ofPred fun n : ℕ ↦ n ∈ B).Infinite := hB
  have hmono : StrictMono (Nat.nth (· ∈ B)) := Nat.nth_strictMono hBpred
  refine ⟨Set.range fun i : ℕ ↦ Nat.nth (· ∈ B) (2 * i), ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Nat.nth_mem_of_infinite hBpred (2 * i)
  · exact Set.infinite_range_of_injective fun i j hij ↦ by
      have h2 := hmono.injective hij
      omega
  · rintro w ⟨c, ⟨i, rfl⟩, c', ⟨i', rfl⟩, hlt, rfl⟩
    have hii' : 2 * i < 2 * i' := hmono.lt_iff_lt.mp hlt
    rw [orderedBivariatePolyConfig_sq_eq]
    exact ⟨Nat.nth (· ∈ B) (2 * i), Nat.nth_mem_of_infinite hBpred (2 * i),
      Nat.nth (· ∈ B) (2 * i + 1), Nat.nth_mem_of_infinite hBpred (2 * i + 1),
      Nat.nth (· ∈ B) (2 * i'), Nat.nth_mem_of_infinite hBpred (2 * i'),
      hmono (by omega), hmono (by omega), rfl⟩

/-- For every `ε > 0`, there exists `A ⊆ ℕ_{≥ 1}` with `d^*(A) > 1 - ε` such that for no `t ∈ ℤ`
and no infinite `B ⊆ ℕ_{≥ 1}` does `A` contain `{b_i^2 + b_k : i < j < k} + t`, deduced from
`{c^2 + c' : c < c'}` avoidance by thinning `B` to its odd-indexed subsequence. -/
theorem prop_u33e_F2_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, A ⊆ posNatSet ∧ 1 - ε < Dynamics.upperBanachDensityNat A ∧
      ∀ (t : ℤ) (B : Set ℕ), B ⊆ posNatSet → B.Infinite →
        ¬ ((· + t) ''
          orderedBivariatePolyFamilyConfig ![MvPolynomial.X 0 ^ 2] B ⊆
            (Nat.cast : ℕ → ℤ) '' A) := by
  obtain ⟨A, hApos, hd, havoid⟩ := ackelsberg_exists_avoiding_orderedSqSumConfig hε
  refine ⟨A, hApos, hd, fun t B hBpos hBinf hsub ↦ ?_⟩
  obtain ⟨C, hCB, hCinf, hCconfig⟩ := exists_odd_index_thinning hBinf
  rw [orderedBivariatePolyFamilyConfig_singleton] at hsub
  have hCsub : (· + t) '' orderedSqSumConfig C ⊆ (Nat.cast : ℕ → ℤ) '' A :=
    (Set.image_mono hCconfig).trans hsub
  exact hCinf (havoid C t (hCB.trans hBpos) hCsub)

/-- Second disproof of polynomial-family generalisation `(F2)` via the one-element family
`p₁(x, y) = x^2` satisfying `p₁(0, 0) = 0`. -/
theorem not_question33eF2_via_sq : ¬ Question33eF2 := by
  intro hQ
  obtain ⟨A, hApos, hd, hA⟩ := prop_u33e_F2_sq (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨B, hBpos, hBinf, t, -, hBt⟩ :=
    hQ 1 le_rfl ![MvPolynomial.X 0 ^ 2]
      (fun ℓ ↦ by fin_cases ℓ; simp) A hApos (by linarith)
  exact hA t B hBpos hBinf hBt

end OddIndexThinningAndSquareFamily

end Papers.arxiv_2610_39637
