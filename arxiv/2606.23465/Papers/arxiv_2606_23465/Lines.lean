module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Step-1 Boolean Degree One Functions on Lines

This module formalizes Section 3 of `arXiv:2606.23465`, proving under
standard Lean axioms that every Boolean degree one function $f : J_q(n, 2) \to \mathbb{R}$
($n \ge 3$) whose point coefficients lie in $\{-(q - 1)/q, 0, 1/q, 1\}$ is trivial.

## Main declarations

- **Step-1 coefficients and lines**: `IsStep1Coeff`, `isStep1Coeff_def`, `isStep1Coeff_iff`,
  `linePoints`, `linePoints_def`, `mem_linePoints_iff`, `card_linePoints`.
- **Line coefficient classification**: `line_coeff_counts` and
  `line_coeff_zero_one_dichotomy`.
- **Main theorem for lines**: `zeroOneSubspace`,
  `isTrivial_of_coeff_mem_four_values`, and `isTrivial_of_coeff_mem_four_values'`.

## Source correspondence

From `exposition.tex` (`arXiv:2606.23465v2`, Section 3):
- Lemma 3.2 (`exposition.tex:314-321`): `line_coeff_counts` and `line_coeff_zero_one_dichotomy`.
- Proposition 3.1 (`exposition.tex:299-310`): `isTrivial_of_coeff_mem_four_values` and
  `isTrivial_of_coeff_mem_four_values'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

section Step1CoeffsAndLines

/-- The four permissible point-coefficient values $\{-(q - 1)/q, 0, 1/q, 1\}$ arising from
Step 1 of the proof for $J_q(n, 2)$ over a finite field $F$ of cardinality $q$. -/
@[nolint defsWithUnderscore]
def IsStep1Coeff (F : Type*) [Fintype F] (x : ℝ) : Prop :=
  x ∈ ({-((Fintype.card F : ℝ) - 1) / Fintype.card F, 0, (Fintype.card F : ℝ)⁻¹, 1} : Set ℝ)

/-- Definitional characterization of `IsStep1Coeff`. -/
theorem isStep1Coeff_def (F : Type*) [Fintype F] (x : ℝ) :
    IsStep1Coeff F x ↔
      x ∈ ({-((Fintype.card F : ℝ) - 1) / Fintype.card F, 0, (Fintype.card F : ℝ)⁻¹, 1} : Set ℝ) :=
  Iff.rfl

/-- Explicit four-way disjunction characterizing `IsStep1Coeff F x`. -/
theorem isStep1Coeff_iff (F : Type*) [Fintype F] (x : ℝ) :
    IsStep1Coeff F x ↔
      x = -((Fintype.card F : ℝ) - 1) / Fintype.card F ∨ x = 0 ∨
        x = (Fintype.card F : ℝ)⁻¹ ∨ x = 1 := by
  simp [IsStep1Coeff]

/-- The finite set of projective points contained in a line $\ell \in J_q(n, 2)$. -/
@[expose, nolint defsWithUnderscore] noncomputable def linePoints
    {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : GrassmannScheme F n 2) : Finset (GrassmannPoint F n) :=
  @Finset.filter _ (fun p ↦ p.1 ≤ ℓ.1) (Classical.decPred _) Finset.univ

/-- Definitional characterization of `linePoints`. -/
theorem linePoints_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : GrassmannScheme F n 2) :
    linePoints ℓ = @Finset.filter _ (fun p ↦ p.1 ≤ ℓ.1) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `linePoints ℓ` holds iff `p.1 ≤ ℓ.1`. -/
@[simp, grind =]
theorem mem_linePoints_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {ℓ : GrassmannScheme F n 2} {p : GrassmannPoint F n} :
    p ∈ linePoints ℓ ↔ p.1 ≤ ℓ.1 := by
  classical
  simp [linePoints]

private lemma qBinom_two_one_real (q : ℕ) : qBinom (q : ℝ) 2 1 = (q : ℝ) + 1 := by
  have h : qBinom (q : ℝ) 2 1 = (q : ℝ) ^ 1 * qBinom (q : ℝ) 1 1 + qBinom (q : ℝ) 1 0 :=
    qBinom_succ_succ (q : ℝ) 1 0
  rw [h, qBinom_self, qBinom_zero_right, pow_one, mul_one]

private lemma qBinom_one_one_real (q : ℕ) : qBinom (q : ℝ) 1 1 = 1 :=
  qBinom_self (q : ℝ) 1

/-- Every line $\ell \in J_q(n, 2)$ contains exactly $q + 1$ points. -/
theorem card_linePoints {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : GrassmannScheme F n 2) :
    (linePoints ℓ).card = Fintype.card F + 1 := by
  classical
  have hsum : (∑ p : GrassmannPoint F n, xPoint p ℓ) = ((linePoints ℓ).card : ℝ) := by
    have h1 : (∑ p : GrassmannPoint F n, xPoint p ℓ) =
        ∑ p : GrassmannPoint F n, if p ∈ linePoints ℓ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 ≤ ℓ.1 <;> simp [hp]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, mul_one]
  have hq := sum_xPoint_eq_qBinom ℓ
  rw [hsum, qBinom_two_one_real] at hq
  exact Nat.cast_injective (by simpa [Nat.cast_add, Nat.cast_one] using hq)

end Step1CoeffsAndLines

section LineCoefficients

private lemma card_ge_two_of_field (F : Type*) [Field F] [Fintype F] :
    2 ≤ Fintype.card F :=
  Nat.succ_le_of_lt (Fintype.one_lt_card : 1 < Fintype.card F)

private lemma step1_values_ne {q : ℕ} (hq : 2 ≤ q) :
    (-((q : ℝ) - 1) / (q : ℝ) ≠ 0) ∧
    (-((q : ℝ) - 1) / (q : ℝ) ≠ (q : ℝ)⁻¹) ∧
    (-((q : ℝ) - 1) / (q : ℝ) ≠ 1) ∧
    ((q : ℝ)⁻¹ ≠ 0) ∧
    ((q : ℝ)⁻¹ ≠ 1) ∧
    ((1 : ℝ) ≠ 0) := by
  have hq_ge : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hinv_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
  have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hneg : -((q : ℝ) - 1) / (q : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith) hq_pos
  refine ⟨hneg.ne, (hneg.trans hinv_pos).ne, (hneg.trans zero_lt_one).ne,
    hinv_pos.ne', hinv_lt.ne, one_ne_zero⟩

private lemma linePoints_filter_eq_not {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {c : GrassmannPoint F n → ℝ} (hc_mem : ∀ p, IsStep1Coeff F (c p))
    (ℓ : GrassmannScheme F n 2) :
    let q := Fintype.card F
    (((linePoints ℓ).filter (fun p ↦ ¬ c p = 0)).filter (fun p ↦ ¬ c p = 1)).filter
        (fun p ↦ ¬ c p = (q : ℝ)⁻¹) =
      (linePoints ℓ).filter (fun p ↦ c p = -((q : ℝ) - 1) / (q : ℝ)) := by
  classical
  dsimp only
  obtain ⟨h0, hinv, h1, _, _, _⟩ := step1_values_ne (card_ge_two_of_field F)
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨hp, hne0⟩, hne1⟩, hneinv⟩
    rcases (isStep1Coeff_iff F (c p)).mp (hc_mem p) with ha | hd | hb | hc1
    · exact ⟨hp, ha⟩
    · exact absurd hd hne0
    · exact absurd hb hneinv
    · exact absurd hc1 hne1
  · rintro ⟨hp, ha⟩
    refine ⟨⟨⟨hp, ?_⟩, ?_⟩, ?_⟩ <;> intro h <;> rw [ha] at h
    · exact h0 h
    · exact h1 h
    · exact hinv h

private lemma linePoints_card_partition {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {c : GrassmannPoint F n → ℝ} (hc_mem : ∀ p, IsStep1Coeff F (c p))
    (ℓ : GrassmannScheme F n 2) :
    let q := Fintype.card F
    ((linePoints ℓ).filter (fun p ↦ c p = -((q : ℝ) - 1) / (q : ℝ))).card +
      ((linePoints ℓ).filter (fun p ↦ c p = (q : ℝ)⁻¹)).card +
      ((linePoints ℓ).filter (fun p ↦ c p = 1)).card +
      ((linePoints ℓ).filter (fun p ↦ c p = 0)).card =
      Fintype.card F + 1 := by
  classical
  dsimp only
  obtain ⟨_, _, _, hinv0, hinv1, h10⟩ := step1_values_ne (card_ge_two_of_field F)
  let S := linePoints ℓ
  have h1 : S.card = (S.filter (fun p ↦ c p = 0)).card + (S.filter (fun p ↦ ¬ c p = 0)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  let S₁ := S.filter (fun p ↦ ¬ c p = 0)
  have h2 : S₁.card =
      (S₁.filter (fun p ↦ c p = 1)).card + (S₁.filter (fun p ↦ ¬ c p = 1)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hS1c : S₁.filter (fun p ↦ c p = 1) = S.filter (fun p ↦ c p = 1) := by
    ext p
    simp only [S₁, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hc1⟩ ↦ ⟨hp, hc1⟩, fun ⟨hp, hc1⟩ ↦ ⟨⟨hp, hc1 ▸ h10⟩, hc1⟩⟩
  let S₂ := S₁.filter (fun p ↦ ¬ c p = 1)
  have h3 : S₂.card =
      (S₂.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹)).card +
        (S₂.filter (fun p ↦ ¬ c p = (Fintype.card F : ℝ)⁻¹)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hS2b : S₂.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹) =
      S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹) := by
    ext p
    simp only [S₂, S₁, Finset.mem_filter]
    refine ⟨fun ⟨⟨⟨hp, _⟩, _⟩, hb⟩ ↦ ⟨hp, hb⟩, fun ⟨hp, hb⟩ ↦ ⟨⟨⟨hp, ?_⟩, ?_⟩, hb⟩⟩
    · rw [hb]; exact hinv0
    · rw [hb]; exact hinv1
  have hS2a : S₂.filter (fun p ↦ ¬ c p = (Fintype.card F : ℝ)⁻¹) =
      S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :=
    linePoints_filter_eq_not hc_mem ℓ
  rw [hS1c] at h2
  rw [hS2b, hS2a] at h3
  have hcard := card_linePoints ℓ
  dsimp only [S, S₁, S₂] at h1 h2 h3
  omega

private lemma sum_linePoints_eval {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ}
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (ℓ : GrassmannScheme F n 2) :
    let q := Fintype.card F
    let a := ((linePoints ℓ).filter (fun p ↦ c p = -((q : ℝ) - 1) / (q : ℝ))).card
    let b := ((linePoints ℓ).filter (fun p ↦ c p = (q : ℝ)⁻¹)).card
    let c₁ := ((linePoints ℓ).filter (fun p ↦ c p = 1)).card
    f ℓ = (a : ℝ) * (-((q : ℝ) - 1) / (q : ℝ)) + (b : ℝ) * (q : ℝ)⁻¹ + (c₁ : ℝ) := by
  classical
  dsimp only
  obtain ⟨_, _, _, hinv0, hinv1, h10⟩ := step1_values_ne (card_ge_two_of_field F)
  let S := linePoints ℓ
  have hfℓ : f ℓ = ∑ p ∈ S, c p := by
    rw [hc_eq ℓ]
    have hsplit : (∑ p : GrassmannPoint F n, c p * xPoint p ℓ) =
        ∑ p : GrassmannPoint F n, if p ∈ S then c p else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1 ≤ ℓ.1 <;> simp [S, hp]
    rw [hsplit, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1 : ∑ p ∈ S, c p =
      (∑ p ∈ S.filter (fun p ↦ c p = 0), c p) +
        (∑ p ∈ S.filter (fun p ↦ ¬ c p = 0), c p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hd_sum : ∑ p ∈ S.filter (fun p ↦ c p = 0), c p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ (Finset.mem_filter.mp hp).2
  let S₁ := S.filter (fun p ↦ ¬ c p = 0)
  have h2 : ∑ p ∈ S₁, c p =
      (∑ p ∈ S₁.filter (fun p ↦ c p = 1), c p) +
        (∑ p ∈ S₁.filter (fun p ↦ ¬ c p = 1), c p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS1c : S₁.filter (fun p ↦ c p = 1) = S.filter (fun p ↦ c p = 1) := by
    ext p
    simp only [S₁, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp, _⟩, hc1⟩ ↦ ⟨hp, hc1⟩, fun ⟨hp, hc1⟩ ↦ ⟨⟨hp, hc1 ▸ h10⟩, hc1⟩⟩
  have hc_sum : ∑ p ∈ S.filter (fun p ↦ c p = 1), c p =
      ((S.filter (fun p ↦ c p = 1)).card : ℝ) := by
    have hconst : ∑ p ∈ S.filter (fun p ↦ c p = 1), c p =
        ∑ _p ∈ S.filter (fun p ↦ c p = 1), (1 : ℝ) :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  let S₂ := S₁.filter (fun p ↦ ¬ c p = 1)
  have h3 : ∑ p ∈ S₂, c p =
      (∑ p ∈ S₂.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹), c p) +
        (∑ p ∈ S₂.filter (fun p ↦ ¬ c p = (Fintype.card F : ℝ)⁻¹), c p) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS2b : S₂.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹) =
      S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹) := by
    ext p
    simp only [S₂, S₁, Finset.mem_filter]
    refine ⟨fun ⟨⟨⟨hp, _⟩, _⟩, hb⟩ ↦ ⟨hp, hb⟩, fun ⟨hp, hb⟩ ↦ ⟨⟨⟨hp, ?_⟩, ?_⟩, hb⟩⟩
    · rw [hb]; exact hinv0
    · rw [hb]; exact hinv1
  have hb_sum : ∑ p ∈ S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹), c p =
      ((S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹)).card : ℝ) * (Fintype.card F : ℝ)⁻¹ := by
    have hconst : ∑ p ∈ S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹), c p =
        ∑ _p ∈ S.filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹), (Fintype.card F : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hS2a : S₂.filter (fun p ↦ ¬ c p = (Fintype.card F : ℝ)⁻¹) =
      S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :=
    linePoints_filter_eq_not hc_mem ℓ
  have ha_sum :
      ∑ p ∈ S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)), c p =
        ((S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card : ℝ) *
          (-((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) := by
    have hconst :
        ∑ p ∈ S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)), c p =
          ∑ _p ∈ S.filter (fun p ↦ c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)),
            (-((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :=
      Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfℓ, h1, hd_sum, zero_add, h2, hS1c, hc_sum, h3, hS2b, hb_sum, hS2a, ha_sum]
  ring

private lemma nat_tuple_of_line_relations {q a b c₁ d : ℕ} (hq : 2 ≤ q)
    (hsum : a + b + c₁ + d = q + 1)
    (heq : -((q : ℤ) - 1) * (a : ℤ) + (b : ℤ) + (q : ℤ) * (c₁ : ℤ) = 0 ∨
      -((q : ℤ) - 1) * (a : ℤ) + (b : ℤ) + (q : ℤ) * (c₁ : ℤ) = (q : ℤ)) :
    (a, b, c₁, d) = (0, 0, 0, q + 1) ∨
      (a, b, c₁, d) = (0, 0, 1, q) ∨
      (a, b, c₁, d) = (0, q, 0, 1) ∨
      (a, b, c₁, d) = (1, q - 1, 0, 1) ∨
      (a, b, c₁, d) = (1, q - 1, 1, 0) ∨
      (a, b, c₁, d) = (2, q - 2, 1, 0) := by
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hdiv : ∃ k : ℤ, ((a + b : ℕ) : ℤ) = (q : ℤ) * k := by
    rcases heq with h0 | hq1
    · refine ⟨(a : ℤ) - (c₁ : ℤ), ?_⟩
      push_cast
      linarith
    · refine ⟨(a : ℤ) - (c₁ : ℤ) + 1, ?_⟩
      push_cast
      linarith
  obtain ⟨k, hk⟩ := hdiv
  have hk_nonneg : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ Nat.cast_nonneg (a + b)) (by linarith)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hab_mul : a + b = q * m := Int.ofNat.inj (by simpa [Nat.cast_mul] using hk)
  rcases m with _ | _ | m
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    simp at hsum
    simp only [Nat.cast_zero, mul_zero, zero_add] at heq
    rcases heq with hc0 | hc1
    · have hc₁0 : (c₁ : ℤ) = 0 := by nlinarith
      have hc₁_eq : c₁ = 0 := Int.ofNat.inj hc₁0
      subst hc₁_eq
      left
      simp only [Prod.mk.injEq, true_and]
      omega
    · have hc₁1 : (c₁ : ℤ) = 1 := by nlinarith
      have hc₁_eq : c₁ = 1 := Int.ofNat.inj hc₁1
      subst hc₁_eq
      right; left
      simp only [Prod.mk.injEq, true_and]
      omega
  · have hab_q : a + b = q := by omega
    have hbZ : (b : ℤ) = (q : ℤ) - (a : ℤ) := by omega
    have hfac : -((q : ℤ) - 1) * (a : ℤ) + (b : ℤ) + (q : ℤ) * (c₁ : ℤ) =
        (q : ℤ) * (1 + (c₁ : ℤ) - (a : ℤ)) := by
      rw [hbZ]; ring
    rw [hfac] at heq
    have hdiff : 1 + (c₁ : ℤ) - (a : ℤ) = 0 ∨ 1 + (c₁ : ℤ) - (a : ℤ) = 1 := by
      rcases heq with h0 | h1
      · left; nlinarith
      · right; nlinarith
    have hcd : c₁ + d = 1 := by omega
    rcases (by omega : c₁ = 0 ∧ d = 1 ∨ c₁ = 1 ∧ d = 0) with ⟨hc0, hd1⟩ | ⟨hc1, hd0⟩
    · rcases (by omega : a = 0 ∨ a = 1) with ha0 | ha1
      · right; right; left
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
      · right; right; right; left
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
    · rcases (by omega : a = 1 ∨ a = 2) with ha1 | ha2
      · right; right; right; right; left
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
      · right; right; right; right; right
        simp only [Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
  · nlinarith

/-- Classification of the multiset of point coefficients along any line $\ell \in J_q(n, 2)$. -/
theorem line_coeff_counts {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (ℓ : GrassmannScheme F n 2) :
    let q := Fintype.card F
    let a := ((linePoints ℓ).filter
      (fun p ↦ c p = -((q : ℝ) - 1) / (q : ℝ))).card
    let b := ((linePoints ℓ).filter (fun p ↦ c p = (q : ℝ)⁻¹)).card
    let c₁ := ((linePoints ℓ).filter (fun p ↦ c p = 1)).card
    let d := ((linePoints ℓ).filter (fun p ↦ c p = 0)).card
    (a, b, c₁, d) = (0, 0, 0, q + 1) ∨
      (a, b, c₁, d) = (0, 0, 1, q) ∨
      (a, b, c₁, d) = (0, q, 0, 1) ∨
      (a, b, c₁, d) = (1, q - 1, 0, 1) ∨
      (a, b, c₁, d) = (1, q - 1, 1, 0) ∨
      (a, b, c₁, d) = (2, q - 2, 1, 0) := by
  classical
  dsimp only
  have hq2 := card_ge_two_of_field F
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hsum := linePoints_card_partition hc_mem ℓ
  dsimp only at hsum
  have heval := sum_linePoints_eval hc_eq hc_mem ℓ
  dsimp only at heval
  have hint :
      -((Fintype.card F : ℤ) - 1) *
          (((linePoints ℓ).filter (fun p ↦
            c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card : ℤ) +
        (((linePoints ℓ).filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹)).card : ℤ) +
        (Fintype.card F : ℤ) *
          (((linePoints ℓ).filter (fun p ↦ c p = 1)).card : ℤ) = 0 ∨
      -((Fintype.card F : ℤ) - 1) *
          (((linePoints ℓ).filter (fun p ↦
            c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card : ℤ) +
        (((linePoints ℓ).filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹)).card : ℤ) +
        (Fintype.card F : ℤ) *
          (((linePoints ℓ).filter (fun p ↦ c p = 1)).card : ℤ) = (Fintype.card F : ℤ) := by
    have hmul : (Fintype.card F : ℝ) * f ℓ =
        -((Fintype.card F : ℝ) - 1) *
          (((linePoints ℓ).filter (fun p ↦
            c p = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card : ℝ) +
        (((linePoints ℓ).filter (fun p ↦ c p = (Fintype.card F : ℝ)⁻¹)).card : ℝ) +
        (Fintype.card F : ℝ) *
          (((linePoints ℓ).filter (fun p ↦ c p = 1)).card : ℝ) := by
      rw [heval]
      field_simp [hq_pos.ne']
    rcases hf ℓ with h0 | h1
    · left
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [← hmul, h0, mul_zero]
    · right
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [← hmul, h1, mul_one]
  exact nat_tuple_of_line_relations hq2 hsum hint

/-- Dichotomy from Lemma 3.2 (`exposition.tex:314-321`): on any line $\ell \in J_q(n, 2)$, either
every point has $c_p \in \{0, 1\}$ or a unique point on $\ell$ has $c_p \in \{0, 1\}$. -/
theorem line_coeff_zero_one_dichotomy {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (ℓ : GrassmannScheme F n 2) :
    (∀ p ∈ linePoints ℓ, c p = 0 ∨ c p = 1) ∨
      (∃! p, p ∈ linePoints ℓ ∧ (c p = 0 ∨ c p = 1)) := by
  classical
  let Z := (linePoints ℓ).filter (fun p ↦ c p = 0 ∨ c p = 1)
  have hZ_card : Z.card =
      ((linePoints ℓ).filter (fun p ↦ c p = 1)).card +
        ((linePoints ℓ).filter (fun p ↦ c p = 0)).card := by
    have hsplit : Z.card =
        (Z.filter (fun p ↦ c p = 0)).card + (Z.filter (fun p ↦ ¬ c p = 0)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have h0 : Z.filter (fun p ↦ c p = 0) = (linePoints ℓ).filter (fun p ↦ c p = 0) := by
      ext p
      simp only [Z, Finset.mem_filter]
      tauto
    have h1 : Z.filter (fun p ↦ ¬ c p = 0) = (linePoints ℓ).filter (fun p ↦ c p = 1) := by
      ext p
      simp only [Z, Finset.mem_filter]
      refine ⟨fun ⟨⟨hp, hor⟩, hne0⟩ ↦ ⟨hp, hor.resolve_left hne0⟩,
        fun ⟨hp, hc1⟩ ↦ ⟨⟨hp, Or.inr hc1⟩, hc1 ▸ one_ne_zero⟩⟩
    rw [hsplit, h0, h1, add_comm]
  have hcounts := line_coeff_counts hf hc_eq hc_mem ℓ
  dsimp only at hcounts
  have hcases : Z.card = (linePoints ℓ).card ∨ Z.card = 1 := by
    rw [hZ_card, card_linePoints]
    rcases hcounts with h | h | h | h | h | h
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h
      have hd := congrArg (fun t ↦ t.2.2.2) h
      dsimp only at hc1 hd; omega
  rcases hcases with hall | hone
  · left
    have hsub : Z = linePoints ℓ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro p hp
    rw [← hsub] at hp
    exact (Finset.mem_filter.mp hp).2
  · right
    obtain ⟨p, hpZ⟩ := Finset.card_eq_one.mp hone
    refine ⟨p, ?_, ?_⟩
    · have hp : p ∈ Z := hpZ ▸ Finset.mem_singleton_self p
      exact Finset.mem_filter.mp hp
    · intro y hy
      have hyZ : y ∈ Z := Finset.mem_filter.mpr hy
      rw [hpZ, Finset.mem_singleton] at hyZ
      exact hyZ

end LineCoefficients

section ZeroOneSubspaceAndStep2

/-- The linear subspace $V = \{v \in F^n : v = 0 \text{ or } c_{\langle v \rangle} \in \{0, 1\}\}$
formed by the points whose coefficients lie in $\{0, 1\}$. -/
@[nolint defsWithUnderscore]
noncomputable def zeroOneSubspace {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) : Submodule F (Fin n → F) where
  carrier := {v | v = 0 ∨ ∃ (hv : v ≠ 0), c (spanPoint F v hv) = 0 ∨ c (spanPoint F v hv) = 1}
  zero_mem' := Or.inl rfl
  smul_mem' a v hv := by
    rcases eq_or_ne a 0 with rfl | ha
    · left; simp
    · rcases hv with rfl | ⟨hv0, hcv⟩
      · left; simp
      · right
        have hav : a • v ≠ 0 := smul_ne_zero ha hv0
        refine ⟨hav, ?_⟩
        have hsp : spanPoint F (a • v) hav = spanPoint F v hv0 :=
          (spanPoint_eq_iff hav hv0).mpr ⟨a⁻¹, inv_ne_zero ha, inv_smul_smul₀ ha v⟩
        rwa [hsp]
  add_mem' {u v} hu hv := by
    rcases hu with rfl | ⟨hu0, hcu⟩
    · simpa using hv
    · rcases hv with rfl | ⟨hv0, hcv⟩
      · simpa using Or.inr ⟨hu0, hcu⟩
      · rcases eq_or_ne (u + v) 0 with huv0 | huv
        · exact Or.inl huv0
        · right
          refine ⟨huv, ?_⟩
          by_cases hdep : u + v ∈ Submodule.span F {u}
          · have hle : (spanPoint F (u + v) huv).1 ≤ (spanPoint F u hu0).1 := by
              rw [spanPoint_submodule, spanPoint_submodule, Submodule.span_singleton_le_iff_mem]
              exact hdep
            have hsp : spanPoint F (u + v) huv = spanPoint F u hu0 :=
              Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
                ((spanPoint F (u + v) huv).2.trans (spanPoint F u hu0).2.symm))
            rwa [hsp]
          · have hv_not_mem : v ∉ Submodule.span F {u} := by
              intro hmem
              apply hdep
              exact Submodule.add_mem _ (Submodule.mem_span_singleton_self u) hmem
            let L : Submodule F (Fin n → F) := Submodule.span F {u} ⊔ Submodule.span F {v}
            have hdimL : Module.finrank F L = 2 := by
              have h := Submodule.finrank_sup_span_singleton hv_not_mem
              rw [finrank_span_singleton hu0] at h
              exact h
            let ℓ : GrassmannScheme F n 2 := ⟨L, hdimL⟩
            have hpu_mem : spanPoint F u hu0 ∈ linePoints ℓ := by
              rw [mem_linePoints_iff, spanPoint_submodule]
              exact le_sup_left
            have hpv_mem : spanPoint F v hv0 ∈ linePoints ℓ := by
              rw [mem_linePoints_iff, spanPoint_submodule]
              exact le_sup_right
            have hpuv_mem : spanPoint F (u + v) huv ∈ linePoints ℓ := by
              rw [mem_linePoints_iff, spanPoint_submodule, Submodule.span_singleton_le_iff_mem]
              exact Submodule.add_mem L
                (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u))
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
            have hpu_ne_pv : spanPoint F u hu0 ≠ spanPoint F v hv0 := by
              intro heq
              apply hv_not_mem
              have hv_in : v ∈ (spanPoint F v hv0).1 := Submodule.mem_span_singleton_self v
              rw [← heq, spanPoint_submodule] at hv_in
              exact hv_in
            rcases line_coeff_zero_one_dichotomy hf hc_eq hc_mem ℓ with hall | ⟨_, _, huniq⟩
            · exact hall (spanPoint F (u + v) huv) hpuv_mem
            · exfalso
              have h1 := huniq (spanPoint F u hu0) ⟨hpu_mem, hcu⟩
              have h2 := huniq (spanPoint F v hv0) ⟨hpv_mem, hcv⟩
              exact hpu_ne_pv (h1.trans h2.symm)

/-- Membership in `zeroOneSubspace` for nonzero vectors. -/
theorem mem_zeroOneSubspace_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) {v : Fin n → F} (hv : v ≠ 0) :
    v ∈ zeroOneSubspace hf hc_eq hc_mem ↔
      c (spanPoint F v hv) = 0 ∨ c (spanPoint F v hv) = 1 := by
  change (v = 0 ∨ ∃ (hv' : v ≠ 0), c (spanPoint F v hv') = 0 ∨ c (spanPoint F v hv') = 1) ↔ _
  simp [hv]

/-- A point $p$ lies inside `zeroOneSubspace` iff $c_p \in \{0, 1\}$. -/
theorem point_le_zeroOneSubspace_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (p : GrassmannPoint F n) :
    p.1 ≤ zeroOneSubspace hf hc_eq hc_mem ↔ c p = 0 ∨ c p = 1 := by
  constructor
  · intro hpV
    obtain ⟨v, hv, rfl⟩ := exists_rep_point p
    have hv_mem : v ∈ (spanPoint F v hv).1 := Submodule.mem_span_singleton_self v
    exact (mem_zeroOneSubspace_iff hf hc_eq hc_mem hv).mp (hpV hv_mem)
  · intro hcp w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Submodule.zero_mem _
    · have hle : (spanPoint F w hw0).1 ≤ p.1 := by
        rw [spanPoint_submodule, Submodule.span_singleton_le_iff_mem]
        exact hw
      have hsp : spanPoint F w hw0 = p :=
        Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle
          ((spanPoint F w hw0).2.trans p.2.symm))
      rw [mem_zeroOneSubspace_iff hf hc_eq hc_mem hw0, hsp]
      exact hcp

private lemma exists_linePoint_le_zeroOneSubspace {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (ℓ : GrassmannScheme F n 2) :
    ∃ p ∈ linePoints ℓ, p.1 ≤ zeroOneSubspace hf hc_eq hc_mem := by
  rcases line_coeff_zero_one_dichotomy hf hc_eq hc_mem ℓ with hall | ⟨p, ⟨hpℓ, hcp⟩, _⟩
  · have hpos : 0 < (linePoints ℓ).card := by
      rw [card_linePoints]
      exact Nat.succ_pos _
    obtain ⟨p, hpℓ⟩ := Finset.card_pos.mp hpos
    exact ⟨p, hpℓ, (point_le_zeroOneSubspace_iff hf hc_eq hc_mem p).mpr (hall p hpℓ)⟩
  · exact ⟨p, hpℓ, (point_le_zeroOneSubspace_iff hf hc_eq hc_mem p).mpr hcp⟩

private lemma pred_le_finrank_zeroOneSubspace {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) :
    n - 1 ≤ Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) := by
  by_contra hlt
  have hle : Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) + 2 ≤ n := by omega
  have hdim_tot : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  obtain ⟨L, hL2, hL_inf⟩ := Submodule.exists_finrank_eq_and_finrank_inf_eq
    (zeroOneSubspace hf hc_eq hc_mem) (Nat.zero_le _) (by decide : 0 ≤ 2) (by omega)
  let ℓ : GrassmannScheme F n 2 := ⟨L, hL2⟩
  obtain ⟨p, hpℓ, hpV⟩ := exists_linePoint_le_zeroOneSubspace hf hc_eq hc_mem ℓ
  have hp_inf : p.1 ≤ L ⊓ zeroOneSubspace hf hc_eq hc_mem := le_inf (mem_linePoints_iff.mp hpℓ) hpV
  have hp_dim : Module.finrank F p.1 ≤ Module.finrank F ↥(L ⊓ zeroOneSubspace hf hc_eq hc_mem) :=
    Submodule.finrank_mono hp_inf
  rw [p.2, hL_inf] at hp_dim
  omega

private lemma finrank_zeroOneSubspace_eq_cases {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) :
    Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) = n ∨
      Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) = n - 1 := by
  have hlo := pred_le_finrank_zeroOneSubspace hf hc_eq hc_mem
  have hhi : Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
  omega

private lemma line_of_two_ne_points {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {p₁ p₂ : GrassmannPoint F n} (hne : p₁ ≠ p₂) :
    ∃ ℓ : GrassmannScheme F n 2, p₁ ∈ linePoints ℓ ∧ p₂ ∈ linePoints ℓ := by
  have hinf : p₁.1 ⊓ p₂.1 = ⊥ := by
    by_contra hbot
    have hne0 : Module.finrank F ↥(p₁.1 ⊓ p₂.1) ≠ 0 :=
      fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
    have hle1 : Module.finrank F ↥(p₁.1 ⊓ p₂.1) ≤ 1 :=
      (Submodule.finrank_mono inf_le_left).trans_eq p₁.2
    have heq1 : Module.finrank F ↥(p₁.1 ⊓ p₂.1) = 1 := by omega
    have h1 : p₁.1 ⊓ p₂.1 = p₁.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans p₁.2.symm)
    have h2 : p₁.1 ⊓ p₂.1 = p₂.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans p₂.2.symm)
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hdim : Module.finrank F ↥(p₁.1 ⊔ p₂.1) = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1
    rw [p₁.2, p₂.2, hinf, finrank_bot] at h
    omega
  refine ⟨⟨p₁.1 ⊔ p₂.1, hdim⟩, ?_, ?_⟩
  · rw [mem_linePoints_iff]; exact le_sup_left
  · rw [mem_linePoints_iff]; exact le_sup_right

private lemma sup_points_eq_line {F : Type*} [Field F] {n : ℕ}
    {p r : GrassmannPoint F n} (hpr : p ≠ r)
    {ℓ : GrassmannScheme F n 2} (hpℓ : p.1 ≤ ℓ.1) (hrℓ : r.1 ≤ ℓ.1) :
    p.1 ⊔ r.1 = ℓ.1 := by
  have hlt : p.1 < p.1 ⊔ r.1 := lt_of_le_of_ne le_sup_left fun heq ↦ hpr <|
    Subtype.ext (Submodule.eq_of_le_of_finrank_eq
      ((le_sup_right : r.1 ≤ p.1 ⊔ r.1).trans_eq heq.symm) (r.2.trans p.2.symm)).symm
  have hgt : 1 < Module.finrank F ↥(p.1 ⊔ r.1) := by
    simpa [p.2] using Submodule.finrank_lt_finrank_of_lt hlt
  have hle_dim : Module.finrank F ↥(p.1 ⊔ r.1) ≤ 2 :=
    (Submodule.finrank_mono (sup_le hpℓ hrℓ)).trans_eq ℓ.2
  have hdim : Module.finrank F ↥(p.1 ⊔ r.1) = 2 := by omega
  exact Submodule.eq_of_le_of_finrank_eq (sup_le hpℓ hrℓ) (hdim.trans ℓ.2.symm)

private lemma eq_of_coeff_eq_one {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) {p₁ p₂ : GrassmannPoint F n}
    (h1 : c p₁ = 1) (h2 : c p₂ = 1) :
    p₁ = p₂ := by
  classical
  by_contra hne
  obtain ⟨ℓ, hp₁ℓ, hp₂ℓ⟩ := line_of_two_ne_points hne
  let S₁ := (linePoints ℓ).filter (fun p ↦ c p = 1)
  have hsub : ({p₁, p₂} : Finset (GrassmannPoint F n)) ⊆ S₁ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hp₁ℓ, h1⟩
    · exact Finset.mem_filter.mpr ⟨hp₂ℓ, h2⟩
  have hcard_ge : 2 ≤ S₁.card := by
    calc 2 = ({p₁, p₂} : Finset (GrassmannPoint F n)).card := (Finset.card_pair hne).symm
      _ ≤ S₁.card := Finset.card_le_card hsub
  have hcounts := line_coeff_counts hf hc_eq hc_mem ℓ
  dsimp only at hcounts
  rcases hcounts with h | h | h | h | h | h
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega
  · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; change S₁.card = _ at hc1; omega

private lemma step2_codim_zero {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p))
    (hdim : Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) = n) :
    f = 0 ∨ ∃ p, f = xPoint p := by
  classical
  have hV_top : zeroOneSubspace hf hc_eq hc_mem = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
  have hall01 : ∀ p : GrassmannPoint F n, c p = 0 ∨ c p = 1 := fun p ↦
    (point_le_zeroOneSubspace_iff hf hc_eq hc_mem p).mp (hV_top ▸ le_top)
  by_cases hex1 : ∃ p₀ : GrassmannPoint F n, c p₀ = 1
  · obtain ⟨p₀, hp₀⟩ := hex1
    right
    refine ⟨p₀, funext fun U ↦ ?_⟩
    rw [hc_eq U]
    have hterm : ∀ p : GrassmannPoint F n,
        c p * xPoint p U = if p = p₀ then xPoint p₀ U else 0 := fun p ↦ by
      by_cases hp : p = p₀
      · subst hp; simp [hp₀]
      · have hne1 : c p ≠ 1 := fun h1 ↦ hp (eq_of_coeff_eq_one hf hc_eq hc_mem h1 hp₀)
        have hc0 : c p = 0 := (hall01 p).resolve_right hne1
        simp [hp, hc0]
    simp [hterm]
  · left
    push Not at hex1
    ext U
    rw [hc_eq U]
    have hc0 : ∀ p : GrassmannPoint F n, c p = 0 := fun p ↦ (hall01 p).resolve_right (hex1 p)
    simp [hc0]

private lemma exists_two_lines_through_point_not_le {F : Type*} [Field F] {n : ℕ}
    (hn : 3 ≤ n) {V : Submodule F (Fin n → F)} (hV : Module.finrank F V = n - 1)
    {p : GrassmannPoint F n} (hpV : p.1 ≤ V) :
    ∃ ℓ₁ ℓ₂ : GrassmannScheme F n 2,
      p.1 ≤ ℓ₁.1 ∧ ¬ ℓ₁.1 ≤ V ∧ p.1 ≤ ℓ₂.1 ∧ ¬ ℓ₂.1 ≤ V ∧ ℓ₁ ≠ ℓ₂ := by
  have hnot_top_V : ¬ (⊤ : Submodule F (Fin n → F)) ≤ V := fun htop ↦ by
    have hle := Submodule.finrank_mono htop
    rw [finrank_top, Module.finrank_fin_fun, hV] at hle
    omega
  obtain ⟨w₁, -, hw₁V⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_top_V
  have hnot_V_p : ¬ V ≤ p.1 := fun hVp ↦ by
    have hle := Submodule.finrank_mono hVp
    rw [hV, p.2] at hle
    omega
  obtain ⟨u, huV, hup⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_V_p
  let w₂ : Fin n → F := w₁ + u
  have hw₂V : w₂ ∉ V := fun hw₂ ↦ hw₁V (by simpa [w₂] using Submodule.sub_mem V hw₂ huV)
  have hw₁p : w₁ ∉ p.1 := fun h ↦ hw₁V (hpV h)
  have hw₂p : w₂ ∉ p.1 := fun h ↦ hw₂V (hpV h)
  let L₁ : Submodule F (Fin n → F) := p.1 ⊔ Submodule.span F {w₁}
  let L₂ : Submodule F (Fin n → F) := p.1 ⊔ Submodule.span F {w₂}
  have hdimL₁ : Module.finrank F L₁ = 2 := by
    rw [Submodule.finrank_sup_span_singleton hw₁p, p.2]
  have hdimL₂ : Module.finrank F L₂ = 2 := by
    rw [Submodule.finrank_sup_span_singleton hw₂p, p.2]
  have hL₁_not_V : ¬ L₁ ≤ V := fun hle ↦
    hw₁V (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)))
  have hL₂_not_V : ¬ L₂ ≤ V := fun hle ↦
    hw₂V (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₂)))
  have hL_ne : L₁ ≠ L₂ := by
    intro heq
    have hw₁_in : w₁ ∈ L₁ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₁)
    have hw₂_in : w₂ ∈ L₁ := heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w₂)
    have hu_in_L₁ : u ∈ L₁ := by simpa [w₂] using Submodule.sub_mem L₁ hw₂_in hw₁_in
    have hp_lt : p.1 < L₁ ⊓ V := by
      refine lt_of_le_of_ne (le_inf le_sup_left hpV) fun hpeq ↦ hup ?_
      rw [hpeq]
      exact ⟨hu_in_L₁, huV⟩
    have hdim_gt : 1 < Module.finrank F ↥(L₁ ⊓ V) := by
      simpa [p.2] using Submodule.finrank_lt_finrank_of_lt hp_lt
    have hdim_le : Module.finrank F ↥(L₁ ⊓ V) ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans_eq hdimL₁
    have heq_inf : L₁ ⊓ V = L₁ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    exact hL₁_not_V (heq_inf ▸ inf_le_right)
  exact ⟨⟨L₁, hdimL₁⟩, ⟨L₂, hdimL₂⟩, le_sup_left, hL₁_not_V, le_sup_left, hL₂_not_V,
    fun h ↦ hL_ne (congrArg Subtype.val h)⟩

private lemma exists_neg_coeff_on_line_through_one {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) {ℓ : GrassmannScheme F n 2}
    (hnotV : ¬ ℓ.1 ≤ zeroOneSubspace hf hc_eq hc_mem)
    {p : GrassmannPoint F n} (hpℓ : p ∈ linePoints ℓ) (hcp : c p = 1) :
    ∃ r ∈ linePoints ℓ, c r = -((Fintype.card F : ℝ) - 1) / Fintype.card F := by
  classical
  obtain ⟨v, hvℓ, hvV⟩ := IsConcreteLE.not_le_iff_exists.mp hnotV
  have hv0 : v ≠ 0 := fun h ↦ hvV (h ▸ Submodule.zero_mem _)
  let q₀ : GrassmannPoint F n := spanPoint F v hv0
  have hq₀ℓ : q₀ ∈ linePoints ℓ := by
    rw [mem_linePoints_iff, spanPoint_submodule, Submodule.span_singleton_le_iff_mem]
    exact hvℓ
  have hq₀_not01 : ¬ (c q₀ = 0 ∨ c q₀ = 1) :=
    fun h01 ↦ hvV ((point_le_zeroOneSubspace_iff hf hc_eq hc_mem q₀).mpr h01
      (Submodule.mem_span_singleton_self v))
  have hc1_ge : 1 ≤ ((linePoints ℓ).filter (fun r ↦ c r = 1)).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpℓ, hcp⟩⟩
  have hq_ge := card_ge_two_of_field F
  have ha_ge : 1 ≤ ((linePoints ℓ).filter
      (fun r ↦ c r = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card := by
    have hcounts := line_coeff_counts hf hc_eq hc_mem ℓ
    dsimp only at hcounts
    rcases hcounts with h | h | h | h | h | h
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; omega
    · exfalso
      have ha := congrArg (fun t ↦ t.1) h
      have hb := congrArg (fun t ↦ t.2.1) h
      dsimp only at ha hb
      rcases (isStep1Coeff_iff F (c q₀)).mp (hc_mem q₀) with hq0a | hq0d | hq0b | hq0c
      · have hpos : 0 < ((linePoints ℓ).filter
            (fun r ↦ c r = -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))).card :=
          Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀ℓ, hq0a⟩⟩
        omega
      · exact hq₀_not01 (Or.inl hq0d)
      · have hpos : 0 < ((linePoints ℓ).filter (fun r ↦ c r = (Fintype.card F : ℝ)⁻¹)).card :=
          Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨hq₀ℓ, hq0b⟩⟩
        omega
      · exact hq₀_not01 (Or.inr hq0c)
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one ha_ge)
  exact ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩

private lemma coeff_ne_one_of_finrank_zeroOneSubspace_eq_pred {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 3 ≤ n) {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p))
    (hdim : Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) = n - 1)
    (p : GrassmannPoint F n) :
    c p ≠ 1 := by
  classical
  intro hcp
  have hpV : p.1 ≤ zeroOneSubspace hf hc_eq hc_mem :=
    (point_le_zeroOneSubspace_iff hf hc_eq hc_mem p).mpr (Or.inr hcp)
  obtain ⟨ℓ₁, ℓ₂, hpℓ₁, hℓ₁V, hpℓ₂, hℓ₂V, hℓ_ne⟩ :=
    exists_two_lines_through_point_not_le hn hdim hpV
  obtain ⟨r₁, hr₁ℓ₁, hcr₁⟩ :=
    exists_neg_coeff_on_line_through_one hf hc_eq hc_mem hℓ₁V (mem_linePoints_iff.mpr hpℓ₁) hcp
  obtain ⟨r₂, hr₂ℓ₂, hcr₂⟩ :=
    exists_neg_coeff_on_line_through_one hf hc_eq hc_mem hℓ₂V (mem_linePoints_iff.mpr hpℓ₂) hcp
  obtain ⟨_, _, hneg1, _, _, _⟩ := step1_values_ne (card_ge_two_of_field F)
  have hr₁_ne_p : r₁ ≠ p := fun h ↦ hneg1 (by rw [← hcr₁, h, hcp])
  have hr₂_ne_p : r₂ ≠ p := fun h ↦ hneg1 (by rw [← hcr₂, h, hcp])
  have hr₁_ne_r₂ : r₁ ≠ r₂ := by
    intro heq
    have hsup1 : p.1 ⊔ r₁.1 = ℓ₁.1 :=
      sup_points_eq_line hr₁_ne_p.symm hpℓ₁ (mem_linePoints_iff.mp hr₁ℓ₁)
    have hsup2 : p.1 ⊔ r₂.1 = ℓ₂.1 :=
      sup_points_eq_line hr₂_ne_p.symm hpℓ₂ (mem_linePoints_iff.mp hr₂ℓ₂)
    exact hℓ_ne (Subtype.ext (hsup1.symm.trans (by rw [heq]; exact hsup2)))
  obtain ⟨ℓ₃, hr₁ℓ₃, hr₂ℓ₃⟩ := line_of_two_ne_points hr₁_ne_r₂
  let Sa := (linePoints ℓ₃).filter
    (fun r ↦ c r = -((Fintype.card F : ℝ) - 1) / Fintype.card F)
  have ha_ge : 2 ≤ Sa.card := by
    calc 2 = ({r₁, r₂} : Finset (GrassmannPoint F n)).card := (Finset.card_pair hr₁_ne_r₂).symm
      _ ≤ Sa.card := Finset.card_le_card fun r hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hr₁ℓ₃, hcr₁⟩
        · exact Finset.mem_filter.mpr ⟨hr₂ℓ₃, hcr₂⟩
  have hcounts3 := line_coeff_counts hf hc_eq hc_mem ℓ₃
  dsimp only at hcounts3
  have hc1_ge : 1 ≤ ((linePoints ℓ₃).filter (fun r ↦ c r = 1)).card := by
    rcases hcounts3 with h | h | h | h | h | h
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; omega
  obtain ⟨p', hp'⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1_ge)
  rcases Finset.mem_filter.mp hp' with ⟨hp'ℓ₃, hcp'⟩
  have hp'_eq : p' = p := eq_of_coeff_eq_one hf hc_eq hc_mem hcp' hcp
  subst hp'_eq
  have hℓ₁₃ : ℓ₁ = ℓ₃ := Subtype.ext
    ((sup_points_eq_line hr₁_ne_p.symm hpℓ₁ (mem_linePoints_iff.mp hr₁ℓ₁)).symm.trans
      (sup_points_eq_line hr₁_ne_p.symm
        (mem_linePoints_iff.mp hp'ℓ₃) (mem_linePoints_iff.mp hr₁ℓ₃)))
  have hℓ₂₃ : ℓ₂ = ℓ₃ := Subtype.ext
    ((sup_points_eq_line hr₂_ne_p.symm hpℓ₂ (mem_linePoints_iff.mp hr₂ℓ₂)).symm.trans
      (sup_points_eq_line hr₂_ne_p.symm
        (mem_linePoints_iff.mp hp'ℓ₃) (mem_linePoints_iff.mp hr₂ℓ₃)))
  exact hℓ_ne (hℓ₁₃.trans hℓ₂₃.symm)

private lemma eq_of_coeff_eq_neg_sub_one_div {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) (hne1 : ∀ p, c p ≠ 1)
    {p₁ p₂ : GrassmannPoint F n}
    (h1 : c p₁ = -((Fintype.card F : ℝ) - 1) / Fintype.card F)
    (h2 : c p₂ = -((Fintype.card F : ℝ) - 1) / Fintype.card F) :
    p₁ = p₂ := by
  classical
  by_contra hne
  obtain ⟨ℓ, hp₁ℓ, hp₂ℓ⟩ := line_of_two_ne_points hne
  let Sa := (linePoints ℓ).filter
    (fun r ↦ c r = -((Fintype.card F : ℝ) - 1) / Fintype.card F)
  have ha_ge : 2 ≤ Sa.card := by
    calc 2 = ({p₁, p₂} : Finset (GrassmannPoint F n)).card := (Finset.card_pair hne).symm
      _ ≤ Sa.card := Finset.card_le_card fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hp₁ℓ, h1⟩
        · exact Finset.mem_filter.mpr ⟨hp₂ℓ, h2⟩
  have hcounts := line_coeff_counts hf hc_eq hc_mem ℓ
  dsimp only at hcounts
  have hc1_ge : 1 ≤ ((linePoints ℓ).filter (fun r ↦ c r = 1)).card := by
    rcases hcounts with h | h | h | h | h | h
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have ha := congrArg (fun t ↦ t.1) h; dsimp only at ha; change Sa.card = _ at ha; omega
    · have hc1 := congrArg (fun t ↦ t.2.2.1) h; dsimp only at hc1; omega
  obtain ⟨p', hp'⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1_ge)
  exact hne1 p' (Finset.mem_filter.mp hp').2

private lemma one_sub_yPoint_eq_sum {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (r : GrassmannPoint F n) (U : GrassmannScheme F n 2) :
    1 - yPoint r U =
      ∑ p : GrassmannPoint F n,
        (@ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (Fintype.card F : ℝ)⁻¹) *
          xPoint p U := by
  have hy := yPoint_eq_one_sub_inv_mul_sum_xPoint (by decide : 1 ≤ 2) r U
  rw [qBinom_two_one_real, qBinom_one_one_real] at hy
  have hdiff : ((Fintype.card F : ℝ) + 1 - 1)⁻¹ = (Fintype.card F : ℝ)⁻¹ := by ring
  rw [hdiff] at hy
  have hsub : 1 - yPoint r U =
      (Fintype.card F : ℝ)⁻¹ * ∑ p : GrassmannPoint F n,
        @ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (xPoint p U) := by
    linarith
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hpr : AreOrthogonal p r <;> simp [hpr]

private lemma step2_codim_one {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 3 ≤ n)
    {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p))
    (hdim : Module.finrank F (zeroOneSubspace hf hc_eq hc_mem) = n - 1) :
    (∃ r, f = fun U ↦ 1 - yPoint r U) ∨
      (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ 1 - xPoint p U - yPoint r U) := by
  classical
  have hne1 : ∀ p, c p ≠ 1 :=
    coeff_ne_one_of_finrank_zeroOneSubspace_eq_pred hn hf hc_eq hc_mem hdim
  obtain ⟨r, hrV⟩ := exists_point_orthSubmodule_eq_of_finrank_eq_pred hdim (by omega : 1 ≤ n)
  have horth_iff : ∀ p : GrassmannPoint F n, AreOrthogonal p r ↔ c p = 0 := fun p ↦ by
    rw [areOrthogonal_def, hrV, point_le_zeroOneSubspace_iff hf hc_eq hc_mem]
    exact ⟨fun h ↦ h.resolve_right (hne1 p), Or.inl⟩
  have hq2 := card_ge_two_of_field F
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hneg_eq : -((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) =
      (Fintype.card F : ℝ)⁻¹ - 1 := by
    field_simp [hq_pos.ne']
    ring
  by_cases hex_neg :
      ∃ p₀ : GrassmannPoint F n, c p₀ = -((Fintype.card F : ℝ) - 1) / Fintype.card F
  · obtain ⟨p₀, hp₀⟩ := hex_neg
    right
    have hp₀_not_orth : ¬ AreOrthogonal p₀ r := by
      rw [horth_iff, hp₀]
      exact (step1_values_ne hq2).1
    refine ⟨p₀, r, hp₀_not_orth, funext fun U ↦ ?_⟩
    rw [hc_eq U, sub_right_comm, one_sub_yPoint_eq_sum r U]
    have hsplit : ∑ p : GrassmannPoint F n, c p * xPoint p U =
        ∑ p : GrassmannPoint F n,
          ((@ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (Fintype.card F : ℝ)⁻¹) -
            (if p = p₀ then (1 : ℝ) else 0)) * xPoint p U := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      by_cases hpp₀ : p = p₀
      · subst hpp₀
        rw [hp₀, hneg_eq]
        simp [hp₀_not_orth]
      · simp only [hpp₀, ↓reduceIte, sub_zero]
        by_cases hpr : AreOrthogonal p r
        · simp only [hpr, ↓reduceIte, (horth_iff p).mp hpr]
        · simp only [hpr, ↓reduceIte]
          have hc_ne0 : c p ≠ 0 := fun hc0 ↦ hpr ((horth_iff p).mpr hc0)
          have hc_ne_neg : c p ≠ -((Fintype.card F : ℝ) - 1) / Fintype.card F :=
            fun ha ↦ hpp₀ (eq_of_coeff_eq_neg_sub_one_div hf hc_eq hc_mem hne1 ha hp₀)
          rcases (isStep1Coeff_iff F (c p)).mp (hc_mem p) with ha | hc0 | hb | hc1
          · exact absurd ha hc_ne_neg
          · exact absurd hc0 hc_ne0
          · exact hb
          · exact absurd hc1 (hne1 p)
    rw [hsplit]
    have hsum_sub :
        ∑ p : GrassmannPoint F n,
          ((@ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (Fintype.card F : ℝ)⁻¹) -
            (if p = p₀ then (1 : ℝ) else 0)) * xPoint p U =
        (∑ p : GrassmannPoint F n,
          (@ite ℝ (AreOrthogonal p r) (Classical.propDecidable _) 0 (Fintype.card F : ℝ)⁻¹) *
            xPoint p U) -
        (∑ p : GrassmannPoint F n, (if p = p₀ then (1 : ℝ) else 0) * xPoint p U) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ sub_mul _ _ _
    rw [hsum_sub]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · left
    push Not at hex_neg
    refine ⟨r, funext fun U ↦ ?_⟩
    rw [hc_eq U, one_sub_yPoint_eq_sum r U]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    by_cases hpr : AreOrthogonal p r
    · simp only [hpr, ↓reduceIte, (horth_iff p).mp hpr]
    · simp only [hpr, ↓reduceIte]
      have hc_ne0 : c p ≠ 0 := fun hc0 ↦ hpr ((horth_iff p).mpr hc0)
      rcases (isStep1Coeff_iff F (c p)).mp (hc_mem p) with ha | hc0 | hb | hc1
      · exact absurd ha (hex_neg p)
      · exact absurd hc0 hc_ne0
      · exact hb
      · exact absurd hc1 (hne1 p)

/-- Main theorem for lines: if $n \ge 3$ and $f : J_q(n, 2) \to \mathbb{R}$
is Boolean with $f = \sum_p c_p x_p$ and $c_p \in \{-(q - 1)/q, 0, 1/q, 1\}$ for all $p$, then
$f$ is one of $0$, $x_p$, $1 - y_r$, or $1 - x_p - y_r$ with $p \not\perp r$. -/
theorem isTrivial_of_coeff_mem_four_values {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 3 ≤ n) {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) :
    f = 0 ∨ (∃ p, f = xPoint p) ∨ (∃ r, f = fun U ↦ 1 - yPoint r U) ∨
      (∃ p r, ¬ AreOrthogonal p r ∧ f = fun U ↦ 1 - xPoint p U - yPoint r U) := by
  rcases finrank_zeroOneSubspace_eq_cases hf hc_eq hc_mem with hdim | hdim
  · rcases step2_codim_zero hf hc_eq hc_mem hdim with h0 | hx
    · exact Or.inl h0
    · exact Or.inr (Or.inl hx)
  · rcases step2_codim_one hn hf hc_eq hc_mem hdim with hy | hxy
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr hxy))

/-- Every Boolean degree one function on $J_q(n, 2)$ ($n \ge 3$) whose coefficients lie in
`IsStep1Coeff F` is trivial (`IsTrivial f`). -/
theorem isTrivial_of_coeff_mem_four_values' {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 3 ≤ n) {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ} (hc_eq : ∀ U, f U = ∑ p, c p * xPoint p U)
    (hc_mem : ∀ p, IsStep1Coeff F (c p)) :
    IsTrivial f := by
  rcases isTrivial_of_coeff_mem_four_values hn hf hc_eq hc_mem with h0 | hx | hy | hxy
  · exact Or.inl h0
  · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxy))))))

end ZeroOneSubspaceAndStep2

end Papers.arxiv_2606_23465
