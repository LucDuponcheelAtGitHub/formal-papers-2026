module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caiman Moreno-Earle, Seung-Yeon Ryoo, Grace
   To, "Relaxation dynamics of the Inertial Winfree model", arXiv:2605.01695,
   https://arxiv.org/abs/2605.01695. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2605_01695.Tikhonov

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Higher-Order Quantitative Tikhonov Convergence: Foundations (Section 3)

Polynomial non-negativity and degree-homogenization helpers, $C^\infty$ smoothness and Leibniz
bounds, first-order higher-derivative polynomial bounds, and differentiated Duhamel identities
for `Papers.arxiv_2605_01695.TikhonovHigherDeriv`.

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 3):
  - Supporting infrastructure for Proposition 3.5(3) (Eq. (23)).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_01695

/-! ### 1. Non-Negative Multivariate Polynomials and Homogenization -/

section PolyHelpers

/-- A multivariate polynomial over `ℝ` has non-negative coefficients in every monomial. -/
public def IsNonnegPoly {k : ℕ} (P : MvPolynomial (Fin k) ℝ) : Prop :=
  ∀ s : Fin k →₀ ℕ, 0 ≤ P.coeff s

public lemma isNonnegPoly_zero {k : ℕ} : IsNonnegPoly (0 : MvPolynomial (Fin k) ℝ) := by
  intro s; simp

public lemma isNonnegPoly_C {k : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegPoly (MvPolynomial.C c : MvPolynomial (Fin k) ℝ) := by
  intro s; rw [MvPolynomial.coeff_C]; split_ifs <;> linarith

public lemma isNonnegPoly_X {k : ℕ} (i : Fin k) :
    IsNonnegPoly (MvPolynomial.X i : MvPolynomial (Fin k) ℝ) := by
  intro s; rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num

public lemma isNonnegPoly_add {k : ℕ} {P Q : MvPolynomial (Fin k) ℝ}
    (hP : IsNonnegPoly P) (hQ : IsNonnegPoly Q) : IsNonnegPoly (P + Q) := by
  intro s; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_nonneg (hP s) (hQ s)

public lemma isNonnegPoly_mul {k : ℕ} {P Q : MvPolynomial (Fin k) ℝ}
    (hP : IsNonnegPoly P) (hQ : IsNonnegPoly Q) : IsNonnegPoly (P * Q) := by
  intro s; rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hP uv.1) (hQ uv.2)

private lemma isNonnegPoly_pow {k : ℕ} {P : MvPolynomial (Fin k) ℝ}
    (hP : IsNonnegPoly P) (n : ℕ) : IsNonnegPoly (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isNonnegPoly_C zero_le_one
  | succ n ih => rw [pow_succ]; exact isNonnegPoly_mul ih hP

public lemma isNonnegPoly_sum {k : ℕ} {ι : Type*} (I : Finset ι)
    {f : ι → MvPolynomial (Fin k) ℝ} (hf : ∀ i ∈ I, IsNonnegPoly (f i)) :
    IsNonnegPoly (∑ i ∈ I, f i) := by
  intro s; rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi s

public lemma eval_nonneg_of_isNonnegPoly {k : ℕ} {P : MvPolynomial (Fin k) ℝ}
    (hP : IsNonnegPoly P) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hP s) ?_
  exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Total degree of a two-variable polynomial is bounded by `d`. -/
public def HasDegBound (d : ℕ) (Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ s ∈ Q.support, s 0 + s 1 ≤ d

public lemma hasDegBound_zero (d : ℕ) : HasDegBound d 0 := by
  intro s hs; simp at hs

public lemma hasDegBound_C (d : ℕ) (c : ℝ) : HasDegBound d (MvPolynomial.C c) := by
  intro s hs
  simp only [MvPolynomial.C_apply] at hs
  have h0 := Finsupp.support_single_subset hs
  rw [Finset.mem_singleton] at h0; subst h0; simp

public lemma hasDegBound_X (i : Fin 2) : HasDegBound 1 (MvPolynomial.X i) := by
  intro s hs
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs
  fin_cases i <;> simp

public lemma hasDegBound_add {d : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : HasDegBound d P) (hQ : HasDegBound d Q) : HasDegBound d (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hP s h
  · exact hQ s h

public lemma hasDegBound_mul {d₁ d₂ : ℕ} {P Q : MvPolynomial (Fin 2) ℝ}
    (hP : HasDegBound d₁ P) (hQ : HasDegBound d₂ Q) : HasDegBound (d₁ + d₂) (P * Q) := by
  intro s hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hs)
  simp only [Finsupp.coe_add, Pi.add_apply]
  have := hP s₁ hs₁; have := hQ s₂ hs₂; omega

public lemma hasDegBound_sum {ι : Type*} (I : Finset ι) {d : ℕ}
    {f : ι → MvPolynomial (Fin 2) ℝ} (hf : ∀ i ∈ I, HasDegBound d (f i)) :
    HasDegBound d (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [hasDegBound_zero]
  | insert i s _ ih =>
    rw [Finset.sum_insert ‹i ∉ s›]
    exact hasDegBound_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

public lemma hasDegBound_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {P : MvPolynomial (Fin 2) ℝ}
    (hP : HasDegBound d₁ P) : HasDegBound d₂ P :=
  fun s hs ↦ (hP s hs).trans h

/-- Multi-index homogenization lifting a degree-`d` bivariate monomial to three variables. -/
public noncomputable def liftExp (d : ℕ) (s : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (d - (s 0 + s 1)) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 0)

/-- Homogenizes a bivariate polynomial `Q` of degree at most `d` into three variables
`(m κ, m ‖ν‖, m ‖ω₀‖)` matching `(m κ)^d * Q(‖ω₀‖ / κ, ‖ν‖ / κ)`. -/
public noncomputable def liftPoly (d : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ Q.support, MvPolynomial.monomial (liftExp d s) (Q.coeff s)

public lemma isNonnegPoly_liftPoly (d : ℕ) {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : IsNonnegPoly Q) : IsNonnegPoly (liftPoly d Q) := by
  refine isNonnegPoly_sum Q.support fun s _ t ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hQ s
  · exact le_rfl

public lemma eval_liftPoly {κ m a b : ℝ} (hκ : 0 < κ) (d : ℕ)
    {Q : MvPolynomial (Fin 2) ℝ} (hd : HasDegBound d Q) :
    MvPolynomial.eval ![m * κ, m * b, m * a] (liftPoly d Q) =
      (m * κ) ^ d * MvPolynomial.eval ![a / κ, b / κ] Q := by
  rw [liftPoly, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two]
  have hsd := hd s hs
  have he0 : liftExp d s 0 = d - (s 0 + s 1) := by simp [liftExp]
  have he1 : liftExp d s 1 = s 1 := by simp [liftExp]
  have he2 : liftExp d s 2 = s 0 := by simp [liftExp]
  rw [he0, he1, he2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have hb : m * b = (m * κ) * (b / κ) := by field_simp [hκ.ne']
  have ha : m * a = (m * κ) * (a / κ) := by field_simp [hκ.ne']
  rw [hb, ha, mul_pow (m * κ) (b / κ), mul_pow (m * κ) (a / κ)]
  have hexp : (m * κ) ^ (d - (s 0 + s 1)) * (m * κ) ^ s 1 * (m * κ) ^ s 0 =
      (m * κ) ^ d := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc Q.coeff s * ((m * κ) ^ (d - (s 0 + s 1)) *
        ((m * κ) ^ s 1 * (b / κ) ^ s 1) * ((m * κ) ^ s 0 * (a / κ) ^ s 0))
      = ((m * κ) ^ (d - (s 0 + s 1)) * (m * κ) ^ s 1 * (m * κ) ^ s 0) *
          (Q.coeff s * ((a / κ) ^ s 0 * (b / κ) ^ s 1)) := by ring
    _ = (m * κ) ^ d * (Q.coeff s * ((a / κ) ^ s 0 * (b / κ) ^ s 1)) := by rw [hexp]

/-- Absorbs a factor `(m κ)^d * Q(a / κ, b / κ)` into a 3-variable polynomial `P` vanishing
at `0`, trading one power of `m` from `P` to lift `Q` to degree `d + 1`. -/
public noncomputable def shiftEval3 (d : ℕ) (P : MvPolynomial (Fin 3) ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ P.support,
    if 1 ≤ s 0 then
      MvPolynomial.monomial (s - Finsupp.single 0 1) (P.coeff s) * liftPoly (d + 1) Q
    else if 1 ≤ s 1 then
      MvPolynomial.monomial (s - Finsupp.single 1 1) (P.coeff s) *
        liftPoly (d + 1) (MvPolynomial.X 1 * Q)
    else
      MvPolynomial.monomial (s - Finsupp.single 2 1) (P.coeff s) *
        liftPoly (d + 1) (MvPolynomial.X 0 * Q)

public lemma isNonnegPoly_shiftEval3 (d : ℕ) {P : MvPolynomial (Fin 3) ℝ}
    (hP : IsNonnegPoly P) {Q : MvPolynomial (Fin 2) ℝ} (hQ : IsNonnegPoly Q) :
    IsNonnegPoly (shiftEval3 d P Q) := by
  refine isNonnegPoly_sum P.support fun s _ ↦ ?_
  have hm : ∀ t : Fin 3 →₀ ℕ, IsNonnegPoly (MvPolynomial.monomial t (P.coeff s)) := fun t r ↦ by
    rw [MvPolynomial.coeff_monomial]; split_ifs
    · exact hP s
    · exact le_rfl
  split_ifs
  · exact isNonnegPoly_mul (hm _) (isNonnegPoly_liftPoly (d + 1) hQ)
  · exact isNonnegPoly_mul (hm _)
      (isNonnegPoly_liftPoly (d + 1) (isNonnegPoly_mul (isNonnegPoly_X 1) hQ))
  · exact isNonnegPoly_mul (hm _)
      (isNonnegPoly_liftPoly (d + 1) (isNonnegPoly_mul (isNonnegPoly_X 0) hQ))

public lemma eval_shiftEval3 {κ m a b : ℝ} (hκ : 0 < κ) (d : ℕ)
    {P : MvPolynomial (Fin 3) ℝ} (hP0 : P.coeff 0 = 0)
    {Q : MvPolynomial (Fin 2) ℝ} (hdQ : HasDegBound d Q) :
    MvPolynomial.eval ![m * κ, m * b, m * a] (shiftEval3 d P Q) =
      MvPolynomial.eval ![m * κ, m * b, m * a] P *
        ((m * κ) ^ d * MvPolynomial.eval ![a / κ, b / κ] Q) := by
  rw [shiftEval3, map_sum, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_ne : s ≠ 0 := by rintro rfl; exact MvPolynomial.mem_support_iff.mp hs hP0
  have hdQ1 : HasDegBound (d + 1) Q := hasDegBound_mono (Nat.le_succ d) hdQ
  have hdQ_X1 : HasDegBound (d + 1) (MvPolynomial.X 1 * Q) := by
    simpa [Nat.add_comm] using hasDegBound_mul (hasDegBound_X 1) hdQ
  have hdQ_X0 : HasDegBound (d + 1) (MvPolynomial.X 0 * Q) := by
    simpa [Nat.add_comm] using hasDegBound_mul (hasDegBound_X 0) hdQ
  have hb : m * b = (m * κ) * (b / κ) := by field_simp [hκ.ne']
  have ha : m * a = (m * κ) * (a / κ) := by field_simp [hκ.ne']
  by_cases h0 : 1 ≤ s 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, map_mul, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three,
      eval_liftPoly hκ (d + 1) hdQ1]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), tsub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hp0 : (m * κ) ^ (s 0 - 1) * (m * κ) ^ (d + 1) = (m * κ) ^ s 0 * (m * κ) ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc P.coeff s * ((m * κ) ^ (s 0 - 1) * (m * b) ^ s 1 * (m * a) ^ s 2) *
          ((m * κ) ^ (d + 1) * MvPolynomial.eval ![a / κ, b / κ] Q)
        = P.coeff s * (((m * κ) ^ (s 0 - 1) * (m * κ) ^ (d + 1)) * (m * b) ^ s 1 * (m * a) ^ s 2) *
            MvPolynomial.eval ![a / κ, b / κ] Q := by ring
      _ = P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ s 1 * (m * a) ^ s 2) *
            ((m * κ) ^ d * MvPolynomial.eval ![a / κ, b / κ] Q) := by rw [hp0]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    by_cases h1 : 1 ≤ s 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, map_mul, MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_three,
        eval_liftPoly hκ (d + 1) hdQ_X1, map_mul, MvPolynomial.eval_X]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), tsub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hp1 : (m * b) ^ (s 1 - 1) * ((m * κ) ^ (d + 1) * (b / κ)) =
          (m * b) ^ s 1 * (m * κ) ^ d := by
        have hpow : (m * b) ^ (s 1 - 1) * (m * b) = (m * b) ^ s 1 := by
          rw [← pow_succ]; congr 1; omega
        calc (m * b) ^ (s 1 - 1) * ((m * κ) ^ (d + 1) * (b / κ))
            = ((m * b) ^ (s 1 - 1) * ((m * κ) * (b / κ))) * (m * κ) ^ d := by rw [pow_succ]; ring
          _ = (m * b) ^ s 1 * (m * κ) ^ d := by rw [← hb, hpow]
      calc P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ (s 1 - 1) * (m * a) ^ s 2) *
            ((m * κ) ^ (d + 1) * (b / κ * MvPolynomial.eval ![a / κ, b / κ] Q))
          = P.coeff s * ((m * κ) ^ s 0 * ((m * b) ^ (s 1 - 1) * ((m * κ) ^ (d + 1) * (b / κ))) *
              (m * a) ^ s 2) * MvPolynomial.eval ![a / κ, b / κ] Q := by ring
        _ = P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ s 1 * (m * a) ^ s 2) *
              ((m * κ) ^ d * MvPolynomial.eval ![a / κ, b / κ] Q) := by rw [hp1]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have h2 : 1 ≤ s 2 := by
        by_contra h2; apply hs_ne; ext i; fin_cases i <;> simp <;> omega
      rw [map_mul, MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_three, Fin.prod_univ_three,
        eval_liftPoly hκ (d + 1) hdQ_X0, map_mul, MvPolynomial.eval_X]
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), tsub_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      have hp2 : (m * a) ^ (s 2 - 1) * ((m * κ) ^ (d + 1) * (a / κ)) =
          (m * a) ^ s 2 * (m * κ) ^ d := by
        have hpow : (m * a) ^ (s 2 - 1) * (m * a) = (m * a) ^ s 2 := by
          rw [← pow_succ]; congr 1; omega
        calc (m * a) ^ (s 2 - 1) * ((m * κ) ^ (d + 1) * (a / κ))
            = ((m * a) ^ (s 2 - 1) * ((m * κ) * (a / κ))) * (m * κ) ^ d := by rw [pow_succ]; ring
          _ = (m * a) ^ s 2 * (m * κ) ^ d := by rw [← ha, hpow]
      calc P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ s 1 * (m * a) ^ (s 2 - 1)) *
            ((m * κ) ^ (d + 1) * (a / κ * MvPolynomial.eval ![a / κ, b / κ] Q))
          = P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ s 1 *
              ((m * a) ^ (s 2 - 1) * ((m * κ) ^ (d + 1) * (a / κ)))) *
              MvPolynomial.eval ![a / κ, b / κ] Q := by ring
        _ = P.coeff s * ((m * κ) ^ s 0 * (m * b) ^ s 1 * (m * a) ^ s 2) *
              ((m * κ) ^ d * MvPolynomial.eval ![a / κ, b / κ] Q) := by rw [hp2]; ring

public lemma vec3_nonneg {m κ b a : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    ∀ i : Fin 3, 0 ≤ (![m * κ, m * b, m * a] : Fin 3 → ℝ) i := by
  intro i; fin_cases i
  · exact mul_nonneg hm hκ
  · exact mul_nonneg hm hb
  · exact mul_nonneg hm ha

public lemma vec2_nonneg {κ a b : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ i : Fin 2, 0 ≤ (![a / κ, b / κ] : Fin 2 → ℝ) i := by
  intro i; fin_cases i
  · exact div_nonneg ha hκ
  · exact div_nonneg hb hκ

end PolyHelpers

/-! ### 2. Smoothness and Generic Leibniz Bounds -/

section SmoothnessAndLeibniz

private lemma isFirstOrderWinfreeSol_analyticOnNhd_Ioo {N : ℕ} {ν : Fin N → ℝ} {κ : ℝ}
    {θ₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ} (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    (a b : ℝ) : AnalyticOnNhd ℝ θ0 (Set.Ioo a b) :=
  ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc
    (fun t _ ↦ (hθ0.2 t).hasDerivWithinAt)
    (fun t _ ↦ analyticOnNhd_winfreeField ν κ (θ0 t) (Set.mem_univ _))

public lemma isFirstOrderWinfreeSol_contDiff {N : ℕ} {ν : Fin N → ℝ} {κ : ℝ}
    {θ₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ} (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0) :
    ContDiff ℝ ⊤ θ0 :=
  contDiff_iff_contDiffAt.mpr fun t ↦
    (isFirstOrderWinfreeSol_analyticOnNhd_Ioo hθ0 (t - 1) (t + 1) t
      ⟨by linarith, by linarith⟩).contDiffAt

public lemma isInertialWinfreeSol_contDiff {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) :
    ContDiff ℝ ⊤ θm :=
  contDiff_iff_contDiffAt.mpr fun t ↦
    (hθm.analyticOnNhd_Ioo (t - 1) (t + 1) t ⟨by linarith, by linarith⟩).contDiffAt

public lemma contDiff_winfreeField_comp {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ)
    {θ : ℝ → Fin N → ℝ} (hθ : ContDiff ℝ ⊤ θ) :
    ContDiff ℝ ⊤ (fun t ↦ winfreeField ν κ (θ t)) :=
  (contDiff_iff_contDiffAt.mpr fun x ↦
    (analyticOnNhd_winfreeField ν κ x (Set.mem_univ _)).contDiffAt).comp hθ

public lemma contDiff_apply_pi {N : ℕ} {n : WithTop ℕ∞} {f : ℝ → Fin N → ℝ}
    (hf : ContDiff ℝ n f) (i : Fin N) :
    ContDiff ℝ n (fun t ↦ f t i) :=
  contDiff_pi.mp hf i

private lemma iteratedDeriv_iteratedDeriv (r m : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) :
    iteratedDeriv r (iteratedDeriv m f) = iteratedDeriv (r + m) f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_infty_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ⊤ f) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv m f) := by
  refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (F := F) (n := (⊤ : ℕ∞)) fun r _ ↦ ?_
  rw [iteratedDeriv_iteratedDeriv]
  exact (hf.of_le le_top).differentiable_iteratedDeriv (r + m) (WithTop.coe_lt_top _)

public lemma iteratedDeriv_apply_pi {N : ℕ} {f : ℝ → Fin N → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ (n : ℕ) (t : ℝ) (i : Fin N),
      iteratedDeriv n f t i = iteratedDeriv n (fun s ↦ f s i) t
  | 0, _, _ => rfl
  | n + 1, t, i => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hdiff_n : Differentiable ℝ (iteratedDeriv n f) :=
      (hf.of_le le_top).differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    have hd : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) t) t :=
      hdiff_n.differentiableAt.hasDerivAt
    have hproj : HasDerivAt ((ContinuousLinearMap.proj (R := ℝ) i) ∘ iteratedDeriv n f)
        (deriv (iteratedDeriv n f) t i) t :=
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have hfun : ((ContinuousLinearMap.proj (R := ℝ) i) ∘ iteratedDeriv n f) =
        iteratedDeriv n (fun s ↦ f s i) :=
      funext fun s ↦ iteratedDeriv_apply_pi hf n s i
    rw [← hfun]
    exact hproj.deriv.symm

public lemma deriv_sin_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    deriv (fun s ↦ Real.sin (f s)) = (fun s ↦ Real.cos (f s)) * deriv f := by
  funext s
  have hd : HasDerivAt f (deriv f s) s :=
    ((hf.of_le le_top).differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt
  have h1 : deriv (Real.sin ∘ f) s = Real.cos (f s) * deriv f s :=
    ((Real.hasDerivAt_sin (f s)).comp s hd).deriv
  exact h1

public lemma deriv_cos_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    deriv (fun s ↦ Real.cos (f s)) = -((fun s ↦ Real.sin (f s)) * deriv f) := by
  funext s
  have hd : HasDerivAt f (deriv f s) s :=
    ((hf.of_le le_top).differentiable (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt
  have h1 : deriv (Real.cos ∘ f) s = -Real.sin (f s) * deriv f s :=
    ((Real.hasDerivAt_cos (f s)).comp s hd).deriv
  change deriv (Real.cos ∘ f) s = -(Real.sin (f s) * deriv f s)
  linarith

public lemma abs_iteratedDeriv_mul_le_sum {g f : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) (t : ℝ)
    {bg bf : ℕ → ℝ} (hbg : ∀ q ≤ n, |iteratedDeriv q g t| ≤ bg q)
    (hbf : ∀ q ≤ n, |iteratedDeriv q f t| ≤ bf q) :
    |iteratedDeriv n (g * f) t| ≤
      ∑ q ∈ Finset.range (n + 1), (n.choose q : ℝ) * bg q * bf (n - q) := by
  rw [iteratedDeriv_mul
    (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h1 := hbg q hq_le
  have h2 := hbf (n - q) (by omega)
  have hnn : 0 ≤ (n.choose q : ℝ) * bg q :=
    mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h1)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (abs_nonneg _) hnn

public lemma abs_iteratedDeriv_mul_sub_mul_le_sum {g₁ f₁ g₂ f₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ ⊤ g₁) (hf₁ : ContDiff ℝ ⊤ f₁)
    (hg₂ : ContDiff ℝ ⊤ g₂) (hf₂ : ContDiff ℝ ⊤ f₂) (n : ℕ) (t : ℝ)
    {dg bg₁ df bf₂ : ℕ → ℝ}
    (hdg : ∀ q ≤ n, |iteratedDeriv q g₁ t - iteratedDeriv q g₂ t| ≤ dg q)
    (hbg₁ : ∀ q ≤ n, |iteratedDeriv q g₁ t| ≤ bg₁ q)
    (hdf : ∀ q ≤ n, |iteratedDeriv q f₁ t - iteratedDeriv q f₂ t| ≤ df q)
    (hbf₂ : ∀ q ≤ n, |iteratedDeriv q f₂ t| ≤ bf₂ q) :
    |iteratedDeriv n (g₁ * f₁) t - iteratedDeriv n (g₂ * f₂) t| ≤
      ∑ q ∈ Finset.range (n + 1),
        (n.choose q : ℝ) * (dg q * bf₂ (n - q) + bg₁ q * df (n - q)) := by
  rw [iteratedDeriv_mul (hg₁.contDiffAt.of_le le_top) (hf₁.contDiffAt.of_le le_top),
    iteratedDeriv_mul (hg₂.contDiffAt.of_le le_top) (hf₂.contDiffAt.of_le le_top),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have heq : (n.choose q : ℝ) * iteratedDeriv q g₁ t * iteratedDeriv (n - q) f₁ t -
      (n.choose q : ℝ) * iteratedDeriv q g₂ t * iteratedDeriv (n - q) f₂ t =
      (n.choose q : ℝ) *
        ((iteratedDeriv q g₁ t - iteratedDeriv q g₂ t) * iteratedDeriv (n - q) f₂ t +
          iteratedDeriv q g₁ t *
            (iteratedDeriv (n - q) f₁ t - iteratedDeriv (n - q) f₂ t)) := by ring
  rw [heq, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    have h1 := hdg q hq_le
    have h2 := hbf₂ (n - q) (by omega)
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · rw [abs_mul]
    have h1 := hbg₁ q hq_le
    have h2 := hdf (n - q) (by omega)
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

end SmoothnessAndLeibniz

/-! ### 3. First-Order Higher-Derivative Polynomial Bounds -/

section FirstOrderBounds

private noncomputable def trigPoly {k : ℕ} (R : ℕ → MvPolynomial (Fin k) ℝ) :
    ℕ → MvPolynomial (Fin k) ℝ
  | 0 => MvPolynomial.C 1
  | n + 1 =>
    ∑ q ∈ (Finset.range (n + 1)).attach,
      have : q.1 < n + 1 := Finset.mem_range.mp q.2
      MvPolynomial.C (n.choose q.1 : ℝ) * trigPoly R q.1 * R (n - q.1 + 1)

private lemma trigPoly_succ_eq {k : ℕ} (R : ℕ → MvPolynomial (Fin k) ℝ) (n : ℕ) :
    trigPoly R (n + 1) =
      ∑ q ∈ Finset.range (n + 1),
        MvPolynomial.C (n.choose q : ℝ) * trigPoly R q * R (n - q + 1) := by
  rw [trigPoly]
  exact Finset.sum_attach (Finset.range (n + 1)) fun q ↦
    MvPolynomial.C (n.choose q : ℝ) * trigPoly R q * R (n - q + 1)

private lemma isNonnegPoly_trigPoly {k : ℕ} {R : ℕ → MvPolynomial (Fin k) ℝ}
    (hR : ∀ j, 1 ≤ j → IsNonnegPoly (R j)) :
    ∀ n : ℕ, IsNonnegPoly (trigPoly R n)
  | 0 => by rw [trigPoly]; exact isNonnegPoly_C zero_le_one
  | n + 1 => by
    rw [trigPoly_succ_eq]
    refine isNonnegPoly_sum (Finset.range (n + 1)) fun q hq ↦ ?_
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    exact isNonnegPoly_mul
      (isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg _)) (isNonnegPoly_trigPoly hR q))
      (hR (n - q + 1) (by omega))

private lemma hasDegBound_trigPoly {R : ℕ → MvPolynomial (Fin 2) ℝ}
    (hdR : ∀ j, 1 ≤ j → HasDegBound j (R j)) :
    ∀ n : ℕ, HasDegBound n (trigPoly R n)
  | 0 => by rw [trigPoly]; exact hasDegBound_C 0 1
  | n + 1 => by
    rw [trigPoly_succ_eq]
    refine hasDegBound_sum (Finset.range (n + 1)) fun q hq ↦ ?_
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have h1 := hasDegBound_mul (hasDegBound_C 0 (n.choose q : ℝ)) (hasDegBound_trigPoly hdR q)
    rw [zero_add] at h1
    have h2 := hasDegBound_mul h1 (hdR (n - q + 1) (by omega))
    have heq : q + (n - q + 1) = n + 1 := by omega
    rwa [heq] at h2

private lemma abs_iteratedDeriv_sin_cos_le_kappa {κ : ℝ} (hκ : 0 ≤ κ)
    {u : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i)
    {R : ℕ → MvPolynomial (Fin 2) ℝ} (hR : ∀ j, 1 ≤ j → IsNonnegPoly (R j))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {t : ℝ} :
    ∀ (n : ℕ),
      (∀ j, 1 ≤ j → j ≤ n → |iteratedDeriv j f t| ≤ κ ^ j * MvPolynomial.eval u (R j)) →
      |iteratedDeriv n (fun s ↦ Real.sin (f s)) t| ≤
        κ ^ n * MvPolynomial.eval u (trigPoly R n) ∧
      |iteratedDeriv n (fun s ↦ Real.cos (f s)) t| ≤
        κ ^ n * MvPolynomial.eval u (trigPoly R n)
  | 0, _ => by
    rw [trigPoly]
    simp only [iteratedDeriv_zero, pow_zero, one_mul, map_one]
    exact ⟨Real.abs_sin_le_one (f t), Real.abs_cos_le_one (f t)⟩
  | n + 1, hbound => by
    have hih : ∀ q ≤ n,
        |iteratedDeriv q (fun s ↦ Real.sin (f s)) t| ≤
          κ ^ q * MvPolynomial.eval u (trigPoly R q) ∧
        |iteratedDeriv q (fun s ↦ Real.cos (f s)) t| ≤
          κ ^ q * MvPolynomial.eval u (trigPoly R q) := fun q hq ↦
      abs_iteratedDeriv_sin_cos_le_kappa hκ hu hR hf q fun j hj1 hj2 ↦
        hbound j hj1 (hj2.trans (Nat.le_succ_of_le hq))
    have hstep : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g →
        (∀ q ≤ n, |iteratedDeriv q g t| ≤ κ ^ q * MvPolynomial.eval u (trigPoly R q)) →
        |iteratedDeriv n (g * deriv f) t| ≤
          κ ^ (n + 1) * MvPolynomial.eval u (trigPoly R (n + 1)) := by
      intro g hg hgb
      have hderiv_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := by
        rw [← iteratedDeriv_one]
        exact contDiff_infty_iteratedDeriv hf 1
      have hmul := abs_iteratedDeriv_mul_le_sum (hg.of_le le_top) hderiv_cd n t
          (bf := fun q ↦ κ ^ (q + 1) * MvPolynomial.eval u (R (q + 1))) hgb
          (fun q hq ↦ by
            rw [← iteratedDeriv_succ']
            exact hbound (q + 1) (by omega) (by omega))
      refine hmul.trans_eq ?_
      rw [trigPoly_succ_eq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp only [map_mul, MvPolynomial.eval_C]
      have hexp : κ ^ q * κ ^ (n - q + 1) = κ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      calc (n.choose q : ℝ) * (κ ^ q * MvPolynomial.eval u (trigPoly R q)) *
            (κ ^ (n - q + 1) * MvPolynomial.eval u (R (n - q + 1)))
          = (κ ^ q * κ ^ (n - q + 1)) *
              ((n.choose q : ℝ) * MvPolynomial.eval u (trigPoly R q) *
                MvPolynomial.eval u (R (n - q + 1))) := by ring
        _ = κ ^ (n + 1) *
              ((n.choose q : ℝ) * MvPolynomial.eval u (trigPoly R q) *
                MvPolynomial.eval u (R (n - q + 1))) := by rw [hexp]
    refine ⟨?_, ?_⟩
    · rw [iteratedDeriv_succ', deriv_sin_comp hf]
      exact hstep _ (Real.contDiff_cos.comp hf) fun q hq ↦ (hih q hq).2
    · rw [iteratedDeriv_succ', deriv_cos_comp hf, iteratedDeriv_neg, abs_neg]
      exact hstep _ (Real.contDiff_sin.comp hf) fun q hq ↦ (hih q hq).1

private noncomputable def firstOrderPolyStep (n : ℕ)
    (ih : ∀ m < n, MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  match n with
  | 0 => 0
  | 1 => MvPolynomial.X 1 + MvPolynomial.C 2
  | k + 2 =>
    let prev : ℕ → MvPolynomial (Fin 2) ℝ := fun j ↦ if hj : j < k + 2 then ih j hj else 0
    ∑ r ∈ Finset.range (k + 2),
      MvPolynomial.C (2 * ((k + 1).choose r : ℝ)) *
        trigPoly prev r * trigPoly prev (k + 1 - r)

private noncomputable def firstOrderPoly : ℕ → MvPolynomial (Fin 2) ℝ :=
  WellFounded.fix wellFounded_lt firstOrderPolyStep

private lemma firstOrderPoly_zero_eq : firstOrderPoly 0 = 0 := by
  rw [firstOrderPoly, WellFounded.fix_eq]; rfl

private lemma firstOrderPoly_one_eq : firstOrderPoly 1 = MvPolynomial.X 1 + MvPolynomial.C 2 := by
  rw [firstOrderPoly, WellFounded.fix_eq]; rfl

private lemma trigPoly_congr {k : ℕ} {R₁ R₂ : ℕ → MvPolynomial (Fin k) ℝ}
    (n : ℕ) (h : ∀ j ≤ n, R₁ j = R₂ j) : trigPoly R₁ n = trigPoly R₂ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [trigPoly, trigPoly]
    | succ m =>
      rw [trigPoly_succ_eq, trigPoly_succ_eq]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [ih q (by omega) fun j hj ↦ h j (by omega), h (m - q + 1) (by omega)]

private lemma firstOrderPoly_succ_succ_eq (k : ℕ) :
    firstOrderPoly (k + 2) =
      ∑ r ∈ Finset.range (k + 2),
        MvPolynomial.C (2 * ((k + 1).choose r : ℝ)) *
          trigPoly firstOrderPoly r * trigPoly firstOrderPoly (k + 1 - r) := by
  rw [firstOrderPoly, WellFounded.fix_eq]
  dsimp only [firstOrderPolyStep]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 : trigPoly (fun j ↦ if hj : j < k + 2 then firstOrderPoly j else 0) r =
      trigPoly firstOrderPoly r :=
    trigPoly_congr r fun j hj ↦ dite_eq_left_of_eq_true (eq_true (by omega))
  have h2 : trigPoly (fun j ↦ if hj : j < k + 2 then firstOrderPoly j else 0) (k + 1 - r) =
      trigPoly firstOrderPoly (k + 1 - r) :=
    trigPoly_congr (k + 1 - r) fun j hj ↦ dite_eq_left_of_eq_true (eq_true (by omega))
  change MvPolynomial.C (2 * ((k + 1).choose r : ℝ)) *
      trigPoly (fun j ↦ if hj : j < k + 2 then firstOrderPoly j else 0) r *
      trigPoly (fun j ↦ if hj : j < k + 2 then firstOrderPoly j else 0) (k + 1 - r) = _
  rw [h1, h2]; rfl

private lemma isNonnegPoly_firstOrderPoly : ∀ n : ℕ, IsNonnegPoly (firstOrderPoly n)
  | 0 => by rw [firstOrderPoly_zero_eq]; exact isNonnegPoly_zero
  | 1 => by
    rw [firstOrderPoly_one_eq]
    exact isNonnegPoly_add (isNonnegPoly_X 1) (isNonnegPoly_C (by norm_num))
  | k + 2 => by
    have hprev : ∀ j, 1 ≤ j → j ≤ k + 1 → IsNonnegPoly (firstOrderPoly j) := fun j _ hj ↦ by
      have : j < k + 2 := Nat.lt_succ_of_le hj
      exact isNonnegPoly_firstOrderPoly j
    have htrig : ∀ r ≤ k + 1,
        IsNonnegPoly (trigPoly (fun j ↦ if j ≤ k + 1 then firstOrderPoly j else 0) r) :=
      fun r _ ↦ isNonnegPoly_trigPoly (fun j hj ↦ by
        split_ifs with hj2
        · exact hprev j hj hj2
        · exact isNonnegPoly_zero) r
    have htrig_eq : ∀ r ≤ k + 1,
        trigPoly (fun j ↦ if j ≤ k + 1 then firstOrderPoly j else 0) r =
          trigPoly firstOrderPoly r := fun r hr ↦
      trigPoly_congr r fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hj.trans hr) h
    rw [firstOrderPoly_succ_succ_eq]
    refine isNonnegPoly_sum (Finset.range (k + 2)) fun r hr ↦ ?_
    have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := htrig r hr_le
    have h2 := htrig (k + 1 - r) (by omega)
    rw [htrig_eq r hr_le] at h1
    rw [htrig_eq (k + 1 - r) (by omega)] at h2
    exact isNonnegPoly_mul (isNonnegPoly_mul (isNonnegPoly_C (by positivity)) h1) h2

private lemma hasDegBound_firstOrderPoly_pred (k : ℕ) (hk : 1 ≤ k) :
    HasDegBound k (firstOrderPoly (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hprev : ∀ j, 1 ≤ j → j ≤ m + 1 → HasDegBound j (firstOrderPoly j) := by
    intro j hj1 hj2
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
    cases r with
    | zero =>
      rw [firstOrderPoly_one_eq]
      simpa using hasDegBound_add (hasDegBound_X 1) (hasDegBound_C 1 2)
    | succ q =>
      have hq_lt : q + 1 < m + 1 := by omega
      exact hasDegBound_mono (Nat.le_succ (q + 1))
        (hasDegBound_firstOrderPoly_pred (q + 1) (by omega))
  have htrig : ∀ r ≤ m + 1, HasDegBound r (trigPoly firstOrderPoly r) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      cases r with
      | zero => rw [trigPoly]; exact hasDegBound_C 0 1
      | succ q =>
        rw [trigPoly_succ_eq]
        refine hasDegBound_sum (Finset.range (q + 1)) fun a ha ↦ ?_
        have ha_le : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have ha_ih : HasDegBound a (trigPoly firstOrderPoly a) := ih a (by omega) (by omega)
        have h1 := hasDegBound_mul (hasDegBound_C 0 (q.choose a : ℝ)) ha_ih
        rw [zero_add] at h1
        have h2 := hasDegBound_mul h1 (hprev (q - a + 1) (by omega) (by omega))
        have heq : a + (q - a + 1) = q + 1 := by omega
        rwa [heq] at h2
  rw [firstOrderPoly_succ_succ_eq]
  refine hasDegBound_sum (Finset.range (m + 2)) fun r hr ↦ ?_
  have hr_le : r ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h1 := hasDegBound_mul
    (hasDegBound_C 0 (2 * ((m + 1).choose r : ℝ))) (htrig r hr_le)
  rw [zero_add] at h1
  have h2 := hasDegBound_mul h1 (htrig (m + 1 - r) (by omega))
  have heq : r + (m + 1 - r) = m + 1 := by omega
  rwa [heq] at h2

private lemma abs_iteratedDeriv_winfreeField_of_firstOrderBound {N : ℕ} (hN : 0 < N)
    {ν : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ) {u : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hu1 : ‖ν‖ / κ ≤ u 1) {θ : ℝ → Fin N → ℝ} (hθ : ContDiff ℝ ⊤ θ) {t : ℝ} :
    ∀ (k : ℕ),
      (∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin N,
        |iteratedDeriv j (fun s ↦ θ s i) t| ≤ κ ^ j * MvPolynomial.eval u (firstOrderPoly j)) →
      ∀ i : Fin N,
        |iteratedDeriv k (fun s ↦ winfreeField ν κ (θ s) i) t| ≤
          κ ^ (k + 1) * MvPolynomial.eval u (firstOrderPoly (k + 1))
  | 0, _ => by
    intro i
    have h1 : |winfreeField ν κ (θ t) i| ≤ |ν i| + 2 * κ :=
      abs_winfreeField_apply_le ν hκ.le (θ t) i
    have hν : |ν i| ≤ ‖ν‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ν i
    have hνκ : ‖ν‖ ≤ κ * u 1 := by
      have := mul_le_mul_of_nonneg_left hu1 hκ.le
      rwa [mul_div_cancel₀ _ hκ.ne'] at this
    rw [zero_add, firstOrderPoly_one_eq]
    simp only [iteratedDeriv_zero, pow_one, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linarith
  | k + 1, hbound => by
    intro i
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let S : ℝ → ℝ := fun s ↦ ∑ j : Fin N, (1 + Real.cos (θ s j))
    have hS_cd : ContDiff ℝ ⊤ S :=
      ContDiff.sum fun j _ ↦ contDiff_const.add (Real.contDiff_cos.comp (contDiff_apply_pi hθ j))
    have hsin_cd : ContDiff ℝ ⊤ (fun s ↦ Real.sin (θ s i)) :=
      Real.contDiff_sin.comp (contDiff_apply_pi hθ i)
    have hF_eq : (fun s ↦ winfreeField ν κ (θ s) i) =
        fun s ↦ ν i - (κ / N) * (S s * Real.sin (θ s i)) := by
      funext s
      rw [winfreeField_apply, orderParam_def]
      dsimp only [S]
      ring
    rw [hF_eq, iteratedDeriv_const_sub (by omega : 0 < k + 1), iteratedDeriv_neg, abs_neg,
      iteratedDeriv_const_mul (c := κ / (N : ℝ)) (f := fun s ↦ S s * Real.sin (θ s i))
        (((hS_cd.mul hsin_cd).contDiffAt).of_le le_top), abs_mul,
      abs_of_pos (div_pos hκ hN_pos)]
    have hS_bound : ∀ r ≤ k + 1,
        |iteratedDeriv r S t| ≤
          2 * (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r)) := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        have hS0 : |iteratedDeriv 0 S t| ≤ 2 * (N : ℝ) := by
          simp only [iteratedDeriv_zero, S]
          have hterm0 : ∀ j : Fin N, |1 + Real.cos (θ t j)| ≤ 2 := by
            intro j
            have hc := abs_le.mp (Real.abs_cos_le_one (θ t j))
            rw [abs_of_nonneg (by linarith [hc.1])]
            linarith [hc.2]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ ↦ hterm0 j).trans (by simp [mul_comm]))
        rw [trigPoly]
        simp only [pow_zero, map_one, mul_one]
        exact hS0
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hS_sum : iteratedDeriv r (fun s ↦ ∑ j : Fin N, (1 + Real.cos (θ s j))) t =
            ∑ j : Fin N, iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t := by
          change iteratedDeriv r
            (fun s ↦ ∑ j : Fin N, (1 + (Real.cos ∘ fun τ ↦ θ τ j) s)) t = _
          rw [iteratedDeriv_fun_sum fun j _ ↦
            (contDiff_const.add
              (Real.contDiff_cos.comp (contDiff_apply_pi hθ j))).contDiffAt.of_le le_top]
          refine Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_add hr_pos 1
        dsimp only [S]
        rw [hS_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j : Fin N,
            |iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t| ≤
              κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r) := fun j ↦
          (abs_iteratedDeriv_sin_cos_le_kappa hκ.le hu (fun m _ ↦ isNonnegPoly_firstOrderPoly m)
            (contDiff_apply_pi hθ j) r
            (fun m hm1 hm2 ↦ hbound m hm1 (hm2.trans hr) j)).2
        calc ∑ j : Fin N, |iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t|
            ≤ ∑ _j : Fin N, (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r)) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r)) := by simp
          _ ≤ 2 * (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r)) := by
              have hnn : 0 ≤ (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r)) :=
                mul_nonneg hN_pos.le (mul_nonneg (pow_nonneg hκ.le _)
                  (eval_nonneg_of_isNonnegPoly
                    (isNonnegPoly_trigPoly (fun m _ ↦ isNonnegPoly_firstOrderPoly m) r) hu))
              linarith
    have hsin_bound : ∀ q ≤ k + 1,
        |iteratedDeriv q (fun s ↦ Real.sin (θ s i)) t| ≤
          κ ^ q * MvPolynomial.eval u (trigPoly firstOrderPoly q) := fun q hq ↦
      (abs_iteratedDeriv_sin_cos_le_kappa hκ.le hu (fun m _ ↦ isNonnegPoly_firstOrderPoly m)
        (contDiff_apply_pi hθ i) q
        (fun m hm1 hm2 ↦ hbound m hm1 (hm2.trans hq) i)).1
    have hmul := abs_iteratedDeriv_mul_le_sum (hS_cd.of_le le_top) (hsin_cd.of_le le_top)
      (k + 1) t hS_bound hsin_bound
    have hsum_le :
        (κ / N) * ∑ r ∈ Finset.range (k + 2),
          ((k + 1).choose r : ℝ) *
            (2 * (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r))) *
            (κ ^ (k + 1 - r) * MvPolynomial.eval u (trigPoly firstOrderPoly (k + 1 - r))) ≤
        κ ^ (k + 2) * MvPolynomial.eval u (firstOrderPoly (k + 2)) := by
      rw [firstOrderPoly_succ_succ_eq, map_sum, Finset.mul_sum]
      refine le_of_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp only [map_mul, MvPolynomial.eval_C]
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hexp : κ * (κ ^ r * κ ^ (k + 1 - r)) = κ ^ (k + 2) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      calc (κ / N) * (((k + 1).choose r : ℝ) *
              (2 * (N : ℝ) * (κ ^ r * MvPolynomial.eval u (trigPoly firstOrderPoly r))) *
              (κ ^ (k + 1 - r) * MvPolynomial.eval u (trigPoly firstOrderPoly (k + 1 - r))))
          = ((N : ℝ) / N) * ((κ * (κ ^ r * κ ^ (k + 1 - r))) *
              (2 * ((k + 1).choose r : ℝ) *
                MvPolynomial.eval u (trigPoly firstOrderPoly r) *
                MvPolynomial.eval u (trigPoly firstOrderPoly (k + 1 - r)))) := by ring
        _ = κ ^ (k + 2) *
              (2 * ((k + 1).choose r : ℝ) *
                MvPolynomial.eval u (trigPoly firstOrderPoly r) *
                MvPolynomial.eval u (trigPoly firstOrderPoly (k + 1 - r))) := by
            rw [div_self hN_ne, one_mul, hexp]
    exact (mul_le_mul_of_nonneg_left hmul (div_nonneg hκ.le hN_pos.le)).trans hsum_le

private lemma norm_iteratedDeriv_firstOrder_le {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ : ℝ}
    (hκ : 0 < κ) {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ}
    (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0) (t : ℝ) :
    ∀ (n : ℕ), 1 ≤ n →
      ‖iteratedDeriv n θ0 t‖ ≤
        κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (firstOrderPoly n)
  | 0, hn => by omega
  | k + 1, _ => by
    have hcd : ContDiff ℝ ⊤ θ0 := isFirstOrderWinfreeSol_contDiff hθ0
    have hderiv_eq : deriv θ0 = fun s ↦ winfreeField ν κ (θ0 s) := funext fun s ↦ (hθ0.2 s).deriv
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hu : ∀ i, 0 ≤ u i := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
    have hnn : 0 ≤ κ ^ (k + 1) * MvPolynomial.eval u (firstOrderPoly (k + 1)) :=
      mul_nonneg (pow_nonneg hκ.le _)
        (eval_nonneg_of_isNonnegPoly (isNonnegPoly_firstOrderPoly (k + 1)) hu)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    rw [Real.norm_eq_abs, iteratedDeriv_succ', hderiv_eq,
      iteratedDeriv_apply_pi (contDiff_winfreeField_comp ν κ hcd) k t i]
    refine abs_iteratedDeriv_winfreeField_of_firstOrderBound hN hκ hu (by simp [u]) hcd k
      (fun j hj1 hj2 r ↦ ?_) i
    rw [← iteratedDeriv_apply_pi hcd j t r]
    have hj_lt : j < k + 1 := Nat.lt_succ_of_le hj2
    exact (norm_le_pi_norm (iteratedDeriv j θ0 t) r).trans
      (norm_iteratedDeriv_firstOrder_le hN hκ (θ₀ := θ₀) (ω₀ := ω₀) hθ0 t j hj1)

public theorem exists_firstOrder_higher_deriv_poly :
    ∃ R : ℕ → MvPolynomial (Fin 2) ℝ,
      (∀ n : ℕ, IsNonnegPoly (R n)) ∧
      (∀ n : ℕ, HasDegBound n (R n)) ∧
      (∀ k : ℕ, 1 ≤ k → HasDegBound k (R (k + 1))) ∧
      (∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ : ℝ}, 0 < κ →
        ∀ {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ},
          IsFirstOrderWinfreeSol ν κ θ₀ θ0 → ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
            ‖iteratedDeriv n θ0 t‖ ≤
              κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R n)) := by
  refine ⟨firstOrderPoly, isNonnegPoly_firstOrderPoly, ?_, hasDegBound_firstOrderPoly_pred,
    fun {N} hN {ν κ} hκ {θ₀ ω₀ θ0} hθ0 t n hn ↦
      norm_iteratedDeriv_firstOrder_le hN hκ hθ0 t n hn⟩
  intro n
  cases n with
  | zero => rw [firstOrderPoly_zero_eq]; exact hasDegBound_zero 0
  | succ k =>
    cases k with
    | zero =>
      rw [firstOrderPoly_one_eq]
      simpa using hasDegBound_add (hasDegBound_X 1) (hasDegBound_C 1 2)
    | succ m =>
      exact hasDegBound_mono (Nat.le_succ (m + 1))
        (hasDegBound_firstOrderPoly_pred (m + 1) (by omega))

end FirstOrderBounds

/-! ### 4. Differentiated Duhamel Identities and Integral Estimates -/

section DuhamelAndIntegrals

public lemma integral_exp_sub_div_hd {m t : ℝ} (hm : 0 < m) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) = m * (1 - Real.exp (-t / m)) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ m * Real.exp (-(t - u) / m)) (Real.exp (-(t - s) / m)) s := by
    intro s _
    have h1 : HasDerivAt (fun u ↦ -(t - u) / m) m⁻¹ s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      have hd : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
        rw [heq]; simpa using (hasDerivAt_id s).sub_const t
      simpa [div_eq_mul_inv] using hd.div_const m
    convert (h1.exp).const_mul m using 1; field_simp [hm.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have h0 : -(t - 0) / m = -t / m := by ring
  have ht : -(t - t) / m = 0 := by ring
  rw [ht, h0, Real.exp_zero]; ring

public lemma integral_exp_mul_one_add_div_exp_neg_le {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (r : ℕ) :
    ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (-s / m)) ≤
      m * (1 + t / m) ^ (r + 1) * Real.exp (-t / m) := by
  have hmono :
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (-s / m)) ≤
      ∫ _s in (0 : ℝ)..t, (1 + t / m) ^ r * Real.exp (-t / m) := by
    refine intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (intervalIntegrable_const) fun s hs ↦ ?_
    have hexp : Real.exp (-(t - s) / m) * Real.exp (-s / m) = Real.exp (-t / m) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1s : 0 ≤ 1 + s / m := by have := div_nonneg hs.1 hm.le; linarith
    have hpow : (1 + s / m) ^ r ≤ (1 + t / m) ^ r :=
      pow_le_pow_left₀ h1s (by gcongr; exact hs.2) r
    calc Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (-s / m))
        = (1 + s / m) ^ r * (Real.exp (-(t - s) / m) * Real.exp (-s / m)) := by ring
      _ = (1 + s / m) ^ r * Real.exp (-t / m) := by rw [hexp]
      _ ≤ (1 + t / m) ^ r * Real.exp (-t / m) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have ht_le : t ≤ m * (1 + t / m) := by
    have htm : t = m * (t / m) := by field_simp [hm.ne']
    nlinarith
  have h1t_nn : 0 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  calc ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (-s / m))
      ≤ t * ((1 + t / m) ^ r * Real.exp (-t / m)) := hmono
    _ ≤ (m * (1 + t / m)) * ((1 + t / m) ^ r * Real.exp (-t / m)) :=
        mul_le_mul_of_nonneg_right ht_le (mul_nonneg (pow_nonneg h1t_nn _) (Real.exp_pos _).le)
    _ = m * (1 + t / m) ^ (r + 1) * Real.exp (-t / m) := by rw [pow_succ']; ring

public lemma integral_exp_mul_one_add_div_exp_sub_le {m κ t : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) (r : ℕ) :
    ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (4 * κ * s - s / m)) ≤
      m * (1 + t / m) ^ (r + 1) * Real.exp (4 * κ * t - t / m) := by
  have hmono :
      ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (4 * κ * s - s / m)) ≤
      ∫ _s in (0 : ℝ)..t, (1 + t / m) ^ r * Real.exp (4 * κ * t - t / m) := by
    refine intervalIntegral.integral_mono_on ht
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (intervalIntegrable_const) fun s hs ↦ ?_
    have hexp : Real.exp (-(t - s) / m) * Real.exp (4 * κ * s - s / m) ≤
        Real.exp (4 * κ * t - t / m) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(t - s) / m + (4 * κ * s - s / m) = 4 * κ * s - t / m := by ring
      rw [h1]; nlinarith [hs.2]
    have h1s : 0 ≤ 1 + s / m := by have := div_nonneg hs.1 hm.le; linarith
    have hpow : (1 + s / m) ^ r ≤ (1 + t / m) ^ r :=
      pow_le_pow_left₀ h1s (by gcongr; exact hs.2) r
    calc Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (4 * κ * s - s / m))
        = (1 + s / m) ^ r * (Real.exp (-(t - s) / m) * Real.exp (4 * κ * s - s / m)) := by ring
      _ ≤ (1 + t / m) ^ r * Real.exp (4 * κ * t - t / m) :=
          mul_le_mul hpow hexp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (pow_nonneg (by have := div_nonneg ht hm.le; linarith) _)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have ht_le : t ≤ m * (1 + t / m) := by
    have htm : t = m * (t / m) := by field_simp [hm.ne']
    nlinarith
  have h1t_nn : 0 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  calc ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * ((1 + s / m) ^ r * Real.exp (4 * κ * s - s / m))
      ≤ t * ((1 + t / m) ^ r * Real.exp (4 * κ * t - t / m)) := hmono
    _ ≤ (m * (1 + t / m)) * ((1 + t / m) ^ r * Real.exp (4 * κ * t - t / m)) :=
        mul_le_mul_of_nonneg_right ht_le (mul_nonneg (pow_nonneg h1t_nn _) (Real.exp_pos _).le)
    _ = m * (1 + t / m) ^ (r + 1) * Real.exp (4 * κ * t - t / m) := by rw [pow_succ']; ring

public lemma iteratedDeriv_two_inertial {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) :
    iteratedDeriv 2 θm = fun t ↦ m⁻¹ • (winfreeField ν κ (θm t) - deriv θm t) := by
  funext t
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hθm.2.2 t).2.deriv

public lemma iteratedDeriv_inertial_succ_eq {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ}
    {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm)
    (k : ℕ) (t : ℝ) (i : Fin N) :
    iteratedDeriv (k + 2) θm t i =
      m⁻¹ * (iteratedDeriv k (fun s ↦ winfreeField ν κ (θm s) i) t -
        iteratedDeriv (k + 1) θm t i) := by
  have hcd : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
  have hF_cd : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θm s)) :=
    contDiff_winfreeField_comp ν κ hcd
  have h2 : iteratedDeriv (k + 2) θm t =
      m⁻¹ • (iteratedDeriv k (fun s ↦ winfreeField ν κ (θm s)) t -
        iteratedDeriv (k + 1) θm t) := by
    have hderiv2 : deriv (deriv θm) =
        fun s ↦ m⁻¹ • (winfreeField ν κ (θm s) - iteratedDeriv 1 θm s) :=
      funext fun s ↦ by rw [iteratedDeriv_one]; exact (hθm.2.2 s).2.deriv
    have hsub_cd :
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun s ↦ winfreeField ν κ (θm s) - iteratedDeriv 1 θm s) :=
      (hF_cd.of_le le_top).sub (contDiff_infty_iteratedDeriv hcd 1)
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv2]
    change iteratedDeriv k (m⁻¹ • fun s ↦ winfreeField ν κ (θm s) - iteratedDeriv 1 θm s) t = _
    rw [iteratedDeriv_const_smul
      (hsub_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) m⁻¹]
    congr 1
    change iteratedDeriv k ((fun s ↦ winfreeField ν κ (θm s)) - iteratedDeriv 1 θm) t = _
    have hadd1 : iteratedDeriv k (iteratedDeriv 1 θm) t = iteratedDeriv (k + 1) θm t :=
      congrFun (iteratedDeriv_iteratedDeriv k 1 θm) t
    rw [iteratedDeriv_sub (hF_cd.contDiffAt.of_le le_top)
      ((contDiff_infty_iteratedDeriv hcd 1).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      hadd1]
  rw [h2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, iteratedDeriv_apply_pi hF_cd k t i]

public lemma iteratedDeriv_inertial_eq_duhamel {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (_hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ} (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm)
    (k : ℕ) (i : Fin N) (t : ℝ) :
    iteratedDeriv (k + 1) θm t i =
      iteratedDeriv (k + 1) θm 0 i * Real.exp (-t / m) +
        (1 / m) * ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s := by
  have hcd : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
  have hF_cd : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θm s) i) :=
    contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcd) i
  let y : ℝ → ℝ := fun s ↦ iteratedDeriv (k + 1) θm s i
  have hy_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y :=
    contDiff_apply_pi (contDiff_infty_iteratedDeriv hcd (k + 1)) i
  have hy_deriv : ∀ s : ℝ,
      HasDerivAt y (m⁻¹ * (iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s - y s)) s := by
    intro s
    have hd : HasDerivAt y (deriv y s) s :=
      (hy_cd.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt
    have hdy : deriv y s = iteratedDeriv (k + 2) θm s i := by
      have hy_eq : y = fun τ ↦ iteratedDeriv (k + 1) (fun r ↦ θm r i) τ :=
        funext fun τ ↦ iteratedDeriv_apply_pi hcd (k + 1) τ i
      rw [hy_eq, ← iteratedDeriv_succ, ← iteratedDeriv_apply_pi hcd (k + 2) s i]
    rw [hdy, iteratedDeriv_inertial_succ_eq hθm k s i] at hd
    exact hd
  have hint_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (u / m) * y u)
        ((1 / m) * Real.exp (s / m) *
          iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s) s := by
    intro s _
    have hexp : HasDerivAt (fun u ↦ Real.exp (u / m)) (Real.exp (s / m) * m⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const m).exp
    convert hexp.mul (hy_deriv s) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hint_deriv
    (Continuous.intervalIntegrable (by
      have := (hF_cd.of_le le_top).continuous_iteratedDeriv k le_rfl; fun_prop) 0 t)
  simp only [zero_div, Real.exp_zero, one_mul] at hftc
  have hmul := congr_arg (fun z ↦ Real.exp (-t / m) * z) hftc
  have hcancel : Real.exp (-t / m) * Real.exp (t / m) = 1 := by
    rw [← Real.exp_add, show -t / m + t / m = 0 by ring, Real.exp_zero]
  have hlhs : Real.exp (-t / m) * (Real.exp (t / m) * y t - y 0) =
      y t - y 0 * Real.exp (-t / m) := by
    calc Real.exp (-t / m) * (Real.exp (t / m) * y t - y 0)
        = (Real.exp (-t / m) * Real.exp (t / m)) * y t - y 0 * Real.exp (-t / m) := by ring
      _ = y t - y 0 * Real.exp (-t / m) := by rw [hcancel, one_mul]
  have hrhs : Real.exp (-t / m) *
      ∫ s in (0 : ℝ)..t,
        (1 / m) * Real.exp (s / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s =
      (1 / m) * ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-t / m) * Real.exp (s / m) = Real.exp (-(t - s) / m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-t / m) *
          ((1 / m) * Real.exp (s / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s)
        = (1 / m) * ((Real.exp (-t / m) * Real.exp (s / m)) *
            iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s) := by ring
      _ = (1 / m) * (Real.exp (-(t - s) / m) *
            iteratedDeriv k (fun τ ↦ winfreeField ν κ (θm τ) i) s) := by rw [hexp]
  rw [hlhs, hrhs] at hmul
  linarith

public lemma iteratedDeriv_firstOrder_eq_duhamel {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (_hm : 0 < m)
    {θ₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ} (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    (k : ℕ) (i : Fin N) (t : ℝ) :
    iteratedDeriv (k + 1) θ0 t i =
      iteratedDeriv (k + 1) θ0 0 i * Real.exp (-t / m) +
        (1 / m) * (∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) * iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) +
        ∫ s in (0 : ℝ)..t,
          Real.exp (-(t - s) / m) *
            iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s := by
  have hcd : ContDiff ℝ ⊤ θ0 := isFirstOrderWinfreeSol_contDiff hθ0
  have hF_cd : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θ0 s) i) :=
    contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcd) i
  have hderiv_eq : deriv θ0 = fun s ↦ winfreeField ν κ (θ0 s) := funext fun s ↦ (hθ0.2 s).deriv
  have hrel : ∀ s : ℝ,
      iteratedDeriv (k + 1) θ0 s i = iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i) s := by
    intro s
    rw [iteratedDeriv_succ', hderiv_eq,
      iteratedDeriv_apply_pi (contDiff_winfreeField_comp ν κ hcd) k s i]
  let h₀ : ℝ → ℝ := iteratedDeriv k (fun τ ↦ winfreeField ν κ (θ0 τ) i)
  have hh₀_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h₀ := contDiff_infty_iteratedDeriv hF_cd k
  have hh₀_deriv : ∀ s : ℝ,
      HasDerivAt h₀ (iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) s := by
    intro s
    have hd : HasDerivAt h₀ (deriv h₀ s) s :=
      (hh₀_cd.differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt.hasDerivAt
    dsimp [h₀] at hd ⊢
    rwa [← iteratedDeriv_succ] at hd
  have hibp : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ Real.exp (-(t - u) / m) * h₀ u)
        ((1 / m) * Real.exp (-(t - s) / m) * h₀ s +
          Real.exp (-(t - s) / m) *
            iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θ0 τ) i) s) s := by
    intro s _
    have hexp : HasDerivAt (fun u ↦ Real.exp (-(t - u) / m))
        (Real.exp (-(t - s) / m) * m⁻¹) s := by
      have heq : (fun u ↦ -(t - u)) = fun u ↦ u - t := funext fun u ↦ by ring
      have hd : HasDerivAt (fun u ↦ -(t - u)) 1 s := by
        rw [heq]; simpa using (hasDerivAt_id s).sub_const t
      simpa [div_eq_mul_inv] using (hd.div_const m).exp
    convert hexp.mul (hh₀_deriv s) using 1; ring
  have hc0 : Continuous h₀ := (hF_cd.of_le le_top).continuous_iteratedDeriv k le_rfl
  have hc1 : Continuous (iteratedDeriv (k + 1) fun τ ↦ winfreeField ν κ (θ0 τ) i) :=
    (hF_cd.of_le le_top).continuous_iteratedDeriv (k + 1) le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have ht0 : -(t - t) / m = 0 := by ring
  have h00 : -(t - 0) / m = -t / m := by ring
  simp_rw [mul_assoc (1 / m)] at hftc
  rw [ht0, h00, Real.exp_zero, one_mul,
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul] at hftc
  have hrel_t := hrel t
  have hrel_0 := hrel 0
  dsimp only [h₀] at hftc
  rw [mul_comm (Real.exp (-t / m)), ← hrel_t, ← hrel_0] at hftc
  exact eq_add_of_sub_eq' (by
    have hsub := hftc
    linarith)

end DuhamelAndIntegrals

end Papers.arxiv_2605_01695
