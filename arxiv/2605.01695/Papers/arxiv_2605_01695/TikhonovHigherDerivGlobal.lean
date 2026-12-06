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

public import Papers.arxiv_2605_01695.TikhonovHigherDerivBase

import Papers.arxiv_2605_01695.Duhamel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Quantitative Tikhonov Convergence: Global Inertial Bounds (Section 3)

Global-in-time polynomial bounds for higher derivatives $\Theta^{(n)}(m, t)$ of the inertial
Winfree system (`TwoTermPoly`, `exists_inertial_global_higher_deriv_poly`) supporting
Proposition 3.5(3) (Eq. (23)).

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 3):
  - Supporting infrastructure for Proposition 3.5(3) (Eq. (23)).

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_01695

/-! ### 5. Global-in-Time Inertial Higher-Derivative Bounds -/

section InertialGlobalBounds

/-- Two-term polynomial container bounding global inertial trajectory derivatives of order `d`. -/
public structure TwoTermPoly (d : ℕ) where
  /-- Non-negative 3-variable polynomial with zero constant term for the initial-layer part. -/
  a : MvPolynomial (Fin 3) ℝ
  /-- Non-negative 2-variable polynomial of total degree at most `d` for the asymptotic part. -/
  b : MvPolynomial (Fin 2) ℝ
  ha : IsNonnegPoly a
  ha0 : a.coeff 0 = 0
  hb : IsNonnegPoly b
  hdb : HasDegBound d b

private lemma TwoTermPoly.ext {d : ℕ} {X Y : TwoTermPoly d} (ha : X.a = Y.a) (hb : X.b = Y.b) :
    X = Y := by
  cases X; cases Y; simp only [TwoTermPoly.mk.injEq]; exact ⟨ha, hb⟩

private lemma coeff_zero_add_mv {k : ℕ} (p q : MvPolynomial (Fin k) ℝ) :
    (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := rfl

private lemma coeff_zero_mul_mv {k : ℕ} (p q : MvPolynomial (Fin k) ℝ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq,
    MvPolynomial.constantCoeff_eq]

private lemma coeff_zero_liftPoly {d : ℕ} (hd : 1 ≤ d) {Q : MvPolynomial (Fin 2) ℝ}
    (hdeg : HasDegBound d Q) : (liftPoly d Q).coeff 0 = 0 := by
  rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  have h0 : (0 : Fin 3 → ℝ) = ![0 * 1, 0 * 0, 0 * 0] := by
    ext i; fin_cases i <;> simp
  rw [h0, eval_liftPoly zero_lt_one d hdeg]
  simp [zero_pow (by omega : d ≠ 0)]

private lemma iteratedDeriv_iteratedDeriv_g (r m : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) :
    iteratedDeriv r (iteratedDeriv m f) = iteratedDeriv (r + m) f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.succ_add]

private lemma contDiff_infty_iteratedDeriv_g {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ⊤ f) (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv m f) := by
  refine contDiff_of_differentiable_iteratedDeriv (𝕜 := ℝ) (F := F) (n := (⊤ : ℕ∞)) fun r _ ↦ ?_
  rw [iteratedDeriv_iteratedDeriv_g]
  exact (hf.of_le le_top).differentiable_iteratedDeriv (r + m) (WithTop.coe_lt_top _)

/-- Evaluates a `TwoTermPoly d` bound at parameters `m, κ, t`, 3-vector `v`, and 2-vector `u`. -/
@[expose] public noncomputable def TwoTermPoly.evalAt {d : ℕ} (T : TwoTermPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  m ^ (-(d : ℤ)) * MvPolynomial.eval v T.a * (1 + t / m) ^ (d - 1) * Real.exp (-t / m) +
    κ ^ d * MvPolynomial.eval u T.b

public lemma TwoTermPoly.evalAt_def {d : ℕ} (T : TwoTermPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    T.evalAt m κ t v u =
      m ^ (-(d : ℤ)) * MvPolynomial.eval v T.a * (1 + t / m) ^ (d - 1) * Real.exp (-t / m) +
        κ ^ d * MvPolynomial.eval u T.b := rfl

public lemma TwoTermPoly.evalAt_nonneg {d : ℕ} (T : TwoTermPoly d) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 ≤ κ) (ht : 0 ≤ t) {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i)
    {u : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ T.evalAt m κ t v u := by
  dsimp [TwoTermPoly.evalAt]
  have h1t : 0 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (zpow_nonneg hm.le _) (eval_nonneg_of_isNonnegPoly T.ha hv))
        (pow_nonneg h1t _))
      (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg hκ _) (eval_nonneg_of_isNonnegPoly T.hb hu))

/-- Zero element of `TwoTermPoly d`. -/
@[expose] public noncomputable def TwoTermPoly.zero (d : ℕ) : TwoTermPoly d where
  a := 0
  b := 0
  ha := isNonnegPoly_zero
  ha0 := by simp
  hb := isNonnegPoly_zero
  hdb := hasDegBound_zero d

/-- Sum of two `TwoTermPoly d` bounds. -/
@[expose] public noncomputable def TwoTermPoly.add {d : ℕ} (X Y : TwoTermPoly d) :
    TwoTermPoly d where
  a := X.a + Y.a
  b := X.b + Y.b
  ha := isNonnegPoly_add X.ha Y.ha
  ha0 := by rw [coeff_zero_add_mv, X.ha0, Y.ha0, add_zero]
  hb := isNonnegPoly_add X.hb Y.hb
  hdb := hasDegBound_add X.hdb Y.hdb

public noncomputable instance {d : ℕ} : Zero (TwoTermPoly d) := ⟨TwoTermPoly.zero d⟩

public noncomputable instance {d : ℕ} : Add (TwoTermPoly d) := ⟨TwoTermPoly.add⟩

public noncomputable instance {d : ℕ} : AddCommMonoid (TwoTermPoly d) where
  add_assoc a b c := by
    cases a with | mk a₁ b₁ _ _ _ _ =>
    cases b with | mk a₂ b₂ _ _ _ _ =>
    cases c with | mk a₃ b₃ _ _ _ _ =>
    change TwoTermPoly.mk (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) _ _ _ _ =
      TwoTermPoly.mk (a₁ + (a₂ + a₃)) (b₁ + (b₂ + b₃)) _ _ _ _
    simp only [add_assoc]
  zero_add a := by
    cases a with | mk a₁ b₁ _ _ _ _ =>
    change TwoTermPoly.mk (0 + a₁) (0 + b₁) _ _ _ _ = TwoTermPoly.mk a₁ b₁ _ _ _ _
    simp only [zero_add]
  add_zero a := by
    cases a with | mk a₁ b₁ _ _ _ _ =>
    change TwoTermPoly.mk (a₁ + 0) (b₁ + 0) _ _ _ _ = TwoTermPoly.mk a₁ b₁ _ _ _ _
    simp only [add_zero]
  add_comm a b := by
    cases a with | mk a₁ b₁ _ _ _ _ =>
    cases b with | mk a₂ b₂ _ _ _ _ =>
    change TwoTermPoly.mk (a₁ + a₂) (b₁ + b₂) _ _ _ _ =
      TwoTermPoly.mk (a₂ + a₁) (b₂ + b₁) _ _ _ _
    simp only [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Natural-number scalar multiple of a `TwoTermPoly d`. -/
@[expose] public noncomputable def TwoTermPoly.smulNat {d : ℕ} (c : ℕ) (X : TwoTermPoly d) :
    TwoTermPoly d where
  a := MvPolynomial.C (c : ℝ) * X.a
  b := MvPolynomial.C (c : ℝ) * X.b
  ha := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) X.ha
  ha0 := by rw [MvPolynomial.coeff_C_mul, X.ha0, mul_zero]
  hb := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) X.hb
  hdb := by simpa using hasDegBound_mul (hasDegBound_C 0 (c : ℝ)) X.hdb

public lemma TwoTermPoly.evalAt_smulNat {d : ℕ} (c : ℕ) (X : TwoTermPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (X.smulNat c).evalAt m κ t v u = (c : ℝ) * X.evalAt m κ t v u := by
  simp only [TwoTermPoly.evalAt, TwoTermPoly.smulNat, map_mul, MvPolynomial.eval_C]; ring

/-- Re-indexes the degree bound of a `TwoTermPoly` along an equality `d₁ = d₂`. -/
@[expose] public noncomputable def TwoTermPoly.cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (X : TwoTermPoly d₁) :
    TwoTermPoly d₂ where
  a := X.a
  b := X.b
  ha := X.ha
  ha0 := X.ha0
  hb := X.hb
  hdb := h ▸ X.hdb

public lemma TwoTermPoly.evalAt_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (X : TwoTermPoly d₁) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (X.cast h).evalAt m κ t v u = X.evalAt m κ t v u := by
  subst h; rfl

public lemma TwoTermPoly.evalAt_sum {ι : Type*} (I : Finset ι) {d : ℕ}
    (F : ι → TwoTermPoly d) (m κ t : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (∑ i ∈ I, F i).evalAt m κ t v u = ∑ i ∈ I, (F i).evalAt m κ t v u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    change (TwoTermPoly.zero d).evalAt m κ t v u = 0
    simp [TwoTermPoly.evalAt, TwoTermPoly.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change (TwoTermPoly.add (F a) (∑ x ∈ s, F x)).evalAt m κ t v u = _
    simp only [TwoTermPoly.evalAt, TwoTermPoly.add, map_add]; ring

/-- Product of `TwoTermPoly d₁` and `TwoTermPoly d₂`, bounding the product of their evaluations. -/
@[expose] public noncomputable def TwoTermPoly.mul {d₁ d₂ : ℕ} (X : TwoTermPoly d₁)
    (Y : TwoTermPoly d₂) : TwoTermPoly (d₁ + d₂) where
  a := X.a * Y.a + X.a * liftPoly d₂ Y.b + liftPoly d₁ X.b * Y.a
  b := X.b * Y.b
  ha := isNonnegPoly_add
    (isNonnegPoly_add (isNonnegPoly_mul X.ha Y.ha)
      (isNonnegPoly_mul X.ha (isNonnegPoly_liftPoly d₂ Y.hb)))
    (isNonnegPoly_mul (isNonnegPoly_liftPoly d₁ X.hb) Y.ha)
  ha0 := by
    rw [coeff_zero_add_mv, coeff_zero_add_mv, coeff_zero_mul_mv, coeff_zero_mul_mv,
      coeff_zero_mul_mv, X.ha0, Y.ha0, zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  hb := isNonnegPoly_mul X.hb Y.hb
  hdb := hasDegBound_mul X.hdb Y.hdb

public lemma TwoTermPoly.evalAt_mul_le {d₁ d₂ : ℕ} (X : TwoTermPoly d₁) (Y : TwoTermPoly d₂)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t)
    {ω₀ : Fin N → ℝ} :
    X.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] *
      Y.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ≤
      (X.mul Y).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have hXa := eval_nonneg_of_isNonnegPoly X.ha hv
  have hYa := eval_nonneg_of_isNonnegPoly Y.ha hv
  have hXb := eval_nonneg_of_isNonnegPoly X.hb hu
  have hYb := eval_nonneg_of_isNonnegPoly Y.hb hu
  have h1t : 1 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  have hexp1 : Real.exp (-t / m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  have ht1 :
      (m ^ (-(d₁ : ℤ)) * MvPolynomial.eval v X.a * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m)) *
      (m ^ (-(d₂ : ℤ)) * MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m)) ≤
      m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * MvPolynomial.eval v (X.a * Y.a) *
        (1 + t / m) ^ (d₁ + d₂ - 1) * Real.exp (-t / m) := by
    rw [map_mul]
    have hm_exp : m ^ (-(d₁ : ℤ)) * m ^ (-(d₂ : ℤ)) = m ^ (-((d₁ + d₂ : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hm.ne']; congr 1; omega
    have hpow : (1 + t / m) ^ ((d₁ - 1) + (d₂ - 1)) ≤ (1 + t / m) ^ (d₁ + d₂ - 1) :=
      pow_le_pow_right₀ h1t (by omega)
    have hsq : Real.exp (-t / m) * Real.exp (-t / m) ≤ Real.exp (-t / m) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hexp1
    calc _ = (m ^ (-(d₁ : ℤ)) * m ^ (-(d₂ : ℤ))) *
              (MvPolynomial.eval v X.a * MvPolynomial.eval v Y.a) *
            (1 + t / m) ^ ((d₁ - 1) + (d₂ - 1)) * (Real.exp (-t / m) * Real.exp (-t / m)) := by
          rw [pow_add]; ring
      _ ≤ _ := by rw [hm_exp]; gcongr
  have ht2 :
      (m ^ (-(d₁ : ℤ)) * MvPolynomial.eval v X.a * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m)) *
      (κ ^ d₂ * MvPolynomial.eval u Y.b) ≤
      m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * MvPolynomial.eval v (X.a * liftPoly d₂ Y.b) *
        (1 + t / m) ^ (d₁ + d₂ - 1) * Real.exp (-t / m) := by
    rw [map_mul, eval_liftPoly hκ d₂ Y.hdb]
    have hpow : (1 + t / m) ^ (d₁ - 1) ≤ (1 + t / m) ^ (d₁ + d₂ - 1) :=
      pow_le_pow_right₀ h1t (by omega)
    have hmk : m ^ (-(d₁ : ℤ)) * κ ^ d₂ = m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * (m * κ) ^ d₂ := by
      rw [mul_pow, ← zpow_natCast m d₂, ← mul_assoc, ← zpow_add₀ hm.ne']; congr 2; omega
    calc _ = (m ^ (-(d₁ : ℤ)) * κ ^ d₂) * MvPolynomial.eval v X.a *
            MvPolynomial.eval u Y.b * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m) := by ring
      _ ≤ (m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * (m * κ) ^ d₂) * MvPolynomial.eval v X.a *
            MvPolynomial.eval u Y.b * (1 + t / m) ^ (d₁ + d₂ - 1) * Real.exp (-t / m) := by
          rw [hmk]; gcongr
      _ = _ := by ring
  have ht3 :
      (κ ^ d₁ * MvPolynomial.eval u X.b) *
      (m ^ (-(d₂ : ℤ)) * MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m)) ≤
      m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * MvPolynomial.eval v (liftPoly d₁ X.b * Y.a) *
        (1 + t / m) ^ (d₁ + d₂ - 1) * Real.exp (-t / m) := by
    rw [map_mul, eval_liftPoly hκ d₁ X.hdb]
    have hpow : (1 + t / m) ^ (d₂ - 1) ≤ (1 + t / m) ^ (d₁ + d₂ - 1) :=
      pow_le_pow_right₀ h1t (by omega)
    have hmk : κ ^ d₁ * m ^ (-(d₂ : ℤ)) = m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * (m * κ) ^ d₁ := by
      rw [mul_comm (κ ^ d₁), mul_pow, ← zpow_natCast m d₁, ← mul_assoc, ← zpow_add₀ hm.ne']
      congr 2; omega
    calc _ = (κ ^ d₁ * m ^ (-(d₂ : ℤ))) * MvPolynomial.eval u X.b *
            MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m) := by ring
      _ ≤ (m ^ (-((d₁ + d₂ : ℕ) : ℤ)) * (m * κ) ^ d₁) * MvPolynomial.eval u X.b *
            MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₁ + d₂ - 1) * Real.exp (-t / m) := by
          rw [hmk]; gcongr
      _ = _ := by ring
  have ht4 :
      (κ ^ d₁ * MvPolynomial.eval u X.b) * (κ ^ d₂ * MvPolynomial.eval u Y.b) =
      κ ^ (d₁ + d₂) * MvPolynomial.eval u (X.b * Y.b) := by rw [map_mul, pow_add]; ring
  dsimp [TwoTermPoly.evalAt, TwoTermPoly.mul]
  simp only [map_add]
  have hexpand :
      (m ^ (-(d₁ : ℤ)) * MvPolynomial.eval v X.a * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m) +
        κ ^ d₁ * MvPolynomial.eval u X.b) *
      (m ^ (-(d₂ : ℤ)) * MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m) +
        κ ^ d₂ * MvPolynomial.eval u Y.b) =
      (m ^ (-(d₁ : ℤ)) * MvPolynomial.eval v X.a * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m)) *
        (m ^ (-(d₂ : ℤ)) * MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m)) +
      (m ^ (-(d₁ : ℤ)) * MvPolynomial.eval v X.a * (1 + t / m) ^ (d₁ - 1) * Real.exp (-t / m)) *
        (κ ^ d₂ * MvPolynomial.eval u Y.b) +
      (κ ^ d₁ * MvPolynomial.eval u X.b) *
        (m ^ (-(d₂ : ℤ)) * MvPolynomial.eval v Y.a * (1 + t / m) ^ (d₂ - 1) * Real.exp (-t / m)) +
      (κ ^ d₁ * MvPolynomial.eval u X.b) * (κ ^ d₂ * MvPolynomial.eval u Y.b) := by ring
  rw [hexpand, ht4]
  dsimp [v, u] at ht1 ht2 ht3
  linarith

private noncomputable def trigTwoTerm (T : ∀ j, 1 ≤ j → TwoTermPoly j) :
    ∀ r : ℕ, TwoTermPoly r
  | 0 =>
    { a := 0
      b := MvPolynomial.C 1
      ha := isNonnegPoly_zero
      ha0 := by simp
      hb := isNonnegPoly_C zero_le_one
      hdb := hasDegBound_C 0 1 }
  | r + 1 =>
    Finset.sum (Finset.range (r + 1)) fun q ↦
      if hq : q ≤ r then
        (((trigTwoTerm T q).mul (T (r - q + 1) (by omega))).smulNat (r.choose q)).cast (by omega)
      else
        TwoTermPoly.zero (r + 1)

private lemma trigTwoTerm_zero_eq (T : ∀ j, 1 ≤ j → TwoTermPoly j) :
    trigTwoTerm T 0 =
      { a := 0, b := MvPolynomial.C 1, ha := isNonnegPoly_zero, ha0 := by simp,
        hb := isNonnegPoly_C zero_le_one, hdb := hasDegBound_C 0 1 } := by
  rw [trigTwoTerm]

private lemma trigTwoTerm_succ_eq (T : ∀ j, 1 ≤ j → TwoTermPoly j) (r : ℕ) :
    trigTwoTerm T (r + 1) =
      Finset.sum (Finset.range (r + 1)) fun q ↦
        if hq : q ≤ r then
          (((trigTwoTerm T q).mul (T (r - q + 1) (by omega))).smulNat (r.choose q)).cast (by omega)
        else
          TwoTermPoly.zero (r + 1) := by
  rw [trigTwoTerm]

private lemma abs_iteratedDeriv_sin_cos_twoTerm {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t) {ω₀ : Fin N → ℝ}
    (T : ∀ j, 1 ≤ j → TwoTermPoly j) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ (r : ℕ),
      (∀ j (hj1 : 1 ≤ j), j ≤ r →
        |iteratedDeriv j f t| ≤
          (T j hj1).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]) →
      |iteratedDeriv r (fun s ↦ Real.sin (f s)) t| ≤
        (trigTwoTerm T r).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ∧
      |iteratedDeriv r (fun s ↦ Real.cos (f s)) t| ≤
        (trigTwoTerm T r).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]
  | 0, _ => by
    rw [iteratedDeriv_zero, iteratedDeriv_zero, trigTwoTerm_zero_eq]
    simp only [TwoTermPoly.evalAt, map_zero, mul_zero, zero_mul, zero_add, pow_zero, map_one,
      one_mul]
    exact ⟨Real.abs_sin_le_one (f t), Real.abs_cos_le_one (f t)⟩
  | r + 1, hbound => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hih : ∀ q ≤ r,
        |iteratedDeriv q (fun s ↦ Real.sin (f s)) t| ≤ (trigTwoTerm T q).evalAt m κ t v u ∧
        |iteratedDeriv q (fun s ↦ Real.cos (f s)) t| ≤ (trigTwoTerm T q).evalAt m κ t v u :=
      fun q hq ↦
        abs_iteratedDeriv_sin_cos_twoTerm hκ hm ht T hf q fun j hj1 hj2 ↦
          hbound j hj1 (hj2.trans (Nat.le_succ_of_le hq))
    have hstep : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g →
        (∀ q ≤ r, |iteratedDeriv q g t| ≤ (trigTwoTerm T q).evalAt m κ t v u) →
        |iteratedDeriv r (g * deriv f) t| ≤ (trigTwoTerm T (r + 1)).evalAt m κ t v u := by
      intro g hg hgb
      have hderiv_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := by
        rw [← iteratedDeriv_one]
        exact contDiff_infty_iteratedDeriv_g hf 1
      have hmul := abs_iteratedDeriv_mul_le_sum (hg.of_le le_top) hderiv_cd r t
        (bf := fun j ↦ (T (j + 1) (by omega)).evalAt m κ t v u) hgb
        (fun j hj ↦ by rw [← iteratedDeriv_succ']; exact hbound (j + 1) (by omega) (by omega))
      refine hmul.trans ?_
      rw [trigTwoTerm_succ_eq, TwoTermPoly.evalAt_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq_le : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [dite_eq_left_of_eq_true (eq_true hq_le), TwoTermPoly.evalAt_cast,
        TwoTermPoly.evalAt_smulNat]
      have hp := TwoTermPoly.evalAt_mul_le (trigTwoTerm T q) (T (r - q + 1) (by omega))
        hκ hm ht (ν := ν) (ω₀ := ω₀)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [iteratedDeriv_succ', deriv_sin_comp hf]
      exact hstep _ (Real.contDiff_cos.comp hf) fun q hq ↦ (hih q hq).2
    · rw [iteratedDeriv_succ', deriv_cos_comp hf, iteratedDeriv_neg, abs_neg]
      exact hstep _ (Real.contDiff_sin.comp hf) fun q hq ↦ (hih q hq).1

private noncomputable def inertialFieldRaw (T : ∀ j, 1 ≤ j → TwoTermPoly j) (k : ℕ) :
    TwoTermPoly k :=
  Finset.sum (Finset.range (k + 1)) fun r ↦
    if hr : r ≤ k then
      (((trigTwoTerm T r).mul (trigTwoTerm T (k - r))).smulNat (2 * k.choose r)).cast (by omega)
    else
      TwoTermPoly.zero k

private lemma abs_iteratedDeriv_winfreeField_twoTerm {N : ℕ} (hN : 0 < N)
    {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t) {ω₀ : Fin N → ℝ}
    (T : ∀ j, 1 ≤ j → TwoTermPoly j) {θ : ℝ → Fin N → ℝ} (hθ : ContDiff ℝ ⊤ θ)
    (k : ℕ) (hk : 1 ≤ k)
    (hbound : ∀ j (hj1 : 1 ≤ j), j ≤ k → ∀ i : Fin N,
      |iteratedDeriv j (fun s ↦ θ s i) t| ≤
        (T j hj1).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    (i : Fin N) :
    |iteratedDeriv k (fun s ↦ winfreeField ν κ (θ s) i) t| ≤
      m ^ (-((k + 1 : ℕ) : ℤ)) *
        MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
          (MvPolynomial.X 0 * (inertialFieldRaw T k).a) *
        (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
      κ ^ (k + 1) *
        MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (inertialFieldRaw T k).b := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv : ∀ r, 0 ≤ v r := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu : ∀ r, 0 ≤ u r := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S : ℝ → ℝ := fun s ↦ ∑ j : Fin N, (1 + Real.cos (θ s j))
  have hS_cd : ContDiff ℝ ⊤ S :=
    ContDiff.sum fun j _ ↦ contDiff_const.add (Real.contDiff_cos.comp (contDiff_apply_pi hθ j))
  have hsin_cd : ContDiff ℝ ⊤ (fun s ↦ Real.sin (θ s i)) :=
    Real.contDiff_sin.comp (contDiff_apply_pi hθ i)
  have hF_eq : (fun s ↦ winfreeField ν κ (θ s) i) =
      fun s ↦ ν i - (κ / (N : ℝ)) * (S s * Real.sin (θ s i)) := by
    ext s; simp only [winfreeField_apply, orderParam_def, S]; ring
  rw [hF_eq, iteratedDeriv_const_sub hk, iteratedDeriv_neg, abs_neg,
    iteratedDeriv_const_mul (κ / (N : ℝ)) ((hS_cd.mul hsin_cd).contDiffAt.of_le le_top),
    abs_mul, abs_of_pos (by positivity : 0 < κ / (N : ℝ))]
  have hS_bound : ∀ r ≤ k,
      |iteratedDeriv r S t| ≤ 2 * (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [iteratedDeriv_zero, trigTwoTerm_zero_eq]
      simp only [TwoTermPoly.evalAt, map_zero, mul_zero, zero_mul, zero_add, Nat.cast_zero,
        neg_zero, zpow_zero, pow_zero, map_one, one_mul, S]
      calc |∑ j : Fin N, (1 + Real.cos (θ t j))|
          ≤ ∑ j : Fin N, |1 + Real.cos (θ t j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos (θ t j)])]
            linarith [Real.cos_le_one (θ t j)]
        _ = 2 * (N : ℝ) := by simp [mul_comm]
        _ = 2 * (N : ℝ) * 1 := (mul_one _).symm
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hsum_eq : iteratedDeriv r S t =
          ∑ j : Fin N, iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t := by
        change iteratedDeriv r
          (fun s ↦ ∑ j : Fin N, (1 + (Real.cos ∘ fun τ ↦ θ τ j) s)) t = _
        rw [iteratedDeriv_fun_sum fun j _ ↦
          (contDiff_const.add
            (Real.contDiff_cos.comp (contDiff_apply_pi hθ j))).contDiffAt.of_le le_top]
        refine Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_add hr_pos 1
      rw [hsum_eq]
      calc |∑ j : Fin N, iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t|
          ≤ ∑ j : Fin N, |iteratedDeriv r (fun s ↦ Real.cos (θ s j)) t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (trigTwoTerm T r).evalAt m κ t v u :=
            Finset.sum_le_sum fun j _ ↦
              (abs_iteratedDeriv_sin_cos_twoTerm hκ hm ht T (contDiff_apply_pi hθ j) r
                fun q hq1 hq2 ↦ hbound q hq1 (hq2.trans hr) j).2
        _ = (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u := by simp
        _ ≤ 2 * (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u := by
            have hnn : 0 ≤ (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u :=
              mul_nonneg (Nat.cast_nonneg _) ((trigTwoTerm T r).evalAt_nonneg hm hκ.le ht hv hu)
            linarith
  have hhmul := abs_iteratedDeriv_mul_le_sum (hS_cd.of_le le_top) (hsin_cd.of_le le_top) k t
    (bf := fun q ↦ (trigTwoTerm T q).evalAt m κ t v u) hS_bound
    (fun q hq ↦ (abs_iteratedDeriv_sin_cos_twoTerm hκ hm ht T (contDiff_apply_pi hθ i) q
      fun j hj1 hj2 ↦ hbound j hj1 (hj2.trans hq) i).1)
  have hprod_le : (κ / (N : ℝ)) *
      |iteratedDeriv k (S * fun s ↦ Real.sin (θ s i)) t| ≤
      κ * (inertialFieldRaw T k).evalAt m κ t v u := by
    calc (κ / (N : ℝ)) * |iteratedDeriv k (S * fun s ↦ Real.sin (θ s i)) t|
        ≤ (κ / (N : ℝ)) *
            ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * (2 * (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u) *
                (trigTwoTerm T (k - r)).evalAt m κ t v u :=
          mul_le_mul_of_nonneg_left hhmul (by positivity)
      _ ≤ κ * (inertialFieldRaw T k).evalAt m κ t v u := by
          rw [inertialFieldRaw, TwoTermPoly.evalAt_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [dite_eq_left_of_eq_true (eq_true hr_le), TwoTermPoly.evalAt_cast,
            TwoTermPoly.evalAt_smulNat, Nat.cast_mul, Nat.cast_ofNat]
          have hp := TwoTermPoly.evalAt_mul_le (trigTwoTerm T r) (trigTwoTerm T (k - r))
            hκ hm ht (ν := ν) (ω₀ := ω₀)
          have hstep1 : (κ / (N : ℝ)) *
              ((k.choose r : ℝ) * (2 * (N : ℝ) * (trigTwoTerm T r).evalAt m κ t v u) *
                (trigTwoTerm T (k - r)).evalAt m κ t v u) =
              κ * ((2 * (k.choose r : ℝ)) *
                ((trigTwoTerm T r).evalAt m κ t v u *
                  (trigTwoTerm T (k - r)).evalAt m κ t v u)) := by
            have : (N : ℝ) ≠ 0 := hN_pos.ne'
            field_simp [this]
          rw [hstep1]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp (by positivity)) hκ.le
  refine hprod_le.trans_eq ?_
  dsimp [TwoTermPoly.evalAt, v, u]
  rw [map_mul, MvPolynomial.eval_X]
  change κ * (m ^ (-(k : ℤ)) * MvPolynomial.eval v (inertialFieldRaw T k).a *
        (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
        κ ^ k * MvPolynomial.eval u (inertialFieldRaw T k).b) =
      m ^ (-((k + 1 : ℕ) : ℤ)) * (m * κ * MvPolynomial.eval v (inertialFieldRaw T k).a) *
        (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
      κ ^ (k + 1) * MvPolynomial.eval u (inertialFieldRaw T k).b
  have hmk : κ * m ^ (-(k : ℤ)) = m ^ (-((k + 1 : ℕ) : ℤ)) * m * κ := by
    have h1 : m ^ (-(k : ℤ)) = m ^ (-((k + 1 : ℕ) : ℤ)) * m := by
      calc m ^ (-(k : ℤ)) = m ^ (-((k + 1 : ℕ) : ℤ) + (1 : ℤ)) := by congr 1; omega
        _ = m ^ (-((k + 1 : ℕ) : ℤ)) * m ^ (1 : ℤ) := zpow_add₀ hm.ne' _ _
        _ = m ^ (-((k + 1 : ℕ) : ℤ)) * m := by rw [zpow_one]
    calc κ * m ^ (-(k : ℤ)) = m ^ (-(k : ℤ)) * κ := mul_comm _ _
      _ = (m ^ (-((k + 1 : ℕ) : ℤ)) * m) * κ := by rw [h1]
  calc κ * (m ^ (-(k : ℤ)) * MvPolynomial.eval v (inertialFieldRaw T k).a *
        (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
        κ ^ k * MvPolynomial.eval u (inertialFieldRaw T k).b)
      = (κ * m ^ (-(k : ℤ))) * MvPolynomial.eval v (inertialFieldRaw T k).a *
          (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
          (κ * κ ^ k) * MvPolynomial.eval u (inertialFieldRaw T k).b := by ring
    _ = m ^ (-((k + 1 : ℕ) : ℤ)) * (m * κ * MvPolynomial.eval v (inertialFieldRaw T k).a) *
          (1 + t / m) ^ (k - 1) * Real.exp (-t / m) +
          κ ^ (k + 1) * MvPolynomial.eval u (inertialFieldRaw T k).b := by
        rw [hmk, ← pow_succ']; ring

private structure InitPoly where
  p : MvPolynomial (Fin 3) ℝ
  hp : IsNonnegPoly p
  hp0 : p.coeff 0 = 0

private noncomputable def inertialInitStep (n : ℕ) (ih : ∀ m < n, InitPoly) : InitPoly :=
  match n with
  | 0 => { p := 0, hp := isNonnegPoly_zero, hp0 := by simp }
  | 1 => { p := MvPolynomial.X 2, hp := isNonnegPoly_X 2, hp0 := by simp }
  | 2 =>
    { p := MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 2
      hp := isNonnegPoly_add
        (isNonnegPoly_add (isNonnegPoly_X 1)
          (isNonnegPoly_mul (isNonnegPoly_C (by norm_num)) (isNonnegPoly_X 0)))
        (isNonnegPoly_X 2)
      hp0 := by
        rw [coeff_zero_add_mv, coeff_zero_add_mv, MvPolynomial.coeff_C_mul]
        simp }
  | r + 3 =>
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ r + 2 then
        { a := (ih j (by omega)).p
          b := 0
          ha := (ih j (by omega)).hp
          ha0 := (ih j (by omega)).hp0
          hb := isNonnegPoly_zero
          hdb := hasDegBound_zero j }
      else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (r + 1)
    { p := (ih (r + 2) (by omega)).p + MvPolynomial.X 0 * raw.a + liftPoly (r + 2) raw.b
      hp := isNonnegPoly_add
        (isNonnegPoly_add (ih (r + 2) (by omega)).hp
          (isNonnegPoly_mul (isNonnegPoly_X 0) raw.ha))
        (isNonnegPoly_liftPoly (r + 2) raw.hb)
      hp0 := by
        rw [coeff_zero_add_mv, coeff_zero_add_mv, coeff_zero_mul_mv, (ih (r + 2) (by omega)).hp0,
          coeff_zero_liftPoly (d := r + 2) (by omega)
            (hasDegBound_mono (Nat.le_succ (r + 1)) raw.hdb)]
        simp }

private noncomputable def inertialInitRaw : ℕ → InitPoly :=
  WellFounded.fix wellFounded_lt inertialInitStep

private lemma inertialInitRaw_one_p : (inertialInitRaw 1).p = MvPolynomial.X 2 := by
  rw [inertialInitRaw, WellFounded.fix_eq]; rfl

private lemma inertialInitRaw_two_p :
    (inertialInitRaw 2).p =
      MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 2 := by
  rw [inertialInitRaw, WellFounded.fix_eq]; rfl

private lemma inertialInitRaw_succ_succ_succ_p (r : ℕ) :
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ r + 2 then
        { a := (inertialInitRaw j).p
          b := 0
          ha := (inertialInitRaw j).hp
          ha0 := (inertialInitRaw j).hp0
          hb := isNonnegPoly_zero
          hdb := hasDegBound_zero j }
      else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (r + 1)
    (inertialInitRaw (r + 3)).p =
      (inertialInitRaw (r + 2)).p + MvPolynomial.X 0 * raw.a + liftPoly (r + 2) raw.b := by
  rw [inertialInitRaw, WellFounded.fix_eq]; rfl

private lemma norm_iteratedDeriv_inertial_zero_le {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) :
    ∀ (n : ℕ), 1 ≤ n →
      ‖iteratedDeriv n θm 0‖ ≤
        m ^ (-(n : ℤ)) *
          MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] (inertialInitRaw n).p
  | 0, hn => by omega
  | 1, _ => by
    rw [iteratedDeriv_one, hθm.2.1, inertialInitRaw_one_p]
    simp only [MvPolynomial.eval_X, Nat.cast_one, zpow_neg_one, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one]
    have heq : m⁻¹ * (m * ‖ω₀‖) = ‖ω₀‖ := by field_simp [hm.ne']
    linarith
  | 2, _ => by
    rw [iteratedDeriv_two_inertial hθm]
    dsimp only
    rw [hθm.1, hθm.2.1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm),
      inertialInitRaw_two_p]
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have hsub : ‖winfreeField ν κ θ₀ - ω₀‖ ≤ ‖ν‖ + 2 * κ + ‖ω₀‖ := by
      have hwf := norm_winfreeField_le ν hκ.le θ₀
      rw [fieldBound_def] at hwf
      exact (norm_sub_le _ _).trans (by linarith)
    have hpow : m ^ (-((2 : ℕ) : ℤ)) = m⁻¹ * m⁻¹ := by
      rw [show (-((2 : ℕ) : ℤ)) = (-1 : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hm.ne', zpow_neg_one]
    rw [hpow]
    have heq : m⁻¹ * m⁻¹ * (m * ‖ν‖ + 2 * (m * κ) + m * ‖ω₀‖) =
        m⁻¹ * (‖ν‖ + 2 * κ + ‖ω₀‖) := by field_simp [hm.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm.le)
  | r + 3, _ => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hv : ∀ i, 0 ≤ v i := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
    have hcd : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
    have hnn : 0 ≤ m ^ (-((r + 3 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 3)).p :=
      mul_nonneg (zpow_nonneg hm.le _)
        (eval_nonneg_of_isNonnegPoly (inertialInitRaw (r + 3)).hp hv)
    rw [pi_norm_le_iff_of_nonneg hnn]
    intro i
    rw [Real.norm_eq_abs, iteratedDeriv_inertial_succ_eq hθm (r + 1) 0 i, abs_mul,
      abs_of_pos (inv_pos.mpr hm)]
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ r + 2 then
        { a := (inertialInitRaw j).p
          b := 0
          ha := (inertialInitRaw j).hp
          ha0 := (inertialInitRaw j).hp0
          hb := isNonnegPoly_zero
          hdb := hasDegBound_zero j }
      else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (r + 1)
    have hF_bound := abs_iteratedDeriv_winfreeField_twoTerm hN hκ hm le_rfl T_prev hcd (r + 1)
      (by omega) (fun j hj1 hj2 q ↦ by
        have hj_le : j ≤ r + 2 := by omega
        have hj_lt : j < r + 3 := Nat.lt_succ_of_le hj_le
        rw [← iteratedDeriv_apply_pi hcd j 0 q]
        have hih := (norm_le_pi_norm (iteratedDeriv j θm 0) q).trans
          (norm_iteratedDeriv_inertial_zero_le hN hκ hm hθm j hj1)
        dsimp [T_prev]; split_ifs
        simpa [TwoTermPoly.evalAt] using hih) i
    simp only [neg_zero, zero_div, add_zero, one_pow, mul_one, Real.exp_zero] at hF_bound
    have hF_bound' : |iteratedDeriv (r + 1) (fun s ↦ winfreeField ν κ (θm s) i) 0| ≤
        m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (MvPolynomial.X 0 * raw.a) +
          κ ^ (r + 2) * MvPolynomial.eval u raw.b := hF_bound
    have hlift_b : κ ^ (r + 2) * MvPolynomial.eval u raw.b =
        m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (liftPoly (r + 2) raw.b) := by
      dsimp [v, u]
      rw [eval_liftPoly hκ (r + 2) (hasDegBound_mono (Nat.le_succ (r + 1)) raw.hdb), mul_pow,
        ← zpow_natCast m (r + 2), ← mul_assoc, ← mul_assoc, ← zpow_add₀ hm.ne']
      simp
    have hprev_bound : |iteratedDeriv (r + 2) θm 0 i| ≤
        m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 2)).p :=
      (norm_le_pi_norm (iteratedDeriv (r + 2) θm 0) i).trans
        (norm_iteratedDeriv_inertial_zero_le hN hκ hm hθm (r + 2) (by omega))
    have htri : |iteratedDeriv (r + 1) (fun s ↦ winfreeField ν κ (θm s) i) 0 -
        iteratedDeriv (r + 2) θm 0 i| ≤
        m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 3)).p := by
      calc |iteratedDeriv (r + 1) (fun s ↦ winfreeField ν κ (θm s) i) 0 -
              iteratedDeriv (r + 2) θm 0 i|
          ≤ |iteratedDeriv (r + 1) (fun s ↦ winfreeField ν κ (θm s) i) 0| +
              |iteratedDeriv (r + 2) θm 0 i| := abs_sub _ _
        _ ≤ (m ^ (-((r + 2 : ℕ) : ℤ)) *
              MvPolynomial.eval v (MvPolynomial.X 0 * raw.a) +
              κ ^ (r + 2) * MvPolynomial.eval u raw.b) +
            m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 2)).p :=
            add_le_add hF_bound' hprev_bound
        _ = m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 3)).p := by
            rw [hlift_b, inertialInitRaw_succ_succ_succ_p]
            dsimp [T_prev, raw]; rw [map_add, map_add]; ring
    have hm_exp : m⁻¹ * m ^ (-((r + 2 : ℕ) : ℤ)) = m ^ (-((r + 3 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hm.ne']; congr 1; omega
    calc m⁻¹ * |iteratedDeriv (r + 1) (fun s ↦ winfreeField ν κ (θm s) i) 0 -
          iteratedDeriv (r + 2) θm 0 i|
        ≤ m⁻¹ * (m ^ (-((r + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 3)).p) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hm.le)
      _ = m ^ (-((r + 3 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (r + 3)).p := by
          rw [← mul_assoc, hm_exp]

private noncomputable def inertialGlobalStep (n : ℕ)
    (ih : ∀ m < n, TwoTermPoly m) : TwoTermPoly n :=
  match n with
  | 0 => TwoTermPoly.zero 0
  | 1 =>
    { a := (inertialInitRaw 1).p
      b := MvPolynomial.X 1 + MvPolynomial.C 2
      ha := (inertialInitRaw 1).hp
      ha0 := (inertialInitRaw 1).hp0
      hb := isNonnegPoly_add (isNonnegPoly_X 1) (isNonnegPoly_C (by norm_num))
      hdb := by simpa using hasDegBound_add (hasDegBound_X 1) (hasDegBound_C 1 2) }
  | k + 2 =>
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ k + 1 then ih j (by omega) else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (k + 1)
    { a := (inertialInitRaw (k + 2)).p + MvPolynomial.X 0 * raw.a
      b := raw.b
      ha := isNonnegPoly_add (inertialInitRaw (k + 2)).hp
        (isNonnegPoly_mul (isNonnegPoly_X 0) raw.ha)
      ha0 := by
        rw [coeff_zero_add_mv, coeff_zero_mul_mv, (inertialInitRaw (k + 2)).hp0]
        simp
      hb := raw.hb
      hdb := hasDegBound_mono (Nat.le_succ (k + 1)) raw.hdb }

private noncomputable def inertialGlobalRaw : ∀ n : ℕ, TwoTermPoly n :=
  WellFounded.fix wellFounded_lt inertialGlobalStep

private lemma inertialGlobalRaw_one_eq :
    inertialGlobalRaw 1 =
      { a := (inertialInitRaw 1).p
        b := MvPolynomial.X 1 + MvPolynomial.C 2
        ha := (inertialInitRaw 1).hp
        ha0 := (inertialInitRaw 1).hp0
        hb := isNonnegPoly_add (isNonnegPoly_X 1) (isNonnegPoly_C (by norm_num))
        hdb := by simpa using hasDegBound_add (hasDegBound_X 1) (hasDegBound_C 1 2) } := by
  rw [inertialGlobalRaw, WellFounded.fix_eq]; rfl

private lemma inertialGlobalRaw_succ_succ_eq (k : ℕ) :
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ k + 1 then inertialGlobalRaw j else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (k + 1)
    inertialGlobalRaw (k + 2) =
      { a := (inertialInitRaw (k + 2)).p + MvPolynomial.X 0 * raw.a
        b := raw.b
        ha := isNonnegPoly_add (inertialInitRaw (k + 2)).hp
          (isNonnegPoly_mul (isNonnegPoly_X 0) raw.ha)
        ha0 := by
          rw [coeff_zero_add_mv, coeff_zero_mul_mv, (inertialInitRaw (k + 2)).hp0]
          simp
        hb := raw.hb
        hdb := hasDegBound_mono (Nat.le_succ (k + 1)) raw.hdb } := by
  rw [inertialGlobalRaw, WellFounded.fix_eq]; rfl

private lemma norm_iteratedDeriv_inertial_global_le {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) {t : ℝ} (ht : 0 ≤ t) :
    ∀ (n : ℕ), 1 ≤ n →
      ‖iteratedDeriv n θm t‖ ≤
        (inertialGlobalRaw n).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]
  | 0, hn => by omega
  | 1, _ => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hv : ∀ i, 0 ≤ v i := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
    have hu : ∀ i, 0 ≤ u i := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
    have hcd : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
    rw [pi_norm_le_iff_of_nonneg ((inertialGlobalRaw 1).evalAt_nonneg hm hκ.le ht hv hu)]
    intro i
    rw [Real.norm_eq_abs, iteratedDeriv_one, inertial_vel_eq_duhamel hm hθm i t]
    have h1 : |ω₀ i * Real.exp (-t / m)| ≤
        m ^ (-(1 : ℤ)) * MvPolynomial.eval v (inertialInitRaw 1).p *
          (1 + t / m) ^ (1 - 1) * Real.exp (-t / m) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), inertialInitRaw_one_p]
      have hω : |ω₀ i| ≤ ‖ω₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm ω₀ i
      dsimp only [v]
      simp only [MvPolynomial.eval_X, zpow_neg_one, Nat.sub_self, pow_zero, mul_one,
        Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      have heq : m⁻¹ * (m * ‖ω₀‖) = ‖ω₀‖ := by field_simp [hm.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_right hω (Real.exp_pos _).le
    have h2 : |(1 / m) * ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i| ≤
        κ ^ 1 * MvPolynomial.eval u (MvPolynomial.X 1 + MvPolynomial.C 2) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      have hint : |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i| ≤
          (‖ν‖ + 2 * κ) * (m * (1 - Real.exp (-t / m))) := by
        have hcont : Continuous fun s ↦ Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i :=
          (by fun_prop : Continuous fun s ↦ Real.exp (-(t - s) / m)).mul
            (contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcd) i).continuous
        calc |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i|
            ≤ ∫ s in (0 : ℝ)..t, |Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * (‖ν‖ + 2 * κ) := by
              refine intervalIntegral.integral_mono_on ht
                (hcont.abs.intervalIntegrable 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s _ ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_left
                ((norm_le_pi_norm _ i).trans (norm_winfreeField_le ν hκ.le (θm s)))
                (Real.exp_pos _).le
          _ = (‖ν‖ + 2 * κ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
          _ = (‖ν‖ + 2 * κ) * (m * (1 - Real.exp (-t / m))) := by rw [integral_exp_sub_div_hd hm]
      have h1m_le1 : 1 - Real.exp (-t / m) ≤ 1 := by linarith [(Real.exp_pos (-t / m)).le]
      dsimp only [u]
      simp only [pow_one, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have hνκ : κ * (‖ν‖ / κ + 2) = ‖ν‖ + 2 * κ := by field_simp [hκ.ne']
      rw [hνκ]
      calc (1 / m) * |∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m) * winfreeField ν κ (θm s) i|
          ≤ (1 / m) * ((‖ν‖ + 2 * κ) * (m * (1 - Real.exp (-t / m)))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = (‖ν‖ + 2 * κ) * (1 - Real.exp (-t / m)) := by field_simp [hm.ne']
        _ ≤ (‖ν‖ + 2 * κ) * 1 :=
            mul_le_mul_of_nonneg_left h1m_le1 (by have := norm_nonneg ν; positivity)
        _ = ‖ν‖ + 2 * κ := mul_one _
    rw [inertialGlobalRaw_one_eq]
    dsimp [TwoTermPoly.evalAt]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | k + 2, _ => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hv : ∀ i, 0 ≤ v i := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
    have hu : ∀ i, 0 ≤ u i := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
    have hcd : ContDiff ℝ ⊤ θm := isInertialWinfreeSol_contDiff hθm
    rw [pi_norm_le_iff_of_nonneg
      ((inertialGlobalRaw (k + 2)).evalAt_nonneg hm hκ.le ht hv hu)]
    intro i
    have hF_cd : ContDiff ℝ ⊤ (fun s ↦ winfreeField ν κ (θm s) i) :=
      contDiff_apply_pi (contDiff_winfreeField_comp ν κ hcd) i
    rw [Real.norm_eq_abs, iteratedDeriv_inertial_eq_duhamel hm hθm (k + 1) i t]
    have hinit : |iteratedDeriv (k + 2) θm 0 i * Real.exp (-t / m)| ≤
        m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p *
          (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h0 := (norm_le_pi_norm (iteratedDeriv (k + 2) θm 0) i).trans
        (norm_iteratedDeriv_inertial_zero_le hN hκ hm hθm (k + 2) (by omega))
      have h1t : 1 ≤ (1 + t / m) ^ (k + 2 - 1) :=
        one_le_pow₀ (by have := div_nonneg ht hm.le; linarith)
      have hnn : 0 ≤ m ^ (-((k + 2 : ℕ) : ℤ)) *
          MvPolynomial.eval v (inertialInitRaw (k + 2)).p :=
        mul_nonneg (zpow_nonneg hm.le _)
          (eval_nonneg_of_isNonnegPoly (inertialInitRaw (k + 2)).hp hv)
      have h0' : |iteratedDeriv (k + 2) θm 0 i| ≤
          m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p *
            (1 + t / m) ^ (k + 2 - 1) := by
        calc |iteratedDeriv (k + 2) θm 0 i|
            ≤ m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p := h0
          _ = (m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p) * 1 :=
              (mul_one _).symm
          _ ≤ (m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p) *
                (1 + t / m) ^ (k + 2 - 1) :=
              mul_le_mul_of_nonneg_left h1t hnn
      exact mul_le_mul_of_nonneg_right h0' (Real.exp_pos _).le
    let T_prev : ∀ j, 1 ≤ j → TwoTermPoly j := fun j _ ↦
      if _hj_le : j ≤ k + 1 then inertialGlobalRaw j else TwoTermPoly.zero j
    let raw := inertialFieldRaw T_prev (k + 1)
    let C₁ : ℝ := m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (MvPolynomial.X 0 * raw.a)
    let C₂ : ℝ := κ ^ (k + 2) * MvPolynomial.eval u raw.b
    have hC₁_nn : 0 ≤ C₁ := mul_nonneg (zpow_nonneg hm.le _)
      (eval_nonneg_of_isNonnegPoly (isNonnegPoly_mul (isNonnegPoly_X 0) raw.ha) hv)
    have hC₂_nn : 0 ≤ C₂ := mul_nonneg (pow_nonneg hκ.le _)
      (eval_nonneg_of_isNonnegPoly raw.hb hu)
    have hint : |(1 / m) * ∫ s in (0 : ℝ)..t,
        Real.exp (-(t - s) / m) * iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s| ≤
        C₁ * (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) + C₂ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / m)]
      have hint_mono :
          |∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) * iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s| ≤
          ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) *
              (C₁ * (1 + s / m) ^ k * Real.exp (-s / m) + C₂) := by
        have hcont : Continuous fun s ↦
            Real.exp (-(t - s) / m) *
              iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s :=
          (by fun_prop : Continuous fun s ↦ Real.exp (-(t - s) / m)).mul
            ((hF_cd.of_le le_top).continuous_iteratedDeriv (k + 1) le_rfl)
        calc |∫ s in (0 : ℝ)..t,
                Real.exp (-(t - s) / m) *
                  iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s|
            ≤ ∫ s in (0 : ℝ)..t,
                |Real.exp (-(t - s) / m) *
                  iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s| :=
              intervalIntegral.abs_integral_le_integral_abs ht
          _ ≤ ∫ s in (0 : ℝ)..t,
                Real.exp (-(t - s) / m) *
                  (C₁ * (1 + s / m) ^ k * Real.exp (-s / m) + C₂) := by
              refine intervalIntegral.integral_mono_on ht
                (hcont.abs.intervalIntegrable 0 t)
                (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have hF := abs_iteratedDeriv_winfreeField_twoTerm hN hκ hm hs.1 T_prev hcd (k + 1)
                (by omega) (fun j hj1 hj2 q ↦ by
                  have hj_le : j ≤ k + 1 := hj2
                  have hj_lt : j < k + 2 := Nat.lt_succ_of_le hj_le
                  rw [← iteratedDeriv_apply_pi hcd j s q]
                  have hih := (norm_le_pi_norm (iteratedDeriv j θm s) q).trans
                    (norm_iteratedDeriv_inertial_global_le hN hκ hm hθm hs.1 j hj1)
                  dsimp [T_prev]; split_ifs; exact hih) i
              have hsub_k : k + 1 - 1 = k := by omega
              have hcast_k : (-((k + 1 + 1 : ℕ) : ℤ)) = -((k : ℤ) + 2) := by push_cast; ring
              rw [hsub_k, hcast_k] at hF
              exact hF
      have hsplit :
          ∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) * (C₁ * (1 + s / m) ^ k * Real.exp (-s / m) + C₂) =
          C₁ * (∫ s in (0 : ℝ)..t,
            Real.exp (-(t - s) / m) * ((1 + s / m) ^ k * Real.exp (-s / m))) +
          C₂ * (∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / m)) := by
        have hlin : ∀ s : ℝ,
            Real.exp (-(t - s) / m) * (C₁ * (1 + s / m) ^ k * Real.exp (-s / m) + C₂) =
            C₁ * (Real.exp (-(t - s) / m) * ((1 + s / m) ^ k * Real.exp (-s / m))) +
            C₂ * Real.exp (-(t - s) / m) := fun s ↦ by ring
        rw [intervalIntegral.integral_congr fun s _ ↦ hlin s,
          intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h1m_le1 : 1 - Real.exp (-t / m) ≤ 1 := by linarith [(Real.exp_pos (-t / m)).le]
      have hk1 : k + 1 = k + 2 - 1 := by omega
      calc (1 / m) * |∫ s in (0 : ℝ)..t,
              Real.exp (-(t - s) / m) *
                iteratedDeriv (k + 1) (fun τ ↦ winfreeField ν κ (θm τ) i) s|
          ≤ (1 / m) * (C₁ * (m * (1 + t / m) ^ (k + 1) * Real.exp (-t / m)) +
              C₂ * (m * (1 - Real.exp (-t / m)))) := by
            refine mul_le_mul_of_nonneg_left (hint_mono.trans ?_) (by positivity)
            rw [hsplit]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (integral_exp_mul_one_add_div_exp_neg_le hm ht k) hC₁_nn)
              (mul_le_mul_of_nonneg_left (integral_exp_sub_div_hd hm).le hC₂_nn)
        _ = C₁ * (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) +
              C₂ * (1 - Real.exp (-t / m)) := by
            rw [hk1]; field_simp [hm.ne']
        _ ≤ C₁ * (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) + C₂ * 1 := by
            gcongr
        _ = C₁ * (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) + C₂ := by ring
    have hstep := inertialGlobalRaw_succ_succ_eq k
    dsimp only at hstep
    rw [hstep]
    dsimp [TwoTermPoly.evalAt]
    rw [map_add]
    have hsum_eq :
        m ^ (-((k : ℤ) + 2)) *
          (MvPolynomial.eval v (inertialInitRaw (k + 2)).p +
            MvPolynomial.eval v (MvPolynomial.X 0 * raw.a)) *
          (1 + t / m) ^ (k + 1) * Real.exp (-t / m) +
          κ ^ (k + 2) * MvPolynomial.eval u raw.b =
        (m ^ (-((k + 2 : ℕ) : ℤ)) * MvPolynomial.eval v (inertialInitRaw (k + 2)).p *
          (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m)) +
        (C₁ * (1 + t / m) ^ (k + 2 - 1) * Real.exp (-t / m) + C₂) := by
      dsimp [C₁, C₂, raw, T_prev]
      ring
    dsimp [raw, T_prev] at hsum_eq ⊢
    rw [hsum_eq]
    exact (abs_add_le _ _).trans (add_le_add hinit hint)

public theorem exists_inertial_global_higher_deriv_poly :
    ∃ G : ∀ n : ℕ, 1 ≤ n → TwoTermPoly n,
      ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
        ∀ {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ},
          IsInertialWinfreeSol ν κ m θ₀ ω₀ θm → ∀ {t : ℝ}, 0 ≤ t →
            ∀ (n : ℕ) (hn : 1 ≤ n),
              ‖iteratedDeriv n θm t‖ ≤
                (G n hn).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] :=
  ⟨fun n _ ↦ inertialGlobalRaw n,
    fun {N} hN {ν κ m} hκ hm {θ₀ ω₀ θm} hθm {t} ht n hn ↦
      norm_iteratedDeriv_inertial_global_le (N := N) hN (ν := ν) (κ := κ) (m := m) hκ hm
        (θ₀ := θ₀) (ω₀ := ω₀) (θm := θm) hθm (t := t) ht n hn⟩

end InertialGlobalBounds

end Papers.arxiv_2605_01695
