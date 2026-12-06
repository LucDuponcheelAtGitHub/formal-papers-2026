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

public import Papers.arxiv_2605_01695.TikhonovHigherDerivGlobal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher-Order Quantitative Tikhonov Convergence: Error Polynomial Algebra (Section 3)

Error-basis polynomials (`ErrPoly`, `TrigErrPoly`, `FieldDiffPoly`) and trigonometric difference
bounds supporting Proposition 3.5(3) (Eq. (23)).

## Source correspondence

* `main_v2.tex` (`arXiv:2605.01695`, Section 3):
  - Supporting infrastructure for Proposition 3.5(3) (Eq. (23)).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2605_01695

/-! ### 6. Inductive Higher-Derivative Error Bound (Proposition 3.5(3)) -/

section HigherDerivError

/-- First basis factor `m^(-d) * (1 + t / m)^d * exp(-t / m)` in the order-`d` error bound. -/
@[expose] noncomputable def errBasis1 (d : ℕ) (m t : ℝ) : ℝ :=
  m ^ (-(d : ℤ)) * (1 + t / m) ^ d * Real.exp (-t / m)

/-- Second basis factor `m^(1 - d) * κ * (1 + t / m)^d * exp(4 κ t - t / m)`. -/
@[expose] noncomputable def errBasis2 (d : ℕ) (m κ t : ℝ) : ℝ :=
  m ^ (1 - (d : ℤ)) * κ * (1 + t / m) ^ d * Real.exp (4 * κ * t - t / m)

/-- Third basis factor `m * κ^(d + 1) * exp(4 κ t)` in the order-`d` error bound. -/
@[expose] noncomputable def errBasis3 (d : ℕ) (m κ t : ℝ) : ℝ :=
  m * κ ^ (d + 1) * Real.exp (4 * κ * t)

/-- Three-variable linear polynomial `X_2 + X_1 + 6 X_0` bounding the phase difference at
order 0. -/
noncomputable def zeroErrPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 2 + MvPolynomial.X 1 + MvPolynomial.C 6 * MvPolynomial.X 0

/-- Bivariate ratio polynomial `X_0 + X_1 + 6` factorized from `zeroErrPoly` after dividing by
`m κ`. -/
noncomputable def zeroErrRatioPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C 6

lemma errBasis1_def (d : ℕ) (m t : ℝ) :
    errBasis1 d m t = m ^ (-(d : ℤ)) * (1 + t / m) ^ d * Real.exp (-t / m) := rfl

lemma errBasis2_def (d : ℕ) (m κ t : ℝ) :
    errBasis2 d m κ t =
      m ^ (1 - (d : ℤ)) * κ * (1 + t / m) ^ d * Real.exp (4 * κ * t - t / m) := rfl

lemma errBasis3_def (d : ℕ) (m κ t : ℝ) :
    errBasis3 d m κ t = m * κ ^ (d + 1) * Real.exp (4 * κ * t) := rfl

lemma isNonnegPoly_zeroErrPoly : IsNonnegPoly zeroErrPoly :=
  isNonnegPoly_add (isNonnegPoly_add (isNonnegPoly_X 2) (isNonnegPoly_X 1))
    (isNonnegPoly_mul (isNonnegPoly_C (by norm_num)) (isNonnegPoly_X 0))

lemma isNonnegPoly_zeroErrRatioPoly : IsNonnegPoly zeroErrRatioPoly :=
  isNonnegPoly_add (isNonnegPoly_add (isNonnegPoly_X 0) (isNonnegPoly_X 1))
    (isNonnegPoly_C (by norm_num))

lemma hasDegBound_zeroErrRatioPoly : HasDegBound 1 zeroErrRatioPoly :=
  hasDegBound_add (hasDegBound_add (hasDegBound_X 0) (hasDegBound_X 1)) (hasDegBound_C 1 6)

lemma eval_zeroErrPoly_eq {m κ a b : ℝ} (hκ : 0 < κ) :
    MvPolynomial.eval ![m * κ, m * b, m * a] zeroErrPoly =
      (m * κ) * MvPolynomial.eval ![a / κ, b / κ] zeroErrRatioPoly := by
  simp only [zeroErrPoly, zeroErrRatioPoly, map_add, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  field_simp [hκ.ne']

lemma norm_sub_sol_le {N : ℕ} {ν : Fin N → ℝ} {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    {θ₀ ω₀ : Fin N → ℝ} {θm θ0 : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖θm t - θ0 t‖ ≤
      MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] zeroErrPoly * Real.exp (4 * κ * t) := by
  have h1 := (tikhonov_phase_bound hκ hm hθm hθ0 ht).le
  have h2 : m * (‖ω₀ - ν‖ + 2 * κ) ≤
      MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] zeroErrPoly := by
    simp only [zeroErrPoly, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    have htri : ‖ω₀ - ν‖ ≤ ‖ω₀‖ + ‖ν‖ := norm_sub_le ω₀ ν
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)

/-- Polynomial container tracking the three-term quantitative Tikhonov error bound of order
`d`. -/
structure ErrPoly (d : ℕ) where
  /-- Non-negative coefficient polynomial for `errBasis1 d`. -/
  p1 : MvPolynomial (Fin 3) ℝ
  /-- Non-negative coefficient polynomial for `errBasis2 d`. -/
  p2 : MvPolynomial (Fin 3) ℝ
  /-- Non-negative degree-`≤ d` polynomial for `errBasis3 d`. -/
  q : MvPolynomial (Fin 2) ℝ
  hp1 : IsNonnegPoly p1
  hp2 : IsNonnegPoly p2
  hq : IsNonnegPoly q
  hdeg : HasDegBound d q

/-- Evaluates an `ErrPoly d` error bound at parameters `m, κ, t`, 3-vector `v`, and 2-vector `u`. -/
@[expose] noncomputable def ErrPoly.evalAt {d : ℕ} (E : ErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval v E.p1 * errBasis1 d m t +
    MvPolynomial.eval v E.p2 * errBasis2 d m κ t +
    MvPolynomial.eval u E.q * errBasis3 d m κ t

lemma ErrPoly.evalAt_def {d : ℕ} (E : ErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    E.evalAt m κ t v u =
      MvPolynomial.eval v E.p1 * errBasis1 d m t +
        MvPolynomial.eval v E.p2 * errBasis2 d m κ t +
        MvPolynomial.eval u E.q * errBasis3 d m κ t := rfl

lemma ErrPoly.evalAt_nonneg {d : ℕ} (E : ErrPoly d) {m κ t : ℝ}
    (hm : 0 < m) (hκ : 0 ≤ κ) (ht : 0 ≤ t) {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i)
    {u : Fin 2 → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ≤ E.evalAt m κ t v u := by
  dsimp [ErrPoly.evalAt, errBasis1, errBasis2, errBasis3]
  have h1t : 0 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (eval_nonneg_of_isNonnegPoly E.hp1 hv)
      (mul_nonneg (mul_nonneg (zpow_nonneg hm.le _) (pow_nonneg h1t _)) (Real.exp_pos _).le)
  · exact mul_nonneg (eval_nonneg_of_isNonnegPoly E.hp2 hv)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (zpow_nonneg hm.le _) hκ) (pow_nonneg h1t _))
        (Real.exp_pos _).le)
  · exact mul_nonneg (eval_nonneg_of_isNonnegPoly E.hq hu)
      (mul_nonneg (mul_nonneg hm.le (pow_nonneg hκ _)) (Real.exp_pos _).le)

/-- Zero element of `ErrPoly d`. -/
noncomputable def ErrPoly.zero (d : ℕ) : ErrPoly d where
  p1 := 0; p2 := 0; q := 0
  hp1 := isNonnegPoly_zero; hp2 := isNonnegPoly_zero; hq := isNonnegPoly_zero
  hdeg := hasDegBound_zero d

/-- Sum of two `ErrPoly d` bounds. -/
noncomputable def ErrPoly.add {d : ℕ} (A B : ErrPoly d) : ErrPoly d where
  p1 := A.p1 + B.p1; p2 := A.p2 + B.p2; q := A.q + B.q
  hp1 := isNonnegPoly_add A.hp1 B.hp1; hp2 := isNonnegPoly_add A.hp2 B.hp2
  hq := isNonnegPoly_add A.hq B.hq; hdeg := hasDegBound_add A.hdeg B.hdeg

noncomputable instance {d : ℕ} : Zero (ErrPoly d) := ⟨ErrPoly.zero d⟩

noncomputable instance {d : ℕ} : Add (ErrPoly d) := ⟨ErrPoly.add⟩

noncomputable instance {d : ℕ} : AddCommMonoid (ErrPoly d) where
  add_assoc a b c := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    cases b with | mk p₁' p₂' q' _ _ _ _ =>
    cases c with | mk p₁'' p₂'' q'' _ _ _ _ =>
    change ErrPoly.mk (p₁ + p₁' + p₁'') (p₂ + p₂' + p₂'') (q + q' + q'') _ _ _ _ =
      ErrPoly.mk (p₁ + (p₁' + p₁'')) (p₂ + (p₂' + p₂'')) (q + (q' + q'')) _ _ _ _
    simp only [add_assoc]
  zero_add a := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    change ErrPoly.mk (0 + p₁) (0 + p₂) (0 + q) _ _ _ _ = ErrPoly.mk p₁ p₂ q _ _ _ _
    simp only [zero_add]
  add_zero a := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    change ErrPoly.mk (p₁ + 0) (p₂ + 0) (q + 0) _ _ _ _ = ErrPoly.mk p₁ p₂ q _ _ _ _
    simp only [add_zero]
  add_comm a b := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    cases b with | mk p₁' p₂' q' _ _ _ _ =>
    change ErrPoly.mk (p₁ + p₁') (p₂ + p₂') (q + q') _ _ _ _ =
      ErrPoly.mk (p₁' + p₁) (p₂' + p₂) (q' + q) _ _ _ _
    simp only [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

lemma ErrPoly.evalAt_add {d : ℕ} (A B : ErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.add B).evalAt m κ t v u = A.evalAt m κ t v u + B.evalAt m κ t v u := by
  simp only [ErrPoly.evalAt, ErrPoly.add, map_add]; ring

/-- Natural-number scalar multiple of an `ErrPoly d`. -/
noncomputable def ErrPoly.smulNat {d : ℕ} (c : ℕ) (A : ErrPoly d) : ErrPoly d where
  p1 := MvPolynomial.C (c : ℝ) * A.p1
  p2 := MvPolynomial.C (c : ℝ) * A.p2
  q := MvPolynomial.C (c : ℝ) * A.q
  hp1 := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hp1
  hp2 := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hp2
  hq := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hq
  hdeg := by simpa using hasDegBound_mul (hasDegBound_C 0 (c : ℝ)) A.hdeg

lemma ErrPoly.evalAt_smulNat {d : ℕ} (c : ℕ) (A : ErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.smulNat c).evalAt m κ t v u = (c : ℝ) * A.evalAt m κ t v u := by
  cases A
  simp only [ErrPoly.evalAt, ErrPoly.smulNat, map_mul, MvPolynomial.eval_C]; ring

/-- Re-indexes the degree bound of an `ErrPoly` along an equality `d₁ = d₂`. -/
noncomputable def ErrPoly.cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (A : ErrPoly d₁) : ErrPoly d₂ where
  p1 := A.p1; p2 := A.p2; q := A.q
  hp1 := A.hp1; hp2 := A.hp2; hq := A.hq; hdeg := h ▸ A.hdeg

lemma ErrPoly.evalAt_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (A : ErrPoly d₁) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.cast h).evalAt m κ t v u = A.evalAt m κ t v u := by subst h; cases A; rfl

lemma ErrPoly.evalAt_sum {ι : Type*} (I : Finset ι) {d : ℕ}
    (F : ι → ErrPoly d) (m κ t : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (∑ i ∈ I, F i).evalAt m κ t v u = ∑ i ∈ I, (F i).evalAt m κ t v u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    change (ErrPoly.zero d).evalAt m κ t v u = 0
    simp [ErrPoly.evalAt, ErrPoly.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change (ErrPoly.add (F a) (∑ x ∈ s, F x)).evalAt m κ t v u = _
    simp only [ErrPoly.evalAt, ErrPoly.add, map_add]; ring

/-- Multiplies an `ErrPoly d` by a first-order factor `κ^r * R(‖ω₀‖ / κ, ‖ν‖ / κ)`. -/
noncomputable def ErrPoly.mulFirstOrder {d : ℕ} (r : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound r R) (E : ErrPoly d) : ErrPoly (d + r) where
  p1 := liftPoly r R * E.p1
  p2 := liftPoly r R * E.p2
  q := R * E.q
  hp1 := isNonnegPoly_mul (isNonnegPoly_liftPoly r hR) E.hp1
  hp2 := isNonnegPoly_mul (isNonnegPoly_liftPoly r hR) E.hp2
  hq := isNonnegPoly_mul hR E.hq
  hdeg := by rw [Nat.add_comm]; exact hasDegBound_mul hdR E.hdeg

private lemma mulFirstOrder_evalAt_bound (d r : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound r R)
    (p1 p2 : MvPolynomial (Fin 3) ℝ) (q : MvPolynomial (Fin 2) ℝ)
    (hp1 : IsNonnegPoly p1) (hp2 : IsNonnegPoly p2)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t)
    {ω₀ : Fin N → ℝ} :
    (κ ^ r * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R) *
      (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] p1 * errBasis1 d m t +
        MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] p2 * errBasis2 d m κ t +
        MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] q * errBasis3 d m κ t) ≤
      MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] (liftPoly r R * p1) * errBasis1 (d + r) m t +
        MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] (liftPoly r R * p2) *
          errBasis2 (d + r) m κ t +
        MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R * q) * errBasis3 (d + r) m κ t := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have h1t : 1 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  have hpow : (1 + t / m) ^ d ≤ (1 + t / m) ^ (d + r) :=
    pow_le_pow_right₀ h1t (Nat.le_add_right d r)
  have hR_nn := eval_nonneg_of_isNonnegPoly hR hu
  have hEp1 := eval_nonneg_of_isNonnegPoly hp1 hv
  have hEp2 := eval_nonneg_of_isNonnegPoly hp2 hv
  have hm1 : κ ^ r * m ^ (-(d : ℤ)) = (m * κ) ^ r * m ^ (-((d + r : ℕ) : ℤ)) := by
    have heq : -(d : ℤ) = (r : ℤ) + (-((d + r : ℕ) : ℤ)) := by omega
    calc κ ^ r * m ^ (-(d : ℤ))
        = κ ^ r * (m ^ (r : ℤ) * m ^ (-((d + r : ℕ) : ℤ))) := by rw [heq, zpow_add₀ hm.ne']
      _ = (m * κ) ^ r * m ^ (-((d + r : ℕ) : ℤ)) := by
          rw [mul_pow, ← zpow_natCast m r]; ring
  have hm2 : κ ^ r * m ^ (1 - (d : ℤ)) * κ = (m * κ) ^ r * m ^ (1 - ((d + r : ℕ) : ℤ)) * κ := by
    have heq : 1 - (d : ℤ) = (r : ℤ) + (1 - ((d + r : ℕ) : ℤ)) := by omega
    calc κ ^ r * m ^ (1 - (d : ℤ)) * κ
        = κ ^ r * (m ^ (r : ℤ) * m ^ (1 - ((d + r : ℕ) : ℤ))) * κ := by rw [heq, zpow_add₀ hm.ne']
      _ = (m * κ) ^ r * m ^ (1 - ((d + r : ℕ) : ℤ)) * κ := by
          rw [mul_pow, ← zpow_natCast m r]; ring
  dsimp [errBasis1, errBasis2, errBasis3]
  rw [map_mul, map_mul, map_mul, eval_liftPoly hκ r hdR]
  have ht1 : (κ ^ r * MvPolynomial.eval u R) *
      (MvPolynomial.eval v p1 * (m ^ (-(d : ℤ)) * (1 + t / m) ^ d * Real.exp (-t / m))) ≤
      (m * κ) ^ r * MvPolynomial.eval u R * MvPolynomial.eval v p1 *
        (m ^ (-((d + r : ℕ) : ℤ)) * (1 + t / m) ^ (d + r) * Real.exp (-t / m)) := by
    calc _ = (κ ^ r * m ^ (-(d : ℤ))) * MvPolynomial.eval u R * MvPolynomial.eval v p1 *
            (1 + t / m) ^ d * Real.exp (-t / m) := by ring
      _ ≤ ((m * κ) ^ r * m ^ (-((d + r : ℕ) : ℤ))) * MvPolynomial.eval u R *
            MvPolynomial.eval v p1 * (1 + t / m) ^ (d + r) * Real.exp (-t / m) := by
          rw [hm1]; gcongr
      _ = _ := by push_cast; ring
  have ht2 : (κ ^ r * MvPolynomial.eval u R) *
      (MvPolynomial.eval v p2 *
        (m ^ (1 - (d : ℤ)) * κ * (1 + t / m) ^ d * Real.exp (4 * κ * t - t / m))) ≤
      (m * κ) ^ r * MvPolynomial.eval u R * MvPolynomial.eval v p2 *
        (m ^ (1 - ((d + r : ℕ) : ℤ)) * κ * (1 + t / m) ^ (d + r) *
          Real.exp (4 * κ * t - t / m)) := by
    calc _ = (κ ^ r * m ^ (1 - (d : ℤ)) * κ) * MvPolynomial.eval u R * MvPolynomial.eval v p2 *
            (1 + t / m) ^ d * Real.exp (4 * κ * t - t / m) := by ring
      _ ≤ ((m * κ) ^ r * m ^ (1 - ((d + r : ℕ) : ℤ)) * κ) * MvPolynomial.eval u R *
            MvPolynomial.eval v p2 * (1 + t / m) ^ (d + r) *
            Real.exp (4 * κ * t - t / m) := by
          rw [hm2]; gcongr
      _ = _ := by push_cast; ring
  have ht3 : (κ ^ r * MvPolynomial.eval u R) *
      (MvPolynomial.eval u q * (m * κ ^ (d + 1) * Real.exp (4 * κ * t))) =
      MvPolynomial.eval u R * MvPolynomial.eval u q *
        (m * κ ^ (d + r + 1) * Real.exp (4 * κ * t)) := by
    have hexp : κ ^ r * κ ^ (d + 1) = κ ^ (d + r + 1) := by rw [← pow_add]; congr 1; omega
    calc _ = MvPolynomial.eval u R * MvPolynomial.eval u q *
            (m * (κ ^ r * κ ^ (d + 1)) * Real.exp (4 * κ * t)) := by ring
      _ = _ := by rw [hexp]
  dsimp [v, u] at ht1 ht2 ht3
  push_cast at ht1 ht2 ⊢
  linarith

lemma ErrPoly.evalAt_mulFirstOrder_le {d : ℕ} (r : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound r R) (E : ErrPoly d)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t)
    {ω₀ : Fin N → ℝ} :
    (κ ^ r * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R) *
      E.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ≤
      (E.mulFirstOrder r R hR hdR).evalAt m κ t
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] :=
  mulFirstOrder_evalAt_bound d r R hR hdR E.p1 E.p2 E.q E.hp1 E.hp2 hκ hm ht

/-- Multiplies an `ErrPoly d` by a `TwoTermPoly r` inertial trajectory bound. -/
noncomputable def ErrPoly.mulTwoTerm {d r : ℕ} (T : TwoTermPoly r) (E : ErrPoly d) :
    ErrPoly (d + r) where
  p1 := T.a * E.p1 + liftPoly r T.b * E.p1
  p2 := T.a * E.p2 + shiftEval3 d T.a E.q + liftPoly r T.b * E.p2
  q := T.b * E.q
  hp1 := isNonnegPoly_add (isNonnegPoly_mul T.ha E.hp1)
    (isNonnegPoly_mul (isNonnegPoly_liftPoly r T.hb) E.hp1)
  hp2 := isNonnegPoly_add
    (isNonnegPoly_add (isNonnegPoly_mul T.ha E.hp2) (isNonnegPoly_shiftEval3 d T.ha E.hq))
    (isNonnegPoly_mul (isNonnegPoly_liftPoly r T.hb) E.hp2)
  hq := isNonnegPoly_mul T.hb E.hq
  hdeg := by rw [Nat.add_comm]; exact hasDegBound_mul T.hdb E.hdeg

lemma ErrPoly.evalAt_mulTwoTerm_le {d r : ℕ} (T : TwoTermPoly r) (E : ErrPoly d)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t)
    {ω₀ : Fin N → ℝ} :
    T.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] *
      E.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ≤
      (E.mulTwoTerm T).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have h1t : 1 ≤ 1 + t / m := by have := div_nonneg ht hm.le; linarith
  have hexp1 : Real.exp (-t / m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  have hTa := eval_nonneg_of_isNonnegPoly T.ha hv
  have hEp1 := eval_nonneg_of_isNonnegPoly E.hp1 hv
  have hEp2 := eval_nonneg_of_isNonnegPoly E.hp2 hv
  have hEq := eval_nonneg_of_isNonnegPoly E.hq hu
  have hfo := E.evalAt_mulFirstOrder_le r T.b T.hb T.hdb hκ hm ht (ν := ν) (ω₀ := ω₀)
  have ha1 :
      (m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + t / m) ^ (r - 1) * Real.exp (-t / m)) *
      (MvPolynomial.eval v E.p1 * errBasis1 d m t) ≤
      MvPolynomial.eval v (T.a * E.p1) * errBasis1 (d + r) m t := by
    dsimp [errBasis1]; rw [map_mul]
    have hm_exp : m ^ (-(r : ℤ)) * m ^ (-(d : ℤ)) = m ^ (-((d + r : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hm.ne']; congr 1; omega
    have hpow : (1 + t / m) ^ ((r - 1) + d) ≤ (1 + t / m) ^ (d + r) :=
      pow_le_pow_right₀ h1t (by omega)
    have hsq : Real.exp (-t / m) * Real.exp (-t / m) ≤ Real.exp (-t / m) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hexp1
    calc _ = (m ^ (-(r : ℤ)) * m ^ (-(d : ℤ))) *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v E.p1) *
            (1 + t / m) ^ ((r - 1) + d) * (Real.exp (-t / m) * Real.exp (-t / m)) := by
          rw [pow_add]; ring
      _ ≤ m ^ (-((d + r : ℕ) : ℤ)) * (MvPolynomial.eval v T.a * MvPolynomial.eval v E.p1) *
            (1 + t / m) ^ (d + r) * Real.exp (-t / m) := by rw [hm_exp]; gcongr
      _ = _ := by push_cast; ring
  have ha2 :
      (m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + t / m) ^ (r - 1) * Real.exp (-t / m)) *
      (MvPolynomial.eval v E.p2 * errBasis2 d m κ t) ≤
      MvPolynomial.eval v (T.a * E.p2) * errBasis2 (d + r) m κ t := by
    dsimp [errBasis2]; rw [map_mul]
    have hm_exp : m ^ (-(r : ℤ)) * m ^ (1 - (d : ℤ)) = m ^ (1 - ((d + r : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hm.ne']; congr 1; omega
    have hpow : (1 + t / m) ^ ((r - 1) + d) ≤ (1 + t / m) ^ (d + r) :=
      pow_le_pow_right₀ h1t (by omega)
    have hexp : Real.exp (-t / m) * Real.exp (4 * κ * t - t / m) ≤ Real.exp (4 * κ * t - t / m) :=
      mul_le_of_le_one_left (Real.exp_pos _).le hexp1
    calc _ = (m ^ (-(r : ℤ)) * m ^ (1 - (d : ℤ))) * κ *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v E.p2) *
            (1 + t / m) ^ ((r - 1) + d) * (Real.exp (-t / m) * Real.exp (4 * κ * t - t / m)) := by
          rw [pow_add]; ring
      _ ≤ m ^ (1 - ((d + r : ℕ) : ℤ)) * κ *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v E.p2) *
            (1 + t / m) ^ (d + r) * Real.exp (4 * κ * t - t / m) := by rw [hm_exp]; gcongr
      _ = _ := by push_cast; ring
  have ha3 :
      (m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + t / m) ^ (r - 1) * Real.exp (-t / m)) *
      (MvPolynomial.eval u E.q * errBasis3 d m κ t) ≤
      MvPolynomial.eval v (shiftEval3 d T.a E.q) * errBasis2 (d + r) m κ t := by
    dsimp [errBasis2, errBasis3]; rw [eval_shiftEval3 hκ d T.ha0 E.hdeg]
    have hpow : (1 + t / m) ^ (r - 1) ≤ (1 + t / m) ^ (d + r) := pow_le_pow_right₀ h1t (by omega)
    have hexp : Real.exp (-t / m) * Real.exp (4 * κ * t) ≤ Real.exp (4 * κ * t - t / m) :=
      le_of_eq (by rw [← Real.exp_add]; congr 1; ring)
    have hmk : m ^ (-(r : ℤ)) * m * κ ^ (d + 1) =
        (m * κ) ^ d * (m ^ (1 - ((d + r : ℕ) : ℤ)) * κ) := by
      have heq : -(r : ℤ) + 1 = (d : ℤ) + (1 - ((d + r : ℕ) : ℤ)) := by omega
      calc m ^ (-(r : ℤ)) * m * κ ^ (d + 1)
          = (m ^ (-(r : ℤ)) * m ^ (1 : ℤ)) * (κ ^ d * κ) := by rw [zpow_one, pow_succ]
        _ = m ^ ((d : ℤ) + (1 - ((d + r : ℕ) : ℤ))) * (κ ^ d * κ) := by
            rw [← zpow_add₀ hm.ne', heq]
        _ = (m * κ) ^ d * (m ^ (1 - ((d + r : ℕ) : ℤ)) * κ) := by
            rw [zpow_add₀ hm.ne', zpow_natCast, mul_pow]; ring
    calc _ = (m ^ (-(r : ℤ)) * m * κ ^ (d + 1)) * MvPolynomial.eval v T.a *
            MvPolynomial.eval u E.q * (1 + t / m) ^ (r - 1) *
            (Real.exp (-t / m) * Real.exp (4 * κ * t)) := by ring
      _ ≤ ((m * κ) ^ d * (m ^ (1 - ((d + r : ℕ) : ℤ)) * κ)) *
            MvPolynomial.eval v T.a * MvPolynomial.eval u E.q *
            (1 + t / m) ^ (d + r) * Real.exp (4 * κ * t - t / m) := by rw [hmk]; gcongr
      _ = _ := by push_cast; ring
  dsimp [ErrPoly.evalAt, ErrPoly.mulTwoTerm, TwoTermPoly.evalAt_def]
  dsimp [ErrPoly.evalAt, ErrPoly.mulFirstOrder] at hfo
  simp only [map_add]; linarith

/-- Variant of `ErrPoly d` with degree bound `d + 1` on `q`, used for trigonometric
differences. -/
structure TrigErrPoly (d : ℕ) where
  /-- Non-negative coefficient polynomial for `errBasis1 d`. -/
  p1 : MvPolynomial (Fin 3) ℝ
  /-- Non-negative coefficient polynomial for `errBasis2 d`. -/
  p2 : MvPolynomial (Fin 3) ℝ
  /-- Non-negative degree-`≤ d + 1` polynomial for `errBasis3 d`. -/
  q : MvPolynomial (Fin 2) ℝ
  hp1 : IsNonnegPoly p1
  hp2 : IsNonnegPoly p2
  hq : IsNonnegPoly q
  hdeg : HasDegBound (d + 1) q

/-- Evaluates a `TrigErrPoly d` error bound at parameters `m, κ, t`, `v`, and `u`. -/
@[expose] noncomputable def TrigErrPoly.evalAt {d : ℕ} (E : TrigErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval v E.p1 * errBasis1 d m t +
    MvPolynomial.eval v E.p2 * errBasis2 d m κ t +
    MvPolynomial.eval u E.q * errBasis3 d m κ t

/-- Coerces an `ErrPoly d` into `TrigErrPoly d` by weakening the degree bound `d ≤ d + 1`. -/
@[expose] noncomputable def ErrPoly.toTrigErrPoly {d : ℕ} (E : ErrPoly d) : TrigErrPoly d where
  p1 := E.p1; p2 := E.p2; q := E.q
  hp1 := E.hp1; hp2 := E.hp2; hq := E.hq
  hdeg := hasDegBound_mono (Nat.le_succ d) E.hdeg

lemma ErrPoly.evalAt_toTrigErrPoly {d : ℕ} (E : ErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    E.toTrigErrPoly.evalAt m κ t v u = E.evalAt m κ t v u := rfl

/-- Zero element of `TrigErrPoly d`. -/
@[expose] noncomputable def TrigErrPoly.zero (d : ℕ) : TrigErrPoly d where
  p1 := 0; p2 := 0; q := 0
  hp1 := isNonnegPoly_zero; hp2 := isNonnegPoly_zero; hq := isNonnegPoly_zero
  hdeg := hasDegBound_zero (d + 1)

/-- Sum of two `TrigErrPoly d` bounds. -/
@[expose] noncomputable def TrigErrPoly.add {d : ℕ} (A B : TrigErrPoly d) : TrigErrPoly d where
  p1 := A.p1 + B.p1; p2 := A.p2 + B.p2; q := A.q + B.q
  hp1 := isNonnegPoly_add A.hp1 B.hp1; hp2 := isNonnegPoly_add A.hp2 B.hp2
  hq := isNonnegPoly_add A.hq B.hq; hdeg := hasDegBound_add A.hdeg B.hdeg

noncomputable instance {d : ℕ} : Zero (TrigErrPoly d) := ⟨TrigErrPoly.zero d⟩

noncomputable instance {d : ℕ} : Add (TrigErrPoly d) := ⟨TrigErrPoly.add⟩

noncomputable instance {d : ℕ} : AddCommMonoid (TrigErrPoly d) where
  add_assoc a b c := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    cases b with | mk p₁' p₂' q' _ _ _ _ =>
    cases c with | mk p₁'' p₂'' q'' _ _ _ _ =>
    change TrigErrPoly.mk (p₁ + p₁' + p₁'') (p₂ + p₂' + p₂'') (q + q' + q'') _ _ _ _ =
      TrigErrPoly.mk (p₁ + (p₁' + p₁'')) (p₂ + (p₂' + p₂'')) (q + (q' + q'')) _ _ _ _
    simp only [add_assoc]
  zero_add a := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    change TrigErrPoly.mk (0 + p₁) (0 + p₂) (0 + q) _ _ _ _ = TrigErrPoly.mk p₁ p₂ q _ _ _ _
    simp only [zero_add]
  add_zero a := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    change TrigErrPoly.mk (p₁ + 0) (p₂ + 0) (q + 0) _ _ _ _ = TrigErrPoly.mk p₁ p₂ q _ _ _ _
    simp only [add_zero]
  add_comm a b := by
    cases a with | mk p₁ p₂ q _ _ _ _ =>
    cases b with | mk p₁' p₂' q' _ _ _ _ =>
    change TrigErrPoly.mk (p₁ + p₁') (p₂ + p₂') (q + q') _ _ _ _ =
      TrigErrPoly.mk (p₁' + p₁) (p₂' + p₂) (q' + q) _ _ _ _
    simp only [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Natural-number scalar multiple of a `TrigErrPoly d`. -/
noncomputable def TrigErrPoly.smulNat {d : ℕ} (c : ℕ) (A : TrigErrPoly d) :
    TrigErrPoly d where
  p1 := MvPolynomial.C (c : ℝ) * A.p1
  p2 := MvPolynomial.C (c : ℝ) * A.p2
  q := MvPolynomial.C (c : ℝ) * A.q
  hp1 := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hp1
  hp2 := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hp2
  hq := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hq
  hdeg := by simpa using hasDegBound_mul (hasDegBound_C 0 (c : ℝ)) A.hdeg

/-- Re-indexes the degree bound of a `TrigErrPoly` along an equality `d₁ = d₂`. -/
noncomputable def TrigErrPoly.cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (A : TrigErrPoly d₁) :
    TrigErrPoly d₂ where
  p1 := A.p1; p2 := A.p2; q := A.q
  hp1 := A.hp1; hp2 := A.hp2; hq := A.hq; hdeg := h ▸ A.hdeg

lemma TrigErrPoly.evalAt_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (A : TrigErrPoly d₁) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.cast h).evalAt m κ t v u = A.evalAt m κ t v u := by subst h; cases A; rfl

lemma TrigErrPoly.evalAt_smulNat {d : ℕ} (c : ℕ) (A : TrigErrPoly d) (m κ t : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.smulNat c).evalAt m κ t v u = (c : ℝ) * A.evalAt m κ t v u := by
  cases A
  simp only [TrigErrPoly.evalAt, TrigErrPoly.smulNat, map_mul, MvPolynomial.eval_C]; ring

lemma TrigErrPoly.evalAt_sum {ι : Type*} (I : Finset ι) {d : ℕ}
    (F : ι → TrigErrPoly d) (m κ t : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (∑ i ∈ I, F i).evalAt m κ t v u = ∑ i ∈ I, (F i).evalAt m κ t v u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    change (TrigErrPoly.zero d).evalAt m κ t v u = 0
    simp [TrigErrPoly.evalAt, TrigErrPoly.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change (TrigErrPoly.add (F a) (∑ x ∈ s, F x)).evalAt m κ t v u = _
    simp only [TrigErrPoly.evalAt, TrigErrPoly.add, map_add]; ring

/-- Multiplies a `TrigErrPoly d` by a first-order factor `κ^r * R(‖ω₀‖ / κ, ‖ν‖ / κ)`. -/
@[expose] noncomputable def TrigErrPoly.mulFirstOrder {d : ℕ} (r : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound r R) (E : TrigErrPoly d) : TrigErrPoly (d + r) where
  p1 := liftPoly r R * E.p1
  p2 := liftPoly r R * E.p2
  q := R * E.q
  hp1 := isNonnegPoly_mul (isNonnegPoly_liftPoly r hR) E.hp1
  hp2 := isNonnegPoly_mul (isNonnegPoly_liftPoly r hR) E.hp2
  hq := isNonnegPoly_mul hR E.hq
  hdeg := by
    have h1 := hasDegBound_mul hdR E.hdeg
    have heq : r + (d + 1) = d + r + 1 := by omega
    rwa [heq] at h1

lemma TrigErrPoly.evalAt_mulFirstOrder_le {d : ℕ} (r : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound r R) (E : TrigErrPoly d)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) (hm : 0 < m) (ht : 0 ≤ t)
    {ω₀ : Fin N → ℝ} :
    (κ ^ r * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R) *
      E.evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ≤
      (E.mulFirstOrder r R hR hdR).evalAt m κ t
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] :=
  mulFirstOrder_evalAt_bound d r R hR hdR E.p1 E.p2 E.q E.hp1 E.hp2 hκ hm ht

/-- Constructs the order-`(q + 1)` trigonometric error bound from the order-`0` phase bound
and a degree-`(q + 1)` first-order polynomial `R`. -/
@[expose] noncomputable def TrigErrPoly.zeroMulFirstOrder (q : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound (q + 1) R) : TrigErrPoly (q + 1) where
  p1 := 0; p2 := 0; q := zeroErrRatioPoly * R
  hp1 := isNonnegPoly_zero; hp2 := isNonnegPoly_zero
  hq := isNonnegPoly_mul isNonnegPoly_zeroErrRatioPoly hR
  hdeg := by
    have h1 := hasDegBound_mul hasDegBound_zeroErrRatioPoly hdR
    have heq : 1 + (q + 1) = q + 1 + 1 := by omega
    rwa [heq] at h1

lemma TrigErrPoly.evalAt_zeroMulFirstOrder_le (q : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound (q + 1) R)
    {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ} (hκ : 0 < κ) {ω₀ : Fin N → ℝ} :
    (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] zeroErrPoly * Real.exp (4 * κ * t)) *
      (κ ^ (q + 1) * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R) ≤
      (TrigErrPoly.zeroMulFirstOrder q R hR hdR).evalAt m κ t
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  dsimp [TrigErrPoly.evalAt, TrigErrPoly.zeroMulFirstOrder, errBasis3]
  rw [eval_zeroErrPoly_eq hκ, map_mul, map_zero, zero_mul, zero_add, zero_mul, zero_add]
  have hexp : κ * κ ^ (q + 1) = κ ^ (q + 1 + 1) := by rw [← pow_succ']
  calc _ ≤ MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] zeroErrRatioPoly *
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R *
          (m * (κ * κ ^ (q + 1)) * Real.exp (4 * κ * t)) := le_of_eq (by ring)
    _ = _ := by rw [hexp]

/-- Recursively builds `TwoTermPoly r` bounds for `iteratedDeriv r` of `sin ∘ f` and `cos ∘ f`
from derivative bounds `T` on `f`. -/
noncomputable def trigTwoTerm (T : ∀ j, 1 ≤ j → TwoTermPoly j) :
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

lemma trigTwoTerm_zero_eq (T : ∀ j, 1 ≤ j → TwoTermPoly j) :
    trigTwoTerm T 0 =
      { a := 0, b := MvPolynomial.C 1, ha := isNonnegPoly_zero, ha0 := by simp,
        hb := isNonnegPoly_C zero_le_one, hdb := hasDegBound_C 0 1 } := by
  rw [trigTwoTerm]

lemma trigTwoTerm_succ_eq (T : ∀ j, 1 ≤ j → TwoTermPoly j) (r : ℕ) :
    trigTwoTerm T (r + 1) =
      Finset.sum (Finset.range (r + 1)) fun q ↦
        if hq : q ≤ r then
          (((trigTwoTerm T q).mul (T (r - q + 1) (by omega))).smulNat (r.choose q)).cast (by omega)
        else
          TwoTermPoly.zero (r + 1) := by
  rw [trigTwoTerm]

public lemma contDiff_infty_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := (⊤ : WithTop ℕ∞))).mp hf).2.2

lemma abs_iteratedDeriv_sin_cos_twoTerm {N : ℕ} {ν : Fin N → ℝ} {κ m t : ℝ}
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
      have hmul := abs_iteratedDeriv_mul_le_sum (hg.of_le le_top)
        ((contDiff_infty_deriv hf).of_le le_top) r t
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

/-- Recursively constructs `TrigErrPoly r` bounding `|iteratedDeriv r (sin ∘ θm - sin ∘ θ0)|`
and `|iteratedDeriv r (cos ∘ θm - cos ∘ θ0)|` from `R`, `G`, and `E`. -/
noncomputable def trigDiffPoly
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j)) (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (E : ∀ j, 1 ≤ j → ErrPoly j) :
    ∀ r : ℕ, 1 ≤ r → TrigErrPoly r
  | 0, hr => by omega
  | q + 1, _ =>
    Finset.sum (Finset.range (q + 1)) fun a ↦
      if ha : a ≤ q then
        let term1 : TrigErrPoly (q + 1) :=
          if ha0 : a = 0 then
            TrigErrPoly.zeroMulFirstOrder q (R (q + 1))
              (hR_nonneg (q + 1)) (hR_deg (q + 1))
          else
            ((trigDiffPoly R hR_nonneg hR_deg G E a (by omega)).mulFirstOrder
              (q - a + 1) (R (q - a + 1))
              (hR_nonneg (q - a + 1)) (hR_deg (q - a + 1))).cast (by omega)
        let term2 : TrigErrPoly (q + 1) :=
          (((E (q - a + 1) (by omega)).mulTwoTerm (trigTwoTerm G a)).toTrigErrPoly).cast
            (by omega)
        (term1.add term2).smulNat (q.choose a)
      else
        TrigErrPoly.zero (q + 1)

lemma abs_iteratedDeriv_sin_cos_diff
    (R : ℕ → MvPolynomial (Fin 2) ℝ) (hR_nonneg : ∀ j, IsNonnegPoly (R j))
    (hR_deg : ∀ j, HasDegBound j (R j))
    (hR_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ : ℝ}, 0 < κ →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θ0 : ℝ → Fin N → ℝ},
        IsFirstOrderWinfreeSol ν κ θ₀ θ0 → ∀ (t : ℝ) (n : ℕ), 1 ≤ n →
          ‖iteratedDeriv n θ0 t‖ ≤ κ ^ n * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] (R n))
    (G : ∀ j, 1 ≤ j → TwoTermPoly j)
    (hG_bound : ∀ {N : ℕ}, 0 < N → ∀ {ν : Fin N → ℝ} {κ m : ℝ}, 0 < κ → 0 < m →
      ∀ {θ₀ ω₀ : Fin N → ℝ} {θm : ℝ → Fin N → ℝ},
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θm → ∀ {t : ℝ}, 0 ≤ t →
          ∀ (n : ℕ) (hn : 1 ≤ n),
            ‖iteratedDeriv n θm t‖ ≤
              (G n hn).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ])
    {N : ℕ} (hN : 0 < N) {ν : Fin N → ℝ} {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) {θ₀ ω₀ : Fin N → ℝ} {θm θ0 : ℝ → Fin N → ℝ}
    (hθm : IsInertialWinfreeSol ν κ m θ₀ ω₀ θm) (hθ0 : IsFirstOrderWinfreeSol ν κ θ₀ θ0)
    {t : ℝ} (ht : 0 ≤ t) (E : ∀ j, 1 ≤ j → ErrPoly j) (i : Fin N) :
    ∀ (r : ℕ) (hr : 1 ≤ r),
      (∀ j (hj1 : 1 ≤ j), j ≤ r →
        ‖iteratedDeriv j θm t - iteratedDeriv j θ0 t‖ ≤
          (E j hj1).evalAt m κ t ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]) →
      |iteratedDeriv r (fun s ↦ Real.sin (θm s i)) t -
        iteratedDeriv r (fun s ↦ Real.sin (θ0 s i)) t| ≤
        (trigDiffPoly R hR_nonneg hR_deg G E r hr).evalAt m κ t
          ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ∧
      |iteratedDeriv r (fun s ↦ Real.cos (θm s i)) t -
        iteratedDeriv r (fun s ↦ Real.cos (θ0 s i)) t| ≤
        (trigDiffPoly R hR_nonneg hR_deg G E r hr).evalAt m κ t
          ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]
  | 0, hr, _ => by omega
  | q + 1, _, hE => by
    let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
    let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
    have hcdm : ContDiff ℝ ⊤ (fun s ↦ θm s i) :=
      contDiff_apply_pi (isInertialWinfreeSol_contDiff hθm) i
    have hcd0 : ContDiff ℝ ⊤ (fun s ↦ θ0 s i) :=
      contDiff_apply_pi (isFirstOrderWinfreeSol_contDiff hθ0) i
    have h0_diff : |θm t i - θ0 t i| ≤ MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * t) := by
      have h1 : |θm t i - θ0 t i| ≤ ‖θm t - θ0 t‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θm t - θ0 t) i
      exact h1.trans (norm_sub_sol_le hκ hm hθm hθ0 ht)
    have hstep : ∀ (g₁ g₂ : ℝ → ℝ), ContDiff ℝ ⊤ g₁ → ContDiff ℝ ⊤ g₂ →
        (|g₁ t - g₂ t| ≤ MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * t)) →
        (∀ a (ha1 : 1 ≤ a), a ≤ q →
          |iteratedDeriv a g₁ t - iteratedDeriv a g₂ t| ≤
            (trigDiffPoly R hR_nonneg hR_deg G E a ha1).evalAt m κ t v u) →
        (∀ a ≤ q,
          |iteratedDeriv a g₁ t| ≤
            (trigTwoTerm G a).evalAt m κ t v u) →
        |iteratedDeriv q (g₁ * deriv fun s ↦ θm s i) t -
          iteratedDeriv q (g₂ * deriv fun s ↦ θ0 s i) t| ≤
          (trigDiffPoly R hR_nonneg hR_deg G E (q + 1) (by omega)).evalAt m κ t v u := by
      intro g₁ g₂ hg₁ hg₂ hg0 hga hbg₁
      have hmul := abs_iteratedDeriv_mul_sub_mul_le_sum hg₁ (contDiff_infty_deriv hcdm)
        hg₂ (contDiff_infty_deriv hcd0) q t
        (dg := fun a ↦ if ha0 : a = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * t)
          else (trigDiffPoly R hR_nonneg hR_deg G E a (by omega)).evalAt m κ t v u)
        (bg₁ := fun a ↦ (trigTwoTerm G a).evalAt m κ t v u)
        (df := fun a ↦ (E (a + 1) (by omega)).evalAt m κ t v u)
        (bf₂ := fun a ↦ κ ^ (a + 1) * MvPolynomial.eval u (R (a + 1)))
        (fun a ha ↦ by split_ifs with ha0; { subst ha0; exact hg0 }; { exact hga a (by omega) ha })
        hbg₁
        (fun a ha ↦ by
          have hm_eq : iteratedDeriv a (deriv fun s ↦ θm s i) t =
              iteratedDeriv (a + 1) θm t i := by
            rw [← iteratedDeriv_succ',
              ← iteratedDeriv_apply_pi (isInertialWinfreeSol_contDiff hθm) (a + 1) t i]
          have h0_eq : iteratedDeriv a (deriv fun s ↦ θ0 s i) t =
              iteratedDeriv (a + 1) θ0 t i := by
            rw [← iteratedDeriv_succ',
              ← iteratedDeriv_apply_pi (isFirstOrderWinfreeSol_contDiff hθ0) (a + 1) t i]
          rw [hm_eq, h0_eq]
          exact (norm_le_pi_norm _ i).trans (hE (a + 1) (by omega) (by omega)))
        (fun a ha ↦ by
          have h0_eq : iteratedDeriv a (deriv fun s ↦ θ0 s i) t =
              iteratedDeriv (a + 1) θ0 t i := by
            rw [← iteratedDeriv_succ',
              ← iteratedDeriv_apply_pi (isFirstOrderWinfreeSol_contDiff hθ0) (a + 1) t i]
          rw [h0_eq]
          exact (norm_le_pi_norm _ i).trans (hR_bound hN hκ hθ0 t (a + 1) (by omega)))
      refine hmul.trans ?_
      rw [trigDiffPoly, TrigErrPoly.evalAt_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have ha_le : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [dite_eq_left_of_eq_true (eq_true ha_le), TrigErrPoly.evalAt_smulNat]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      dsimp [TrigErrPoly.evalAt, TrigErrPoly.add]
      simp only [map_add]
      have hp1 : (if ha0 : a = 0 then MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * t)
            else (trigDiffPoly R hR_nonneg hR_deg G E a (by omega)).evalAt m κ t v u) *
          (κ ^ (q - a + 1) * MvPolynomial.eval u (R (q - a + 1))) ≤
          (if ha0 : a = 0 then
            TrigErrPoly.zeroMulFirstOrder q (R (q + 1))
              (hR_nonneg (q + 1)) (hR_deg (q + 1))
          else
            ((trigDiffPoly R hR_nonneg hR_deg G E a (by omega)).mulFirstOrder
              (q - a + 1) (R (q - a + 1))
              (hR_nonneg (q - a + 1)) (hR_deg (q - a + 1))).cast
                (by omega : a + (q - a + 1) = q + 1)).evalAt
              m κ t v u := by
        split_ifs with ha0
        · subst ha0; simp only [Nat.sub_zero]
          exact TrigErrPoly.evalAt_zeroMulFirstOrder_le q (R (q + 1))
            (hR_nonneg (q + 1)) (hR_deg (q + 1)) hκ
        · rw [TrigErrPoly.evalAt_cast, mul_comm]
          exact (trigDiffPoly R hR_nonneg hR_deg G E a (by omega)).evalAt_mulFirstOrder_le
            (q - a + 1) (R (q - a + 1)) (hR_nonneg (q - a + 1))
            (hR_deg (q - a + 1)) hκ hm ht (ν := ν) (ω₀ := ω₀)
      have hp2 : (trigTwoTerm G a).evalAt m κ t v u *
          (E (q - a + 1) (by omega)).evalAt m κ t v u ≤
          ((((E (q - a + 1) (by omega)).mulTwoTerm
            (trigTwoTerm G a)).toTrigErrPoly).cast
              (by omega : (q - a + 1) + a = q + 1)).evalAt
            m κ t v u := by
        rw [TrigErrPoly.evalAt_cast, ErrPoly.evalAt_toTrigErrPoly]
        exact (E (q - a + 1) (by omega)).evalAt_mulTwoTerm_le
          (trigTwoTerm G a) hκ hm ht (ν := ν) (ω₀ := ω₀)
      dsimp [TrigErrPoly.evalAt] at hp1 hp2
      linarith
    have hbg_sin_cos : ∀ a ≤ q,
        |iteratedDeriv a (fun s ↦ Real.sin (θm s i)) t| ≤
          (trigTwoTerm G a).evalAt m κ t v u ∧
        |iteratedDeriv a (fun s ↦ Real.cos (θm s i)) t| ≤
          (trigTwoTerm G a).evalAt m κ t v u := fun a ha ↦
      abs_iteratedDeriv_sin_cos_twoTerm hκ hm ht G hcdm a fun j hj1 hj2 ↦ by
        rw [← iteratedDeriv_apply_pi (isInertialWinfreeSol_contDiff hθm) j t i]
        exact (norm_le_pi_norm _ i).trans
          (hG_bound hN hκ hm hθm ht j hj1)
    have hih : ∀ a (ha1 : 1 ≤ a), a ≤ q →
        |iteratedDeriv a (fun s ↦ Real.sin (θm s i)) t -
          iteratedDeriv a (fun s ↦ Real.sin (θ0 s i)) t| ≤
          (trigDiffPoly R hR_nonneg hR_deg G E a ha1).evalAt m κ t v u ∧
        |iteratedDeriv a (fun s ↦ Real.cos (θm s i)) t -
          iteratedDeriv a (fun s ↦ Real.cos (θ0 s i)) t| ≤
          (trigDiffPoly R hR_nonneg hR_deg G E a ha1).evalAt m κ t v u := fun a ha1 ha2 ↦
      abs_iteratedDeriv_sin_cos_diff R hR_nonneg hR_deg hR_bound G hG_bound
        hN hκ hm hθm hθ0 ht E i a ha1 fun j hj1 hj2 ↦
        hE j hj1 (hj2.trans (Nat.le_succ_of_le ha2))
    refine ⟨?_, ?_⟩
    · rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sin_comp hcdm, deriv_sin_comp hcd0]
      exact hstep _ _ (Real.contDiff_cos.comp hcdm) (Real.contDiff_cos.comp hcd0)
        ((Real.abs_cos_sub_cos_le _ _).trans h0_diff)
        (fun a ha1 ha2 ↦ (hih a ha1 ha2).2) (fun a ha ↦ (hbg_sin_cos a ha).2)
    · rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_cos_comp hcdm, deriv_cos_comp hcd0,
        iteratedDeriv_neg, iteratedDeriv_neg]
      have hneg : |-(iteratedDeriv q ((fun s ↦ Real.sin (θm s i)) * deriv fun s ↦ θm s i) t) -
          -(iteratedDeriv q ((fun s ↦ Real.sin (θ0 s i)) * deriv fun s ↦ θ0 s i) t)| =
          |iteratedDeriv q ((fun s ↦ Real.sin (θm s i)) * deriv fun s ↦ θm s i) t -
            iteratedDeriv q ((fun s ↦ Real.sin (θ0 s i)) * deriv fun s ↦ θ0 s i) t| := by
        rw [neg_sub_neg, abs_sub_comm]
      rw [hneg]
      exact hstep _ _ (Real.contDiff_sin.comp hcdm) (Real.contDiff_sin.comp hcd0)
        ((Real.abs_sin_sub_sin_le _ _).trans h0_diff)
        (fun a ha1 ha2 ↦ (hih a ha1 ha2).1) (fun a ha ↦ (hbg_sin_cos a ha).1)

/-- Polynomial container bounding
`|iteratedDeriv k (winfreeField ν κ ∘ θm - winfreeField ν κ ∘ θ0)|`. -/
structure FieldDiffPoly (k : ℕ) where
  /-- Non-negative 3-variable polynomial for the mixed exponential-polynomial term. -/
  p2 : MvPolynomial (Fin 3) ℝ
  /-- Non-negative 2-variable polynomial of degree at most `k + 1` for the `errBasis3` term. -/
  q : MvPolynomial (Fin 2) ℝ
  hp2 : IsNonnegPoly p2
  hq : IsNonnegPoly q
  hdeg : HasDegBound (k + 1) q

/-- Evaluates a `FieldDiffPoly k` bound at parameters `m, κ, s`, 3-vector `v`, and 2-vector `u`. -/
@[expose] noncomputable def FieldDiffPoly.evalAt {k : ℕ} (W : FieldDiffPoly k) (m κ s : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  MvPolynomial.eval v W.p2 *
    (m ^ (-(k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) +
    MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ s

/-- Zero element of `FieldDiffPoly k`. -/
@[expose] noncomputable def FieldDiffPoly.zero (k : ℕ) : FieldDiffPoly k where
  p2 := 0; q := 0
  hp2 := isNonnegPoly_zero; hq := isNonnegPoly_zero; hdeg := hasDegBound_zero (k + 1)

/-- Sum of two `FieldDiffPoly k` bounds. -/
@[expose] noncomputable def FieldDiffPoly.add {k : ℕ} (A B : FieldDiffPoly k) :
    FieldDiffPoly k where
  p2 := A.p2 + B.p2; q := A.q + B.q
  hp2 := isNonnegPoly_add A.hp2 B.hp2; hq := isNonnegPoly_add A.hq B.hq
  hdeg := hasDegBound_add A.hdeg B.hdeg

noncomputable instance {k : ℕ} : Zero (FieldDiffPoly k) := ⟨FieldDiffPoly.zero k⟩

noncomputable instance {k : ℕ} : Add (FieldDiffPoly k) := ⟨FieldDiffPoly.add⟩

noncomputable instance {k : ℕ} : AddCommMonoid (FieldDiffPoly k) where
  add_assoc a b c := by
    cases a with | mk p₂ q _ _ _ =>
    cases b with | mk p₂' q' _ _ _ =>
    cases c with | mk p₂'' q'' _ _ _ =>
    change FieldDiffPoly.mk (p₂ + p₂' + p₂'') (q + q' + q'') _ _ _ =
      FieldDiffPoly.mk (p₂ + (p₂' + p₂'')) (q + (q' + q'')) _ _ _
    simp only [add_assoc]
  zero_add a := by
    cases a with | mk p₂ q _ _ _ =>
    change FieldDiffPoly.mk (0 + p₂) (0 + q) _ _ _ = FieldDiffPoly.mk p₂ q _ _ _
    simp only [zero_add]
  add_zero a := by
    cases a with | mk p₂ q _ _ _ =>
    change FieldDiffPoly.mk (p₂ + 0) (q + 0) _ _ _ = FieldDiffPoly.mk p₂ q _ _ _
    simp only [add_zero]
  add_comm a b := by
    cases a with | mk p₂ q _ _ _ =>
    cases b with | mk p₂' q' _ _ _ =>
    change FieldDiffPoly.mk (p₂ + p₂') (q + q') _ _ _ =
      FieldDiffPoly.mk (p₂' + p₂) (q' + q) _ _ _
    simp only [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Natural-number scalar multiple of a `FieldDiffPoly k`. -/
@[expose] noncomputable def FieldDiffPoly.smulNat {k : ℕ} (c : ℕ) (A : FieldDiffPoly k) :
    FieldDiffPoly k where
  p2 := MvPolynomial.C (c : ℝ) * A.p2; q := MvPolynomial.C (c : ℝ) * A.q
  hp2 := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hp2
  hq := isNonnegPoly_mul (isNonnegPoly_C (Nat.cast_nonneg c)) A.hq
  hdeg := by simpa using hasDegBound_mul (hasDegBound_C 0 (c : ℝ)) A.hdeg

lemma FieldDiffPoly.evalAt_def {k : ℕ} (W : FieldDiffPoly k) (m κ s : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    W.evalAt m κ s v u =
      MvPolynomial.eval v W.p2 *
        (m ^ (-(k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) +
        MvPolynomial.eval u W.q * errBasis3 (k + 1) m κ s := rfl

lemma FieldDiffPoly.add_def {k : ℕ} (A B : FieldDiffPoly k) :
    A.add B =
      { p2 := A.p2 + B.p2, q := A.q + B.q,
        hp2 := isNonnegPoly_add A.hp2 B.hp2, hq := isNonnegPoly_add A.hq B.hq,
        hdeg := hasDegBound_add A.hdeg B.hdeg } := rfl

lemma FieldDiffPoly.evalAt_add {k : ℕ} (A B : FieldDiffPoly k) (m κ s : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.add B).evalAt m κ s v u = A.evalAt m κ s v u + B.evalAt m κ s v u := by
  simp only [FieldDiffPoly.evalAt, FieldDiffPoly.add, map_add]; ring

lemma FieldDiffPoly.evalAt_smulNat {k : ℕ} (c : ℕ) (A : FieldDiffPoly k) (m κ s : ℝ)
    (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (A.smulNat c).evalAt m κ s v u = (c : ℝ) * A.evalAt m κ s v u := by
  cases A
  simp only [FieldDiffPoly.evalAt, FieldDiffPoly.smulNat, map_mul, MvPolynomial.eval_C]; ring

lemma FieldDiffPoly.evalAt_sum {ι : Type*} (I : Finset ι) {k : ℕ}
    (F : ι → FieldDiffPoly k) (m κ t : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (∑ i ∈ I, F i).evalAt m κ t v u = ∑ i ∈ I, (F i).evalAt m κ t v u := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    change (FieldDiffPoly.zero k).evalAt m κ t v u = 0
    simp [FieldDiffPoly.evalAt, FieldDiffPoly.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change (FieldDiffPoly.add (F a) (∑ x ∈ s, F x)).evalAt m κ t v u = _
    simp only [FieldDiffPoly.evalAt, FieldDiffPoly.add, map_add]; ring

/-- Lifts a `TrigErrPoly k` multiplied by `κ` into a `FieldDiffPoly k`. -/
noncomputable def FieldDiffPoly.ofTrigErrPoly {k : ℕ} (D : TrigErrPoly k) :
    FieldDiffPoly k where
  p2 := D.p1 + MvPolynomial.X 0 * D.p2
  q := D.q
  hp2 := isNonnegPoly_add D.hp1 (isNonnegPoly_mul (isNonnegPoly_X 0) D.hp2)
  hq := D.hq
  hdeg := D.hdeg

lemma FieldDiffPoly.evalAt_ofTrigErrPoly_le {k : ℕ} (D : TrigErrPoly k)
    {N : ℕ} {ν : Fin N → ℝ} {κ m s : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hs : 0 ≤ s)
    {ω₀ : Fin N → ℝ} :
    κ * D.evalAt m κ s ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] ≤
      (FieldDiffPoly.ofTrigErrPoly D).evalAt m κ s
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have h1s : 0 ≤ 1 + s / m := by have := div_nonneg hs hm.le; linarith
  have hDp1 := eval_nonneg_of_isNonnegPoly D.hp1 hv
  have h4ks : 0 ≤ 4 * κ * s := by positivity
  have hexp_le : Real.exp (-s / m) ≤ Real.exp (4 * κ * s - s / m) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hm2 : κ * (m ^ (1 - (k : ℤ)) * κ) = (m * κ) * (m ^ (-(k : ℤ)) * κ) := by
    have heq : 1 - (k : ℤ) = (1 : ℤ) + (-(k : ℤ)) := by omega
    rw [heq, zpow_add₀ hm.ne', zpow_one]; ring
  dsimp [FieldDiffPoly.evalAt, FieldDiffPoly.ofTrigErrPoly, TrigErrPoly.evalAt, errBasis1,
    errBasis2, errBasis3]
  rw [map_add, map_mul, MvPolynomial.eval_X]
  dsimp [v, u] at hDp1 ⊢
  have ht1 : κ * (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 *
        (m ^ (-(k : ℤ)) * (1 + s / m) ^ k * Real.exp (-s / m))) ≤
      MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 *
        (m ^ (-(k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) := by
    calc _ = MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 *
            ((m ^ (-(k : ℤ)) * κ) * (1 + s / m) ^ k * Real.exp (-s / m)) := by ring
      _ ≤ MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 *
            ((m ^ (-(k : ℤ)) * κ) * (1 + s / m) ^ k *
              Real.exp (4 * κ * s - s / m)) := by gcongr
      _ = _ := by ring
  have ht2 : κ * (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 *
        (m ^ (1 - (k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m))) =
      (m * κ) *
        MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 *
        (m ^ (-(k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) := by
    calc _ = MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 *
            (κ * (m ^ (1 - (k : ℤ)) * κ)) * (1 + s / m) ^ k *
            Real.exp (4 * κ * s - s / m) := by ring
      _ = _ := by rw [hm2]; ring
  have ht3 : κ * (MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q *
        (m * κ ^ (k + 1) * Real.exp (4 * κ * s))) =
      MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q * (m * κ ^ (k + 2) * Real.exp (4 * κ * s)) := by
    have hexp : κ * κ ^ (k + 1) = κ ^ (k + 2) := by ring
    calc _ = MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q *
            (m * (κ * κ ^ (k + 1)) * Real.exp (4 * κ * s)) := by ring
      _ = _ := by rw [hexp]
  linarith

/-- Builds a `FieldDiffPoly k` from `κ` times the order-0 phase bound and a first-order factor. -/
noncomputable def FieldDiffPoly.zeroMulFirstOrder (k : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound k R) : FieldDiffPoly k where
  p2 := 0; q := zeroErrRatioPoly * R
  hp2 := isNonnegPoly_zero; hq := isNonnegPoly_mul isNonnegPoly_zeroErrRatioPoly hR
  hdeg := by
    have h1 := hasDegBound_mul hasDegBound_zeroErrRatioPoly hdR
    have heq : 1 + k = k + 1 := by omega
    rwa [heq] at h1

lemma FieldDiffPoly.evalAt_zeroMulFirstOrder_le (k : ℕ) (R : MvPolynomial (Fin 2) ℝ)
    (hR : IsNonnegPoly R) (hdR : HasDegBound k R)
    {N : ℕ} {ν : Fin N → ℝ} {κ m s : ℝ} (hκ : 0 < κ) {ω₀ : Fin N → ℝ} :
    κ * ((MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] zeroErrPoly * Real.exp (4 * κ * s)) *
      (κ ^ k * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R)) ≤
      (FieldDiffPoly.zeroMulFirstOrder k R hR hdR).evalAt m κ s
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  dsimp [FieldDiffPoly.evalAt, FieldDiffPoly.zeroMulFirstOrder, errBasis3]
  rw [eval_zeroErrPoly_eq hκ, map_mul, map_zero, zero_mul, zero_add]
  have hexp : κ * (κ * κ ^ k) = κ ^ (k + 1 + 1) := by ring
  calc _ ≤ MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] zeroErrRatioPoly *
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] R *
          (m * (κ * (κ * κ ^ k)) * Real.exp (4 * κ * s)) := le_of_eq (by ring)
    _ = _ := by rw [hexp]

/-- Builds a `FieldDiffPoly k` from `κ` times a `TwoTermPoly k` and the order-0 phase bound. -/
noncomputable def FieldDiffPoly.zeroMulTwoTerm (k : ℕ) (T : TwoTermPoly k) :
    FieldDiffPoly k where
  p2 := T.a * zeroErrPoly
  q := T.b * zeroErrRatioPoly
  hp2 := isNonnegPoly_mul T.ha isNonnegPoly_zeroErrPoly
  hq := isNonnegPoly_mul T.hb isNonnegPoly_zeroErrRatioPoly
  hdeg := hasDegBound_mul T.hdb hasDegBound_zeroErrRatioPoly

lemma FieldDiffPoly.evalAt_zeroMulTwoTerm_le (k : ℕ) (T : TwoTermPoly k)
    {N : ℕ} {ν : Fin N → ℝ} {κ m s : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hs : 0 ≤ s)
    {ω₀ : Fin N → ℝ} :
    κ * (T.evalAt m κ s ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] *
      (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] zeroErrPoly * Real.exp (4 * κ * s))) ≤
      (FieldDiffPoly.zeroMulTwoTerm k T).evalAt m κ s
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have h1s : 1 ≤ 1 + s / m := by have := div_nonneg hs hm.le; linarith
  have hTa := eval_nonneg_of_isNonnegPoly T.ha hv
  have h0_nn := eval_nonneg_of_isNonnegPoly isNonnegPoly_zeroErrPoly hv
  have hpow : (1 + s / m) ^ (k - 1) ≤ (1 + s / m) ^ k := pow_le_pow_right₀ h1s (by omega)
  have hexp1 : Real.exp (-s / m) * Real.exp (4 * κ * s) = Real.exp (4 * κ * s - s / m) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp [FieldDiffPoly.evalAt, FieldDiffPoly.zeroMulTwoTerm, TwoTermPoly.evalAt_def, errBasis3]
  rw [map_mul, map_mul]
  have ht1 : κ * ((m ^ (-(k : ℤ)) * MvPolynomial.eval v T.a * (1 + s / m) ^ (k - 1) *
        Real.exp (-s / m)) * (MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s))) ≤
      MvPolynomial.eval v T.a * MvPolynomial.eval v zeroErrPoly *
        (m ^ (-(k : ℤ)) * κ * (1 + s / m) ^ k * Real.exp (4 * κ * s - s / m)) := by
    calc _ = MvPolynomial.eval v T.a * MvPolynomial.eval v zeroErrPoly *
            ((m ^ (-(k : ℤ)) * κ) * (1 + s / m) ^ (k - 1) *
              (Real.exp (-s / m) * Real.exp (4 * κ * s))) := by ring
      _ ≤ MvPolynomial.eval v T.a * MvPolynomial.eval v zeroErrPoly *
            ((m ^ (-(k : ℤ)) * κ) * (1 + s / m) ^ k *
              Real.exp (4 * κ * s - s / m)) := by rw [hexp1]; gcongr
      _ = _ := by ring
  have ht2 : κ * ((κ ^ k * MvPolynomial.eval u T.b) *
        (MvPolynomial.eval v zeroErrPoly * Real.exp (4 * κ * s))) =
      MvPolynomial.eval u T.b * MvPolynomial.eval u zeroErrRatioPoly *
        (m * κ ^ (k + 2) * Real.exp (4 * κ * s)) := by
    rw [eval_zeroErrPoly_eq hκ]; ring
  dsimp [v, u] at ht1 ht2
  linarith

/-- Multiplies a `TwoTermPoly r` and `TrigErrPoly d` with an extra factor `κ`. -/
noncomputable def FieldDiffPoly.mulTwoTermKappa {r d : ℕ} (T : TwoTermPoly r)
    (D : TrigErrPoly d) : FieldDiffPoly (d + r) where
  p2 := T.a * D.p1 + MvPolynomial.X 0 * (T.a * D.p2) + shiftEval3 (d + 1) T.a D.q +
    liftPoly r T.b * (D.p1 + MvPolynomial.X 0 * D.p2)
  q := T.b * D.q
  hp2 := isNonnegPoly_add
    (isNonnegPoly_add
      (isNonnegPoly_add (isNonnegPoly_mul T.ha D.hp1)
        (isNonnegPoly_mul (isNonnegPoly_X 0) (isNonnegPoly_mul T.ha D.hp2)))
      (isNonnegPoly_shiftEval3 (d + 1) T.ha D.hq))
    (isNonnegPoly_mul (isNonnegPoly_liftPoly r T.hb)
      (isNonnegPoly_add D.hp1 (isNonnegPoly_mul (isNonnegPoly_X 0) D.hp2)))
  hq := isNonnegPoly_mul T.hb D.hq
  hdeg := by
    have h1 := hasDegBound_mul T.hdb D.hdeg
    have heq : r + (d + 1) = d + r + 1 := by omega
    rwa [heq] at h1

lemma FieldDiffPoly.evalAt_mulTwoTermKappa_le {r d : ℕ} (T : TwoTermPoly r)
    (D : TrigErrPoly d) {N : ℕ} {ν : Fin N → ℝ} {κ m s : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hs : 0 ≤ s) {ω₀ : Fin N → ℝ} :
    κ * (T.evalAt m κ s ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] *
      D.evalAt m κ s ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ]) ≤
      (FieldDiffPoly.mulTwoTermKappa T D).evalAt m κ s
        ![m * κ, m * ‖ν‖, m * ‖ω₀‖] ![‖ω₀‖ / κ, ‖ν‖ / κ] := by
  let v : Fin 3 → ℝ := ![m * κ, m * ‖ν‖, m * ‖ω₀‖]
  let u : Fin 2 → ℝ := ![‖ω₀‖ / κ, ‖ν‖ / κ]
  have hv := vec3_nonneg hm.le hκ.le (norm_nonneg ν) (norm_nonneg ω₀)
  have hu := vec2_nonneg hκ.le (norm_nonneg ω₀) (norm_nonneg ν)
  have h1s : 1 ≤ 1 + s / m := by have := div_nonneg hs hm.le; linarith
  have hexp1 : Real.exp (-s / m) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
  have hTa := eval_nonneg_of_isNonnegPoly T.ha hv
  have hDp1 := eval_nonneg_of_isNonnegPoly D.hp1 hv
  have hDp2 := eval_nonneg_of_isNonnegPoly D.hp2 hv
  have hDq := eval_nonneg_of_isNonnegPoly D.hq hu
  have h4ks : 0 ≤ 4 * κ * s := by positivity
  have h1 : κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + s / m) ^ (r - 1) *
        Real.exp (-s / m)) * (MvPolynomial.eval v D.p1 * errBasis1 d m s)) ≤
      MvPolynomial.eval v (T.a * D.p1) *
        (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
          Real.exp (4 * κ * s - s / m)) := by
    dsimp [errBasis1]; rw [map_mul]
    have hm_exp : κ * (m ^ (-(r : ℤ)) * m ^ (-(d : ℤ))) =
        m ^ (-((d + r : ℕ) : ℤ)) * κ := by
      rw [← zpow_add₀ hm.ne', mul_comm]; congr 1; congr 1; omega
    have hpow : (1 + s / m) ^ ((r - 1) + d) ≤ (1 + s / m) ^ (d + r) :=
      pow_le_pow_right₀ h1s (by omega)
    have hexp : Real.exp (-s / m) * Real.exp (-s / m) ≤ Real.exp (4 * κ * s - s / m) := by
      calc Real.exp (-s / m) * Real.exp (-s / m) ≤ 1 * Real.exp (-s / m) :=
            mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
        _ = Real.exp (-s / m) := one_mul _
        _ ≤ Real.exp (4 * κ * s - s / m) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    calc _ = (κ * (m ^ (-(r : ℤ)) * m ^ (-(d : ℤ)))) *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v D.p1) *
            (1 + s / m) ^ ((r - 1) + d) * (Real.exp (-s / m) * Real.exp (-s / m)) := by
          rw [pow_add]; ring
      _ ≤ (m ^ (-((d + r : ℕ) : ℤ)) * κ) *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v D.p1) *
            (1 + s / m) ^ (d + r) * Real.exp (4 * κ * s - s / m) := by rw [hm_exp]; gcongr
      _ = MvPolynomial.eval v T.a * MvPolynomial.eval v D.p1 *
            (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
              Real.exp (4 * κ * s - s / m)) := by ring
  have h2 : κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + s / m) ^ (r - 1) *
        Real.exp (-s / m)) * (MvPolynomial.eval v D.p2 * errBasis2 d m κ s)) ≤
      MvPolynomial.eval v (MvPolynomial.X 0 * (T.a * D.p2)) *
        (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
          Real.exp (4 * κ * s - s / m)) := by
    dsimp [errBasis2]; rw [map_mul, map_mul, MvPolynomial.eval_X]
    have hv0 : v 0 = m * κ := rfl; rw [hv0]
    have hm_exp : κ * (m ^ (-(r : ℤ)) * (m ^ (1 - (d : ℤ)) * κ)) =
        (m * κ) * (m ^ (-((d + r : ℕ) : ℤ)) * κ) := by
      have heq : -(r : ℤ) + (1 - (d : ℤ)) = (1 : ℤ) + (-((d + r : ℕ) : ℤ)) := by omega
      calc κ * (m ^ (-(r : ℤ)) * (m ^ (1 - (d : ℤ)) * κ))
          = (m ^ (-(r : ℤ)) * m ^ (1 - (d : ℤ))) * (κ * κ) := by ring
        _ = m ^ ((1 : ℤ) + (-((d + r : ℕ) : ℤ))) * (κ * κ) := by
            rw [← zpow_add₀ hm.ne', heq]
        _ = (m * κ) * (m ^ (-((d + r : ℕ) : ℤ)) * κ) := by
            rw [zpow_add₀ hm.ne', zpow_one]; ring
    have hpow : (1 + s / m) ^ ((r - 1) + d) ≤ (1 + s / m) ^ (d + r) :=
      pow_le_pow_right₀ h1s (by omega)
    have hexp : Real.exp (-s / m) * Real.exp (4 * κ * s - s / m) ≤ Real.exp (4 * κ * s - s / m) :=
      mul_le_of_le_one_left (Real.exp_pos _).le hexp1
    calc _ = (κ * (m ^ (-(r : ℤ)) * (m ^ (1 - (d : ℤ)) * κ))) *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v D.p2) *
            (1 + s / m) ^ ((r - 1) + d) * (Real.exp (-s / m) * Real.exp (4 * κ * s - s / m)) := by
          rw [pow_add]; ring
      _ ≤ ((m * κ) * (m ^ (-((d + r : ℕ) : ℤ)) * κ)) *
            (MvPolynomial.eval v T.a * MvPolynomial.eval v D.p2) *
            (1 + s / m) ^ (d + r) * Real.exp (4 * κ * s - s / m) := by rw [hm_exp]; gcongr
      _ = m * κ * (MvPolynomial.eval v T.a * MvPolynomial.eval v D.p2) *
            (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
              Real.exp (4 * κ * s - s / m)) := by ring
  have h3 : κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval v T.a * (1 + s / m) ^ (r - 1) *
        Real.exp (-s / m)) * (MvPolynomial.eval u D.q * errBasis3 d m κ s)) ≤
      MvPolynomial.eval v (shiftEval3 (d + 1) T.a D.q) *
        (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
          Real.exp (4 * κ * s - s / m)) := by
    dsimp [errBasis3]; rw [eval_shiftEval3 hκ (d + 1) T.ha0 D.hdeg]
    have hpow : (1 + s / m) ^ (r - 1) ≤ (1 + s / m) ^ (d + r) := pow_le_pow_right₀ h1s (by omega)
    have hexp : Real.exp (-s / m) * Real.exp (4 * κ * s) ≤ Real.exp (4 * κ * s - s / m) :=
      le_of_eq (by rw [← Real.exp_add]; congr 1; ring)
    have hm_exp : κ * (m ^ (-(r : ℤ)) * m * κ ^ (d + 1)) =
        (m * κ) ^ (d + 1) * (m ^ (-((d + r : ℕ) : ℤ)) * κ) := by
      rw [mul_pow, ← zpow_natCast m (d + 1)]
      have heq : -(r : ℤ) + (1 : ℤ) = ((d + 1 : ℕ) : ℤ) + (-((d + r : ℕ) : ℤ)) := by omega
      calc κ * (m ^ (-(r : ℤ)) * m * κ ^ (d + 1))
          = (m ^ (-(r : ℤ)) * m ^ (1 : ℤ)) * (κ * κ ^ (d + 1)) := by rw [zpow_one]; ring
        _ = m ^ (((d + 1 : ℕ) : ℤ) + (-((d + r : ℕ) : ℤ))) * κ ^ (d + 2) := by
            rw [← zpow_add₀ hm.ne', heq, ← pow_succ']
        _ = m ^ ((d + 1 : ℕ) : ℤ) * κ ^ (d + 1) * (m ^ (-((d + r : ℕ) : ℤ)) * κ) := by
            rw [zpow_add₀ hm.ne', pow_succ]; ring
    calc _ = (κ * (m ^ (-(r : ℤ)) * m * κ ^ (d + 1))) * MvPolynomial.eval v T.a *
            MvPolynomial.eval u D.q * (1 + s / m) ^ (r - 1) *
            (Real.exp (-s / m) * Real.exp (4 * κ * s)) := by ring
      _ ≤ ((m * κ) ^ (d + 1) * (m ^ (-((d + r : ℕ) : ℤ)) * κ)) *
            MvPolynomial.eval v T.a * MvPolynomial.eval u D.q *
            (1 + s / m) ^ (d + r) * Real.exp (4 * κ * s - s / m) := by rw [hm_exp]; gcongr
      _ = MvPolynomial.eval v T.a * ((m * κ) ^ (d + 1) * MvPolynomial.eval u D.q) *
            (m ^ (-((d + r : ℕ) : ℤ)) * κ * (1 + s / m) ^ (d + r) *
              Real.exp (4 * κ * s - s / m)) := by ring
  have h4 := FieldDiffPoly.evalAt_ofTrigErrPoly_le (D.mulFirstOrder r T.b T.hb T.hdb)
    hκ hm hs (ν := ν) (ω₀ := ω₀)
  have h4' := D.evalAt_mulFirstOrder_le r T.b T.hb T.hdb hκ hm hs (ν := ν) (ω₀ := ω₀)
  have h4_comb : κ * ((κ ^ r * MvPolynomial.eval u T.b) * D.evalAt m κ s v u) ≤
      (FieldDiffPoly.ofTrigErrPoly (D.mulFirstOrder r T.b T.hb T.hdb)).evalAt m κ s v u :=
    (mul_le_mul_of_nonneg_left h4' hκ.le).trans h4
  dsimp [FieldDiffPoly.evalAt, FieldDiffPoly.mulTwoTermKappa, FieldDiffPoly.ofTrigErrPoly,
    TrigErrPoly.evalAt, TrigErrPoly.mulFirstOrder, TwoTermPoly.evalAt_def] at h1 h2 h3 h4_comb ⊢
  dsimp [v, u] at h1 h2 h3 h4_comb
  simp only [map_add] at h4_comb ⊢
  have hdist :
      κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] T.a *
        (1 + s / m) ^ (r - 1) * Real.exp (-s / m) +
        κ ^ r * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] T.b) *
        (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 * errBasis1 d m s +
          MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 * errBasis2 d m κ s +
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q * errBasis3 d m κ s)) =
      κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] T.a *
        (1 + s / m) ^ (r - 1) * Real.exp (-s / m)) *
        (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 * errBasis1 d m s)) +
      κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] T.a *
        (1 + s / m) ^ (r - 1) * Real.exp (-s / m)) *
        (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 * errBasis2 d m κ s)) +
      κ * ((m ^ (-(r : ℤ)) * MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] T.a *
        (1 + s / m) ^ (r - 1) * Real.exp (-s / m)) *
        (MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q * errBasis3 d m κ s)) +
      κ * ((κ ^ r * MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] T.b) *
        (MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p1 * errBasis1 d m s +
          MvPolynomial.eval ![m * κ, m * ‖ν‖, m * ‖ω₀‖] D.p2 * errBasis2 d m κ s +
          MvPolynomial.eval ![‖ω₀‖ / κ, ‖ν‖ / κ] D.q * errBasis3 d m κ s)) := by ring
  rw [hdist]
  conv_rhs =>
    rw [mul_add, map_add, mul_comm (liftPoly r T.b) (MvPolynomial.X 0 * D.p2),
      mul_assoc (MvPolynomial.X 0) D.p2 (liftPoly r T.b), mul_comm D.p2 (liftPoly r T.b)]
  linarith

/-- Re-indexes the degree bound of a `FieldDiffPoly` along an equality `k₁ = k₂`. -/
noncomputable def FieldDiffPoly.cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (W : FieldDiffPoly k₁) :
    FieldDiffPoly k₂ where
  p2 := W.p2; q := W.q; hp2 := W.hp2; hq := W.hq; hdeg := h ▸ W.hdeg

lemma FieldDiffPoly.evalAt_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (W : FieldDiffPoly k₁)
    (m κ s : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (W.cast h).evalAt m κ s v u = W.evalAt m κ s v u := by subst h; cases W; rfl

/-- Partial sum `∑ r ∈ range n, f r` in `FieldDiffPoly k`. -/
noncomputable def FieldDiffPoly.sumRange (k : ℕ) (f : ℕ → FieldDiffPoly k) :
    ℕ → FieldDiffPoly k
  | 0 => FieldDiffPoly.zero k
  | n + 1 => (FieldDiffPoly.sumRange k f n).add (f n)

lemma FieldDiffPoly.evalAt_sumRange (k : ℕ) (f : ℕ → FieldDiffPoly k) (n : ℕ)
    (m κ s : ℝ) (v : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    (FieldDiffPoly.sumRange k f n).evalAt m κ s v u =
      ∑ r ∈ Finset.range n, (f r).evalAt m κ s v u := by
  induction n with
  | zero => simp [FieldDiffPoly.sumRange, FieldDiffPoly.evalAt, FieldDiffPoly.zero]
  | succ n ih =>
    rw [FieldDiffPoly.sumRange, FieldDiffPoly.evalAt_add, ih, Finset.sum_range_succ]

end HigherDerivError

end Papers.arxiv_2605_01695
