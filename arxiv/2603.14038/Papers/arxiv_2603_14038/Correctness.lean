module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srihari Nanniyur, Siddhartha Jayanti,
   "Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points",
   arXiv:2603.14038, https://arxiv.org/abs/2603.14038. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2603_14038.Defs
public import Papers.arxiv_2603_14038.Termination

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Generalized Toom-Cook Multiplication Algorithm and Correctness Proof

This module formalizes the recursive generalized Toom-Cook multiplication algorithm `toomCook`
(`toomk` in §4.1.1), the correctness of rational Vandermonde polynomial interpolation (§2), and
the main correctness theorem (§4.3) of Srihari Nanniyur and Siddhartha Jayanti,
*Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points* (`arXiv:2603.14038`).

## Main definitions

- `polyOfVec`: converts a coefficient vector `coeffs : Vector ℕ n` into a polynomial over `ℚ`.
- `toomCook`: the terminating recursive Toom-Cook algorithm for arbitrary `1 < base`,
  `1 < kx`, `1 < ky`, signed operands `x, y : ℤ`, and `kx + ky - 1` distinct integer evaluation
  points (`toomk` in §4.1.1).

## Main results

- `vandermondeInterpolate_mul_coeffs`: for distinct integer evaluation points, Vandermonde
  interpolation `V⁻¹ *ᵥ w` recovers the exact `kx + ky - 1` coefficients of `p * q` (§2).
- `evalVecPolyRat_vandermondeInterpolate_mul`: evaluating the interpolated product polynomial at
  `B` returns `x * y` for natural-number operands (§2).
- `toomCook_correctness`: **Theorem 2** (`toomk_correctness` in §4.3),
  `toomCook base kx ky hBase hk x y points hInj = ((x * y : ℤ) : ℚ)`.
- `toomCook_correctness_mul` and `toomCook_num_and_den`: equality with `(x : ℚ) * (y : ℚ)` and
  integrality of the rational output (§4.1.1, §4.3).
-/

public section

namespace Papers.arxiv_2603_14038

/-! ### Polynomial representation and Vandermonde interpolation correctness (§2) -/

/-- The polynomial over `ℚ` whose coefficients are given by `coeffs : Vector ℕ n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def polyOfVec {n : ℕ} (coeffs : Vector ℕ n) : Polynomial ℚ :=
  ∑ j : Fin n, Polynomial.C (coeffs.get j : ℚ) * Polynomial.X ^ j.val

/-- Evaluating `polyOfVec coeffs` at `(u : ℚ)` agrees with `(evalVecPoly coeffs u : ℚ)`. -/
theorem eval_polyOfVec {n : ℕ} (coeffs : Vector ℕ n) (u : ℤ) :
    (polyOfVec coeffs).eval (u : ℚ) = (evalVecPoly coeffs u : ℚ) := by
  unfold polyOfVec
  rw [evalVecPoly_cast_rat]
  change (Polynomial.evalRingHom (u : ℚ))
      (∑ j : Fin n, Polynomial.C (coeffs.get j : ℚ) * Polynomial.X ^ j.val) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Coefficient of a `Finset` sum of polynomials equals the sum of the coefficients. -/
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Every coefficient of `polyOfVec coeffs` at degree `m ≥ n` vanishes. -/
private theorem coeff_polyOfVec_eq_zero_of_le {n : ℕ} (coeffs : Vector ℕ n) {m : ℕ} (hm : n ≤ m) :
    (polyOfVec coeffs).coeff m = 0 := by
  unfold polyOfVec
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hNe : m ≠ j.val := by omega
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hNe, ↓reduceIte, mul_zero]

/-- Every coefficient of `polyOfVec pCoeffs * polyOfVec qCoeffs` at degree `m ≥ kx + ky - 1`
vanishes whenever `0 < kx` and `0 < ky`. -/
private theorem coeff_mul_polyOfVec_eq_zero_of_le {kx ky : ℕ} (hkx : 0 < kx) (hky : 0 < ky)
    (pCoeffs : Vector ℕ kx) (qCoeffs : Vector ℕ ky) {m : ℕ} (hm : kx + ky - 1 ≤ m) :
    (polyOfVec pCoeffs * polyOfVec qCoeffs).coeff m = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hSum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  by_cases h1 : kx ≤ ab.1
  · rw [coeff_polyOfVec_eq_zero_of_le pCoeffs h1, zero_mul]
  · have h2 : ky ≤ ab.2 := by omega
    rw [coeff_polyOfVec_eq_zero_of_le qCoeffs h2, mul_zero]

/-- Evaluating the `(kx + ky - 1)`-coefficient vector of `polyOfVec pCoeffs * polyOfVec qCoeffs`
at `u : ℚ` agrees with `(polyOfVec pCoeffs).eval u * (polyOfVec qCoeffs).eval u`. -/
private theorem evalVecPolyRat_coeff_mul_polyOfVec {kx ky : ℕ} (hkx : 0 < kx) (hky : 0 < ky)
    (pCoeffs : Vector ℕ kx) (qCoeffs : Vector ℕ ky) (u : ℚ) :
    evalVecPolyRat
        (fun j : Fin (kx + ky - 1) ↦ (polyOfVec pCoeffs * polyOfVec qCoeffs).coeff j.val) u =
      (polyOfVec pCoeffs).eval u * (polyOfVec qCoeffs).eval u := by
  let h : Polynomial ℚ := polyOfVec pCoeffs * polyOfVec qCoeffs
  have hDeg : h.natDegree < kx + ky - 1 := by
    by_cases hZero : h = 0
    · rw [hZero, Polynomial.natDegree_zero]
      omega
    · by_contra hGe
      have hCoeff : h.leadingCoeff = 0 :=
        coeff_mul_polyOfVec_eq_zero_of_le hkx hky pCoeffs qCoeffs (not_lt.mp hGe)
      exact Polynomial.leadingCoeff_ne_zero.mpr hZero hCoeff
  rw [evalVecPolyRat_comp_val (fun j ↦ h.coeff j) u,
    ← Polynomial.eval_eq_sum_range' hDeg u, Polynomial.eval_mul]

/-- **Vandermonde Interpolation Correctness** (§2): given distinct integer evaluation points
`points : Vector ℤ (kx + ky - 1)` with `0 < kx` and `0 < ky`, multiplying the pointwise product
evaluations `p(v_i) * q(v_i)` by `V⁻¹` recovers the exact coefficient vector of `p * q`. -/
theorem vandermondeInterpolate_mul_coeffs {kx ky : ℕ} (hkx : 0 < kx) (hky : 0 < ky)
    (pCoeffs : Vector ℕ kx) (qCoeffs : Vector ℕ ky)
    (points : Vector ℤ (kx + ky - 1)) (hInj : Function.Injective points.get) :
    vandermondeInterpolate kx ky
        (fun i ↦ (points.get i : ℚ))
        (fun i ↦ (evalVecPoly pCoeffs (points.get i) : ℚ) *
          (evalVecPoly qCoeffs (points.get i) : ℚ)) =
      fun j : Fin (kx + ky - 1) ↦ (polyOfVec pCoeffs * polyOfVec qCoeffs).coeff j.val := by
  let pointsQ : Fin (kx + ky - 1) → ℚ := fun i ↦ (points.get i : ℚ)
  let r : Fin (kx + ky - 1) → ℚ :=
    fun j ↦ (polyOfVec pCoeffs * polyOfVec qCoeffs).coeff j.val
  have hInjQ : Function.Injective pointsQ := Int.cast_injective.comp hInj
  have hMulVec : Matrix.mulVec (Matrix.vandermonde pointsQ) r =
      fun i ↦ (evalVecPoly pCoeffs (points.get i) : ℚ) *
        (evalVecPoly qCoeffs (points.get i) : ℚ) := by
    funext i
    calc
      Matrix.mulVec (Matrix.vandermonde pointsQ) r i
          = ∑ j : Fin (kx + ky - 1), pointsQ i ^ j.val * r j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
      _ = ∑ j : Fin (kx + ky - 1), r j * pointsQ i ^ j.val := by
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = (polyOfVec pCoeffs).eval (pointsQ i) * (polyOfVec qCoeffs).eval (pointsQ i) :=
        evalVecPolyRat_coeff_mul_polyOfVec hkx hky pCoeffs qCoeffs (pointsQ i)
      _ = (evalVecPoly pCoeffs (points.get i) : ℚ) *
            (evalVecPoly qCoeffs (points.get i) : ℚ) := by
        rw [eval_polyOfVec, eval_polyOfVec]
  rw [← hMulVec]
  exact vandermondeInterpolate_vandermonde_mulVec hInjQ r

/-- Evaluating the Vandermonde-interpolated product polynomial at the splitting base `B`
recovers `(x : ℚ) * (y : ℚ)` for `x, y : ℕ` (§2). -/
theorem evalVecPolyRat_vandermondeInterpolate_mul {base kx ky : ℕ}
    (hBase : 1 < base) (hkx : 0 < kx) (hky : 0 < ky) (x y : ℕ)
    (points : Vector ℤ (kx + ky - 1)) (hInj : Function.Injective points.get) :
    let B : ℕ := splitBase kx ky base x y
    let pCoeffs := splitCoeffs kx ky kx base x y x
    let qCoeffs := splitCoeffs kx ky ky base x y y
    evalVecPolyRat
        (vandermondeInterpolate kx ky
          (fun i ↦ (points.get i : ℚ))
          (fun i ↦ (evalVecPoly pCoeffs (points.get i) : ℚ) *
            (evalVecPoly qCoeffs (points.get i) : ℚ)))
        (B : ℚ) =
      (x : ℚ) * (y : ℚ) := by
  intro B pCoeffs qCoeffs
  rw [vandermondeInterpolate_mul_coeffs hkx hky pCoeffs qCoeffs points hInj]
  have hEval := evalVecPolyRat_coeff_mul_polyOfVec hkx hky pCoeffs qCoeffs ((B : ℤ) : ℚ)
  rw [Int.cast_natCast] at hEval
  rw [hEval]
  have hp : (polyOfVec pCoeffs).eval ((B : ℤ) : ℚ) = (x : ℚ) := by
    rw [eval_polyOfVec pCoeffs (B : ℤ), evalVecPoly_splitCoeffs_left hBase hkx ky x y,
      Int.cast_natCast]
  have hq : (polyOfVec qCoeffs).eval ((B : ℤ) : ℚ) = (y : ℚ) := by
    rw [eval_polyOfVec qCoeffs (B : ℤ), evalVecPoly_splitCoeffs_right hBase hky kx x y,
      Int.cast_natCast]
  simpa only [Int.cast_natCast] using congrArg₂ (· * ·) hp hq

/-! ### Recursive generalized Toom-Cook algorithm (§4.1.1) -/

/-- Sign-restoration helper: multiplying `|a| * |b|` and negating iff exactly one of `a, b` is
negative equals `(a : ℚ) * (b : ℚ)` for all `a, b : ℤ`. -/
private theorem signed_natAbs_mul (a b : ℤ) :
    (if xor (decide (a < 0)) (decide (b < 0)) then -((a.natAbs : ℚ) * (b.natAbs : ℚ))
      else (a.natAbs : ℚ) * (b.natAbs : ℚ)) = (a : ℚ) * (b : ℚ) := by
  have hNeg (z : ℤ) (hz : z < 0) : (z.natAbs : ℚ) = -(z : ℚ) := by
    have hZ : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
    have hQ := congrArg (Int.cast (R := ℚ)) hZ
    simpa only [Int.cast_natCast, Int.cast_neg] using hQ
  have hNonneg (z : ℤ) (hz : ¬ z < 0) : (z.natAbs : ℚ) = (z : ℚ) := by
    have hZ : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (not_lt.mp hz)
    have hQ := congrArg (Int.cast (R := ℚ)) hZ
    simpa only [Int.cast_natCast] using hQ
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
      hNeg a ha, hNeg b hb]
    ring
  · simp only [ha, hb, decide_true, decide_false, Bool.xor_false, ↓reduceIte,
      hNeg a ha, hNonneg b hb]
    ring
  · simp only [ha, hb, decide_false, decide_true, Bool.false_xor, ↓reduceIte,
      hNonneg a ha, hNeg b hb]
    ring
  · simp only [ha, hb, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte,
      hNonneg a ha, hNonneg b hb]

/-- Generalized Toom-Cook multiplication algorithm (`toomk` in §4.1.1 of `arXiv:2603.14038`).
Switches to direct multiplication whenever `problemSize base x y ≤ baseCaseThreshold`, and
otherwise splits `|x|, |y|` into `kx, ky` base-`B` chunks, recursively multiplies the evaluations
at the `kx + ky - 1` distinct integer nodes `points`, interpolates over `ℚ` via the inverse
Vandermonde matrix, evaluates at `B`, and restores the product sign. -/
@[expose, nolint defsWithUnderscore]
noncomputable def toomCook
    (base kx ky : ℕ)
    (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1))
    (hInj : Function.Injective points.get) : ℚ :=
  if (problemSize base x y : ℚ) ≤ baseCaseThreshold base kx ky points then
    (x : ℚ) * (y : ℚ)
  else
    let xAbs : ℕ := x.natAbs
    let yAbs : ℕ := y.natAbs
    let B : ℕ := splitBase kx ky base xAbs yAbs
    let pCoeffs := splitCoeffs kx ky kx base xAbs yAbs xAbs
    let qCoeffs := splitCoeffs kx ky ky base xAbs yAbs yAbs
    let evaluatedPQ : Fin (kx + ky - 1) → ℚ := fun i ↦
      let a : ℤ := evalVecPoly pCoeffs (points.get i)
      let b : ℤ := evalVecPoly qCoeffs (points.get i)
      let absProd : ℚ :=
        toomCook base kx ky hBase hk (a.natAbs : ℤ) (b.natAbs : ℤ) points hInj
      if xor (decide (a < 0)) (decide (b < 0)) then -absProd else absProd
    let pointsQ : Fin (kx + ky - 1) → ℚ := fun i ↦ (points.get i : ℚ)
    let r := vandermondeInterpolate kx ky pointsQ evaluatedPQ
    let absProd : ℚ := evalVecPolyRat r (B : ℚ)
    if xor (decide (x < 0)) (decide (y < 0)) then -absProd else absProd
termination_by problemSize base x y
decreasing_by
  have hGt : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points := not_le.mp ‹_›
  have hDec := decrease_property kx ky base hBase hk x y points i hGt
  simpa only [problemSize_natAbs, problemSize_abs] using hDec

/-- Base-case equation for `toomCook`: when `P_{x,y} ≤ θ`,
`toomCook` returns `(x : ℚ) * (y : ℚ)`. -/
theorem toomCook_of_le_threshold (base kx ky : ℕ) (hBase : 1 < base) (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ) (points : Vector ℤ (kx + ky - 1)) (hInj : Function.Injective points.get)
    (hLe : (problemSize base x y : ℚ) ≤ baseCaseThreshold base kx ky points) :
    toomCook base kx ky hBase hk x y points hInj = (x : ℚ) * (y : ℚ) := by
  rw [toomCook]
  simp only [hLe, ↓reduceIte]

/-! ### Correctness theorem (§4.3) -/

/-- **Theorem 2** (`toomk_correctness` in §4.3): for any base `1 < base`, split sizes
`1 < kx` and `1 < ky`, arbitrary signed integers `x, y : ℤ`, and `kx + ky - 1` distinct integer
evaluation points `points`, `toomCook` returns `(x : ℚ) * (y : ℚ)`. -/
theorem toomCook_correctness_mul
    (base kx ky : ℕ)
    (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1))
    (hInj : Function.Injective points.get) :
    toomCook base kx ky hBase hk x y points hInj = (x : ℚ) * (y : ℚ) := by
  suffices hMain : ∀ n : ℕ, ∀ x y : ℤ, problemSize base x y = n →
      toomCook base kx ky hBase hk x y points hInj = (x : ℚ) * (y : ℚ) from
    hMain (problemSize base x y) x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hSize
    rw [toomCook]
    by_cases hLe : (problemSize base x y : ℚ) ≤ baseCaseThreshold base kx ky points
    · simp only [hLe, ↓reduceIte]
    · simp only [hLe, ↓reduceIte]
      have hGt : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points := not_le.mp hLe
      let pCoeffs := splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs
      let qCoeffs := splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs
      have hEvalEq :
          (fun i : Fin (kx + ky - 1) ↦
            let a : ℤ := evalVecPoly pCoeffs (points.get i)
            let b : ℤ := evalVecPoly qCoeffs (points.get i)
            let absProd : ℚ :=
              toomCook base kx ky hBase hk (a.natAbs : ℤ) (b.natAbs : ℤ) points hInj
            if xor (decide (a < 0)) (decide (b < 0)) then -absProd else absProd) =
          fun i : Fin (kx + ky - 1) ↦
            (evalVecPoly pCoeffs (points.get i) : ℚ) *
              (evalVecPoly qCoeffs (points.get i) : ℚ) := by
        funext i
        dsimp only
        set a : ℤ := evalVecPoly pCoeffs (points.get i)
        set b : ℤ := evalVecPoly qCoeffs (points.get i)
        have hDec : problemSize base (a.natAbs : ℤ) (b.natAbs : ℤ) < n := by
          rw [← hSize]
          have hStep := decrease_property kx ky base hBase hk x y points i hGt
          simpa only [problemSize_natAbs, problemSize_abs, pCoeffs, qCoeffs, a, b] using hStep
        rw [ih _ hDec (a.natAbs : ℤ) (b.natAbs : ℤ) rfl, Int.cast_natCast, Int.cast_natCast]
        exact signed_natAbs_mul a b
      change
        (if xor (decide (x < 0)) (decide (y < 0)) then
          -evalVecPolyRat
            (vandermondeInterpolate kx ky (fun i ↦ (points.get i : ℚ))
              (fun i ↦
                let a : ℤ := evalVecPoly pCoeffs (points.get i)
                let b : ℤ := evalVecPoly qCoeffs (points.get i)
                let absProd : ℚ :=
                  toomCook base kx ky hBase hk (a.natAbs : ℤ) (b.natAbs : ℤ) points hInj
                if xor (decide (a < 0)) (decide (b < 0)) then -absProd else absProd))
            (splitBase kx ky base x.natAbs y.natAbs : ℚ)
        else
          evalVecPolyRat
            (vandermondeInterpolate kx ky (fun i ↦ (points.get i : ℚ))
              (fun i ↦
                let a : ℤ := evalVecPoly pCoeffs (points.get i)
                let b : ℤ := evalVecPoly qCoeffs (points.get i)
                let absProd : ℚ :=
                  toomCook base kx ky hBase hk (a.natAbs : ℤ) (b.natAbs : ℤ) points hInj
                if xor (decide (a < 0)) (decide (b < 0)) then -absProd else absProd))
            (splitBase kx ky base x.natAbs y.natAbs : ℚ)) =
        (x : ℚ) * (y : ℚ)
      rw [hEvalEq]
      have hInterp := evalVecPolyRat_vandermondeInterpolate_mul hBase
        (by omega : 0 < kx) (by omega : 0 < ky) x.natAbs y.natAbs points hInj
      dsimp only at hInterp
      rw [hInterp]
      exact signed_natAbs_mul x y

/-- **Theorem 2** (`toomk_correctness` in §4.3): `toomCook` returns the exact integer product
`x * y : ℤ` cast to `ℚ`. -/
theorem toomCook_correctness
    (base kx ky : ℕ)
    (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1))
    (hInj : Function.Injective points.get) :
    toomCook base kx ky hBase hk x y points hInj = ((x * y : ℤ) : ℚ) := by
  rw [toomCook_correctness_mul, Int.cast_mul]

/-- Integrality of the rational return value (§4.1.1, §4.3): the output of `toomCook` has
numerator `x * y` and denominator `1`. -/
theorem toomCook_num_and_den
    (base kx ky : ℕ)
    (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1))
    (hInj : Function.Injective points.get) :
    (toomCook base kx ky hBase hk x y points hInj).num = x * y ∧
      (toomCook base kx ky hBase hk x y points hInj).den = 1 := by
  rw [toomCook_correctness]
  exact ⟨Rat.num_intCast (x * y), Rat.den_intCast (x * y)⟩

end Papers.arxiv_2603_14038

end
