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

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2603_14038.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-Case Threshold Derivation and Termination Bounds for Toom-Cook

This module formalizes Sections 3.2, 3.3, and 4.2 of Srihari Nanniyur and Siddhartha Jayanti,
*Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points* (`arXiv:2603.14038`).

## Main definitions

- `depthSubproblems`: the finite list of operand pairs `(x', y')` generated at recursion depth `n`
  when Toom-Cook splitting is iterated without a base-case cutoff (§3.2.3).
- `depthMaxProblemSize`: the maximum problem size `P_n` among all subproblems at recursion depth
  `n` (§3.2.3).

## Main results

- `piece_digitCount_le_splitExponent`: **Lemma 1** (`piece_i_bound`, `main.tex:529-536`),
  `∀ e ∈ splitCoeffs ..., δ_b(e) ≤ i_{x,y}`.
- `evalVecPoly_digitCount_le_of_coeff_bound`: general polynomial-evaluation bound for any chunk
  splitting whose coefficients satisfy `δ_b(s_j) ≤ P / k_min + 1` (§2 remark).
- `eval_bound_x`: **Lemma 2** (`eval_bound_x`, `main.tex:540-553`),
  `∀ p ∈ points, δ_b(p(v_i)) ≤ P / k_min + C`.
- `eval_bound_y`: **Lemma 3** (`eval_bound_y`, `main.tex:555-568`),
  `∀ p ∈ points, δ_b(q(v_i)) ≤ P / k_min + C`.
- `nextProblemSize_le_nextSizeBound` and `nextProblemSize_le_rat`: Equation (10),
  `P'_{x,y} ≤ P_{x,y} / k_min + C`.
- `recurrence_bound_real`, `recurrence_bound_tendsto_threshold`, and
  `depthMaxProblemSize_limsup_le_threshold`: depth-`n` closed-form upper bound
  `P_n ≤ P_0 / k_min^n + ∑_{j=0}^{n-1} C / k_min^j` and asymptotic bound
  `limsup_{n → ∞} P_n ≤ θ` (§3.2.3).
- `decrease_property_aux` and `decrease_property_aux_rat`: **Lemma 4** (`decrease_property_aux`,
  `main.tex:572-585`), `P > θ → P / k_min + C < P`.
- `nextProblemSize_lt_of_gt_threshold`: **Theorem 1** (`main.tex:354-384`), `P > θ → P' < P`.
- `decrease_property`: **Lemma 5** (`decrease_property`, `main.tex:587-604`), strict pointwise
  subproblem-size decrease above `θ`.
-/

public section

namespace Papers.arxiv_2603_14038

/-! ### Lemma 1: Digit-count bound on split pieces -/

/-- **Lemma 1** (`piece_i_bound`, `main.tex:529-536` in §4.2): every entry `e` of the base-`B`
digit vector `splitCoeffs kx ky kz base x y z` has base-`base` digit count at most
`splitExponent kx ky base x y`. -/
theorem piece_digitCount_le_splitExponent (kx ky kz base : ℕ) (hBase : 1 < base) (x y z : ℕ) :
    ∀ e ∈ splitCoeffs kx ky kz base x y z,
      digitCount base e ≤ splitExponent kx ky base x y := by
  intro e he
  rcases mem_splitCoeffs_iff.mp he with ⟨j, rfl⟩
  rw [digitCount_le_splitExponent_iff hBase, Int.natAbs_natCast]
  exact Nat.mod_lt _ (splitBase_pos hBase kx ky x y)

/-! ### Polynomial-evaluation upper bounds (Equations (3)–(10) and Lemmas 2–3) -/

/-- General evaluation-step bound (Equations (3)–(7) in §3.2.1 and §2 chunk-size remark):
if every coefficient of `coeffs : Vector ℕ kz` has base-`base` digit count at most `m` and
`p.natAbs ≤ vMax`, then
`δ_b(evalVecPoly coeffs p) ≤ m + δ_b(∑_{j=0}^{kz - 1} vMax^j)`. -/
theorem evalVecPoly_digitCount_le_of_coeff_bound {base kz : ℕ} (hBase : 1 < base)
    (coeffs : Vector ℕ kz) {m vMax : ℕ} (hCoeffs : ∀ j : Fin kz, digitCount base (coeffs.get j) ≤ m)
    {p : ℤ} (hp : p.natAbs ≤ vMax) :
    digitCount base (evalVecPoly coeffs p) ≤
      m + digitCount base (∑ j ∈ Finset.range kz, vMax ^ j : ℕ) := by
  let sMax : ℕ := Finset.univ.sup fun j : Fin kz ↦ coeffs.get j
  have hSmaxLt : sMax < base ^ m := by
    rw [Finset.sup_lt_iff (pow_pos (by omega : 0 < base) m)]
    intro j _
    exact (digitCount_le_iff hBase (coeffs.get j : ℤ)).mp (hCoeffs j)
  have hSmaxDig : digitCount base sMax ≤ m :=
    (digitCount_le_iff hBase (sMax : ℤ)).mpr (by simpa only [Int.natAbs_natCast] using hSmaxLt)
  have hEvalLe : (evalVecPoly coeffs p).natAbs ≤
      sMax * ∑ j ∈ Finset.range kz, vMax ^ j := by
    calc
      (evalVecPoly coeffs p).natAbs
          ≤ ∑ j : Fin kz, coeffs.get j * p.natAbs ^ j.val := natAbs_evalVecPoly_le coeffs p
      _ ≤ ∑ j : Fin kz, sMax * vMax ^ j.val := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hCj : coeffs.get j ≤ sMax :=
          Finset.le_sup (f := fun i : Fin kz ↦ coeffs.get i) (Finset.mem_univ j)
        exact Nat.mul_le_mul hCj (Nat.pow_le_pow_left hp j.val)
      _ = sMax * ∑ j : Fin kz, vMax ^ j.val := (Finset.mul_sum ..).symm
      _ = sMax * ∑ j ∈ Finset.range kz, vMax ^ j := by rw [Fin.sum_univ_eq_sum_range]
  calc
    digitCount base (evalVecPoly coeffs p)
        ≤ digitCount base ((sMax * ∑ j ∈ Finset.range kz, vMax ^ j : ℕ) : ℤ) :=
      digitCount_le_of_natAbs_le base (by simpa only [Int.natAbs_natCast] using hEvalLe)
    _ ≤ digitCount base sMax + digitCount base (∑ j ∈ Finset.range kz, vMax ^ j : ℕ) :=
      digitCount_mul_le hBase sMax _
    _ ≤ m + digitCount base (∑ j ∈ Finset.range kz, vMax ^ j : ℕ) :=
      Nat.add_le_add_right hSmaxDig _

/-- Every indexed entry `v.get i` of a `Vector` belongs to `v`. -/
private theorem get_mem_vector {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    v.get i ∈ v :=
  Vector.mem_iff_getElem.mpr ⟨i.val, i.isLt, rfl⟩

/-- **Lemma 2** (`eval_bound_x`, `main.tex:540-553` in §4.2): for every evaluation point
`p ∈ points`, `δ_b(p(v_i)) ≤ P_{x,y} / k_min + C`. -/
theorem eval_bound_x (kx ky base : ℕ) (hBase : 1 < base) (hk : 1 < kx ∧ 1 < ky) (x y : ℕ)
    (points : Vector ℤ (kx + ky - 1)) :
    ∀ p ∈ points,
      digitCount base (evalVecPoly (splitCoeffs kx ky kx base x y x) p) ≤
        problemSize base x y / min kx ky + evalOverhead base kx ky points := by
  intro p hp
  have hPiece : ∀ j : Fin kx,
      digitCount base ((splitCoeffs kx ky kx base x y x).get j) ≤
        splitExponent kx ky base x y := fun j ↦
    piece_digitCount_le_splitExponent kx ky kx base hBase x y x _
      (get_mem_vector (splitCoeffs kx ky kx base x y x) j)
  have hExp : splitExponent kx ky base x y ≤ problemSize base x y / min kx ky + 1 :=
    splitExponent_le_problemSize_div_add_one (by omega) (by omega) base x y
  have hBound := evalVecPoly_digitCount_le_of_coeff_bound hBase
    (splitCoeffs kx ky kx base x y x) hPiece (natAbs_le_maxEvalAbs_of_mem hp)
  have hCx : evalOverheadX base kx ky points + 1 ≤ evalOverhead base kx ky points :=
    evalOverheadX_add_one_le base kx ky points
  change digitCount base (evalVecPoly (splitCoeffs kx ky kx base x y x) p) ≤
    splitExponent kx ky base x y + evalOverheadX base kx ky points at hBound
  omega

/-- **Lemma 3** (`eval_bound_y`, `main.tex:555-568` in §4.2): for every evaluation point
`p ∈ points`, `δ_b(q(v_i)) ≤ P_{x,y} / k_min + C`. -/
theorem eval_bound_y (kx ky base : ℕ) (hBase : 1 < base) (hk : 1 < kx ∧ 1 < ky) (x y : ℕ)
    (points : Vector ℤ (kx + ky - 1)) :
    ∀ p ∈ points,
      digitCount base (evalVecPoly (splitCoeffs kx ky ky base x y y) p) ≤
        problemSize base x y / min kx ky + evalOverhead base kx ky points := by
  intro p hp
  have hPiece : ∀ j : Fin ky,
      digitCount base ((splitCoeffs kx ky ky base x y y).get j) ≤
        splitExponent kx ky base x y := fun j ↦
    piece_digitCount_le_splitExponent kx ky ky base hBase x y y _
      (get_mem_vector (splitCoeffs kx ky ky base x y y) j)
  have hExp : splitExponent kx ky base x y ≤ problemSize base x y / min kx ky + 1 :=
    splitExponent_le_problemSize_div_add_one (by omega) (by omega) base x y
  have hBound := evalVecPoly_digitCount_le_of_coeff_bound hBase
    (splitCoeffs kx ky ky base x y y) hPiece (natAbs_le_maxEvalAbs_of_mem hp)
  have hCy : evalOverheadY base kx ky points + 1 ≤ evalOverhead base kx ky points :=
    evalOverheadY_add_one_le base kx ky points
  change digitCount base (evalVecPoly (splitCoeffs kx ky ky base x y y) p) ≤
    splitExponent kx ky base x y + evalOverheadY base kx ky points at hBound
  omega

/-- Equation (10) (§3.2.2) in `ℕ`: `P'_{x,y} ≤ P_{x,y} / k_min + C`. -/
theorem nextProblemSize_le_nextSizeBound (kx ky base : ℕ) (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky) (x y : ℤ) (points : Vector ℤ (kx + ky - 1)) :
    nextProblemSize base kx ky x y points ≤ nextSizeBound base kx ky x y points := by
  rw [nextProblemSize_le_iff]
  intro i
  rw [problemSize_eq_max]
  have hx := eval_bound_x kx ky base hBase hk x.natAbs y.natAbs points (points.get i)
    (get_mem_vector points i)
  have hy := eval_bound_y kx ky base hBase hk x.natAbs y.natAbs points (points.get i)
    (get_mem_vector points i)
  rw [problemSize_natAbs] at hx hy
  exact max_le hx hy

/-- Equation (10) (§3.2.2) over `ℚ`: `(P'_{x,y} : ℚ) ≤ (P_{x,y} : ℚ) / k_min + C`. -/
theorem nextProblemSize_le_rat (kx ky base : ℕ) (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky) (x y : ℤ) (points : Vector ℤ (kx + ky - 1)) :
    (nextProblemSize base kx ky x y points : ℚ) ≤
      (problemSize base x y : ℚ) / (min kx ky : ℚ) + (evalOverhead base kx ky points : ℚ) := by
  have hNat := nextProblemSize_le_nextSizeBound kx ky base hBase hk x y points
  have hDiv : ((problemSize base x y / min kx ky : ℕ) : ℚ) ≤
      (problemSize base x y : ℚ) / (min kx ky : ℚ) := by
    simpa only [Nat.cast_min] using
      (Nat.cast_div_le (α := ℚ) (m := problemSize base x y) (n := min kx ky))
  have hCast : (nextProblemSize base kx ky x y points : ℚ) ≤
      ((problemSize base x y / min kx ky : ℕ) : ℚ) + (evalOverhead base kx ky points : ℚ) := by
    exact_mod_cast hNat
  linarith

/-! ### Section 3.2.3: Depth-`n` recurrence and asymptotic upper bound `limsup P_n ≤ θ` -/

/-- One recursive Toom-Cook splitting step produces `k_x + k_y - 1` subproblem operand pairs. -/
@[expose, nolint defsWithUnderscore]
def childSubproblems (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1))
    (pair : ℤ × ℤ) : List (ℤ × ℤ) :=
  let pCoeffs := splitCoeffs kx ky kx base pair.1.natAbs pair.2.natAbs pair.1.natAbs
  let qCoeffs := splitCoeffs kx ky ky base pair.1.natAbs pair.2.natAbs pair.2.natAbs
  (List.finRange (kx + ky - 1)).map fun i ↦
    (evalVecPoly pCoeffs (points.get i), evalVecPoly qCoeffs (points.get i))

/-- All subproblem pairs `(x', y')` reached at recursion depth `n` starting from `(x, y)`
when Toom-Cook splitting is iterated without a base-case cutoff (§3.2.3). -/
@[expose, nolint defsWithUnderscore]
def depthSubproblems (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1))
    (x y : ℤ) : ℕ → List (ℤ × ℤ)
  | 0 => [(x, y)]
  | n + 1 => (depthSubproblems base kx ky points x y n).flatMap
      (childSubproblems base kx ky points)

/-- Maximum problem size `P_n` among all subproblems at recursion depth `n` (§3.2.3). -/
@[expose, nolint defsWithUnderscore]
def depthMaxProblemSize (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1))
    (x y : ℤ) (n : ℕ) : ℕ :=
  (depthSubproblems base kx ky points x y n).foldr
    (fun pair acc ↦ max (problemSize base pair.1 pair.2) acc) 0

/-- At depth `0`, `depthMaxProblemSize` equals the initial problem size `P_0 = P_{x,y}`. -/
@[simp] theorem depthMaxProblemSize_zero (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1))
    (x y : ℤ) : depthMaxProblemSize base kx ky points x y 0 = problemSize base x y := by
  simp [depthMaxProblemSize, depthSubproblems]

/-- Auxiliary bound on `List.foldr (max ∘ f) 0`: it is at most `m` iff every element satisfies
`f a ≤ m`. -/
private theorem foldr_max_le_iff {α : Type*} (f : α → ℕ) (l : List α) (m : ℕ) :
    l.foldr (fun a acc ↦ max (f a) acc) 0 ≤ m ↔ ∀ a ∈ l, f a ≤ m := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Every element in `l` has `f a ≤ l.foldr (max ∘ f) 0`. -/
private theorem le_foldr_max {α : Type*} (f : α → ℕ) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ l.foldr (fun b acc ↦ max (f b) acc) 0 :=
  (foldr_max_le_iff f l _).mp le_rfl a ha

/-- One-step recurrence for `depthMaxProblemSize` (§3.2.3):
`P_{n+1} ≤ P_n / k_min + C` (and hence also over `ℝ`). -/
theorem depthMaxProblemSize_succ_le (kx ky base : ℕ) (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky) (points : Vector ℤ (kx + ky - 1)) (x y : ℤ) (n : ℕ) :
    depthMaxProblemSize base kx ky points x y (n + 1) ≤
      depthMaxProblemSize base kx ky points x y n / min kx ky +
        evalOverhead base kx ky points := by
  unfold depthMaxProblemSize
  rw [depthSubproblems, foldr_max_le_iff]
  intro child hChild
  rcases List.mem_flatMap.mp hChild with ⟨parent, hParent, hInChild⟩
  unfold childSubproblems at hInChild
  rcases List.mem_map.mp hInChild with ⟨i, _, rfl⟩
  have hParentLe : problemSize base parent.1 parent.2 ≤
      depthMaxProblemSize base kx ky points x y n :=
    le_foldr_max (fun pair ↦ problemSize base pair.1 pair.2) hParent
  calc
    problemSize base
        (evalVecPoly (splitCoeffs kx ky kx base parent.1.natAbs parent.2.natAbs parent.1.natAbs)
          (points.get i))
        (evalVecPoly (splitCoeffs kx ky ky base parent.1.natAbs parent.2.natAbs parent.2.natAbs)
          (points.get i))
        ≤ nextProblemSize base kx ky parent.1 parent.2 points :=
      problemSize_eval_le_nextProblemSize base kx ky parent.1 parent.2 points i
    _ ≤ problemSize base parent.1 parent.2 / min kx ky + evalOverhead base kx ky points :=
      nextProblemSize_le_nextSizeBound kx ky base hBase hk parent.1 parent.2 points
    _ ≤ depthMaxProblemSize base kx ky points x y n / min kx ky +
          evalOverhead base kx ky points :=
      Nat.add_le_add_right (Nat.div_le_div_right hParentLe) _

/-- Closed-form depth-`n` recurrence bound (§3.2.3): if `P : ℕ → ℕ` satisfies
`P (n + 1) ≤ P n / k_min + C` for all `n`, then for every `n`,
`(P n : ℝ) ≤ (P 0 : ℝ) / k_min^n + ∑_{j=0}^{n-1} C / k_min^j`. -/
theorem recurrence_bound_real {P : ℕ → ℕ} {kMin C : ℕ} (hkMin : 1 < kMin)
    (hRec : ∀ n, P (n + 1) ≤ P n / kMin + C) (n : ℕ) :
    (P n : ℝ) ≤
      (P 0 : ℝ) / (kMin : ℝ) ^ n + ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j := by
  have hkPos : (0 : ℝ) < (kMin : ℝ) := by exact_mod_cast (by omega : 0 < kMin)
  induction n with
  | zero => simp
  | succ m ih =>
    have hStepNat : (P (m + 1) : ℝ) ≤ ((P m / kMin : ℕ) : ℝ) + (C : ℝ) := by
      exact_mod_cast hRec m
    have hDiv : ((P m / kMin : ℕ) : ℝ) ≤ (P m : ℝ) / (kMin : ℝ) := Nat.cast_div_le
    have hStep : (P (m + 1) : ℝ) ≤ (P m : ℝ) / (kMin : ℝ) + (C : ℝ) := by linarith
    have hSplit :
        ((P 0 : ℝ) / (kMin : ℝ) ^ m + ∑ j ∈ Finset.range m, (C : ℝ) / (kMin : ℝ) ^ j) /
          (kMin : ℝ) + (C : ℝ) =
        (P 0 : ℝ) / (kMin : ℝ) ^ (m + 1) +
          ∑ j ∈ Finset.range (m + 1), (C : ℝ) / (kMin : ℝ) ^ j := by
      have hSumDiv : (∑ j ∈ Finset.range m, (C : ℝ) / (kMin : ℝ) ^ j) / (kMin : ℝ) =
          ∑ j ∈ Finset.range m, (C : ℝ) / (kMin : ℝ) ^ (j + 1) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← div_eq_mul_inv, div_div, ← pow_succ]
      rw [add_div, div_div, ← pow_succ, hSumDiv, Finset.sum_range_succ']
      simp only [pow_zero, div_one]
      ring
    calc
      (P (m + 1) : ℝ) ≤ (P m : ℝ) / (kMin : ℝ) + (C : ℝ) := hStep
      _ ≤ ((P 0 : ℝ) / (kMin : ℝ) ^ m +
            ∑ j ∈ Finset.range m, (C : ℝ) / (kMin : ℝ) ^ j) / (kMin : ℝ) + (C : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right ih (le_of_lt hkPos)) le_rfl
      _ = (P 0 : ℝ) / (kMin : ℝ) ^ (m + 1) +
            ∑ j ∈ Finset.range (m + 1), (C : ℝ) / (kMin : ℝ) ^ j := hSplit

/-- Asymptotic convergence of the closed-form depth-`n` upper bound to `θ = C * k_min / (k_min - 1)`
(§3.2.3). -/
theorem recurrence_bound_tendsto_threshold (p0 : ℕ) {kMin C : ℕ} (hkMin : 1 < kMin) :
    Filter.Tendsto
      (fun n : ℕ ↦ (p0 : ℝ) / (kMin : ℝ) ^ n + ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j)
      Filter.atTop
      (nhds (((C : ℝ) * (kMin : ℝ)) / ((kMin : ℝ) - 1))) := by
  have hkGt : (1 : ℝ) < (kMin : ℝ) := by exact_mod_cast hkMin
  have hkPos : (0 : ℝ) < (kMin : ℝ) := by linarith
  have hInvNonneg : (0 : ℝ) ≤ (kMin : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hkPos)
  have hInvLt : (kMin : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hkGt
  have hInvNe : (kMin : ℝ)⁻¹ ≠ 1 := ne_of_lt hInvLt
  have hPowZero : Filter.Tendsto (fun n : ℕ ↦ ((kMin : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hInvNonneg hInvLt
  have hTerm1 : Filter.Tendsto (fun n : ℕ ↦ (p0 : ℝ) / (kMin : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have hEq : (fun n : ℕ ↦ (p0 : ℝ) / (kMin : ℝ) ^ n) =
        fun n : ℕ ↦ (p0 : ℝ) * ((kMin : ℝ)⁻¹) ^ n := by
      ext n
      rw [div_eq_mul_inv, inv_pow]
    rw [hEq]
    simpa only [mul_zero] using hPowZero.const_mul (p0 : ℝ)
  have hTerm2 : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j)
      Filter.atTop (nhds (((C : ℝ) * (kMin : ℝ)) / ((kMin : ℝ) - 1))) := by
    have hEq : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j) =
        fun n : ℕ ↦ (C : ℝ) * ((((kMin : ℝ)⁻¹) ^ n - 1) / ((kMin : ℝ)⁻¹ - 1)) := by
      ext n
      calc
        ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j
            = ∑ j ∈ Finset.range n, (C : ℝ) * ((kMin : ℝ)⁻¹) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [div_eq_mul_inv, inv_pow]
        _ = (C : ℝ) * ∑ j ∈ Finset.range n, ((kMin : ℝ)⁻¹) ^ j := (Finset.mul_sum ..).symm
        _ = (C : ℝ) * ((((kMin : ℝ)⁻¹) ^ n - 1) / ((kMin : ℝ)⁻¹ - 1)) := by
          rw [geom_sum_eq hInvNe]
    rw [hEq]
    have hLimVal : (C : ℝ) * ((0 - 1) / ((kMin : ℝ)⁻¹ - 1)) =
        ((C : ℝ) * (kMin : ℝ)) / ((kMin : ℝ) - 1) := by
      have hkNe : (kMin : ℝ) ≠ 0 := ne_of_gt hkPos
      have hSubNe : (kMin : ℝ) - 1 ≠ 0 := by linarith
      have hOneSubNe : (1 : ℝ) - (kMin : ℝ) ≠ 0 := by linarith
      have hInvSubNe : (kMin : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hInvNe
      field_simp [hkNe, hSubNe, hOneSubNe, hInvSubNe]
      ring
    rw [← hLimVal]
    exact ((hPowZero.sub_const 1).div_const ((kMin : ℝ)⁻¹ - 1)).const_mul (C : ℝ)
  simpa only [zero_add] using hTerm1.add hTerm2

/-- Asymptotic `limsup` upper bound for the Toom-Cook depth-`n` maximum problem size (§3.2.3):
`limsup_{n → ∞} (P_n : ℝ) ≤ (θ : ℝ)`. -/
theorem depthMaxProblemSize_limsup_le_threshold (kx ky base : ℕ) (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky) (points : Vector ℤ (kx + ky - 1)) (x y : ℤ) :
    Filter.limsup (fun n : ℕ ↦ (depthMaxProblemSize base kx ky points x y n : ℝ)) Filter.atTop ≤
      (baseCaseThreshold base kx ky points : ℝ) := by
  let P : ℕ → ℕ := depthMaxProblemSize base kx ky points x y
  let kMin : ℕ := min kx ky
  let C : ℕ := evalOverhead base kx ky points
  let U : ℕ → ℝ := fun n ↦
    (P 0 : ℝ) / (kMin : ℝ) ^ n + ∑ j ∈ Finset.range n, (C : ℝ) / (kMin : ℝ) ^ j
  have hkMin : 1 < kMin := lt_min hk.1 hk.2
  have hRec : ∀ n, P (n + 1) ≤ P n / kMin + C :=
    depthMaxProblemSize_succ_le kx ky base hBase hk points x y
  have hLeU : ∀ n, (P n : ℝ) ≤ U n := recurrence_bound_real hkMin hRec
  have hTendsto :
      Filter.Tendsto U Filter.atTop (nhds (baseCaseThreshold base kx ky points : ℝ)) := by
    rw [ratCast_baseCaseThreshold ℝ base kx ky points]
    exact recurrence_bound_tendsto_threshold (P 0) hkMin
  have hCobddP : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (P n : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n ↦ Nat.cast_nonneg (P n))
  have hBddU : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop U := hTendsto.isBoundedUnder_le
  calc
    Filter.limsup (fun n : ℕ ↦ (P n : ℝ)) Filter.atTop
        ≤ Filter.limsup U Filter.atTop :=
      Filter.limsup_le_limsup (Filter.Eventually.of_forall hLeU) hCobddP hBddU
    _ = (baseCaseThreshold base kx ky points : ℝ) := hTendsto.limsup_eq

/-! ### Theorem 1 and Lemmas 4–5: Strict problem-size decrease above `θ` -/

/-- Exact rational decrease identity and strict inequality from the proof of Theorem 1 (§3.3):
if `(P : ℚ) > θ`, then `(P : ℚ) / k_min + C < (P : ℚ)`. -/
theorem decrease_property_aux_rat (kx ky base : ℕ) (hk : 1 < kx ∧ 1 < ky) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1))
    (hTheta : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points) :
    (problemSize base x y : ℚ) / (min kx ky : ℚ) + (evalOverhead base kx ky points : ℚ) <
      (problemSize base x y : ℚ) := by
  have hkMin : (1 : ℚ) < (min kx ky : ℚ) := by exact_mod_cast lt_min hk.1 hk.2
  have hkPos : (0 : ℚ) < (min kx ky : ℚ) := by linarith
  have hMul : baseCaseThreshold base kx ky points * ((min kx ky : ℚ) - 1) =
      (evalOverhead base kx ky points : ℚ) * (min kx ky : ℚ) :=
    baseCaseThreshold_mul_sub_one hk base points
  have hId : (problemSize base x y : ℚ) / (min kx ky : ℚ) + (evalOverhead base kx ky points : ℚ) =
      ((problemSize base x y : ℚ) - baseCaseThreshold base kx ky points) / (min kx ky : ℚ) +
        baseCaseThreshold base kx ky points := by
    have hkNe : (min kx ky : ℚ) ≠ 0 := ne_of_gt hkPos
    field_simp [hkNe]
    linarith
  rw [hId]
  have hDiffPos : (0 : ℚ) < (problemSize base x y : ℚ) - baseCaseThreshold base kx ky points := by
    linarith
  have hDivLt : ((problemSize base x y : ℚ) - baseCaseThreshold base kx ky points) /
      (min kx ky : ℚ) < (problemSize base x y : ℚ) - baseCaseThreshold base kx ky points :=
    div_lt_self hDiffPos hkMin
  linarith

/-- **Lemma 4** (`decrease_property_aux`, `main.tex:572-585` in §4.2):
if `(P_{x,y} : ℚ) > θ(k_x, k_y, v)`, then `P_{x,y} / k_min + C < P_{x,y}` in `ℕ`.
(This holds for arbitrary `base : ℕ`, strictly generalizing the `1 < base` hypothesis of §4.2.) -/
theorem decrease_property_aux (kx ky base : ℕ) (hk : 1 < kx ∧ 1 < ky)
    (x y : ℕ) (points : Vector ℤ (kx + ky - 1))
    (hTheta : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points) :
    problemSize base x y / min kx ky + evalOverhead base kx ky points < problemSize base x y := by
  have hRat := decrease_property_aux_rat kx ky base hk x y points hTheta
  have hDiv : ((problemSize base x y / min kx ky : ℕ) : ℚ) ≤
      (problemSize base x y : ℚ) / (min kx ky : ℚ) := by
    simpa only [Nat.cast_min] using
      (Nat.cast_div_le (α := ℚ) (m := problemSize base x y) (n := min kx ky))
  have hLtQ : ((problemSize base x y / min kx ky + evalOverhead base kx ky points : ℕ) : ℚ) <
      (problemSize base x y : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hLtQ

/-- **Theorem 1** (`main.tex:354-384` in §3.3): if `P_{x,y} > θ(k_x, k_y, v)`, then the maximum
subproblem size at the next recursion depth satisfies `P'_{x,y} < P_{x,y}`. -/
theorem nextProblemSize_lt_of_gt_threshold (kx ky base : ℕ) (hBase : 1 < base)
    (hk : 1 < kx ∧ 1 < ky) (x y : ℤ) (points : Vector ℤ (kx + ky - 1))
    (hTheta : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points) :
    nextProblemSize base kx ky x y points < problemSize base x y := by
  have hUb : (nextProblemSize base kx ky x y points : ℚ) ≤
      (problemSize base x y : ℚ) / (min kx ky : ℚ) + (evalOverhead base kx ky points : ℚ) :=
    nextProblemSize_le_rat kx ky base hBase hk x y points
  have hStrict : (problemSize base x y : ℚ) / (min kx ky : ℚ) +
      (evalOverhead base kx ky points : ℚ) < (problemSize base x y : ℚ) :=
    decrease_property_aux_rat kx ky base hk x y points hTheta
  exact_mod_cast lt_of_le_of_lt hUb hStrict

/-- **Lemma 5** (`decrease_property`, `main.tex:587-604` in §4.2): if `P_{x,y} > θ(k_x, k_y, v)`,
then for every evaluation point index `i : Fin (k_x + k_y - 1)`, the recursive subproblem
`(|p(v_i)|, |q(v_i)|)` has strictly smaller problem size than `(x, y)`. -/
theorem decrease_property (kx ky base : ℕ) (hBase : 1 < base) (hk : 1 < kx ∧ 1 < ky)
    (x y : ℤ) (points : Vector ℤ (kx + ky - 1)) (i : Fin (kx + ky - 1))
    (hTheta : (problemSize base x y : ℚ) > baseCaseThreshold base kx ky points) :
    problemSize base
        |evalVecPoly (splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs) (points.get i)|
        |evalVecPoly (splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs) (points.get i)| <
      problemSize base x y := by
  rw [problemSize_abs]
  exact lt_of_le_of_lt
    (problemSize_eval_le_nextProblemSize base kx ky x y points i)
    (nextProblemSize_lt_of_gt_threshold kx ky base hBase hk x y points hTheta)

end Papers.arxiv_2603_14038

end
