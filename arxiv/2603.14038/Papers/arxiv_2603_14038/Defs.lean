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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Generalized Toom-Cook Multiplication

This module defines the digit-count metric, operand-splitting parameters, polynomial evaluations,
base-case threshold formula `θ(k_x, k_y, v)`, next-step problem size, and rational Vandermonde
interpolation used in Sections 2, 3, and 4.1 of Srihari Nanniyur and Siddhartha Jayanti,
*Machine-Verifying Toom-Cook Multiplication with Integer Evaluation Points* (`arXiv:2603.14038`).

## Main definitions

- `digitCount`: base-`b` digit count `δ_b(x)` of an integer (`digits` in §4.1).
- `problemSize`: problem size `P_{x,y} = δ_b(max |x| |y|)` (`tk_P` in §4.1).
- `splitExponent` and `splitBase`: chunk exponent `i_{x,y}` (`tk_i`) and base `B = b^i` (`tk_B`).
- `splitCoeffs`: base-`B` digit vector of an operand (`tk_split` in §4.1).
- `evalVecPoly` and `evalVecPolyRat`: polynomial evaluation of coefficient vectors over `ℤ` and `ℚ`.
- `maxEvalAbs`, `evalOverheadX`, `evalOverheadY`, `evalOverhead`: point-magnitude bound `v_max` and
  recurrence overheads `C_x`, `C_y`, `C` (§3.2, §4.1).
- `nextSizeBound` and `baseCaseThreshold`: upper bound `P / k_min + C` (`tk_P_PRIME_UB`) and
  base-case threshold `θ = C * k_min / (k_min - 1)` (`tk_THETA` in §3.2, §4.1).
- `nextProblemSize`: maximum subproblem size `P'_{x,y}` at the next recursion depth (§3.2).
- `vandermondeInterpolate`: rational Vandermonde interpolation `V⁻¹ *ᵥ w` (§2, §4.1).

## Main results

- `digitCount_le_iff`, `digitCount_mono`, `digitCount_mul_le`: core properties of `δ_b`.
- `lt_splitBase_pow_left`, `lt_splitBase_pow_right`: chunk-capacity bounds `x < B^{k_x}`,
  `y < B^{k_y}` (§2).
- `evalVecPoly_splitCoeffs_left`, `evalVecPoly_splitCoeffs_right`: exact polynomial reconstruction
  `p(B) = x` and `q(B) = y` (§2).
- `splitExponent_le_problemSize_div_add_one`: ceiling-slack bound `i_{x,y} ≤ P_{x,y} / k_min + 1`
  (Equation (8), §3.2.2).
-/

public section

namespace Papers.arxiv_2603_14038

/-- Number of base-`base` digits needed to represent `x : ℤ`, i.e., `δ_b(x) = (b.digits |x|).length`
(`digits` in §4.1 of `arXiv:2603.14038`). For `x = 0`, `digitCount base 0 = 0`. -/
@[expose, nolint defsWithUnderscore]
def digitCount (base : ℕ) (x : ℤ) : ℕ :=
  (base.digits x.natAbs).length

/-- Problem size `P_{x,y} = δ_b(max |x| |y|)` in base `base` (`tk_P` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def problemSize (base : ℕ) (x y : ℤ) : ℕ :=
  digitCount base (max x.natAbs y.natAbs : ℕ)

/-- Base-`base` chunk exponent `i_{x,y} = max(⌈δ_b(x) / k_x⌉, ⌈δ_b(y) / k_y⌉)` (`tk_i` in §4.1),
implemented via natural-number ceiling division `(d + k - 1) / k`. -/
@[expose, nolint defsWithUnderscore]
def splitExponent (kx ky base : ℕ) (x y : ℤ) : ℕ :=
  max ((digitCount base x + kx - 1) / kx) ((digitCount base y + ky - 1) / ky)

/-- Splitting radix `B = b^{i_{x,y}}` (`tk_B` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def splitBase (kx ky base : ℕ) (x y : ℤ) : ℕ :=
  base ^ splitExponent kx ky base x y

/-- Vector of the lowest `kz` base-`B` digits of `z : ℕ`, where `B = splitBase kx ky base x y`
(`tk_split` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def splitCoeffs (kx ky kz base x y z : ℕ) : Vector ℕ kz :=
  Vector.ofFn fun i : Fin kz ↦
    (z / splitBase kx ky base x y ^ i.val) % splitBase kx ky base x y

/-- Evaluation of an integer polynomial specified by its `ℕ`-coefficient vector `coeffs` at `u : ℤ`:
`∑ j : Fin n, (coeffs.get j : ℤ) * u ^ j.val` (`eval_vec_as_poly` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def evalVecPoly {n : ℕ} (coeffs : Vector ℕ n) (u : ℤ) : ℤ :=
  ∑ j : Fin n, (coeffs.get j : ℤ) * u ^ j.val

/-- Evaluation of a rational polynomial specified by its coefficient function `coeffs : Fin n → ℚ`
at `u : ℚ`: `∑ j : Fin n, coeffs j * u ^ j.val` (`eval_vec_as_poly_Q` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def evalVecPolyRat {n : ℕ} (coeffs : Fin n → ℚ) (u : ℚ) : ℚ :=
  ∑ j : Fin n, coeffs j * u ^ j.val

/-- Maximum absolute value `v_max = max_i |v_i|` among the evaluation points `points`
(Equation (1) in §3.2.1; `tk_vmax` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def maxEvalAbs (kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  Finset.univ.sup fun i : Fin (kx + ky - 1) ↦ (points.get i).natAbs

/-- Evaluation-point overhead `C_x = δ_b(∑_{j=0}^{k_x - 1} v_max^j)`
(Equation (9) in §3.2.2; `tk_CX` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def evalOverheadX (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  let vMax := maxEvalAbs kx ky points
  digitCount base (∑ j ∈ Finset.range kx, vMax ^ j : ℕ)

/-- Evaluation-point overhead `C_y = δ_b(∑_{j=0}^{k_y - 1} v_max^j)`
(Equation (9) in §3.2.2; `tk_CY` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def evalOverheadY (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  let vMax := maxEvalAbs kx ky points
  digitCount base (∑ j ∈ Finset.range ky, vMax ^ j : ℕ)

/-- Constant recurrence overhead `C = max(C_x, C_y) + 1`
(Equation (9) in §3.2.2; `tk_C` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def evalOverhead (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  max (evalOverheadX base kx ky points) (evalOverheadY base kx ky points) + 1

/-- Upper bound `P_{x,y} / k_min + C` on subproblem size at the next recursion depth
(Equation (10) in §3.2.2; `tk_P_PRIME_UB` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def nextSizeBound (base kx ky : ℕ) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  problemSize base x y / min kx ky + evalOverhead base kx ky points

/-- Base-case threshold `θ(k_x, k_y, v) = C * k_min / (k_min - 1) ∈ ℚ`
(§3.2.3 and `tk_THETA` in §4.1). -/
@[expose, nolint defsWithUnderscore]
def baseCaseThreshold (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) : ℚ :=
  let c : ℚ := evalOverhead base kx ky points
  let kMin : ℚ := min kx ky
  (c * kMin) / (kMin - 1)

/-- Maximum subproblem size `P'_{x,y}` across all `k_x + k_y - 1` recursive sub-multiplications
produced from `(x, y)` at the next recursion depth (§3.2.1). -/
@[expose, nolint defsWithUnderscore]
def nextProblemSize (base kx ky : ℕ) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1)) : ℕ :=
  let pCoeffs := splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs
  let qCoeffs := splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs
  Finset.univ.sup fun i : Fin (kx + ky - 1) ↦
    problemSize base
      (evalVecPoly pCoeffs (points.get i))
      (evalVecPoly qCoeffs (points.get i))

/-- Rational Vandermonde interpolation: given evaluation nodes `points : Fin (kx + ky - 1) → ℚ`
and pointwise values `vals`, returns `V⁻¹ *ᵥ vals` where `V = Matrix.vandermonde points`
(§2 and `interpolate` in §4.1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def vandermondeInterpolate (kx ky : ℕ)
    (points : Fin (kx + ky - 1) → ℚ) (vals : Fin (kx + ky - 1) → ℚ) :
    Fin (kx + ky - 1) → ℚ :=
  Matrix.mulVec (Matrix.vandermonde points)⁻¹ vals

/-! ### Semantic API for `digitCount` -/

/-- `digitCount base 0 = 0`. -/
@[simp] theorem digitCount_zero (base : ℕ) : digitCount base 0 = 0 := by
  simp [digitCount]

/-- Negating an integer preserves its base-`base` digit count. -/
@[simp] theorem digitCount_neg (base : ℕ) (x : ℤ) : digitCount base (-x) = digitCount base x := by
  simp [digitCount]

/-- Taking absolute value preserves the base-`base` digit count. -/
@[simp] theorem digitCount_abs (base : ℕ) (x : ℤ) : digitCount base |x| = digitCount base x := by
  simp [digitCount, Int.natAbs_abs]

/-- Casting `x.natAbs` to `ℤ` preserves the base-`base` digit count. -/
theorem digitCount_natAbs (base : ℕ) (x : ℤ) :
    digitCount base (x.natAbs : ℤ) = digitCount base x := by
  simp [digitCount, Int.natAbs_abs]

/-- For `1 < base`, `digitCount base x ≤ k` if and only if `x.natAbs < base ^ k`. -/
theorem digitCount_le_iff {base k : ℕ} (hBase : 1 < base) (x : ℤ) :
    digitCount base x ≤ k ↔ x.natAbs < base ^ k :=
  Nat.digits_length_le_iff hBase x.natAbs

/-- For `1 < base`, `x.natAbs < base ^ digitCount base x`. -/
theorem natAbs_lt_base_pow_digitCount {base : ℕ} (hBase : 1 < base) (x : ℤ) :
    x.natAbs < base ^ digitCount base x :=
  (digitCount_le_iff hBase x).mp le_rfl

/-- For `1 < base` and `n : ℕ`, `n < base ^ digitCount base n`. -/
theorem lt_base_pow_digitCount {base : ℕ} (hBase : 1 < base) (n : ℕ) :
    n < base ^ digitCount base n := by
  simpa only [Int.natAbs_natCast] using natAbs_lt_base_pow_digitCount hBase (n : ℤ)

/-- Digit count is monotone with respect to `Int.natAbs`. -/
theorem digitCount_le_of_natAbs_le (base : ℕ) {x y : ℤ} (h : x.natAbs ≤ y.natAbs) :
    digitCount base x ≤ digitCount base y :=
  Nat.le_length_digits_le base x.natAbs y.natAbs h

/-- Digit count is monotone on `ℕ`. -/
theorem digitCount_mono (base : ℕ) {m n : ℕ} (h : m ≤ n) :
    digitCount base m ≤ digitCount base n :=
  Nat.le_length_digits_le base m n h

/-- Subadditivity of digit count under multiplication of natural numbers:
`δ_b(c * d) ≤ δ_b(c) + δ_b(d)` for `1 < b` (§3.2.1, Equation (7)). -/
theorem digitCount_mul_le {base : ℕ} (hBase : 1 < base) (c d : ℕ) :
    digitCount base ((c * d : ℕ) : ℤ) ≤ digitCount base c + digitCount base d := by
  rw [digitCount_le_iff hBase, Int.natAbs_natCast, pow_add]
  have hc : c < base ^ digitCount base c := lt_base_pow_digitCount hBase c
  have hd : d < base ^ digitCount base d := lt_base_pow_digitCount hBase d
  exact Nat.mul_lt_mul_of_lt_of_lt hc hd

/-! ### Semantic API for `problemSize`, `splitExponent`, and `splitBase` -/

/-- `problemSize` equals the maximum of the two operand digit counts. -/
theorem problemSize_eq_max (base : ℕ) (x y : ℤ) :
    problemSize base x y = max (digitCount base x) (digitCount base y) := by
  apply le_antisymm
  · rcases le_total x.natAbs y.natAbs with hxy | hyx
    · rw [problemSize, max_eq_right hxy, digitCount_natAbs]
      exact le_max_right _ _
    · rw [problemSize, max_eq_left hyx, digitCount_natAbs]
      exact le_max_left _ _
  · refine max_le ?_ ?_
    · exact digitCount_le_of_natAbs_le base (by rw [Int.natAbs_natCast]; exact le_max_left _ _)
    · exact digitCount_le_of_natAbs_le base (by rw [Int.natAbs_natCast]; exact le_max_right _ _)

/-- `problemSize` depends only on the absolute values `x.natAbs` and `y.natAbs`. -/
theorem problemSize_natAbs (base : ℕ) (x y : ℤ) :
    problemSize base (x.natAbs : ℤ) (y.natAbs : ℤ) = problemSize base x y := by
  simp [problemSize, Int.natAbs_abs]

/-- `problemSize` is invariant under `|·|` on both operands. -/
@[simp] theorem problemSize_abs (base : ℕ) (x y : ℤ) :
    problemSize base |x| |y| = problemSize base x y := by
  simp [problemSize, Int.natAbs_abs]

/-- `digitCount base x ≤ problemSize base x y`. -/
theorem digitCount_le_problemSize_left (base : ℕ) (x y : ℤ) :
    digitCount base x ≤ problemSize base x y := by
  rw [problemSize_eq_max]
  exact le_max_left _ _

/-- `digitCount base y ≤ problemSize base x y`. -/
theorem digitCount_le_problemSize_right (base : ℕ) (x y : ℤ) :
    digitCount base y ≤ problemSize base x y := by
  rw [problemSize_eq_max]
  exact le_max_right _ _

/-- `splitExponent` depends only on `x.natAbs` and `y.natAbs`. -/
theorem splitExponent_natAbs (kx ky base : ℕ) (x y : ℤ) :
    splitExponent kx ky base (x.natAbs : ℤ) (y.natAbs : ℤ) = splitExponent kx ky base x y := by
  simp [splitExponent, digitCount_abs]

/-- `splitBase` depends only on `x.natAbs` and `y.natAbs`. -/
theorem splitBase_natAbs (kx ky base : ℕ) (x y : ℤ) :
    splitBase kx ky base (x.natAbs : ℤ) (y.natAbs : ℤ) = splitBase kx ky base x y := by
  simp [splitBase, splitExponent, digitCount_abs]

/-- Explicit formula for `splitBase` from known operand digit counts. -/
theorem splitBase_eq_of_digitCounts {kx ky base dx dy : ℕ} {x y : ℤ}
    (hx : digitCount base x = dx) (hy : digitCount base y = dy) :
    splitBase kx ky base x y = base ^ max ((dx + kx - 1) / kx) ((dy + ky - 1) / ky) := by
  unfold splitBase splitExponent
  rw [hx, hy]

/-- For `1 < base`, `0 < splitBase kx ky base x y`. -/
theorem splitBase_pos {base : ℕ} (hBase : 1 < base) (kx ky : ℕ) (x y : ℤ) :
    0 < splitBase kx ky base x y := by
  unfold splitBase
  exact pow_pos (by omega) _

/-- Ceiling-division identity: `d ≤ k * ((d + k - 1) / k)` whenever `0 < k`. -/
private theorem le_mul_ceil_div {d k : ℕ} (hk : 0 < k) : d ≤ k * ((d + k - 1) / k) := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hEq : m + 1 + k - 1 = m + k := by omega
    rw [hEq, Nat.add_div_right _ hk, mul_add, mul_one]
    have hMod : m % k < k := Nat.mod_lt m hk
    have hDiv := Nat.div_add_mod m k
    omega

/-- Ceiling-division upper bound: `(d + k - 1) / k ≤ P / k_min + 1` whenever `d ≤ P` and
`0 < k_min ≤ k`. -/
private theorem ceil_div_le_div_add_one {d p k kMin : ℕ} (hd : d ≤ p)
    (hkMin : 0 < kMin) (hk : kMin ≤ k) : (d + k - 1) / k ≤ p / kMin + 1 := by
  have hkPos : 0 < k := lt_of_lt_of_le hkMin hk
  calc
    (d + k - 1) / k ≤ (p + k) / k := Nat.div_le_div_right (by omega)
    _ = p / k + 1 := Nat.add_div_right p hkPos
    _ ≤ p / kMin + 1 := Nat.add_le_add_right (Nat.div_le_div_left hk hkMin) 1

/-- Equation (8) (§3.2.2): `splitExponent kx ky base x y ≤ problemSize base x y / min kx ky + 1`
whenever `0 < kx` and `0 < ky`. -/
theorem splitExponent_le_problemSize_div_add_one {kx ky : ℕ} (hkx : 0 < kx) (hky : 0 < ky)
    (base : ℕ) (x y : ℤ) :
    splitExponent kx ky base x y ≤ problemSize base x y / min kx ky + 1 := by
  have hkMin : 0 < min kx ky := lt_min hkx hky
  refine max_le ?_ ?_
  · exact ceil_div_le_div_add_one (digitCount_le_problemSize_left base x y) hkMin (min_le_left _ _)
  · exact ceil_div_le_div_add_one (digitCount_le_problemSize_right base x y) hkMin
      (min_le_right _ _)

/-- The left operand's digit count fits within `kx` chunks of `splitExponent` digits each. -/
theorem digitCount_le_mul_splitExponent_left {kx : ℕ} (hkx : 0 < kx) (ky base : ℕ) (x y : ℤ) :
    digitCount base x ≤ kx * splitExponent kx ky base x y :=
  le_trans (le_mul_ceil_div hkx) (Nat.mul_le_mul_left kx (le_max_left _ _))

/-- The right operand's digit count fits within `ky` chunks of `splitExponent` digits each. -/
theorem digitCount_le_mul_splitExponent_right {ky : ℕ} (hky : 0 < ky) (kx base : ℕ) (x y : ℤ) :
    digitCount base y ≤ ky * splitExponent kx ky base x y :=
  le_trans (le_mul_ceil_div hky) (Nat.mul_le_mul_left ky (le_max_right _ _))

/-- Capacity bound from §2: `x < B^{k_x}` for `x, y : ℕ`, `1 < base`, `0 < kx`. -/
theorem lt_splitBase_pow_left {base kx : ℕ} (hBase : 1 < base) (hkx : 0 < kx) (ky x y : ℕ) :
    x < splitBase kx ky base x y ^ kx := by
  unfold splitBase
  rw [← pow_mul, mul_comm]
  calc
    x < base ^ digitCount base x := lt_base_pow_digitCount hBase x
    _ ≤ base ^ (kx * splitExponent kx ky base x y) :=
      Nat.pow_le_pow_right (by omega) (digitCount_le_mul_splitExponent_left hkx ky base x y)

/-- Capacity bound from §2: `y < B^{k_y}` for `x, y : ℕ`, `1 < base`, `0 < ky`. -/
theorem lt_splitBase_pow_right {base ky : ℕ} (hBase : 1 < base) (hky : 0 < ky) (kx x y : ℕ) :
    y < splitBase kx ky base x y ^ ky := by
  unfold splitBase
  rw [← pow_mul, mul_comm]
  calc
    y < base ^ digitCount base y := lt_base_pow_digitCount hBase y
    _ ≤ base ^ (ky * splitExponent kx ky base x y) :=
      Nat.pow_le_pow_right (by omega) (digitCount_le_mul_splitExponent_right hky kx base x y)

/-! ### Semantic API for `splitCoeffs` and base-`B` polynomial reconstruction -/

/-- For `1 < base`, `digitCount base e ≤ splitExponent kx ky base x y` if and only if
`e.natAbs < splitBase kx ky base x y`. -/
theorem digitCount_le_splitExponent_iff {base : ℕ} (hBase : 1 < base)
    (kx ky : ℕ) (x y e : ℤ) :
    digitCount base e ≤ splitExponent kx ky base x y ↔ e.natAbs < splitBase kx ky base x y :=
  digitCount_le_iff hBase e

/-- Entry formula for `splitCoeffs`. -/
theorem splitCoeffs_get (kx ky kz base x y z : ℕ) (j : Fin kz) :
    (splitCoeffs kx ky kz base x y z).get j =
      (z / splitBase kx ky base x y ^ j.val) % splitBase kx ky base x y := by
  simp only [splitCoeffs, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

/-- Triangle inequality for `Int.natAbs` over a `Finset` sum. -/
private theorem natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Triangle-inequality bound on the magnitude of `evalVecPoly` (§3.2.1, Equation (3)):
`|∑ j, s_j * u^j| ≤ ∑ j, s_j * |u|^j`. -/
theorem natAbs_evalVecPoly_le {n : ℕ} (coeffs : Vector ℕ n) (u : ℤ) :
    (evalVecPoly coeffs u).natAbs ≤ ∑ j : Fin n, coeffs.get j * u.natAbs ^ j.val := by
  unfold evalVecPoly
  calc
    (∑ j : Fin n, (coeffs.get j : ℤ) * u ^ j.val).natAbs
        ≤ ∑ j : Fin n, ((coeffs.get j : ℤ) * u ^ j.val).natAbs :=
      natAbs_finset_sum_le Finset.univ _
    _ = ∑ j : Fin n, coeffs.get j * u.natAbs ^ j.val := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]

/-- Membership characterization for `splitCoeffs`. -/
theorem mem_splitCoeffs_iff {kx ky kz base x y z e : ℕ} :
    e ∈ splitCoeffs kx ky kz base x y z ↔
      ∃ j : Fin kz, (z / splitBase kx ky base x y ^ j.val) % splitBase kx ky base x y = e := by
  simp [splitCoeffs]

/-- Base-`B` partial expansion identity in `ℕ`: the `k`-term base-`B` expansion of `z` equals
`z % B ^ k` for every `B ≥ 1`. -/
private theorem sum_base_digits_eq_mod (B : ℕ) (hB : 0 < B) (z : ℕ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, ((z / B ^ j) % B) * B ^ j = z % B ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_base_digits_eq_mod B hB z k, pow_succ]
    have hDivMod : z = B ^ k * (z / B ^ k) + z % B ^ k := (Nat.div_add_mod z (B ^ k)).symm
    have hStep : z / B ^ k = B * ((z / B ^ k) / B) + (z / B ^ k) % B :=
      (Nat.div_add_mod (z / B ^ k) B).symm
    have hEq : z = (B ^ k * B) * ((z / B ^ k) / B) +
        (z % B ^ k + ((z / B ^ k) % B) * B ^ k) := by
      calc
        z = B ^ k * (B * ((z / B ^ k) / B) + (z / B ^ k) % B) + z % B ^ k := by
          conv_lhs => rw [hDivMod, hStep]
        _ = (B ^ k * B) * ((z / B ^ k) / B) +
            (z % B ^ k + ((z / B ^ k) % B) * B ^ k) := by ring
    have hLt : z % B ^ k + ((z / B ^ k) % B) * B ^ k < B ^ k * B := by
      have h1 : z % B ^ k < B ^ k := Nat.mod_lt z (pow_pos hB k)
      have h2 : (z / B ^ k) % B + 1 ≤ B := Nat.succ_le_of_lt (Nat.mod_lt _ hB)
      calc
        z % B ^ k + ((z / B ^ k) % B) * B ^ k < B ^ k + ((z / B ^ k) % B) * B ^ k :=
          Nat.add_lt_add_right h1 _
        _ = ((z / B ^ k) % B + 1) * B ^ k := by ring
        _ ≤ B * B ^ k := Nat.mul_le_mul_right _ h2
        _ = B ^ k * B := mul_comm _ _
    conv_rhs => rw [hEq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hLt]

/-- General base-`B` reconstruction: if `z < B ^ kz`, evaluating `splitCoeffs` at `B` yields `z`. -/
theorem evalVecPoly_splitCoeffs_of_lt {base : ℕ} (hBase : 1 < base) (kx ky kz x y z : ℕ)
    (hz : z < splitBase kx ky base x y ^ kz) :
    evalVecPoly (splitCoeffs kx ky kz base x y z) (splitBase kx ky base x y : ℤ) = (z : ℤ) := by
  have hB : 0 < splitBase kx ky base x y := splitBase_pos hBase kx ky x y
  unfold evalVecPoly
  have hNat : ∑ j : Fin kz,
      ((splitCoeffs kx ky kz base x y z).get j : ℤ) * (splitBase kx ky base x y : ℤ) ^ j.val =
      ((∑ j ∈ Finset.range kz,
        ((z / splitBase kx ky base x y ^ j) % splitBase kx ky base x y) *
          splitBase kx ky base x y ^ j : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [splitCoeffs_get]
  rw [hNat, sum_base_digits_eq_mod (splitBase kx ky base x y) hB z kz, Nat.mod_eq_of_lt hz]

/-- Polynomial reconstruction for the left operand (§2): `p(B) = x`. -/
theorem evalVecPoly_splitCoeffs_left {base kx : ℕ} (hBase : 1 < base) (hkx : 0 < kx)
    (ky x y : ℕ) :
    evalVecPoly (splitCoeffs kx ky kx base x y x) (splitBase kx ky base x y : ℤ) = (x : ℤ) :=
  evalVecPoly_splitCoeffs_of_lt hBase kx ky kx x y x (lt_splitBase_pow_left hBase hkx ky x y)

/-- Polynomial reconstruction for the right operand (§2): `q(B) = y`. -/
theorem evalVecPoly_splitCoeffs_right {base ky : ℕ} (hBase : 1 < base) (hky : 0 < ky)
    (kx x y : ℕ) :
    evalVecPoly (splitCoeffs kx ky ky base x y y) (splitBase kx ky base x y : ℤ) = (y : ℤ) :=
  evalVecPoly_splitCoeffs_of_lt hBase kx ky ky x y y (lt_splitBase_pow_right hBase hky kx x y)

/-! ### Semantic API for `maxEvalAbs`, `evalOverhead`, `baseCaseThreshold`, and `nextProblemSize` -/

/-- Every entry `points.get i` satisfies `|(points.get i)| ≤ maxEvalAbs kx ky points`. -/
theorem natAbs_le_maxEvalAbs (kx ky : ℕ) (points : Vector ℤ (kx + ky - 1))
    (i : Fin (kx + ky - 1)) : (points.get i).natAbs ≤ maxEvalAbs kx ky points :=
  Finset.le_sup (f := fun j : Fin (kx + ky - 1) ↦ (points.get j).natAbs) (Finset.mem_univ i)

/-- Rational cast of `evalVecPoly` expands as the corresponding sum over `Fin n`. -/
theorem evalVecPoly_cast_rat {n : ℕ} (coeffs : Vector ℕ n) (u : ℤ) :
    (evalVecPoly coeffs u : ℚ) = ∑ j : Fin n, (coeffs.get j : ℚ) * (u : ℚ) ^ j.val := by
  unfold evalVecPoly
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow]

/-- Evaluating a `Fin n`-indexed coefficient function `f ∘ Fin.val` via `evalVecPolyRat` equals
the `Finset.range n` sum `∑ j ∈ Finset.range n, f j * u ^ j`. -/
theorem evalVecPolyRat_comp_val {n : ℕ} (f : ℕ → ℚ) (u : ℚ) :
    evalVecPolyRat (fun j : Fin n ↦ f j.val) u = ∑ j ∈ Finset.range n, f j * u ^ j := by
  unfold evalVecPolyRat
  exact Fin.sum_univ_eq_sum_range (f := fun j ↦ f j * u ^ j) n

/-- Explicit quadratic expansion of `evalVecPoly` for 3-term coefficient vectors (Toom-3). -/
theorem evalVecPoly_three (coeffs : Vector ℕ 3) (u : ℤ) :
    evalVecPoly coeffs u =
      (coeffs.get 0 : ℤ) + (coeffs.get 1 : ℤ) * u + (coeffs.get 2 : ℤ) * u ^ 2 := by
  unfold evalVecPoly
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]

/-- Every member `p ∈ points` satisfies `p.natAbs ≤ maxEvalAbs kx ky points`. -/
theorem natAbs_le_maxEvalAbs_of_mem {kx ky : ℕ} {points : Vector ℤ (kx + ky - 1)} {p : ℤ}
    (hp : p ∈ points) : p.natAbs ≤ maxEvalAbs kx ky points := by
  rcases Vector.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
  exact natAbs_le_maxEvalAbs kx ky points ⟨i, hi⟩

/-- Characterization of upper bounds on `maxEvalAbs`. -/
theorem maxEvalAbs_le_iff (kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) (m : ℕ) :
    maxEvalAbs kx ky points ≤ m ↔ ∀ i : Fin (kx + ky - 1), (points.get i).natAbs ≤ m := by
  unfold maxEvalAbs
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- Evaluating `evalOverheadX` from a known value of `maxEvalAbs`. -/
theorem evalOverheadX_eq_of_maxEvalAbs {base kx ky v : ℕ} {points : Vector ℤ (kx + ky - 1)}
    (hv : maxEvalAbs kx ky points = v) :
    evalOverheadX base kx ky points = digitCount base (∑ j ∈ Finset.range kx, v ^ j : ℕ) := by
  unfold evalOverheadX
  rw [hv]

/-- Evaluating `evalOverheadY` from a known value of `maxEvalAbs`. -/
theorem evalOverheadY_eq_of_maxEvalAbs {base kx ky v : ℕ} {points : Vector ℤ (kx + ky - 1)}
    (hv : maxEvalAbs kx ky points = v) :
    evalOverheadY base kx ky points = digitCount base (∑ j ∈ Finset.range ky, v ^ j : ℕ) := by
  unfold evalOverheadY
  rw [hv]

/-- Evaluating `evalOverhead` from known values of `evalOverheadX` and `evalOverheadY`. -/
theorem evalOverhead_eq_of_parts {base kx ky cx cy : ℕ} {points : Vector ℤ (kx + ky - 1)}
    (hx : evalOverheadX base kx ky points = cx) (hy : evalOverheadY base kx ky points = cy) :
    evalOverhead base kx ky points = max cx cy + 1 := by
  unfold evalOverhead
  rw [hx, hy]

/-- Evaluating `baseCaseThreshold` from a known value of `evalOverhead`. -/
theorem baseCaseThreshold_eq_of_overhead {base kx ky c : ℕ} {points : Vector ℤ (kx + ky - 1)}
    (hc : evalOverhead base kx ky points = c) :
    baseCaseThreshold base kx ky points =
      ((c : ℚ) * (min kx ky : ℚ)) / ((min kx ky : ℚ) - 1) := by
  unfold baseCaseThreshold
  rw [hc]

/-- Coercion of `baseCaseThreshold` from `ℚ` to any characteristic-zero field
(in particular `ℝ`). -/
theorem ratCast_baseCaseThreshold (K : Type*) [Field K] [CharZero K]
    (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) :
    (baseCaseThreshold base kx ky points : K) =
      ((evalOverhead base kx ky points : K) * ((min kx ky : ℕ) : K)) /
        (((min kx ky : ℕ) : K) - 1) := by
  unfold baseCaseThreshold
  have hMin : (min (kx : ℚ) (ky : ℚ)) = ((min kx ky : ℕ) : ℚ) := (Nat.cast_min kx ky).symm
  simp only [hMin, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]

/-- `evalOverheadX + 1 ≤ evalOverhead`. -/
theorem evalOverheadX_add_one_le (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) :
    evalOverheadX base kx ky points + 1 ≤ evalOverhead base kx ky points :=
  Nat.add_le_add_right (le_max_left _ _) 1

/-- `evalOverheadY + 1 ≤ evalOverhead`. -/
theorem evalOverheadY_add_one_le (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) :
    evalOverheadY base kx ky points + 1 ≤ evalOverhead base kx ky points :=
  Nat.add_le_add_right (le_max_right _ _) 1

/-- `evalOverhead` is always at least `1`. -/
theorem evalOverhead_pos (base kx ky : ℕ) (points : Vector ℤ (kx + ky - 1)) :
    0 < evalOverhead base kx ky points := by
  unfold evalOverhead
  omega

/-- For `1 < kx` and `1 < ky`, `baseCaseThreshold` is nonnegative. -/
theorem baseCaseThreshold_nonneg {kx ky : ℕ} (hk : 1 < kx ∧ 1 < ky) (base : ℕ)
    (points : Vector ℤ (kx + ky - 1)) :
    0 ≤ baseCaseThreshold base kx ky points := by
  unfold baseCaseThreshold
  have hkMin : (1 : ℚ) < (min kx ky : ℚ) := by
    exact_mod_cast lt_min hk.1 hk.2
  have hNum : (0 : ℚ) ≤ (evalOverhead base kx ky points : ℚ) * (min kx ky : ℚ) := by positivity
  have hDen : (0 : ℚ) < (min kx ky : ℚ) - 1 := by linarith
  exact div_nonneg hNum (le_of_lt hDen)

/-- Multiplicative identity characterizing `baseCaseThreshold` (§3.3):
`θ * (k_min - 1) = C * k_min` whenever `1 < kx` and `1 < ky`. -/
theorem baseCaseThreshold_mul_sub_one {kx ky : ℕ} (hk : 1 < kx ∧ 1 < ky) (base : ℕ)
    (points : Vector ℤ (kx + ky - 1)) :
    baseCaseThreshold base kx ky points * ((min kx ky : ℚ) - 1) =
      (evalOverhead base kx ky points : ℚ) * (min kx ky : ℚ) := by
  unfold baseCaseThreshold
  have hkMin : (1 : ℚ) < (min kx ky : ℚ) := by
    exact_mod_cast lt_min hk.1 hk.2
  have hNe : (min kx ky : ℚ) - 1 ≠ 0 := by linarith
  exact div_mul_cancel₀ _ hNe

/-- Each pointwise subproblem size is bounded by `nextProblemSize`. -/
theorem problemSize_eval_le_nextProblemSize (base kx ky : ℕ) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1)) (i : Fin (kx + ky - 1)) :
    problemSize base
        (evalVecPoly (splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs) (points.get i))
        (evalVecPoly (splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs) (points.get i)) ≤
      nextProblemSize base kx ky x y points := by
  unfold nextProblemSize
  exact Finset.le_sup
    (f := fun j : Fin (kx + ky - 1) ↦
      problemSize base
        (evalVecPoly (splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs) (points.get j))
        (evalVecPoly (splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs) (points.get j)))
    (Finset.mem_univ i)

/-- Characterization of upper bounds on `nextProblemSize`. -/
theorem nextProblemSize_le_iff (base kx ky : ℕ) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1)) (m : ℕ) :
    nextProblemSize base kx ky x y points ≤ m ↔
      ∀ i : Fin (kx + ky - 1),
        problemSize base
          (evalVecPoly (splitCoeffs kx ky kx base x.natAbs y.natAbs x.natAbs) (points.get i))
          (evalVecPoly (splitCoeffs kx ky ky base x.natAbs y.natAbs y.natAbs) (points.get i)) ≤
        m := by
  unfold nextProblemSize
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]

/-- `nextProblemSize` depends only on `x.natAbs` and `y.natAbs`. -/
theorem nextProblemSize_natAbs (base kx ky : ℕ) (x y : ℤ)
    (points : Vector ℤ (kx + ky - 1)) :
    nextProblemSize base kx ky (x.natAbs : ℤ) (y.natAbs : ℤ) points =
      nextProblemSize base kx ky x y points := by
  simp [nextProblemSize, Int.natAbs_abs]

/-- Distinct integer nodes induce a Vandermonde matrix over `ℚ` with unit determinant (§2). -/
theorem vandermonde_isUnit_det {kx ky : ℕ} {points : Vector ℤ (kx + ky - 1)}
    (hInj : Function.Injective points.get) :
    IsUnit (Matrix.vandermonde fun i : Fin (kx + ky - 1) ↦ (points.get i : ℚ)).det := by
  have hInjQ : Function.Injective fun i : Fin (kx + ky - 1) ↦ (points.get i : ℚ) :=
    Int.cast_injective.comp hInj
  exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hInjQ)

/-- Rational Vandermonde interpolation recovers `coeffs` from its pointwise evaluations whenever
the evaluation nodes are distinct (§2). -/
theorem vandermondeInterpolate_vandermonde_mulVec {kx ky : ℕ}
    {points : Fin (kx + ky - 1) → ℚ} (hInj : Function.Injective points)
    (coeffs : Fin (kx + ky - 1) → ℚ) :
    vandermondeInterpolate kx ky points (Matrix.mulVec (Matrix.vandermonde points) coeffs) =
      coeffs := by
  have hUnit : IsUnit (Matrix.vandermonde points).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hInj)
  calc
    vandermondeInterpolate kx ky points (Matrix.mulVec (Matrix.vandermonde points) coeffs)
        = Matrix.mulVec ((Matrix.vandermonde points)⁻¹ * Matrix.vandermonde points) coeffs :=
      Matrix.mulVec_mulVec coeffs _ _
    _ = Matrix.mulVec 1 coeffs := by rw [Matrix.nonsing_inv_mul _ hUnit]
    _ = coeffs := Matrix.one_mulVec coeffs

end Papers.arxiv_2603_14038

end
