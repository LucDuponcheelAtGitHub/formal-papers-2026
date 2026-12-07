module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Factorisation

import Mathlib.Algebra.Order.Star.Real

/-!
# IEEE-754-2019 Signed-Zero Sign-Flip Invariance and Cancellation Witness

Companion module to `Papers.arxiv_2608_30933.Factorisation` completing Proposition 3.2
(`sections/s3_factorisation.tex`) under the full IEEE-754-2019 signed-zero arithmetic model
(`IEEE754Float`: `+0.0`, `-0.0`, nonzero finite reals, `±∞`, and `NaN` in any `BinaryFormat`):

1. **Unconditional numerical-value invariance** (`ieeeGiVecZ_sign_flip_toExtFloat`,
   `ieeeGiVecR_sign_flip_toExtFloat`): identifying `+0.0` and `-0.0` via `toExtFloat`, the
   computed `z` and `r` agree identically under `(J₁, J₂, R) ↦ (J₁ S, J₂ V, S R)` across normal,
   subnormal, underflow-to-zero, overflow-to-`±∞`, and `NaN` regimes.
2. **Strict bit-for-bit invariance under non-cancellation** (`ieeeGiVecZ_sign_flip_strict`,
   `ieeeGiVecR_sign_flip_strict`): including the sign bit of zero whenever no intermediate
   summation or subtraction cancels to zero.
3. **Signed-zero cancellation witness** (`errata_propInvariance_signedZero_counterexample`):
   explicit `Fin 2` `IsGIInvariant` witness where exact cancellation `(+1) + (-1) = +0.0` in
   `d₁` produces `r₀ = +0.0` versus `r̂₀ = -0.0` in `binary64Format`.

## Main declarations

- `Papers.arxiv_2608_30933.IEEE754Float`, `IEEE754Float.toExtFloat`, `IEEE754Float.ofReal`,
  `IEEE754Float.ofExtFloat`, `IEEE754Float.neg`, `IEEE754Float.signAct`.
- `Papers.arxiv_2608_30933.ieeeAdd`, `ieeeSub`, `ieeeMul`, `ieeeDiv`, `ieeeSum`, `ieeeDot`,
  `ieeeMulVec`, `ieeeBackSubStep`, `ieeeBackSubIter`, `ieeeBackSub`.
- `Papers.arxiv_2608_30933.ieeeGiVecZ_sign_flip_toExtFloat`, `ieeeGiVecR_sign_flip_toExtFloat`,
  `IeeeSumNoZero`, `ieeeGiVecZ_sign_flip_strict`, `ieeeGiVecR_sign_flip_strict`,
  `ieeeSignFlip_strict_nonvacuity_witness`, `errata_propInvariance_signedZero_counterexample`.
-/

public section

open Matrix
open FloatingPoint

namespace Papers.arxiv_2608_30933

section SignedZeroIEEE

/-- IEEE-754-2019 value distinguishing signed zeros `+0.0` (`zero false`) and `-0.0` (`zero true`),
nonzero finite reals, signed infinities `±∞`, and `NaN`. -/
inductive IEEE754Float where
  | zero (neg : Bool)
  | nonzero (val : ℝ) (hne : val ≠ 0)
  | inf (neg : Bool)
  | nan

namespace IEEE754Float

/-- Forget the sign bit of zero, mapping into `FloatingPoint.ExtFloat`. -/
@[expose] def toExtFloat : IEEE754Float → ExtFloat
  | .zero _ => .finite 0
  | .nonzero v _ => .finite v
  | .inf s => .inf s
  | .nan => .nan

@[simp] lemma toExtFloat_zero (s : Bool) : (zero s).toExtFloat = .finite 0 := rfl
@[simp] lemma toExtFloat_nonzero (v : ℝ) (hv : v ≠ 0) :
    (nonzero v hv).toExtFloat = .finite v := rfl
@[simp] lemma toExtFloat_inf (s : Bool) : (inf s).toExtFloat = .inf s := rfl
@[simp] lemma toExtFloat_nan : nan.toExtFloat = .nan := rfl

/-- Embed a real number into `IEEE754Float`, encoding `0` as `+0.0`. -/
@[expose] noncomputable def ofReal (x : ℝ) : IEEE754Float :=
  if hx : x = 0 then .zero false else .nonzero x hx

/-- Convert `ExtFloat` to `IEEE754Float`, assigning zero sign `negIfZero`. -/
@[expose] noncomputable def ofExtFloat (negIfZero : Bool) : ExtFloat → IEEE754Float
  | .finite x => if hx : x = 0 then .zero negIfZero else .nonzero x hx
  | .inf s => .inf s
  | .nan => .nan

@[simp] lemma toExtFloat_ofExtFloat (negIfZero : Bool) (z : ExtFloat) :
    (ofExtFloat negIfZero z).toExtFloat = z := by
  cases z with
  | finite x => by_cases hx : x = 0 <;> simp [ofExtFloat, toExtFloat, hx]
  | inf s => rfl
  | nan => rfl

@[simp] lemma toExtFloat_ofReal (x : ℝ) : (ofReal x).toExtFloat = .finite x := by
  by_cases hx : x = 0 <;> simp [ofReal, toExtFloat, hx]

/-- Exact IEEE-754 negation: flips the sign bit of `±0`, nonzero reals, and `±∞`. -/
@[expose] def neg : IEEE754Float → IEEE754Float
  | .zero s => .zero (!s)
  | .nonzero v hv => .nonzero (-v) (neg_ne_zero.mpr hv)
  | .inf s => .inf (!s)
  | .nan => .nan

@[simp] lemma neg_neg (z : IEEE754Float) : z.neg.neg = z := by
  cases z <;> simp [neg]

@[simp] lemma toExtFloat_neg (z : IEEE754Float) : z.neg.toExtFloat = z.toExtFloat.extNeg := by
  cases z <;> simp [neg, toExtFloat]

/-- Sign action on `IEEE754Float` for `s ∈ {1, -1}`. -/
@[expose] noncomputable def signAct (s : ℝ) (z : IEEE754Float) : IEEE754Float :=
  if s = 1 then z else z.neg

@[simp] lemma signAct_one (z : IEEE754Float) : signAct 1 z = z := by simp [signAct]
@[simp] lemma signAct_neg_one (z : IEEE754Float) : signAct (-1) z = z.neg := by
  have h : (-1 : ℝ) ≠ 1 := by norm_num
  simp [signAct, h]
lemma toExtFloat_signAct {s : ℝ} (hs : s = 1 ∨ s = -1) (z : IEEE754Float) :
    (signAct s z).toExtFloat = extSignAct s z.toExtFloat := by
  rcases hs with rfl | rfl <;> simp

end IEEE754Float

private lemma decide_neg_lt_zero {x : ℝ} (hx : x ≠ 0) :
    decide (-x < 0) = !decide (x < 0) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, not_lt.mpr (neg_pos.mpr h).le]
  · exact absurd rfl hx
  · simp [not_lt.mpr h.le, neg_neg_of_pos h]

private lemma ofExtFloat_extNeg (b : Bool) (z : ExtFloat) :
    IEEE754Float.ofExtFloat (!b) z.extNeg = (IEEE754Float.ofExtFloat b z).neg := by
  cases z with
  | finite x =>
    by_cases hx : x = 0 <;> simp [IEEE754Float.ofExtFloat, IEEE754Float.neg, hx, neg_ne_zero.mpr]
  | inf s => simp [IEEE754Float.ofExtFloat, IEEE754Float.neg]
  | nan => simp [IEEE754Float.ofExtFloat, IEEE754Float.neg]

/-- IEEE-754-2019 round-to-nearest-even addition with signed zero (§6.3):
`(-0) + (-0) = -0`, `(+0) + (-0) = +0`, and exact cancellation `x + (-x) = +0`. -/
@[expose] noncomputable def ieeeAdd (fmt : BinaryFormat) :
    IEEE754Float → IEEE754Float → IEEE754Float
  | .nan, _ | _, .nan => .nan
  | .inf s₁, .inf s₂ => if s₁ == s₂ then .inf s₁ else .nan
  | .inf s, _ | _, .inf s => .inf s
  | .zero s₁, .zero s₂ => .zero (s₁ && s₂)
  | .zero _, .nonzero v _ | .nonzero v _, .zero _ =>
    IEEE754Float.ofExtFloat (decide (v < 0)) (rnFormat fmt v)
  | .nonzero x _, .nonzero y _ =>
    if x + y = 0 then .zero false
    else IEEE754Float.ofExtFloat (decide (x + y < 0)) (rnFormat fmt (x + y))

/-- IEEE-754-2019 subtraction `a - b = a + (-b)`. -/
@[expose] noncomputable def ieeeSub (fmt : BinaryFormat) (a b : IEEE754Float) : IEEE754Float :=
  ieeeAdd fmt a b.neg

/-- IEEE-754-2019 multiplication with signed zero, `±∞`, and `NaN`. -/
@[expose] noncomputable def ieeeMul (fmt : BinaryFormat) :
    IEEE754Float → IEEE754Float → IEEE754Float
  | .nan, _ | _, .nan => .nan
  | .inf s₁, .inf s₂ => .inf (xor s₁ s₂)
  | .inf _, .zero _ | .zero _, .inf _ => .nan
  | .inf s, .nonzero y _ => .inf (xor s (decide (y < 0)))
  | .nonzero x _, .inf s => .inf (xor (decide (x < 0)) s)
  | .zero s₁, .zero s₂ => .zero (xor s₁ s₂)
  | .zero s, .nonzero y _ => .zero (xor s (decide (y < 0)))
  | .nonzero x _, .zero s => .zero (xor (decide (x < 0)) s)
  | .nonzero x _, .nonzero y _ =>
    IEEE754Float.ofExtFloat (xor (decide (x < 0)) (decide (y < 0))) (rnFormat fmt (x * y))

/-- IEEE-754-2019 division with signed zero, `±∞`, and `NaN`. -/
@[expose] noncomputable def ieeeDiv (fmt : BinaryFormat) :
    IEEE754Float → IEEE754Float → IEEE754Float
  | .nan, _ | _, .nan | .inf _, .inf _ | .zero _, .zero _ => .nan
  | .inf s₁, .zero s₂ => .inf (xor s₁ s₂)
  | .inf s, .nonzero y _ => .inf (xor s (decide (y < 0)))
  | .zero s₁, .inf s₂ => .zero (xor s₁ s₂)
  | .nonzero x _, .inf s => .zero (xor (decide (x < 0)) s)
  | .zero s, .nonzero y _ => .zero (xor s (decide (y < 0)))
  | .nonzero x _, .zero s => .inf (xor (decide (x < 0)) s)
  | .nonzero x _, .nonzero y _ =>
    IEEE754Float.ofExtFloat (xor (decide (x < 0)) (decide (y < 0))) (rnFormat fmt (x / y))

private lemma decide_zero_lt {x : ℝ} (hx : x ≠ 0) :
    decide (0 < x) = !decide (x < 0) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · exact absurd rfl hx
  · simp [h, not_lt.mpr h.le]

private lemma toExtFloat_ieeeAdd (fmt : BinaryFormat) (a b : IEEE754Float) :
    (ieeeAdd fmt a b).toExtFloat = extAdd fmt a.toExtFloat b.toExtFloat := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · by_cases h : x + y = 0 <;> simp [ieeeAdd, h]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · by_cases h : s₁ = s₂ <;> simp [ieeeAdd, h]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]
  · simp [ieeeAdd]

private lemma toExtFloat_ieeeSub (fmt : BinaryFormat) (a b : IEEE754Float) :
    (ieeeSub fmt a b).toExtFloat = extSub fmt a.toExtFloat b.toExtFloat := by
  rw [ieeeSub, toExtFloat_ieeeAdd, IEEE754Float.toExtFloat_neg, extSub_eq_extAdd_extNeg]

private lemma toExtFloat_ieeeMul (fmt : BinaryFormat) (a b : IEEE754Float) :
    (ieeeMul fmt a b).toExtFloat = extMul fmt a.toExtFloat b.toExtFloat := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul, hx]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul, hy]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]
  · simp [ieeeMul]

private lemma toExtFloat_ieeeDiv (fmt : BinaryFormat) (a b : IEEE754Float)
    (hb : ∀ s, b ≠ .zero s) :
    (ieeeDiv fmt a b).toExtFloat = extDiv fmt a.toExtFloat b.toExtFloat := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · exact absurd rfl (hb s₂)
  · simp [ieeeDiv, hy]
  · simp [ieeeDiv]
  · simp [ieeeDiv]
  · exact absurd rfl (hb s₂)
  · simp [ieeeDiv, hy]
  · simp [ieeeDiv]
  · simp [ieeeDiv]
  · exact absurd rfl (hb s₂)
  · simp [ieeeDiv]
  · simp [ieeeDiv]
  · simp [ieeeDiv]
  · exact absurd rfl (hb s₂)
  · simp [ieeeDiv]
  · simp [ieeeDiv]
  · simp [ieeeDiv]

private lemma ieeeMul_neg_left (fmt : BinaryFormat) (a b : IEEE754Float) :
    ieeeMul fmt a.neg b = (ieeeMul fmt a b).neg := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · simp [ieeeMul, IEEE754Float.neg]
  · simp [ieeeMul, IEEE754Float.neg]
  · rfl
  · rfl
  · simp [ieeeMul, IEEE754Float.neg, decide_zero_lt hx]
  · simp only [IEEE754Float.neg, ieeeMul, decide_neg_lt_zero hx]
    rw [show -x * y = -(x * y) by ring, rnFormat_neg,
      show (!decide (x < 0) ^^ decide (y < 0)) = !(decide (x < 0) ^^ decide (y < 0)) by
        cases decide (x < 0) <;> cases decide (y < 0) <;> rfl]
    exact ofExtFloat_extNeg _ _
  · simp [ieeeMul, IEEE754Float.neg, decide_zero_lt hx]
  · rfl
  · rfl
  · simp [ieeeMul, IEEE754Float.neg]
  · simp [ieeeMul, IEEE754Float.neg]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma ieeeMul_neg_right (fmt : BinaryFormat) (a b : IEEE754Float) :
    ieeeMul fmt a b.neg = (ieeeMul fmt a b).neg := by
  have hcomm : ∀ u v : IEEE754Float, ieeeMul fmt u v = ieeeMul fmt v u := by
    intro u v; cases u <;> cases v <;> simp [ieeeMul, Bool.xor_comm, mul_comm]
  rw [hcomm, ieeeMul_neg_left, hcomm]

private lemma ieeeMul_neg_neg (fmt : BinaryFormat) (a b : IEEE754Float) :
    ieeeMul fmt a.neg b.neg = ieeeMul fmt a b := by
  rw [ieeeMul_neg_left, ieeeMul_neg_right, IEEE754Float.neg_neg]

private lemma ieeeDiv_neg_neg (fmt : BinaryFormat) (a b : IEEE754Float) :
    ieeeDiv fmt a.neg b.neg = ieeeDiv fmt a b := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · rfl
  · simp [ieeeDiv, IEEE754Float.neg, decide_zero_lt hy]
  · simp [ieeeDiv, IEEE754Float.neg]
  · rfl
  · simp [ieeeDiv, IEEE754Float.neg, decide_zero_lt hx]
  · simp only [IEEE754Float.neg, ieeeDiv, decide_neg_lt_zero hx, decide_neg_lt_zero hy,
      neg_div_neg_eq]
    cases decide (x < 0) <;> cases decide (y < 0) <;> rfl
  · simp [ieeeDiv, IEEE754Float.neg, decide_zero_lt hx]
  · rfl
  · simp [ieeeDiv, IEEE754Float.neg]
  · simp [ieeeDiv, IEEE754Float.neg, decide_zero_lt hy]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma ieeeAdd_neg_strict (fmt : BinaryFormat) (a b : IEEE754Float)
    (hnz : (ieeeAdd fmt a b).toExtFloat ≠ .finite 0) :
    ieeeAdd fmt a.neg b.neg = (ieeeAdd fmt a b).neg := by
  rcases a with ⟨s₁⟩ | ⟨x, hx⟩ | ⟨s₁⟩ | ⟨⟩ <;> rcases b with ⟨s₂⟩ | ⟨y, hy⟩ | ⟨s₂⟩ | ⟨⟩
  · exact absurd rfl hnz
  · simp only [IEEE754Float.neg, ieeeAdd, decide_neg_lt_zero hy, rnFormat_neg]
    exact ofExtFloat_extNeg _ _
  · rfl
  · rfl
  · simp only [IEEE754Float.neg, ieeeAdd, decide_neg_lt_zero hx, rnFormat_neg]
    exact ofExtFloat_extNeg _ _
  · have hsum : x + y ≠ 0 := by
      intro h0; apply hnz; simp [ieeeAdd, h0, IEEE754Float.toExtFloat]
    have hneg : -x + -y ≠ 0 := by intro h0; apply hsum; linarith
    simp only [IEEE754Float.neg, ieeeAdd, hsum, hneg, ↓reduceIte]
    rw [show -x + -y = -(x + y) by ring, decide_neg_lt_zero hsum, rnFormat_neg]
    exact ofExtFloat_extNeg _ _
  · rfl
  · rfl
  · rfl
  · rfl
  · by_cases h : s₁ = s₂ <;> simp [IEEE754Float.neg, ieeeAdd, h]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private lemma ieeeSub_neg_strict (fmt : BinaryFormat) (a b : IEEE754Float)
    (hnz : (ieeeSub fmt a b).toExtFloat ≠ .finite 0) :
    ieeeSub fmt a.neg b.neg = (ieeeSub fmt a b).neg := by
  rw [ieeeSub, ieeeSub, IEEE754Float.neg_neg]
  rw [ieeeSub] at hnz
  have h := ieeeAdd_neg_strict fmt a b.neg hnz
  rwa [IEEE754Float.neg_neg] at h

private lemma ieeeSub_zero_neg_strict (fmt : BinaryFormat) (a : IEEE754Float) :
    ieeeSub fmt a.neg (.zero false) = (ieeeSub fmt a (.zero false)).neg := by
  rcases a with ⟨s⟩ | ⟨x, hx⟩ | ⟨s⟩ | ⟨⟩
  · simp [ieeeSub, ieeeAdd, IEEE754Float.neg]
  · simp only [IEEE754Float.neg, ieeeSub, ieeeAdd, decide_neg_lt_zero hx, rnFormat_neg]
    exact ofExtFloat_extNeg _ _
  · rfl
  · rfl

/-- Left-to-right `IEEE754Float` summation in IEEE-754 binary format `fmt`. -/
@[expose] noncomputable def ieeeSum (fmt : BinaryFormat) :
    {m : ℕ} → (Fin m → IEEE754Float) → IEEE754Float
  | 0, _ => .zero false
  | 1, x => x 0
  | _ + 2, x => ieeeAdd fmt (ieeeSum fmt (Fin.init x)) (x (Fin.last _))

/-- `IEEE754Float` inner product in IEEE-754 binary format `fmt`. -/
@[expose] noncomputable def ieeeDot (fmt : BinaryFormat) {m : ℕ}
    (x y : Fin m → IEEE754Float) : IEEE754Float :=
  ieeeSum fmt fun i ↦ ieeeMul fmt (x i) (y i)

/-- `IEEE754Float` matrix-vector product in IEEE-754 binary format `fmt`. -/
@[expose] noncomputable def ieeeMulVec (fmt : BinaryFormat) {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) IEEE754Float) (v : Fin r → IEEE754Float) :
    Fin m → IEEE754Float :=
  fun i ↦ ieeeDot fmt (M i) v

/-- Single back-substitution update step in `IEEE754Float` arithmetic for format `fmt`. -/
@[expose] noncomputable def ieeeBackSubStep (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) IEEE754Float) (b x : Fin k → IEEE754Float) (i : Fin k) :
    IEEE754Float :=
  ieeeDiv fmt
    (ieeeSub fmt (b i) (ieeeSum fmt fun t : Fin (k - (i.1 + 1)) ↦
      ieeeMul fmt (R i ⟨(i.1 + 1) + t.1, by omega⟩) (x ⟨(i.1 + 1) + t.1, by omega⟩)))
    (R i i)

/-- Recursive back-substitution sweep in `IEEE754Float` arithmetic for format `fmt`. -/
@[expose] noncomputable def ieeeBackSubIter (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) IEEE754Float) (b : Fin k → IEEE754Float) :
    ℕ → (Fin k → IEEE754Float)
  | 0 => fun _ ↦ .zero false
  | m + 1 => let x := ieeeBackSubIter fmt R b m; if h : m < k then
      Function.update x ⟨k - 1 - m, by omega⟩
        (ieeeBackSubStep fmt R b x ⟨k - 1 - m, by omega⟩)
    else x

/-- Upper-triangular back-substitution in `IEEE754Float` arithmetic for format `fmt`. -/
@[expose] noncomputable def ieeeBackSub (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) IEEE754Float) (b : Fin k → IEEE754Float) :
    Fin k → IEEE754Float :=
  ieeeBackSubIter fmt R b k

private lemma toExtFloat_ieeeSum (fmt : BinaryFormat) : ∀ {m : ℕ} (x : Fin m → IEEE754Float),
    (ieeeSum fmt x).toExtFloat = extSum fmt (IEEE754Float.toExtFloat ∘ x)
  | 0, _ => by rw [extSum_zero]; rfl
  | 1, _ => by rw [extSum_one]; rfl
  | _ + 2, x => by
    change (ieeeAdd fmt _ _).toExtFloat = _
    rw [extSum_add_two, toExtFloat_ieeeAdd, toExtFloat_ieeeSum fmt (Fin.init x)]; rfl

private lemma toExtFloat_ieeeDot (fmt : BinaryFormat) {m : ℕ} (x y : Fin m → IEEE754Float) :
    (ieeeDot fmt x y).toExtFloat =
      extDot fmt (IEEE754Float.toExtFloat ∘ x) (IEEE754Float.toExtFloat ∘ y) := by
  unfold ieeeDot; rw [extDot_eq, toExtFloat_ieeeSum]; congr 1; ext i
  exact toExtFloat_ieeeMul fmt (x i) (y i)

private lemma toExtFloat_ieeeMulVec (fmt : BinaryFormat) {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) (i : Fin m) :
    (ieeeMulVec fmt (M.map IEEE754Float.ofReal) (IEEE754Float.ofReal ∘ v) i).toExtFloat =
      extMulVec fmt (M.map ExtFloat.finite) (ExtFloat.finite ∘ v) i := by
  change (ieeeDot fmt _ _).toExtFloat = _
  rw [extMulVec_apply, toExtFloat_ieeeDot]; congr 1 <;> ext j <;> simp

private lemma toExtFloat_ieeeBackSub (fmt : BinaryFormat) {k : ℕ}
    (R : Matrix (Fin k) (Fin k) ℝ) (hdiag : ∀ i, R i i ≠ 0) (b : Fin k → IEEE754Float) :
    IEEE754Float.toExtFloat ∘ ieeeBackSub fmt (R.map IEEE754Float.ofReal) b =
      extBackSub fmt (R.map ExtFloat.finite) (IEEE754Float.toExtFloat ∘ b) := by
  suffices h : ∀ m i,
      (ieeeBackSubIter fmt (R.map IEEE754Float.ofReal) b m i).toExtFloat =
        extBackSubIter fmt (R.map ExtFloat.finite) (IEEE754Float.toExtFloat ∘ b) m i by
    ext i; rw [Function.comp_apply, extBackSub_eq]; exact h k i
  intro m; induction m with
  | zero => intro i; rw [extBackSubIter_zero]; rfl
  | succ r ih =>
    intro i; dsimp only [ieeeBackSubIter]; rw [extBackSubIter_succ]; split_ifs with hr
    · let idx : Fin k := ⟨k - 1 - r, by omega⟩
      by_cases hi : i = idx
      · rw [hi, Function.update_self, Function.update_self]
        dsimp only [ieeeBackSubStep]; rw [extBackSubStep_eq]
        have hnz : ∀ s, (R.map IEEE754Float.ofReal) idx idx ≠ .zero s := fun s ↦ by
          simp [IEEE754Float.ofReal, hdiag idx]
        rw [toExtFloat_ieeeDiv fmt _ _ hnz, toExtFloat_ieeeSub, toExtFloat_ieeeSum]
        congr 2
        · congr 1; ext t; rw [Function.comp_apply, toExtFloat_ieeeMul]
          dsimp only [idx]; simp only [Matrix.map_apply, IEEE754Float.toExtFloat_ofReal, ih]
        · simp only [Matrix.map_apply, IEEE754Float.toExtFloat_ofReal]; rfl
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ih i
    · exact ih i

/-- Unconditional IEEE-754-2019 numerical-value sign-flip invariance of `z` (forgetting only the
sign bit of zero via `toExtFloat`, covering overflow, subnormal underflow, signed zero, `NaN`). -/
theorem ieeeGiVecZ_sign_flip_toExtFloat (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hV : IsSignDiag V) (nStar : Fin n → ℝ) :
    IEEE754Float.toExtFloat ∘ ieeeMulVec fmt ((splitJ2 hkn J * V).map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ2 hkn J * V)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) =
      IEEE754Float.toExtFloat ∘ ieeeMulVec fmt ((splitJ2 hkn J).map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ2 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) := by
  ext i
  have step : ∀ (M : Matrix (Fin n) (Fin (n - k)) ℝ) (v : Fin (n - k) → IEEE754Float),
      (ieeeMulVec fmt (M.map IEEE754Float.ofReal) v i).toExtFloat =
        extMulVec fmt (M.map ExtFloat.finite) (IEEE754Float.toExtFloat ∘ v) i := fun M v ↦ by
    change (ieeeDot fmt _ _).toExtFloat = _
    rw [extMulVec_apply, toExtFloat_ieeeDot]; congr 1; ext j; simp
  rw [Function.comp_apply, step, Function.comp_apply, step]
  have hd : ∀ (M : Matrix (Fin n) (Fin (n - k)) ℝ),
      (IEEE754Float.toExtFloat ∘
        ieeeMulVec fmt (Mᵀ.map IEEE754Float.ofReal) (IEEE754Float.ofReal ∘ nStar)) =
      extMulVec fmt (Mᵀ.map ExtFloat.finite) (ExtFloat.finite ∘ nStar) := fun M ↦ by
    ext j; exact toExtFloat_ieeeMulVec fmt Mᵀ nStar j
  rw [hd (splitJ2 hkn J * V), hd (splitJ2 hkn J)]
  exact congrFun (extGiVecZ_sign_flip fmt hkn J hV nStar) i

/-- Unconditional IEEE-754-2019 numerical-value sign-flip invariance of `r` under
`(J₁, R) ↦ (J₁ * S, S * R)` (identifying `+0.0` and `-0.0` via `toExtFloat`, covering overflow,
subnormal underflow, signed zero, and `NaN`). -/
theorem ieeeGiVecR_sign_flip_toExtFloat (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) (hdiag : ∀ i, R i i ≠ 0)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S) (nStar : Fin n → ℝ) :
    IEEE754Float.toExtFloat ∘ ieeeBackSub fmt ((S * R).map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ1 hkn J * S)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) =
      IEEE754Float.toExtFloat ∘ ieeeBackSub fmt (R.map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) := by
  have hdiag' : ∀ i, (S * R) i i ≠ 0 := by
    obtain ⟨s, hs, rfl⟩ := (isSignDiag_iff S).mp hS; intro i; simp only [Matrix.diagonal_mul]
    exact mul_ne_zero (by rcases hs i with h | h <;> norm_num [h]) (hdiag i)
  rw [toExtFloat_ieeeBackSub fmt (S * R) hdiag', toExtFloat_ieeeBackSub fmt R hdiag]
  have hd : ∀ (M : Matrix (Fin k) (Fin n) ℝ),
      (IEEE754Float.toExtFloat ∘
        ieeeMulVec fmt (M.map IEEE754Float.ofReal) (IEEE754Float.ofReal ∘ nStar)) =
      extMulVec fmt (M.map ExtFloat.finite) (ExtFloat.finite ∘ nStar) := fun M ↦ by
    ext i; exact toExtFloat_ieeeMulVec fmt M nStar i
  rw [hd _, hd _]; exact extGiVecR_sign_flip fmt hkn J R hdiag hS nStar

/-- Sufficient non-cancellation condition for `ieeeSum` to commute strictly (including zero sign
bits) with `IEEE754Float.neg`: the sum is nonempty and no prefix sum of length `≥ 2` cancels to
zero. -/
@[expose] def IeeeSumNoZero : {m : ℕ} → BinaryFormat → (Fin m → IEEE754Float) → Prop
  | 0, _, _ => False
  | 1, _, _ => True
  | _ + 2, fmt, x =>
    (ieeeSum fmt x).toExtFloat ≠ .finite 0 ∧ IeeeSumNoZero fmt (Fin.init x)

private lemma ieeeSum_neg_strict (fmt : BinaryFormat) : ∀ {m : ℕ} (x : Fin m → IEEE754Float),
    IeeeSumNoZero fmt x →
    ieeeSum fmt (fun i ↦ (x i).neg) = (ieeeSum fmt x).neg
  | 0, _, h => h.elim
  | 1, _, _ => rfl
  | m + 2, x, ⟨hnz, hinit⟩ => by
    change ieeeAdd fmt (ieeeSum fmt (Fin.init fun i ↦ (x i).neg))
        (x (Fin.last (m + 1))).neg =
      (ieeeAdd fmt (ieeeSum fmt (Fin.init x)) (x (Fin.last (m + 1)))).neg
    rw [show Fin.init (fun i : Fin (m + 2) ↦ (x i).neg) =
        fun i ↦ (Fin.init x i).neg from rfl, ieeeSum_neg_strict fmt (Fin.init x) hinit]
    exact ieeeAdd_neg_strict fmt (ieeeSum fmt (Fin.init x)) (x (Fin.last (m + 1))) hnz

/-- Strict bit-for-bit `IEEE754Float` sign-flip invariance of `z` (including zero sign bits!)
when floating-point sign flips act entrywise via `IEEE754Float.signAct` (preserving `-0.0`) and
`d₂ = J₂ᵀ *ᵥ nStar` has no zero-cancellation in any summation step. -/
theorem ieeeGiVecZ_sign_flip_strict (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) {V : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (hV : IsSignDiag V) (nStar : Fin n → ℝ)
    (hnozero : ∀ j : Fin (n - k), IeeeSumNoZero fmt fun i : Fin n ↦
      ieeeMul fmt (IEEE754Float.ofReal (splitJ2 hkn J i j)) (IEEE754Float.ofReal (nStar i))) :
    let J2hat : Matrix (Fin n) (Fin (n - k)) IEEE754Float :=
      Matrix.of fun i j ↦ IEEE754Float.signAct (V j j) (IEEE754Float.ofReal (splitJ2 hkn J i j))
    ieeeMulVec fmt J2hat (ieeeMulVec fmt J2hatᵀ (IEEE754Float.ofReal ∘ nStar)) =
      ieeeMulVec fmt ((splitJ2 hkn J).map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ2 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) := by
  obtain ⟨v, hv, rfl⟩ := (isSignDiag_iff V).mp hV
  intro J2hat
  have hd2 : ieeeMulVec fmt J2hatᵀ (IEEE754Float.ofReal ∘ nStar) =
      fun j ↦ IEEE754Float.signAct (v j)
        (ieeeMulVec fmt ((splitJ2 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar) j) := by
    ext j
    have hvj : (Matrix.diagonal v) j j = v j := Matrix.diagonal_apply_eq v j
    rcases hv j with h | h
    · simp only [J2hat, ieeeMulVec, ieeeDot, Matrix.transpose_apply, Matrix.of_apply, hvj, h,
        IEEE754Float.signAct_one, Matrix.map_apply, Function.comp_apply]
    · simp only [J2hat, ieeeMulVec, ieeeDot, Matrix.transpose_apply, Matrix.of_apply, hvj, h,
        IEEE754Float.signAct_neg_one, Matrix.map_apply, Function.comp_apply]
      have hmul : (fun i : Fin n ↦ ieeeMul fmt (IEEE754Float.ofReal (splitJ2 hkn J i j)).neg
            (IEEE754Float.ofReal (nStar i))) =
          fun i : Fin n ↦ (ieeeMul fmt (IEEE754Float.ofReal (splitJ2 hkn J i j))
            (IEEE754Float.ofReal (nStar i))).neg := by
        ext i; exact ieeeMul_neg_left fmt _ _
      rw [hmul]; exact ieeeSum_neg_strict fmt _ (hnozero j)
  rw [hd2]; ext i; simp only [ieeeMulVec, ieeeDot]; congr 1; ext j
  have hvj : (Matrix.diagonal v) j j = v j := Matrix.diagonal_apply_eq v j
  rcases hv j with h | h
  · simp [J2hat, h]
  · simp only [J2hat, Matrix.of_apply, Matrix.map_apply, hvj, h, IEEE754Float.signAct_neg_one]
    exact ieeeMul_neg_neg fmt _ _

/-- Strict bit-for-bit `IEEE754Float` sign-flip invariance of `r` (including zero sign bits!)
when floating-point sign flips act entrywise via `IEEE754Float.signAct` (preserving `-0.0`) and
`d₁ = J₁ᵀ *ᵥ nStar` and the nonempty back-substitution sums/subtractions have no zero
cancellation. -/
theorem ieeeGiVecR_sign_flip_strict (fmt : BinaryFormat) {n k : ℕ} (hkn : k ≤ n)
    (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin k) (Fin k) ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : IsSignDiag S) (nStar : Fin n → ℝ)
    (hd1_nz : ∀ i : Fin k, IeeeSumNoZero fmt fun j : Fin n ↦
      ieeeMul fmt (IEEE754Float.ofReal (splitJ1 hkn J j i)) (IEEE754Float.ofReal (nStar j)))
    (hbs_nz : ∀ (m : ℕ) (hm : m < k),
      let idx : Fin k := ⟨k - 1 - m, by omega⟩
      let b := ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar)
      let x := ieeeBackSubIter fmt (R.map IEEE754Float.ofReal) b m
      let f := fun t : Fin (k - (idx.1 + 1)) ↦
        ieeeMul fmt (IEEE754Float.ofReal (R idx ⟨(idx.1 + 1) + t.1, by omega⟩))
          (x ⟨(idx.1 + 1) + t.1, by omega⟩)
      (idx.1 + 1 < k → IeeeSumNoZero fmt f) ∧
        (ieeeSub fmt (b idx) (ieeeSum fmt f)).toExtFloat ≠ .finite 0) :
    let J1hat : Matrix (Fin n) (Fin k) IEEE754Float :=
      Matrix.of fun i j ↦ IEEE754Float.signAct (S j j) (IEEE754Float.ofReal (splitJ1 hkn J i j))
    let Rhat : Matrix (Fin k) (Fin k) IEEE754Float :=
      Matrix.of fun i j ↦ IEEE754Float.signAct (S i i) (IEEE754Float.ofReal (R i j))
    ieeeBackSub fmt Rhat (ieeeMulVec fmt J1hatᵀ (IEEE754Float.ofReal ∘ nStar)) =
      ieeeBackSub fmt (R.map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) := by
  obtain ⟨s, hs, rfl⟩ := (isSignDiag_iff S).mp hS
  intro J1hat Rhat
  have hd1 : ieeeMulVec fmt J1hatᵀ (IEEE754Float.ofReal ∘ nStar) =
      fun i ↦ IEEE754Float.signAct (s i)
        (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar) i) := by
    ext i
    have hsi : (Matrix.diagonal s) i i = s i := Matrix.diagonal_apply_eq s i
    rcases hs i with h | h
    · simp only [J1hat, ieeeMulVec, ieeeDot, Matrix.transpose_apply, Matrix.of_apply, hsi, h,
        IEEE754Float.signAct_one, Matrix.map_apply, Function.comp_apply]
    · simp only [J1hat, ieeeMulVec, ieeeDot, Matrix.transpose_apply, Matrix.of_apply, hsi, h,
        IEEE754Float.signAct_neg_one, Matrix.map_apply, Function.comp_apply]
      have hmul : (fun j : Fin n ↦ ieeeMul fmt (IEEE754Float.ofReal (splitJ1 hkn J j i)).neg
            (IEEE754Float.ofReal (nStar j))) =
          fun j : Fin n ↦ (ieeeMul fmt (IEEE754Float.ofReal (splitJ1 hkn J j i))
            (IEEE754Float.ofReal (nStar j))).neg := by
        ext j; exact ieeeMul_neg_left fmt _ _
      rw [hmul]; exact ieeeSum_neg_strict fmt _ (hd1_nz i)
  rw [hd1]
  suffices h : ∀ m,
      ieeeBackSubIter fmt Rhat
        (fun i ↦ IEEE754Float.signAct (s i)
          (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar) i)) m =
      ieeeBackSubIter fmt (R.map IEEE754Float.ofReal)
        (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
          (IEEE754Float.ofReal ∘ nStar)) m by
    exact h k
  intro m; induction m with
  | zero => rfl
  | succ r ih =>
    dsimp only [ieeeBackSubIter]; rw [ih]; split_ifs with hr
    · congr 1; let idx : Fin k := ⟨k - 1 - r, by omega⟩
      dsimp only [ieeeBackSubStep]
      rcases hs idx with h | h
      · dsimp only [idx] at h
        simp [Rhat, Matrix.diagonal_apply_eq, h]
      · dsimp only [idx] at h
        simp only [Rhat, Matrix.of_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, h,
          IEEE754Float.signAct_neg_one]
        have ⟨hsum_nz, hsub_nz⟩ := hbs_nz r hr
        have hfn : (fun t : Fin (k - (idx.1 + 1)) ↦
              ieeeMul fmt (IEEE754Float.ofReal (R idx ⟨(idx.1 + 1) + t.1, by omega⟩)).neg
                (ieeeBackSubIter fmt (R.map IEEE754Float.ofReal)
                  (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
                    (IEEE754Float.ofReal ∘ nStar)) r ⟨(idx.1 + 1) + t.1, by omega⟩)) =
            fun t : Fin (k - (idx.1 + 1)) ↦
              (ieeeMul fmt (IEEE754Float.ofReal (R idx ⟨(idx.1 + 1) + t.1, by omega⟩))
                (ieeeBackSubIter fmt (R.map IEEE754Float.ofReal)
                  (ieeeMulVec fmt ((splitJ1 hkn J)ᵀ.map IEEE754Float.ofReal)
                    (IEEE754Float.ofReal ∘ nStar)) r ⟨(idx.1 + 1) + t.1, by omega⟩)).neg := by
          ext t; exact ieeeMul_neg_left fmt _ _
        dsimp only [idx] at hfn hsum_nz hsub_nz ⊢
        rw [hfn]
        by_cases hlt : (⟨k - 1 - r, by omega⟩ : Fin k).1 + 1 < k
        · rw [ieeeSum_neg_strict fmt _ (hsum_nz hlt), ieeeSub_neg_strict fmt _ _ hsub_nz]
          exact ieeeDiv_neg_neg fmt _ _
        · have hzero : k - ((⟨k - 1 - r, by omega⟩ : Fin k).1 + 1) = 0 := by omega
          have hempty : ∀ (g : Fin (k - ((⟨k - 1 - r, by omega⟩ : Fin k).1 + 1)) → IEEE754Float),
              ieeeSum fmt g = .zero false := by
            intro g; generalize hlen : k - ((⟨k - 1 - r, by omega⟩ : Fin k).1 + 1) = len at g
            rw [hzero] at hlen; subst hlen; rfl
          rw [hempty _, hempty _, ieeeSub_zero_neg_strict]
          exact ieeeDiv_neg_neg fmt _ _
    · rfl

/-- **Signed-zero bit-level witness (`prop:invariance`)**: on a valid `IsGIInvariant` `Fin 2`
factorisation (`G = (1/2) • 1`, `A = ![![1/2], ![-1/2]]`, `J = ![![1, 1], ![-1, 1]]`, `R = 1`) with
`nStar = ![1, 1]` and `S = -1`, exact cancellation `(+1) + (-1) = +0.0` in `d₁` makes IEEE-754
RNE arithmetic yield `r₀ = +0.0` (`.zero false`) for `(J, R)` and `r̂₀ = -0.0` (`.zero true`) for
`(J * diag(S, I), S * R)` — agreeing in mathematical value (`toExtFloat = .finite 0`), but
differing in the IEEE-754 zero sign bit. -/
theorem errata_propInvariance_signedZero_counterexample :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (J : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (nStar : Fin 2 → ℝ),
      G.PosDef ∧ IsGIInvariant (Nat.le_succ 1) G A J R ∧ IsUnit R ∧ IsSignDiag S ∧
        let r := ieeeBackSub binary64Format (R.map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar))
        let rHat := ieeeBackSub binary64Format ((S * R).map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format
            ((splitJ1 (Nat.le_succ 1) J * S)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar))
        r 0 = .zero false ∧ rHat 0 = .zero true ∧ rHat 0 ≠ r 0 ∧
          (rHat 0).toExtFloat = (r 0).toExtFloat := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![-(1 / 2 : ℝ)]]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := -1
  let nStar : Fin 2 → ℝ := ![1, 1]
  refine ⟨G, A, J, R, S, nStar, ?_, ?_, isUnit_one,
      (isSignDiag_iff S).mpr ⟨fun _ ↦ -1, fun _ ↦ Or.inr rfl, ?_⟩, ?_⟩
  · exact Matrix.PosDef.one.smul (by norm_num)
  · rw [isGIInvariant_def]; refine ⟨?_, Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [G, J, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      norm_num [J, A, R, splitJ1_def, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      norm_num [J, A, splitJ2_def, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j; simp [S]
  · have h1 : rnFormat binary64Format 1 = .finite 1 := by
      rw [rnFormat_eq_finite_self_iff binary64Format (by decide)]
      exact isFiniteBinaryFloat_one (by decide)
    have hneg1 : rnFormat binary64Format (-1) = .finite (-1) := by
      rw [rnFormat_neg, h1, ExtFloat.extNeg_finite]
    have hmul_pos : ieeeMul binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal 1) =
        IEEE754Float.ofReal 1 := by
      have hn1 : (1 : ℝ) ≠ 0 := one_ne_zero
      simp [IEEE754Float.ofReal, hn1, ieeeMul, h1, IEEE754Float.ofExtFloat]
    have hmul_neg : ieeeMul binary64Format (IEEE754Float.ofReal (-1)) (IEEE754Float.ofReal 1) =
        IEEE754Float.ofReal (-1) := by
      have hn1 : (1 : ℝ) ≠ 0 := one_ne_zero
      have hnn1 : (-1 : ℝ) ≠ 0 := by norm_num
      simp [IEEE754Float.ofReal, hn1, hnn1, ieeeMul, hneg1, IEEE754Float.ofExtFloat]
    have hadd1 : ieeeAdd binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal (-1)) =
        .zero false := by
      have hn1 : (1 : ℝ) ≠ 0 := one_ne_zero
      have hnn1 : (-1 : ℝ) ≠ 0 := by norm_num
      simp [IEEE754Float.ofReal, hn1, hnn1, ieeeAdd]
    have hadd2 : ieeeAdd binary64Format (IEEE754Float.ofReal (-1)) (IEEE754Float.ofReal 1) =
        .zero false := by
      have hn1 : (1 : ℝ) ≠ 0 := one_ne_zero
      have hnn1 : (-1 : ℝ) ≠ 0 := by norm_num
      simp [IEEE754Float.ofReal, hn1, hnn1, ieeeAdd]
    have hr0 : ieeeBackSub binary64Format (R.map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar)) 0 = .zero false := by
      have hd : ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar) 0 = .zero false := by
        have h00 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 0 = 1 := by simp [J]
        have h01 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 1 = -1 := by simp [J]
        change ieeeAdd binary64Format
          (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 0))
            (IEEE754Float.ofReal (nStar 0)))
          (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 1))
            (IEEE754Float.ofReal (nStar 1))) = .zero false
        rw [h00, h01]
        change ieeeAdd binary64Format
          (ieeeMul binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal 1))
          (ieeeMul binary64Format (IEEE754Float.ofReal (-1)) (IEEE754Float.ofReal 1)) = .zero false
        rw [hmul_pos, hmul_neg, hadd1]
      change ieeeDiv binary64Format (ieeeSub binary64Format _ (ieeeSum binary64Format _))
        (IEEE754Float.ofReal (R 0 0)) = .zero false
      rw [show (⟨1 - 1 - 0, by omega⟩ : Fin 1) = 0 from rfl, hd]
      have hempty : ∀ g : Fin 0 → IEEE754Float, ieeeSum binary64Format g = .zero false :=
        fun _ ↦ rfl
      rw [hempty _, show R 0 0 = 1 from rfl]
      simp [ieeeSub, ieeeAdd, IEEE754Float.neg, IEEE754Float.ofReal, ieeeDiv]
    have hrHat0 : ieeeBackSub binary64Format ((S * R).map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format
            ((splitJ1 (Nat.le_succ 1) J * S)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar)) 0 = .zero true := by
      have hd : ieeeMulVec binary64Format
            ((splitJ1 (Nat.le_succ 1) J * S)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar) 0 = .zero false := by
        have h00 : (splitJ1 (Nat.le_succ 1) J * S)ᵀ 0 0 = -1 := by simp [J, S]
        have h01 : (splitJ1 (Nat.le_succ 1) J * S)ᵀ 0 1 = 1 := by simp [J, S]
        change ieeeAdd binary64Format
          (ieeeMul binary64Format
            (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J * S)ᵀ 0 0))
            (IEEE754Float.ofReal (nStar 0)))
          (ieeeMul binary64Format
            (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J * S)ᵀ 0 1))
            (IEEE754Float.ofReal (nStar 1))) = .zero false
        rw [h00, h01]
        change ieeeAdd binary64Format
          (ieeeMul binary64Format (IEEE754Float.ofReal (-1)) (IEEE754Float.ofReal 1))
          (ieeeMul binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal 1)) = .zero false
        rw [hmul_neg, hmul_pos, hadd2]
      change ieeeDiv binary64Format (ieeeSub binary64Format _ (ieeeSum binary64Format _))
        (IEEE754Float.ofReal ((S * R) 0 0)) = .zero true
      rw [show (⟨1 - 1 - 0, by omega⟩ : Fin 1) = 0 from rfl, hd]
      have hempty : ∀ g : Fin 0 → IEEE754Float, ieeeSum binary64Format g = .zero false :=
        fun _ ↦ rfl
      rw [hempty _, show (S * R) 0 0 = -1 from by simp [S, R]]
      simp [ieeeSub, ieeeAdd, IEEE754Float.neg, IEEE754Float.ofReal,
        show (-1 : ℝ) ≠ 0 by norm_num, ieeeDiv]
    exact ⟨hr0, hrHat0, by rw [hr0, hrHat0]; simp, by rw [hr0, hrHat0]; rfl⟩

/-- **Non-vacuity witness for strict IEEE-754 sign-flip invariance (`prop:invariance`)**: on a
non-degenerate `Fin 2` `IsGIInvariant` factorisation (`G = (1/2) • 1`, `A = ![![1/2], ![-1/2]]`,
`J = ![![1, 1], ![-1, 1]]`, `R = 1`, `S = -1`, `V = -1`, `nStar = ![2, 1]`), every entry of `G`,
`A`, `J`, and `nStar` is nonzero, `IeeeSumNoZero` and the back-substitution non-cancellation
hypotheses hold simultaneously in `binary64Format`, and both `ieeeGiVecZ_sign_flip_strict` and
`ieeeGiVecR_sign_flip_strict` apply to yield nonzero invariant bit-for-bit vectors. -/
theorem ieeeSignFlip_strict_nonvacuity_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 1) ℝ)
      (J : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ) (nStar : Fin 2 → ℝ),
      G.PosDef ∧ IsGIInvariant (Nat.le_succ 1) G A J R ∧ IsUnit R ∧
        IsSignDiag S ∧ IsSignDiag V ∧
        (∀ j : Fin (2 - 1), IeeeSumNoZero binary64Format fun i : Fin 2 ↦
          ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J i j))
            (IEEE754Float.ofReal (nStar i))) ∧
        (∀ i : Fin 1, IeeeSumNoZero binary64Format fun j : Fin 2 ↦
          ieeeMul binary64Format (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J j i))
            (IEEE754Float.ofReal (nStar j))) ∧
        (∀ (m : ℕ) (_hm : m < 1),
          let idx : Fin 1 := ⟨1 - 1 - m, by omega⟩
          let b := ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar)
          let x := ieeeBackSubIter binary64Format (R.map IEEE754Float.ofReal) b m
          let f := fun t : Fin (1 - (idx.1 + 1)) ↦
            ieeeMul binary64Format (IEEE754Float.ofReal (R idx ⟨(idx.1 + 1) + t.1, by omega⟩))
              (x ⟨(idx.1 + 1) + t.1, by omega⟩)
          (idx.1 + 1 < 1 → IeeeSumNoZero binary64Format f) ∧
            (ieeeSub binary64Format (b idx) (ieeeSum binary64Format f)).toExtFloat ≠ .finite 0) ∧
        (let J2hat : Matrix (Fin 2) (Fin (2 - 1)) IEEE754Float := Matrix.of fun i j ↦
          IEEE754Float.signAct (V j j) (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J i j))
        let z := ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J).map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar))
        ieeeMulVec binary64Format J2hat
          (ieeeMulVec binary64Format J2hatᵀ (IEEE754Float.ofReal ∘ nStar)) = z ∧
          z ≠ fun _ ↦ .zero false) ∧
        (let J1hat : Matrix (Fin 2) (Fin 1) IEEE754Float := Matrix.of fun i j ↦
          IEEE754Float.signAct (S j j) (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J i j))
        let Rhat : Matrix (Fin 1) (Fin 1) IEEE754Float := Matrix.of fun i j ↦
          IEEE754Float.signAct (S i i) (IEEE754Float.ofReal (R i j))
        let r := ieeeBackSub binary64Format (R.map IEEE754Float.ofReal)
          (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
            (IEEE754Float.ofReal ∘ nStar))
        ieeeBackSub binary64Format Rhat
          (ieeeMulVec binary64Format J1hatᵀ (IEEE754Float.ofReal ∘ nStar)) = r ∧
          r 0 = IEEE754Float.ofReal 1) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![-(1 / 2 : ℝ)]]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![-1, 1]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := -1
  let V : Matrix (Fin 1) (Fin 1) ℝ := -1
  let nStar : Fin 2 → ℝ := ![2, 1]
  have hG : G.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hinv : IsGIInvariant (Nat.le_succ 1) G A J R := by
    rw [isGIInvariant_def]; refine ⟨?_, Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [G, J, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      norm_num [J, A, R, splitJ1_def, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      norm_num [J, A, splitJ2_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : IsSignDiag S := (isSignDiag_iff S).mpr ⟨fun _ ↦ -1, fun _ ↦ Or.inr rfl, by
    ext i j; fin_cases i; fin_cases j; simp [S]⟩
  have hV : IsSignDiag V := (isSignDiag_iff V).mpr ⟨fun _ ↦ -1, fun _ ↦ Or.inr rfl, by
    ext i j; fin_cases i; fin_cases j; simp [V]⟩
  have h1 : rnFormat binary64Format 1 = .finite 1 := by
    rw [rnFormat_eq_finite_self_iff binary64Format (by decide)]
    exact isFiniteBinaryFloat_one (by decide)
  have hneg1 : rnFormat binary64Format (-1) = .finite (-1) := by
    rw [rnFormat_neg, h1, ExtFloat.extNeg_finite]
  have h2 : rnFormat binary64Format 2 = .finite 2 := by
    rw [rnFormat_eq_finite_self_iff binary64Format (by decide), isFiniteBinaryFloat_iff]
    refine Or.inr (Or.inl ⟨1, (2 : ℤ) ^ 52, by decide, by decide, by decide, by decide, ?_⟩)
    simp [binary64Format]; norm_num
  have h3 : rnFormat binary64Format 3 = .finite 3 := by
    rw [rnFormat_eq_finite_self_iff binary64Format (by decide), isFiniteBinaryFloat_iff]
    refine Or.inr (Or.inl ⟨1, 3 * (2 : ℤ) ^ 51, by decide, by decide, by decide, by decide, ?_⟩)
    simp [binary64Format]; norm_num
  have hmul21 : ieeeMul binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal 2) =
      IEEE754Float.ofReal 2 := by
    simp [IEEE754Float.ofReal, ieeeMul, h2, IEEE754Float.ofExtFloat]
  have hmul_neg1 : ieeeMul binary64Format (IEEE754Float.ofReal (-1)) (IEEE754Float.ofReal 1) =
      IEEE754Float.ofReal (-1) := by
    simp [IEEE754Float.ofReal, show (-1 : ℝ) ≠ 0 by norm_num, ieeeMul, hneg1,
      IEEE754Float.ofExtFloat]
  have hmul11 : ieeeMul binary64Format (IEEE754Float.ofReal 1) (IEEE754Float.ofReal 1) =
      IEEE754Float.ofReal 1 := by
    simp [IEEE754Float.ofReal, ieeeMul, h1, IEEE754Float.ofExtFloat]
  have hd2_nz : ∀ j : Fin (2 - 1), IeeeSumNoZero binary64Format fun i : Fin 2 ↦
      ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J i j))
        (IEEE754Float.ofReal (nStar i)) := fun j ↦ by
    obtain rfl : j = 0 := Fin.ext (by omega)
    have h00 : splitJ2 (Nat.le_succ 1) J 0 0 = 1 := by simp [J]
    have h10 : splitJ2 (Nat.le_succ 1) J 1 0 = 1 := by simp [J]
    refine ⟨?_, trivial⟩
    have hsum : (ieeeSum binary64Format fun i : Fin 2 ↦
        ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J i 0))
          (IEEE754Float.ofReal (nStar i))) = IEEE754Float.ofReal 3 := by
      change ieeeAdd binary64Format
        (ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J 0 0))
          (IEEE754Float.ofReal (nStar 0)))
        (ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J 1 0))
          (IEEE754Float.ofReal (nStar 1))) = IEEE754Float.ofReal 3
      rw [h00, h10]; simp only [nStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmul21, hmul11]
      simp [IEEE754Float.ofReal, ieeeAdd, show (2 : ℝ) + 1 = 3 by norm_num, h3,
        IEEE754Float.ofExtFloat]
    rw [hsum, IEEE754Float.toExtFloat_ofReal]; simp
  have hd1_nz : ∀ i : Fin 1, IeeeSumNoZero binary64Format fun j : Fin 2 ↦
      ieeeMul binary64Format (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J j i))
        (IEEE754Float.ofReal (nStar j)) := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h00 : splitJ1 (Nat.le_succ 1) J 0 0 = 1 := by simp [J]
    have h10 : splitJ1 (Nat.le_succ 1) J 1 0 = -1 := by simp [J]
    refine ⟨?_, trivial⟩
    have hsum : (ieeeSum binary64Format fun j : Fin 2 ↦
        ieeeMul binary64Format (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J j 0))
          (IEEE754Float.ofReal (nStar j))) = IEEE754Float.ofReal 1 := by
      change ieeeAdd binary64Format
        (ieeeMul binary64Format (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J 0 0))
          (IEEE754Float.ofReal (nStar 0)))
        (ieeeMul binary64Format (IEEE754Float.ofReal (splitJ1 (Nat.le_succ 1) J 1 0))
          (IEEE754Float.ofReal (nStar 1))) = IEEE754Float.ofReal 1
      rw [h00, h10]; simp only [nStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmul21, hmul_neg1]
      simp [IEEE754Float.ofReal, show (-1 : ℝ) ≠ 0 by norm_num, ieeeAdd,
        show (2 : ℝ) + -1 = 1 by norm_num, h1, IEEE754Float.ofExtFloat]
    rw [hsum, IEEE754Float.toExtFloat_ofReal]; simp
  have hbs_nz : ∀ (m : ℕ) (hm : m < 1),
      let idx : Fin 1 := ⟨1 - 1 - m, by omega⟩
      let b := ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar)
      let x := ieeeBackSubIter binary64Format (R.map IEEE754Float.ofReal) b m
      let f := fun t : Fin (1 - (idx.1 + 1)) ↦
        ieeeMul binary64Format (IEEE754Float.ofReal (R idx ⟨(idx.1 + 1) + t.1, by omega⟩))
          (x ⟨(idx.1 + 1) + t.1, by omega⟩)
      (idx.1 + 1 < 1 → IeeeSumNoZero binary64Format f) ∧
        (ieeeSub binary64Format (b idx) (ieeeSum binary64Format f)).toExtFloat ≠ .finite 0 := by
    intro m hm; obtain rfl : m = 0 := by omega
    refine ⟨fun h ↦ by omega, ?_⟩
    have hb0 : ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) 0 = IEEE754Float.ofReal 1 := by
      have h00 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 0 = 1 := by simp [splitJ1_def, J]
      have h01 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 1 = -1 := by simp [splitJ1_def, J]
      change ieeeAdd binary64Format
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 0))
          (IEEE754Float.ofReal (nStar 0)))
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 1))
          (IEEE754Float.ofReal (nStar 1))) = IEEE754Float.ofReal 1
      rw [h00, h01]; simp only [nStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmul21, hmul_neg1]
      simp [IEEE754Float.ofReal, show (-1 : ℝ) ≠ 0 by norm_num, ieeeAdd,
        show (2 : ℝ) + -1 = 1 by norm_num, h1, IEEE754Float.ofExtFloat]
    have hempty : ∀ g : Fin 0 → IEEE754Float, ieeeSum binary64Format g = .zero false := fun _ ↦ rfl
    change (ieeeSub binary64Format
      (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) ⟨1 - 1 - 0, by omega⟩)
      (ieeeSum binary64Format _)).toExtFloat ≠ .finite 0
    rw [hempty _]
    change (ieeeSub binary64Format
      (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) 0) (.zero false)).toExtFloat ≠ .finite 0
    rw [hb0]
    simp [ieeeSub, ieeeAdd, IEEE754Float.neg, IEEE754Float.ofReal, h1]
  have hz_eq := ieeeGiVecZ_sign_flip_strict binary64Format (Nat.le_succ 1) J hV nStar hd2_nz
  have hr_eq := ieeeGiVecR_sign_flip_strict binary64Format (Nat.le_succ 1) J R hS nStar
    hd1_nz hbs_nz
  have hz_ne : ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J).map IEEE754Float.ofReal)
      (ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar)) ≠ fun _ ↦ .zero false := by
    intro hzero
    have hd2_0 : ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) 0 = IEEE754Float.ofReal 3 := by
      have h00 : (splitJ2 (Nat.le_succ 1) J)ᵀ 0 0 = 1 := by simp [splitJ2_def, J]
      have h01 : (splitJ2 (Nat.le_succ 1) J)ᵀ 0 1 = 1 := by simp [splitJ2_def, J]
      change ieeeAdd binary64Format
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ2 (Nat.le_succ 1) J)ᵀ 0 0))
          (IEEE754Float.ofReal (nStar 0)))
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ2 (Nat.le_succ 1) J)ᵀ 0 1))
          (IEEE754Float.ofReal (nStar 1))) = IEEE754Float.ofReal 3
      rw [h00, h01]; simp only [nStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmul21, hmul11]
      simp [IEEE754Float.ofReal, ieeeAdd, show (2 : ℝ) + 1 = 3 by norm_num, h3,
        IEEE754Float.ofExtFloat]
    have h0 := congrFun hzero 0
    have hj00 : splitJ2 (Nat.le_succ 1) J 0 0 = 1 := by simp [J]
    change ieeeMul binary64Format (IEEE754Float.ofReal (splitJ2 (Nat.le_succ 1) J 0 0))
      (ieeeMulVec binary64Format ((splitJ2 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) 0) = .zero false at h0
    rw [hj00, hd2_0] at h0
    simp [IEEE754Float.ofReal, ieeeMul, h3, IEEE754Float.ofExtFloat] at h0
  have hr_val : ieeeBackSub binary64Format (R.map IEEE754Float.ofReal)
      (ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar)) 0 = IEEE754Float.ofReal 1 := by
    have hb0 : ieeeMulVec binary64Format ((splitJ1 (Nat.le_succ 1) J)ᵀ.map IEEE754Float.ofReal)
        (IEEE754Float.ofReal ∘ nStar) 0 = IEEE754Float.ofReal 1 := by
      have h00 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 0 = 1 := by simp [splitJ1_def, J]
      have h01 : (splitJ1 (Nat.le_succ 1) J)ᵀ 0 1 = -1 := by simp [splitJ1_def, J]
      change ieeeAdd binary64Format
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 0))
          (IEEE754Float.ofReal (nStar 0)))
        (ieeeMul binary64Format (IEEE754Float.ofReal ((splitJ1 (Nat.le_succ 1) J)ᵀ 0 1))
          (IEEE754Float.ofReal (nStar 1))) = IEEE754Float.ofReal 1
      rw [h00, h01]; simp only [nStar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hmul21, hmul_neg1]
      simp [IEEE754Float.ofReal, show (-1 : ℝ) ≠ 0 by norm_num, ieeeAdd,
        show (2 : ℝ) + -1 = 1 by norm_num, h1, IEEE754Float.ofExtFloat]
    change ieeeDiv binary64Format (ieeeSub binary64Format _ (ieeeSum binary64Format _))
      (IEEE754Float.ofReal (R 0 0)) = IEEE754Float.ofReal 1
    rw [show (⟨1 - 1 - 0, by omega⟩ : Fin 1) = 0 from rfl, hb0]
    have hempty : ∀ g : Fin 0 → IEEE754Float, ieeeSum binary64Format g = .zero false := fun _ ↦ rfl
    rw [hempty _, show R 0 0 = 1 from rfl]
    simp [ieeeSub, ieeeAdd, IEEE754Float.neg, IEEE754Float.ofReal, ieeeDiv, h1,
      IEEE754Float.ofExtFloat]
  exact ⟨G, A, J, R, S, V, nStar, hG, hinv, isUnit_one, hS, hV, hd2_nz, hd1_nz, hbs_nz,
    ⟨hz_eq, hz_ne⟩, ⟨hr_eq, hr_val⟩⟩

end SignedZeroIEEE

end Papers.arxiv_2608_30933
