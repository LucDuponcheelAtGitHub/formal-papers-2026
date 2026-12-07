module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Idempotent
public import Papers.arxiv_2602_21207.Preliminaries

/-!
# Three-Sign Cancellation Hypernumbers: Universe, Sectors, and Multiplication

Formalization of Sections 3.1 and 3.2 (`\label{subsec:universe-embedding}` and
`\label{subsec:multiplicative}`) of Jaehwan Kim, *Three-sign cancellation hypernumber systems and
associator curvature* (`arXiv:2602.21207v1`).

## Main declarations

- **Universe, sectors, and embedding (`def:H-universe`–`lem:embedding-basic`)**:
  `Hypernumber.ext_sgn_mag`, `posSector_eq_preimage`, `negSector_eq_preimage`,
  `lambdaSector_eq_preimage`, `iemb_injective`, `mem_Rc_iff`, `Rc_eq_union`.
- **Multiplicative structure (`def:sign-monoid`–`prop:H-idempotents`)**:
  `NonzeroSign.instCommMonoid`, `NonzeroSign.isIdempotentElem_lambda`, `Sign4.mul`,
  `Hypernumber.instCommMonoidWithZero`, `Hypernumber.instNoZeroDivisors`,
  `Hypernumber.isUnit_iff_sgn_pos_or_neg`, `Hypernumber.isUnit_iff_mem_pos_or_neg`,
  `Hypernumber.ofPos_unit_inv`, `Hypernumber.ofNeg_unit_inv`, `unitsEquivRealUnits`,
  `isIdempotentElem_iff`.

## Source correspondence

- `\label{def:H-universe}`, `\label{rem:sign-partition}`: `Hypernumber.ext_sgn_mag`,
  `posSector_eq_preimage`, `negSector_eq_preimage`, `lambdaSector_eq_preimage`,
  `mem_sectors_of_ne_zero`, sector disjointness lemmas.
- `\label{def:real-embedding}`, `\label{lem:embedding-basic}`, `\label{rem:Rc-inline}`:
  `iemb_injective`, `sgn_iemb`, `mag_iemb`, `mem_Rc_iff`, `Rc_eq_union`.
- `\label{def:sign-monoid}`–`\label{prop:H-monoid}`: `NonzeroSign.instCommMonoid`,
  `NonzeroSign.isIdempotentElem_lambda`, `Sign4.mul`, `Hypernumber.instCommMonoidWithZero`.
- `\label{prop:H-units}`, `\label{prop:H-idempotents}`, `\label{rem:H-mult-summary}`:
  `Hypernumber.isUnit_iff_sgn_pos_or_neg`, `Hypernumber.isUnit_iff_mem_pos_or_neg`,
  `Hypernumber.ofPos_unit_inv`, `Hypernumber.ofNeg_unit_inv`, `unitsEquivRealUnits`,
  `Hypernumber.instNoZeroDivisors`, `isIdempotentElem_iff`, `Hypernumber.ofLambda_one_mul`.
-/

public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Universe, Sign, Magnitude, Sectors, and Real Embedding -/

namespace Hypernumber

/-- Definitional unfolding of `Hypernumber.ofPos`. -/
lemma ofPos_def (a : ℝ) (ha : 0 < a) : ofPos a ha = .of .pos a ha := rfl
/-- Definitional unfolding of `Hypernumber.ofNeg`. -/
lemma ofNeg_def (a : ℝ) (ha : 0 < a) : ofNeg a ha = .of .neg a ha := rfl
/-- Definitional unfolding of `Hypernumber.ofLambda`. -/
lemma ofLambda_def (a : ℝ) (ha : 0 < a) : ofLambda a ha = .of .lambda a ha := rfl

private lemma cases_sign {P : Hypernumber → Prop} (zero : P 0)
    (pos : ∀ a (ha : 0 < a), P (ofPos a ha)) (neg : ∀ a (ha : 0 < a), P (ofNeg a ha))
    (lambda : ∀ a (ha : 0 < a), P (ofLambda a ha)) : ∀ x, P x
  | .zero => zero
  | .of .pos a ha => pos a ha
  | .of .neg a ha => neg a ha
  | .of .lambda a ha => lambda a ha

@[simp] theorem of_ne_zero (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) : Hypernumber.of σ a ha ≠ 0 := by
  intro h; cases h
@[simp] theorem ofPos_ne_zero (a : ℝ) (ha : 0 < a) : ofPos a ha ≠ 0 := of_ne_zero .pos a ha
@[simp] theorem ofNeg_ne_zero (a : ℝ) (ha : 0 < a) : ofNeg a ha ≠ 0 := of_ne_zero .neg a ha
@[simp] theorem ofLambda_ne_zero (a : ℝ) (ha : 0 < a) : ofLambda a ha ≠ 0 := of_ne_zero .lambda a ha

@[grind =] theorem of_inj {σ₁ σ₂ : NonzeroSign} {a₁ a₂ : ℝ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂} :
    Hypernumber.of σ₁ a₁ ha₁ = Hypernumber.of σ₂ a₂ ha₂ ↔ σ₁ = σ₂ ∧ a₁ = a₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; rfl⟩
@[simp, grind =] theorem ofPos_inj {a₁ a₂ : ℝ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂} :
    ofPos a₁ ha₁ = ofPos a₂ ha₂ ↔ a₁ = a₂ := by simp [ofPos_def]
@[simp, grind =] theorem ofNeg_inj {a₁ a₂ : ℝ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂} :
    ofNeg a₁ ha₁ = ofNeg a₂ ha₂ ↔ a₁ = a₂ := by simp [ofNeg_def]
@[simp, grind =] theorem ofLambda_inj {a₁ a₂ : ℝ} {ha₁ : 0 < a₁} {ha₂ : 0 < a₂} :
    ofLambda a₁ ha₁ = ofLambda a₂ ha₂ ↔ a₁ = a₂ := by simp [ofLambda_def]

@[simp] theorem ofPos_ne_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofPos a ha ≠ ofNeg b hb := by simp [ofPos_def, ofNeg_def]
@[simp] theorem ofNeg_ne_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofNeg a ha ≠ ofPos b hb := by simp [ofNeg_def, ofPos_def]
@[simp] theorem ofPos_ne_ofLambda (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofPos a ha ≠ ofLambda b hb := by simp [ofPos_def, ofLambda_def]
@[simp] theorem ofLambda_ne_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofLambda a ha ≠ ofPos b hb := by simp [ofLambda_def, ofPos_def]
@[simp] theorem ofNeg_ne_ofLambda (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofNeg a ha ≠ ofLambda b hb := by simp [ofNeg_def, ofLambda_def]
@[simp] theorem ofLambda_ne_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofLambda a ha ≠ ofNeg b hb := by simp [ofLambda_def, ofNeg_def]

/-- Definitional characterization of `Hypernumber.sgn`. -/
lemma sgn_def (x : Hypernumber) :
    x.sgn = Hypernumber.casesOn x .zero (fun σ _ _ ↦ σ.toSign4) := by cases x <;> rfl
/-- Definitional characterization of `Hypernumber.mag`. -/
lemma mag_def (x : Hypernumber) :
    x.mag = Hypernumber.casesOn x 0 (fun _ a _ ↦ a) := by cases x <;> rfl

@[simp, grind =] theorem sgn_zero : (0 : Hypernumber).sgn = 0 := rfl
@[simp, grind =] theorem sgn_of (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) :
    (Hypernumber.of σ a ha).sgn = σ.toSign4 := rfl
@[simp, grind =] theorem sgn_ofPos (a : ℝ) (ha : 0 < a) : (ofPos a ha).sgn = .pos := rfl
@[simp, grind =] theorem sgn_ofNeg (a : ℝ) (ha : 0 < a) : (ofNeg a ha).sgn = .neg := rfl
@[simp, grind =] theorem sgn_ofLambda (a : ℝ) (ha : 0 < a) : (ofLambda a ha).sgn = .lambda := rfl

@[simp, grind =] theorem mag_zero : (0 : Hypernumber).mag = 0 := rfl
@[simp, grind =] theorem mag_of (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) :
    (Hypernumber.of σ a ha).mag = a := rfl
@[simp, grind =] theorem mag_ofPos (a : ℝ) (ha : 0 < a) : (ofPos a ha).mag = a := rfl
@[simp, grind =] theorem mag_ofNeg (a : ℝ) (ha : 0 < a) : (ofNeg a ha).mag = a := rfl
@[simp, grind =] theorem mag_ofLambda (a : ℝ) (ha : 0 < a) : (ofLambda a ha).mag = a := rfl

/-- Magnitude of any hypernumber is nonnegative. -/
theorem mag_nonneg (x : Hypernumber) : 0 ≤ x.mag := by
  cases x using cases_sign with | zero => simp | _ _ ha => exact ha.le
/-- Every nonzero hypernumber has strictly positive magnitude. -/
theorem mag_pos_of_ne_zero {x : Hypernumber} (hx : x ≠ 0) : 0 < x.mag := by
  cases x using cases_sign with | zero => exact False.elim (hx rfl) | _ a ha => exact ha
@[simp, grind =] theorem sgn_eq_zero_iff {x : Hypernumber} : x.sgn = 0 ↔ x = 0 := by
  cases x using cases_sign <;> simp [← Sign4.zero_eq]
/-- A hypernumber equals `0` if and only if its sign is `0`. -/
theorem eq_zero_iff_sgn_eq_zero {x : Hypernumber} : x = 0 ↔ x.sgn = 0 := sgn_eq_zero_iff.symm
@[simp, grind =] theorem mag_eq_zero_iff {x : Hypernumber} : x.mag = 0 ↔ x = 0 := by
  cases x using cases_sign with | zero => simp | _ _ ha => simp [ha.ne']
/-- A hypernumber equals `0` if and only if its magnitude is `0`. -/
theorem eq_zero_iff_mag_eq_zero {x : Hypernumber} : x = 0 ↔ x.mag = 0 := mag_eq_zero_iff.symm

/-- Two hypernumbers are equal if they have the same sign and the same magnitude. -/
theorem ext_sgn_mag {x y : Hypernumber} (hs : x.sgn = y.sgn) (hm : x.mag = y.mag) : x = y := by
  cases x using cases_sign <;> cases y using cases_sign <;> simp_all
/-- Extensionality characterization of `Hypernumber` equality via sign and magnitude. -/
theorem ext_sgn_mag_iff {x y : Hypernumber} : x = y ↔ x.sgn = y.sgn ∧ x.mag = y.mag :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hs, hm⟩ ↦ ext_sgn_mag hs hm⟩

end Hypernumber

/-- Definitional unfolding of `posSector`. -/
lemma posSector_def : posSector = {x : Hypernumber | x.sgn = .pos} := rfl
/-- Definitional unfolding of `negSector`. -/
lemma negSector_def : negSector = {x : Hypernumber | x.sgn = .neg} := rfl
/-- Definitional unfolding of `lambdaSector`. -/
lemma lambdaSector_def : lambdaSector = {x : Hypernumber | x.sgn = .lambda} := rfl

@[simp, grind =] theorem mem_posSector_iff {x : Hypernumber} : x ∈ posSector ↔ x.sgn = .pos :=
  Iff.of_eq Set.mem_ofPred_eq
@[simp, grind =] theorem mem_negSector_iff {x : Hypernumber} : x ∈ negSector ↔ x.sgn = .neg :=
  Iff.of_eq Set.mem_ofPred_eq
@[simp, grind =] theorem mem_lambdaSector_iff {x : Hypernumber} : x ∈ lambdaSector ↔
  x.sgn = .lambda :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Fiber characterization `H₊ = sgn⁻¹(+)`. -/
theorem posSector_eq_preimage : posSector = Hypernumber.sgn ⁻¹' {.pos} := rfl
/-- Fiber characterization `H₋ = sgn⁻¹(-)`. -/
theorem negSector_eq_preimage : negSector = Hypernumber.sgn ⁻¹' {.neg} := rfl
/-- Fiber characterization `H_Λ = sgn⁻¹(Λ)`. -/
theorem lambdaSector_eq_preimage : lambdaSector = Hypernumber.sgn ⁻¹' {.lambda} := rfl

/-- Every nonzero hypernumber lies in one of the three sign sectors `H₊`, `H₋`, `H_Λ`. -/
theorem mem_sectors_of_ne_zero {x : Hypernumber} (hx : x ≠ 0) :
    x ∈ posSector ∨ x ∈ negSector ∨ x ∈ lambdaSector := by
  cases x with | zero => exact False.elim (hx rfl) | of σ _ _ => cases σ <;> simp
/-- `posSector` and `negSector` are disjoint. -/
theorem posSector_disjoint_negSector : Disjoint posSector negSector :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have h := (mem_posSector_iff.mp h₁).symm.trans (mem_negSector_iff.mp h₂); cases h
/-- `posSector` and `lambdaSector` are disjoint. -/
theorem posSector_disjoint_lambdaSector : Disjoint posSector lambdaSector :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have h := (mem_posSector_iff.mp h₁).symm.trans (mem_lambdaSector_iff.mp h₂); cases h
/-- `negSector` and `lambdaSector` are disjoint. -/
theorem negSector_disjoint_lambdaSector : Disjoint negSector lambdaSector :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    have h := (mem_negSector_iff.mp h₁).symm.trans (mem_lambdaSector_iff.mp h₂); cases h

/-- Definitional unfolding of `iemb`. -/
lemma iemb_def (r : ℝ) : iemb r = if hr : 0 < r then Hypernumber.ofPos r hr
    else if hr' : r < 0 then Hypernumber.ofNeg (-r) (neg_pos.mpr hr') else 0 := rfl
/-- Definitional unfolding of `Rc`. -/
lemma Rc_def : Rc = Set.range iemb := rfl

@[simp, grind =] theorem iemb_zero : iemb 0 = 0 := by simp [iemb_def]
@[simp, grind =] theorem iemb_of_pos {r : ℝ} (hr : 0 < r) :
    iemb r = Hypernumber.ofPos r hr := by simp [iemb_def, hr]
@[simp, grind =] theorem iemb_of_neg {r : ℝ} (hr : r < 0) :
    iemb r = Hypernumber.ofNeg (-r) (neg_pos.mpr hr) := by simp [iemb_def, hr, not_lt_of_gt hr]

/-- Sign compatibility `(iemb r).sgn = realSign4 r`. -/
@[simp, grind =] theorem sgn_iemb (r : ℝ) : (iemb r).sgn = realSign4 r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> simp [*]
/-- Magnitude compatibility `(iemb r).mag = |r|`. -/
@[simp, grind =] theorem mag_iemb (r : ℝ) : (iemb r).mag = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> simp [*, abs_of_neg, abs_of_pos]

/-- The real embedding `iemb : ℝ → Hypernumber` is injective. -/
theorem iemb_injective : Function.Injective iemb := by
  intro r₁ r₂ h
  have hs := congrArg Hypernumber.sgn h; have hm := congrArg Hypernumber.mag h
  simp only [sgn_iemb, mag_iemb] at hs hm
  rcases lt_trichotomy r₁ 0 with hr₁ | rfl | hr₁ <;>
    rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂ <;> simp_all [abs_of_neg, abs_of_pos]
@[simp, grind =] theorem iemb_inj {r₁ r₂ : ℝ} : iemb r₁ = iemb r₂ ↔ r₁ = r₂ :=
  iemb_injective.eq_iff
@[simp, grind =] theorem iemb_eq_zero_iff {r : ℝ} : iemb r = 0 ↔ r = 0 := by
  rw [← iemb_zero, iemb_inj]

/-- Membership characterization for the classical real line `Rc`. -/
theorem mem_Rc_iff {x : Hypernumber} : x ∈ Rc ↔ x = 0 ∨ x.sgn = .pos ∨ x.sgn = .neg := by
  rw [Rc_def, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact .inr (.inr (by simp [hr]))
    · exact .inl (by simp)
    · exact .inr (.inl (by simp [hr]))
  · rintro (rfl | hs | hs)
    · exact ⟨0, iemb_zero⟩
    · cases x using Hypernumber.cases_sign with
      | zero | neg _ _ | lambda _ _ => simp at hs
      | pos a ha => exact ⟨a, iemb_of_pos ha⟩
    · cases x using Hypernumber.cases_sign with
      | zero | pos _ _ | lambda _ _ => simp at hs
      | neg a ha =>
        exact ⟨-a, by apply Hypernumber.ext_sgn_mag <;> simp [neg_lt_zero.mpr ha]⟩

/-- Sector decomposition of the classical real line `Rc = {0} ∪ H₊ ∪ H₋`. -/
theorem Rc_eq_union : Rc = {0} ∪ posSector ∪ negSector := by
  ext x
  simp only [mem_Rc_iff, Set.mem_union, Set.mem_singleton_iff, mem_posSector_iff,
    mem_negSector_iff, or_assoc]

/-! ### 2. Multiplicative Sign Monoid, Multiplication, Units, and Idempotents -/

namespace NonzeroSign

/-- Multiplicative operation on `NonzeroSign = {+, -, Λ}`. -/
@[expose] protected def mul : NonzeroSign → NonzeroSign → NonzeroSign
  | .pos, τ => τ
  | .neg, .pos => .neg
  | .neg, .neg => .pos
  | .neg, .lambda => .lambda
  | .lambda, _ => .lambda

/-- Multiplicative identity `+` in `NonzeroSign`. -/
instance instOne : One NonzeroSign := ⟨.pos⟩
/-- Multiplication on `NonzeroSign`. -/
instance instMul : Mul NonzeroSign := ⟨NonzeroSign.mul⟩
/-- Definitional characterization of multiplication on `NonzeroSign`. -/
lemma mul_def (σ τ : NonzeroSign) : σ * τ = NonzeroSign.mul σ τ := rfl
@[simp, grind =] lemma one_eq_pos : (1 : NonzeroSign) = .pos := rfl
@[simp, grind =] theorem pos_mul (σ : NonzeroSign) : NonzeroSign.pos * σ = σ := by cases σ <;> rfl
@[simp, grind =] theorem mul_pos (σ : NonzeroSign) : σ * NonzeroSign.pos = σ := by cases σ <;> rfl
@[simp, grind =] theorem neg_mul_neg : NonzeroSign.neg * NonzeroSign.neg = .pos := rfl
@[simp, grind =] theorem mul_lambda (σ : NonzeroSign) : σ * NonzeroSign.lambda = .lambda := by
  cases σ <;> rfl
@[simp, grind =] theorem lambda_mul (σ : NonzeroSign) : NonzeroSign.lambda * σ = .lambda := by
  cases σ <;> rfl

/-- `NonzeroSign` forms a commutative monoid with identity `+`. -/
instance instCommMonoid : CommMonoid NonzeroSign where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- `NonzeroSign.lambda` is multiplicatively idempotent. -/
theorem isIdempotentElem_lambda : IsIdempotentElem NonzeroSign.lambda := rfl

end NonzeroSign

namespace Sign4

/-- Multiplication on `Sign4 = {0, +, -, Λ}` with `0` absorbing. -/
@[expose] protected def mul : Sign4 → Sign4 → Sign4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos, τ => τ
  | .neg, .pos => .neg
  | .neg, .neg => .pos
  | .neg, .lambda => .lambda
  | .lambda, _ => .lambda

/-- Multiplication instance on `Sign4`. -/
instance instMul : Mul Sign4 := ⟨Sign4.mul⟩
/-- Definitional unfolding of `Sign4` multiplication. -/
lemma mul_def (a b : Sign4) : a * b = Sign4.mul a b := rfl
@[simp, grind =] theorem zero_mul (σ : Sign4) : (0 : Sign4) * σ = 0 := rfl
@[simp, grind =] theorem mul_zero (σ : Sign4) : σ * (0 : Sign4) = 0 := by cases σ <;> rfl
@[simp, grind =] theorem pos_mul (σ : Sign4) : Sign4.pos * σ = σ := by cases σ <;> rfl
@[simp, grind =] theorem mul_pos (σ : Sign4) : σ * Sign4.pos = σ := by cases σ <;> rfl
@[simp, grind =] theorem neg_mul_neg : Sign4.neg * Sign4.neg = .pos := rfl
@[simp, grind =] theorem neg_mul_lambda : Sign4.neg * Sign4.lambda = .lambda := rfl
@[simp, grind =] theorem lambda_mul_neg : Sign4.lambda * Sign4.neg = .lambda := rfl
@[simp, grind =] theorem lambda_mul_lambda : Sign4.lambda * Sign4.lambda = .lambda := rfl
@[simp, grind =] theorem toSign4_mul (σ τ : NonzeroSign) :
    (σ * τ).toSign4 = σ.toSign4 * τ.toSign4 := by cases σ <;> cases τ <;> rfl
/-- Commutativity of multiplication on `Sign4`. -/
theorem mul_comm (a b : Sign4) : a * b = b * a := by cases a <;> cases b <;> rfl
/-- Associativity of multiplication on `Sign4`. -/
theorem mul_assoc (a b c : Sign4) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
@[simp, grind =] theorem mul_eq_zero_iff {a b : Sign4} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  cases a <;> cases b <;> simp [mul_def, Sign4.mul, ← Sign4.zero_eq]

end Sign4

/-- `realSign4` is multiplicative on `ℝ`. -/
@[simp, grind =] theorem realSign4_mul (x y : ℝ) : realSign4 (x * y) =
  realSign4 x * realSign4 y := by
  rw [realSign4_def, realSign4_def, realSign4_def, realSign_mul]
  cases realSign x <;> cases realSign y <;>
    simp [SignHyperfield.zero_eq, SignHyperfield.one_eq]

namespace Hypernumber

/-- Multiplicative identity `1_H = (+, 1)` of `Hypernumber`. -/
instance instOne : One Hypernumber := ⟨ofPos 1 one_pos⟩
/-- Definitional unfolding of `1 : Hypernumber`. -/
lemma one_def : (1 : Hypernumber) = ofPos 1 one_pos := rfl
@[simp, grind =] theorem ofPos_one (h : (0 : ℝ) < 1 := one_pos) : ofPos 1 h = 1 := rfl
@[simp, grind =] theorem sgn_one : (1 : Hypernumber).sgn = .pos := rfl
@[simp, grind =] theorem mag_one : (1 : Hypernumber).mag = 1 := rfl
@[simp] theorem one_ne_zero : (1 : Hypernumber) ≠ 0 := by
  rw [one_def]; exact ofPos_ne_zero 1 one_pos

/-- Multiplication on `Hypernumber`: `0` absorbs, and `(σ, a) · (τ, b) = (σ * τ, a * b)`. -/
@[expose] protected def mul : Hypernumber → Hypernumber → Hypernumber
  | .zero, _ => .zero
  | _, .zero => .zero
  | .of σ a ha, .of τ b hb => .of (σ * τ) (a * b) (mul_pos ha hb)

/-- Multiplication instance on `Hypernumber`. -/
instance instMul : Mul Hypernumber := ⟨Hypernumber.mul⟩
/-- Definitional unfolding of `Hypernumber` multiplication. -/
lemma mul_def (x y : Hypernumber) : x * y = Hypernumber.mul x y := rfl
@[simp, grind =] theorem mul_of (σ τ : NonzeroSign) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Hypernumber.of σ a ha * Hypernumber.of τ b hb =
      Hypernumber.of (σ * τ) (a * b) (_root_.mul_pos ha hb) := rfl
@[simp, grind =] theorem ofPos_mul_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofPos a ha * ofPos b hb = ofPos (a * b) (_root_.mul_pos ha hb) := rfl
@[simp, grind =] theorem ofPos_mul_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofPos a ha * ofNeg b hb = ofNeg (a * b) (_root_.mul_pos ha hb) := rfl
@[simp, grind =] theorem ofNeg_mul_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofNeg a ha * ofPos b hb = ofNeg (a * b) (_root_.mul_pos ha hb) := rfl
@[simp, grind =] theorem ofNeg_mul_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofNeg a ha * ofNeg b hb = ofPos (a * b) (_root_.mul_pos ha hb) := rfl
@[simp, grind =] theorem ofLambda_mul_of (σ : NonzeroSign) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ofLambda a ha * Hypernumber.of σ b hb = ofLambda (a * b) (_root_.mul_pos ha hb) := by
  simp [ofLambda_def]
@[simp, grind =] theorem of_mul_ofLambda (σ : NonzeroSign) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Hypernumber.of σ a ha * ofLambda b hb = ofLambda (a * b) (_root_.mul_pos ha hb) := by
  simp [ofLambda_def]
/-- `(Λ, 1)` acts as a multiplicative projector onto the `Λ`-sector. -/
theorem ofLambda_one_mul (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) :
    ofLambda 1 one_pos * Hypernumber.of σ a ha = ofLambda a ha := by simp [ofLambda_mul_of]

/-- Sign of a product equals the product of signs in `Sign4`. -/
@[simp, grind =] theorem sgn_mul (x y : Hypernumber) : (x * y).sgn = x.sgn * y.sgn := by
  cases x with
  | zero => simp [mul_def, Hypernumber.mul, zero_eq]
  | of σ a ha => cases y with
    | zero => simp [mul_def, Hypernumber.mul, zero_eq] | of τ b hb => simp [mul_of]
/-- Magnitude of a product equals the product of magnitudes. -/
@[simp, grind =] theorem mag_mul (x y : Hypernumber) : (x * y).mag = x.mag * y.mag := by
  cases x with
  | zero => simp [mul_def, Hypernumber.mul, zero_eq]
  | of σ a ha => cases y with
    | zero => simp [mul_def, Hypernumber.mul, zero_eq] | of τ b hb => simp [mul_of]

/-- `Hypernumber` forms a commutative monoid with absorbing zero `0` under multiplication. -/
instance instCommMonoidWithZero : CommMonoidWithZero Hypernumber where
  mul_assoc x y z := by apply ext_sgn_mag <;> simp [Sign4.mul_assoc, _root_.mul_assoc]
  one_mul x := by apply ext_sgn_mag <;> simp
  mul_one x := by apply ext_sgn_mag <;> simp
  mul_comm x y := by apply ext_sgn_mag <;> simp [Sign4.mul_comm, _root_.mul_comm]
  zero_mul x := rfl
  mul_zero x := by cases x <;> rfl

/-- `Hypernumber` has no nonzero zero divisors. -/
instance instNoZeroDivisors : NoZeroDivisors Hypernumber where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hs : x.sgn * y.sgn = 0 := by rw [← sgn_mul, h, sgn_zero]
    rw [Sign4.mul_eq_zero_iff] at hs
    exact hs.imp eq_zero_iff_sgn_eq_zero.mpr eq_zero_iff_sgn_eq_zero.mpr

/-- Left inverse product for `(+, a)`: `(+, a⁻¹) * (+, a) = 1`. -/
theorem ofPos_inv_mul (a : ℝ) (ha : 0 < a) :
    ofPos a⁻¹ (inv_pos.mpr ha) * ofPos a ha = 1 := by apply ext_sgn_mag <;> simp [ha.ne']
/-- Right inverse product for `(+, a)`: `(+, a) * (+, a⁻¹) = 1`. -/
theorem ofPos_mul_inv (a : ℝ) (ha : 0 < a) :
    ofPos a ha * ofPos a⁻¹ (inv_pos.mpr ha) = 1 := by rw [mul_comm, ofPos_inv_mul]
/-- Left inverse product for `(-, a)`: `(-, a⁻¹) * (-, a) = 1`. -/
theorem ofNeg_inv_mul (a : ℝ) (ha : 0 < a) :
    ofNeg a⁻¹ (inv_pos.mpr ha) * ofNeg a ha = 1 := by apply ext_sgn_mag <;> simp [ha.ne']
/-- Right inverse product for `(-, a)`: `(-, a) * (-, a⁻¹) = 1`. -/
theorem ofNeg_mul_inv (a : ℝ) (ha : 0 < a) :
    ofNeg a ha * ofNeg a⁻¹ (inv_pos.mpr ha) = 1 := by rw [mul_comm, ofNeg_inv_mul]
/-- Every positive hypernumber `(+, a)` is a multiplicative unit. -/
theorem isUnit_ofPos (a : ℝ) (ha : 0 < a) : IsUnit (ofPos a ha) :=
  ⟨⟨ofPos a ha, ofPos a⁻¹ (inv_pos.mpr ha), ofPos_mul_inv a ha, ofPos_inv_mul a ha⟩, rfl⟩
/-- Every negative hypernumber `(-, a)` is a multiplicative unit. -/
theorem isUnit_ofNeg (a : ℝ) (ha : 0 < a) : IsUnit (ofNeg a ha) :=
  ⟨⟨ofNeg a ha, ofNeg a⁻¹ (inv_pos.mpr ha), ofNeg_mul_inv a ha, ofNeg_inv_mul a ha⟩, rfl⟩

/-- Explicit unit inverse `(+, a)⁻¹ = (+, a⁻¹)` in `Hypernumberˣ`. -/
theorem ofPos_unit_inv {u : Hypernumberˣ} {a : ℝ} {ha : 0 < a}
    (hu : (u : Hypernumber) = ofPos a ha) :
    ((u⁻¹ : Hypernumberˣ) : Hypernumber) = ofPos a⁻¹ (inv_pos.mpr ha) := by
  have hinv := congrArg (ofPos a⁻¹ (inv_pos.mpr ha) * ·) (Units.mul_inv u)
  rw [hu, ← _root_.mul_assoc, mul_comm (ofPos a⁻¹ _), ofPos_mul_inv a ha, one_mul, mul_one] at hinv
  exact hinv

/-- Explicit unit inverse `(-, a)⁻¹ = (-, a⁻¹)` in `Hypernumberˣ`. -/
theorem ofNeg_unit_inv {u : Hypernumberˣ} {a : ℝ} {ha : 0 < a}
    (hu : (u : Hypernumber) = ofNeg a ha) :
    ((u⁻¹ : Hypernumberˣ) : Hypernumber) = ofNeg a⁻¹ (inv_pos.mpr ha) := by
  have hinv := congrArg (ofNeg a⁻¹ (inv_pos.mpr ha) * ·) (Units.mul_inv u)
  rw [hu, ← _root_.mul_assoc, mul_comm (ofNeg a⁻¹ _), ofNeg_mul_inv a ha, one_mul, mul_one] at hinv
  exact hinv

/-- No `Λ`-sector element `(Λ, a)` is a multiplicative unit. -/
theorem not_isUnit_ofLambda (a : ℝ) (ha : 0 < a) : ¬IsUnit (ofLambda a ha) := by
  rintro ⟨u, hu⟩
  have h1 : ((u : Hypernumber) * (u⁻¹ : Hypernumberˣ)).sgn = .pos := by rw [Units.mul_inv, sgn_one]
  rw [sgn_mul, hu, sgn_ofLambda] at h1
  cases hs : ((u⁻¹ : Hypernumberˣ) : Hypernumber).sgn <;> simp [hs, Sign4.zero_eq] at h1

/-- Characterization of multiplicative units in `Hypernumber` by sign `+` or `-`. -/
theorem isUnit_iff_sgn_pos_or_neg {x : Hypernumber} :
    IsUnit x ↔ x.sgn = .pos ∨ x.sgn = .neg := by
  cases x using cases_sign with
  | zero => simp [one_ne_zero.symm]
  | pos a ha => exact ⟨fun _ ↦ .inl rfl, fun _ ↦ isUnit_ofPos a ha⟩
  | neg a ha => exact ⟨fun _ ↦ .inr rfl, fun _ ↦ isUnit_ofNeg a ha⟩
  | lambda a ha => exact ⟨fun h ↦ False.elim (not_isUnit_ofLambda a ha h),
      fun h ↦ by rcases h with h | h <;> simp at h⟩

/-- Sector characterization of multiplicative units: `IsUnit x ↔ x ∈ posSector ∨ x ∈ negSector`. -/
theorem isUnit_iff_mem_pos_or_neg {x : Hypernumber} :
    IsUnit x ↔ x ∈ posSector ∨ x ∈ negSector := by
  rw [isUnit_iff_sgn_pos_or_neg, mem_posSector_iff, mem_negSector_iff]

end Hypernumber

/-- The real embedding `iemb` maps `1` to `1`. -/
@[grind =] theorem iemb_one : iemb 1 = 1 := by rw [iemb_of_pos one_pos, Hypernumber.one_def]
/-- The real embedding `iemb : ℝ → Hypernumber` preserves multiplication. -/
@[simp, grind =] theorem iemb_mul (x y : ℝ) : iemb (x * y) = iemb x * iemb y := by
  apply Hypernumber.ext_sgn_mag <;> simp [_root_.abs_mul]

/-- Projection from `Hypernumber` to `ℝ`: sends `(+, a) ↦ a`, `(-, a) ↦ -a`, and `0`, `(Λ, a)`
to `0`. -/
@[expose] def Hypernumber.toReal : Hypernumber → ℝ
  | .zero => 0
  | .of .pos a _ => a
  | .of .neg a _ => -a
  | .of .lambda _ _ => 0

namespace Hypernumber

/-- Definitional characterization of `Hypernumber.toReal`. -/
lemma toReal_def (x : Hypernumber) :
    x.toReal = Hypernumber.casesOn x 0 (fun σ a _ ↦ NonzeroSign.casesOn σ a (-a) 0) := by
  cases x with | zero => rfl | of σ _ _ => cases σ <;> rfl
@[simp, grind =] theorem toReal_zero : (0 : Hypernumber).toReal = 0 := rfl
@[simp, grind =] theorem toReal_one : (1 : Hypernumber).toReal = 1 := rfl
@[simp, grind =] theorem toReal_ofPos (a : ℝ) (ha : 0 < a) : (ofPos a ha).toReal = a := rfl
@[simp, grind =] theorem toReal_ofNeg (a : ℝ) (ha : 0 < a) : (ofNeg a ha).toReal = -a := rfl
@[simp, grind =] theorem toReal_ofLambda (a : ℝ) (ha : 0 < a) : (ofLambda a ha).toReal = 0 := rfl

@[simp, grind =] theorem toReal_iemb (r : ℝ) : (iemb r).toReal = r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [iemb_of_neg hr, toReal_ofNeg, neg_neg]
  · simp
  · rw [iemb_of_pos hr, toReal_ofPos]
/-- On `Rc`, `iemb` is a right inverse of `toReal`. -/
theorem iemb_toReal {x : Hypernumber} (hx : x ∈ Rc) : iemb x.toReal = x := by
  rcases hx with ⟨r, rfl⟩; simp
/-- `toReal` is multiplicative on `Rc`. -/
theorem toReal_mul_of_mem_Rc {x y : Hypernumber} (hx : x ∈ Rc) (hy : y ∈ Rc) :
    (x * y).toReal = x.toReal * y.toReal := by
  rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
  rw [← iemb_mul, toReal_iemb, toReal_iemb, toReal_iemb]
/-- Every multiplicative unit of `Hypernumber` belongs to `Rc`. -/
theorem mem_Rc_of_isUnit {x : Hypernumber} (hx : IsUnit x) : x ∈ Rc :=
  mem_Rc_iff.mpr (.inr (isUnit_iff_sgn_pos_or_neg.mp hx))
/-- Every multiplicative unit has nonzero `toReal` projection. -/
theorem toReal_ne_zero_of_isUnit {x : Hypernumber} (hx : IsUnit x) : x.toReal ≠ 0 := by
  intro h
  have hr := iemb_toReal (mem_Rc_of_isUnit hx)
  rw [h, iemb_zero] at hr; rw [← hr] at hx
  exact one_ne_zero (isUnit_zero_iff.mp hx).symm

end Hypernumber

/-- Group isomorphism `Hypernumberˣ ≃* ℝˣ` induced by the real embedding `iemb`. -/
noncomputable def unitsEquivRealUnits : Hypernumberˣ ≃* ℝˣ where
  toFun u := Units.mk0 (u : Hypernumber).toReal (Hypernumber.toReal_ne_zero_of_isUnit u.isUnit)
  invFun r := ⟨iemb (r : ℝ), iemb ((r⁻¹ : ℝˣ) : ℝ),
    by rw [← iemb_mul, Units.mul_inv, iemb_one], by rw [← iemb_mul, Units.inv_mul, iemb_one]⟩
  left_inv u := Units.ext (Hypernumber.iemb_toReal (Hypernumber.mem_Rc_of_isUnit u.isUnit))
  right_inv r := Units.ext (Hypernumber.toReal_iemb (r : ℝ))
  map_mul' u₁ u₂ := Units.ext <| Hypernumber.toReal_mul_of_mem_Rc
    (Hypernumber.mem_Rc_of_isUnit u₁.isUnit) (Hypernumber.mem_Rc_of_isUnit u₂.isUnit)

@[simp, grind =] theorem unitsEquivRealUnits_apply_val (u : Hypernumberˣ) :
    ((unitsEquivRealUnits u : ℝˣ) : ℝ) = (u : Hypernumber).toReal := by simp [unitsEquivRealUnits]
@[simp, grind =] theorem unitsEquivRealUnits_symm_apply_val (r : ℝˣ) :
    ((unitsEquivRealUnits.symm r : Hypernumberˣ) : Hypernumber) = iemb (r : ℝ) := by
  simp [unitsEquivRealUnits]

/-- Classification of multiplicative idempotents in `Hypernumber`: an element `e` satisfies
`e * e = e` if and only if `e = 0`, `e = 1`, or `e = (Λ, 1)`. -/
theorem isIdempotentElem_iff {e : Hypernumber} :
    IsIdempotentElem e ↔ e = 0 ∨ e = 1 ∨ e = Hypernumber.ofLambda 1 one_pos := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · rw [_root_.isIdempotentElem_iff] at he
    cases e with
    | zero => exact .inl rfl
    | of σ a ha =>
      have hs : σ * σ = σ := by
        simpa [Hypernumber.sgn_mul, Hypernumber.sgn_of, ← Sign4.toSign4_mul]
          using congrArg Hypernumber.sgn he
      have hm : a * a = a := by simpa [Hypernumber.mag_mul] using congrArg Hypernumber.mag he
      have ha1 : a = 1 :=
        (mul_eq_zero.mp (by rw [mul_sub, mul_one, hm, sub_self] : a * (a - 1) = 0)).resolve_left
          ha.ne' |> sub_eq_zero.mp
      subst ha1
      cases σ with
      | pos => exact .inr (.inl rfl)
      | neg => cases hs
      | lambda => exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact zero_mul 0
    · exact IsIdempotentElem.one
    · rw [_root_.isIdempotentElem_iff]; apply Hypernumber.ext_sgn_mag <;> simp

end Papers.arxiv_2602_21207

end
