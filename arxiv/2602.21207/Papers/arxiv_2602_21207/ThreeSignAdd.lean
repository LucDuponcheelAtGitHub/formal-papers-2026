module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2602_21207.ThreeSignMul

import Mathlib.Data.Set.Finite.Basic

/-!
# Three-Sign Cancellation Hypernumbers: Hyperaddition and Scalar Multiplication

Formalization of Sections 3.3 and 3.4 (`\label{subsec:hyperaddition}` and
`\label{subsec:scalar}`) of Jaehwan Kim, *Three-sign cancellation hypernumber systems and
associator curvature* (`arXiv:2602.21207v1`).

## Main declarations

- **Hyperaddition and additive structure (`def:H-hyperadd`–`prop:H-add-Rc`)**:
  `Hypernumber.hadd`, `Hypernumber.instHyperAdd`, `Hypernumber.hadd_nonempty`,
  `Hypernumber.hadd_finite`, `Hypernumber.hadd_comm`, `Hypernumber.neg`,
  `Hypernumber.instInvolutiveNeg`, `Hypernumber.zero_mem_hadd_iff`,
  `Hypernumber.existsUnique_add_inv`, `hadd_iemb`, `Rc.instField`, `realRingEquivRc`.
- **Scalar multiplication and hypersemimodule structure
  (`def:scalar-mult`–`cor:H-Rge0-hypersemimodule`)**:
  `Hypernumber.instSMulReal`, `Hypernumber.instSMulNNReal`, `Hypernumber.smul_of_pos`,
  `Hypernumber.smul_of_neg`, `Hypernumber.neg_smul_hyper`, `Hypernumber.sgn_smul_of_ne_zero`,
  `Hypernumber.image_neg_hadd`, `smul_iemb`, `IsLeftDistribAt`, `smul_hadd`,
  `Hypernumber.instLeftHypersemimoduleNNReal`, `cor_H_Rge0_hypersemimodule`,
  `not_add_smul_singleton_of_lambda`.

## Formalization notes

In the proof of `\label{cor:H-Rge0-hypersemimodule}`, the paper remarks that scalar
sub-distributivity `(s₁ + s₂) • x ⊆ (s₁ • x) ⊞ (s₂ • x)` holds "with equality" for `s₁, s₂ ≥ 0`.
Membership `(s₁ + s₂) • x ∈ (s₁ • x) ⊞ (s₂ • x)` holds for all `s₁, s₂ ≥ 0` and `x ∈ H`, but
singleton equality fails on the `Λ`-sector: `(1 + 1) • (Λ, 1) = (Λ, 2)` whereas
`(Λ, 1) ⊞ (Λ, 1) = {(Λ, 2), 0}` (`not_add_smul_singleton_of_lambda`).
-/

public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Hyperaddition and Additive Structure -/

namespace Hypernumber

private lemma cases_sign {P : Hypernumber → Prop} (zero : P 0)
    (pos : ∀ a (ha : 0 < a), P (ofPos a ha)) (neg : ∀ a (ha : 0 < a), P (ofNeg a ha))
    (lambda : ∀ a (ha : 0 < a), P (ofLambda a ha)) : ∀ x, P x
  | .zero => zero
  | .of .pos a ha => pos a ha
  | .of .neg a ha => neg a ha
  | .of .lambda a ha => lambda a ha

/-- Hyperaddition `⊞` on `Hypernumber`. -/
@[expose] protected noncomputable def hadd : Hypernumber → Hypernumber → Set Hypernumber
  | .zero, y => {y}
  | x, .zero => {x}
  | .of .pos a ha, .of .pos b hb => {ofPos (a + b) (add_pos ha hb)}
  | .of .neg a ha, .of .neg b hb => {ofNeg (a + b) (add_pos ha hb)}
  | .of .pos a _ha, .of .neg b _hb =>
    if hgt : b < a then {ofPos (a - b) (sub_pos.mpr hgt)}
    else if hlt : a < b then {ofNeg (b - a) (sub_pos.mpr hlt)}
    else {0}
  | .of .neg a _ha, .of .pos b _hb =>
    if hgt : a < b then {ofPos (b - a) (sub_pos.mpr hgt)}
    else if hlt : b < a then {ofNeg (a - b) (sub_pos.mpr hlt)}
    else {0}
  | .of .pos a ha, .of .lambda b hb => {ofLambda (a + b) (add_pos ha hb)}
  | .of .lambda a ha, .of .pos b hb => {ofLambda (b + a) (add_pos hb ha)}
  | .of .neg a ha, .of .lambda b hb => {ofLambda (a + b) (add_pos ha hb)}
  | .of .lambda a ha, .of .neg b hb => {ofLambda (b + a) (add_pos hb ha)}
  | .of .lambda a ha, .of .lambda b hb =>
    if hab : a = b then {ofLambda (2 * a) (mul_pos two_pos ha), 0}
    else
      {ofLambda (a + b) (add_pos ha hb),
        ofPos |a - b| (abs_sub_pos.mpr hab),
        ofNeg |a - b| (abs_sub_pos.mpr hab)}

/-- `HyperAdd` instance on `Hypernumber`. -/
noncomputable instance instHyperAdd : HyperAdd Hypernumber := ⟨Hypernumber.hadd⟩

/-- Definitional unfolding of `HyperAdd.hadd` on `Hypernumber`. -/
lemma hadd_def (x y : Hypernumber) : HyperAdd.hadd x y = Hypernumber.hadd x y := rfl

@[simp, grind =] theorem zero_hadd (x : Hypernumber) : HyperAdd.hadd (0 : Hypernumber) x = {x} :=
  rfl
@[simp, grind =] theorem hadd_zero (x : Hypernumber) : HyperAdd.hadd x (0 : Hypernumber) = {x} := by
  cases x <;> rfl
@[simp, grind =] theorem hadd_ofPos_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofPos a ha) (ofPos b hb) = {ofPos (a + b) (add_pos ha hb)} := rfl
@[simp, grind =] theorem hadd_ofNeg_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofNeg a ha) (ofNeg b hb) = {ofNeg (a + b) (add_pos ha hb)} := rfl

/-- Opposite real signs `(+, a) ⊞ (-, b)` when `b < a`. -/
theorem hadd_ofPos_ofNeg_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a) :
    HyperAdd.hadd (ofPos a ha) (ofNeg b hb) = {ofPos (a - b) (sub_pos.mpr hab)} := by
  change Hypernumber.hadd (.of .pos a ha) (.of .neg b hb) = _; simp [Hypernumber.hadd, hab]

@[simp, grind =] theorem hadd_ofPos_ofNeg_eq (a : ℝ) (ha : 0 < a) :
    HyperAdd.hadd (ofPos a ha) (ofNeg a ha) = {0} := by
  change Hypernumber.hadd (.of .pos a ha) (.of .neg a ha) = _; simp [Hypernumber.hadd]

/-- Opposite real signs `(+, a) ⊞ (-, b)` when `a < b`. -/
theorem hadd_ofPos_ofNeg_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    HyperAdd.hadd (ofPos a ha) (ofNeg b hb) = {ofNeg (b - a) (sub_pos.mpr hab)} := by
  change Hypernumber.hadd (.of .pos a ha) (.of .neg b hb) = _
  simp [Hypernumber.hadd, hab, not_lt_of_gt hab]

/-- Opposite real signs `(-, a) ⊞ (+, b)` when `b < a`. -/
theorem hadd_ofNeg_ofPos_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b < a) :
    HyperAdd.hadd (ofNeg a ha) (ofPos b hb) = {ofNeg (a - b) (sub_pos.mpr hab)} := by
  change Hypernumber.hadd (.of .neg a ha) (.of .pos b hb) = _
  simp [Hypernumber.hadd, hab, not_lt_of_gt hab]

@[simp, grind =] theorem hadd_ofNeg_ofPos_eq (a : ℝ) (ha : 0 < a) :
    HyperAdd.hadd (ofNeg a ha) (ofPos a ha) = {0} := by
  change Hypernumber.hadd (.of .neg a ha) (.of .pos a ha) = _; simp [Hypernumber.hadd]

/-- Opposite real signs `(-, a) ⊞ (+, b)` when `a < b`. -/
theorem hadd_ofNeg_ofPos_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    HyperAdd.hadd (ofNeg a ha) (ofPos b hb) = {ofPos (b - a) (sub_pos.mpr hab)} := by
  change Hypernumber.hadd (.of .neg a ha) (.of .pos b hb) = _; simp [Hypernumber.hadd, hab]

@[simp, grind =] theorem hadd_ofPos_ofLambda (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofPos a ha) (ofLambda b hb) = {ofLambda (a + b) (add_pos ha hb)} := rfl
@[simp, grind =] theorem hadd_ofLambda_ofPos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofLambda a ha) (ofPos b hb) = {ofLambda (a + b) (add_pos ha hb)} := by
  change Hypernumber.hadd (.of .lambda a ha) (.of .pos b hb) = _; simp [Hypernumber.hadd, add_comm]
@[simp, grind =] theorem hadd_ofNeg_ofLambda (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofNeg a ha) (ofLambda b hb) = {ofLambda (a + b) (add_pos ha hb)} := rfl
@[simp, grind =] theorem hadd_ofLambda_ofNeg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperAdd.hadd (ofLambda a ha) (ofNeg b hb) = {ofLambda (a + b) (add_pos ha hb)} := by
  change Hypernumber.hadd (.of .lambda a ha) (.of .neg b hb) = _; simp [Hypernumber.hadd, add_comm]
@[simp, grind =] theorem hadd_ofLambda_ofLambda_eq (a : ℝ) (ha : 0 < a) :
    HyperAdd.hadd (ofLambda a ha) (ofLambda a ha) =
      {ofLambda (2 * a) (mul_pos two_pos ha), 0} := by
  change Hypernumber.hadd (.of .lambda a ha) (.of .lambda a ha) = _; simp [Hypernumber.hadd]

/-- `Λ`–`Λ` sum for distinct magnitudes:
`(Λ, a) ⊞ (Λ, b) = {(Λ, a + b), (+, |a - b|), (-, |a - b|)}`. -/
theorem hadd_ofLambda_ofLambda_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    HyperAdd.hadd (ofLambda a ha) (ofLambda b hb) =
      {ofLambda (a + b) (add_pos ha hb),
        ofPos |a - b| (abs_sub_pos.mpr hab),
        ofNeg |a - b| (abs_sub_pos.mpr hab)} := by
  change Hypernumber.hadd (.of .lambda a ha) (.of .lambda b hb) = _; simp [Hypernumber.hadd, hab]

/-- Every hyper-sum in `Hypernumber` is nonempty. -/
theorem hadd_nonempty (x y : Hypernumber) : (HyperAdd.hadd x y).Nonempty := by
  cases x using cases_sign <;> cases y using cases_sign
  all_goals first
    | exact ⟨_, Set.mem_singleton _⟩
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofPos_ofNeg_lt ha hb h]; simp; rw [hadd_ofPos_ofNeg_gt ha hb h]] <;>
        exact ⟨_, Set.mem_singleton _⟩)
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofNeg_ofPos_lt ha hb h]; simp; rw [hadd_ofNeg_ofPos_gt ha hb h]] <;>
        exact ⟨_, Set.mem_singleton _⟩)
    | (rename_i a ha b hb; by_cases hab : a = b <;>
        [(subst hab; simp);
         (rw [hadd_ofLambda_ofLambda_ne ha hb hab]; exact ⟨_, Set.mem_insert _ _⟩)])

/-- Every hyper-sum in `Hypernumber` is finite. -/
theorem hadd_finite (x y : Hypernumber) : (HyperAdd.hadd x y).Finite := by
  cases x using cases_sign <;> cases y using cases_sign
  all_goals first
    | (solve | simp)
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofPos_ofNeg_lt ha hb h]; simp; rw [hadd_ofPos_ofNeg_gt ha hb h]] <;> simp)
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofNeg_ofPos_lt ha hb h]; simp; rw [hadd_ofNeg_ofPos_gt ha hb h]] <;> simp)
    | (rename_i a ha b hb; by_cases hab : a = b <;>
        [(subst hab; simp); (rw [hadd_ofLambda_ofLambda_ne ha hb hab]; simp)])

/-- Hyperaddition in `Hypernumber` is commutative. -/
theorem hadd_comm (x y : Hypernumber) : HyperAdd.hadd x y = HyperAdd.hadd y x := by
  cases x using cases_sign <;> cases y using cases_sign
  all_goals first
    | (solve | simp [add_comm])
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofPos_ofNeg_lt ha hb h, hadd_ofNeg_ofPos_gt hb ha h]; simp;
          rw [hadd_ofPos_ofNeg_gt ha hb h, hadd_ofNeg_ofPos_lt hb ha h]])
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofNeg_ofPos_lt ha hb h, hadd_ofPos_ofNeg_gt hb ha h]; simp;
          rw [hadd_ofNeg_ofPos_gt ha hb h, hadd_ofPos_ofNeg_lt hb ha h]])
    | (rename_i a ha b hb; by_cases hab : a = b <;>
        [(subst hab; rfl);
         (rw [hadd_ofLambda_ofLambda_ne ha hb hab, hadd_ofLambda_ofLambda_ne hb ha (Ne.symm hab)]
          simp [add_comm, abs_sub_comm])])

/-- Additive negation on `Hypernumber`: `-0 = 0`, `-(+, a) = (-, a)`, `-(-, a) = (+, a)`, and
`-(Λ, a) = (Λ, a)`. -/
@[expose] protected def neg : Hypernumber → Hypernumber
  | .zero => .zero
  | .of .pos a ha => .of .neg a ha
  | .of .neg a ha => .of .pos a ha
  | .of .lambda a ha => .of .lambda a ha

/-- Negation instance on `Hypernumber`. -/
instance instNeg : Neg Hypernumber := ⟨Hypernumber.neg⟩
/-- Definitional unfolding of negation on `Hypernumber`. -/
lemma neg_def (x : Hypernumber) : -x = Hypernumber.neg x := rfl

@[simp, grind =] theorem neg_zero : -(0 : Hypernumber) = 0 := rfl
@[simp, grind =] theorem neg_ofPos (a : ℝ) (ha : 0 < a) : -ofPos a ha = ofNeg a ha := rfl
@[simp, grind =] theorem neg_ofNeg (a : ℝ) (ha : 0 < a) : -ofNeg a ha = ofPos a ha := rfl
@[simp, grind =] theorem neg_ofLambda (a : ℝ) (ha : 0 < a) : -ofLambda a ha = ofLambda a ha := rfl

/-- Negation on `Hypernumber` is an involution. -/
instance instInvolutiveNeg : InvolutiveNeg Hypernumber where
  neg_neg x := by cases x with | zero => rfl | of σ _ _ => cases σ <;> rfl

@[simp, grind =] theorem sgn_neg (x : Hypernumber) : (-x).sgn = Sign4.neg * x.sgn := by
  cases x with | zero => rfl | of σ _ _ => cases σ <;> rfl
@[simp, grind =] theorem mag_neg (x : Hypernumber) : (-x).mag = x.mag := by
  cases x with | zero => rfl | of σ _ _ => cases σ <;> rfl

/-- Membership of `0` in a hyper-sum characterizes the unique additive inverse:
`0 ∈ x ⊞ y ↔ y = -x`. -/
@[simp, grind =] theorem zero_mem_hadd_iff {x y : Hypernumber} :
    (0 : Hypernumber) ∈ HyperAdd.hadd x y ↔ y = -x := by
  cases x using cases_sign <;> cases y using cases_sign
  all_goals first
    | (solve | simp [ext_sgn_mag_iff])
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofPos_ofNeg_lt ha hb h]; simp; rw [hadd_ofPos_ofNeg_gt ha hb h]] <;>
        simp [ext_sgn_mag_iff, h.ne, h.ne'])
    | (rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h <;>
        [rw [hadd_ofNeg_ofPos_lt ha hb h]; simp; rw [hadd_ofNeg_ofPos_gt ha hb h]] <;>
        simp [ext_sgn_mag_iff, h.ne, h.ne'])
    | (rename_i a ha b hb; by_cases hab : a = b <;>
        [(subst hab; simp);
         (rw [hadd_ofLambda_ofLambda_ne ha hb hab]; simp [ext_sgn_mag_iff, Ne.symm hab])])

/-- Every element `x : Hypernumber` has a unique additive inverse `y` with `0 ∈ x ⊞ y`. -/
theorem existsUnique_add_inv (x : Hypernumber) :
    ∃! y : Hypernumber, (0 : Hypernumber) ∈ HyperAdd.hadd x y :=
  ⟨-x, zero_mem_hadd_iff.mpr rfl, fun _ hy ↦ zero_mem_hadd_iff.mp hy⟩

end Hypernumber

/-! ### 2. Restriction to the Classical Real Line `Rc` -/

/-- Compatibility of `iemb` with negation: `iemb (-r) = -iemb r`. -/
@[simp, grind =] theorem iemb_neg (r : ℝ) : iemb (-r) = -iemb r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> simp [*, neg_pos.mpr, neg_lt_zero.mpr]

/-- Negation of `iemb r` equals `iemb (-r)`. -/
theorem neg_iemb (r : ℝ) : -iemb r = iemb (-r) := (iemb_neg r).symm

/-- Hyperaddition restricted to `Rc` reproduces real addition as singletons:
`iemb x ⊞ iemb y = {iemb (x + y)}`. -/
@[simp, grind =] theorem hadd_iemb (x y : ℝ) :
    HyperAdd.hadd (iemb x) (iemb y) = {iemb (x + y)} := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [iemb_of_neg hx, iemb_of_neg hy, iemb_of_neg (add_neg hx hy), Hypernumber.hadd_ofNeg_ofNeg]
    congr 2; ring
  · simp
  · rw [iemb_of_neg hx, iemb_of_pos hy]
    rcases lt_trichotomy (-x) y with h | h | h
    · rw [Hypernumber.hadd_ofNeg_ofPos_lt (neg_pos.mpr hx) hy h, iemb_of_pos (by linarith)]
      congr 2; ring
    · obtain rfl := h.symm; simp
    · rw [Hypernumber.hadd_ofNeg_ofPos_gt (neg_pos.mpr hx) hy h, iemb_of_neg (by linarith)]
      congr 2; ring
  · simp
  · simp
  · simp
  · rw [iemb_of_pos hx, iemb_of_neg hy]
    rcases lt_trichotomy x (-y) with h | h | h
    · rw [Hypernumber.hadd_ofPos_ofNeg_lt hx (neg_pos.mpr hy) h, iemb_of_neg (by linarith)]
      congr 2; ring
    · subst h; simp
    · rw [Hypernumber.hadd_ofPos_ofNeg_gt hx (neg_pos.mpr hy) h, iemb_of_pos (by linarith)]
      congr 2; ring
  · simp
  · rw [iemb_of_pos hx, iemb_of_pos hy, iemb_of_pos (add_pos hx hy), Hypernumber.hadd_ofPos_ofPos]

/-- `0` belongs to `Rc`. -/
theorem zero_mem_Rc : (0 : Hypernumber) ∈ Rc := ⟨0, iemb_zero⟩
/-- `1` belongs to `Rc`. -/
theorem one_mem_Rc : (1 : Hypernumber) ∈ Rc := ⟨1, iemb_one⟩
/-- `Rc` is closed under negation. -/
theorem neg_mem_Rc {x : Hypernumber} (hx : x ∈ Rc) : -x ∈ Rc := by
  rcases hx with ⟨r, rfl⟩; exact ⟨-r, iemb_neg r⟩
/-- `Rc` is closed under multiplication. -/
theorem mul_mem_Rc {x y : Hypernumber} (hx : x ∈ Rc) (hy : y ∈ Rc) : x * y ∈ Rc := by
  rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩; exact ⟨r * s, iemb_mul r s⟩
/-- `Rc` is closed under hyperaddition. -/
theorem hadd_mem_Rc {x y z : Hypernumber} (hx : x ∈ Rc) (hy : y ∈ Rc)
    (hz : z ∈ HyperAdd.hadd x y) : z ∈ Rc := by
  rcases hx with ⟨r, rfl⟩; rcases hy with ⟨s, rfl⟩
  rw [hadd_iemb, Set.mem_singleton_iff] at hz; subst hz; exact ⟨r + s, rfl⟩
/-- Hyperaddition of any two elements of `Rc` is a singleton `{z}` with `z ∈ Rc`. -/
theorem hadd_Rc_exists (x y : ↥Rc) : ∃ z : ↥Rc, HyperAdd.hadd x.1 y.1 = {z.1} := by
  rcases x with ⟨_, ⟨r, rfl⟩⟩; rcases y with ⟨_, ⟨s, rfl⟩⟩
  exact ⟨⟨iemb (r + s), ⟨r + s, rfl⟩⟩, hadd_iemb r s⟩

/-- Partial multiplicative inverse on `Hypernumber` sending `0 ↦ 0`, `(+, a) ↦ (+, a⁻¹)`,
`(-, a) ↦ (-, a⁻¹)`, and `(Λ, a) ↦ 0`. -/
@[expose] noncomputable def Hypernumber.invVal : Hypernumber → Hypernumber
  | .zero => .zero
  | .of .pos a ha => .of .pos a⁻¹ (inv_pos.mpr ha)
  | .of .neg a ha => .of .neg a⁻¹ (inv_pos.mpr ha)
  | .of .lambda _ _ => .zero

/-- Compatibility of `Hypernumber.invVal` with `iemb`. -/
theorem invVal_iemb (r : ℝ) : (iemb r).invVal = iemb r⁻¹ := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp only [iemb_of_neg hr, iemb_of_neg (inv_lt_zero.mpr hr), Hypernumber.ofNeg_def,
      Hypernumber.invVal, neg_inv]
  · simp [Hypernumber.invVal, ← Hypernumber.zero_eq]
  · simp only [iemb_of_pos hr, iemb_of_pos (inv_pos.mpr hr), Hypernumber.ofPos_def,
      Hypernumber.invVal]

/-- `Rc` is closed under `Hypernumber.invVal`. -/
theorem invVal_mem_Rc {x : Hypernumber} (hx : x ∈ Rc) : x.invVal ∈ Rc := by
  rcases hx with ⟨r, rfl⟩; rw [invVal_iemb]; exact ⟨r⁻¹, rfl⟩

@[simp, grind =] theorem Hypernumber.toReal_neg (x : Hypernumber) : (-x).toReal = -x.toReal := by
  cases x using Hypernumber.cases_sign <;> simp

@[simp, grind =] theorem Hypernumber.toReal_invVal (x : Hypernumber) :
    x.invVal.toReal = x.toReal⁻¹ := by
  cases x with
  | zero => simp [Hypernumber.invVal, Hypernumber.toReal_def]
  | of σ a ha => cases σ <;> simp [Hypernumber.invVal, Hypernumber.toReal_def]

namespace Rc

/-- Injectivity of the real projection `toReal` restricted to `↥Rc`. -/
theorem toReal_injective : Function.Injective (fun x : ↥Rc ↦ x.1.toReal) := fun x y h ↦
  Subtype.ext <| by
    dsimp only at h
    rw [← Hypernumber.iemb_toReal x.2, ← Hypernumber.iemb_toReal y.2, h]

/-- Induced addition on `↥Rc` realizing `x ⊞ y = {addRc x y}`. -/
@[expose] noncomputable def addRc (x y : ↥Rc) : ↥Rc :=
  ⟨iemb (x.1.toReal + y.1.toReal), ⟨_, rfl⟩⟩

/-- Hyperaddition in `Hypernumber` of two elements of `Rc` equals `{addRc x y}`. -/
theorem hadd_addRc (x y : ↥Rc) : HyperAdd.hadd x.1 y.1 = {(addRc x y).1} := by
  calc
    HyperAdd.hadd x.1 y.1 = HyperAdd.hadd (iemb x.1.toReal) (iemb y.1.toReal) := by
      rw [Hypernumber.iemb_toReal x.2, Hypernumber.iemb_toReal y.2]
    _ = {(addRc x y).1} := hadd_iemb x.1.toReal y.1.toReal

/-- `toReal` turns `addRc` into real addition. -/
theorem toReal_addRc (x y : ↥Rc) : (addRc x y).1.toReal = x.1.toReal + y.1.toReal :=
  Hypernumber.toReal_iemb (x.1.toReal + y.1.toReal)

/-- Field structure on the classical real line `Rc`, with `0`, `1`, `-`, `*`, `+`, and `⁻¹`
induced directly by the operations and hyperaddition of `Hypernumber`. -/
noncomputable instance instField : Field ↥Rc :=
  let _ : Zero ↥Rc := ⟨⟨0, zero_mem_Rc⟩⟩
  let _ : One ↥Rc := ⟨⟨1, one_mem_Rc⟩⟩
  let _ : Add ↥Rc := ⟨addRc⟩
  let _ : Neg ↥Rc := ⟨fun x ↦ ⟨-x.1, neg_mem_Rc x.2⟩⟩
  let _ : Sub ↥Rc := ⟨fun x y ↦ addRc x ⟨-y.1, neg_mem_Rc y.2⟩⟩
  let _ : Mul ↥Rc := ⟨fun x y ↦ ⟨x.1 * y.1, mul_mem_Rc x.2 y.2⟩⟩
  let _ : Inv ↥Rc := ⟨fun x ↦ ⟨x.1.invVal, invVal_mem_Rc x.2⟩⟩
  let _ : Div ↥Rc := ⟨fun x y ↦ ⟨x.1 * y.1.invVal, mul_mem_Rc x.2 (invVal_mem_Rc y.2)⟩⟩
  let _ : SMul ℕ ↥Rc := ⟨fun n x ↦ ⟨iemb (n • x.1.toReal), ⟨_, rfl⟩⟩⟩
  let _ : SMul ℤ ↥Rc := ⟨fun n x ↦ ⟨iemb (n • x.1.toReal), ⟨_, rfl⟩⟩⟩
  let _ : SMul ℚ≥0 ↥Rc := ⟨fun q x ↦ ⟨iemb (q • x.1.toReal), ⟨_, rfl⟩⟩⟩
  let _ : SMul ℚ ↥Rc := ⟨fun q x ↦ ⟨iemb (q • x.1.toReal), ⟨_, rfl⟩⟩⟩
  let _ : Pow ↥Rc ℕ := ⟨fun x n ↦ ⟨iemb (x.1.toReal ^ n), ⟨_, rfl⟩⟩⟩
  let _ : Pow ↥Rc ℤ := ⟨fun x n ↦ ⟨iemb (x.1.toReal ^ n), ⟨_, rfl⟩⟩⟩
  let _ : NatCast ↥Rc := ⟨fun n ↦ ⟨iemb (n : ℝ), ⟨_, rfl⟩⟩⟩
  let _ : IntCast ↥Rc := ⟨fun n ↦ ⟨iemb (n : ℝ), ⟨_, rfl⟩⟩⟩
  let _ : NNRatCast ↥Rc := ⟨fun q ↦ ⟨iemb (q : ℝ), ⟨_, rfl⟩⟩⟩
  let _ : RatCast ↥Rc := ⟨fun q ↦ ⟨iemb (q : ℝ), ⟨_, rfl⟩⟩⟩
  toReal_injective.field (fun x ↦ x.1.toReal) rfl rfl toReal_addRc
    (fun x y ↦ Hypernumber.toReal_mul_of_mem_Rc x.2 y.2)
    (fun x ↦ Hypernumber.toReal_neg x.1)
    (fun x y ↦ by
      change (addRc x ⟨-y.1, neg_mem_Rc y.2⟩).1.toReal = x.1.toReal - y.1.toReal
      rw [toReal_addRc, Hypernumber.toReal_neg, sub_eq_add_neg])
    (fun x ↦ Hypernumber.toReal_invVal x.1)
    (fun x y ↦ by
      change (x.1 * y.1.invVal).toReal = x.1.toReal / y.1.toReal
      rw [Hypernumber.toReal_mul_of_mem_Rc x.2 (invVal_mem_Rc y.2), Hypernumber.toReal_invVal,
        div_eq_mul_inv])
    (fun _ _ ↦ Hypernumber.toReal_iemb _) (fun _ _ ↦ Hypernumber.toReal_iemb _)
    (fun _ _ ↦ Hypernumber.toReal_iemb _) (fun _ _ ↦ Hypernumber.toReal_iemb _)
    (fun _ _ ↦ Hypernumber.toReal_iemb _) (fun _ _ ↦ Hypernumber.toReal_iemb _)
    (fun _ ↦ Hypernumber.toReal_iemb _) (fun _ ↦ Hypernumber.toReal_iemb _)
    (fun _ ↦ Hypernumber.toReal_iemb _) (fun _ ↦ Hypernumber.toReal_iemb _)

@[simp, grind =] theorem coe_zero : ((0 : ↥Rc) : Hypernumber) = 0 := rfl
@[simp, grind =] theorem coe_one : ((1 : ↥Rc) : Hypernumber) = 1 := rfl
@[simp, grind =] theorem coe_neg (x : ↥Rc) : ((-x : ↥Rc) : Hypernumber) = -x.1 := rfl
@[simp, grind =] theorem coe_mul (x y : ↥Rc) : ((x * y : ↥Rc) : Hypernumber) = x.1 * y.1 := rfl
@[simp, grind =] theorem hadd_coe (x y : ↥Rc) :
    HyperAdd.hadd x.1 y.1 = {((x + y : ↥Rc) : Hypernumber)} := hadd_addRc x y

end Rc

/-- Field/ring isomorphism `ℝ ≃+* ↥Rc` induced by the real embedding `iemb`. -/
@[expose] noncomputable def realRingEquivRc : ℝ ≃+* ↥Rc where
  toFun r := ⟨iemb r, ⟨r, rfl⟩⟩
  invFun x := x.1.toReal
  left_inv r := Hypernumber.toReal_iemb r
  right_inv x := Subtype.ext (Hypernumber.iemb_toReal x.2)
  map_mul' r s := by ext1; exact iemb_mul r s
  map_add' r s := by
    ext1
    have h1 := Rc.hadd_coe ⟨iemb r, ⟨r, rfl⟩⟩ ⟨iemb s, ⟨s, rfl⟩⟩
    rw [hadd_iemb, Set.singleton_eq_singleton_iff] at h1
    exact h1

@[simp, grind =] theorem realRingEquivRc_apply_val (r : ℝ) :
    ((realRingEquivRc r : ↥Rc) : Hypernumber) = iemb r := rfl
@[simp, grind =] theorem realRingEquivRc_symm_apply (x : ↥Rc) :
    realRingEquivRc.symm x = x.1.toReal := rfl

/-! ### 3. Scalar Multiplication and Hypersemimodule Structure -/

namespace Hypernumber

/-- Scalar multiplication by `ℝ` on `Hypernumber`: `t • x := iemb t * x`. -/
noncomputable instance instSMulReal : SMul ℝ Hypernumber where
  smul t x := iemb t * x

/-- Definitional unfolding of `ℝ`-scalar multiplication on `Hypernumber`. -/
lemma smul_def (t : ℝ) (x : Hypernumber) : t • x = iemb t * x := rfl

/-- Scalar multiplication by `NNReal` on `Hypernumber`, restricted from `ℝ`. -/
noncomputable instance instSMulNNReal : SMul NNReal Hypernumber where
  smul t x := (t : ℝ) • x

/-- Definitional unfolding of `NNReal`-scalar multiplication on `Hypernumber`. -/
lemma nnreal_smul_def (t : NNReal) (x : Hypernumber) : t • x = (t : ℝ) • x := rfl

@[simp, grind =] theorem smul_zero_scalar (t : ℝ) : t • (0 : Hypernumber) = 0 := by
  simp [smul_def]
@[simp, grind =] theorem zero_smul_hyper (x : Hypernumber) : (0 : ℝ) • x = 0 := by
  simp [smul_def]
@[simp, grind =] theorem one_smul_hyper (x : Hypernumber) : (1 : ℝ) • x = x := by
  simp [smul_def]

/-- Associativity of real scalar multiplication `(s * t) • x = s • (t • x)`. -/
theorem mul_smul_hyper (s t : ℝ) (x : Hypernumber) : (s * t) • x = s • (t • x) := by
  simp [smul_def, mul_assoc]

/-- Explicit formula for scaling a nonzero hypernumber by `t > 0`: `t • (σ, a) = (σ, t * a)`. -/
theorem smul_of_pos {t : ℝ} (ht : 0 < t) (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) :
    t • Hypernumber.of σ a ha = Hypernumber.of σ (t * a) (_root_.mul_pos ht ha) := by
  rw [smul_def, iemb_of_pos ht, ofPos_def, mul_of]; simp

/-- Explicit formula for scaling a nonzero hypernumber by `t < 0`:
`t • (σ, a) = (- * σ, |t| * a)`. -/
theorem smul_of_neg {t : ℝ} (ht : t < 0) (σ : NonzeroSign) (a : ℝ) (ha : 0 < a) :
    t • Hypernumber.of σ a ha =
      Hypernumber.of (NonzeroSign.neg * σ) (|t| * a) (_root_.mul_pos (abs_pos.mpr ht.ne) ha) := by
  rw [smul_def, iemb_of_neg ht, ofNeg_def, mul_of]; simp [abs_of_neg ht]

/-- Negating a scalar commutes with scalar multiplication on `Hypernumber`. -/
@[simp, grind =] theorem neg_smul_hyper (t : ℝ) (x : Hypernumber) : (-t) • x = -(t • x) := by
  apply ext_sgn_mag
  · rw [sgn_neg, smul_def, sgn_mul, sgn_iemb, smul_def, sgn_mul, sgn_iemb, realSign4_def,
      realSign4_def, realSign_neg]
    cases realSign t <;>
      simp [← Sign4.mul_assoc, SignHyperfield.zero_eq, SignHyperfield.one_eq,
        SignHyperfield.neg_one_eq]
  · simp [smul_def]

/-- Scaling by `-1 : ℝ` equals additive negation `-x`. -/
theorem neg_one_smul_hyper (x : Hypernumber) : (-1 : ℝ) • x = -x := by
  rw [neg_smul_hyper, one_smul_hyper]

@[simp, grind =] theorem mag_smul (t : ℝ) (x : Hypernumber) : (t • x).mag = |t| * x.mag := by
  simp [smul_def]

/-- Sign under positive scalar multiplication: `(t • x).sgn = x.sgn` for `t > 0`. -/
theorem sgn_smul_of_pos {t : ℝ} (ht : 0 < t) (x : Hypernumber) : (t • x).sgn = x.sgn := by
  simp [smul_def, ht]

/-- Sign under negative scalar multiplication: `(t • x).sgn = .neg * x.sgn` for `t < 0`. -/
theorem sgn_smul_of_neg {t : ℝ} (ht : t < 0) (x : Hypernumber) :
    (t • x).sgn = Sign4.neg * x.sgn := by
  simp [smul_def, ht]

/-- Sign formula under nonzero scalar multiplication (`lem:scalar-sgn-mag`):
for `t ≠ 0` and `x ≠ 0`, `(t • x).sgn` equals `x.sgn` for `t > 0` and swaps `+` and `-`
while fixing `Λ` for `t < 0`. -/
theorem sgn_smul_of_ne_zero {t : ℝ} {x : Hypernumber} (ht : t ≠ 0) (hx : x ≠ 0) :
    (t • x).sgn =
      if 0 < t then x.sgn
      else if x.sgn = .neg then .pos
      else if x.sgn = .pos then .neg
      else .lambda := by
  cases x using cases_sign with
  | zero => exact False.elim (hx rfl)
  | pos _ _ | neg _ _ | lambda _ _ =>
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · simp [sgn_smul_of_neg hneg, not_lt_of_gt hneg]
    · exact False.elim (ht rfl)
    · simp [sgn_smul_of_pos hpos, hpos]

/-- Negation distributes exactly over hyperaddition in `Hypernumber`:
`-(x ⊞ y) = (-x) ⊞ (-y)`. -/
theorem image_neg_hadd (x y : Hypernumber) :
    (- ·) '' HyperAdd.hadd x y = HyperAdd.hadd (-x) (-y) := by
  cases x using cases_sign <;> cases y using cases_sign
  all_goals try (simp; done)
  · rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h
    · rw [hadd_ofPos_ofNeg_lt ha hb h, neg_ofPos, neg_ofNeg, hadd_ofNeg_ofPos_lt ha hb h,
        Set.image_singleton, neg_ofNeg]
    · simp
    · rw [hadd_ofPos_ofNeg_gt ha hb h, neg_ofPos, neg_ofNeg, hadd_ofNeg_ofPos_gt ha hb h,
        Set.image_singleton, neg_ofPos]
  · rename_i a ha b hb; rcases lt_trichotomy a b with h | rfl | h
    · rw [hadd_ofNeg_ofPos_lt ha hb h, neg_ofNeg, neg_ofPos, hadd_ofPos_ofNeg_lt ha hb h,
        Set.image_singleton, neg_ofPos]
    · simp
    · rw [hadd_ofNeg_ofPos_gt ha hb h, neg_ofNeg, neg_ofPos, hadd_ofPos_ofNeg_gt ha hb h,
        Set.image_singleton, neg_ofNeg]
  · rename_i a ha b hb; by_cases hab : a = b
    · subst hab; simp
    · rw [neg_ofLambda, neg_ofLambda, hadd_ofLambda_ofLambda_ne ha hb hab]
      ext w
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, (rfl | rfl | rfl), rfl⟩
        · exact .inl (neg_ofLambda _ _)
        · exact .inr (.inr (neg_ofPos _ _))
        · exact .inr (.inl (neg_ofNeg _ _))
      · rintro (rfl | rfl | rfl)
        · exact ⟨ofLambda (a + b) (add_pos ha hb), .inl rfl, neg_ofLambda _ _⟩
        · exact ⟨ofNeg |a - b| (abs_sub_pos.mpr hab), .inr (.inr rfl), neg_ofNeg _ _⟩
        · exact ⟨ofPos |a - b| (abs_sub_pos.mpr hab), .inr (.inl rfl), neg_ofPos _ _⟩

end Hypernumber

/-- Compatibility of scalar multiplication with `iemb`: `t • iemb x = iemb (t * x)`. -/
theorem smul_iemb (t x : ℝ) : t • iemb x = iemb (t * x) := by
  rw [Hypernumber.smul_def, iemb_mul]

/-- Left distributivity predicate at `(t, x, y)`: `t • (x ⊞ y) = (t • x) ⊞ (t • y)`. -/
@[expose] def IsLeftDistribAt (t : ℝ) (x y : Hypernumber) : Prop :=
  (t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y)

/-- Definitional unfolding of `IsLeftDistribAt`. -/
lemma isLeftDistribAt_def (t : ℝ) (x y : Hypernumber) :
    IsLeftDistribAt t x y =
      ((t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y)) := rfl

@[simp, grind =] theorem isLeftDistribAt_iff {t : ℝ} {x y : Hypernumber} :
    IsLeftDistribAt t x y ↔ (t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y) :=
  Iff.rfl

private theorem smul_of_pos_ofPos {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    t • Hypernumber.ofPos a ha = Hypernumber.ofPos (t * a) (mul_pos ht ha) :=
  Hypernumber.smul_of_pos ht .pos a ha

private theorem smul_of_pos_ofNeg {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    t • Hypernumber.ofNeg a ha = Hypernumber.ofNeg (t * a) (mul_pos ht ha) :=
  Hypernumber.smul_of_pos ht .neg a ha

private theorem smul_of_pos_ofLambda {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    t • Hypernumber.ofLambda a ha = Hypernumber.ofLambda (t * a) (mul_pos ht ha) :=
  Hypernumber.smul_of_pos ht .lambda a ha

private theorem smul_hadd_of_pos {t : ℝ} (ht : 0 < t) (x y : Hypernumber) :
    (t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y) := by
  cases x using Hypernumber.cases_sign <;> cases y using Hypernumber.cases_sign
  all_goals try (simp; done)
  all_goals try (
    simp [smul_of_pos_ofPos ht, smul_of_pos_ofNeg ht, smul_of_pos_ofLambda ht, mul_add]; done)
  · rename_i a ha b hb; rw [smul_of_pos_ofPos ht ha, smul_of_pos_ofNeg ht hb]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Hypernumber.hadd_ofPos_ofNeg_lt ha hb h, Set.image_singleton, smul_of_pos_ofNeg ht,
        Hypernumber.hadd_ofPos_ofNeg_lt _ _ (mul_lt_mul_of_pos_left h ht)]
      congr 2; ring
    · simp
    · rw [Hypernumber.hadd_ofPos_ofNeg_gt ha hb h, Set.image_singleton, smul_of_pos_ofPos ht,
        Hypernumber.hadd_ofPos_ofNeg_gt _ _ (mul_lt_mul_of_pos_left h ht)]
      congr 2; ring
  · rename_i a ha b hb; rw [smul_of_pos_ofNeg ht ha, smul_of_pos_ofPos ht hb]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Hypernumber.hadd_ofNeg_ofPos_lt ha hb h, Set.image_singleton, smul_of_pos_ofPos ht,
        Hypernumber.hadd_ofNeg_ofPos_lt _ _ (mul_lt_mul_of_pos_left h ht)]
      congr 2; ring
    · simp
    · rw [Hypernumber.hadd_ofNeg_ofPos_gt ha hb h, Set.image_singleton, smul_of_pos_ofNeg ht,
        Hypernumber.hadd_ofNeg_ofPos_gt _ _ (mul_lt_mul_of_pos_left h ht)]
      congr 2; ring
  · rename_i a ha b hb; rw [smul_of_pos_ofLambda ht ha, smul_of_pos_ofLambda ht hb]
    by_cases hab : a = b
    · subst hab
      rw [Hypernumber.hadd_ofLambda_ofLambda_eq, Hypernumber.hadd_ofLambda_ofLambda_eq,
        Set.image_pair, smul_of_pos_ofLambda ht, Hypernumber.smul_zero_scalar]
      simp [mul_left_comm]
    · have hne : t * a ≠ t * b := fun h ↦ hab (mul_left_cancel₀ ht.ne' h)
      have habs : |t * a - t * b| = t * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos ht]
      rw [Hypernumber.hadd_ofLambda_ofLambda_ne ha hb hab,
        Hypernumber.hadd_ofLambda_ofLambda_ne _ _ hne]
      ext w
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, (rfl | rfl | rfl), rfl⟩
        · exact .inl (by simp [smul_of_pos_ofLambda ht, mul_add])
        · exact .inr (.inl (by simp [smul_of_pos_ofPos ht, habs]))
        · exact .inr (.inr (by simp [smul_of_pos_ofNeg ht, habs]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨_, .inl rfl, by simp [smul_of_pos_ofLambda ht, mul_add]⟩
        · exact ⟨_, .inr (.inl rfl), by simp [smul_of_pos_ofPos ht, habs]⟩
        · exact ⟨_, .inr (.inr rfl), by simp [smul_of_pos_ofNeg ht, habs]⟩

/-- Real scalar multiplication distributes over hyperaddition for all `t : ℝ`. -/
theorem smul_hadd (t : ℝ) (x y : Hypernumber) :
    (t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have hfun : (fun z : Hypernumber ↦ t • z) = (- ·) ∘ (fun z : Hypernumber ↦ (-t) • z) := by
      ext z; change t • z = -((-t) • z); rw [← Hypernumber.neg_smul_hyper, neg_neg]
    have hx : t • x = -((-t) • x) := by rw [← Hypernumber.neg_smul_hyper, neg_neg]
    have hy : t • y = -((-t) • y) := by rw [← Hypernumber.neg_smul_hyper, neg_neg]
    rw [hfun, Set.image_comp, smul_hadd_of_pos hpos x y, Hypernumber.image_neg_hadd, hx, hy]
  · simp [(Hypernumber.hadd_nonempty x y).image_const]
  · exact smul_hadd_of_pos ht x y

/-- Left distributivity holds at every triple `(t, x, y)`. -/
theorem isLeftDistribAt_forall (t : ℝ) (x y : Hypernumber) : IsLeftDistribAt t x y :=
  smul_hadd t x y

@[simp, grind =] theorem nnreal_smul_hadd (t : NNReal) (x y : Hypernumber) :
    (t • ·) '' HyperAdd.hadd x y = HyperAdd.hadd (t • x) (t • y) :=
  smul_hadd (t : ℝ) x y

namespace Hypernumber

/-- `Hypernumber` forms a left `NNReal`-hypersemimodule under hyperaddition `⊞` and real
nonnegative scalar multiplication. -/
noncomputable instance instLeftHypersemimoduleNNReal :
    LeftHypersemimodule NNReal Hypernumber where
  hadd_nonempty := Hypernumber.hadd_nonempty
  hadd_comm := Hypernumber.hadd_comm
  zero_hadd := Hypernumber.zero_hadd
  hadd_zero := Hypernumber.hadd_zero
  zero_smul x := by simp [nnreal_smul_def]
  one_smul x := by simp [nnreal_smul_def]
  mul_smul s t x := by simp [nnreal_smul_def, mul_smul_hyper]
  smul_hadd s x y := nnreal_smul_hadd s x y
  add_smul_mem s₁ s₂ x := by
    by_cases hs₁ : s₁ = 0
    · subst hs₁; simp [nnreal_smul_def]
    · by_cases hs₂ : s₂ = 0
      · subst hs₂; simp [nnreal_smul_def]
      · have h₁ : (0 : ℝ) < s₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs₁)
        have h₂ : (0 : ℝ) < s₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs₂)
        have hsum : (0 : ℝ) < (s₁ : ℝ) + (s₂ : ℝ) := add_pos h₁ h₂
        cases x using cases_sign with
        | zero => simp [nnreal_smul_def]
        | pos a ha =>
          simp only [nnreal_smul_def, NNReal.coe_add, smul_of_pos_ofPos hsum,
            smul_of_pos_ofPos h₁, smul_of_pos_ofPos h₂, hadd_ofPos_ofPos, Set.mem_singleton_iff]
          congr 1; ring
        | neg a ha =>
          simp only [nnreal_smul_def, NNReal.coe_add, smul_of_pos_ofNeg hsum,
            smul_of_pos_ofNeg h₁, smul_of_pos_ofNeg h₂, hadd_ofNeg_ofNeg, Set.mem_singleton_iff]
          congr 1; ring
        | lambda a ha =>
          simp only [nnreal_smul_def, NNReal.coe_add, smul_of_pos_ofLambda hsum,
            smul_of_pos_ofLambda h₁, smul_of_pos_ofLambda h₂]
          by_cases heq : (s₁ : ℝ) * a = (s₂ : ℝ) * a
          · have hs : s₁ = s₂ := NNReal.coe_injective (mul_right_cancel₀ ha.ne' heq)
            subst hs; rw [hadd_ofLambda_ofLambda_eq, Set.mem_insert_iff]; left
            apply ext_sgn_mag <;> simp; ring
          · rw [hadd_ofLambda_ofLambda_ne _ _ heq, Set.mem_insert_iff]; left; congr 1; ring

end Hypernumber

/-- Non-vacuity witness for `LeftHypersemimodule`: any `S`-module `M` carries a left
`S`-hypersemimodule structure on `DiscreteHyper M` with singleton hyperaddition. -/
theorem discreteHyper_leftHypersemimodule (S : Type*) [CommSemiring S] (M : Type*)
    [AddCommMonoid M] [Module S M] :
    @LeftHypersemimodule S (DiscreteHyper M) _ _ _ ⟨fun s x ↦ ⟨s • x.val⟩⟩ := by
  let _ : SMul S (DiscreteHyper M) := ⟨fun s x ↦ ⟨s • x.val⟩⟩
  refine
    { hadd_nonempty := fun x y ↦ ⟨_, Set.mem_singleton _⟩
      hadd_comm := fun x y ↦ by simp [DiscreteHyper.hadd_def, add_comm]
      zero_hadd := fun x ↦ by simp [DiscreteHyper.hadd_def]
      hadd_zero := fun x ↦ by simp [DiscreteHyper.hadd_def]
      zero_smul := fun x ↦ by
        change (⟨(0 : S) • x.val⟩ : DiscreteHyper M) = 0; simp [DiscreteHyper.mk_zero]
      one_smul := fun x ↦ by change (⟨(1 : S) • x.val⟩ : DiscreteHyper M) = x; simp
      mul_smul := fun s t x ↦ by
        change (⟨(s * t) • x.val⟩ : DiscreteHyper M) = ⟨s • (t • x.val)⟩; simp [mul_smul]
      smul_hadd := fun s x y ↦ by
        simp only [DiscreteHyper.hadd_def, Set.image_singleton, Set.singleton_eq_singleton_iff]
        change (⟨s • (x.val + y.val)⟩ : DiscreteHyper M) = ⟨s • x.val + s • y.val⟩
        simp [smul_add]
      add_smul_mem := fun s₁ s₂ x ↦ by
        simp only [DiscreteHyper.hadd_def, Set.mem_singleton_iff]
        change (⟨(s₁ + s₂) • x.val⟩ : DiscreteHyper M) = ⟨s₁ • x.val + s₂ • x.val⟩
        simp [add_smul] }

/-- Non-vacuity witness that `LeftHypersemimodule` is inhabited on the nontrivial carrier
`DiscreteHyper ℝ` over `ℝ`. -/
theorem exists_leftHypersemimodule_discrete :
    ∃ (_ : SMul ℝ (DiscreteHyper ℝ)), Nonempty (LeftHypersemimodule ℝ (DiscreteHyper ℝ)) :=
  ⟨⟨fun s x ↦ ⟨s • x.val⟩⟩, ⟨discreteHyper_leftHypersemimodule ℝ ℝ⟩⟩

/-- Combined summary matching both sentences of `\label{cor:H-Rge0-hypersemimodule}`:
`(Hypernumber, ⊞)` carries a left `NNReal`-hypersemimodule structure, and left distributivity
`IsLeftDistribAt t x y` holds for all real scalars `t : ℝ` and `x, y : Hypernumber`. -/
theorem cor_H_Rge0_hypersemimodule :
    Nonempty (LeftHypersemimodule NNReal Hypernumber) ∧
      ∀ (t : ℝ) (x y : Hypernumber), IsLeftDistribAt t x y :=
  ⟨⟨Hypernumber.instLeftHypersemimoduleNNReal⟩, isLeftDistribAt_forall⟩

/-- Counterexample showing that sub-distributivity `(s₁ + s₂) • x ∈ (s₁ • x) ⊞ (s₂ • x)` in
`Hypernumber.instLeftHypersemimoduleNNReal` does not hold with singleton equality on the `Λ`-sector:
`(1 + 1 : NNReal) • (Λ, 1) = (Λ, 2)` whereas `(Λ, 1) ⊞ (Λ, 1) = {(Λ, 2), 0}`. -/
theorem not_add_smul_singleton_of_lambda :
    ({((1 + 1 : NNReal) • Hypernumber.ofLambda 1 one_pos)} : Set Hypernumber) ≠
      HyperAdd.hadd ((1 : NNReal) • Hypernumber.ofLambda 1 one_pos)
        ((1 : NNReal) • Hypernumber.ofLambda 1 one_pos) := by
  intro h
  have h1 : ((1 : NNReal) • Hypernumber.ofLambda 1 one_pos) = Hypernumber.ofLambda 1 one_pos := by
    simp [Hypernumber.nnreal_smul_def]
  have h0 : (0 : Hypernumber) ∈
      HyperAdd.hadd ((1 : NNReal) • Hypernumber.ofLambda 1 one_pos)
        ((1 : NNReal) • Hypernumber.ofLambda 1 one_pos) := by
    rw [h1, Hypernumber.hadd_ofLambda_ofLambda_eq]; simp
  rw [← h, Set.mem_singleton_iff] at h0
  have hs := congrArg Hypernumber.sgn h0
  simp [Hypernumber.nnreal_smul_def, Hypernumber.smul_def] at hs

end Papers.arxiv_2602_21207

end
