module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaehwan Kim, "Three-sign cancellation hypernumber systems and associator curvature",
arXiv:2602.21207 (v1), https://arxiv.org/abs/2602.21207. Original paper copyright (c) 2026
Jaehwan Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Algebra.Group.CanonicalHypergroup.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2602_21207.ThreeSignAdd

/-!
# Three-Sign Cancellation Hypernumbers: Associativity and Associator Curvature

This module formalizes Section 4 (`\label{sec:assoc}`), Theorem `\label{thm:intro-defect}`, and the
non-reversibility observation of Remark `\label{rem:canonical-hypergroup}` from Jaehwan Kim,
*Three-sign cancellation hypernumber systems and associator curvature* (`arXiv:2602.21207v1`).

## Main declarations

- **Associativity basics and counterexamples (`def:assoc-H-triple`–`prop:H-not-assoc`,
  `rem:canonical-hypergroup`)**:
  - `Papers.«arxiv-2602.21207».isAssocAt_rev_iff`: reversal symmetry
    `IsAssocAt x y z ↔ IsAssocAt z y x` under commutative hyperaddition on `Hypernumber`.
  - `Papers.«arxiv-2602.21207».assoc_not_permutation_invariant`,
    `Papers.«arxiv-2602.21207».not_isAssocAt_perm_of_isAssocAt`: explicit counterexample showing
    that associativity at a triple is not invariant under arbitrary permutations.
  - `Papers.«arxiv-2602.21207».isAssocAt_of_zero`: associativity holds whenever at least one of the
    three entries is `0`.
  - `Papers.«arxiv-2602.21207».isAssocAt_of_mem_Rc`,
    `Papers.«arxiv-2602.21207».realAddEquivRc`: associativity on `Rc` and additive group
    isomorphism `(ℝ, +) ≃+ (Rc, ⊞)`.
  - `Papers.«arxiv-2602.21207».not_isAssocAt_one_one_one`,
    `Papers.«arxiv-2602.21207».not_isAssoc_hypernumber`: failure of global associativity at
    `((+, 1), (-, 1), (Λ, 1))`.
  - `Papers.«arxiv-2602.21207».not_isReversibleHyperop_hypernumber`,
    `Papers.«arxiv-2602.21207».not_exists_reversible_neg_hypernumber`: failure of
    canonical-hypergroup reversibility on `Hypernumber` for any candidate inverse map.
- **Non-associativity for ordered `(+, -, Λ)` triples
  (`lem:assoc-bracketings`–`prop:assoc-defect-2min`, `rem:order-sensitivity`)**:
  - `Papers.«arxiv-2602.21207».assoc_bracketings_pos_neg_lambda`,
    `Papers.«arxiv-2602.21207».isAssocAt_pos_neg_lambda_iff`,
    `Papers.«arxiv-2602.21207».not_isAssocAt_pos_neg_lambda`: explicit singleton computations in the
    `Λ`-sector and systematic failure of associativity for all `((+, a), (-, b), (Λ, c))` with
    `a, b, c > 0`.
  - `Papers.«arxiv-2602.21207».isAssocAt_pos_lambda_neg`,
    `Papers.«arxiv-2602.21207».isAssocAt_neg_lambda_pos`: associativity holds for all ordered
    triples `((+, a), (Λ, c), (-, b))` and `((-, b), (Λ, c), (+, a))` with `a, b, c > 0`.
  - `Papers.«arxiv-2602.21207».assoc_defect_eq_cancellationMass`,
    `Papers.«arxiv-2602.21207».add_sub_abs_sub_eq_two_min`,
    `Papers.«arxiv-2602.21207».assoc_defect_eq_two_min`: identification of the magnitude difference
    with `C(a, -b)` and `2 * min a b`.
- **Associativity defect function and regularity (`def:defect-function`–`lem:defect-homogeneity`)**:
  - `Papers.«arxiv-2602.21207».leftMag`, `Papers.«arxiv-2602.21207».rightMag`,
    `Papers.«arxiv-2602.21207».assocCurv`, `Papers.«arxiv-2602.21207».assocCurv_eq_add_sub_abs`:
    left/right bracketing magnitudes and associator curvature `assocCurv a b c = a + b - |a - b|`.
  - `Papers.«arxiv-2602.21207».assocCurv_nonneg`, `Papers.«arxiv-2602.21207».assocCurv_indep_c`,
    `Papers.«arxiv-2602.21207».assocCurv_eq_two_min`, `Papers.«arxiv-2602.21207».assocCurv_comm`,
    `Papers.«arxiv-2602.21207».assocCurv_pos`,
    `Papers.«arxiv-2602.21207».assocCurv_eq_cancellationMass`: basic algebraic properties and
    equality with `cancellationMass a (-b)`.
  - `Papers.«arxiv-2602.21207».continuous_assocCurv`, `Papers.«arxiv-2602.21207».assocCurv_of_ge`,
    `Papers.«arxiv-2602.21207».assocCurv_of_lt`,
    `Papers.«arxiv-2602.21207».monotone_assocCurv_left`,
    `Papers.«arxiv-2602.21207».monotoneOn_assocCurv_left`,
    `Papers.«arxiv-2602.21207».monotone_assocCurv_right`,
    `Papers.«arxiv-2602.21207».monotoneOn_assocCurv_right`,
    `Papers.«arxiv-2602.21207».continuous_assocCurv_left`,
    `Papers.«arxiv-2602.21207».continuous_assocCurv_right`,
    `Papers.«arxiv-2602.21207».assocCurv_smul`: continuity, piecewise linearity, monotonicity, and
    positive homogeneity.
- **Main defect theorems (`thm:intro-defect`, `thm:assoc-defect-proof`, `thm:defect-summary`)**:
  - `Papers.«arxiv-2602.21207».thm_intro_defect`, `Papers.«arxiv-2602.21207».thm_defect_summary`.

## Source correspondence

Mapping against `main_submission_v2.tex`:

- `\label{sec:assoc}`, `\label{subsec:assoc-basics}`: Section 1 of this module.
- `\label{def:assoc-H-triple}`: `IsAssocAt`, `Hyperop.IsAssoc`, `isAssoc_iff_forall_isAssocAt`
  (imported from `Defs` and `Preliminaries`).
- `\label{lem:assoc-permutation}`: `isAssocAt_rev_iff` (repaired reversal symmetry; full
  permutation invariance does not hold in general, see `assoc_not_permutation_invariant` and
  Formalization notes).
- `\label{lem:assoc-zero}`: `isAssocAt_of_zero`.
- `\label{prop:assoc-Rc}`: `isAssocAt_of_mem_Rc`, `realAddEquivRc`, together with `Rc.instField`,
  `Rc.hadd_coe`, and `realRingEquivRc` (from `ThreeSignAdd`).
- `\label{prop:H-not-assoc}`: `not_isAssocAt_one_one_one`, `not_isAssoc_hypernumber`.
- `\label{rem:assoc-basic-summary}`: `isAssocAt_of_zero`, `isAssocAt_of_mem_Rc`.
- `\label{rem:canonical-hypergroup}`: `not_isAssoc_hypernumber`,
  `not_isReversibleHyperop_hypernumber`, `not_exists_reversible_neg_hypernumber`.
- `\label{subsec:assoc-plus-minus-lambda}`: Section 2 of this module.
- `\label{lem:assoc-bracketings}`: `assoc_bracketings_pos_neg_lambda`,
  `isAssocAt_pos_neg_lambda_iff`.
- `\label{cor:assoc-failure-family}`: `not_isAssocAt_pos_neg_lambda`.
- `\label{lem:assoc-defect-C}`: `assoc_defect_eq_cancellationMass`.
- `\label{prop:assoc-defect-2min}`: `add_sub_abs_sub_eq_two_min`, `assoc_defect_eq_two_min`.
- `\label{thm:assoc-defect-proof}`, `\label{thm:intro-defect}`: `thm_intro_defect`.
- `\label{rem:order-sensitivity}`: `assoc_not_permutation_invariant`,
  `isAssocAt_pos_lambda_neg`, `isAssocAt_neg_lambda_pos`.
- `\label{subsec:assoc-defect-quantitative}`: Section 3 of this module.
- `\label{def:defect-function}`: `leftMag`, `rightMag`, `assocCurv`.
- `\label{lem:defect-basic-properties}`: `assocCurv_nonneg`, `assocCurv_indep_c`,
  `assocCurv_eq_two_min`, `assocCurv_comm`, `assocCurv_pos`.
- `\label{prop:defect-c-mass}`: `assocCurv_eq_cancellationMass`.
- `\label{lem:defect-regularity}`: `continuous_assocCurv`, `assocCurv_of_ge`,
  `assocCurv_of_lt`, `monotoneOn_assocCurv_left`, `monotoneOn_assocCurv_right`,
  `continuous_assocCurv_left`, `continuous_assocCurv_right`.
- `\label{lem:defect-homogeneity}`: `assocCurv_smul`.
- `\label{thm:defect-summary}`, `\label{rem:defect-outlook}`: `thm_defect_summary`.

## Formalization notes

- `\label{lem:assoc-permutation}` (`arXiv:2602.21207v1`, lines 2181–2208): the statement asserts
  that associativity at a triple `(x, y, z)` implies associativity at every permutation
  `(x', y', z')` of `(x, y, z)`. Under commutativity alone, only reversal symmetry
  `IsAssocAt x y z ↔ IsAssocAt z y x` holds in general (`isAssocAt_rev_iff`); in the proof text,
  the claimed equality `y ⊞ (x ⊞ z) = x ⊞ (y ⊞ z)` need not hold. On `Hypernumber`, taking
  `x = (+, 1)`, `y = (Λ, 1)`, and `z = (-, 1)` gives
  `(x ⊞ y) ⊞ z = {(Λ, 3)} = x ⊞ (y ⊞ z)` (so `IsAssocAt x y z` holds), whereas the permutation
  `(x, z, y) = ((+, 1), (-, 1), (Λ, 1))` gives
  `(x ⊞ z) ⊞ y = {(Λ, 1)} ≠ {(Λ, 3)} = x ⊞ (z ⊞ y)` (so `IsAssocAt x z y` fails), witnessed
  by `assoc_not_permutation_invariant` and `not_isAssocAt_perm_of_isAssocAt`. Downstream invocations
  in `\label{lem:assoc-zero}` and `\label{rem:assoc-basic-summary}` hold unconditionally by direct
  verification for all three positions (`isAssocAt_of_zero` and `isAssocAt_of_mem_Rc`).
-/

@[expose] public section

namespace Papers.arxiv_2602_21207

/-! ### 1. Associativity Basics and Non-Reversibility -/

/-- Reversal symmetry of associativity at a triple in `Hypernumber`:
`IsAssocAt x y z ↔ IsAssocAt z y x`. -/
theorem isAssocAt_rev_iff {x y z : Hypernumber} : IsAssocAt x y z ↔ IsAssocAt z y x :=
  IsAssocAt.rev_iff Hypernumber.hadd_comm

/-- Associativity holds at any triple containing `0` in any of the three positions. -/
theorem isAssocAt_of_zero {x y z : Hypernumber} (h : x = 0 ∨ y = 0 ∨ z = 0) :
    IsAssocAt x y z := by
  rcases h with rfl | rfl | rfl
  · rw [isAssocAt_iff, Hypernumber.zero_hadd, haddRight_singleton]
    ext w
    simp
  · rw [isAssocAt_iff, Hypernumber.hadd_zero, Hypernumber.zero_hadd, haddRight_singleton,
      haddLeft_singleton]
  · rw [isAssocAt_iff, Hypernumber.hadd_zero, haddLeft_singleton]
    ext w
    simp

/-- Associativity holds at every triple in the classical real line `Rc`. -/
theorem isAssocAt_of_mem_Rc {x y z : Hypernumber} (hx : x ∈ Rc) (hy : y ∈ Rc) (hz : z ∈ Rc) :
    IsAssocAt x y z := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  rcases hz with ⟨c, rfl⟩
  rw [isAssocAt_iff, hadd_iemb, haddRight_singleton, hadd_iemb, hadd_iemb, haddLeft_singleton,
    hadd_iemb, add_assoc]

/-- Additive group isomorphism `ℝ ≃+ ↥Rc` induced by `realRingEquivRc`. -/
noncomputable def realAddEquivRc : ℝ ≃+ ↥Rc := realRingEquivRc.toAddEquiv

/-- Evaluation of `realAddEquivRc` in `Hypernumber`. -/
@[simp, grind =] theorem realAddEquivRc_apply_val (r : ℝ) :
    ((realAddEquivRc r : ↥Rc) : Hypernumber) = iemb r := rfl

/-- Failure of associativity at the concrete triple `((+, 1), (-, 1), (Λ, 1))`, where
`((+, 1) ⊞ (-, 1)) ⊞ (Λ, 1) = {(Λ, 1)}` while `(+, 1) ⊞ ((-, 1) ⊞ (Λ, 1)) = {(Λ, 3)}`. -/
theorem not_isAssocAt_one_one_one :
    ¬IsAssocAt (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofNeg 1 one_pos)
      (Hypernumber.ofLambda 1 one_pos) := by
  rw [isAssocAt_iff, Hypernumber.hadd_ofPos_ofNeg_eq, haddRight_singleton, Hypernumber.zero_hadd,
    Hypernumber.hadd_ofNeg_ofLambda, haddLeft_singleton, Hypernumber.hadd_ofPos_ofLambda,
    Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
  linarith

/-- Hyperaddition on `Hypernumber` is not globally associative. -/
theorem not_isAssoc_hypernumber :
    ¬Hyperop.IsAssoc (HyperAdd.hadd (H := Hypernumber)) := by
  rw [isAssoc_iff_forall_isAssocAt]
  intro h
  exact not_isAssocAt_one_one_one (h _ _ _)

/-- Counterexample showing that associativity at a triple in `Hypernumber` is not invariant under
arbitrary permutations: `((+, 1), (Λ, 1), (-, 1))` is associative whereas its permutation
`((+, 1), (-, 1), (Λ, 1))` is not. -/
theorem assoc_not_permutation_invariant :
    IsAssocAt (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofLambda 1 one_pos)
        (Hypernumber.ofNeg 1 one_pos) ∧
      ¬IsAssocAt (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofNeg 1 one_pos)
        (Hypernumber.ofLambda 1 one_pos) := by
  refine ⟨?_, not_isAssocAt_one_one_one⟩
  rw [isAssocAt_iff, Hypernumber.hadd_ofPos_ofLambda, haddRight_singleton,
    Hypernumber.hadd_ofLambda_ofNeg, Hypernumber.hadd_ofLambda_ofNeg, haddLeft_singleton,
    Hypernumber.hadd_ofPos_ofLambda, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
  ring

/-- Negated universal form of permutation invariance: associativity at `(x, y, z)` does not in
general imply associativity at `(x, z, y)`. -/
theorem not_isAssocAt_perm_of_isAssocAt :
    ¬∀ x y z : Hypernumber, IsAssocAt x y z → IsAssocAt x z y := by
  intro h
  exact assoc_not_permutation_invariant.2 (h _ _ _ assoc_not_permutation_invariant.1)

/-- Hyperaddition on `Hypernumber` fails the canonical-hypergroup reversibility axiom:
`(Λ, 2) ∈ (+, 1) ⊞ (Λ, 1)` holds while `(Λ, 1) ∈ (-(+, 1)) ⊞ (Λ, 2) = {(Λ, 3)}` fails. -/
theorem not_isReversibleHyperop_hypernumber :
    ¬Hyperop.IsReversibleHyperop (HyperAdd.hadd (H := Hypernumber)) (- ·) := by
  rw [Hyperop.isReversibleHyperop_iff]
  intro h
  have hmem : Hypernumber.ofLambda 2 two_pos ∈
      HyperAdd.hadd (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofLambda 1 one_pos) := by
    rw [Hypernumber.hadd_ofPos_ofLambda, Set.mem_singleton_iff, Hypernumber.ofLambda_inj]
    norm_num
  have hrev := (h _ _ _ hmem).2
  rw [Hypernumber.neg_ofPos, Hypernumber.hadd_ofNeg_ofLambda, Set.mem_singleton_iff,
    Hypernumber.ofLambda_inj] at hrev
  linarith

/-- Hyperaddition on `Hypernumber` fails reversibility under *every* candidate negation map:
`(Λ, 2) ∈ (+, 1) ⊞ (Λ, 1)` whereas `(Λ, 1) ∉ w ⊞ (Λ, 2)` for all `w : Hypernumber`. -/
theorem not_exists_reversible_neg_hypernumber :
    ∀ negFn : Hypernumber → Hypernumber,
      ¬Hyperop.IsReversibleHyperop (HyperAdd.hadd (H := Hypernumber)) negFn := by
  intro negFn h
  have hmem : Hypernumber.ofLambda 2 two_pos ∈
      HyperAdd.hadd (Hypernumber.ofPos 1 one_pos) (Hypernumber.ofLambda 1 one_pos) := by
    rw [Hypernumber.hadd_ofPos_ofLambda, Set.mem_singleton_iff, Hypernumber.ofLambda_inj]
    norm_num
  have hrev := (h _ _ _ hmem).2
  cases hw : negFn (Hypernumber.ofPos 1 one_pos) with
  | zero =>
    rw [hw, Hypernumber.zero_eq, Hypernumber.zero_hadd, Set.mem_singleton_iff,
      Hypernumber.ofLambda_inj] at hrev
    linarith
  | of σ b hb =>
    rw [hw] at hrev
    cases σ
    · change Hypernumber.ofLambda 1 one_pos ∈
          HyperAdd.hadd (Hypernumber.ofPos b hb) (Hypernumber.ofLambda 2 two_pos) at hrev
      rw [Hypernumber.hadd_ofPos_ofLambda, Set.mem_singleton_iff, Hypernumber.ofLambda_inj] at hrev
      linarith
    · change Hypernumber.ofLambda 1 one_pos ∈
          HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda 2 two_pos) at hrev
      rw [Hypernumber.hadd_ofNeg_ofLambda, Set.mem_singleton_iff, Hypernumber.ofLambda_inj] at hrev
      linarith
    · by_cases hb2 : b = 2
      · subst hb2
        change Hypernumber.ofLambda 1 one_pos ∈
            HyperAdd.hadd (Hypernumber.ofLambda 2 two_pos) (Hypernumber.ofLambda 2 two_pos) at hrev
        rw [Hypernumber.hadd_ofLambda_ofLambda_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hrev
        rcases hrev with h1 | h0
        · rw [Hypernumber.ofLambda_inj] at h1
          linarith
        · cases h0
      · change Hypernumber.ofLambda 1 one_pos ∈
            HyperAdd.hadd (Hypernumber.ofLambda b hb) (Hypernumber.ofLambda 2 two_pos) at hrev
        rw [Hypernumber.hadd_ofLambda_ofLambda_ne hb two_pos hb2, Set.mem_insert_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hrev
        rcases hrev with hlam | hpos | hneg
        · rw [Hypernumber.ofLambda_inj] at hlam
          linarith
        · cases hpos
        · cases hneg

/-! ### 2. Non-Associativity for Ordered `(+, -, Λ)` Triples -/

/-- Exact singleton formulas for the two bracketings of `((+, a), (-, b), (Λ, c))`:
`((+, a) ⊞ (-, b)) ⊞ (Λ, c) = {(Λ, c + |a - b|)}` and
`(+, a) ⊞ ((-, b) ⊞ (Λ, c)) = {(Λ, a + b + c)}`. -/
theorem assoc_bracketings_pos_neg_lambda {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) =
      {Hypernumber.ofLambda (c + |a - b|) (add_pos_of_pos_of_nonneg hc (abs_nonneg _))} ∧
    haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) =
      {Hypernumber.ofLambda (a + b + c) (add_pos (add_pos ha hb) hc)} := by
  constructor
  · rcases lt_trichotomy a b with h | rfl | h
    · rw [Hypernumber.hadd_ofPos_ofNeg_lt ha hb h, haddRight_singleton,
        Hypernumber.hadd_ofNeg_ofLambda, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj,
        abs_of_neg (sub_neg.mpr h)]
      ring
    · rw [Hypernumber.hadd_ofPos_ofNeg_eq a ha, haddRight_singleton, Hypernumber.zero_hadd,
        Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
      simp
    · rw [Hypernumber.hadd_ofPos_ofNeg_gt ha hb h, haddRight_singleton,
        Hypernumber.hadd_ofPos_ofLambda, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj,
        abs_of_pos (sub_pos.mpr h)]
      ring
  · rw [Hypernumber.hadd_ofNeg_ofLambda, haddLeft_singleton, Hypernumber.hadd_ofPos_ofLambda,
      Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
    ring

/-- Associativity holds at `((+, a), (-, b), (Λ, c))` if and only if `a + b = |a - b|`. -/
theorem isAssocAt_pos_neg_lambda_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAssocAt (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc) ↔
      a + b = |a - b| := by
  have ⟨hL, hR⟩ := assoc_bracketings_pos_neg_lambda ha hb hc
  rw [isAssocAt_iff, hL, hR, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
  constructor <;> intro h <;> linarith

/-- Every ordered triple `((+, a), (-, b), (Λ, c))` with `a, b, c > 0` fails associativity. -/
theorem not_isAssocAt_pos_neg_lambda {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬IsAssocAt (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc) := by
  rw [isAssocAt_pos_neg_lambda_iff ha hb hc]
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    linarith

/-- Every ordered triple `((+, a), (Λ, c), (-, b))` with `a, b, c > 0` is associative, illustrating
order sensitivity of associativity on the sign multiset `{+, -, Λ}`. -/
theorem isAssocAt_pos_lambda_neg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAssocAt (Hypernumber.ofPos a ha) (Hypernumber.ofLambda c hc) (Hypernumber.ofNeg b hb) := by
  rw [isAssocAt_iff, Hypernumber.hadd_ofPos_ofLambda, haddRight_singleton,
    Hypernumber.hadd_ofLambda_ofNeg, Hypernumber.hadd_ofLambda_ofNeg, haddLeft_singleton,
    Hypernumber.hadd_ofPos_ofLambda, Set.singleton_eq_singleton_iff, Hypernumber.ofLambda_inj]
  ring

/-- Every ordered triple `((-, b), (Λ, c), (+, a))` with `a, b, c > 0` is also associative, by
reversal symmetry from `isAssocAt_pos_lambda_neg`. -/
theorem isAssocAt_neg_lambda_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsAssocAt (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc) (Hypernumber.ofPos a ha) :=
  isAssocAt_rev_iff.mp (isAssocAt_pos_lambda_neg ha hb hc)

/-- Elementary identity `a + b - |a - b| = 2 * min a b` for nonnegative real numbers `a, b ≥ 0`. -/
theorem add_sub_abs_sub_eq_two_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b - |a - b| = 2 * min a b :=
  (cancellationMass_neg_right ha hb).1.symm.trans (cancellationMass_neg_right ha hb).2

/-- Magnitude difference of the two bracketings for `((+, a), (-, b), (Λ, c))` equals
`a + b - |a - b|` and coincides with the real cancellation mass `C(a, -b)`. -/
theorem assoc_defect_eq_cancellationMass {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {uL uR : Hypernumber}
    (huL : haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) = {uL})
    (huR : haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) = {uR}) :
    uL.mag = c + |a - b| ∧ uR.mag = a + b + c ∧
      uR.mag - uL.mag = a + b - |a - b| ∧ uR.mag - uL.mag = cancellationMass a (-b) := by
  have ⟨hL, hR⟩ := assoc_bracketings_pos_neg_lambda ha hb hc
  rw [huL, Set.singleton_eq_singleton_iff] at hL
  rw [huR, Set.singleton_eq_singleton_iff] at hR
  have hmL : uL.mag = c + |a - b| := by rw [hL, Hypernumber.mag_ofLambda]
  have hmR : uR.mag = a + b + c := by rw [hR, Hypernumber.mag_ofLambda]
  have hdiff : uR.mag - uL.mag = a + b - |a - b| := by rw [hmL, hmR]; ring
  refine ⟨hmL, hmR, hdiff, ?_⟩
  rw [hdiff, (cancellationMass_neg_right ha.le hb.le).1]

/-- Magnitude difference of the two bracketings for `((+, a), (-, b), (Λ, c))` equals
`2 * min a b`. -/
theorem assoc_defect_eq_two_min {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {uL uR : Hypernumber}
    (huL : haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) = {uL})
    (huR : haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) = {uR}) :
    uR.mag - uL.mag = 2 * min a b := by
  have h := (assoc_defect_eq_cancellationMass ha hb hc huL huR).2.2.1
  rw [h, add_sub_abs_sub_eq_two_min ha.le hb.le]

/-! ### 3. Associativity Defect Function and Regularity -/

/-- Magnitude `m_L(a, b, c) = c + |a - b|` of the left bracketing `((+, a) ⊞ (-, b)) ⊞ (Λ, c)`. -/
def leftMag (a b c : ℝ) : ℝ := c + |a - b|

/-- Definitional unfolding of `leftMag`. -/
lemma leftMag_def (a b c : ℝ) : leftMag a b c = c + |a - b| := rfl

/-- Evaluation of `leftMag` when the first two arguments are equal. -/
@[simp, grind =] theorem leftMag_self (a c : ℝ) : leftMag a a c = c := by
  simp [leftMag_def]

/-- Evaluation of `leftMag` at `a = 0`. -/
@[simp, grind =] theorem leftMag_zero_left (b c : ℝ) : leftMag 0 b c = c + |b| := by
  simp [leftMag_def]

/-- Evaluation of `leftMag` at `b = 0`. -/
@[simp, grind =] theorem leftMag_zero_right (a c : ℝ) : leftMag a 0 c = c + |a| := by
  simp [leftMag_def]

/-- Evaluation of `leftMag` at `c = 0`. -/
@[simp, grind =] theorem leftMag_zero_third (a b : ℝ) : leftMag a b 0 = |a - b| := by
  simp [leftMag_def]

/-- Symmetry of `leftMag` in its first two arguments. -/
theorem leftMag_comm (a b c : ℝ) : leftMag a b c = leftMag b a c := by
  simp only [leftMag_def, abs_sub_comm]

/-- Magnitude `m_R(a, b, c) = a + b + c` of the right bracketing `(+, a) ⊞ ((-, b) ⊞ (Λ, c))`. -/
def rightMag (a b c : ℝ) : ℝ := a + b + c

/-- Definitional unfolding of `rightMag`. -/
lemma rightMag_def (a b c : ℝ) : rightMag a b c = a + b + c := rfl

/-- Evaluation of `rightMag` at `a = 0`. -/
@[simp, grind =] theorem rightMag_zero_left (b c : ℝ) : rightMag 0 b c = b + c := by
  simp [rightMag_def]

/-- Evaluation of `rightMag` at `b = 0`. -/
@[simp, grind =] theorem rightMag_zero_right (a c : ℝ) : rightMag a 0 c = a + c := by
  simp [rightMag_def]

/-- Evaluation of `rightMag` at `c = 0`. -/
@[simp, grind =] theorem rightMag_zero_third (a b : ℝ) : rightMag a b 0 = a + b := by
  simp [rightMag_def]

/-- Symmetry of `rightMag` in its first two arguments. -/
theorem rightMag_comm (a b c : ℝ) : rightMag a b c = rightMag b a c := by
  simp only [rightMag_def, add_comm a b]

/-- Associator curvature (associativity defect) `AssocCurv(a, b, c) = m_R(a, b, c) - m_L(a, b, c)`
for the ordered `(+, -, Λ)` triple `((+, a), (-, b), (Λ, c))`. -/
def assocCurv (a b c : ℝ) : ℝ := rightMag a b c - leftMag a b c

/-- Definitional unfolding of `assocCurv`. -/
lemma assocCurv_def (a b c : ℝ) : assocCurv a b c = rightMag a b c - leftMag a b c := rfl

/-- Explicit closed form `assocCurv a b c = a + b - |a - b|`. -/
theorem assocCurv_eq_add_sub_abs (a b c : ℝ) : assocCurv a b c = a + b - |a - b| := by
  rw [assocCurv_def, rightMag_def, leftMag_def]
  ring

/-- Evaluation of `assocCurv` at `a = 0`. -/
@[simp, grind =] theorem assocCurv_zero_left (b c : ℝ) : assocCurv 0 b c = b - |b| := by
  simp [assocCurv_eq_add_sub_abs]

/-- Evaluation of `assocCurv` at `b = 0`. -/
@[simp, grind =] theorem assocCurv_zero_right (a c : ℝ) : assocCurv a 0 c = a - |a| := by
  simp [assocCurv_eq_add_sub_abs]

/-- Evaluation of `assocCurv` when the first two arguments are equal. -/
@[simp, grind =] theorem assocCurv_self (a c : ℝ) : assocCurv a a c = 2 * a := by
  simp only [assocCurv_eq_add_sub_abs, sub_self, abs_zero, sub_zero, two_mul]

/-- The associator curvature coincides with the real cancellation mass `C(a, -b)` for `a, b ≥ 0`. -/
theorem assocCurv_eq_cancellationMass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    assocCurv a b c = cancellationMass a (-b) := by
  rw [assocCurv_eq_add_sub_abs, (cancellationMass_neg_right ha hb).1]

/-- The associator curvature is nonnegative whenever `a, b ≥ 0`. -/
theorem assocCurv_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) : 0 ≤ assocCurv a b c := by
  rw [assocCurv_eq_cancellationMass ha hb c]
  exact cancellationMass_nonneg a (-b)

/-- The associator curvature `assocCurv a b c` is independent of the third parameter `c`. -/
theorem assocCurv_indep_c (a b c c' : ℝ) : assocCurv a b c = assocCurv a b c' := by
  simp only [assocCurv_eq_add_sub_abs]

/-- Explicit minimum formula `assocCurv a b c = 2 * min a b` for `a, b ≥ 0`. -/
theorem assocCurv_eq_two_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) :
    assocCurv a b c = 2 * min a b := by
  rw [assocCurv_eq_add_sub_abs, add_sub_abs_sub_eq_two_min ha hb]

/-- Symmetry of `assocCurv` in its first two arguments. -/
theorem assocCurv_comm (a b c : ℝ) : assocCurv a b c = assocCurv b a c := by
  simp only [assocCurv_eq_add_sub_abs, add_comm a b, abs_sub_comm a b]

/-- Strict positivity of `assocCurv a b c` whenever `a, b > 0`. -/
theorem assocCurv_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) : 0 < assocCurv a b c := by
  rw [assocCurv_eq_two_min ha.le hb.le c]
  exact mul_pos two_pos (lt_min ha hb)

/-- Joint continuity of `assocCurv` on `ℝ × ℝ × ℝ` (and hence on `[0, ∞)³` and `(0, ∞)³`). -/
theorem continuous_assocCurv :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ assocCurv p.1 p.2.1 p.2.2) := by
  simp only [assocCurv_eq_add_sub_abs]
  exact (continuous_fst.add continuous_snd.fst).sub
    (continuous_fst.sub continuous_snd.fst).abs

/-- Piecewise-linear branch `assocCurv a b c = 2 * b` on the region `b ≤ a`. -/
theorem assocCurv_of_ge {a b : ℝ} (hab : b ≤ a) (c : ℝ) : assocCurv a b c = 2 * b := by
  rw [assocCurv_eq_add_sub_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

/-- Piecewise-linear branch `assocCurv a b c = 2 * a` on the region `a < b`. -/
theorem assocCurv_of_lt {a b : ℝ} (hab : a < b) (c : ℝ) : assocCurv a b c = 2 * a := by
  rw [assocCurv_eq_add_sub_abs, abs_of_neg (sub_neg.mpr hab)]
  ring

/-- Monotonicity of `a ↦ assocCurv a b c` on `ℝ`. -/
theorem monotone_assocCurv_left (b c : ℝ) : Monotone (fun a ↦ assocCurv a b c) := by
  intro a₁ a₂ ha
  dsimp only
  rcases lt_or_ge a₁ b with h₁ | h₁ <;> rcases lt_or_ge a₂ b with h₂ | h₂
  · rw [assocCurv_of_lt h₁, assocCurv_of_lt h₂]
    linarith
  · rw [assocCurv_of_lt h₁, assocCurv_of_ge h₂]
    linarith
  · exact False.elim (not_lt_of_ge (h₁.trans ha) h₂)
  · rw [assocCurv_of_ge h₁, assocCurv_of_ge h₂]

/-- Monotonicity of `a ↦ assocCurv a b c` on `[0, ∞)`. -/
theorem monotoneOn_assocCurv_left (b c : ℝ) :
    MonotoneOn (fun a ↦ assocCurv a b c) (Set.Ici 0) :=
  (monotone_assocCurv_left b c).monotoneOn _

/-- Monotonicity of `b ↦ assocCurv a b c` on `ℝ`. -/
theorem monotone_assocCurv_right (a c : ℝ) : Monotone (fun b ↦ assocCurv a b c) := by
  intro b₁ b₂ hb
  dsimp only
  rw [assocCurv_comm a b₁ c, assocCurv_comm a b₂ c]
  exact monotone_assocCurv_left a c hb

/-- Monotonicity of `b ↦ assocCurv a b c` on `[0, ∞)`. -/
theorem monotoneOn_assocCurv_right (a c : ℝ) :
    MonotoneOn (fun b ↦ assocCurv a b c) (Set.Ici 0) :=
  (monotone_assocCurv_right a c).monotoneOn _

/-- Continuity of `a ↦ assocCurv a b c` for fixed `b` and `c`. -/
theorem continuous_assocCurv_left (b c : ℝ) : Continuous (fun a ↦ assocCurv a b c) := by
  simp only [assocCurv_eq_add_sub_abs]
  exact (continuous_id.add continuous_const).sub (continuous_id.sub continuous_const).abs

/-- Continuity of `b ↦ assocCurv a b c` for fixed `a` and `c`. -/
theorem continuous_assocCurv_right (a c : ℝ) : Continuous (fun b ↦ assocCurv a b c) := by
  simp only [assocCurv_comm a _ c]
  exact continuous_assocCurv_left a c

/-- Positive homogeneity of `assocCurv` under nonnegative simultaneous scaling `t ≥ 0`. -/
theorem assocCurv_smul {t : ℝ} (ht : 0 ≤ t) (a b c : ℝ) :
    assocCurv (t * a) (t * b) (t * c) = t * assocCurv a b c := by
  rw [assocCurv_eq_add_sub_abs, assocCurv_eq_add_sub_abs, ← mul_sub, abs_mul, abs_of_nonneg ht]
  ring

/-! ### 4. Main Associator Curvature Theorems -/

/-- Associator curvature theorem for ordered `(+, a), (-, b), (Λ, c)` triples (`a, b, c > 0`):
explicit singleton `Λ`-sector bracketings, `assocCurv` formulas (`a + b - |a - b|`,
`2 * min a b`, `C(a, -b)`), independence of `c`, and failure of associativity. -/
theorem thm_intro_defect {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) =
      {Hypernumber.ofLambda (c + |a - b|) (add_pos_of_pos_of_nonneg hc (abs_nonneg _))} ∧
    haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) =
      {Hypernumber.ofLambda (a + b + c) (add_pos (add_pos ha hb) hc)} ∧
    assocCurv a b c = a + b - |a - b| ∧
    assocCurv a b c = 2 * min a b ∧
    assocCurv a b c = cancellationMass a (-b) ∧
    (∀ c' : ℝ, assocCurv a b c = assocCurv a b c') ∧
    ¬IsAssocAt (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb)
      (Hypernumber.ofLambda c hc) :=
  ⟨(assoc_bracketings_pos_neg_lambda ha hb hc).1,
   (assoc_bracketings_pos_neg_lambda ha hb hc).2,
   assocCurv_eq_add_sub_abs a b c,
   assocCurv_eq_two_min ha.le hb.le c,
   assocCurv_eq_cancellationMass ha.le hb.le c,
   fun c' ↦ assocCurv_indep_c a b c c',
   not_isAssocAt_pos_neg_lambda ha hb hc⟩

/-- Complete quantitative associativity-defect summary for ordered triples
`((+, a), (-, b), (Λ, c))` with `a, b, c > 0`: bracketing singletons with magnitudes `leftMag`
and `rightMag`, cancellation-mass and `2 * min` formulas, `c`-independence, coordinatewise
continuity, monotonicity, and piecewise linearity, positive homogeneity, strict positivity, and
systematic non-associativity. -/
theorem thm_defect_summary {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (haddRight (HyperAdd.hadd (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb))
        (Hypernumber.ofLambda c hc) =
      {Hypernumber.ofLambda (leftMag a b c)
        (by rw [leftMag_def]; exact add_pos_of_pos_of_nonneg hc (abs_nonneg _))} ∧
     haddLeft (Hypernumber.ofPos a ha)
        (HyperAdd.hadd (Hypernumber.ofNeg b hb) (Hypernumber.ofLambda c hc)) =
      {Hypernumber.ofLambda (rightMag a b c)
        (by rw [rightMag_def]; exact add_pos (add_pos ha hb) hc)}) ∧
    (assocCurv a b c = a + b - |a - b| ∧
     assocCurv a b c = 2 * min a b ∧
     assocCurv a b c = cancellationMass a (-b) ∧
     ∀ c' : ℝ, assocCurv a b c = assocCurv a b c') ∧
    ((Continuous (fun a' ↦ assocCurv a' b c) ∧
      MonotoneOn (fun a' ↦ assocCurv a' b c) (Set.Ici 0) ∧
      (∀ a' : ℝ, b ≤ a' → assocCurv a' b c = 2 * b) ∧
      (∀ a' : ℝ, a' < b → assocCurv a' b c = 2 * a')) ∧
     (Continuous (fun b' ↦ assocCurv a b' c) ∧
      MonotoneOn (fun b' ↦ assocCurv a b' c) (Set.Ici 0) ∧
      (∀ b' : ℝ, a ≤ b' → assocCurv a b' c = 2 * a) ∧
      (∀ b' : ℝ, b' < a → assocCurv a b' c = 2 * b'))) ∧
    (∀ {t : ℝ}, 0 ≤ t → assocCurv (t * a) (t * b) (t * c) = t * assocCurv a b c) ∧
    (0 < assocCurv a b c ∧
     ¬IsAssocAt (Hypernumber.ofPos a ha) (Hypernumber.ofNeg b hb)
       (Hypernumber.ofLambda c hc)) := by
  refine ⟨assoc_bracketings_pos_neg_lambda ha hb hc,
    ⟨assocCurv_eq_add_sub_abs a b c, assocCurv_eq_two_min ha.le hb.le c,
      assocCurv_eq_cancellationMass ha.le hb.le c, fun c' ↦ assocCurv_indep_c a b c c'⟩,
    ⟨⟨continuous_assocCurv_left b c, monotoneOn_assocCurv_left b c,
        fun a' ha' ↦ assocCurv_of_ge ha' c, fun a' ha' ↦ assocCurv_of_lt ha' c⟩,
      ⟨continuous_assocCurv_right a c, monotoneOn_assocCurv_right a c,
        fun b' hb' ↦ by rw [assocCurv_comm]; exact assocCurv_of_ge hb' c,
        fun b' hb' ↦ by rw [assocCurv_comm]; exact assocCurv_of_lt hb' c⟩⟩,
    fun {t} ht ↦ assocCurv_smul ht a b c,
    ⟨assocCurv_pos ha hb c, not_isAssocAt_pos_neg_lambda ha hb hc⟩⟩

end Papers.arxiv_2602_21207

end
