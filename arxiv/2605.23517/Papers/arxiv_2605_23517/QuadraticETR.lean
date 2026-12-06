module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit
public import Papers.arxiv_2605_23517.Defs

import CslibFrontier.Computability.Complexity.RealAlgebraic.CriticalCoordinateCandidates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
import CslibFrontier.Logics.RealArithmetic.TermTokenDecoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from `ETR` to Bounded Quadratic Real Systems

To establish **Lemma 11 (`lem:cqhardness`)** and the $\exists\mathbb{R}$-completeness of `ETR-INV`
under standard Lean axioms alone (with zero external axioms), this module proves:

1. A polynomial-time reduction `compileETRWord : List Bool → QuadSys` from arbitrary raw bit words
   of `Cslib.Complexity.ETR` to well-formed real quadratic constraint systems `QuadSys` with atomic
   constraints `x = 1`, `x + y = z`, and `x · y = z`, preserving satisfiability over `ℝ`
   (Tseitin arithmeticization of Boolean combinations of polynomial equalities and strict
   inequalities).
2. A doubly-exponential solution-radius bound (`QuadSys.bounded_satisfiable_of_satisfiable`) proved
   directly from `MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen`,
   `leadingCoeff_swap_parametricCoordinatePolynomial_bounds`, and Cauchy's root bound, together with
   a polynomial-time computable repeated-squaring depth `quadSysSquaringDepth`.

## References

* [M. Abrahamsen, A. Adamaszek, T. Miltzow,
  *The Art Gallery Problem is $\exists\mathbb{R}$-complete*,
  J. ACM 69(1) (2021)][AAM2021]
* [J. Stade, *Probabilistically checkable proofs for the Existential Theory of the Reals*,
  arXiv:2605.23517, Section 5][Stade2026]
-/

public section

namespace Papers.arxiv_2605_23517

open Cslib.Complexity Cslib.Logic.RealArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators Polynomial

/-! ### Real Quadratic Systems (`x = 1`, `x + y = z`, `x · y = z`) -/

/-- Atomic constraint of an unconstrained real quadratic system (`ETR^{1,+,·}`). -/
inductive QuadC : Type
  | eq1 (a : ℕ)
  | add (a b c : ℕ)
  | mul (a b c : ℕ)
  deriving DecidableEq, Repr

/-- Variable-bound predicate for `QuadC`. -/
@[expose]
def QuadC.WellFormed (n : ℕ) : QuadC → Prop
  | .eq1 a => a < n
  | .add a b c => a < n ∧ b < n ∧ c < n
  | .mul a b c => a < n ∧ b < n ∧ c < n

theorem QuadC.WellFormed.mono {n m : ℕ} {c : QuadC} (h : c.WellFormed n) (hnm : n ≤ m) :
    c.WellFormed m := by
  cases c with
  | eq1 a => exact Nat.lt_of_lt_of_le h hnm
  | add a b d => exact ⟨h.1.trans_le hnm, h.2.1.trans_le hnm, h.2.2.trans_le hnm⟩
  | mul a b d => exact ⟨h.1.trans_le hnm, h.2.1.trans_le hnm, h.2.2.trans_le hnm⟩

/-- Real semantics of a quadratic constraint under `σ : ℕ → ℝ`. -/
@[expose]
def QuadC.SatisfiedBy (σ : ℕ → ℝ) : QuadC → Prop
  | .eq1 a => σ a = 1
  | .add a b c => σ a + σ b = σ c
  | .mul a b c => σ a * σ b = σ c

theorem QuadC.SatisfiedBy.congr_lt {n : ℕ} {c : QuadC} (hw : c.WellFormed n)
    {σ τ : ℕ → ℝ} (h : ∀ i < n, σ i = τ i) (hs : c.SatisfiedBy σ) : c.SatisfiedBy τ := by
  cases c with
  | eq1 a => simpa only [SatisfiedBy, ← h a hw] using hs
  | add a b d => simpa only [SatisfiedBy, ← h a hw.1, ← h b hw.2.1, ← h d hw.2.2] using hs
  | mul a b d => simpa only [SatisfiedBy, ← h a hw.1, ← h b hw.2.1, ← h d hw.2.2] using hs

/-- Tuple representation of `QuadC` for polynomial-time encoding. -/
@[expose]
def QuadC.toTuple : QuadC → (Bool × Bool) × (ℕ × (ℕ × ℕ))
  | .eq1 a => ((false, false), (a, (0, 0)))
  | .add a b c => ((false, true), (a, (b, c)))
  | .mul a b c => ((true, false), (a, (b, c)))

theorem QuadC.toTuple_injective : Function.Injective QuadC.toTuple := by
  rintro (⟨a₁⟩ | ⟨a₁, b₁, c₁⟩ | ⟨a₁, b₁, c₁⟩) (⟨a₂⟩ | ⟨a₂, b₂, c₂⟩ | ⟨a₂, b₂, c₂⟩) h <;>
    simp_all [toTuple]

/-- Binary encoding of `QuadC` with unary variable indices. -/
def encQuadC : QuadC ↪ List Bool :=
  ⟨fun c ↦ encPair (encPair encBool encBool)
      (encPair encUnary (encPair encUnary encUnary)) c.toTuple,
    fun _ _ h ↦ QuadC.toTuple_injective
      ((encPair (encPair encBool encBool)
        (encPair encUnary (encPair encUnary encUnary))).injective h)⟩

theorem isPolyTime_QuadC_toTuple :
    ComputableInPolyTime QuadC.toTuple encQuadC
      (encPair (encPair encBool encBool) (encPair encUnary (encPair encUnary encUnary))) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_QuadC_eq1 {α : Type} {enc : α ↪ List Bool} {a : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x ↦ QuadC.eq1 (a x)) enc encQuadC :=
  (((const false).prod (const false)).prod
    (ha.prod ((const 0).prod (const 0)))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_QuadC_add {α : Type} {enc : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x ↦ QuadC.add (a x) (b x) (c x)) enc encQuadC :=
  (((const false).prod (const true)).prod (ha.prod (hb.prod hc))).of_enc_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_QuadC_mul {α : Type} {enc : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x ↦ QuadC.mul (a x) (b x) (c x)) enc encQuadC :=
  (((const true).prod (const false)).prod (ha.prod (hb.prod hc))).of_enc_eq fun _ ↦ rfl

theorem length_encQuadC_le {n : ℕ} {c : QuadC} (hc : c.WellFormed n) :
    (encQuadC c).length ≤ 6 * n + 16 := by
  cases c with
  | eq1 a =>
    change (encPair (encPair encBool encBool)
      (encPair encUnary (encPair encUnary encUnary)) ((false, false), (a, (0, 0)))).length ≤ _
    simp only [length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    have : a < n := hc; omega
  | add a b d =>
    change (encPair (encPair encBool encBool)
      (encPair encUnary (encPair encUnary encUnary)) ((false, true), (a, (b, d)))).length ≤ _
    simp only [length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    rcases hc with ⟨ha, hb, hd⟩; omega
  | mul a b d =>
    change (encPair (encPair encBool encBool)
      (encPair encUnary (encPair encUnary encUnary)) ((true, false), (a, (b, d)))).length ≤ _
    simp only [length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    rcases hc with ⟨ha, hb, hd⟩; omega

attribute [irreducible] encQuadC

/-- A finite system of real quadratic constraints on `vars` variables. -/
@[ext]
structure QuadSys : Type where
  /-- Number of variables. -/
  vars : ℕ
  /-- List of atomic quadratic constraints. -/
  cs : List QuadC
  deriving DecidableEq, Repr

/-- Binary encoding of `QuadSys`. -/
def encQuadSys : QuadSys ↪ List Bool :=
  ⟨fun S ↦ encPair encUnary (encList encQuadC) (S.vars, S.cs),
    fun _ _ h ↦ by
      have hp := (encPair encUnary (encList encQuadC)).injective h
      exact QuadSys.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

private theorem isPolyTime_QuadSys_toPair :
    ComputableInPolyTime (fun S : QuadSys ↦ (S.vars, S.cs))
      encQuadSys (encPair encUnary (encList encQuadC)) :=
  .of_eq fun _ ↦ rfl

@[fun_prop]
theorem isPolyTime_QuadSys_vars {α : Type} {enc : α ↪ List Bool} {f : α → QuadSys}
    (hf : ComputableInPolyTime f enc encQuadSys) :
    ComputableInPolyTime (fun x ↦ (f x).vars) enc encUnary :=
  isPolyTime_QuadSys_toPair.fst'.comp hf

@[fun_prop]
theorem isPolyTime_QuadSys_cs {α : Type} {enc : α ↪ List Bool} {f : α → QuadSys}
    (hf : ComputableInPolyTime f enc encQuadSys) :
    ComputableInPolyTime (fun x ↦ (f x).cs) enc (encList encQuadC) :=
  isPolyTime_QuadSys_toPair.snd'.comp hf

@[fun_prop]
theorem isPolyTime_QuadSys_mk {α : Type} {enc : α ↪ List Bool}
    {v : α → ℕ} {cs : α → List QuadC}
    (hv : ComputableInPolyTime v enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encQuadC)) :
    ComputableInPolyTime (fun x ↦ QuadSys.mk (v x) (cs x)) enc encQuadSys :=
  (hv.prod hcs).of_enc_eq fun _ ↦ rfl

/-- Well-formedness of a `QuadSys`. -/
@[expose]
def QuadSys.WellFormed (S : QuadSys) : Prop :=
  ∀ c ∈ S.cs, c.WellFormed S.vars

/-- Unbounded real satisfiability of a `QuadSys`. -/
@[expose]
def QuadSys.Satisfiable (S : QuadSys) : Prop :=
  ∃ σ : ℕ → ℝ, ∀ c ∈ S.cs, c.SatisfiedBy σ

/-! ### Doubly-Exponential Solution Radius Bound for `QuadSys` -/

/-- Cauchy root bound in terms of the `ℓ₁` coefficient norm `Q.coeffNorm1`: every real root `x` of
a nonzero integer polynomial `Q : ℤ[X]` satisfies `|x| ≤ Q.coeffNorm1`. -/
private lemma abs_le_coeffNorm1_of_eval₂_eq_zero {Q : ℤ[X]} (hQ : Q ≠ 0) {x : ℝ}
    (hx : Polynomial.eval₂ (Int.castRingHom ℝ) x Q = 0) :
    |x| ≤ (Q.coeffNorm1 : ℝ) := by
  have hlead_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hlead_ge : (1 : ℝ) ≤ |(Q.coeff Q.natDegree : ℝ)| := by
    have h1 : 1 ≤ (Q.coeff Q.natDegree).natAbs := Int.natAbs_pos.mpr hlead_ne
    have hcast : |(Q.coeff Q.natDegree : ℝ)| = ((Q.coeff Q.natDegree).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs]
    rw [hcast]
    exact_mod_cast h1
  by_cases hx1 : |x| ≤ 1
  · refine hx1.trans ?_
    have h1 : 1 ≤ Q.coeffNorm1 := (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hlead_ne)).trans
      (Polynomial.natAbs_coeff_le_coeffNorm1 Q Q.natDegree)
    exact_mod_cast h1
  · push Not at hx1
    set d := Q.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq, Polynomial.eval₂_C] at hx
      simp only [Int.coe_castRingHom, Int.cast_eq_zero] at hx
      exact hlead_ne (hd_eq ▸ hx)
    have hsum : (Q.coeff d : ℝ) * x ^ d = -(∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * x ^ i) := by
      have hev := hx
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hev
      change (∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * x ^ i) + (Q.coeff d : ℝ) * x ^ d = 0 at hev
      linarith
    have habs : |(Q.coeff d : ℝ)| * |x| ^ d ≤
        (∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ)) * |x| ^ (d - 1) := by
      calc |(Q.coeff d : ℝ)| * |x| ^ d
          = |(Q.coeff d : ℝ) * x ^ d| := by rw [abs_mul, abs_pow]
        _ = |∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * x ^ i| := by rw [hsum, abs_neg]
        _ ≤ ∑ i ∈ Finset.range d, |(Q.coeff i : ℝ) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ) * |x| ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_pow]
            have hci : |(Q.coeff i : ℝ)| = ((Q.coeff i).natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.cast_natCast, Int.abs_eq_natAbs]
            rw [hci]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_right₀ hx1.le (by have := Finset.mem_range.mp hi; omega)
        _ = (∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ)) * |x| ^ (d - 1) := by
            rw [Finset.sum_mul]
    have hpow_split : |x| ^ d = |x| * |x| ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpd_pos : 0 < |x| ^ (d - 1) := pow_pos (by linarith) _
    have hscaled : |x| * |x| ^ (d - 1) ≤
        (∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ)) * |x| ^ (d - 1) := by
      calc |x| * |x| ^ (d - 1)
          = 1 * (|x| * |x| ^ (d - 1)) := (one_mul _).symm
        _ ≤ |(Q.coeff d : ℝ)| * (|x| * |x| ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hlead_ge (by positivity)
        _ = |(Q.coeff d : ℝ)| * |x| ^ d := by rw [hpow_split]
        _ ≤ (∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ)) * |x| ^ (d - 1) := habs
    have hle_sum : |x| ≤ ∑ i ∈ Finset.range d, ((Q.coeff i).natAbs : ℝ) :=
      le_of_mul_le_mul_right hscaled hpd_pos
    exact hle_sum.trans (by exact_mod_cast Polynomial.sum_natAbs_coeff_le_coeffNorm1 Q _)

/-- Integer polynomial attached to a well-formed `QuadC`. -/
private noncomputable def QuadC.toMvPoly {n : ℕ} : (c : QuadC) → c.WellFormed n →
    MvPolynomial (Fin n) ℤ
  | .eq1 a, h => MvPolynomial.X ⟨a, h⟩ - 1
  | .add a b c, h => MvPolynomial.X ⟨a, h.1⟩ + MvPolynomial.X ⟨b, h.2.1⟩ - MvPolynomial.X ⟨c, h.2.2⟩
  | .mul a b c, h => MvPolynomial.X ⟨a, h.1⟩ * MvPolynomial.X ⟨b, h.2.1⟩ - MvPolynomial.X ⟨c, h.2.2⟩

private lemma QuadC.totalDegree_toMvPoly_le {n : ℕ} (c : QuadC) (h : c.WellFormed n) :
    (c.toMvPoly h).totalDegree ≤ 2 := by
  cases c with
  | eq1 a =>
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X _).le.trans (by decide)
    · simp
  | add a b d =>
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        exact (MvPolynomial.totalDegree_X _).le.trans (by decide)
    · exact (MvPolynomial.totalDegree_X _).le.trans (by decide)
  | mul a b d =>
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X]; decide
    · exact (MvPolynomial.totalDegree_X _).le.trans (by decide)

private lemma QuadC.coeffNorm1_toMvPoly_le {n : ℕ} (c : QuadC) (h : c.WellFormed n) :
    (c.toMvPoly h).coeffNorm1 ≤ 3 := by
  cases c with
  | eq1 a =>
    refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
    simp
  | add a b d =>
    refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
    have h1 := MvPolynomial.coeffNorm1_add_le
      (MvPolynomial.X (R := ℤ) (⟨a, h.1⟩ : Fin n)) (MvPolynomial.X ⟨b, h.2.1⟩)
    simp only [MvPolynomial.coeffNorm1_X] at h1 ⊢
    omega
  | mul a b d =>
    refine (MvPolynomial.coeffNorm1_sub_le _ _).trans ?_
    have h1 := MvPolynomial.coeffNorm1_mul_le
      (MvPolynomial.X (R := ℤ) (⟨a, h.1⟩ : Fin n)) (MvPolynomial.X ⟨b, h.2.1⟩)
    simp only [MvPolynomial.coeffNorm1_X] at h1 ⊢
    omega

private lemma QuadC.eval_toMvPoly_eq_zero_iff {n : ℕ} (c : QuadC) (h : c.WellFormed n)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x ((c.toMvPoly h).map (Int.castRingHom ℝ)) = 0 ↔
      c.SatisfiedBy (fun i ↦ if hi : i < n then x ⟨i, hi⟩ else 0) := by
  cases c with
  | eq1 a =>
    have ha : a < n := h
    simp [toMvPoly, SatisfiedBy, ha, sub_eq_zero]
  | add a b d =>
    simp [toMvPoly, SatisfiedBy, h.1, h.2.1, h.2.2, sub_eq_zero]
  | mul a b d =>
    simp [toMvPoly, SatisfiedBy, h.1, h.2.1, h.2.2, sub_eq_zero]

/-- Explicit coordinate-bound exponent for a quadratic system `S`. -/
def quadSysBoundExp (S : QuadSys) : ℕ :=
  MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent S.vars 5 (4 * S.cs.length + 4)

/-- Repeated-squaring depth `L(S) ≥ 2` computed in polynomial time so that
`ε = 2^(-3 · 2^(L(S) - 1))` rescales any bounded solution `|z_i| ≤ 2^(quadSysBoundExp S)` into
`[-1/16, 1/16]`. -/
def quadSysSquaringDepth (S : QuadSys) : ℕ :=
  (quadSysBoundExp S).size + 2

theorem two_le_quadSysSquaringDepth (S : QuadSys) : 2 ≤ quadSysSquaringDepth S :=
  Nat.le_add_left 2 _

theorem quadSysBoundExp_add_four_le (S : QuadSys) :
    quadSysBoundExp S + 4 ≤ 3 * 2 ^ (quadSysSquaringDepth S - 1) := by
  set E := quadSysBoundExp S
  have hlt : E < 2 ^ E.size := Nat.lt_size_self E
  have h1 : 1 ≤ 2 ^ E.size := Nat.one_le_pow _ _ (by decide)
  have hsub : quadSysSquaringDepth S - 1 = E.size + 1 := by
    simp [quadSysSquaringDepth, E]
  rw [hsub, pow_succ]
  omega

theorem isPolyTime_quadSysSquaringDepth :
    ComputableInPolyTime quadSysSquaringDepth encQuadSys encUnary := by
  have hn : ComputableInPolyTime QuadSys.vars encQuadSys encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun S : QuadSys ↦ S.cs.length) encQuadSys encUnary := by
    have hcs : ComputableInPolyTime QuadSys.cs encQuadSys (encList encQuadC) := by fun_prop
    fun_prop
  have hb : ComputableInPolyTime (fun S : QuadSys ↦ 4 * S.cs.length + 4) encQuadSys encNat :=
    binary_add' (binary_mul' (const 4) (unary_to_binary.comp hm)) (const 4)
  have hE : ComputableInPolyTime quadSysBoundExp encQuadSys encNat :=
    Cslib.Complexity.RealAlgebraic.parametricCoordinateCoeffNormExponent_polyTime hn (const 5) hb
  have hsz : ComputableInPolyTime (fun S : QuadSys ↦ (quadSysBoundExp S).size)
      encQuadSys encUnary := binary_size.comp hE
  unfold quadSysSquaringDepth
  fun_prop

/-- Every satisfiable well-formed `QuadSys` admits a real solution with
`|σ i| ≤ 2 ^ (quadSysBoundExp S)` for all `i < S.vars`. -/
theorem QuadSys.bounded_satisfiable_of_satisfiable {S : QuadSys} (hwf : S.WellFormed)
    (hsat : S.Satisfiable) :
    ∃ σ : ℕ → ℝ, (∀ i < S.vars, |σ i| ≤ (2 : ℝ) ^ quadSysBoundExp S) ∧
      ∀ c ∈ S.cs, c.SatisfiedBy σ := by
  obtain ⟨σ₀, hσ₀⟩ := hsat
  set n := S.vars
  set M := S.cs.length
  let p : Fin M → MvPolynomial (Fin n) ℤ := fun k ↦
    S.cs[k.1].toMvPoly (hwf _ (List.getElem_mem k.2))
  let F : MvPolynomial (Fin n) ℤ := ∑ k : Fin M, p k ^ 2
  have hF : F.totalDegree ≤ 5 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ ?_
    refine (MvPolynomial.totalDegree_pow (p k) 2).trans ?_
    have hk : (p k).totalDegree ≤ 2 :=
      S.cs[k.1].totalDegree_toMvPoly_le (hwf _ (List.getElem_mem k.2))
    omega
  have hb : F.coeffNorm1 ≤ 2 ^ (4 * M + 4) := by
    have hsum : F.coeffNorm1 ≤ 9 * M := by
      calc F.coeffNorm1
          ≤ ∑ k : Fin M, (p k ^ 2).coeffNorm1 := MvPolynomial.coeffNorm1_sum_le _ _
        _ ≤ ∑ _k : Fin M, 3 ^ 2 := Finset.sum_le_sum fun k _ ↦
            (MvPolynomial.coeffNorm1_pow_le _ 2).trans
              (Nat.pow_le_pow_left
                (S.cs[k.1].coeffNorm1_toMvPoly_le (hwf _ (List.getElem_mem k.2))) 2)
        _ = 9 * M := by simp [Nat.mul_comm]
    have hpow : 9 * M ≤ 2 ^ (4 * M + 4) := by
      induction M with
      | zero => decide
      | succ m ih =>
        have h1 : 1 ≤ 2 ^ (4 * m + 4) := Nat.one_le_pow _ _ (by decide)
        have heq : 2 ^ (4 * (m + 1) + 4) = 16 * 2 ^ (4 * m + 4) := by
          rw [show 4 * (m + 1) + 4 = (4 * m + 4) + 4 by omega, pow_add]; ring
        rw [heq]; omega
    exact hsum.trans hpow
  have hevalF (x : Fin n → ℝ) :
      MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) =
        ∑ k : Fin M, (MvPolynomial.eval x ((p k).map (Int.castRingHom ℝ))) ^ 2 := by
    simp [F, map_sum, map_pow]
  have hFn (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x (F.map (Int.castRingHom ℝ)) := by
    rw [hevalF]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let x₀ : Fin n → ℝ := fun i ↦ σ₀ i.1
  have hx₀ : MvPolynomial.eval x₀ (F.map (Int.castRingHom ℝ)) = 0 := by
    rw [hevalF, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    intro k _
    rw [sq_eq_zero_iff, QuadC.eval_toMvPoly_eq_zero_iff]
    exact (hσ₀ _ (List.getElem_mem k.2)).congr_lt (hwf _ (List.getElem_mem k.2))
      fun i hi ↦ by rw [dite_eq_left hi]
  obtain ⟨⟨z, hz0⟩, -, hgrid⟩ :=
    MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen
      (n := n) (ell := 5) (by decide) (by decide) F hF hFn
      Set.univ isClopen_univ ⟨⟨x₀, hx₀⟩, Set.mem_univ _⟩
  refine ⟨fun i ↦ if hi : i < n then z ⟨i, hi⟩ else 0, fun i hi ↦ ?_, fun c hc ↦ ?_⟩
  · dsimp only
    rw [dite_eq_left hi]
    have hroot := (MvPolynomial.CriticalSystem.mem_coordinateRootGrid.mp hgrid) ⟨i, hi⟩
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hroot
    have hne := MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_ne_zero
      (by decide : 1 ≤ 5) F hF ⟨i, hi⟩
    have hQb := (MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_bounds
      (b := 4 * M + 4) (by decide : 2 ≤ 5) F hF hb ⟨i, hi⟩).2
    exact (abs_le_coeffNorm1_of_eval₂_eq_zero hne hroot).trans (by exact_mod_cast hQb)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    rw [hevalF, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hz0
    have hpk := sq_eq_zero_iff.mp (hz0 ⟨k, hk⟩ (Finset.mem_univ _))
    exact (QuadC.eval_toMvPoly_eq_zero_iff _ _ z).mp hpk

/-! ### Polynomial-Time Compilation of `ETR` Words to `QuadSys` -/

theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (L : List α) (b : ℕ)
    (hb : ∀ x ∈ L, (enc x).length ≤ b) :
    (encList enc L).length ≤ L.length * (2 * b + 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hb a List.mem_cons_self
    have hL := ih fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

theorem length_encList_reverse {α : Type} (enc : α ↪ List Bool) (L : List α) :
    (encList enc L.reverse).length = (encList enc L).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.reverse_cons, encList_append, encList_cons, encList_nil, List.append_nil,
      List.length_append, ih, Nat.add_comm]

theorem length_encList_of_prefix {α : Type} (enc : α ↪ List Bool) {p L : List α}
    (hp : p <+: L) : (encList enc p).length ≤ (encList enc L).length := by
  obtain ⟨q, rfl⟩ := hp
  simp only [encList_append, List.length_append]
  exact Nat.le_add_right _ _

/-- Accumulator `(wire, nextVar, cs)` used when compiling a binary integer constant. -/
abbrev QuadIntAcc := ℕ × (ℕ × List QuadC)

/-- Bit-list encoding of `QuadIntAcc`. -/
abbrev encQuadIntAcc : QuadIntAcc ↪ List Bool :=
  encPair encUnary (encPair encUnary (encList encQuadC))

/-- One MSB-to-LSB doubling-and-add step when compiling a natural-number magnitude. -/
private def constBitStep (z1 : ℕ) (st : QuadIntAcc) (b : Bool) : QuadIntAcc :=
  let w := st.1
  let nv := st.2.1
  let cs := st.2.2
  if b then (nv + 1, nv + 2, .add nv z1 (nv + 1) :: .add w w nv :: cs)
  else (nv, nv + 1, .add w w nv :: cs)

/-- Compile a signed binary integer `z : ℤ` using zero wire `z0` and one wire `z1`. -/
private def compileInt (z0 z1 : ℕ) (nv : ℕ) (cs : List QuadC) (z : ℤ) : QuadIntAcc :=
  let bits := (encIntBin z).tail.reverse
  let mag := bits.foldl (constBitStep z1) (z0, (nv, cs))
  if (encIntBin z).headD false then
    (mag.2.1, (mag.2.1 + 1, .add mag.1 mag.2.1 z0 :: mag.2.2))
  else mag

private lemma isPolyTime_constBitStep :
    ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦ constBitStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encQuadIntAcc) encBool) encQuadIntAcc := by
  have hz1 : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦ p.1.1)
      (encPair (encPair encUnary encQuadIntAcc) encBool) encUnary := (fst _ _).fst'
  have hst : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦ p.1.2)
      (encPair (encPair encUnary encQuadIntAcc) encBool) encQuadIntAcc := (fst _ _).snd'
  have hw := hst.fst'
  have hnv := hst.snd'.fst'
  have hcs := hst.snd'.snd'
  have hb : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦ p.2)
      (encPair (encPair encUnary encQuadIntAcc) encBool) encBool := snd _ _
  have hc0 : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦
      QuadC.add p.1.2.1 p.1.2.1 p.1.2.2.1) _ encQuadC :=
    isPolyTime_QuadC_add hw hw hnv
  have hcs0 := (cons encQuadC).comp (hc0.prod hcs)
  have hc1 : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦
      QuadC.add p.1.2.2.1 p.1.1 (p.1.2.2.1 + 1)) _ encQuadC :=
    isPolyTime_QuadC_add hnv hz1 (by fun_prop)
  have hcs1 := (cons encQuadC).comp (hc1.prod hcs0)
  have hbrT : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦
      (p.1.2.2.1 + 1, (p.1.2.2.1 + 2,
        QuadC.add p.1.2.2.1 p.1.1 (p.1.2.2.1 + 1) ::
          QuadC.add p.1.2.1 p.1.2.1 p.1.2.2.1 :: p.1.2.2.2))) _ encQuadIntAcc :=
    (by fun_prop : ComputableInPolyTime _ _ encUnary).prod
      ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod hcs1)
  have hbrF : ComputableInPolyTime (fun p : (ℕ × QuadIntAcc) × Bool ↦
      (p.1.2.2.1, (p.1.2.2.1 + 1, QuadC.add p.1.2.1 p.1.2.1 p.1.2.2.1 :: p.1.2.2.2)))
      _ encQuadIntAcc :=
    hnv.prod ((by fun_prop : ComputableInPolyTime _ _ encUnary).prod hcs0)
  exact ite hb hbrT hbrF

private lemma constBitFold_bounds (z0 z1 nv : ℕ) (cs : List QuadC) :
    ∀ bits : List Bool,
      let st := bits.foldl (constBitStep z1) (z0, (nv, cs))
      ∃ newCs : List QuadC,
        st.2.2 = newCs ++ cs ∧
        nv ≤ st.2.1 ∧
        st.2.1 ≤ nv + 2 * bits.length ∧
        newCs.length ≤ 2 * bits.length ∧
        st.1 < max (z0 + 1) st.2.1 ∧
        ∀ c ∈ newCs, c.WellFormed (max (max (z0 + 1) (z1 + 1)) st.2.1) := by
  intro bits
  induction bits using List.reverseRecOn with
  | nil =>
    exact ⟨[], rfl, le_rfl, by simp, by simp, lt_max_of_lt_left (Nat.lt_succ_self z0), by simp⟩
  | append_singleton bits b ih =>
    rcases ih with ⟨newCs, hcs, hnv0, hnv, hlen, hw, hwf⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    set st := bits.foldl (constBitStep z1) (z0, (nv, cs))
    cases b with
    | false =>
      refine ⟨.add st.1 st.1 st.2.1 :: newCs, by simp [constBitStep, hcs],
        by dsimp [constBitStep]; omega,
        by dsimp [constBitStep]; omega, by simp; omega,
        by dsimp [constBitStep]; omega, ?_⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · dsimp [constBitStep, QuadC.WellFormed]; omega
      · exact (hwf c hc).mono (by dsimp [constBitStep]; omega)
    | true =>
      refine ⟨.add st.2.1 z1 (st.2.1 + 1) :: .add st.1 st.1 st.2.1 :: newCs,
        by simp [constBitStep, hcs], by dsimp [constBitStep]; omega,
        by dsimp [constBitStep]; omega, by simp; omega,
        by dsimp [constBitStep]; omega, ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · dsimp [constBitStep, QuadC.WellFormed]; omega
      · dsimp [constBitStep, QuadC.WellFormed]; omega
      · exact (hwf c hc).mono (by dsimp [constBitStep]; omega)

private lemma compileInt_bounds (z0 z1 nv : ℕ) (cs : List QuadC) (z : ℤ) :
    let st := compileInt z0 z1 nv cs z
    ∃ newCs : List QuadC,
      st.2.2 = newCs ++ cs ∧
      nv ≤ st.2.1 ∧
      st.2.1 ≤ nv + 2 * (encIntBin z).length ∧
      newCs.length ≤ 2 * (encIntBin z).length ∧
      st.1 < max (z0 + 1) st.2.1 ∧
      ∀ c ∈ newCs, c.WellFormed (max (max (z0 + 1) (z1 + 1)) st.2.1) := by
  have hblen : (encIntBin z).tail.reverse.length + 1 = (encIntBin z).length := by
    rw [List.length_reverse]
    cases h : encIntBin z with
    | nil => simp [encIntBin_apply] at h
    | cons _ tl => simp
  rcases constBitFold_bounds z0 z1 nv cs (encIntBin z).tail.reverse with
    ⟨newCs, hcs, hnv0, hnv, hlen, hw, hwf⟩
  dsimp only [compileInt]
  set mag := (encIntBin z).tail.reverse.foldl (constBitStep z1) (z0, (nv, cs))
  cases hsign : (encIntBin z).headD false with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨newCs, hcs, hnv0, by omega, by omega, hw, hwf⟩
  | true =>
    simp only [↓reduceIte]
    refine ⟨.add mag.1 mag.2.1 z0 :: newCs, by simp [hcs], by omega, by omega,
      by rw [List.length_cons]; omega, by omega, ?_⟩
    intro c hc
    rw [List.mem_cons] at hc
    rcases hc with rfl | hc
    · dsimp [QuadC.WellFormed]; omega
    · exact (hwf c hc).mono (by omega)

private lemma length_encQuadIntAcc_le {st : QuadIntAcc} {cs : List QuadC} {newCs : List QuadC}
    {M K : ℕ} (hcs : st.2.2 = newCs ++ cs) (hw : st.1 < M) (hnv : st.2.1 ≤ M)
    (hlen : newCs.length ≤ K) (hwf : ∀ c ∈ newCs, c.WellFormed M) :
    (encQuadIntAcc st).length ≤ 6 * M + K * (12 * M + 33) + (encList encQuadC cs).length + 4 := by
  have h1 := length_encList_le_mul encQuadC newCs (6 * M + 16) fun c hc ↦
    length_encQuadC_le (hwf c hc)
  have h2 := Nat.mul_le_mul_right (2 * (6 * M + 16) + 1) hlen
  have hnew : (encList encQuadC newCs).length ≤ K * (12 * M + 33) := by
    have : 2 * (6 * M + 16) + 1 = 12 * M + 33 := by omega
    exact h1.trans (this ▸ h2)
  rw [length_encPair, length_encPair, hcs, encList_append, List.length_append]
  simp only [encUnary_apply, List.length_replicate]
  omega

private lemma isPolyTime_compileInt :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦
        compileInt p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQuadC)))
        encIntBin)
      encQuadIntAcc := by
  let encP := encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQuadC)))
    encIntBin
  have hz0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ p.1.1.1)
      encP encUnary := (fst _ _).fst'.fst'
  have hz1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ p.1.1.2)
      encP encUnary := (fst _ _).fst'.snd'
  have hnv : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ p.1.2.1)
      encP encUnary := (fst _ _).snd'.fst'
  have hcs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ p.1.2.2)
      encP (encList encQuadC) := (fst _ _).snd'.snd'
  have hraw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ encIntBin p.2)
      encP encBits := (snd _ _).of_enc_eq fun _ ↦ rfl
  have hbits : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ (encIntBin p.2).tail.reverse)
      encP (encList encBool) :=
    (listReverse encBool).comp ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp
      (bitsTail.comp hraw))
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ (p.1.1.1, (p.1.2.1, p.1.2.2)))
      encP encQuadIntAcc := hz0.prod (hnv.prod hcs)
  have hB : PolyBounded (fun p ↦ (encP p).length)
      (fun p ↦ 161 * ((encP p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 161 2 fun _ ↦ le_rfl
  have hmag : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦
        (encIntBin p.2).tail.reverse.foldl (constBitStep p.1.1.2) (p.1.1.1, (p.1.2.1, p.1.2.2)))
      encP encQuadIntAcc := by
    refine foldlWith (encA := encBool) hz1 hbits hinit isPolyTime_constBitStep hB ?_
    intro p i hi
    set L := (encP p).length
    have hparts : p.1.1.1 + p.1.1.2 + p.1.2.1 + (encList encQuadC p.1.2.2).length +
        (encIntBin p.2).length ≤ L := by
      change _ ≤ (encPair (encPair (encPair encUnary encUnary)
        (encPair encUnary (encList encQuadC))) encIntBin p).length
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
    have htake : ((encIntBin p.2).tail.reverse.take i).length ≤ (encIntBin p.2).length := by
      rw [List.length_take, List.length_reverse, List.length_tail]; omega
    rcases constBitFold_bounds p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      ((encIntBin p.2).tail.reverse.take i) with ⟨newCs, hcs', _, hnv', hlen', hw', hwf'⟩
    have hM : max (max (p.1.1.1 + 1) (p.1.1.2 + 1))
        (((encIntBin p.2).tail.reverse.take i).foldl (constBitStep p.1.1.2)
          (p.1.1.1, (p.1.2.1, p.1.2.2))).2.1 ≤ 2 * L + 1 := by omega
    have hlen_acc := length_encQuadIntAcc_le (M := 2 * L + 1) (K := 2 * L) hcs'
      (by omega) (by omega) (by omega) (fun c hc ↦ (hwf' c hc).mono hM)
    refine hlen_acc.trans ?_
    have : (encList encQuadC p.1.2.2).length ≤ L := by omega
    nlinarith
  have hsign : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦ (encIntBin p.2).headD false)
      encP encBool := (headD (encA := encBool) false).comp hraw
  have hcneg := isPolyTime_QuadC_add hmag.fst' hmag.snd'.fst' hz0
  have hneg : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × ℤ ↦
        let m := (encIntBin p.2).tail.reverse.foldl (constBitStep p.1.1.2)
          (p.1.1.1, (p.1.2.1, p.1.2.2))
        (m.2.1, (m.2.1 + 1, QuadC.add m.1 m.2.1 p.1.1.1 :: m.2.2)))
      encP encQuadIntAcc :=
    have hms : ComputableInPolyTime _ _ encUnary := by have := hmag.snd'.fst'; fun_prop
    hmag.snd'.fst'.prod (hms.prod
      ((cons encQuadC).comp (hcneg.prod hmag.snd'.snd')))
  exact ite hsign hneg hmag

private lemma foldl_bits_reverse :
    ∀ m : ℕ, m.bits.reverse.foldl (fun acc (b : Bool) ↦ 2 * acc + b.toNat) 0 = m := by
  intro m
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    by_cases h0 : b = false ∧ k = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hbnz : b = false → k ≠ 0 := by rintro rfl hk; exact h0 ⟨rfl, hk⟩
      rw [Nat.bits_append_bit k b (fun hk ↦ by cases b with
          | false => exact (hbnz rfl hk).elim | true => rfl),
        List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      cases b <;> simp [Nat.bit]

private lemma constBitFold_spec {z0 z1 nv : ℕ} {cs : List QuadC}
    (hz0 : z0 < nv) (hz1 : z1 < nv) (hcs_wf : ∀ c ∈ cs, c.WellFormed nv) (bits : List Bool) :
    let st := bits.foldl (constBitStep z1) (z0, (nv, cs))
    let val : ℕ := bits.foldl (fun acc (b : Bool) ↦ 2 * acc + b.toNat) 0
    nv ≤ st.2.1 ∧ st.1 < st.2.1 ∧ (∀ c ∈ st.2.2, c.WellFormed st.2.1) ∧
    (∀ σ : ℕ → ℝ, σ z0 = 0 → σ z1 = 1 → (∀ c ∈ st.2.2, c.SatisfiedBy σ) →
      (∀ c ∈ cs, c.SatisfiedBy σ) ∧ σ st.1 = (val : ℝ)) ∧
    (∀ σ₀ : ℕ → ℝ, σ₀ z0 = 0 → σ₀ z1 = 1 → (∀ c ∈ cs, c.SatisfiedBy σ₀) →
      ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₀ i) ∧ (∀ c ∈ st.2.2, c.SatisfiedBy σ) ∧
        σ st.1 = (val : ℝ)) := by
  induction bits using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl, hz0, hcs_wf, fun σ h0 _ hs ↦ ⟨hs, by simpa using h0⟩,
      fun σ₀ h0 _ hs ↦ ⟨σ₀, fun _ _ ↦ rfl, hs, by simpa using h0⟩⟩
  | append_singleton bits b ih =>
    rcases ih with ⟨hnv, hw, hwf, hsound, hcomp⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := bits.foldl (constBitStep z1) (z0, (nv, cs))
    set val := bits.foldl (fun acc (x : Bool) ↦ 2 * acc + x.toNat) 0
    cases b with
    | false =>
      simp only [constBitStep, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨by omega, by omega, by omega⟩
        · exact (hwf c hc).mono (by omega)
      · intro σ h0 h1 hs
        have htail : ∀ c ∈ st.2.2, c.SatisfiedBy σ := fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)
        rcases hsound σ h0 h1 htail with ⟨hcs_s, hval⟩
        have hadd : σ st.1 + σ st.1 = σ st.2.1 := hs _ List.mem_cons_self
        refine ⟨hcs_s, by push_cast; linarith⟩
      · intro σ₀ h0 h1 hs₀
        obtain ⟨σ₁, hagree, hs₁, hval⟩ := hcomp σ₀ h0 h1 hs₀
        let σ : ℕ → ℝ := fun i ↦ if i = st.2.1 then 2 * (val : ℝ) else σ₁ i
        have hlt (i : ℕ) (hi : i < st.2.1) : σ i = σ₁ i := ite_eq_right (by omega)
        refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans (hagree i hi), ?_,
          by simp [σ, Nat.cast_mul]⟩
        intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · change σ st.1 + σ st.1 = σ st.2.1
          simp only [hlt st.1 hw, hval, σ, ↓reduceIte]; ring
        · exact (hs₁ c hc).congr_lt (hwf c hc) fun i hi ↦ (hlt i hi).symm
    | true =>
      simp only [constBitStep, ↓reduceIte, Bool.toNat_true]
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | rfl | hc
        · exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega⟩
        · exact (hwf c hc).mono (by omega)
      · intro σ h0 h1 hs
        have htail : ∀ c ∈ st.2.2, c.SatisfiedBy σ :=
          fun c hc ↦ hs c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        rcases hsound σ h0 h1 htail with ⟨hcs_s, hval⟩
        have hadd1 : σ st.2.1 + σ z1 = σ (st.2.1 + 1) := hs _ List.mem_cons_self
        have hadd0 : σ st.1 + σ st.1 = σ st.2.1 :=
          hs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨hcs_s, by push_cast; linarith⟩
      · intro σ₀ h0 h1 hs₀
        obtain ⟨σ₁, hagree, hs₁, hval⟩ := hcomp σ₀ h0 h1 hs₀
        let σ : ℕ → ℝ := fun i ↦
          if i = st.2.1 then 2 * (val : ℝ)
          else if i = st.2.1 + 1 then 2 * (val : ℝ) + 1
          else σ₁ i
        have hlt (i : ℕ) (hi : i < st.2.1) : σ i = σ₁ i := by
          simp only [σ, ite_eq_right (show i ≠ st.2.1 by omega),
            ite_eq_right (show i ≠ st.2.1 + 1 by omega)]
        have hσz1 : σ z1 = 1 := (hlt z1 (by omega)).trans ((hagree z1 hz1).trans h1)
        refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans (hagree i hi), ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · change σ st.2.1 + σ z1 = σ (st.2.1 + 1)
            rw [hσz1]; simp [σ]
          · change σ st.1 + σ st.1 = σ st.2.1
            rw [hlt st.1 hw, hval]; simp only [σ, ↓reduceIte]; ring
          · exact (hs₁ c hc).congr_lt (hwf c hc) fun i hi ↦ (hlt i hi).symm
        · simp only [σ, ite_eq_right (show st.2.1 + 1 ≠ st.2.1 by omega), ↓reduceIte]
          push_cast; ring

private lemma compileInt_spec {z0 z1 nv : ℕ} {cs : List QuadC}
    (hz0 : z0 < nv) (hz1 : z1 < nv) (hcs_wf : ∀ c ∈ cs, c.WellFormed nv) (z : ℤ) :
    let st := compileInt z0 z1 nv cs z
    nv ≤ st.2.1 ∧ st.1 < st.2.1 ∧ (∀ c ∈ st.2.2, c.WellFormed st.2.1) ∧
    (∀ σ : ℕ → ℝ, σ z0 = 0 → σ z1 = 1 → (∀ c ∈ st.2.2, c.SatisfiedBy σ) →
      (∀ c ∈ cs, c.SatisfiedBy σ) ∧ σ st.1 = (z : ℝ)) ∧
    (∀ σ₀ : ℕ → ℝ, σ₀ z0 = 0 → σ₀ z1 = 1 → (∀ c ∈ cs, c.SatisfiedBy σ₀) →
      ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₀ i) ∧ (∀ c ∈ st.2.2, c.SatisfiedBy σ) ∧
        σ st.1 = (z : ℝ)) := by
  have htail : (encIntBin z).tail = z.natAbs.bits := by simp [encIntBin_apply]
  have hhead : (encIntBin z).headD false = decide (z < 0) := by simp [encIntBin_apply]
  have hmag := constBitFold_spec hz0 hz1 hcs_wf z.natAbs.bits.reverse
  rw [foldl_bits_reverse] at hmag
  rcases hmag with ⟨hnv, hw, hwf, hsound, hcomp⟩
  dsimp only [compileInt]
  rw [htail, hhead]
  set mag := z.natAbs.bits.reverse.foldl (constBitStep z1) (z0, (nv, cs))
  by_cases hz : z < 0
  · have hcast : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      have : (z : ℤ) = -(z.natAbs : ℤ) := by omega
      exact_mod_cast this
    simp only [decide_eq_true hz, ↓reduceIte]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by omega, by omega, by omega⟩
      · exact (hwf c hc).mono (by omega)
    · intro σ h0 h1 hs
      have htl : ∀ c ∈ mag.2.2, c.SatisfiedBy σ := fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)
      rcases hsound σ h0 h1 htl with ⟨hcs_s, hval⟩
      have hneg : σ mag.1 + σ mag.2.1 = σ z0 := hs _ List.mem_cons_self
      exact ⟨hcs_s, by linarith⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₁, hagree, hs₁, hval⟩ := hcomp σ₀ h0 h1 hs₀
      let σ : ℕ → ℝ := fun i ↦ if i = mag.2.1 then (z : ℝ) else σ₁ i
      have hlt (i : ℕ) (hi : i < mag.2.1) : σ i = σ₁ i := ite_eq_right (by omega)
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans (hagree i hi), ?_, by simp [σ]⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · change σ mag.1 + σ mag.2.1 = σ z0
        rw [hlt mag.1 hw, hval, hlt z0 (by omega), hagree z0 hz0, h0]
        simp only [σ, ↓reduceIte]; linarith
      · exact (hs₁ c hc).congr_lt (hwf c hc) fun i hi ↦ (hlt i hi).symm
  · have hcast : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by
      have h1 : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
      calc ((z.natAbs : ℕ) : ℝ) = ((z.natAbs : ℤ) : ℝ) := (Int.cast_natCast z.natAbs).symm
        _ = (z : ℝ) := congrArg Int.cast h1
    simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
    rw [hcast] at hsound hcomp
    exact ⟨hnv, hw, hwf, hsound, hcomp⟩

/-! ### Compiling Term Words and Formula Token Streams -/

/-- Stack-machine accumulator `(nextVar, stack, cs)`. -/
abbrev QuadStackAcc := ℕ × (List ℕ × List QuadC)

/-- Bit-list encoding of `QuadStackAcc`. -/
abbrev encQuadStackAcc : QuadStackAcc ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encList encQuadC))

theorem length_encQuadStackAcc_le {st : QuadStackAcc} {cs newCs : List QuadC} {M S K : ℕ}
    (hcs : st.2.2 = newCs ++ cs) (hnv : st.1 ≤ M) (hstk_len : st.2.1.length ≤ S)
    (hstk : ∀ w ∈ st.2.1, w < M) (hlen : newCs.length ≤ K) (hwf : ∀ c ∈ newCs, c.WellFormed M) :
    (encQuadStackAcc st).length ≤
      2 * M + 2 * S * (2 * M + 1) + K * (12 * M + 33) + (encList encQuadC cs).length + 4 := by
  have hs : (encList encUnary st.2.1).length ≤ S * (2 * M + 1) :=
    (length_encList_le_mul encUnary st.2.1 M fun w hw ↦ by
      simpa only [encUnary_apply, List.length_replicate] using (hstk w hw).le).trans
      (Nat.mul_le_mul_right _ hstk_len)
  have h1 := length_encList_le_mul encQuadC newCs (6 * M + 16) fun c hc ↦
    length_encQuadC_le (hwf c hc)
  have h2 := Nat.mul_le_mul_right (2 * (6 * M + 16) + 1) hlen
  have hnew : (encList encQuadC newCs).length ≤ K * (12 * M + 33) := by
    have : 2 * (6 * M + 16) + 1 = 12 * M + 33 := by omega
    exact h1.trans (this ▸ h2)
  rw [length_encPair, length_encPair, hcs, encList_append, List.length_append]
  simp only [encUnary_apply, List.length_replicate]
  have hmul : 2 * (S * (2 * M + 1)) = 2 * S * (2 * M + 1) := by ring
  omega

/-- Process one prefix `TermToken` (reading the token stream right-to-left). -/
private def termStep (z0 z1 : ℕ) (st : QuadStackAcc) (tok : TermToken) : QuadStackAcc :=
  let nv := st.1
  let stk := st.2.1
  let cs := st.2.2
  tok.elim
    (fun z ↦
      let r := compileInt z0 z1 nv cs z
      (r.2.1, (r.1 :: stk, r.2.2)))
    (Sum.elim
      (fun i ↦ (nv, (min i z0 :: stk, cs)))
      (Sum.elim
        (fun _ ↦
          let a := stk.headD z0
          let b := stk.tail.headD z0
          (nv + 1, (nv :: stk.tail.tail, .add a b nv :: cs)))
        (fun _ ↦
          let a := stk.headD z0
          let b := stk.tail.headD z0
          (nv + 1, (nv :: stk.tail.tail, .mul a b nv :: cs)))))

/-- Compile a raw term word `tw` into `(resultWire, nextVar', cs')`. -/
def compileTermWord (z0 z1 nv : ℕ) (cs : List QuadC) (tw : List Bool) : QuadIntAcc :=
  let toks := ((termTokensDecoder.decode tw).getD []).reverse
  let st := toks.foldl (termStep z0 z1) (nv, ([], cs))
  (st.2.1.headD z0, (st.1, st.2.2))

private lemma sumElim4 {ι α β γ δ ρ : Type}
    {encI : ι ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {encD : δ ↪ List Bool} {encR : ρ ↪ List Bool}
    {fa : ι × α → ρ} {fb : ι × β → ρ} {fc : ι × γ → ρ} {fd : ι × δ → ρ}
    (ha : ComputableInPolyTime fa (encPair encI encA) encR)
    (hb : ComputableInPolyTime fb (encPair encI encB) encR)
    (hc : ComputableInPolyTime fc (encPair encI encC) encR)
    (hd : ComputableInPolyTime fd (encPair encI encD) encR) :
    ComputableInPolyTime
      (fun p : ι × (α ⊕ (β ⊕ (γ ⊕ δ))) ↦ p.2.elim (fun a ↦ fa (p.1, a))
        (Sum.elim (fun b ↦ fb (p.1, b))
          (Sum.elim (fun c ↦ fc (p.1, c)) (fun d ↦ fd (p.1, d)))))
      (encPair encI (encSum encA (encSum encB (encSum encC encD)))) encR :=
  sumElimWithInput (snd _ _)
    (ha.comp ((fst _ _).fst'.prod (snd _ _)))
    (sumElimWithInput (snd _ _)
      (hb.comp ((fst _ _).fst'.fst'.prod (snd _ _)))
      (sumElimWithInput (snd _ _)
        (hc.comp ((fst _ _).fst'.fst'.fst'.prod (snd _ _)))
        (hd.comp ((fst _ _).fst'.fst'.fst'.prod (snd _ _)))))

private lemma isPolyTime_termStep_const :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × ℤ ↦
        let r := compileInt q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2.2 q.2
        (r.2.1, (r.1 :: q.1.2.2.1, r.2.2)))
      (encPair (encPair (encPair encUnary encUnary) encQuadStackAcc) encIntBin)
      encQuadStackAcc := by
  have hq0 := fst (encPair (encPair encUnary encUnary) encQuadStackAcc) encIntBin
  have hr := isPolyTime_compileInt.comp
    ((hq0.fst'.prod (hq0.snd'.fst'.prod hq0.snd'.snd'.snd')).prod (snd _ _))
  exact hr.snd'.fst'.prod
    (((cons encUnary).comp (hr.fst'.prod hq0.snd'.snd'.fst')).prod hr.snd'.snd')

private lemma isPolyTime_termStep_var :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × ℕ ↦
        (q.1.2.1, (min q.2 q.1.1.1 :: q.1.2.2.1, q.1.2.2.2)))
      (encPair (encPair (encPair encUnary encUnary) encQuadStackAcc) encUnary)
      encQuadStackAcc := by
  have hq0 := fst (encPair (encPair encUnary encUnary) encQuadStackAcc) encUnary
  have hi := snd (encPair (encPair encUnary encUnary) encQuadStackAcc) encUnary
  have hz0 := hq0.fst'.fst'
  have hmin : ComputableInPolyTime (fun q : ((ℕ × ℕ) × QuadStackAcc) × ℕ ↦ min q.2 q.1.1.1)
      _ encUnary := (ite (unary_le' hi hz0) hi hz0).of_enc_eq fun _ ↦ by simp [min_def]
  exact hq0.snd'.fst'.prod
    (((cons encUnary).comp (hmin.prod hq0.snd'.snd'.fst')).prod hq0.snd'.snd'.snd')

private lemma isPolyTime_termStep_bin (op : ℕ → ℕ → ℕ → QuadC)
    (hop : ∀ {α : Type} {enc : α ↪ List Bool} {a b c : α → ℕ},
      ComputableInPolyTime a enc encUnary → ComputableInPolyTime b enc encUnary →
      ComputableInPolyTime c enc encUnary →
      ComputableInPolyTime (fun x ↦ op (a x) (b x) (c x)) enc encQuadC) :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × QuadStackAcc) × Unit ↦
        let stk := q.1.2.2.1
        let nv := q.1.2.1
        (nv + 1, (nv :: stk.tail.tail,
          op (stk.headD q.1.1.1) (stk.tail.headD q.1.1.1) nv :: q.1.2.2.2)))
      (encPair (encPair (encPair encUnary encUnary) encQuadStackAcc) encUnit)
      encQuadStackAcc := by
  have hq0 := fst (encPair (encPair encUnary encUnary) encQuadStackAcc) encUnit
  have hz0 := hq0.fst'.fst'
  have hnv := hq0.snd'.fst'
  have hstk := hq0.snd'.snd'.fst'
  have htl := (listTail encUnary).comp hstk
  have hnv1 := unary_add.comp (hnv.prod (const 1))
  exact hnv1.prod (((cons encUnary).comp (hnv.prod ((listTail encUnary).comp htl))).prod
    ((cons encQuadC).comp ((hop (listHeadDWithInput hstk hz0)
      (listHeadDWithInput htl hz0) hnv).prod hq0.snd'.snd'.snd')))

private lemma isPolyTime_termStep :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × QuadStackAcc) × TermToken ↦ termStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encQuadStackAcc) encTermToken)
      encQuadStackAcc :=
  (sumElim4 (encI := encPair (encPair encUnary encUnary) encQuadStackAcc)
    (encA := encIntBin) (encB := encUnary) (encC := encUnit) (encD := encUnit)
    (encR := encQuadStackAcc)
    isPolyTime_termStep_const isPolyTime_termStep_var
    (isPolyTime_termStep_bin QuadC.add isPolyTime_QuadC_add)
    (isPolyTime_termStep_bin QuadC.mul isPolyTime_QuadC_mul)).of_enc_eq fun p ↦ by
      rcases p.2 with _ | _ | _ | _ <;> rfl

private lemma termFold_bounds (z0 z1 nv : ℕ) (cs : List QuadC) :
    ∀ toks : List TermToken,
      let st := toks.foldl (termStep z0 z1) (nv, ([], cs))
      let W := (encList encTermToken toks).length
      ∃ newCs : List QuadC,
        st.2.2 = newCs ++ cs ∧
        nv ≤ st.1 ∧
        st.1 ≤ nv + 2 * W ∧
        st.2.1.length ≤ toks.length ∧
        newCs.length ≤ 2 * W ∧
        (∀ w ∈ st.2.1, w < max (z0 + 1) st.1) ∧
        ∀ c ∈ newCs, c.WellFormed (max (max (z0 + 1) (z1 + 1)) st.1) := by
  intro toks
  induction toks using List.reverseRecOn with
  | nil =>
    exact ⟨[], rfl, le_rfl, by simp, by simp, by simp, by simp, by simp⟩
  | append_singleton toks tok ih =>
    rcases ih with ⟨newCs, hcs, hnv0, hnv, hslen, hclen, hstk, hwf⟩
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    set st := toks.foldl (termStep z0 z1) (nv, ([], cs))
    set W₀ := (encList encTermToken toks).length
    have hW : (encList encTermToken (toks ++ [tok])).length =
        W₀ + (2 * (encTermToken tok).length + 1) := by
      simp [W₀, encList_append, encList_cons, length_frame]
    have hhd (L : List ℕ) (hL : ∀ w ∈ L, w < max (z0 + 1) st.1) :
        L.headD z0 < max (z0 + 1) st.1 := by
      cases L with
      | nil => exact lt_max_of_lt_left (Nat.lt_succ_self z0)
      | cons a tl => exact hL a List.mem_cons_self
    have htl_mem (L : List ℕ) (hL : ∀ w ∈ L, w < max (z0 + 1) st.1) :
        ∀ w ∈ L.tail, w < max (z0 + 1) st.1 := by
      cases L with
      | nil => simp
      | cons a tl => intro w hw; exact hL w (List.mem_cons_of_mem _ hw)
    rw [hW]
    rcases tok with z | i | _ | _
    · have hzlen : (encIntBin z).length ≤ (encTermToken (.inl z)).length := by
        simp [encTermToken]
      rcases compileInt_bounds z0 z1 st.1 st.2.2 z with
        ⟨cInt, hcInt, hnv1, hnv2, hcl1, hw1, hwf1⟩
      dsimp only [termStep, Sum.elim_inl]
      refine ⟨cInt ++ newCs, by rw [hcInt, hcs, List.append_assoc], by omega,
        by omega, by simp; omega,
        by rw [List.length_append]; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hw1
        · exact (hstk w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hwf1 c hc
        · exact (hwf c hc).mono (by omega)
    · dsimp only [termStep, Sum.elim_inr, Sum.elim_inl]
      refine ⟨newCs, hcs, hnv0, by omega, by simp; omega, by omega, ?_, hwf⟩
      intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact lt_max_of_lt_left (by omega)
      · exact hstk w hw
    · have ha := hhd st.2.1 hstk
      have hb := hhd st.2.1.tail (htl_mem st.2.1 hstk)
      dsimp only [termStep, Sum.elim_inr, Sum.elim_inl]
      refine ⟨.add (st.2.1.headD z0) (st.2.1.tail.headD z0) st.1 :: newCs,
        by simp [hcs], by omega, by omega,
        by simp only [List.length_cons, List.length_tail]; omega,
        by simp; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (htl_mem _ (htl_mem _ hstk) w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · dsimp [QuadC.WellFormed]; omega
        · exact (hwf c hc).mono (by omega)
    · have ha := hhd st.2.1 hstk
      have hb := hhd st.2.1.tail (htl_mem st.2.1 hstk)
      dsimp only [termStep, Sum.elim_inr]
      refine ⟨.mul (st.2.1.headD z0) (st.2.1.tail.headD z0) st.1 :: newCs,
        by simp [hcs], by omega, by omega,
        by simp only [List.length_cons, List.length_tail]; omega,
        by simp; omega, ?_, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · exact (htl_mem _ (htl_mem _ hstk) w hw).trans_le (by omega)
      · intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · dsimp [QuadC.WellFormed]; omega
        · exact (hwf c hc).mono (by omega)

private lemma length_decoded_termTokens_le (tw : List Bool) :
    (encList encTermToken ((termTokensDecoder.decode tw).getD []).reverse).length ≤ tw.length := by
  rw [length_encList_reverse]
  cases h : termTokensDecoder.decode tw with
  | none => simp
  | some toks =>
    simp only [Option.getD_some, (termTokensDecoder.decode_eq_some_iff _ _).mp h, le_rfl]

theorem compileTermWord_bounds (z0 z1 nv : ℕ) (cs : List QuadC) (tw : List Bool) :
    let st := compileTermWord z0 z1 nv cs tw
    ∃ newCs : List QuadC,
      st.2.2 = newCs ++ cs ∧
      nv ≤ st.2.1 ∧
      st.2.1 ≤ nv + 2 * tw.length ∧
      newCs.length ≤ 2 * tw.length ∧
      st.1 < max (z0 + 1) st.2.1 ∧
      ∀ c ∈ newCs, c.WellFormed (max (max (z0 + 1) (z1 + 1)) st.2.1) := by
  have hW := length_decoded_termTokens_le tw
  rcases termFold_bounds z0 z1 nv cs ((termTokensDecoder.decode tw).getD []).reverse with
    ⟨newCs, hcs, hnv0, hnv, _, hclen, hstk, hwf⟩
  dsimp only [compileTermWord]
  refine ⟨newCs, hcs, hnv0, by omega, by omega, ?_, hwf⟩
  cases hhead : (((termTokensDecoder.decode tw).getD []).reverse.foldl
      (termStep z0 z1) (nv, ([], cs))).2.1 with
  | nil => exact lt_max_of_lt_left (Nat.lt_succ_self z0)
  | cons w tl => exact hstk w (hhead ▸ List.mem_cons_self)

theorem isPolyTime_compileTermWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦
        compileTermWord p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQuadC))) encBits)
      encQuadIntAcc := by
  let encP := encPair (encPair (encPair encUnary encUnary) (encPair encUnary (encList encQuadC)))
    encBits
  have hzz : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦ p.1.1)
      encP (encPair encUnary encUnary) := (fst _ _).fst'
  have hnv : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦ p.1.2.1)
      encP encUnary := (fst _ _).snd'.fst'
  have hcs : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦ p.1.2.2)
      encP (encList encQuadC) := (fst _ _).snd'.snd'
  have htoks : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦
        ((termTokensDecoder.decode p.2).getD []).reverse)
      encP (encList encTermToken) :=
    (listReverse encTermToken).comp
      (optionGetDWithInput (termTokensDecoder.computable.comp (snd _ _)) (const []))
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦ (p.1.2.1, ([] : List ℕ), p.1.2.2))
      encP encQuadStackAcc := hnv.prod ((const []).prod hcs)
  have hB : PolyBounded (fun p ↦ (encP p).length)
      (fun p ↦ 163 * ((encP p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 163 2 fun _ ↦ le_rfl
  have hfold : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × List QuadC)) × List Bool ↦
        ((termTokensDecoder.decode p.2).getD []).reverse.foldl
          (termStep p.1.1.1 p.1.1.2) (p.1.2.1, ([], p.1.2.2)))
      encP encQuadStackAcc := by
    refine foldlWith (step := fun zz : ℕ × ℕ ↦ termStep zz.1 zz.2)
      (encA := encTermToken) (encL := encList encTermToken)
      (encB := encQuadStackAcc) (encP := encPair encUnary encUnary)
      hzz htoks hinit isPolyTime_termStep hB ?_
    intro p i hi
    set L := (encP p).length
    have hparts : p.1.1.1 + p.1.1.2 + p.1.2.1 + (encList encQuadC p.1.2.2).length +
        p.2.length ≤ L := by
      change _ ≤ (encPair (encPair (encPair encUnary encUnary)
        (encPair encUnary (encList encQuadC))) encBits p).length
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      omega
    set pref := ((termTokensDecoder.decode p.2).getD []).reverse.take i
    have hWp : (encList encTermToken pref).length ≤ p.2.length :=
      (length_encList_of_prefix encTermToken (List.take_prefix _ _)).trans
        (length_decoded_termTokens_le p.2)
    have hplen : pref.length ≤ p.2.length :=
      (SizedListEncoding.length_le (encA := encTermToken)
        (encL := encList encTermToken) pref).trans hWp
    rcases termFold_bounds p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 pref with
      ⟨newCs, hcs', _, hnv', hslen', hclen', hstk', hwf'⟩
    have hM : max (max (p.1.1.1 + 1) (p.1.1.2 + 1))
        (pref.foldl (termStep p.1.1.1 p.1.1.2) (p.1.2.1, ([], p.1.2.2))).1 ≤ 2 * L + 1 := by omega
    have hacc := length_encQuadStackAcc_le (M := 2 * L + 1) (S := L) (K := 2 * L)
      hcs' (by omega) (by omega) (fun w hw ↦ by have := hstk' w hw; omega) (by omega)
      (fun c hc ↦ (hwf' c hc).mono hM)
    refine hacc.trans ?_
    have : (encList encQuadC p.1.2.2).length ≤ L := by omega
    nlinarith
  exact (listHeadDWithInput hfold.snd'.fst' hzz.fst').prod (hfold.fst'.prod hfold.snd'.snd')

private lemma termTokens_spec {n : ℕ} (t : Term n) {z1 nv : ℕ} {stk : List ℕ} {cs : List QuadC}
    (hz0 : n < nv) (hz1 : z1 < nv) (hcs_wf : ∀ c ∈ cs, c.WellFormed nv) :
    let toks := ((encTerm_tokens n t).map TermToken.ofFin).reverse
    let st := toks.foldl (termStep n z1) (nv, (stk, cs))
    ∃ w : ℕ,
      st.2.1 = w :: stk ∧
      nv ≤ st.1 ∧ w < st.1 ∧ (∀ c ∈ st.2.2, c.WellFormed st.1) ∧
      (∀ σ : ℕ → ℝ, σ n = 0 → σ z1 = 1 → (∀ c ∈ st.2.2, c.SatisfiedBy σ) →
        (∀ c ∈ cs, c.SatisfiedBy σ) ∧ σ w = t.eval (fun i : Fin n ↦ σ i.1)) ∧
      (∀ σ₀ : ℕ → ℝ, σ₀ n = 0 → σ₀ z1 = 1 → (∀ c ∈ cs, c.SatisfiedBy σ₀) →
        ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₀ i) ∧ (∀ c ∈ st.2.2, c.SatisfiedBy σ) ∧
          σ w = t.eval (fun i : Fin n ↦ σ₀ i.1)) := by
  induction t generalizing nv stk cs with
  | const z =>
    rcases compileInt_spec hz0 hz1 hcs_wf z with ⟨hnv, hw, hwf, hsound, hcomp⟩
    exact ⟨(compileInt n z1 nv cs z).1, rfl, hnv, hw, hwf, hsound, hcomp⟩
  | var i =>
    refine ⟨i.1, ?_, le_rfl, i.2.trans hz0, hcs_wf,
      fun _ _ _ hs ↦ ⟨hs, rfl⟩, fun σ₀ _ _ hs ↦ ⟨σ₀, fun _ _ ↦ rfl, hs, rfl⟩⟩
    simp [encTerm_tokens, TermToken.ofFin, termStep]
  | add t₁ t₂ ih₁ ih₂ =>
    have htoks : ((encTerm_tokens n (.add t₁ t₂)).map TermToken.ofFin).reverse =
        ((encTerm_tokens n t₂).map TermToken.ofFin).reverse ++
          ((encTerm_tokens n t₁).map TermToken.ofFin).reverse ++ [.inr (.inr (.inl ()))] := by
      simp [encTerm_tokens, TermToken.ofFin, List.append_assoc]
    dsimp only
    rw [htoks, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨w₂, hstk₂, hnv₂, hw₂, hwf₂, hsound₂, hcomp₂⟩ := ih₂ hz0 hz1 hcs_wf
    set st₂ := ((encTerm_tokens n t₂).map TermToken.ofFin).reverse.foldl
      (termStep n z1) (nv, (stk, cs))
    obtain ⟨w₁, hstk₁, hnv₁, hw₁, hwf₁, hsound₁, hcomp₁⟩ :=
      ih₁ (stk := w₂ :: stk) (by omega) (by omega) hwf₂
    set st₁ := ((encTerm_tokens n t₁).map TermToken.ofFin).reverse.foldl
      (termStep n z1) (st₂.1, (w₂ :: stk, st₂.2.2))
    have hst₁_eq : ((encTerm_tokens n t₁).map TermToken.ofFin).reverse.foldl
        (termStep n z1) st₂ = st₁ := by
      dsimp only [st₁]; congr 1; exact Prod.ext rfl (Prod.ext hstk₂ rfl)
    rw [hst₁_eq]
    dsimp only [termStep, Sum.elim_inr, Sum.elim_inl]
    rw [hstk₁]
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨st₁.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by omega, by omega, by omega⟩
      · exact (hwf₁ c hc).mono (by omega)
    · intro σ h0 h1 hs
      have hs₁ : ∀ c ∈ st₁.2.2, c.SatisfiedBy σ := fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)
      rcases hsound₁ σ h0 h1 hs₁ with ⟨hs₂, hv₁⟩
      rcases hsound₂ σ h0 h1 hs₂ with ⟨hcs_s, hv₂⟩
      have hadd : σ w₁ + σ w₂ = σ st₁.1 := hs _ List.mem_cons_self
      exact ⟨hcs_s, by simp [Term.eval, ← hv₁, ← hv₂, hadd]⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₂, hag₂, hs₂, hv₂⟩ := hcomp₂ σ₀ h0 h1 hs₀
      have h2_0 : σ₂ n = 0 := (hag₂ n hz0).trans h0
      have h2_1 : σ₂ z1 = 1 := (hag₂ z1 hz1).trans h1
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp₁ σ₂ h2_0 h2_1 hs₂
      have hv₁' : σ₁ w₁ = t₁.eval (fun i : Fin n ↦ σ₀ i.1) := by
        rw [hv₁]; congr 1; funext i; exact hag₂ i.1 (i.2.trans hz0)
      have hv₂' : σ₁ w₂ = t₂.eval (fun i : Fin n ↦ σ₀ i.1) := (hag₁ w₂ hw₂).trans hv₂
      let σ : ℕ → ℝ := fun i ↦ if i = st₁.1 then σ₁ w₁ + σ₁ w₂ else σ₁ i
      have hlt (i : ℕ) (hi : i < st₁.1) : σ i = σ₁ i := ite_eq_right (by omega)
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans ((hag₁ i (by omega)).trans (hag₂ i hi)),
        ?_, by simp [σ, Term.eval, hv₁', hv₂']⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · change σ w₁ + σ w₂ = σ st₁.1
        simp [hlt w₁ hw₁, hlt w₂ (by omega), σ]
      · exact (hs₁ c hc).congr_lt (hwf₁ c hc) fun i hi ↦ (hlt i hi).symm
  | mul t₁ t₂ ih₁ ih₂ =>
    have htoks : ((encTerm_tokens n (.mul t₁ t₂)).map TermToken.ofFin).reverse =
        ((encTerm_tokens n t₂).map TermToken.ofFin).reverse ++
          ((encTerm_tokens n t₁).map TermToken.ofFin).reverse ++ [.inr (.inr (.inr ()))] := by
      simp [encTerm_tokens, TermToken.ofFin, List.append_assoc]
    dsimp only
    rw [htoks, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨w₂, hstk₂, hnv₂, hw₂, hwf₂, hsound₂, hcomp₂⟩ := ih₂ hz0 hz1 hcs_wf
    set st₂ := ((encTerm_tokens n t₂).map TermToken.ofFin).reverse.foldl
      (termStep n z1) (nv, (stk, cs))
    obtain ⟨w₁, hstk₁, hnv₁, hw₁, hwf₁, hsound₁, hcomp₁⟩ :=
      ih₁ (stk := w₂ :: stk) (by omega) (by omega) hwf₂
    set st₁ := ((encTerm_tokens n t₁).map TermToken.ofFin).reverse.foldl
      (termStep n z1) (st₂.1, (w₂ :: stk, st₂.2.2))
    have hst₁_eq : ((encTerm_tokens n t₁).map TermToken.ofFin).reverse.foldl
        (termStep n z1) st₂ = st₁ := by
      dsimp only [st₁]; congr 1; exact Prod.ext rfl (Prod.ext hstk₂ rfl)
    rw [hst₁_eq]
    dsimp only [termStep, Sum.elim_inr]
    rw [hstk₁]
    simp only [List.headD_cons, List.tail_cons]
    refine ⟨st₁.1, rfl, by omega, by omega, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨by omega, by omega, by omega⟩
      · exact (hwf₁ c hc).mono (by omega)
    · intro σ h0 h1 hs
      have hs₁ : ∀ c ∈ st₁.2.2, c.SatisfiedBy σ := fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)
      rcases hsound₁ σ h0 h1 hs₁ with ⟨hs₂, hv₁⟩
      rcases hsound₂ σ h0 h1 hs₂ with ⟨hcs_s, hv₂⟩
      have hmul : σ w₁ * σ w₂ = σ st₁.1 := hs _ List.mem_cons_self
      exact ⟨hcs_s, by simp [Term.eval, ← hv₁, ← hv₂, hmul]⟩
    · intro σ₀ h0 h1 hs₀
      obtain ⟨σ₂, hag₂, hs₂, hv₂⟩ := hcomp₂ σ₀ h0 h1 hs₀
      have h2_0 : σ₂ n = 0 := (hag₂ n hz0).trans h0
      have h2_1 : σ₂ z1 = 1 := (hag₂ z1 hz1).trans h1
      obtain ⟨σ₁, hag₁, hs₁, hv₁⟩ := hcomp₁ σ₂ h2_0 h2_1 hs₂
      have hv₁' : σ₁ w₁ = t₁.eval (fun i : Fin n ↦ σ₀ i.1) := by
        rw [hv₁]; congr 1; funext i; exact hag₂ i.1 (i.2.trans hz0)
      have hv₂' : σ₁ w₂ = t₂.eval (fun i : Fin n ↦ σ₀ i.1) := (hag₁ w₂ hw₂).trans hv₂
      let σ : ℕ → ℝ := fun i ↦ if i = st₁.1 then σ₁ w₁ * σ₁ w₂ else σ₁ i
      have hlt (i : ℕ) (hi : i < st₁.1) : σ i = σ₁ i := ite_eq_right (by omega)
      refine ⟨σ, fun i hi ↦ (hlt i (by omega)).trans ((hag₁ i (by omega)).trans (hag₂ i hi)),
        ?_, by simp [σ, Term.eval, hv₁', hv₂']⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · change σ w₁ * σ w₂ = σ st₁.1
        simp [hlt w₁ hw₁, hlt w₂ (by omega), σ]
      · exact (hs₁ c hc).congr_lt (hwf₁ c hc) fun i hi ↦ (hlt i hi).symm

theorem compileTermWord_encTerm_spec {n : ℕ} (t : Term n) {z1 nv : ℕ} {cs : List QuadC}
    (hz0 : n < nv) (hz1 : z1 < nv) (hcs_wf : ∀ c ∈ cs, c.WellFormed nv) :
    let r := compileTermWord n z1 nv cs (encTerm n t)
    nv ≤ r.2.1 ∧ r.1 < r.2.1 ∧ (∀ c ∈ r.2.2, c.WellFormed r.2.1) ∧
    (∀ σ : ℕ → ℝ, σ n = 0 → σ z1 = 1 → (∀ c ∈ r.2.2, c.SatisfiedBy σ) →
      (∀ c ∈ cs, c.SatisfiedBy σ) ∧ σ r.1 = t.eval (fun i : Fin n ↦ σ i.1)) ∧
    (∀ σ₀ : ℕ → ℝ, σ₀ n = 0 → σ₀ z1 = 1 → (∀ c ∈ cs, c.SatisfiedBy σ₀) →
      ∃ σ : ℕ → ℝ, (∀ i < nv, σ i = σ₀ i) ∧ (∀ c ∈ r.2.2, c.SatisfiedBy σ) ∧
        σ r.1 = t.eval (fun i : Fin n ↦ σ₀ i.1)) := by
  obtain ⟨w, hstk, hnv, hw, hwf, hsound, hcomp⟩ :=
    termTokens_spec t (stk := []) hz0 hz1 hcs_wf
  dsimp only [compileTermWord]
  rw [termTokensDecoder_decode_encTerm, Option.getD_some, hstk, List.headD_cons]
  exact ⟨hnv, hw, hwf, hsound, hcomp⟩


@[simp] theorem QuadC.wellFormed_eq1 (n a : ℕ) : (QuadC.eq1 a).WellFormed n ↔ a < n := Iff.rfl
theorem QuadC.wellFormed_add (n a b c : ℕ) :
    (QuadC.add a b c).WellFormed n ↔ a < n ∧ b < n ∧ c < n := Iff.rfl
theorem QuadC.wellFormed_mul (n a b c : ℕ) :
    (QuadC.mul a b c).WellFormed n ↔ a < n ∧ b < n ∧ c < n := Iff.rfl

@[simp]
theorem QuadC.satisfiedBy_eq1 (σ : ℕ → ℝ) (a : ℕ) : (QuadC.eq1 a).SatisfiedBy σ ↔ σ a = 1 :=
  Iff.rfl
@[simp]
theorem QuadC.satisfiedBy_add (σ : ℕ → ℝ) (a b c : ℕ) :
    (QuadC.add a b c).SatisfiedBy σ ↔ σ a + σ b = σ c := Iff.rfl
@[simp]
theorem QuadC.satisfiedBy_mul (σ : ℕ → ℝ) (a b c : ℕ) :
    (QuadC.mul a b c).SatisfiedBy σ ↔ σ a * σ b = σ c := Iff.rfl

theorem QuadC.wellFormed_iff (n : ℕ) (c : QuadC) :
    c.WellFormed n ↔ match c with
      | .eq1 a => a < n | .add a b d | .mul a b d => a < n ∧ b < n ∧ d < n := Iff.rfl

theorem QuadC.satisfiedBy_iff (σ : ℕ → ℝ) (c : QuadC) :
    c.SatisfiedBy σ ↔ match c with
      | .eq1 a => σ a = 1 | .add a b d => σ a + σ b = σ d | .mul a b d => σ a * σ b = σ d :=
  Iff.rfl

end Papers.arxiv_2605_23517
