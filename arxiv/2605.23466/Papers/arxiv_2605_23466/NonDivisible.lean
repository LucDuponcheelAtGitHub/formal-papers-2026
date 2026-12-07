module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gessica Alecci, Ihsane Hadeg, Franziska
   Jahnke, Margarete Ketelsen, Isabella Negrini, "Definability via the tilting correspondence",
   arXiv:2605.23466, https://arxiv.org/abs/2605.23466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.ValuedFieldDefinability
public import PaperLib.RingTheory.Perfectoid.TiltField
public import PaperLib.RingTheory.Valuation.TameField

import Papers.arxiv_2605_23466.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors

/-!
# Definability via Non-Divisible Value Groups (`arXiv:2605.23466v1`, §3.1)

This module proves Hong's uniform definability theorem (Theorem 3.1, `wine.tex:429-501`)
entirely under standard Lean axioms (`0` megatheorems), constructing explicit parameter-free
$\mathcal{L}_{\mathrm{ring}}$-formulas:

1. `hongUniversalFormula q : Language.ring.Formula (Fin 1 ⊕ Fin 1)`: a syntactically universal
   (`BoundedFormula.IsUniversal`) formula $\psi_q(x, y)$ that uniformly defines the valuation
   subring $A$ at any parameter $b \in K^\times$ whose value is not $q$-divisible in any
   non-discrete rank-one Henselian valued field $(K, A)$.
2. `hongUniversalAtNatFormula q m : Language.ring.Formula (Fin 1)`: the syntactically universal
   parameter-free formula obtained by substituting $1 + \cdots + 1$ ($m$ times) for the parameter,
   giving $\forall$-$\emptyset$-definability whenever $(m : K) \neq 0$ and $q \nmid v(m)$.
3. `hongZeroFormula q : Language.ring.Formula (Fin 1)`: a parameter-free formula $\varphi_q(x)$
   that uniformly $\emptyset$-defines $A$ in every non-discrete rank-one Henselian valued field
   whose value group is not $q$-divisible.
4. `isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup`: specialization showing that any
   perfectoid field whose value group is not divisible has a $\emptyset$-definable valuation
   subring.

## Main declarations

- `hongUniversalFormula`, `isUniversal_hongUniversalFormula`, `hong_universal`.
- `hongUniversalAtNatFormula`, `isUniversal_hongUniversalAtNatFormula`, `hong_universal_at_nat`,
  `isUniversalZeroDefinable_of_not_pow_natCast`.
- `hongZeroFormula`, `hong_zero_definable`,
  `isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup`.

## Source correspondence

- `wine.tex` (`arXiv:2605.23466v1`):
  - Theorem 3.1 (parts (1) and (2), `wine.tex:429-501`):
    `hongUniversalFormula`, `isUniversal_hongUniversalFormula`, `hong_universal`,
    `hongZeroFormula`, `hong_zero_definable`,
    `isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup`.
  - Closed-term substitution $p = 1 + \cdots + 1$ used in Examples 5.4 & 6.4 (`wine.tex:1031-1033`,
    `wine.tex:1126-1130`): `hongUniversalAtNatFormula`, `hong_universal_at_nat`,
    `isUniversalZeroDefinable_of_not_pow_natCast`.

## Formalization Notes

None in Section 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23466

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.ValuedField IsLocalRing
open PerfectoidField Polynomial TauCeti.Perfectoid
open scoped NNReal

universe u

/-! ### 1. Explicit Ring Terms and Universal / Parameter-Free Formulas -/

private lemma realize_term_zero {R : Type u} [CommRing R] {α : Type*} (v : α → R) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v 0 = 0 := by
  let _ := compatibleRingOfRing R
  simp

private lemma realize_term_one {R : Type u} [CommRing R] {α : Type*} (v : α → R) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v 1 = 1 := by
  let _ := compatibleRingOfRing R
  simp

private lemma realize_term_add {R : Type u} [CommRing R] {α : Type*} (v : α → R)
    (t₁ t₂ : Language.ring.Term α) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (t₁ + t₂) =
      @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₁ +
        @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₂ := by
  let _ := compatibleRingOfRing R
  simp

private lemma realize_term_mul {R : Type u} [CommRing R] {α : Type*} (v : α → R)
    (t₁ t₂ : Language.ring.Term α) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (t₁ * t₂) =
      @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₁ *
        @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₂ := by
  let _ := compatibleRingOfRing R
  simp

private lemma realize_term_neg {R : Type u} [CommRing R] {α : Type*} (v : α → R)
    (t : Language.ring.Term α) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (-t) =
      -(@Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t) := by
  let _ := compatibleRingOfRing R
  simp

/-- Subtraction `t₁ + -t₂` on $\mathcal{L}_{\mathrm{ring}}$-terms. -/
private def ringTermSub {α : Type*} (t₁ t₂ : Language.ring.Term α) : Language.ring.Term α :=
  t₁ + -t₂

private lemma realize_ringTermSub {R : Type u} [CommRing R] {α : Type*} (v : α → R)
    (t₁ t₂ : Language.ring.Term α) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (ringTermSub t₁ t₂) =
      @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₁ -
        @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t₂ := by
  rw [ringTermSub, realize_term_add, realize_term_neg, sub_eq_add_neg]

/-- Recursive power `t ^ m` of an $\mathcal{L}_{\mathrm{ring}}$-term `t`. -/
private def ringTermPow {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | m + 1 => ringTermPow t m * t

/-- Closed numeral term `1 + ... + 1` (`m` times) in $\mathcal{L}_{\mathrm{ring}}$. -/
private def ringTermNat {α : Type*} : ℕ → Language.ring.Term α
  | 0 => 0
  | m + 1 => ringTermNat m + 1

private lemma realize_ringTermPow {R : Type u} [CommRing R] {α : Type*} (v : α → R)
    (t : Language.ring.Term α) (m : ℕ) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (ringTermPow t m) =
      (@Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v t) ^ m := by
  induction m with
  | zero => rw [ringTermPow, realize_term_one, pow_zero]
  | succ m ih =>
    dsimp only [ringTermPow]
    rw [realize_term_mul, ih, pow_succ]

private lemma realize_ringTermNat {R : Type u} [CommRing R] {α : Type*} (v : α → R) (m : ℕ) :
    @Term.realize Language.ring R (compatibleRingOfRing R).toStructure _ v (ringTermNat m) =
      (m : R) := by
  induction m with
  | zero => rw [ringTermNat, realize_term_zero, Nat.cast_zero]
  | succ m ih =>
    dsimp only [ringTermNat]
    rw [realize_term_add, ih, realize_term_one, Nat.cast_succ]

/-- Quantifier-free conjunction of the five polynomial equations inside Hong's formula over six
bound variables `(w, u, y, z, r, uz)` and arbitrary terms `tx, tb`. -/
private def hongQFCore (q : ℕ) {α : Type*}
    (tx tb : Language.ring.Term (α ⊕ Fin 6)) : Language.ring.BoundedFormula α 6 :=
  let tw : Language.ring.Term (α ⊕ Fin 6) := &0
  let tu : Language.ring.Term (α ⊕ Fin 6) := &1
  let ty : Language.ring.Term (α ⊕ Fin 6) := &2
  let tz : Language.ring.Term (α ⊕ Fin 6) := &3
  let tr : Language.ring.Term (α ⊕ Fin 6) := &4
  let tuz : Language.ring.Term (α ⊕ Fin 6) := &5
  let eq1 : Language.ring.BoundedFormula α 6 := BoundedFormula.equal (tx * tw) 1
  let eq2 : Language.ring.BoundedFormula α 6 :=
    BoundedFormula.equal tw (ringTermSub (ringTermPow tu q) (ringTermPow tu (q - 1)))
  let eq3 : Language.ring.BoundedFormula α 6 :=
    BoundedFormula.equal tz (tb * ringTermPow tr q)
  let eq4 : Language.ring.BoundedFormula α 6 :=
    BoundedFormula.equal (ringTermSub (ringTermPow tuz q) (ringTermPow tuz (q - 1))) tz
  let eq5 : Language.ring.BoundedFormula α 6 :=
    BoundedFormula.equal (tz * ringTermSub (ringTermPow ty q) (ringTermPow ty (q - 1))) tw
  (((eq1 ⊓ eq2) ⊓ eq3) ⊓ eq4) ⊓ eq5

private lemma isQF_hongQFCore (q : ℕ) {α : Type*}
    (tx tb : Language.ring.Term (α ⊕ Fin 6)) :
    (hongQFCore q tx tb).IsQF := by
  let tw : Language.ring.Term (α ⊕ Fin 6) := &0
  let tu : Language.ring.Term (α ⊕ Fin 6) := &1
  let ty : Language.ring.Term (α ⊕ Fin 6) := &2
  let tz : Language.ring.Term (α ⊕ Fin 6) := &3
  let tr : Language.ring.Term (α ⊕ Fin 6) := &4
  let tuz : Language.ring.Term (α ⊕ Fin 6) := &5
  have h1 : (BoundedFormula.equal (tx * tw) 1).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have h2 : (BoundedFormula.equal tw
      (ringTermSub (ringTermPow tu q) (ringTermPow tu (q - 1)))).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have h3 : (BoundedFormula.equal tz (tb * ringTermPow tr q)).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have h4 : (BoundedFormula.equal
      (ringTermSub (ringTermPow tuz q) (ringTermPow tuz (q - 1))) tz).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  have h5 : (BoundedFormula.equal
      (tz * ringTermSub (ringTermPow ty q) (ringTermPow ty (q - 1))) tw).IsQF :=
    (BoundedFormula.IsAtomic.equal _ _).isQF
  exact (((h1.inf h2).inf h3).inf h4).inf h5

/-- Six-fold universal formula `∀ w u y z r uz, ¬ hongQFCore q tx tb`. -/
private def hongUniversalFromTerms (q : ℕ) {α : Type*}
    (tx tb : Language.ring.Term α) : Language.ring.Formula α :=
  (hongQFCore q (tx.relabel Sum.inl) (tb.relabel Sum.inl)).not.all.all.all.all.all.all

private lemma isUniversal_hongUniversalFromTerms (q : ℕ) {α : Type*}
    (tx tb : Language.ring.Term α) :
    (hongUniversalFromTerms q tx tb).IsUniversal :=
  (isQF_hongQFCore q (tx.relabel Sum.inl)
    (tb.relabel Sum.inl)).not.isUniversal.all.all.all.all.all.all

/-- Hong's parameter-free universal $\mathcal{L}_{\mathrm{ring}}$-formula $\psi_q(x, y)$ in two
free variables (`Sum.inl 0` for $x$ and `Sum.inr 0` for the parameter $b$). -/
def hongUniversalFormula (q : ℕ) : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  hongUniversalFromTerms q (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))

/-- `hongUniversalFormula q` is syntactically universal (`BoundedFormula.IsUniversal`). -/
theorem isUniversal_hongUniversalFormula (q : ℕ) :
    (hongUniversalFormula q).IsUniversal :=
  isUniversal_hongUniversalFromTerms q _ _

/-- Hong's parameter-free universal $\mathcal{L}_{\mathrm{ring}}$-formula $\psi_q(x, m)$ obtained
by substituting the closed numeral term $1 + \cdots + 1$ ($m$ times) for the parameter. -/
def hongUniversalAtNatFormula (q m : ℕ) : Language.ring.Formula (Fin 1) :=
  hongUniversalFromTerms q (Term.var 0) (ringTermNat m)

/-- `hongUniversalAtNatFormula q m` is syntactically universal (`BoundedFormula.IsUniversal`). -/
theorem isUniversal_hongUniversalAtNatFormula (q m : ℕ) :
    (hongUniversalAtNatFormula q m).IsUniversal :=
  isUniversal_hongUniversalFromTerms q _ _

/-- Existential formula $\omega_q(w, b)$ over free variable `Sum.inl 0` (`x`) and `2` outer bound
variables (`&0` for `w`, `&1` for `b`), asserting $\exists u\, y\, z\, r\, u_z$ satisfying the
four maximal-ideal equations. -/
private def hongMaxIdealFormula (q : ℕ) : Language.ring.BoundedFormula (Fin 1) 2 :=
  let tw : Language.ring.Term (Fin 1 ⊕ Fin 7) := &0
  let tb : Language.ring.Term (Fin 1 ⊕ Fin 7) := &1
  let tu : Language.ring.Term (Fin 1 ⊕ Fin 7) := &2
  let ty : Language.ring.Term (Fin 1 ⊕ Fin 7) := &3
  let tz : Language.ring.Term (Fin 1 ⊕ Fin 7) := &4
  let tr : Language.ring.Term (Fin 1 ⊕ Fin 7) := &5
  let tuz : Language.ring.Term (Fin 1 ⊕ Fin 7) := &6
  let eq2 : Language.ring.BoundedFormula (Fin 1) 7 :=
    BoundedFormula.equal tw (ringTermSub (ringTermPow tu q) (ringTermPow tu (q - 1)))
  let eq3 : Language.ring.BoundedFormula (Fin 1) 7 :=
    BoundedFormula.equal tz (tb * ringTermPow tr q)
  let eq4 : Language.ring.BoundedFormula (Fin 1) 7 :=
    BoundedFormula.equal (ringTermSub (ringTermPow tuz q) (ringTermPow tuz (q - 1))) tz
  let eq5 : Language.ring.BoundedFormula (Fin 1) 7 :=
    BoundedFormula.equal (tz * ringTermSub (ringTermPow ty q) (ringTermPow ty (q - 1))) tw
  ((((eq2 ⊓ eq3) ⊓ eq4) ⊓ eq5).ex.ex.ex.ex.ex)

/-- Hong's parameter-free $\mathcal{L}_{\mathrm{ring}}$-formula $\varphi_q(x)$ eliminating the
parameter $b$ via $\forall w, \neg (x w = 1 \wedge \forall b, (b = 0 \vee \omega_q(w, b)))$. -/
def hongZeroFormula (q : ℕ) : Language.ring.Formula (Fin 1) :=
  let tx : Language.ring.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let tw : Language.ring.Term (Fin 1 ⊕ Fin 1) := &0
  let tb : Language.ring.Term (Fin 1 ⊕ Fin 2) := &1
  let chi : Language.ring.BoundedFormula (Fin 1) 1 :=
    ((BoundedFormula.equal tb 0) ⊔ hongMaxIdealFormula q).all
  ((BoundedFormula.equal (tx * tw) 1) ⊓ chi).not.all

/-! ### 2. Semantic Realization Unfoldings -/

/-- Existential witness predicate $\Omega_q(w, b)$ in a ring $K$. -/
private def HongOmegaPred {K : Type u} [CommRing K] (q : ℕ) (w b : K) : Prop :=
  ∃ u y z r uz : K,
    w = u ^ q - u ^ (q - 1) ∧
    z = b * r ^ q ∧
    uz ^ q - uz ^ (q - 1) = z ∧
    z * (y ^ q - y ^ (q - 1)) = w

private lemma realize_hongUniversalFromTerms_iff {K : Type u} [CommRing K] (q : ℕ) {α : Type*}
    (tx tb : Language.ring.Term α) (v : α → K) :
    @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
        (hongUniversalFromTerms q tx tb) v ↔
      ∀ w : K,
        (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _ v tx) * w = 1 →
        ¬ HongOmegaPred q w
          (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _ v tb) := by
  let _ := compatibleRingOfRing K
  dsimp only [hongUniversalFromTerms, hongQFCore, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_inf]
  dsimp only [BoundedFormula.Realize]
  simp only [realize_term_mul, realize_ringTermSub, realize_term_one, realize_ringTermPow,
    Term.realize_relabel]
  have hcomp : ∀ (w u y z r uz : K),
      Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (default : Fin 0 → K) w) u) y) z) r) uz) ∘ Sum.inl = v := fun _ _ _ _ _ _ ↦ rfl
  constructor
  · intro H w hx ⟨u, y, z, r, uz, h2, h3, h4, h5⟩
    apply H w u y z r uz
    simp only [hcomp, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc]
    exact ⟨⟨⟨⟨hx, h2⟩, h3⟩, h4⟩, h5⟩
  · intro H w u y z r uz hconj
    simp only [hcomp, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc] at hconj
    exact H w hconj.1.1.1.1 ⟨u, y, z, r, uz, hconj.1.1.1.2, hconj.1.1.2, hconj.1.2, hconj.2⟩

private lemma realize_hongZeroFormula_iff {K : Type u} [CommRing K] (q : ℕ) (x : K) :
    @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
        (hongZeroFormula q) ![x] ↔
      ∀ w : K, x * w = 1 → ¬ (∀ b : K, b = 0 ∨ HongOmegaPred q w b) := by
  let _ := compatibleRingOfRing K
  dsimp only [hongZeroFormula, hongMaxIdealFormula, Formula.Realize]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex]
  dsimp only [BoundedFormula.Realize]
  simp only [realize_term_mul, realize_ringTermSub, realize_term_one, realize_term_zero,
    realize_ringTermPow]
  refine forall_congr' fun w ↦ ?_
  have hxw :
      (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
          (Sum.elim ![x] (Fin.snoc (default : Fin 0 → K) w))
          (Term.var (Sum.inl 0)) *
        @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
          (Sum.elim ![x] (Fin.snoc (default : Fin 0 → K) w)) (&0) = 1) ↔
      x * w = 1 := by
    simp [Fin.snoc]
  have hchi :
      (∀ b : K,
        @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
            (Sum.elim ![x] (Fin.snoc (Fin.snoc (default : Fin 0 → K) w) b)) (&1) = 0 ∨
          ∃ u y z r uz : K,
            (((@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&0) =
                (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&2)) ^ q -
                (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&2)) ^ (q - 1) ∧
              @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&4) =
                @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&1) *
                (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&5)) ^ q) ∧
              (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&6)) ^ q -
                (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&6)) ^ (q - 1) =
                @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&4)) ∧
              @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&4) *
                ((@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&3)) ^ q -
                (@Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&3)) ^ (q - 1)) =
                @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
                  (Sum.elim ![x] (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
                    (Fin.snoc (default : Fin 0 → K) w) b) u) y) z) r) uz)) (&0))) ↔
      (∀ b : K, b = 0 ∨ HongOmegaPred q w b) := by
    refine forall_congr' fun b ↦ ?_
    rw [HongOmegaPred]
    simp [Fin.snoc, and_assoc]
  rw [hxw, hchi, not_and]

/-! ### 3. Algebraic Core: Hensel Root, Ultrametric Power Dominance, and Density -/

private lemma valuation_sub_eq_left_of_lt {K : Type u} [Field K] (A : ValuationSubring K)
    {a b : K} (h : A.valuation b < A.valuation a) :
    A.valuation (a - b) = A.valuation a := by
  have hnb : A.valuation (-b) = A.valuation b := Valuation.map_neg A.valuation b
  have hle : A.valuation (a - b) ≤ A.valuation a := by
    rw [sub_eq_add_neg]
    exact (Valuation.map_add A.valuation a (-b)).trans (max_le le_rfl (hnb.trans_le h.le))
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : A.valuation (a - b) < A.valuation a := lt_of_not_ge hlt
  have ha : a = (a - b) + b := (sub_add_cancel a b).symm
  have hbad : A.valuation a < A.valuation a :=
    calc
      A.valuation a = A.valuation ((a - b) + b) := congrArg A.valuation ha
      _ ≤ max (A.valuation (a - b)) (A.valuation b) := Valuation.map_add A.valuation (a - b) b
      _ < A.valuation a := max_lt hlt' h
  exact hbad.false

private lemma valuation_pow_sub_pow_pred {K : Type u} [Field K] (A : ValuationSubring K)
    {q : ℕ} (hq : 2 ≤ q) {u : K} (hgt : 1 < A.valuation (u ^ q - u ^ (q - 1))) :
    u ≠ 0 ∧ A.valuation (u ^ q - u ^ (q - 1)) = (A.valuation u) ^ q := by
  have hu_gt1 : 1 < A.valuation u := by
    by_contra hle
    have huA : u ∈ A := (A.valuation_le_one_iff u).mp (not_lt.mp hle)
    have hdiffA : u ^ q - u ^ (q - 1) ∈ A :=
      A.toSubring.sub_mem (A.toSubring.pow_mem huA q) (A.toSubring.pow_mem huA (q - 1))
    exact hgt.not_ge ((A.valuation_le_one_iff _).mpr hdiffA)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu_gt1
    exact (not_lt_of_ge zero_le) hu_gt1
  let vu : A.ValueGroupˣ := Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr hu0)
  have hvu1 : (1 : A.ValueGroupˣ) < vu := by
    change (1 : A.ValueGroup) < A.valuation u
    exact hu_gt1
  have hpow_lt_units : vu ^ (q - 1) < vu ^ q := by
    have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ q)).symm
    conv_rhs => rw [hq_eq, pow_succ]
    simpa using mul_lt_mul_left hvu1 (vu ^ (q - 1))
  have hpow_lt : A.valuation (u ^ (q - 1)) < A.valuation (u ^ q) := by
    rw [map_pow, map_pow]
    exact hpow_lt_units
  exact ⟨hu0, (valuation_sub_eq_left_of_lt A hpow_lt).trans (map_pow A.valuation u q)⟩

/-- Hensel's lemma around `1 ∈ A` solves `u ^ q - u ^ (q - 1) = c` for every `c ∈ K` with
`A.valuation c < 1` and every `q ≥ 2`, uniformly in all residue characteristics. -/
private lemma exists_pow_sub_pow_pred_eq_of_valuation_lt_one {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] {q : ℕ} (hq : 2 ≤ q) {c : K}
    (hc : A.valuation c < 1) :
    ∃ u : K, u ^ q - u ^ (q - 1) = c := by
  have hcA : c ∈ A := (A.valuation_le_one_iff c).mp hc.le
  let c₀ : A := ⟨c, hcA⟩
  have hc₀_max : c₀ ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have hv1 : A.valuation c = 1 := by
      by_contra _
      have hlt : A.valuation c < 1 := hc
      rcases hunit with ⟨u, hu⟩
      let u_inv : A := ↑(u⁻¹)
      have hinv : c * u_inv.1 = 1 := by
        have h1 : c₀ * u_inv = 1 := by
          dsimp only [u_inv]
          rw [← hu]
          exact Units.val_mul u (u⁻¹) ▸ congrArg Units.val (mul_inv_cancel u)
        exact congrArg Subtype.val h1
      have hmul : A.valuation (c * u_inv.1) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right zero_le
          ((A.valuation_le_one_iff _).mpr u_inv.2)).trans_lt hlt
      rw [hinv, map_one] at hmul
      exact lt_irrefl 1 hmul
    exact hc.ne hv1
  let P : A[X] := X ^ q - (X ^ (q - 1) + C c₀)
  have hdeg_lt : (X ^ (q - 1) + C c₀ : A[X]).degree < (X ^ q : A[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by omega : q - 1 < q)
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < q))
  have hmon : P.Monic := (monic_X_pow q).sub_of_left hdeg_lt
  have hev1 : P.eval 1 ∈ maximalIdeal A := by
    have hev : P.eval 1 = -c₀ := by
      simp only [P, eval_sub, eval_add, eval_pow, eval_X, eval_C, one_pow]
      ring
    rw [hev, Ideal.neg_mem_iff]
    exact hc₀_max
  have hderiv1 : IsUnit (P.derivative.eval 1) := by
    have hder : P.derivative =
        C (q : A) * X ^ (q - 1) - C ((q - 1 : ℕ) : A) * X ^ (q - 1 - 1) := by
      dsimp only [P]
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X_pow, derivative_C,
        add_zero]
    have hder_ev : P.derivative.eval 1 = 1 := by
      rw [hder]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ q)
      have hsub : q - 1 = r := by omega
      rw [hsub, hr, Nat.cast_add, Nat.cast_one]
      ring
    rw [hder_ev]
    exact isUnit_one
  obtain ⟨u₀, hu₀, -⟩ := HenselianLocalRing.is_henselian P hmon 1 hev1 hderiv1
  refine ⟨(u₀ : K), ?_⟩
  have h0 : ((P.eval u₀ : A) : K) = 0 := by rw [hu₀, ZeroMemClass.coe_zero]
  dsimp only [P] at h0
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_C, AddSubgroupClass.coe_sub,
    AddMemClass.coe_add, SubmonoidClass.coe_pow] at h0
  linear_combination h0

/-- Density step: in any non-discrete rank-one valued field `(K, A)`, for `0 < v(w) < 1`, `b ≠ 0`,
and `q ≥ 1`, there exists `r ≠ 0` such that `v(w) < v(b * r ^ q) < 1`. -/
private lemma exists_pow_mul_valuation_between {K : Type u} [Field K] (A : ValuationSubring K)
    (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q : ℕ} (hq : 1 ≤ q)
    {w b : K} (hw0 : w ≠ 0) (hw1 : A.valuation w < 1) (hb0 : b ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ A.valuation w < A.valuation (b * r ^ q) ∧ A.valuation (b * r ^ q) < 1 := by
  obtain ⟨hR⟩ := (A.hasRankOne_iff).mp hRank
  let _ : Valuation.RankOne A.valuation := hR
  let f : K → ℝ≥0 := fun x ↦ Valuation.RankOne.hom A.valuation (A.valuation.restrict x)
  have hf_lt_iff : ∀ x y : K, f x < f y ↔ A.valuation x < A.valuation y := fun x y ↦ by
    dsimp only [f]
    rw [(Valuation.RankOne.strictMono A.valuation).lt_iff_lt,
      ← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (A.valuation : K →*₀ A.ValueGroup))).lt_iff_lt,
      Valuation.embedding_restrict, Valuation.embedding_restrict]
  have hf_pos : ∀ {x : K}, x ≠ 0 → 0 < (f x : ℝ) := fun {x} hx ↦ by
    have h0 : f 0 < f x := (hf_lt_iff 0 x).mpr (by
      rw [map_zero]
      exact zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hx))
    have hf0 : f 0 = 0 := by dsimp only [f]; simp
    rw [hf0] at h0
    exact_mod_cast h0
  have hf1 : f 1 = 1 := by dsimp only [f]; simp
  have hfw_pos : 0 < (f w : ℝ) := hf_pos hw0
  have hfb_pos : 0 < (f b : ℝ) := hf_pos hb0
  have hfw_lt1 : (f w : ℝ) < 1 := by
    have hlt : f w < f 1 := (hf_lt_iff w 1).mpr (by rwa [map_one])
    rw [hf1] at hlt
    exact_mod_cast hlt
  have hq_pos : (0 : ℝ) < q := mod_cast (by omega : 0 < q)
  have hinv_pos : (0 : ℝ) < 1 / (q : ℝ) := one_div_pos.mpr hq_pos
  let aR : ℝ := ((f w : ℝ) / (f b : ℝ)) ^ ((1 : ℝ) / q)
  let bR : ℝ := (1 / (f b : ℝ)) ^ ((1 : ℝ) / q)
  have hdiv_pos : 0 < (f w : ℝ) / (f b : ℝ) := div_pos hfw_pos hfb_pos
  have hdiv_lt : (f w : ℝ) / (f b : ℝ) < 1 / (f b : ℝ) :=
    div_lt_div_of_pos_right hfw_lt1 hfb_pos
  have haR_pos : 0 < aR := Real.rpow_pos_of_pos hdiv_pos _
  have habR_lt : aR < bR := Real.rpow_lt_rpow hdiv_pos.le hdiv_lt hinv_pos
  let aNN : ℝ≥0 := ⟨aR, haR_pos.le⟩
  let bNN : ℝ≥0 := ⟨bR, (haR_pos.trans habR_lt).le⟩
  have haNN_pos : (0 : ℝ≥0) < aNN := by exact_mod_cast haR_pos
  have habNN_lt : aNN < bNN := by exact_mod_cast habR_lt
  obtain ⟨r, hr0, har, hrb⟩ := hND.exists_rankOne_hom_between haNN_pos habNN_lt
  change aNN < f r at har
  change f r < bNN at hrb
  have harR : aR < (f r : ℝ) := by exact_mod_cast har
  have hrbR : (f r : ℝ) < bR := by exact_mod_cast hrb
  have haR_pow : aR ^ q = (f w : ℝ) / (f b : ℝ) := by
    dsimp only [aR]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hq_pos.ne',
      Real.rpow_one]
  have hbR_pow : bR ^ q = 1 / (f b : ℝ) := by
    dsimp only [bR]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (one_div_pos.mpr hfb_pos).le,
      one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hpow_gt : (f w : ℝ) / (f b : ℝ) < (f r : ℝ) ^ q := by
    rw [← haR_pow]
    exact pow_lt_pow_left₀ harR haR_pos.le (by omega : q ≠ 0)
  have hpow_lt : (f r : ℝ) ^ q < 1 / (f b : ℝ) := by
    rw [← hbR_pow]
    exact pow_lt_pow_left₀ hrbR (hf_pos hr0).le (by omega : q ≠ 0)
  have hmul_gt : (f w : ℝ) < (f b : ℝ) * (f r : ℝ) ^ q := by
    have h1 := mul_lt_mul_of_pos_left hpow_gt hfb_pos
    rwa [mul_div_cancel₀ _ hfb_pos.ne'] at h1
  have hmul_lt : (f b : ℝ) * (f r : ℝ) ^ q < 1 := by
    have h1 := mul_lt_mul_of_pos_left hpow_lt hfb_pos
    rwa [mul_one_div_cancel hfb_pos.ne'] at h1
  have hf_br : f (b * r ^ q) = f b * (f r) ^ q := by
    dsimp only [f]
    rw [map_mul, map_mul, map_pow, map_pow]
  refine ⟨r, hr0, (hf_lt_iff w (b * r ^ q)).mp ?_, ?_⟩
  · rw [hf_br]
    exact_mod_cast hmul_gt
  · have hlt1 : f (b * r ^ q) < f 1 := by
      rw [hf_br, hf1]
      exact_mod_cast hmul_lt
    have hval1 := (hf_lt_iff (b * r ^ q) 1).mp hlt1
    rwa [map_one] at hval1

/-- Reverse inclusion of Hong's maximal-ideal characterization: for *any* `b ≠ 0`, every `w` with
`A.valuation w < 1` satisfies `HongOmegaPred q w b`. -/
private lemma hongOmegaPred_of_valuation_lt_one {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q : ℕ} (hq : 2 ≤ q)
    {w b : K} (hw : A.valuation w < 1) (hb0 : b ≠ 0) :
    HongOmegaPred q w b := by
  by_cases hw0 : w = 0
  · subst hw0
    have hq0 : q ≠ 0 := by omega
    have hq1 : q - 1 ≠ 0 := by omega
    refine ⟨0, 0, 0, 0, 0, ?_, ?_, ?_, ?_⟩ <;> simp [zero_pow hq0, zero_pow hq1]
  · obtain ⟨r, hr0, hgt_w, hlt_1⟩ :=
      exists_pow_mul_valuation_between A hRank hND (by omega : 1 ≤ q) hw0 hw hb0
    let z : K := b * r ^ q
    have hz0 : z ≠ 0 := mul_ne_zero hb0 (pow_ne_zero q hr0)
    let c : K := w * z⁻¹
    have hc_lt1 : A.valuation c < 1 := by
      dsimp only [c]
      rw [map_mul, map_inv₀]
      have hz_pos : 0 < A.valuation z := zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hz0)
      exact (mul_inv_lt_iff₀ hz_pos).mpr (by simpa [z] using hgt_w)
    obtain ⟨u, hu⟩ := exists_pow_sub_pow_pred_eq_of_valuation_lt_one A hq hw
    obtain ⟨uz, huz⟩ := exists_pow_sub_pow_pred_eq_of_valuation_lt_one A hq hlt_1
    obtain ⟨y, hy⟩ := exists_pow_sub_pow_pred_eq_of_valuation_lt_one A hq hc_lt1
    refine ⟨u, y, z, r, uz, hu.symm, rfl, huz, ?_⟩
    rw [hy]
    dsimp only [c]
    rw [mul_comm w z⁻¹, mul_inv_cancel_left₀ hz0]

/-- Forward inclusion of Hong's maximal-ideal characterization: if `b ≠ 0` has non-`q`-divisible
valuation in `A.ValueGroupˣ`, then `HongOmegaPred q w b` implies `A.valuation w < 1`. -/
private lemma valuation_lt_one_of_hongOmegaPred {K : Type u} [Field K] (A : ValuationSubring K)
    {q : ℕ} (hq : 2 ≤ q) {b : K} (hb0 : b ≠ 0)
    (hndiv : ¬ ∃ δ : A.ValueGroupˣ,
      δ ^ q = Units.mk0 (A.valuation b) (A.valuation.ne_zero_iff.mpr hb0))
    {w : K} (hΩ : HongOmegaPred q w b) :
    A.valuation w < 1 := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [map_zero]
    exact zero_lt_one
  · by_contra hge1
    have hw_ge1 : 1 ≤ A.valuation w := not_lt.mp hge1
    rcases hΩ with ⟨u, y, z, r, uz, hwu, hzb, huz, hzyw⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hw0 (by rw [← hzyw, h0, zero_mul])
    have hr0 : r ≠ 0 := fun h0 ↦ hz0 (by rw [hzb, h0, zero_pow (by omega), mul_zero])
    let vb : A.ValueGroupˣ := Units.mk0 (A.valuation b) (A.valuation.ne_zero_iff.mpr hb0)
    let vr : A.ValueGroupˣ := Units.mk0 (A.valuation r) (A.valuation.ne_zero_iff.mpr hr0)
    let vz : A.ValueGroupˣ := Units.mk0 (A.valuation z) (A.valuation.ne_zero_iff.mpr hz0)
    let vw : A.ValueGroupˣ := Units.mk0 (A.valuation w) (A.valuation.ne_zero_iff.mpr hw0)
    have hvz_eq : vz = vb * vr ^ q := Units.ext <| by
      change A.valuation z = A.valuation b * (A.valuation r) ^ q
      rw [hzb, map_mul, map_pow]
    have hvz_not_pow : ¬ ∃ δ : A.ValueGroupˣ, δ ^ q = vz := by
      rintro ⟨δ, hδ⟩
      refine hndiv ⟨δ * vr⁻¹, ?_⟩
      rw [mul_pow, hδ, hvz_eq, inv_pow, mul_inv_cancel_right]
    have hz_lt1 : A.valuation z < 1 := by
      rcases lt_trichotomy (A.valuation z) 1 with hlt | heq | hgt
      · exact hlt
      · exfalso
        exact hvz_not_pow ⟨1, Units.ext (by
          change (1 : A.ValueGroup) ^ q = A.valuation z
          rw [one_pow, heq])⟩
      · exfalso
        have huz_gt1 : 1 < A.valuation (uz ^ q - uz ^ (q - 1)) := by rwa [huz]
        obtain ⟨huz0, huz_val⟩ := valuation_pow_sub_pow_pred A hq huz_gt1
        refine hvz_not_pow ⟨Units.mk0 (A.valuation uz) (A.valuation.ne_zero_iff.mpr huz0),
          Units.ext ?_⟩
        change (A.valuation uz) ^ q = A.valuation z
        rw [← huz, huz_val]
    have hvw_pow : ∃ δw : A.ValueGroupˣ, δw ^ q = vw := by
      rcases eq_or_lt_of_le hw_ge1 with heq | hgt
      · exact ⟨1, Units.ext (by
          change (1 : A.ValueGroup) ^ q = A.valuation w
          rw [one_pow, ← heq])⟩
      · have hu_gt1 : 1 < A.valuation (u ^ q - u ^ (q - 1)) := by rwa [← hwu]
        obtain ⟨hu0, hu_val⟩ := valuation_pow_sub_pow_pred A hq hu_gt1
        refine ⟨Units.mk0 (A.valuation u) (A.valuation.ne_zero_iff.mpr hu0), Units.ext ?_⟩
        change (A.valuation u) ^ q = A.valuation w
        rw [hwu, hu_val]
    have hy_gt1 : 1 < A.valuation (y ^ q - y ^ (q - 1)) := by
      by_contra hyle
      have hyle1 : A.valuation (y ^ q - y ^ (q - 1)) ≤ 1 := not_lt.mp hyle
      have hw_lt1 : A.valuation w < 1 := by
        rw [← hzyw, map_mul]
        exact (mul_le_of_le_one_right zero_le hyle1).trans_lt hz_lt1
      exact hw_lt1.not_ge hw_ge1
    obtain ⟨hy0, hy_val⟩ := valuation_pow_sub_pow_pred A hq hy_gt1
    let vy : A.ValueGroupˣ := Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0)
    obtain ⟨δw, hδw⟩ := hvw_pow
    refine hvz_not_pow ⟨δw * vy⁻¹, ?_⟩
    have hvw_eq : vw = vz * vy ^ q := Units.ext <| by
      change A.valuation w = A.valuation z * (A.valuation y) ^ q
      rw [← hzyw, map_mul, hy_val]
    rw [mul_pow, hδw, hvw_eq, inv_pow, mul_inv_cancel_right]

/-! ### 4. Main Statements of Hong's Theorem and Perfectoid Specializations -/

/-- **Hong's uniform universal definability theorem (part 1)**: for every integer `q ≥ 2` (in
particular every prime `q`), `hongUniversalFormula q` is a parameter-free universal
$\mathcal{L}_{\mathrm{ring}}$-formula that defines `A` at any parameter `b ≠ 0` with non-`q`-
divisible value in any non-discrete rank-one Henselian valued field `(K, A)`. -/
theorem hong_universal {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A]
    (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q : ℕ} (hq : 2 ≤ q)
    {b : K} (hb0 : b ≠ 0)
    (hndiv : ¬ ∃ δ : A.ValueGroupˣ,
      δ ^ q = Units.mk0 (A.valuation b) (A.valuation.ne_zero_iff.mpr hb0)) :
    (hongUniversalFormula q).IsUniversal ∧
      ∀ x : K, x ∈ A ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
          (hongUniversalFormula q) (Sum.elim ![x] ![b]) := by
  refine ⟨isUniversal_hongUniversalFormula q, fun x ↦ ?_⟩
  rw [hongUniversalFormula, realize_hongUniversalFromTerms_iff]
  have htx : @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
      (Sum.elim ![x] ![b]) (Term.var (Sum.inl 0)) = x := rfl
  have htb : @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
      (Sum.elim ![x] ![b]) (Term.var (Sum.inr 0)) = b := rfl
  rw [htx, htb]
  constructor
  · intro hxA w hxw hΩ
    have hw_lt1 : A.valuation w < 1 := valuation_lt_one_of_hongOmegaPred A hq hb0 hndiv hΩ
    have hx_le1 : A.valuation x ≤ 1 := (A.valuation_le_one_iff x).mpr hxA
    have hmul : A.valuation (x * w) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hx_le1).trans_lt hw_lt1
    rw [hxw, map_one] at hmul
    exact lt_irrefl 1 hmul
  · intro hforall
    by_contra hxA
    have hx_gt1 : 1 < A.valuation x := not_le.mp (mt (A.valuation_le_one_iff x).mp hxA)
    have hx0 : x ≠ 0 := fun h0 ↦ hxA (h0 ▸ A.zero_mem)
    have hw_lt1 : A.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hx_gt1)).mpr hx_gt1
    exact hforall x⁻¹ (mul_inv_cancel₀ hx0)
      (hongOmegaPred_of_valuation_lt_one A hRank hND hq hw_lt1 hb0)

/-- **Hong's universal $\emptyset$-definability at a closed numeral `m`**: if `(m : K) ≠ 0` and
`v(m)` is not a `q`-th power in `A.ValueGroupˣ` (`q ≥ 2`), then the universal parameter-free
formula `hongUniversalAtNatFormula q m` $\emptyset$-defines `A`. -/
theorem hong_universal_at_nat {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q m : ℕ} (hq : 2 ≤ q)
    (hm0 : (m : K) ≠ 0)
    (hndiv : ¬ ∃ δ : A.ValueGroupˣ,
      δ ^ q = Units.mk0 (A.valuation (m : K)) (A.valuation.ne_zero_iff.mpr hm0)) :
    (hongUniversalAtNatFormula q m).IsUniversal ∧
      ∀ x : K, x ∈ A ↔
        @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
          (hongUniversalAtNatFormula q m) ![x] := by
  refine ⟨isUniversal_hongUniversalAtNatFormula q m, fun x ↦ ?_⟩
  rw [hongUniversalAtNatFormula, realize_hongUniversalFromTerms_iff]
  have htx : @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
      ![x] (Term.var 0) = x := rfl
  have htb : @Term.realize Language.ring K (compatibleRingOfRing K).toStructure _
      ![x] (ringTermNat m) = (m : K) := realize_ringTermNat ![x] m
  rw [htx, htb]
  have hmain := (hong_universal A hRank hND hq hm0 hndiv).2 x
  rw [hongUniversalFormula, realize_hongUniversalFromTerms_iff] at hmain
  exact hmain

/-- Direct wrapper yielding `A.IsUniversalZeroDefinable` when `(m : K) ≠ 0` has non-`q`-divisible
valuation. -/
theorem isUniversalZeroDefinable_of_not_pow_natCast {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q m : ℕ} (hq : 2 ≤ q)
    (hm0 : (m : K) ≠ 0)
    (hndiv : ¬ ∃ δ : A.ValueGroupˣ,
      δ ^ q = Units.mk0 (A.valuation (m : K)) (A.valuation.ne_zero_iff.mpr hm0)) :
    A.IsUniversalZeroDefinable := by
  rw [ValuationSubring.isUniversalZeroDefinable_def]
  obtain ⟨hUniv, hReal⟩ := hong_universal_at_nat A hRank hND hq hm0 hndiv
  exact ⟨hongUniversalAtNatFormula q m, hUniv, hReal⟩

/-- **Hong's uniform parameter-free definability theorem (part 2)**: for every integer `q ≥ 2` (in
particular every prime `q`), `hongZeroFormula q` defines `A` without parameters in every
non-discrete rank-one Henselian valued field `(K, A)` whose value group is not `q`-divisible. -/
theorem hong_zero_definable {K : Type u} [Field K] (A : ValuationSubring K) [HenselianLocalRing A]
    (hRank : A.HasRankOne) (hND : A.IsNonDiscrete) {q : ℕ} (hq : 2 ≤ q)
    (hNotQDiv : ¬ A.IsPDivisibleValueGroup q) :
    ∀ x : K, x ∈ A ↔
      @Formula.Realize Language.ring K (compatibleRingOfRing K).toStructure _
        (hongZeroFormula q) ![x] := by
  rw [ValuationSubring.isPDivisibleValueGroup_iff] at hNotQDiv
  push Not at hNotQDiv
  obtain ⟨g₀, hg₀⟩ := hNotQDiv
  obtain ⟨b₀, hb₀_val⟩ := A.valuation_surjective (g₀ : A.ValueGroup)
  have hb₀_ne : b₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb₀_val
    exact Units.ne_zero g₀ hb₀_val.symm
  have hb₀_ndiv : ¬ ∃ δ : A.ValueGroupˣ,
      δ ^ q = Units.mk0 (A.valuation b₀) (A.valuation.ne_zero_iff.mpr hb₀_ne) := by
    rintro ⟨δ, hδ⟩
    exact hg₀ δ (Units.ext ((congrArg Units.val hδ).trans hb₀_val))
  intro x
  rw [realize_hongZeroFormula_iff]
  constructor
  · intro hxA w hxw hall
    have hΩ : HongOmegaPred q w b₀ := (hall b₀).resolve_left hb₀_ne
    have hw_lt1 : A.valuation w < 1 := valuation_lt_one_of_hongOmegaPred A hq hb₀_ne hb₀_ndiv hΩ
    have hx_le1 : A.valuation x ≤ 1 := (A.valuation_le_one_iff x).mpr hxA
    have hmul : A.valuation (x * w) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le hx_le1).trans_lt hw_lt1
    rw [hxw, map_one] at hmul
    exact lt_irrefl 1 hmul
  · intro hforall
    by_contra hxA
    have hx_gt1 : 1 < A.valuation x := not_le.mp (mt (A.valuation_le_one_iff x).mp hxA)
    have hx0 : x ≠ 0 := fun h0 ↦ hxA (h0 ▸ A.zero_mem)
    have hw_lt1 : A.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      exact (inv_lt_one₀ (zero_lt_one.trans hx_gt1)).mpr hx_gt1
    refine hforall x⁻¹ (mul_inv_cancel₀ hx0) fun b ↦ ?_
    by_cases hb : b = 0
    · exact Or.inl hb
    · exact Or.inr (hongOmegaPred_of_valuation_lt_one A hRank hND hq hw_lt1 hb)

private lemma exists_prime_not_isPDivisibleValueGroup {K : Type u} [Field K]
    {A : ValuationSubring K} (hNotDiv : ¬ A.IsDivisibleValueGroup) :
    ∃ q : ℕ, q.Prime ∧ ¬ A.IsPDivisibleValueGroup q := by
  rw [ValuationSubring.isDivisibleValueGroup_iff] at hNotDiv
  push Not at hNotDiv
  obtain ⟨n₀, hn₀, g₀, hg₀⟩ := hNotDiv
  have hNotN₀ : ¬ A.IsPDivisibleValueGroup n₀ := fun h ↦ by
    obtain ⟨y, hy⟩ := ValuationSubring.isPDivisibleValueGroup_iff.mp h g₀
    exact hg₀ y hy
  clear hg₀ g₀
  induction n₀ using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · exfalso
      apply hNotN₀
      rw [hn1, ValuationSubring.isPDivisibleValueGroup_iff]
      exact fun g ↦ ⟨g, pow_one g⟩
    · have hn_ge2 : 2 ≤ n := by omega
      let q := n.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      by_cases hqDiv : A.IsPDivisibleValueGroup q
      · have hm0 : m ≠ 0 := fun h0 ↦ hn₀ (by rw [hm, h0, mul_zero])
        have hm_lt : m < n := by
          have hq_gt1 : 1 < q := hq_prime.one_lt
          nlinarith
        have hNotM : ¬ A.IsPDivisibleValueGroup m := fun hmDiv ↦ hNotN₀ <| by
          rw [ValuationSubring.isPDivisibleValueGroup_iff] at hqDiv hmDiv ⊢
          intro g
          obtain ⟨y₁, hy₁⟩ := hmDiv g
          obtain ⟨y₂, hy₂⟩ := hqDiv y₁
          refine ⟨y₂, ?_⟩
          rw [hm, pow_mul, hy₂, hy₁]
        exact ih m hm_lt hm0 hNotM
      · exact ⟨q, hq_prime, hqDiv⟩

/-- Every perfectoid field has a Henselian, rank-one, non-discrete valuation subring. -/
theorem hasRankOne_and_isNonDiscrete_perfectoid (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    (valuationSubring K).HasRankOne ∧ (valuationSubring K).IsNonDiscrete := by
  have hRank : (valuationSubring K).HasRankOne :=
    ValuationSubring.hasRankOne_iff.mpr (rankOne_valuationSubring K)
  have hne : valuationSubring K ≠ ⊤ :=
    ((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean (valuationSubring K)).mp hRank).1
  have hND : (valuationSubring K).IsNonDiscrete :=
    (ValuationSubring.isNonDiscrete_iff).mpr ⟨hne, fun _ hg ↦ exists_one_lt_valueGroup_lt p K hg⟩
  exact ⟨hRank, hND⟩

/-- **Perfectoid specialization of Hong's theorem**: in any perfectoid field `K` at `p`, if the
value group of `valuationSubring K` is not divisible, then `valuationSubring K` is
$\emptyset$-definable in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem isZeroDefinable_of_perfectoid_not_isDivisibleValueGroup (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hNotDiv : ¬ (valuationSubring K).IsDivisibleValueGroup) :
    (valuationSubring K).IsZeroDefinable := by
  let _ : HenselianLocalRing (valuationSubring K) := henselianLocalRing_valuationSubring K
  obtain ⟨hRank, hND⟩ := hasRankOne_and_isNonDiscrete_perfectoid p K
  obtain ⟨q, hq_prime, hNotQ⟩ := exists_prime_not_isPDivisibleValueGroup hNotDiv
  rw [ValuationSubring.isZeroDefinable_def]
  exact ⟨hongZeroFormula q,
    hong_zero_definable (valuationSubring K) hRank hND hq_prime.two_le hNotQ⟩

end Papers.arxiv_2605_23466

end
