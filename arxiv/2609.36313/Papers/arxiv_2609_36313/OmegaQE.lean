module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Stability.DefinableClosure

import PaperLib.ModelTheory.LinearOrder.AtomicDNF
import PaperLib.ModelTheory.LinearOrder.IntervalWitness

/-!
# Quantifier Elimination, Interdefinability, and Minimality for $(\omega, \le)$

This module formalizes the first part of Section 4 of Grzegorz Jagiella, *On canonicity of
almost linear minimal orders* (`arXiv:2609.36313v2`), proving quantifier elimination for
$(\mathbb{N}, \le, \mathrm{succ}, 0)$, interdefinability with $(\mathbb{N}, \le)$, and
minimality of $(\mathbb{N}, \le)$ and $(\mathbb{N}, <)$ under standard Lean axioms.

## Main declarations

- `OmegaOrderSuccZeroFunc`, `omegaOrderSuccZero`, `omegaOrderSuccZeroStructure`: the first-order
  signature $(\le, \mathrm{succ}, 0)$ and its canonical structure on `ℕ`.
- `omegaZeroTerm`, `omegaSuccTerm`, `omegaAddConstTerm`, `omegaNumeralTerm`,
  `omegaTerm_realize_cases`: term constructors in `omegaOrderSuccZero` and term normal form on
  `ℕ`.
- `hasQuantifierElimination_omegaOrderSuccZero`,
  `hasQuantifierElimination_completeTheory_omegaOrderSuccZero`: structure-level and
  complete-theory quantifier elimination for $(\mathbb{N}, \le, \mathrm{succ}, 0)$.
- `definableFun_succ_order`, `definable₁_zero_order`, `definable_order_iff_omegaOrderSuccZero`,
  `definable_order_iff_isQFDefinable_omegaOrderSuccZero`: $\emptyset$-definability of
  $\mathrm{succ}$ and $0$ in $(\mathbb{N}, \le)$ and coincidence of $(\mathbb{N}, \le)$-
  definability with quantifier-free definability in $(\mathbb{N}, \le, \mathrm{succ}, 0)$.
- `isMinimal_natOrder`, `isMinimal_natStrictOrder`: minimality of $(\mathbb{N}, \le)$ and
  $(\mathbb{N}, <)$.

## Source correspondence

- Section 4 (`minimal2.tex:408-414`):
  - Quantifier elimination for $(\omega, \le, \mathrm{succ}, 0)$ (Fact 4.1, `minimal2.tex:411-413`):
    `omegaOrderSuccZero`, `omegaOrderSuccZeroStructure`,
    `hasQuantifierElimination_omegaOrderSuccZero`,
    `hasQuantifierElimination_completeTheory_omegaOrderSuccZero`.
  - Definability of $\mathrm{succ}$ and minimality of $(\omega, \le)$ (`minimal2.tex:410-414`):
    `definableFun_succ_order`, `definable₁_zero_order`,
    `definable_order_iff_omegaOrderSuccZero`,
    `definable_order_iff_isQFDefinable_omegaOrderSuccZero`, `isMinimal_natOrder`,
    `isMinimal_natStrictOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula

universe u v w

/-- Function symbols of `omegaOrderSuccZero`: a constant `zero` of arity `0` and a unary
function symbol `succ` of arity `1`. -/
inductive OmegaOrderSuccZeroFunc : ℕ → Type
  /-- Constant symbol representing `0`. -/
  | zero : OmegaOrderSuccZeroFunc 0
  /-- Unary function symbol representing `succ`. -/
  | succ : OmegaOrderSuccZeroFunc 1
  deriving DecidableEq

/-- The first-order language $(\le, \mathrm{succ}, 0)$ with binary relation `orderRel.le`, unary
function `succ`, and constant `zero`. -/
@[expose]
def omegaOrderSuccZero : Language :=
  ⟨OmegaOrderSuccZeroFunc, orderRel⟩

/-- Definitional expansion of `omegaOrderSuccZero`. -/
lemma omegaOrderSuccZero_def :
    omegaOrderSuccZero = ⟨OmegaOrderSuccZeroFunc, orderRel⟩ := rfl

/-- `omegaOrderSuccZero` is an ordered language with `leSymb := orderRel.le`. -/
instance instIsOrderedOmegaOrderSuccZero : IsOrdered omegaOrderSuccZero :=
  ⟨.le⟩

/-- Every relation symbol of `omegaOrderSuccZero` has arity `2` and equals `leSymb`. -/
theorem omegaOrderSuccZero_rel_eq_leSymb :
    ∀ ⦃k : ℕ⦄ (R : omegaOrderSuccZero.Relations k),
      k = 2 ∧ HEq R (leSymb : omegaOrderSuccZero.Relations 2)
  | 2, .le => ⟨rfl, HEq.rfl⟩

/-- The constant term `0` in `omegaOrderSuccZero`. -/
@[expose]
def omegaZeroTerm {β : Type w} : omegaOrderSuccZero.Term β :=
  Term.func OmegaOrderSuccZeroFunc.zero Fin.elim0

/-- Definitional expansion of `omegaZeroTerm`. -/
lemma omegaZeroTerm_def {β : Type w} :
    (omegaZeroTerm : omegaOrderSuccZero.Term β) =
      Term.func OmegaOrderSuccZeroFunc.zero Fin.elim0 := rfl

/-- Applies the unary function symbol `succ` to a term in `omegaOrderSuccZero`. -/
@[expose]
def omegaSuccTerm {β : Type w} (t : omegaOrderSuccZero.Term β) :
    omegaOrderSuccZero.Term β :=
  Term.func OmegaOrderSuccZeroFunc.succ ![t]

/-- Definitional expansion of `omegaSuccTerm`. -/
lemma omegaSuccTerm_def {β : Type w} (t : omegaOrderSuccZero.Term β) :
    omegaSuccTerm t = Term.func OmegaOrderSuccZeroFunc.succ ![t] := rfl

/-- Iterates `omegaSuccTerm` `k` times on a term `t` in `omegaOrderSuccZero`. -/
@[expose]
def omegaAddConstTerm {β : Type w} (t : omegaOrderSuccZero.Term β) :
    ℕ → omegaOrderSuccZero.Term β
  | 0 => t
  | k + 1 => omegaSuccTerm (omegaAddConstTerm t k)

/-- Adding `0` via `omegaAddConstTerm` returns the original term. -/
@[simp, grind =]
lemma omegaAddConstTerm_zero {β : Type w} (t : omegaOrderSuccZero.Term β) :
    omegaAddConstTerm t 0 = t := rfl

/-- Adding `k + 1` via `omegaAddConstTerm` applies `omegaSuccTerm` to `omegaAddConstTerm t k`. -/
@[simp, grind =]
lemma omegaAddConstTerm_succ {β : Type w} (t : omegaOrderSuccZero.Term β) (k : ℕ) :
    omegaAddConstTerm t (k + 1) = omegaSuccTerm (omegaAddConstTerm t k) := rfl

/-- The numeral term $\mathrm{succ}^k(0)$ in `omegaOrderSuccZero`. -/
@[expose]
def omegaNumeralTerm {β : Type w} (k : ℕ) : omegaOrderSuccZero.Term β :=
  omegaAddConstTerm omegaZeroTerm k

/-- Definitional expansion of `omegaNumeralTerm`. -/
lemma omegaNumeralTerm_def {β : Type w} (k : ℕ) :
    (omegaNumeralTerm k : omegaOrderSuccZero.Term β) = omegaAddConstTerm omegaZeroTerm k := rfl

/-- Canonical `omegaOrderSuccZero`-structure on `ℕ` interpreting `zero` as `0`, `succ` as
`Nat.succ`, and `le` as `(· ≤ ·)`. -/
@[expose, instance_reducible]
def omegaOrderSuccZeroStructure : omegaOrderSuccZero.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, xs => (xs 0) + 1
  RelMap
    | .le, xs => xs 0 ≤ xs 1

section OmegaOrderSuccZeroQE

attribute [local instance] omegaOrderSuccZeroStructure
attribute [local instance] FirstOrder.Language.orderStructure

/-- With `omegaOrderSuccZeroStructure`, `ℕ` is an ordered structure in `omegaOrderSuccZero`. -/
instance instOrderedStructureOmegaOrderSuccZero :
    omegaOrderSuccZero.OrderedStructure ℕ :=
  ⟨fun _ ↦ Iff.rfl⟩

/-- Realizing `omegaZeroTerm` in `ℕ` yields `0`. -/
@[simp, grind =]
theorem realize_omegaZeroTerm {β : Type w} (env : β → ℕ) :
    (omegaZeroTerm : omegaOrderSuccZero.Term β).realize env = 0 := rfl

/-- Realizing `omegaSuccTerm t` in `ℕ` yields `t.realize env + 1`. -/
@[simp, grind =]
theorem realize_omegaSuccTerm {β : Type w} (t : omegaOrderSuccZero.Term β) (env : β → ℕ) :
    (omegaSuccTerm t).realize env = t.realize env + 1 := rfl

/-- Realizing `omegaAddConstTerm t k` in `ℕ` yields `t.realize env + k`. -/
@[simp, grind =]
theorem realize_omegaAddConstTerm {β : Type w} (t : omegaOrderSuccZero.Term β)
    (k : ℕ) (env : β → ℕ) :
    (omegaAddConstTerm t k).realize env = t.realize env + k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [omegaAddConstTerm_succ, realize_omegaSuccTerm, ih]; omega

/-- Realizing `omegaNumeralTerm k` in `ℕ` yields `k`. -/
@[simp, grind =]
theorem realize_omegaNumeralTerm {β : Type w} (k : ℕ) (env : β → ℕ) :
    (omegaNumeralTerm k : omegaOrderSuccZero.Term β).realize env = k := by
  simp [omegaNumeralTerm_def]

private def normTerm {β : Type w} : omegaOrderSuccZero.Term β → ℕ ⊕ (β × ℕ)
  | .var v => Sum.inr (v, 0)
  | .func .zero _ => Sum.inl 0
  | .func .succ ts =>
    match normTerm (ts 0) with
    | Sum.inl k => Sum.inl (k + 1)
    | Sum.inr (v, k) => Sum.inr (v, k + 1)

private def termOfNorm {β : Type w} : ℕ ⊕ (β × ℕ) → omegaOrderSuccZero.Term β
  | Sum.inl k => omegaNumeralTerm k
  | Sum.inr (v, k) => omegaAddConstTerm (Term.var v) k

private lemma realize_termOfNorm {β : Type w} (code : ℕ ⊕ (β × ℕ)) (env : β → ℕ) :
    (termOfNorm code).realize env =
      match code with | Sum.inl k => k | Sum.inr (v, k) => env v + k := by
  rcases code with k | ⟨v, k⟩ <;> simp [termOfNorm]

private lemma realize_normTerm {β : Type w} (t : omegaOrderSuccZero.Term β) (env : β → ℕ) :
    (termOfNorm (normTerm t)).realize env = t.realize env := by
  induction t with
  | var v => simp [normTerm, termOfNorm]
  | @func l f ts ih =>
    rcases f with _ | _
    · rfl
    · have h0 := ih 0
      dsimp only [normTerm]
      rcases h : normTerm (ts 0) with k | ⟨v, k⟩ <;> rw [h] at h0
      · simp only [termOfNorm, realize_omegaNumeralTerm] at h0 ⊢
        change k + 1 = (ts 0).realize env + 1; omega
      · simp only [termOfNorm, realize_omegaAddConstTerm, Term.realize_var] at h0 ⊢
        change env v + (k + 1) = (ts 0).realize env + 1; omega

/-- Every term `t` of `omegaOrderSuccZero` over `β` realizes in `ℕ` either as a constant `k : ℕ`
or as `env v + k` for some variable `v : β` and offset `k : ℕ`. -/
theorem omegaTerm_realize_cases {β : Type w} (t : omegaOrderSuccZero.Term β) :
    (∃ k : ℕ, ∀ env : β → ℕ, t.realize env = k) ∨
    (∃ (v : β) (k : ℕ), ∀ env : β → ℕ, t.realize env = env v + k) := by
  rcases h : normTerm t with k | ⟨v, k⟩
  · exact Or.inl ⟨k, fun env ↦ by rw [← realize_normTerm t env, h, realize_termOfNorm]⟩
  · exact Or.inr ⟨v, k, fun env ↦ by rw [← realize_normTerm t env, h, realize_termOfNorm]⟩

private def splitOmegaTerm {α : Type w} {n : ℕ}
    (t : omegaOrderSuccZero.Term (α ⊕ Fin (n + 1))) :
    omegaOrderSuccZero.Term (α ⊕ Fin n) ⊕ ℕ :=
  match normTerm t with
  | Sum.inl k => Sum.inl (omegaNumeralTerm k)
  | Sum.inr (w, k) =>
    match splitLastVar w with
    | some w' => Sum.inl (omegaAddConstTerm (Term.var w') k)
    | none => Sum.inr k

private lemma realize_splitOmegaTerm {α : Type w} {n : ℕ}
    (t : omegaOrderSuccZero.Term (α ⊕ Fin (n + 1))) (v : α → ℕ) (xs : Fin n → ℕ) (z : ℕ) :
    t.realize (Sum.elim v (Fin.snoc xs z)) =
      match splitOmegaTerm t with
      | Sum.inl u => u.realize (Sum.elim v xs)
      | Sum.inr a => z + a := by
  rw [← realize_normTerm t]
  dsimp only [splitOmegaTerm]
  rcases h : normTerm t with k | ⟨w, k⟩
  · simp [termOfNorm]
  · rcases hs : splitLastVar w with _ | w'
    · rw [splitLastVar_eq_none_iff] at hs; subst hs; simp [termOfNorm]
    · rw [splitLastVar_eq_some_iff] at hs; subst hs
      simp [termOfNorm, sum_elim_snoc_map_castSucc]

private def IsLeAtom {α : Type w} {n : ℕ} (φ : omegaOrderSuccZero.BoundedFormula α n) : Prop :=
  ∃ s t : omegaOrderSuccZero.Term (α ⊕ Fin n), φ = s.le t

private lemma exists_leAtom_dnf_of_isLiteral {α : Type w} {n : ℕ}
    {δ : omegaOrderSuccZero.BoundedFormula α n} (hδ : δ.IsLiteral) :
    ∃ cs : List (List (omegaOrderSuccZero.BoundedFormula α n)),
      (∀ c ∈ cs, ∀ θ ∈ c, IsLeAtom θ) ∧
      ∀ (v : α → ℕ) (xs : Fin n → ℕ),
        δ.Realize v xs ↔ (listSup (cs.map listInf)).Realize v xs := by
  rcases hδ with hA | ⟨φ, hA, rfl⟩
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨[ [t₁.le t₂, t₂.le t₁] ], by simp [IsLeAtom], fun v xs ↦ ?_⟩
      change t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ↔ _
      simp [Term.realize_le]; omega
    | @rel k R ts =>
      obtain ⟨rfl, hR⟩ := omegaOrderSuccZero_rel_eq_leSymb R; cases hR
      refine ⟨[ [(ts 0).le (ts 1)] ], by simp [IsLeAtom], fun v xs ↦ ?_⟩
      change RelMap (leSymb : omegaOrderSuccZero.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim v xs)) ↔ _
      rw [relMap_leSymb]; simp [Term.realize_le]
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨[ [(omegaSuccTerm t₁).le t₂], [(omegaSuccTerm t₂).le t₁] ],
        by simp [IsLeAtom], fun v xs ↦ ?_⟩
      rw [realize_not]
      change ¬ (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)) ↔ _
      simp [Term.realize_le]
    | @rel k R ts =>
      obtain ⟨rfl, hR⟩ := omegaOrderSuccZero_rel_eq_leSymb R; cases hR
      refine ⟨[ [(omegaSuccTerm (ts 1)).le (ts 0)] ], by simp [IsLeAtom], fun v xs ↦ ?_⟩
      rw [realize_not]
      change ¬ RelMap (leSymb : omegaOrderSuccZero.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim v xs)) ↔ _
      rw [relMap_leSymb]; simp [Term.realize_le]

private lemma le_list_sum_of_mem {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.sum
  | _ :: _, .head _ => Nat.le_add_right _ _
  | _ :: _, .tail _ h => (le_list_sum_of_mem h).trans (Nat.le_add_left _ _)

private lemma exists_nat_lower_upper_list (lower upper : List (ℕ × ℕ)) :
    (∃ z : ℕ, (∀ p ∈ lower, p.1 ≤ z + p.2) ∧ (∀ q ∈ upper, z + q.1 ≤ q.2)) ↔
      (∀ q ∈ upper, q.1 ≤ q.2) ∧
        (∀ p ∈ lower, ∀ q ∈ upper, p.1 + q.1 ≤ q.2 + p.2) := by
  refine ⟨fun ⟨z, hl, hu⟩ ↦ ⟨fun q hq ↦ by have := hu q hq; omega,
    fun p hp q hq ↦ by have := hl p hp; have := hu q hq; omega⟩, fun ⟨hv, hc⟩ ↦ ?_⟩
  rcases upper with _ | ⟨q₀, qs⟩
  · exact ⟨(lower.map Prod.fst).sum, fun p hp ↦ by
      have hle : p.1 ≤ (lower.map Prod.fst).sum := le_list_sum_of_mem (List.mem_map_of_mem hp)
      omega, by simp⟩
  · let diffs : List ℕ := qs.map fun q ↦ q.2 - q.1
    let d₀ : ℕ := q₀.2 - q₀.1
    let z : ℕ := diffs.foldr min d₀
    refine ⟨z, fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · have hmem : z ∈ d₀ :: diffs := List.foldr_min_mem d₀ diffs
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · have hv₀ := hv q₀ List.mem_cons_self
        have hc₀ := hc p hp q₀ List.mem_cons_self
        rw [hEq]; dsimp only [d₀]; omega
      · obtain ⟨q, hq_qs, hEq⟩ := List.mem_map.mp hmem'
        have hvq := hv q (List.mem_cons_of_mem q₀ hq_qs)
        have hcq := hc p hp q (List.mem_cons_of_mem q₀ hq_qs)
        rw [← hEq]; omega
    · have hvq := hv q hq
      rcases List.mem_cons.mp hq with hq_eq | hq_qs
      · have hz : z ≤ d₀ := List.foldr_min_le_of_mem d₀ diffs d₀ List.mem_cons_self
        have hdiff : d₀ = q.2 - q.1 := by rw [hq_eq]
        omega
      · have hz : z ≤ q.2 - q.1 := List.foldr_min_le_of_mem d₀ diffs (q.2 - q.1)
          (List.mem_cons_of_mem d₀ (List.mem_map_of_mem hq_qs))
        omega

private structure OmegaClausePartition (α : Type w) (n : ℕ) where
  lower : List (omegaOrderSuccZero.Term (α ⊕ Fin n) × ℕ)
  upper : List (ℕ × omegaOrderSuccZero.Term (α ⊕ Fin n))
  xFree : List (omegaOrderSuccZero.BoundedFormula α n)

private def classifyLePair {α : Type w} {n : ℕ}
    (s t : omegaOrderSuccZero.Term (α ⊕ Fin (n + 1)))
    (p : OmegaClausePartition α n) : OmegaClausePartition α n :=
  match splitOmegaTerm s, splitOmegaTerm t with
  | Sum.inl u₁, Sum.inl u₂ => { p with xFree := u₁.le u₂ :: p.xFree }
  | Sum.inl u₁, Sum.inr a => { p with lower := (u₁, a) :: p.lower }
  | Sum.inr b, Sum.inl u₂ => { p with upper := (b, u₂) :: p.upper }
  | Sum.inr b, Sum.inr a => if b ≤ a then p else { p with xFree := ⊥ :: p.xFree }

private lemma isQF_xFree_classifyLePair {α : Type w} {n : ℕ}
    (s t : omegaOrderSuccZero.Term (α ⊕ Fin (n + 1)))
    (p : OmegaClausePartition α n) (hp : ∀ φ ∈ p.xFree, φ.IsQF) :
    ∀ φ ∈ (classifyLePair s t p).xFree, φ.IsQF := by
  dsimp only [classifyLePair]
  rcases splitOmegaTerm s with u₁ | b <;> rcases splitOmegaTerm t with u₂ | a
  · intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ'
    exacts [(Relations.isAtomic leSymb ![u₁, u₂]).isQF, hp φ hφ']
  · exact hp
  · exact hp
  · dsimp only; split_ifs
    · exact hp
    · intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ'
      exacts [isQF_bot, hp φ hφ']

private def OmegaClausePartition.RealizeAt {α : Type w} {n : ℕ}
    (p : OmegaClausePartition α n) (v : α → ℕ) (xs : Fin n → ℕ) (z : ℕ) : Prop :=
  (∀ la ∈ p.lower, la.1.realize (Sum.elim v xs) ≤ z + la.2) ∧
    (∀ bu ∈ p.upper, z + bu.1 ≤ bu.2.realize (Sum.elim v xs)) ∧
    (∀ φ ∈ p.xFree, φ.Realize v xs)

private lemma realizeAt_classifyLePair {α : Type w} {n : ℕ}
    (s t : omegaOrderSuccZero.Term (α ⊕ Fin (n + 1)))
    (p : OmegaClausePartition α n) (v : α → ℕ) (xs : Fin n → ℕ) (z : ℕ) :
    (classifyLePair s t p).RealizeAt v xs z ↔
      (s.le t).Realize v (Fin.snoc xs z) ∧ p.RealizeAt v xs z := by
  rw [Term.realize_le, realize_splitOmegaTerm s v xs z, realize_splitOmegaTerm t v xs z]
  dsimp only [classifyLePair, OmegaClausePartition.RealizeAt]
  rcases splitOmegaTerm s with u₁ | b <;> rcases splitOmegaTerm t with u₂ | a
  · simp [Term.realize_le]; tauto
  · simp; tauto
  · simp; tauto
  · dsimp only; split_ifs with hba
    · have : z + b ≤ z + a := by omega
      tauto
    · have hf : ¬ (z + b ≤ z + a) := by omega
      simp [hf]

private lemma elim_ex_leAtom_clause {α : Type w} {n : ℕ}
    (c : List (omegaOrderSuccZero.BoundedFormula α (n + 1)))
    (hc : ∀ θ ∈ c, IsLeAtom θ) :
    ∃ ψ : omegaOrderSuccZero.BoundedFormula α n, ψ.IsQF ∧
      ∀ (v : α → ℕ) (xs : Fin n → ℕ), (listInf c).ex.Realize v xs ↔ ψ.Realize v xs := by
  have hpart : ∃ p : OmegaClausePartition α n, (∀ φ ∈ p.xFree, φ.IsQF) ∧
      ∀ (v : α → ℕ) (xs : Fin n → ℕ) (z : ℕ),
        (listInf c).Realize v (Fin.snoc xs z) ↔ p.RealizeAt v xs z := by
    induction c with
    | nil => exact ⟨⟨[], [], []⟩, by simp, fun _ _ _ ↦ by simp [OmegaClausePartition.RealizeAt]⟩
    | cons θ cs ih =>
      obtain ⟨s, t, rfl⟩ := hc θ List.mem_cons_self
      obtain ⟨p₀, hp₀QF, hp₀Real⟩ := ih (fun δ hδ ↦ hc δ (List.mem_cons_of_mem _ hδ))
      refine ⟨classifyLePair s t p₀, isQF_xFree_classifyLePair s t p₀ hp₀QF, fun v xs z ↦ ?_⟩
      rw [listInf_cons, realize_inf, realizeAt_classifyLePair, hp₀Real]
  obtain ⟨p, hpQF, hpReal⟩ := hpart
  let validForms := p.upper.map fun bu ↦ (omegaNumeralTerm bu.1).le bu.2
  let compatForms := p.lower.flatMap fun la ↦
    p.upper.map fun bu ↦ (omegaAddConstTerm la.1 bu.1).le (omegaAddConstTerm bu.2 la.2)
  let ψ : omegaOrderSuccZero.BoundedFormula α n :=
    listInf validForms ⊓ listInf compatForms ⊓ listInf p.xFree
  have hψQF : ψ.IsQF := ((IsQF.listInf (by
    intro φ hφ; rcases List.mem_map.mp hφ with ⟨bu, _, rfl⟩
    exact (Relations.isAtomic leSymb ![_, _]).isQF)).inf (IsQF.listInf (by
    intro φ hφ; simp only [compatForms, List.mem_flatMap, List.mem_map] at hφ
    rcases hφ with ⟨la, _, bu, _, rfl⟩; exact (Relations.isAtomic leSymb ![_, _]).isQF))).inf
      (IsQF.listInf hpQF)
  refine ⟨ψ, hψQF, fun v xs ↦ ?_⟩
  rw [realize_ex]
  simp_rw [hpReal v xs, OmegaClausePartition.RealizeAt]
  simp only [← and_assoc, exists_and_right]
  have hcore := exists_nat_lower_upper_list
    (p.lower.map fun la ↦ (la.1.realize (Sum.elim v xs), la.2))
    (p.upper.map fun bu ↦ (bu.1, bu.2.realize (Sum.elim v xs)))
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hcore
  rw [hcore]
  have hvalid : (listInf validForms).Realize v xs ↔
      ∀ bu ∈ p.upper, bu.1 ≤ bu.2.realize (Sum.elim v xs) := by
    simp only [validForms, realize_listInf, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Term.realize_le, realize_omegaNumeralTerm]
  have hcompat : (listInf compatForms).Realize v xs ↔
      ∀ la ∈ p.lower, ∀ bu ∈ p.upper,
        la.1.realize (Sum.elim v xs) + bu.1 ≤ bu.2.realize (Sum.elim v xs) + la.2 := by
    simp only [compatForms, realize_listInf, List.mem_flatMap, List.mem_map]
    refine ⟨fun h la hla bu hbu ↦ by
      simpa only [Term.realize_le, realize_omegaAddConstTerm] using h _ ⟨la, hla, bu, hbu, rfl⟩,
      fun h _ ⟨la, hla, bu, hbu, hEq⟩ ↦ hEq ▸ by
        simpa only [Term.realize_le, realize_omegaAddConstTerm] using h la hla bu hbu⟩
  simp only [ψ, realize_inf, hvalid, hcompat, realize_listInf, and_assoc]

private lemma elim_ex_listSup {α : Type w} {n : ℕ}
    {P : omegaOrderSuccZero.BoundedFormula α (n + 1) → Prop}
    (hClause : ∀ c : List (omegaOrderSuccZero.BoundedFormula α (n + 1)), (∀ δ ∈ c, P δ) →
      ∃ ψ : omegaOrderSuccZero.BoundedFormula α n, ψ.IsQF ∧
        ∀ (v : α → ℕ) (xs : Fin n → ℕ), (listInf c).ex.Realize v xs ↔ ψ.Realize v xs)
    (cls : List (List (omegaOrderSuccZero.BoundedFormula α (n + 1))))
    (hcls : ∀ c ∈ cls, ∀ δ ∈ c, P δ) :
    ∃ χ : omegaOrderSuccZero.BoundedFormula α n, χ.IsQF ∧
      ∀ (v : α → ℕ) (xs : Fin n → ℕ),
        (listSup (cls.map listInf)).ex.Realize v xs ↔ χ.Realize v xs := by
  induction cls with
  | nil => exact ⟨⊥, isQF_bot, fun _ _ ↦ by simp⟩
  | cons c cs ih =>
    obtain ⟨ψ₁, hψ₁, h₁⟩ := hClause c (fun δ hδ ↦ hcls c List.mem_cons_self δ hδ)
    obtain ⟨ψ₂, hψ₂, h₂⟩ := ih (fun c' hc' δ hδ ↦ hcls c' (List.mem_cons_of_mem c hc') δ hδ)
    refine ⟨ψ₁ ⊔ ψ₂, hψ₁.sup hψ₂, fun v xs ↦ ?_⟩
    simp only [List.map_cons, listSup_cons, realize_ex, realize_sup, exists_or]
    exact or_congr (by simpa only [realize_ex] using h₁ v xs)
      (by simpa only [realize_ex] using h₂ v xs)

private lemma elim_ex_isQF {α : Type w} {n : ℕ}
    {ψ : omegaOrderSuccZero.BoundedFormula α (n + 1)} (hψ : ψ.IsQF) :
    ∃ χ : omegaOrderSuccZero.BoundedFormula α n, χ.IsQF ∧
      ∀ (v : α → ℕ) (xs : Fin n → ℕ), ψ.ex.Realize v xs ↔ χ.Realize v xs := by
  obtain ⟨lits, hlits, hDNF⟩ :=
    hψ.exists_literal_dnf (T := (∅ : omegaOrderSuccZero.Theory))
  have hLitClause : ∀ l : List (omegaOrderSuccZero.BoundedFormula α (n + 1)),
      (∀ δ ∈ l, δ.IsLiteral) →
      ∃ χ : omegaOrderSuccZero.BoundedFormula α n, χ.IsQF ∧
        ∀ (v : α → ℕ) (xs : Fin n → ℕ), (listInf l).ex.Realize v xs ↔ χ.Realize v xs := by
    intro l hl
    have hD : ∃ cs : List (List (omegaOrderSuccZero.BoundedFormula α (n + 1))),
        (∀ c ∈ cs, ∀ θ ∈ c, IsLeAtom θ) ∧
        ∀ (v : α → ℕ) (xs : Fin (n + 1) → ℕ),
          (listInf l).Realize v xs ↔ (listSup (cs.map listInf)).Realize v xs := by
      induction l with
      | nil => exact ⟨[ [] ], by simp, fun _ _ ↦ by simp⟩
      | cons δ ls ih =>
        obtain ⟨cs₂, hcs₂, hIff₂⟩ := ih (fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ))
        obtain ⟨cs₁, hcs₁, hIff₁⟩ := exists_leAtom_dnf_of_isLiteral (hl δ List.mem_cons_self)
        refine ⟨cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ c₁ ++ c₂, ?_, fun v xs ↦ ?_⟩
        · intro c hc θ hθ; simp only [List.mem_flatMap, List.mem_map] at hc
          rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
          exact (List.mem_append.mp hθ).elim (hcs₁ c₁ hc₁ θ) (hcs₂ c₂ hc₂ θ)
        · rw [listInf_cons, realize_inf, hIff₁, hIff₂, realize_listSup_map_listInf,
            realize_listSup_map_listInf, realize_listSup_map_listInf]
          simp only [List.mem_flatMap, List.mem_map]
          refine ⟨fun ⟨⟨c₁, hc₁, h₁⟩, ⟨c₂, hc₂, h₂⟩⟩ ↦ ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
            fun θ hθ ↦ (List.mem_append.mp hθ).elim (h₁ θ) (h₂ θ)⟩, fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
            hall⟩ ↦ ⟨⟨c₁, hc₁, fun θ hθ ↦ hall θ (List.mem_append_left _ hθ)⟩,
              ⟨c₂, hc₂, fun θ hθ ↦ hall θ (List.mem_append_right _ hθ)⟩⟩⟩
    obtain ⟨cs, hcs, hIff⟩ := hD
    obtain ⟨χ, hχ, hχIff⟩ := elim_ex_listSup elim_ex_leAtom_clause cs hcs
    exact ⟨χ, hχ, fun v xs ↦ by
      rw [realize_ex]
      exact (exists_congr fun z ↦ hIff v (Fin.snoc xs z)).trans
        (by simpa only [realize_ex] using hχIff v xs)⟩
  obtain ⟨χ, hχ, hχIff⟩ := elim_ex_listSup hLitClause lits hlits
  refine ⟨χ, hχ, fun v xs ↦ ?_⟩
  rw [realize_ex]
  exact (exists_congr fun z ↦ BoundedFormula.realize_iff.mp (hDNF.realize_boundedFormula ℕ)).trans
    (by simpa only [realize_ex] using hχIff v xs)

/-- The structure $(\mathbb{N}, \le, \mathrm{succ}, 0)$ admits structure-level quantifier
elimination. -/
theorem hasQuantifierElimination_omegaOrderSuccZero :
    @Structure.HasQuantifierElimination omegaOrderSuccZero ℕ
      omegaOrderSuccZeroStructure := by
  intro α n φ
  refine φ.induction_on_exists_not
    (P := fun {m} θ ↦ ∃ ψ : omegaOrderSuccZero.BoundedFormula α m, ψ.IsQF ∧
      ∀ (v : α → ℕ) (xs : Fin m → ℕ), θ.Realize v xs ↔ ψ.Realize v xs)
    (fun hψ ↦ ⟨_, hψ, fun _ _ ↦ Iff.rfl⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ⟨ψ.not, hψ.not, fun v xs ↦ not_congr (hIff v xs)⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ?_)
    (fun {m} {θ₁ θ₂} hse ↦ ?_)
  · obtain ⟨χ, hχ, hχIff⟩ := elim_ex_isQF hψ
    refine ⟨χ, hχ, fun v xs ↦ ?_⟩
    rw [realize_ex]
    exact (exists_congr fun z ↦ hIff v (Fin.snoc xs z)).trans
      (by simpa only [realize_ex] using hχIff v xs)
  · have hEq : ∀ (v : α → ℕ) (xs : Fin m → ℕ), θ₁.Realize v xs ↔ θ₂.Realize v xs :=
      fun v xs ↦ BoundedFormula.realize_iff.mp (hse.realize_boundedFormula ℕ)
    exact ⟨fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, fun v xs ↦ (hEq v xs).symm.trans (h v xs)⟩,
      fun ⟨ψ, hψ, h⟩ ↦ ⟨ψ, hψ, fun v xs ↦ (hEq v xs).trans (h v xs)⟩⟩

/-- The complete theory of $(\mathbb{N}, \le, \mathrm{succ}, 0)$ admits quantifier elimination. -/
theorem hasQuantifierElimination_completeTheory_omegaOrderSuccZero :
    (@Language.completeTheory omegaOrderSuccZero ℕ
      omegaOrderSuccZeroStructure).HasQuantifierElimination :=
  (@Structure.hasQuantifierElimination_iff_completeTheory omegaOrderSuccZero ℕ
    omegaOrderSuccZeroStructure inferInstance).mp
    hasQuantifierElimination_omegaOrderSuccZero

/-! ### Interdefinability of $(\mathbb{N}, \le)$ and $(\mathbb{N}, \le, \mathrm{succ}, 0)$ -/

/-- The successor function `n ↦ n + 1` on `ℕ` is `∅`-definable in `(ℕ, ≤)` (`Language.order`). -/
theorem definableFun_succ_order :
    @Set.DefinableFun ℕ Language.order (orderStructure ℕ) Unit ∅ (fun v ↦ v () + 1) := by
  rw [Set.empty_definableFun_iff]
  let x : Language.order.Term (Option Unit ⊕ Fin 1) := Term.var (Sum.inl (some ()))
  let y : Language.order.Term (Option Unit ⊕ Fin 1) := Term.var (Sum.inl none)
  let z : Language.order.Term (Option Unit ⊕ Fin 1) := Term.var (Sum.inr 0)
  let x₀ : Language.order.Term (Option Unit ⊕ Fin 0) := Term.var (Sum.inl (some ()))
  let y₀ : Language.order.Term (Option Unit ⊕ Fin 0) := Term.var (Sum.inl none)
  refine ⟨x₀.lt y₀ ⊓ ∼(∃' (x.lt z ⊓ z.lt y)), ?_⟩
  ext w
  simp only [Function.tupleGraph, Set.mem_ofPred_eq, Formula.Realize, realize_inf, realize_not,
    realize_ex, Term.realize_lt, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero,
    Function.comp_apply, x, y, z, x₀, y₀]
  refine ⟨fun heq ↦ ⟨heq ▸ Nat.lt_succ_self _, fun ⟨k, hk1, hk2⟩ ↦ by omega⟩,
    fun ⟨hlt, hno⟩ ↦ ?_⟩
  by_contra hne; exact hno ⟨w (some ()) + 1, by omega, by omega⟩

/-- The singleton `{0}` is `∅`-definable in `(ℕ, ≤)` (`Language.order`). -/
theorem definable₁_zero_order :
    @Set.Definable₁ ℕ ∅ Language.order (orderStructure ℕ) ({0} : Set ℕ) := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  refine ⟨∀' (Term.var (Sum.inl 0) : Language.order.Term (Fin 1 ⊕ Fin 1)).le
    (Term.var (Sum.inr 0)), ?_⟩
  ext v
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Formula.Realize, realize_all,
    Term.realize_le, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
  exact ⟨fun hv _ ↦ by omega, fun h ↦ Nat.eq_zero_of_le_zero (h 0)⟩

private lemma definableFun_omegaTerm_order {β : Type*} (t : omegaOrderSuccZero.Term β) :
    @Set.DefinableFun ℕ Language.order (orderStructure ℕ) β ∅ (fun v ↦ t.realize v) := by
  induction t with
  | var b => exact Language.definableFun_var Language.order b
  | @func l f ts ih =>
    rcases f with _ | _
    · rw [Set.empty_definableFun_iff]
      obtain ⟨φ₀, hφ₀⟩ := Set.empty_definable_iff.mp definable₁_zero_order
      refine ⟨φ₀.relabel (fun _ ↦ none), ?_⟩
      ext w
      have hw := Eq.to_iff (congr_arg ((fun _ : Fin 1 ↦ w none) ∈ ·) hφ₀)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hw
      simp only [Function.tupleGraph, Set.mem_ofPred_eq, Formula.realize_relabel]
      change 0 = w none ↔ φ₀.Realize (fun _ ↦ w none)
      rw [eq_comm]; exact hw
    · exact @Set.DefinableFun.comp ℕ Language.order (orderStructure ℕ) Unit β ∅
        (fun u ↦ u () + 1) _ (fun v _ ↦ (ts 0).realize v) (fun _ ↦ ih 0)
        definableFun_succ_order

private lemma empty_definable_order_of_boundedFormula {α : Type*} [Finite α] :
    ∀ {n : ℕ} (φ : omegaOrderSuccZero.BoundedFormula α n),
      @Set.Definable ℕ ∅ Language.order (orderStructure ℕ) (α ⊕ Fin n)
        {w : α ⊕ Fin n → ℕ | φ.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)}
  | n, .falsum => by
    convert @Set.definable_empty ℕ ∅ Language.order (orderStructure ℕ) (α ⊕ Fin n) using 1
    ext w; exact iff_of_false False.elim id
  | n, .equal t₁ t₂ => by
    convert Set.DefinableFun.ofPred_eq (definableFun_omegaTerm_order t₁)
      (definableFun_omegaTerm_order t₂) using 1
    ext w
    change t₁.realize (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) =
        t₂.realize (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) ↔ t₁.realize w = t₂.realize w
    rw [Sum.elim_comp_inl_inr]
  | n, .rel R ts => by
    obtain ⟨rfl, hR⟩ := omegaOrderSuccZero_rel_eq_leSymb R; cases hR
    have hmap : @Set.DefinableMap ℕ Language.order (orderStructure ℕ) (α ⊕ Fin n) (Fin 2) ∅
        (fun w ↦ ![(ts 0).realize w, (ts 1).realize w]) := fun i ↦ by
      fin_cases i <;> exact definableFun_omegaTerm_order _
    have hle_def : @Set.Definable ℕ ∅ Language.order (orderStructure ℕ) (Fin 2)
        {u : Fin 2 → ℕ | u 0 ≤ u 1} := by
      rw [Set.empty_definable_iff]
      refine ⟨(Term.var (Sum.inl 0)).le (Term.var (Sum.inl 1)), ?_⟩
      ext u; simp [Formula.Realize]
    convert Set.Definable.preimage_map hmap hle_def using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.cons_val_zero, Matrix.cons_val_one]
    change RelMap (leSymb : omegaOrderSuccZero.Relations 2)
      (fun i ↦ (ts i).realize (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr))) ↔ _
    rw [relMap_leSymb, Sum.elim_comp_inl_inr]
  | _, .imp φ₁ φ₂ => by
    convert (empty_definable_order_of_boundedFormula φ₁).compl.union
      (empty_definable_order_of_boundedFormula φ₂) using 1
    ext w; simp [imp_iff_not_or]
  | n, .all φ => by
    let e : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1 := fun p ↦ match p with
      | Sum.inl a => Sum.inl (Sum.inl a)
      | Sum.inr i => if h : (i : ℕ) < n then Sum.inl (Sum.inr ⟨i, h⟩) else Sum.inr 0
    have hall := Set.Definable.forall_of_finite
      (Set.Definable.preimage_comp e (empty_definable_order_of_boundedFormula φ))
    convert hall using 1
    ext w
    simp only [Set.mem_ofPred_eq, realize_all, Set.mem_preimage]
    have harg : ∀ z : ℕ,
        (Sum.elim w (fun _ ↦ z) ∘ e) ∘ Sum.inl = w ∘ Sum.inl ∧
        (Sum.elim w (fun _ ↦ z) ∘ e) ∘ Sum.inr = Fin.snoc (w ∘ Sum.inr) z := fun z ↦
      ⟨rfl, funext fun i ↦ Fin.lastCases (by simp [e]) (fun j ↦ by simp [e, j.isLt]) i⟩
    refine ⟨fun h u ↦ ?_, fun h z ↦ ?_⟩
    · have hz := h (u 0)
      have ⟨h1, h2⟩ := harg (u 0)
      have hu : u = fun _ ↦ u 0 := funext fun i ↦ congrArg u (Subsingleton.elim i 0)
      rwa [hu, h1, h2]
    · have ⟨h1, h2⟩ := harg z
      have hu := h (fun _ ↦ z)
      rwa [h1, h2] at hu

/-- Over any parameter set `A ⊆ ℕ` and finite arity `α`, definability in `(ℕ, ≤)` coincides with
definability in `(ℕ, ≤, succ, 0)`. -/
theorem definable_order_iff_omegaOrderSuccZero {A : Set ℕ} {α : Type*} [Finite α]
    {S : Set (α → ℕ)} :
    @Set.Definable ℕ A Language.order (orderStructure ℕ) α S ↔
      @Set.Definable ℕ A omegaOrderSuccZero omegaOrderSuccZeroStructure α S := by
  refine ⟨fun h ↦ Set.Definable.map_expansion h (orderLHom omegaOrderSuccZero), fun h ↦ ?_⟩
  obtain ⟨A₀, hA₀A, h₀⟩ := Set.definable_iff_finitely_definable.mp h
  have _ : Finite ↥(A₀ : Set ℕ) := A₀.finite_toSet.to_subtype
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp h₀
  have hform' : @Set.Definable ℕ ∅ Language.order (orderStructure ℕ) (↥(A₀ : Set ℕ) ⊕ α)
      {u | φ.Realize u} := by
    convert Set.Definable.preimage_comp (Sum.elim id Fin.elim0)
      (empty_definable_order_of_boundedFormula (α := ↥(A₀ : Set ℕ) ⊕ α) (n := 0) φ) using 1
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Formula.Realize]
    exact Eq.to_iff (congr_arg _ (Subsingleton.elim _ _))
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp hform'
  refine Set.Definable.mono ?_ hA₀A
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨ψ, ?_⟩
  ext v
  have hv := Eq.to_iff (congr_arg (Sum.elim (Subtype.val : ↥(A₀ : Set ℕ) → ℕ) v ∈ ·) hψ)
  simpa only [Set.mem_ofPred_eq] using hv

private lemma isQF_subst {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : α → L.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA => cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

section
universe u' v'

private lemma isQF_onBoundedFormula {L : Language.{u, v}} {L' : Language.{u', v'}}
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (g : L →ᴸ L') :
    (g.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA => cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

end

/-- Parameter-definability in `(ℕ, ≤)` over `Set.univ` coincides with quantifier-free
parameter-definability in `(ℕ, ≤, succ, 0)` over `Set.univ`. -/
theorem definable_order_iff_isQFDefinable_omegaOrderSuccZero {α : Type*} [Finite α]
    {S : Set (α → ℕ)} :
    @Set.Definable ℕ Set.univ Language.order (orderStructure ℕ) α S ↔
      @Set.IsQFDefinable ℕ Set.univ omegaOrderSuccZero omegaOrderSuccZeroStructure α S := by
  rw [definable_order_iff_omegaOrderSuccZero]
  refine ⟨fun h ↦ ?_, Set.IsQFDefinable.definable⟩
  obtain ⟨A₀, -, h₀⟩ := Set.definable_iff_finitely_definable.mp h
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp h₀
  obtain ⟨ψ, hψQF, hIff⟩ := hasQuantifierElimination_omegaOrderSuccZero.exists_isQF φ
  let substConst : ↥(A₀ : Set ℕ) ⊕ α → (omegaOrderSuccZero[[(Set.univ : Set ℕ)]]).Term α :=
    Sum.elim (fun a ↦ (omegaOrderSuccZero.con (⟨a.1, trivial⟩ : ↥(Set.univ : Set ℕ))).term)
      Term.var
  let lhom := omegaOrderSuccZero.lhomWithConstants (Set.univ : Set ℕ)
  let ψ' := (lhom.onFormula ψ).subst substConst
  refine ⟨ψ', isQF_subst (isQF_onBoundedFormula hψQF lhom) substConst, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize]
  refine (hIff (Sum.elim (↑) v) _).trans ?_
  dsimp only [ψ']
  rw [BoundedFormula.realize_subst]
  have hsub : (fun x ↦ (substConst x).realize v) = Sum.elim (↑) v := by
    ext (a | i) <;> simp [substConst]
  rw [hsub]
  exact (lhom.realize_onBoundedFormula ψ).symm

/-! ### Minimality of `(ℕ, ≤)` and `(ℕ, <)` -/

private lemma eventually_const_of_qf_omegaOrderSuccZero {γ : Type*}
    {φ : omegaOrderSuccZero.BoundedFormula (γ ⊕ Unit) 0} (hφ : φ.IsQF) (u : γ → ℕ) :
    ∃ (N : ℕ) (B : Prop), ∀ x ≥ N, φ.Realize (Sum.elim u (fun _ ↦ x)) default ↔ B := by
  have hterm : ∀ t : omegaOrderSuccZero.Term ((γ ⊕ Unit) ⊕ Fin 0),
      (∃ c : ℕ, ∀ x : ℕ, t.realize (Sum.elim (Sum.elim u (fun _ ↦ x)) default) = c) ∨
      (∃ a : ℕ, ∀ x : ℕ, t.realize (Sum.elim (Sum.elim u (fun _ ↦ x)) default) = x + a) := by
    intro t
    rcases omegaTerm_realize_cases t with ⟨k, hk⟩ | ⟨(g | ⟨⟩) | i, k, hk⟩
    · exact Or.inl ⟨k, fun x ↦ hk _⟩
    · exact Or.inl ⟨u g + k, fun x ↦ hk _⟩
    · exact Or.inr ⟨k, fun x ↦ hk _⟩
    · exact Fin.elim0 i
  induction hφ with
  | falsum => exact ⟨0, False, fun _ _ ↦ Iff.rfl⟩
  | @of_isAtomic ψ hA =>
    cases hA with
    | equal t₁ t₂ =>
      rcases hterm t₁ with ⟨c₁, h₁⟩ | ⟨a₁, h₁⟩ <;> rcases hterm t₂ with ⟨c₂, h₂⟩ | ⟨a₂, h₂⟩
      · exact ⟨0, c₁ = c₂, fun x _ ↦ by
          change t₁.realize _ = t₂.realize _ ↔ _; rw [h₁ x, h₂ x]⟩
      · exact ⟨c₁ + 1, False, fun x hx ↦ by
          change t₁.realize _ = t₂.realize _ ↔ _; rw [h₁ x, h₂ x]; exact iff_of_false (by omega) id⟩
      · exact ⟨c₂ + 1, False, fun x hx ↦ by
          change t₁.realize _ = t₂.realize _ ↔ _; rw [h₁ x, h₂ x]; exact iff_of_false (by omega) id⟩
      · exact ⟨0, a₁ = a₂, fun x _ ↦ by
          change t₁.realize _ = t₂.realize _ ↔ _; rw [h₁ x, h₂ x]; omega⟩
    | @rel k R ts =>
      obtain ⟨rfl, hR⟩ := omegaOrderSuccZero_rel_eq_leSymb R; cases hR
      have hrel : ∀ x : ℕ,
          (Relations.boundedFormula leSymb ts).Realize (Sum.elim u (fun _ ↦ x)) default ↔
            (ts 0).realize (Sum.elim (Sum.elim u (fun _ ↦ x)) default) ≤
              (ts 1).realize (Sum.elim (Sum.elim u (fun _ ↦ x)) default) := fun x ↦ by
        change RelMap (leSymb : omegaOrderSuccZero.Relations 2) _ ↔ _; rw [relMap_leSymb]
      rcases hterm (ts 0) with ⟨c₁, h₁⟩ | ⟨a₁, h₁⟩ <;>
        rcases hterm (ts 1) with ⟨c₂, h₂⟩ | ⟨a₂, h₂⟩
      · exact ⟨0, c₁ ≤ c₂, fun x _ ↦ by rw [hrel x, h₁ x, h₂ x]⟩
      · exact ⟨c₁, True, fun x hx ↦ by rw [hrel x, h₁ x, h₂ x]; simp; omega⟩
      · exact ⟨c₂ + 1, False, fun x hx ↦ by rw [hrel x, h₁ x, h₂ x]; simp; omega⟩
      · exact ⟨0, a₁ ≤ a₂, fun x _ ↦ by rw [hrel x, h₁ x, h₂ x]; omega⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨N₁, B₁, h₁⟩ := ih₁; obtain ⟨N₂, B₂, h₂⟩ := ih₂
    exact ⟨max N₁ N₂, B₁ → B₂, fun x hx ↦ by
      rw [realize_imp, h₁ x (le_of_max_le_left hx), h₂ x (le_of_max_le_right hx)]⟩

/-- The ordered structure `(ℕ, ≤)` over `Language.order` is minimal: every parameter-definable
subset of `ℕ` is finite or cofinite. -/
theorem isMinimal_natOrder : @Language.IsMinimal Language.order ℕ (orderStructure ℕ) := by
  refine ⟨inferInstance, fun D hD ↦ ?_⟩
  rw [Set.Definable₁, definable_order_iff_omegaOrderSuccZero] at hD
  obtain ⟨A₀, -, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD₀
  obtain ⟨ψ, hψQF, hIff⟩ := hasQuantifierElimination_omegaOrderSuccZero.exists_isQF φ
  let fMap : ↥(A₀ : Set ℕ) ⊕ Fin 1 → ↥(A₀ : Set ℕ) ⊕ Unit := Sum.map id (fun _ ↦ ())
  let ψu : omegaOrderSuccZero.BoundedFormula (↥(A₀ : Set ℕ) ⊕ Unit) 0 :=
    (ψ.relabel (Sum.inl ∘ fMap)).castLE (Nat.zero_le 0)
  have hψuQF : ψu.IsQF := (BoundedFormula.IsQF.relabel hψQF _).castLE
  obtain ⟨N, B, hNB⟩ := eventually_const_of_qf_omegaOrderSuccZero hψuQF Subtype.val
  have hmem : ∀ x ≥ N, x ∈ D ↔ B := fun x hx ↦ by
    have hxD : x ∈ D ↔ ![x] ∈ Set.ofPred (fun v : Fin 1 → ℕ ↦ φ.Realize (Sum.elim (↑) v)) := by
      simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero] using (congr_arg (![x] ∈ ·) hφ).to_iff
    rw [hxD, Set.mem_ofPred_eq, Formula.Realize]
    refine (hIff (Sum.elim (↑) ![x]) _).trans ?_
    rw [← hNB x hx]
    dsimp only [ψu]
    rw [BoundedFormula.realize_castLE_of_eq rfl, BoundedFormula.realize_relabel]
    refine Eq.to_iff ?_
    congr 1
    · ext (a | i)
      · rfl
      · simp [fMap, Subsingleton.elim i 0]
    · exact Subsingleton.elim _ _
  by_cases hB : B
  · exact Or.inr ((Set.finite_lt_nat N).subset fun x hx ↦ by
      by_contra hge; exact hx ((hmem x (Nat.le_of_not_lt hge)).mpr hB))
  · exact Or.inl ((Set.finite_lt_nat N).subset fun x hx ↦ by
      by_contra hge; exact hB ((hmem x (Nat.le_of_not_lt hge)).mp hx))

/-- The strict-ordered structure `(ℕ, <)` over `Language.strictOrder` is minimal. -/
theorem isMinimal_natStrictOrder :
    @Language.IsMinimal Language.strictOrder ℕ (strictOrderStructure ℕ) := by
  let _ : Language.strictOrder.Structure ℕ := strictOrderStructure ℕ
  refine ⟨inferInstance, fun D hD ↦ ?_⟩
  have hD_ord : @Set.Definable₁ ℕ Set.univ Language.order (orderStructure ℕ) D := by
    obtain ⟨A₀, -, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hD₀
    refine Set.Definable.mono (s := {x : Fin 1 → ℕ | x 0 ∈ D}) ?_ (Set.subset_univ (A₀ : Set ℕ))
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.strictOrderToOrder, ?_⟩
    rw [hφ]; ext v
    simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_strictOrderToOrder]
  exact isMinimal_natOrder.2 D hD_ord

end OmegaOrderSuccZeroQE

end Papers.arxiv_2609_36313
