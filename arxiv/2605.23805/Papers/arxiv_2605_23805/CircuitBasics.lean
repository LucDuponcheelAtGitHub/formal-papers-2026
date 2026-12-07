module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23805.Defs
public import Papers.arxiv_2605_23805.UniformCircuits
import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FAC⁰` Membership of Basic Functions `ℬ₀` and Input Substitution (`arXiv:2605.23805`)

This module proves that every basic function in `ℬ₀` belongs to `FAC⁰`, that every uniform
constant-depth circuit class `InUniformClass B` (`FAC⁰`, `FAC⁰[n]`, `FTC⁰`) is closed under
`ℓ-ODE₁`, and that `FAC⁰[n]` is closed under `ℓ-nODE` for every `n > 1` (Propositions
`prop:2ODE`, `prop:3ODE`, and `prop:nODE` of `arXiv:2605.23805`).

## Main definitions

* `UniformGateExpr.subst0`: substitute a parameterized bit-vector expression into input `0`.
* `alphaExpr`: `FO(≤, BIT)`-uniform expression generating the bit-vector of `alpha u = 2 ^ u - 1`.

## Main results

* `inFAC0_of_isBasicB0`: every basic function in `ℬ₀` belongs to `FAC⁰`.
* `InUniformClass.ode1`: `FAC⁰`, `FAC⁰[n]`, and `FTC⁰` are closed under `ℓ-ODE₁`.
* `inFAC0_of_inACDL`: `ACDL ⊆ FAC⁰`.
* `InFAC0Mod.nODE`: `FAC⁰[n]` is closed under `ℓ-nODE` for every `n > 1` (Propositions
  `prop:2ODE`, `prop:3ODE`, `prop:nODE`).
* `inFAC0Mod_of_inAlgNODE`: `[ℬ₀; ∘, ℓ-ODE₁, ℓ-nODE] ⊆ FAC⁰[n]`.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits.Boolean Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

/-! ### Substituting a parameterized bit-vector into input `0` -/

private theorem fin_append_assoc_comp {α : Type*} {s r k : ℕ}
    (v : Fin s → α) (w : Fin r → α) (a : Fin k → α) :
    Fin.append (Fin.append v w) a ∘ finCongr (Nat.add_assoc s r k).symm =
      Fin.append v (Fin.append w a) := by
  funext i
  simp only [Function.comp_apply, finCongr_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h1 : (Fin.cast (Nat.add_assoc s r k).symm (Fin.castAdd (r + k) j)) =
        Fin.castAdd k (Fin.castAdd r j) := by ext; simp
    rw [h1, Fin.append_left, Fin.append_left, Fin.append_left]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have h1 : (Fin.cast (Nat.add_assoc s r k).symm (Fin.natAdd s (Fin.castAdd k l))) =
          Fin.castAdd k (Fin.natAdd s l) := by ext; simp
      rw [h1, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · have h1 : (Fin.cast (Nat.add_assoc s r k).symm (Fin.natAdd s (Fin.natAdd r l))) =
          Fin.natAdd (s + r) l := by ext; simp; omega
      rw [h1, Fin.append_right, Fin.append_right, Fin.append_right]

/-- Substitute a parameterized bit-vector expression `e0 : UniformGateExpr B p (s + 1)` into
input `0` of `e : UniformGateExpr B (p + 1) r`, preserving inputs `1 .. p`. -/
@[expose] def UniformGateExpr.subst0 {B : GateBasis} {p s : ℕ} :
    {r : ℕ} → UniformGateExpr B (p + 1) r → UniformGateExpr B p (s + 1) →
      UniformGateExpr B p (s + r)
  | _, .input j, e0 =>
    Fin.cases
      (.relabel (fun i : Fin (s + 1) =>
        Fin.lastCases (Fin.natAdd s (0 : Fin 1)) (fun l => Fin.castAdd 1 l) i) e0)
      (fun j' => .relabel (fun _ : Fin 1 => Fin.natAdd s (0 : Fin 1)) (.input j'))
      j
  | _, .foConst φ, _ => .relabel (Fin.natAdd s) (.foConst φ)
  | _, .not e, e0 => .not (e.subst0 e0)
  | _, .or2 e₁ e₂, e0 => .or2 (e₁.subst0 e0) (e₂.subst0 e0)
  | _, .and e, e0 => .and (e.subst0 e0)
  | _, .or e, e0 => .or (e.subst0 e0)
  | r, .modN (k := k) hB e, e0 =>
    .modN hB (.relabel (finCongr (Nat.add_assoc s r k).symm) (e.subst0 e0))
  | r, .maj (k := k) hB e, e0 =>
    .maj hB (.relabel (finCongr (Nat.add_assoc s r k).symm) (e.subst0 e0))
  | _, .relabel f e, e0 =>
    .relabel (Fin.addCases (Fin.castAdd _) (fun i => Fin.natAdd s (f i))) (e.subst0 e0)

private theorem lexRank_fin1 {N : ℕ} (u : Fin 1 → Fin N) : lexRank u = (u 0).val := by
  rw [lexRank_apply, Fin.sum_univ_one]; simp

private theorem xor_eq_false_iff (a b : Bool) : (xor a b = false) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem fin_snoc_append_eq {α : Type*} {s r : ℕ} (v : Fin s → α) (w : Fin r → α)
    (a : α) : Fin.snoc (Fin.append v w) a = Fin.append v (Fin.snoc w a) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    have hl : Fin.last (s.add r) = Fin.natAdd s (Fin.last r) := by ext; simp [Nat.add_eq]
    rw [hl, Fin.append_right, Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have hc : (Fin.castAdd r l).castSucc = Fin.castAdd (r + 1) l := by ext; simp
      rw [hc, Fin.append_left, Fin.append_left]
    · have hc : (Fin.natAdd s l).castSucc = Fin.natAdd s l.castSucc := by ext; simp
      rw [hc, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem eval_input_eq {B : GateBasis} {p : ℕ} (j : Fin p)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin 1 → Fin N) :
    (UniformGateExpr.input (B := B) j).eval N x u = x j (u 0) := rfl

private theorem eval_foConst_eq {B : GateBasis} {p r : ℕ} (φ : emptyOrderedLang.Formula (Fin r))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.foConst (B := B) (p := p) φ).eval N x u = true ↔ foRealize N φ u := by
  classical
  simp

private theorem eval_not_eq {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p r)
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.not e).eval N x u = !e.eval N x u := rfl

private theorem eval_relabel_eq {B : GateBasis} {p r s : ℕ} (f : Fin r → Fin s)
    (e : UniformGateExpr B p r) (N : ℕ) [Fact (2 ≤ N)]
    (x : Fin p → Fin N → Bool) (u : Fin s → Fin N) :
    (UniformGateExpr.relabel f e).eval N x u = e.eval N x (u ∘ f) := rfl

private theorem eval_and_eq_true {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p (r + 1))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.and e).eval N x u = true ↔
      ∀ a : Fin N, e.eval N x (Fin.snoc u a) = true := by
  simp

private theorem eval_or_eq_true {B : GateBasis} {p r : ℕ} (e : UniformGateExpr B p (r + 1))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (u : Fin r → Fin N) :
    (UniformGateExpr.or e).eval N x u = true ↔
      ∃ a : Fin N, e.eval N x (Fin.snoc u a) = true := by
  simp

/-- Exact evaluation semantics of `UniformGateExpr.subst0`. -/
theorem UniformGateExpr.eval_subst0 {B : GateBasis} {p s r : ℕ}
    (e0 : UniformGateExpr B p (s + 1)) (e : UniformGateExpr B (p + 1) r)
    (N : ℕ) [Fact (2 ≤ N)] (y : Fin p → Fin N → Bool) (v : Fin s → Fin N) (w : Fin r → Fin N) :
    (e.subst0 e0).eval N y (Fin.append v w) =
      e.eval N (Fin.cons (fun b => e0.eval N y (Fin.snoc v b)) y) w := by
  induction e with
  | input j =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [subst0, Fin.cases_zero, eval, Fin.cons_zero]
      congr 1
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    · simp only [subst0, Fin.cases_succ, eval, Fin.cons_succ, Function.comp_apply,
        Fin.append_right]
  | foConst φ =>
    simp only [subst0, eval]
    congr 1; congr 1
    funext i; exact Fin.append_right v w i
  | not e ih => simp [subst0, eval, ih]
  | or2 e₁ e₂ ih₁ ih₂ => simp [subst0, eval, ih₁, ih₂]
  | and e ih =>
    simp only [subst0, eval]
    congr 1
    refine propext (forall_congr' fun a => ?_)
    rw [fin_snoc_append_eq, ih]
  | or e ih =>
    simp only [subst0, eval]
    congr 1
    refine propext (exists_congr fun a => ?_)
    rw [fin_snoc_append_eq, ih]
  | modN hB e ih =>
    simp only [subst0, eval]
    congr 1
    funext idx
    rw [fin_append_assoc_comp, ih]
  | maj hB e ih =>
    simp only [subst0, eval]
    congr 1
    funext idx
    rw [fin_append_assoc_comp, ih]
  | relabel f e ih =>
    simp only [subst0, eval]
    have hrel : Fin.append v w ∘ Fin.addCases (Fin.castAdd _) (fun i => Fin.natAdd s (f i)) =
        Fin.append v (w ∘ f) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
        simp [Fin.append_left, Fin.append_right]
    rw [hrel, ih]

/-- `FO(≤, BIT)` expression `alphaExpr B p` whose bit at `(u, b)` is `decide (b < u)`, matching
the bit-vector of `alpha u = 2 ^ u - 1`. -/
@[expose] def alphaExpr (B : GateBasis) (p : ℕ) : UniformGateExpr B p 2 :=
  .foConst (Cslib.Logic.FO.Ordered.le FirstOrder.Language.empty
      (Term.var (1 : Fin 2)) (Term.var (0 : Fin 2)) ⊓
    ((Term.var (Sum.inl (1 : Fin 2)) =' Term.var (Sum.inl (0 : Fin 2)) :
      emptyOrderedLang.Formula (Fin 2)).not))

/-- Evaluation of `alphaExpr`: `true` iff `b < u`, matching `(alpha u.val).testBit b.val`. -/
theorem eval_alphaExpr (B : GateBasis) (p N : ℕ) [Fact (2 ≤ N)]
    (y : Fin p → Fin N → Bool) (u b : Fin N) :
    (alphaExpr B p).eval N y (Fin.snoc (fun _ : Fin 1 => u) b) = (alpha u.val).testBit b.val := by
  classical
  simp only [alphaExpr, UniformGateExpr.eval_foConst]
  have hreal : foRealize N
      (Cslib.Logic.FO.Ordered.le FirstOrder.Language.empty
          (Term.var (1 : Fin 2)) (Term.var (0 : Fin 2)) ⊓
        ((Term.var (Sum.inl (1 : Fin 2)) =' Term.var (Sum.inl (0 : Fin 2)) :
          emptyOrderedLang.Formula (Fin 2)).not))
      (Fin.snoc (fun _ : Fin 1 => u) b) ↔ b.val < u.val := by
    let _ := emptyLangStruct (Fin N)
    simp only [foRealize_iff_realize, Formula.realize_inf, Formula.realize_not, realize_le]
    have hneq : ¬ Formula.Realize
        (Term.var (Sum.inl (1 : Fin 2)) =' Term.var (Sum.inl (0 : Fin 2)) :
          emptyOrderedLang.Formula (Fin 2))
        (Fin.snoc (fun _ : Fin 1 => u) b) ↔ b ≠ u := by
      change ¬ b = u ↔ b ≠ u; rfl
    rw [hneq]
    change (b ≤ u ∧ b ≠ u) ↔ b.val < u.val
    rw [← lt_iff_le_and_ne]
    rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hreal, testBit_alpha, decide_eq_true_iff]

/-! ### Bit-level arithmetic lemmas for `FAC⁰` basic functions -/

private theorem testBit_add_one (a i : ℕ) :
    (a + 1).testBit i = xor (a.testBit i) (decide (∀ j < i, a.testBit j = true)) := by
  induction i generalizing a with
  | zero =>
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.add_mod, h]
  | succ i ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · have hdiv : (2 * k + 1) / 2 = k := by omega
      have hdiv2 : (2 * k) / 2 = k := by omega
      have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
      have hnot : ¬ ∀ j < i + 1, (2 * k).testBit j = true := fun h => by
        have := h 0 (Nat.zero_lt_succ i)
        rw [h0] at this; cases this
      rw [hdiv, hdiv2, decide_eq_false hnot, Bool.xor_false]
    · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      rw [hdiv, hdiv2, ih k]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro hk j hj
        cases j with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_succ, hdiv2]
          exact hk j (Nat.lt_of_succ_lt_succ hj)
      · intro h j hj
        have := h (j + 1) (Nat.succ_lt_succ hj)
        rwa [Nat.testBit_succ, hdiv2] at this

private theorem mod_two_pow_succ_eq (a i : ℕ) :
    a % 2 ^ (i + 1) = a % 2 ^ i + (a.testBit i).toNat * 2 ^ i := by
  have h1 := Nat.div_add_mod a (2 ^ i)
  have hdiv : a / 2 ^ i = 2 * (a / 2 ^ (i + 1)) + (a.testBit i).toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with hm | hm <;> simp [hm] <;> omega
  have hlt : a % 2 ^ i + (a.testBit i).toNat * 2 ^ i < 2 ^ (i + 1) := by
    have hmod := Nat.mod_lt a (Nat.two_pow_pos i)
    rw [Nat.pow_succ]
    cases a.testBit i <;> simp <;> omega
  have heq : a = 2 ^ (i + 1) * (a / 2 ^ (i + 1)) + (a % 2 ^ i + (a.testBit i).toNat * 2 ^ i) := by
    rw [hdiv] at h1
    rw [Nat.pow_succ] at h1 ⊢
    linarith
  conv_lhs => rw [heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem carry_iff_mod (a b i : ℕ) :
    2 ^ i ≤ a % 2 ^ i + b % 2 ^ i ↔
      ∃ j < i, a.testBit j = true ∧ b.testBit j = true ∧
        ∀ k, j < k → k < i → a.testBit k = true ∨ b.testBit k = true := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [mod_two_pow_succ_eq a i, mod_two_pow_succ_eq b i]
    have ha := Nat.mod_lt a (Nat.two_pow_pos i)
    have hb := Nat.mod_lt b (Nat.two_pow_pos i)
    have hpow : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; ring
    have hstep : 2 ^ (i + 1) ≤ (a % 2 ^ i + (a.testBit i).toNat * 2 ^ i) +
        (b % 2 ^ i + (b.testBit i).toNat * 2 ^ i) ↔
        (a.testBit i = true ∧ b.testBit i = true) ∨
        ((a.testBit i = true ∨ b.testBit i = true) ∧ 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i) := by
      cases hta : a.testBit i <;> cases htb : b.testBit i <;> simp <;> omega
    rw [hstep, ih]
    constructor
    · rintro (⟨hai, hbi⟩ | ⟨hor, j, hji, haj, hbj, hmid⟩)
      · exact ⟨i, Nat.lt_succ_self i, hai, hbi, fun k hk1 hk2 => by omega⟩
      · refine ⟨j, Nat.lt_succ_of_lt hji, haj, hbj, fun k hk1 hk2 => ?_⟩
        by_cases hki : k = i
        · subst hki; exact hor
        · exact hmid k hk1 (by omega)
    · rintro ⟨j, hj, haj, hbj, hmid⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl ⟨haj, hbj⟩
      · right
        refine ⟨hmid i (by omega) (Nat.lt_succ_self i), j, by omega, haj, hbj,
          fun k hk1 hk2 => hmid k hk1 (Nat.lt_succ_of_lt hk2)⟩

theorem testBit_add_eq (a b i : ℕ) :
    (a + b).testBit i =
      xor (xor (a.testBit i) (b.testBit i)) (decide (2 ^ i ≤ a % 2 ^ i + b % 2 ^ i)) := by
  have ha := Nat.div_add_mod a (2 ^ i)
  have hb := Nat.div_add_mod b (2 ^ i)
  have hma := Nat.mod_lt a (Nat.two_pow_pos i)
  have hmb := Nat.mod_lt b (Nat.two_pow_pos i)
  have hdiv : (a + b) / 2 ^ i = a / 2 ^ i + b / 2 ^ i +
      if 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i then 1 else 0 := by
    have hsum : a + b = 2 ^ i * (a / 2 ^ i + b / 2 ^ i) + (a % 2 ^ i + b % 2 ^ i) := by linarith
    rw [hsum, Nat.mul_add_div (Nat.two_pow_pos i)]
    split_ifs with hc
    · have h1 : (a % 2 ^ i + b % 2 ^ i) / 2 ^ i = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      omega
    · have h0 : (a % 2 ^ i + b % 2 ^ i) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, hdiv]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h2 | h2 <;>
    by_cases hc : 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i <;>
    simp [h1, h2, hc] <;> omega

private theorem borrow_iff_mod (a b i : ℕ) :
    a % 2 ^ i < b % 2 ^ i ↔
      ∃ j < i, a.testBit j = false ∧ b.testBit j = true ∧
        ∀ k, j < k → k < i → a.testBit k = b.testBit k := by
  induction i with
  | zero => simp [Nat.mod_one]
  | succ i ih =>
    rw [mod_two_pow_succ_eq a i, mod_two_pow_succ_eq b i]
    have ha := Nat.mod_lt a (Nat.two_pow_pos i)
    have hb := Nat.mod_lt b (Nat.two_pow_pos i)
    have hstep : a % 2 ^ i + (a.testBit i).toNat * 2 ^ i <
        b % 2 ^ i + (b.testBit i).toNat * 2 ^ i ↔
        (a.testBit i = false ∧ b.testBit i = true) ∨
        (a.testBit i = b.testBit i ∧ a % 2 ^ i < b % 2 ^ i) := by
      cases hta : a.testBit i <;> cases htb : b.testBit i <;> simp <;> omega
    rw [hstep, ih]
    constructor
    · rintro (⟨hai, hbi⟩ | ⟨heq, j, hji, haj, hbj, hmid⟩)
      · exact ⟨i, Nat.lt_succ_self i, hai, hbi, fun k hk1 hk2 => by omega⟩
      · refine ⟨j, Nat.lt_succ_of_lt hji, haj, hbj, fun k hk1 hk2 => ?_⟩
        by_cases hki : k = i
        · subst hki; exact heq
        · exact hmid k hk1 (by omega)
    · rintro ⟨j, hj, haj, hbj, hmid⟩
      by_cases hji : j = i
      · subst hji; exact Or.inl ⟨haj, hbj⟩
      · right
        refine ⟨hmid i (by omega) (Nat.lt_succ_self i), j, by omega, haj, hbj,
          fun k hk1 hk2 => hmid k hk1 (Nat.lt_succ_of_lt hk2)⟩

private theorem testBit_sub_eq {a b : ℕ} (hba : b ≤ a) (i : ℕ) :
    (a - b).testBit i =
      xor (xor (a.testBit i) (b.testBit i)) (decide (a % 2 ^ i < b % 2 ^ i)) := by
  have ha := Nat.div_add_mod a (2 ^ i)
  have hb := Nat.div_add_mod b (2 ^ i)
  have hma := Nat.mod_lt a (Nat.two_pow_pos i)
  have hmb := Nat.mod_lt b (Nat.two_pow_pos i)
  have hdiv : (a - b) / 2 ^ i = a / 2 ^ i - b / 2 ^ i -
      if a % 2 ^ i < b % 2 ^ i then 1 else 0 := by
    have hqle : b / 2 ^ i ≤ a / 2 ^ i := Nat.div_le_div_right hba
    split_ifs with hlt
    · have hqlt : b / 2 ^ i < a / 2 ^ i := by
        by_contra hge
        have heq : a / 2 ^ i = b / 2 ^ i := by omega
        rw [heq] at ha; omega
      have heq : a - b = 2 ^ i * (a / 2 ^ i - b / 2 ^ i - 1) + (2 ^ i + a % 2 ^ i - b % 2 ^ i) := by
        have h1 : 2 ^ i * (a / 2 ^ i - b / 2 ^ i - 1) + 2 ^ i * (b / 2 ^ i) + 2 ^ i =
            2 ^ i * (a / 2 ^ i) := by
          have : (a / 2 ^ i - b / 2 ^ i - 1) + b / 2 ^ i + 1 = a / 2 ^ i := by omega
          calc _ = 2 ^ i * ((a / 2 ^ i - b / 2 ^ i - 1) + b / 2 ^ i + 1) := by ring
            _ = 2 ^ i * (a / 2 ^ i) := by rw [this]
        omega
      have hrem : (2 ^ i + a % 2 ^ i - b % 2 ^ i) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [heq, Nat.mul_add_div (Nat.two_pow_pos i), hrem, add_zero]
    · have heq : a - b = 2 ^ i * (a / 2 ^ i - b / 2 ^ i) + (a % 2 ^ i - b % 2 ^ i) := by
        have h1 : 2 ^ i * (a / 2 ^ i - b / 2 ^ i) + 2 ^ i * (b / 2 ^ i) =
            2 ^ i * (a / 2 ^ i) := by
          rw [← mul_add, Nat.sub_add_cancel hqle]
        omega
      have hrem : (a % 2 ^ i - b % 2 ^ i) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      rw [heq, Nat.mul_add_div (Nat.two_pow_pos i), hrem, add_zero, Nat.sub_zero]
  have hqle : b / 2 ^ i ≤ a / 2 ^ i := Nat.div_le_div_right hba
  have hqlt_of : a % 2 ^ i < b % 2 ^ i → b / 2 ^ i < a / 2 ^ i := fun hlt => by
    by_contra hge
    have heq : a / 2 ^ i = b / 2 ^ i := by omega
    rw [heq] at ha; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, hdiv]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h2 | h2 <;>
    by_cases hc : a % 2 ^ i < b % 2 ^ i
  · have := hqlt_of hc; simp [h1, h2, hc]; omega
  · simp [h1, h2, hc]; omega
  · have := hqlt_of hc; simp [h1, h2, hc]; omega
  · simp [h1, h2, hc]; omega
  · have := hqlt_of hc; simp [h1, h2, hc]; omega
  · simp [h1, h2, hc]; omega
  · have := hqlt_of hc; simp [h1, h2, hc]; omega
  · simp [h1, h2, hc]; omega

theorem isHighestBit_iff {x N : ℕ} (hx : x < 2 ^ N) (h : Fin N) :
    (x.testBit h.val = true ∧ ∀ b : Fin N, h < b → x.testBit b.val = false) ↔
      len x = h.val + 1 := by
  constructor
  · rintro ⟨hh, hall⟩
    have hge : 2 ^ h.val ≤ x := by
      by_contra hlt
      have := Nat.testBit_lt_two_pow (not_le.mp hlt)
      rw [hh] at this; cases this
    have hlt : x < 2 ^ (h.val + 1) := by
      by_contra hge2
      have hlen : h.val + 1 < len x := by
        have := len_le_iff_lt_two_pow.not.mpr hge2; omega
      have hmsb : len x - 1 < N := by
        have := len_le_iff_lt_two_pow.mpr hx; omega
      have hxne : x ≠ 0 := fun h0 => by
        rw [h0] at hge; exact absurd hge (not_le.mpr (Nat.two_pow_pos _))
      have htb := testBit_len_sub_one hxne
      have hfl := hall ⟨len x - 1, hmsb⟩ (by change h.val < len x - 1; omega)
      rw [htb] at hfl; cases hfl
    have h1 := len_le_iff_lt_two_pow.mpr hlt
    have h2 : h.val < len x := by
      by_contra hle
      have := lt_two_pow_len x
      have : 2 ^ len x ≤ 2 ^ h.val := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  · intro hlen
    have hne : x ≠ 0 := by intro h0; rw [h0, len_zero] at hlen; omega
    refine ⟨?_, fun b hb => ?_⟩
    · have := testBit_len_sub_one hne
      rwa [hlen, Nat.add_sub_cancel] at this
    · have hlt : x < 2 ^ b.val :=
        (lt_two_pow_len x).trans_le (Nat.pow_le_pow_right (by omega) (by rw [hlen]; exact hb))
      exact Nat.testBit_lt_two_pow hlt

/-! ### All 10 basic functions `ℬ₀` belong to `FAC⁰` -/

/-- Constant `0` belongs to `FAC⁰`. -/
theorem inFAC0_zero (p : ℕ) : InFAC0 (fun _ : Fin p → ℕ => 0) :=
  ⟨1, .constFalse .ac0 p 1, Nat.zero_lt_one, fun N _ _ _ =>
    ⟨Nat.two_pow_pos _, fun _ => by simp⟩⟩

/-- Constant `1` belongs to `FAC⁰`. -/
theorem inFAC0_one (p : ℕ) : InFAC0 (fun _ : Fin p → ℕ => 1) := by
  obtain ⟨φ, hφ⟩ := IsFODefinable.natEq (r := 1) 0 0
  refine ⟨1, .foConst φ, Nat.zero_lt_one, fun N _ _ _ => ?_⟩
  have hN : 2 ≤ N := Fact.out
  refine ⟨by have h2 : 2 ≤ 2 ^ N := by
               simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ N)
             simpa using lt_of_lt_of_le (by omega : 1 < 2) h2,
    fun u => ?_⟩
  classical
  simp only [UniformGateExpr.eval_foConst, lexRank_fin1]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hφ N u]
  rcases Nat.eq_zero_or_pos (u 0).val with h0 | hpos
  · simp [h0]
  · have hlt : 1 < 2 ^ (u 0).val := by
      have : 2 ^ 1 ≤ 2 ^ (u 0).val := Nat.pow_le_pow_right (by omega) hpos
      omega
    simp [Nat.testBit_lt_two_pow hlt, hpos.ne']

/-- Coordinate projection `π^p_i` belongs to `FAC⁰`. -/
theorem inFAC0_proj {p : ℕ} (i : Fin p) : InFAC0 (fun x : Fin p → ℕ => x i) :=
  ⟨1, .input i, Nat.zero_lt_one, fun N _ x hx =>
    ⟨by simpa using hx i, fun u => by simp [lexRank_fin1]⟩⟩

/-- Sign function `sgNat` belongs to `FAC⁰`. -/
theorem inFAC0_sg : InFAC0 (fun x : Fin 1 → ℕ => sgNat (x 0)) := by
  obtain ⟨φ0, hφ0⟩ := IsFODefinable.natEq (r := 1) 0 0
  let e : UniformGateExpr .ac0 1 1 :=
    .and2 (.foConst φ0) (.or (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0)))
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hlt : sgNat (x 0) < 2 ^ (N ^ 1) := by
    have h1 : sgNat (x 0) ≤ 1 := sgNat_le_one _
    have h2 : 2 ≤ 2 ^ N := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ N); simpa using this
    simpa using lt_of_le_of_lt h1 h2
  refine ⟨hlt, fun u => ?_⟩
  classical
  rw [Bool.eq_iff_iff, lexRank_fin1]
  simp only [e, UniformGateExpr.eval_and2, Bool.and_eq_true, eval_foConst_eq, eval_or_eq_true,
    eval_relabel_eq, eval_input_eq, Function.comp_apply, hφ0 N u]
  have hne : (∃ a : Fin N, (x 0).testBit ((Fin.snoc u a : Fin 2 → Fin N) 1).val = true) ↔
      x 0 ≠ 0 := by
    have hsn : ∀ a : Fin N, (Fin.snoc u a : Fin 2 → Fin N) 1 = a := fun _ => rfl
    simp only [hsn]
    constructor
    · rintro ⟨a, ha⟩ h0; simp [h0] at ha
    · intro hne
      have hlen : len (x 0) - 1 < N := by
        have := len_le_iff_lt_two_pow.mpr (hx 0); have := len_pos_of_ne_zero hne; omega
      exact ⟨⟨len (x 0) - 1, hlen⟩, testBit_len_sub_one hne⟩
  rw [hne]
  rcases Nat.eq_zero_or_pos (x 0) with hx0 | hxpos
  · simp [hx0, sgNat_eq_ite]
  · simp only [sgNat_eq_ite, hxpos, ↓reduceIte, ne_eq, hxpos.ne', not_false_eq_true, and_true]
    rcases Nat.eq_zero_or_pos (u 0).val with hu0 | hupos
    · simp [hu0]
    · have : 1 < 2 ^ (u 0).val := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hupos; omega
      simp [Nat.testBit_lt_two_pow this, hupos.ne']

private theorem eval_foConst_eq_false {B : GateBasis} {p r : ℕ}
    (φ : emptyOrderedLang.Formula (Fin r))
    (N : ℕ) [Fact (2 ≤ N)] (x : Fin p → Fin N → Bool) (v : Fin r → Fin N) :
    (UniformGateExpr.foConst (B := B) (p := p) φ).eval N x v = false ↔ ¬ foRealize N φ v := by
  rw [← Bool.not_eq_true, eval_foConst_eq]

/-- Binary length `len` belongs to `FAC⁰`. -/
theorem inFAC0_len : InFAC0 (fun x : Fin 1 → ℕ => len (x 0)) := by
  -- `φ_inc (u, h)` holds iff `(h + 1).testBit u = true`.
  have hinc : IsFODefinable (r := 2) (fun _ _ v => (v 1).val.succ.testBit (v 0).val = true) := by
    have hbit : IsFODefinable (r := 2) (fun _ _ v => (v 1).val.testBit (v 0).val = true) :=
      IsFODefinable.bit 1 0
    have hcarry : IsFODefinable (r := 2) (fun N _ v =>
        ∀ j : Fin N, j < v 0 → (v 1).val.testBit j.val = true) :=
      ((IsFODefinable.lt (r := 3) 2 0).imp (IsFODefinable.bit (r := 3) 1 2)).forall_fin.of_iff
        (fun _ _ _ => by simp [Fin.snoc])
    refine ((hbit.and hcarry.not).or (hbit.not.and hcarry)).of_iff fun N _ v => ?_
    rw [Nat.succ_eq_add_one, testBit_add_one]
    have hiff : (∀ j : Fin N, j < v 0 → (v 1).val.testBit j.val = true) ↔
        ∀ j < (v 0).val, (v 1).val.testBit j = true :=
      ⟨fun h j hj => h ⟨j, hj.trans (v 0).isLt⟩ hj, fun h j hj => h j.val hj⟩
    rw [hiff]
    cases (v 1).val.testBit (v 0).val <;>
      by_cases hc : ∀ j < (v 0).val, (v 1).val.testBit j = true <;> simp [hc]
  obtain ⟨φinc, hφinc⟩ := hinc
  obtain ⟨φlt, hφlt⟩ := IsFODefinable.lt (r := 3) 1 2
  -- Highest bit `h` of `x 0`: `x[h] ∧ ∀ b, h < b → ¬x[b]`.
  let isHigh : UniformGateExpr .ac0 1 2 :=
    .and2 (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0))
      (.and (.imp2 (.foConst φlt) (.not (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 0)))))
  let e : UniformGateExpr .ac0 1 1 := .or (.and2 isHigh (.foConst φinc))
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hltN : len (x 0) < 2 ^ (N ^ 1) := by
    have h1 : len (x 0) ≤ N := len_le_iff_lt_two_pow.mpr (hx 0)
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    simpa using lt_of_le_of_lt h1 h2
  refine ⟨hltN, fun u => ?_⟩
  classical
  rw [Bool.eq_iff_iff, lexRank_fin1]
  simp only [e, isHigh, eval_or_eq_true, UniformGateExpr.eval_and2, Bool.and_eq_true,
    eval_and_eq_true, UniformGateExpr.eval_imp2, Bool.or_eq_true, eval_not_eq, eval_relabel_eq,
    eval_input_eq, Bool.not_eq_true', eval_foConst_eq, eval_foConst_eq_false, ← imp_iff_not_or,
    Function.comp_apply, hφlt, hφinc]
  have h1 : ∀ h : Fin N, (Fin.snoc u h : Fin 2 → Fin N) 1 = h := fun _ => rfl
  have h0 : ∀ h : Fin N, (Fin.snoc u h : Fin 2 → Fin N) 0 = u 0 := fun _ => rfl
  have h2 : ∀ h b : Fin N, (Fin.snoc (Fin.snoc u h) b : Fin 3 → Fin N) 1 = h := fun _ _ => rfl
  have h3 : ∀ h b : Fin N, (Fin.snoc (Fin.snoc u h) b : Fin 3 → Fin N) 2 = b := fun _ _ => rfl
  have heq_ex : (∃ h : Fin N,
      ((x 0).testBit h.val = true ∧
        ∀ b : Fin N, h < b → (x 0).testBit b.val = false) ∧
      (h.val + 1).testBit (u 0).val = true) ↔
      ∃ h : Fin N, len (x 0) = h.val + 1 ∧ (h.val + 1).testBit (u 0).val = true := by
    refine exists_congr fun h => and_congr_left fun _ => isHighestBit_iff (hx 0) h
  simp only [h1, h0, h2, h3, Nat.succ_eq_add_one]
  rw [heq_ex]
  constructor
  · intro htb
    have hne : x 0 ≠ 0 := by intro h0; simp [h0] at htb
    have hpos := len_pos_of_ne_zero hne
    have hle := len_le_iff_lt_two_pow.mpr (hx 0)
    refine ⟨⟨len (x 0) - 1, by omega⟩, (Nat.sub_add_cancel hpos).symm, ?_⟩
    simpa [Nat.sub_add_cancel hpos] using htb
  · rintro ⟨h, hlen, htb⟩
    rwa [hlen]

/-- Binary addition `x 0 + x 1` belongs to `FAC⁰`. -/
theorem inFAC0_add : InFAC0 (fun x : Fin 2 → ℕ => x 0 + x 1) := by
  obtain ⟨φlt0, hφlt0⟩ := IsFODefinable.lt (r := 2) 1 0
  obtain ⟨φmid, hφmid⟩ :=
    ((IsFODefinable.lt (r := 3) 1 2).and (IsFODefinable.lt (r := 3) 2 0))
  obtain ⟨φz0, hφz0⟩ := IsFODefinable.natEq (r := 2) 0 0
  obtain ⟨φo0, hφo0⟩ := IsFODefinable.natEq (r := 2) 1 0
  obtain ⟨φz1, hφz1⟩ := IsFODefinable.natEq (r := 2) 0 1
  obtain ⟨φltN, hφltN⟩ := IsFODefinable.lt (r := 3) 1 2
  -- Carry into position `i : Fin N` (`carryIn : UniformGateExpr .ac0 2 1`).
  let carryIn : UniformGateExpr .ac0 2 1 :=
    .or (.and2 (.foConst φlt0)
      (.and2 (.and2 (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0))
                    (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 1)))
        (.and (.imp2 (.foConst φmid)
          (.or2 (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 0))
                (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 1)))))))
  -- Carry out of position `N` (`carryTop : UniformGateExpr .ac0 2 1`, ignores its coordinate).
  let carryTop : UniformGateExpr .ac0 2 1 :=
    .or (.and2 (.and2 (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0))
                      (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 1)))
      (.and (.imp2 (.foConst φltN)
        (.or2 (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 0))
              (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 1))))))
  let lowBit : UniformGateExpr .ac0 2 1 :=
    .xor2 (.xor2 (.input 0) (.input 1)) carryIn
  let e : UniformGateExpr .ac0 2 2 :=
    .or2 (.and2 (.foConst φz0) (.relabel (fun _ : Fin 1 => (1 : Fin 2)) lowBit))
      (.and2 (.and2 (.foConst φo0) (.foConst φz1))
        (.relabel (fun _ : Fin 1 => (1 : Fin 2)) carryTop))
  refine ⟨2, e, by omega, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hsum_lt : x 0 + x 1 < 2 ^ (N ^ 2) := by
    have h1 : x 0 + x 1 < 2 ^ (N + 1) := by rw [Nat.pow_succ]; linarith [hx 0, hx 1]
    have h2 : N + 1 ≤ N ^ 2 := by nlinarith
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h2)
  refine ⟨hsum_lt, fun u => ?_⟩
  classical
  have hcarryIn : ∀ i : Fin N,
      carryIn.eval N (fun j b => (x j).testBit b.val) (fun _ => i) =
        decide (2 ^ i.val ≤ x 0 % 2 ^ i.val + x 1 % 2 ^ i.val) := by
    intro i
    simp only [carryIn, UniformGateExpr.eval_or, UniformGateExpr.eval_and,
      UniformGateExpr.eval_and2, UniformGateExpr.eval_imp2, UniformGateExpr.eval_or2,
      UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel, UniformGateExpr.eval_input]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, carry_iff_mod]
    simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← imp_iff_not_or, hφlt0, hφmid, Fin.snoc]
    constructor
    · rintro ⟨j, hji, ⟨h0, h1⟩, hall⟩
      exact ⟨j.val, hji, h0, h1, fun k hk1 hk2 =>
        hall ⟨k, hk2.trans i.isLt⟩ ⟨hk1, hk2⟩⟩
    · rintro ⟨j, hji, h0, h1, hall⟩
      exact ⟨⟨j, hji.trans i.isLt⟩, hji, ⟨h0, h1⟩, fun k ⟨hk1, hk2⟩ => hall k.val hk1 hk2⟩
  have hcarryTop : ∀ v : Fin N,
      carryTop.eval N (fun j b => (x j).testBit b.val) (fun _ => v) =
        decide (2 ^ N ≤ x 0 % 2 ^ N + x 1 % 2 ^ N) := by
    intro v
    simp only [carryTop, UniformGateExpr.eval_or, UniformGateExpr.eval_and,
      UniformGateExpr.eval_and2, UniformGateExpr.eval_imp2, UniformGateExpr.eval_or2,
      UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel, UniformGateExpr.eval_input]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, carry_iff_mod]
    simp only [Bool.and_eq_true, decide_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, ← imp_iff_not_or, hφltN, Fin.snoc]
    constructor
    · rintro ⟨j, ⟨h0, h1⟩, hall⟩
      exact ⟨j.val, j.isLt, h0, h1, fun k hk1 hk2 => hall ⟨k, hk2⟩ hk1⟩
    · rintro ⟨j, hjN, h0, h1, hall⟩
      exact ⟨⟨j, hjN⟩, ⟨h0, h1⟩, fun k hk => hall k.val hk k.isLt⟩
  have hrank : lexRank u = (u 0).val * N + (u 1).val := by
    rw [lexRank_apply, Fin.sum_univ_two]; simp
  simp only [e, UniformGateExpr.eval_or2, UniformGateExpr.eval_and2,
    UniformGateExpr.eval_foConst, UniformGateExpr.eval_relabel, hφz0, hφo0, hφz1]
  by_cases hu0 : (u 0).val = 0
  · have hr : lexRank u = (u 1).val := by rw [hrank, hu0, zero_mul, zero_add]
    rw [hr, decide_eq_true hu0, Bool.true_and, decide_eq_false (by omega : (u 0).val ≠ 1),
      Bool.false_and, Bool.false_and, Bool.or_false]
    simp only [lowBit, UniformGateExpr.eval_xor2, UniformGateExpr.eval_input]
    change (x 0 + x 1).testBit (u 1).val =
      xor (xor ((x 0).testBit (u 1).val) ((x 1).testBit (u 1).val))
        (carryIn.eval N (fun j b => (x j).testBit b.val) (fun _ => u 1))
    rw [hcarryIn (u 1), testBit_add_eq]
  · by_cases hu1 : (u 0).val = 1 ∧ (u 1).val = 0
    · have hr : lexRank u = N := by rw [hrank, hu1.1, hu1.2, one_mul, add_zero]
      rw [hr, decide_eq_false hu0, Bool.false_and, Bool.false_or, decide_eq_true hu1.1,
        decide_eq_true hu1.2, Bool.true_and, Bool.true_and]
      change (x 0 + x 1).testBit N = carryTop.eval N (fun j b => (x j).testBit b.val) (fun _ => u 1)
      rw [hcarryTop (u 1), testBit_add_eq, Nat.testBit_lt_two_pow (hx 0),
        Nat.testBit_lt_two_pow (hx 1)]
      simp
    · have hgt : N < lexRank u := by
        rw [hrank]
        have : 1 ≤ (u 0).val := Nat.pos_of_ne_zero hu0
        by_cases h1 : (u 0).val = 1
        · have : 1 ≤ (u 1).val := Nat.pos_of_ne_zero (fun h => hu1 ⟨h1, h⟩)
          rw [h1, one_mul]; omega
        · have : 2 ≤ (u 0).val := by omega
          nlinarith
      have hlt2 : x 0 + x 1 < 2 ^ lexRank u := by
        have h1 : x 0 + x 1 < 2 ^ (N + 1) := by rw [Nat.pow_succ]; linarith [hx 0, hx 1]
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hgt)
      rw [Nat.testBit_lt_two_pow hlt2, decide_eq_false hu0, Bool.false_and, Bool.false_or]
      have hfal : (decide ((u 0).val = 1) && decide ((u 1).val = 0)) = false := by
        by_cases h1 : (u 0).val = 1 <;> by_cases h2 : (u 1).val = 0 <;> simp_all
      rw [hfal, Bool.false_and]

/-- Truncated subtraction `x 0 - x 1` belongs to `FAC⁰`. -/
theorem inFAC0_sub : InFAC0 (fun x : Fin 2 → ℕ => x 0 - x 1) := by
  obtain ⟨φlt0, hφlt0⟩ := IsFODefinable.lt (r := 2) 1 0
  obtain ⟨φmid, hφmid⟩ :=
    ((IsFODefinable.lt (r := 3) 1 2).and (IsFODefinable.lt (r := 3) 2 0))
  obtain ⟨φltN, hφltN⟩ := IsFODefinable.lt (r := 3) 1 2
  let eqBit (idx : Fin 3) : UniformGateExpr .ac0 2 3 :=
    .not (.xor2 (.relabel (fun _ : Fin 1 => idx) (.input 0))
                (.relabel (fun _ : Fin 1 => idx) (.input 1)))
  let borrowIn : UniformGateExpr .ac0 2 1 :=
    .or (.and2 (.foConst φlt0)
      (.and2 (.and2 (.not (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0)))
                    (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 1)))
        (.and (.imp2 (.foConst φmid) (eqBit 2)))))
  let isLt : UniformGateExpr .ac0 2 1 :=
    .or (.and2 (.and2 (.not (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0)))
                      (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 1)))
      (.and (.imp2 (.foConst φltN) (eqBit 2))))
  let e : UniformGateExpr .ac0 2 1 :=
    .and2 (.not isLt) (.xor2 (.xor2 (.input 0) (.input 1)) borrowIn)
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  refine ⟨by simpa using (Nat.sub_le (x 0) (x 1)).trans_lt (hx 0), fun u => ?_⟩
  classical
  have hborrow : borrowIn.eval N (fun j b => (x j).testBit b.val) u =
      decide (x 0 % 2 ^ (u 0).val < x 1 % 2 ^ (u 0).val) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, borrow_iff_mod]
    simp only [borrowIn, eqBit, eval_or_eq_true, UniformGateExpr.eval_and2, Bool.and_eq_true,
      eval_and_eq_true, UniformGateExpr.eval_imp2, Bool.or_eq_true, UniformGateExpr.eval_xor2,
      eval_not_eq, eval_relabel_eq, eval_input_eq, Bool.not_eq_true', eval_foConst_eq,
      eval_foConst_eq_false, ← imp_iff_not_or, xor_eq_false_iff, Function.comp_apply, hφlt0, hφmid]
    have hs1 : ∀ j : Fin N, (Fin.snoc u j : Fin 2 → Fin N) 1 = j := fun _ => rfl
    have hs0 : ∀ j : Fin N, (Fin.snoc u j : Fin 2 → Fin N) 0 = u 0 := fun _ => rfl
    have hs20 : ∀ j k : Fin N, (Fin.snoc (Fin.snoc u j) k : Fin 3 → Fin N) 0 = u 0 := fun _ _ => rfl
    have hs21 : ∀ j k : Fin N, (Fin.snoc (Fin.snoc u j) k : Fin 3 → Fin N) 1 = j := fun _ _ => rfl
    have hs22 : ∀ j k : Fin N, (Fin.snoc (Fin.snoc u j) k : Fin 3 → Fin N) 2 = k := fun _ _ => rfl
    simp only [hs1, hs0, hs20, hs21, hs22]
    constructor
    · rintro ⟨j, hji, ⟨h0, h1⟩, hall⟩
      exact ⟨j.val, hji, h0, h1, fun k hk1 hk2 => hall ⟨k, hk2.trans (u 0).isLt⟩ ⟨hk1, hk2⟩⟩
    · rintro ⟨j, hji, h0, h1, hall⟩
      exact ⟨⟨j, hji.trans (u 0).isLt⟩, hji, ⟨h0, h1⟩, fun k ⟨hk1, hk2⟩ => hall k.val hk1 hk2⟩
  have hlt : isLt.eval N (fun j b => (x j).testBit b.val) u = decide (x 0 < x 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have hmod : x 0 % 2 ^ N < x 1 % 2 ^ N ↔ x 0 < x 1 := by
      rw [Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hx 1)]
    rw [← hmod, borrow_iff_mod]
    simp only [isLt, eqBit, eval_or_eq_true, UniformGateExpr.eval_and2, Bool.and_eq_true,
      eval_and_eq_true, UniformGateExpr.eval_imp2, Bool.or_eq_true, UniformGateExpr.eval_xor2,
      eval_not_eq, eval_relabel_eq, eval_input_eq, Bool.not_eq_true', eval_foConst_eq_false,
      ← imp_iff_not_or, xor_eq_false_iff, Function.comp_apply, hφltN]
    have hs1 : ∀ j : Fin N, (Fin.snoc u j : Fin 2 → Fin N) 1 = j := fun _ => rfl
    have hs21 : ∀ j k : Fin N, (Fin.snoc (Fin.snoc u j) k : Fin 3 → Fin N) 1 = j := fun _ _ => rfl
    have hs22 : ∀ j k : Fin N, (Fin.snoc (Fin.snoc u j) k : Fin 3 → Fin N) 2 = k := fun _ _ => rfl
    simp only [hs1, hs21, hs22]
    constructor
    · rintro ⟨j, ⟨h0, h1⟩, hall⟩
      exact ⟨j.val, j.isLt, h0, h1, fun k hk1 hk2 => hall ⟨k, hk2⟩ hk1⟩
    · rintro ⟨j, hjN, h0, h1, hall⟩
      exact ⟨⟨j, hjN⟩, ⟨h0, h1⟩, fun k hk => hall k.val hk k.isLt⟩
  simp only [e, UniformGateExpr.eval_and2, UniformGateExpr.eval_not, UniformGateExpr.eval_xor2,
    UniformGateExpr.eval_input, lexRank_fin1, hlt, hborrow]
  by_cases hle : x 1 ≤ x 0
  · rw [decide_eq_false (not_lt.mpr hle), Bool.not_false, Bool.true_and, testBit_sub_eq hle]
  · have hsub : x 0 - x 1 = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hle))
    rw [hsub, decide_eq_true (not_le.mp hle), Bool.not_true, Bool.false_and, Nat.zero_testBit]

/-- Division by `2` (`x 0 / 2`) belongs to `FAC⁰`. -/
theorem inFAC0_div2 : InFAC0 (fun x : Fin 1 → ℕ => x 0 / 2) := by
  have hsucc : IsFODefinable (r := 2) (fun _ _ v => (v 0).val + 1 = (v 1).val) := by
    have h1 := ((IsFODefinable.natEq (r := 3) 1 2).and (IsFODefinable.add (r :=
      3) 0 2 1)).exists_fin
    refine h1.of_iff fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have h0 : ∀ a : Fin N, (Fin.snoc v a : Fin 3 → Fin N) 0 = v 0 := fun _ => rfl
    have h1' : ∀ a : Fin N, (Fin.snoc v a : Fin 3 → Fin N) 1 = v 1 := fun _ => rfl
    have h2 : ∀ a : Fin N, (Fin.snoc v a : Fin 3 → Fin N) 2 = a := fun _ => rfl
    simp only [h0, h1', h2]
    constructor
    · rintro ⟨a, ha1, hadd⟩; omega
    · intro h; exact ⟨⟨1, by omega⟩, rfl, h⟩
  obtain ⟨φsucc, hφsucc⟩ := hsucc
  let e : UniformGateExpr .ac0 1 1 :=
    .or (.and2 (.foConst φsucc) (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 0)))
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  refine ⟨by simpa using (Nat.div_le_self (x 0) 2).trans_lt (hx 0), fun u => ?_⟩
  classical
  rw [Bool.eq_iff_iff, lexRank_fin1, ← Nat.testBit_succ]
  simp only [e, eval_or_eq_true, UniformGateExpr.eval_and2, Bool.and_eq_true,
    eval_foConst_eq, eval_relabel_eq, eval_input_eq, Function.comp_apply, hφsucc]
  have hs0 : ∀ v : Fin N, (Fin.snoc u v : Fin 2 → Fin N) 0 = u 0 := fun _ => rfl
  have hs1 : ∀ v : Fin N, (Fin.snoc u v : Fin 2 → Fin N) 1 = v := fun _ => rfl
  simp only [hs0, hs1]
  constructor
  · intro htb
    have hlt : (u 0).val + 1 < N := by
      by_contra hge
      have h1 : x 0 < 2 ^ ((u 0).val + 1) :=
        (hx 0).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
    exact ⟨⟨(u 0).val + 1, hlt⟩, rfl, htb⟩
  · rintro ⟨v, hv, htb⟩; rwa [Nat.succ_eq_add_one, hv]

/-- Buss's smash function `smash (x 0) (x 1) = 2 ^ (len (x 0) * len (x 1))` belongs to `FAC⁰`. -/
theorem inFAC0_smash : InFAC0 (fun x : Fin 2 → ℕ => smash (x 0) (x 1)) := by
  obtain ⟨φlt, hφlt⟩ := IsFODefinable.lt (r := 5) 3 4
  -- `FO(≤, BIT)` on `Fin (N ^ 3)`: `r = (h0 + 1) * (h1 + 1)`.
  have hprod : IsFODefinable (r := 5) (fun N _ (v : Fin 5 → Fin N) =>
      lexRank (fun i : Fin 3 => v ⟨i.val, by omega⟩) = ((v 3).val + 1) * ((v 4).val + 1)) := by
    have hmul3 : IsFODefinable (r := 3) (fun _ _ (w : Fin 3 → Fin _) =>
        (w 0).val = ((w 1).val + 1) * ((w 2).val + 1)) := by
      have h := (((IsFODefinable.natEq (r := 6) 1 5).and
        (IsFODefinable.add (r := 6) 1 5 3)).and
        ((IsFODefinable.add (r := 6) 2 5 4).and
          (IsFODefinable.mul (r := 6) 3 4 0))).exists_fin.exists_fin.exists_fin
      refine h.of_iff fun M _ w => ?_
      have hM : 2 ≤ M := Fact.out
      have hsn : ∀ (a b c : Fin M),
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 0 = w 0 ∧
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 1 = w 1 ∧
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 2 = w 2 ∧
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 3 = a ∧
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 4 = b ∧
          (Fin.snoc (Fin.snoc (Fin.snoc w a) b) c : Fin 6 → Fin M) 5 = c := fun a b c =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      constructor
      · rintro ⟨a, b, c, ⟨hc1, ha⟩, hb, hmul⟩
        obtain ⟨hs0, hs1, s2, s3, s4, s5⟩ := hsn a b c
        rw [s5] at hc1; rw [hs1, s5, s3] at ha; rw [s2, s5, s4] at hb; rw [s3, s4, hs0] at hmul
        rw [← hmul, ← ha, ← hb, hc1]
      · intro heq
        have hw1 : (w 1).val + 1 < M := by
          have := (w 0).isLt
          have : 1 ≤ (w 2).val + 1 := Nat.succ_pos _
          nlinarith
        have hw2 : (w 2).val + 1 < M := by
          have := (w 0).isLt
          have : 1 ≤ (w 1).val + 1 := Nat.succ_pos _
          nlinarith
        refine ⟨⟨(w 1).val + 1, hw1⟩, ⟨(w 2).val + 1, hw2⟩, ⟨1, by omega⟩, ?_⟩
        obtain ⟨hs0, hs1, s2, s3, s4, s5⟩ :=
          hsn ⟨(w 1).val + 1, hw1⟩ ⟨(w 2).val + 1, hw2⟩ ⟨1, by omega⟩
        rw [hs0, hs1, s2, s3, s4, s5]
        exact ⟨⟨rfl, rfl⟩, rfl, heq.symm⟩
    have hpb := hmul3.pullbackPow (k := 3) (by omega)
    have hzero : IsFODefinable (r := 6) (fun _ _ (v : Fin 6 → Fin _) => (v 5).val = 0) :=
      IsFODefinable.natEq 0 5
    let mapIdx : Fin (3 * 3) → Fin 6 := fun idx =>
      match finProdFinEquiv.symm idx with
      | (0, 0) => 0
      | (0, 1) => 1
      | (0, 2) => 2
      | (1, 0) => 5
      | (1, 1) => 5
      | (1, 2) => 3
      | (2, 0) => 5
      | (2, 1) => 5
      | (2, 2) => 4
    refine ((hzero.and (hpb.relabel mapIdx)).exists_fin).of_iff fun N _ v => ?_
    have hN : 2 ≤ N := Fact.out
    have h3 : ∀ z : Fin N, (Fin.snoc v z : Fin 6 → Fin N) 3 = v 3 := fun _ => rfl
    have h4 : ∀ z : Fin N, (Fin.snoc v z : Fin 6 → Fin N) 4 = v 4 := fun _ => rfl
    have h5 : ∀ z : Fin N, (Fin.snoc v z : Fin 6 → Fin N) 5 = z := fun _ => rfl
    constructor
    · rintro ⟨z, hz, heq⟩
      rw [h5 z] at hz
      have h0 : lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (0, j))) =
          lexRank (fun i : Fin 3 => v ⟨i.val, by omega⟩) := by
        congr 1; funext j; fin_cases j <;> rfl
      have h1 : lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (1, j))) =
          (v 3).val := by
        rw [lexRank_apply, Fin.sum_univ_three]
        simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, h5, h3, hz]
        simp
      have h2 : lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (2, j))) =
          (v 4).val := by
        rw [lexRank_apply, Fin.sum_univ_three]
        simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, h5, h4, hz]
        simp
      change lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (0, j))) =
        (lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (1, j))) + 1) *
        (lexRank (fun j : Fin 3 => (Fin.snoc v z ∘ mapIdx) (finProdFinEquiv (2, j))) + 1) at heq
      rwa [h0, h1, h2] at heq
    · intro heq
      refine ⟨⟨0, by omega⟩, rfl, ?_⟩
      change lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (0, j))) =
        (lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (1, j))) + 1) *
        (lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (2, j))) + 1)
      have h0 : lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (0, j))) =
          lexRank (fun i : Fin 3 => v ⟨i.val, by omega⟩) := by
        congr 1; funext j; fin_cases j <;> rfl
      have h1 : lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (1, j))) = (v 3).val := by
        rw [lexRank_apply, Fin.sum_univ_three]
        simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, h5, h3]
        simp
      have h2 : lexRank (fun j : Fin 3 =>
          (Fin.snoc v ⟨0, by omega⟩ ∘ mapIdx) (finProdFinEquiv (2, j))) = (v 4).val := by
        rw [lexRank_apply, Fin.sum_univ_three]
        simp only [Function.comp_apply, mapIdx, Equiv.symm_apply_apply, h5, h4]
        simp
      rwa [h0, h1, h2]
  obtain ⟨φprod, hφprod⟩ := hprod
  obtain ⟨φz0, hφz0⟩ := IsFODefinable.natEq (r := 3) 0 0
  obtain ⟨φz1, hφz1⟩ := IsFODefinable.natEq (r := 3) 0 1
  obtain ⟨φz2, hφz2⟩ := IsFODefinable.natEq (r := 3) 0 2
  obtain ⟨φlt5, hφlt5⟩ := IsFODefinable.lt (r := 6) 3 5
  obtain ⟨φlt6, hφlt6⟩ := IsFODefinable.lt (r := 6) 4 5
  let isRankZero : UniformGateExpr .ac0 2 3 :=
    .and2 (.foConst φz0) (.and2 (.foConst φz1) (.foConst φz2))
  let isZero0 : UniformGateExpr .ac0 2 3 :=
    .and (.not (.relabel (fun _ : Fin 1 => (3 : Fin 4)) (.input 0)))
  let isZero1 : UniformGateExpr .ac0 2 3 :=
    .and (.not (.relabel (fun _ : Fin 1 => (3 : Fin 4)) (.input 1)))
  let isHigh0 : UniformGateExpr .ac0 2 5 :=
    .and2 (.relabel (fun _ : Fin 1 => (3 : Fin 5)) (.input 0))
      (.and (.imp2 (.foConst φlt5) (.not (.relabel (fun _ : Fin 1 => (5 : Fin 6)) (.input 0)))))
  let isHigh1 : UniformGateExpr .ac0 2 5 :=
    .and2 (.relabel (fun _ : Fin 1 => (4 : Fin 5)) (.input 1))
      (.and (.imp2 (.foConst φlt6) (.not (.relabel (fun _ : Fin 1 => (5 : Fin 6)) (.input 1)))))
  let posBranch : UniformGateExpr .ac0 2 3 :=
    .or (.or (.and2 (.and2 isHigh0 isHigh1) (.foConst φprod)))
  let e : UniformGateExpr .ac0 2 3 :=
    .or2 (.and2 (.or2 isZero0 isZero1) isRankZero) posBranch
  refine ⟨3, e, by omega, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  have hlen0 : len (x 0) ≤ N := len_le_iff_lt_two_pow.mpr (hx 0)
  have hlen1 : len (x 1) ≤ N := len_le_iff_lt_two_pow.mpr (hx 1)
  have hexp_lt : len (x 0) * len (x 1) < N ^ 3 := by
    have h1 : len (x 0) * len (x 1) ≤ N * N := Nat.mul_le_mul hlen0 hlen1
    have h2 : N * N < N ^ 3 := by
      have : N ^ 3 = N * (N * N) := by ring
      have : 0 < N * N := by positivity
      nlinarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨by simpa [smash_eq_pow] using Nat.pow_lt_pow_right (by omega : 1 < 2) hexp_lt,
    fun u => ?_⟩
  classical
  have hzero0 : isZero0.eval N (fun j b => (x j).testBit b.val) u = decide (x 0 = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [isZero0, eval_and_eq_true, eval_not_eq, eval_relabel_eq, eval_input_eq,
      Bool.not_eq_true', Function.comp_apply]
    have hsn : ∀ a : Fin N, (Fin.snoc u a : Fin 4 → Fin N) 3 = a := fun _ => rfl
    simp only [hsn]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < N
      · exact hall ⟨i, hi⟩
      · exact Nat.testBit_lt_two_pow ((hx 0).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro h0 a; simp [h0]
  have hzero1 : isZero1.eval N (fun j b => (x j).testBit b.val) u = decide (x 1 = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [isZero1, eval_and_eq_true, eval_not_eq, eval_relabel_eq, eval_input_eq,
      Bool.not_eq_true', Function.comp_apply]
    have hsn : ∀ a : Fin N, (Fin.snoc u a : Fin 4 → Fin N) 3 = a := fun _ => rfl
    simp only [hsn]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < N
      · exact hall ⟨i, hi⟩
      · exact Nat.testBit_lt_two_pow ((hx 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    · intro h1 a; simp [h1]
  have hrz : isRankZero.eval N (fun j b => (x j).testBit b.val) u = decide (lexRank u = 0) := by
    simp only [isRankZero, UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
      hφz0, hφz1, hφz2]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
      decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, lexRank_apply, Fin.sum_univ_three]
    simp only [Fin.val_rev, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    constructor
    · rintro ⟨h0, h1, h2⟩; simp [h0, h1, h2]
    · rintro ⟨⟨h0 | hN0, h1 | hN0⟩, h2⟩ <;> first | exact ⟨h0, h1, h2⟩ | omega
  have hpos : posBranch.eval N (fun j b => (x j).testBit b.val) u =
      decide (x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ lexRank u = len (x 0) * len (x 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [posBranch, isHigh0, isHigh1, eval_or_eq_true, UniformGateExpr.eval_and2,
      Bool.and_eq_true, eval_and_eq_true, UniformGateExpr.eval_imp2, Bool.or_eq_true,
      eval_not_eq, eval_relabel_eq, eval_input_eq, Bool.not_eq_true', eval_foConst_eq,
      eval_foConst_eq_false, ← imp_iff_not_or, Function.comp_apply, hφlt5, hφlt6, hφprod]
    have hs3 : ∀ h0 h1 : Fin N, (Fin.snoc (Fin.snoc u h0) h1 : Fin 5 → Fin N) 3 = h0 :=
      fun _ _ => rfl
    have hs4 : ∀ h0 h1 : Fin N, (Fin.snoc (Fin.snoc u h0) h1 : Fin 5 → Fin N) 4 = h1 :=
      fun _ _ => rfl
    have ha3 : ∀ h0 h1 a : Fin N,
        (Fin.snoc (Fin.snoc (Fin.snoc u h0) h1) a : Fin 6 → Fin N) 3 = h0 := fun _ _ _ => rfl
    have ha4 : ∀ h0 h1 a : Fin N,
        (Fin.snoc (Fin.snoc (Fin.snoc u h0) h1) a : Fin 6 → Fin N) 4 = h1 := fun _ _ _ => rfl
    have ha5 : ∀ h0 h1 a : Fin N,
        (Fin.snoc (Fin.snoc (Fin.snoc u h0) h1) a : Fin 6 → Fin N) 5 = a := fun _ _ _ => rfl
    have hlex : ∀ h0 h1 : Fin N,
        lexRank (fun i : Fin 3 => (Fin.snoc (Fin.snoc u h0) h1 : Fin 5 → Fin N) ⟨i.val, by omega⟩) =
          lexRank u := fun h0 h1 => by congr 1; funext i; fin_cases i <;> rfl
    simp only [hs3, hs4, ha3, ha4, ha5, hlex]
    constructor
    · rintro ⟨h0, h1, ⟨⟨hb0, hall0⟩, ⟨hb1, hall1⟩⟩, heq⟩
      have hl0 : len (x 0) = h0.val + 1 := (isHighestBit_iff (hx 0) h0).mp ⟨hb0, hall0⟩
      have hl1 : len (x 1) = h1.val + 1 := (isHighestBit_iff (hx 1) h1).mp ⟨hb1, hall1⟩
      have hx0 : x 0 ≠ 0 := by intro hz; rw [hz, len_zero] at hl0; omega
      have hx1 : x 1 ≠ 0 := by intro hz; rw [hz, len_zero] at hl1; omega
      exact ⟨hx0, hx1, by rw [hl0, hl1]; exact heq⟩
    · rintro ⟨hx0, hx1, heq⟩
      have hp0 := len_pos_of_ne_zero hx0
      have hp1 := len_pos_of_ne_zero hx1
      refine ⟨⟨len (x 0) - 1, by omega⟩, ⟨len (x 1) - 1, by omega⟩, ?_, ?_⟩
      · exact ⟨(isHighestBit_iff (hx 0) ⟨len (x 0) - 1, by omega⟩).mpr (by dsimp only; omega),
               (isHighestBit_iff (hx 1) ⟨len (x 1) - 1, by omega⟩).mpr (by dsimp only; omega)⟩
      · dsimp only
        rw [Nat.sub_add_cancel hp0, Nat.sub_add_cancel hp1]
        exact heq
  simp only [e, UniformGateExpr.eval_or2, UniformGateExpr.eval_and2, hzero0, hzero1, hrz, hpos,
    smash_eq_pow, Nat.testBit_two_pow]
  rw [Bool.eq_iff_iff]
  by_cases hx0 : x 0 = 0
  · simp [hx0, eq_comm]
  · by_cases hx1 : x 1 = 0
    · simp [hx1, eq_comm]
    · simp [hx0, hx1, eq_comm]

/-- Bit extraction `bit (x 0) (x 1)` belongs to `FAC⁰`. -/
theorem inFAC0_bit : InFAC0 (fun x : Fin 2 → ℕ => bit (x 0) (x 1)) := by
  obtain ⟨φz0, hφz0⟩ := IsFODefinable.natEq (r := 1) 0 0
  obtain ⟨φbit, hφbit⟩ := IsFODefinable.bit (r := 3) 1 2
  -- `isEqIdx (u, j)` holds iff `x 0 = j.val`.
  let isEqIdx : UniformGateExpr .ac0 2 2 :=
    .and (.not (.xor2 (.relabel (fun _ : Fin 1 => (2 : Fin 3)) (.input 0)) (.foConst φbit)))
  let e : UniformGateExpr .ac0 2 1 :=
    .and2 (.foConst φz0)
      (.or (.and2 isEqIdx (.relabel (fun _ : Fin 1 => (1 : Fin 2)) (.input 1))))
  refine ⟨1, e, Nat.zero_lt_one, fun N _ x hx => ?_⟩
  have hN : 2 ≤ N := Fact.out
  refine ⟨by have : bit (x 0) (x 1) ≤ 1 := bit_le_one _ _
             have : 2 ≤ 2 ^ N := by
               have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ N); simpa using this
             simpa using lt_of_le_of_lt ‹bit (x 0) (x 1) ≤ 1› this, fun u => ?_⟩
  classical
  rw [Bool.eq_iff_iff, lexRank_fin1]
  simp only [e, isEqIdx, UniformGateExpr.eval_and2, Bool.and_eq_true, eval_foConst_eq,
    eval_or_eq_true, eval_and_eq_true, UniformGateExpr.eval_xor2, eval_not_eq, eval_relabel_eq,
    eval_input_eq, Bool.not_eq_true', xor_eq_false_iff, Function.comp_apply, hφz0 N u]
  have hs1 : ∀ j : Fin N, (Fin.snoc u j : Fin 2 → Fin N) 1 = j := fun _ => rfl
  have hs21 : ∀ j b : Fin N, (Fin.snoc (Fin.snoc u j) b : Fin 3 → Fin N) 1 = j := fun _ _ => rfl
  have hs22 : ∀ j b : Fin N, (Fin.snoc (Fin.snoc u j) b : Fin 3 → Fin N) 2 = b := fun _ _ => rfl
  have hfb : ∀ j b : Fin N,
      (UniformGateExpr.foConst (B := .ac0) (p := 2) φbit).eval N (fun j b => (x j).testBit b.val)
        (Fin.snoc (Fin.snoc u j) b) = j.val.testBit b.val := fun j b => by
    rw [Bool.eq_iff_iff, eval_foConst_eq, hφbit]
    dsimp only
    rw [hs21, hs22]
  simp only [hs1, hs22, hfb]
  have heq_ex : (∃ j : Fin N,
      (∀ b : Fin N, (x 0).testBit b.val = j.val.testBit b.val) ∧
        (x 1).testBit j.val = true) ↔ (x 1).testBit (x 0) = true := by
    constructor
    · rintro ⟨j, hall, htb⟩
      have hxj : x 0 = j.val := by
        apply Nat.eq_of_testBit_eq
        intro b
        by_cases hb : b < N
        · exact hall ⟨b, hb⟩
        · have h1 : x 0 < 2 ^ b :=
            (hx 0).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          have h2 : j.val < 2 ^ b :=
            (j.isLt.trans Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
      rwa [hxj]
    · intro htb
      have hxlt : x 0 < N := by
        by_contra hge
        have h1 : x 1 < 2 ^ (x 0) :=
          (hx 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow h1] at htb; cases htb
      exact ⟨⟨x 0, hxlt⟩, fun _ => rfl, htb⟩
  rw [heq_ex]
  simp only [bit]
  cases htb : (x 1).testBit (x 0)
  · simp
  · simp only [Bool.toNat_true, and_true]
    rcases Nat.eq_zero_or_pos (u 0).val with h0 | hpos
    · simp [h0]
    · have : 1 < 2 ^ (u 0).val := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos; omega
      simp [Nat.testBit_lt_two_pow this, hpos.ne']

/-- Every basic function in `ℬ₀` belongs to `FAC⁰`. -/
theorem inFAC0_of_isBasicB0 {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : IsBasicB0 f) : InFAC0 f := by
  cases hf with
  | zero p => exact inFAC0_zero p
  | one p => exact inFAC0_one p
  | proj i => exact inFAC0_proj i
  | sg => exact inFAC0_sg
  | len => exact inFAC0_len
  | add => exact inFAC0_add
  | sub => exact inFAC0_sub
  | div2 => exact inFAC0_div2
  | smash => exact inFAC0_smash
  | bit => exact inFAC0_bit

/-- Every constant function `fun _ => c` belongs to `FAC⁰`. -/
theorem inFAC0_const (p c : ℕ) : InFAC0 (fun _ : Fin p → ℕ => c) := by
  induction c with
  | zero => exact inFAC0_zero p
  | succ c ih =>
    have hcomp := InUniformClass.comp inFAC0_add
      (hs := ![fun _ : Fin p → ℕ => c, fun _ : Fin p → ℕ => 1])
      (fun j => Fin.cases ih (fun j' => by rw [Subsingleton.elim j' 0]; exact inFAC0_one p) j)
    simpa using hcomp


end Papers.arxiv_2605_23805
