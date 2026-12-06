module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xuandi Ren, Shaoxuan
   Tang, "Strong Inapproximability for a Promise Rank Problem", arXiv:2605.11545,
   https://arxiv.org/abs/2605.11545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_11545.KhotSaketCorrelation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Free Low-Weight and Exact-Superposition Soundness (Section 3.1–3.2)

This module formalizes Sections 3.1 and 3.2 of Guruswami, Ren, and Tang (`arXiv:2605.11545`):

* Constant-free homogenized false-literal forms `falseLitPoly`, clause polynomials `clausePoly`,
  Booleanity polynomials `boolPoly`, and the degree-$d$ system `homogPolySystem` ($\mathcal{B}$).
* **Theorem 3.4** (`homogPolySystem_completeness`, `homogPolySystem_soundness`): YES instances have
  a satisfying assignment with $a_0 = 1$; NO instances force every degree-$d$ monomial assignment
  satisfying $\mathcal{B}$ to satisfy either $\beta_\sigma = \{\mathbf{0}\}$ or
  $|\beta_\sigma| \ge 2^{d - 3}$.
* **Definition 3.5** (`ConstFreeQuadPoly`, `aggregateAssignment`, `SatisfiesInSuperposition`):
  constant-free quadratic equations over $\mathbb{F}_2$, superposition satisfaction, and aggregate
  assignments.
* The quadratic system `superposQuadSystem` ($\mathcal{Q}$) on variables
  $\{y_S : S \in \mathcal{U}_{n, d}\}$.
* **Theorem 3.7** (`superposQuadSystem_completeness`, `superposQuadSystem_soundness`,
  `superposQuadSystem_soundness_log`): YES instances yield $y_{\{0\}} = 1$; NO instances force the
  aggregate assignment of any $t$ assignments satisfying $\mathcal{Q}$ in superposition to vanish on
  every coordinate $y_S$ ($S \in \mathcal{U}_{n, d}$).
-/

public section

namespace Papers.arxiv_2605_11545

open Finset Submodule Cslib.Logic.PL
open scoped BigOperators

/-! ### 1. Constant-free polynomial system $\mathcal{B}(\varphi, d)$ (Theorem 3.4) -/

/-- Homogenized false-literal linear form $h_\ell(x)$ on $\mathbb{F}_2^{n+1}$:
$x_0 + x_{i+1}$ for positive literal $(i, \mathrm{true})$ and $x_{i+1}$ for negative literal
$(i, \mathrm{false})$. -/
@[expose] def falseLitPoly (n : ℕ) (l : Literal ℕ) : (Fin (n + 1) → ZMod 2) → ZMod 2 :=
  fun x =>
    if h : l.1 < n then
      if l.2 then x 0 + x ⟨l.1 + 1, Nat.succ_lt_succ h⟩
      else x ⟨l.1 + 1, Nat.succ_lt_succ h⟩
    else 0

theorem falseLitPoly_apply (n : ℕ) (l : Literal ℕ) (x : Fin (n + 1) → ZMod 2) :
    falseLitPoly n l x =
      if h : l.1 < n then
        if l.2 then x 0 + x ⟨l.1 + 1, Nat.succ_lt_succ h⟩
        else x ⟨l.1 + 1, Nat.succ_lt_succ h⟩
      else 0 :=
  rfl

theorem falseLitPoly_mem_rmCodeZeroConst (n : ℕ) (l : Literal ℕ) :
    falseLitPoly n l ∈ rmCodeZeroConst (n + 1) 1 := by
  rw [mem_rmCodeZeroConst]
  refine ⟨?_, ?_⟩
  · by_cases h : l.1 < n
    · by_cases hpol : l.2 = true
      · have heq : falseLitPoly n l =
            rmMonom (n + 1) {0} + rmMonom (n + 1) {⟨l.1 + 1, Nat.succ_lt_succ h⟩} := by
          funext x; simp [falseLitPoly, h, hpol, rmMonom_apply]
        rw [heq]
        exact Submodule.add_mem _ (rmMonom_mem_rmCode (by simp)) (rmMonom_mem_rmCode (by simp))
      · have heq : falseLitPoly n l = rmMonom (n + 1) {⟨l.1 + 1, Nat.succ_lt_succ h⟩} := by
          funext x; simp [falseLitPoly, h, hpol, rmMonom_apply]
        rw [heq]
        exact rmMonom_mem_rmCode (by simp)
    · have heq : falseLitPoly n l = 0 := by funext x; simp [falseLitPoly, h]
      rw [heq]
      exact Submodule.zero_mem _
  · dsimp only [falseLitPoly]
    split_ifs <;> simp

/-- Homogenized constant-free clause polynomial $p_c(x)$ for a clause $c$ of width $\le 3$.
An empty clause yields $x_0$ (constant-free and nonzero when $x_0 = 1$). -/
@[expose] def clausePoly (n : ℕ) : Clause ℕ → (Fin (n + 1) → ZMod 2) → ZMod 2
  | [] => fun x => x 0
  | [l] => falseLitPoly n l
  | l :: rest => fun x => falseLitPoly n l x * clausePoly n rest x

theorem clausePoly_nil (n : ℕ) (x : Fin (n + 1) → ZMod 2) :
    clausePoly n [] x = x 0 :=
  rfl

theorem clausePoly_singleton (n : ℕ) (l : Literal ℕ) (x : Fin (n + 1) → ZMod 2) :
    clausePoly n [l] x = falseLitPoly n l x :=
  rfl

theorem clausePoly_cons_cons (n : ℕ) (l₁ l₂ : Literal ℕ) (rest : Clause ℕ)
    (x : Fin (n + 1) → ZMod 2) :
    clausePoly n (l₁ :: l₂ :: rest) x = falseLitPoly n l₁ x * clausePoly n (l₂ :: rest) x :=
  rfl

theorem clausePoly_mem_rmCodeZeroConst (n : ℕ) :
    ∀ c : Clause ℕ, clausePoly n c ∈ rmCodeZeroConst (n + 1) (max 1 c.length)
  | [] => by
    rw [mem_rmCodeZeroConst]
    refine ⟨?_, by simp [clausePoly]⟩
    have heq : clausePoly n [] = rmMonom (n + 1) {0} := by
      funext x; simp [clausePoly, rmMonom_apply]
    rw [heq]
    exact rmMonom_mem_rmCode (by simp)
  | [l] => by
    simpa [clausePoly] using falseLitPoly_mem_rmCodeZeroConst n l
  | l₁ :: l₂ :: rest => by
    have h1 := falseLitPoly_mem_rmCodeZeroConst n l₁
    have h2 := clausePoly_mem_rmCodeZeroConst n (l₂ :: rest)
    rw [mem_rmCodeZeroConst] at h1 h2 ⊢
    refine ⟨?_, by simp [clausePoly, h1.2]⟩
    change falseLitPoly n l₁ * clausePoly n (l₂ :: rest) ∈
      rmCode (n + 1) (max 1 (l₁ :: l₂ :: rest).length)
    have hdeg : 1 + max 1 (l₂ :: rest).length = max 1 (l₁ :: l₂ :: rest).length := by
      simp [List.length]; omega
    rw [← hdeg]
    exact mul_mem_rmCode h1.1 h2.1

theorem clausePoly_mem_rmCodeZeroConst_three {n : ℕ} {c : Clause ℕ} (hc : c.length ≤ 3) :
    clausePoly n c ∈ rmCodeZeroConst (n + 1) 3 := by
  have h := clausePoly_mem_rmCodeZeroConst n c
  rw [mem_rmCodeZeroConst] at h ⊢
  exact ⟨rmCode_mono (by omega) h.1, h.2⟩

/-- Evaluation of `falseLitPoly` when `x 0 = 1`: vanishes iff the literal holds under the decoded
Boolean assignment. -/
theorem falseLitPoly_eq_zero_iff {n : ℕ} {l : Literal ℕ} (hl : l.1 < n)
    {a : Fin (n + 1) → ZMod 2} (ha0 : a 0 = 1) :
    falseLitPoly n l a = 0 ↔
      Literal.eval (fun j => if h : j < n then a ⟨j + 1, Nat.succ_lt_succ h⟩ == 1 else false) l =
        true := by
  simp only [falseLitPoly, dite_eq_left hl, Literal.eval_eq_true_iff]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases isBoolVec_zmod2 a ⟨l.1 + 1, Nat.succ_lt_succ hl⟩ with hv | hv <;> cases hl2 : l.2
  · simp [hv]
  · simp [ha0, hv]
  · simp [hv]
  · simp [ha0, hv, h11]

/-- Evaluation of `clausePoly` when `x 0 = 1`: vanishes iff the clause holds under the decoded
Boolean assignment. -/
theorem clausePoly_eq_zero_iff {n : ℕ} {a : Fin (n + 1) → ZMod 2} (ha0 : a 0 = 1) :
    ∀ c : Clause ℕ, (∀ l ∈ c, l.1 < n) →
      (clausePoly n c a = 0 ↔
        Clause.eval (fun j => if h : j < n then a ⟨j + 1, Nat.succ_lt_succ h⟩ == 1 else false) c =
          true)
  | [], _ => by simp [clausePoly, ha0]
  | [l], hvars => by
    simp only [clausePoly, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
    exact falseLitPoly_eq_zero_iff (hvars l (List.mem_singleton_self l)) ha0
  | l₁ :: l₂ :: rest, hvars => by
    have h1 := falseLitPoly_eq_zero_iff (hvars l₁ (List.mem_cons_self ..)) ha0
    have h2 := clausePoly_eq_zero_iff ha0 (l₂ :: rest) fun l hl =>
      hvars l (List.mem_cons_of_mem l₁ hl)
    simp only [clausePoly, mul_eq_zero, Clause.eval_cons, Bool.or_eq_true, h1, h2]

/-- Booleanity polynomial $b_i(x) = x_{i+1}(x_{i+1} + x_0)$ on $\mathbb{F}_2^{n+1}$. -/
@[expose] def boolPoly (n : ℕ) (i : Fin n) : (Fin (n + 1) → ZMod 2) → ZMod 2 :=
  fun x => x i.succ * (x i.succ + x 0)

theorem boolPoly_eq_monoms (n : ℕ) (i : Fin n) :
    boolPoly n i = rmMonom (n + 1) {i.succ} + rmMonom (n + 1) {0, i.succ} := by
  funext x
  have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [boolPoly, Pi.add_apply, rmMonom_apply, Finset.prod_singleton, Finset.prod_pair hne]
  rcases isBoolVec_zmod2 x i.succ with hi | hi <;> rcases isBoolVec_zmod2 x 0 with h0 | h0 <;>
    simp [hi, h0]

theorem boolPoly_mem_rmCodeZeroConst (n : ℕ) (i : Fin n) :
    boolPoly n i ∈ rmCodeZeroConst (n + 1) 2 := by
  rw [mem_rmCodeZeroConst, boolPoly_eq_monoms]
  refine ⟨Submodule.add_mem _ (rmMonom_mem_rmCode (by simp))
    (rmMonom_mem_rmCode Finset.card_le_two), ?_⟩
  simp [rmMonom_apply]

theorem boolPoly_eq_zero_of_zero_eq_one {n : ℕ} (i : Fin n) {a : Fin (n + 1) → ZMod 2}
    (ha0 : a 0 = 1) : boolPoly n i a = 0 := by
  simp only [boolPoly, ha0]
  rcases isBoolVec_zmod2 a i.succ with h | h
  · simp [h]
  · rw [h]; decide

/-- The constant-free degree-$d$ polynomial system $\mathcal{B}(\varphi, d)$ of Theorem 3.4:
$x^S p_c(x)$ for $c \in \varphi$, $|S| \le d - 3$, and $x^S b_i(x)$ for $i \in \mathrm{Fin}\, n$,
$|S| \le d - 2$. -/
def homogPolySystem (n d : ℕ) (φ : CNF ℕ) : Set ((Fin (n + 1) → ZMod 2) → ZMod 2) :=
  {p | (∃ c ∈ φ, ∃ S ∈ subsetsLE (n + 1) (d - 3), p = rmMonom (n + 1) S * clausePoly n c) ∨
       (∃ i : Fin n, ∃ S ∈ subsetsLE (n + 1) (d - 2), p = rmMonom (n + 1) S * boolPoly n i)}

theorem mem_homogPolySystem {n d : ℕ} {φ : CNF ℕ} {p : (Fin (n + 1) → ZMod 2) → ZMod 2} :
    p ∈ homogPolySystem n d φ ↔
      (∃ c ∈ φ, ∃ S ∈ subsetsLE (n + 1) (d - 3), p = rmMonom (n + 1) S * clausePoly n c) ∨
      (∃ i : Fin n, ∃ S ∈ subsetsLE (n + 1) (d - 2), p = rmMonom (n + 1) S * boolPoly n i) :=
  Iff.rfl

theorem mem_rmCodeZeroConst_of_mem_homogPolySystem {n d : ℕ} {φ : CNF ℕ}
    (hd : 4 ≤ d) (h3 : ∀ c ∈ φ, c.length ≤ 3) {p : (Fin (n + 1) → ZMod 2) → ZMod 2}
    (hp : p ∈ homogPolySystem n d φ) :
    p ∈ rmCodeZeroConst (n + 1) d := by
  rcases hp with ⟨c, hc, S, hS, rfl⟩ | ⟨i, S, hS, rfl⟩
  · have hcp := clausePoly_mem_rmCodeZeroConst_three (n := n) (h3 c hc)
    rw [mem_rmCodeZeroConst] at hcp ⊢
    refine ⟨?_, by simp [hcp.2]⟩
    have hdeg : (d - 3) + 3 = d := by omega
    rw [← hdeg]
    exact mul_mem_rmCode (rmMonom_mem_rmCode (mem_subsetsLE.1 hS)) hcp.1
  · have hbp := boolPoly_mem_rmCodeZeroConst n i
    rw [mem_rmCodeZeroConst] at hbp ⊢
    refine ⟨?_, by simp [hbp.2]⟩
    have hdeg : (d - 2) + 2 = d := by omega
    rw [← hdeg]
    exact mul_mem_rmCode (rmMonom_mem_rmCode (mem_subsetsLE.1 hS)) hbp.1

/-- **Theorem 3.4 (YES completeness)**: if $\varphi$ is satisfiable, then $\mathcal{B}(\varphi, d)$
has a satisfying assignment $a \in \mathbb{F}_2^{n+1}$ with $a_0 = 1$. -/
theorem homogPolySystem_completeness {n d : ℕ} {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) (hsat : φ.Satisfiable) :
    ∃ a : Fin (n + 1) → ZMod 2, a 0 = 1 ∧ ∀ p ∈ homogPolySystem n d φ, p a = 0 := by
  rcases hsat with ⟨τ, hτ⟩
  let a : Fin (n + 1) → ZMod 2 := Fin.cons 1 (fun i => if τ i.val then 1 else 0)
  have ha0 : a 0 = 1 := rfl
  refine ⟨a, ha0, fun p hp => ?_⟩
  rcases hp with ⟨c, hc, S, _, rfl⟩ | ⟨i, S, _, rfl⟩
  · simp only [Pi.mul_apply]
    have hc_true : c.eval τ = true := (CNF.eval_eq_true_iff τ φ).1 hτ c hc
    have hc_dec : c.eval (fun j =>
        if h : j < n then a ⟨j + 1, Nat.succ_lt_succ h⟩ == 1 else false) = true := by
      rw [Clause.eval_eq_true_iff] at hc_true ⊢
      rcases hc_true with ⟨l, hl, hlval⟩
      refine ⟨l, hl, ?_⟩
      have hln : l.1 < n := hvars c hc l hl
      simp only [dite_eq_left hln]
      change ((if τ l.1 then (1 : ZMod 2) else 0) == 1) = l.2
      rw [hlval]
      cases l.2 <;> decide
    rw [(clausePoly_eq_zero_iff ha0 c (hvars c hc)).2 hc_dec, mul_zero]
  · simp only [Pi.mul_apply, boolPoly_eq_zero_of_zero_eq_one i ha0, mul_zero]

/-- Helper: if `σ` vanishes on `x^S * p` for all `|S| ≤ r₁` and `p ∈ rmCode (n+1) r₂` with
`r₁ + r₂ ≤ d`, then `σ` vanishes on `q * p` for all `q ∈ rmCode (n+1) r₁`. -/
private theorem linear_vanish_mul_of_monom {n d r₁ r₂ : ℕ} (hdeg : r₁ + r₂ ≤ d)
    (σ : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2)
    {p : (Fin (n + 1) → ZMod 2) → ZMod 2} (hp : p ∈ rmCode (n + 1) r₂)
    (hmon : ∀ S (hS : S ∈ subsetsLE (n + 1) r₁),
      σ ⟨rmMonom (n + 1) S * p,
        rmCode_mono hdeg (mul_mem_rmCode (rmMonom_mem_rmCode (mem_subsetsLE.1 hS)) hp)⟩ = 0)
    {q : (Fin (n + 1) → ZMod 2) → ZMod 2} (hq : q ∈ rmCode (n + 1) r₁) :
    σ ⟨q * p, rmCode_mono hdeg (mul_mem_rmCode hq hp)⟩ = 0 := by
  classical
  have hrepr := (rmMonomBasis (n + 1)).sum_repr q
  have hmul_eq : (⟨q * p, rmCode_mono hdeg (mul_mem_rmCode hq hp)⟩ : rmCode (n + 1) d) =
      ∑ S : Finset (Fin (n + 1)),
        if hS : S.card ≤ r₁ then
          ((rmMonomBasis (n + 1)).repr q S) •
            ⟨rmMonom (n + 1) S * p,
              rmCode_mono hdeg (mul_mem_rmCode (rmMonom_mem_rmCode hS) hp)⟩
        else 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change q * p = _
    conv_lhs => rw [← hrepr]
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card ≤ r₁
    · simp [dite_eq_left hS, rmMonomBasis_apply, mul_assoc]
    · have hc0 : (rmMonomBasis (n + 1)).repr q S = 0 := by
        by_contra hne
        exact hS ((mem_rmCode_iff.1 hq) S hne)
      simp [dite_eq_right hS, hc0]
  rw [hmul_eq, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  split_ifs with hS
  · rw [map_smul, hmon S (mem_subsetsLE.2 hS), smul_zero]
  · exact map_zero σ

/-- **Theorem 3.4 (NO soundness)**: if $d \ge 4$, $\varphi$ is an unsatisfiable 3-CNF on $n$
variables, and $\sigma : \mathrm{RM}(d, n + 1) \to \mathbb{F}_2$ satisfies $\sigma(1) = 1$
and vanishes on all equations of $\mathcal{B}(\varphi, d)$, then any minimum-cardinality
representing set $\beta_\sigma$ satisfies either $\beta_\sigma = \{\mathbf{0}\}$ or
$|\beta_\sigma| \ge 2^{d - 3}$. -/
theorem homogPolySystem_soundness {n d : ℕ} (hd : 4 ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    (σ : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2)
    (hσ1 : σ ⟨1, one_mem_rmCode (n + 1) d⟩ = 1)
    (hσB : ∀ p (hp : p ∈ homogPolySystem n d φ),
      σ ⟨p, (mem_rmCodeZeroConst.1 (mem_rmCodeZeroConst_of_mem_homogPolySystem hd h3 hp)).1⟩ = 0)
    {βσ : Finset (Fin (n + 1) → ZMod 2)} (hmin : IsMinRepr σ βσ) :
    βσ = {0} ∨ 2 ^ (d - 3) ≤ βσ.card := by
  classical
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hne_zero, hlt_card⟩ := hcontra
  have hodd : Odd βσ.card := odd_card_of_repr_one hσ1 hmin.1
  have hne_empty : βσ.Nonempty := Finset.card_pos.1 (by rcases hodd with ⟨k, hk⟩; omega)
  have hex_a : ∃ a ∈ βσ, a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne_zero
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · exact hall x
    · rintro rfl
      obtain ⟨y, hy⟩ := hne_empty
      exact hall y hy ▸ hy
  obtain ⟨a, haβ, ha0_ne⟩ := hex_a
  obtain ⟨q, hq_rm, hqa, hqb⟩ := exists_point_isolator hlt_card haβ
  -- First show `a 0 = 1` using `q * boolPoly n i`.
  have ha0_eq_one : a 0 = 1 := by
    rcases isBoolVec_zmod2 a 0 with h0 | h1
    · exfalso
      apply ha0_ne
      funext j
      refine Fin.cases h0 (fun i => ?_) j
      have hdeg2 : (d - 3) + 2 ≤ d := by omega
      have hvan := linear_vanish_mul_of_monom hdeg2 σ
        (mem_rmCodeZeroConst.1 (boolPoly_mem_rmCodeZeroConst n i)).1
        (fun S hS => hσB _ (Or.inr ⟨i, S, subsetsLE_mono (by omega) hS, rfl⟩)) hq_rm
      rw [hmin.1] at hvan
      rw [Finset.sum_eq_single a] at hvan
      · simp only [Pi.mul_apply, hqa, one_mul, boolPoly, h0, add_zero] at hvan
        rcases isBoolVec_zmod2 a i.succ with hi | hi
        · exact hi
        · rw [hi, one_mul] at hvan; exact absurd hvan (by decide)
      · intro b hb hba
        simp [hqb b hb hba]
      · intro hnot; exact False.elim (hnot haβ)
    · exact h1
  -- Decode the Boolean assignment from `a` and obtain a falsified clause `c ∈ φ`.
  let τ : ℕ → Bool := fun j => if h : j < n then a ⟨j + 1, Nat.succ_lt_succ h⟩ == 1 else false
  have hfalse : φ.eval τ = false := by
    cases he : φ.eval τ
    · rfl
    · exact False.elim (hunsat ⟨τ, he⟩)
  have hex_c : ∃ c ∈ φ, c.eval τ = false := by
    by_contra hall
    push Not at hall
    have htrue : φ.eval τ = true := (CNF.eval_eq_true_iff τ φ).2 fun c hc => by
      cases hce : c.eval τ
      · exact False.elim (hall c hc hce)
      · rfl
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  obtain ⟨c, hcφ, hcf⟩ := hex_c
  have hcp_ne : clausePoly n c a ≠ 0 := by
    intro hz
    have ht := (clausePoly_eq_zero_iff ha0_eq_one c (hvars c hcφ)).1 hz
    rw [ht] at hcf
    exact Bool.noConfusion hcf
  have hcp_one : clausePoly n c a = 1 := by
    have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (hval _).resolve_left hcp_ne
  have hdeg3 : (d - 3) + 3 ≤ d := by omega
  have hvan := linear_vanish_mul_of_monom hdeg3 σ
    (mem_rmCodeZeroConst.1 (clausePoly_mem_rmCodeZeroConst_three (h3 c hcφ))).1
    (fun S hS => hσB _ (Or.inl ⟨c, hcφ, S, hS, rfl⟩)) hq_rm
  rw [hmin.1] at hvan
  rw [Finset.sum_eq_single a] at hvan
  · simp only [Pi.mul_apply, hqa, one_mul, hcp_one] at hvan
    exact absurd hvan (by decide)
  · intro b hb hba
    simp [hqb b hb hba]
  · intro hnot; exact False.elim (hnot haβ)

/-! ### 2. Superposition satisfaction (Definition 3.5) and quadratic system $\mathcal{Q}$ -/

/-- A constant-free quadratic polynomial over $\mathbb{F}_2$ in variables indexed by `ι`:
$g(y) = \sum_{u, v} c_{u, v} y_u y_v + \sum_w d_w y_w$. -/
@[ext]
structure ConstFreeQuadPoly (ι : Type*) where
  /-- Quadratic coefficients $c_{u, v}$. -/
  quad : ι → ι → ZMod 2
  /-- Linear coefficients $d_w$. -/
  lin : ι → ZMod 2

/-- Evaluation of a constant-free quadratic polynomial over $\mathbb{F}_2$. -/
@[expose] def ConstFreeQuadPoly.eval {ι : Type*} [Fintype ι]
    (g : ConstFreeQuadPoly ι) (y : ι → ZMod 2) : ZMod 2 :=
  (∑ u : ι, ∑ v : ι, g.quad u v * y u * y v) + ∑ w : ι, g.lin w * y w

theorem ConstFreeQuadPoly.eval_eq_sum {ι : Type*} [Fintype ι]
    (g : ConstFreeQuadPoly ι) (y : ι → ZMod 2) :
    g.eval y = (∑ u : ι, ∑ v : ι, g.quad u v * y u * y v) + ∑ w : ι, g.lin w * y w :=
  rfl

/-- **Definition 3.5 (Aggregate assignment)**: the coordinate-wise sum
$\tau = \sum_{i = 1}^t \tau^{(i)}$ in $\mathbb{F}_2^\iota$. -/
@[expose] def aggregateAssignment {ι : Type*} {t : ℕ}
    (τ : Fin t → ι → ZMod 2) : ι → ZMod 2 :=
  fun w => ∑ i : Fin t, τ i w

/-- **Definition 3.5 (Superposition satisfaction)**: assignments $\tau^{(1)}, \dots, \tau^{(t)}$
satisfy $g(y) = 0$ in superposition if $\sum_{i = 1}^t g(\tau^{(i)}) = 0$. -/
@[expose] def SatisfiesInSuperposition {ι : Type*} [Fintype ι] {t : ℕ}
    (g : ConstFreeQuadPoly ι) (τ : Fin t → ι → ZMod 2) : Prop :=
  (∑ i : Fin t, g.eval (τ i)) = 0

theorem satisfiesInSuperposition_iff {ι : Type*} [Fintype ι] {t : ℕ}
    (g : ConstFreeQuadPoly ι) (τ : Fin t → ι → ZMod 2) :
    SatisfiesInSuperposition g τ ↔ (∑ i : Fin t, g.eval (τ i)) = 0 :=
  Iff.rfl

/-- Linearization of a constant-free polynomial $p \in \mathrm{RM}_0(d, n + 1)$ into a
homogeneous linear (constant-free quadratic with `quad = 0`) equation in variables
$\{y_S : S \in \mathcal{U}_{n, d}\}$. -/
noncomputable def linearizeHomogPoly (n d : ℕ) (p : (Fin (n + 1) → ZMod 2) → ZMod 2) :
    ConstFreeQuadPoly (nonemptySubsetsLE n d) where
  quad := fun _ _ => 0
  lin := fun S => (rmMonomBasis (n + 1)).repr p S.1

/-- The multiplicativity constraint $y_S y_T + y_{S \cup T} = 0$ for $S, T \in \mathcal{U}_{n, d}$
with $|S \cup T| \le d$. -/
noncomputable def multQuadPoly {n d : ℕ} (S T : nonemptySubsetsLE n d)
    (hST : (S.1 ∪ T.1).card ≤ d) : ConstFreeQuadPoly (nonemptySubsetsLE n d) := by
  classical
  have hmem : S.1 ∪ T.1 ∈ nonemptySubsetsLE n d := by
    rw [mem_nonemptySubsetsLE]
    have hS := (mem_nonemptySubsetsLE.1 S.2).1
    have hle : S.1.card ≤ (S.1 ∪ T.1).card := Finset.card_le_card Finset.subset_union_left
    exact ⟨hS.trans hle, hST⟩
  exact
    { quad := fun u v => if u = S ∧ v = T then 1 else 0
      lin := fun w => if w = ⟨S.1 ∪ T.1, hmem⟩ then 1 else 0 }

theorem linearizeHomogPoly_quad (n d : ℕ) (p : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (u v : nonemptySubsetsLE n d) :
    (linearizeHomogPoly n d p).quad u v = 0 := by
  rfl

theorem linearizeHomogPoly_lin (n d : ℕ) (p : (Fin (n + 1) → ZMod 2) → ZMod 2)
    (S : nonemptySubsetsLE n d) :
    (linearizeHomogPoly n d p).lin S = (rmMonomBasis (n + 1)).repr p S.1 := by
  rfl

theorem multQuadPoly_quad {n d : ℕ} (S T : nonemptySubsetsLE n d)
    (hST : (S.1 ∪ T.1).card ≤ d) (u v : nonemptySubsetsLE n d) :
    (multQuadPoly S T hST).quad u v = if u = S ∧ v = T then 1 else 0 := by
  classical
  simp only [multQuadPoly]

theorem multQuadPoly_lin {n d : ℕ} (S T : nonemptySubsetsLE n d)
    (hST : (S.1 ∪ T.1).card ≤ d) (w : nonemptySubsetsLE n d) :
    (multQuadPoly S T hST).lin w = if w.1 = S.1 ∪ T.1 then 1 else 0 := by
  classical
  dsimp only [multQuadPoly]
  by_cases h : w.1 = S.1 ∪ T.1
  · have hw : w = ⟨S.1 ∪ T.1, by
      rw [mem_nonemptySubsetsLE]
      exact ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
        hST⟩⟩ := Subtype.ext h
    simp [hw]
  · have hw : w ≠ ⟨S.1 ∪ T.1, by
      rw [mem_nonemptySubsetsLE]
      exact ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
        hST⟩⟩ := fun heq => h (congrArg Subtype.val heq)
    simp [h, hw]

theorem multQuadPoly_eval {n d : ℕ} (S T : nonemptySubsetsLE n d)
    (hST : (S.1 ∪ T.1).card ≤ d) (y : nonemptySubsetsLE n d → ZMod 2) :
    (multQuadPoly S T hST).eval y =
      y S * y T + y ⟨S.1 ∪ T.1, by
        rw [mem_nonemptySubsetsLE]
        exact ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
          hST⟩⟩ := by
  classical
  simp only [ConstFreeQuadPoly.eval, multQuadPoly]
  have hq : (∑ u : nonemptySubsetsLE n d, ∑ v : nonemptySubsetsLE n d,
      (if u = S ∧ v = T then (1 : ZMod 2) else 0) * y u * y v) = y S * y T := by
    rw [Finset.sum_eq_single S]
    · rw [Finset.sum_eq_single T]
      · simp
      · intro v _ hv; simp [hv]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ T))
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => by simp [hu]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ S))
  let ST : nonemptySubsetsLE n d :=
    ⟨S.1 ∪ T.1, by
      rw [mem_nonemptySubsetsLE]
      exact ⟨(mem_nonemptySubsetsLE.1 S.2).1.trans (Finset.card_le_card Finset.subset_union_left),
        hST⟩⟩
  have hl : (∑ w : nonemptySubsetsLE n d, (if w = ST then (1 : ZMod 2) else 0) * y w) = y ST := by
    rw [Finset.sum_eq_single ST]
    · simp
    · intro w _ hw; simp [hw]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ ST))
  rw [hq, hl]

/-- The constant-free quadratic equation system $\mathcal{Q}(\varphi, d)$ of Theorem 3.7 on
variables $\{y_S : S \in \mathcal{U}_{n, d}\}$. -/
def superposQuadSystem (n d : ℕ) (φ : CNF ℕ) :
    Set (ConstFreeQuadPoly (nonemptySubsetsLE n d)) :=
  {g | (∃ p ∈ homogPolySystem n d φ, g = linearizeHomogPoly n d p) ∨
       (∃ (S T : nonemptySubsetsLE n d) (hST : (S.1 ∪ T.1).card ≤ d),
         g = multQuadPoly S T hST)}

theorem mem_superposQuadSystem {n d : ℕ} {φ : CNF ℕ}
    {g : ConstFreeQuadPoly (nonemptySubsetsLE n d)} :
    g ∈ superposQuadSystem n d φ ↔
      (∃ p ∈ homogPolySystem n d φ, g = linearizeHomogPoly n d p) ∨
      (∃ (S T : nonemptySubsetsLE n d) (hST : (S.1 ∪ T.1).card ≤ d),
        g = multQuadPoly S T hST) :=
  Iff.rfl

/-- Extend a coordinate assignment `τ : nonemptySubsetsLE n d → ZMod 2` to a linear functional
`σ : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2` with `σ(1) = 1` and `σ(x^S) = τ S`. -/
noncomputable def extendMonomialAssignment {n d : ℕ}
    (τ : nonemptySubsetsLE n d → ZMod 2) : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2 where
  toFun q :=
    (rmMonomBasis (n + 1)).repr q.1 ∅ +
      ∑ S : nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr q.1 S.1 * τ S
  map_add' q₁ q₂ := by
    simp only [Submodule.coe_add, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c q := by
    simp only [SetLike.val_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, Finset.mul_sum, mul_assoc]

theorem extendMonomialAssignment_one {n d : ℕ} (τ : nonemptySubsetsLE n d → ZMod 2) :
    extendMonomialAssignment τ ⟨1, one_mem_rmCode (n + 1) d⟩ = 1 := by
  simp only [extendMonomialAssignment, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (1 : (Fin (n + 1) → ZMod 2) → ZMod 2) = rmMonomBasis (n + 1) ∅ := by
    rw [rmMonomBasis_apply, rmMonom_empty]
  rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hsum : ∑ S : nonemptySubsetsLE n d, (Finsupp.single (∅ : Finset (Fin (n + 1))) (1 : ZMod 2))
      S.1 * τ S = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    have hne : (∅ : Finset (Fin (n + 1))) ≠ S.1 := by
      intro h
      have hpos := (mem_nonemptySubsetsLE.1 S.2).1
      rw [← h] at hpos
      simp at hpos
    rw [Finsupp.single_eq_of_ne hne.symm, zero_mul]
  rw [hsum, add_zero]

theorem extendMonomialAssignment_monom {n d : ℕ} (τ : nonemptySubsetsLE n d → ZMod 2)
    (S : nonemptySubsetsLE n d) :
    extendMonomialAssignment τ ⟨rmMonom (n + 1) S.1,
      rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 S.2).2⟩ = τ S := by
  simp only [extendMonomialAssignment, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← rmMonomBasis_apply (n + 1) S.1, Module.Basis.repr_self]
  have hne : S.1 ≠ ∅ := by
    intro h
    have hpos := (mem_nonemptySubsetsLE.1 S.2).1
    rw [h] at hpos
    simp at hpos
  rw [Finsupp.single_eq_of_ne hne.symm, zero_add]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    have hne' : S.1 ≠ T.1 := fun h => hTS (Subtype.ext h.symm)
    rw [Finsupp.single_eq_of_ne hne'.symm, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ S))

theorem linearizeHomogPoly_eval_eq_extend {n d : ℕ} {p : (Fin (n + 1) → ZMod 2) → ZMod 2}
    (hp : p ∈ rmCodeZeroConst (n + 1) d) (τ : nonemptySubsetsLE n d → ZMod 2) :
    (linearizeHomogPoly n d p).eval τ =
      extendMonomialAssignment τ ⟨p, (mem_rmCodeZeroConst.1 hp).1⟩ := by
  have hp' := mem_rmCodeZeroConst.1 hp
  have h0 : (rmMonomBasis (n + 1)).repr p ∅ = 0 := by
    have hrepr := (rmMonomBasis (n + 1)).sum_repr p
    have hev := congrFun hrepr 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hev
    rw [Finset.sum_eq_single (∅ : Finset (Fin (n + 1)))] at hev
    · simpa [rmMonom_apply, hp'.2] using hev
    · intro S _ hSne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hSne
      have hprod : rmMonom (n + 1) S 0 = 0 := Finset.prod_eq_zero hi rfl
      simp [hprod]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ ∅))
  simp [ConstFreeQuadPoly.eval, linearizeHomogPoly, extendMonomialAssignment, h0]

/-- **Theorem 3.7 (YES completeness)**: if $\varphi$ is satisfiable and $d \ge 4$, then
$\mathcal{Q}(\varphi, d)$ has a satisfying assignment $y$ with $y_{\{0\}} = 1$. -/
theorem superposQuadSystem_completeness {n d : ℕ} (hd : 4 ≤ d) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hsat : φ.Satisfiable) :
    ∃ y : nonemptySubsetsLE n d → ZMod 2,
      y ⟨{0}, singleton_zero_mem_nonemptySubsetsLE (by omega)⟩ = 1 ∧
      ∀ g ∈ superposQuadSystem n d φ, g.eval y = 0 := by
  obtain ⟨a, ha0, haB⟩ := homogPolySystem_completeness (d := d) hvars hsat
  let y : nonemptySubsetsLE n d → ZMod 2 := fun S => rmMonom (n + 1) S.1 a
  refine ⟨y, ?_, fun g hg => ?_⟩
  · simp [y, rmMonom_apply, ha0]
  · rcases hg with ⟨p, hp, rfl⟩ | ⟨S, T, hST, rfl⟩
    · have hp_rm := mem_rmCodeZeroConst_of_mem_homogPolySystem hd h3 hp
      have hp_rm' := mem_rmCodeZeroConst.1 hp_rm
      rw [linearizeHomogPoly_eval_eq_extend hp_rm y]
      have hrepr := (rmMonomBasis (n + 1)).sum_repr p
      have hval := congrFun hrepr a
      rw [haB p hp] at hval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hval
      have h0 : (rmMonomBasis (n + 1)).repr p ∅ = 0 := by
        have hev := congrFun hrepr 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hev
        rw [Finset.sum_eq_single (∅ : Finset (Fin (n + 1)))] at hev
        · simpa [rmMonom_apply, hp_rm'.2] using hev
        · intro S _ hSne
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hSne
          have hprod : rmMonom (n + 1) S 0 = 0 := Finset.prod_eq_zero hi rfl
          simp [hprod]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ ∅))
      simp only [extendMonomialAssignment, LinearMap.coe_mk, AddHom.coe_mk, h0, zero_add, y]
      rw [← hval]
      calc ∑ S : nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S.1 * rmMonom (n + 1) S.1 a
          = ∑ S ∈ nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a :=
            Finset.sum_coe_sort (nonemptySubsetsLE n d)
              (fun S => (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a)
        _ = ∑ S : Finset (Fin (n + 1)), (rmMonomBasis (n + 1)).repr p S * rmMonom (n + 1) S a := by
            refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
            by_cases hSe : S = ∅
            · subst hSe; simp [h0]
            · have hpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSe)
              have hc0 : (rmMonomBasis (n + 1)).repr p S = 0 := by
                by_contra hne
                have hle := (mem_rmCode_iff.1 hp_rm'.1) S hne
                exact hSnot (mem_nonemptySubsetsLE.2 ⟨hpos, hle⟩)
              simp [hc0]
    · rw [multQuadPoly_eval]
      simp only [y]
      have hmul := congrFun (rmMonom_mul (n + 1) S.1 T.1) a
      simp only [Pi.mul_apply] at hmul
      rw [hmul]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      exact h2 _

/-! ### 3. Fourier expansion and Khot–Saket superposition soundness (Theorem 3.7) -/

/-- The real-valued AND gate on $\{-1, 1\}$: $a \wedge b = \frac{1 + a + b - ab}{2}$. -/
private noncomputable def boolAndReal (a b : ℝ) : ℝ := (1 + a + b - a * b) / 2

private theorem neg_one_pow_mul_eq_boolAndReal (u v : ZMod 2) :
    (-1 : ℝ) ^ (u * v).val = boolAndReal ((-1 : ℝ) ^ u.val) ((-1 : ℝ) ^ v.val) := by
  have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hval u with rfl | rfl <;> rcases hval v with rfl | rfl
  · norm_num [boolAndReal]
  · simp [boolAndReal, ZMod.val_one]
  · simp [boolAndReal, ZMod.val_one]
  · simp [boolAndReal, ZMod.val_one]; norm_num

/-- Factor `boolAndReal (charSign β g) (charSign β h)` as a 4-term sum over `Fin 4`. -/
private noncomputable def andTermSign (q : Fin 4) : ℝ :=
  if q = 3 then -(1 / 2) else 1 / 2

private def andTermG {m : ℕ} (β : Finset (Fin m → ZMod 2)) (q : Fin 4) :
    Finset (Fin m → ZMod 2) :=
  if q = 1 ∨ q = 3 then β else ∅

private def andTermH {m : ℕ} (β : Finset (Fin m → ZMod 2)) (q : Fin 4) :
    Finset (Fin m → ZMod 2) :=
  if q = 2 ∨ q = 3 then β else ∅

private theorem charSign_empty {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2) :
    charSign ∅ f = 1 := by
  simp [charSign_apply]

private theorem boolAndReal_charSign_eq_sum {m : ℕ} (β : Finset (Fin m → ZMod 2))
    (g h : (Fin m → ZMod 2) → ZMod 2) :
    boolAndReal (charSign β g) (charSign β h) =
      ∑ q : Fin 4, andTermSign q * charSign (andTermG β q) g * charSign (andTermH β q) h := by
  rw [Fin.sum_univ_four]
  have hs0 : andTermSign 0 = 1 / 2 := by simp [andTermSign]
  have hs1 : andTermSign 1 = 1 / 2 := by simp [andTermSign]
  have hs2 : andTermSign 2 = 1 / 2 := by simp [andTermSign]
  have hs3 : andTermSign 3 = -(1 / 2) := by simp [andTermSign]
  have hg0 : andTermG β 0 = ∅ := by simp [andTermG]
  have hg1 : andTermG β 1 = β := by simp [andTermG]
  have hg2 : andTermG β 2 = ∅ := by simp [andTermG]
  have hg3 : andTermG β 3 = β := by simp [andTermG]
  have hh0 : andTermH β 0 = ∅ := by simp [andTermH]
  have hh1 : andTermH β 1 = ∅ := by simp [andTermH]
  have hh2 : andTermH β 2 = β := by simp [andTermH]
  have hh3 : andTermH β 3 = β := by simp [andTermH]
  rw [hs0, hs1, hs2, hs3, hg0, hg1, hg2, hg3, hh0, hh1, hh2, hh3, charSign_empty, charSign_empty]
  simp only [boolAndReal]
  ring

/-- Collapse a finite product of `andTermSign * charSign * charSign` into a single character product
with coefficient of absolute value `(1 / 2) ^ s.card`. -/
private theorem prod_andTerm_collapse {m t : ℕ} (β : Fin t → Finset (Fin m → ZMod 2))
    (c : Fin t → Fin 4) (s : Finset (Fin t)) :
    ∃ (coeff : ℝ) (γ α : Finset (Fin m → ZMod 2)),
      |coeff| = (1 / 2 : ℝ) ^ s.card ∧
      ∀ g h : (Fin m → ZMod 2) → ZMod 2,
        (∏ i ∈ s, andTermSign (c i) * charSign (andTermG (β i) (c i)) g *
            charSign (andTermH (β i) (c i)) h) =
          coeff * charSign γ g * charSign α h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ∅, ∅, by simp, fun g h => ?_⟩
    simp [charSign_apply]
  | insert i s hi ih =>
    obtain ⟨coeff, γ, α, hcoeff, hprod⟩ := ih
    refine ⟨andTermSign (c i) * coeff, symmDiff (andTermG (β i) (c i)) γ,
      symmDiff (andTermH (β i) (c i)) α, ?_, fun g h => ?_⟩
    · rw [Finset.card_insert_of_notMem hi, pow_succ', abs_mul, hcoeff]
      congr 1
      simp only [andTermSign]
      split_ifs <;> norm_num
    · rw [Finset.prod_insert hi, hprod g h, ← charSign_mul_charSign_eq_symmDiff,
        ← charSign_mul_charSign_eq_symmDiff]
      ring

/-- **Theorem 3.7 (NO soundness, exact integer threshold)**:
If $t \ge 1$, $4 \mid d$, $d \ge 8$, $t + 1 < 2^{d / 4 - 2}$, $\varphi$ is an unsatisfiable 3-CNF
on $n$ variables, and $\tau^{(1)}, \dots, \tau^{(t)}$ satisfy every equation of
$\mathcal{Q}(\varphi, d)$ in superposition, then their aggregate assignment $\tau = \sum_i
\tau^{(i)}$ vanishes on every coordinate $S \in \mathcal{U}_{n, d}$. -/
theorem superposQuadSystem_soundness {n d t : ℕ} (hd8 : 8 ≤ d) (hd4 : 4 ∣ d)
    (htd : t + 1 < 2 ^ (d / 4 - 2)) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    (τ : Fin t → nonemptySubsetsLE n d → ZMod 2)
    (hsup : ∀ g ∈ superposQuadSystem n d φ, SatisfiesInSuperposition g τ) :
    ∀ S : nonemptySubsetsLE n d, aggregateAssignment τ S = 0 := by
  classical
  let agg := aggregateAssignment τ
  let σ : rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2 := extendMonomialAssignment agg
  let σi : Fin t → (rmCode (n + 1) d →ₗ[ZMod 2] ZMod 2) := fun i => extendMonomialAssignment (τ i)
  have hσ1 : σ ⟨1, one_mem_rmCode (n + 1) d⟩ = 1 := extendMonomialAssignment_one agg
  -- Step 1: `σ` vanishes on every equation of `homogPolySystem n d φ`.
  have hσB : ∀ p (hp : p ∈ homogPolySystem n d φ),
      σ ⟨p, (mem_rmCodeZeroConst.1 (mem_rmCodeZeroConst_of_mem_homogPolySystem
        (by omega) h3 hp)).1⟩ = 0 := by
    intro p hp
    have hp_rm := mem_rmCodeZeroConst_of_mem_homogPolySystem (by omega) h3 hp
    have hsup_p := hsup (linearizeHomogPoly n d p) (Or.inl ⟨p, hp, rfl⟩)
    rw [← linearizeHomogPoly_eval_eq_extend hp_rm agg]
    simp only [SatisfiesInSuperposition, ConstFreeQuadPoly.eval, linearizeHomogPoly, zero_mul,
      Finset.sum_const_zero, zero_add] at hsup_p ⊢
    calc ∑ w : nonemptySubsetsLE n d, (rmMonomBasis (n + 1)).repr p w.1 * agg w
        = ∑ w : nonemptySubsetsLE n d, ∑ i : Fin t,
            (rmMonomBasis (n + 1)).repr p w.1 * τ i w := by
          refine Finset.sum_congr rfl fun w _ => by simp [agg, aggregateAssignment, Finset.mul_sum]
      _ = ∑ i : Fin t, ∑ w : nonemptySubsetsLE n d,
            (rmMonomBasis (n + 1)).repr p w.1 * τ i w := Finset.sum_comm
      _ = 0 := hsup_p
  -- Step 2: represent `σ` by minimum-cardinality `βσ` and apply Theorem 3.4.
  obtain ⟨βσ, hmin⟩ := exists_min_finset_repr σ
  have hdich := homogPolySystem_soundness (by omega) h3 hvars hunsat σ hσ1 hσB hmin
  rcases hdich with hzero | hlarge
  · -- Case `βσ = {0}`: every nonconstant monomial vanishes at `0`, so `agg S = 0`!
    intro S
    change agg S = 0
    have hS_eq := extendMonomialAssignment_monom agg S
    rw [← hS_eq, hmin.1, hzero, Finset.sum_singleton]
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (mem_nonemptySubsetsLE.1 S.2).1
    exact Finset.prod_eq_zero hj rfl
  · -- Case `|βσ| ≥ 2^(d - 3)`: derive contradiction via Khot–Saket correlation bound (Lemma 3.6).
    exfalso
    have hβi_ex : ∀ i : Fin t, ∃ β : Finset (Fin (n + 1) → ZMod 2), IsMinRepr (σi i) β :=
      fun i => exists_min_finset_repr (σi i)
    let βi : Fin t → Finset (Fin (n + 1) → ZMod 2) := fun i => (hβi_ex i).choose
    have hβi_repr : ∀ (i : Fin t) q (hq : q ∈ rmCode (n + 1) d),
        σi i ⟨q, hq⟩ = ∑ a ∈ βi i, q a := fun i => (hβi_ex i).choose_spec.1
    -- Multiplicativity identity for `g ∈ rmCode (n + 1) (3 * d / 4)` and
    -- `h ∈ rmCodeZeroConst (n + 1) (d / 4)`: `σ (g * h) = ∑ i, σi i g * σi i h`.
    have hdeg_gh : 3 * d / 4 + d / 4 = d := by omega
    have hmul_mem : ∀ {g h : (Fin (n + 1) → ZMod 2) → ZMod 2},
        g ∈ rmCode (n + 1) (3 * d / 4) → h ∈ rmCode (n + 1) (d / 4) →
        g * h ∈ rmCode (n + 1) d := fun hg hh => by
      rw [← hdeg_gh]
      exact mul_mem_rmCode hg hh
    have hmult_poly : ∀ (g : rmCode (n + 1) (3 * d / 4)) (h : rmCodeZeroConst (n + 1) (d / 4)),
        σ ⟨g.1 * h.1, hmul_mem g.2 (mem_rmCodeZeroConst.1 h.2).1⟩ =
          ∑ i : Fin t,
            σi i ⟨g.1, rmCode_mono (by omega) g.2⟩ *
            σi i ⟨h.1, rmCode_mono (by omega) (mem_rmCodeZeroConst.1 h.2).1⟩ := by
      intro ⟨g, hg⟩ ⟨h, hh⟩
      have hST_monom : ∀ (S : Finset (Fin (n + 1))) (hS : S.card ≤ 3 * d / 4)
          (T : nonemptySubsetsLE n (d / 4)),
          σ ⟨rmMonom (n + 1) S * rmMonom (n + 1) T.1,
              hmul_mem (rmMonom_mem_rmCode hS)
                (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ =
            ∑ i : Fin t,
              σi i ⟨rmMonom (n + 1) S, rmMonom_mem_rmCode (hS.trans (by omega))⟩ *
              σi i ⟨rmMonom (n + 1) T.1,
                rmMonom_mem_rmCode ((mem_nonemptySubsetsLE.1 T.2).2.trans (by omega))⟩ := by
        intro S hS T
        have hTd : T.1 ∈ nonemptySubsetsLE n d := by
          rw [mem_nonemptySubsetsLE]
          have hT' := mem_nonemptySubsetsLE.1 T.2
          exact ⟨hT'.1, hT'.2.trans (by omega)⟩
        let Td : nonemptySubsetsLE n d := ⟨T.1, hTd⟩
        by_cases hSe : S = ∅
        · subst hSe
          have h1 : rmMonom (n + 1) ∅ * rmMonom (n + 1) T.1 = rmMonom (n + 1) T.1 := by
            rw [rmMonom_empty, one_mul]
          have hσ_lhs : σ ⟨rmMonom (n + 1) ∅ * rmMonom (n + 1) T.1,
              hmul_mem (rmMonom_mem_rmCode hS)
                (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ = agg Td := by
            have hsub : (⟨rmMonom (n + 1) ∅ * rmMonom (n + 1) T.1,
                hmul_mem (rmMonom_mem_rmCode hS)
                  (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ : rmCode (n + 1) d) =
                ⟨rmMonom (n + 1) Td.1, rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 Td.2).2⟩ :=
              Subtype.ext h1
            rw [hsub]
            exact extendMonomialAssignment_monom agg Td
          rw [hσ_lhs]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1i : σi i ⟨rmMonom (n + 1) ∅, rmMonom_mem_rmCode (hS.trans (by omega))⟩ = 1 := by
            have hsub : (⟨rmMonom (n + 1) ∅, rmMonom_mem_rmCode (hS.trans (by omega))⟩ :
                rmCode (n + 1) d) =
                ⟨1, one_mem_rmCode (n + 1) d⟩ := Subtype.ext (rmMonom_empty (n + 1))
            rw [hsub]
            exact extendMonomialAssignment_one (τ i)
          have hTi : σi i ⟨rmMonom (n + 1) T.1,
              rmMonom_mem_rmCode ((mem_nonemptySubsetsLE.1 T.2).2.trans (by omega))⟩ =
              τ i Td := extendMonomialAssignment_monom (τ i) Td
          rw [h1i, one_mul, hTi]
        · have hSpos : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hSe)
          let Sd : nonemptySubsetsLE n d := ⟨S, mem_nonemptySubsetsLE.2 ⟨hSpos, by omega⟩⟩
          have hST : (Sd.1 ∪ Td.1).card ≤ d := by
            dsimp only [Sd, Td]
            have := Finset.card_union_le S T.1
            have hT' := (mem_nonemptySubsetsLE.1 T.2).2
            omega
          let STd : nonemptySubsetsLE n d :=
            ⟨Sd.1 ∪ Td.1, by
              rw [mem_nonemptySubsetsLE]
              exact ⟨hSpos.trans (Finset.card_le_card Finset.subset_union_left), hST⟩⟩
          have hsup_ST := hsup (multQuadPoly Sd Td hST) (Or.inr ⟨Sd, Td, hST, rfl⟩)
          simp only [SatisfiesInSuperposition, multQuadPoly_eval, Finset.sum_add_distrib]
            at hsup_ST
          have hST_eq : ∑ i : Fin t, τ i Sd * τ i Td = agg STd := by
            have h := congrArg (· + ∑ i : Fin t, τ i STd) hsup_ST
            have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
            simpa [add_assoc, h2, agg, aggregateAssignment, STd] using h
          have hσ_lhs : σ ⟨rmMonom (n + 1) S * rmMonom (n + 1) T.1,
              hmul_mem (rmMonom_mem_rmCode hS)
                (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ = agg STd := by
            have hsub : (⟨rmMonom (n + 1) S * rmMonom (n + 1) T.1,
                hmul_mem (rmMonom_mem_rmCode hS)
                  (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ : rmCode (n + 1) d) =
                ⟨rmMonom (n + 1) STd.1, rmMonom_mem_rmCode hST⟩ :=
              Subtype.ext (rmMonom_mul (n + 1) S T.1)
            rw [hsub]
            exact extendMonomialAssignment_monom agg STd
          rw [hσ_lhs, ← hST_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hSi : σi i ⟨rmMonom (n + 1) S, rmMonom_mem_rmCode (hS.trans (by omega))⟩ =
              τ i Sd := extendMonomialAssignment_monom (τ i) Sd
          have hTi : σi i ⟨rmMonom (n + 1) T.1,
              rmMonom_mem_rmCode ((mem_nonemptySubsetsLE.1 T.2).2.trans (by omega))⟩ =
              τ i Td := extendMonomialAssignment_monom (τ i) Td
          rw [hSi, hTi]
      -- Expand `g` and `h` in `rmMonomBasis (n + 1)` and apply bilinearity!
      have hh' := mem_rmCodeZeroConst.1 hh
      have hg_repr := (rmMonomBasis (n + 1)).sum_repr g
      have hh_repr := (rmMonomBasis (n + 1)).sum_repr h
      have hh0 : (rmMonomBasis (n + 1)).repr h ∅ = 0 := by
        have hev := congrFun hh_repr 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rmMonomBasis_apply] at hev
        rw [Finset.sum_eq_single (∅ : Finset (Fin (n + 1)))] at hev
        · simpa [rmMonom_apply, hh'.2] using hev
        · intro T _ hTne
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hTne
          have hprod : rmMonom (n + 1) T 0 = 0 := Finset.prod_eq_zero hj rfl
          simp [hprod]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ ∅))
      have hg_eq : (⟨g, rmCode_mono (by omega) hg⟩ : rmCode (n + 1) d) =
          ∑ S : subsetsLE (n + 1) (3 * d / 4),
            ((rmMonomBasis (n + 1)).repr g S.1) •
              ⟨rmMonom (n + 1) S.1,
                rmMonom_mem_rmCode ((mem_subsetsLE.1 S.2).trans (by omega))⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change g = _
        conv_lhs => rw [← hg_repr]
        funext x
        simp only [Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          rmMonomBasis_apply]
        symm
        calc ∑ S : subsetsLE (n + 1) (3 * d / 4),
                (rmMonomBasis (n + 1)).repr g S.1 * rmMonom (n + 1) S.1 x
            = ∑ S ∈ subsetsLE (n + 1) (3 * d / 4),
                (rmMonomBasis (n + 1)).repr g S * rmMonom (n + 1) S x :=
              Finset.sum_coe_sort (subsetsLE (n + 1) (3 * d / 4))
                (fun S => (rmMonomBasis (n + 1)).repr g S * rmMonom (n + 1) S x)
          _ = ∑ S : Finset (Fin (n + 1)),
                (rmMonomBasis (n + 1)).repr g S * rmMonom (n + 1) S x := by
              refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
              have hc0 : (rmMonomBasis (n + 1)).repr g S = 0 := by
                by_contra hne
                exact hSnot (mem_subsetsLE.2 ((mem_rmCode_iff.1 hg) S hne))
              simp [hc0]
      have hh_eq : (⟨h, rmCode_mono (by omega) hh'.1⟩ : rmCode (n + 1) d) =
          ∑ T : nonemptySubsetsLE n (d / 4),
            ((rmMonomBasis (n + 1)).repr h T.1) •
              ⟨rmMonom (n + 1) T.1,
                rmMonom_mem_rmCode ((mem_nonemptySubsetsLE.1 T.2).2.trans (by omega))⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        change h = _
        conv_lhs => rw [← hh_repr]
        funext x
        simp only [Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          rmMonomBasis_apply]
        symm
        calc ∑ T : nonemptySubsetsLE n (d / 4),
                (rmMonomBasis (n + 1)).repr h T.1 * rmMonom (n + 1) T.1 x
            = ∑ T ∈ nonemptySubsetsLE n (d / 4),
                (rmMonomBasis (n + 1)).repr h T * rmMonom (n + 1) T x :=
              Finset.sum_coe_sort (nonemptySubsetsLE n (d / 4))
                (fun T => (rmMonomBasis (n + 1)).repr h T * rmMonom (n + 1) T x)
          _ = ∑ T : Finset (Fin (n + 1)),
                (rmMonomBasis (n + 1)).repr h T * rmMonom (n + 1) T x := by
              refine Finset.sum_subset (Finset.subset_univ _) fun T _ hTnot => ?_
              by_cases hTe : T = ∅
              · subst hTe; simp [hh0]
              · have hpos : 1 ≤ T.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hTe)
                have hc0 : (rmMonomBasis (n + 1)).repr h T = 0 := by
                  by_contra hne
                  exact hTnot (mem_nonemptySubsetsLE.2 ⟨hpos, (mem_rmCode_iff.1 hh'.1) T hne⟩)
                simp [hc0]
      have hgh_eq : (⟨g * h, hmul_mem hg hh'.1⟩ : rmCode (n + 1) d) =
          ∑ S : subsetsLE (n + 1) (3 * d / 4), ∑ T : nonemptySubsetsLE n (d / 4),
            ((rmMonomBasis (n + 1)).repr g S.1 * (rmMonomBasis (n + 1)).repr h T.1) •
              ⟨rmMonom (n + 1) S.1 * rmMonom (n + 1) T.1,
                hmul_mem (rmMonom_mem_rmCode (mem_subsetsLE.1 S.2))
                  (rmMonom_mem_rmCode (mem_nonemptySubsetsLE.1 T.2).2)⟩ := by
        apply Subtype.ext
        have hg_val := congrArg Subtype.val hg_eq
        have hh_val := congrArg Subtype.val hh_eq
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hg_val hh_val ⊢
        funext x
        have hgx := congrFun hg_val x
        have hhx := congrFun hh_val x
        simp only [Pi.mul_apply, hgx, hhx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
      rw [hgh_eq, hg_eq, hh_eq, map_sum]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      calc ∑ S : subsetsLE (n + 1) (3 * d / 4), ∑ T : nonemptySubsetsLE n (d / 4),
              (rmMonomBasis (n + 1)).repr g S.1 * (rmMonomBasis (n + 1)).repr h T.1 *
                σ ⟨rmMonom (n + 1) S.1 * rmMonom (n + 1) T.1, _⟩
          = ∑ S : subsetsLE (n + 1) (3 * d / 4), ∑ T : nonemptySubsetsLE n (d / 4),
              ∑ i : Fin t,
                ((rmMonomBasis (n + 1)).repr g S.1 *
                  σi i ⟨rmMonom (n + 1) S.1, _⟩) *
                ((rmMonomBasis (n + 1)).repr h T.1 *
                  σi i ⟨rmMonom (n + 1) T.1, _⟩) := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
            rw [hST_monom S.1 (mem_subsetsLE.1 S.2) T, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin t,
              (∑ S : subsetsLE (n + 1) (3 * d / 4),
                (rmMonomBasis (n + 1)).repr g S.1 * σi i ⟨rmMonom (n + 1) S.1, _⟩) *
              (∑ T : nonemptySubsetsLE n (d / 4),
                (rmMonomBasis (n + 1)).repr h T.1 * σi i ⟨rmMonom (n + 1) T.1, _⟩) := by
            symm
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
    -- Sign identity (eq:ks-sign-identity-v3):
    -- `charSign βσ (g * h) * ∏ i, boolAndReal (charSign (βi i) g) (charSign (βi i) h) = 1`.
    have hsign_id : ∀ (g : rmCode (n + 1) (3 * d / 4)) (h : rmCodeZeroConst (n + 1) (d / 4)),
        charSign βσ (g.1 * h.1) *
          ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1) = 1 := by
      intro g h
      have hmult := hmult_poly g h
      have hgh : ∑ a ∈ βσ, (g.1 * h.1) a =
          ∑ i : Fin t, (∑ a ∈ βi i, g.1 a) * (∑ a ∈ βi i, h.1 a) := by
        rw [← hmin.1 (g.1 * h.1) (hmul_mem g.2 (mem_rmCodeZeroConst.1 h.2).1), hmult]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hβi_repr i g.1 (rmCode_mono (by omega) g.2),
          hβi_repr i h.1 (rmCode_mono (by omega) (mem_rmCodeZeroConst.1 h.2).1)]
      have hprod : ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1) =
          (-1 : ℝ) ^ (∑ i : Fin t, (∑ a ∈ βi i, g.1 a) * (∑ a ∈ βi i, h.1 a)).val := by
        have hstep : ∀ (s : Finset (Fin t)),
            (∏ i ∈ s, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) =
              (-1 : ℝ) ^ (∑ i ∈ s, (∑ a ∈ βi i, g.1 a) * (∑ a ∈ βi i, h.1 a)).val := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, charSign_eq_neg_one_pow,
              charSign_eq_neg_one_pow, ← neg_one_pow_mul_eq_boolAndReal]
            set u : ZMod 2 := (∑ a ∈ βi i, g.1 a) * (∑ a ∈ βi i, h.1 a)
            set v : ZMod 2 := ∑ j ∈ s, (∑ a ∈ βi j, g.1 a) * (∑ a ∈ βi j, h.1 a)
            have hval : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rcases hval u with hu | hu <;> rcases hval v with hv | hv
            · rw [hu, hv]; norm_num
            · rw [hu, hv]; simp [ZMod.val_one]
            · rw [hu, hv]; simp [ZMod.val_one]
            · rw [hu, hv, h11]; simp [ZMod.val_one]
        exact hstep Finset.univ
      rw [charSign_eq_neg_one_pow, hprod, hgh, ← pow_add, ← two_mul, pow_mul]
      norm_num
    -- Average over `(g, h) ∈ G × H0` and expand the product into `4 ^ t` correlation terms!
    set G := rmCode (n + 1) (3 * d / 4)
    set H0 := rmCodeZeroConst (n + 1) (d / 4)
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    have hH0pos : (0 : ℝ) < Fintype.card H0 := Nat.cast_pos.2 Fintype.card_pos
    have hdenom_pos : (0 : ℝ) < (Fintype.card G : ℝ) * (Fintype.card H0 : ℝ) :=
      mul_pos hGpos hH0pos
    have havg1 : (∑ g : G, ∑ h : H0,
        charSign βσ (g.1 * h.1) *
          ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) /
        ((Fintype.card G : ℝ) * (Fintype.card H0 : ℝ)) = 1 := by
      have hsum : (∑ g : G, ∑ h : H0,
          charSign βσ (g.1 * h.1) *
            ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) =
          (Fintype.card G : ℝ) * (Fintype.card H0 : ℝ) := by
        simp [hsign_id]
      rw [hsum, div_self hdenom_pos.ne']
    -- Expand `∏ i, boolAndReal ... = ∑ c : Fin t → Fin 4, coeff c * charSign (γ c) g * ...`
    have hexpand : ∀ (g : G) (h : H0),
        charSign βσ (g.1 * h.1) *
          (∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) =
        ∑ c : Fin t → Fin 4,
          (prod_andTerm_collapse βi c Finset.univ).choose *
            (charSign βσ (g.1 * h.1) *
              charSign (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose g.1 *
              charSign (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose_spec.choose
                h.1) := by
      intro g h
      have h1 : (∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) =
          ∑ c : Fin t → Fin 4, ∏ i : Fin t,
            andTermSign (c i) * charSign (andTermG (βi i) (c i)) g.1 *
              charSign (andTermH (βi i) (c i)) h.1 := by
        conv_lhs =>
          arg 2; ext i; rw [boolAndReal_charSign_eq_sum]
        exact Fintype.prod_sum _
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcol := (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose_spec.choose_spec.2
        g.1 h.1
      rw [hcol]
      ring
    -- Apply triangle inequality and `ks_correlation_bound` to each of the `4^t` terms!
    have hbound : (1 : ℝ) ≤
        (4 : ℝ) ^ t * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (-(2 ^ (d / 4 - 2) : ℤ) + 1)) := by
      calc (1 : ℝ) = |(1 : ℝ)| := by norm_num
        _ = |(∑ g : G, ∑ h : H0,
              charSign βσ (g.1 * h.1) *
                ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) /
              ((Fintype.card G : ℝ) * (Fintype.card H0 : ℝ))| := by rw [havg1]
        _ = |∑ c : Fin t → Fin 4,
              (prod_andTerm_collapse βi c Finset.univ).choose *
                ((∑ g : G, ∑ h : H0,
                    charSign βσ (g.1 * h.1) *
                      charSign (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose g.1 *
                      charSign (prod_andTerm_collapse βi c
                        Finset.univ).choose_spec.choose_spec.choose
                        h.1) /
                  ((Fintype.card G : ℝ) * (Fintype.card H0 : ℝ)))| := by
            congr 1
            have hswap : (∑ g : G, ∑ h : H0,
                charSign βσ (g.1 * h.1) *
                  ∏ i : Fin t, boolAndReal (charSign (βi i) g.1) (charSign (βi i) h.1)) =
                ∑ c : Fin t → Fin 4,
                  (prod_andTerm_collapse βi c Finset.univ).choose *
                    (∑ g : G, ∑ h : H0,
                      charSign βσ (g.1 * h.1) *
                        charSign (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose g.1 *
                        charSign (prod_andTerm_collapse βi c
                          Finset.univ).choose_spec.choose_spec.choose h.1) := by
              simp_rw [hexpand]
              calc ∑ g : G, ∑ h : H0, ∑ c : Fin t → Fin 4, _
                  = ∑ g : G, ∑ c : Fin t → Fin 4, ∑ h : H0, _ :=
                    Finset.sum_congr rfl fun g _ => Finset.sum_comm
                _ = ∑ c : Fin t → Fin 4, ∑ g : G, ∑ h : H0, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun c _ => by
                    simp_rw [Finset.mul_sum]
            rw [hswap, Finset.sum_div]
            refine Finset.sum_congr rfl fun c _ => by rw [mul_div_assoc]
        _ ≤ ∑ c : Fin t → Fin 4,
              |(prod_andTerm_collapse βi c Finset.univ).choose| *
                |(∑ g : G, ∑ h : H0,
                    charSign βσ (g.1 * h.1) *
                      charSign (prod_andTerm_collapse βi c Finset.univ).choose_spec.choose g.1 *
                      charSign (prod_andTerm_collapse βi c
                        Finset.univ).choose_spec.choose_spec.choose
                        h.1) /
                  ((Fintype.card G : ℝ) * (Fintype.card H0 : ℝ))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact le_of_eq (Finset.sum_congr rfl fun c _ => abs_mul _ _)
        _ ≤ ∑ _c : Fin t → Fin 4,
              (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (-(2 ^ (d / 4 - 2) : ℤ) + 1) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hc_abs : |(prod_andTerm_collapse βi c Finset.univ).choose| = (1 / 2 : ℝ) ^ t := by
              have h := (prod_andTerm_collapse βi c
                Finset.univ).choose_spec.choose_spec.choose_spec.1
              simpa using h
            exact mul_le_mul (le_of_eq hc_abs)
              (ks_correlation_bound hd8 hd4 σ hmin hlarge _ _) (abs_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ t * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (-(2 ^ (d / 4 - 2) : ℤ) + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
            simp
    -- Simplify RHS to `2 ^ (t + 1 - 2^(d/4 - 2)) < 1`!
    have hlt1 : (4 : ℝ) ^ t * ((1 / 2 : ℝ) ^ t * (2 : ℝ) ^ (-(2 ^ (d / 4 - 2) : ℤ) + 1)) < 1 := by
      have h42 : (4 : ℝ) ^ t * (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ t := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, h42, ← zpow_natCast (2 : ℝ) t, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((t : ℤ) + (-(2 ^ (d / 4 - 2) : ℤ) + 1)) < 0 := by
        have htd' : ((t + 1 : ℕ) : ℤ) < ((2 ^ (d / 4 - 2) : ℕ) : ℤ) := Int.ofNat_lt.2 htd
        push_cast at htd'
        omega
      calc (2 : ℝ) ^ ((t : ℤ) + (-(2 ^ (d / 4 - 2) : ℤ) + 1))
          < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hexp
        _ = 1 := zpow_zero 2
    linarith

/-- Helper: if $t \ge 1$, $4 \mid d$, and $d \ge 32 \ln(t + 1)$, then $d \ge 8$ and
$t + 1 < 2^{d / 4 - 2}$. -/
theorem superpos_degree_threshold {t d : ℕ} (ht : 1 ≤ t) (hd4 : 4 ∣ d)
    (hd : 32 * Real.log ((t : ℝ) + 1) ≤ (d : ℝ)) :
    8 ≤ d ∧ t + 1 < 2 ^ (d / 4 - 2) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hlogt : Real.log 2 ≤ Real.log ((t : ℝ) + 1) := by
    refine Real.log_le_log (by norm_num) ?_
    have : (2 : ℕ) ≤ t + 1 := by omega
    exact_mod_cast this
  have hd16_real : (16 : ℝ) ≤ (d : ℝ) := by linarith
  have hd16 : 16 ≤ d := by exact_mod_cast hd16_real
  obtain ⟨k, rfl⟩ := hd4
  have hk4 : 4 ≤ k := by omega
  have hdk : 4 * k / 4 = k := by omega
  refine ⟨by omega, ?_⟩
  rw [hdk]
  have hk_half : (k : ℝ) / 2 ≤ ((k - 2 : ℕ) : ℝ) := by
    have h1 : k ≤ 2 * (k - 2) := by omega
    have h1' : (k : ℝ) ≤ 2 * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hlt_log : Real.log ((t : ℝ) + 1) < Real.log ((2 : ℝ) ^ (k - 2)) := by
    rw [Real.log_pow]
    have h1 : Real.log ((t : ℝ) + 1) ≤ (k : ℝ) / 8 := by
      have : (4 * k : ℝ) = ((4 * k : ℕ) : ℝ) := by push_cast; ring
      linarith
    have h2 : (k : ℝ) / 8 < (k : ℝ) / 4 := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      linarith
    have h3 : (k : ℝ) / 4 ≤ ((k - 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    linarith
  have hlt_real : ((t : ℝ) + 1) < (2 : ℝ) ^ (k - 2) :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).1 hlt_log
  exact_mod_cast hlt_real

/-- **Theorem 3.7 (NO soundness, logarithmic form matching paper statement)**:
With explicit constant $c = 32$: for $t \ge 1$, $4 \mid d$, and
$d \ge \max(8, 32 \ln(t + 1))$, any $t$ assignments satisfying $\mathcal{Q}(\varphi, d)$ in
superposition have zero aggregate assignment. -/
theorem superposQuadSystem_soundness_log {n d t : ℕ} (ht : 1 ≤ t) (hd4 : 4 ∣ d)
    (hd : max (8 : ℝ) (32 * Real.log ((t : ℝ) + 1)) ≤ (d : ℝ)) {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable)
    (τ : Fin t → nonemptySubsetsLE n d → ZMod 2)
    (hsup : ∀ g ∈ superposQuadSystem n d φ, SatisfiesInSuperposition g τ) :
    ∀ S : nonemptySubsetsLE n d, aggregateAssignment τ S = 0 := by
  have ⟨hd8, htd⟩ := superpos_degree_threshold ht hd4 (le_trans (le_max_right _ _) hd)
  exact superposQuadSystem_soundness hd8 hd4 htd h3 hvars hunsat τ hsup

end Papers.arxiv_2605_11545
