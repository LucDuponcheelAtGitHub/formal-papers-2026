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

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Papers.arxiv_2605_11545.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# NP-Hardness of Boolean `QuadEq` over Any Finite Field (Lemma 4.1)

This module proves **Lemma 4.1** (`lem:quadeq-source-elementary`) of Guruswami, Ren, and Tang
(`arXiv:2605.11545`): over any finite field $K$, the Boolean quadratic equation problem
`BoolQuadEq K` is NP-hard under deterministic polynomial-time reductions.

The reduction `threeSATToBoolQuadEq K` reduces `Cslib.Complexity.ThreeSAT` to `BoolQuadEq K` by
encoding original Boolean variable $v$ at even index $2 v$ and introducing one auxiliary variable
$w_j = 2 j + 1$ per $3$-clause $C_j = \ell_1 \vee \ell_2 \vee \ell_3$ with the strictly
squarefree equations $h_{\ell_1} h_{\ell_2} - w_j = 0$ (reduced modulo $x_i^2 = x_i$ if
$\ell_1, \ell_2$ share a variable) and $w_j h_{\ell_3} = 0$.

## Main definitions

* `Papers.arxiv_2605_11545.threeSATToBoolQuadEq`: deterministic polynomial-time reduction from
  `ThreeSAT` to `BoolQuadEq K`.

## Main results

* `Papers.arxiv_2605_11545.mem_BoolQuadEq_threeSATToBoolQuadEq_iff`: exact correctness
  `threeSATToBoolQuadEq K φ ∈ BoolQuadEq K ↔ φ ∈ ThreeSAT`.
* `Papers.arxiv_2605_11545.computableInPolyTime_threeSATToBoolQuadEq`: polynomial-time
  computability certificate under `encCNF` and `encBoolQuadSystem (encFinField K)`.
* `Papers.arxiv_2605_11545.boolQuadEq_npHard`: **Lemma 4.1** — `BoolQuadEq K` is `NPHard`.
-/

public section

namespace Papers.arxiv_2605_11545

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Clause-level squarefree quadratic gadgets over an arbitrary ring/field `K` -/

/-- Value of the false-literal linear form $h_\ell(a) \in K$ for a literal $\ell$ whose variable
`v` is placed at even coordinate `2 * v`: $1 - a_{2v}$ if $\ell = (v, \mathrm{true})$, and
$a_{2v}$ if $\ell = (v, \mathrm{false})$. -/
@[expose] def quadFalseLitVal (K : Type*) [Ring K] (l : Literal ℕ) (a : ℕ → K) : K :=
  if l.2 then 1 - a (2 * l.1) else a (2 * l.1)

/-- Linear `SquarefreeQuadPoly K` representing $h_\ell(x)$. -/
@[expose] def quadFalseLitPoly (K : Type*) [Ring K] (l : Literal ℕ) : SquarefreeQuadPoly K :=
  if l.2 then ⟨1, [(2 * l.1, -1)], []⟩ else ⟨0, [(2 * l.1, 1)], []⟩

theorem quadFalseLitPoly_isSquarefree (K : Type*) [Ring K] (l : Literal ℕ) :
    (quadFalseLitPoly K l).IsSquarefree := by
  rw [SquarefreeQuadPoly.isSquarefree_iff]
  dsimp [quadFalseLitPoly]
  split_ifs <;> simp

theorem quadFalseLitPoly_eval (K : Type*) [Ring K] (l : Literal ℕ) (a : ℕ → K) :
    (quadFalseLitPoly K l).eval a = quadFalseLitVal K l a := by
  rw [SquarefreeQuadPoly.eval_eq_sum]
  dsimp [quadFalseLitPoly, quadFalseLitVal]
  split_ifs <;> simp [sub_eq_add_neg]

/-- Strictly squarefree `SquarefreeQuadPoly K` representing $h_{\ell_1}(x) h_{\ell_2}(x)$ modulo
$x_i^2 = x_i$. -/
@[expose] def quadFalseLitProd (K : Type*) [Ring K] (l₁ l₂ : Literal ℕ) : SquarefreeQuadPoly K :=
  if l₁.1 == l₂.1 then
    if l₁.2 == l₂.2 then quadFalseLitPoly K l₁
    else ⟨0, [], []⟩
  else
    if l₁.2 then
      if l₂.2 then ⟨1, [(2 * l₁.1, -1), (2 * l₂.1, -1)], [(2 * l₁.1, 2 * l₂.1, 1)]⟩
      else ⟨0, [(2 * l₂.1, 1)], [(2 * l₁.1, 2 * l₂.1, -1)]⟩
    else
      if l₂.2 then ⟨0, [(2 * l₁.1, 1)], [(2 * l₁.1, 2 * l₂.1, -1)]⟩
      else ⟨0, [], [(2 * l₁.1, 2 * l₂.1, 1)]⟩

theorem quadFalseLitProd_isSquarefree (K : Type*) [Ring K] (l₁ l₂ : Literal ℕ) :
    (quadFalseLitProd K l₁ l₂).IsSquarefree := by
  dsimp [quadFalseLitProd]
  split_ifs with h1 h2
  · exact quadFalseLitPoly_isSquarefree K l₁
  · rw [SquarefreeQuadPoly.isSquarefree_iff]; simp
  all_goals
    rw [SquarefreeQuadPoly.isSquarefree_iff]
    simp only [List.mem_singleton, forall_eq]
    have hne : l₁.1 ≠ l₂.1 := by simpa using h1
    omega

theorem quadFalseLitProd_eval (K : Type*) [CommRing K] (l₁ l₂ : Literal ℕ) {a : ℕ → K}
    (ha : IsBoolVec a) :
    (quadFalseLitProd K l₁ l₂).eval a = quadFalseLitVal K l₁ a * quadFalseLitVal K l₂ a := by
  dsimp [quadFalseLitProd, quadFalseLitVal]
  by_cases h1 : (l₁.1 == l₂.1) = true
  · have hv : l₁.1 = l₂.1 := by simpa using h1
    rw [ite_eq_left h1]
    cases hl1 : l₁.2 <;> cases hl2 : l₂.2
    · simp only [beq_self_eq_true, ↓reduceIte, quadFalseLitPoly_eval, quadFalseLitVal, hl1,
        Bool.false_eq_true, hv]
      rcases ha (2 * l₂.1) with h0 | h0 <;> simp [h0]
    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        SquarefreeQuadPoly.eval_eq_sum, List.map_nil, List.sum_nil, add_zero, hv]
      rcases ha (2 * l₂.1) with h0 | h0 <;> simp [h0]
    · simp only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte, SquarefreeQuadPoly.eval_eq_sum,
        List.map_nil, List.sum_nil, add_zero, hv]
      rcases ha (2 * l₂.1) with h0 | h0 <;> simp [h0]
    · simp only [beq_self_eq_true, ↓reduceIte, quadFalseLitPoly_eval, quadFalseLitVal, hl1, hv]
      rcases ha (2 * l₂.1) with h0 | h0 <;> simp [h0]
  · rw [ite_eq_right h1]
    cases hl1 : l₁.2 <;> cases hl2 : l₂.2 <;>
      simp [SquarefreeQuadPoly.eval_eq_sum] <;> ring

/-- Quadratic equations encoding a clause `c` of length `≤ 3` with auxiliary variable
`w = 2 * j + 1`. -/
@[expose] def quadClauseEqs (K : Type*) [Ring K] (j : ℕ) (c : Clause ℕ) : BoolQuadSystem K :=
  match c with
  | [] => [⟨1, [], []⟩]
  | [l₁] => [quadFalseLitPoly K l₁]
  | [l₁, l₂] => [quadFalseLitProd K l₁ l₂]
  | [l₁, l₂, l₃] =>
    let w := 2 * j + 1
    let p12 := quadFalseLitProd K l₁ l₂
    let eq1 : SquarefreeQuadPoly K := ⟨p12.constCoeff, (w, -1) :: p12.linTerms, p12.quadTerms⟩
    let eq2 : SquarefreeQuadPoly K :=
      if l₃.2 then ⟨0, [(w, 1)], [(w, 2 * l₃.1, -1)]⟩
      else ⟨0, [], [(w, 2 * l₃.1, 1)]⟩
    [eq1, eq2]
  | _ :: _ :: _ :: _ :: _ => [⟨1, [], []⟩]

theorem quadClauseEqs_isSquarefree (K : Type*) [Ring K] (j : ℕ) (c : Clause ℕ) :
    ∀ f ∈ quadClauseEqs K j c, f.IsSquarefree := by
  match c with
  | [] => simp [quadClauseEqs, SquarefreeQuadPoly.isSquarefree_iff]
  | [l₁] =>
    simp only [quadClauseEqs, List.mem_singleton, forall_eq]
    exact quadFalseLitPoly_isSquarefree K l₁
  | [l₁, l₂] =>
    simp only [quadClauseEqs, List.mem_singleton, forall_eq]
    exact quadFalseLitProd_isSquarefree K l₁ l₂
  | [l₁, l₂, l₃] =>
    intro f hf
    simp only [quadClauseEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact quadFalseLitProd_isSquarefree K l₁ l₂
    · rw [SquarefreeQuadPoly.isSquarefree_iff]
      split_ifs <;> simp <;> omega
  | _ :: _ :: _ :: _ :: _ => simp [quadClauseEqs, SquarefreeQuadPoly.isSquarefree_iff]

/-- **Lemma 4.1 reduction**: map a 3-CNF `φ` to a Boolean `QuadEq` system over `K`. If `φ` has any
clause of length `> 3`, emit `[1 = 0]`. -/
@[expose] def threeSATToBoolQuadEq (K : Type*) [Ring K] (φ : CNF ℕ) : BoolQuadSystem K :=
  if φ.all fun c => decide (c.length ≤ 3) then
    φ.zipIdx.flatMap fun p => quadClauseEqs K p.2 p.1
  else [⟨1, [], []⟩]

/-- Correctness of the `ThreeSAT` to `BoolQuadEq K` reduction (Lemma 4.1). -/
theorem mem_BoolQuadEq_threeSATToBoolQuadEq_iff (K : Type*) [Field K] (φ : CNF ℕ) :
    threeSATToBoolQuadEq K φ ∈ BoolQuadEq K ↔ φ ∈ ThreeSAT := by
  classical
  constructor
  · rintro ⟨_, a, haBool, haEq⟩
    by_cases h3 : (φ.all fun c => decide (c.length ≤ 3)) = true
    · have h3' : ∀ c ∈ φ, c.length ≤ 3 := by
        simpa [List.all_eq_true, decide_eq_true_eq] using h3
      refine ⟨h3', ?_⟩
      let τ : ℕ → Bool := fun v => decide (a (2 * v) = 1)
      refine ⟨τ, (CNF.eval_eq_true_iff τ φ).2 fun c hc => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      have hmem_zip : (φ[j], j) ∈ φ.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by simp [hj])
      have hc_eqs : ∀ f ∈ quadClauseEqs K j φ[j], f.eval a = 0 := fun f hf =>
        haEq f (by
          simp only [threeSATToBoolQuadEq, ite_eq_left h3]
          exact List.mem_flatMap.2 ⟨(φ[j], j), hmem_zip, hf⟩)
      have hlit : ∀ l : Literal ℕ, quadFalseLitVal K l a = 0 → Literal.eval τ l = true := by
        intro l hl
        rw [Literal.eval_eq_true_iff]
        dsimp [quadFalseLitVal] at hl
        rcases haBool (2 * l.1) with h0 | h1 <;> cases hl2 : l.2
        · simp [τ, h0]
        · simp [hl2, h0] at hl
        · simp [hl2, h1] at hl
        · simp [τ, h1]
      have hlen := h3' φ[j] (List.getElem_mem hj)
      match hc_eq : φ[j] with
      | [] =>
        have h10 := hc_eqs ⟨1, [], []⟩ (by simp [hc_eq, quadClauseEqs])
        simp [SquarefreeQuadPoly.eval_eq_sum] at h10
      | [l₁] =>
        have h0 := hc_eqs (quadFalseLitPoly K l₁) (by simp [hc_eq, quadClauseEqs])
        rw [quadFalseLitPoly_eval] at h0
        simp [Clause.eval, hlit l₁ h0]
      | [l₁, l₂] =>
        have h0 := hc_eqs (quadFalseLitProd K l₁ l₂) (by simp [hc_eq, quadClauseEqs])
        rw [quadFalseLitProd_eval K l₁ l₂ haBool, mul_eq_zero] at h0
        rcases h0 with h0 | h0 <;> simp [Clause.eval, hlit _ h0]
      | [l₁, l₂, l₃] =>
        let w := 2 * j + 1
        let p12 := quadFalseLitProd K l₁ l₂
        have heq1 := hc_eqs ⟨p12.constCoeff, (w, -1) :: p12.linTerms, p12.quadTerms⟩
          (by simp [hc_eq, quadClauseEqs, w, p12])
        have heq2 := hc_eqs (if l₃.2 then ⟨0, [(w, 1)], [(w, 2 * l₃.1, -1)]⟩
            else ⟨0, [], [(w, 2 * l₃.1, 1)]⟩)
          (by simp [hc_eq, quadClauseEqs, w])
        have hw_eq : a w = quadFalseLitVal K l₁ a * quadFalseLitVal K l₂ a := by
          have hp12 : p12.eval a = quadFalseLitVal K l₁ a * quadFalseLitVal K l₂ a :=
            quadFalseLitProd_eval K l₁ l₂ haBool
          simp only [SquarefreeQuadPoly.eval_eq_sum, List.map_cons, List.sum_cons,
            neg_one_mul] at heq1
          simp only [SquarefreeQuadPoly.eval_eq_sum] at hp12
          linear_combination hp12 - heq1
        have hprod3 : a w * quadFalseLitVal K l₃ a = 0 := by
          cases hl3 : l₃.2
          · simp only [hl3, Bool.false_eq_true, ↓reduceIte, SquarefreeQuadPoly.eval_eq_sum,
              List.map_nil,
              List.sum_nil, add_zero, zero_add, List.map_cons, List.sum_cons, one_mul] at heq2
            simpa [quadFalseLitVal, hl3] using heq2
          · simp only [hl3, ↓reduceIte, SquarefreeQuadPoly.eval_eq_sum, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, zero_add, one_mul, neg_one_mul] at heq2
            rw [quadFalseLitVal, ite_eq_left hl3, mul_sub, mul_one, sub_eq_add_neg]
            linear_combination heq2
        rw [hw_eq, mul_eq_zero, mul_eq_zero] at hprod3
        rcases hprod3 with (h0 | h0) | h0 <;> simp [Clause.eval, hlit _ h0]
      | _ :: _ :: _ :: _ :: _ => simp [hc_eq] at hlen; omega
    · exfalso
      have h10 := haEq ⟨1, [], []⟩ (by simp [threeSATToBoolQuadEq, h3])
      simp [SquarefreeQuadPoly.eval_eq_sum] at h10
  · rintro ⟨h3, τ, hτ⟩
    have h3b : (φ.all fun c => decide (c.length ≤ 3)) = true :=
      List.all_eq_true.2 fun c hc => decide_eq_true (h3 c hc)
    refine ⟨?_, ?_⟩
    · intro f hf
      simp only [threeSATToBoolQuadEq, ite_eq_left h3b, List.mem_flatMap] at hf
      rcases hf with ⟨⟨c, j⟩, _, hf⟩
      exact quadClauseEqs_isSquarefree K j c f hf
    · -- Construct the Boolean assignment `a : ℕ → K`: even indices from `τ`, odd from `p12`.
      let aEven : ℕ → K := fun n => if τ (n / 2) then 1 else 0
      let a : ℕ → K := fun n =>
        if n % 2 = 0 then if τ (n / 2) then 1 else 0
        else
          match φ[n / 2]? with
          | some [l₁, l₂, _] => quadFalseLitVal K l₁ aEven * quadFalseLitVal K l₂ aEven
          | _ => 0
      have haEven_eq : ∀ v : ℕ, a (2 * v) = aEven (2 * v) := fun v => by
        simp [a, aEven]
      have hlit_eq : ∀ l : Literal ℕ, quadFalseLitVal K l a = quadFalseLitVal K l aEven := fun l =>
        by simp [quadFalseLitVal, haEven_eq]
      have hlit_bool : ∀ l : Literal ℕ, quadFalseLitVal K l aEven = 0 ∨
          quadFalseLitVal K l aEven = 1 := fun l => by
        dsimp [quadFalseLitVal, aEven]
        cases l.2 <;> cases τ (2 * l.1 / 2) <;> simp
      have haBool : IsBoolVec a := fun n => by
        dsimp only [a]
        by_cases hmod : n % 2 = 0
        · rw [ite_eq_left hmod]; cases τ (n / 2) <;> simp
        · rw [ite_eq_right hmod]
          rcases φ[n / 2]? with _ | c
          · exact Or.inl rfl
          · match c with
            | [l₁, l₂, _] =>
              dsimp only
              rcases hlit_bool l₁ with h1 | h1 <;> rcases hlit_bool l₂ with h2 | h2
              · left; rw [h1, zero_mul]
              · left; rw [h1, zero_mul]
              · left; rw [h2, mul_zero]
              · right; rw [h1, h2, mul_one]
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact Or.inl rfl
      refine ⟨a, haBool, fun f hf => ?_⟩
      simp only [threeSATToBoolQuadEq, ite_eq_left h3b, List.mem_flatMap] at hf
      rcases hf with ⟨⟨c, j⟩, hcj, hf⟩
      have hj : φ[j]? = some c := List.mem_zipIdx_iff_getElem?.1 hcj
      have hc_mem : c ∈ φ := by
        obtain ⟨hjlt, hget⟩ := List.getElem?_eq_some_iff.1 hj
        rw [← hget]
        exact List.getElem_mem hjlt
      have hc_sat : c.eval τ = true := (CNF.eval_eq_true_iff τ φ).1 hτ c hc_mem
      have hlit_zero : ∀ l : Literal ℕ, Literal.eval τ l = true → quadFalseLitVal K l a = 0 := by
        intro l hl
        rw [Literal.eval_eq_true_iff] at hl
        rw [hlit_eq]
        simp only [quadFalseLitVal, aEven, Nat.mul_div_right _ (by omega : 0 < 2)]
        cases hl2 : l.2 <;> simp [hl, hl2]
      have hlen := h3 c hc_mem
      match c with
      | [] => simp [Clause.eval] at hc_sat
      | [l₁] =>
        simp only [quadClauseEqs, List.mem_singleton] at hf
        subst hf
        rw [quadFalseLitPoly_eval]
        exact hlit_zero l₁ (by simpa [Clause.eval] using hc_sat)
      | [l₁, l₂] =>
        simp only [quadClauseEqs, List.mem_singleton] at hf
        subst hf
        rw [quadFalseLitProd_eval K l₁ l₂ haBool]
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true] at hc_sat
        rcases hc_sat with h | h
        · rw [hlit_zero l₁ h, zero_mul]
        · rw [hlit_zero l₂ h, mul_zero]
      | [l₁, l₂, l₃] =>
        simp only [quadClauseEqs, List.mem_cons, List.not_mem_nil, or_false] at hf
        have haw : a (2 * j + 1) = quadFalseLitVal K l₁ a * quadFalseLitVal K l₂ a := by
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simp [a, hdiv, hj, hlit_eq]
        rcases hf with rfl | rfl
        · have hp12 := quadFalseLitProd_eval K l₁ l₂ haBool
          simp only [SquarefreeQuadPoly.eval_eq_sum, List.map_cons, List.sum_cons,
            neg_one_mul] at hp12 ⊢
          rw [haw]
          linear_combination hp12
        · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true] at hc_sat
          have hprod3 : a (2 * j + 1) * quadFalseLitVal K l₃ a = 0 := by
            rw [haw]
            rcases hc_sat with h | h | h
            · rw [hlit_zero l₁ h, zero_mul, zero_mul]
            · rw [hlit_zero l₂ h, mul_zero, zero_mul]
            · rw [hlit_zero l₃ h, mul_zero]
          cases hl3 : l₃.2
          · simp only [Bool.false_eq_true, ↓reduceIte, SquarefreeQuadPoly.eval_eq_sum, List.map_nil,
              List.sum_nil, add_zero, zero_add, List.map_cons, List.sum_cons, one_mul]
            simpa [quadFalseLitVal, hl3] using hprod3
          · simp only [↓reduceIte, SquarefreeQuadPoly.eval_eq_sum, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, zero_add, one_mul, neg_one_mul]
            rw [quadFalseLitVal, ite_eq_left hl3] at hprod3
            linear_combination hprod3
      | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

/-! ### 2. Polynomial-time computability of `threeSATToBoolQuadEq` (Lemma 4.1) -/

private theorem computableInPolyTime_mkQuadPoly {α K : Type} [Fintype K]
    {encIn : α ↪ List Bool}
    {c : α → K} {lt : α → List (ℕ × K)} {qt : α → List (ℕ × ℕ × K)}
    (hc : ComputableInPolyTime c encIn (encFinField K))
    (hlt : ComputableInPolyTime lt encIn (encList (encPair encNat (encFinField K))))
    (hqt : ComputableInPolyTime qt encIn
      (encList (encPair encNat (encPair encNat (encFinField K))))) :
    ComputableInPolyTime (fun x => (⟨c x, lt x, qt x⟩ : SquarefreeQuadPoly K))
      encIn (encSquarefreeQuadPoly (encFinField K)) :=
  (hc.prod (hlt.prod hqt)).of_enc_eq fun _ => rfl

/-- `threeSATToBoolQuadEq K` is computable in deterministic polynomial time under `encCNF` and
`encBoolQuadSystem (encFinField K)`. -/
theorem computableInPolyTime_threeSATToBoolQuadEq (K : Type) [Field K] [Fintype K] :
    ComputableInPolyTime (threeSATToBoolQuadEq K) encCNF (encBoolQuadSystem (encFinField K)) := by
  let encK := encFinField K
  let encP := encSquarefreeQuadPoly encK
  let encL := encPair encNat encBool
  let encC := encList encL
  -- Helper: `quadFalseLitPoly K` is poly-time on `Literal ℕ`.
  have hFalseLit : ComputableInPolyTime (quadFalseLitPoly K) encL encP := by
    have hpos : ComputableInPolyTime
        (fun l : Literal ℕ => (⟨(1 : K), [(2 * l.1, (-1 : K))], []⟩ : SquarefreeQuadPoly K))
        encL encP := by
      refine computableInPolyTime_mkQuadPoly (.const (1 : K)) ?_ (.const [])
      have h2v : ComputableInPolyTime (fun l : Literal ℕ => 2 * l.1) encL encNat := by
        simpa [two_mul] using
          ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encBool)
            (ComputableInPolyTime.fst encNat encBool)
      exact ComputableInPolyTime.cons' (h2v.prod (.const (-1 : K))) (.const [])
    have hneg : ComputableInPolyTime
        (fun l : Literal ℕ => (⟨(0 : K), [(2 * l.1, (1 : K))], []⟩ : SquarefreeQuadPoly K))
        encL encP := by
      refine computableInPolyTime_mkQuadPoly (.const (0 : K)) ?_ (.const [])
      have h2v : ComputableInPolyTime (fun l : Literal ℕ => 2 * l.1) encL encNat := by
        simpa [two_mul] using
          ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encBool)
            (ComputableInPolyTime.fst encNat encBool)
      exact ComputableInPolyTime.cons' (h2v.prod (.const (1 : K))) (.const [])
    exact (ComputableInPolyTime.snd encNat encBool).ite' hpos hneg
  -- Helper: `quadFalseLitProd K` is poly-time on `Literal ℕ × Literal ℕ`.
  have hFalseProd : ComputableInPolyTime
      (fun p : Literal ℕ × Literal ℕ => quadFalseLitProd K p.1 p.2) (encPair encL encL) encP := by
    let encLL := encPair encL encL
    have hv1 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.1.1) encLL encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.fst encL encL)
    have hv2 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.2.1) encLL encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp (ComputableInPolyTime.snd encL encL)
    have hb1 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.1.2) encLL encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.fst encL encL)
    have hb2 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => p.2.2) encLL encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp (ComputableInPolyTime.snd encL encL)
    have h2v1 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => 2 * p.1.1) encLL encNat := by
      simpa [two_mul] using ComputableInPolyTime.binary_add' hv1 hv1
    have h2v2 : ComputableInPolyTime (fun p : Literal ℕ × Literal ℕ => 2 * p.2.1) encLL encNat := by
      simpa [two_mul] using ComputableInPolyTime.binary_add' hv2 hv2
    have hSame : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ => if p.1.2 == p.2.2 then quadFalseLitPoly K p.1
          else (⟨0, [], []⟩ : SquarefreeQuadPoly K)) encLL encP :=
      (hb1.beq hb2).ite' (hFalseLit.comp (ComputableInPolyTime.fst encL encL))
        (.const (⟨0, [], []⟩ : SquarefreeQuadPoly K))
    have hTT : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ =>
          (⟨(1 : K), [(2 * p.1.1, -1), (2 * p.2.1, -1)], [(2 * p.1.1, 2 * p.2.1, 1)]⟩ :
            SquarefreeQuadPoly K)) encLL encP :=
      computableInPolyTime_mkQuadPoly (.const 1)
        (ComputableInPolyTime.cons' (h2v1.prod (.const (-1)))
          (ComputableInPolyTime.cons' (h2v2.prod (.const (-1))) (.const [])))
        (ComputableInPolyTime.cons' (h2v1.prod (h2v2.prod (.const 1))) (.const []))
    have hTF : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ =>
          (⟨(0 : K), [(2 * p.2.1, 1)], [(2 * p.1.1, 2 * p.2.1, -1)]⟩ :
            SquarefreeQuadPoly K)) encLL encP :=
      computableInPolyTime_mkQuadPoly (.const 0)
        (ComputableInPolyTime.cons' (h2v2.prod (.const 1)) (.const []))
        (ComputableInPolyTime.cons' (h2v1.prod (h2v2.prod (.const (-1)))) (.const []))
    have hFT : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ =>
          (⟨(0 : K), [(2 * p.1.1, 1)], [(2 * p.1.1, 2 * p.2.1, -1)]⟩ :
            SquarefreeQuadPoly K)) encLL encP :=
      computableInPolyTime_mkQuadPoly (.const 0)
        (ComputableInPolyTime.cons' (h2v1.prod (.const 1)) (.const []))
        (ComputableInPolyTime.cons' (h2v1.prod (h2v2.prod (.const (-1)))) (.const []))
    have hFF : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ =>
          (⟨(0 : K), [], [(2 * p.1.1, 2 * p.2.1, 1)]⟩ : SquarefreeQuadPoly K)) encLL encP :=
      computableInPolyTime_mkQuadPoly (.const 0) (.const [])
        (ComputableInPolyTime.cons' (h2v1.prod (h2v2.prod (.const 1))) (.const []))
    have hDiff : ComputableInPolyTime
        (fun p : Literal ℕ × Literal ℕ =>
          if p.1.2 then
            if p.2.2 then ⟨(1 : K), [(2 * p.1.1, -1), (2 * p.2.1, -1)],
              [(2 * p.1.1, 2 * p.2.1, 1)]⟩
            else ⟨0, [(2 * p.2.1, 1)], [(2 * p.1.1, 2 * p.2.1, -1)]⟩
          else
            if p.2.2 then ⟨0, [(2 * p.1.1, 1)], [(2 * p.1.1, 2 * p.2.1, -1)]⟩
            else ⟨0, [], [(2 * p.1.1, 2 * p.2.1, 1)]⟩) encLL encP :=
      hb1.ite' (hb2.ite' hTT hTF) (hb2.ite' hFT hFF)
    exact (hv1.beq hv2).ite' hSame hDiff
  -- Helper: `quadClauseEqs K p.2 p.1` is poly-time on `Clause ℕ × ℕ` (with `p.2` in `encUnary`).
  have hClause : ComputableInPolyTime
      (fun p : Clause ℕ × ℕ => quadClauseEqs K p.2 p.1)
      (encPair encC encUnary) (encList encP) := by
    let encCU := encPair encC encUnary
    have hc : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.1) encCU encC :=
      ComputableInPolyTime.fst encC encUnary
    have hj : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.2) encCU encUnary :=
      ComputableInPolyTime.snd encC encUnary
    have hlen : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.1.length) encCU encUnary :=
      (ComputableInPolyTime.length encL).comp hc
    have hl0 : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.1.headD (0, false)) encCU encL :=
      ComputableInPolyTime.listHeadDWithInput hc (.const (0, false))
    have ht1 : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.1.tail) encCU encC :=
      (ComputableInPolyTime.listTail encL).comp hc
    have hl1 : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ => p.1.tail.headD (0, false)) encCU encL :=
      ComputableInPolyTime.listHeadDWithInput ht1 (.const (0, false))
    have ht2 : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.1.tail.tail) encCU encC :=
      (ComputableInPolyTime.listTail encL).comp ht1
    have hl2 : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ => p.1.tail.tail.headD (0, false)) encCU encL :=
      ComputableInPolyTime.listHeadDWithInput ht2 (.const (0, false))
    have hw : ComputableInPolyTime (fun p : Clause ℕ × ℕ => 2 * p.2 + 1) encCU encNat := by
      have hw_u : ComputableInPolyTime (fun p : Clause ℕ × ℕ => p.2 + p.2 + 1) encCU encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hj hj) (.const 1)
      convert (ComputableInPolyTime.unary_to_binary.comp hw_u) using 1
      funext p; dsimp; omega
    have hCase1 : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ => [quadFalseLitPoly K (p.1.headD (0, false))])
        encCU (encList encP) :=
      ComputableInPolyTime.cons' (hFalseLit.comp hl0) (.const [])
    have hCase2 : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ =>
          [quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))])
        encCU (encList encP) :=
      ComputableInPolyTime.cons' (hFalseProd.comp (hl0.prod hl1)) (.const [])
    have hCase3 : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ =>
          let w := 2 * p.2 + 1
          let p12 := quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))
          let l3 := p.1.tail.tail.headD (0, false)
          let eq1 : SquarefreeQuadPoly K :=
            ⟨p12.constCoeff, (w, -1) :: p12.linTerms, p12.quadTerms⟩
          let eq2 : SquarefreeQuadPoly K :=
            if l3.2 then ⟨0, [(w, 1)], [(w, 2 * l3.1, -1)]⟩
            else ⟨0, [], [(w, 2 * l3.1, 1)]⟩
          [eq1, eq2]) encCU (encList encP) := by
      have hp12 := hFalseProd.comp (hl0.prod hl1)
      have hp12_body : ComputableInPolyTime
          (fun p : Clause ℕ × ℕ =>
            let q := quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))
            (q.constCoeff, (q.linTerms, q.quadTerms)))
          encCU (encPair encK (encPair (encList (encPair encNat encK))
            (encList (encPair encNat (encPair encNat encK))))) :=
        hp12.of_enc_eq fun _ => rfl
      have hcc := (ComputableInPolyTime.fst _ _).comp hp12_body
      have hlt :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hp12_body)
      have hqt :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp12_body)
      have heq1 : ComputableInPolyTime
          (fun p : Clause ℕ × ℕ =>
            let q := quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))
            (⟨q.constCoeff, (2 * p.2 + 1, -1) :: q.linTerms, q.quadTerms⟩ : SquarefreeQuadPoly K))
          encCU encP :=
        computableInPolyTime_mkQuadPoly hcc
          (ComputableInPolyTime.cons' (hw.prod (.const (-1 : K))) hlt) hqt
      have hv3 : ComputableInPolyTime
          (fun p : Clause ℕ × ℕ => 2 * (p.1.tail.tail.headD (0, false)).1) encCU encNat := by
        have h3v := (ComputableInPolyTime.fst encNat encBool).comp hl2
        simpa [two_mul] using ComputableInPolyTime.binary_add' h3v h3v
      have hb3 : ComputableInPolyTime
          (fun p : Clause ℕ × ℕ => (p.1.tail.tail.headD (0, false)).2) encCU encBool :=
        (ComputableInPolyTime.snd encNat encBool).comp hl2
      have heq2 : ComputableInPolyTime
          (fun p : Clause ℕ × ℕ =>
            let w := 2 * p.2 + 1
            let l3 := p.1.tail.tail.headD (0, false)
            (if l3.2 then ⟨0, [(w, 1)], [(w, 2 * l3.1, -1)]⟩
              else ⟨0, [], [(w, 2 * l3.1, 1)]⟩ : SquarefreeQuadPoly K)) encCU encP :=
        hb3.ite'
          (computableInPolyTime_mkQuadPoly (.const 0)
            (ComputableInPolyTime.cons' (hw.prod (.const 1)) (.const []))
            (ComputableInPolyTime.cons' (hw.prod (hv3.prod (.const (-1)))) (.const [])))
          (computableInPolyTime_mkQuadPoly (.const 0) (.const [])
            (ComputableInPolyTime.cons' (hw.prod (hv3.prod (.const 1))) (.const [])))
      exact ComputableInPolyTime.cons' heq1 (ComputableInPolyTime.cons' heq2 (.const []))
    have hComb : ComputableInPolyTime
        (fun p : Clause ℕ × ℕ =>
          if p.1.length == 1 then [quadFalseLitPoly K (p.1.headD (0, false))]
          else if p.1.length == 2 then
            [quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))]
          else if p.1.length == 3 then
            let w := 2 * p.2 + 1
            let p12 := quadFalseLitProd K (p.1.headD (0, false)) (p.1.tail.headD (0, false))
            let l3 := p.1.tail.tail.headD (0, false)
            [⟨p12.constCoeff, (w, -1) :: p12.linTerms, p12.quadTerms⟩,
              if l3.2 then ⟨0, [(w, 1)], [(w, 2 * l3.1, -1)]⟩
              else ⟨0, [], [(w, 2 * l3.1, 1)]⟩]
          else [⟨1, [], []⟩]) encCU (encList encP) :=
      (ComputableInPolyTime.unary_beq hlen (.const 1)).ite' hCase1
        ((ComputableInPolyTime.unary_beq hlen (.const 2)).ite' hCase2
          ((ComputableInPolyTime.unary_beq hlen (.const 3)).ite' hCase3
            (.const [(⟨1, [], []⟩ : SquarefreeQuadPoly K)])))
    convert hComb using 1
    funext ⟨c, j⟩
    match c with
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl
  -- Combine the outer guard and `flatMap` over `φ.zipIdx`.
  have hGuard : ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3))
      encCNF encBool := by
    have hle3 : ComputableInPolyTime (fun c : Clause ℕ => decide (c.length ≤ 3)) encC encBool :=
      ComputableInPolyTime.unary_le' (ComputableInPolyTime.length encL) (.const 3)
    exact ComputableInPolyTime.allWith (par := fun _ : CNF ℕ => ()) (list := id)
      (hle3.comp (ComputableInPolyTime.snd (encUnit) encC)) (.const ()) .id'
  have hMain : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.zipIdx.flatMap fun p => quadClauseEqs K p.2 p.1)
      encCNF (encList encP) :=
    ComputableInPolyTime.flatMapWith
      (hClause.comp (ComputableInPolyTime.snd encUnit (encPair encC encUnary)))
      (.const ()) (ComputableInPolyTime.zipIdx encC)
  exact hGuard.ite' hMain (.const [(⟨1, [], []⟩ : SquarefreeQuadPoly K)])

/-- **Lemma 4.1 (`lem:quadeq-source-elementary`)**: over any finite field `K`, Boolean `QuadEq`
(`BoolQuadEq K`) is NP-hard under deterministic polynomial-time reductions. -/
theorem boolQuadEq_npHard (K : Type) [Field K] [Fintype K] :
    Cslib.Complexity.NPHard (encBoolQuadSystem (encFinField K)) (BoolQuadEq K) := by
  refine ThreeSAT_npHard.trans ⟨threeSATToBoolQuadEq K,
    computableInPolyTime_threeSATToBoolQuadEq K, fun φ => ?_⟩
  exact (mem_BoolQuadEq_threeSATToBoolQuadEq_iff K φ).symm

end Papers.arxiv_2605_11545
