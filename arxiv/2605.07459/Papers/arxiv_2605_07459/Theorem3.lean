module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07459.LpHardness
public import Papers.arxiv_2605_07459.KktSystem
public import Papers.arxiv_2605_07459.EtrEmitter
public import CslibFrontier.Computability.Complexity.Classes.ExistsReal

import Mathlib.Data.List.GetD

/-!
# Theorem 3: $\exists\mathbb{R}$ Membership and Full Complexity Classification for $L_p$ RMCs

This module completes the proof of Theorem 3 (`results.tex`;
`appendix/appendix_theorem3.tex`, lines 461–466) of `arXiv:2605.07459`:

* `discRMCLpToETR_mem_ETR_iff`: exact equivalence `x ∈ DiscRMCLp p γ ↔ discRMCLpToETR p γ x ∈ ETR`
  by linking the emitted prefix token stream to the solution set of `CombinedSystemSigma` +
  threshold (`lem_unique_system`).
* `thm_lp_comp_class_etr`: for every integer `p > 1` and constant discount factor `γ ∈ (0, 1)`,
  `DiscRMCLp p γ ∈ Cslib.Complexity.ExistsReal encDiscRMCLp`.
* `thm_lp_comp_class`: unified Theorem 3 combining `$p$-ROOT-SUM`-hardness (Item 1) and
  `∃ℝ` membership (Item 2), together with non-vacuity witnesses on multi-state positive-radius
  gadget RMCs for `p = 2` and `p = 3`.
-/

public section

namespace Papers.arxiv_2605_07459

open Cslib.Complexity Cslib.Logic.RealArithmetic Finset Matrix PaperLib PaperLib.MarkovDecision
open Turing.MultiTapeTM

/-! ### Typed `Term` / `Formula` Mirror and Token Stream Equivalence -/

private def termToTokens {n : ℕ} : Term n → List TermToken
  | .const z => tokConst z
  | .var i => tokVar i.1
  | .add a b => tokAdd (termToTokens a) (termToTokens b)
  | .mul a b => tokMul (termToTokens a) (termToTokens b)

private def formulaToTokens {n : ℕ} : Formula n → List FormulaToken
  | .false => [tagFalse]
  | .eqZero t => tokEqZero (termToTokens t)
  | .ltZero t => tokLtZero (termToTokens t)
  | .not p => tagNot :: formulaToTokens p
  | .and p q => tagAnd :: (formulaToTokens p ++ formulaToTokens q)
  | .or p q => .inr (.inr (.inr (.inr (.inr ())))) :: (formulaToTokens p ++ formulaToTokens q)

private lemma encList_termToTokens {n : ℕ} (t : Term n) :
    encList encTermToken (termToTokens t) = encTerm n t := by
  induction t with
  | const z => exact encList_tokConst n z
  | var i => exact encList_tokVar i
  | add a b iha ihb => exact encList_tokAdd iha ihb
  | mul a b iha ihb => exact encList_tokMul iha ihb

private lemma encList_formulaToTokens {n : ℕ} (φ : Formula n) :
    encList encFormulaToken (formulaToTokens φ) = encFormula n φ := by
  induction φ with
  | false => exact encList_tagFalse n
  | eqZero t => exact encList_tokEqZero (encList_termToTokens t)
  | ltZero t => exact encList_tokLtZero (encList_termToTokens t)
  | not p ih => exact encList_tagNot ih
  | and p q ihp ihq => exact encList_tagAnd ihp ihq
  | or p q ihp ihq =>
    simp only [formulaToTokens, encList_cons, encList_append, ihp, ihq, encFormula_or_apply,
      List.append_nil]
    rfl

private def tmNeg {n : ℕ} (a : Term n) : Term n := .mul (.const (-1)) a
private def tmSub {n : ℕ} (a b : Term n) : Term n := .add a (tmNeg b)

private def tmSum {n : ℕ} : List (Term n) → Term n
  | [] => .const 0
  | a :: as => .add a (tmSum as)

private def tmPow {n : ℕ} (a : Term n) : ℕ → Term n
  | 0 => .const 1
  | k + 1 => .mul a (tmPow a k)

private def fmLeZero {n : ℕ} (t : Term n) : Formula n :=
  .not (.ltZero (tmNeg t))

private def fmConjList {n : ℕ} : List (Formula n) → Formula n
  | [] => .not .false
  | φ :: φs => .and φ (fmConjList φs)

private lemma termToTokens_tmNeg {n : ℕ} (a : Term n) :
    termToTokens (tmNeg a) = tokNeg (termToTokens a) := rfl

private lemma termToTokens_tmSub {n : ℕ} (a b : Term n) :
    termToTokens (tmSub a b) = tokSub (termToTokens a) (termToTokens b) := rfl

private lemma termToTokens_tmSum {n : ℕ} (ts : List (Term n)) :
    termToTokens (tmSum ts) = tokSum (ts.map termToTokens) := by
  induction ts with
  | nil => simp only [tmSum, termToTokens, List.map_nil, tokSum_nil]
  | cons a as ih => simp only [tmSum, termToTokens, List.map_cons, tokSum_cons, ih]

private lemma termToTokens_tmPow {n : ℕ} (a : Term n) (k : ℕ) :
    termToTokens (tmPow a k) = tokPow k (termToTokens a) := by
  induction k with
  | zero => simp only [tmPow, termToTokens, tokPow_zero]
  | succ m ih => simp only [tmPow, termToTokens, tokPow_succ, ih]

private lemma formulaToTokens_fmLeZero {n : ℕ} (t : Term n) :
    formulaToTokens (fmLeZero t) = tokLeZero (termToTokens t) := rfl

private lemma formulaToTokens_fmConjList {n : ℕ} (φs : List (Formula n)) :
    formulaToTokens (fmConjList φs) = tokConjList (φs.map formulaToTokens) := by
  induction φs with
  | nil => simp only [fmConjList, formulaToTokens, List.map_nil, tokConjList_nil]
  | cons φ rest ih =>
    simp only [fmConjList, formulaToTokens, List.map_cons, tokConjList_cons, ih]

private lemma eval_tmNeg {n : ℕ} (α_v : Fin n → ℝ) (a : Term n) :
    (tmNeg a).eval α_v = -a.eval α_v := by
  simp [tmNeg, Term.eval]

private lemma eval_tmSub {n : ℕ} (α_v : Fin n → ℝ) (a b : Term n) :
    (tmSub a b).eval α_v = a.eval α_v - b.eval α_v := by
  simp [tmSub, eval_tmNeg, Term.eval, sub_eq_add_neg]

private lemma eval_tmSum {n : ℕ} (α_v : Fin n → ℝ) (ts : List (Term n)) :
    (tmSum ts).eval α_v = (ts.map fun t ↦ t.eval α_v).sum := by
  induction ts with
  | nil => simp [tmSum, Term.eval]
  | cons a as ih => simp [tmSum, Term.eval, ih]

private lemma eval_tmPow {n : ℕ} (α_v : Fin n → ℝ) (a : Term n) (k : ℕ) :
    (tmPow a k).eval α_v = (a.eval α_v) ^ k := by
  induction k with
  | zero => simp [tmPow, Term.eval]
  | succ m ih => simp [tmPow, Term.eval, ih, pow_succ']

private lemma mem_solutionSet_fmLeZero {n : ℕ} (α_v : Fin n → ℝ) (t : Term n) :
    α_v ∈ (fmLeZero t).solutionSet ↔ t.eval α_v ≤ 0 := by
  simp [fmLeZero, Formula.solutionSet, eval_tmNeg]

private lemma mem_solutionSet_fmConjList {n : ℕ} (α_v : Fin n → ℝ) (φs : List (Formula n)) :
    α_v ∈ (fmConjList φs).solutionSet ↔ ∀ φ ∈ φs, α_v ∈ φ.solutionSet := by
  induction φs with
  | nil => simp [fmConjList, Formula.solutionSet]
  | cons φ rest ih => simp [fmConjList, Formula.solutionSet, ih]

private def typedBellmanList (γ : ℚ) (x : DiscRMCLpInstance) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  (List.range N).attach.map fun ⟨s, hs⟩ ↦
    have hsN : s < N := List.mem_range.mp hs
    let c_s := x.costs.getD s 0
    let sumTerm := tmSum ((List.range N).attach.map fun ⟨t, ht⟩ ↦
      have htN : t < N := List.mem_range.mp ht
      .mul (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩) (.var ⟨idxV N t, idxV_lt htN⟩))
    let lhs := tmSub
      (tmSub (.mul (.const ((c_s.den * γ.den : ℕ) : ℤ)) (.var ⟨idxV N s, idxV_lt hsN⟩))
        (.const (c_s.num * (γ.den : ℤ))))
      (.mul (.const ((c_s.den : ℤ) * γ.num)) sumTerm)
    .eqZero lhs

private def typedKktZero (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  let row_s := x.nominal.getD s []
  (List.range N).attach.map fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp ht
    let pHat := row_s.getD t 0
    .eqZero (tmSub (.mul (.const (pHat.den : ℤ)) (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩))
      (.const pHat.num))

private def typedCSum1 (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  [Formula.eqZero (tmSub (tmSum ((succRange x N s).attach.map fun ⟨t, ht⟩ ↦
    .var ⟨idxTau N s t, idxTau_lt hsN (List.mem_range.mp (List.mem_of_mem_filter ht))⟩))
    (.const 1))]

private def typedCSupp (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  (nonSuccRange x N s).attach.map fun ⟨t, ht⟩ ↦
    Formula.eqZero (.var ⟨idxTau N s t,
      idxTau_lt hsN (List.mem_range.mp (List.mem_of_mem_filter ht))⟩)

private def typedCNn (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  (List.range N).attach.map fun ⟨t, ht⟩ ↦
    fmLeZero (tmNeg (.var ⟨idxTau N s t, idxTau_lt hsN (List.mem_range.mp ht)⟩))

private def typedCUp (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  let row_s := x.nominal.getD s []
  (List.range N).attach.map fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp ht
    let pHat := row_s.getD t 0
    fmLeZero (tmSub
      (tmSub (.mul (.const (pHat.den : ℤ)) (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩))
        (.const pHat.num))
      (.mul (.const (pHat.den : ℤ)) (.var ⟨idxY N s t, idxY_lt hsN htN⟩)))

private def typedCLo (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  let row_s := x.nominal.getD s []
  (List.range N).attach.map fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp ht
    let pHat := row_s.getD t 0
    fmLeZero (tmSub
      (tmSub (.const pHat.num)
        (.mul (.const (pHat.den : ℤ)) (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩)))
      (.mul (.const (pHat.den : ℤ)) (.var ⟨idxY N s t, idxY_lt hsN htN⟩)))

private def typedLpDiff (p : ℕ) (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    Term (numETRVariables x.costs.length) :=
  let N := x.costs.length
  let δ_s := x.radii.getD s 0
  tmSub
    (.mul (.const ((δ_s.den : ℤ) ^ p))
      (tmSum ((succRange x N s).attach.map fun ⟨t, ht⟩ ↦
        tmPow (.var ⟨idxY N s t, idxY_lt hsN (List.mem_range.mp (List.mem_of_mem_filter ht))⟩) p)))
    (.const (δ_s.num ^ p))

private def typedCLp (p : ℕ) (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  [fmLeZero (typedLpDiff p x s hsN)]

private def typedDSign (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  ((succRange x N s).attach.flatMap fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp (List.mem_of_mem_filter ht)
    [fmLeZero (tmNeg (.var ⟨idxMuNn N s t, idxMuNn_lt hsN htN⟩)),
     fmLeZero (tmNeg (.var ⟨idxMuUp N s t, idxMuUp_lt hsN htN⟩)),
     fmLeZero (tmNeg (.var ⟨idxMuLo N s t, idxMuLo_lt hsN htN⟩))]) ++
    [fmLeZero (tmNeg (.var ⟨idxMuLp N s, idxMuLp_lt hsN⟩))]

private def typedCsList (p : ℕ) (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  let row_s := x.nominal.getD s []
  (((succRange x N s).attach.flatMap fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp (List.mem_of_mem_filter ht)
    let pHat := row_s.getD t 0
    let upTerm := tmSub
      (tmSub (.mul (.const (pHat.den : ℤ)) (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩))
        (.const pHat.num))
      (.mul (.const (pHat.den : ℤ)) (.var ⟨idxY N s t, idxY_lt hsN htN⟩))
    let loTerm := tmSub
      (tmSub (.const pHat.num)
        (.mul (.const (pHat.den : ℤ)) (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩)))
      (.mul (.const (pHat.den : ℤ)) (.var ⟨idxY N s t, idxY_lt hsN htN⟩))
    [Formula.eqZero (.mul (.var ⟨idxMuNn N s t, idxMuNn_lt hsN htN⟩)
       (tmNeg (.var ⟨idxTau N s t, idxTau_lt hsN htN⟩))),
     Formula.eqZero (.mul (.var ⟨idxMuUp N s t, idxMuUp_lt hsN htN⟩) upTerm),
     Formula.eqZero (.mul (.var ⟨idxMuLo N s t, idxMuLo_lt hsN htN⟩) loTerm)]) ++
    [Formula.eqZero (.mul (.var ⟨idxMuLp N s, idxMuLp_lt hsN⟩) (typedLpDiff p x s hsN))])

private def typedStatList (p : ℕ) (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  let N := x.costs.length
  (succRange x N s).attach.flatMap fun ⟨t, ht⟩ ↦
    have htN : t < N := List.mem_range.mp (List.mem_of_mem_filter ht)
    let stTau := Term.add
      (tmSub
        (.add
          (tmSub (tmNeg (.var ⟨idxV N t, idxV_lt htN⟩))
            (.var ⟨idxMuNn N s t, idxMuNn_lt hsN htN⟩))
          (.var ⟨idxMuUp N s t, idxMuUp_lt hsN htN⟩))
        (.var ⟨idxMuLo N s t, idxMuLo_lt hsN htN⟩))
      (.var ⟨idxNu N s, idxNu_lt hsN⟩)
    let stY := Term.add
      (tmSub (tmNeg (.var ⟨idxMuUp N s t, idxMuUp_lt hsN htN⟩))
        (.var ⟨idxMuLo N s t, idxMuLo_lt hsN htN⟩))
      (.mul (.mul (.var ⟨idxMuLp N s, idxMuLp_lt hsN⟩) (.const (p : ℤ)))
        (tmPow (.var ⟨idxY N s t, idxY_lt hsN htN⟩) (p - 1)))
    [Formula.eqZero stTau, Formula.eqZero stY]

private def typedStateKkt (p : ℕ) (x : DiscRMCLpInstance) (s : ℕ) (hsN : s < x.costs.length) :
    List (Formula (numETRVariables x.costs.length)) :=
  if decide (x.radii.getD s 0 = 0) then
    typedKktZero x s hsN
  else
    typedCSum1 x s hsN ++ typedCSupp x s hsN ++ typedCNn x s hsN ++
      typedCUp x s hsN ++ typedCLo x s hsN ++ typedCLp p x s hsN ++
      typedDSign x s hsN ++ typedCsList p x s hsN ++ typedStatList p x s hsN

private def typedThreshForm (x : DiscRMCLpInstance) :
    Formula (numETRVariables x.costs.length) :=
  let N := x.costs.length
  fmLeZero (tmSub (.const x.threshold.num)
    (.mul (.const (x.threshold.den : ℤ))
      (.var ⟨idxV N (min N x.queryState), min_query_lt N x.queryState⟩)))

private def typedValidFormula (p : ℕ) (γ : ℚ) (x : DiscRMCLpInstance) :
    Formula (numETRVariables x.costs.length) :=
  let kktList := (List.range x.costs.length).attach.flatMap fun ⟨s, hs⟩ ↦
    typedStateKkt p x s (List.mem_range.mp hs)
  fmConjList (typedBellmanList γ x ++ kktList ++ [typedThreshForm x])

private lemma list_attach_map_eq {α β : Type*} (l : List α)
    (f : {a : α // a ∈ l} → β) (g : α → β)
    (heq : ∀ x : {a : α // a ∈ l}, f x = g x.1) :
    l.attach.map f = l.map g := by
  have hfg : f = g ∘ Subtype.val := funext heq
  rw [hfg, ← List.map_map, List.attach_map_subtype_val]

private lemma list_flatMap_attach_map {α β γ : Type*} (l : List α)
    (f : {a : α // a ∈ l} → List β) (g : β → γ) (h : α → List γ)
    (heq : ∀ x : {a : α // a ∈ l}, (f x).map g = h x.1) :
    (l.attach.flatMap f).map g = l.flatMap h := by
  rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (list_attach_map_eq l (fun x ↦ (f x).map g) h heq)

private lemma formulaToTokens_typedValidFormula (p : ℕ) (γ : ℚ) (x : DiscRMCLpInstance) :
    formulaToTokens (typedValidFormula p γ x) = emitValidFormulaTokens p γ x := by
  unfold typedValidFormula
  rw [emitValidFormulaTokens_eq]
  dsimp only [typedThreshForm]
  rw [formulaToTokens_fmConjList, List.map_append, List.map_append, List.map_singleton]
  refine congrArg tokConjList (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) rfl)
  · unfold typedBellmanList
    rw [List.map_map]
    refine list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨s, _⟩ ↦ ?_
    dsimp only [Function.comp_apply, formulaToTokens]
    rw [termToTokens_tmSub, termToTokens_tmSub]
    dsimp only [termToTokens]
    rw [termToTokens_tmSum, List.map_map]
    refine congrArg
      (fun u ↦ tokEqZero
        (tokSub
          (tokSub (tokMul (tokConst (((x.costs.getD s 0).den * γ.den : ℕ) : ℤ))
            (tokVar (idxV x.costs.length s)))
            (tokConst ((x.costs.getD s 0).num * (γ.den : ℤ))))
          (tokMul (tokConst (((x.costs.getD s 0).den : ℤ) * γ.num)) (tokSum u)))) ?_
    exact list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨_, _⟩ ↦ rfl
  · refine list_flatMap_attach_map (List.range x.costs.length) _ formulaToTokens _ ?_
    rintro ⟨s, hs⟩
    unfold typedStateKkt
    split_ifs with hδ0
    · unfold typedKktZero
      rw [List.map_map]
      exact list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨_, _⟩ ↦ rfl
    · simp only [List.map_append]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
        (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
          ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      · unfold typedCSum1
        simp only [List.map_singleton, formulaToTokens]
        rw [termToTokens_tmSub, termToTokens_tmSum, List.map_map]
        dsimp only [termToTokens]
        refine congrArg (fun u ↦ [tokEqZero (tokSub (tokSum u) (tokConst 1))]) ?_
        exact list_attach_map_eq (succRange x x.costs.length s) _ _ fun ⟨_, _⟩ ↦ rfl
      · unfold typedCSupp
        rw [List.map_map]
        exact list_attach_map_eq (nonSuccRange x x.costs.length s) _ _ fun ⟨_, _⟩ ↦ rfl
      · unfold typedCNn
        rw [List.map_map]
        exact list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨_, _⟩ ↦ rfl
      · unfold typedCUp
        rw [List.map_map]
        exact list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨_, _⟩ ↦ rfl
      · unfold typedCLo
        rw [List.map_map]
        exact list_attach_map_eq (List.range x.costs.length) _ _ fun ⟨_, _⟩ ↦ rfl
      · unfold typedCLp typedLpDiff
        simp only [List.map_singleton]
        rw [formulaToTokens_fmLeZero, termToTokens_tmSub]
        dsimp only [termToTokens]
        rw [termToTokens_tmSum, List.map_map]
        refine congrArg
          (fun u ↦ [tokLeZero (tokSub
            (tokMul (tokConst (((x.radii.getD s 0).den : ℤ) ^ p)) (tokSum u))
            (tokConst ((x.radii.getD s 0).num ^ p)))]) ?_
        exact list_attach_map_eq (succRange x x.costs.length s) _ _
          fun ⟨_, _⟩ ↦ termToTokens_tmPow _ p
      · unfold typedDSign
        rw [List.map_append]
        refine congrArg₂ (· ++ ·) ?_ rfl
        exact list_flatMap_attach_map (succRange x x.costs.length s) _ formulaToTokens _
          fun ⟨_, _⟩ ↦ rfl
      · unfold typedCsList typedLpDiff
        rw [List.map_append]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · exact list_flatMap_attach_map (succRange x x.costs.length s) _ formulaToTokens _
            fun ⟨_, _⟩ ↦ rfl
        · simp only [List.map_singleton, formulaToTokens, termToTokens]
          rw [termToTokens_tmSub]
          dsimp only [termToTokens]
          rw [termToTokens_tmSum, List.map_map]
          refine congrArg
            (fun u ↦ [tokEqZero (tokMul (tokVar (idxMuLp x.costs.length s))
              (tokSub (tokMul (tokConst (((x.radii.getD s 0).den : ℤ) ^ p)) (tokSum u))
                (tokConst ((x.radii.getD s 0).num ^ p))))]) ?_
          exact list_attach_map_eq (succRange x x.costs.length s) _ _
            fun ⟨_, _⟩ ↦ termToTokens_tmPow _ p
      · unfold typedStatList
        refine list_flatMap_attach_map (succRange x x.costs.length s) _ formulaToTokens _ ?_
        rintro ⟨t, _⟩
        simp only [List.map_cons, List.map_nil, formulaToTokens, termToTokens,
          termToTokens_tmSub, termToTokens_tmNeg, termToTokens_tmPow]

/-! ### Packing/Unpacking Assignments and Exact ETR Reduction Correctness -/

private def packETR (N : ℕ) (v : Fin N → ℝ) (τ y : Fin N → Fin N → ℝ)
    (m : Fin N → AdversaryKktMultipliers (Fin N)) (i : Fin (numETRVariables N)) : ℝ :=
  if h0 : i.1 < N then
    v ⟨i.1, h0⟩
  else if h1 : i.1 < N + N * N then
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h1
    let r := i.1 - N
    have hr : r < N * N := by omega
    τ ⟨r / N, (Nat.div_lt_iff_lt_mul hN0).mpr hr⟩ ⟨r % N, Nat.mod_lt r hN0⟩
  else if h2 : i.1 < N + 2 * (N * N) then
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h2
    let r := i.1 - (N + N * N)
    have hr : r < N * N := by omega
    y ⟨r / N, (Nat.div_lt_iff_lt_mul hN0).mpr hr⟩ ⟨r % N, Nat.mod_lt r hN0⟩
  else if h3 : i.1 < N + 3 * (N * N) then
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h3
    let r := i.1 - (N + 2 * (N * N))
    have hr : r < N * N := by omega
    (m ⟨r / N, (Nat.div_lt_iff_lt_mul hN0).mpr hr⟩).muNn ⟨r % N, Nat.mod_lt r hN0⟩
  else if h4 : i.1 < N + 4 * (N * N) then
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h4
    let r := i.1 - (N + 3 * (N * N))
    have hr : r < N * N := by omega
    (m ⟨r / N, (Nat.div_lt_iff_lt_mul hN0).mpr hr⟩).muUp ⟨r % N, Nat.mod_lt r hN0⟩
  else if h5 : i.1 < N + 5 * (N * N) then
    have hN0 : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h5
    let r := i.1 - (N + 4 * (N * N))
    have hr : r < N * N := by omega
    (m ⟨r / N, (Nat.div_lt_iff_lt_mul hN0).mpr hr⟩).muLo ⟨r % N, Nat.mod_lt r hN0⟩
  else if h6 : i.1 < 2 * N + 5 * (N * N) then
    (m ⟨i.1 - (N + 5 * (N * N)), by omega⟩).muLp
  else if h7 : i.1 < 3 * N + 5 * (N * N) then
    (m ⟨i.1 - (2 * N + 5 * (N * N)), by omega⟩).nu
  else
    0

private lemma div_mod_pair {N : ℕ} (s t : Fin N) :
    (s.1 * N + t.1) / N = s.1 ∧ (s.1 * N + t.1) % N = t.1 := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt s.2
  have hdiv : (t.1 + N * s.1) / N = t.1 / N + s.1 := Nat.add_mul_div_left t.1 s.1 hN0
  rw [Nat.div_eq_of_lt t.2, zero_add, Nat.mul_comm, Nat.add_comm] at hdiv
  have hmod : (t.1 + N * s.1) % N = t.1 % N := Nat.add_mul_mod_self_left t.1 N s.1
  rw [Nat.mod_eq_of_lt t.2, Nat.mul_comm, Nat.add_comm] at hmod
  exact ⟨hdiv, hmod⟩

private lemma packETR_projections {N : ℕ} (v : Fin N → ℝ) (τ y : Fin N → Fin N → ℝ)
    (m : Fin N → AdversaryKktMultipliers (Fin N)) (s t : Fin N) :
    packETR N v τ y m ⟨idxV N s.1, idxV_lt s.2⟩ = v s ∧
      packETR N v τ y m ⟨idxTau N s.1 t.1, idxTau_lt s.2 t.2⟩ = τ s t ∧
      packETR N v τ y m ⟨idxY N s.1 t.1, idxY_lt s.2 t.2⟩ = y s t ∧
      packETR N v τ y m ⟨idxMuNn N s.1 t.1, idxMuNn_lt s.2 t.2⟩ = (m s).muNn t ∧
      packETR N v τ y m ⟨idxMuUp N s.1 t.1, idxMuUp_lt s.2 t.2⟩ = (m s).muUp t ∧
      packETR N v τ y m ⟨idxMuLo N s.1 t.1, idxMuLo_lt s.2 t.2⟩ = (m s).muLo t ∧
      packETR N v τ y m ⟨idxMuLp N s.1, idxMuLp_lt s.2⟩ = (m s).muLp ∧
      packETR N v τ y m ⟨idxNu N s.1, idxNu_lt s.2⟩ = (m s).nu := by
  have hp_lt := pair_lt_sq s.2 t.2
  obtain ⟨hd, hm⟩ := div_mod_pair s t
  simp only [idxV_eq, idxTau_eq, idxY_eq, idxMuNn_eq, idxMuUp_eq, idxMuLo_eq, idxMuLp_eq,
    idxNu_eq]
  dsimp only [packETR]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dite_eq_left s.2]
  · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr <;> simp [hd, hm]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr <;> simp [hd, hm]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega)]
    congr <;> simp [hd, hm]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr <;> simp [hd, hm]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr <;> simp [hd, hm]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left (by omega)]
    congr; omega
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr; omega

private lemma rat_clear_den_eq_zero (q : ℚ) (a : ℝ) :
    (q.den : ℝ) * a - (q.num : ℝ) = 0 ↔ a - (q : ℝ) = 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := (Rat.cast_def q)
  rw [hq]
  constructor <;> intro h
  · field_simp [hd_pos.ne'] at h ⊢; linarith
  · field_simp [hd_pos.ne'] at h ⊢; linarith

private lemma rat_clear_den_up_le_zero (q : ℚ) (a y : ℝ) :
    (q.den : ℝ) * a - (q.num : ℝ) - (q.den : ℝ) * y ≤ 0 ↔ a - (q : ℝ) - y ≤ 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := (Rat.cast_def q)
  have hid : (q.den : ℝ) * a - (q.num : ℝ) - (q.den : ℝ) * y =
      (q.den : ℝ) * (a - (q : ℝ) - y) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid]
  exact ⟨fun h ↦ by by_contra hgt; linarith [mul_pos hd_pos (not_le.mp hgt)],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hd_pos.le h⟩

private lemma rat_clear_den_lo_le_zero (q : ℚ) (a y : ℝ) :
    (q.num : ℝ) - (q.den : ℝ) * a - (q.den : ℝ) * y ≤ 0 ↔ (q : ℝ) - a - y ≤ 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := (Rat.cast_def q)
  have hid : (q.num : ℝ) - (q.den : ℝ) * a - (q.den : ℝ) * y =
      (q.den : ℝ) * ((q : ℝ) - a - y) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid]
  exact ⟨fun h ↦ by by_contra hgt; linarith [mul_pos hd_pos (not_le.mp hgt)],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hd_pos.le h⟩

private lemma rat_clear_den_up_mul_eq_zero (q : ℚ) (μ a y : ℝ) :
    μ * ((q.den : ℝ) * a - (q.num : ℝ) - (q.den : ℝ) * y) = 0 ↔
      μ * (a - (q : ℝ) - y) = 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := (Rat.cast_def q)
  have hid : μ * ((q.den : ℝ) * a - (q.num : ℝ) - (q.den : ℝ) * y) =
      (q.den : ℝ) * (μ * (a - (q : ℝ) - y)) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid, mul_eq_zero]
  simp [hd_pos.ne']

private lemma rat_clear_den_lo_mul_eq_zero (q : ℚ) (μ a y : ℝ) :
    μ * ((q.num : ℝ) - (q.den : ℝ) * a - (q.den : ℝ) * y) = 0 ↔
      μ * ((q : ℝ) - a - y) = 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := (Rat.cast_def q)
  have hid : μ * ((q.num : ℝ) - (q.den : ℝ) * a - (q.den : ℝ) * y) =
      (q.den : ℝ) * (μ * ((q : ℝ) - a - y)) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid, mul_eq_zero]
  simp [hd_pos.ne']

private lemma rat_clear_den_pow_le_zero (q : ℚ) (p : ℕ) (S_val : ℝ) :
    ((q.den : ℝ) ^ p) * S_val - (q.num : ℝ) ^ p ≤ 0 ↔ S_val - (q : ℝ) ^ p ≤ 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr q.den_pos) p
  have hq : (q : ℝ) ^ p = (q.num : ℝ) ^ p / (q.den : ℝ) ^ p := by
    rw [Rat.cast_def q, div_pow]
  have hid : ((q.den : ℝ) ^ p) * S_val - (q.num : ℝ) ^ p =
      ((q.den : ℝ) ^ p) * (S_val - (q : ℝ) ^ p) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid]
  exact ⟨fun h ↦ by by_contra hgt; linarith [mul_pos hd_pos (not_le.mp hgt)],
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hd_pos.le h⟩

private lemma rat_clear_den_pow_mul_eq_zero (q : ℚ) (p : ℕ) (μ S_val : ℝ) :
    μ * (((q.den : ℝ) ^ p) * S_val - (q.num : ℝ) ^ p) = 0 ↔
      μ * (S_val - (q : ℝ) ^ p) = 0 := by
  have hd_pos : (0 : ℝ) < (q.den : ℝ) ^ p := pow_pos (Nat.cast_pos.mpr q.den_pos) p
  have hq : (q : ℝ) ^ p = (q.num : ℝ) ^ p / (q.den : ℝ) ^ p := by
    rw [Rat.cast_def q, div_pow]
  have hid : μ * (((q.den : ℝ) ^ p) * S_val - (q.num : ℝ) ^ p) =
      ((q.den : ℝ) ^ p) * (μ * (S_val - (q : ℝ) ^ p)) := by
    rw [hq]; field_simp [hd_pos.ne']
  rw [hid, mul_eq_zero]
  simp [hd_pos.ne']

private lemma forall_mem_append_iff {α : Type*} {l₁ l₂ : List α} {P : α → Prop} :
    (∀ a ∈ l₁ ++ l₂, P a) ↔ (∀ a ∈ l₁, P a) ∧ (∀ a ∈ l₂, P a) := by
  simp only [List.mem_append, or_imp, forall_and]

private lemma attach_range_map_sum_eq_fin {N M : ℕ} (hNM : N = M)
    (f : {t : ℕ // t ∈ List.range N} → ℝ) (g : Fin M → ℝ)
    (hfg : ∀ tx : {t : ℕ // t ∈ List.range N},
      f tx = g ⟨tx.1, (List.mem_range.mp tx.2).trans_eq hNM⟩) :
    ((List.range N).attach.map f).sum = ∑ t : Fin M, g t := by
  have heq : (List.range N).attach.map f =
      (List.range N).map (fun n ↦ if hn : n < M then g ⟨n, hn⟩ else 0) :=
    list_attach_map_eq _ _ _ fun tx ↦ by
      rw [hfg tx, dite_eq_left ((List.mem_range.mp tx.2).trans_eq hNM)]
  rw [heq, hNM, sum_list_range_eq_fin]
  exact sum_congr rfl fun t _ ↦ dite_eq_left t.2

private lemma attach_succRange_map_sum_eq_succFinset {x : DiscRMCLpInstance}
    (hx : x.IsValid) (s : Fin x.numStates)
    (f : {t : ℕ // t ∈ succRange x x.costs.length s.1} → ℝ)
    (g : Fin x.numStates → ℝ)
    (hfg : ∀ tx : {t : ℕ // t ∈ succRange x x.costs.length s.1},
      f tx = g ⟨tx.1, (lt_of_mem_succRange tx.2).trans_eq hx.costs_len⟩) :
    ((succRange x x.costs.length s.1).attach.map f).sum = ∑ t ∈ x.succFinset s, g t := by
  have heq : (succRange x x.costs.length s.1).attach.map f =
      (succRange x x.costs.length s.1).map
        (fun n ↦ if hn : n < x.numStates then g ⟨n, hn⟩ else 0) :=
    list_attach_map_eq _ _ _ fun tx ↦ by
      rw [hfg tx, dite_eq_left ((lt_of_mem_succRange tx.2).trans_eq hx.costs_len)]
  rw [heq, sum_succRange_eq_succFinset x hx s]
  exact sum_congr rfl fun t _ ↦ dite_eq_left t.2

private abbrev unpackV {x : DiscRMCLpInstance} (hx : x.IsValid)
    (α_v : Fin (numETRVariables x.costs.length) → ℝ) (s : Fin x.numStates) : ℝ :=
  α_v ⟨idxV x.costs.length s.1, idxV_lt (hx.costs_len.symm ▸ s.2)⟩

private abbrev unpackTau {x : DiscRMCLpInstance} (hx : x.IsValid)
    (α_v : Fin (numETRVariables x.costs.length) → ℝ) (s t : Fin x.numStates) : ℝ :=
  α_v ⟨idxTau x.costs.length s.1 t.1,
    idxTau_lt (hx.costs_len.symm ▸ s.2) (hx.costs_len.symm ▸ t.2)⟩

private abbrev unpackY {x : DiscRMCLpInstance} (hx : x.IsValid)
    (α_v : Fin (numETRVariables x.costs.length) → ℝ) (s t : Fin x.numStates) : ℝ :=
  α_v ⟨idxY x.costs.length s.1 t.1,
    idxY_lt (hx.costs_len.symm ▸ s.2) (hx.costs_len.symm ▸ t.2)⟩

private abbrev unpackM {x : DiscRMCLpInstance} (hx : x.IsValid)
    (α_v : Fin (numETRVariables x.costs.length) → ℝ) (s : Fin x.numStates) :
    AdversaryKktMultipliers (Fin x.numStates) :=
  { muNn := fun t ↦
      α_v ⟨idxMuNn x.costs.length s.1 t.1,
        idxMuNn_lt (hx.costs_len.symm ▸ s.2) (hx.costs_len.symm ▸ t.2)⟩
    muUp := fun t ↦
      α_v ⟨idxMuUp x.costs.length s.1 t.1,
        idxMuUp_lt (hx.costs_len.symm ▸ s.2) (hx.costs_len.symm ▸ t.2)⟩
    muLo := fun t ↦
      α_v ⟨idxMuLo x.costs.length s.1 t.1,
        idxMuLo_lt (hx.costs_len.symm ▸ s.2) (hx.costs_len.symm ▸ t.2)⟩
    muLp := α_v ⟨idxMuLp x.costs.length s.1, idxMuLp_lt (hx.costs_len.symm ▸ s.2)⟩
    nu := α_v ⟨idxNu x.costs.length s.1, idxNu_lt (hx.costs_len.symm ▸ s.2)⟩ }

private lemma mem_solutionSet_typedBellmanList_iff (γ : ℚ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ) :
    (∀ φ ∈ typedBellmanList γ x, α_v ∈ φ.solutionSet) ↔
      (∀ s : Fin x.numStates,
        unpackV hx α_v s - x.realCost s -
          (γ : ℝ) * (∑ t, unpackTau hx α_v s t * unpackV hx α_v t) = 0) := by
  have hlen := hx.costs_len
  unfold typedBellmanList
  simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h s
    have hs := h ⟨s.1, List.mem_range.mpr (s.2.trans_eq hlen.symm)⟩
    simp only [Formula.solutionSet, Set.mem_ofPred_eq, eval_tmSub, eval_tmSum, List.map_map,
      Function.comp_def, Term.eval] at hs
    rw [attach_range_map_sum_eq_fin hlen _
      (fun t ↦ unpackTau hx α_v s t * unpackV hx α_v t) (fun _ ↦ rfl)] at hs
    set c_s := x.costs.getD s.1 0
    have hc_den : (0 : ℝ) < (c_s.den : ℝ) := Nat.cast_pos.mpr c_s.den_pos
    have hγ_den : (0 : ℝ) < (γ.den : ℝ) := Nat.cast_pos.mpr γ.den_pos
    have hc_eq : x.realCost s = (c_s.num : ℝ) / (c_s.den : ℝ) := Rat.cast_def c_s
    have hγ_eq : (γ : ℝ) = (γ.num : ℝ) / (γ.den : ℝ) := Rat.cast_def γ
    push_cast at hs
    rw [hc_eq, hγ_eq]
    field_simp [hc_den.ne', hγ_den.ne']
    linarith
  · intro h ⟨s, hs_mem⟩
    have hs_lt : s < x.numStates := (List.mem_range.mp hs_mem).trans_eq hlen
    have hs := h ⟨s, hs_lt⟩
    simp only [Formula.solutionSet, Set.mem_ofPred_eq, eval_tmSub, eval_tmSum, List.map_map,
      Function.comp_def, Term.eval]
    rw [attach_range_map_sum_eq_fin hlen _
      (fun t ↦ unpackTau hx α_v ⟨s, hs_lt⟩ t * unpackV hx α_v t) (fun _ ↦ rfl)]
    set c_s := x.costs.getD s 0
    have hc_den : (0 : ℝ) < (c_s.den : ℝ) := Nat.cast_pos.mpr c_s.den_pos
    have hγ_den : (0 : ℝ) < (γ.den : ℝ) := Nat.cast_pos.mpr γ.den_pos
    have hc_eq : x.realCost ⟨s, hs_lt⟩ = (c_s.num : ℝ) / (c_s.den : ℝ) := Rat.cast_def c_s
    have hγ_eq : (γ : ℝ) = (γ.num : ℝ) / (γ.den : ℝ) := Rat.cast_def γ
    rw [hc_eq, hγ_eq] at hs
    field_simp [hc_den.ne', hγ_den.ne'] at hs
    push_cast
    linarith

private lemma mem_solutionSet_typedPrimal_iff (p : ℕ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ)
    (s : Fin x.numStates) (hsN : s.1 < x.costs.length) :
    ((∀ φ ∈ typedCSum1 x s.1 hsN, α_v ∈ φ.solutionSet) ∧
      (∀ φ ∈ typedCSupp x s.1 hsN, α_v ∈ φ.solutionSet) ∧
      (∀ φ ∈ typedCNn x s.1 hsN, α_v ∈ φ.solutionSet) ∧
      (∀ φ ∈ typedCUp x s.1 hsN, α_v ∈ φ.solutionSet) ∧
      (∀ φ ∈ typedCLo x s.1 hsN, α_v ∈ φ.solutionSet) ∧
      (∀ φ ∈ typedCLp p x s.1 hsN, α_v ∈ φ.solutionSet)) ↔
      LpUncertaintyPolyConstraints p (x.succFinset s) (x.realNominal s) (x.realRadius s)
        (unpackTau hx α_v s) (unpackY hx α_v s) := by
  have hlen := hx.costs_len
  have hsum_tau :
      ((tmSum ((succRange x x.costs.length s.1).attach.map fun tx ↦
        Term.var ⟨idxTau x.costs.length s.1 tx.1,
          idxTau_lt hsN (List.mem_range.mp (List.mem_of_mem_filter tx.2))⟩)).eval α_v) =
        ∑ t ∈ x.succFinset s, unpackTau hx α_v s t := by
    rw [eval_tmSum, List.map_map]
    exact attach_succRange_map_sum_eq_succFinset hx s _ (unpackTau hx α_v s) fun _ ↦ rfl
  have hsum_yp :
      ((tmSum ((succRange x x.costs.length s.1).attach.map fun tx ↦
        tmPow (.var ⟨idxY x.costs.length s.1 tx.1,
          idxY_lt hsN (List.mem_range.mp (List.mem_of_mem_filter tx.2))⟩) p)).eval α_v) =
        ∑ t ∈ x.succFinset s, (unpackY hx α_v s t) ^ p := by
    rw [eval_tmSum, List.map_map]
    exact attach_succRange_map_sum_eq_succFinset hx s _ (fun t ↦ (unpackY hx α_v s t) ^ p)
      fun tx ↦ eval_tmPow α_v _ p
  have hb1 : (∀ φ ∈ typedCSum1 x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      (∑ t ∈ x.succFinset s, unpackTau hx α_v s t) - 1 = 0 := by
    unfold typedCSum1
    simp [Formula.solutionSet, eval_tmSub, Term.eval, hsum_tau]
  have hb2 : (∀ φ ∈ typedCSupp x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      ∀ t, t ∉ x.succFinset s → unpackTau hx α_v s t = 0 := by
    unfold typedCSupp
    simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Formula.solutionSet, Set.mem_ofPred_eq, Term.eval]
    exact ⟨fun h t ht ↦ h ⟨t.1, (mem_nonSuccRange_iff x hx s t).mpr ht⟩,
      fun h ⟨t, ht⟩ ↦
        h ⟨t, (lt_of_mem_nonSuccRange ht).trans_eq hlen⟩
          ((mem_nonSuccRange_iff x hx s ⟨t, (lt_of_mem_nonSuccRange ht).trans_eq hlen⟩).mp ht)⟩
  have hb3 : (∀ φ ∈ typedCNn x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      ∀ t, -unpackTau hx α_v s t ≤ 0 := by
    unfold typedCNn
    simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval]
    exact ⟨fun h t ↦ h ⟨t.1, List.mem_range.mpr (t.2.trans_eq hlen.symm)⟩,
      fun h ⟨t, ht⟩ ↦ h ⟨t, (List.mem_range.mp ht).trans_eq hlen⟩⟩
  have hb4 : (∀ φ ∈ typedCUp x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      ∀ t, unpackTau hx α_v s t - x.realNominal s t - unpackY hx α_v s t ≤ 0 := by
    unfold typedCUp
    simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, mem_solutionSet_fmLeZero, eval_tmSub, Term.eval,
      Int.cast_natCast, rat_clear_den_up_le_zero]
    exact ⟨fun h t ↦ h ⟨t.1, List.mem_range.mpr (t.2.trans_eq hlen.symm)⟩,
      fun h ⟨t, ht⟩ ↦ h ⟨t, (List.mem_range.mp ht).trans_eq hlen⟩⟩
  have hb5 : (∀ φ ∈ typedCLo x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      ∀ t, x.realNominal s t - unpackTau hx α_v s t - unpackY hx α_v s t ≤ 0 := by
    unfold typedCLo
    simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, mem_solutionSet_fmLeZero, eval_tmSub, Term.eval,
      Int.cast_natCast, rat_clear_den_lo_le_zero]
    exact ⟨fun h t ↦ h ⟨t.1, List.mem_range.mpr (t.2.trans_eq hlen.symm)⟩,
      fun h ⟨t, ht⟩ ↦ h ⟨t, (List.mem_range.mp ht).trans_eq hlen⟩⟩
  have hb6 : (∀ φ ∈ typedCLp p x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      (∑ t ∈ x.succFinset s, unpackY hx α_v s t ^ p) - x.realRadius s ^ p ≤ 0 := by
    unfold typedCLp typedLpDiff
    simp only [List.mem_singleton, forall_eq, mem_solutionSet_fmLeZero, eval_tmSub,
      Term.eval, Int.cast_pow, Int.cast_natCast, hsum_yp, x.realRadius_eq_ratCast,
      rat_clear_den_pow_le_zero]
  rw [lpUncertaintyPolyConstraints_iff, hb1, hb2, hb3, hb4, hb5, hb6]

private lemma mem_solutionSet_typedDSign_iff {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ)
    (s : Fin x.numStates) (hsN : s.1 < x.costs.length) :
    (∀ φ ∈ typedDSign x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      (∀ t ∈ x.succFinset s,
        -(unpackM hx α_v s).muNn t ≤ 0 ∧ -(unpackM hx α_v s).muUp t ≤ 0 ∧
          -(unpackM hx α_v s).muLo t ≤ 0) ∧
        -(unpackM hx α_v s).muLp ≤ 0 := by
  have hlen := hx.costs_len
  unfold typedDSign
  simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h1 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inl rfl⟩)
      have h2 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inr (Or.inl rfl)⟩)
      have h3 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inr (Or.inr rfl)⟩)
      simp only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · have h4 := h _ (Or.inr rfl)
      simpa only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval] using h4
  · rintro ⟨ht_all, hlp_nn⟩ φ hφ
    rcases hφ with ⟨⟨t, ht⟩, rfl | rfl | rfl⟩ | rfl
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simp only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval]
      exact (ht_all ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)).1
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simp only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval]
      exact (ht_all ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)).2.1
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simp only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval]
      exact (ht_all ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)).2.2
    · simp only [mem_solutionSet_fmLeZero, eval_tmNeg, Term.eval]
      exact hlp_nn

private lemma mem_solutionSet_typedCsList_iff (p : ℕ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ)
    (s : Fin x.numStates) (hsN : s.1 < x.costs.length) :
    (∀ φ ∈ typedCsList p x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      (∀ t ∈ x.succFinset s, (unpackM hx α_v s).muNn t * (-unpackTau hx α_v s t) = 0) ∧
      (∀ t ∈ x.succFinset s,
        (unpackM hx α_v s).muUp t *
          (unpackTau hx α_v s t - x.realNominal s t - unpackY hx α_v s t) = 0) ∧
      (∀ t ∈ x.succFinset s,
        (unpackM hx α_v s).muLo t *
          (x.realNominal s t - unpackTau hx α_v s t - unpackY hx α_v s t) = 0) ∧
      (unpackM hx α_v s).muLp *
        ((∑ t ∈ x.succFinset s, unpackY hx α_v s t ^ p) - x.realRadius s ^ p) = 0 := by
  have hlen := hx.costs_len
  have hsum_yp :
      ((tmSum ((succRange x x.costs.length s.1).attach.map fun tx ↦
        tmPow (.var ⟨idxY x.costs.length s.1 tx.1,
          idxY_lt hsN (List.mem_range.mp (List.mem_of_mem_filter tx.2))⟩) p)).eval α_v) =
        ∑ t ∈ x.succFinset s, (unpackY hx α_v s t) ^ p := by
    rw [eval_tmSum, List.map_map]
    exact attach_succRange_map_sum_eq_succFinset hx s _ (fun t ↦ (unpackY hx α_v s t) ^ p)
      fun tx ↦ eval_tmPow α_v _ p
  unfold typedCsList typedLpDiff
  simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h1 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inl rfl⟩)
      simpa [Formula.solutionSet, Term.eval, eval_tmNeg] using h1
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h2 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inr (Or.inl rfl)⟩)
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_natCast, rat_clear_den_up_mul_eq_zero] at h2
      exact h2
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h3 := h _ (Or.inl ⟨⟨t.1, hmem⟩, Or.inr (Or.inr rfl)⟩)
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_natCast, rat_clear_den_lo_mul_eq_zero] at h3
      exact h3
    · have h4 := h _ (Or.inr rfl)
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_pow, Int.cast_natCast, hsum_yp, rat_clear_den_pow_mul_eq_zero] at h4
      rw [x.realRadius_eq_ratCast]
      exact h4
  · rintro ⟨hcs1, hcs2, hcs3, hcs4⟩ φ hφ
    rcases hφ with ⟨⟨t, ht⟩, rfl | rfl | rfl⟩ | rfl
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simpa [Formula.solutionSet, Term.eval, eval_tmNeg] using
        hcs1 ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_natCast, rat_clear_den_up_mul_eq_zero]
      exact hcs2 ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_natCast, rat_clear_den_lo_mul_eq_zero]
      exact hcs3 ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)
    · simp only [Formula.solutionSet, Set.mem_ofPred_eq, Term.eval, eval_tmSub,
        Int.cast_pow, Int.cast_natCast, hsum_yp, rat_clear_den_pow_mul_eq_zero]
      exact hcs4

private lemma mem_solutionSet_typedStatList_iff (p : ℕ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ)
    (s : Fin x.numStates) (hsN : s.1 < x.costs.length) :
    (∀ φ ∈ typedStatList p x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      (∀ t ∈ x.succFinset s,
        -unpackV hx α_v t - (unpackM hx α_v s).muNn t + (unpackM hx α_v s).muUp t -
          (unpackM hx α_v s).muLo t + (unpackM hx α_v s).nu = 0) ∧
      (∀ t ∈ x.succFinset s,
        -(unpackM hx α_v s).muUp t - (unpackM hx α_v s).muLo t +
          (unpackM hx α_v s).muLp * (p : ℝ) * unpackY hx α_v s t ^ (p - 1) = 0) := by
  have hlen := hx.costs_len
  unfold typedStatList
  simp only [List.mem_flatMap, List.mem_attach, true_and, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h1 := h _ ⟨⟨t.1, hmem⟩, Or.inl rfl⟩
      simpa [Formula.solutionSet, Term.eval, eval_tmSub, eval_tmNeg] using h1
    · have hmem := (mem_succRange_iff x hx s t).mpr ht
      have h2 := h _ ⟨⟨t.1, hmem⟩, Or.inr rfl⟩
      simpa [Formula.solutionSet, Term.eval, eval_tmSub, eval_tmNeg, eval_tmPow] using h2
  · rintro ⟨hst1, hst2⟩ φ ⟨⟨t, ht⟩, rfl | rfl⟩
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simpa [Formula.solutionSet, Term.eval, eval_tmSub, eval_tmNeg] using
        hst1 ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)
    · have htn : t < x.numStates := (lt_of_mem_succRange ht).trans_eq hlen
      simpa [Formula.solutionSet, Term.eval, eval_tmSub, eval_tmNeg, eval_tmPow] using
        hst2 ⟨t, htn⟩ ((mem_succRange_iff x hx s ⟨t, htn⟩).mp ht)

private lemma mem_solutionSet_typedStateKkt_iff (p : ℕ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ)
    (s : Fin x.numStates) (hsN : s.1 < x.costs.length) :
    (∀ φ ∈ typedStateKkt p x s.1 hsN, α_v ∈ φ.solutionSet) ↔
      StateKktPolySystem p (x.succFinset s) (x.realNominal s) (x.realRadius s)
        (unpackV hx α_v) (unpackTau hx α_v s) (unpackY hx α_v s) (unpackM hx α_v s) := by
  have hlen := hx.costs_len
  unfold typedStateKkt
  by_cases hδ0 : x.radii.getD s.1 0 = 0
  · have hδr0 : x.realRadius s = 0 := (x.realRadius_eq_zero_iff s).mpr hδ0
    rw [ite_eq_left (decide_eq_true hδ0), stateKktPolySystem_of_eq_zero _ _ _ hδr0]
    unfold typedKktZero
    simp only [List.mem_map, List.mem_attach, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Formula.solutionSet, Set.mem_ofPred_eq, eval_tmSub, Term.eval,
      Int.cast_natCast, rat_clear_den_eq_zero]
    exact ⟨fun h t ↦ h ⟨t.1, List.mem_range.mpr (t.2.trans_eq hlen.symm)⟩,
      fun h ⟨t, ht⟩ ↦ h ⟨t, (List.mem_range.mp ht).trans_eq hlen⟩⟩
  · have hδr_ne : x.realRadius s ≠ 0 := mt (x.realRadius_eq_zero_iff s).mp hδ0
    have hdec_f : ¬(decide (x.radii.getD s.1 0 = 0) = true) := by
      rw [decide_eq_true_eq]; exact hδ0
    rw [ite_eq_right hdec_f, stateKktPolySystem_of_ne_zero _ _ _ hδr_ne]
    simp only [forall_mem_append_iff, and_assoc]
    have hprimal := mem_solutionSet_typedPrimal_iff p hx α_v s hsN
    have hds := mem_solutionSet_typedDSign_iff hx α_v s hsN
    have hcs := mem_solutionSet_typedCsList_iff p hx α_v s hsN
    have hst := mem_solutionSet_typedStatList_iff p hx α_v s hsN
    constructor
    · rintro ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
      have hp_part := hprimal.mp ⟨b1, b2, b3, b4, b5, b6⟩
      have hds_part := hds.mp b7
      have hcs_part := hcs.mp b8
      have hst_part := hst.mp b9
      exact ⟨hp_part, hds_part.1, hds_part.2, hcs_part.1, hcs_part.2.1, hcs_part.2.2.1,
        hcs_part.2.2.2, hst_part.1, hst_part.2⟩
    · rintro ⟨hp_part, hd1, hd2, hc1, hc2, hc3, hc4, hs1, hs2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hprimal.mpr hp_part
      exact ⟨b1, b2, b3, b4, b5, b6, hds.mpr ⟨hd1, hd2⟩,
        hcs.mpr ⟨hc1, hc2, hc3, hc4⟩, hst.mpr ⟨hs1, hs2⟩⟩

private lemma mem_solutionSet_typedThreshForm_iff {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ) :
    α_v ∈ (typedThreshForm x).solutionSet ↔
      (x.threshold : ℝ) ≤ unpackV hx α_v ⟨x.queryState, hx.query_lt⟩ := by
  unfold typedThreshForm
  rw [mem_solutionSet_fmLeZero, eval_tmSub]
  simp only [Term.eval, Int.cast_natCast]
  have hmin_eq : min x.costs.length x.queryState = x.queryState :=
    Nat.min_eq_right (hx.costs_len.symm ▸ hx.query_lt.le)
  have hvar_eq :
      α_v ⟨idxV x.costs.length (min x.costs.length x.queryState),
        min_query_lt x.costs.length x.queryState⟩ =
        unpackV hx α_v ⟨x.queryState, hx.query_lt⟩ := by
    congr 1; ext; dsimp only; rw [idxV_eq, idxV_eq, hmin_eq]
  rw [hvar_eq]
  have hd_pos : (0 : ℝ) < (x.threshold.den : ℝ) := Nat.cast_pos.mpr x.threshold.den_pos
  rw [Rat.cast_def x.threshold, div_le_iff₀ hd_pos]
  constructor <;> intro h <;> linarith

/-- Exact solution-set semantics of `typedValidFormula p γ x` on a valid instance `x`. -/
private theorem mem_solutionSet_typedValidFormula_iff (p : ℕ) (γ : ℚ) {x : DiscRMCLpInstance}
    (hx : x.IsValid) (α_v : Fin (numETRVariables x.costs.length) → ℝ) :
    let hlen := hx.costs_len
    let v : Fin x.numStates → ℝ := fun s ↦
      α_v ⟨idxV x.costs.length s.1, idxV_lt (hlen.symm ▸ s.2)⟩
    let τ : Fin x.numStates → Fin x.numStates → ℝ := fun s t ↦
      α_v ⟨idxTau x.costs.length s.1 t.1, idxTau_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
    let y : Fin x.numStates → Fin x.numStates → ℝ := fun s t ↦
      α_v ⟨idxY x.costs.length s.1 t.1, idxY_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
    let m : Fin x.numStates → AdversaryKktMultipliers (Fin x.numStates) := fun s ↦
      { muNn := fun t ↦
          α_v ⟨idxMuNn x.costs.length s.1 t.1, idxMuNn_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
        muUp := fun t ↦
          α_v ⟨idxMuUp x.costs.length s.1 t.1, idxMuUp_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
        muLo := fun t ↦
          α_v ⟨idxMuLo x.costs.length s.1 t.1, idxMuLo_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
        muLp := α_v ⟨idxMuLp x.costs.length s.1, idxMuLp_lt (hlen.symm ▸ s.2)⟩
        nu := α_v ⟨idxNu x.costs.length s.1, idxNu_lt (hlen.symm ▸ s.2)⟩ }
    α_v ∈ (typedValidFormula p γ x).solutionSet ↔
      CombinedSystemSigma p (γ : ℝ) x.realCost x.succFinset x.realNominal x.realRadius v τ y m ∧
        (x.threshold : ℝ) ≤ v ⟨x.queryState, hx.query_lt⟩ := by
  intro hlen v τ y m
  unfold typedValidFormula
  rw [mem_solutionSet_fmConjList]
  simp only [forall_mem_append_iff, List.mem_singleton, forall_eq]
  have hkkt_iff :
      (∀ φ ∈ ((List.range x.costs.length).attach.flatMap fun sx ↦
          typedStateKkt p x sx.1 (List.mem_range.mp sx.2)), α_v ∈ φ.solutionSet) ↔
        (∀ s : Fin x.numStates,
          StateKktPolySystem p (x.succFinset s) (x.realNominal s) (x.realRadius s)
            v (τ s) (y s) (m s)) := by
    simp only [List.mem_flatMap, List.mem_attach, true_and, forall_exists_index]
    constructor
    · intro hall s
      have hsN : s.1 < x.costs.length := hlen.symm ▸ s.2
      exact (mem_solutionSet_typedStateKkt_iff p hx α_v s hsN).mp
        fun φ hφ ↦ hall φ ⟨s.1, List.mem_range.mpr hsN⟩ hφ
    · intro hall φ ⟨s, hs_mem⟩ hφ
      have hsN : s < x.costs.length := List.mem_range.mp hs_mem
      have hs_lt : s < x.numStates := hlen ▸ hsN
      exact (mem_solutionSet_typedStateKkt_iff p hx α_v ⟨s, hs_lt⟩ hsN).mpr
        (hall ⟨s, hs_lt⟩) φ hφ
  rw [combinedSystemSigma_iff, mem_solutionSet_typedBellmanList_iff γ hx α_v, hkkt_iff,
    mem_solutionSet_typedThreshForm_iff hx α_v]

/-- Reduction equivalence: for `p > 1` and `γ ∈ (0, 1)`, `x ∈ DiscRMCLp p γ` iff
`discRMCLpToETR p γ x ∈ ETR`. -/
theorem discRMCLpToETR_mem_ETR_iff {p : ℕ} (hp : 1 < p) {γ : ℚ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x : DiscRMCLpInstance) :
    x ∈ DiscRMCLp p γ ↔ discRMCLpToETR p γ x ∈ ETR := by
  have hγ₀_r : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ₀
  have hγ₁_r : (γ : ℝ) < 1 := by exact_mod_cast hγ₁
  by_cases hval : checkIsValid x = true
  · rw [discRMCLpToETR_of_checkIsValid_true p γ hval, ← formulaToTokens_typedValidFormula,
      encList_formulaToTokens, encFormula_mem_ETR]
    have hx : x.IsValid := (checkIsValid_eq_true_iff x).mp hval
    let M_rmc := x.toRMC p hx
    constructor
    · rintro ⟨hx', hγ₀', hγ₁', hle⟩
      have hopt_eq : (x.toRMC p hx').optimalValue hγ₀' hγ₁' ⟨x.queryState, hx'.query_lt⟩ =
          M_rmc.optimalValue hγ₀_r.le hγ₁_r ⟨x.queryState, hx.query_lt⟩ := rfl
      rw [hopt_eq] at hle
      obtain ⟨τ_opt, hfeas, hpol_val, -⟩ :=
        M_rmc.toRobustMarkovChain.exists_optimalPolicy hγ₀_r.le hγ₁_r
      have hsys_ex : ∃ (y : Fin x.numStates → Fin x.numStates → ℝ)
          (m : Fin x.numStates → AdversaryKktMultipliers (Fin x.numStates)),
          CombinedSystemSigma p (γ : ℝ) x.realCost x.succFinset x.realNominal x.realRadius
            (M_rmc.optimalValue hγ₀_r.le hγ₁_r) τ_opt y m := by
        exact (lem_unique_system hp hγ₀_r hγ₁_r M_rmc x.realNominal x.realRadius
          (x.realNominal_mem_simplexOnSucc hx) (x.realRadius_nonneg hx)
          (x.toRMC_uncertainty_eq hp.le hx)
          (M_rmc.optimalValue hγ₀_r.le hγ₁_r) τ_opt).mpr ⟨rfl, hfeas, hpol_val⟩
      obtain ⟨y, m, hsigma⟩ := hsys_ex
      have hlen : x.costs.length = x.numStates := hx.costs_len
      let vStar := M_rmc.optimalValue hγ₀_r.le hγ₁_r
      let α_raw : Fin (numETRVariables x.numStates) → ℝ := packETR x.numStates vStar τ_opt y m
      let α_v : Fin (numETRVariables x.costs.length) → ℝ := fun i ↦
        α_raw ⟨i.1, hlen ▸ i.2⟩
      refine ⟨α_v, (mem_solutionSet_typedValidFormula_iff p γ hx α_v).mpr ?_⟩
      have hv_eq : (fun s : Fin x.numStates ↦
          α_v ⟨idxV x.costs.length s.1, idxV_lt (hlen.symm ▸ s.2)⟩) = vStar := by
        ext s
        have hp_proj := (packETR_projections vStar τ_opt y m s s).1
        dsimp only [α_v, α_raw] at hp_proj ⊢
        convert hp_proj using 2
        ext; dsimp only; rw [hlen]
      have hτ_eq : (fun s t : Fin x.numStates ↦
          α_v ⟨idxTau x.costs.length s.1 t.1,
            idxTau_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩) = τ_opt := by
        ext s t
        have hp_proj := (packETR_projections vStar τ_opt y m s t).2.1
        dsimp only [α_v, α_raw] at hp_proj ⊢
        convert hp_proj using 2
        ext; dsimp only; rw [hlen]
      have hy_eq : (fun s t : Fin x.numStates ↦
          α_v ⟨idxY x.costs.length s.1 t.1,
            idxY_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩) = y := by
        ext s t
        have hp_proj := (packETR_projections vStar τ_opt y m s t).2.2.1
        dsimp only [α_v, α_raw] at hp_proj ⊢
        convert hp_proj using 2
        ext; dsimp only; rw [hlen]
      have hm_eq : (fun s : Fin x.numStates ↦
          ({ muNn := fun t ↦ α_v ⟨idxMuNn x.costs.length s.1 t.1,
               idxMuNn_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
             muUp := fun t ↦ α_v ⟨idxMuUp x.costs.length s.1 t.1,
               idxMuUp_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
             muLo := fun t ↦ α_v ⟨idxMuLo x.costs.length s.1 t.1,
               idxMuLo_lt (hlen.symm ▸ s.2) (hlen.symm ▸ t.2)⟩
             muLp := α_v ⟨idxMuLp x.costs.length s.1, idxMuLp_lt (hlen.symm ▸ s.2)⟩
             nu := α_v ⟨idxNu x.costs.length s.1, idxNu_lt (hlen.symm ▸ s.2)⟩ } :
            AdversaryKktMultipliers (Fin x.numStates))) = m := by
        ext s t
        · have hp_proj := (packETR_projections vStar τ_opt y m s t).2.2.2.1
          dsimp only [α_v, α_raw] at hp_proj ⊢
          convert hp_proj using 2; ext; dsimp only; rw [hlen]
        · have hp_proj := (packETR_projections vStar τ_opt y m s t).2.2.2.2.1
          dsimp only [α_v, α_raw] at hp_proj ⊢
          convert hp_proj using 2; ext; dsimp only; rw [hlen]
        · have hp_proj := (packETR_projections vStar τ_opt y m s t).2.2.2.2.2.1
          dsimp only [α_v, α_raw] at hp_proj ⊢
          convert hp_proj using 2; ext; dsimp only; rw [hlen]
        · have hp_proj := (packETR_projections vStar τ_opt y m s s).2.2.2.2.2.2.1
          dsimp only [α_v, α_raw] at hp_proj ⊢
          convert hp_proj using 2; ext; dsimp only; rw [hlen]
        · have hp_proj := (packETR_projections vStar τ_opt y m s s).2.2.2.2.2.2.2
          dsimp only [α_v, α_raw] at hp_proj ⊢
          convert hp_proj using 2; ext; dsimp only; rw [hlen]
      rw [hv_eq, hτ_eq, hy_eq, hm_eq]
      exact ⟨hsigma, hle⟩
    · rintro ⟨α_v, hsol⟩
      obtain ⟨hsigma, hthr⟩ := (mem_solutionSet_typedValidFormula_iff p γ hx α_v).mp hsol
      obtain ⟨hv_opt, -⟩ :=
        (lem_unique_system hp hγ₀_r hγ₁_r M_rmc x.realNominal x.realRadius
          (x.realNominal_mem_simplexOnSucc hx) (x.realRadius_nonneg hx)
          (x.toRMC_uncertainty_eq hp.le hx) _ _).mp ⟨_, _, hsigma⟩
      rw [hv_opt] at hthr
      exact ⟨hx, hγ₀_r.le, hγ₁_r, hthr⟩
  · rw [discRMCLpToETR_of_checkIsValid_false p γ hval, encList_tagFalse 0, encFormula_mem_ETR]
    have hnot_valid : ¬x.IsValid := mt (checkIsValid_eq_true_iff x).mpr hval
    simp only [Formula.solutionSet, Set.not_nonempty_empty, iff_false]
    rintro ⟨hx, -⟩
    exact hnot_valid hx

/-! ### Theorem 3 (`thm:lp-comp-class`): Item 2 (`∃ℝ`), Unified Classification & Witnesses -/

/-- **Theorem 3, Item 2 (`thm:lp-comp-class` — `∃ℝ` membership)**
(`results.tex`, lines 146–152; `appendix_theorem3.tex`, lines 461–466):
for every integer `p > 1` and constant discount factor `γ ∈ (0, 1)`, the decision version of
Problem `DiscRMC` with $L_p$ uncertainty sets (`DiscRMCLp p γ`) belongs to `∃ℝ`
(`Cslib.Complexity.ExistsReal encDiscRMCLp`). -/
theorem thm_lp_comp_class_etr {p : ℕ} (hp : 1 < p) {γ : ℚ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    DiscRMCLp p γ ∈ ExistsReal encDiscRMCLp :=
  ⟨discRMCLpToETR p γ, computableInPolyTime_discRMCLpToETR p γ,
    discRMCLpToETR_mem_ETR_iff hp hγ₀ hγ₁⟩

/-- **Theorem 3 (`thm:lp-comp-class`)** (`results.tex`, lines 146–153):
for every integer `p > 1` and constant discount factor `γ ∈ (0, 1)`:
1. `DiscRMCLp p γ` is `$p$-ROOT-SUM`-hard (`PolyTimeHard (@PRootSumClass p)`).
2. `DiscRMCLp p γ` belongs to `∃ℝ` (`Cslib.Complexity.ExistsReal encDiscRMCLp`). -/
theorem thm_lp_comp_class {p : ℕ} (hp : 1 < p) {γ : ℚ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    PolyTimeHard (@PRootSumClass p) encDiscRMCLp (DiscRMCLp p γ) ∧
      DiscRMCLp p γ ∈ ExistsReal encDiscRMCLp :=
  ⟨thm_lp_comp_class_hard hp hγ₀ hγ₁, thm_lp_comp_class_etr hp hγ₀ hγ₁⟩

/-- Non-vacuity witness for Theorem 3 at `p = 2, 3` (`γ = 1 / 2`): instantiates both items of
`thm_lp_comp_class` alongside multi-state positive-radius gadget RMCs (`≥ 4` states, `δ > 0`)
witnessing both `YES` (`∈ DiscRMCLp` and mapped into `ETR`) and `NO` (`∉ DiscRMCLp` and mapped
outside `ETR`) instances. -/
theorem witness_theorem3_nonvacuous :
    let yes2 := pqRootSumToDiscRMCLp 2 (1 / 2) ⟨[1], 1⟩
    let no2 := pqRootSumToDiscRMCLp 2 (1 / 2) ⟨[1], 2⟩
    let yes3 := pqRootSumToDiscRMCLp 3 (1 / 2) ⟨[1], 1⟩
    (PolyTimeHard (@PRootSumClass 2) encDiscRMCLp (DiscRMCLp 2 (1 / 2)) ∧
      DiscRMCLp 2 (1 / 2) ∈ ExistsReal encDiscRMCLp) ∧
    (PolyTimeHard (@PRootSumClass 3) encDiscRMCLp (DiscRMCLp 3 (1 / 2)) ∧
      DiscRMCLp 3 (1 / 2) ∈ ExistsReal encDiscRMCLp) ∧
    4 ≤ yes2.numStates ∧ yes2.IsValid ∧
    yes2 ∈ DiscRMCLp 2 (1 / 2) ∧ discRMCLpToETR 2 (1 / 2) yes2 ∈ ETR ∧
    no2 ∉ DiscRMCLp 2 (1 / 2) ∧ discRMCLpToETR 2 (1 / 2) no2 ∉ ETR ∧
    yes3 ∈ DiscRMCLp 3 (1 / 2) ∧ discRMCLpToETR 3 (1 / 2) yes3 ∈ ETR := by
  dsimp only
  have hp2 : 1 < 2 := by decide
  have hp3 : 1 < 3 := by decide
  have hγ0 : (0 : ℚ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℚ) < 1 := by norm_num
  have hyes_rs : ∀ p : ℕ, 1 < p → (⟨[1], 1⟩ : RootSumInstance) ∈ PQRootSum p (p - 1) := by
    intro p hp
    rw [mem_PQRootSum_iff, realPowListSum_cons, realPowListSum_nil]
    norm_num
  have hno_rs : (⟨[1], 2⟩ : RootSumInstance) ∉ PQRootSum 2 (2 - 1) := by
    rw [mem_PQRootSum_iff, realPowListSum_cons, realPowListSum_nil]
    norm_num
  have hyes2 : pqRootSumToDiscRMCLp 2 (1 / 2) ⟨[1], 1⟩ ∈ DiscRMCLp 2 (1 / 2) :=
    (pqRootSumToDiscRMCLp_mem_iff hp2 hγ0 hγ1 _).mp (hyes_rs 2 hp2)
  have hno2 : pqRootSumToDiscRMCLp 2 (1 / 2) ⟨[1], 2⟩ ∉ DiscRMCLp 2 (1 / 2) :=
    mt (pqRootSumToDiscRMCLp_mem_iff hp2 hγ0 hγ1 _).mpr hno_rs
  have hyes3 : pqRootSumToDiscRMCLp 3 (1 / 2) ⟨[1], 1⟩ ∈ DiscRMCLp 3 (1 / 2) :=
    (pqRootSumToDiscRMCLp_mem_iff hp3 hγ0 hγ1 _).mp (hyes_rs 3 hp3)
  have hstates : 4 ≤ (pqRootSumToDiscRMCLp 2 (1 / 2) ⟨[1], 1⟩).numStates :=
    four_le_numStates_pqRootSumToDiscRMCLp 2 (1 / 2) (by decide)
  refine ⟨thm_lp_comp_class hp2 hγ0 hγ1, thm_lp_comp_class hp3 hγ0 hγ1, hstates, hyes2.1,
    hyes2, (discRMCLpToETR_mem_ETR_iff hp2 hγ0 hγ1 _).mp hyes2,
    hno2, mt (discRMCLpToETR_mem_ETR_iff hp2 hγ0 hγ1 _).mpr hno2,
    hyes3, (discRMCLpToETR_mem_ETR_iff hp3 hγ0 hγ1 _).mp hyes3⟩

end Papers.arxiv_2605_07459
