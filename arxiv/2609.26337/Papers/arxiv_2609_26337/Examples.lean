module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_26337.KleeneEvaluation
public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import «Papers».arxiv_2609_26337.CycleNormalization
import «Papers».arxiv_2609_26337.Soundness
import «Papers».arxiv_2609_26337.WellFoundedSemantics

/-!
# Concrete Inductive Definitions, Finite Proofs, and Bad Pre-Proofs

Concrete $\mathrm{FO(ID)}$-definitions from Sections 1–4, syntactic positivity and stratification
properties, the explicit finite proof that one is not even (Examples 2.3 and 3.3), and the
unsound infinite `(def R)` pre-proof of $\{P \leftarrow P\} \vdash P$ (Example 3.4).

## Main declarations

- `Papers.arxiv_2609_26337.natDef`, `Papers.arxiv_2609_26337.evenOddDef`,
  `Papers.arxiv_2609_26337.doubleDef`, `Papers.arxiv_2609_26337.loopDef`,
  `Papers.arxiv_2609_26337.liarDef`, `Papers.arxiv_2609_26337.choiceDef`: Concrete monotone
  and non-monotone inductive definitions and their positivity and stratification properties.
- `Papers.arxiv_2609_26337.oneNotEvenCycProof`,
  `Papers.arxiv_2609_26337.oneNotEvenDeriv_isInfProof`: Explicit finite proof of
  $\Phi_{\mathrm{Even}}, \Gamma_{\mathrm{Peano}} \vdash \lnot \mathit{Even}(\mathit{succ}(0))$.
- `Papers.arxiv_2609_26337.badLoopPreProof`,
  `Papers.arxiv_2609_26337.badLoopPreProof_not_hasTraceCondition`,
  `Papers.arxiv_2609_26337.badLoopSequent_not_isInfProvable`: Unsound infinite `(def R)`
  pre-proof of $\{P \leftarrow P\} \vdash P$ failing the trace condition.

## Source correspondence

- `introduction.tex`: lines 36–41 (`Nat` definition).
- `infinite-proofs.tex`: lines 249–314 (Examples 3.3 and 3.4).
- `cyclic-proofs.tex`: lines 39–82 (Examples 4.3 and 4.4; cyclic defs).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Concrete Inductive Definitions and Syntactic Properties -/

/-- The constant term $\mathsf{zero}$ (`zeroSym` applied to the empty argument tuple). -/
@[expose] def zeroTerm : FOTerm := .app zeroSym Fin.elim0

/-- Applies the unary successor symbol $\mathsf{succ}$ to a term $t$. -/
@[expose] def succTerm (t : FOTerm) : FOTerm := .app succSym fun _ ↦ t

/-- Unary predicate symbol $\mathit{Odd}/1$ (`name = 2`, `arity = 1`). -/
@[expose] def oddPred : PredSym := ⟨2, 1⟩

/-- Unary predicate symbol $\mathit{Double}/1$ (`name = 3`, `arity = 1`). -/
@[expose] def doublePred : PredSym := ⟨3, 1⟩

/-- Propositional predicate symbol $P/0$ (`PredSym.ofProp 0`). -/
@[expose] def propPSym : PredSym := PredSym.ofProp 0

/-- Propositional predicate symbol $Q/0$ (`PredSym.ofProp 1`). -/
@[expose] def propQSym : PredSym := PredSym.ofProp 1

/-- Propositional atom $P$. -/
@[expose] def loopPAtom : FOFormula := .atom propPSym Fin.elim0

/-- Propositional atom $Q$. -/
@[expose] def propQAtom : FOFormula := .atom propQSym Fin.elim0

/-- Unary atom $\mathit{Nat}(t)$. -/
@[expose] def natAtom (t : FOTerm) : FOFormula := .atom natPred fun _ ↦ t

/-- Unary atom $\mathit{Even}(t)$. -/
@[expose] def evenAtom (t : FOTerm) : FOFormula := .atom evenPred fun _ ↦ t

/-- Unary atom $\mathit{Odd}(t)$. -/
@[expose] def oddAtom (t : FOTerm) : FOFormula := .atom oddPred fun _ ↦ t

/-- Unary atom $\mathit{Double}(t)$. -/
@[expose] def doubleAtom (t : FOTerm) : FOFormula := .atom doublePred fun _ ↦ t

/-- Base rule $\mathit{Nat}(\mathsf{zero}) \leftarrow \top$ of the natural-number definition. -/
@[expose] def natZeroRule : DefRule := ⟨[], natPred, fun _ ↦ zeroTerm, .top⟩

/-- Inductive rule $\forall n : \mathit{Nat}(\mathsf{succ}(n)) \leftarrow \mathit{Nat}(n)$. -/
@[expose] def natSuccRule : DefRule := ⟨[2], natPred, fun _ ↦ succTerm (.var 2), natAtom (.var 2)⟩

/-- Inductive definition $\Phi_N$ of the natural numbers. -/
@[expose] def natDef : FOIDDef := {natZeroRule, natSuccRule}

/-- Mutual rule $\forall n : \mathit{Even}(\mathsf{succ}(n)) \leftarrow \mathit{Odd}(n)$. -/
@[expose] def evenFromOddRule : DefRule :=
  ⟨[2], evenPred, fun _ ↦ succTerm (.var 2), oddAtom (.var 2)⟩

/-- Mutual rule $\forall n : \mathit{Odd}(\mathsf{succ}(n)) \leftarrow \mathit{Even}(n)$. -/
@[expose] def oddFromEvenRule : DefRule :=
  ⟨[2], oddPred, fun _ ↦ succTerm (.var 2), evenAtom (.var 2)⟩

/-- Mutual inductive definition $\Phi_{E, O}$ of even and odd numbers. -/
@[expose] def evenOddDef : FOIDDef := {evenZeroRule, evenFromOddRule, oddFromEvenRule}

/-- Base rule $\mathit{Double}(\mathsf{zero}) \leftarrow \top$. -/
@[expose] def doubleZeroRule : DefRule := ⟨[], doublePred, fun _ ↦ zeroTerm, .top⟩

/-- Step rule $\forall n : \mathit{Double}(\mathsf{succ}(\mathsf{succ}(n))) \leftarrow
\mathit{Double}(n)$. -/
@[expose] def doubleSuccSuccRule : DefRule :=
  ⟨[2], doublePred, fun _ ↦ succTerm (succTerm (.var 2)), doubleAtom (.var 2)⟩

/-- Monotone inductive definition $\Phi_D$ of doubled numbers. -/
@[expose] def doubleDef : FOIDDef := {doubleZeroRule, doubleSuccSuccRule}

/-- Self-referential positive rule $P \leftarrow P$. -/
@[expose] def loopRule : DefRule := ⟨[], propPSym, Fin.elim0, loopPAtom⟩

/-- Self-referential positive definition $\{P \leftarrow P\}$. -/
@[expose] def loopDef : FOIDDef := {loopRule}

/-- Paradoxical rule $P \leftarrow \lnot P$. -/
@[expose] def liarRule : DefRule := ⟨[], propPSym, Fin.elim0, .neg loopPAtom⟩

/-- Non-total liar definition $\{P \leftarrow \lnot P\}$. -/
@[expose] def liarDef : FOIDDef := {liarRule}

/-- Mutual negative rule $P \leftarrow \lnot Q$. -/
@[expose] def choicePRule : DefRule := ⟨[], propPSym, Fin.elim0, .neg propQAtom⟩

/-- Mutual negative rule $Q \leftarrow \lnot P$. -/
@[expose] def choiceQRule : DefRule := ⟨[], propQSym, Fin.elim0, .neg loopPAtom⟩

/-- Non-stratified mutual negation definition $\{P \leftarrow \lnot Q, Q \leftarrow \lnot P\}$. -/
@[expose] def choiceDef : FOIDDef := {choicePRule, choiceQRule}

/-- `natDef` is a positive $\mathrm{FO(ID)}$-definition. -/
theorem natDef_isPositive : natDef.IsPositive := by
  rw [FOIDDef.isPositive_iff]; intro r hr
  simp only [natDef, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> trivial

/-- `natDef` is stratified. -/
theorem natDef_isStratified : natDef.IsStratified :=
  natDef.isStratified_of_isPositive natDef_isPositive

/-- `natDef` is total in every context. -/
theorem natDef_isTotal : natDef.IsTotal :=
  natDef.isTotal_of_isPositive natDef_isPositive

/-- `evenOddDef` is a positive $\mathrm{FO(ID)}$-definition. -/
theorem evenOddDef_isPositive : evenOddDef.IsPositive := by
  rw [FOIDDef.isPositive_iff]; intro r hr
  simp only [evenOddDef, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> trivial

/-- `evenOddDef` is stratified. -/
theorem evenOddDef_isStratified : evenOddDef.IsStratified :=
  evenOddDef.isStratified_of_isPositive evenOddDef_isPositive

/-- `doubleDef` is a positive $\mathrm{FO(ID)}$-definition. -/
theorem doubleDef_isPositive : doubleDef.IsPositive := by
  rw [FOIDDef.isPositive_iff]; intro r hr
  simp only [doubleDef, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> trivial

/-- `doubleDef` is stratified. -/
theorem doubleDef_isStratified : doubleDef.IsStratified :=
  doubleDef.isStratified_of_isPositive doubleDef_isPositive

/-- `loopDef` is a positive $\mathrm{FO(ID)}$-definition. -/
theorem loopDef_isPositive : loopDef.IsPositive := by
  rw [FOIDDef.isPositive_iff]; intro r hr
  rcases Finset.mem_singleton.mp hr with rfl; trivial

/-- `loopDef` is stratified. -/
theorem loopDef_isStratified : loopDef.IsStratified :=
  loopDef.isStratified_of_isPositive loopDef_isPositive

/-- `liarDef` is not positive, since its rule body is negated. -/
theorem liarDef_not_isPositive : ¬ liarDef.IsPositive := fun hpos ↦
  (FOIDDef.isPositive_iff liarDef).mp hpos liarRule (Finset.mem_singleton_self _)

/-- `liarDef` admits no stratification, since $P \leftarrow \lnot P$ requires
$\ell(P) < \ell(P)$. -/
theorem liarDef_not_isStratified : ¬ liarDef.IsStratified := by
  rintro ⟨ℓ, hℓ⟩
  have hmem : liarRule ∈ liarDef := Finset.mem_singleton_self _
  have hdef : propPSym ∈ liarDef.defPreds := FOIDDef.mem_defPreds.mpr ⟨liarRule, hmem, rfl⟩
  exact Nat.lt_irrefl (ℓ propPSym)
    ((hℓ liarRule hmem propPSym hdef).2 (Finset.mem_singleton_self _))

/-- `choiceDef` is not positive, since its rule bodies contain negations. -/
theorem choiceDef_not_isPositive : ¬ choiceDef.IsPositive := fun hpos ↦
  (FOIDDef.isPositive_iff choiceDef).mp hpos choicePRule (Finset.mem_insert_self _ _)

/-- `choiceDef` admits no stratification, since its two rules force $\ell(Q) < \ell(P)$ and
$\ell(P) < \ell(Q)$. -/
theorem choiceDef_not_isStratified : ¬ choiceDef.IsStratified := by
  rintro ⟨ℓ, hℓ⟩
  have hmP : choicePRule ∈ choiceDef := Finset.mem_insert_self _ _
  have hmQ : choiceQRule ∈ choiceDef := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdP : propPSym ∈ choiceDef.defPreds := FOIDDef.mem_defPreds.mpr ⟨choicePRule, hmP, rfl⟩
  have hdQ : propQSym ∈ choiceDef.defPreds := FOIDDef.mem_defPreds.mpr ⟨choiceQRule, hmQ, rfl⟩
  exact Nat.lt_asymm
    ((hℓ choicePRule hmP propQSym hdQ).2 (Finset.mem_singleton_self _))
    ((hℓ choiceQRule hmQ propPSym hdP).2 (Finset.mem_singleton_self _))

/-! ### Private Symbolic Simplification and Graph Helpers -/

@[simp] private theorem zeroTerm_simulSubst (σ : ObjSym → FOTerm) :
    zeroTerm.simulSubst σ = σ 0 := rfl
@[simp] private theorem zeroTerm_subst {x : ObjSym} (hx : x ≠ 0) (s : FOTerm) :
    zeroTerm.subst x s = zeroTerm := FOTerm.subst_var_ne hx.symm s
@[simp] private theorem succTerm_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (succTerm t).simulSubst σ = succTerm (t.simulSubst σ) := by simp [succTerm, succSym]
@[simp] private theorem succTerm_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (succTerm t).subst x s = succTerm (t.subst x s) := succTerm_simulSubst t _
@[simp] private theorem zeroTerm_freeObjs : zeroTerm.freeObjs = {0} := rfl
@[simp] private theorem succTerm_freeObjs (t : FOTerm) :
    (succTerm t).freeObjs = t.freeObjs := by simp [succTerm, succSym]
@[simp] private theorem natAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (natAtom t).simulSubst σ = natAtom (t.simulSubst σ) := rfl
@[simp] private theorem evenAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (evenAtom t).simulSubst σ = evenAtom (t.simulSubst σ) := rfl
@[simp] private theorem evenAtom_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (evenAtom t).subst x s = evenAtom (t.subst x s) := rfl
@[simp] private theorem evenAtom_freeObjs (t : FOTerm) : (evenAtom t).freeObjs = t.freeObjs := by
  simp [evenAtom, evenPred]
@[simp] private theorem loopPAtom_simulSubst (σ : ObjSym → FOTerm) :
    loopPAtom.simulSubst σ = loopPAtom :=
  congrArg (FOFormula.atom propPSym) (funext fun i ↦ Fin.elim0 i)

@[simp] private theorem substMapOfLists_singleton (x : ObjSym) (t : FOTerm) (z : ObjSym) :
    substMapOfLists [x] [t] z = if z = x then t else FOTerm.var z := rfl

private theorem loopRule_instHead : loopRule.instHead [] = loopPAtom :=
  congrArg (FOFormula.atom propPSym) (funext fun i ↦ Fin.elim0 i)
private theorem loopRule_instBody : loopRule.instBody [] = loopPAtom := by
  simp [loopRule]
private theorem evenZeroRule_instHead : evenZeroRule.instHead [] = evenAtom zeroTerm := rfl
private theorem evenZeroRule_instBody : evenZeroRule.instBody [] = .top := rfl
private theorem evenSuccRule_instBody (t : FOTerm) :
    evenSuccRule.instBody [t] = .conj (natAtom t) (.neg (evenAtom t)) := by
  simp only [DefRule.instBody_def, evenSuccRule, FOFormula.simulSubst_conj,
    FOFormula.simulSubst_neg, FOFormula.simulSubst_atom]
  rfl

private theorem caseAuxEqs_unary {P : PredSym} (hp : P.arity = 1) (v : FOTerm)
    (r : DefRule) (hr : r.headPred = P) (ys : List ObjSym) :
    caseAuxEqs (fun _ ↦ v) r hr ys =
      {.eq v ((r.headArgs ⟨0, by rw [hr, hp]; exact Nat.zero_lt_one⟩).simulSubst
        (substMapOfLists r.vars (ys.map FOTerm.var)))} := by
  ext φ; simp only [mem_caseAuxEqs, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨⟨0, hp ▸ Nat.zero_lt_one⟩, h.trans ?_⟩⟩
  · have hi0 : i.cast (congrArg PredSym.arity hr).symm =
        ⟨0, by rw [hr, hp]; exact Nat.zero_lt_one⟩ := Fin.ext (by
      have hlt : i.1 < 1 := hp ▸ i.2
      change i.1 = 0; omega)
    exact hi.trans (congrArg (FOFormula.eq v)
      (congrArg (FOTerm.simulSubst · _) (congrArg r.headArgs hi0)))
  · exact congrArg (FOFormula.eq v)
      (congrArg (FOTerm.simulSubst · _) (congrArg r.headArgs (Fin.ext rfl)))

private theorem freeObjs_zero_rule {r : DefRule} (hv : r.vars = [])
    (ha : r.headAtom.freeObjs = {0}) (hb : r.body.freeObjs = ∅) : r.freeObjs = {0} := by
  rw [DefRule.freeObjs, ha, hb, hv]; ext x; simp

private theorem freeObjs_var2_rule {r : DefRule} (hv : r.vars = [2])
    (ha : r.headAtom.freeObjs ⊆ {2}) (hb : r.body.freeObjs ⊆ {2}) : r.freeObjs = ∅ := by
  ext x
  simp only [DefRule.freeObjs, Finset.mem_filter, Finset.mem_union, hv, List.mem_singleton,
    Finset.notMem_empty, iff_false, not_and, not_not]
  rintro (h1 | h2)
  · exact Finset.mem_singleton.mp (ha h1)
  · exact Finset.mem_singleton.mp (hb h2)

private theorem evenZeroRule_freeObjs : evenZeroRule.freeObjs = {0} :=
  freeObjs_zero_rule rfl
    (by ext x; simp [DefRule.headAtom, evenZeroRule, evenPred, zeroSym, FOTerm.freeObjs]) rfl

private theorem evenSuccRule_freeObjs : evenSuccRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl
    (by intro x hx; simp [DefRule.headAtom, evenSuccRule, evenPred, succSym] at hx; simp [hx])
    (by intro x hx; simp [evenSuccRule, natPred, evenPred] at hx; simp [hx])

private theorem evenDef_freeObjs : evenDef.freeObjs = {0} := by
  ext x; simp only [FOIDDef.mem_freeObjs, mem_evenDef_iff]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ ?_, fun hx ↦ ⟨evenZeroRule, Or.inl rfl, evenZeroRule_freeObjs ▸ hx⟩⟩
  rcases hr with rfl | rfl
  · rwa [evenZeroRule_freeObjs] at hx
  · rw [evenSuccRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty x hx)

private def edgeFromChildren {Node : Type*} [DecidableEq Node]
    (children : Node → List (PremTag × Node)) (n m : Node) : Option PremTag :=
  match children n with
  | [] => none
  | [(t₁, m₁)] => if m = m₁ then some t₁ else none
  | (t₁, m₁) :: (t₂, m₂) :: _ =>
    if m = m₁ then some t₁ else if m = m₂ then some t₂ else none

private theorem valid_step_zero {Node : Type*} [DecidableEq Node]
    {children : Node → List (PremTag × Node)} {label : Node → FOIDSequent}
    {n : Node} {app : RuleApp} (hc : children n = []) (hconc : app.conclusion = label n)
    (hprem : ∀ tag, app.premSequent tag = none) :
    app.conclusion = label n ∧
      (∀ m tag, edgeFromChildren children n m = some tag →
        app.premSequent tag = some (label m)) ∧
      (∀ tag S', app.premSequent tag = some S' →
        ∃ m, edgeFromChildren children n m = some tag) := by
  refine ⟨hconc, fun m tag htag ↦ ?_, fun tag S' hs ↦ by rw [hprem tag] at hs; cases hs⟩
  simp [edgeFromChildren, hc] at htag

private theorem valid_step_one {Node : Type*} [DecidableEq Node]
    {children : Node → List (PremTag × Node)} {label : Node → FOIDSequent}
    {n m₁ : Node} {t₁ : PremTag} {app : RuleApp}
    (hc : children n = [(t₁, m₁)]) (hconc : app.conclusion = label n)
    (hprem : ∀ tag, app.premSequent tag = if tag = t₁ then some (label m₁) else none) :
    app.conclusion = label n ∧
      (∀ m tag, edgeFromChildren children n m = some tag →
        app.premSequent tag = some (label m)) ∧
      (∀ tag S', app.premSequent tag = some S' →
        ∃ m, edgeFromChildren children n m = some tag) := by
  refine ⟨hconc, fun m tag htag ↦ ?_, fun tag S' hs ↦ ?_⟩
  · simp only [edgeFromChildren, hc] at htag
    split_ifs at htag with hm
    injection htag with ht; subst hm ht; simp [hprem]
  · rw [hprem tag] at hs
    split_ifs at hs with ht
    subst ht; exact ⟨m₁, by simp [edgeFromChildren, hc]⟩

private theorem valid_step_two {Node : Type*} [DecidableEq Node]
    {children : Node → List (PremTag × Node)} {label : Node → FOIDSequent}
    {n m₁ m₂ : Node} {t₁ t₂ : PremTag} {app : RuleApp}
    (hc : children n = [(t₁, m₁), (t₂, m₂)]) (htne : t₁ ≠ t₂) (hmne : m₁ ≠ m₂)
    (hconc : app.conclusion = label n)
    (hprem : ∀ tag, app.premSequent tag =
      if tag = t₁ then some (label m₁) else if tag = t₂ then some (label m₂) else none) :
    app.conclusion = label n ∧
      (∀ m tag, edgeFromChildren children n m = some tag →
        app.premSequent tag = some (label m)) ∧
      (∀ tag S', app.premSequent tag = some S' →
        ∃ m, edgeFromChildren children n m = some tag) := by
  refine ⟨hconc, fun m tag htag ↦ ?_, fun tag S' hs ↦ ?_⟩
  · simp only [edgeFromChildren, hc] at htag
    by_cases hm₁ : m = m₁
    · subst hm₁; simp only [↓reduceIte, Option.some.injEq] at htag; subst htag; simp [hprem]
    · simp only [hm₁, ↓reduceIte] at htag
      split_ifs at htag with hm₂
      subst hm₂; injection htag with ht; subst ht; simp [hprem, htne.symm]
  · rw [hprem tag] at hs
    by_cases ht₁ : tag = t₁
    · subst ht₁; exact ⟨m₁, by simp [edgeFromChildren, hc]⟩
    · simp only [ht₁, ↓reduceIte] at hs
      split_ifs at hs with ht₂
      subst ht₂; exact ⟨m₂, by simp [edgeFromChildren, hc, hmne.symm]⟩

private theorem unique_parent_of_decide {k : ℕ} {children : Fin k → List (PremTag × Fin k)}
    (root : Fin k)
    (hdec : decide (∀ n : Fin k, n ≠ root →
      ∃ p : Fin k, (edgeFromChildren children p n).isSome = true ∧
        ∀ q : Fin k, (edgeFromChildren children q n).isSome = true → q = p) = true) :
    ∀ n : Fin k, n ≠ root →
      ∃! p : Fin k, (edgeFromChildren children p n).isSome = true := by
  have hall := of_decide_eq_true hdec
  intro n hn; rcases hall n hn with ⟨p, hp, huniq⟩; exact ⟨p, hp, huniq⟩

/-! ### Finite Sequent Proof That One Is Not Even -/

/-- Peano injectivity axiom $\forall x : \forall y : \mathsf{succ}(x) = \mathsf{succ}(y)
\Rightarrow x = y$ using bound object symbols `3` and `4`. -/
def peanoInjAxiom : FOFormula :=
  .all 3 (.all 4 (.imp (.eq (succTerm (.var 3)) (succTerm (.var 4))) (.eq (.var 3) (.var 4))))

/-- Peano zero-successor axiom $\forall x : \lnot (\mathsf{succ}(x) = \mathsf{zero})$. -/
def peanoZeroAxiom : FOFormula :=
  .all 3 (.neg (.eq (succTerm (.var 3)) zeroTerm))

/-- The finite set $\Gamma_{\mathrm{Peano}}$ of Peano successor axioms. -/
def peanoAxioms : Finset FOFormula := {peanoInjAxiom, peanoZeroAxiom}

/-- Target sequent $\Phi_{\mathrm{Even}}, \Gamma_{\mathrm{Peano}} \vdash
\lnot \mathit{Even}(\mathsf{succ}(\mathsf{zero}))$. -/
def oneNotEvenSequent : FOIDSequent :=
  ⟨evenDef, peanoAxioms, {.neg (evenAtom (succTerm zeroTerm))}⟩

private def ex6EqZero0 : FOFormula := .eq (succTerm zeroTerm) zeroTerm
private def ex6EqSuccN : FOFormula := .eq (succTerm zeroTerm) (succTerm (.var 5))
private def ex6EqZeroN : FOFormula := .eq zeroTerm (.var 5)
private def ex6AllY : FOFormula :=
  .all 4 (.imp (.eq (succTerm zeroTerm) (succTerm (.var 4))) (.eq zeroTerm (.var 4)))

private def ex6Label (n : Fin 17) : FOIDSequent :=
  match n.1 with
  | 0 => oneNotEvenSequent
  | 1 => ⟨evenDef, insert (evenAtom (succTerm zeroTerm)) peanoAxioms, ∅⟩
  | 2 => ⟨evenDef, insert .top (peanoAxioms ∪ {ex6EqZero0}), ∅⟩
  | 3 => ⟨evenDef, {peanoZeroAxiom, ex6EqZero0}, ∅⟩
  | 4 => ⟨evenDef, {.neg ex6EqZero0, ex6EqZero0}, ∅⟩
  | 5 => ⟨evenDef, {ex6EqZero0}, {ex6EqZero0}⟩
  | 6 => ⟨evenDef,
      insert (.conj (natAtom (.var 5)) (.neg (evenAtom (.var 5))))
        (peanoAxioms ∪ {ex6EqSuccN}), ∅⟩
  | 7 => ⟨evenDef,
      insert (.neg (evenAtom (.var 5))) (insert (natAtom (.var 5))
        (peanoAxioms ∪ {ex6EqSuccN})), ∅⟩
  | 8 => ⟨evenDef, insert (natAtom (.var 5)) (peanoAxioms ∪ {ex6EqSuccN}),
      {evenAtom (.var 5)}⟩
  | 9 => ⟨evenDef, {peanoInjAxiom, ex6EqSuccN}, {evenAtom (.var 5)}⟩
  | 10 => ⟨evenDef, {ex6AllY, ex6EqSuccN}, {evenAtom (.var 5)}⟩
  | 11 => ⟨evenDef, {.imp ex6EqSuccN ex6EqZeroN, ex6EqSuccN}, {evenAtom (.var 5)}⟩
  | 12 => ⟨evenDef, {ex6EqSuccN}, {ex6EqSuccN, evenAtom (.var 5)}⟩
  | 13 => ⟨evenDef, {ex6EqZeroN, ex6EqSuccN}, {evenAtom (.var 5)}⟩
  | 14 => ⟨evenDef, {ex6EqZeroN}, {evenAtom (.var 5)}⟩
  | 15 => ⟨evenDef, ∅, {evenAtom zeroTerm}⟩
  | _ => ⟨evenDef, ∅, {.top}⟩

private def ex6Children (n : Fin 17) : List (PremTag × Fin 17) :=
  match n.1 with
  | 0 => [(.unary, 1)]
  | 1 => [(.caseRule evenZeroRule, 2), (.caseRule evenSuccRule, 6)]
  | 2 => [(.unary, 3)] | 3 => [(.unary, 4)] | 4 => [(.unary, 5)] | 5 => []
  | 6 => [(.unary, 7)] | 7 => [(.unary, 8)] | 8 => [(.unary, 9)]
  | 9 => [(.unary, 10)] | 10 => [(.unary, 11)]
  | 11 => [(.left, 12), (.right, 13)] | 12 => []
  | 13 => [(.unary, 14)] | 14 => [(.unary, 15)] | 15 => [(.unary, 16)] | _ => []

private def ex6Depth (n : Fin 17) : ℕ :=
  match n.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | 10 => 6 | 11 => 7
  | 12 => 8 | 13 => 8 | 14 => 9 | 15 => 10 | _ => 11

private theorem ex6_fresh5 :
    (5 : ObjSym) ∉ evenDef.freeObjs ∪ freeObjsFinset peanoAxioms ∪ freeObjsFinset ∅ ∪
      (evenAtom (succTerm zeroTerm)).freeObjs := by
  rw [evenDef_freeObjs]
  intro hm
  simp only [Finset.mem_union, Finset.mem_singleton, mem_freeObjsFinset, peanoAxioms,
    Finset.mem_insert, Finset.notMem_empty, evenAtom_freeObjs, succTerm_freeObjs,
    zeroTerm_freeObjs] at hm
  rcases hm with ((h | ⟨φ, rfl | rfl, hφ⟩) | ⟨_, h, _⟩) | h
  · cases h
  · simp [peanoInjAxiom] at hφ
  · simp [peanoZeroAxiom] at hφ
  · exact h
  · cases h

private def ex6CaseApp : RuleApp :=
  .caseL evenDef peanoAxioms ∅ evenPred evenPred_mem_evenDef
    (fun _ ↦ succTerm zeroTerm) (fun r ↦ if r.vars = [] then [] else [5])
    (by intro r hr _; rcases mem_evenDef_iff.mp hr with rfl | rfl <;> rfl)
    (by
      intro r hr _
      rcases mem_evenDef_iff.mp hr with rfl | rfl
      · exact List.nodup_nil
      · exact List.nodup_singleton _)
    (by
      intro r hr _ y hy
      rcases mem_evenDef_iff.mp hr with rfl | rfl
      · simp [evenZeroRule] at hy
      · simp only [evenSuccRule, List.cons_ne_nil, ↓reduceIte, List.mem_singleton] at hy
        subst hy; exact ex6_fresh5)

private def ex6RuleApp (n : Fin 17) : Option RuleApp :=
  match n.1 with
  | 0 => some (.negR evenDef peanoAxioms ∅ (evenAtom (succTerm zeroTerm)))
  | 1 => some ex6CaseApp
  | 2 => some (.wk evenDef (insert .top (peanoAxioms ∪ {ex6EqZero0})) ∅
      {peanoZeroAxiom, ex6EqZero0} ∅
      (by intro φ hφ; simp [peanoAxioms] at hφ ⊢; tauto) (Finset.Subset.refl _))
  | 3 => some (.allL evenDef {ex6EqZero0} ∅ 3 (.neg (.eq (succTerm (.var 3)) zeroTerm))
      zeroTerm)
  | 4 => some (.negL evenDef {ex6EqZero0} ∅ ex6EqZero0)
  | 5 => some (.ax evenDef {ex6EqZero0} {ex6EqZero0} (Or.inl ⟨ex6EqZero0, by simp⟩))
  | 6 => some (.conjL evenDef (peanoAxioms ∪ {ex6EqSuccN}) ∅
      (natAtom (.var 5)) (.neg (evenAtom (.var 5))))
  | 7 => some (.negL evenDef (insert (natAtom (.var 5)) (peanoAxioms ∪ {ex6EqSuccN})) ∅
      (evenAtom (.var 5)))
  | 8 => some (.wk evenDef (insert (natAtom (.var 5)) (peanoAxioms ∪ {ex6EqSuccN}))
      {evenAtom (.var 5)} {peanoInjAxiom, ex6EqSuccN} {evenAtom (.var 5)}
      (by intro φ hφ; simp [peanoAxioms] at hφ ⊢; tauto) (Finset.Subset.refl _))
  | 9 => some (.allL evenDef {ex6EqSuccN} {evenAtom (.var 5)} 3
      (.all 4 (.imp (.eq (succTerm (.var 3)) (succTerm (.var 4))) (.eq (.var 3) (.var 4))))
      zeroTerm)
  | 10 => some (.allL evenDef {ex6EqSuccN} {evenAtom (.var 5)} 4
      (.imp (.eq (succTerm zeroTerm) (succTerm (.var 4))) (.eq zeroTerm (.var 4))) (.var 5))
  | 11 => some (.impL evenDef {ex6EqSuccN} {evenAtom (.var 5)} ex6EqSuccN ex6EqZeroN)
  | 12 => some (.ax evenDef {ex6EqSuccN} {ex6EqSuccN, evenAtom (.var 5)}
      (Or.inl ⟨ex6EqSuccN, by simp⟩))
  | 13 => some (.wk evenDef {ex6EqZeroN, ex6EqSuccN} {evenAtom (.var 5)}
      {ex6EqZeroN} {evenAtom (.var 5)}
      (by intro φ hφ; simp at hφ ⊢; tauto) (Finset.Subset.refl _))
  | 14 => some (.eqL evenDef ∅ {evenAtom (.var 2)} 1 2 zeroTerm (.var 5)
      (by rw [evenDef_freeObjs]; simp) (by rw [evenDef_freeObjs]; simp))
  | 15 => some (.defR evenDef ∅ ∅ evenZeroRule (mem_evenDef_iff.mpr (Or.inl rfl)) [] rfl)
  | _ => some (.ax evenDef ∅ {.top} (Or.inr (Or.inr (Finset.mem_singleton_self _))))

private theorem ex6_casePrem_eq (tag : PremTag) :
    ex6CaseApp.premSequent tag =
      if tag = .caseRule evenZeroRule then some (ex6Label 2)
      else if tag = .caseRule evenSuccRule then some (ex6Label 6)
      else none := by
  cases tag with
  | unary | left | right => simp [ex6CaseApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [ex6CaseApp, RuleApp.premSequent]
    by_cases hr1 : r = evenZeroRule
    · subst hr1
      have hcond : evenZeroRule ∈ evenDef ∧ evenZeroRule.headPred = evenPred :=
        ⟨mem_evenDef_iff.mpr (Or.inl rfl), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_unary (P := evenPred) rfl (succTerm zeroTerm) evenZeroRule rfl []
      have hb : evenZeroRule.instBody (List.map FOTerm.var []) = .top := rfl
      have hsub : (evenZeroRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
          (substMapOfLists evenZeroRule.vars ([].map FOTerm.var)) = zeroTerm := rfl
      simp only [casePremise, evenZeroRule, ↓reduceIte] at haux hb hsub ⊢
      rw [haux, hb, hsub]
      ext φ; simp [ex6Label, ex6EqZero0]
    · by_cases hr2 : r = evenSuccRule
      · subst hr2
        have hcond : evenSuccRule ∈ evenDef ∧ evenSuccRule.headPred = evenPred :=
          ⟨mem_evenDef_iff.mpr (Or.inr rfl), rfl⟩
        have hne : PremTag.caseRule evenSuccRule ≠ .caseRule evenZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        rw [dite_eq_left hcond, ite_eq_right hne, ite_eq_left rfl]
        refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
        have haux := caseAuxEqs_unary (P := evenPred) rfl (succTerm zeroTerm) evenSuccRule rfl [5]
        have hb : evenSuccRule.instBody [.var 5] =
            .conj (natAtom (.var 5)) (.neg (evenAtom (.var 5))) :=
          evenSuccRule_instBody (.var 5)
        have hs : (evenSuccRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
            (substMapOfLists evenSuccRule.vars ([5].map FOTerm.var)) = succTerm (.var 5) := by
          simp [evenSuccRule, succTerm, succSym]
        simp only [casePremise, evenSuccRule, List.cons_ne_nil, ↓reduceIte, List.map_cons,
          List.map_nil] at haux hb hs ⊢
        rw [haux, hs, hb]
        ext φ; simp [ex6Label, ex6EqSuccN]
      · have hnot : ¬ (r ∈ evenDef ∧ r.headPred = evenPred) := fun ⟨hm, _⟩ ↦
          (mem_evenDef_iff.mp hm).elim hr1 hr2
        have hne1 : PremTag.caseRule r ≠ .caseRule evenZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        have hne2 : PremTag.caseRule r ≠ .caseRule evenSuccRule := fun h ↦
          hr2 (PremTag.caseRule.inj h)
        rw [dite_eq_right hnot, ite_eq_right hne1, ite_eq_right hne2]

private theorem ex6_depth_edge :
    ∀ n m : Fin 17, (edgeFromChildren ex6Children n m).isSome = true →
      ex6Depth m = ex6Depth n + 1 := by
  decide

/-- Explicit $17$-node bud-free finite proof tree of
$\Phi_{\mathrm{Even}}, \Gamma_{\mathrm{Peano}} \vdash
\lnot \mathit{Even}(\mathsf{succ}(\mathsf{zero}))$. -/
def oneNotEvenCycProof : CycPreProof (Fin 17) where
  deriv :=
    { edgeTag := edgeFromChildren ex6Children
      root := 0
      label := ex6Label
      ruleApp := ex6RuleApp
      valid_step := by
        intro n app happ
        fin_cases n <;> cases happ
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · exact valid_step_two rfl (by intro h; cases h) (by decide) rfl ex6_casePrem_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · exact valid_step_one rfl (by simp [RuleApp.conclusion, ex6Label, peanoZeroAxiom])
            fun t ↦ by cases t <;> simp [RuleApp.premSequent, ex6Label, ex6EqZero0]
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · refine valid_step_one rfl rfl fun t ↦ ?_
          cases t
          · simp only [RuleApp.premSequent]
            refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
            ext φ; simp [ex6Label]; tauto
          all_goals rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · refine valid_step_one rfl (by simp [RuleApp.conclusion, ex6Label, peanoInjAxiom])
            fun t ↦ ?_
          cases t
          · simp only [RuleApp.premSequent]
            refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
            rw [FOFormula.subst_all_of_not_mem (by decide) (Or.inl (by simp))]
            simp [ex6Label, ex6AllY]
          all_goals rfl
        · exact valid_step_one rfl (by simp [RuleApp.conclusion, ex6Label, ex6AllY])
            fun t ↦ by cases t <;> simp [RuleApp.premSequent, ex6Label, ex6EqSuccN, ex6EqZeroN]
        · exact valid_step_two rfl (by decide) (by decide) rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex6Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substPairFinset, ex6Label, ex6EqZeroN]
            · simp only [RuleApp.conclusion, substPairFinset, Finset.image_singleton,
                FOFormula.substPair_def, evenAtom_simulSubst, ex6Label]
              rfl
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex6Label]
              · simp only [substPairFinset, Finset.image_singleton, FOFormula.substPair_def,
                  evenAtom_simulSubst, ex6Label]
                rfl
            all_goals rfl
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk evenDef ∅ {x}) evenZeroRule_instHead)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk evenDef ∅ {x})) evenZeroRule_instBody
              all_goals rfl
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
      bud_no_child := by intro n hn; fin_cases n <;> cases hn }
  depth := ex6Depth
  depth_root := rfl
  depth_edge := @ex6_depth_edge
  unique_parent := unique_parent_of_decide 0 (by decide)
  repeatFun := id
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    fin_cases b <;> cases hb
  repeat_companion := fun _ _ ↦ rfl

/-- Underlying $17$-node infinitary derivation of `oneNotEvenSequent`. -/
def oneNotEvenDeriv : InfDerivation (Fin 17) := oneNotEvenCycProof.deriv

private theorem finite_budFree_hasTraceCondition {Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : CycPreProof Node) (hno_bud : ∀ n : Node, P.deriv.ruleApp n ≠ none)
    (B : ℕ) (hB : ∀ n : Node, P.depth n ≤ B) :
    P.deriv.HasTraceCondition ∧ P.toGraph.HasTraceCondition := by
  have hno_branch : ∀ π : ℕ → Node, ¬ P.deriv.IsInfBranch π := by
    intro π ⟨h0, hpath⟩
    have hdepth : ∀ i : ℕ, P.depth (π i) = i := fun i ↦ by
      induction i with
      | zero => rw [h0, P.depth_root]
      | succ i ih => rw [P.depth_edge (hpath i), ih]
    have hle := hB (π (B + 1))
    rw [hdepth (B + 1)] at hle; omega
  have heq_edge : ∀ n m : Node, P.toGraph.edge n m ↔ P.deriv.edge n m := fun n m ↦ by
    simp [InfDerivation.edge, CycPreProof.toGraph, hno_bud n]
  refine ⟨fun π hbr ↦ False.elim (hno_branch π hbr), fun π ⟨h0, hp⟩ ↦ ?_⟩
  exact False.elim (hno_branch π ⟨h0, fun i ↦ (heq_edge _ _).mp (hp i)⟩)

/-- `oneNotEvenDeriv` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of
`oneNotEvenSequent`. -/
theorem oneNotEvenDeriv_isInfProof : oneNotEvenDeriv.IsInfProofOf oneNotEvenSequent := by
  refine ⟨rfl, fun n ↦ ?_, ?_⟩
  · rw [ne_eq, InfDerivation.rule_eq_none_iff]; fin_cases n <;> intro h <;> cases h
  · exact (finite_budFree_hasTraceCondition oneNotEvenCycProof
      (fun n ↦ by fin_cases n <;> intro h <;> cases h) 11 (fun n ↦ by revert n; decide)).1

/-- `oneNotEvenDeriv` is cut-free. -/
theorem oneNotEvenDeriv_isCutFree : oneNotEvenDeriv.IsCutFree := by
  intro n; fin_cases n <;>
    simp [InfDerivation.rule, oneNotEvenDeriv, oneNotEvenCycProof, ex6RuleApp,
      ex6CaseApp, RuleApp.rule]

/-- `oneNotEvenCycProof` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
`oneNotEvenSequent`. -/
theorem oneNotEvenCycProof_isCycProof : oneNotEvenCycProof.IsCycProofOf oneNotEvenSequent :=
  ⟨rfl, (finite_budFree_hasTraceCondition oneNotEvenCycProof
    (fun n ↦ by fin_cases n <;> intro h <;> cases h) 11 (fun n ↦ by revert n; decide)).2⟩

/-- `oneNotEvenSequent` is cut-free provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem oneNotEvenSequent_isCutFreeInfProvable : oneNotEvenSequent.IsCutFreeInfProvable :=
  ⟨Fin 17, oneNotEvenDeriv, oneNotEvenDeriv_isInfProof, oneNotEvenDeriv_isCutFree⟩

/-- `oneNotEvenSequent` is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem oneNotEvenSequent_isCycProvable : oneNotEvenSequent.IsCycProvable :=
  ⟨Fin 17, inferInstance, inferInstance, oneNotEvenCycProof, oneNotEvenCycProof_isCycProof⟩

/-! ### Unsound Infinite `(def R)` Pre-Proof Without Progress -/

/-- In every context $\mathcal{O}$, the well-founded model of `loopDef` interprets $P$ as false. -/
theorem wfModel_loopDef_eval_false {D : Type*} {O : TwoValStruct D} {W : ThreeValStruct D}
    (hW : IsWfModel loopDef O W) : W.interpPred propPSym Fin.elim0 = .f := by
  have htot := loopDef.isTotalInContext_of_isStratified loopDef_isStratified O
  rcases htot with ⟨W', hW', htwo⟩
  have hWeq : W = W' := (existsUnique_wfModel loopDef O).unique hW hW'
  subst hWeq
  rcases hW with ⟨β, A, hterm, rfl⟩
  have hdef : propPSym ∈ loopDef.defPreds :=
    FOIDDef.mem_defPreds.mpr ⟨loopRule, Finset.mem_singleton_self _, rfl⟩
  cases hval : (A β).interpPred propPSym Fin.elim0 with
  | f => rfl
  | u => exact False.elim (htwo propPSym Fin.elim0 hval)
  | t =>
    exfalso
    rcases hterm.1.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t
        (atA := ⟨propPSym, Fin.elim0⟩) hdef le_rfl hval with ⟨i, _, hiu, _, hmb⟩
    rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff] at hmb
    rcases hmb with ⟨r, hr, _, as, hlen, _, hbody⟩
    rcases Finset.mem_singleton.mp hr with rfl
    rcases as with _ | ⟨_, _⟩
    · change ThreeVal.t = (A i).interpPred propPSym _ at hbody
      change (A i).interpPred propPSym Fin.elim0 = .u at hiu
      rw [show (fun j : Fin propPSym.arity ↦
          (Fin.elim0 j : FOTerm).eval ((A i).updateObjs loopRule.vars []).interpFunc) =
          Fin.elim0 from funext fun j ↦ Fin.elim0 j, hiu] at hbody
      cases hbody
    · cases hlen

/-- No two-valued model of `loopDef` satisfies $P$. -/
theorem modelsWfDef_loopDef_not_modelsFO_loopPAtom {D : Type*} {I : TwoValStruct D}
    (hmod : I.ModelsWfDef loopDef) : ¬ I.ModelsFO loopPAtom := by
  have hf := wfModel_loopDef_eval_false hmod
  rw [TwoValStruct.modelsFO_iff]
  have hev : loopPAtom.eval I.toThreeValStruct = .f := by
    change I.toThreeValStruct.interpPred propPSym _ = .f
    rwa [show (fun j : Fin propPSym.arity ↦
      (Fin.elim0 j : FOTerm).eval I.toThreeValStruct.interpFunc) = Fin.elim0 from
        funext fun j ↦ Fin.elim0 j]
  rw [hev]; intro h; cases h

/-- Invalid sequent $\{P \leftarrow P\} \vdash P$. -/
def badLoopSequent : FOIDSequent := ⟨loopDef, ∅, {loopPAtom}⟩

/-- Infinite `(def R)` pre-proof of $\{P \leftarrow P\} \vdash P$ with no `(case)` rules. -/
def badLoopPreProof : InfDerivation ℕ where
  edgeTag i j := if j = i + 1 then some .unary else none
  root := 0
  label _ := badLoopSequent
  ruleApp _ := some (.defR loopDef ∅ ∅ loopRule (Finset.mem_singleton_self _) [] rfl)
  valid_step i app happ := by
    cases happ
    refine ⟨congrArg (fun x ↦ FOIDSequent.mk loopDef ∅ {x}) loopRule_instHead,
      fun m tag htag ↦ ?_, fun tag S' hs ↦ ?_⟩
    · split_ifs at htag with hm
      injection htag with ht; subst hm ht
      exact congrArg (fun x ↦ some (FOIDSequent.mk loopDef ∅ {x})) loopRule_instBody
    · cases tag <;> cases hs
      exact ⟨i + 1, by simp⟩
  bud_no_child _ h := by cases h

/-- `badLoopPreProof` has no buds and is therefore an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof. -/
theorem badLoopPreProof_isPreProof : badLoopPreProof.IsPreProof := by
  intro n h; rw [InfDerivation.rule_eq_none_iff] at h; cases h

/-- `badLoopPreProof` violates the trace condition, since it contains no `(case)` applications. -/
theorem badLoopPreProof_not_hasTraceCondition : ¬ badLoopPreProof.HasTraceCondition := by
  intro htc
  have hbr : badLoopPreProof.IsInfBranch id :=
    ⟨rfl, fun i ↦ by simp [InfDerivation.edge, badLoopPreProof]⟩
  rcases htc id hbr with ⟨_, _, _, hprog⟩
  rcases hprog 0 with ⟨_, _, app, tag, happ, _, hsp⟩
  change some _ = some app at happ; cases happ; cases tag <;> exact hsp

/-- `badLoopPreProof` is not an $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of `badLoopSequent`. -/
theorem badLoopPreProof_not_isInfProof : ¬ badLoopPreProof.IsInfProofOf badLoopSequent :=
  fun h ↦ badLoopPreProof_not_hasTraceCondition h.2.2

/-- The sequent $\{P \leftarrow P\} \vdash P$ is not provable in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem badLoopSequent_not_isInfProvable : ¬ badLoopSequent.IsInfProvable := by
  intro hprov
  have hval := thm_soundness_inf hprov
  let M : TwoValStruct Unit := ⟨{.pred propPSym}, fun _ _ ↦ (), fun _ _ ↦ false⟩
  have hmod : M.ModelsWfDef loopDef := by
    rcases (existsUnique_wfModel loopDef M).exists with ⟨W, hW⟩
    have hPf := wfModel_loopDef_eval_false hW
    rcases hW with ⟨β, A, hterm, rfl⟩
    have hexp := hterm.1.expands β le_rfl
    have heq : A β = M.toThreeValStruct :=
      ThreeValStruct.ext hexp.1 (funext fun _ ↦ funext fun _ ↦ rfl)
        (funext fun P ↦ funext fun args ↦ by
          by_cases hP : P = propPSym
          · subst hP
            rw [show args = Fin.elim0 from funext fun j ↦ Fin.elim0 j, hPf]; rfl
          · exact hexp.2.2 P (fun hm ↦ by
              rcases FOIDDef.mem_defPreds.mp hm with ⟨r, hr, rfl⟩
              rcases Finset.mem_singleton.mp hr with rfl; exact hP rfl) args)
    exact ⟨β, A, hterm, heq.symm⟩
  rcases hval Unit M hmod (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) with ⟨ψ, hψ, hmψ⟩
  rcases Finset.mem_singleton.mp hψ with rfl
  exact modelsWfDef_loopDef_not_modelsFO_loopPAtom hmod hmψ

end Papers.arxiv_2609_26337
