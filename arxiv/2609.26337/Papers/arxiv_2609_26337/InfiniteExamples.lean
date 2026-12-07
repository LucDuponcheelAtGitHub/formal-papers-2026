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

public import «Papers».arxiv_2609_26337.Examples
public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import «Papers».arxiv_2609_26337.CycleNormalization
import «Papers».arxiv_2609_26337.Soundness

/-!
# Infinitary and Cyclic Proofs for Natural Numbers, Even/Odd, and Even/Double

Formalizes the infinite proof segments and cyclic counterparts from Sections 3–4:

- Examples 8 & 11a (`ex:inf-proof-nat-even-odd`): cyclic proof `cycProofNatEvenOdd` and its
  tree unraveling `infProofNatEvenOdd` of
  $\Phi_N \cup \Phi_{E,O}, \mathit{Nat}(n) \vdash \mathit{Even}(n), \mathit{Odd}(n)$.
- Examples 9 & 11b (`ex:inf-proof-even-implies-double`): cyclic proof `cycProofEvenImpliesDouble`
  and its tree unraveling `infProofEvenImpliesDouble` of
  $\Phi_N \cup \Phi_E \cup \Phi_D, \mathit{Even}(n) \vdash \mathit{Double}(n)$.

## Main declarations

- `Papers.arxiv_2609_26337.cycProofNatEvenOdd`,
  `Papers.arxiv_2609_26337.cycProofNatEvenOdd_isCycProof`,
  `Papers.arxiv_2609_26337.infProofNatEvenOdd`,
  `Papers.arxiv_2609_26337.infProofNatEvenOdd_isInfProof`: Cyclic and infinitary proofs of
  $\Phi_N \cup \Phi_{E,O}, \mathit{Nat}(n) \vdash \mathit{Even}(n), \mathit{Odd}(n)$.
- `Papers.arxiv_2609_26337.cycProofEvenImpliesDouble`,
  `Papers.arxiv_2609_26337.cycProofEvenImpliesDouble_isCycProof`,
  `Papers.arxiv_2609_26337.infProofEvenImpliesDouble`,
  `Papers.arxiv_2609_26337.infProofEvenImpliesDouble_isInfProof`: Cyclic and infinitary proofs of
  $\Phi_N \cup \Phi_E \cup \Phi_D, \mathit{Even}(n) \vdash \mathit{Double}(n)$.

## Source correspondence

- `infinite-proofs.tex`: lines 316–412 (Examples 3.5 and 3.6).
- `cyclic-proofs.tex`: lines 20–30 (Example 4.2: cyclic counterparts via `(subst)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Private Symbolic, Graph, and Cycle Helpers -/

@[simp] private theorem zeroTerm_simulSubst (σ : ObjSym → FOTerm) :
    zeroTerm.simulSubst σ = σ 0 := rfl
private theorem succTerm_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (succTerm t).simulSubst σ = succTerm (t.simulSubst σ) := by simp [succTerm, succSym]
@[simp] private theorem zeroTerm_freeObjs : zeroTerm.freeObjs = {0} := rfl
private theorem succTerm_freeObjs (t : FOTerm) :
    (succTerm t).freeObjs = t.freeObjs := by simp [succTerm, succSym]
@[simp] private theorem natAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (natAtom t).simulSubst σ = natAtom (t.simulSubst σ) := rfl
@[simp] private theorem natAtom_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (natAtom t).subst x s = natAtom (t.subst x s) := rfl
@[simp] private theorem natAtom_freeObjs (t : FOTerm) : (natAtom t).freeObjs = t.freeObjs := by
  simp [natAtom, natPred]
@[simp] private theorem evenAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (evenAtom t).simulSubst σ = evenAtom (t.simulSubst σ) := rfl
@[simp] private theorem evenAtom_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (evenAtom t).subst x s = evenAtom (t.subst x s) := rfl
private theorem evenAtom_freeObjs (t : FOTerm) : (evenAtom t).freeObjs = t.freeObjs := by
  simp [evenAtom, evenPred]
@[simp] private theorem oddAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (oddAtom t).simulSubst σ = oddAtom (t.simulSubst σ) := rfl
@[simp] private theorem oddAtom_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (oddAtom t).subst x s = oddAtom (t.subst x s) := rfl
@[simp] private theorem oddAtom_freeObjs (t : FOTerm) : (oddAtom t).freeObjs = t.freeObjs := by
  simp [oddAtom, oddPred]
@[simp] private theorem doubleAtom_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (doubleAtom t).simulSubst σ = doubleAtom (t.simulSubst σ) := rfl
@[simp] private theorem doubleAtom_subst (t : FOTerm) (x : ObjSym) (s : FOTerm) :
    (doubleAtom t).subst x s = doubleAtom (t.subst x s) := rfl
@[simp] private theorem doubleAtom_freeObjs (t : FOTerm) :
    (doubleAtom t).freeObjs = t.freeObjs := by
  simp [doubleAtom, doublePred]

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

private theorem natZeroRule_freeObjs : natZeroRule.freeObjs = {0} :=
  freeObjs_zero_rule rfl (by decide) rfl
private theorem natSuccRule_freeObjs : natSuccRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl (by decide) (by decide)
private theorem evenZeroRule_freeObjs : evenZeroRule.freeObjs = {0} :=
  freeObjs_zero_rule rfl (by decide) rfl
private theorem evenSuccRule_freeObjs : evenSuccRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl (by decide) (by decide)
private theorem evenFromOddRule_freeObjs : evenFromOddRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl (by decide) (by decide)
private theorem oddFromEvenRule_freeObjs : oddFromEvenRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl (by decide) (by decide)
private theorem doubleZeroRule_freeObjs : doubleZeroRule.freeObjs = {0} :=
  freeObjs_zero_rule rfl (by decide) rfl
private theorem doubleSuccSuccRule_freeObjs : doubleSuccSuccRule.freeObjs = ∅ :=
  freeObjs_var2_rule rfl (by decide) (by decide)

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

private theorem not_dead_along_infPath {Node : Type*} {D : InfDerivation Node}
    (dead : Node → Bool) (rank : Node → ℕ)
    (hdead_step : ∀ x y : Node, dead x = true → D.edge x y → dead y = true ∧ rank y < rank x)
    {π : ℕ → Node} (hpath : D.IsInfPath π) (t : ℕ) : dead (π t) = false := by
  suffices hno : ∀ (r : ℕ) (s : ℕ), rank (π s) = r → dead (π s) = true → False by
    cases hd : dead (π t)
    · rfl
    · exact False.elim (hno (rank (π t)) t rfl hd)
  intro r
  induction r using Nat.strong_induction_on with | ind r ih =>
  intro s hr hd
  rcases hdead_step (π s) (π (s + 1)) hd (hpath s) with ⟨hd', hlt⟩
  exact ih (rank (π (s + 1))) (hr ▸ hlt) (s + 1) rfl hd'

private theorem deterministic_cycle_tail {Node : Type*} {D : InfDerivation Node}
    {L : ℕ} (hL : 0 < L) (cyc : Fin L → Node)
    (dead : Node → Bool) (rank : Node → ℕ)
    (hdead_step : ∀ x y : Node, dead x = true → D.edge x y → dead y = true ∧ rank y < rank x)
    (hcyc_step : ∀ (j : Fin L) (y : Node), D.edge (cyc j) y →
      y = cyc ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ ∨ dead y = true)
    {π : ℕ → Node} (hpath : D.IsInfPath π) {k : ℕ} (hk : π k = cyc ⟨0, hL⟩) (i : ℕ) :
    π (k + i) = cyc ⟨i % L, Nat.mod_lt _ hL⟩ := by
  induction i with
  | zero => simpa using hk
  | succ i ih =>
    have hed : D.edge (cyc ⟨i % L, Nat.mod_lt _ hL⟩) (π (k + i + 1)) := ih ▸ hpath (k + i)
    rcases hcyc_step ⟨i % L, Nat.mod_lt _ hL⟩ (π (k + i + 1)) hed with heq | hdead
    · have hj' : (⟨(i % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨(i + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext (Nat.mod_add_mod i L 1)
      simpa [Nat.add_assoc, hj'] using heq
    · have hnd := not_dead_along_infPath dead rank hdead_step hpath (k + i + 1)
      rw [hdead] at hnd; cases hnd

private theorem isInfinitelyProgressingTrace_periodic {Node : Type*} {D : InfDerivation Node}
    {L : ℕ} (hL : 0 < L) (cyc : Fin L → Node) (tr : Fin L → FOFormula) (pIdx : Fin L)
    (htr : ∀ j : Fin L,
      let j' : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩
      D.IsEdgeTrace (cyc j) (cyc j') (tr j) (tr j'))
    (hpr :
      let p' : Fin L := ⟨(pIdx.1 + 1) % L, Nat.mod_lt _ hL⟩
      D.IsEdgeProgress (cyc pIdx) (cyc p') (tr pIdx) (tr p'))
    {π : ℕ → Node} {k : ℕ}
    (hπ : ∀ i : ℕ, π (k + i) = cyc ⟨i % L, Nat.mod_lt _ hL⟩) :
    D.IsInfinitelyProgressingTrace (fun i ↦ π (k + i))
      (fun i ↦ tr ⟨i % L, Nat.mod_lt _ hL⟩) := by
  refine ⟨fun i ↦ ?_, fun m ↦ ?_⟩
  · let j : Fin L := ⟨i % L, Nat.mod_lt _ hL⟩
    have hj' : (⟨(i + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext (Nat.mod_add_mod i L 1).symm
    change D.IsEdgeTrace (π (k + i)) (π (k + (i + 1)))
      (tr j) (tr ⟨(i + 1) % L, Nat.mod_lt _ hL⟩)
    rw [hπ i, hπ (i + 1), hj']; exact htr j
  · let i : ℕ := L * (m + 1) + pIdx.1
    have him : m ≤ i := by
      have hm1 : m + 1 ≤ L * (m + 1) := Nat.le_mul_of_pos_left _ hL
      omega
    have hj : (⟨i % L, Nat.mod_lt _ hL⟩ : Fin L) = pIdx :=
      Fin.ext (by dsimp only [i]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt pIdx.2])
    have hj' : (⟨(i + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
        ⟨(pIdx.1 + 1) % L, Nat.mod_lt _ hL⟩ :=
      Fin.ext (by dsimp only [i]; rw [Nat.add_assoc, Nat.mul_add_mod])
    refine ⟨i, him, ?_⟩
    change D.IsEdgeProgress (π (k + i)) (π (k + (i + 1)))
      (tr ⟨i % L, Nat.mod_lt _ hL⟩) (tr ⟨(i + 1) % L, Nat.mod_lt _ hL⟩)
    rw [hπ i, hπ (i + 1), hj, hj']; exact hpr

/-! ### Examples 8 & 11a: Natural Numbers Are Even or Odd -/

/-- Combined definition $\Phi_N \cup \Phi_{E, O}$ from Example 8. -/
@[expose] def natEvenOddDef : FOIDDef := natDef ∪ evenOddDef

/-- Target sequent $\Phi_N \cup \Phi_{E, O}, \mathit{Nat}(n) \vdash \mathit{Even}(n),
\mathit{Odd}(n)$ (using object symbol `1` for $n$ and `2` for rule parameters). -/
def natEvenOddSequent : FOIDSequent :=
  ⟨natEvenOddDef, {natAtom (.var 1)}, {evenAtom (.var 1), oddAtom (.var 1)}⟩

private theorem mem_natEvenOddDef_iff {r : DefRule} :
    r ∈ natEvenOddDef ↔
      r = natZeroRule ∨ r = natSuccRule ∨ r = evenZeroRule ∨ r = evenFromOddRule ∨
        r = oddFromEvenRule := by
  change r ∈ natDef ∪ evenOddDef ↔ _
  simp [natDef, evenOddDef]; tauto

private theorem natPred_mem_natEvenOddDef : natPred ∈ natEvenOddDef.defPreds :=
  FOIDDef.mem_defPreds.mpr ⟨natZeroRule, mem_natEvenOddDef_iff.mpr (Or.inl rfl), rfl⟩

private theorem natEvenOddDef_freeObjs : natEvenOddDef.freeObjs = {0} := by
  ext x; simp only [FOIDDef.mem_freeObjs, mem_natEvenOddDef_iff]
  constructor
  · rintro ⟨r, hr, hx⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rwa [natZeroRule_freeObjs] at hx
    · rw [natSuccRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
    · rwa [evenZeroRule_freeObjs] at hx
    · rw [evenFromOddRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
    · rw [oddFromEvenRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
  · intro hx; exact ⟨natZeroRule, Or.inl rfl, natZeroRule_freeObjs ▸ hx⟩

private theorem natEvenOdd_fresh3 :
    (3 : ObjSym) ∉ natEvenOddDef.freeObjs ∪ freeObjsFinset ∅ ∪
      freeObjsFinset {evenAtom (.var 1), oddAtom (.var 1)} ∪ (natAtom (.var 1)).freeObjs := by
  rw [natEvenOddDef_freeObjs]
  simp [freeObjsFinset, evenAtom_freeObjs]

private theorem natZeroRule_instHead : natZeroRule.instHead [] = natAtom zeroTerm := rfl
private theorem natZeroRule_instBody : natZeroRule.instBody [] = .top := rfl
private theorem evenZeroRule_instHead8 : evenZeroRule.instHead [] = evenAtom zeroTerm := rfl
private theorem evenZeroRule_instBody8 : evenZeroRule.instBody [] = .top := rfl
private theorem evenFromOddRule_instHead (t : FOTerm) :
    evenFromOddRule.instHead [t] = evenAtom (succTerm t) := by
  simp only [DefRule.instHead_def, evenFromOddRule, succTerm_simulSubst, substMapOfLists]
  rfl
private theorem evenFromOddRule_instBody (t : FOTerm) :
    evenFromOddRule.instBody [t] = oddAtom t := by
  simp only [DefRule.instBody_def, evenFromOddRule, oddAtom_simulSubst, substMapOfLists]
  simp
private theorem oddFromEvenRule_instHead (t : FOTerm) :
    oddFromEvenRule.instHead [t] = oddAtom (succTerm t) := by
  simp only [DefRule.instHead_def, oddFromEvenRule, succTerm_simulSubst, substMapOfLists]
  rfl
private theorem oddFromEvenRule_instBody (t : FOTerm) :
    oddFromEvenRule.instBody [t] = evenAtom t := by
  simp only [DefRule.instBody_def, oddFromEvenRule, evenAtom_simulSubst, substMapOfLists]
  simp
private theorem natSuccRule_instBody (t : FOTerm) :
    natSuccRule.instBody [t] = natAtom t := by
  simp only [DefRule.instBody_def, natSuccRule, natAtom_simulSubst, substMapOfLists]
  simp

private def ex8CaseApp : RuleApp :=
  .caseL natEvenOddDef ∅ {evenAtom (.var 1), oddAtom (.var 1)} natPred natPred_mem_natEvenOddDef
    (fun _ ↦ .var 1) (fun r ↦ if r.vars = [] then [] else [3])
    (by
      intro r hr hpred
      rcases mem_natEvenOddDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · cases hpred
      · cases hpred
      · cases hpred)
    (by
      intro r hr _
      rcases mem_natEvenOddDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_singleton _)
    (by
      intro r hr hpred y hy
      rcases mem_natEvenOddDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl
      · simp [natZeroRule] at hy
      · simp only [natSuccRule, List.cons_ne_nil, ↓reduceIte, List.mem_singleton] at hy
        subst hy; exact natEvenOdd_fresh3
      all_goals cases hpred)

private def ex8EqNZero : FOFormula := .eq (.var 1) zeroTerm
private def ex8EqNSuccM : FOFormula := .eq (.var 1) (succTerm (.var 3))

private def ex8Label (n : Fin 11) : FOIDSequent :=
  match n.1 with
  | 0 => natEvenOddSequent
  | 1 => ⟨natEvenOddDef, {.top, ex8EqNZero}, {evenAtom (.var 1), oddAtom (.var 1)}⟩
  | 2 => ⟨natEvenOddDef, {ex8EqNZero}, {evenAtom (.var 1)}⟩
  | 3 => ⟨natEvenOddDef, ∅, {evenAtom zeroTerm}⟩
  | 4 => ⟨natEvenOddDef, ∅, {.top}⟩
  | 5 => ⟨natEvenOddDef, {natAtom (.var 3), ex8EqNSuccM}, {evenAtom (.var 1), oddAtom (.var 1)}⟩
  | 6 => ⟨natEvenOddDef, {natAtom (.var 3)},
      {evenAtom (succTerm (.var 3)), oddAtom (succTerm (.var 3))}⟩
  | 7 => ⟨natEvenOddDef, {natAtom (.var 3)},
      {oddAtom (.var 3), oddAtom (succTerm (.var 3))}⟩
  | 8 => ⟨natEvenOddDef, {natAtom (.var 3)}, {oddAtom (.var 3), evenAtom (.var 3)}⟩
  | 9 => ⟨natEvenOddDef, {natAtom (.var 3)}, {evenAtom (.var 3), oddAtom (.var 3)}⟩
  | _ => natEvenOddSequent

private def ex8Children (n : Fin 11) : List (PremTag × Fin 11) :=
  match n.1 with
  | 0 => [(.caseRule natZeroRule, 1), (.caseRule natSuccRule, 5)]
  | 1 => [(.unary, 2)] | 2 => [(.unary, 3)] | 3 => [(.unary, 4)] | 4 => []
  | 5 => [(.unary, 6)] | 6 => [(.unary, 7)] | 7 => [(.unary, 8)] | 8 => [(.unary, 9)]
  | 9 => [(.unary, 10)] | _ => []

private def ex8Depth (n : Fin 11) : ℕ :=
  match n.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 4 | 9 => 5 | _ => 6

private def ex8RuleApp (n : Fin 11) : Option RuleApp :=
  match n.1 with
  | 0 => some ex8CaseApp
  | 1 => some (.wk natEvenOddDef {.top, ex8EqNZero} {evenAtom (.var 1), oddAtom (.var 1)}
      {ex8EqNZero} {evenAtom (.var 1)}
      (by intro x hx; simp at hx ⊢; tauto) (by intro x hx; simp at hx ⊢; tauto))
  | 2 => some (.eqL natEvenOddDef ∅ {evenAtom (.var 1)} 1 4 (.var 1) zeroTerm
      (by rw [natEvenOddDef_freeObjs]; simp) (by rw [natEvenOddDef_freeObjs]; simp))
  | 3 => some (.defR natEvenOddDef ∅ ∅ evenZeroRule
      (mem_natEvenOddDef_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) [] rfl)
  | 4 => some (.ax natEvenOddDef ∅ {.top} (Or.inr (Or.inr (Finset.mem_singleton_self _))))
  | 5 => some (.eqL natEvenOddDef {natAtom (.var 3)}
      {evenAtom (.var 1), oddAtom (.var 1)} 1 4 (.var 1) (succTerm (.var 3))
      (by rw [natEvenOddDef_freeObjs]; simp) (by rw [natEvenOddDef_freeObjs]; simp))
  | 6 => some (.defR natEvenOddDef {natAtom (.var 3)} {oddAtom (succTerm (.var 3))}
      evenFromOddRule (mem_natEvenOddDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      [.var 3] rfl)
  | 7 => some (.defR natEvenOddDef {natAtom (.var 3)} {oddAtom (.var 3)}
      oddFromEvenRule (mem_natEvenOddDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      [.var 3] rfl)
  | 8 => some (.wk natEvenOddDef {natAtom (.var 3)} {oddAtom (.var 3), evenAtom (.var 3)}
      {natAtom (.var 3)} {evenAtom (.var 3), oddAtom (.var 3)}
      (Finset.Subset.refl _) (by intro x hx; simp at hx ⊢; tauto))
  | 9 => some (.subst natEvenOddDef {natAtom (.var 1)}
      {evenAtom (.var 1), oddAtom (.var 1)} 1 (.var 3) (by rw [natEvenOddDef_freeObjs]; simp))
  | _ => none

private theorem ex8_casePrem_eq (tag : PremTag) :
    ex8CaseApp.premSequent tag =
      if tag = .caseRule natZeroRule then some (ex8Label 1)
      else if tag = .caseRule natSuccRule then some (ex8Label 5)
      else none := by
  cases tag with
  | unary | left | right => simp [ex8CaseApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [ex8CaseApp, RuleApp.premSequent]
    by_cases hr1 : r = natZeroRule
    · subst hr1
      have hcond : natZeroRule ∈ natEvenOddDef ∧ natZeroRule.headPred = natPred :=
        ⟨mem_natEvenOddDef_iff.mpr (Or.inl rfl), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_unary (P := natPred) rfl (.var 1) natZeroRule rfl []
      have hb : natZeroRule.instBody (List.map FOTerm.var []) = .top := natZeroRule_instBody
      have hs : (natZeroRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
          (substMapOfLists natZeroRule.vars ([].map FOTerm.var)) = zeroTerm := rfl
      simp only [casePremise, natZeroRule, ↓reduceIte] at haux hb hs ⊢
      rw [haux, hs, hb]
      ext φ; simp [ex8Label, ex8EqNZero]
    · by_cases hr2 : r = natSuccRule
      · subst hr2
        have hcond : natSuccRule ∈ natEvenOddDef ∧ natSuccRule.headPred = natPred :=
          ⟨mem_natEvenOddDef_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩
        have hne : PremTag.caseRule natSuccRule ≠ .caseRule natZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        rw [dite_eq_left hcond, ite_eq_right hne, ite_eq_left rfl]
        refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
        have haux := caseAuxEqs_unary (P := natPred) rfl (.var 1) natSuccRule rfl [3]
        have hb : natSuccRule.instBody [.var 3] = natAtom (.var 3) := natSuccRule_instBody (.var 3)
        have hs : (natSuccRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
            (substMapOfLists natSuccRule.vars ([3].map FOTerm.var)) = succTerm (.var 3) := by
          simp [natSuccRule, succTerm, succSym, substMapOfLists]
        simp only [casePremise, natSuccRule, List.cons_ne_nil, ↓reduceIte, List.map_cons,
          List.map_nil] at haux hb hs ⊢
        rw [haux, hs, hb]
        ext φ; simp [ex8Label, ex8EqNSuccM]
      · have hnot : ¬ (r ∈ natEvenOddDef ∧ r.headPred = natPred) := by
          rintro ⟨hm, hp⟩
          rcases mem_natEvenOddDef_iff.mp hm with rfl | rfl | rfl | rfl | rfl
          · exact hr1 rfl
          · exact hr2 rfl
          all_goals cases hp
        have hne1 : PremTag.caseRule r ≠ .caseRule natZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        have hne2 : PremTag.caseRule r ≠ .caseRule natSuccRule := fun h ↦
          hr2 (PremTag.caseRule.inj h)
        rw [dite_eq_right hnot, ite_eq_right hne1, ite_eq_right hne2]

private theorem ex8_depth_edge :
    ∀ n m : Fin 11, (edgeFromChildren ex8Children n m).isSome = true →
      ex8Depth m = ex8Depth n + 1 := by
  decide

private theorem ex8_nat3_substPair14 (u v : FOTerm) :
    (natAtom (.var 3)).substPair 1 u 4 v = natAtom (.var 3) := by
  simp [FOFormula.substPair_def, substPairMap]

private theorem ex8_even1_substPair14 (u v : FOTerm) :
    (evenAtom (.var 1)).substPair 1 u 4 v = evenAtom u := by
  simp [FOFormula.substPair_def, substPairMap]

private theorem ex8_odd1_substPair14 (u v : FOTerm) :
    (oddAtom (.var 1)).substPair 1 u 4 v = oddAtom u := by
  simp [FOFormula.substPair_def, substPairMap]

/-- Explicit $11$-node $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\Phi_N \cup \Phi_{E, O}, \mathit{Nat}(n) \vdash \mathit{Even}(n), \mathit{Odd}(n)$
(Examples 8 & 11a). -/
def cycProofNatEvenOdd : CycPreProof (Fin 11) where
  deriv :=
    { edgeTag := edgeFromChildren ex8Children
      root := 0
      label := ex8Label
      ruleApp := ex8RuleApp
      valid_step := by
        intro n app happ
        fin_cases n <;> cases happ
        · exact valid_step_two rfl (by intro h; cases h) (by decide) rfl ex8_casePrem_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex8Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substPairFinset, ex8Label, ex8EqNZero]
            · simp [RuleApp.conclusion, substPairFinset, ex8_even1_substPair14, ex8Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex8Label]
              · simp [substPairFinset, ex8_even1_substPair14, ex8Label]
            all_goals rfl
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk natEvenOddDef ∅ {x}) evenZeroRule_instHead8)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk natEvenOddDef ∅ {x}))
                  evenZeroRule_instBody8
              all_goals rfl
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp only [RuleApp.conclusion, substPairFinset, Finset.image_singleton,
                ex8_nat3_substPair14, ex8Label, ex8EqNSuccM]
              exact Finset.insert_comm (ex8EqNSuccM) (natAtom (.var 3)) ∅
            · simp [RuleApp.conclusion, substPairFinset, ex8_even1_substPair14,
                ex8_odd1_substPair14, ex8Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex8_nat3_substPair14, ex8Label]
              · simp [substPairFinset, ex8_even1_substPair14, ex8_odd1_substPair14, ex8Label]
            all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl rfl ?_
            dsimp only [RuleApp.conclusion]
            rw [evenFromOddRule_instHead]; rfl
          · cases t
            · refine congrArg some (FOIDSequent.ext rfl rfl ?_)
              dsimp only [RuleApp.premSequent]
              rw [evenFromOddRule_instBody]; rfl
            all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl rfl ?_
            dsimp only [RuleApp.conclusion]
            rw [oddFromEvenRule_instHead]
            ext φ; simp [ex8Label]; tauto
          · cases t
            · refine congrArg some (FOIDSequent.ext rfl rfl ?_)
              dsimp only [RuleApp.premSequent]
              rw [oddFromEvenRule_instBody]
              ext φ; simp [ex8Label]; tauto
            all_goals rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex8Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substFinset, ex8Label]
            · simp [RuleApp.conclusion, substFinset, ex8Label]
          · cases t <;> simp [RuleApp.premSequent, ex8Label, natEvenOddSequent]
      bud_no_child := by intro n hn m; revert n m hn; decide }
  depth := ex8Depth
  depth_root := rfl
  depth_edge := @ex8_depth_edge
  unique_parent := unique_parent_of_decide 0 (by decide)
  repeatFun n := if n = 10 then 0 else n
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb ⊢
    change ex8RuleApp b = none at hb
    change ex8RuleApp (if b = 10 then 0 else b) ≠ none
    revert b hb; decide
  repeat_companion := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    change ex8RuleApp b = none at hb
    fin_cases b
    any_goals (cases hb; done)
    rfl

private def ex8CycleNodes (j : Fin 6) : Fin 11 :=
  match j.1 with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 9 | _ => 10

private def ex8CycleTrace (j : Fin 6) : FOFormula :=
  match j.1 with | 5 => natAtom (.var 1) | _ => natAtom (.var 3)

private def ex8Dead (x : Fin 11) : Bool :=
  match x.1 with | 1 | 2 | 3 | 4 => true | _ => false

private def ex8DeadRank (x : Fin 11) : ℕ :=
  match x.1 with | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0

private theorem ex8_toGraph_edge_iff (x y : Fin 11) :
    cycProofNatEvenOdd.toGraph.edge x y ↔
      (edgeFromChildren ex8Children (if x = 10 then (0 : Fin 11) else x) y).isSome = true := by
  fin_cases x <;> rfl

private theorem ex8_dead_step :
    ∀ x y : Fin 11, ex8Dead x = true → cycProofNatEvenOdd.toGraph.edge x y →
      ex8Dead y = true ∧ ex8DeadRank y < ex8DeadRank x := by
  intro x y hdx he
  rw [ex8_toGraph_edge_iff] at he
  revert x y hdx he; decide

private theorem ex8_cycle_step :
    ∀ (j : Fin 6) (y : Fin 11), cycProofNatEvenOdd.toGraph.edge (ex8CycleNodes j) y →
      y = ex8CycleNodes ⟨(j.1 + 1) % 6, by omega⟩ ∨ ex8Dead y = true := by
  intro j y he
  rw [ex8_toGraph_edge_iff] at he
  revert j y he; decide

private theorem ex8_unique_live_root_child :
    ∀ y : Fin 11,
      (edgeFromChildren ex8Children (if (0 : Fin 11) = 10 then 0 else 0) y).isSome = true →
      ex8Dead y = false → y = ex8CycleNodes ⟨0, by omega⟩ := by
  decide

private theorem ex8_bud_edgeTag_natSucc :
    cycProofNatEvenOdd.toGraph.edgeTag (ex8CycleNodes ⟨5, by omega⟩)
      (ex8CycleNodes ⟨(5 + 1) % 6, by omega⟩) = some (.caseRule natSuccRule) := by
  have h10 : ex8RuleApp 10 = none := rfl
  have hex : ex8CycleNodes ⟨5, by omega⟩ = 10 := rfl
  have hex0 : ex8CycleNodes ⟨(5 + 1) % 6, by omega⟩ = 5 := rfl
  rw [hex, hex0]
  change edgeFromChildren ex8Children (if (ex8RuleApp 10).isNone then 0 else 10) 5 =
    some (.caseRule natSuccRule)
  rfl

/-- `cycProofNatEvenOdd` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
`natEvenOddSequent` (Example 4.2). -/
theorem cycProofNatEvenOdd_isCycProof :
    cycProofNatEvenOdd.IsCycProofOf natEvenOddSequent := by
  refine ⟨rfl, fun π ⟨h0, hpath⟩ ↦ ⟨1, fun i ↦ ex8CycleTrace ⟨i % 6, by omega⟩, ?_⟩⟩
  have h1 : π 1 = ex8CycleNodes ⟨0, by omega⟩ := by
    have hroot : cycProofNatEvenOdd.toGraph.root = 0 := rfl
    have hed : cycProofNatEvenOdd.toGraph.edge 0 (π 1) := by
      rw [← hroot, ← h0]; exact hpath 0
    rw [ex8_toGraph_edge_iff] at hed
    exact ex8_unique_live_root_child (π 1) hed
      (not_dead_along_infPath ex8Dead ex8DeadRank ex8_dead_step hpath 1)
  refine isInfinitelyProgressingTrace_periodic (by omega) ex8CycleNodes ex8CycleTrace ⟨5, by omega⟩
    ?_ ?_ ?_
  · intro j; fin_cases j
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, natAtom (.var 3), 1, 4,
        (ex8_nat3_substPair14 _ _).symm, (ex8_nat3_substPair14 _ _).symm⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inr ⟨?_, rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inr ⟨?_, rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl,
        Finset.mem_union_left _ (Finset.mem_singleton_self _), ?_⟩
      change natAtom (.var 3) = (natAtom (.var 1)).subst 1 (.var 3); rfl
    · refine ⟨ex8CaseApp, .caseRule natSuccRule, rfl, ex8_bud_edgeTag_natSucc,
        ⟨⟨mem_natEvenOddDef_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩, ?_, ?_, Or.inl ⟨rfl, Or.inl ?_⟩⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · dsimp only [ex8CycleTrace, natSuccRule]; exact (natSuccRule_instBody (.var 3)).symm
  · refine ⟨ex8CaseApp, .caseRule natSuccRule, rfl, ex8_bud_edgeTag_natSucc,
      ⟨mem_natEvenOddDef_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩, rfl, ?_⟩
    exact Or.inl (by
      dsimp only [ex8CycleTrace, natSuccRule]; exact (natSuccRule_instBody (.var 3)).symm)
  · exact deterministic_cycle_tail (by omega) ex8CycleNodes ex8Dead ex8DeadRank
      ex8_dead_step ex8_cycle_step hpath h1

/-- The tree unraveling of `cycProofNatEvenOdd` is an explicit
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of `natEvenOddSequent` (Example 3.5). -/
noncomputable def infProofNatEvenOdd : InfDerivation (GraphBranch cycProofNatEvenOdd) :=
  cycProofNatEvenOdd.treeUnraveling

/-- `infProofNatEvenOdd` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of
`natEvenOddSequent` (Example 3.5). -/
theorem infProofNatEvenOdd_isInfProof :
    infProofNatEvenOdd.IsInfProofOf natEvenOddSequent :=
  prop_treeUnraveling_isInfProof cycProofNatEvenOdd_isCycProof

/-! ### Examples 9 & 11b: Every Even Number Is Double -/

/-- Combined definition $\Phi_N \cup \Phi_E \cup \Phi_D$ from Example 9. -/
@[expose] def evenDoubleDef : FOIDDef := natDef ∪ evenDef ∪ doubleDef

/-- Target sequent $\Phi_N \cup \Phi_E \cup \Phi_D, \mathit{Even}(n) \vdash
\mathit{Double}(n)$ (using object symbol `1` for $n$, `3` for $m$, and `4` for $p$). -/
def evenDoubleSequent : FOIDSequent :=
  ⟨evenDoubleDef, {evenAtom (.var 1)}, {doubleAtom (.var 1)}⟩

private theorem mem_evenDoubleDef_iff {r : DefRule} :
    r ∈ evenDoubleDef ↔
      r = natZeroRule ∨ r = natSuccRule ∨ r = evenZeroRule ∨ r = evenSuccRule ∨
        r = doubleZeroRule ∨ r = doubleSuccSuccRule := by
  change r ∈ natDef ∪ evenDef ∪ doubleDef ↔ _
  simp [natDef, evenDef, doubleDef]; tauto

private theorem evenPred_mem_evenDoubleDef : evenPred ∈ evenDoubleDef.defPreds :=
  FOIDDef.mem_defPreds.mpr ⟨evenZeroRule, mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inl rfl))),
    rfl⟩

private theorem natPred_mem_evenDoubleDef : natPred ∈ evenDoubleDef.defPreds :=
  FOIDDef.mem_defPreds.mpr ⟨natZeroRule, mem_evenDoubleDef_iff.mpr (Or.inl rfl), rfl⟩

private theorem evenDoubleDef_freeObjs : evenDoubleDef.freeObjs = {0} := by
  ext x; simp only [FOIDDef.mem_freeObjs, mem_evenDoubleDef_iff]
  constructor
  · rintro ⟨r, hr, hx⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [natZeroRule_freeObjs] at hx
    · rw [natSuccRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
    · rwa [evenZeroRule_freeObjs] at hx
    · rw [evenSuccRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
    · rwa [doubleZeroRule_freeObjs] at hx
    · rw [doubleSuccSuccRule_freeObjs] at hx; exact False.elim (Finset.notMem_empty _ hx)
  · intro hx; exact ⟨natZeroRule, Or.inl rfl, natZeroRule_freeObjs ▸ hx⟩

private theorem evenDouble_fresh3 :
    (3 : ObjSym) ∉ evenDoubleDef.freeObjs ∪ freeObjsFinset ∅ ∪
      freeObjsFinset {doubleAtom (.var 1)} ∪ (evenAtom (.var 1)).freeObjs := by
  rw [evenDoubleDef_freeObjs]; decide

private theorem evenDouble_fresh4 :
    (4 : ObjSym) ∉ evenDoubleDef.freeObjs ∪ freeObjsFinset ∅ ∪
      freeObjsFinset {evenAtom (.var 3), doubleAtom (succTerm (.var 3))} ∪
      (natAtom (.var 3)).freeObjs := by
  rw [evenDoubleDef_freeObjs]
  simp [freeObjsFinset, evenAtom_freeObjs, succTerm_freeObjs]

private theorem doubleZeroRule_instHead : doubleZeroRule.instHead [] = doubleAtom zeroTerm := rfl
private theorem doubleZeroRule_instBody : doubleZeroRule.instBody [] = .top := rfl
private theorem evenSuccRule_instHead9 (t : FOTerm) :
    evenSuccRule.instHead [t] = evenAtom (succTerm t) := by
  simp only [DefRule.instHead_def, evenSuccRule]
  rfl
private theorem evenSuccRule_instBody9 (t : FOTerm) :
    evenSuccRule.instBody [t] = .conj (natAtom t) (.neg (evenAtom t)) := by
  simp only [DefRule.instBody_def, evenSuccRule, FOFormula.simulSubst_conj,
    FOFormula.simulSubst_neg, FOFormula.simulSubst_atom, substMapOfLists]
  simp [natAtom, evenAtom]
private theorem doubleSuccSuccRule_instHead (t : FOTerm) :
    doubleSuccSuccRule.instHead [t] = doubleAtom (succTerm (succTerm t)) := by
  simp only [DefRule.instHead_def, doubleSuccSuccRule, succTerm_simulSubst]
  rfl
private theorem doubleSuccSuccRule_instBody (t : FOTerm) :
    doubleSuccSuccRule.instBody [t] = doubleAtom t := by
  simp only [DefRule.instBody_def, doubleSuccSuccRule, doubleAtom_simulSubst, substMapOfLists]
  simp

private def ex9CaseEvenApp : RuleApp :=
  .caseL evenDoubleDef ∅ {doubleAtom (.var 1)} evenPred evenPred_mem_evenDoubleDef
    (fun _ ↦ .var 1) (fun r ↦ if r.vars = [] then [] else [3])
    (by
      intro r hr hpred
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · cases hpred
      · cases hpred
      · rfl
      · rfl
      · cases hpred
      · cases hpred)
    (by
      intro r hr _
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _)
    (by
      intro r hr hpred y hy
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · cases hpred
      · cases hpred
      · simp [evenZeroRule] at hy
      · simp only [evenSuccRule, List.cons_ne_nil, ↓reduceIte, List.mem_singleton] at hy
        subst hy; exact evenDouble_fresh3
      · cases hpred
      · cases hpred)

private def ex9CaseNatApp : RuleApp :=
  .caseL evenDoubleDef ∅ {evenAtom (.var 3), doubleAtom (succTerm (.var 3))}
    natPred natPred_mem_evenDoubleDef
    (fun _ ↦ .var 3) (fun r ↦ if r.vars = [] then [] else [4])
    (by
      intro r hr hpred
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · cases hpred
      · cases hpred
      · cases hpred
      · cases hpred)
    (by
      intro r hr _
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _
      · exact List.nodup_nil
      · exact List.nodup_singleton _)
    (by
      intro r hr hpred y hy
      rcases mem_evenDoubleDef_iff.mp hr with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [natZeroRule] at hy
      · simp only [natSuccRule, List.cons_ne_nil, ↓reduceIte, List.mem_singleton] at hy
        subst hy; exact evenDouble_fresh4
      · cases hpred
      · cases hpred
      · cases hpred
      · cases hpred)

private def ex9EqNZero : FOFormula := .eq (.var 1) zeroTerm
private def ex9EqNSuccM : FOFormula := .eq (.var 1) (succTerm (.var 3))
private def ex9EqMZero : FOFormula := .eq (.var 3) zeroTerm
private def ex9EqMSuccP : FOFormula := .eq (.var 3) (succTerm (.var 4))

private def ex9Label (n : Fin 22) : FOIDSequent :=
  match n.1 with
  | 0 => evenDoubleSequent
  | 1 => ⟨evenDoubleDef, {.top, ex9EqNZero}, {doubleAtom (.var 1)}⟩
  | 2 => ⟨evenDoubleDef, {ex9EqNZero}, {doubleAtom (.var 1)}⟩
  | 3 => ⟨evenDoubleDef, ∅, {doubleAtom zeroTerm}⟩
  | 4 => ⟨evenDoubleDef, ∅, {.top}⟩
  | 5 => ⟨evenDoubleDef, {.conj (natAtom (.var 3)) (.neg (evenAtom (.var 3))), ex9EqNSuccM},
      {doubleAtom (.var 1)}⟩
  | 6 => ⟨evenDoubleDef, {.conj (natAtom (.var 3)) (.neg (evenAtom (.var 3)))},
      {doubleAtom (succTerm (.var 3))}⟩
  | 7 => ⟨evenDoubleDef, {natAtom (.var 3), .neg (evenAtom (.var 3))},
      {doubleAtom (succTerm (.var 3))}⟩
  | 8 => ⟨evenDoubleDef, {natAtom (.var 3)},
      {evenAtom (.var 3), doubleAtom (succTerm (.var 3))}⟩
  | 9 => ⟨evenDoubleDef, {.top, ex9EqMZero},
      {evenAtom (.var 3), doubleAtom (succTerm (.var 3))}⟩
  | 10 => ⟨evenDoubleDef, {ex9EqMZero}, {evenAtom (.var 3)}⟩
  | 11 => ⟨evenDoubleDef, ∅, {evenAtom zeroTerm}⟩
  | 12 => ⟨evenDoubleDef, ∅, {.top}⟩
  | 13 => ⟨evenDoubleDef, {natAtom (.var 4), ex9EqMSuccP},
      {evenAtom (.var 3), doubleAtom (succTerm (.var 3))}⟩
  | 14 => ⟨evenDoubleDef, {natAtom (.var 4)},
      {evenAtom (succTerm (.var 4)), doubleAtom (succTerm (succTerm (.var 4)))}⟩
  | 15 => ⟨evenDoubleDef, {natAtom (.var 4)},
      {evenAtom (succTerm (.var 4)), doubleAtom (.var 4)}⟩
  | 16 => ⟨evenDoubleDef, {natAtom (.var 4)},
      {.conj (natAtom (.var 4)) (.neg (evenAtom (.var 4))), doubleAtom (.var 4)}⟩
  | 17 => ⟨evenDoubleDef, {natAtom (.var 4)}, {natAtom (.var 4), doubleAtom (.var 4)}⟩
  | 18 => ⟨evenDoubleDef, {natAtom (.var 4)},
      {.neg (evenAtom (.var 4)), doubleAtom (.var 4)}⟩
  | 19 => ⟨evenDoubleDef, {natAtom (.var 4), evenAtom (.var 4)}, {doubleAtom (.var 4)}⟩
  | 20 => ⟨evenDoubleDef, {evenAtom (.var 4)}, {doubleAtom (.var 4)}⟩
  | _ => evenDoubleSequent

private def ex9Children (n : Fin 22) : List (PremTag × Fin 22) :=
  match n.1 with
  | 0 => [(.caseRule evenZeroRule, 1), (.caseRule evenSuccRule, 5)]
  | 1 => [(.unary, 2)] | 2 => [(.unary, 3)] | 3 => [(.unary, 4)] | 4 => []
  | 5 => [(.unary, 6)] | 6 => [(.unary, 7)] | 7 => [(.unary, 8)]
  | 8 => [(.caseRule natZeroRule, 9), (.caseRule natSuccRule, 13)]
  | 9 => [(.unary, 10)] | 10 => [(.unary, 11)] | 11 => [(.unary, 12)] | 12 => []
  | 13 => [(.unary, 14)] | 14 => [(.unary, 15)] | 15 => [(.unary, 16)]
  | 16 => [(.left, 17), (.right, 18)] | 17 => []
  | 18 => [(.unary, 19)] | 19 => [(.unary, 20)] | 20 => [(.unary, 21)] | _ => []

private def ex9Depth (n : Fin 22) : ℕ :=
  match n.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 1 | 6 => 2 | 7 => 3 | 8 => 4
  | 9 => 5 | 10 => 6 | 11 => 7 | 12 => 8
  | 13 => 5 | 14 => 6 | 15 => 7 | 16 => 8 | 17 => 9
  | 18 => 9 | 19 => 10 | 20 => 11 | _ => 12

private def ex9RuleApp (n : Fin 22) : Option RuleApp :=
  match n.1 with
  | 0 => some ex9CaseEvenApp
  | 1 => some (.wk evenDoubleDef {.top, ex9EqNZero} {doubleAtom (.var 1)}
      {ex9EqNZero} {doubleAtom (.var 1)}
      (by intro x hx; simp at hx ⊢; tauto) (Finset.Subset.refl _))
  | 2 => some (.eqL evenDoubleDef ∅ {doubleAtom (.var 1)} 1 5 (.var 1) zeroTerm
      (by rw [evenDoubleDef_freeObjs]; simp) (by rw [evenDoubleDef_freeObjs]; simp))
  | 3 => some (.defR evenDoubleDef ∅ ∅ doubleZeroRule
      (mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) [] rfl)
  | 4 => some (.ax evenDoubleDef ∅ {.top} (Or.inr (Or.inr (Finset.mem_singleton_self _))))
  | 5 => some (.eqL evenDoubleDef {.conj (natAtom (.var 3)) (.neg (evenAtom (.var 3)))}
      {doubleAtom (.var 1)} 1 5 (.var 1) (succTerm (.var 3))
      (by rw [evenDoubleDef_freeObjs]; simp) (by rw [evenDoubleDef_freeObjs]; simp))
  | 6 => some (.conjL evenDoubleDef ∅ {doubleAtom (succTerm (.var 3))}
      (natAtom (.var 3)) (.neg (evenAtom (.var 3))))
  | 7 => some (.negL evenDoubleDef {natAtom (.var 3)} {doubleAtom (succTerm (.var 3))}
      (evenAtom (.var 3)))
  | 8 => some ex9CaseNatApp
  | 9 => some (.wk evenDoubleDef {.top, ex9EqMZero}
      {evenAtom (.var 3), doubleAtom (succTerm (.var 3))} {ex9EqMZero} {evenAtom (.var 3)}
      (by intro x hx; simp at hx ⊢; tauto) (by intro x hx; simp at hx ⊢; tauto))
  | 10 => some (.eqL evenDoubleDef ∅ {evenAtom (.var 3)} 3 5 (.var 3) zeroTerm
      (by rw [evenDoubleDef_freeObjs]; simp) (by rw [evenDoubleDef_freeObjs]; simp))
  | 11 => some (.defR evenDoubleDef ∅ ∅ evenZeroRule
      (mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) [] rfl)
  | 12 => some (.ax evenDoubleDef ∅ {.top} (Or.inr (Or.inr (Finset.mem_singleton_self _))))
  | 13 => some (.eqL evenDoubleDef {natAtom (.var 4)}
      {evenAtom (.var 3), doubleAtom (succTerm (.var 3))} 3 5 (.var 3) (succTerm (.var 4))
      (by rw [evenDoubleDef_freeObjs]; simp) (by rw [evenDoubleDef_freeObjs]; simp))
  | 14 => some (.defR evenDoubleDef {natAtom (.var 4)} {evenAtom (succTerm (.var 4))}
      doubleSuccSuccRule
      (mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) [.var 4] rfl)
  | 15 => some (.defR evenDoubleDef {natAtom (.var 4)} {doubleAtom (.var 4)}
      evenSuccRule (mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      [.var 4] rfl)
  | 16 => some (.conjR evenDoubleDef {natAtom (.var 4)} {doubleAtom (.var 4)}
      (natAtom (.var 4)) (.neg (evenAtom (.var 4))))
  | 17 => some (.ax evenDoubleDef {natAtom (.var 4)} {natAtom (.var 4), doubleAtom (.var 4)}
      (Or.inl ⟨natAtom (.var 4), by simp⟩))
  | 18 => some (.negR evenDoubleDef {natAtom (.var 4)} {doubleAtom (.var 4)} (evenAtom (.var 4)))
  | 19 => some (.wk evenDoubleDef {natAtom (.var 4), evenAtom (.var 4)} {doubleAtom (.var 4)}
      {evenAtom (.var 4)} {doubleAtom (.var 4)}
      (by intro x hx; simp at hx ⊢; tauto) (Finset.Subset.refl _))
  | 20 => some (.subst evenDoubleDef {evenAtom (.var 1)} {doubleAtom (.var 1)} 1 (.var 4)
      (by rw [evenDoubleDef_freeObjs]; simp))
  | _ => none

private theorem ex9_caseEvenPrem_eq (tag : PremTag) :
    ex9CaseEvenApp.premSequent tag =
      if tag = .caseRule evenZeroRule then some (ex9Label 1)
      else if tag = .caseRule evenSuccRule then some (ex9Label 5)
      else none := by
  cases tag with
  | unary | left | right => simp [ex9CaseEvenApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [ex9CaseEvenApp, RuleApp.premSequent]
    by_cases hr1 : r = evenZeroRule
    · subst hr1
      have hcond : evenZeroRule ∈ evenDoubleDef ∧ evenZeroRule.headPred = evenPred :=
        ⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_unary (P := evenPred) rfl (.var 1) evenZeroRule rfl []
      have hb : evenZeroRule.instBody (List.map FOTerm.var []) = .top := evenZeroRule_instBody8
      have hs : (evenZeroRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
          (substMapOfLists evenZeroRule.vars ([].map FOTerm.var)) = zeroTerm := rfl
      simp only [casePremise, evenZeroRule, ↓reduceIte] at haux hb hs ⊢
      rw [haux, hs, hb]
      ext φ; simp [ex9Label, ex9EqNZero]
    · by_cases hr2 : r = evenSuccRule
      · subst hr2
        have hcond : evenSuccRule ∈ evenDoubleDef ∧ evenSuccRule.headPred = evenPred :=
          ⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
        have hne : PremTag.caseRule evenSuccRule ≠ .caseRule evenZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        rw [dite_eq_left hcond, ite_eq_right hne, ite_eq_left rfl]
        refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
        have haux := caseAuxEqs_unary (P := evenPred) rfl (.var 1) evenSuccRule rfl [3]
        have hb : evenSuccRule.instBody [.var 3] =
            .conj (natAtom (.var 3)) (.neg (evenAtom (.var 3))) :=
          evenSuccRule_instBody9 (.var 3)
        have hs : (evenSuccRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
            (substMapOfLists evenSuccRule.vars ([3].map FOTerm.var)) = succTerm (.var 3) := by
          simp [evenSuccRule, succTerm, succSym, substMapOfLists]
        simp only [casePremise, evenSuccRule, List.cons_ne_nil, ↓reduceIte, List.map_cons,
          List.map_nil] at haux hb hs ⊢
        rw [haux, hs, hb]
        ext φ; simp [ex9Label, ex9EqNSuccM]
      · have hnot : ¬ (r ∈ evenDoubleDef ∧ r.headPred = evenPred) := by
          rintro ⟨hm, hp⟩
          rcases mem_evenDoubleDef_iff.mp hm with rfl | rfl | rfl | rfl | rfl | rfl
          · cases hp
          · cases hp
          · exact hr1 rfl
          · exact hr2 rfl
          · cases hp
          · cases hp
        have hne1 : PremTag.caseRule r ≠ .caseRule evenZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        have hne2 : PremTag.caseRule r ≠ .caseRule evenSuccRule := fun h ↦
          hr2 (PremTag.caseRule.inj h)
        rw [dite_eq_right hnot, ite_eq_right hne1, ite_eq_right hne2]

private theorem ex9_caseNatPrem_eq (tag : PremTag) :
    ex9CaseNatApp.premSequent tag =
      if tag = .caseRule natZeroRule then some (ex9Label 9)
      else if tag = .caseRule natSuccRule then some (ex9Label 13)
      else none := by
  cases tag with
  | unary | left | right => simp [ex9CaseNatApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [ex9CaseNatApp, RuleApp.premSequent]
    by_cases hr1 : r = natZeroRule
    · subst hr1
      have hcond : natZeroRule ∈ evenDoubleDef ∧ natZeroRule.headPred = natPred :=
        ⟨mem_evenDoubleDef_iff.mpr (Or.inl rfl), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_unary (P := natPred) rfl (.var 3) natZeroRule rfl []
      have hb : natZeroRule.instBody (List.map FOTerm.var []) = .top := natZeroRule_instBody
      have hs : (natZeroRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
          (substMapOfLists natZeroRule.vars ([].map FOTerm.var)) = zeroTerm := rfl
      simp only [casePremise, natZeroRule, ↓reduceIte] at haux hb hs ⊢
      rw [haux, hs, hb]
      ext φ; simp [ex9Label, ex9EqMZero]
    · by_cases hr2 : r = natSuccRule
      · subst hr2
        have hcond : natSuccRule ∈ evenDoubleDef ∧ natSuccRule.headPred = natPred :=
          ⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩
        have hne : PremTag.caseRule natSuccRule ≠ .caseRule natZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        rw [dite_eq_left hcond, ite_eq_right hne, ite_eq_left rfl]
        refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
        have haux := caseAuxEqs_unary (P := natPred) rfl (.var 3) natSuccRule rfl [4]
        have hb : natSuccRule.instBody [.var 4] = natAtom (.var 4) := natSuccRule_instBody (.var 4)
        have hs : (natSuccRule.headArgs ⟨0, Nat.zero_lt_one⟩).simulSubst
            (substMapOfLists natSuccRule.vars ([4].map FOTerm.var)) = succTerm (.var 4) := by
          simp [natSuccRule, succTerm, succSym, substMapOfLists]
        simp only [casePremise, natSuccRule, List.cons_ne_nil, ↓reduceIte, List.map_cons,
          List.map_nil] at haux hb hs ⊢
        rw [haux, hs, hb]
        ext φ; simp [ex9Label, ex9EqMSuccP]
      · have hnot : ¬ (r ∈ evenDoubleDef ∧ r.headPred = natPred) := by
          rintro ⟨hm, hp⟩
          rcases mem_evenDoubleDef_iff.mp hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hr1 rfl
          · exact hr2 rfl
          all_goals cases hp
        have hne1 : PremTag.caseRule r ≠ .caseRule natZeroRule := fun h ↦
          hr1 (PremTag.caseRule.inj h)
        have hne2 : PremTag.caseRule r ≠ .caseRule natSuccRule := fun h ↦
          hr2 (PremTag.caseRule.inj h)
        rw [dite_eq_right hnot, ite_eq_right hne1, ite_eq_right hne2]

private theorem ex9_depth_edge :
    ∀ n m : Fin 22, (edgeFromChildren ex9Children n m).isSome = true →
      ex9Depth m = ex9Depth n + 1 := by
  decide

private theorem ex9_conj_var3_substPair15 (u v : FOTerm) :
    (FOFormula.conj (natAtom (.var 3)) (.neg (evenAtom (.var 3)))).substPair 1 u 5 v =
      .conj (natAtom (.var 3)) (.neg (evenAtom (.var 3))) := by
  simp [FOFormula.substPair_def, substPairMap]

private theorem ex9_nat4_substPair35 (u v : FOTerm) :
    (natAtom (.var 4)).substPair 3 u 5 v = natAtom (.var 4) := by
  simp [FOFormula.substPair_def, substPairMap]

private theorem ex9_even3_substPair35 (u v : FOTerm) :
    (evenAtom (.var 3)).substPair 3 u 5 v = evenAtom u := by
  simp [FOFormula.substPair_def, substPairMap]

private theorem ex9_doubleSucc3_substPair35 (u v : FOTerm) :
    (doubleAtom (succTerm (.var 3))).substPair 3 u 5 v = doubleAtom (succTerm u) := by
  simp [FOFormula.substPair_def, succTerm_simulSubst, substPairMap]

private theorem ex9_double1_substPair15 (u v : FOTerm) :
    (doubleAtom (.var 1)).substPair 1 u 5 v = doubleAtom u := by
  simp [FOFormula.substPair_def, substPairMap]

/-- Explicit $22$-node $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\Phi_N \cup \Phi_E \cup \Phi_D, \mathit{Even}(n) \vdash \mathit{Double}(n)$
(Examples 9 & 11b). -/
def cycProofEvenImpliesDouble : CycPreProof (Fin 22) where
  deriv :=
    { edgeTag := edgeFromChildren ex9Children
      root := 0
      label := ex9Label
      ruleApp := ex9RuleApp
      valid_step := by
        intro n app happ
        fin_cases n <;> cases happ
        · exact valid_step_two rfl (by intro h; cases h) (by decide) rfl ex9_caseEvenPrem_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex9Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substPairFinset, ex9Label, ex9EqNZero]
            · simp [RuleApp.conclusion, substPairFinset, ex9_double1_substPair15, ex9Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex9Label]
              · simp [substPairFinset, ex9_double1_substPair15, ex9Label]
            all_goals rfl
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk evenDoubleDef ∅ {x}) doubleZeroRule_instHead)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk evenDoubleDef ∅ {x}))
                  doubleZeroRule_instBody
              all_goals rfl
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp only [RuleApp.conclusion, substPairFinset, Finset.image_singleton,
                ex9_conj_var3_substPair15, ex9Label, ex9EqNSuccM]
              exact Finset.insert_comm ex9EqNSuccM _ ∅
            · simp [RuleApp.conclusion, substPairFinset, ex9_double1_substPair15, ex9Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex9_conj_var3_substPair15, ex9Label]
              · simp [substPairFinset, ex9_double1_substPair15, ex9Label]
            all_goals rfl
        · refine valid_step_one rfl rfl fun t ↦ ?_
          cases t
          · refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
            dsimp only [RuleApp.premSequent, ex9Label]; ext φ; simp
          all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ rfl
            dsimp only [RuleApp.conclusion, ex9Label]; ext φ; simp; tauto
          · cases t
            · refine congrArg some (FOIDSequent.ext rfl ?_ ?_) <;>
                (dsimp only [RuleApp.premSequent, ex9Label]; ext φ; simp)
            all_goals rfl
        · exact valid_step_two rfl (by intro h; cases h) (by decide) rfl ex9_caseNatPrem_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex9Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substPairFinset, ex9Label, ex9EqMZero]
            · simp [RuleApp.conclusion, substPairFinset, ex9_even3_substPair35, ex9Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex9Label]
              · simp [substPairFinset, ex9_even3_substPair35, ex9Label]
            all_goals rfl
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk evenDoubleDef ∅ {x}) evenZeroRule_instHead8)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk evenDoubleDef ∅ {x}))
                  evenZeroRule_instBody8
              all_goals rfl
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp only [RuleApp.conclusion, substPairFinset, Finset.image_singleton,
                ex9_nat4_substPair35, ex9Label, ex9EqMSuccP]
              exact Finset.insert_comm ex9EqMSuccP (natAtom (.var 4)) ∅
            · simp [RuleApp.conclusion, substPairFinset, ex9_even3_substPair35,
                ex9_doubleSucc3_substPair35, ex9Label]
          · cases t
            · simp only [RuleApp.premSequent]
              refine congrArg some (FOIDSequent.ext rfl ?_ ?_)
              · simp [substPairFinset, ex9_nat4_substPair35, ex9Label]
              · simp [substPairFinset, ex9_even3_substPair35, ex9_doubleSucc3_substPair35,
                  ex9Label]
            all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl rfl ?_
            dsimp only [RuleApp.conclusion]
            rw [doubleSuccSuccRule_instHead]
            ext φ; simp [ex9Label]; tauto
          · cases t
            · refine congrArg some (FOIDSequent.ext rfl rfl ?_)
              dsimp only [RuleApp.premSequent]
              rw [doubleSuccSuccRule_instBody]
              ext φ; simp [ex9Label]; tauto
            all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl rfl ?_
            dsimp only [RuleApp.conclusion]
            rw [evenSuccRule_instHead9]; rfl
          · cases t
            · refine congrArg some (FOIDSequent.ext rfl rfl ?_)
              dsimp only [RuleApp.premSequent]
              rw [evenSuccRule_instBody9]; rfl
            all_goals rfl
        · exact valid_step_two rfl (by decide) (by decide) rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, ex9Label]
        · exact valid_step_zero rfl rfl fun t ↦ by cases t <;> rfl
        · refine valid_step_one rfl rfl fun t ↦ ?_
          cases t
          · refine congrArg some (FOIDSequent.ext ?_ ?_ rfl)
            · rfl
            · dsimp only [RuleApp.premSequent, ex9Label]
              exact Finset.insert_comm (evenAtom (.var 4)) (natAtom (.var 4)) ∅
          all_goals rfl
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ rfl
            ext φ; simp [RuleApp.conclusion, ex9Label]
          · cases t <;> simp [RuleApp.premSequent, ex9Label]
        · refine valid_step_one rfl ?_ fun t ↦ ?_
          · refine FOIDSequent.ext rfl ?_ ?_
            · simp [RuleApp.conclusion, substFinset, ex9Label]
            · simp [RuleApp.conclusion, substFinset, ex9Label]
          · cases t <;> simp [RuleApp.premSequent, ex9Label, evenDoubleSequent]
      bud_no_child := by intro n hn m; revert n m hn; decide }
  depth := ex9Depth
  depth_root := rfl
  depth_edge := @ex9_depth_edge
  unique_parent := unique_parent_of_decide 0 (by decide)
  repeatFun n := if n = 21 then 0 else n
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb ⊢
    change ex9RuleApp b = none at hb
    change ex9RuleApp (if b = 21 then 0 else b) ≠ none
    revert b hb; decide
  repeat_companion := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    change ex9RuleApp b = none at hb
    fin_cases b
    any_goals (cases hb; done)
    rfl

private def ex9CycleNodes (j : Fin 12) : Fin 22 :=
  match j.1 with
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8 | 4 => 13 | 5 => 14
  | 6 => 15 | 7 => 16 | 8 => 18 | 9 => 19 | 10 => 20 | _ => 21

private def ex9CycleTrace (j : Fin 12) : FOFormula :=
  match j.1 with
  | 0 | 1 => .conj (natAtom (.var 3)) (.neg (evenAtom (.var 3)))
  | 2 => .neg (evenAtom (.var 3))
  | 3 | 4 => evenAtom (.var 3)
  | 5 | 6 => evenAtom (succTerm (.var 4))
  | 7 => .conj (natAtom (.var 4)) (.neg (evenAtom (.var 4)))
  | 8 => .neg (evenAtom (.var 4))
  | 9 | 10 => evenAtom (.var 4)
  | _ => evenAtom (.var 1)

private def ex9Dead (x : Fin 22) : Bool :=
  match x.1 with
  | 1 | 2 | 3 | 4 | 9 | 10 | 11 | 12 | 17 => true
  | _ => false

private def ex9DeadRank (x : Fin 22) : ℕ :=
  match x.1 with
  | 1 | 9 => 4 | 2 | 10 => 3 | 3 | 11 => 2 | 4 | 12 | 17 => 1 | _ => 0

private theorem ex9_toGraph_edge_iff (x y : Fin 22) :
    cycProofEvenImpliesDouble.toGraph.edge x y ↔
      (edgeFromChildren ex9Children (if x = 21 then (0 : Fin 22) else x) y).isSome = true := by
  fin_cases x <;> rfl

private theorem ex9_dead_step :
    ∀ x y : Fin 22, ex9Dead x = true → cycProofEvenImpliesDouble.toGraph.edge x y →
      ex9Dead y = true ∧ ex9DeadRank y < ex9DeadRank x := by
  intro x y hdx he
  rw [ex9_toGraph_edge_iff] at he
  revert x y hdx he; decide

private theorem ex9_cycle_step :
    ∀ (j : Fin 12) (y : Fin 22), cycProofEvenImpliesDouble.toGraph.edge (ex9CycleNodes j) y →
      y = ex9CycleNodes ⟨(j.1 + 1) % 12, by omega⟩ ∨ ex9Dead y = true := by
  intro j y he
  rw [ex9_toGraph_edge_iff] at he
  revert j y he; decide

private theorem ex9_unique_live_root_child :
    ∀ y : Fin 22,
      (edgeFromChildren ex9Children (if (0 : Fin 22) = 21 then 0 else 0) y).isSome = true →
      ex9Dead y = false → y = ex9CycleNodes ⟨0, by omega⟩ := by
  decide

private theorem ex9_bud_edgeTag_evenSucc :
    cycProofEvenImpliesDouble.toGraph.edgeTag (ex9CycleNodes ⟨11, by omega⟩)
      (ex9CycleNodes ⟨(11 + 1) % 12, by omega⟩) = some (.caseRule evenSuccRule) := by
  have hex : ex9CycleNodes ⟨11, by omega⟩ = 21 := rfl
  have hex0 : ex9CycleNodes ⟨(11 + 1) % 12, by omega⟩ = 5 := rfl
  rw [hex, hex0]
  rfl

/-- `cycProofEvenImpliesDouble` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
`evenDoubleSequent` (Example 4.2). -/
theorem cycProofEvenImpliesDouble_isCycProof :
    cycProofEvenImpliesDouble.IsCycProofOf evenDoubleSequent := by
  refine ⟨rfl, fun π ⟨h0, hpath⟩ ↦ ⟨1, fun i ↦ ex9CycleTrace ⟨i % 12, by omega⟩, ?_⟩⟩
  have h1 : π 1 = ex9CycleNodes ⟨0, by omega⟩ := by
    have hroot : cycProofEvenImpliesDouble.toGraph.root = 0 := rfl
    have hed : cycProofEvenImpliesDouble.toGraph.edge 0 (π 1) := by
      rw [← hroot, ← h0]; exact hpath 0
    rw [ex9_toGraph_edge_iff] at hed
    exact ex9_unique_live_root_child (π 1) hed
      (not_dead_along_infPath ex9Dead ex9DeadRank ex9_dead_step hpath 1)
  refine isInfinitelyProgressingTrace_periodic (by omega) ex9CycleNodes ex9CycleTrace
    ⟨11, by omega⟩ ?_ ?_ ?_
  · intro j; fin_cases j
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, ex9CycleTrace 0, 1, 5,
        (ex9_conj_var3_substPair15 _ _).symm, (ex9_conj_var3_substPair15 _ _).symm⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · refine ⟨ex9CaseNatApp, .caseRule natSuccRule, rfl, rfl,
        ⟨⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inl rfl)), rfl⟩, ?_, ?_, Or.inr ⟨?_, rfl⟩⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, evenAtom (.var 3), 3, 5, ?_, ?_⟩
      · exact Finset.mem_union_right _
          (mem_substPairFinset.mpr ⟨_, Finset.mem_insert_self _ _, ex9_even3_substPair35 _ _⟩)
      · exact Finset.mem_union_right _
          (mem_substPairFinset.mpr ⟨_, Finset.mem_insert_self _ _, ex9_even3_substPair35 _ _⟩)
      · exact (ex9_even3_substPair35 _ _).symm
      · exact (ex9_even3_substPair35 _ _).symm
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inr ⟨?_, rfl⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact (evenSuccRule_instHead9 (.var 4)).symm
      · exact (evenSuccRule_instBody9 (.var 4)).symm
    · refine ⟨_, .right, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · refine ⟨_, .unary, rfl, rfl, ?_, ?_, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · refine ⟨_, .unary, rfl, rfl,
        Finset.mem_union_left _ (Finset.mem_singleton_self _), ?_⟩
      change evenAtom (.var 4) = (evenAtom (.var 1)).subst 1 (.var 4); rfl
    · refine ⟨ex9CaseEvenApp, .caseRule evenSuccRule, rfl, ex9_bud_edgeTag_evenSucc,
        ⟨⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩,
          ?_, ?_, Or.inl ⟨rfl, Or.inl ?_⟩⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · dsimp only [ex9CycleTrace, evenSuccRule]; exact (evenSuccRule_instBody9 (.var 3)).symm
  · refine ⟨ex9CaseEvenApp, .caseRule evenSuccRule, rfl, ex9_bud_edgeTag_evenSucc,
      ⟨mem_evenDoubleDef_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩, rfl, ?_⟩
    exact Or.inl (by
      dsimp only [ex9CycleTrace, evenSuccRule]; exact (evenSuccRule_instBody9 (.var 3)).symm)
  · exact deterministic_cycle_tail (by omega) ex9CycleNodes ex9Dead ex9DeadRank
      ex9_dead_step ex9_cycle_step hpath h1

/-- The tree unraveling of `cycProofEvenImpliesDouble` is an explicit
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of `evenDoubleSequent` (Example 3.6). -/
noncomputable def infProofEvenImpliesDouble :
    InfDerivation (GraphBranch cycProofEvenImpliesDouble) :=
  cycProofEvenImpliesDouble.treeUnraveling

/-- `infProofEvenImpliesDouble` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of
`evenDoubleSequent` (Example 3.6). -/
theorem infProofEvenImpliesDouble_isInfProof :
    infProofEvenImpliesDouble.IsInfProofOf evenDoubleSequent :=
  prop_treeUnraveling_isInfProof cycProofEvenImpliesDouble_isCycProof

end Papers.arxiv_2609_26337
