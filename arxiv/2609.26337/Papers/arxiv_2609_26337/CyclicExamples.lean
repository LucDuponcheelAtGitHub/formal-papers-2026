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
# Cyclic Proofs for Non-Total Definitions and Failure of General Cut-Elimination

Concrete cyclic $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proofs proving non-totality of
the liar definition (`ex:proof-liar`) and the two-symbol choice definition (`ex:proof-choice-def`),
along with the general impossibility of cut-free proofs for empty-sided sequents $\Phi \vdash
\emptyset$ showing that general cut-elimination fails for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$.

## Main declarations

- `Papers.arxiv_2609_26337.liarCycProof`,
  `Papers.arxiv_2609_26337.liarCycProof_isCycProof`,
  `Papers.arxiv_2609_26337.liarCycProof_not_isInCycleNormalForm`,
  `Papers.arxiv_2609_26337.liarDef_not_isTotalInContext`: Explicit $7$-node non-cycle-normal
  cyclic proof of $\{P \leftarrow \lnot P\} \vdash \emptyset$ and non-totality in every context.
- `Papers.arxiv_2609_26337.emptySequent_not_isCutFreeInfProvable`,
  `Papers.arxiv_2609_26337.emptySequent_not_exists_cutFree_cycProof`,
  `Papers.arxiv_2609_26337.liarSequent_provable_and_not_cutFreeProvable`: Proof that no
  empty-sided sequent $\Phi \vdash \emptyset$ admits a cut-free proof and failure of general
  cut-elimination.
- `Papers.arxiv_2609_26337.choiceCycProof`,
  `Papers.arxiv_2609_26337.choiceCycProof_isCycProof`,
  `Papers.arxiv_2609_26337.choiceCycProof_isInCycleNormalForm`,
  `Papers.arxiv_2609_26337.choiceDef_not_isTotalInContext`: Explicit $11$-node cycle-normal
  cyclic proof of $\{P \leftarrow \lnot Q, Q \leftarrow \lnot P\} \vdash \emptyset$ and
  non-totality in every context.

## Source correspondence

- `cyclic-proofs.tex`: lines 39–82 (Examples 4.3 and 4.4).
- `cut-elimination.tex`: lines 13–15 (cut-free unprovability of
  empty-sided sequents $\Phi \vdash \emptyset$).
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Private Symbolic and Cycle Helpers -/

private theorem loopPAtom_simulSubst (σ : ObjSym → FOTerm) :
    loopPAtom.simulSubst σ = loopPAtom :=
  congrArg (FOFormula.atom propPSym) (funext fun i ↦ Fin.elim0 i)
@[simp] private theorem propQAtom_simulSubst (σ : ObjSym → FOTerm) :
    propQAtom.simulSubst σ = propQAtom :=
  congrArg (FOFormula.atom propQSym) (funext fun i ↦ Fin.elim0 i)

private theorem liarRule_instHead : liarRule.instHead [] = loopPAtom :=
  congrArg (FOFormula.atom propPSym) (funext fun i ↦ Fin.elim0 i)
private theorem liarRule_instBody : liarRule.instBody [] = .neg loopPAtom := by
  simp [liarRule, loopPAtom_simulSubst]
private theorem choicePRule_instHead : choicePRule.instHead [] = loopPAtom :=
  congrArg (FOFormula.atom propPSym) (funext fun i ↦ Fin.elim0 i)
private theorem choicePRule_instBody : choicePRule.instBody [] = .neg propQAtom := by
  simp [choicePRule]
private theorem choiceQRule_instHead : choiceQRule.instHead [] = propQAtom :=
  congrArg (FOFormula.atom propQSym) (funext fun i ↦ Fin.elim0 i)
private theorem choiceQRule_instBody : choiceQRule.instBody [] = .neg loopPAtom := by
  simp [choiceQRule, loopPAtom_simulSubst]

@[simp] private theorem caseAuxEqs_prop0 (vs : Fin propPSym.arity → FOTerm) (r : DefRule)
    (hr : r.headPred = propPSym) (ys : List ObjSym) : caseAuxEqs vs r hr ys = ∅ := by
  ext φ; rw [mem_caseAuxEqs]
  refine ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, fun h ↦ False.elim (Finset.notMem_empty _ h)⟩
@[simp] private theorem caseAuxEqs_prop1 (vs : Fin propQSym.arity → FOTerm) (r : DefRule)
    (hr : r.headPred = propQSym) (ys : List ObjSym) : caseAuxEqs vs r hr ys = ∅ := by
  ext φ; rw [mem_caseAuxEqs]
  refine ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, fun h ↦ False.elim (Finset.notMem_empty _ h)⟩

private def edgeFromChildren {Node : Type*} [DecidableEq Node]
    (children : Node → List (PremTag × Node)) (n m : Node) : Option PremTag :=
  match children n with
  | [] => none
  | [(t₁, m₁)] => if m = m₁ then some t₁ else none
  | (t₁, m₁) :: (t₂, m₂) :: _ =>
    if m = m₁ then some t₁ else if m = m₂ then some t₂ else none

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

/-! ### Liar Cyclic Proof, Non-Totality, and Failure of General Cut-Elimination -/

private def liarLabel (n : Fin 7) : FOIDSequent :=
  match n.1 with
  | 0 => ⟨liarDef, ∅, ∅⟩
  | 1 | 6 => ⟨liarDef, ∅, {loopPAtom}⟩
  | 2 => ⟨liarDef, ∅, {.neg loopPAtom}⟩
  | 3 | 4 => ⟨liarDef, {loopPAtom}, ∅⟩
  | _ => ⟨liarDef, {.neg loopPAtom}, ∅⟩

private def liarChildren (n : Fin 7) : List (PremTag × Fin 7) :=
  match n.1 with
  | 0 => [(.left, 1), (.right, 4)] | 1 => [(.unary, 2)] | 2 => [(.unary, 3)] | 3 => []
  | 4 => [(.caseRule liarRule, 5)] | 5 => [(.unary, 6)] | _ => []

private def liarDepth (n : Fin 7) : ℕ :=
  match n.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 1 | 5 => 2 | _ => 3

private def liarRepeat (n : Fin 7) : Fin 7 :=
  match n.1 with | 3 => 4 | 6 => 1 | _ => n

private def liarCaseApp : RuleApp :=
  .caseL liarDef ∅ ∅ propPSym
    (FOIDDef.mem_defPreds.mpr ⟨liarRule, Finset.mem_singleton_self _, rfl⟩)
    Fin.elim0 (fun _ ↦ []) (fun r hr _ ↦ by rcases Finset.mem_singleton.mp hr with rfl; rfl)
    (fun _ _ _ ↦ List.nodup_nil) (fun _ _ _ _ hy ↦ by cases hy)

private def liarRuleApp (n : Fin 7) : Option RuleApp :=
  match n.1 with
  | 0 => some (.cut liarDef ∅ ∅ loopPAtom)
  | 1 => some (.defR liarDef ∅ ∅ liarRule (Finset.mem_singleton_self _) [] rfl)
  | 2 => some (.negR liarDef ∅ ∅ loopPAtom)
  | 3 => none
  | 4 => some liarCaseApp
  | 5 => some (.negL liarDef ∅ ∅ loopPAtom)
  | _ => none

private theorem liar_casePrem_eq (tag : PremTag) :
    liarCaseApp.premSequent tag =
      if tag = .caseRule liarRule then some (liarLabel 5) else none := by
  cases tag with
  | unary | left | right => simp [liarCaseApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [liarCaseApp, RuleApp.premSequent]
    by_cases hr : r = liarRule
    · subst hr
      have hcond : liarRule ∈ liarDef ∧ liarRule.headPred = propPSym :=
        ⟨Finset.mem_singleton_self _, rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_prop0 Fin.elim0 liarRule rfl []
      have hb : liarRule.instBody (List.map FOTerm.var []) = .neg loopPAtom :=
        liarRule_instBody
      simp only [casePremise, haux, Finset.union_empty, hb, liarLabel]
      rfl
    · have hnot : ¬ (r ∈ liarDef ∧ r.headPred = propPSym) := fun ⟨hm, _⟩ ↦
        hr (Finset.mem_singleton.mp hm)
      have hne : PremTag.caseRule r ≠ .caseRule liarRule := fun h ↦ hr (PremTag.caseRule.inj h)
      rw [dite_eq_right hnot, ite_eq_right hne]

private theorem liar_depth_edge :
    ∀ n m : Fin 7, (edgeFromChildren liarChildren n m).isSome = true →
      liarDepth m = liarDepth n + 1 := by
  decide

/-- Explicit $7$-node $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\{P \leftarrow \lnot P\} \vdash \emptyset$ with cross-branch companions. -/
def liarCycProof : CycPreProof (Fin 7) where
  deriv :=
    { edgeTag := edgeFromChildren liarChildren
      root := 0
      label := liarLabel
      ruleApp := liarRuleApp
      valid_step := by
        intro n app happ
        fin_cases n <;> cases happ
        · exact valid_step_two rfl (by decide) (by decide) rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, liarLabel]
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk liarDef ∅ {x}) liarRule_instHead)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk liarDef ∅ {x})) liarRule_instBody
              all_goals rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, liarLabel]
        · exact valid_step_one rfl rfl liar_casePrem_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, liarLabel]
      bud_no_child := by intro n hn m; revert n m hn; decide }
  depth := liarDepth
  depth_root := rfl
  depth_edge := @liar_depth_edge
  unique_parent := unique_parent_of_decide 0 (by decide)
  repeatFun := liarRepeat
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb ⊢
    change liarRuleApp b = none at hb
    change liarRuleApp (liarRepeat b) ≠ none
    revert b hb; decide
  repeat_companion := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    change liarRuleApp b = none at hb
    fin_cases b
    · cases hb
    · cases hb
    · cases hb
    · rfl
    · cases hb
    · cases hb
    · rfl

/-- `liarCycProof` is not in cycle normal form, because bud `3` in the left subtree has companion
`4` in the right subtree. -/
theorem liarCycProof_not_isInCycleNormalForm : ¬ liarCycProof.IsInCycleNormalForm := by
  intro hcnf
  have hanc : Relation.TransGen
      (fun a b : Fin 7 ↦ (edgeFromChildren liarChildren a b).isSome = true) 4 3 := hcnf 3 rfl
  have hreach : ∀ x : Fin 7,
      Relation.TransGen (fun a b : Fin 7 ↦ (edgeFromChildren liarChildren a b).isSome = true) 4 x →
      x = 5 ∨ x = 6 := by
    intro x hx
    induction hx with
    | @single b he => revert b he; decide
    | @tail b c _ hbc ih => rcases ih with rfl | rfl <;> revert c hbc <;> decide
  rcases hreach 3 hanc with h | h <;> cases h

private def liarCycleNodes (j : Fin 4) : Fin 7 :=
  match j.1 with | 0 => 2 | 1 => 3 | 2 => 5 | _ => 6

private def liarCycleTrace (j : Fin 4) : FOFormula :=
  if j.1 % 2 = 0 then .neg loopPAtom else loopPAtom

private theorem liar_toGraph_edge_iff (x y : Fin 7) :
    liarCycProof.toGraph.edge x y ↔
      (edgeFromChildren liarChildren (if x = 3 ∨ x = 6 then liarRepeat x else x) y).isSome =
        true := by
  fin_cases x <;> rfl

private theorem liarCycle_step_decide :
    ∀ (j : Fin 4) (y : Fin 7),
      (edgeFromChildren liarChildren
          (if liarCycleNodes j = 3 ∨ liarCycleNodes j = 6 then
            liarRepeat (liarCycleNodes j) else liarCycleNodes j) y).isSome = true →
        y = liarCycleNodes ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := by
  decide

private theorem liar_root_succ_decide :
    ∀ y : Fin 7, (edgeFromChildren liarChildren 0 y).isSome = true → y = 1 ∨ y = 4 := by decide
private theorem liar_1_succ_decide :
    ∀ y : Fin 7, (edgeFromChildren liarChildren 1 y).isSome = true →
      y = liarCycleNodes ⟨0, by omega⟩ := by decide
private theorem liar_4_succ_decide :
    ∀ y : Fin 7, (edgeFromChildren liarChildren 4 y).isSome = true → y = 5 := by decide
private theorem liar_5_succ_decide :
    ∀ y : Fin 7, (edgeFromChildren liarChildren 5 y).isSome = true → y = 6 := by decide
private theorem liar_6_succ_decide :
    ∀ y : Fin 7, (edgeFromChildren liarChildren (liarRepeat 6) y).isSome = true →
      y = liarCycleNodes ⟨0, by omega⟩ := by decide

/-- `liarCycProof` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\{P \leftarrow \lnot P\} \vdash \emptyset$. -/
theorem liarCycProof_isCycProof : liarCycProof.IsCycProofOf ⟨liarDef, ∅, ∅⟩ := by
  refine ⟨rfl, fun π ⟨h0, hpath⟩ ↦ ?_⟩
  have htr : ∀ j : Fin 4,
      let j' : Fin 4 := ⟨(j.1 + 1) % 4, by omega⟩
      liarCycProof.toGraph.IsEdgeTrace (liarCycleNodes j) (liarCycleNodes j')
        (liarCycleTrace j) (liarCycleTrace j') := by
    intro j; fin_cases j
    · exact ⟨.negR liarDef ∅ ∅ loopPAtom, .unary, rfl, rfl,
        by simp [RuleApp.stepTrace, liarCycleTrace]⟩
    · refine ⟨liarCaseApp, .caseRule liarRule, rfl, rfl,
        ⟨⟨Finset.mem_singleton_self _, rfl⟩, ?_, ?_, Or.inl ⟨?_, Or.inl ?_⟩⟩⟩
      · simp [liarCycleTrace]; rfl
      · dsimp only [liarCycleTrace]
        refine Finset.mem_union_left _ ?_
        simp only [casePremise, liarRule_instBody, List.map_nil]
        exact Finset.mem_insert_self _ _
      · rfl
      · simp [liarCycleTrace, liarRule, loopPAtom_simulSubst]
    · exact ⟨.negL liarDef ∅ ∅ loopPAtom, .unary, rfl, rfl,
        by simp [RuleApp.stepTrace, liarCycleTrace]⟩
    · refine ⟨.defR liarDef ∅ ∅ liarRule (Finset.mem_singleton_self _) [] rfl, .unary, rfl, rfl,
        ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
      · refine Finset.mem_union_right _ ?_
        dsimp only [liarCycleTrace]
        rw [← liarRule_instHead]
        exact Finset.mem_singleton_self _
      · refine Finset.mem_union_right _ ?_
        dsimp only [liarCycleTrace]
        rw [← liarRule_instBody]
        exact Finset.mem_singleton_self _
      · exact liarRule_instHead.symm
      · exact liarRule_instBody.symm
  have hpr : liarCycProof.toGraph.IsEdgeProgress (liarCycleNodes 1) (liarCycleNodes 2)
      (liarCycleTrace 1) (liarCycleTrace 2) :=
    ⟨liarCaseApp, .caseRule liarRule, rfl, rfl, ⟨Finset.mem_singleton_self _, rfl⟩,
      rfl, Or.inl liarRule_instBody.symm⟩
  have hcyc : ∀ (j : Fin 4) (y : Fin 7), liarCycProof.toGraph.edge (liarCycleNodes j) y →
      y = liarCycleNodes ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := fun j y he ↦
    liarCycle_step_decide j y ((liar_toGraph_edge_iff _ _).mp he)
  have hk_ex : ∃ k : ℕ, π k = liarCycleNodes ⟨0, by omega⟩ := by
    have he0 := (liar_toGraph_edge_iff _ _).mp (h0 ▸ hpath 0)
    rcases liar_root_succ_decide (π 1) he0 with h1 | h4
    · exact ⟨2, liar_1_succ_decide (π 2) (by
        have h := (liar_toGraph_edge_iff 1 (π 2)).mp (h1 ▸ hpath 1); exact h)⟩
    · have hp2 := liar_4_succ_decide (π 2) (by
        have h := (liar_toGraph_edge_iff 4 (π 2)).mp (h4 ▸ hpath 1); exact h)
      have hp3 := liar_5_succ_decide (π 3) (by
        have h := (liar_toGraph_edge_iff 5 (π 3)).mp (hp2 ▸ hpath 2); exact h)
      exact ⟨4, liar_6_succ_decide (π 4) (by
        have h := (liar_toGraph_edge_iff 6 (π 4)).mp (hp3 ▸ hpath 3); exact h)⟩
  rcases hk_ex with ⟨k, hk⟩
  exact ⟨k, fun i ↦ liarCycleTrace ⟨i % 4, by omega⟩,
    isInfinitelyProgressingTrace_periodic (by omega) liarCycleNodes liarCycleTrace 1 htr hpr
      (deterministic_cycle_tail (by omega) liarCycleNodes (fun _ ↦ false) (fun _ ↦ 0)
        (fun _ _ hd ↦ by cases hd) hcyc hpath hk)⟩

/-- `{P ← ¬P} ⊢ ∅` is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem liarEmptySequent_isCycProvable : (FOIDSequent.mk liarDef ∅ ∅).IsCycProvable :=
  ⟨Fin 7, inferInstance, inferInstance, liarCycProof, liarCycProof_isCycProof⟩

/-- `{P ← ¬P} ⊢ ∅` is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem liarEmptySequent_isInfProvable : (FOIDSequent.mk liarDef ∅ ∅).IsInfProvable :=
  liarEmptySequent_isCycProvable.isInfProvable

/-- `liarDef` is non-total in every context $\mathcal{O}$. -/
theorem liarDef_not_isTotalInContext {D : Type} (O : TwoValStruct D) :
    ¬ liarDef.IsTotalInContext O :=
  not_isTotalInContext_of_emptySequent_isWfValid (thm_soundness_cyc liarEmptySequent_isCycProvable)
    D O

private theorem cutFree_ruleApp_emptySequent {Φ : FOIDDef} {app : RuleApp}
    (hconc : app.conclusion = ⟨Φ, ∅, ∅⟩) (hcf : app.rule ≠ .cut) :
    app.premSequent .unary = some ⟨Φ, ∅, ∅⟩ := by
  match app with
  | .ax Φ' Γ Δ hax =>
    dsimp only [RuleApp.conclusion] at hconc
    injection hconc with _ hΓ hΔ; subst hΓ hΔ
    rcases hax with ⟨_, h⟩ | h | h <;> simp at h
  | .wk Φ' Γ Δ Γ' Δ' hΓ hΔ =>
    dsimp only [RuleApp.conclusion] at hconc
    injection hconc with hΦ hΓ0 hΔ0; subst hΦ hΓ0 hΔ0
    have h1 : Γ' = ∅ := Finset.subset_empty.mp hΓ
    have h2 : Δ' = ∅ := Finset.subset_empty.mp hΔ
    subst h1 h2; rfl
  | .subst Φ' Γ Δ x t _ =>
    dsimp only [RuleApp.conclusion] at hconc
    injection hconc with hΦ hΓ0 hΔ0; subst hΦ
    have hΓe : Γ = ∅ := Finset.image_eq_empty.mp hΓ0
    have hΔe : Δ = ∅ := Finset.image_eq_empty.mp hΔ0
    subst hΓe hΔe; rfl
  | .cut .. => exact False.elim (hcf rfl)
  | .negL .. | .disjL .. | .conjL .. | .impL .. | .allL .. | .exL .. | .eqL .. | .caseL .. =>
    dsimp only [RuleApp.conclusion] at hconc
    injection hconc with _ hlhs _
    exact False.elim (Finset.insert_ne_empty _ _ hlhs)
  | .negR .. | .disjR .. | .conjR .. | .impR .. | .allR .. | .exR .. | .eqR .. | .defR .. =>
    dsimp only [RuleApp.conclusion] at hconc
    injection hconc with _ _ hrhs
    exact False.elim (Finset.insert_ne_empty _ _ hrhs)

/-- No empty-sided sequent $\Phi \vdash \emptyset$ admits a cut-free proof in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem emptySequent_not_isCutFreeInfProvable (Φ : FOIDDef) :
    ¬ (FOIDSequent.mk Φ ∅ ∅).IsCutFreeInfProvable := by
  rintro ⟨Node, D, ⟨hroot, hpre, htc⟩, hcf⟩
  let EmptyNode := { n : Node // D.label n = ⟨Φ, ∅, ∅⟩ }
  have hstep : ∀ s : EmptyNode, ∃ s' : EmptyNode, D.edge s.1 s'.1 := by
    rintro ⟨n, hn⟩
    cases happ : D.ruleApp n with
    | none => exact False.elim (hpre n (D.rule_eq_none_iff n |>.mpr happ))
    | some app =>
      have hncut : app.rule ≠ .cut := fun hc ↦
        hcf n (by simp [InfDerivation.rule, happ, hc])
      obtain ⟨hconc, hprem, hex⟩ := D.valid_step n app happ
      have hu := cutFree_ruleApp_emptySequent (hconc.trans hn) hncut
      obtain ⟨m, hm⟩ := hex .unary ⟨Φ, ∅, ∅⟩ hu
      have hlm : D.label m = ⟨Φ, ∅, ∅⟩ := by
        have hp := hprem m .unary hm
        rw [hu] at hp; injection hp with hp; exact hp.symm
      exact ⟨⟨m, hlm⟩, by simp [InfDerivation.edge, hm]⟩
  let seq : ℕ → EmptyNode := fun i ↦
    Nat.rec ⟨D.root, hroot⟩ (fun _ s ↦ Classical.choose (hstep s)) i
  have hbr : D.IsInfBranch (fun i ↦ (seq i).1) :=
    ⟨rfl, fun i ↦ Classical.choose_spec (hstep (seq i))⟩
  obtain ⟨k, τ, htr, _⟩ := htc _ hbr
  rcases htr 0 with ⟨app, tag, happ, _, hst⟩
  have hmem := (app.stepTrace_mem hst).1
  obtain ⟨hconc, _, _⟩ := D.valid_step _ app happ
  rw [hconc, (seq (k + 0)).2] at hmem
  exact Finset.notMem_empty (τ 0) (by simp at hmem)

/-- No empty-sided sequent $\Phi \vdash \emptyset$ admits a cut-free cyclic proof in
$\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem emptySequent_not_exists_cutFree_cycProof (Φ : FOIDDef) :
    ¬ ∃ (Node : Type) (_ : Fintype Node) (_ : DecidableEq Node) (P : CycPreProof Node),
      P.IsCycProofOf ⟨Φ, ∅, ∅⟩ ∧ P.toGraph.IsCutFree := by
  rintro ⟨Node, _, _, P, hP, hcf⟩
  exact emptySequent_not_isCutFreeInfProvable Φ ⟨Node, P.toGraph, P.isInfProofOf_toGraph hP, hcf⟩

/-- General cut-elimination fails for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$: the liar sequent
$\{P \leftarrow \lnot P\} \vdash \emptyset$ is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$
but not cut-free provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem liarSequent_provable_and_not_cutFreeProvable :
    (FOIDSequent.mk liarDef ∅ ∅).IsInfProvable ∧
      ¬ (FOIDSequent.mk liarDef ∅ ∅).IsCutFreeInfProvable :=
  ⟨liarEmptySequent_isInfProvable, emptySequent_not_isCutFreeInfProvable liarDef⟩

/-! ### Cycle-Normal Cyclic Proof for the Two-Symbol Choice Definition -/

private def choiceLabel (n : Fin 11) : FOIDSequent :=
  match n.1 with
  | 0 => ⟨choiceDef, ∅, ∅⟩
  | 1 | 5 => ⟨choiceDef, ∅, {loopPAtom}⟩
  | 2 => ⟨choiceDef, ∅, {.neg propQAtom}⟩
  | 3 => ⟨choiceDef, {propQAtom}, ∅⟩
  | 4 => ⟨choiceDef, {.neg loopPAtom}, ∅⟩
  | 6 | 10 => ⟨choiceDef, {loopPAtom}, ∅⟩
  | 7 => ⟨choiceDef, {.neg propQAtom}, ∅⟩
  | 8 => ⟨choiceDef, ∅, {propQAtom}⟩
  | _ => ⟨choiceDef, ∅, {.neg loopPAtom}⟩

private def choiceChildren (n : Fin 11) : List (PremTag × Fin 11) :=
  match n.1 with
  | 0 => [(.left, 1), (.right, 6)] | 1 => [(.unary, 2)] | 2 => [(.unary, 3)]
  | 3 => [(.caseRule choiceQRule, 4)] | 4 => [(.unary, 5)] | 5 => []
  | 6 => [(.caseRule choicePRule, 7)] | 7 => [(.unary, 8)]
  | 8 => [(.unary, 9)] | 9 => [(.unary, 10)] | _ => []

private def choiceDepth (n : Fin 11) : ℕ :=
  match n.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5
  | 6 => 1 | 7 => 2 | 8 => 3 | 9 => 4 | _ => 5

private def choiceRepeat (n : Fin 11) : Fin 11 :=
  match n.1 with | 5 => 1 | 10 => 6 | _ => n

private theorem mem_choiceDef_iff {r : DefRule} :
    r ∈ choiceDef ↔ r = choicePRule ∨ r = choiceQRule := by simp [choiceDef]

private def choiceCaseQApp : RuleApp :=
  .caseL choiceDef ∅ ∅ propQSym
    (FOIDDef.mem_defPreds.mpr ⟨choiceQRule, mem_choiceDef_iff.mpr (Or.inr rfl), rfl⟩)
    Fin.elim0 (fun _ ↦ [])
    (fun r hr _ ↦ by rcases mem_choiceDef_iff.mp hr with rfl | rfl <;> rfl)
    (fun _ _ _ ↦ List.nodup_nil) (fun _ _ _ _ hy ↦ by cases hy)

private def choiceCasePApp : RuleApp :=
  .caseL choiceDef ∅ ∅ propPSym
    (FOIDDef.mem_defPreds.mpr ⟨choicePRule, mem_choiceDef_iff.mpr (Or.inl rfl), rfl⟩)
    Fin.elim0 (fun _ ↦ [])
    (fun r hr _ ↦ by rcases mem_choiceDef_iff.mp hr with rfl | rfl <;> rfl)
    (fun _ _ _ ↦ List.nodup_nil) (fun _ _ _ _ hy ↦ by cases hy)

private def choiceRuleApp (n : Fin 11) : Option RuleApp :=
  match n.1 with
  | 0 => some (.cut choiceDef ∅ ∅ loopPAtom)
  | 1 => some (.defR choiceDef ∅ ∅ choicePRule (mem_choiceDef_iff.mpr (Or.inl rfl)) [] rfl)
  | 2 => some (.negR choiceDef ∅ ∅ propQAtom) | 3 => some choiceCaseQApp
  | 4 => some (.negL choiceDef ∅ ∅ loopPAtom) | 5 => none
  | 6 => some choiceCasePApp | 7 => some (.negL choiceDef ∅ ∅ propQAtom)
  | 8 => some (.defR choiceDef ∅ ∅ choiceQRule (mem_choiceDef_iff.mpr (Or.inr rfl)) [] rfl)
  | 9 => some (.negR choiceDef ∅ ∅ loopPAtom) | _ => none

private theorem choice_casePrem3_eq (tag : PremTag) :
    choiceCaseQApp.premSequent tag =
      if tag = .caseRule choiceQRule then some (choiceLabel 4) else none := by
  cases tag with
  | unary | left | right => simp [choiceCaseQApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [choiceCaseQApp, RuleApp.premSequent]
    by_cases hr : r = choiceQRule
    · subst hr
      have hcond : choiceQRule ∈ choiceDef ∧ choiceQRule.headPred = propQSym :=
        ⟨mem_choiceDef_iff.mpr (Or.inr rfl), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_prop1 Fin.elim0 choiceQRule rfl []
      have hb : choiceQRule.instBody (List.map FOTerm.var []) = .neg loopPAtom :=
        choiceQRule_instBody
      simp only [casePremise, haux, Finset.union_empty, hb, choiceLabel]
      rfl
    · have hnot : ¬ (r ∈ choiceDef ∧ r.headPred = propQSym) := by
        rintro ⟨hm, hp⟩; rcases mem_choiceDef_iff.mp hm with rfl | rfl
        · cases hp
        · exact hr rfl
      have hne : PremTag.caseRule r ≠ .caseRule choiceQRule := fun h ↦ hr (PremTag.caseRule.inj h)
      rw [dite_eq_right hnot, ite_eq_right hne]

private theorem choice_casePrem6_eq (tag : PremTag) :
    choiceCasePApp.premSequent tag =
      if tag = .caseRule choicePRule then some (choiceLabel 7) else none := by
  cases tag with
  | unary | left | right => simp [choiceCasePApp, RuleApp.premSequent]
  | caseRule r =>
    dsimp only [choiceCasePApp, RuleApp.premSequent]
    by_cases hr : r = choicePRule
    · subst hr
      have hcond : choicePRule ∈ choiceDef ∧ choicePRule.headPred = propPSym :=
        ⟨mem_choiceDef_iff.mpr (Or.inl rfl), rfl⟩
      rw [dite_eq_left hcond, ite_eq_left rfl]
      refine congrArg some (FOIDSequent.ext rfl ?_ rfl)
      have haux := caseAuxEqs_prop0 Fin.elim0 choicePRule rfl []
      have hb : choicePRule.instBody (List.map FOTerm.var []) = .neg propQAtom :=
        choicePRule_instBody
      simp only [casePremise, haux, Finset.union_empty, hb, choiceLabel]
      rfl
    · have hnot : ¬ (r ∈ choiceDef ∧ r.headPred = propPSym) := by
        rintro ⟨hm, hp⟩; rcases mem_choiceDef_iff.mp hm with rfl | rfl
        · exact hr rfl
        · cases hp
      have hne : PremTag.caseRule r ≠ .caseRule choicePRule := fun h ↦ hr (PremTag.caseRule.inj h)
      rw [dite_eq_right hnot, ite_eq_right hne]

private theorem choice_depth_edge :
    ∀ n m : Fin 11, (edgeFromChildren choiceChildren n m).isSome = true →
      choiceDepth m = choiceDepth n + 1 := by
  decide

/-- Explicit $11$-node $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\{P \leftarrow \lnot Q, Q \leftarrow \lnot P\} \vdash \emptyset$ in cycle normal form. -/
def choiceCycProof : CycPreProof (Fin 11) where
  deriv :=
    { edgeTag := edgeFromChildren choiceChildren
      root := 0
      label := choiceLabel
      ruleApp := choiceRuleApp
      valid_step := by
        intro n app happ
        fin_cases n <;> cases happ
        · exact valid_step_two rfl (by decide) (by decide) rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, choiceLabel]
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk choiceDef ∅ {x}) choicePRule_instHead)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk choiceDef ∅ {x})) choicePRule_instBody
              all_goals rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, choiceLabel]
        · exact valid_step_one rfl rfl choice_casePrem3_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, choiceLabel]
        · exact valid_step_one rfl rfl choice_casePrem6_eq
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, choiceLabel]
        · exact valid_step_one rfl
            (congrArg (fun x ↦ FOIDSequent.mk choiceDef ∅ {x}) choiceQRule_instHead)
            fun t ↦ by
              cases t
              · exact congrArg (fun x ↦ some (FOIDSequent.mk choiceDef ∅ {x})) choiceQRule_instBody
              all_goals rfl
        · exact valid_step_one rfl rfl fun t ↦ by
            cases t <;> simp [RuleApp.premSequent, choiceLabel]
      bud_no_child := by intro n hn m; revert n m hn; decide }
  depth := choiceDepth
  depth_root := rfl
  depth_edge := @choice_depth_edge
  unique_parent := unique_parent_of_decide 0 (by decide)
  repeatFun := choiceRepeat
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb ⊢
    change choiceRuleApp b = none at hb
    change choiceRuleApp (choiceRepeat b) ≠ none
    revert b hb; decide
  repeat_companion := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    change choiceRuleApp b = none at hb
    fin_cases b
    · cases hb
    · cases hb
    · cases hb
    · cases hb
    · cases hb
    · rfl
    · cases hb
    · cases hb
    · cases hb
    · cases hb
    · rfl

private theorem choiceDeriv_edge_of_decide {a b : Fin 11}
    (h : (edgeFromChildren choiceChildren a b).isSome = true) :
    choiceCycProof.deriv.edge a b := h

/-- `choiceCycProof` is in cycle normal form: each bud's companion is its proper ancestor. -/
theorem choiceCycProof_isInCycleNormalForm : choiceCycProof.IsInCycleNormalForm := by
  intro b hb
  rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
  change choiceRuleApp b = none at hb
  have h12 : choiceCycProof.deriv.edge 1 2 := choiceDeriv_edge_of_decide (by decide)
  have h23 : choiceCycProof.deriv.edge 2 3 := choiceDeriv_edge_of_decide (by decide)
  have h34 : choiceCycProof.deriv.edge 3 4 := choiceDeriv_edge_of_decide (by decide)
  have h45 : choiceCycProof.deriv.edge 4 5 := choiceDeriv_edge_of_decide (by decide)
  have h67 : choiceCycProof.deriv.edge 6 7 := choiceDeriv_edge_of_decide (by decide)
  have h78 : choiceCycProof.deriv.edge 7 8 := choiceDeriv_edge_of_decide (by decide)
  have h89 : choiceCycProof.deriv.edge 8 9 := choiceDeriv_edge_of_decide (by decide)
  have h910 : choiceCycProof.deriv.edge 9 10 := choiceDeriv_edge_of_decide (by decide)
  fin_cases b
  · cases hb
  · cases hb
  · cases hb
  · cases hb
  · cases hb
  · exact .tail (.tail (.tail (.single h12) h23) h34) h45
  · cases hb
  · cases hb
  · cases hb
  · cases hb
  · exact .tail (.tail (.tail (.single h67) h78) h89) h910

private def choiceLeftCycle (j : Fin 4) : Fin 11 :=
  match j.1 with | 0 => 2 | 1 => 3 | 2 => 4 | _ => 5

private def choiceRightCycle (j : Fin 4) : Fin 11 :=
  match j.1 with | 0 => 7 | 1 => 8 | 2 => 9 | _ => 10

private def choiceCycleTrace (j : Fin 4) : FOFormula :=
  match j.1 with | 0 => .neg propQAtom | 1 => propQAtom | 2 => .neg loopPAtom | _ => loopPAtom

private theorem choice_toGraph_edge_iff (x y : Fin 11) :
    choiceCycProof.toGraph.edge x y ↔
      (edgeFromChildren choiceChildren (if x = 5 ∨ x = 10 then choiceRepeat x else x) y).isSome =
        true := by
  fin_cases x <;> rfl

private theorem choiceLeft_step_decide :
    ∀ (j : Fin 4) (y : Fin 11),
      (edgeFromChildren choiceChildren
          (if choiceLeftCycle j = 5 ∨ choiceLeftCycle j = 10 then
            choiceRepeat (choiceLeftCycle j) else choiceLeftCycle j) y).isSome = true →
        y = choiceLeftCycle ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := by
  decide

private theorem choiceRight_step_decide :
    ∀ (j : Fin 4) (y : Fin 11),
      (edgeFromChildren choiceChildren
          (if choiceRightCycle j = 5 ∨ choiceRightCycle j = 10 then
            choiceRepeat (choiceRightCycle j) else choiceRightCycle j) y).isSome = true →
        y = choiceRightCycle ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := by
  decide

private theorem choice_root_succ_decide :
    ∀ y : Fin 11, (edgeFromChildren choiceChildren 0 y).isSome = true → y = 1 ∨ y = 6 := by decide
private theorem choice_1_succ_decide :
    ∀ y : Fin 11, (edgeFromChildren choiceChildren 1 y).isSome = true →
      y = choiceLeftCycle ⟨0, by omega⟩ := by decide
private theorem choice_6_succ_decide :
    ∀ y : Fin 11, (edgeFromChildren choiceChildren 6 y).isSome = true →
      y = choiceRightCycle ⟨0, by omega⟩ := by decide

/-- `choiceCycProof` is a valid $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof of
$\{P \leftarrow \lnot Q, Q \leftarrow \lnot P\} \vdash \emptyset$. -/
theorem choiceCycProof_isCycProof : choiceCycProof.IsCycProofOf ⟨choiceDef, ∅, ∅⟩ := by
  refine ⟨rfl, fun π ⟨h0, hpath⟩ ↦ ?_⟩
  have he0 := (choice_toGraph_edge_iff _ _).mp (h0 ▸ hpath 0)
  rcases choice_root_succ_decide (π 1) he0 with h1 | h6
  · have htrL : ∀ j : Fin 4,
        let j' : Fin 4 := ⟨(j.1 + 1) % 4, by omega⟩
        choiceCycProof.toGraph.IsEdgeTrace (choiceLeftCycle j) (choiceLeftCycle j')
          (choiceCycleTrace j) (choiceCycleTrace j') := by
      intro j; fin_cases j
      · exact ⟨.negR choiceDef ∅ ∅ propQAtom, .unary, rfl, rfl,
          by simp [RuleApp.stepTrace, choiceCycleTrace]⟩
      · refine ⟨choiceCaseQApp, .caseRule choiceQRule, rfl, rfl,
          ⟨⟨mem_choiceDef_iff.mpr (Or.inr rfl), rfl⟩, ?_, ?_, Or.inl ⟨?_, Or.inl ?_⟩⟩⟩
        · simp [choiceCycleTrace]; rfl
        · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choiceQRule_instBody.symm
        · rfl
        · change choiceCycleTrace 2 = choiceQRule.instBody []
          exact choiceQRule_instBody.symm
      · exact ⟨.negL choiceDef ∅ ∅ loopPAtom, .unary, rfl, rfl,
          by simp [RuleApp.stepTrace, choiceCycleTrace]⟩
      · refine ⟨.defR choiceDef ∅ ∅ choicePRule (mem_choiceDef_iff.mpr (Or.inl rfl)) [] rfl,
          .unary, rfl, rfl, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
        · refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choicePRule_instHead.symm
        · refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choicePRule_instBody.symm
        · exact choicePRule_instHead.symm
        · exact choicePRule_instBody.symm
    have hprL : choiceCycProof.toGraph.IsEdgeProgress (choiceLeftCycle 1) (choiceLeftCycle 2)
        (choiceCycleTrace 1) (choiceCycleTrace 2) :=
      ⟨choiceCaseQApp, .caseRule choiceQRule, rfl, rfl,
        ⟨mem_choiceDef_iff.mpr (Or.inr rfl), rfl⟩,
        rfl, Or.inl choiceQRule_instBody.symm⟩
    have hcycL : ∀ (j : Fin 4) (y : Fin 11), choiceCycProof.toGraph.edge (choiceLeftCycle j) y →
        y = choiceLeftCycle ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := fun j y he ↦
      choiceLeft_step_decide j y ((choice_toGraph_edge_iff _ _).mp he)
    have hp2 := choice_1_succ_decide (π 2) (by
      have h := (choice_toGraph_edge_iff 1 (π 2)).mp (h1 ▸ hpath 1); exact h)
    exact ⟨2, fun i ↦ choiceCycleTrace ⟨i % 4, by omega⟩,
      isInfinitelyProgressingTrace_periodic (by omega) choiceLeftCycle choiceCycleTrace 1 htrL hprL
        (deterministic_cycle_tail (by omega) choiceLeftCycle (fun _ ↦ false) (fun _ ↦ 0)
          (fun _ _ hd ↦ by cases hd) hcycL hpath hp2)⟩
  · have htrR : ∀ j : Fin 4,
        let j' : Fin 4 := ⟨(j.1 + 1) % 4, by omega⟩
        choiceCycProof.toGraph.IsEdgeTrace (choiceRightCycle j) (choiceRightCycle j')
          (choiceCycleTrace j) (choiceCycleTrace j') := by
      intro j; fin_cases j
      · exact ⟨.negL choiceDef ∅ ∅ propQAtom, .unary, rfl, rfl,
          by simp [RuleApp.stepTrace, choiceCycleTrace]⟩
      · refine ⟨.defR choiceDef ∅ ∅ choiceQRule (mem_choiceDef_iff.mpr (Or.inr rfl)) [] rfl,
          .unary, rfl, rfl, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
        · refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choiceQRule_instHead.symm
        · refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choiceQRule_instBody.symm
        · exact choiceQRule_instHead.symm
        · exact choiceQRule_instBody.symm
      · exact ⟨.negR choiceDef ∅ ∅ loopPAtom, .unary, rfl, rfl,
          by simp [RuleApp.stepTrace, choiceCycleTrace]⟩
      · refine ⟨choiceCasePApp, .caseRule choicePRule, rfl, rfl,
          ⟨⟨mem_choiceDef_iff.mpr (Or.inl rfl), rfl⟩, ?_, ?_, Or.inl ⟨?_, Or.inl ?_⟩⟩⟩
        · simp [choiceCycleTrace]; rfl
        · refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl ?_))
          exact choicePRule_instBody.symm
        · rfl
        · change choiceCycleTrace 0 = choicePRule.instBody []
          exact choicePRule_instBody.symm
    have hprR : choiceCycProof.toGraph.IsEdgeProgress (choiceRightCycle 3) (choiceRightCycle 0)
        (choiceCycleTrace 3) (choiceCycleTrace 0) :=
      ⟨choiceCasePApp, .caseRule choicePRule, rfl, rfl,
        ⟨mem_choiceDef_iff.mpr (Or.inl rfl), rfl⟩,
        rfl, Or.inl choicePRule_instBody.symm⟩
    have hcycR : ∀ (j : Fin 4) (y : Fin 11), choiceCycProof.toGraph.edge (choiceRightCycle j) y →
        y = choiceRightCycle ⟨(j.1 + 1) % 4, by omega⟩ ∨ false = true := fun j y he ↦
      choiceRight_step_decide j y ((choice_toGraph_edge_iff _ _).mp he)
    have hp2 := choice_6_succ_decide (π 2) (by
      have h := (choice_toGraph_edge_iff 6 (π 2)).mp (h6 ▸ hpath 1); exact h)
    exact ⟨2, fun i ↦ choiceCycleTrace ⟨i % 4, by omega⟩,
      isInfinitelyProgressingTrace_periodic (by omega) choiceRightCycle choiceCycleTrace 3 htrR hprR
        (deterministic_cycle_tail (by omega) choiceRightCycle (fun _ ↦ false) (fun _ ↦ 0)
          (fun _ _ hd ↦ by cases hd) hcycR hpath hp2)⟩

/-- `{P ← ¬Q, Q ← ¬P} ⊢ ∅` is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$. -/
theorem choiceEmptySequent_isCycProvable : (FOIDSequent.mk choiceDef ∅ ∅).IsCycProvable :=
  ⟨Fin 11, inferInstance, inferInstance, choiceCycProof, choiceCycProof_isCycProof⟩

/-- `{P ← ¬Q, Q ← ¬P} ⊢ ∅` is provable in $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$. -/
theorem choiceEmptySequent_isInfProvable : (FOIDSequent.mk choiceDef ∅ ∅).IsInfProvable :=
  choiceEmptySequent_isCycProvable.isInfProvable

/-- `choiceDef` is non-total in every context $\mathcal{O}$. -/
theorem choiceDef_not_isTotalInContext {D : Type} (O : TwoValStruct D) :
    ¬ choiceDef.IsTotalInContext O :=
  not_isTotalInContext_of_emptySequent_isWfValid
    (thm_soundness_cyc choiceEmptySequent_isCycProvable) D O

end Papers.arxiv_2609_26337
