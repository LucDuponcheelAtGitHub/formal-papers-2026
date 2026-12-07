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

public import «Papers».arxiv_2609_26337.ProofTheory.Defs
import «Papers».arxiv_2609_26337.Justifications

/-!
# Erratum Counterexample for Literal Definition 26 Search-Tree Schedules

This module formalizes the counterexample to the literal proof-search schedule and search-tree
definition of `arXiv:2609.26337v1` (`app-completeness.tex` lines 19 and 129–138), in which
definitional schedule elements are indexed solely by syntactic rule-head/body pairs
$\langle P(\bar{t}[\bar{s}/\bar{x}]), \varphi[\bar{s}/\bar{x}] \rangle$ for rules
$\forall \bar{x} : P(\bar{t}) \leftarrow \varphi \in \Phi$ and `(case)` is triggered only when a
syntactic rule-head instance $P(\bar{t}[\bar{s}/\bar{x}])$ lies in $\Gamma$. All non-definitional
rules—including equality left-substitution `(=L)`—behave exactly as in the full search tree
(`SearchTree.lean`), yet `literal_def26_schedule_counterexample` constructs a well-foundedly valid
sequent whose literal search tree fails `HasTraceCondition` under every schedule.

## Main declarations

- `Papers.arxiv_2609_26337.LiteralDef26ScheduleElem`: Literal Definition 26 schedule elements
  with syntactic rule-head/body pairs for `(case)`/`(def R)`.
- `Papers.arxiv_2609_26337.litSearchPathCtx`,
  `Papers.arxiv_2609_26337.LiteralDef26Node`,
  `Papers.arxiv_2609_26337.literalDef26SearchTree`: Search tree constructed from literal
  Definition 26 (`app-completeness.tex` lines 19 and 129–138).
- `Papers.arxiv_2609_26337.literal_def26_schedule_counterexample`: Valid sequent whose literal
  search tree fails `HasTraceCondition` for every schedule.

## Source correspondence

- `app-completeness.tex`: Schedule definition (Definition D.1, lines 13–22, esp. line 19) and
  Search Tree (Definition D.2, lines 26–152, esp. lines 116–138).

## Formalization notes

See `README.md#formalization-notes` for full technical documentation of this adjustment and its
repair in `SearchTree.lean` via `ScheduleElem.caseStep`.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Erratum Counterexample for Literal Definition 26 Schedule -/

private theorem fresh_sup_add_not_mem (B : Finset ObjSym) {k : ℕ} (hk : 1 ≤ k) :
    B.sup id + k ∉ B := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Finset.le_sup (f := id) hmem))

private theorem lit_ite_pos {α : Sort*} {P : Prop} {inst : Decidable P} (h : P) (a b : α) :
    @ite α P inst a b = a := by
  cases inst with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)

private theorem lit_ite_neg {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P) (a b : α) :
    @ite α P inst a b = b := by
  cases inst with | isTrue hp => exact False.elim (h hp) | isFalse _ => rfl

private theorem lit_dite_pos {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (a : P → α) (b : ¬ P → α) : @dite α P inst a b = a h := by
  cases inst with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)

private theorem lit_dite_neg {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P)
    (a : P → α) (b : ¬ P → α) : @dite α P inst a b = b h := by
  cases inst with | isTrue hp => exact False.elim (h hp) | isFalse _ => rfl

/-- Literal Definition 26 schedule elements (`app-completeness.tex` lines 19 and 129–138), where
the definitional schedule constructor is indexed solely by syntactic rule-head/body instances
$\langle P(\bar{t}[\bar{s}/\bar{x}]), \varphi[\bar{s}/\bar{x}] \rangle$ for rules
$\forall \bar{x} : P(\bar{t}) \leftarrow \varphi \in \Phi$, so `(case)` only fires when a
syntactic rule-head instance belongs to $\Gamma$. -/
inductive LiteralDef26ScheduleElem (Φ : FOIDDef) : Type
  | negStep (φ : FOFormula)
  | conjStep (φ ψ : FOFormula)
  | disjStep (φ ψ : FOFormula)
  | impStep (φ ψ : FOFormula)
  | cutStep (φ : FOFormula)
  | allStep (x : ObjSym) (φ : FOFormula) (t : FOTerm)
  | exStep (x : ObjSym) (φ : FOFormula) (t : FOTerm)
  | eqLStep (t s : FOTerm) (x y : ObjSym) (hne : x ≠ y) (Γ Δ : Finset FOFormula)
  | defInstStep (r : DefRule) (hr : r ∈ Φ) (ss : List FOTerm) (hlen : ss.length = r.vars.length)

private def litEqLFreshForbidden (Φ : FOIDDef) (Γ' Δ' Γ₀ Δ₀ : Finset FOFormula)
    (t s : FOTerm) (x y : ObjSym) : Finset ObjSym :=
  Φ.freeObjs ∪ freeObjsFinset Γ' ∪ freeObjsFinset Δ' ∪
    freeObjsFinset Γ₀ ∪ freeObjsFinset Δ₀ ∪ t.freeObjs ∪ s.freeObjs ∪ {x, y}

private theorem not_mem_of_not_mem_litEqLFresh {Φ : FOIDDef}
    {Γ' Δ' Γ₀ Δ₀ : Finset FOFormula} {t s : FOTerm} {x y z : ObjSym}
    (hz : z ∉ litEqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y) :
    z ∉ Φ.freeObjs ∧ z ∉ freeObjsFinset Γ' ∧ z ∉ freeObjsFinset Δ' ∧
      z ∉ freeObjsFinset Γ₀ ∧ z ∉ freeObjsFinset Δ₀ := by
  refine ⟨fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_⟩ <;>
    (unfold litEqLFreshForbidden; simp only [Finset.mem_union]; tauto)

private def litBuildEqLRuleApp (Φ : FOIDDef) (Γ' Δ' Γ₀ Δ₀ : Finset FOFormula)
    (t s : FOTerm) (x y : ObjSym) : RuleApp :=
  let forb := litEqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y
  let x' := forb.sup id + 1
  let y' := forb.sup id + 2
  let Γ₀' := substPairFinset Γ₀ x (.var x') y (.var y')
  let Δ₀' := substPairFinset Δ₀ x (.var x') y (.var y')
  let Γ'' := Γ₀'.filter fun ψ ↦ ψ.substPair x' t y' s ∈ Γ'
  let Δ'' := Δ₀'.filter fun ψ ↦ ψ.substPair x' t y' s ∈ Δ'
  have hx' := not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb le_rfl)
  have hy' := not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb (Nat.le_succ 1))
  .eqL Φ (Γ' ∪ Γ'') (Δ' ∪ Δ'') x' y' t s hx'.1 hy'.1

private theorem substPair_of_not_mem_freeObjs {φ : FOFormula} {x y : ObjSym}
    (hx : x ∉ φ.freeObjs) (hy : y ∉ φ.freeObjs) (t s : FOTerm) :
    φ.substPair x t y s = φ := by
  rw [FOFormula.substPair_def]
  refine (FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans φ.simulSubst_var
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
  simp [substPairMap, hzx, hzy]

private theorem litBuildEqLRuleApp_conclusion {Φ : FOIDDef} {Γ' Δ' : Finset FOFormula}
    (Γ₀ Δ₀ : Finset FOFormula) {t s : FOTerm} (x y : ObjSym) (heq : .eq t s ∈ Γ') :
    (litBuildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).conclusion = ⟨Φ, Γ', Δ'⟩ := by
  dsimp only [litBuildEqLRuleApp, RuleApp.conclusion]
  set forb := litEqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y
  obtain ⟨_, hx'Γ, hx'Δ, _, _⟩ :=
    not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb le_rfl)
  obtain ⟨_, hy'Γ, hy'Δ, _, _⟩ :=
    not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb (Nat.le_succ 1))
  ext : 1
  · rfl
  · dsimp only; ext χ
    simp only [Finset.mem_insert, mem_substPairFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨ψ, hψΓ' | ⟨_, hψ_in⟩, rfl⟩)
      · exact heq
      · rwa [substPair_of_not_mem_freeObjs
          (fun hm ↦ hx'Γ (mem_freeObjsFinset.mpr ⟨ψ, hψΓ', hm⟩))
          (fun hm ↦ hy'Γ (mem_freeObjsFinset.mpr ⟨ψ, hψΓ', hm⟩))]
      · exact hψ_in
    · intro hχ
      exact Or.inr ⟨χ, Or.inl hχ, substPair_of_not_mem_freeObjs
        (fun hm ↦ hx'Γ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))
        (fun hm ↦ hy'Γ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)) t s⟩
  · dsimp only; ext χ
    simp only [mem_substPairFinset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ψ, hψΔ' | ⟨_, hψ_in⟩, rfl⟩
      · rwa [substPair_of_not_mem_freeObjs
          (fun hm ↦ hx'Δ (mem_freeObjsFinset.mpr ⟨ψ, hψΔ', hm⟩))
          (fun hm ↦ hy'Δ (mem_freeObjsFinset.mpr ⟨ψ, hψΔ', hm⟩))]
      · exact hψ_in
    · intro hχ
      exact ⟨χ, Or.inl hχ, substPair_of_not_mem_freeObjs
        (fun hm ↦ hx'Δ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))
        (fun hm ↦ hy'Δ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)) t s⟩

private def litCaseLYs (Φ : FOIDDef) (Γ Δ : Finset FOFormula) {P : PredSym}
    (us : Fin P.arity → FOTerm) (r : DefRule) : List ObjSym :=
  let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.atom P us).freeObjs
  let base : ℕ := forb.sup id + 1
  List.ofFn fun j : Fin r.vars.length ↦ base + j.1

private def litBuildCaseLRuleApp (Φ : FOIDDef) (Γ Δ : Finset FOFormula)
    (P : PredSym) (hP : P ∈ Φ.defPreds) (us : Fin P.arity → FOTerm) : RuleApp :=
  let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.atom P us).freeObjs
  .caseL Φ Γ Δ P hP us (litCaseLYs Φ Γ Δ us)
    (fun _ _ _ ↦ by simp [litCaseLYs])
    (fun r _ _ ↦ List.nodup_ofFn.mpr fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij))
    (fun r _ _ y hy ↦ by
      rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
      exact fun hm ↦ Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ j.1))
        (Finset.le_sup (f := id) hm)))

private def litSearchStepMatch {Φ : FOIDDef} (ξ : LiteralDef26ScheduleElem Φ)
    (Γ Δ : Finset FOFormula) : RuleApp :=
  match ξ with
  | .negStep φ =>
    if .neg φ ∈ Γ then .negL Φ Γ Δ φ
    else if .neg φ ∈ Δ then .negR Φ Γ Δ φ
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .conjStep φ ψ =>
    if .conj φ ψ ∈ Γ then .conjL Φ Γ Δ φ ψ
    else if .conj φ ψ ∈ Δ then .conjR Φ Γ Δ φ ψ
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .disjStep φ ψ =>
    if .disj φ ψ ∈ Γ then .disjL Φ Γ Δ φ ψ
    else if .disj φ ψ ∈ Δ then .disjR Φ Γ Δ φ ψ
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .impStep φ ψ =>
    if .imp φ ψ ∈ Γ then .impL Φ Γ Δ φ ψ
    else if .imp φ ψ ∈ Δ then .impR Φ Γ Δ φ ψ
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .cutStep φ => .cut Φ Γ Δ φ
  | .allStep x φ t =>
    if .all x φ ∈ Γ then .allL Φ Γ Δ x φ t
    else if .all x φ ∈ Δ then
      let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.all x φ).freeObjs
      .allR Φ Γ Δ x (forb.sup id + 1) φ (fresh_sup_add_not_mem forb le_rfl)
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .exStep x φ t =>
    if .ex x φ ∈ Γ then
      let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.ex x φ).freeObjs
      .exL Φ Γ Δ x (forb.sup id + 1) φ (fresh_sup_add_not_mem forb le_rfl)
    else if .ex x φ ∈ Δ then .exR Φ Γ Δ x φ t
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .eqLStep t s x y _ Γ₀ Δ₀ =>
    if .eq t s ∈ Γ then litBuildEqLRuleApp Φ Γ Δ Γ₀ Δ₀ t s x y
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)
  | .defInstStep r hr ss hlen =>
    if r.instHead ss ∈ Γ then
      let hP : r.headPred ∈ Φ.defPreds := FOIDDef.mem_defPreds.mpr ⟨r, hr, rfl⟩
      litBuildCaseLRuleApp Φ Γ Δ r.headPred hP
        (fun i ↦ (r.headArgs i).simulSubst (substMapOfLists r.vars ss))
    else if r.instHead ss ∈ Δ then .defR Φ Γ Δ r hr ss hlen
    else .wk Φ Γ Δ Γ Δ (Finset.Subset.refl _) (Finset.Subset.refl _)

private noncomputable def litSearchStepRuleApp {Φ : FOIDDef} (ξ : LiteralDef26ScheduleElem Φ)
    (Γ Δ : Finset FOFormula) : RuleApp :=
  if hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ then .ax Φ Γ Δ hax
  else
    @dite RuleApp (∃ t : FOTerm, .eq t t ∈ Δ) (Classical.propDecidable _)
      (fun heqR ↦ .eqR Φ Γ Δ (Classical.choose heqR))
      (fun _ ↦ litSearchStepMatch ξ Γ Δ)

/-- Path context computation along a reverse premise-tag path for `literalDef26SearchTree`. -/
noncomputable def litSearchPathCtx (S : FOIDSequent)
    (sched : ℕ → LiteralDef26ScheduleElem S.defn) :
    List PremTag → Option (Finset FOFormula × Finset FOFormula)
  | [] => some (S.lhs, S.rhs)
  | tag :: p =>
    match litSearchPathCtx S sched p with
    | none => none
    | some (Γ, Δ) =>
      match (litSearchStepRuleApp (sched p.length) Γ Δ).premSequent tag with
      | none => none
      | some S' => some (S'.lhs, S'.rhs)

/-- Node type for the literal Definition 26 search tree. -/
abbrev LiteralDef26Node (S : FOIDSequent) (sched : ℕ → LiteralDef26ScheduleElem S.defn) : Type :=
  { p : List PremTag // (litSearchPathCtx S sched p).isSome }

private noncomputable def litNodeCtx {S : FOIDSequent}
    {sched : ℕ → LiteralDef26ScheduleElem S.defn} (n : LiteralDef26Node S sched) :
    Finset FOFormula × Finset FOFormula :=
  (litSearchPathCtx S sched n.1).get n.2

private theorem litSearchPathCtx_eq_some {S : FOIDSequent}
    {sched : ℕ → LiteralDef26ScheduleElem S.defn} (n : LiteralDef26Node S sched) :
    litSearchPathCtx S sched n.1 = some (litNodeCtx n) :=
  (Option.some_get n.2).symm

private theorem litSearchStepRuleApp_conclusion {Φ : FOIDDef}
    (ξ : LiteralDef26ScheduleElem Φ) (Γ Δ : Finset FOFormula) :
    (litSearchStepRuleApp ξ Γ Δ).conclusion = ⟨Φ, Γ, Δ⟩ := by
  unfold litSearchStepRuleApp
  by_cases hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ
  · simp [hax]; rfl
  · simp only [hax, ↓reduceDIte]
    by_cases heqR : ∃ t : FOTerm, .eq t t ∈ Δ
    · simp only [heqR, ↓reduceDIte, RuleApp.conclusion]
      exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem (Classical.choose_spec heqR))
    · simp only [heqR, ↓reduceDIte]
      cases ξ with
      | cutStep _ => rfl
      | eqLStep t s x y _ Γ₀ Δ₀ =>
        dsimp only [litSearchStepMatch]; split_ifs with h1
        · exact litBuildEqLRuleApp_conclusion _ _ _ _ h1
        · rfl
      | defInstStep r _ ss _ =>
        dsimp only [litSearchStepMatch]
        split_ifs with h1 h2
        · dsimp only [litBuildCaseLRuleApp, RuleApp.conclusion]
          exact FOIDSequent.ext rfl (Finset.insert_eq_of_mem h1) rfl
        · exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem h2)
        · rfl
      | _ =>
        dsimp only [litSearchStepMatch]
        split_ifs with h1 h2
        · exact FOIDSequent.ext rfl (Finset.insert_eq_of_mem h1) rfl
        · exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem h2)
        · rfl

private theorem litSearchStepRuleApp_defn {Φ : FOIDDef} (ξ : LiteralDef26ScheduleElem Φ)
    (Γ Δ : Finset FOFormula) {tag : PremTag} {S' : FOIDSequent}
    (hp : (litSearchStepRuleApp ξ Γ Δ).premSequent tag = some S') : S'.defn = Φ :=
  (RuleApp.defn_eq_of_premSequent hp).trans (congrArg FOIDSequent.defn
    (litSearchStepRuleApp_conclusion ξ Γ Δ))

/-- The search tree constructed literally from Definition 26 (`app-completeness.tex` lines 19 and
129–138), where `(case)` only fires when a syntactic rule-head instance occurs in $\Gamma$. -/
noncomputable def literalDef26SearchTree (S : FOIDSequent)
    (sched : ℕ → LiteralDef26ScheduleElem S.defn) :
    InfDerivation (LiteralDef26Node S sched) where
  edgeTag n m :=
    match m.1 with
    | [] => none
    | tag :: p => if p = n.1 then some tag else none
  root := ⟨[], rfl⟩
  label n := ⟨S.defn, (litNodeCtx n).1, (litNodeCtx n).2⟩
  ruleApp n := some (litSearchStepRuleApp (sched n.1.length) (litNodeCtx n).1 (litNodeCtx n).2)
  valid_step n app happ := by
    injection happ with happ'; subst happ'
    refine ⟨litSearchStepRuleApp_conclusion _ _ _, ?_, ?_⟩
    · intro m tag htag
      rcases m with ⟨_ | ⟨tag', p⟩, hm⟩
      · cases htag
      · dsimp only at htag; split_ifs at htag with hp_eq
        injection htag with htag_eq; subst hp_eq htag_eq
        have hctx : litSearchPathCtx S sched (tag' :: n.1) =
            some (litNodeCtx ⟨tag' :: n.1, hm⟩) :=
          litSearchPathCtx_eq_some ⟨tag' :: n.1, hm⟩
        dsimp only [litSearchPathCtx] at hctx
        rw [litSearchPathCtx_eq_some n] at hctx
        dsimp only at hctx ⊢
        cases hprem : (litSearchStepRuleApp (sched n.1.length)
            (litNodeCtx n).1 (litNodeCtx n).2).premSequent tag' with
        | none => rw [hprem] at hctx; cases hctx
        | some S' =>
          rw [hprem] at hctx; injection hctx with hpair
          have hdef := litSearchStepRuleApp_defn _ _ _ hprem
          exact Option.some.injEq _ _ |>.mpr
            (FOIDSequent.ext hdef (congrArg Prod.fst hpair) (congrArg Prod.snd hpair))
    · intro tag S' hprem
      have hsome : (litSearchPathCtx S sched (tag :: n.1)).isSome := by
        dsimp only [litSearchPathCtx]
        rw [litSearchPathCtx_eq_some n]
        dsimp only; rw [hprem]; rfl
      exact ⟨⟨tag :: n.1, hsome⟩, by simp⟩
  bud_no_child _ h := by cases h

private def litErrPredP : PredSym := ⟨0, 1⟩
private def litErrFuncF : FuncSym := ⟨0, 1⟩
private def litErrFuncG : FuncSym := ⟨1, 1⟩
private def litErrRule : DefRule :=
  ⟨[1], litErrPredP, fun _ ↦ .app litErrFuncF fun _ ↦ .var 1, .top⟩
private def litErrDef : FOIDDef := {litErrRule}
private def litErrSequent : FOIDSequent :=
  ⟨litErrDef,
   {.atom litErrPredP fun _ ↦ .app litErrFuncG fun _ ↦ .var 0,
    .all 1 (.neg (.eq (.app litErrFuncG fun _ ↦ .var 0) (.app litErrFuncF fun _ ↦ .var 1)))},
   ∅⟩

private def litErrBaseStruct : TwoValStruct Bool where
  voc := Set.univ
  interpFunc f _ := if f = litErrFuncF then false else true
  interpPred _ _ := true

private def LitErrModel (I : TwoValStruct Bool) : Prop :=
  (∀ f : FuncSym, f.arity ≠ 0 → I.interpFunc f = litErrBaseStruct.interpFunc f) ∧
    I.interpPred = litErrBaseStruct.interpPred

private theorem litErrBaseStruct_isModel : LitErrModel litErrBaseStruct :=
  ⟨fun _ _ ↦ rfl, rfl⟩

private theorem litErrModel_updateObj {I : TwoValStruct Bool} (hM : LitErrModel I) (x : ObjSym)
    (a : Bool) : LitErrModel (I.updateObj x a) := by
  refine ⟨fun f hf ↦ ?_, hM.2⟩
  have hne : f ≠ FuncSym.ofObj x := by rintro rfl; exact hf rfl
  change (fun args ↦ if f = FuncSym.ofObj x then a else I.interpFunc f args) = _
  simp only [hne, ↓reduceIte]; exact hM.1 f hf

private theorem litErr_valid : litErrSequent.IsWfValid := by
  intro D I hdef hlhs
  exfalso
  have hmemP : FOFormula.atom litErrPredP (fun _ ↦ .app litErrFuncG fun _ ↦ .var 0) ∈
      litErrSequent.lhs := Finset.mem_insert_self _ _
  have hmemA : FOFormula.all 1 (.neg (.eq (.app litErrFuncG fun _ ↦ .var 0)
      (.app litErrFuncF fun _ ↦ .var 1))) ∈ litErrSequent.lhs :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hmodP := hlhs _ hmemP
  have hmodA := hlhs _ hmemA
  let a : D := (.app litErrFuncG fun _ ↦ .var 0 : FOTerm).eval I.interpFunc
  have hPdef : litErrPredP ∈ litErrDef.defPreds :=
    FOIDDef.mem_defPreds.mpr ⟨litErrRule, Finset.mem_singleton_self _, rfl⟩
  have hjust : HasGoodJustification litErrDef I ⟨.atom litErrPredP fun _ ↦ .const a, true⟩ := by
    rw [prop_wf_sem_just] at hdef
    have hPtrue : I.interpPred litErrPredP (fun _ ↦ a) = true := by
      rw [TwoValStruct.modelsFO_iff, FOFormula.eval_atom, TwoValStruct.toThreeValStruct_interpPred,
        TwoValStruct.toThreeValStruct_interpFunc] at hmodP
      have hsub : (fun i : Fin litErrPredP.arity ↦
          (.app litErrFuncG fun _ ↦ .var 0 : FOTerm).eval I.interpFunc) = fun _ ↦ a := rfl
      rw [hsub] at hmodP
      cases hv : I.interpPred litErrPredP (fun _ ↦ a)
      · rw [hv] at hmodP; cases hmodP
      · rfl
    rw [← hPtrue]
    exact hdef litErrPredP hPdef (fun _ ↦ a)
  rcases (hasGoodJustification_iff _ _ _).mp hjust with ⟨Node, J, hroot, hgood⟩
  have hstep := J.step_valid J.root (hgood.1 J.root)
  rw [hroot] at hstep
  generalize hs : ({ α | ∃ m, (J.root, m) ∈ J.edgeSet ∧ J.label m = α } : Set (Fact D)) =
    ch at hstep
  cases hstep with
  | paramAtom _ hnot _ => exact hnot litErrPredP _ rfl hPdef
  | @defAtomTrue _ _ ψ _ hder =>
    rcases hder with ⟨r, hr, _, cs, hlen, rfl, hargs⟩
    rcases Finset.mem_singleton.mp hr with rfl
    rcases cs with _ | ⟨c, _ | _⟩
    · cases hlen
    · have h0 := hargs ⟨0, by decide⟩
      change I.interpFunc litErrFuncF (fun _ ↦ c) = a at h0
      rw [TwoValStruct.modelsFO_iff] at hmodA
      have hinst := (ThreeVal.infT_eq_t_iff _).mp hmodA
      have heval_c : FOFormula.eval (I.toThreeValStruct.updateObj 1 c)
          (.neg (.eq (.app litErrFuncG fun _ ↦ .var 0) (.app litErrFuncF fun _ ↦ .var 1))) =
          .t := by
        cases hv : FOFormula.eval (I.toThreeValStruct.updateObj 1 c)
            (.neg (.eq (.app litErrFuncG fun _ ↦ .var 0) (.app litErrFuncF fun _ ↦ .var 1)))
        · exact False.elim (hinst.1 ⟨c, hv.symm⟩)
        · exact False.elim (hinst.2 ⟨c, hv.symm⟩)
        · rfl
      have heq_f : FOFormula.eval (I.toThreeValStruct.updateObj 1 c)
          (.eq (.app litErrFuncG fun _ ↦ .var 0) (.app litErrFuncF fun _ ↦ .var 1)) = .f := by
        change (FOFormula.eval _ _).neg = .t at heval_c
        cases hv : FOFormula.eval _ _
        · rfl
        · rw [hv] at heval_c; cases heval_c
        · rw [hv] at heval_c; cases heval_c
      have hne : ((.app litErrFuncG fun _ ↦ .var 0 : FOTerm).eval
            (I.toThreeValStruct.updateObj 1 c).interpFunc) ≠
          ((.app litErrFuncF fun _ ↦ .var 1 : FOTerm).eval
            (I.toThreeValStruct.updateObj 1 c).interpFunc) := by
        intro heq_lr
        change (@ite _ (_ = _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .f at heq_f
        rw [lit_ite_pos heq_lr] at heq_f; cases heq_f
      apply hne
      have hg : (.app litErrFuncG fun _ ↦ .var 0 : FOTerm).eval
          (I.toThreeValStruct.updateObj 1 c).interpFunc = a := by
        have hg_ar : litErrFuncG.arity ≠ 0 := by decide
        have hf0 : (fun _ : Fin litErrFuncG.arity ↦
            (FOTerm.var 0).eval (I.toThreeValStruct.updateObj 1 c).interpFunc) =
            fun _ : Fin litErrFuncG.arity ↦
              (FOTerm.var 0).eval I.toThreeValStruct.interpFunc := by
          funext _; rw [FOTerm.eval_var, FOTerm.eval_var]
          exact ThreeValStruct.updateObj_interpFunc_ofObj_ne _ (x := 1) (z := 0) (by decide) _ _
        rw [FOTerm.eval_app_of_arity_ne_zero _ hg_ar, hf0,
          ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero _ 1 c hg_ar]; rfl
      have hf : (.app litErrFuncF fun _ ↦ .var 1 : FOTerm).eval
          (I.toThreeValStruct.updateObj 1 c).interpFunc = a := by
        have hf_ar : litErrFuncF.arity ≠ 0 := by decide
        have hf1 : (fun _ : Fin litErrFuncF.arity ↦
            (FOTerm.var 1).eval (I.toThreeValStruct.updateObj 1 c).interpFunc) = fun _ ↦ c := by
          funext _; rw [FOTerm.eval_var]
          exact ThreeValStruct.updateObj_interpFunc_self I.toThreeValStruct 1 c _
        rw [FOTerm.eval_app_of_arity_ne_zero _ hf_ar, hf1,
          ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero _ 1 c hf_ar]; exact h0
      exact hg.trans hf.symm
    · cases hlen

private theorem litErrBaseStruct_models_seq_init :
    (∀ φ ∈ litErrSequent.lhs, litErrBaseStruct.ModelsFO φ) ∧
      (∀ ψ ∈ litErrSequent.rhs, ¬ litErrBaseStruct.ModelsFO ψ) := by
  refine ⟨fun φ hφ ↦ ?_, fun ψ hψ ↦ False.elim (Finset.notMem_empty ψ hψ)⟩
  simp only [litErrSequent, Finset.mem_insert, Finset.mem_singleton] at hφ
  rcases hφ with rfl | rfl
  · rfl
  · rw [TwoValStruct.modelsFO_iff]
    change ThreeVal.infT _ = .t
    rw [ThreeVal.infT_eq_t_iff]
    have hval : ∀ a : Bool, FOFormula.eval (litErrBaseStruct.toThreeValStruct.updateObj 1 a)
        (.neg (.eq (.app litErrFuncG fun _ ↦ .var 0) (.app litErrFuncF fun _ ↦ .var 1))) =
        .t := fun a ↦ by
      have hg : ((FOTerm.app litErrFuncG fun _ ↦ .var 0).eval
          (litErrBaseStruct.toThreeValStruct.updateObj 1 a).interpFunc) = true := by
        change (if litErrFuncG = FuncSym.ofObj 1 then a
          else if litErrFuncG = litErrFuncF then false else true) = true
        rw [lit_ite_neg (by decide), lit_ite_neg (by decide)]
      have hf : ((FOTerm.app litErrFuncF fun _ ↦ .var 1).eval
          (litErrBaseStruct.toThreeValStruct.updateObj 1 a).interpFunc) = false := by
        change (if litErrFuncF = FuncSym.ofObj 1 then a
          else if litErrFuncF = litErrFuncF then false else true) = false
        rw [lit_ite_neg (by decide), lit_ite_pos rfl]
      change ThreeVal.neg (@ite _ (_ = _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t
      rw [hg, hf, lit_ite_neg (by decide)]; rfl
    refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩ <;> rw [hval a] at ha <;> cases ha

private theorem litErrModel_twoVal {I : TwoValStruct Bool} (φ : FOFormula) :
    (φ.eval I.toThreeValStruct).IsTwoValued :=
  FOFormula.isTwoValued_eval_of_allPreds _ φ fun _ _ _ ↦ Bool.isTwoValued_toThreeVal _

private theorem eval_substPair_eq_of_eval_eq {D : Type*} {I : TwoValStruct D}
    {x' y' : ObjSym} (hne : x' ≠ y') {t s : FOTerm}
    (heq : t.eval I.interpFunc = s.eval I.interpFunc) (φ : FOFormula) :
    (φ.substPair x' s y' t).eval I.toThreeValStruct =
      (φ.substPair x' t y' s).eval I.toThreeValStruct := by
  let A' : ThreeValStruct D :=
    (I.toThreeValStruct.updateObj x' (s.eval I.interpFunc)).updateObj y' (t.eval I.interpFunc)
  have hfunc : ∀ f : FuncSym, f.arity ≠ 0 → I.toThreeValStruct.interpFunc f = A'.interpFunc f :=
    fun f hf ↦ by
      dsimp only [A']
      rw [ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero _ y' _ hf,
        ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero _ x' _ hf]
  have hpred : ∀ P ∈ φ.allPreds, I.toThreeValStruct.interpPred P = A'.interpPred P := fun _ _ ↦ rfl
  have hL : (φ.substPair x' s y' t).eval I.toThreeValStruct = φ.eval A' := by
    rw [FOFormula.substPair_def]
    refine FOFormula.eval_simulSubst φ (substPairMap x' s y' t) hfunc hpred fun z _ ↦ ?_
    dsimp only [substPairMap, A']
    by_cases hzx : z = x'
    · subst hzx
      simp only [↓reduceIte]
      rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hne,
        ThreeValStruct.updateObj_interpFunc_self]
      rfl
    · by_cases hzy : z = y'
      · subst hzy
        simp only [hzx, ↓reduceIte]
        rw [ThreeValStruct.updateObj_interpFunc_self]
        rfl
      · simp only [hzx, hzy, ↓reduceIte, FOTerm.eval_var]
        rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzy,
          ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx]
  have hR : (φ.substPair x' t y' s).eval I.toThreeValStruct = φ.eval A' := by
    rw [FOFormula.substPair_def]
    refine FOFormula.eval_simulSubst φ (substPairMap x' t y' s) hfunc hpred fun z _ ↦ ?_
    dsimp only [substPairMap, A']
    by_cases hzx : z = x'
    · subst hzx
      simp only [↓reduceIte]
      rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hne,
        ThreeValStruct.updateObj_interpFunc_self]
      exact heq
    · by_cases hzy : z = y'
      · subst hzy
        simp only [hzx, ↓reduceIte]
        rw [ThreeValStruct.updateObj_interpFunc_self]
        exact heq.symm
      · simp only [hzx, hzy, ↓reduceIte, FOTerm.eval_var]
        rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzy,
          ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx]
  exact hL.trans hR.symm

private theorem litErr_step_invariant (ξ : LiteralDef26ScheduleElem litErrDef)
    {Γ Δ : Finset FOFormula} {I : TwoValStruct Bool} (hM : LitErrModel I)
    (hmodL : ∀ φ ∈ Γ, I.ModelsFO φ)
    (hmodR : ∀ ψ ∈ Δ, ¬ I.ModelsFO ψ) :
    ∃ tag S' I', LitErrModel I' ∧
      (litSearchStepRuleApp ξ Γ Δ).premSequent tag = some S' ∧
      (∀ φ ∈ S'.lhs, I'.ModelsFO φ) ∧
      (∀ ψ ∈ S'.rhs, ¬ I'.ModelsFO ψ) ∧
      (∀ τ₁ τ₂, (litSearchStepRuleApp ξ Γ Δ).stepProgress tag τ₁ τ₂ →
        (∃ s, τ₁ = .atom litErrPredP (fun _ ↦ .app litErrFuncF fun _ ↦ s)) ∧
          (τ₂ = .top ∨ ∃ u v, τ₂ = .eq u v)) := by
  have hnot_ax : ¬ ((Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ) := by
    rintro (⟨φ, hφ⟩ | hbot | htop)
    · rw [Finset.mem_inter] at hφ
      exact hmodR φ hφ.2 (hmodL φ hφ.1)
    · have h := hmodL .bot hbot; cases h
    · exact hmodR .top htop rfl
  have hnot_eqR : ¬ ∃ t : FOTerm, .eq t t ∈ Δ := by
    rintro ⟨t, ht⟩
    apply hmodR _ ht
    rw [TwoValStruct.modelsFO_iff]
    change (@ite _ (t.eval _ = t.eval _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t
    exact lit_ite_pos rfl _ _
  have hconcl : ∀ app : RuleApp, app = litSearchStepMatch ξ Γ Δ →
      litSearchStepRuleApp ξ Γ Δ = app := fun app happ ↦ by
    unfold litSearchStepRuleApp
    rw [lit_dite_neg hnot_ax, lit_dite_neg hnot_eqR, happ]
  cases ξ with
  | negStep φ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · refine ⟨.unary, _, I, hM, rfl, hmodL, fun ψ hψ ↦ ?_, fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψ'
      · intro hφ; have hn := hmodL _ h1
        rw [TwoValStruct.modelsFO_iff, FOFormula.eval_neg, hφ] at hn; cases hn
      · exact hmodR ψ hψ'
    · refine ⟨.unary, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · have hnot := hmodR _ h2; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_neg] at hnot
        have htwo := litErrModel_twoVal (I := I) χ
        rw [TwoValStruct.modelsFO_iff]
        cases hv : FOFormula.eval I.toThreeValStruct χ
        · exfalso; exact hnot (by rw [hv]; rfl)
        · exact False.elim (htwo hv)
        · rfl
      · exact hmodL χ hχ'
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | conjStep φ ψ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · have hc := hmodL _ h1
      rw [TwoValStruct.modelsFO_iff, FOFormula.eval_conj] at hc
      have hφ : I.ModelsFO φ := by
        rw [TwoValStruct.modelsFO_iff]
        cases h1' : φ.eval I.toThreeValStruct
        · rw [h1', ThreeVal.minT_f_left] at hc; cases hc
        · rw [h1'] at hc; cases h2' : ψ.eval I.toThreeValStruct <;> rw [h2'] at hc <;> cases hc
        · rfl
      have hψ : I.ModelsFO ψ := by
        rw [TwoValStruct.modelsFO_iff]
        have hφt : φ.eval I.toThreeValStruct = .t := hφ
        rw [hφt, ThreeVal.minT_t_left] at hc
        exact hc
      exact ⟨.unary, _, I, hM, rfl, fun χ hχ ↦ by
        rcases Finset.mem_insert.mp hχ with rfl | hχ1
        · exact hφ
        · rcases Finset.mem_insert.mp hχ1 with rfl | hχ2
          · exact hψ
          · exact hmodL χ hχ2,
        hmodR, fun _ _ h ↦ by cases h⟩
    · have hc := hmodR _ h2
      by_cases hφ : I.ModelsFO φ
      · refine ⟨.right, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
        rcases Finset.mem_insert.mp hχ with rfl | hχ'
        · intro hψ; apply hc; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_conj, hφ, hψ]; rfl
        · exact hmodR χ hχ'
      · refine ⟨.left, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
        exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodR χ h)
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | disjStep φ ψ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · have hd := hmodL _ h1
      by_cases hφ : I.ModelsFO φ
      · refine ⟨.left, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
        exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodL χ h)
      · have hψ : I.ModelsFO ψ := by
          rw [TwoValStruct.modelsFO_iff, FOFormula.eval_disj] at hd
          have htwo := litErrModel_twoVal (I := I) φ
          rw [TwoValStruct.modelsFO_iff]
          cases h1' : φ.eval I.toThreeValStruct
          · rw [h1', ThreeVal.maxT_f_left] at hd; exact hd
          · exact False.elim (htwo h1')
          · exact False.elim (hφ h1')
        refine ⟨.right, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
        exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hψ) (fun h ↦ hmodL χ h)
    · refine ⟨.unary, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
      have hd := hmodR _ h2
      rcases Finset.mem_insert.mp hχ with rfl | hχ1
      · intro hφ; apply hd; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_disj, hφ]
        exact ThreeVal.maxT_t_left _
      · rcases Finset.mem_insert.mp hχ1 with rfl | hχ2
        · intro hψ; apply hd; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_disj, hψ]
          cases φ.eval I.toThreeValStruct <;> rfl
        · exact hmodR χ hχ2
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | impStep φ ψ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · have hi := hmodL _ h1
      by_cases hφ : I.ModelsFO φ
      · have hψ : I.ModelsFO ψ := by
          rw [TwoValStruct.modelsFO_iff, FOFormula.eval_imp, hφ] at hi
          simpa only [TwoValStruct.modelsFO_iff, ThreeVal.neg_t, ThreeVal.maxT_f_left] using hi
        refine ⟨.right, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
        exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hψ) (fun h ↦ hmodL χ h)
      · refine ⟨.left, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
        exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodR χ h)
    · have hi := hmodR _ h2
      have hφ : I.ModelsFO φ := by
        by_contra hnφ; apply hi; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_imp]
        have htwo := litErrModel_twoVal (I := I) φ
        cases h1' : φ.eval I.toThreeValStruct
        · cases ψ.eval I.toThreeValStruct <;> rfl
        · exact False.elim (htwo h1')
        · exact False.elim (hnφ h1')
      have hnψ : ¬ I.ModelsFO ψ := by
        intro hψ; apply hi; rw [TwoValStruct.modelsFO_iff, FOFormula.eval_imp, hφ, hψ]; rfl
      refine ⟨.unary, _, I, hM, rfl, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
      · exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodL χ h)
      · exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hnψ) (fun h ↦ hmodR χ h)
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | cutStep φ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    by_cases hφ : I.ModelsFO φ
    · refine ⟨.right, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
      exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodL χ h)
    · refine ⟨.left, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
      exact (Finset.mem_insert.mp hχ).elim (fun h ↦ h ▸ hφ) (fun h ↦ hmodR χ h)
  | allStep x φ t =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · refine ⟨.unary, _, I, hM, rfl, fun χ hχ ↦ ?_, hmodR, fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · have hall := hmodL _ h1
        rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst]
        rw [TwoValStruct.modelsFO_iff] at hall
        change ThreeVal.infT _ = .t at hall
        rw [ThreeVal.infT_eq_t_iff] at hall
        cases hv : φ.eval _
        · exact False.elim (hall.1 ⟨_, hv.symm⟩)
        · exact False.elim (hall.2 ⟨_, hv.symm⟩)
        · rfl
      · exact hmodL χ hχ'
    · set z := (litErrDef.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
          (FOFormula.all x φ).freeObjs).sup id + 1
      have hz_fresh : z ∉ litErrDef.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
          (FOFormula.all x φ).freeObjs :=
        fresh_sup_add_not_mem _ le_rfl
      have hall : ¬ I.ModelsFO (.all x φ) := hmodR _ h2
      have hex_a : ∃ a : Bool, ¬ (I.updateObj x a).ModelsFO φ := by
        by_contra hnone; push Not at hnone; apply hall
        rw [TwoValStruct.modelsFO_iff]
        change ThreeVal.infT _ = .t
        rw [ThreeVal.infT_eq_t_iff]
        refine ⟨?_, ?_⟩ <;> rintro ⟨a, ha⟩
        · have ht := hnone a; rw [TwoValStruct.modelsFO_iff,
            TwoValStruct.toThreeValStruct_updateObj] at ht
          rw [ht] at ha; cases ha
        · have ht := hnone a; rw [TwoValStruct.modelsFO_iff,
            TwoValStruct.toThreeValStruct_updateObj] at ht
          rw [ht] at ha; cases ha
      obtain ⟨a, ha⟩ := hex_a
      let I' := I.updateObj z a
      have hzΓ : ∀ χ ∈ Γ, I'.ModelsFO χ := fun χ hχ ↦ by
        rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
          FOFormula.eval_updateObj_of_not_mem_freeObjs _ (fun hm ↦ hz_fresh
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)))))]
        exact hmodL χ hχ
      have hzΔ : ∀ χ ∈ Δ, ¬ I'.ModelsFO χ := fun χ hχ ↦ by
        rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
          FOFormula.eval_updateObj_of_not_mem_freeObjs _ (fun hm ↦ hz_fresh
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))))]
        exact hmodR χ hχ
      refine ⟨.unary, _, I', litErrModel_updateObj hM z a, rfl, hzΓ, fun χ hχ ↦ ?_,
        fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst,
          TwoValStruct.toThreeValStruct_updateObj]
        have hzv : (FOTerm.var z).eval (I.toThreeValStruct.updateObj z a).interpFunc = a := by
          rw [FOTerm.eval_var]
          exact ThreeValStruct.updateObj_interpFunc_self I.toThreeValStruct z a _
        change ¬ FOFormula.eval ((I.toThreeValStruct.updateObj z a).updateObj x
            ((FOTerm.var z).eval (I.toThreeValStruct.updateObj z a).interpFunc)) φ = .t
        rw [hzv]
        by_cases hzx : z = x
        · have hz_eq : z = x := hzx
          rw [hz_eq, ThreeValStruct.updateObj_updateObj_self]
          exact ha
        · rw [ThreeValStruct.updateObj_comm _ hzx]
          have hzφ : z ∉ φ.freeObjs := fun hm ↦ hz_fresh
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hm⟩))
          rw [FOFormula.eval_updateObj_of_not_mem_freeObjs _ hzφ]; exact ha
      · exact hzΔ χ hχ'
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | exStep x φ t =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · set z := (litErrDef.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
          (FOFormula.ex x φ).freeObjs).sup id + 1
      have hz_fresh : z ∉ litErrDef.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪
          (FOFormula.ex x φ).freeObjs :=
        fresh_sup_add_not_mem _ le_rfl
      have hex := hmodL _ h1
      rw [TwoValStruct.modelsFO_iff] at hex
      change ThreeVal.supT _ = .t at hex
      obtain ⟨a, ha⟩ : ∃ a : Bool, (I.updateObj x a).ModelsFO φ := by
        obtain ⟨a, ha'⟩ := (ThreeVal.supT_eq_t_iff _).mp hex
        exact ⟨a, by
          rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj]
          exact ha'.symm⟩
      let I' := I.updateObj z a
      have hzΓ : ∀ χ ∈ Γ, I'.ModelsFO χ := fun χ hχ ↦ by
        rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
          FOFormula.eval_updateObj_of_not_mem_freeObjs _ (fun hm ↦ hz_fresh
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)))))]
        exact hmodL χ hχ
      have hzΔ : ∀ χ ∈ Δ, ¬ I'.ModelsFO χ := fun χ hχ ↦ by
        rw [TwoValStruct.modelsFO_iff, TwoValStruct.toThreeValStruct_updateObj,
          FOFormula.eval_updateObj_of_not_mem_freeObjs _ (fun hm ↦ hz_fresh
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))))]
        exact hmodR χ hχ
      refine ⟨.unary, _, I', litErrModel_updateObj hM z a, rfl, fun χ hχ ↦ ?_, hzΔ,
        fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst,
          TwoValStruct.toThreeValStruct_updateObj]
        have hzv : (FOTerm.var z).eval (I.toThreeValStruct.updateObj z a).interpFunc = a := by
          rw [FOTerm.eval_var]
          exact ThreeValStruct.updateObj_interpFunc_self I.toThreeValStruct z a _
        change FOFormula.eval ((I.toThreeValStruct.updateObj z a).updateObj x
            ((FOTerm.var z).eval (I.toThreeValStruct.updateObj z a).interpFunc)) φ = .t
        rw [hzv]
        by_cases hzx : z = x
        · have hz_eq : z = x := hzx
          rw [hz_eq, ThreeValStruct.updateObj_updateObj_self]
          exact ha
        · rw [ThreeValStruct.updateObj_comm _ hzx]
          have hzφ : z ∉ φ.freeObjs := fun hm ↦ hz_fresh
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzx, hm⟩))
          rw [FOFormula.eval_updateObj_of_not_mem_freeObjs _ hzφ]; exact ha
      · exact hzΓ χ hχ'
    · refine ⟨.unary, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · intro hsub; apply hmodR _ h2
        rw [TwoValStruct.modelsFO_iff, FOFormula.eval_subst] at hsub
        rw [TwoValStruct.modelsFO_iff]
        change ThreeVal.supT _ = .t
        exact (ThreeVal.supT_eq_t_iff _).mpr ⟨_, hsub.symm⟩
      · exact hmodR χ hχ'
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | eqLStep t s x y _ Γ₀ Δ₀ =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with heq_mem
    · set forb := litEqLFreshForbidden litErrDef Γ Δ Γ₀ Δ₀ t s x y
      let x' := forb.sup id + 1
      let y' := forb.sup id + 2
      have hx'y' : x' ≠ y' := Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) _)
      obtain ⟨_, hx'Γ, hx'Δ, _, _⟩ :=
        not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb le_rfl)
      obtain ⟨_, hy'Γ, hy'Δ, _, _⟩ :=
        not_mem_of_not_mem_litEqLFresh (fresh_sup_add_not_mem forb (Nat.le_succ 1))
      have heq_ts : t.eval I.interpFunc = s.eval I.interpFunc := by
        have hm := hmodL _ heq_mem
        rw [TwoValStruct.modelsFO_iff] at hm
        change (@ite _ (t.eval I.interpFunc = s.eval I.interpFunc)
          (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t at hm
        by_contra hne
        rw [lit_ite_neg hne] at hm; cases hm
      refine ⟨.unary, _, I, hM, rfl, ?_, ?_, fun _ _ h ↦ by cases h⟩
      · intro χ hχ
        rcases mem_substPairFinset.mp hχ with ⟨ψ, hψ_in, rfl⟩
        rcases Finset.mem_union.mp hψ_in with hψΓ | hψΓ''
        · rw [substPair_of_not_mem_freeObjs
            (fun hm ↦ hx'Γ (mem_freeObjsFinset.mpr ⟨ψ, hψΓ, hm⟩))
            (fun hm ↦ hy'Γ (mem_freeObjsFinset.mpr ⟨ψ, hψΓ, hm⟩))]
          exact hmodL ψ hψΓ
        · have hsub_mem : ψ.substPair x' t y' s ∈ Γ := (Finset.mem_filter.mp hψΓ'').2
          have hm := hmodL _ hsub_mem
          rw [TwoValStruct.modelsFO_iff] at hm ⊢
          rwa [eval_substPair_eq_of_eval_eq hx'y' heq_ts ψ]
      · intro χ hχ
        rcases mem_substPairFinset.mp hχ with ⟨ψ, hψ_in, rfl⟩
        rcases Finset.mem_union.mp hψ_in with hψΔ | hψΔ''
        · rw [substPair_of_not_mem_freeObjs
            (fun hm ↦ hx'Δ (mem_freeObjsFinset.mpr ⟨ψ, hψΔ, hm⟩))
            (fun hm ↦ hy'Δ (mem_freeObjsFinset.mpr ⟨ψ, hψΔ, hm⟩))]
          exact hmodR ψ hψΔ
        · have hsub_mem : ψ.substPair x' t y' s ∈ Δ := (Finset.mem_filter.mp hψΔ'').2
          have hm := hmodR _ hsub_mem
          rw [TwoValStruct.modelsFO_iff] at hm ⊢
          rwa [eval_substPair_eq_of_eval_eq hx'y' heq_ts ψ]
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩
  | defInstStep r hr ss hlen =>
    rw [hconcl _ rfl]; dsimp only [litSearchStepMatch]
    split_ifs with h1 h2
    · obtain rfl : r = litErrRule := Finset.mem_singleton.mp hr
      let us : Fin litErrPredP.arity → FOTerm := fun i ↦
        (litErrRule.headArgs i).simulSubst (substMapOfLists litErrRule.vars ss)
      have hprem_eq : (litBuildCaseLRuleApp litErrDef Γ Δ litErrPredP
            (FOIDDef.mem_defPreds.mpr ⟨litErrRule, hr, rfl⟩) us).premSequent
            (.caseRule litErrRule) =
          some (casePremise litErrDef Γ Δ us litErrRule rfl
            (litCaseLYs litErrDef Γ Δ us litErrRule)) := by
        dsimp only [litBuildCaseLRuleApp, RuleApp.premSequent]
        exact lit_dite_pos ⟨hr, rfl⟩ _ _
      refine ⟨.caseRule litErrRule, _, I, hM, hprem_eq, fun χ hχ ↦ ?_, hmodR, fun τ₁ τ₂ hpr ↦ ?_⟩
      · dsimp only [casePremise] at hχ
        rcases Finset.mem_insert.mp hχ with rfl | hχ1
        · rfl
        · rcases Finset.mem_union.mp hχ1 with hΓ | haux
          · exact hmodL χ hΓ
          · rcases mem_caseAuxEqs.mp haux with ⟨i, rfl⟩
            change (@ite _ (_ = _) (Classical.propDecidable _) ThreeVal.t ThreeVal.f) = .t
            apply lit_ite_pos
            have hi : i = ⟨0, by decide⟩ :=
              Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
            subst hi
            have hf1 : ∀ s : FOTerm,
                (FOTerm.app litErrFuncF fun _ ↦ s).eval I.interpFunc = false := fun s ↦ by
              change I.interpFunc litErrFuncF _ = false
              rw [hM.1 litErrFuncF (by decide)]
              rfl
            change (us ⟨0, by decide⟩).eval I.interpFunc =
              (FOTerm.app litErrFuncF fun _ ↦ _).eval I.interpFunc
            have hus0 : us ⟨0, by decide⟩ =
                .app litErrFuncF fun _ ↦ substMapOfLists [1] ss 1 := rfl
            rw [hus0, hf1, hf1]
      · dsimp only [litBuildCaseLRuleApp, RuleApp.stepProgress] at hpr
        rcases hpr with ⟨_, rfl, hbody⟩
        refine ⟨⟨substMapOfLists [1] ss 1, ?_⟩, ?_⟩
        · change FOFormula.atom litErrPredP us = _
          rfl
        · rcases hbody with rfl | haux
          · exact Or.inl rfl
          · rcases mem_caseAuxEqs.mp haux with ⟨_, hτ⟩
            exact Or.inr ⟨_, _, hτ⟩
    · refine ⟨.unary, _, I, hM, rfl, hmodL, fun χ hχ ↦ ?_, fun _ _ h ↦ by cases h⟩
      rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · obtain rfl : r = litErrRule := Finset.mem_singleton.mp hr
        intro hbody; apply hmodR _ h2
        rw [TwoValStruct.modelsFO_iff]
        change Bool.toThreeVal (I.interpPred litErrPredP _) = .t
        rw [hM.2]; rfl
      · exact hmodR χ hχ'
    · exact ⟨.unary, _, I, hM, rfl, hmodL, hmodR, fun _ _ h ↦ by cases h⟩

private theorem litErr_no_progress_from_top_or_eq (app : RuleApp) (tag : PremTag)
    {τ₁ τ₂ : FOFormula} (hpr : app.stepProgress tag τ₁ τ₂) :
    ∃ P args, τ₁ = .atom P args := by
  cases app <;> cases tag <;> simp only [RuleApp.stepProgress] at hpr
  exact ⟨_, _, hpr.2.1⟩

private theorem subst_eq_top_or_eq {φ : FOFormula} {x : ObjSym} {t : FOTerm}
    (h : φ.subst x t = .top ∨ ∃ u v, φ.subst x t = .eq u v) :
    φ = .top ∨ ∃ u v, φ = .eq u v := by
  cases φ <;> simp only [FOFormula.subst, FOFormula.simulSubst] at h
  · exact Or.inl rfl
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · exact Or.inr ⟨_, _, rfl⟩
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · split_ifs at h <;> rcases h with h | ⟨_, _, h⟩ <;> cases h
  · split_ifs at h <;> rcases h with h | ⟨_, _, h⟩ <;> cases h

private theorem substPair_eq_top_or_eq {φ : FOFormula} {x y : ObjSym} {t s : FOTerm}
    (h : φ.substPair x t y s = .top ∨ ∃ u v, φ.substPair x t y s = .eq u v) :
    φ = .top ∨ ∃ u v, φ = .eq u v := by
  cases φ <;> simp only [FOFormula.substPair_def, FOFormula.simulSubst] at h
  · exact Or.inl rfl
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · exact Or.inr ⟨_, _, rfl⟩
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · rcases h with h | ⟨_, _, h⟩ <;> cases h
  · split_ifs at h <;> rcases h with h | ⟨_, _, h⟩ <;> cases h
  · split_ifs at h <;> rcases h with h | ⟨_, _, h⟩ <;> cases h

private theorem not_top_or_eq_of_eq_atom {τ : FOFormula} {P : PredSym} {args : Fin P.arity → FOTerm}
    (h1 : τ = .top ∨ ∃ u v, τ = .eq u v) (ha : τ = .atom P args) : False := by
  rcases h1 with rfl | ⟨_, _, rfl⟩ <;> cases ha

private theorem litErr_trace_after_top_or_eq {app : RuleApp} {tag : PremTag}
    {τ₁ τ₂ : FOFormula} (htr : app.stepTrace tag τ₁ τ₂)
    (h1 : τ₁ = .top ∨ ∃ u v, τ₁ = .eq u v) :
    τ₂ = .top ∨ ∃ u v, τ₂ = .eq u v := by
  cases app <;> cases tag <;> simp only [RuleApp.stepTrace] at htr
  · rcases htr with ⟨_, _, rfl⟩; exact h1
  · rcases htr with ⟨_, rfl⟩; exact subst_eq_top_or_eq h1
  · rcases htr with ⟨_, rfl⟩; exact h1
  · rcases htr with ⟨_, rfl⟩; exact h1
  case eqL.unary =>
    rcases htr with ⟨_, _, φ, _, _, hφ₁, rfl⟩
    rcases substPair_eq_top_or_eq (hφ₁ ▸ h1) with rfl | ⟨u, v, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  case defR.unary =>
    rcases htr with ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact False.elim (not_top_or_eq_of_eq_atom h1 rfl)
    · exact h1
  case caseL.caseRule =>
    rcases htr with ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact False.elim (not_top_or_eq_of_eq_atom h1 rfl)
    · exact h1
  all_goals
    rcases htr with ⟨_, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
    · exact False.elim (by rcases h1 with h | ⟨_, _, h⟩ <;> cases h)
    · exact h1

/-- Erratum counterexample for the literal Definition 26 schedule (`app-completeness.tex` lines 19
and 129–138): the sequent `Φ, {P(g(u)), ∀ x : ¬(g(u) = f(x))} ⊢ ∅` (where
`Φ = {∀ x : P(f(x)) ← ⊤}`) is valid under the well-founded semantics, yet for every schedule
`sched` of `LiteralDef26ScheduleElem Φ`, `literalDef26SearchTree` has an infinite branch with no
infinitely progressing trace along any tail, and therefore fails to be an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-proof of the sequent. -/
theorem literal_def26_schedule_counterexample :
    ∃ (S : FOIDSequent),
      S.IsWfValid ∧
      ∀ (sched : ℕ → LiteralDef26ScheduleElem S.defn),
        ¬ (literalDef26SearchTree S sched).HasTraceCondition := by
  refine ⟨litErrSequent, litErr_valid, fun sched htr ↦ ?_⟩
  let State := { st : LiteralDef26Node litErrSequent sched × TwoValStruct Bool //
    LitErrModel st.2 ∧
    (∀ φ ∈ ((literalDef26SearchTree litErrSequent sched).label st.1).lhs, st.2.ModelsFO φ) ∧
    (∀ ψ ∈ ((literalDef26SearchTree litErrSequent sched).label st.1).rhs, ¬ st.2.ModelsFO ψ) }
  have hstep : ∀ s : State, ∃ s' : State,
      (literalDef26SearchTree litErrSequent sched).edge s.1.1 s'.1.1 ∧
      ∀ τ₁ τ₂,
        (literalDef26SearchTree litErrSequent sched).IsEdgeProgress s.1.1 s'.1.1 τ₁ τ₂ →
        τ₂ = .top ∨ ∃ u v, τ₂ = .eq u v := by
    intro ⟨⟨n, I⟩, hM, hL, hR⟩
    change ∀ φ ∈ (litNodeCtx n).1, I.ModelsFO φ at hL
    change ∀ ψ ∈ (litNodeCtx n).2, ¬ I.ModelsFO ψ at hR
    obtain ⟨tag, S', I', hM', hprem, hL', hR', hprog⟩ :=
      litErr_step_invariant (sched n.1.length) hM hL hR
    have hprem' : (litSearchStepRuleApp (sched n.1.length) (litNodeCtx n).1
        (litNodeCtx n).2).premSequent tag = some S' := hprem
    have hsome : (litSearchPathCtx litErrSequent sched (tag :: n.1)).isSome := by
      dsimp only [litSearchPathCtx]
      rw [litSearchPathCtx_eq_some n]
      dsimp only
      rw [hprem']
      rfl
    let n' : LiteralDef26Node litErrSequent sched := ⟨tag :: n.1, hsome⟩
    have hlbl : (literalDef26SearchTree litErrSequent sched).label n' = S' := by
      have hctx : litSearchPathCtx litErrSequent sched (tag :: n.1) = some (litNodeCtx n') :=
        litSearchPathCtx_eq_some n'
      dsimp only [litSearchPathCtx] at hctx
      rw [litSearchPathCtx_eq_some n] at hctx
      dsimp only at hctx
      rw [hprem'] at hctx
      injection hctx with hpair
      have hdef := litSearchStepRuleApp_defn _ _ _ hprem
      exact FOIDSequent.ext hdef.symm
        (congrArg Prod.fst hpair).symm (congrArg Prod.snd hpair).symm
    refine ⟨⟨⟨n', I'⟩, hM', hlbl ▸ hL', hlbl ▸ hR'⟩, ?_, fun τ₁ τ₂ hpr ↦ ?_⟩
    · simp [InfDerivation.edge, literalDef26SearchTree, n']
    · rcases hpr with ⟨app, tag', happ, htag', hsp⟩
      dsimp only [literalDef26SearchTree] at happ htag'
      have htag_eq : (if n.1 = n.1 then some tag else none) = some tag' := htag'
      rw [lit_ite_pos rfl] at htag_eq
      injection happ with happ'; injection htag_eq with htag''
      subst happ' htag''
      rcases hprog τ₁ τ₂ hsp with ⟨_, hτ⟩
      exact hτ
  choose next hedge hprog_out using hstep
  let rootS : State := ⟨⟨(literalDef26SearchTree litErrSequent sched).root, litErrBaseStruct⟩,
    litErrBaseStruct_isModel, litErrBaseStruct_models_seq_init.1,
    litErrBaseStruct_models_seq_init.2⟩
  let seq : ℕ → State := fun i ↦ Nat.rec rootS (fun _ s ↦ next s) i
  have hbr : (literalDef26SearchTree litErrSequent sched).IsInfBranch fun i ↦ (seq i).1.1 :=
    ⟨rfl, fun i ↦ hedge (seq i)⟩
  obtain ⟨k, τ, htr_along, hinf_prog⟩ := htr _ hbr
  obtain ⟨i, _, hpr_i⟩ := hinf_prog 0
  have htop_i1 : τ (i + 1) = .top ∨ ∃ u v, τ (i + 1) = .eq u v :=
    hprog_out (seq (k + i)) (τ i) (τ (i + 1)) hpr_i
  have hstay : ∀ m : ℕ, τ (i + 1 + m) = .top ∨ ∃ u v, τ (i + 1 + m) = .eq u v := fun m ↦ by
    induction m with
    | zero => exact htop_i1
    | succ m ih =>
      rcases htr_along (i + 1 + m) with ⟨app, tag, _, _, hst⟩
      exact litErr_trace_after_top_or_eq hst ih
  obtain ⟨j, hj, hpr_j⟩ := hinf_prog (i + 1)
  rcases hpr_j with ⟨app, tag, _, _, hsp⟩
  obtain ⟨P, args, hpat⟩ := litErr_no_progress_from_top_or_eq app tag hsp
  have hj_eq : j = i + 1 + (j - (i + 1)) := by omega
  rw [hj_eq] at hpat
  rcases hstay (j - (i + 1)) with htop | ⟨u, v, heq⟩
  · rw [htop] at hpat; cases hpat
  · rw [heq] at hpat; cases hpat

end Papers.arxiv_2609_26337
