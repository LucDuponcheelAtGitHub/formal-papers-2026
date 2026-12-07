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
import Mathlib.Data.Nat.Pairing

/-!
# Proof-Search Schedules and Exhaustive Search Trees for $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$

This module constructs proof-search schedules and exhaustive infinitary search trees for
$\mathrm{FO(ID)}$-sequents (`app-completeness.tex` Definitions 25–26), parameterized by a cut
predicate `AllowCut : FOFormula → Prop` so that the same search-tree infrastructure serves full
completeness (`AllowCut := fun _ ↦ True`), elementary-cut completeness
(`AllowCut := S.defn.IsElementaryCutFormula`), and cut-free completeness
(`AllowCut := fun _ ↦ False`).

## Main declarations

- `Papers.arxiv_2609_26337.ScheduleElem`: Proof-search schedule elements parameterized by `Φ` and
  `AllowCut`.
- `Papers.arxiv_2609_26337.IsFairSchedule`, `Papers.arxiv_2609_26337.exists_fair_schedule`:
  Fair schedules in which every schedule element occurs infinitely often.
- `Papers.arxiv_2609_26337.InfDerivation.Extends`: Extension relation on infinitary derivations.
- `Papers.arxiv_2609_26337.searchApprox`, `Papers.arxiv_2609_26337.searchTree`: Finite-stage
  search-tree approximations $\mathcal{D}_i$ and their limit pre-proof $\mathcal{D}_\omega$.
- `Papers.arxiv_2609_26337.IsUntraceableBranch`, `Papers.arxiv_2609_26337.branchLhs`,
  `Papers.arxiv_2609_26337.branchRhs`, `Papers.arxiv_2609_26337.limitLhs`,
  `Papers.arxiv_2609_26337.limitRhs`: Branch contexts, limit sequents, and trace/saturation
  properties along infinite branches of $\mathcal{D}_\omega$.

## Source correspondence

- `completeness.tex`: Section 6.
- `app-completeness.tex`: Appendix D, schedule definition (Definition D.1, lines 13–22),
  search tree (Definition D.2, lines 26–152), limit sequent (lines 154–165).

## Formalization notes

In `arXiv:2609.26337v1` (`app-completeness.tex` lines 19 and 129–138), definitional schedule
elements have the form $\langle P(\bar{t}[\bar{s}/\bar{x}]), \varphi[\bar{s}/\bar{x}] \rangle$ for
rules $\forall \bar{x} : P(\bar{t}) \leftarrow \varphi$ in $\Phi$, triggering `(case)` only when a
syntactic rule-head instance $P(\bar{t}[\bar{s}/\bar{x}])$ lies in $\Gamma$. When $\Gamma$ contains
a defined atom $P(\bar{u})$ that is not a syntactic rule-head instance (see
`literal_def26_schedule_counterexample` in `CompletenessErratum.lean`), `(case)` never fires on
$P(\bar{u})$. Separating `ScheduleElem.caseStep` (for arbitrary defined atoms $P(\bar{u})$ with
$P \in \mathrm{def}(\Phi)$) from `ScheduleElem.defRStep` (for rule instances) restores completeness.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Section 1: Proof-Search Schedules and Fairness -/

/-- A proof-search schedule element for an $\mathrm{FO(ID)}$-definition $\Phi$ under cut filter
`AllowCut : FOFormula → Prop` (`app-completeness.tex` lines 13–20). -/
inductive ScheduleElem (Φ : FOIDDef) (AllowCut : FOFormula → Prop) : Type
  | negStep (φ : FOFormula)
  | conjStep (φ ψ : FOFormula)
  | disjStep (φ ψ : FOFormula)
  | impStep (φ ψ : FOFormula)
  | cutStep (φ : FOFormula) (h : AllowCut φ)
  | allStep (x : ObjSym) (φ : FOFormula) (t : FOTerm)
  | exStep (x : ObjSym) (φ : FOFormula) (t : FOTerm)
  | eqLStep (t s : FOTerm) (x y : ObjSym) (hne : x ≠ y) (Γ Δ : Finset FOFormula)
  | caseStep (P : PredSym) (hP : P ∈ Φ.defPreds) (us : Fin P.arity → FOTerm)
  | defRStep (r : DefRule) (hr : r ∈ Φ) (ss : List FOTerm) (hlen : ss.length = r.vars.length)

instance instInhabitedScheduleElem (Φ : FOIDDef) (AllowCut : FOFormula → Prop) :
    Inhabited (ScheduleElem Φ AllowCut) :=
  ⟨.negStep .top⟩

private abbrev ScheduleElemCode : Type :=
  FOFormula ⊕ (FOFormula × FOFormula) ⊕ (FOFormula × FOFormula) ⊕ (FOFormula × FOFormula) ⊕
  FOFormula ⊕ (ObjSym × FOFormula × FOTerm) ⊕ (ObjSym × FOFormula × FOTerm) ⊕
  (FOTerm × FOTerm × ObjSym × ObjSym × Finset FOFormula × Finset FOFormula) ⊕
  (PredSym × List FOTerm) ⊕ (DefRule × List FOTerm)

private def ScheduleElem.toCode {Φ : FOIDDef} {AllowCut : FOFormula → Prop} :
    ScheduleElem Φ AllowCut → ScheduleElemCode
  | .negStep φ => .inl φ
  | .conjStep φ ψ => .inr (.inl (φ, ψ))
  | .disjStep φ ψ => .inr (.inr (.inl (φ, ψ)))
  | .impStep φ ψ => .inr (.inr (.inr (.inl (φ, ψ))))
  | .cutStep φ _ => .inr (.inr (.inr (.inr (.inl φ))))
  | .allStep x φ t => .inr (.inr (.inr (.inr (.inr (.inl (x, φ, t))))))
  | .exStep x φ t => .inr (.inr (.inr (.inr (.inr (.inr (.inl (x, φ, t)))))))
  | .eqLStep t s x y _ Γ Δ =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (t, s, x, y, Γ, Δ))))))))
  | .caseStep P _ us =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (P, List.ofFn us)))))))))
  | .defRStep r _ ss _ =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (r, ss)))))))))

private theorem ScheduleElem.toCode_injective {Φ : FOIDDef} {AllowCut : FOFormula → Prop} :
    Function.Injective (@ScheduleElem.toCode Φ AllowCut) := by
  intro a b h
  cases a <;> cases b <;> simp only [ScheduleElem.toCode, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq] at h
  · exact congrArg _ h
  · exact congrArg₂ _ h.1 h.2
  · exact congrArg₂ _ h.1 h.2
  · exact congrArg₂ _ h.1 h.2
  · subst h; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, hlist⟩; congr 1; exact List.ofFn_injective hlist
  · rcases h with ⟨rfl, rfl⟩; rfl

instance instCountableScheduleElem (Φ : FOIDDef) (AllowCut : FOFormula → Prop) :
    Countable (ScheduleElem Φ AllowCut) :=
  ScheduleElem.toCode_injective.countable

/-- A schedule `sched : ℕ → ScheduleElem Φ AllowCut` is fair if every schedule element occurs
infinitely often (`app-completeness.tex` line 21). -/
def IsFairSchedule {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (sched : ℕ → ScheduleElem Φ AllowCut) : Prop :=
  ∀ (ξ : ScheduleElem Φ AllowCut) (k : ℕ), ∃ i ≥ k, sched i = ξ

@[simp]
theorem isFairSchedule_iff {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (sched : ℕ → ScheduleElem Φ AllowCut) :
    IsFairSchedule sched ↔ ∀ (ξ : ScheduleElem Φ AllowCut) (k : ℕ), ∃ i ≥ k, sched i = ξ :=
  Iff.rfl

/-- Countability of `ScheduleElem Φ AllowCut` yields a fair proof-search schedule
(`app-completeness.tex` line 24). -/
theorem exists_fair_schedule (Φ : FOIDDef) (AllowCut : FOFormula → Prop) :
    ∃ sched : ℕ → ScheduleElem Φ AllowCut, IsFairSchedule sched := by
  obtain ⟨g, hg⟩ := exists_surjective_nat (ScheduleElem Φ AllowCut)
  refine ⟨fun i ↦ g (Nat.unpair i).1, fun ξ k ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hg ξ
  refine ⟨Nat.pair n k, Nat.right_le_pair n k, ?_⟩
  dsimp only
  rw [Nat.unpair_pair]

/-! ### Section 2: Quantifier-Free Formulas and Fresh-Variable `(=L)` Renaming -/

/-- Predicate characterizing quantifier-free $\mathrm{FO}$-formulas (`top`, `bot`, `eq`, `atom`,
and propositional combinations thereof). -/
def FOFormula.IsQuantifierFree : FOFormula → Prop
  | .top | .bot | .eq _ _ | .atom _ _ => True
  | .neg φ => φ.IsQuantifierFree
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | .all _ _ | .ex _ _ => False

@[simp] theorem FOFormula.isQuantifierFree_top : FOFormula.top.IsQuantifierFree := trivial
@[simp] theorem FOFormula.isQuantifierFree_bot : FOFormula.bot.IsQuantifierFree := trivial
@[simp] theorem FOFormula.isQuantifierFree_eq (t s : FOTerm) :
    (FOFormula.eq t s).IsQuantifierFree := trivial
@[simp] theorem FOFormula.isQuantifierFree_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).IsQuantifierFree := by cases P; trivial
@[simp] theorem FOFormula.isQuantifierFree_neg (φ : FOFormula) :
    (FOFormula.neg φ).IsQuantifierFree ↔ φ.IsQuantifierFree := Iff.rfl
@[simp] theorem FOFormula.isQuantifierFree_conj (φ ψ : FOFormula) :
    (FOFormula.conj φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp] theorem FOFormula.isQuantifierFree_disj (φ ψ : FOFormula) :
    (FOFormula.disj φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp] theorem FOFormula.isQuantifierFree_imp (φ ψ : FOFormula) :
    (FOFormula.imp φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl

/-- Composition of simultaneous substitutions on first-order terms. -/
theorem FOTerm.simulSubst_simulSubst (t : FOTerm) (σ₁ σ₂ : ObjSym → FOTerm) :
    (t.simulSubst σ₁).simulSubst σ₂ = t.simulSubst fun z ↦ (σ₁ z).simulSubst σ₂ := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst, FOTerm.var_simulSubst]
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf, ih]

/-- Composition of simultaneous substitutions on quantifier-free $\mathrm{FO}$-formulas. -/
theorem FOFormula.simulSubst_simulSubst_of_isQuantifierFree {φ : FOFormula}
    (hqf : φ.IsQuantifierFree) (σ₁ σ₂ : ObjSym → FOTerm) :
    (φ.simulSubst σ₁).simulSubst σ₂ = φ.simulSubst fun z ↦ (σ₁ z).simulSubst σ₂ := by
  induction φ with
  | top | bot => rfl
  | eq u v => simp [FOTerm.simulSubst_simulSubst]
  | atom P args => simp [FOTerm.simulSubst_simulSubst]
  | neg ψ ih => exact congrArg FOFormula.neg (ih hqf)
  | conj ψ χ ih₁ ih₂ => exact congrArg₂ FOFormula.conj (ih₁ hqf.1) (ih₂ hqf.2)
  | disj ψ χ ih₁ ih₂ => exact congrArg₂ FOFormula.disj (ih₁ hqf.1) (ih₂ hqf.2)
  | imp ψ χ ih₁ ih₂ => exact congrArg₂ FOFormula.imp (ih₁ hqf.1) (ih₂ hqf.2)
  | all _ _ | ex _ _ => exact False.elim hqf

private theorem substPair_of_not_mem_freeObjs {φ : FOFormula} {x y : ObjSym}
    (hx : x ∉ φ.freeObjs) (hy : y ∉ φ.freeObjs) (t s : FOTerm) :
    φ.substPair x t y s = φ := by
  rw [FOFormula.substPair_def]
  refine (FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans φ.simulSubst_var
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
  simp [substPairMap, hzx, hzy]

private theorem substPair_rename_of_isQuantifierFree {φ : FOFormula} (hqf : φ.IsQuantifierFree)
    {x y x' y' : ObjSym} (hxy' : x' ≠ y')
    (hx' : x' ∉ φ.freeObjs) (hy' : y' ∉ φ.freeObjs) (u v : FOTerm) :
    (φ.substPair x (.var x') y (.var y')).substPair x' u y' v = φ.substPair x u y v := by
  rw [FOFormula.substPair_def, FOFormula.substPair_def, FOFormula.substPair_def,
    FOFormula.simulSubst_simulSubst_of_isQuantifierFree hqf]
  refine FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_
  by_cases hzx : z = x
  · subst hzx; simp [substPairMap]
  · by_cases hzy : z = y
    · subst hzy; simp [substPairMap, hzx, hxy'.symm]
    · have hzx' : z ≠ x' := fun h ↦ hx' (h ▸ hz)
      have hzy' : z ≠ y' := fun h ↦ hy' (h ▸ hz)
      simp [substPairMap, hzx, hzy, hzx', hzy']

private theorem fresh_sup_add_not_mem (S : Finset ObjSym) {k : ℕ} (hk : 1 ≤ k) :
    S.sup id + k ∉ S := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) (Finset.le_sup (f := id) hmem))

private theorem dite_pos_eq {α : Sort*} {P : Prop} {inst : Decidable P} (h : P)
    (t : P → α) (e : ¬ P → α) : @dite α P inst t e = t h := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem dite_neg_eq {α : Sort*} {P : Prop} {inst : Decidable P} (h : ¬ P)
    (t : P → α) (e : ¬ P → α) : @dite α P inst t e = e h := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

/-! ### Section 3: Derivation Extension and Search-Tree Construction -/

/-- An $\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-derivation `D` extends `D'` along an injective node
map `incl : Node' → Node` if `incl` preserves the root, induces `edgeTag` on `Node' × Node'`,
preserves sequent labels, and preserves all assigned `RuleApp`s on non-buds of `D'`
(`app-completeness.tex` line 29 footnote). -/
structure InfDerivation.Extends {Node' Node : Type*}
    (D : InfDerivation Node) (D' : InfDerivation Node') (incl : Node' → Node) : Prop where
  /-- Node inclusion $N' \subseteq N$. -/
  incl_injective : Function.Injective incl
  /-- Induced edge preservation $E' = E \cap (N' \times N')$ with premise tags. -/
  edgeTag_eq : ∀ n m : Node', D'.edgeTag n m = D.edgeTag (incl n) (incl m)
  /-- Root preservation $r' = r$. -/
  root_eq : incl D'.root = D.root
  /-- Label preservation $\lambda' = \lambda|_{N'}$. -/
  label_eq : ∀ n : Node', D'.label n = D.label (incl n)
  /-- Rule-application preservation on non-buds of `D'`. -/
  ruleApp_eq : ∀ (n : Node') (app : RuleApp),
    D'.ruleApp n = some app → D.ruleApp (incl n) = some app

theorem InfDerivation.Extends.refl {Node : Type*} (D : InfDerivation Node) :
    D.Extends D id :=
  ⟨Function.injective_id, fun _ _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ _ h ↦ h⟩

theorem InfDerivation.Extends.trans {N₁ N₂ N₃ : Type*}
    {D₁ : InfDerivation N₁} {D₂ : InfDerivation N₂} {D₃ : InfDerivation N₃}
    {f : N₁ → N₂} {g : N₂ → N₃}
    (h₂₁ : D₂.Extends D₁ f) (h₃₂ : D₃.Extends D₂ g) :
    D₃.Extends D₁ (g ∘ f) where
  incl_injective := h₃₂.incl_injective.comp h₂₁.incl_injective
  edgeTag_eq n m := (h₂₁.edgeTag_eq n m).trans (h₃₂.edgeTag_eq (f n) (f m))
  root_eq := by dsimp; rw [h₂₁.root_eq, h₃₂.root_eq]
  label_eq n := (h₂₁.label_eq n).trans (h₃₂.label_eq (f n))
  ruleApp_eq n app h := h₃₂.ruleApp_eq (f n) app (h₂₁.ruleApp_eq n app h)

private def idleWk (Φ : FOIDDef) (Γ Δ : Finset FOFormula) : RuleApp :=
  .wk Φ Γ Δ Γ Δ (Finset.Subset.refl Γ) (Finset.Subset.refl Δ)

private def eqLFreshForbidden (Φ : FOIDDef) (Γ' Δ' Γ₀ Δ₀ : Finset FOFormula)
    (t s : FOTerm) (x y : ObjSym) : Finset ObjSym :=
  Φ.freeObjs ∪ freeObjsFinset Γ' ∪ freeObjsFinset Δ' ∪
    freeObjsFinset Γ₀ ∪ freeObjsFinset Δ₀ ∪ t.freeObjs ∪ s.freeObjs ∪ {x, y}

private theorem not_mem_of_not_mem_eqLFreshForbidden {Φ : FOIDDef}
    {Γ' Δ' Γ₀ Δ₀ : Finset FOFormula} {t s : FOTerm} {x y z : ObjSym}
    (hz : z ∉ eqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y) :
    z ∉ Φ.freeObjs ∧ z ∉ freeObjsFinset Γ' ∧ z ∉ freeObjsFinset Δ' ∧
      z ∉ freeObjsFinset Γ₀ ∧ z ∉ freeObjsFinset Δ₀ := by
  refine ⟨fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_, fun h ↦ hz ?_⟩ <;>
    (unfold eqLFreshForbidden; simp only [Finset.mem_union]; tauto)

private def buildEqLRuleApp (Φ : FOIDDef) (Γ' Δ' Γ₀ Δ₀ : Finset FOFormula)
    (t s : FOTerm) (x y : ObjSym) : RuleApp :=
  let forb := eqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y
  let x' := forb.sup id + 1
  let y' := forb.sup id + 2
  let Γ₀' := substPairFinset Γ₀ x (.var x') y (.var y')
  let Δ₀' := substPairFinset Δ₀ x (.var x') y (.var y')
  let Γ'' := Γ₀'.filter fun ψ ↦ ψ.substPair x' t y' s ∈ Γ'
  let Δ'' := Δ₀'.filter fun ψ ↦ ψ.substPair x' t y' s ∈ Δ'
  have hx' := not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb le_rfl)
  have hy' := not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb (Nat.le_succ 1))
  .eqL Φ (Γ' ∪ Γ'') (Δ' ∪ Δ'') x' y' t s hx'.1 hy'.1

private def buildCaseLRuleApp (Φ : FOIDDef) (Γ Δ : Finset FOFormula)
    (P : PredSym) (hP : P ∈ Φ.defPreds) (us : Fin P.arity → FOTerm) : RuleApp :=
  let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.atom P us).freeObjs
  let base : ℕ := forb.sup id + 1
  let ysOf : DefRule → List ObjSym := fun r ↦ List.ofFn fun j : Fin r.vars.length ↦ base + j.1
  .caseL Φ Γ Δ P hP us ysOf
    (fun _ _ _ ↦ by simp [ysOf])
    (fun r _ _ ↦ List.nodup_ofFn.mpr fun i j hij ↦ Fin.ext (by
      change base + i.1 = base + j.1 at hij; omega))
    (fun r _ _ y hy ↦ by
      rcases List.mem_ofFn.mp hy with ⟨j, rfl⟩
      dsimp only [base]
      rw [Nat.add_assoc]
      exact fresh_sup_add_not_mem forb (Nat.le_add_right 1 j.1))

private def searchStepMatch {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (ξ : ScheduleElem Φ AllowCut) (Γ Δ : Finset FOFormula) : RuleApp :=
  match ξ with
  | .negStep φ =>
    if .neg φ ∈ Γ then .negL Φ Γ Δ φ
    else if .neg φ ∈ Δ then .negR Φ Γ Δ φ
    else idleWk Φ Γ Δ
  | .conjStep φ ψ =>
    if .conj φ ψ ∈ Γ then .conjL Φ Γ Δ φ ψ
    else if .conj φ ψ ∈ Δ then .conjR Φ Γ Δ φ ψ
    else idleWk Φ Γ Δ
  | .disjStep φ ψ =>
    if .disj φ ψ ∈ Γ then .disjL Φ Γ Δ φ ψ
    else if .disj φ ψ ∈ Δ then .disjR Φ Γ Δ φ ψ
    else idleWk Φ Γ Δ
  | .impStep φ ψ =>
    if .imp φ ψ ∈ Γ then .impL Φ Γ Δ φ ψ
    else if .imp φ ψ ∈ Δ then .impR Φ Γ Δ φ ψ
    else idleWk Φ Γ Δ
  | .cutStep φ _ => .cut Φ Γ Δ φ
  | .allStep x φ t =>
    if .all x φ ∈ Γ then .allL Φ Γ Δ x φ t
    else if .all x φ ∈ Δ then
      let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.all x φ).freeObjs
      .allR Φ Γ Δ x (forb.sup id + 1) φ (fresh_sup_add_not_mem forb le_rfl)
    else idleWk Φ Γ Δ
  | .exStep x φ t =>
    if .ex x φ ∈ Γ then
      let forb := Φ.freeObjs ∪ freeObjsFinset Γ ∪ freeObjsFinset Δ ∪ (FOFormula.ex x φ).freeObjs
      .exL Φ Γ Δ x (forb.sup id + 1) φ (fresh_sup_add_not_mem forb le_rfl)
    else if .ex x φ ∈ Δ then .exR Φ Γ Δ x φ t
    else idleWk Φ Γ Δ
  | .eqLStep t s x y _ Γ₀ Δ₀ =>
    if .eq t s ∈ Γ then buildEqLRuleApp Φ Γ Δ Γ₀ Δ₀ t s x y else idleWk Φ Γ Δ
  | .caseStep P hP us =>
    if .atom P us ∈ Γ then buildCaseLRuleApp Φ Γ Δ P hP us else idleWk Φ Γ Δ
  | .defRStep r hr ss hlen =>
    if r.instHead ss ∈ Δ then .defR Φ Γ Δ r hr ss hlen else idleWk Φ Γ Δ

/-- Concrete `RuleApp` selected at a bud $\Phi, \Gamma \vdash \Delta$ for schedule element `ξ`
(`def:search-tree`, `app-completeness.tex` lines 33–146), closing axiom/reflexivity sequents first
and idling via identity `(wk)` when `ξ` has no active match in $\Gamma, \Delta$. -/
noncomputable def searchStepRuleApp {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (ξ : ScheduleElem Φ AllowCut) (Γ Δ : Finset FOFormula) : RuleApp :=
  if hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ then
    .ax Φ Γ Δ hax
  else
    @dite RuleApp (∃ t : FOTerm, .eq t t ∈ Δ) (Classical.propDecidable _)
      (fun heqR ↦ .eqR Φ Γ Δ (Classical.choose heqR))
      (fun _ ↦ searchStepMatch ξ Γ Δ)

private theorem buildEqLRuleApp_conclusion {Φ : FOIDDef} {Γ' Δ' : Finset FOFormula}
    (Γ₀ Δ₀ : Finset FOFormula) {t s : FOTerm} (x y : ObjSym) (heq : .eq t s ∈ Γ') :
    (buildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).conclusion = ⟨Φ, Γ', Δ'⟩ := by
  dsimp only [buildEqLRuleApp, RuleApp.conclusion]
  set forb := eqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y
  obtain ⟨_, hx'Γ, hx'Δ, _, _⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb le_rfl)
  obtain ⟨_, hy'Γ, hy'Δ, _, _⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb (Nat.le_succ 1))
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

/-- The conclusion of `searchStepRuleApp ξ Γ Δ` is always `⟨Φ, Γ, Δ⟩`. -/
@[simp]
theorem searchStepRuleApp_conclusion {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (ξ : ScheduleElem Φ AllowCut) (Γ Δ : Finset FOFormula) :
    (searchStepRuleApp ξ Γ Δ).conclusion = ⟨Φ, Γ, Δ⟩ := by
  unfold searchStepRuleApp
  by_cases hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ
  · rw [dite_pos_eq hax]; rfl
  · rw [dite_neg_eq hax]
    by_cases heqR : ∃ t : FOTerm, .eq t t ∈ Δ
    · rw [dite_pos_eq heqR]
      exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem (Classical.choose_spec heqR))
    · rw [dite_neg_eq heqR]
      cases ξ with
      | cutStep _ _ => rfl
      | eqLStep _ _ _ _ _ _ _ =>
        dsimp only [searchStepMatch]; split_ifs with h1
        · exact buildEqLRuleApp_conclusion _ _ _ _ h1
        · rfl
      | caseStep _ _ _ =>
        dsimp only [searchStepMatch]; split_ifs with h1
        · dsimp only [buildCaseLRuleApp, RuleApp.conclusion]
          exact FOIDSequent.ext rfl (Finset.insert_eq_of_mem h1) rfl
        · rfl
      | defRStep _ _ _ _ =>
        dsimp only [searchStepMatch]; split_ifs with h1
        · exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem h1)
        · rfl
      | negStep _ | conjStep _ _ | disjStep _ _ | impStep _ _ | allStep _ _ _ | exStep _ _ _ =>
        dsimp only [searchStepMatch]; split_ifs with h1 h2
        · exact FOIDSequent.ext rfl (Finset.insert_eq_of_mem h1) rfl
        · exact FOIDSequent.ext rfl rfl (Finset.insert_eq_of_mem h2)
        · rfl

private theorem buildEqLRuleApp_subset_and_passive {Φ : FOIDDef} {Γ' Δ' : Finset FOFormula}
    (Γ₀ Δ₀ : Finset FOFormula) {t s : FOTerm} (x y : ObjSym) (heq : .eq t s ∈ Γ')
    {tag : PremTag} {S' : FOIDSequent}
    (hp : (buildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).premSequent tag = some S') :
    (S'.defn = Φ ∧ Γ' ⊆ S'.lhs ∧ Δ' ⊆ S'.rhs) ∧
      ∀ τ ∈ Γ' ∪ Δ', (buildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).stepTrace tag τ τ := by
  cases tag with
  | unary =>
    dsimp only [buildEqLRuleApp, RuleApp.premSequent] at hp
    injection hp with hS'
    set forb := eqLFreshForbidden Φ Γ' Δ' Γ₀ Δ₀ t s x y
    let x' := forb.sup id + 1
    let y' := forb.sup id + 2
    let Γ'' := (substPairFinset Γ₀ x (.var x') y (.var y')).filter
      fun ψ ↦ ψ.substPair x' t y' s ∈ Γ'
    let Δ'' := (substPairFinset Δ₀ x (.var x') y (.var y')).filter
      fun ψ ↦ ψ.substPair x' t y' s ∈ Δ'
    obtain ⟨_, hx'Γ, hx'Δ, _, _⟩ :=
      not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb le_rfl)
    obtain ⟨_, hy'Γ, hy'Δ, _, _⟩ :=
      not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb (Nat.le_succ 1))
    have hsubΓ : Γ' ⊆ substPairFinset (Γ' ∪ Γ'') x' s y' t :=
      fun χ hχ ↦ mem_substPairFinset.mpr ⟨χ, Finset.mem_union_left _ hχ,
        substPair_of_not_mem_freeObjs (fun hm ↦ hx'Γ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))
          (fun hm ↦ hy'Γ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)) s t⟩
    have hsubΔ : Δ' ⊆ substPairFinset (Δ' ∪ Δ'') x' s y' t :=
      fun χ hχ ↦ mem_substPairFinset.mpr ⟨χ, Finset.mem_union_left _ hχ,
        substPair_of_not_mem_freeObjs (fun hm ↦ hx'Δ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩))
          (fun hm ↦ hy'Δ (mem_freeObjsFinset.mpr ⟨χ, hχ, hm⟩)) s t⟩
    subst hS'
    refine ⟨⟨rfl, hsubΓ, hsubΔ⟩, fun τ hτ ↦ ?_⟩
    have hconc := buildEqLRuleApp_conclusion (Φ := Φ) (Δ' := Δ') Γ₀ Δ₀ x y heq
    dsimp only [buildEqLRuleApp, RuleApp.stepTrace]
    have hx'τ : x' ∉ τ.freeObjs :=
      (Finset.mem_union.mp hτ).elim (fun hΓ hm ↦ hx'Γ (mem_freeObjsFinset.mpr ⟨τ, hΓ, hm⟩))
        (fun hΔ hm ↦ hx'Δ (mem_freeObjsFinset.mpr ⟨τ, hΔ, hm⟩))
    have hy'τ : y' ∉ τ.freeObjs :=
      (Finset.mem_union.mp hτ).elim (fun hΓ hm ↦ hy'Γ (mem_freeObjsFinset.mpr ⟨τ, hΓ, hm⟩))
        (fun hΔ hm ↦ hy'Δ (mem_freeObjsFinset.mpr ⟨τ, hΔ, hm⟩))
    refine ⟨?_, ?_, τ, x', y', (substPair_of_not_mem_freeObjs hx'τ hy'τ t s).symm,
      (substPair_of_not_mem_freeObjs hx'τ hy'τ s t).symm⟩
    · have h1 : (buildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).conclusion.lhs = Γ' :=
        congrArg FOIDSequent.lhs hconc
      have h2 : (buildEqLRuleApp Φ Γ' Δ' Γ₀ Δ₀ t s x y).conclusion.rhs = Δ' :=
        congrArg FOIDSequent.rhs hconc
      dsimp only [buildEqLRuleApp, RuleApp.conclusion] at h1 h2
      rwa [h1, h2]
    · exact (Finset.mem_union.mp hτ).elim (fun hΓ ↦ Finset.mem_union_left _ (hsubΓ hΓ))
        (fun hΔ ↦ Finset.mem_union_right _ (hsubΔ hΔ))
  | _ => cases hp

/-- Every premise of `searchStepRuleApp ξ Γ Δ` preserves `Φ`, monotonically enlarges `Γ` and `Δ`,
and admits passive identity trace steps `τ ↦ τ` for all `τ ∈ Γ ∪ Δ`
(`app-completeness.tex` lines 154–156). -/
theorem searchStepRuleApp_prem_props {Φ : FOIDDef} {AllowCut : FOFormula → Prop}
    (ξ : ScheduleElem Φ AllowCut) (Γ Δ : Finset FOFormula) {tag : PremTag} {S' : FOIDSequent}
    (hp : (searchStepRuleApp ξ Γ Δ).premSequent tag = some S') :
    (S'.defn = Φ ∧ Γ ⊆ S'.lhs ∧ Δ ⊆ S'.rhs) ∧
      ∀ τ ∈ Γ ∪ Δ, (searchStepRuleApp ξ Γ Δ).stepTrace tag τ τ := by
  unfold searchStepRuleApp at hp ⊢
  by_cases hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ
  · rw [dite_pos_eq hax] at hp; cases tag <;> cases hp
  · rw [dite_neg_eq hax] at hp ⊢
    by_cases heqR : ∃ t : FOTerm, .eq t t ∈ Δ
    · rw [dite_pos_eq heqR] at hp; cases tag <;> cases hp
    · rw [dite_neg_eq heqR] at hp ⊢
      cases ξ with
      | cutStep φ _ =>
        dsimp only [searchStepMatch] at hp ⊢
        cases tag with
        | left =>
          injection hp with hS'; subst hS'
          exact ⟨⟨rfl, Finset.Subset.refl _, Finset.subset_insert _ _⟩, fun τ hτ ↦ ⟨hτ, rfl⟩⟩
        | right =>
          injection hp with hS'; subst hS'
          exact ⟨⟨rfl, Finset.subset_insert _ _, Finset.Subset.refl _⟩, fun τ hτ ↦ ⟨hτ, rfl⟩⟩
        | _ => cases hp
      | eqLStep t s x y _ Γ₀ Δ₀ =>
        dsimp only [searchStepMatch] at hp ⊢
        split_ifs at hp ⊢ with h1
        · exact buildEqLRuleApp_subset_and_passive Γ₀ Δ₀ x y h1 hp
        · cases tag with
          | unary =>
            injection hp with hS'; subst hS'
            exact ⟨⟨rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩, fun τ hτ ↦ ⟨hτ, hτ, rfl⟩⟩
          | _ => cases hp
      | caseStep P hP us =>
        dsimp only [searchStepMatch] at hp ⊢
        split_ifs at hp ⊢ with h1
        · cases tag with
          | caseRule r =>
            dsimp only [buildCaseLRuleApp, RuleApp.premSequent] at hp
            split_ifs at hp with hr
            injection hp with hS'
            have hsubΓ : Γ ⊆ S'.lhs := by
              rw [← hS']
              exact fun χ hχ ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hχ)
            subst hS'
            refine ⟨⟨rfl, hsubΓ, Finset.Subset.refl _⟩, fun τ hτ ↦ ⟨hr, ?_, ?_, Or.inr ⟨hτ, rfl⟩⟩⟩
            · exact (Finset.mem_union.mp hτ).elim
                (fun hΓ ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem hΓ))
                (fun hΔ ↦ Finset.mem_union_right _ hΔ)
            · exact (Finset.mem_union.mp hτ).elim
                (fun hΓ ↦ Finset.mem_union_left _ (hsubΓ hΓ))
                (fun hΔ ↦ Finset.mem_union_right _ hΔ)
          | _ => cases hp
        · cases tag with
          | unary =>
            injection hp with hS'; subst hS'
            exact ⟨⟨rfl, Finset.Subset.refl _, Finset.Subset.refl _⟩, fun τ hτ ↦ ⟨hτ, hτ, rfl⟩⟩
          | _ => cases hp
      | defRStep _ _ _ _ =>
        dsimp only [searchStepMatch, idleWk] at hp ⊢
        split_ifs at hp ⊢ with h1 <;>
          cases tag <;> cases hp <;> refine ⟨⟨rfl, ?_, ?_⟩, fun τ hτ ↦ ?_⟩
        all_goals
          first
          | exact Finset.Subset.refl _
          | exact Finset.subset_insert _ _
          | exact ⟨hτ, hτ, rfl⟩
          | (dsimp only [RuleApp.stepTrace]; refine ⟨?_, ?_, Or.inr ⟨hτ, rfl⟩⟩ <;>
              exact (Finset.mem_union.mp hτ).elim (fun hΓ ↦ by simp [hΓ]) (fun hΔ ↦ by simp [hΔ]))
      | negStep _ | conjStep _ _ | disjStep _ _ | impStep _ _ | allStep _ _ _ | exStep _ _ _ =>
        dsimp only [searchStepMatch, idleWk] at hp ⊢
        split_ifs at hp ⊢ with h1 h2 <;>
          cases tag <;> cases hp <;> refine ⟨⟨rfl, ?_, ?_⟩, fun τ hτ ↦ ?_⟩
        all_goals
          first
          | exact Finset.Subset.refl _
          | exact Finset.subset_insert _ _
          | exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
          | exact ⟨hτ, hτ, rfl⟩
          | (dsimp only [RuleApp.stepTrace]; refine ⟨?_, ?_, Or.inr ⟨hτ, rfl⟩⟩ <;>
              exact (Finset.mem_union.mp hτ).elim (fun hΓ ↦ by simp [hΓ]) (fun hΔ ↦ by simp [hΔ]))

/-- Recursive context computation along a reverse premise-tag path `p` from the root sequent `S`
under schedule `sched`. -/
noncomputable def searchPathCtx (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    List PremTag → Option (Finset FOFormula × Finset FOFormula)
  | [] => some (S.lhs, S.rhs)
  | tag :: p =>
    match searchPathCtx S sched p with
    | none => none
    | some (Γ, Δ) =>
      match (searchStepRuleApp (sched p.length) Γ Δ).premSequent tag with
      | none => none
      | some S' => some (S'.lhs, S'.rhs)

/-- Node type of the limit search tree $\mathcal{D}_\omega$, consisting of valid premise-tag paths
from the root. -/
abbrev SearchNode (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) : Type :=
  { p : List PremTag // (searchPathCtx S sched p).isSome }

/-- Node type of the $k$-th finite search-tree approximation $\mathcal{D}_k$, restricting
`SearchNode` to paths of length $\le k$. -/
abbrev SearchApproxNode (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) (k : ℕ) : Type :=
  { n : SearchNode S AllowCut sched // n.1.length ≤ k }

private noncomputable def searchNodeCtx {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (n : SearchNode S AllowCut sched) :
    Finset FOFormula × Finset FOFormula :=
  (searchPathCtx S sched n.1).get n.2

private theorem searchPathCtx_eq_some {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (n : SearchNode S AllowCut sched) :
    searchPathCtx S sched n.1 = some (searchNodeCtx n) :=
  (Option.some_get n.2).symm

/-- The exhaustive limit search tree $\mathcal{D}_\omega$ for `S` along `sched`
(`def:search-tree`, `app-completeness.tex` lines 26–152). -/
noncomputable def searchTree (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    InfDerivation (SearchNode S AllowCut sched) where
  edgeTag n m :=
    match m.1 with
    | [] => none
    | tag :: p => if p = n.1 then some tag else none
  root := ⟨[], rfl⟩
  label n := ⟨S.defn, (searchNodeCtx n).1, (searchNodeCtx n).2⟩
  ruleApp n := some (searchStepRuleApp (sched n.1.length) (searchNodeCtx n).1 (searchNodeCtx n).2)
  valid_step n app happ := by
    injection happ with happ'; subst happ'
    refine ⟨searchStepRuleApp_conclusion _ _ _, ?_, ?_⟩
    · intro m tag htag
      rcases m with ⟨_ | ⟨tag', p⟩, hm⟩
      · cases htag
      · dsimp only at htag
        split_ifs at htag with hp_eq
        injection htag with htag_eq; subst hp_eq htag_eq
        have hctx : searchPathCtx S sched (tag' :: n.1) = some (searchNodeCtx ⟨tag' :: n.1, hm⟩) :=
          searchPathCtx_eq_some ⟨tag' :: n.1, hm⟩
        dsimp only [searchPathCtx] at hctx
        rw [searchPathCtx_eq_some n] at hctx
        dsimp only at hctx ⊢
        cases hprem :
            (searchStepRuleApp (sched n.1.length) (searchNodeCtx n).1 (searchNodeCtx n).2)
              |>.premSequent tag' with
        | none => rw [hprem] at hctx; cases hctx
        | some S' =>
          rw [hprem] at hctx
          injection hctx with hpair
          have hdef := (searchStepRuleApp_prem_props _ _ _ hprem).1.1
          exact Option.some.injEq _ _ |>.mpr
            (FOIDSequent.ext hdef (congrArg Prod.fst hpair) (congrArg Prod.snd hpair))
    · intro tag S' hprem
      have hsome : (searchPathCtx S sched (tag :: n.1)).isSome := by
        dsimp only [searchPathCtx]
        rw [searchPathCtx_eq_some n]
        dsimp only
        rw [hprem]
        rfl
      exact ⟨⟨tag :: n.1, hsome⟩, by simp⟩
  bud_no_child _ h := by cases h

/-- The $k$-th finite search-tree approximation $\mathcal{D}_k$ (`def:search-tree`,
`app-completeness.tex` lines 31–48), whose nodes at depth $k$ are unexpanded buds. -/
noncomputable def searchApprox (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) (k : ℕ) :
    InfDerivation (SearchApproxNode S AllowCut sched k) where
  edgeTag n m := (searchTree S AllowCut sched).edgeTag n.1 m.1
  root := ⟨(searchTree S AllowCut sched).root, Nat.zero_le k⟩
  label n := (searchTree S AllowCut sched).label n.1
  ruleApp n := if n.1.1.length < k then (searchTree S AllowCut sched).ruleApp n.1 else none
  valid_step n app happ := by
    split_ifs at happ with hlt
    obtain ⟨hc, hp, hex⟩ := (searchTree S AllowCut sched).valid_step n.1 app happ
    refine ⟨hc, fun m tag htag ↦ hp m.1 tag htag, fun tag S' hprem ↦ ?_⟩
    obtain ⟨m, htag⟩ := hex tag S' hprem
    have hlen : m.1.length ≤ k := by
      rcases m with ⟨_ | ⟨t, p⟩, hm⟩
      · cases htag
      · dsimp only [searchTree] at htag
        split_ifs at htag with hp_eq
        subst hp_eq
        exact Nat.succ_le_of_lt hlt
    exact ⟨⟨m, hlen⟩, htag⟩
  bud_no_child n hnone m := by
    split_ifs at hnone with hlt
    · exact (searchTree S AllowCut sched).bud_no_child n.1 hnone m.1
    · have hge : k ≤ n.1.1.length := Nat.le_of_not_lt hlt
      rcases m with ⟨⟨_ | ⟨tag, p⟩, hm⟩, hmlen⟩
      · rfl
      · dsimp only [searchTree]
        split_ifs with hp_eq
        · subst hp_eq; exfalso; dsimp at hmlen; omega
        · rfl

/-- Stage $0$ approximation $\mathcal{D}_0$ has root label `S` and its root is an unexpanded bud. -/
theorem searchApprox_zero_spec (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    (searchApprox S AllowCut sched 0).label (searchApprox S AllowCut sched 0).root = S ∧
      (searchApprox S AllowCut sched 0).IsBud (searchApprox S AllowCut sched 0).root :=
  ⟨FOIDSequent.ext rfl rfl rfl, by simp [InfDerivation.IsBud, InfDerivation.rule, searchApprox]⟩

/-- Inclusion map of nodes from $\mathcal{D}_k$ into $\mathcal{D}_{k+1}$. -/
def searchApproxStepIncl {S : FOIDSequent} {AllowCut : FOFormula → Prop}
    {sched : ℕ → ScheduleElem S.defn AllowCut} (k : ℕ)
    (n : SearchApproxNode S AllowCut sched k) :
    SearchApproxNode S AllowCut sched (k + 1) :=
  ⟨n.1, Nat.le_succ_of_le n.2⟩

/-- For every $k \in \mathbb{N}$, $\mathcal{D}_{k+1}$ extends $\mathcal{D}_k$
(`def:search-tree`, `app-completeness.tex` line 28). -/
theorem searchApprox_extends_succ (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) (k : ℕ) :
    (searchApprox S AllowCut sched (k + 1)).Extends
      (searchApprox S AllowCut sched k) (searchApproxStepIncl k) where
  incl_injective a b h := Subtype.ext (by
    change (searchApproxStepIncl k a).1 = (searchApproxStepIncl k b).1
    rw [h])
  edgeTag_eq _ _ := rfl
  root_eq :=
    (rfl : (searchApprox S AllowCut sched (k + 1)).root =
      searchApproxStepIncl k (searchApprox S AllowCut sched k).root)
  label_eq _ := rfl
  ruleApp_eq n app h := by
    dsimp only [searchApprox, searchApproxStepIncl] at h ⊢
    split_ifs at h with hlt
    rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Nat.lt_succ_of_lt hlt))]
    exact h

/-- Limit search tree $\mathcal{D}_\omega$ extends every finite approximation $\mathcal{D}_k$. -/
theorem searchTree_extends_approx (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) (k : ℕ) :
    (searchTree S AllowCut sched).Extends (searchApprox S AllowCut sched k) Subtype.val where
  incl_injective := Subtype.val_injective
  edgeTag_eq _ _ := rfl
  root_eq :=
    (rfl : (searchTree S AllowCut sched).root = (searchApprox S AllowCut sched k).root.1)
  label_eq _ := rfl
  ruleApp_eq n app h := by
    dsimp only [searchApprox] at h
    split_ifs at h with hlt
    exact h

/-- The root of `searchTree S AllowCut sched` is labeled with `S`. -/
@[simp]
theorem searchTree_root_label (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    (searchTree S AllowCut sched).label (searchTree S AllowCut sched).root = S := by
  cases S; rfl

/-- `searchTree S AllowCut sched` has no buds, hence is always an
$\mathrm{SC}_{\mathrm{FO(ID)}}^\infty$-pre-proof (`app-completeness.tex` line 156). -/
theorem searchTree_isPreProof (S : FOIDSequent) (AllowCut : FOFormula → Prop)
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    (searchTree S AllowCut sched).IsPreProof := by
  cases S; intro n
  simp [InfDerivation.rule, searchTree]

private theorem searchStepRuleApp_cut_inv {Φ Φ' : FOIDDef} {AllowCut : FOFormula → Prop}
    {ξ : ScheduleElem Φ AllowCut} {Γ Δ Γ' Δ' : Finset FOFormula} {φ : FOFormula}
    (h : searchStepRuleApp ξ Γ Δ = .cut Φ' Γ' Δ' φ) : AllowCut φ := by
  unfold searchStepRuleApp at h
  by_cases hax : (Γ ∩ Δ).Nonempty ∨ .bot ∈ Γ ∨ .top ∈ Δ
  · rw [dite_pos_eq hax] at h; cases h
  · rw [dite_neg_eq hax] at h
    by_cases heqR : ∃ t : FOTerm, .eq t t ∈ Δ
    · rw [dite_pos_eq heqR] at h; cases h
    · rw [dite_neg_eq heqR] at h
      cases ξ with
      | cutStep ψ hψ =>
        dsimp only [searchStepMatch] at h
        injection h with _ _ _ hφ
        exact hφ ▸ hψ
      | eqLStep _ _ _ _ _ _ _ =>
        dsimp only [searchStepMatch] at h; split_ifs at h <;>
          first | (dsimp [idleWk] at h; cases h) | (dsimp [buildEqLRuleApp] at h; cases h)
      | caseStep _ _ _ =>
        dsimp only [searchStepMatch] at h; split_ifs at h <;>
          first | (dsimp [idleWk] at h; cases h) | (dsimp [buildCaseLRuleApp] at h; cases h)
      | _ => dsimp only [searchStepMatch, idleWk] at h; split_ifs at h

/-- When `AllowCut` rejects every formula, `searchTree S AllowCut sched` is cut-free. -/
theorem searchTree_isCutFree (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    (hno : ∀ φ : FOFormula, ¬ AllowCut φ) (sched : ℕ → ScheduleElem S.defn AllowCut) :
    (searchTree S AllowCut sched).IsCutFree := by
  intro n hcut
  change (searchTree S AllowCut sched).rule n = some .cut at hcut
  dsimp only [InfDerivation.rule, searchTree, Option.map_some] at hcut
  injection hcut with hrule
  generalize happ : searchStepRuleApp (sched n.1.length) (searchNodeCtx n).1 (searchNodeCtx n).2 =
    app at hrule
  cases app <;> try (cases hrule; done)
  exact hno _ (searchStepRuleApp_cut_inv happ)

/-- When `AllowCut` implies `S.defn.IsElementaryCutFormula`, `searchTree S AllowCut sched` is an
elementary-cut derivation for `S.defn`. -/
theorem searchTree_isECDerivation (S : FOIDSequent) {AllowCut : FOFormula → Prop}
    (hec : ∀ φ : FOFormula, AllowCut φ → S.defn.IsElementaryCutFormula φ)
    (sched : ℕ → ScheduleElem S.defn AllowCut) :
    (searchTree S AllowCut sched).IsECDerivation S.defn := by
  intro n Φ' Γ Δ φ happ
  change (searchTree S AllowCut sched).ruleApp n = some (.cut Φ' Γ Δ φ) at happ
  dsimp only [searchTree] at happ
  injection happ with hcut
  exact hec φ (searchStepRuleApp_cut_inv hcut)

/-! ### Section 4: Infinite Branches, Limit Contexts, Traces, and Saturation -/

/-- An infinite branch $\pi$ in a derivation $\mathcal{D}$ is untraceable if no tail of $\pi$
admits an infinitely progressing trace (`completeness.tex` lines 17–18,
`app-completeness.tex` lines 159–160). -/
def IsUntraceableBranch {Node : Type*} (D : InfDerivation Node) (π : ℕ → Node) : Prop :=
  D.IsInfBranch π ∧
    ¬ ∃ (k : ℕ) (τ : ℕ → FOFormula),
        D.IsInfinitelyProgressingTrace (fun i ↦ π (k + i)) τ

@[simp]
theorem isUntraceableBranch_iff {Node : Type*} (D : InfDerivation Node) (π : ℕ → Node) :
    IsUntraceableBranch D π ↔
      D.IsInfBranch π ∧
        ¬ ∃ (k : ℕ) (τ : ℕ → FOFormula),
            D.IsInfinitelyProgressingTrace (fun i ↦ π (k + i)) τ := by rfl

/-- Any derivation failing the trace condition possesses an untraceable infinite branch. -/
theorem exists_untraceableBranch_of_not_hasTraceCondition {Node : Type*}
    {D : InfDerivation Node} (hnot : ¬ D.HasTraceCondition) :
    ∃ π : ℕ → Node, IsUntraceableBranch D π := by
  unfold InfDerivation.HasTraceCondition at hnot
  push Not at hnot
  rcases hnot with ⟨π, hbr, hno⟩
  exact ⟨π, hbr, fun ⟨k, τ, htr⟩ ↦ hno k τ htr⟩

section BranchTheory

variable {S : FOIDSequent} {AllowCut : FOFormula → Prop}
  {sched : ℕ → ScheduleElem S.defn AllowCut}

/-- Antecedent context $\Gamma_i$ at depth $i$ along a sequence of search-tree nodes. -/
noncomputable def branchLhs (π : ℕ → SearchNode S AllowCut sched) (i : ℕ) : Finset FOFormula :=
  ((searchTree S AllowCut sched).label (π i)).lhs

/-- Succedent context $\Delta_i$ at depth $i$ along a sequence of search-tree nodes. -/
noncomputable def branchRhs (π : ℕ → SearchNode S AllowCut sched) (i : ℕ) : Finset FOFormula :=
  ((searchTree S AllowCut sched).label (π i)).rhs

/-- Antecedent $\Gamma_\omega = \bigcup_{i \in \mathbb{N}} \Gamma_i$ of the limit sequent along
$\pi$ (`app-completeness.tex` line 162). -/
noncomputable def limitLhs (π : ℕ → SearchNode S AllowCut sched) : Set FOFormula :=
  ⋃ i : ℕ, (branchLhs π i : Set FOFormula)

/-- Succedent $\Delta_\omega = \bigcup_{i \in \mathbb{N}} \Delta_i$ of the limit sequent along
$\pi$ (`app-completeness.tex` line 162). -/
noncomputable def limitRhs (π : ℕ → SearchNode S AllowCut sched) : Set FOFormula :=
  ⋃ i : ℕ, (branchRhs π i : Set FOFormula)

@[simp]
theorem mem_limitLhs_iff (π : ℕ → SearchNode S AllowCut sched) (φ : FOFormula) :
    φ ∈ limitLhs π ↔ ∃ i : ℕ, φ ∈ branchLhs π i :=
  Set.mem_iUnion

@[simp]
theorem mem_limitRhs_iff (π : ℕ → SearchNode S AllowCut sched) (φ : FOFormula) :
    φ ∈ limitRhs π ↔ ∃ i : ℕ, φ ∈ branchRhs π i :=
  Set.mem_iUnion

theorem branch_label_eq (π : ℕ → SearchNode S AllowCut sched) (i : ℕ) :
    (searchTree S AllowCut sched).label (π i) = ⟨S.defn, branchLhs π i, branchRhs π i⟩ := by
  rfl

variable {π : ℕ → SearchNode S AllowCut sched}

/-- Every node $\pi_i$ along an infinite branch of `searchTree` sits at path depth $i$. -/
theorem branch_depth_eq (hbr : (searchTree S AllowCut sched).IsInfBranch π) (i : ℕ) :
    (π i).1.length = i := by
  induction i with
  | zero => rw [hbr.1]; rfl
  | succ i ih =>
    obtain ⟨tag, htag⟩ := Option.isSome_iff_exists.mp (hbr.2 i)
    rcases hp : π (i + 1) with ⟨_ | ⟨t, p⟩, hm⟩
    · rw [hp] at htag; cases htag
    · rw [hp] at htag; dsimp only [searchTree] at htag
      split_ifs at htag with hp_eq
      rw [List.length_cons, hp_eq, ih]

/-- Explicit characterization of the transition $\pi_i \to \pi_{i+1}$ along any infinite branch of
`searchTree`. -/
theorem branch_step_app_and_tag (hbr : (searchTree S AllowCut sched).IsInfBranch π) (i : ℕ) :
    let app := searchStepRuleApp (sched i) (branchLhs π i) (branchRhs π i)
    (searchTree S AllowCut sched).ruleApp (π i) = some app ∧
      ∃ tag : PremTag,
        (searchTree S AllowCut sched).edgeTag (π i) (π (i + 1)) = some tag ∧
        app.premSequent tag = some ⟨S.defn, branchLhs π (i + 1), branchRhs π (i + 1)⟩ := by
  have hlen := branch_depth_eq hbr i
  have happ : (searchTree S AllowCut sched).ruleApp (π i) =
      some (searchStepRuleApp (sched i) (branchLhs π i) (branchRhs π i)) := by
    dsimp only [searchTree, branchLhs, branchRhs]
    rw [hlen]
  obtain ⟨tag, htag⟩ := Option.isSome_iff_exists.mp (hbr.2 i)
  obtain ⟨_, hprem, _⟩ := (searchTree S AllowCut sched).valid_step (π i) _ happ
  exact ⟨happ, tag, htag, hprem (π (i + 1)) tag htag⟩

@[simp]
theorem branchLhs_zero (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    branchLhs π 0 = S.lhs := by
  rw [branchLhs, hbr.1]; rfl

@[simp]
theorem branchRhs_zero (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    branchRhs π 0 = S.rhs := by
  rw [branchRhs, hbr.1]; rfl

theorem lhs_subset_limitLhs (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    (S.lhs : Set FOFormula) ⊆ limitLhs π := fun φ hφ ↦
  (mem_limitLhs_iff π φ).mpr ⟨0, by rwa [branchLhs_zero hbr]⟩

theorem rhs_subset_limitRhs (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    (S.rhs : Set FOFormula) ⊆ limitRhs π := fun φ hφ ↦
  (mem_limitRhs_iff π φ).mpr ⟨0, by rwa [branchRhs_zero hbr]⟩

/-- Antecedent and succedent contexts grow monotonically along any infinite branch of `searchTree`,
and every formula in $\Gamma_i \cup \Delta_i$ has a passive trace step $\tau \mapsto \tau$. -/
theorem branch_step_mono_and_passive (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    (i : ℕ) :
    branchLhs π i ⊆ branchLhs π (i + 1) ∧
    branchRhs π i ⊆ branchRhs π (i + 1) ∧
    ∀ τ ∈ branchLhs π i ∪ branchRhs π i,
      (searchTree S AllowCut sched).IsEdgeTrace (π i) (π (i + 1)) τ τ := by
  obtain ⟨happ, tag, htag, hprem⟩ := branch_step_app_and_tag hbr i
  obtain ⟨⟨_, hsubΓ, hsubΔ⟩, hpass⟩ := searchStepRuleApp_prem_props _ _ _ hprem
  exact ⟨hsubΓ, hsubΔ, fun τ hτ ↦ ⟨_, tag, happ, htag, hpass τ hτ⟩⟩

theorem branchLhs_mono (hbr : (searchTree S AllowCut sched).IsInfBranch π) {i j : ℕ}
    (hij : i ≤ j) : branchLhs π i ⊆ branchLhs π j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (branch_step_mono_and_passive hbr _).1

theorem branchRhs_mono (hbr : (searchTree S AllowCut sched).IsInfBranch π) {i j : ℕ}
    (hij : i ≤ j) : branchRhs π i ⊆ branchRhs π j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (branch_step_mono_and_passive hbr _).2.1

/-- Along any infinite branch of `searchTree`, no stage triggers `(ax)` or `(=R)`. -/
theorem branch_not_ax_or_eqR (hbr : (searchTree S AllowCut sched).IsInfBranch π) (i : ℕ) :
    ¬ ((branchLhs π i ∩ branchRhs π i).Nonempty ∨
        .bot ∈ branchLhs π i ∨ .top ∈ branchRhs π i) ∧
      ¬ ∃ t : FOTerm, .eq t t ∈ branchRhs π i := by
  obtain ⟨_, tag, _, hprem⟩ := branch_step_app_and_tag hbr i
  unfold searchStepRuleApp at hprem
  constructor
  · intro hax
    rw [dite_pos_eq hax] at hprem
    cases tag <;> cases hprem
  · intro heqR
    by_cases hax : (branchLhs π i ∩ branchRhs π i).Nonempty ∨
        .bot ∈ branchLhs π i ∨ .top ∈ branchRhs π i
    · rw [dite_pos_eq hax] at hprem
      cases tag <;> cases hprem
    · rw [dite_neg_eq hax, dite_pos_eq heqR] at hprem
      cases tag <;> cases hprem

theorem branch_disjoint (hbr : (searchTree S AllowCut sched).IsInfBranch π) (i : ℕ) :
    Disjoint (branchLhs π i) (branchRhs π i) :=
  Finset.disjoint_iff_inter_eq_empty.mpr <|
    Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ (branch_not_ax_or_eqR hbr i).1 (Or.inl hne)

theorem limit_disjoint (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    Disjoint (limitLhs π) (limitRhs π) := by
  rw [Set.disjoint_left]
  intro φ hL hR
  rcases (mem_limitLhs_iff π φ).mp hL with ⟨i, hi⟩
  rcases (mem_limitRhs_iff π φ).mp hR with ⟨j, hj⟩
  exact Finset.disjoint_left.mp (branch_disjoint hbr (max i j))
    (branchLhs_mono hbr (le_max_left i j) hi)
    (branchRhs_mono hbr (le_max_right i j) hj)

theorem bot_not_mem_limitLhs (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    FOFormula.bot ∉ limitLhs π := by
  rintro ⟨_, ⟨i, rfl⟩, hbot⟩
  exact (branch_not_ax_or_eqR hbr i).1 (Or.inr (Or.inl hbot))

theorem top_not_mem_limitRhs (hbr : (searchTree S AllowCut sched).IsInfBranch π) :
    FOFormula.top ∉ limitRhs π := by
  rintro ⟨_, ⟨i, rfl⟩, htop⟩
  exact (branch_not_ax_or_eqR hbr i).1 (Or.inr (Or.inr htop))

theorem eq_self_not_mem_limitRhs (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    (t : FOTerm) : FOFormula.eq t t ∉ limitRhs π := by
  rintro ⟨_, ⟨i, rfl⟩, heq⟩
  exact (branch_not_ax_or_eqR hbr i).2 ⟨t, heq⟩

private theorem searchStepRuleApp_eq_of_branch
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) (i : ℕ) :
    searchStepRuleApp (sched i) (branchLhs π i) (branchRhs π i) =
      searchStepMatch (sched i) (branchLhs π i) (branchRhs π i) := by
  obtain ⟨hax, heqR⟩ := branch_not_ax_or_eqR hbr i
  unfold searchStepRuleApp
  rw [dite_neg_eq hax, dite_neg_eq heqR]

private theorem branch_step_match (hbr : (searchTree S AllowCut sched).IsInfBranch π) (r : ℕ) :
    let app := searchStepMatch (sched r) (branchLhs π r) (branchRhs π r)
    (searchTree S AllowCut sched).ruleApp (π r) = some app ∧
      ∃ tag : PremTag,
        (searchTree S AllowCut sched).edgeTag (π r) (π (r + 1)) = some tag ∧
        app.premSequent tag = some ⟨S.defn, branchLhs π (r + 1), branchRhs π (r + 1)⟩ := by
  simpa only [searchStepRuleApp_eq_of_branch hbr r] using branch_step_app_and_tag hbr r

private theorem branch_step_of_app_eq (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {app : RuleApp}
    (heq : searchStepMatch (sched r) (branchLhs π r) (branchRhs π r) = app) :
    (searchTree S AllowCut sched).ruleApp (π r) = some app ∧
      ∃ tag : PremTag,
        (searchTree S AllowCut sched).edgeTag (π r) (π (r + 1)) = some tag ∧
        app.premSequent tag = some ⟨S.defn, branchLhs π (r + 1), branchRhs π (r + 1)⟩ := by
  simpa only [heq] using branch_step_match hbr r

private theorem match_eq_of_sched {r : ℕ} {ξ : ScheduleElem S.defn AllowCut}
    (hsched : sched r = ξ) :
    searchStepMatch (sched r) (branchLhs π r) (branchRhs π r) =
      searchStepMatch ξ (branchLhs π r) (branchRhs π r) :=
  congrArg (fun e ↦ searchStepMatch e (branchLhs π r) (branchRhs π r)) hsched

private theorem ite1_left {α : Type*} {P : Prop} [Decidable P]
    (hP : P) (a b : α) : (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hP)

private theorem ite2_left {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : P) (a b c : α) : (if P then a else if Q then b else c) = a :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hP)

private theorem ite2_right {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (hnotP : ¬ P) (hQ : Q) (a b c : α) : (if P then a else if Q then b else c) = b := by
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotP h),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hQ)]

private theorem branch_step_unary (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {app : RuleApp} {Γ' Δ' : Finset FOFormula}
    (heq : searchStepMatch (sched r) (branchLhs π r) (branchRhs π r) = app)
    (hu : app.premSequent .unary = some ⟨S.defn, Γ', Δ'⟩)
    (htags : app.premTags = {.unary}) :
    (searchTree S AllowCut sched).ruleApp (π r) = some app ∧
      (searchTree S AllowCut sched).edgeTag (π r) (π (r + 1)) = some .unary ∧
      branchLhs π (r + 1) = Γ' ∧ branchRhs π (r + 1) = Δ' := by
  obtain ⟨happ, tag, htag, hprem⟩ := branch_step_of_app_eq hbr heq
  have hmem : tag ∈ app.premTags :=
    (RuleApp.premSequent_isSome_iff app tag).mp (by rw [hprem]; rfl)
  rw [htags, Finset.mem_singleton] at hmem
  subst hmem; rw [hu] at hprem; injection hprem with hS
  exact ⟨happ, htag, (FOIDSequent.mk.inj hS).2.1.symm, (FOIDSequent.mk.inj hS).2.2.symm⟩

private theorem branch_step_binary (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {app : RuleApp} {ΓL ΔL ΓR ΔR : Finset FOFormula}
    (heq : searchStepMatch (sched r) (branchLhs π r) (branchRhs π r) = app)
    (hL : app.premSequent .left = some ⟨S.defn, ΓL, ΔL⟩)
    (hR : app.premSequent .right = some ⟨S.defn, ΓR, ΔR⟩)
    (htags : app.premTags = {.left, .right}) :
    (searchTree S AllowCut sched).ruleApp (π r) = some app ∧
      (((searchTree S AllowCut sched).edgeTag (π r) (π (r + 1)) = some .left ∧
          branchLhs π (r + 1) = ΓL ∧ branchRhs π (r + 1) = ΔL) ∨
       ((searchTree S AllowCut sched).edgeTag (π r) (π (r + 1)) = some .right ∧
          branchLhs π (r + 1) = ΓR ∧ branchRhs π (r + 1) = ΔR)) := by
  obtain ⟨happ, tag, htag, hprem⟩ := branch_step_of_app_eq hbr heq
  have hmem : tag ∈ app.premTags :=
    (RuleApp.premSequent_isSome_iff app tag).mp (by rw [hprem]; rfl)
  rw [htags, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rw [hL] at hprem; injection hprem with hS
    exact ⟨happ, Or.inl ⟨htag, (FOIDSequent.mk.inj hS).2.1.symm, (FOIDSequent.mk.inj hS).2.2.symm⟩⟩
  · rw [hR] at hprem; injection hprem with hS
    exact ⟨happ, Or.inr ⟨htag, (FOIDSequent.mk.inj hS).2.1.symm, (FOIDSequent.mk.inj hS).2.2.symm⟩⟩

/-! ### Active Step Lemmas at Stage $r$ Along an Infinite Branch -/

theorem branch_step_cut (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ : FOFormula} {hφ : AllowCut φ} (hsched : sched r = .cutStep φ hφ) :
    φ ∈ branchLhs π (r + 1) ∨ φ ∈ branchRhs π (r + 1) := by
  obtain ⟨_, hLR⟩ := branch_step_binary hbr (match_eq_of_sched hsched) rfl rfl rfl
  exact hLR.elim (fun h ↦ Or.inr (h.2.2 ▸ Finset.mem_insert_self φ _))
    (fun h ↦ Or.inl (h.2.1 ▸ Finset.mem_insert_self φ _))

theorem branch_step_negL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ : FOFormula} (hsched : sched r = .negStep φ) (hmem : .neg φ ∈ branchLhs π r) :
    φ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.neg φ) φ := by
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl
  exact ⟨hΔ ▸ Finset.mem_insert_self φ _, _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_negR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ : FOFormula} (hsched : sched r = .negStep φ) (hmem : .neg φ ∈ branchRhs π r) :
    φ ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.neg φ) φ := by
  have hnotL : .neg φ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, htag, hΓ, _⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl
  exact ⟨hΓ ▸ Finset.mem_insert_self φ _, _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_conjL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .conjStep φ ψ)
    (hmem : .conj φ ψ ∈ branchLhs π r) :
    φ ∈ branchLhs π (r + 1) ∧ ψ ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.conj φ ψ) φ ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.conj φ ψ) ψ := by
  obtain ⟨happ, htag, hΓ, _⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl
  exact ⟨hΓ ▸ Finset.mem_insert_self φ _,
    hΓ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ψ _),
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩,
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩⟩

theorem branch_step_conjR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .conjStep φ ψ)
    (hmem : .conj φ ψ ∈ branchRhs π r) :
    (φ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.conj φ ψ) φ) ∨
    (ψ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.conj φ ψ) ψ) := by
  have hnotL : .conj φ ψ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, hLR⟩ := branch_step_binary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl rfl
  exact hLR.imp
    (fun ⟨htag, _, hΔ⟩ ↦ ⟨hΔ ▸ Finset.mem_insert_self φ _, _, .left, happ, htag,
      by simp [RuleApp.stepTrace]⟩)
    (fun ⟨htag, _, hΔ⟩ ↦ ⟨hΔ ▸ Finset.mem_insert_self ψ _, _, .right, happ, htag,
      by simp [RuleApp.stepTrace]⟩)

theorem branch_step_disjL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .disjStep φ ψ)
    (hmem : .disj φ ψ ∈ branchLhs π r) :
    (φ ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.disj φ ψ) φ) ∨
    (ψ ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.disj φ ψ) ψ) := by
  obtain ⟨happ, hLR⟩ := branch_step_binary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl rfl
  exact hLR.imp
    (fun ⟨htag, hΓ, _⟩ ↦ ⟨hΓ ▸ Finset.mem_insert_self φ _, _, .left, happ, htag,
      by simp [RuleApp.stepTrace]⟩)
    (fun ⟨htag, hΓ, _⟩ ↦ ⟨hΓ ▸ Finset.mem_insert_self ψ _, _, .right, happ, htag,
      by simp [RuleApp.stepTrace]⟩)

theorem branch_step_disjR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .disjStep φ ψ)
    (hmem : .disj φ ψ ∈ branchRhs π r) :
    φ ∈ branchRhs π (r + 1) ∧ ψ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.disj φ ψ) φ ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.disj φ ψ) ψ := by
  have hnotL : .disj φ ψ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl
  exact ⟨hΔ ▸ Finset.mem_insert_self φ _,
    hΔ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ψ _),
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩,
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩⟩

theorem branch_step_impL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .impStep φ ψ)
    (hmem : .imp φ ψ ∈ branchLhs π r) :
    (φ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.imp φ ψ) φ) ∨
    (ψ ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.imp φ ψ) ψ) := by
  obtain ⟨happ, hLR⟩ := branch_step_binary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl rfl
  exact hLR.imp
    (fun ⟨htag, _, hΔ⟩ ↦ ⟨hΔ ▸ Finset.mem_insert_self φ _, _, .left, happ, htag,
      by simp [RuleApp.stepTrace]⟩)
    (fun ⟨htag, hΓ, _⟩ ↦ ⟨hΓ ▸ Finset.mem_insert_self ψ _, _, .right, happ, htag,
      by simp [RuleApp.stepTrace]⟩)

theorem branch_step_impR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {φ ψ : FOFormula} (hsched : sched r = .impStep φ ψ)
    (hmem : .imp φ ψ ∈ branchRhs π r) :
    φ ∈ branchLhs π (r + 1) ∧ ψ ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.imp φ ψ) φ ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.imp φ ψ) ψ := by
  have hnotL : .imp φ ψ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, htag, hΓ, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl
  exact ⟨hΓ ▸ Finset.mem_insert_self φ _, hΔ ▸ Finset.mem_insert_self ψ _,
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩,
    ⟨_, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩⟩

theorem branch_step_allL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {x : ObjSym} {φ : FOFormula} {t : FOTerm} (hsched : sched r = .allStep x φ t)
    (hmem : .all x φ ∈ branchLhs π r) :
    φ.subst x t ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.all x φ) (φ.subst x t) := by
  obtain ⟨happ, htag, hΓ, _⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl
  exact ⟨hΓ ▸ Finset.mem_insert_self _ _, _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_allR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {x : ObjSym} {φ : FOFormula} {t : FOTerm} (hsched : sched r = .allStep x φ t)
    (hmem : .all x φ ∈ branchRhs π r) :
    ∃ z : ObjSym,
      z ∉ S.defn.freeObjs ∪ freeObjsFinset (branchLhs π r) ∪ freeObjsFinset (branchRhs π r) ∪
        (FOFormula.all x φ).freeObjs ∧
      φ.subst x (.var z) ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.all x φ)
        (φ.subst x (.var z)) := by
  have hnotL : .all x φ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl
  exact ⟨_, fresh_sup_add_not_mem _ le_rfl, hΔ ▸ Finset.mem_insert_self _ _,
    _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_exL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {x : ObjSym} {φ : FOFormula} {t : FOTerm} (hsched : sched r = .exStep x φ t)
    (hmem : .ex x φ ∈ branchLhs π r) :
    ∃ z : ObjSym,
      z ∉ S.defn.freeObjs ∪ freeObjsFinset (branchLhs π r) ∪ freeObjsFinset (branchRhs π r) ∪
        (FOFormula.ex x φ).freeObjs ∧
      φ.subst x (.var z) ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.ex x φ)
        (φ.subst x (.var z)) := by
  obtain ⟨happ, htag, hΓ, _⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_left hmem _ _ _)) rfl rfl
  exact ⟨_, fresh_sup_add_not_mem _ le_rfl, hΓ ▸ Finset.mem_insert_self _ _,
    _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_exR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {x : ObjSym} {φ : FOFormula} {t : FOTerm} (hsched : sched r = .exStep x φ t)
    (hmem : .ex x φ ∈ branchRhs π r) :
    φ.subst x t ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1)) (.ex x φ) (φ.subst x t) := by
  have hnotL : .ex x φ ∉ branchLhs π r := Finset.disjoint_right.mp (branch_disjoint hbr r) hmem
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite2_right hnotL hmem _ _ _)) rfl rfl
  exact ⟨hΔ ▸ Finset.mem_insert_self _ _, _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

theorem branch_step_eqL_lhs (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {t s : FOTerm} {x y : ObjSym} {hne : x ≠ y} {Γ₀ Δ₀ : Finset FOFormula}
    {φ : FOFormula} (hsched : sched r = .eqLStep t s x y hne Γ₀ Δ₀)
    (heq : .eq t s ∈ branchLhs π r) (hφ₀ : φ ∈ Γ₀) (hqf : φ.IsQuantifierFree)
    (hmem : φ.substPair x t y s ∈ branchLhs π r) :
    φ.substPair x s y t ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1))
        (φ.substPair x t y s) (φ.substPair x s y t) := by
  obtain ⟨happ, htag, hΓ, _⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite1_left heq _ _)) rfl rfl
  set forb := eqLFreshForbidden S.defn (branchLhs π r) (branchRhs π r) Γ₀ Δ₀ t s x y
  set x' := forb.sup id + 1
  set y' := forb.sup id + 2
  obtain ⟨_, _, _, hx'Γ₀, _⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb le_rfl)
  obtain ⟨_, _, _, hy'Γ₀, _⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb (Nat.le_succ 1))
  have hxy' : x' ≠ y' := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hx'φ : x' ∉ φ.freeObjs := fun hm ↦ hx'Γ₀ (mem_freeObjsFinset.mpr ⟨φ, hφ₀, hm⟩)
  have hy'φ : y' ∉ φ.freeObjs := fun hm ↦ hy'Γ₀ (mem_freeObjsFinset.mpr ⟨φ, hφ₀, hm⟩)
  let ψ := φ.substPair x (.var x') y (.var y')
  have hψ_ts : ψ.substPair x' t y' s = φ.substPair x t y s :=
    substPair_rename_of_isQuantifierFree hqf hxy' hx'φ hy'φ t s
  have hψ_st : ψ.substPair x' s y' t = φ.substPair x s y t :=
    substPair_rename_of_isQuantifierFree hqf hxy' hx'φ hy'φ s t
  have hψ_filt : ψ ∈ (substPairFinset Γ₀ x (.var x') y (.var y')).filter
      (fun χ ↦ χ.substPair x' t y' s ∈ branchLhs π r) :=
    Finset.mem_filter.mpr ⟨mem_substPairFinset.mpr ⟨φ, hφ₀, rfl⟩, hψ_ts ▸ hmem⟩
  refine ⟨hΓ ▸ mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_st⟩,
    _, .unary, happ, htag, ?_⟩
  dsimp only [buildEqLRuleApp, RuleApp.stepTrace]
  exact ⟨Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_ts⟩)),
    Finset.mem_union_left _
      (mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_st⟩),
    ψ, x', y', hψ_ts.symm, hψ_st.symm⟩

theorem branch_step_eqL_rhs (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {t s : FOTerm} {x y : ObjSym} {hne : x ≠ y} {Γ₀ Δ₀ : Finset FOFormula}
    {φ : FOFormula} (hsched : sched r = .eqLStep t s x y hne Γ₀ Δ₀)
    (heq : .eq t s ∈ branchLhs π r) (hφ₀ : φ ∈ Δ₀) (hqf : φ.IsQuantifierFree)
    (hmem : φ.substPair x t y s ∈ branchRhs π r) :
    φ.substPair x s y t ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1))
        (φ.substPair x t y s) (φ.substPair x s y t) := by
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite1_left heq _ _)) rfl rfl
  set forb := eqLFreshForbidden S.defn (branchLhs π r) (branchRhs π r) Γ₀ Δ₀ t s x y
  set x' := forb.sup id + 1
  set y' := forb.sup id + 2
  obtain ⟨_, _, _, _, hx'Δ₀⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb le_rfl)
  obtain ⟨_, _, _, _, hy'Δ₀⟩ :=
    not_mem_of_not_mem_eqLFreshForbidden (fresh_sup_add_not_mem forb (Nat.le_succ 1))
  have hxy' : x' ≠ y' := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hx'φ : x' ∉ φ.freeObjs := fun hm ↦ hx'Δ₀ (mem_freeObjsFinset.mpr ⟨φ, hφ₀, hm⟩)
  have hy'φ : y' ∉ φ.freeObjs := fun hm ↦ hy'Δ₀ (mem_freeObjsFinset.mpr ⟨φ, hφ₀, hm⟩)
  let ψ := φ.substPair x (.var x') y (.var y')
  have hψ_ts : ψ.substPair x' t y' s = φ.substPair x t y s :=
    substPair_rename_of_isQuantifierFree hqf hxy' hx'φ hy'φ t s
  have hψ_st : ψ.substPair x' s y' t = φ.substPair x s y t :=
    substPair_rename_of_isQuantifierFree hqf hxy' hx'φ hy'φ s t
  have hψ_filt : ψ ∈ (substPairFinset Δ₀ x (.var x') y (.var y')).filter
      (fun χ ↦ χ.substPair x' t y' s ∈ branchRhs π r) :=
    Finset.mem_filter.mpr ⟨mem_substPairFinset.mpr ⟨φ, hφ₀, rfl⟩, hψ_ts ▸ hmem⟩
  refine ⟨hΔ ▸ mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_st⟩,
    _, .unary, happ, htag, ?_⟩
  dsimp only [buildEqLRuleApp, RuleApp.stepTrace]
  exact ⟨Finset.mem_union_right _
      (mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_ts⟩),
    Finset.mem_union_right _
      (mem_substPairFinset.mpr ⟨ψ, Finset.mem_union_right _ hψ_filt, hψ_st⟩),
    ψ, x', y', hψ_ts.symm, hψ_st.symm⟩

theorem branch_step_caseL (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {P : PredSym} {hP : P ∈ S.defn.defPreds} {us : Fin P.arity → FOTerm}
    (hsched : sched r = .caseStep P hP us) (hmem : .atom P us ∈ branchLhs π r) :
    ∃ rule ∈ S.defn, ∃ hrP : rule.headPred = P, ∃ ys : List ObjSym,
      ys.length = rule.vars.length ∧
      caseAuxEqs us rule hrP ys ⊆ branchLhs π (r + 1) ∧
      rule.instBody (ys.map FOTerm.var) ∈ branchLhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeProgress (π r) (π (r + 1))
        (.atom P us) (rule.instBody (ys.map FOTerm.var)) := by
  obtain ⟨happ, tag, htag, hprem⟩ := branch_step_of_app_eq hbr
    ((match_eq_of_sched hsched).trans (ite1_left hmem _ _))
  cases tag with
  | caseRule rule =>
    dsimp only [buildCaseLRuleApp, RuleApp.premSequent] at hprem
    split_ifs at hprem with hrule
    injection hprem with hS'
    have hlhs := (FOIDSequent.mk.inj hS').2.1
    refine ⟨rule, hrule.1, hrule.2, _, by simp, ?_, ?_, _, .caseRule rule, happ, htag,
      hrule, rfl, Or.inl rfl⟩
    · rw [← hlhs]; exact fun χ hχ ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hχ)
    · rw [← hlhs]; exact Finset.mem_insert_self _ _
  | _ => cases hprem

theorem branch_step_defR (hbr : (searchTree S AllowCut sched).IsInfBranch π)
    {r : ℕ} {rule : DefRule} {hrule : rule ∈ S.defn} {ss : List FOTerm}
    {hlen : ss.length = rule.vars.length}
    (hsched : sched r = .defRStep rule hrule ss hlen)
    (hmem : rule.instHead ss ∈ branchRhs π r) :
    rule.instBody ss ∈ branchRhs π (r + 1) ∧
      (searchTree S AllowCut sched).IsEdgeTrace (π r) (π (r + 1))
        (rule.instHead ss) (rule.instBody ss) := by
  obtain ⟨happ, htag, _, hΔ⟩ := branch_step_unary hbr
    ((match_eq_of_sched hsched).trans (ite1_left hmem _ _)) rfl rfl
  exact ⟨hΔ ▸ Finset.mem_insert_self _ _, _, .unary, happ, htag, by simp [RuleApp.stepTrace]⟩

/-! ### Limit-Sequent Saturation Under Fair Schedules -/

theorem limit_cut_or (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ : FOFormula} (hφ : AllowCut φ) :
    φ ∈ limitLhs π ∨ φ ∈ limitRhs π := by
  obtain ⟨r, _, hsched⟩ := hfair (.cutStep φ hφ) 0
  exact (branch_step_cut hbr hsched).imp
    (fun hL ↦ (mem_limitLhs_iff π φ).mpr ⟨r + 1, hL⟩)
    (fun hR ↦ (mem_limitRhs_iff π φ).mpr ⟨r + 1, hR⟩)

theorem limitLhs_neg (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ : FOFormula}
    (h : .neg φ ∈ limitLhs π) : φ ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.negStep φ) j
  exact (mem_limitRhs_iff π φ).mpr ⟨r + 1, (branch_step_negL hbr hs (branchLhs_mono hbr hrj hj)).1⟩

theorem limitRhs_neg (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ : FOFormula}
    (h : .neg φ ∈ limitRhs π) : φ ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.negStep φ) j
  exact (mem_limitLhs_iff π φ).mpr ⟨r + 1, (branch_step_negR hbr hs (branchRhs_mono hbr hrj hj)).1⟩

theorem limitLhs_conj (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .conj φ ψ ∈ limitLhs π) : φ ∈ limitLhs π ∧ ψ ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.conjStep φ ψ) j
  obtain ⟨hφ, hψ, _⟩ := branch_step_conjL hbr hs (branchLhs_mono hbr hrj hj)
  exact ⟨(mem_limitLhs_iff π φ).mpr ⟨r + 1, hφ⟩, (mem_limitLhs_iff π ψ).mpr ⟨r + 1, hψ⟩⟩

theorem limitRhs_conj (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .conj φ ψ ∈ limitRhs π) : φ ∈ limitRhs π ∨ ψ ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.conjStep φ ψ) j
  exact (branch_step_conjR hbr hs (branchRhs_mono hbr hrj hj)).imp
    (fun ⟨hφ, _⟩ ↦ (mem_limitRhs_iff π φ).mpr ⟨r + 1, hφ⟩)
    (fun ⟨hψ, _⟩ ↦ (mem_limitRhs_iff π ψ).mpr ⟨r + 1, hψ⟩)

theorem limitLhs_disj (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .disj φ ψ ∈ limitLhs π) : φ ∈ limitLhs π ∨ ψ ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.disjStep φ ψ) j
  exact (branch_step_disjL hbr hs (branchLhs_mono hbr hrj hj)).imp
    (fun ⟨hφ, _⟩ ↦ (mem_limitLhs_iff π φ).mpr ⟨r + 1, hφ⟩)
    (fun ⟨hψ, _⟩ ↦ (mem_limitLhs_iff π ψ).mpr ⟨r + 1, hψ⟩)

theorem limitRhs_disj (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .disj φ ψ ∈ limitRhs π) : φ ∈ limitRhs π ∧ ψ ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.disjStep φ ψ) j
  obtain ⟨hφ, hψ, _⟩ := branch_step_disjR hbr hs (branchRhs_mono hbr hrj hj)
  exact ⟨(mem_limitRhs_iff π φ).mpr ⟨r + 1, hφ⟩, (mem_limitRhs_iff π ψ).mpr ⟨r + 1, hψ⟩⟩

theorem limitLhs_imp (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .imp φ ψ ∈ limitLhs π) : φ ∈ limitRhs π ∨ ψ ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.impStep φ ψ) j
  exact (branch_step_impL hbr hs (branchLhs_mono hbr hrj hj)).imp
    (fun ⟨hφ, _⟩ ↦ (mem_limitRhs_iff π φ).mpr ⟨r + 1, hφ⟩)
    (fun ⟨hψ, _⟩ ↦ (mem_limitLhs_iff π ψ).mpr ⟨r + 1, hψ⟩)

theorem limitRhs_imp (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {φ ψ : FOFormula}
    (h : .imp φ ψ ∈ limitRhs π) : φ ∈ limitLhs π ∧ ψ ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.impStep φ ψ) j
  obtain ⟨hφ, hψ, _⟩ := branch_step_impR hbr hs (branchRhs_mono hbr hrj hj)
  exact ⟨(mem_limitLhs_iff π φ).mpr ⟨r + 1, hφ⟩, (mem_limitRhs_iff π ψ).mpr ⟨r + 1, hψ⟩⟩

theorem limitLhs_all (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {x : ObjSym} {φ : FOFormula}
    (h : .all x φ ∈ limitLhs π) (t : FOTerm) : φ.subst x t ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.allStep x φ t) j
  exact (mem_limitLhs_iff π _).mpr ⟨r + 1, (branch_step_allL hbr hs (branchLhs_mono hbr hrj hj)).1⟩

theorem limitRhs_all (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {x : ObjSym} {φ : FOFormula}
    (h : .all x φ ∈ limitRhs π) : ∃ z : ObjSym, φ.subst x (.var z) ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h
  obtain ⟨r, hrj, hs⟩ := hfair (.allStep x φ (.var 0)) j
  obtain ⟨z, _, hz, _⟩ := branch_step_allR hbr hs (branchRhs_mono hbr hrj hj)
  exact ⟨z, (mem_limitRhs_iff π _).mpr ⟨r + 1, hz⟩⟩

theorem limitLhs_ex (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {x : ObjSym} {φ : FOFormula}
    (h : .ex x φ ∈ limitLhs π) : ∃ z : ObjSym, φ.subst x (.var z) ∈ limitLhs π := by
  obtain ⟨j, hj⟩ := (mem_limitLhs_iff π _).mp h
  obtain ⟨r, hrj, hs⟩ := hfair (.exStep x φ (.var 0)) j
  obtain ⟨z, _, hz, _⟩ := branch_step_exL hbr hs (branchLhs_mono hbr hrj hj)
  exact ⟨z, (mem_limitLhs_iff π _).mpr ⟨r + 1, hz⟩⟩

theorem limitRhs_ex (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {x : ObjSym} {φ : FOFormula}
    (h : .ex x φ ∈ limitRhs π) (t : FOTerm) : φ.subst x t ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp h; obtain ⟨r, hrj, hs⟩ := hfair (.exStep x φ t) j
  exact (mem_limitRhs_iff π _).mpr ⟨r + 1, (branch_step_exR hbr hs (branchRhs_mono hbr hrj hj)).1⟩

theorem limitLhs_eqL_of_isQuantifierFree (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {t s : FOTerm} {x y : ObjSym}
    (hne : x ≠ y) {φ : FOFormula} (hqf : φ.IsQuantifierFree)
    (heq : .eq t s ∈ limitLhs π) (hmem : φ.substPair x t y s ∈ limitLhs π) :
    φ.substPair x s y t ∈ limitLhs π := by
  obtain ⟨i₁, hi₁⟩ := (mem_limitLhs_iff π _).mp heq
  obtain ⟨i₂, hi₂⟩ := (mem_limitLhs_iff π _).mp hmem
  obtain ⟨r, hr, hsched⟩ := hfair (.eqLStep t s x y hne {φ} ∅) (max i₁ i₂)
  exact (mem_limitLhs_iff π _).mpr ⟨r + 1, (branch_step_eqL_lhs hbr hsched
    (branchLhs_mono hbr ((le_max_left i₁ i₂).trans hr) hi₁) (Finset.mem_singleton_self φ) hqf
    (branchLhs_mono hbr ((le_max_right i₁ i₂).trans hr) hi₂)).1⟩

theorem limitRhs_eqL_of_isQuantifierFree (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {t s : FOTerm} {x y : ObjSym}
    (hne : x ≠ y) {φ : FOFormula} (hqf : φ.IsQuantifierFree)
    (heq : .eq t s ∈ limitLhs π) (hmem : φ.substPair x t y s ∈ limitRhs π) :
    φ.substPair x s y t ∈ limitRhs π := by
  obtain ⟨i₁, hi₁⟩ := (mem_limitLhs_iff π _).mp heq
  obtain ⟨i₂, hi₂⟩ := (mem_limitRhs_iff π _).mp hmem
  obtain ⟨r, hr, hsched⟩ := hfair (.eqLStep t s x y hne ∅ {φ}) (max i₁ i₂)
  exact (mem_limitRhs_iff π _).mpr ⟨r + 1, (branch_step_eqL_rhs hbr hsched
    (branchLhs_mono hbr ((le_max_left i₁ i₂).trans hr) hi₁) (Finset.mem_singleton_self φ) hqf
    (branchRhs_mono hbr ((le_max_right i₁ i₂).trans hr) hi₂)).1⟩

theorem limitRhs_defR (hfair : IsFairSchedule sched)
    (hbr : (searchTree S AllowCut sched).IsInfBranch π) {rule : DefRule} (hrule : rule ∈ S.defn)
    {ss : List FOTerm} (hlen : ss.length = rule.vars.length)
    (hmem : rule.instHead ss ∈ limitRhs π) : rule.instBody ss ∈ limitRhs π := by
  obtain ⟨j, hj⟩ := (mem_limitRhs_iff π _).mp hmem
  obtain ⟨r, hrj, hs⟩ := hfair (.defRStep rule hrule ss hlen) j
  exact (mem_limitRhs_iff π _).mpr ⟨r + 1, (branch_step_defR hbr hs (branchRhs_mono hbr hrj hj)).1⟩

end BranchTheory

end Papers.arxiv_2609_26337
