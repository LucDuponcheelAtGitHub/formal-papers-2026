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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat

/-!
# Trace Manifolds and Ordered Trace Manifolds for Cyclic Sequent Proofs

Finitary soundness criteria for cyclic $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-pre-proofs
in cycle normal form via subgraph-based trace manifolds and induction-ordered trace manifolds.

## Main declarations

- `Papers.arxiv_2609_26337.CycPreProof.isAncestor_of_isAncestor_of_depth_le`,
  `Papers.arxiv_2609_26337.CycPreProof.ancestors_comparable`: Tree-ancestor linearity in the
  finite derivation tree of a cyclic pre-proof.
- `Papers.arxiv_2609_26337.structLeCounterexample`,
  `Papers.arxiv_2609_26337.structLe_not_antisymm`,
  `Papers.arxiv_2609_26337.structLe_not_trans`: Concrete cyclic proof in cycle normal form
  witnessing that structural connectivity $\le_{\mathcal{P}}$ is neither antisymmetric nor
  transitive.
- `Papers.arxiv_2609_26337.prop_traceManifold_iff_orderedTraceManifold`: Equivalence between
  existence of a subgraph-based trace manifold and existence of an ordered trace manifold with
  respect to some induction order.
- `Papers.arxiv_2609_26337.thm_orderedTraceManifold_sound`,
  `Papers.arxiv_2609_26337.thm_traceManifold_sound`: Every cyclic pre-proof in cycle normal form
  admitting an ordered trace manifold or a trace manifold satisfies the trace condition and is a
  cyclic proof.

## Source correspondence

- `generic-calculus.tex`: Section 5 (lines 46–50).
- `app-generic-calculuc.tex`: Appendix B.3 (lines 337–423: basic cycles, structural
  connectivity, trace manifolds, induction orders, ordered trace manifolds, equivalence, and
  cyclic proof soundness).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_26337

/-! ### Tree and Ancestor Structure of Cyclic Pre-Proofs -/

section TreeHelpers

variable {Node : Type*} [Fintype Node] [DecidableEq Node] (P : CycPreProof Node)

/-- No node in `P.deriv` has a directed tree edge into the root. -/
theorem CycPreProof.not_edge_root (p : Node) : ¬ P.deriv.edge p P.deriv.root := by
  intro he
  have hd := P.depth_edge he
  rw [P.depth_root] at hd
  omega

/-- A node in `P.deriv` has depth `0` if and only if it is the root. -/
theorem CycPreProof.depth_eq_zero_iff {n : Node} : P.depth n = 0 ↔ n = P.deriv.root := by
  refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ P.depth_root⟩
  by_contra hne
  obtain ⟨p, hp, -⟩ := P.unique_parent n hne
  have hpe := P.depth_edge hp
  omega

/-- Every node in a cyclic pre-proof has the root as an ancestor in `P.deriv`. -/
theorem CycPreProof.isAncestor_root (n : Node) : P.deriv.IsAncestor P.deriv.root n := by
  suffices ∀ d (x : Node), P.depth x = d → P.deriv.IsAncestor P.deriv.root x from
    this (P.depth n) n rfl
  intro d
  induction d with
  | zero => intro x hx; rw [P.depth_eq_zero_iff.mp hx]; exact .refl
  | succ k ih =>
    intro x hx
    have hne : x ≠ P.deriv.root := fun h ↦ by rw [h, P.depth_root] at hx; omega
    obtain ⟨p, hp, -⟩ := P.unique_parent x hne
    have hpe := P.depth_edge hp
    exact .tail (ih p (by omega)) hp

/-- Every proper ancestor in `P.deriv` has strictly smaller tree depth. -/
theorem CycPreProof.depth_lt_of_isProperAncestor {m n : Node}
    (h : P.deriv.IsProperAncestor m n) : P.depth m < P.depth n := by
  induction h with
  | single he => have := P.depth_edge he; omega
  | tail _ he ih => have := P.depth_edge he; omega

/-- Every ancestor in `P.deriv` has smaller or equal tree depth. -/
theorem CycPreProof.depth_le_of_isAncestor {m n : Node}
    (h : P.deriv.IsAncestor m n) : P.depth m ≤ P.depth n := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
  · exact le_rfl
  · exact Nat.le_of_lt (P.depth_lt_of_isProperAncestor htr)

/-- An ancestor whose depth is at least that of its descendant equals the descendant. -/
theorem CycPreProof.eq_of_isAncestor_of_depth_le {m n : Node}
    (h : P.deriv.IsAncestor m n) (hd : P.depth n ≤ P.depth m) : m = n := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
  · rfl
  · exact absurd (P.depth_lt_of_isProperAncestor htr) (by omega)

/-- Characterization of proper ancestry as ancestry together with inequality. -/
theorem CycPreProof.isProperAncestor_iff_isAncestor_and_ne {m n : Node} :
    P.deriv.IsProperAncestor m n ↔ P.deriv.IsAncestor m n ∧ m ≠ n := by
  refine ⟨fun h ↦ ⟨h.to_reflTransGen, ?_⟩, fun ⟨h, hne⟩ ↦ ?_⟩
  · rintro rfl; exact Nat.lt_irrefl _ (P.depth_lt_of_isProperAncestor h)
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left hne.symm

/-- Tree-ancestor linearity: if `a` and `b` are both ancestors of `c` in `P.deriv` and
`P.depth a ≤ P.depth b`, then `a` is an ancestor of `b`. -/
theorem CycPreProof.isAncestor_of_isAncestor_of_depth_le {a b c : Node}
    (hac : P.deriv.IsAncestor a c) (hbc : P.deriv.IsAncestor b c)
    (hd : P.depth a ≤ P.depth b) : P.deriv.IsAncestor a b := by
  induction hbc with
  | refl => exact hac
  | @tail x y hbx hxy ih =>
    rcases hac.cases_tail with rfl | ⟨p, hap, hpy⟩
    · have hdx := P.depth_le_of_isAncestor hbx
      have hdy := P.depth_edge hxy
      omega
    · have hy_ne : y ≠ P.deriv.root := fun hyr ↦ P.not_edge_root x (hyr ▸ hxy)
      obtain ⟨q, -, hq_uniq⟩ := P.unique_parent y hy_ne
      exact ih (((hq_uniq p hpy).trans (hq_uniq x hxy).symm) ▸ hap)

/-- Any two ancestors of a common node in `P.deriv` are comparable under `IsAncestor`. -/
theorem CycPreProof.ancestors_comparable {a b c : Node}
    (hac : P.deriv.IsAncestor a c) (hbc : P.deriv.IsAncestor b c) :
    P.deriv.IsAncestor a b ∨ P.deriv.IsAncestor b a :=
  (Nat.le_total (P.depth a) (P.depth b)).imp
    (P.isAncestor_of_isAncestor_of_depth_le hac hbc)
    (P.isAncestor_of_isAncestor_of_depth_le hbc hac)

/-- Every node in the induced graph `P.toGraph` of a cyclic pre-proof has a defined rule. -/
theorem CycPreProof.toGraph_isPreProof : P.toGraph.IsPreProof := by
  intro n hn
  rw [InfDerivation.rule_eq_none_iff] at hn
  change (if P.deriv.ruleApp n = none then P.deriv.ruleApp (P.repeatFun n)
    else P.deriv.ruleApp n) = none at hn
  by_cases hb : P.deriv.ruleApp n = none
  · simp only [hb, ↓reduceIte] at hn
    exact P.repeat_not_bud n (P.deriv.rule_eq_none_iff n |>.mpr hb)
      (P.deriv.rule_eq_none_iff _ |>.mpr hn)
  · simp only [hb, ↓reduceIte] at hn

end TreeHelpers

/-! ### Non-Antisymmetry and Non-Transitivity of Structural Connectivity -/

private def exPredP : PredSym := PredSym.ofProp 0

private def exRuleP : DefRule := ⟨[], exPredP, Fin.elim0, .atom exPredP Fin.elim0⟩

private def exDefP : FOIDDef := {exRuleP}

private def exAtomP : FOFormula := .atom exPredP Fin.elim0

private def exSeqP : FOIDSequent := ⟨exDefP, {exAtomP}, ∅⟩

private theorem exCasePremise_eq :
    casePremise exDefP ∅ ∅ Fin.elim0 exRuleP rfl [] = exSeqP := by
  have haux : caseAuxEqs Fin.elim0 exRuleP rfl [] = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun φ hφ ↦ by
      obtain ⟨i, -⟩ := mem_caseAuxEqs.mp hφ
      exact Fin.elim0 i
  have hbody : exRuleP.instBody (([] : List ObjSym).map FOTerm.var) = exAtomP :=
    congrArg (FOFormula.atom exPredP) (funext fun i ↦ Fin.elim0 i)
  change FOIDSequent.mk exDefP
    (insert (exRuleP.instBody (([] : List ObjSym).map FOTerm.var))
      (∅ ∪ caseAuxEqs Fin.elim0 exRuleP rfl [])) ∅ = exSeqP
  rw [haux, hbody, Finset.union_empty]
  rfl

private def exEdgeBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 1, 2 | 2, 3 | 2, 4 | 1, 5 => true
  | _, _ => false

private def exEdgeTag (n m : Fin 6) : Option PremTag :=
  if exEdgeBool n m then some (.caseRule exRuleP) else none

private def exDepth : Fin 6 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 | 5 => 2
  | 3 | 4 => 3

private def exCaseApp : RuleApp :=
  .caseL exDefP ∅ ∅ exPredP
    (FOIDDef.mem_defPreds.mpr ⟨exRuleP, Finset.mem_singleton_self _, rfl⟩)
    Fin.elim0 (fun _ ↦ [])
    (fun r hr _ ↦ by rcases Finset.mem_singleton.mp hr with rfl; rfl)
    (fun _ _ _ ↦ List.nodup_nil)
    (fun _ _ _ _ hy ↦ by cases hy)

private def exRuleAppAssign : Fin 6 → Option RuleApp
  | 0 | 1 | 2 => some exCaseApp
  | 3 | 4 | 5 => none

private def exRepeat : Fin 6 → Fin 6
  | 4 => 2
  | _ => 0

private theorem exCaseApp_premSequent (tag : PremTag) :
    exCaseApp.premSequent tag =
      if tag = .caseRule exRuleP then some exSeqP else none := by
  cases tag with
  | unary | left | right => simp [exCaseApp, RuleApp.premSequent]
  | caseRule r =>
    change (if hr : r ∈ exDefP ∧ r.headPred = exPredP then
      some (casePremise exDefP ∅ ∅ Fin.elim0 r hr.2 []) else none) = _
    by_cases hr_eq : r = exRuleP
    · subst hr_eq
      have hr : exRuleP ∈ exDefP ∧ exRuleP.headPred = exPredP :=
        ⟨Finset.mem_singleton_self _, rfl⟩
      rw [dite_eq_left hr, ite_eq_left rfl]
      exact congrArg some exCasePremise_eq
    · have hnr : ¬ (r ∈ exDefP ∧ r.headPred = exPredP) := fun h ↦
        hr_eq (Finset.mem_singleton.mp h.1)
      have hnt : PremTag.caseRule r ≠ .caseRule exRuleP := fun h ↦ by
        injection h with h'; exact hr_eq h'
      rw [dite_eq_right hnr, ite_eq_right hnt]

private theorem exCaseApp_stepProgress :
    exCaseApp.stepProgress (.caseRule exRuleP) exAtomP exAtomP :=
  ⟨⟨Finset.mem_singleton_self _, rfl⟩, rfl,
    Or.inl (congrArg (FOFormula.atom exPredP) (funext fun i ↦ Fin.elim0 i))⟩

/-- Concrete $6$-node $\mathrm{SC}_{\mathrm{FO(ID)}}^\circlearrowleft$-proof in cycle normal form
whose structural connectivity relation $\le_{\mathcal{P}}$ is neither antisymmetric nor
transitive. -/
def structLeCounterexample : CycPreProof (Fin 6) where
  deriv :=
    { edgeTag := exEdgeTag
      root := 0
      label := fun _ ↦ exSeqP
      ruleApp := exRuleAppAssign
      valid_step := by
        intro n app happ
        have hcases : (n = 0 ∨ n = 1 ∨ n = 2) ∧ app = exCaseApp := by
          match n with
          | 0 => injection happ with h; exact ⟨Or.inl rfl, h.symm⟩
          | 1 => injection happ with h; exact ⟨Or.inr (Or.inl rfl), h.symm⟩
          | 2 => injection happ with h; exact ⟨Or.inr (Or.inr rfl), h.symm⟩
          | 3 | 4 | 5 => cases happ
        rcases hcases with ⟨hn, rfl⟩
        refine ⟨rfl, fun m tag htag ↦ ?_, fun tag S' hprem ↦ ?_⟩
        · dsimp only [exEdgeTag] at htag
          split_ifs at htag with hb
          injection htag with htag'
          rw [← htag', exCaseApp_premSequent, ite_eq_left rfl]
        · rw [exCaseApp_premSequent] at hprem
          by_cases ht : tag = .caseRule exRuleP
          · subst ht
            rcases hn with rfl | rfl | rfl
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
          · rw [ite_eq_right ht] at hprem; cases hprem
      bud_no_child := by
        intro n hn m
        have hnb : exEdgeBool n m = false := by
          match n with
          | 0 | 1 | 2 => cases hn
          | 3 | 4 | 5 => revert m; decide
        simp [exEdgeTag, hnb] }
  depth := exDepth
  depth_root := rfl
  depth_edge := by
    intro n m he
    have hb : exEdgeBool n m = true := by
      change (if exEdgeBool n m then some (PremTag.caseRule exRuleP) else none).isSome = true at he
      by_cases h : exEdgeBool n m = true
      · exact h
      · simp [h] at he
    clear he; revert n m hb; decide
  unique_parent := by
    intro n hn
    have hisSome : ∀ q : Fin 6, (exEdgeTag q n).isSome = true ↔ exEdgeBool q n = true := by
      intro q; dsimp only [exEdgeTag]; by_cases h : exEdgeBool q n = true <;> simp [h]
    have hex : ∃ p : Fin 6, exEdgeBool p n = true ∧
        ∀ q : Fin 6, exEdgeBool q n = true → q = p := by
      revert n hn; decide
    obtain ⟨p, hp, huniq⟩ := hex
    exact ⟨p, (hisSome p).mpr hp, fun q hq ↦ huniq q ((hisSome q).mp hq)⟩
  repeatFun := exRepeat
  repeat_not_bud := by
    intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb ⊢
    match b with
    | 0 | 1 | 2 => cases hb
    | 3 | 4 | 5 => intro h; cases h
  repeat_companion := fun _ _ ↦ rfl

/-- `structLeCounterexample` is in cycle normal form and is a valid cyclic proof. -/
theorem structLeCounterexample_isInCycleNormalForm_and_proof :
    structLeCounterexample.IsInCycleNormalForm ∧
      structLeCounterexample.IsCycProofOf (structLeCounterexample.deriv.label 0) := by
  have h01 : structLeCounterexample.deriv.edge 0 1 := rfl
  have h12 : structLeCounterexample.deriv.edge 1 2 := rfl
  have h23 : structLeCounterexample.deriv.edge 2 3 := rfl
  have h24 : structLeCounterexample.deriv.edge 2 4 := rfl
  have h15 : structLeCounterexample.deriv.edge 1 5 := rfl
  have happ : ∀ x : Fin 6, structLeCounterexample.toGraph.ruleApp x = some exCaseApp := by
    intro x; match x with | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  have htag_of_edge : ∀ x y : Fin 6, structLeCounterexample.toGraph.edge x y →
      structLeCounterexample.toGraph.edgeTag x y = some (.caseRule exRuleP) := by
    intro x y he
    let src := if structLeCounterexample.deriv.ruleApp x = none then exRepeat x else x
    change (exEdgeTag src y).isSome = true at he
    change exEdgeTag src y = some (.caseRule exRuleP)
    dsimp only [exEdgeTag] at he ⊢
    by_cases hb : exEdgeBool src y = true
    · simp [hb]
    · simp [hb] at he
  constructor
  · intro b hb
    rw [InfDerivation.isBud_iff, InfDerivation.rule_eq_none_iff] at hb
    match b with
    | 0 | 1 | 2 => cases hb
    | 3 => exact Relation.TransGen.tail (Relation.TransGen.tail (.single h01) h12) h23
    | 4 => exact Relation.TransGen.single h24
    | 5 => exact Relation.TransGen.tail (.single h01) h15
  · refine ⟨rfl, fun π hbr ↦ ⟨0, fun _ ↦ exAtomP, ?_, ?_⟩⟩
    · intro i
      dsimp only [InfDerivation.IsEdgeTrace]
      rw [Nat.zero_add, Nat.zero_add]
      exact (InfDerivation.IsEdgeProgress.isEdgeTrace
        ⟨exCaseApp, .caseRule exRuleP, happ _, htag_of_edge _ _ (hbr.2 i),
          exCaseApp_stepProgress⟩)
    · intro k
      refine ⟨k, le_rfl, ?_⟩
      dsimp only [InfDerivation.IsProgressionPoint]
      rw [Nat.zero_add, Nat.zero_add]
      exact ⟨exCaseApp, .caseRule exRuleP, happ _,
        htag_of_edge _ _ (hbr.2 k), exCaseApp_stepProgress⟩

/-- Structural connectivity $\le_{\mathcal{P}}$ is not antisymmetric in general, even on cyclic
proofs in cycle normal form (`app-generic-calculuc.tex` line 357). -/
theorem structLe_not_antisymm :
    ∃ (P : CycPreProof (Fin 6)) (b₁ b₂ : Fin 6),
      P.IsInCycleNormalForm ∧ P.StructLe b₁ b₂ ∧ P.StructLe b₂ b₁ ∧ b₁ ≠ b₂ := by
  have h01 : structLeCounterexample.deriv.edge 0 1 := rfl
  have h12 : structLeCounterexample.deriv.edge 1 2 := rfl
  have h23 : structLeCounterexample.deriv.edge 2 3 := rfl
  have h15 : structLeCounterexample.deriv.edge 1 5 := rfl
  have h03 : structLeCounterexample.deriv.IsProperAncestor 0 3 :=
    Relation.TransGen.tail (Relation.TransGen.tail (.single h01) h12) h23
  have h05 : structLeCounterexample.deriv.IsProperAncestor 0 5 :=
    Relation.TransGen.tail (.single h01) h15
  exact ⟨structLeCounterexample, 3, 5, structLeCounterexample_isInCycleNormalForm_and_proof.1,
    ⟨rfl, rfl, .refl, h05⟩, ⟨rfl, rfl, .refl, h03⟩, by decide⟩

/-- Structural connectivity $\le_{\mathcal{P}}$ is not transitive in general, even on cyclic proofs
in cycle normal form (`app-generic-calculuc.tex` line 357). -/
theorem structLe_not_trans :
    ∃ (P : CycPreProof (Fin 6)) (b₁ b₂ b₃ : Fin 6),
      P.IsInCycleNormalForm ∧
        P.StructLe b₁ b₂ ∧ P.StructLe b₂ b₃ ∧ ¬ P.StructLe b₁ b₃ := by
  have h01 : structLeCounterexample.deriv.edge 0 1 := rfl
  have h12 : structLeCounterexample.deriv.edge 1 2 := rfl
  have h23 : structLeCounterexample.deriv.edge 2 3 := rfl
  have h15 : structLeCounterexample.deriv.edge 1 5 := rfl
  have h02 : structLeCounterexample.deriv.IsAncestor 0 2 :=
    Relation.ReflTransGen.tail (.single h01) h12
  have h05 : structLeCounterexample.deriv.IsProperAncestor 0 5 :=
    Relation.TransGen.tail (.single h01) h15
  refine ⟨structLeCounterexample, 4, 3, 5, structLeCounterexample_isInCycleNormalForm_and_proof.1,
    ⟨rfl, rfl, h02, .single h23⟩, ⟨rfl, rfl, .refl, h05⟩, ?_⟩
  rintro ⟨-, -, -, h25⟩
  have hlt := structLeCounterexample.depth_lt_of_isProperAncestor h25
  have hd4 : structLeCounterexample.depth (structLeCounterexample.repeatFun 4) = 2 := rfl
  have hd5 : structLeCounterexample.depth 5 = 2 := rfl
  omega

/-! ### Equivalence Between Trace Manifolds and Ordered Trace Manifolds -/

section ManifoldEquivalence

variable {Node : Type*} [Fintype Node] [DecidableEq Node]

private theorem reflTransGen_structAdjOn_symm {P : CycPreProof Node} {U : Set Node} {x y : Node}
    (h : Relation.ReflTransGen (P.StructAdjOn U) x y) :
    Relation.ReflTransGen (P.StructAdjOn U) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact .head ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩ ih

private theorem reflTransGen_structAdjOn_mono {P : CycPreProof Node} {S U : Set Node}
    (hSU : S ⊆ U) {x y : Node} (h : Relation.ReflTransGen (P.StructAdjOn S) x y) :
    Relation.ReflTransGen (P.StructAdjOn U) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact .tail ih ⟨hSU hxy.1, hSU hxy.2.1, hxy.2.2⟩

private noncomputable def structCompFinset (P : CycPreProof Node) (U : Finset Node) (x : Node) :
    Finset Node := by
  classical
  exact U.filter fun y ↦ Relation.ReflTransGen (P.StructAdjOn (U : Set Node)) x y

private theorem mem_structCompFinset_iff {P : CycPreProof Node} {U : Finset Node} {x y : Node} :
    y ∈ structCompFinset P U x ↔
      y ∈ U ∧ Relation.ReflTransGen (P.StructAdjOn (U : Set Node)) x y := by
  classical
  simp [structCompFinset]

private theorem self_mem_structCompFinset {P : CycPreProof Node} {U : Finset Node} {x : Node}
    (hx : x ∈ U) : x ∈ structCompFinset P U x :=
  mem_structCompFinset_iff.mpr ⟨hx, .refl⟩

private theorem structCompFinset_subset {P : CycPreProof Node} (U : Finset Node) (x : Node) :
    structCompFinset P U x ⊆ U := fun _ hy ↦ (mem_structCompFinset_iff.mp hy).1

private theorem structCompFinset_eq_of_mem {P : CycPreProof Node} {U : Finset Node} {x y : Node}
    (hy : y ∈ structCompFinset P U x) :
    structCompFinset P U y = structCompFinset P U x := by
  have hxy := (mem_structCompFinset_iff.mp hy).2
  ext z
  simp only [mem_structCompFinset_iff]
  exact ⟨fun ⟨hz, hyz⟩ ↦ ⟨hz, hxy.trans hyz⟩,
    fun ⟨hz, hxz⟩ ↦ ⟨hz, (reflTransGen_structAdjOn_symm hxy).trans hxz⟩⟩

private theorem isWeaklyStructConnected_structCompFinset {P : CycPreProof Node} {U : Finset Node}
    (hU : ∀ b ∈ U, P.deriv.IsBud b) {x : Node} :
    P.IsWeaklyStructConnected (structCompFinset P U x : Set Node) := by
  refine ⟨fun b hb ↦ hU b (structCompFinset_subset U x hb), fun a ha b hb ↦ ?_⟩
  have hxa := (mem_structCompFinset_iff.mp ha).2
  have hxb := (mem_structCompFinset_iff.mp hb).2
  suffices ∀ z, Relation.ReflTransGen (P.StructAdjOn (U : Set Node)) a z →
      Relation.ReflTransGen (P.StructAdjOn (structCompFinset P U x : Set Node)) a z from
    this b ((reflTransGen_structAdjOn_symm hxa).trans hxb)
  intro z haz
  induction haz with
  | refl => exact .refl
  | @tail u v hau huv ih =>
    exact .tail ih ⟨mem_structCompFinset_iff.mpr ⟨huv.1, hxa.trans hau⟩,
      mem_structCompFinset_iff.mpr ⟨huv.2.1, (hxa.trans hau).trans (.single huv)⟩, huv.2.2⟩

private theorem subset_structCompFinset_of_connected {P : CycPreProof Node} {U : Finset Node}
    {S : Set Node} (hSU : S ⊆ (U : Set Node)) (hS : P.IsWeaklyStructConnected S)
    {x : Node} (hx : x ∈ S) : S ⊆ (structCompFinset P U x : Set Node) :=
  fun _ hy ↦ mem_structCompFinset_iff.mpr
    ⟨hSU hy, reflTransGen_structAdjOn_mono hSU (hS.2 x hx _ hy)⟩

private noncomputable def manifoldPivot {P : CycPreProof Node} (TM : TraceManifold P)
    (C : Finset Node) : Node := by
  classical
  exact if h : (C : Set Node).Nonempty ∧ P.IsWeaklyStructConnected (C : Set Node) then
    (TM.exists_progress (C : Set Node) h.1 h.2).choose
  else P.deriv.root

private theorem manifoldPivot_spec {P : CycPreProof Node} (TM : TraceManifold P)
    {C : Finset Node} (hne : (C : Set Node).Nonempty)
    (hconn : P.IsWeaklyStructConnected (C : Set Node)) :
    manifoldPivot TM C ∈ C ∧
      ∃ u v : Node,
        P.deriv.IsAncestor (P.repeatFun (manifoldPivot TM C)) u ∧
        P.deriv.IsProperAncestor u (manifoldPivot TM C) ∧
        P.deriv.IsAncestor v (manifoldPivot TM C) ∧ P.deriv.edge u v ∧
        let v' := if v = manifoldPivot TM C then P.repeatFun (manifoldPivot TM C) else v
        P.deriv.IsEdgeProgress u v
          (TM.traceVal (C : Set Node) (manifoldPivot TM C) u)
          (TM.traceVal (C : Set Node) (manifoldPivot TM C) v') := by
  classical
  have h : (C : Set Node).Nonempty ∧ P.IsWeaklyStructConnected (C : Set Node) := ⟨hne, hconn⟩
  have hspec := (TM.exists_progress (C : Set Node) h.1 h.2).choose_spec
  have heq : manifoldPivot TM C = (TM.exists_progress (C : Set Node) h.1 h.2).choose := by
    simp [manifoldPivot, h]
  rwa [← heq] at hspec

private noncomputable def elimComp {P : CycPreProof Node} (TM : TraceManifold P)
    (U : Finset Node) (b : Node) : Finset Node :=
  if b ∈ U then
    let C := structCompFinset P U b
    let g := manifoldPivot TM C
    if b = g then C
    else if g ∈ C then
      elimComp TM (C.erase g) b
    else C
  else ∅
termination_by U.card
decreasing_by
  exact Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem ‹g ∈ C›)
    (Finset.card_le_card (structCompFinset_subset U b))

private theorem elimComp_of_mem_pivot {P : CycPreProof Node} (TM : TraceManifold P)
    {U : Finset Node} {b : Node} (hb : b ∈ U)
    (hbg : b = manifoldPivot TM (structCompFinset P U b)) :
    elimComp TM U b = structCompFinset P U b := by
  conv_lhs => rw [elimComp]
  rw [ite_eq_left hb]
  dsimp only
  exact ite_eq_left hbg

private theorem elimComp_of_mem_ne_pivot {P : CycPreProof Node} (TM : TraceManifold P)
    {U : Finset Node} {b : Node} (hb : b ∈ U)
    (hbg : b ≠ manifoldPivot TM (structCompFinset P U b))
    (hgC : manifoldPivot TM (structCompFinset P U b) ∈ structCompFinset P U b) :
    elimComp TM U b =
      elimComp TM ((structCompFinset P U b).erase
        (manifoldPivot TM (structCompFinset P U b))) b := by
  conv_lhs => rw [elimComp]
  rw [ite_eq_left hb]
  dsimp only
  rw [ite_eq_right hbg, ite_eq_left hgC]

private theorem elimComp_props {P : CycPreProof Node} (TM : TraceManifold P)
    (U : Finset Node) (hU : ∀ b ∈ U, P.deriv.IsBud b) {b : Node} (hb : b ∈ U) :
    b ∈ elimComp TM U b ∧
      elimComp TM U b ⊆ structCompFinset P U b ∧
      P.IsWeaklyStructConnected (elimComp TM U b : Set Node) ∧
      manifoldPivot TM (elimComp TM U b) = b := by
  induction hn : U.card using Nat.strong_induction_on generalizing U b with
  | _ n ih =>
    set C := structCompFinset P U b
    have hC_sub : C ⊆ U := structCompFinset_subset U b
    have hC_ne : (C : Set Node).Nonempty := ⟨b, self_mem_structCompFinset hb⟩
    have hC_conn : P.IsWeaklyStructConnected (C : Set Node) :=
      isWeaklyStructConnected_structCompFinset hU
    set g := manifoldPivot TM C
    by_cases hbg : b = g
    · rw [elimComp_of_mem_pivot TM hb hbg]
      exact ⟨self_mem_structCompFinset hb, Finset.Subset.refl _, hC_conn, hbg.symm⟩
    · have hgC : g ∈ C := (manifoldPivot_spec TM hC_ne hC_conn).1
      have hcard : (C.erase g).card < n := by
        rw [← hn]
        exact Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem hgC) (Finset.card_le_card hC_sub)
      have hb_er : b ∈ C.erase g := Finset.mem_erase.mpr ⟨hbg, self_mem_structCompFinset hb⟩
      have hU' : ∀ x ∈ C.erase g, P.deriv.IsBud x :=
        fun x hx ↦ hU x (hC_sub (Finset.mem_of_mem_erase hx))
      rw [elimComp_of_mem_ne_pivot TM hb hbg hgC]
      obtain ⟨h1, h2, h3, h4⟩ := ih (C.erase g).card hcard (C.erase g) hU' hb_er rfl
      have hsub' : structCompFinset P (C.erase g) b ⊆ C :=
        (structCompFinset_subset (C.erase g) b).trans (Finset.erase_subset g C)
      exact ⟨h1, h2.trans hsub', h3, h4⟩

private theorem elimComp_laminar {P : CycPreProof Node} (TM : TraceManifold P)
    (U : Finset Node) (hU : ∀ b ∈ U, P.deriv.IsBud b) {x y₁ y₂ : Node}
    (hy₁ : y₁ ∈ U) (hy₂ : y₂ ∈ U)
    (hx₁ : x ∈ elimComp TM U y₁) (hx₂ : x ∈ elimComp TM U y₂) :
    (y₁ = y₂ ∨ y₁ ∈ elimComp TM U y₂ ∨ y₂ ∈ elimComp TM U y₁) ∧
      (y₁ ∈ elimComp TM U y₂ → elimComp TM U y₁ ⊆ elimComp TM U y₂) ∧
      (y₁ ∈ elimComp TM U y₂ → y₂ ∈ elimComp TM U y₁ → y₁ = y₂) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U y₁ y₂ with
  | _ n ih =>
    have hsub₁ := (elimComp_props TM U hU hy₁).2.1
    have hsub₂ := (elimComp_props TM U hU hy₂).2.1
    have hC_eq : structCompFinset P U y₁ = structCompFinset P U y₂ :=
      (structCompFinset_eq_of_mem (hsub₁ hx₁)).symm.trans (structCompFinset_eq_of_mem (hsub₂ hx₂))
    set C := structCompFinset P U y₁
    have hC_sub : C ⊆ U := structCompFinset_subset U y₁
    have hC_ne : (C : Set Node).Nonempty := ⟨y₁, self_mem_structCompFinset hy₁⟩
    have hC_conn : P.IsWeaklyStructConnected (C : Set Node) :=
      isWeaklyStructConnected_structCompFinset hU
    set g := manifoldPivot TM C
    have hgC : g ∈ C := (manifoldPivot_spec TM hC_ne hC_conn).1
    have hy₁C : y₁ ∈ C := self_mem_structCompFinset hy₁
    have hy₂C : y₂ ∈ C := hC_eq ▸ self_mem_structCompFinset hy₂
    have hg₂ : manifoldPivot TM (structCompFinset P U y₂) = g := by rw [← hC_eq]
    have hgC₂ : manifoldPivot TM (structCompFinset P U y₂) ∈ structCompFinset P U y₂ := by
      rw [← hC_eq]; exact hgC
    have hU' : ∀ z ∈ C.erase g, P.deriv.IsBud z :=
      fun z hz ↦ hU z (hC_sub (Finset.mem_of_mem_erase hz))
    by_cases h1g : y₁ = g
    · have he₁ : elimComp TM U y₁ = C := elimComp_of_mem_pivot TM hy₁ h1g
      by_cases h2g : y₂ = g
      · have hy₁₂ : y₁ = y₂ := h1g.trans h2g.symm
        rw [hy₁₂]; exact ⟨Or.inl rfl, fun _ ↦ Finset.Subset.refl _, fun _ _ ↦ rfl⟩
      · have he₂_eq : elimComp TM U y₂ = elimComp TM (C.erase g) y₂ := by
          rw [elimComp_of_mem_ne_pivot TM hy₂ (hg₂ ▸ h2g) hgC₂, ← hC_eq]
        have hy₂_er : y₂ ∈ C.erase g := Finset.mem_erase.mpr ⟨h2g, hy₂C⟩
        have hnot : y₁ ∉ elimComp TM U y₂ := fun hm ↦ by
          rw [he₂_eq] at hm
          have hmem := structCompFinset_subset (C.erase g) y₂
            ((elimComp_props TM (C.erase g) hU' hy₂_er).2.1 hm)
          exact (Finset.mem_erase.mp hmem).1 h1g
        rw [he₁]
        exact ⟨Or.inr (Or.inr hy₂C), fun hm ↦ absurd hm hnot, fun hm _ ↦ absurd hm hnot⟩
    · by_cases h2g : y₂ = g
      · have he₂ : elimComp TM U y₂ = C := by
          rw [elimComp_of_mem_pivot TM hy₂ (hg₂ ▸ h2g), hC_eq]
        have he₁_eq : elimComp TM U y₁ = elimComp TM (C.erase g) y₁ :=
          elimComp_of_mem_ne_pivot TM hy₁ h1g hgC
        have hy₁_er : y₁ ∈ C.erase g := Finset.mem_erase.mpr ⟨h1g, hy₁C⟩
        have hnot : y₂ ∉ elimComp TM U y₁ := fun hm ↦ by
          rw [he₁_eq] at hm
          have hmem := structCompFinset_subset (C.erase g) y₁
            ((elimComp_props TM (C.erase g) hU' hy₁_er).2.1 hm)
          exact (Finset.mem_erase.mp hmem).1 h2g
        rw [he₂]
        exact ⟨Or.inr (Or.inl hy₁C), fun _ ↦ hsub₁, fun _ hm ↦ absurd hm hnot⟩
      · have hcard : (C.erase g).card < n := by
          rw [← hn]
          exact Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem hgC) (Finset.card_le_card hC_sub)
        have hy₁_er : y₁ ∈ C.erase g := Finset.mem_erase.mpr ⟨h1g, hy₁C⟩
        have hy₂_er : y₂ ∈ C.erase g := Finset.mem_erase.mpr ⟨h2g, hy₂C⟩
        have he₁_eq : elimComp TM U y₁ = elimComp TM (C.erase g) y₁ :=
          elimComp_of_mem_ne_pivot TM hy₁ h1g hgC
        have he₂_eq : elimComp TM U y₂ = elimComp TM (C.erase g) y₂ := by
          rw [elimComp_of_mem_ne_pivot TM hy₂ (hg₂ ▸ h2g) hgC₂, ← hC_eq]
        have hx₁' : x ∈ elimComp TM (C.erase g) y₁ := he₁_eq ▸ hx₁
        have hx₂' : x ∈ elimComp TM (C.erase g) y₂ := he₂_eq ▸ hx₂
        rw [he₁_eq, he₂_eq]
        exact ih (C.erase g).card hcard (C.erase g) hU' hy₁_er hy₂_er hx₁' hx₂' rfl

private theorem elimComp_exists_greatest {P : CycPreProof Node} (TM : TraceManifold P)
    (U : Finset Node) (hU : ∀ b ∈ U, P.deriv.IsBud b) {S : Set Node}
    (hSU : S ⊆ (U : Set Node)) (hne : S.Nonempty) (hS : P.IsWeaklyStructConnected S) :
    ∃ y ∈ S, S ⊆ (elimComp TM U y : Set Node) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    obtain ⟨s₀, hs₀⟩ := hne
    set C := structCompFinset P U s₀
    have hC_sub : C ⊆ U := structCompFinset_subset U s₀
    have hSC : S ⊆ (C : Set Node) := subset_structCompFinset_of_connected hSU hS hs₀
    have hC_ne : (C : Set Node).Nonempty := ⟨s₀, self_mem_structCompFinset (hSU hs₀)⟩
    have hC_conn : P.IsWeaklyStructConnected (C : Set Node) :=
      isWeaklyStructConnected_structCompFinset hU
    set g := manifoldPivot TM C
    have hgC : g ∈ C := (manifoldPivot_spec TM hC_ne hC_conn).1
    by_cases hgS : g ∈ S
    · have hCg : structCompFinset P U g = C := structCompFinset_eq_of_mem hgC
      refine ⟨g, hgS, ?_⟩
      rw [elimComp_of_mem_pivot TM (hC_sub hgC) (by rw [hCg]), hCg]
      exact hSC
    · have hcard : (C.erase g).card < n := by
        rw [← hn]
        exact Nat.lt_of_lt_of_le (Finset.card_erase_lt_of_mem hgC) (Finset.card_le_card hC_sub)
      have hU' : ∀ z ∈ C.erase g, P.deriv.IsBud z :=
        fun z hz ↦ hU z (hC_sub (Finset.mem_of_mem_erase hz))
      have hS_er : S ⊆ ((C.erase g : Finset Node) : Set Node) := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hzg ↦ hgS (hzg ▸ hz), hSC hz⟩
      obtain ⟨y, hyS, hSy⟩ := ih (C.erase g).card hcard (C.erase g) hU' hS_er rfl
      have hyC : y ∈ C := hSC hyS
      have hCy : structCompFinset P U y = C := structCompFinset_eq_of_mem hyC
      have hyg : y ≠ manifoldPivot TM (structCompFinset P U y) := by
        rw [hCy]
        intro hy_eq
        have hy_g : y = g := hy_eq
        rw [hy_g] at hyS
        exact hgS hyS
      have hgCy : manifoldPivot TM (structCompFinset P U y) ∈ structCompFinset P U y := by
        rw [hCy]; exact hgC
      refine ⟨y, hyS, ?_⟩
      rw [elimComp_of_mem_ne_pivot TM (hC_sub hyC) hyg hgCy, hCy]
      exact hSy

/-- A cyclic pre-proof admits a subgraph-based trace manifold if and only if it admits an ordered
trace manifold with respect to some induction order (`app-generic-calculuc.tex` lines 414–417). -/
theorem prop_traceManifold_iff_orderedTraceManifold (P : CycPreProof Node) :
    Nonempty (TraceManifold P) ↔
      ∃ ord : InductionOrder P, Nonempty (OrderedTraceManifold P ord) := by
  classical
  constructor
  · rintro ⟨TM⟩
    let buds : Finset Node := Finset.univ.filter fun b ↦ P.deriv.IsBud b
    have hbuds : ∀ b ∈ buds, P.deriv.IsBud b := fun b hb ↦ (Finset.mem_filter.mp hb).2
    let memBuds {b : Node} (hb : P.deriv.IsBud b) : b ∈ buds :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    let compOf : Node → Finset Node := elimComp TM buds
    let ord : InductionOrder P :=
      { leSet := { p | p.2 ∈ buds ∧ p.1 ∈ compOf p.2 }
        le_refl := fun b hb ↦ ⟨memBuds hb, (elimComp_props TM buds hbuds (memBuds hb)).1⟩
        le_trans := fun _ _ _ ⟨hb₂, h12⟩ ⟨hb₃, h23⟩ ↦
          ⟨hb₃, (elimComp_laminar TM buds hbuds hb₂ hb₃
            (elimComp_props TM buds hbuds hb₂).1 h23).2.1 h23 h12⟩
        le_antisymm := fun _ _ ⟨hb₂, h12⟩ ⟨hb₁, h21⟩ ↦
          (elimComp_laminar TM buds hbuds hb₁ hb₂
            (elimComp_props TM buds hbuds hb₁).1 h12).2.2 h12 h21
        forest_like := fun _ _ _ ⟨hm₁, hn₁⟩ ⟨hm₂, hn₂⟩ ↦ by
          rcases (elimComp_laminar TM buds hbuds hm₁ hm₂ hn₁ hn₂).1 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hm₂, h⟩)
          · exact Or.inr (Or.inr ⟨hm₁, h⟩)
        exists_greatest := fun S hne hS ↦ by
          have hSb : S ⊆ (buds : Set Node) := fun b hb ↦ memBuds (hS.1 b hb)
          obtain ⟨y, hyS, hSy⟩ := elimComp_exists_greatest TM buds hbuds hSb hne hS
          exact ⟨y, hyS, fun m hm ↦ ⟨hSb hyS, hSy hm⟩⟩ }
    refine ⟨ord, ⟨{
      traceVal := fun b₁ b₂ v ↦ TM.traceVal (compOf b₂ : Set Node) b₁ v
      valid_cycle_trace := fun b₁ b₂ _ _ ⟨hb₂, hb₁m⟩ u v hanc hprop hvanc hedge ↦
        TM.valid_cycle_trace _ (elimComp_props TM buds hbuds hb₂).2.2.1 b₁ hb₁m
          u v hanc hprop hvanc hedge
      boundary_agree := fun b₁ b₂ b₃ _ _ _ ⟨hb₃, hb₁m⟩ ⟨_, hb₂m⟩ hle ↦
        (TM.boundary_agree _ (elimComp_props TM buds hbuds hb₃).2.2.1 b₂ hb₂m b₁ hb₁m hle).symm
      diag_progress := fun b hb ↦ by
        obtain ⟨hb_in, -, hconn, hpiv⟩ := elimComp_props TM buds hbuds (memBuds hb)
        have hspec := (manifoldPivot_spec TM ⟨b, hb_in⟩ hconn).2
        rwa [hpiv] at hspec
    }⟩⟩
  · rintro ⟨ord, ⟨M⟩⟩
    let topOf (S : Set Node) : Node :=
      if h : S.Nonempty ∧ P.IsWeaklyStructConnected S then
        (ord.exists_greatest S h.1 h.2).choose
      else P.deriv.root
    have htop_eq : ∀ {S : Set Node} (h : S.Nonempty ∧ P.IsWeaklyStructConnected S),
        topOf S = (ord.exists_greatest S h.1 h.2).choose := fun h ↦ by simp [topOf, h]
    refine ⟨{
      traceVal := fun S b v ↦ M.traceVal b (topOf S) v
      valid_cycle_trace := fun S hS b hb u v hanc hprop hvanc hedge ↦ by
        have h : S.Nonempty ∧ P.IsWeaklyStructConnected S := ⟨⟨b, hb⟩, hS⟩
        have hspec := (ord.exists_greatest S h.1 h.2).choose_spec
        rw [htop_eq h]
        exact M.valid_cycle_trace b _ (hS.1 b hb) (hS.1 _ hspec.1) (hspec.2 b hb)
          u v hanc hprop hvanc hedge
      boundary_agree := fun S hS b₁ hb₁ b₂ hb₂ hle ↦ by
        have h : S.Nonempty ∧ P.IsWeaklyStructConnected S := ⟨⟨b₁, hb₁⟩, hS⟩
        have hspec := (ord.exists_greatest S h.1 h.2).choose_spec
        rw [htop_eq h]
        exact (M.boundary_agree b₂ b₁ _ (hS.1 b₂ hb₂) (hS.1 b₁ hb₁) (hS.1 _ hspec.1)
          (hspec.2 b₂ hb₂) (hspec.2 b₁ hb₁) hle).symm
      exists_progress := fun S hne hS ↦ by
        have h : S.Nonempty ∧ P.IsWeaklyStructConnected S := ⟨hne, hS⟩
        have hspec := (ord.exists_greatest S h.1 h.2).choose_spec
        refine ⟨topOf S, htop_eq h ▸ hspec.1, ?_⟩
        exact M.diag_progress (topOf S) (hS.1 _ (htop_eq h ▸ hspec.1))
    }⟩

end ManifoldEquivalence

/-! ### Soundness of Ordered Trace Manifolds and Trace Manifolds -/

section ManifoldSoundness

variable {Node : Type*} [Fintype Node] [DecidableEq Node]

private def stepSrc (P : CycPreProof Node) (x : Node) : Node :=
  if P.deriv.ruleApp x = none then P.repeatFun x else x

private theorem stepSrc_of_bud {P : CycPreProof Node} {x : Node} (hb : P.deriv.IsBud x) :
    stepSrc P x = P.repeatFun x := by
  have hr : P.deriv.ruleApp x = none := (P.deriv.rule_eq_none_iff x).mp hb
  simp [stepSrc, hr]

private theorem stepSrc_of_not_bud {P : CycPreProof Node} {x : Node} (hb : ¬ P.deriv.IsBud x) :
    stepSrc P x = x := by
  have hr : P.deriv.ruleApp x ≠ none := mt (P.deriv.rule_eq_none_iff x).mpr hb
  simp [stepSrc, hr]

private theorem stepSrc_edgeTag {P : CycPreProof Node} (x y : Node) :
    P.deriv.edgeTag (stepSrc P x) y = P.toGraph.edgeTag x y := rfl

private theorem stepSrc_ruleApp {P : CycPreProof Node} (x : Node) :
    P.deriv.ruleApp (stepSrc P x) = P.toGraph.ruleApp x := by
  change P.deriv.ruleApp (if P.deriv.ruleApp x = none then P.repeatFun x else x) =
    if P.deriv.ruleApp x = none then P.deriv.ruleApp (P.repeatFun x) else P.deriv.ruleApp x
  by_cases h : P.deriv.ruleApp x = none <;> simp [h]

private theorem stepSrc_edge {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (i : ℕ) :
    P.deriv.edge (stepSrc P (π i)) (π (i + 1)) :=
  hpath i

private theorem toGraph_isEdgeTrace_iff {P : CycPreProof Node} (x y : Node) (τ τ' : FOFormula) :
    P.toGraph.IsEdgeTrace x y τ τ' ↔ P.deriv.IsEdgeTrace (stepSrc P x) y τ τ' := by
  change (∃ app tag, P.toGraph.ruleApp x = some app ∧ P.toGraph.edgeTag x y = some tag ∧
    app.stepTrace tag τ τ') ↔ _
  rw [← stepSrc_ruleApp, ← stepSrc_edgeTag]; rfl

private theorem toGraph_isEdgeProgress_iff {P : CycPreProof Node} (x y : Node) (τ τ' : FOFormula) :
    P.toGraph.IsEdgeProgress x y τ τ' ↔ P.deriv.IsEdgeProgress (stepSrc P x) y τ τ' := by
  change (∃ app tag, P.toGraph.ruleApp x = some app ∧ P.toGraph.edgeTag x y = some tag ∧
    app.stepProgress tag τ τ') ↔ _
  rw [← stepSrc_ruleApp, ← stepSrc_edgeTag]; rfl

private theorem exists_bud_ge_along_infPath {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) (N : ℕ) :
    ∃ t ≥ N, P.deriv.IsBud (π t) := by
  by_contra hno
  push Not at hno
  have hdepth : ∀ d : ℕ, P.depth (π (N + d)) = P.depth (π N) + d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hnb : ¬ P.deriv.IsBud (π (N + d)) := hno (N + d) (by omega)
      have he : P.deriv.edge (π (N + d)) (π (N + d + 1)) := by
        have h := stepSrc_edge hpath (N + d)
        rwa [stepSrc_of_not_bud hnb] at h
      have hd := P.depth_edge he
      rw [Nat.add_assoc] at *; omega
  let M_max := (Finset.univ : Finset Node).sup P.depth
  have hle : P.depth (π (N + (M_max + 1))) ≤ M_max :=
    Finset.le_sup (f := P.depth) (Finset.mem_univ _)
  have heq := hdepth (M_max + 1)
  omega

private def infBuds (P : CycPreProof Node) (π : ℕ → Node) : Set Node :=
  { b : Node | P.deriv.IsBud b ∧ ∀ N : ℕ, ∃ t ≥ N, π t = b }

private theorem infBuds_nonempty_and_threshold {P : CycPreProof Node} {π : ℕ → Node}
    (hpath : P.toGraph.IsInfPath π) :
    (infBuds P π).Nonempty ∧ ∃ k₀ : ℕ, ∀ t ≥ k₀, P.deriv.IsBud (π t) → π t ∈ infBuds P π := by
  classical
  have hthresh : ∃ k₀ : ℕ, ∀ t ≥ k₀, P.deriv.IsBud (π t) → π t ∈ infBuds P π := by
    let finBuds := (Finset.univ : Finset Node).filter fun b ↦ b ∉ infBuds P π ∧ P.deriv.IsBud b
    have hfin : ∀ b ∈ finBuds, ∃ N : ℕ, ∀ t ≥ N, π t ≠ b := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨_, hnot, hbud⟩
      simp only [infBuds, Set.mem_ofPred_eq, hbud, true_and, not_forall, not_exists,
        not_and] at hnot
      exact hnot
    let boundOf (b : Node) : ℕ := if hb : b ∈ finBuds then (hfin b hb).choose else 0
    refine ⟨finBuds.sup boundOf, fun t ht hbud ↦ ?_⟩
    by_contra hnot
    have hmem : π t ∈ finBuds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, hbud⟩
    have hle : boundOf (π t) ≤ finBuds.sup boundOf := Finset.le_sup hmem
    have hb_eq : boundOf (π t) = (hfin (π t) hmem).choose := by simp [boundOf, hmem]
    exact (hfin (π t) hmem).choose_spec t (by omega) rfl
  obtain ⟨k₀, hk₀⟩ := hthresh
  obtain ⟨t, ht, hbud⟩ := exists_bud_ge_along_infPath hpath k₀
  exact ⟨⟨π t, hk₀ t ht hbud⟩, k₀, hk₀⟩

private theorem subtree_trap_of_comp_min {P : CycPreProof Node} (hcnf : P.IsInCycleNormalForm)
    {π : ℕ → Node} (hpath : P.toGraph.IsInfPath π) {k₀ : ℕ}
    (hk₀ : ∀ t ≥ k₀, P.deriv.IsBud (π t) → π t ∈ infBuds P π)
    {C : Set Node} (hC_sub : C ⊆ infBuds P π)
    (hC_closed : ∀ x ∈ C, ∀ y ∈ infBuds P π, P.StructLe x y → y ∈ C)
    {c : Node} (hcC : c ∈ C)
    (hmin : ∀ x ∈ C, P.depth (P.repeatFun c) ≤ P.depth (P.repeatFun x))
    {t₀ : ℕ} (ht₀ : k₀ ≤ t₀) (hπt₀ : π t₀ = c) :
    ∀ d : ℕ, P.deriv.IsAncestor (P.repeatFun c) (stepSrc P (π (t₀ + d))) ∧
      P.deriv.IsProperAncestor (P.repeatFun c) (π (t₀ + d + 1)) := by
  have hc_bud : P.deriv.IsBud c := (hC_sub hcC).1
  intro d
  induction d with
  | zero =>
    have hsrc0 : stepSrc P (π t₀) = P.repeatFun c := by rw [hπt₀, stepSrc_of_bud hc_bud]
    have he0 : P.deriv.edge (P.repeatFun c) (π (t₀ + 1)) := by
      have h := stepSrc_edge hpath t₀; rwa [hsrc0] at h
    rw [Nat.add_zero, hsrc0]
    exact ⟨.refl, .single he0⟩
  | succ d ih =>
    have hprop := ih.2
    have hanc_next : P.deriv.IsAncestor (P.repeatFun c) (stepSrc P (π (t₀ + (d + 1)))) := by
      rw [← Nat.add_assoc]
      by_cases hbud : P.deriv.IsBud (π (t₀ + d + 1))
      · have hb_inf : π (t₀ + d + 1) ∈ infBuds P π := hk₀ (t₀ + d + 1) (by omega) hbud
        have hrep_prop := hcnf _ hbud
        rw [stepSrc_of_bud hbud]
        rcases P.ancestors_comparable hprop.to_reflTransGen hrep_prop.to_reflTransGen with hle | hge
        · exact hle
        · have hbC := hC_closed c hcC _ hb_inf ⟨hc_bud, hbud, hge, hprop⟩
          rw [P.eq_of_isAncestor_of_depth_le hge (hmin _ hbC)]
          exact .refl
      · rw [stepSrc_of_not_bud hbud]
        exact hprop.to_reflTransGen
    exact ⟨hanc_next, Relation.TransGen.tail' hanc_next (stepSrc_edge hpath (t₀ + (d + 1)))⟩

private theorem isWeaklyStructConnected_infBuds {P : CycPreProof Node}
    (hcnf : P.IsInCycleNormalForm) {π : ℕ → Node} (hpath : P.toGraph.IsInfPath π) :
    P.IsWeaklyStructConnected (infBuds P π) := by
  classical
  obtain ⟨_, k₀, hk₀⟩ := infBuds_nonempty_and_threshold hpath
  refine ⟨fun b hb ↦ hb.1, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  let compOf (b : Node) : Finset Node :=
    (Finset.univ : Finset Node).filter fun x ↦
      x ∈ infBuds P π ∧ Relation.ReflTransGen (P.StructAdjOn (infBuds P π)) b x
  have hex_min : ∀ {b} (hb : b ∈ infBuds P π),
      ∃ c ∈ compOf b, ∀ x ∈ compOf b, P.depth (P.repeatFun c) ≤ P.depth (P.repeatFun x) := by
    intro b hb
    have hne : (compOf b).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb, .refl⟩⟩
    have hmem := Finset.min'_mem ((compOf b).image fun x ↦ P.depth (P.repeatFun x))
      (Finset.Nonempty.image hne _)
    rcases Finset.mem_image.mp hmem with ⟨c, hc, hcd⟩
    exact ⟨c, hc, fun x hx ↦ hcd ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)⟩
  obtain ⟨c₁, hc₁, hmin₁⟩ := hex_min hb₁
  obtain ⟨c₂, hc₂, hmin₂⟩ := hex_min hb₂
  have hclosed : ∀ b, ∀ x ∈ (compOf b : Set Node), ∀ y ∈ infBuds P π,
      P.StructLe x y → y ∈ (compOf b : Set Node) := fun b x hx y hy hxy ↦ by
    rcases Finset.mem_filter.mp hx with ⟨_, hx_inf, hbx⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, .tail hbx ⟨hx_inf, hy, Or.inl hxy⟩⟩
  have hsub : ∀ b, (compOf b : Set Node) ⊆ infBuds P π :=
    fun _ _ hx ↦ (Finset.mem_filter.mp hx).2.1
  rcases Finset.mem_filter.mp hc₁ with ⟨_, hc₁_inf, hbc₁⟩
  rcases Finset.mem_filter.mp hc₂ with ⟨_, hc₂_inf, hbc₂⟩
  obtain ⟨t₁, ht₁, hπt₁⟩ := hc₁_inf.2 k₀
  obtain ⟨t₂, ht₂, hπt₂⟩ := hc₂_inf.2 k₀
  have htrap₁ := subtree_trap_of_comp_min hcnf hpath hk₀ (hsub b₁) (hclosed b₁) hc₁ hmin₁ ht₁ hπt₁
  have htrap₂ := subtree_trap_of_comp_min hcnf hpath hk₀ (hsub b₂) (hclosed b₂) hc₂ hmin₂ ht₂ hπt₂
  obtain ⟨s₁, hs₁, hπs₁⟩ := hc₁_inf.2 (t₂ + 1)
  obtain ⟨s₂, hs₂, hπs₂⟩ := hc₂_inf.2 (t₁ + 1)
  have hprop₂₁ : P.deriv.IsProperAncestor (P.repeatFun c₂) c₁ := by
    have h := (htrap₂ (s₁ - t₂ - 1)).2
    have heq : t₂ + (s₁ - t₂ - 1) + 1 = s₁ := by omega
    rwa [heq, hπs₁] at h
  have hprop₁₂ : P.deriv.IsProperAncestor (P.repeatFun c₁) c₂ := by
    have h := (htrap₁ (s₂ - t₁ - 1)).2
    have heq : t₁ + (s₂ - t₁ - 1) + 1 = s₂ := by omega
    rwa [heq, hπs₂] at h
  have hadj : P.StructAdjOn (infBuds P π) c₁ c₂ := by
    rcases Nat.le_total (P.depth (P.repeatFun c₁)) (P.depth (P.repeatFun c₂)) with hd | hd
    · exact ⟨hc₁_inf, hc₂_inf, Or.inr ⟨hc₂_inf.1, hc₁_inf.1,
        P.isAncestor_of_isAncestor_of_depth_le hprop₁₂.to_reflTransGen
          (hcnf c₂ hc₂_inf.1).to_reflTransGen hd, hprop₂₁⟩⟩
    · exact ⟨hc₁_inf, hc₂_inf, Or.inl ⟨hc₁_inf.1, hc₂_inf.1,
        P.isAncestor_of_isAncestor_of_depth_le hprop₂₁.to_reflTransGen
          (hcnf c₁ hc₁_inf.1).to_reflTransGen hd, hprop₁₂⟩⟩
  exact (hbc₁.trans (.single hadj)).trans (reflTransGen_structAdjOn_symm hbc₂)

/-- Generic segment-stay helper: if no bud in `(s, T)` has `depth (repeatFun ·) < P.depth rootNode`,
and `stepSrc P (π s) = rootNode`, then `rootNode` is an ancestor of `stepSrc P (π j)` for all
`j ∈ [s, T)` and a proper ancestor of `π T`. -/
private theorem stay_in_subtree_until {P : CycPreProof Node} (hcnf : P.IsInCycleNormalForm)
    {π : ℕ → Node} (hpath : P.toGraph.IsInfPath π) {s T : ℕ} (hsT : s < T)
    (hno : ∀ t, s < t → t < T → P.deriv.IsBud (π t) →
      P.depth (stepSrc P (π s)) ≤ P.depth (P.repeatFun (π t))) :
    (∀ j, s ≤ j → j < T → P.deriv.IsAncestor (stepSrc P (π s)) (stepSrc P (π j))) ∧
      P.deriv.IsProperAncestor (stepSrc P (π s)) (π T) := by
  have hseg : ∀ d, s + d < T → P.deriv.IsAncestor (stepSrc P (π s)) (stepSrc P (π (s + d))) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]; exact .refl
    | succ d ih =>
      intro hlt
      have hprev := ih (by omega)
      have hprop : P.deriv.IsProperAncestor (stepSrc P (π s)) (π (s + d + 1)) :=
        Relation.TransGen.tail' hprev (stepSrc_edge hpath (s + d))
      have heq_idx : s + (d + 1) = s + d + 1 := by omega
      rw [heq_idx]
      by_cases hbud : P.deriv.IsBud (π (s + d + 1))
      · rw [stepSrc_of_bud hbud]
        have hd_le := hno (s + d + 1) (by omega) (by omega) hbud
        exact P.isAncestor_of_isAncestor_of_depth_le
          hprop.to_reflTransGen (hcnf _ hbud).to_reflTransGen hd_le
      · rw [stepSrc_of_not_bud hbud]
        exact hprop.to_reflTransGen
  have hseg' : ∀ j, s ≤ j → j < T → P.deriv.IsAncestor (stepSrc P (π s)) (stepSrc P (π j)) := by
    intro j hsj hjT
    have h := hseg (j - s) (by omega)
    rwa [Nat.add_sub_of_le hsj] at h
  have hpred := hseg' (T - 1) (by omega) (by omega)
  have he_last : P.deriv.edge (stepSrc P (π (T - 1))) (π T) := by
    have h := stepSrc_edge hpath (T - 1)
    have heq : T - 1 + 1 = T := by omega
    rwa [heq] at h
  exact ⟨hseg', Relation.TransGen.tail' hpred he_last⟩

/-- Between two consecutive visits `t₁ < t₂` to `g` along `π`, any basic-cycle edge `(u_p, v_p)` of
`g` is traversed at some index `idx ∈ [t₁, t₂)` whose least depth-exit time is `t₂`. -/
private theorem exists_cycle_edge_hit_between {P : CycPreProof Node}
    (hcnf : P.IsInCycleNormalForm) {π : ℕ → Node} (hpath : P.toGraph.IsInfPath π)
    {g u_p v_p : Node} (hg_bud : P.deriv.IsBud g)
    (hanc_up : P.deriv.IsAncestor (P.repeatFun g) u_p)
    (hanc_vp : P.deriv.IsAncestor v_p g) (hedge_uvp : P.deriv.edge u_p v_p)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (hπt₁ : π t₁ = g) (hπt₂ : π t₂ = g) :
    ∃ idx, t₁ ≤ idx ∧ idx < t₂ ∧ stepSrc P (π idx) = u_p ∧ π (idx + 1) = v_p ∧
      ∀ t, idx < t → t < t₂ → P.deriv.IsBud (π t) →
        P.depth u_p < P.depth (P.repeatFun (π t)) := by
  classical
  let S_anc := (Finset.Ico t₁ t₂).filter fun j ↦ P.deriv.IsAncestor (stepSrc P (π j)) u_p
  have ht₁_mem : t₁ ∈ S_anc := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ht₁₂⟩, ?_⟩
    rw [hπt₁, stepSrc_of_bud hg_bud]
    exact hanc_up
  set idx := S_anc.max' ⟨t₁, ht₁_mem⟩
  have hidx_mem : idx ∈ S_anc := Finset.max'_mem S_anc ⟨t₁, ht₁_mem⟩
  rcases Finset.mem_filter.mp hidx_mem with ⟨hidx_ico, hidx_anc⟩
  rcases Finset.mem_Ico.mp hidx_ico with ⟨ht₁_idx, hidx_t₂⟩
  have hback : ∀ d, idx < t₂ - d →
      P.deriv.IsAncestor v_p (π (t₂ - d)) ∧
        (t₂ - d < t₂ → P.deriv.IsAncestor v_p (stepSrc P (π (t₂ - d)))) := by
    intro d
    induction d with
    | zero =>
      intro _; simp only [Nat.sub_zero, lt_irrefl, IsEmpty.forall_iff, and_true, hπt₂]
      exact hanc_vp
    | succ d ih =>
      intro hlt
      obtain ⟨hπ_cur, _⟩ := ih (by omega)
      have hstep_e : P.deriv.edge (stepSrc P (π (t₂ - (d + 1)))) (π (t₂ - d)) := by
        have h := stepSrc_edge hpath (t₂ - (d + 1))
        have heq : t₂ - (d + 1) + 1 = t₂ - d := by omega
        rwa [heq] at h
      have hsrc_anc : P.deriv.IsAncestor v_p (stepSrc P (π (t₂ - (d + 1)))) := by
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hπ_cur with heq_vp | htr_vp
        · have hvp_ne : v_p ≠ P.deriv.root := fun hr ↦ P.not_edge_root u_p (hr ▸ hedge_uvp)
          obtain ⟨_, -, huniq⟩ := P.unique_parent v_p hvp_ne
          have hsrc_eq : stepSrc P (π (t₂ - (d + 1))) = u_p :=
            (huniq _ (heq_vp ▸ hstep_e)).trans (huniq u_p hedge_uvp).symm
          have hmem' : t₂ - (d + 1) ∈ S_anc := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hsrc_eq ▸ .refl⟩
          have hle_idx : t₂ - (d + 1) ≤ idx := Finset.le_max' S_anc _ hmem'
          omega
        · have hd_lt := P.depth_lt_of_isProperAncestor htr_vp
          have hd_e := P.depth_edge hstep_e
          exact P.isAncestor_of_isAncestor_of_depth_le htr_vp.to_reflTransGen
            (.single hstep_e) (by omega)
      refine ⟨?_, fun _ ↦ hsrc_anc⟩
      by_cases hbud : P.deriv.IsBud (π (t₂ - (d + 1)))
      · rw [stepSrc_of_bud hbud] at hsrc_anc
        exact hsrc_anc.trans (hcnf _ hbud).to_reflTransGen
      · rwa [stepSrc_of_not_bud hbud] at hsrc_anc
  have hv_at_next : P.deriv.IsAncestor v_p (π (idx + 1)) := by
    have h := (hback (t₂ - (idx + 1)) (by omega)).1
    have heq : t₂ - (t₂ - (idx + 1)) = idx + 1 := by omega
    rwa [heq] at h
  have he_idx := stepSrc_edge hpath idx
  have huv_match : stepSrc P (π idx) = u_p ∧ π (idx + 1) = v_p := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hv_at_next with heq_v | htr_v
    · have hvp_ne : v_p ≠ P.deriv.root := fun hr ↦ P.not_edge_root u_p (hr ▸ hedge_uvp)
      obtain ⟨_, -, huniq⟩ := P.unique_parent v_p hvp_ne
      exact ⟨(huniq _ (heq_v ▸ he_idx)).trans (huniq u_p hedge_uvp).symm, heq_v⟩
    · have := P.depth_le_of_isAncestor hidx_anc
      have := P.depth_edge hedge_uvp
      have := P.depth_lt_of_isProperAncestor htr_v
      have := P.depth_edge he_idx
      omega
  refine ⟨idx, ht₁_idx, hidx_t₂, huv_match.1, huv_match.2, fun t hgt hlt hbud ↦ ?_⟩
  have hsrc_t : P.deriv.IsAncestor v_p (stepSrc P (π t)) := by
    have h := (hback (t₂ - t) (by omega)).2
    have heq : t₂ - (t₂ - t) = t := by omega
    rw [heq] at h
    exact h hlt
  rw [stepSrc_of_bud hbud] at hsrc_t
  have hd_vp := P.depth_le_of_isAncestor hsrc_t
  have hd_uv := P.depth_edge hedge_uvp
  omega

/-- Every cyclic pre-proof in cycle normal form that admits an ordered trace manifold satisfies the
trace condition (`app-generic-calculuc.tex` lines 419–422). -/
theorem OrderedTraceManifold.hasTraceCondition {P : CycPreProof Node}
    (hcnf : P.IsInCycleNormalForm) {ord : InductionOrder P}
    (M : OrderedTraceManifold P ord) : P.toGraph.HasTraceCondition := by
  classical
  intro π ⟨_, hpath⟩
  obtain ⟨hB_ne, k₀, hk₀⟩ := infBuds_nonempty_and_threshold hpath
  have hB_conn := isWeaklyStructConnected_infBuds hcnf hpath
  obtain ⟨g, hg_inf, hg_max⟩ := ord.exists_greatest (infBuds P π) hB_ne hB_conn
  let B_fin : Finset Node := (Finset.univ : Finset Node).filter fun b ↦ b ∈ infBuds P π
  have hBf_ne : B_fin.Nonempty :=
    let ⟨b, hb⟩ := hB_ne; ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  have hmem_min := Finset.min'_mem (B_fin.image fun x ↦ P.depth (P.repeatFun x))
    (Finset.Nonempty.image hBf_ne _)
  obtain ⟨c₀, hc₀_fin, hc₀_d⟩ := Finset.mem_image.mp hmem_min
  have hc₀_inf : c₀ ∈ infBuds P π := (Finset.mem_filter.mp hc₀_fin).2
  obtain ⟨k₁, hk₁_ge, hπk₁⟩ := hc₀_inf.2 k₀
  have htrap := subtree_trap_of_comp_min hcnf hpath hk₀ (fun _ h ↦ h) (fun _ _ _ h _ ↦ h)
    hc₀_inf (fun x hx ↦ hc₀_d ▸ Finset.min'_le _ _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))) hk₁_ge hπk₁
  let exitPred (i t : ℕ) : Prop :=
    i < t ∧ P.deriv.IsBud (π t) ∧ P.depth (P.repeatFun (π t)) ≤ P.depth (stepSrc P (π i))
  have hex_exit : ∀ i ≥ k₁, ∃ t, exitPred i t := fun i hi ↦ by
    obtain ⟨t, ht, hπt⟩ := hc₀_inf.2 (i + 1)
    have hanc : P.deriv.IsAncestor (P.repeatFun c₀) (stepSrc P (π i)) := by
      have h := (htrap (i - k₁)).1; rwa [Nat.add_sub_of_le hi] at h
    exact ⟨t, by omega, hπt ▸ hc₀_inf.1, hπt ▸ P.depth_le_of_isAncestor hanc⟩
  let tStar (i : ℕ) : ℕ := if hi : i ≥ k₁ then Nat.find (hex_exit i hi) else 0
  let bOf (i : ℕ) : Node := π (tStar i)
  have htStar_eq : ∀ {i : ℕ} (hi : i ≥ k₁), tStar i = Nat.find (hex_exit i hi) :=
    fun hi ↦ by simp [tStar, hi]
  have htStar_spec : ∀ {i : ℕ}, i ≥ k₁ → exitPred i (tStar i) :=
    fun hi ↦ htStar_eq hi ▸ Nat.find_spec (hex_exit _ hi)
  have htStar_min : ∀ {i : ℕ}, i ≥ k₁ → ∀ {t : ℕ}, t < tStar i → ¬ exitPred i t :=
    fun {i} hi {t} ht ↦ by rw [htStar_eq hi] at ht; exact Nat.find_min (hex_exit i hi) ht
  have htStar_le : ∀ {i t : ℕ}, i ≥ k₁ → exitPred i t → tStar i ≤ t :=
    fun hi hex ↦ htStar_eq hi ▸ Nat.find_min' (hex_exit _ hi) hex
  have hstay : ∀ {i : ℕ}, i ≥ k₁ →
      P.deriv.IsAncestor (P.repeatFun (bOf i)) (stepSrc P (π i)) ∧
      P.deriv.IsProperAncestor (stepSrc P (π i)) (bOf i) := fun hi ↦ by
    have hex := htStar_spec hi
    have hprop := (stay_in_subtree_until hcnf hpath hex.1 fun t hgt hlt hbud ↦ by
      by_contra hle; exact htStar_min hi hlt ⟨hgt, hbud, by omega⟩).2
    exact ⟨P.isAncestor_of_isAncestor_of_depth_le (hcnf _ hex.2.1).to_reflTransGen
      hprop.to_reflTransGen hex.2.2, hprop⟩
  have hstep_glue : ∀ {i : ℕ}, i ≥ k₁ →
      P.deriv.IsAncestor (π (i + 1)) (bOf i) ∧
        M.traceVal (bOf i) g (if π (i + 1) = bOf i then P.repeatFun (bOf i) else π (i + 1)) =
          M.traceVal (bOf (i + 1)) g (stepSrc P (π (i + 1))) := fun {i} hi ↦ by
    have hi1 : i + 1 ≥ k₁ := by omega
    have hex_i := htStar_spec hi; have hex_1 := htStar_spec hi1
    have hb_inf := hk₀ _ (by omega) hex_i.2.1; have hb'_inf := hk₀ _ (by omega) hex_1.2.1
    have hle_t : i + 1 ≤ tStar i := hex_i.1
    rcases Nat.eq_or_lt_of_le hle_t with heq_t | hlt_t
    · have hπ_eq : π (i + 1) = bOf i := congrArg π heq_t
      have hsrc1 : stepSrc P (π (i + 1)) = P.repeatFun (bOf i) := by
        rw [stepSrc_of_bud (hπ_eq ▸ hex_i.2.1), hπ_eq]
      have hstay1 := hstay hi1; rw [hsrc1] at hstay1
      refine ⟨hπ_eq ▸ .refl, ?_⟩
      rw [ite_eq_left hπ_eq, hsrc1]
      exact (M.boundary_agree (bOf (i + 1)) (bOf i) g hb'_inf.1 hb_inf.1 hg_inf.1
        (hg_max _ hb'_inf) (hg_max _ hb_inf) ⟨hb_inf.1, hb'_inf.1, hstay1.1, hstay1.2⟩).symm
    · have hnot_bud1 : ¬ P.deriv.IsBud (π (i + 1)) := fun hbud1 ↦ by
        have := P.depth_edge (stepSrc_edge hpath i)
        have := P.depth_lt_of_isProperAncestor (hcnf _ hbud1)
        exact htStar_min hi hlt_t ⟨by omega, hbud1, by omega⟩
      have hsrc1 : stepSrc P (π (i + 1)) = π (i + 1) := stepSrc_of_not_bud hnot_bud1
      have hne_b : π (i + 1) ≠ bOf i := fun h ↦ hnot_bud1 (h ▸ hex_i.2.1)
      have hd1 := P.depth_edge (stepSrc_edge hpath i)
      have hprop_v : P.deriv.IsProperAncestor (π (i + 1)) (bOf i) := by
        have h := (stay_in_subtree_until hcnf hpath hlt_t fun t _ hlt hbud ↦ by
          rw [hsrc1]; by_contra hle; exact htStar_min hi hlt ⟨by omega, hbud, by omega⟩).2
        rwa [hsrc1] at h
      refine ⟨hprop_v.to_reflTransGen, ?_⟩
      rw [ite_eq_right hne_b, hsrc1]
      have ht_le := htStar_le hi1 ⟨hlt_t, hex_i.2.1, by rw [hsrc1]; have := hex_i.2.2; omega⟩
      rcases Nat.eq_or_lt_of_le ht_le with ht_eq | ht_lt
      · have hb_eq : bOf (i + 1) = bOf i := congrArg π ht_eq
        rw [hb_eq]
      · have hd_gt : P.depth (stepSrc P (π i)) < P.depth (P.repeatFun (bOf (i + 1))) := by
          dsimp only [bOf]; by_contra hle; exact htStar_min hi ht_lt ⟨by omega, hex_1.2.1, by omega⟩
        have hstay1 := hstay hi1; rw [hsrc1] at hstay1
        have hrep_eq := P.eq_of_isAncestor_of_depth_le hstay1.1 (by omega)
        have hanc_rep : P.deriv.IsAncestor (P.repeatFun (bOf i)) (P.repeatFun (bOf (i + 1))) := by
          rw [hrep_eq]; exact .tail (hstay hi).1 (stepSrc_edge hpath i)
        rw [← hrep_eq]
        exact M.boundary_agree (bOf i) (bOf (i + 1)) g hb_inf.1 hb'_inf.1 hg_inf.1
          (hg_max _ hb_inf) (hg_max _ hb'_inf) ⟨hb'_inf.1, hb_inf.1, hanc_rep, hrep_eq ▸ hprop_v⟩
  refine ⟨k₁, fun m ↦ M.traceVal (bOf (k₁ + m)) g (stepSrc P (π (k₁ + m))), ?_, ?_⟩
  · intro m
    set i := k₁ + m
    have hi : i ≥ k₁ := by omega
    have hex_i := htStar_spec hi
    have hb_inf : bOf i ∈ infBuds P π := hk₀ _ (by omega) hex_i.2.1
    obtain ⟨hanc_rep, hprop_u⟩ := hstay hi
    obtain ⟨hanc_v, hglue⟩ := hstep_glue hi
    have htr := M.valid_cycle_trace (bOf i) g hb_inf.1 hg_inf.1
      (hg_max _ hb_inf) (stepSrc P (π i)) (π (i + 1)) hanc_rep hprop_u hanc_v
      (stepSrc_edge hpath i)
    change P.toGraph.IsEdgeTrace (π i) (π (i + 1))
      (M.traceVal (bOf i) g (stepSrc P (π i)))
      (M.traceVal (bOf (i + 1)) g (stepSrc P (π (i + 1))))
    rw [toGraph_isEdgeTrace_iff, ← hglue]
    exact htr
  · intro m₀
    obtain ⟨u_p, v_p, hanc_up, -, hanc_vp, hedge_uvp, hprog_p⟩ := M.diag_progress g hg_inf.1
    obtain ⟨t₁, ht₁, hπt₁⟩ := hg_inf.2 (k₁ + m₀)
    obtain ⟨t₂, ht₂, hπt₂⟩ := hg_inf.2 (t₁ + 1)
    obtain ⟨idx, ht₁_idx, hidx_t₂, hu_eq, hv_eq, hno_exit⟩ :=
      exists_cycle_edge_hit_between hcnf hpath hg_inf.1 hanc_up hanc_vp hedge_uvp
        (by omega) hπt₁ hπt₂
    have hidx_k₁ : idx ≥ k₁ := by omega
    have htStar_idx : tStar idx = t₂ := by
      have hex_t₂_ok : exitPred idx t₂ :=
        ⟨hidx_t₂, hπt₂ ▸ hg_inf.1, by rw [hπt₂, hu_eq]; exact P.depth_le_of_isAncestor hanc_up⟩
      rcases Nat.eq_or_lt_of_le (htStar_le hidx_k₁ hex_t₂_ok) with heq | hlt
      · exact heq
      · exfalso
        have hex_s := htStar_spec hidx_k₁
        have hgt := hno_exit (tStar idx) hex_s.1 hlt hex_s.2.1
        have hex_le := hex_s.2.2
        rw [hu_eq] at hex_le
        omega
    have hbOf_idx : bOf idx = g := by dsimp only [bOf]; rw [htStar_idx, hπt₂]
    have heq0 : k₁ + (idx - k₁) = idx := by omega
    have heq1 : k₁ + (idx - k₁ + 1) = idx + 1 := by omega
    refine ⟨idx - k₁, by omega, ?_⟩
    obtain ⟨_, hglue⟩ := hstep_glue hidx_k₁
    change P.toGraph.IsEdgeProgress (π (k₁ + (idx - k₁))) (π (k₁ + (idx - k₁ + 1)))
      (M.traceVal (bOf (k₁ + (idx - k₁))) g (stepSrc P (π (k₁ + (idx - k₁)))))
      (M.traceVal (bOf (k₁ + (idx - k₁ + 1))) g (stepSrc P (π (k₁ + (idx - k₁ + 1)))))
    rw [heq0, heq1, toGraph_isEdgeProgress_iff, ← hglue, hbOf_idx, hu_eq, hv_eq]
    exact hprog_p

/-- If a cyclic pre-proof `P` in cycle normal form has an ordered trace manifold with respect to an
induction order `ord`, then `P` is a cyclic proof (`app-generic-calculuc.tex` lines 419–422). -/
theorem thm_orderedTraceManifold_sound (P : CycPreProof Node) (hcnf : P.IsInCycleNormalForm)
    (ord : InductionOrder P) (hM : Nonempty (OrderedTraceManifold P ord)) :
    P.IsCycProofOf (P.deriv.label P.deriv.root) := by
  obtain ⟨M⟩ := hM
  exact ⟨rfl, M.hasTraceCondition hcnf⟩

/-- Variant of `thm_orderedTraceManifold_sound` for an explicit target sequent `S`. -/
theorem OrderedTraceManifold.isCycProofOf {P : CycPreProof Node} (hcnf : P.IsInCycleNormalForm)
    {ord : InductionOrder P} (M : OrderedTraceManifold P ord) {S : FOIDSequent}
    (hroot : P.deriv.label P.deriv.root = S) : P.IsCycProofOf S :=
  ⟨hroot, M.hasTraceCondition hcnf⟩

/-- Every cyclic pre-proof in cycle normal form that admits a subgraph-based trace manifold
satisfies the trace condition (`app-generic-calculuc.tex` lines 383–386). -/
theorem TraceManifold.hasTraceCondition {P : CycPreProof Node}
    (hcnf : P.IsInCycleNormalForm) (TM : TraceManifold P) : P.toGraph.HasTraceCondition := by
  obtain ⟨ord, ⟨M⟩⟩ := (prop_traceManifold_iff_orderedTraceManifold P).mp ⟨TM⟩
  exact M.hasTraceCondition hcnf

/-- If a cyclic pre-proof `P` in cycle normal form has a subgraph-based trace manifold, then `P` is
a cyclic proof (`app-generic-calculuc.tex` lines 383–386). -/
theorem thm_traceManifold_sound (P : CycPreProof Node) (hcnf : P.IsInCycleNormalForm)
    (hM : Nonempty (TraceManifold P)) :
    P.IsCycProofOf (P.deriv.label P.deriv.root) := by
  obtain ⟨TM⟩ := hM
  exact ⟨rfl, TM.hasTraceCondition hcnf⟩

/-- Variant of `thm_traceManifold_sound` for an explicit target sequent `S`. -/
theorem TraceManifold.isCycProofOf {P : CycPreProof Node} (hcnf : P.IsInCycleNormalForm)
    (TM : TraceManifold P) {S : FOIDSequent} (hroot : P.deriv.label P.deriv.root = S) :
    P.IsCycProofOf S :=
  ⟨hroot, TM.hasTraceCondition hcnf⟩

end ManifoldSoundness

end Papers.arxiv_2609_26337
