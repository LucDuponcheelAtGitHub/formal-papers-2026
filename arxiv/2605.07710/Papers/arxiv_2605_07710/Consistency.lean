module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kopystiański, Jan Otop, "Learning
   Tree Automata with Term Rewriting", arXiv:2605.07710, https://arxiv.org/abs/2605.07710.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07710.MyhillNerode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith

/-!
# Consistency Characterizations, State-Counting DP, and Subsumption

Formalization of Sections 3.1 and 3.2 (combinatorial characterizations, state-counting DP,
and subsumption order) of *Learning Tree Automata with Term Rewriting* (`arXiv:2605.07710`,
`main.tex:425-728`).

## Main definitions

* `Papers.arxiv_2605_07710.DFTA.evalTermOnVars`, `stateCount`, `varStateCount`:
  state-counting function `#_A[t](q)` (`main.tex:559-563`).
* `Papers.arxiv_2605_07710.DFTA.countStatesDP`, `countStatesDP_ops`, `tableSize`:
  bottom-up dynamic programming algorithm for `#_A[t]` on linear terms and its arithmetic
  operation counter (`main.tex:570-579`).
* `Papers.arxiv_2605_07710.DFTA.checkLinearGroundDP`, `checkLinearGroundDP_ops`:
  linear-time consistency test for rules `l → r` with linear `l` and ground `r`
  (`main.tex:585-590`).
* `Papers.arxiv_2605_07710.DFTA.StateSubsumed`, `ContextSubsumed`, `subsumedIter`,
  `TransformSubsumed`: state subsumption `\le_A`, its greatest fixed-point iteration, and
  pointwise state-transformation subsumption `\preccurlyeq_A` (`main.tex:604-626`).
* `Papers.arxiv_2605_07710.DFTA.cumStateCount`: cumulative state-counting function
  `\Sigma\#_A[t](q)` (`main.tex:710-712`).

## Main results

* `consistent_iff_evalTerm_eq`: Lemma `l:compute-inconsistency-witnesses` (`main.tex:447-453`).
* `exists_inconsistency_witness_trees`: counterexample tree pair construction (`main.tex:507-523`).
* `nonLinear_rule_same_state_remark`: Remark on `f(X, X) → a` (`main.tex:484-489`).
* `countStatesDP_eq_varStateCount`, `countStatesDP_ops_le`: Lemma (`main.tex:570-572`).
* `checkLinearGroundDP_eq_true_iff`, `checkLinearGroundDP_ops_le`: Corollary (`main.tex:585-590`).
* `subsumedIter_card_sq_iff`: greatest fixed-point computation of `\le_A` (`main.tex:610-617`).
* `posConsistent_iff_transformSubsumed`: Lemma `l:compute-inconsistency-witnesses-positive`
  (`main.tex:630-635`).
* `ground_rhs_posConsistent_not_consistent_counterexample`: counterexample to the informal prose
  remark at `main.tex:665-667`.
* `stateCount_le_cumStateCount`: Lemma (`main.tex:714-717`).
-/

public section

namespace Papers.arxiv_2605_07710

universe u v w

/-! ### Consistency characterization (Section 3.1, Lemma `l:compute-inconsistency-witnesses`) -/

section FullConsistency

variable {S : Signature.{u}} {Q : Type v} {X : Type w}

/-- General (non-minimal) characterization of full consistency of a TRS `R` with `A.lang`:
every rule agrees up to `A.StateEquiv` on all assignments into reachable states. -/
theorem consistent_iff_evalTerm_stateEquiv (A : DFTA S Q) (R : TRS S X) :
    Consistent R A.lang ↔
      ∀ r ∈ R, ∀ ρ : X → Q, (∀ x, A.Reachable (ρ x)) →
        A.StateEquiv (A.evalTerm r.lhs ρ) (A.evalTerm r.rhs ρ) := by
  rw [consistent_iff_step]
  constructor
  · intro hcons r hr ρ hρ
    rw [A.stateEquiv_iff]
    intro c
    have hchoose : ∀ x : X, ∃ t : Tree S, A.evalTree t = ρ x :=
      fun x ↦ (A.reachable_iff (ρ x)).1 (hρ x)
    let σ : X → Tree S := fun x ↦ Classical.choose (hchoose x)
    have hσ : ∀ x, A.evalTree (σ x) = ρ x := fun x ↦ Classical.choose_spec (hchoose x)
    have hstep : GroundStep R (c.plug (r.lhs.subst σ)) (c.plug (r.rhs.subst σ)) :=
      (GroundStep.rule hr σ).plug c
    have hmem := hcons _ _ hstep
    simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, DFTA.evalTree_subst] at hmem
    have hfun : (fun x ↦ A.evalTree (σ x)) = ρ := funext hσ
    rwa [hfun] at hmem
  · intro heq s t hstep
    rw [groundStep_iff_exists_context] at hstep
    rcases hstep with ⟨c, r, hr, σ, rfl, rfl⟩
    simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, DFTA.evalTree_subst]
    exact (A.stateEquiv_iff _ _).1
      (heq r hr (fun x ↦ A.evalTree (σ x)) (fun x ↦ A.reachable_evalTree (σ x))) c

/-- **Lemma `l:compute-inconsistency-witnesses`** (`main.tex:447-453`): for a minimal DFTA `A`
over `S`, a TRS `R` over `S` is consistent with `L(A)` if and only if `\vec{\delta}_A(l)` and
`\vec{\delta}_A(r)` coincide for every rule `l → r ∈ R`. -/
theorem consistent_iff_evalTerm_eq {A : DFTA S Q} (hmin : A.IsMinimal A.lang) (R : TRS S X) :
    Consistent R A.lang ↔ ∀ r ∈ R, A.evalTerm r.lhs = A.evalTerm r.rhs := by
  rw [consistent_iff_evalTerm_stateEquiv]
  constructor
  · intro h r hr
    funext ρ
    exact (A.distinguishable_iff).1 hmin.distinguishable _ _
      (h r hr ρ fun x ↦ (A.allReachable_iff).1 hmin.allReachable (ρ x))
  · intro h r hr ρ _
    rw [A.stateEquiv_iff]
    intro c
    rw [congrFun (h r hr) ρ]

/-- **Counterexample tree construction** (`main.tex:507-523`): given a minimal DFTA `A`, a rule
`r ∈ R`, and a state assignment `ρ` with `\vec{\delta}_A(r.lhs)(ρ) ≠ \vec{\delta}_A(r.rhs)(ρ)`,
there exist ground trees `s, t` with `s →_R t` such that `¬ (s ∈ L(A) ↔ t ∈ L(A))`. -/
theorem exists_inconsistency_witness_trees {A : DFTA S Q} (hmin : A.IsMinimal A.lang)
    {R : TRS S X} {r : RewriteRule S X} (hr : r ∈ R) {ρ : X → Q}
    (hne : A.evalTerm r.lhs ρ ≠ A.evalTerm r.rhs ρ) :
    ∃ s t : Tree S, GroundStep R s t ∧ ¬ (s ∈ A.lang ↔ t ∈ A.lang) := by
  have hchoose : ∀ x : X, ∃ t : Tree S, A.evalTree t = ρ x :=
    fun x ↦ (A.reachable_iff (ρ x)).1 ((A.allReachable_iff).1 hmin.allReachable (ρ x))
  let σ : X → Tree S := fun x ↦ Classical.choose (hchoose x)
  have hσ : ∀ x, A.evalTree (σ x) = ρ x := fun x ↦ Classical.choose_spec (hchoose x)
  have hnotse : ¬ A.StateEquiv (A.evalTerm r.lhs ρ) (A.evalTerm r.rhs ρ) :=
    fun hse ↦ hne ((A.distinguishable_iff).1 hmin.distinguishable _ _ hse)
  rw [A.stateEquiv_iff] at hnotse
  push Not at hnotse
  rcases hnotse with ⟨c, hc⟩
  refine ⟨c.plug (r.lhs.subst σ), c.plug (r.rhs.subst σ), (GroundStep.rule hr σ).plug c, ?_⟩
  simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, DFTA.evalTree_subst]
  have hfun : (fun x ↦ A.evalTree (σ x)) = ρ := funext hσ
  rw [hfun]
  tauto

/-- **Remark on non-linear rule `f(X, X) → a`** (`main.tex:484-489`): if `f` has arity `2`,
`a` has arity `0`, and `f(X, X) → a` is consistent with `L(A)` for minimal `A`, then for any
trees `s₁, s₂` assigned the same state by `A`, `A` assigns `f(s₁, s₂)` the same state as `a`. -/
theorem nonLinear_rule_same_state_remark {A : DFTA S Q} (hmin : A.IsMinimal A.lang)
    (f a : S.Symbol) (hf : S.arity f = 2) (ha : S.arity a = 0)
    (hcons : Consistent
      ({⟨.app f (fun _ ↦ .var ()), Term.ofTree (Term.constTree a ha)⟩} : TRS S Unit) A.lang)
    {s₁ s₂ : Tree S} (hs : A.evalTree s₁ = A.evalTree s₂) :
    A.evalTree (.app f (fun i ↦ if (Fin.cast hf i) = 0 then s₁ else s₂)) =
      A.evalTree (Term.constTree a ha) := by
  have heq := (consistent_iff_evalTerm_eq hmin _).1 hcons _ (Set.mem_singleton _)
  have hq := congrFun heq (fun _ ↦ A.evalTree s₁)
  simp only [DFTA.evalTerm_app, DFTA.evalTerm_var, DFTA.evalTerm_ofTree] at hq
  rw [DFTA.evalTree_app]
  convert hq using 2
  funext i
  split_ifs with h0
  · rfl
  · exact hs.symm

end FullConsistency

/-! ### State-counting function and bottom-up DP (Section 3.1, `main.tex:559-590`) -/

namespace DFTA

variable {S : Signature.{u}} {Q : Type v} {X : Type w}

/-- Evaluation of a term `t` from an assignment defined strictly on the variables occurring in `t`.
-/
@[expose] def evalTermOnVars (A : DFTA S Q) :
    (t : Term S X) → ({ x : X // x ∈ t.varList } → Q) → Q
  | .var x, ρ => ρ ⟨x, by simp⟩
  | .app f args, ρ =>
    A.delta f fun i ↦ A.evalTermOnVars (args i) fun y ↦
      ρ ⟨y.1, by simp only [Term.varList_app, List.mem_flatMap]; exact ⟨i, by simp, y.2⟩⟩

theorem evalTermOnVars_restrict (A : DFTA S Q) (t : Term S X) (ρ : X → Q) :
    A.evalTermOnVars t (fun x ↦ ρ x.1) = A.evalTerm t ρ := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [evalTermOnVars, evalTerm_app]
    congr 1; funext i; exact ih i

/-- The state-counting function `#_A[t](q)` over a variable scope `X` (`main.tex:559-563`):
the number of assignments `ρ : X → Q` with `\vec{\delta}_A(t)(ρ) = q`. -/
noncomputable def stateCount (A : DFTA S Q) (t : Term S X) (q : Q) : ℕ :=
  Nat.card { ρ : X → Q // A.evalTerm t ρ = q }

/-- Necessary condition for consistency (`main.tex:565`): equal state transformations have equal
state-counting functions. -/
theorem stateCount_eq_of_evalTerm_eq (A : DFTA S Q) {l r : Term S X}
    (h : A.evalTerm l = A.evalTerm r) : A.stateCount l = A.stateCount r := by
  funext q
  simp only [stateCount, h]

/-- State-counting function restricted to the variables occurring in `t`. -/
noncomputable def varStateCount (A : DFTA S Q) (t : Term S X) (q : Q) : ℕ :=
  Nat.card { ρ : { x : X // x ∈ t.varList } → Q // A.evalTermOnVars t ρ = q }

/-- Relationship between `stateCount` over `X` and `varStateCount` over occurring variables of `t`.
-/
theorem stateCount_eq_pow_mul_varStateCount [Finite X]
    (A : DFTA S Q) (t : Term S X) (q : Q) :
    A.stateCount t q =
      (Nat.card Q) ^ (Nat.card { x : X // x ∉ t.varList }) * A.varStateCount t q := by
  classical
  let eSub : { ρ : X → Q // A.evalTerm t ρ = q } ≃
      ({ x : X // x ∉ t.varList } → Q) ×
        { ρ : { x : X // x ∈ t.varList } → Q // A.evalTermOnVars t ρ = q } :=
    { toFun := fun ⟨ρ, hρ⟩ ↦
        (fun x ↦ ρ x.1, ⟨fun x ↦ ρ x.1, (A.evalTermOnVars_restrict t ρ).trans hρ⟩)
      invFun := fun ⟨p₁, ⟨p₂, hp₂⟩⟩ ↦
        ⟨fun x ↦ if hx : x ∈ t.varList then p₂ ⟨x, hx⟩ else p₁ ⟨x, hx⟩, by
          rw [← A.evalTermOnVars_restrict]
          have heq : (fun x : { x : X // x ∈ t.varList } ↦
              if hx : x.1 ∈ t.varList then p₂ ⟨x.1, hx⟩ else p₁ ⟨x.1, hx⟩) = p₂ := by
            funext ⟨x, hx⟩; simp [hx]
          rw [heq]; exact hp₂⟩
      left_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (by funext x; by_cases hx : x ∈ t.varList <;> simp [hx])
      right_inv := fun ⟨p₁, ⟨p₂, _⟩⟩ ↦ by
        apply Prod.ext
        · funext ⟨x, hx⟩; simp [hx]
        · apply Subtype.ext; funext ⟨x, hx⟩; simp [hx] }
  rw [stateCount, varStateCount, Nat.card_congr eSub, Nat.card_prod, Nat.card_fun]

/-- Explicit transition-table size `|A|` of a DFTA over finite `S.Symbol` and `Q`
(`main.tex:571`, `578`). -/
@[expose] def tableSize (_A : DFTA S Q) [Fintype S.Symbol] [Fintype Q] : ℕ :=
  Fintype.card Q + ∑ f : S.Symbol, (S.arity f + 1) * (Fintype.card Q) ^ (S.arity f)

/-- Bottom-up dynamic programming algorithm computing `#_A[t]` on linear terms `t`
(`main.tex:570-579`). -/
@[expose] def countStatesDP [Fintype Q] [DecidableEq Q] (A : DFTA S Q) : Term S X → Q → ℕ
  | .var _, _ => 1
  | .app f args, q =>
    ∑ u : Fin (S.arity f) → Q,
      if A.delta f u = q then ∏ i : Fin (S.arity f), A.countStatesDP (args i) (u i) else 0

/-- Arithmetic-operation count of `countStatesDP A t` (`main.tex:573-579`): at a variable leaf it
initializes `|Q|` entries; at an `f`-node of arity `k` it combines child counts by iterating over
all `|Q|^k` state tuples with `k` multiplications and `1` addition per tuple. -/
@[expose] def countStatesDP_ops [Fintype Q] (A : DFTA S Q) : Term S X → ℕ
  | .var _ => Fintype.card Q
  | .app f args =>
    (∑ i : Fin (S.arity f), A.countStatesDP_ops (args i)) +
      (S.arity f + 1) * (Fintype.card Q) ^ (S.arity f)

/-- **Operation bound for Lemma (`main.tex:570-572`)**: `countStatesDP` runs in at most
`|A| · |t|` operations for every term `t`. -/
theorem countStatesDP_ops_le (A : DFTA S Q) [Fintype S.Symbol] [Fintype Q] (t : Term S X) :
    A.countStatesDP_ops t ≤ A.tableSize * t.size := by
  induction t with
  | var x =>
    simp only [countStatesDP_ops, Term.size_var, mul_one, tableSize]
    exact Nat.le_add_right _ _
  | app f args ih =>
    simp only [countStatesDP_ops, Term.size_app, mul_add, mul_one]
    have hsum : ∑ i : Fin (S.arity f), A.countStatesDP_ops (args i) ≤
        A.tableSize * ∑ i : Fin (S.arity f), (args i).size := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ ih i
    have hnode : (S.arity f + 1) * (Fintype.card Q) ^ (S.arity f) ≤ A.tableSize := by
      rw [tableSize]
      have hsingle : (S.arity f + 1) * (Fintype.card Q) ^ (S.arity f) ≤
          ∑ g : S.Symbol, (S.arity g + 1) * (Fintype.card Q) ^ (S.arity g) :=
        Finset.single_le_sum (f := fun g ↦ (S.arity g + 1) * (Fintype.card Q) ^ (S.arity g))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ f)
      omega
    omega

/-- **Correctness for Lemma (`main.tex:570-572`)**: for every linear term `t`, `countStatesDP A t`
computes `varStateCount A t` exactly. -/
theorem countStatesDP_eq_varStateCount [Fintype Q] [DecidableEq Q] (A : DFTA S Q)
    {t : Term S X} (hlin : t.IsLinear) (q : Q) :
    A.countStatesDP t q = A.varStateCount t q := by
  classical
  induction t generalizing q with
  | var x =>
    simp only [countStatesDP, varStateCount]
    let e : { ρ : { y : X // y ∈ (Term.var (S := S) x).varList } → Q //
        A.evalTermOnVars (.var x) ρ = q } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨fun _ ↦ q, rfl⟩
        left_inv := fun ⟨ρ, hρ⟩ ↦ by
          apply Subtype.ext; funext ⟨y, hy⟩
          have hyx : y = x := by simpa using hy
          subst hyx
          exact hρ.symm
        right_inv := fun u ↦ by cases u; rfl }
    rw [Nat.card_congr e, Nat.card_unique]
  | app f args ih =>
    rcases (Term.isLinear_app_iff f args).1 hlin with ⟨hsub, hdisj⟩
    simp only [countStatesDP]
    have hih : ∀ i q', A.countStatesDP (args i) q' = A.varStateCount (args i) q' :=
      fun i q' ↦ ih i (hsub i) q'
    simp_rw [hih]
    let V := { x : X // x ∈ (Term.app f args).varList }
    let Vi (i : Fin (S.arity f)) := { x : X // x ∈ (args i).varList }
    have hmem_iff : ∀ x : X, x ∈ (Term.app f args).varList ↔ ∃ i, x ∈ (args i).varList := by
      intro x; simp [Term.varList_app]
    have huniq : ∀ x : X, ∀ i j : Fin (S.arity f),
        x ∈ (args i).varList → x ∈ (args j).varList → i = j := by
      intro x i j hi hj
      by_contra hne
      exact hdisj i j hne hi hj
    let emb (i : Fin (S.arity f)) (y : Vi i) : V :=
      ⟨y.1, (hmem_iff y.1).2 ⟨i, y.2⟩⟩
    let eFun : (V → Q) ≃ (∀ i : Fin (S.arity f), Vi i → Q) :=
      { toFun := fun ρ i y ↦ ρ (emb i y)
        invFun := fun g v ↦
          let i := Classical.choose ((hmem_iff v.1).1 v.2)
          g i ⟨v.1, Classical.choose_spec ((hmem_iff v.1).1 v.2)⟩
        left_inv := fun ρ ↦ by funext ⟨x, hx⟩; rfl
        right_inv := fun g ↦ by
          funext i ⟨x, hx⟩
          dsimp only [emb]
          generalize_proofs hp pf
          have hi : Classical.choose hp = i := huniq x _ i (Classical.choose_spec hp) hx
          generalize Classical.choose hp = j at pf hi ⊢
          subst hi; rfl }
    have heval_app : ∀ ρ : V → Q,
        A.evalTermOnVars (.app f args) ρ =
          A.delta f fun i ↦ A.evalTermOnVars (args i) (eFun ρ i) := fun _ ↦ rfl
    let eTotal : { ρ : V → Q // A.evalTermOnVars (.app f args) ρ = q } ≃
        Σ u : { u : Fin (S.arity f) → Q // A.delta f u = q },
          ∀ i : Fin (S.arity f), { ρi : Vi i → Q // A.evalTermOnVars (args i) ρi = u.1 i } :=
      { toFun := fun ⟨ρ, hρ⟩ ↦
          ⟨⟨fun i ↦ A.evalTermOnVars (args i) (eFun ρ i), (heval_app ρ).symm.trans hρ⟩,
           fun i ↦ ⟨eFun ρ i, rfl⟩⟩
        invFun := fun ⟨⟨u, hu⟩, fρ⟩ ↦
          ⟨eFun.symm (fun i ↦ (fρ i).1), by
            rw [heval_app]
            refine Eq.trans ?_ hu
            congr 1; funext i
            have hinv : eFun (eFun.symm (fun j ↦ (fρ j).1)) i = (fρ i).1 :=
              congrFun (eFun.apply_symm_apply _) i
            rw [hinv, (fρ i).2]⟩
        left_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (eFun.symm_apply_apply ρ)
        right_inv := fun ⟨⟨u, hu⟩, fρ⟩ ↦ by
          have hinv : eFun (eFun.symm (fun j ↦ (fρ j).1)) = fun j ↦ (fρ j).1 :=
            eFun.apply_symm_apply _
          have hu_eq : (fun i ↦ A.evalTermOnVars (args i)
              (eFun (eFun.symm (fun j ↦ (fρ j).1)) i)) = u := by
            funext i
            rw [congrFun hinv i, (fρ i).2]
          apply Sigma.ext
          · exact Subtype.ext hu_eq
          · refine Function.hfunext rfl fun i₁ i₂ hi ↦ ?_
            subst hi
            refine (Subtype.heq_iff_coe_eq (fun _ ↦ by
              dsimp only
              rw [congrFun hu_eq i₁])).2 ?_
            exact congrFun hinv i₁ }
    have hfinVi : ∀ i : Fin (S.arity f), Finite (Vi i) :=
      fun i ↦ (List.finite_toSet (args i).varList).to_subtype
    let _ : ∀ i : Fin (S.arity f), Fintype (Vi i) := fun i ↦ Fintype.ofFinite (Vi i)
    rw [varStateCount, Nat.card_congr eTotal, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hprod : ∀ u : { u : Fin (S.arity f) → Q // A.delta f u = q },
        Fintype.card (∀ i : Fin (S.arity f),
          { ρi : Vi i → Q // A.evalTermOnVars (args i) ρi = u.1 i }) =
        ∏ i : Fin (S.arity f), A.varStateCount (args i) (u.1 i) := fun u ↦ by
      rw [Fintype.card_pi]
      exact Finset.prod_congr rfl fun i _ ↦ (Nat.card_eq_fintype_card).symm
    simp_rw [hprod]
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun u ↦ A.delta f u = q)
      (p := fun u ↦ A.delta f u = q)
      (fun u ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun u ↦ ∏ i : Fin (S.arity f), A.varStateCount (args i) (u i))

/-- Corollary (`main.tex:585-590`) decision procedure for consistency of a rule `l → r` where
`l` is linear and `r` is ground against a minimal DFTA `A`. -/
@[expose] def checkLinearGroundDP [Fintype Q] [DecidableEq Q] (A : DFTA S Q)
    (l : Term S X) (r : Tree S) : Bool :=
  decide (∀ q : Q, q ≠ A.evalTree r → A.countStatesDP l q = 0)

/-- Operation count of `checkLinearGroundDP A l r`: computing `countStatesDP A l`, evaluating
`A.evalTree r` (`r.size` table lookups), and scanning `|Q|` states. -/
@[expose] def checkLinearGroundDP_ops [Fintype Q] (A : DFTA S Q)
    (l : Term S X) (r : Tree S) : ℕ :=
  A.countStatesDP_ops l + r.size + Fintype.card Q

/-- **Operation bound for Corollary (`main.tex:585-590`)**: `checkLinearGroundDP` runs in
`O((|l| + |r|) · |A|)` operations. -/
theorem checkLinearGroundDP_ops_le (A : DFTA S Q) [Fintype S.Symbol] [Fintype Q] [Nonempty Q]
    (l : Term S X) (r : Tree S) :
    A.checkLinearGroundDP_ops l r ≤ 2 * A.tableSize * (l.size + r.size) := by
  have h1 := A.countStatesDP_ops_le l
  have hq : Fintype.card Q ≤ A.tableSize := Nat.le_add_right _ _
  have hqpos : 1 ≤ Fintype.card Q := Fintype.card_pos
  have hts : 1 ≤ A.tableSize := le_trans hqpos hq
  have hrpos : 1 ≤ r.size := r.size_pos
  have hrle : r.size ≤ A.tableSize * r.size := Nat.le_mul_of_pos_left _ hts
  have hqle : Fintype.card Q ≤ A.tableSize * r.size :=
    hq.trans (Nat.le_mul_of_pos_right _ hrpos)
  simp only [checkLinearGroundDP_ops]
  nlinarith

/-- **Correctness of Corollary (`main.tex:585-590`)**: for a minimal DFTA `A`, linear term `l`,
and ground term `r`, `checkLinearGroundDP A l r = true` iff the rule `l → r` is consistent with
`L(A)`. -/
theorem checkLinearGroundDP_eq_true_iff [Fintype Q] [DecidableEq Q]
    {A : DFTA S Q} (hmin : A.IsMinimal A.lang) {l : Term S X} (hlin : l.IsLinear) (r : Tree S) :
    A.checkLinearGroundDP l r = true ↔
      Consistent ({⟨l, Term.ofTree r⟩} : TRS S X) A.lang := by
  classical
  rw [checkLinearGroundDP, decide_eq_true_eq, consistent_iff_evalTerm_eq hmin]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    funext ρ
    rw [A.evalTerm_ofTree]
    by_contra hne
    let q := A.evalTerm l ρ
    have hzero : A.varStateCount l q = 0 := by
      rw [← A.countStatesDP_eq_varStateCount hlin q]
      exact h q hne
    have hmem : Nonempty { ρ' : { x : X // x ∈ l.varList } → Q //
        A.evalTermOnVars l ρ' = q } :=
      ⟨⟨fun x ↦ ρ x.1, A.evalTermOnVars_restrict l ρ⟩⟩
    have hfinV : Finite { x : X // x ∈ l.varList } :=
      (List.finite_toSet l.varList).to_subtype
    have hpos : 0 < A.varStateCount l q := Nat.card_pos
    omega
  · intro heq q hne
    rw [A.countStatesDP_eq_varStateCount hlin q, varStateCount]
    have hempty : IsEmpty { ρ : { x : X // x ∈ l.varList } → Q //
        A.evalTermOnVars l ρ = q } := by
      refine ⟨fun ⟨ρ, hρ⟩ ↦ hne ?_⟩
      let ρext : X → Q := fun x ↦ if hx : x ∈ l.varList then ρ ⟨x, hx⟩ else q
      have h1 := congrFun heq ρext
      rw [A.evalTerm_ofTree, ← A.evalTermOnVars_restrict] at h1
      have hres : (fun x : { x : X // x ∈ l.varList } ↦ ρext x.1) = ρ := by
        funext ⟨x, hx⟩; simp [ρext, hx]
      rw [hres] at h1
      exact hρ.symm.trans h1
    exact Nat.card_of_isEmpty

/-! ### State subsumption, greatest fixed point, and positive consistency (Section 3.2) -/

/-- State subsumption order `q₁ ≤_A q₂` (`main.tex:604-608`): for all trees `t₁, t₂` evaluating
to `q₁, q₂` and every context `c`, `c(t₁) ∈ L(A) → c(t₂) ∈ L(A)`. -/
def StateSubsumed (A : DFTA S Q) (q₁ q₂ : Q) : Prop :=
  ∀ t₁ t₂ : Tree S, A.evalTree t₁ = q₁ → A.evalTree t₂ = q₂ →
    ∀ c : Context S, c.plug t₁ ∈ A.lang → c.plug t₂ ∈ A.lang

theorem stateSubsumed_iff (A : DFTA S Q) (q₁ q₂ : Q) :
    A.StateSubsumed q₁ q₂ ↔
      ∀ t₁ t₂ : Tree S, A.evalTree t₁ = q₁ → A.evalTree t₂ = q₂ →
        ∀ c : Context S, c.plug t₁ ∈ A.lang → c.plug t₂ ∈ A.lang :=
  Iff.rfl

/-- Direct context-level subsumption `∀ c, evalContext c q₁ ∈ accept → evalContext c q₂ ∈ accept`.
-/
def ContextSubsumed (A : DFTA S Q) (q₁ q₂ : Q) : Prop :=
  ∀ c : Context S, A.evalContext c q₁ ∈ A.accept → A.evalContext c q₂ ∈ A.accept

theorem contextSubsumed_iff (A : DFTA S Q) (q₁ q₂ : Q) :
    A.ContextSubsumed q₁ q₂ ↔
      ∀ c : Context S, A.evalContext c q₁ ∈ A.accept → A.evalContext c q₂ ∈ A.accept :=
  Iff.rfl

/-- On reachable states, `StateSubsumed` coincides with `ContextSubsumed`. -/
theorem stateSubsumed_iff_contextSubsumed (A : DFTA S Q) {q₁ q₂ : Q}
    (h₁ : A.Reachable q₁) (h₂ : A.Reachable q₂) :
    A.StateSubsumed q₁ q₂ ↔ A.ContextSubsumed q₁ q₂ := by
  constructor
  · intro h c hc
    obtain ⟨t₁, ht₁⟩ := (A.reachable_iff q₁).1 h₁
    obtain ⟨t₂, ht₂⟩ := (A.reachable_iff q₂).1 h₂
    have hmem : c.plug t₁ ∈ A.lang := by
      rw [A.mem_lang_iff, A.evalTree_plug, ht₁]; exact hc
    have hmem₂ := h t₁ t₂ ht₁ ht₂ c hmem
    rwa [A.mem_lang_iff, A.evalTree_plug, ht₂] at hmem₂
  · intro h t₁ t₂ ht₁ ht₂ c hc
    rw [A.mem_lang_iff, A.evalTree_plug, ht₁] at hc
    rw [A.mem_lang_iff, A.evalTree_plug, ht₂]
    exact h c hc

theorem stateSubsumed_refl (A : DFTA S Q) (q : Q) : A.StateSubsumed q q := by
  intro t₁ t₂ h₁ h₂ c hc
  rwa [A.mem_lang_iff, A.evalTree_plug, h₂, ← h₁, ← A.evalTree_plug, ← A.mem_lang_iff]

theorem stateSubsumed_trans (A : DFTA S Q) {q₁ q₂ q₃ : Q}
    (h₂ : A.Reachable q₂) (h12 : A.StateSubsumed q₁ q₂) (h23 : A.StateSubsumed q₂ q₃) :
    A.StateSubsumed q₁ q₃ := by
  intro t₁ t₃ ht₁ ht₃ c hc
  obtain ⟨t₂, ht₂⟩ := (A.reachable_iff q₂).1 h₂
  exact h23 t₂ t₃ ht₂ ht₃ c (h12 t₁ t₂ ht₁ ht₂ c hc)

/-- On a minimal DFTA, `StateSubsumed` is antisymmetric (hence a partial order on `Q`). -/
theorem stateSubsumed_antisymm {A : DFTA S Q} (hmin : A.IsMinimal A.lang) {q₁ q₂ : Q}
    (h12 : A.StateSubsumed q₁ q₂) (h21 : A.StateSubsumed q₂ q₁) : q₁ = q₂ := by
  have hr₁ := (A.allReachable_iff).1 hmin.allReachable q₁
  have hr₂ := (A.allReachable_iff).1 hmin.allReachable q₂
  have hc12 := (A.stateSubsumed_iff_contextSubsumed hr₁ hr₂).1 h12
  have hc21 := (A.stateSubsumed_iff_contextSubsumed hr₂ hr₁).1 h21
  exact (A.distinguishable_iff).1 hmin.distinguishable q₁ q₂
    ((A.stateEquiv_iff q₁ q₂).2 fun c ↦ ⟨hc12 c, hc21 c⟩)

/-- One refinement step of the greatest fixed-point computation for `≤_A` (`main.tex:610-617`). -/
def subsumedStep (A : DFTA S Q) (R : Q → Q → Prop) (q₁ q₂ : Q) : Prop :=
  R q₁ q₂ ∧ (q₁ ∈ A.accept → q₂ ∈ A.accept) ∧
    ∀ (f : S.Symbol) (idx : Fin (S.arity f)) (sibs : (j : Fin (S.arity f)) → j ≠ idx → Q),
      (∀ j hj, A.Reachable (sibs j hj)) →
      R (A.delta f fun j ↦ if h : j = idx then q₁ else sibs j h)
        (A.delta f fun j ↦ if h : j = idx then q₂ else sibs j h)

theorem subsumedStep_iff (A : DFTA S Q) (R : Q → Q → Prop) (q₁ q₂ : Q) :
    A.subsumedStep R q₁ q₂ ↔
      R q₁ q₂ ∧ (q₁ ∈ A.accept → q₂ ∈ A.accept) ∧
        ∀ (f : S.Symbol) (idx : Fin (S.arity f)) (sibs : (j : Fin (S.arity f)) → j ≠ idx → Q),
          (∀ j hj, A.Reachable (sibs j hj)) →
          R (A.delta f fun j ↦ if h : j = idx then q₁ else sibs j h)
            (A.delta f fun j ↦ if h : j = idx then q₂ else sibs j h) :=
  Iff.rfl

/-- `k`-th iterate of greatest fixed-point refinement starting from the universal relation. -/
def subsumedIter (A : DFTA S Q) : ℕ → Q → Q → Prop
  | 0, _, _ => True
  | k + 1, q₁, q₂ => A.subsumedStep (A.subsumedIter k) q₁ q₂

theorem subsumedIter_zero (A : DFTA S Q) (q₁ q₂ : Q) :
    A.subsumedIter 0 q₁ q₂ ↔ True :=
  Iff.rfl

theorem subsumedIter_succ (A : DFTA S Q) (k : ℕ) (q₁ q₂ : Q) :
    A.subsumedIter (k + 1) q₁ q₂ ↔ A.subsumedStep (A.subsumedIter k) q₁ q₂ :=
  Iff.rfl

theorem subsumedIter_antitone (A : DFTA S Q) {k : ℕ} {q₁ q₂ : Q}
    (h : A.subsumedIter (k + 1) q₁ q₂) : A.subsumedIter k q₁ q₂ :=
  h.1

theorem contextSubsumed_imp_subsumedIter (A : DFTA S Q) (k : ℕ) {q₁ q₂ : Q}
    (h : A.ContextSubsumed q₁ q₂) : A.subsumedIter k q₁ q₂ := by
  induction k generalizing q₁ q₂ with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih h, h .hole, fun f idx sibs hsibs ↦ ih fun c hc ↦ ?_⟩
    let ts : (j : Fin (S.arity f)) → j ≠ idx → Tree S :=
      fun j hj ↦ Classical.choose ((A.reachable_iff _).1 (hsibs j hj))
    have hts : ∀ j hj, A.evalTree (ts j hj) = sibs j hj :=
      fun j hj ↦ Classical.choose_spec ((A.reachable_iff _).1 (hsibs j hj))
    let c' : Context S := c.comp (.node f idx ts .hole)
    have h1 : A.evalContext c' q₁ =
        A.evalContext c (A.delta f fun j ↦ if h : j = idx then q₁ else sibs j h) := by
      simp only [c', evalContext_comp, evalContext_node, evalContext_hole]
      congr 1; congr 1; funext j; split_ifs with hj
      · rfl
      · exact hts j hj
    have h2 : A.evalContext c' q₂ =
        A.evalContext c (A.delta f fun j ↦ if h : j = idx then q₂ else sibs j h) := by
      simp only [c', evalContext_comp, evalContext_node, evalContext_hole]
      congr 1; congr 1; funext j; split_ifs with hj
      · rfl
      · exact hts j hj
    rw [← h2]
    exact h c' (h1.symm ▸ hc)

private theorem postFixed_evalContext (A : DFTA S Q) {R : Q → Q → Prop}
    (hfp : ∀ q₁ q₂, R q₁ q₂ → A.subsumedStep R q₁ q₂)
    (c : Context S) {q₁ q₂ : Q} (hR : R q₁ q₂) :
    R (A.evalContext c q₁) (A.evalContext c q₂) := by
  induction c with
  | hole => exact hR
  | node f idx sibs inner ih =>
    simp only [evalContext_node]
    exact (hfp _ _ ih).2.2 f idx (fun j hj ↦ A.evalTree (sibs j hj))
      (fun j hj ↦ A.reachable_evalTree (sibs j hj))

private theorem postFixed_imp_contextSubsumed (A : DFTA S Q) {R : Q → Q → Prop}
    (hfp : ∀ q₁ q₂, R q₁ q₂ → A.subsumedStep R q₁ q₂)
    {q₁ q₂ : Q} (hR : R q₁ q₂) : A.ContextSubsumed q₁ q₂ :=
  fun c ↦ (hfp _ _ (postFixed_evalContext A hfp c hR)).2.1

/-- **Greatest fixed-point characterization of `≤_A`** (`main.tex:610-617`): after `|Q|^2 + 1`
iterations, `subsumedIter` coincides with `ContextSubsumed`. -/
theorem subsumedIter_card_sq_iff [Fintype Q] (A : DFTA S Q) (q₁ q₂ : Q) :
    A.subsumedIter (Fintype.card Q ^ 2 + 1) q₁ q₂ ↔ A.ContextSubsumed q₁ q₂ := by
  classical
  refine ⟨fun h ↦ ?_, A.contextSubsumed_imp_subsumedIter _⟩
  let Sset (k : ℕ) : Finset (Q × Q) := Finset.univ.filter fun p ↦ A.subsumedIter k p.1 p.2
  have hanti : ∀ k, Sset (k + 1) ⊆ Sset k := fun k p hp ↦ by
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact A.subsumedIter_antitone hp
  have hstab : ∃ k ≤ Fintype.card Q ^ 2, Sset (k + 1) = Sset k := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ≤ Fintype.card Q ^ 2, (Sset (k + 1)).card < (Sset k).card := by
      intro k hk
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hanti k, hno k hk⟩)
    have hdesc : ∀ k ≤ Fintype.card Q ^ 2 + 1, (Sset k).card + k ≤ (Sset 0).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hlt k (Nat.le_of_succ_le_succ hk)
        omega
    have hS0 : Sset 0 = Finset.univ := by
      ext p
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      trivial
    have h0 : (Sset 0).card = Fintype.card Q ^ 2 := by
      rw [hS0, Finset.card_univ, Fintype.card_prod, sq]
    have hfinal := hdesc (Fintype.card Q ^ 2 + 1) le_rfl
    omega
  rcases hstab with ⟨k, hk, heq⟩
  have hfp : ∀ a b, A.subsumedIter k a b → A.subsumedIter (k + 1) a b := by
    intro a b hab
    have hmem : (a, b) ∈ Sset k := by simp [Sset, hab]
    rw [← heq] at hmem
    simpa [Sset] using hmem
  have hle : A.subsumedIter (Fintype.card Q ^ 2 + 1) q₁ q₂ → A.subsumedIter k q₁ q₂ := by
    have hmono : ∀ m, A.subsumedIter (k + m) q₁ q₂ → A.subsumedIter k q₁ q₂ := by
      intro m
      induction m with
      | zero => exact id
      | succ m ih => intro hm; exact ih (A.subsumedIter_antitone hm)
    have hadd : k + (Fintype.card Q ^ 2 + 1 - k) = Fintype.card Q ^ 2 + 1 := by omega
    rw [← hadd]
    exact hmono (Fintype.card Q ^ 2 + 1 - k)
  exact postFixed_imp_contextSubsumed A hfp (hle h)

/-- Pointwise subsumption order `h₁ ≼_A h₂` on state transformations `(X → Q) → Q`
(`main.tex:621-626`). -/
def TransformSubsumed (A : DFTA S Q) (h₁ h₂ : (X → Q) → Q) : Prop :=
  ∀ ρ : X → Q, A.StateSubsumed (h₁ ρ) (h₂ ρ)

theorem transformSubsumed_iff (A : DFTA S Q) (h₁ h₂ : (X → Q) → Q) :
    A.TransformSubsumed h₁ h₂ ↔ ∀ ρ : X → Q, A.StateSubsumed (h₁ ρ) (h₂ ρ) :=
  Iff.rfl

/-- General (non-minimal) characterization of positive consistency of a TRS `R` with `A.lang`. -/
theorem posConsistent_iff_contextSubsumed_reachable (A : DFTA S Q) (R : TRS S X) :
    PosConsistent R A.lang ↔
      ∀ r ∈ R, ∀ ρ : X → Q, (∀ x, A.Reachable (ρ x)) →
        A.ContextSubsumed (A.evalTerm r.lhs ρ) (A.evalTerm r.rhs ρ) := by
  rw [posConsistent_iff_step]
  constructor
  · intro hpos r hr ρ hρ c hc
    have hchoose : ∀ x : X, ∃ t : Tree S, A.evalTree t = ρ x :=
      fun x ↦ (A.reachable_iff (ρ x)).1 (hρ x)
    let σ : X → Tree S := fun x ↦ Classical.choose (hchoose x)
    have hσ : ∀ x, A.evalTree (σ x) = ρ x := fun x ↦ Classical.choose_spec (hchoose x)
    have hstep : GroundStep R (c.plug (r.lhs.subst σ)) (c.plug (r.rhs.subst σ)) :=
      (GroundStep.rule hr σ).plug c
    have hmem := hpos _ _ hstep
    simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, DFTA.evalTree_subst] at hmem
    have hfun : (fun x ↦ A.evalTree (σ x)) = ρ := funext hσ
    rw [hfun] at hmem
    exact hmem hc
  · intro hsub s t hstep hs
    rw [groundStep_iff_exists_context] at hstep
    rcases hstep with ⟨c, r, hr, σ, rfl, rfl⟩
    simp only [DFTA.mem_lang_iff, DFTA.evalTree_plug, DFTA.evalTree_subst] at hs ⊢
    exact hsub r hr (fun x ↦ A.evalTree (σ x)) (fun x ↦ A.reachable_evalTree (σ x)) c hs

/-- **Lemma `l:compute-inconsistency-witnesses-positive`** (`main.tex:630-635`): for a minimal
DFTA `A` over `S`, a TRS `R` over `S` is positively consistent with `L(A)` if and only if
`\vec{\delta}_A(l) \preccurlyeq_A \vec{\delta}_A(r)` for every rule `l → r ∈ R`. -/
theorem posConsistent_iff_transformSubsumed {A : DFTA S Q} (hmin : A.IsMinimal A.lang)
    (R : TRS S X) :
    PosConsistent R A.lang ↔
      ∀ r ∈ R, A.TransformSubsumed (A.evalTerm r.lhs) (A.evalTerm r.rhs) := by
  rw [A.posConsistent_iff_contextSubsumed_reachable]
  have hreach := (A.allReachable_iff).1 hmin.allReachable
  constructor
  · intro h r hr ρ
    exact (A.stateSubsumed_iff_contextSubsumed (hreach _) (hreach _)).2
      (h r hr ρ fun x ↦ hreach (ρ x))
  · intro h r hr ρ _
    exact (A.stateSubsumed_iff_contextSubsumed (hreach _) (hreach _)).1 (h r hr ρ)

private theorem evalTerm_compl (A : DFTA S Q) (t : Term S X) (ρ : X → Q) :
    A.compl.evalTerm t ρ = A.evalTerm t ρ := by
  induction t with
  | var x => rfl
  | app f args ih =>
    simp only [evalTerm_app, compl]
    congr 1; funext i; exact ih i

/-- Dual characterization of negative consistency for a minimal DFTA `A` (`main.tex:596-599`):
`R` is negatively consistent with `L(A)` iff `\vec{\delta}_A(r) \preccurlyeq_A \vec{\delta}_A(l)`
for every rule `l → r ∈ R`. -/
theorem negConsistent_iff_transformSubsumed_rev {A : DFTA S Q} (hmin : A.IsMinimal A.lang)
    (R : TRS S X) :
    NegConsistent R A.lang ↔
      ∀ r ∈ R, A.TransformSubsumed (A.evalTerm r.rhs) (A.evalTerm r.lhs) := by
  have hreach := (A.allReachable_iff).1 hmin.allReachable
  have hfin : Finite Q := ((A.isMinimal_iff A.lang).1 hmin).1
  rw [negConsistent_iff_posConsistent_compl, ← A.lang_compl]
  have hminC : A.compl.IsMinimal A.compl.lang := by
    have hreachC : A.compl.AllReachable := by
      rw [allReachable_iff]
      intro q
      obtain ⟨t, ht⟩ := (A.reachable_iff q).1 (hreach q)
      exact (A.compl.reachable_iff q).2 ⟨t, by simpa [evalTree_compl] using ht⟩
    have hdistC : A.compl.Distinguishable := by
      rw [A.compl.distinguishable_iff]
      intro q₁ q₂ hse
      apply (A.distinguishable_iff).1 hmin.distinguishable
      rw [A.stateEquiv_iff]
      intro c
      have hc := (A.compl.stateEquiv_iff q₁ q₂).1 hse c
      have hev : ∀ q, A.compl.evalContext c q = A.evalContext c q := fun q ↦ by
        clear hc
        induction c with
        | hole => rfl
        | node f idx sibs inner ih =>
          rw [evalContext_node, evalContext_node]
          change A.delta f (fun j ↦ if h : j = idx then A.compl.evalContext inner q
            else A.compl.evalTree (sibs j h)) = _
          congr 1; funext j; split_ifs with hj
          · exact ih
          · exact A.evalTree_compl (sibs j hj)
      rw [hev, hev] at hc
      exact not_iff_not.1 hc
    exact (isMinimal_iff_allReachable_distinguishable A.compl).2 ⟨hreachC, hdistC⟩
  rw [posConsistent_iff_transformSubsumed hminC]
  constructor
  · intro h r hr ρ
    have hsub := h r hr ρ
    intro t₁ t₂ ht₁ ht₂ c hc
    by_contra hnot
    have hsub' := hsub t₂ t₁
      (by rw [evalTree_compl, evalTerm_compl]; exact ht₂)
      (by rw [evalTree_compl, evalTerm_compl]; exact ht₁) c
    rw [lang_compl] at hsub'
    exact hsub' hnot hc
  · intro h r hr ρ
    have hsub := h r hr ρ
    intro t₁ t₂ ht₁ ht₂ c hc
    rw [lang_compl] at hc ⊢
    intro hmem
    exact hc (hsub t₂ t₁
      (by rw [← evalTree_compl, ← evalTerm_compl]; exact ht₂)
      (by rw [← evalTree_compl, ← evalTerm_compl]; exact ht₁) c hmem)

/-- Cumulative state-counting function `\Sigma\#_A[t](q) = \sum_{q \le_A q'} \#_A[t](q')`
(`main.tex:710-712`). -/
noncomputable def cumStateCount [Fintype Q] (A : DFTA S Q) (t : Term S X) (q : Q) : ℕ := by
  classical
  exact ∑ q' ∈ Finset.univ.filter (fun q' ↦ A.StateSubsumed q q'), A.stateCount t q'

/-- **Lemma (`main.tex:714-717`)**: if `\vec{\delta}_A(l) \preccurlyeq_A \vec{\delta}_A(r)`, then
`\#_A[l](q) \le \Sigma\#_A[r](q)` for every state `q`. -/
theorem stateCount_le_cumStateCount [Fintype Q] [Finite X] (A : DFTA S Q) {l r : Term S X}
    (h : A.TransformSubsumed (A.evalTerm l) (A.evalTerm r)) (q : Q) :
    A.stateCount l q ≤ A.cumStateCount r q := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let Lset : Finset (X → Q) := Finset.univ.filter fun ρ ↦ A.evalTerm l ρ = q
  let Rset (q' : Q) : Finset (X → Q) := Finset.univ.filter fun ρ ↦ A.evalTerm r ρ = q'
  let Sqs : Finset Q := Finset.univ.filter fun q' ↦ A.StateSubsumed q q'
  have hL : A.stateCount l q = Lset.card := by
    rw [stateCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : ∀ q', A.stateCount r q' = (Rset q').card := fun q' ↦ by
    rw [stateCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : Lset ⊆ Sqs.biUnion Rset := by
    intro ρ hρ
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    simp only [Finset.mem_biUnion, Sqs, Rset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨A.evalTerm r ρ, hρ ▸ h ρ, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Sqs : Set Q) Rset := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ρ h₁ h₂
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hL, cumStateCount]
  calc Lset.card
      ≤ (Sqs.biUnion Rset).card := Finset.card_le_card hsub
    _ = ∑ q' ∈ Sqs, (Rset q').card := Finset.card_biUnion hdisj
    _ = ∑ q' ∈ Sqs, A.stateCount r q' := Finset.sum_congr rfl fun q' _ ↦ (hR q').symm

end DFTA

/-! ### Formalization note: ground-RHS positive vs. full consistency (`main.tex:665-667`) -/

/-- Two-constant signature `{a, b}` witnessing the distinction between positive and full
consistency for ground right-hand sides `r ∈ L`. -/
@[expose] def twoConstSig : Signature.{0} where
  Symbol := Bool
  arity _ := 0

/-- Minimal 2-state DFTA over `twoConstSig` accepting only the constant `true` (`a`). -/
@[expose] def twoConstDFTA : DFTA twoConstSig Bool where
  accept := {true}
  delta b _ := b

/-- **Counterexample to the prose observation at `main.tex:665-667`**: for the signature
`{a, b}`, minimal DFTA accepting `{a}`, and ground rule `b → a` (where `r = a ∈ L`), the rule is
positively consistent with `L` (`b ∉ L`, so `s ∈ L → t ∈ L` holds vacuously on rewrites), yet not
fully consistent with `L` (`b → a` maps `b ∉ L` to `a ∈ L`). -/
theorem ground_rhs_posConsistent_not_consistent_counterexample :
    let aTree : Tree twoConstSig := Term.constTree true rfl
    let bTree : Tree twoConstSig := Term.constTree false rfl
    let R : TRS twoConstSig Empty := {⟨bTree, aTree⟩}
    twoConstSig.HasConstant ∧
      twoConstDFTA.IsMinimal twoConstDFTA.lang ∧
      aTree ∈ twoConstDFTA.lang ∧
      PosConsistent R twoConstDFTA.lang ∧
      ¬ Consistent R twoConstDFTA.lang := by
  intro aTree bTree R
  have hconst : twoConstSig.HasConstant := (twoConstSig.hasConstant_iff).2 ⟨true, rfl⟩
  have hreach : twoConstDFTA.AllReachable := by
    rw [DFTA.allReachable_iff]
    intro q
    exact (twoConstDFTA.reachable_iff q).2 ⟨Term.constTree q rfl, rfl⟩
  have hdist : twoConstDFTA.Distinguishable := by
    rw [twoConstDFTA.distinguishable_iff]
    intro q₁ q₂ hse
    have h0 := (twoConstDFTA.stateEquiv_iff q₁ q₂).1 hse .hole
    cases q₁ <;> cases q₂ <;> simp [twoConstDFTA] at h0 ⊢
  have hmin : twoConstDFTA.IsMinimal twoConstDFTA.lang :=
    (DFTA.isMinimal_iff_allReachable_distinguishable twoConstDFTA).2 ⟨hreach, hdist⟩
  have ha : aTree ∈ twoConstDFTA.lang := by
    rw [twoConstDFTA.mem_lang_iff]; rfl
  have hbnot : bTree ∉ twoConstDFTA.lang := by
    rw [twoConstDFTA.mem_lang_iff]
    change false ∉ ({true} : Set Bool)
    simp
  have hpos : PosConsistent R twoConstDFTA.lang := by
    rw [posConsistent_iff_step]
    intro s t hstep hs
    rw [groundStep_iff_exists_context] at hstep
    rcases hstep with ⟨c, r, hr, σ, rfl, rfl⟩
    simp only [R, Set.mem_singleton_iff] at hr
    subst hr
    cases c with
    | hole =>
      have hb : bTree.subst σ = bTree := by
        conv_rhs => rw [← Term.subst_id bTree]
        exact Term.subst_congr fun x _ ↦ x.elim
      rw [Context.plug_hole, hb] at hs
      exact absurd hs hbnot
    | node f idx _ _ => exact idx.elim0
  have hnotcons : ¬ Consistent R twoConstDFTA.lang := by
    intro hcons
    have hstep : GroundStep R bTree aTree := by
      have h1 : bTree.subst Term.var = bTree := Term.subst_id bTree
      have h2 : aTree.subst Term.var = aTree := Term.subst_id aTree
      rw [← h1, ← h2]
      exact GroundStep.rule (Set.mem_singleton _) Term.var
    have hiff := (consistent_iff_step.1 hcons) bTree aTree hstep
    exact hbnot (hiff.2 ha)
  exact ⟨hconst, hmin, ha, hpos, hnotcons⟩

/-- **Sharp characterization for ground-RHS positive vs. full consistency**: when `r` is a ground
tree whose state `A.evalTree r` is `≤_A`-minimal among all states of a minimal DFTA `A` (for
instance, a dead/false state such as `⊥`), positive consistency and full consistency of `l → r`
do coincide. -/
theorem posConsistent_iff_consistent_of_ground_rhs_minimal_state
    {S : Signature.{u}} {Q : Type v} {X : Type w}
    {A : DFTA S Q} (hmin : A.IsMinimal A.lang) (l : Term S X) (r : Tree S)
    (hle : ∀ q : Q, A.StateSubsumed q (A.evalTree r) → q = A.evalTree r) :
    PosConsistent ({⟨l, Term.ofTree r⟩} : TRS S X) A.lang ↔
      Consistent ({⟨l, Term.ofTree r⟩} : TRS S X) A.lang := by
  rw [A.posConsistent_iff_transformSubsumed hmin, consistent_iff_evalTerm_eq hmin]
  simp only [Set.mem_singleton_iff, forall_eq, DFTA.transformSubsumed_iff]
  constructor
  · intro h
    funext ρ
    rw [A.evalTerm_ofTree]
    exact hle (A.evalTerm l ρ) (by simpa only [A.evalTerm_ofTree] using h ρ)
  · intro h ρ
    rw [congrFun h ρ]
    exact A.stateSubsumed_refl _

end Papers.arxiv_2605_07710
