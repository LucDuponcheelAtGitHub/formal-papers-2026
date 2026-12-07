module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13392.Tightening

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAC Tightening Algorithm (`FindTriplets`) and Convex-Hull Bound Increase (Section 4)

This module formalizes Section 4 (`main.tex:425-466`) and the convex-hull tightening argument
(`main.tex:818`) of Asaf Lev-Ran, Pavel Arkhipov, and Vladimir Kolmogorov, *Tighter relaxations
for MAP-MRF optimization via Singleton Arc Consistency* (`arXiv:2605.13392`):

- Exact equivalence between empty AC closure after fixing `r = s` and existence of an
  `ACDeletionSeq` (`nonempty_acDeletionSeq_iff`), plus AC-preprocessing invariance
  (`acClosure_fixLabel_acClosure_rel`, `isNonemptyCSP_acClosure_fixLabel_acClosure`).
- Sub-DAG message lifting (`restrictMsg`, `reparamDelta_restrictMsg`), dual-bound invariance under
  zero-extension (`dualBound_extendCost`), convex-hull node tightening (`sac_node_tightening`),
  and strict dual bound increase when `ℒ_r = 𝒴_r` (`sac_strict_bound_increase`).
- Algorithm 1 (`FindTriplets`, `main.tex:430-457`): active inconsistent labels `sacActiveLabels`
  (`ℒ_r`), triplet sets `sacNodeTriplets` (`𝒜_r`), touched pairs `sacNodeTouchedPairs`
  (Footnote 1), priority ordering `IsValidSACOrder` (`⪯`), and greedy disjoint triplet selection
  `findTriplets` (`𝒜`).
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section ACClosureEquivDeletionSeq

variable {V : Type*} {X : V → Type*} [DecidableEq V]

private theorem cspEps_congr [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (F : Finset (Finset V)) (θ : CostVec X) (ε : ℝ)
    {α β : Finset V} (hαβ : α = β) {x : LocalLabeling X α} {y : LocalLabeling X β}
    (hxy : ∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) :
    x ∈ (cspEps F θ ε).rel α ↔ y ∈ (cspEps F θ ε).rel β := by
  subst hαβ
  have heq : x = y := funext fun w ↦ hxy w.1 w.2 w.2
  subst heq
  rfl

omit [DecidableEq V] in
private theorem mem_unaryDomain_cast {I : CSPInstance X} {u v : V} (h : u = v) {a : X u}
    (ha : a ∈ unaryDomain I u) : h ▸ a ∈ unaryDomain I v := by
  cases h; exact ha

omit [DecidableEq V] in
private theorem mem_unaryDomain_of_sigma_eq {I : CSPInstance X} {u v : V} {a : X u} {b : X v}
    (h : (⟨u, a⟩ : Sigma X) = ⟨v, b⟩) (hb : b ∈ unaryDomain I v) : a ∈ unaryDomain I u := by
  rcases Sigma.mk.inj_iff.mp h with ⟨rfl, heq⟩
  cases eq_of_heq heq
  exact hb

private theorem mem_pairDomain_cast {I : CSPInstance X} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) {h1 : u₁ ≠ v₁} {h2 : u₂ ≠ v₂} {a : X u₁} {b : X v₁}
    (hab : (a, b) ∈ pairDomain I h1) : (hu ▸ a, hv ▸ b) ∈ pairDomain I h2 := by
  cases hu; cases hv; exact hab

/-- Every unary domain `𝒴_v` of `CSP_ε^{≤ 2}(θ)` is nonempty whenever `ε ≥ 0`. -/
theorem cspEps_unaryDomain_nonempty [Fintype V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : CostVec X) {ε : ℝ} (hε : 0 ≤ ε) (v : V) :
    (unaryDomain (cspEps (graphFactors G) θ ε) v).Nonempty := by
  obtain ⟨x, hx⟩ := exists_eq_factorMin θ {v}
  refine ⟨evalSingleton x, ?_⟩
  change θ {v} (mkSingleton v (evalSingleton x)) ≤ factorMin θ {v} + ε
  rw [mkSingleton_evalSingleton, hx]
  linarith

/-- Running AC before fixing `r = s` (for `s ∈ 𝒴_r`) yields the same AC closure on all factors of
`G` as fixing `r = s` directly (`main.tex:436-441`). -/
theorem acClosure_fixLabel_acClosure_rel [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : CSPInstance X} (hF : I.factors = graphFactors G) {r : V} {s : X r}
    (hs : s ∈ unaryDomain I r) :
    ∀ α ∈ graphFactors G,
      (acClosure G (fixLabel (acClosure G I) r s)).rel α =
      (acClosure G (fixLabel I r s)).rel α := by
  have hsub_ac : SubInstance (acClosure G I) I := jacClosure_subInstance hF
  have hfix_sub : SubInstance (fixLabel (acClosure G I) r s) (fixLabel I r s) := by
    refine ⟨hF.symm, fun α hα x hx ↦ ?_⟩
    by_cases hαr : α = {r}
    · subst hαr
      rw [mem_fixLabel_rel_self] at hx ⊢
      exact hx
    · rw [fixLabel_rel_ne _ _ _ hαr] at hx ⊢
      exact hsub_ac.2 α hα hx
  have h1 : SubInstance (acClosure G (fixLabel (acClosure G I) r s))
      (acClosure G (fixLabel I r s)) :=
    jacClosure_mono hfix_sub
  have h2 : SubInstance (acClosure G (fixLabel I r s))
      (acClosure G (fixLabel (acClosure G I) r s)) := by
    apply subInstance_jacClosure _ (jacClosure_isJArcConsistent (graphDAG G) _)
    have hsub_fix : SubInstance (acClosure G (fixLabel I r s)) (fixLabel I r s) :=
      jacClosure_subInstance hF
    have hsub_I : SubInstance (acClosure G (fixLabel I r s)) I := by
      refine ⟨hF.symm, fun α hα x hx ↦ ?_⟩
      have hx' := hsub_fix.2 α hα hx
      by_cases hαr : α = {r}
      · subst hαr
        have hxs : x = mkSingleton r s := (mem_fixLabel_rel_self I r s x).mp hx'
        subst hxs
        exact hs
      · rwa [fixLabel_rel_ne _ _ _ hαr] at hx'
    have hsub_acI : SubInstance (acClosure G (fixLabel I r s)) (acClosure G I) :=
      subInstance_jacClosure hsub_I (jacClosure_isJArcConsistent (graphDAG G) _)
    refine ⟨rfl, fun α hα x hx ↦ ?_⟩
    by_cases hαr : α = {r}
    · subst hαr
      have hx' := hsub_fix.2 {r} hα hx
      rw [mem_fixLabel_rel_self] at hx' ⊢
      exact hx'
    · rw [fixLabel_rel_ne _ _ _ hαr]
      exact hsub_acI.2 α hα hx
  intro α hα
  exact Set.Subset.antisymm (h1.2 α hα) (h2.2 α hα)

/-- Non-emptiness of AC after fixing `r = s` (`s ∈ 𝒴_r`) is invariant under AC preprocessing. -/
theorem isNonemptyCSP_acClosure_fixLabel_acClosure [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : CSPInstance X} (hF : I.factors = graphFactors G) {r : V} {s : X r}
    (hs : s ∈ unaryDomain I r) :
    IsNonemptyCSP (acClosure G (fixLabel (acClosure G I) r s)) ↔
      IsNonemptyCSP (acClosure G (fixLabel I r s)) := by
  have hrel := acClosure_fixLabel_acClosure_rel G hF hs
  constructor <;> intro hne α hα
  · rw [← hrel α hα]
    exact hne α hα
  · rw [hrel α hα]
    exact hne α hα

variable [Fintype V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Existence of an `ACDeletionSeq` implies that running AC after fixing `r = s` produces an
empty CSP instance (`main.tex:390`). -/
theorem not_isNonemptyCSP_acClosure_of_acDeletionSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {r : V} {s : X r}
    (seq : ACDeletionSeq G θ ε r s) :
    ¬ IsNonemptyCSP (acClosure G (fixLabel (cspEps (graphFactors G) θ ε) r s)) := by
  intro hne
  let I := cspEps (graphFactors G) θ ε
  let J := acClosure G (fixLabel I r s)
  have hJ_sub_fix : SubInstance J (fixLabel I r s) := jacClosure_subInstance rfl
  have hJ_ac : IsArcConsistent G J := jacClosure_isJArcConsistent (graphDAG G) _
  have hJ_congr : ∀ {α β : Finset V}, α = β →
      ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
      (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) → (x ∈ J.rel α ↔ y ∈ J.rel β) := by
    intro α β hαβ x y hxy
    subst hαβ
    have heq : x = y := funext fun w ↦ hxy w.1 w.2 w.2
    subst heq
    rfl
  have hacPair := ((isArcConsistent_iff G hJ_congr).mp hJ_ac).2
  have hJr_sub : ∀ a ∈ unaryDomain J r, a = s := by
    intro a ha
    have ha' := hJ_sub_fix.2 {r} (singleton_mem_graphFactors G r) ha
    have heq : mkSingleton r a = mkSingleton r s := (mem_fixLabel_rel_self I r s _).mp ha'
    simpa [evalSingleton_mkSingleton] using congrArg evalSingleton heq
  have hs_in_Jr : s ∈ unaryDomain J r := by
    obtain ⟨x, hx⟩ := hne {r} (singleton_mem_graphFactors G r)
    have hxs : evalSingleton x = s := hJr_sub (evalSingleton x)
      (by change mkSingleton r (evalSingleton x) ∈ J.rel {r}; rwa [mkSingleton_evalSingleton])
    change mkSingleton r s ∈ J.rel {r}
    rwa [← hxs, mkSingleton_evalSingleton]
  have hJ_sub_I_u : ∀ v, v ≠ r → ∀ a ∈ unaryDomain J v, a ∈ unaryDomain I v := by
    intro v hv a ha
    have ha' := hJ_sub_fix.2 {v} (singleton_mem_graphFactors G v) ha
    have hnev : ({v} : Finset V) ≠ {r} := fun h ↦
      hv (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self v))
    rwa [mem_unaryDomain_iff, ← fixLabel_rel_ne I r s hnev]
  have hJ_sub_I_p : ∀ {u v : V} (hadj : G.Adj u v) (a : X u) (b : X v),
      (a, b) ∈ pairDomain J hadj.ne → (a, b) ∈ pairDomain I hadj.ne := by
    intro u v hadj a b hab
    have hab' := hJ_sub_fix.2 {u, v} (pair_mem_graphFactors G hadj) hab
    have hne : ({u, v} : Finset V) ≠ {r} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_pair hadj.ne, Finset.card_singleton] at hc; omega
    rwa [mem_pairDomain_iff, ← fixLabel_rel_ne I r s hne]
  have hnot_del : ∀ k : ℕ, (hk : k + 1 < seq.len) →
      seq.label ⟨k, Nat.lt_of_succ_lt hk⟩ ∉ unaryDomain J (seq.vert ⟨k, Nat.lt_of_succ_lt hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hmem
      let i : Fin seq.len := ⟨k, Nat.lt_of_succ_lt hk⟩
      have hadj : G.Adj (seq.cause i) (seq.vert i) := seq.adj_step i hk
      obtain ⟨b, hb_pair⟩ := (hacPair (seq.vert i) (seq.cause i) hadj.symm).2 (seq.label i) hmem
      have hb_sym : (b, seq.label i) ∈ pairDomain J hadj.ne :=
        (pairDomain_comm _ _ _ _ hJ_congr).mp hb_pair
      have hb_u : b ∈ unaryDomain J (seq.cause i) :=
        (hacPair (seq.cause i) (seq.vert i) hadj).1 b (seq.label i) hb_sym
      have hb_I : (b, seq.label i) ∈ pairDomain I hadj.ne := hJ_sub_I_p hadj b (seq.label i) hb_sym
      by_cases hcr : seq.cause i = r
      · have hbr : hcr ▸ b = s := hJr_sub (hcr ▸ b) (mem_unaryDomain_cast hcr hb_u)
        have hbeq : b = hcr.symm ▸ s := eq_of_heq
          (((eqRec_heq hcr b).symm.trans (heq_of_eq hbr)).trans (eqRec_heq hcr.symm s).symm)
        exact (seq.justified_step i hk).1 hcr (hbeq ▸ hb_I)
      · have hb_uI : b ∈ unaryDomain I (seq.cause i) := hJ_sub_I_u (seq.cause i) hcr b hb_u
        obtain ⟨j, hji, hjeq⟩ := (seq.justified_step i hk).2 hcr b hb_uI hb_I
        have hj_lt : j.1 + 1 < seq.len := by have : j.1 < k := hji; omega
        exact ih j.1 hji hj_lt (mem_unaryDomain_of_sigma_eq hjeq hb_u)
  rcases seq.justified_last with ⟨hadj, hdir⟩ | ⟨_, hemp⟩
  · obtain ⟨b, hb_pair⟩ := (hacPair r (seq.cause seq.lastIdx) hadj.symm).2 s hs_in_Jr
    have hb_sym : (b, s) ∈ pairDomain J hadj.ne :=
      (pairDomain_comm _ _ _ _ hJ_congr).mp hb_pair
    have hb_u : b ∈ unaryDomain J (seq.cause seq.lastIdx) :=
      (hacPair (seq.cause seq.lastIdx) r hadj).1 b s hb_sym
    have hb_uI : b ∈ unaryDomain I (seq.cause seq.lastIdx) :=
      hJ_sub_I_u _ seq.last_cause_ne b hb_u
    have hb_I : (b, s) ∈ pairDomain I hadj.ne := hJ_sub_I_p hadj b s hb_sym
    obtain ⟨j, hj_lt, hjeq⟩ := hdir b hb_uI hb_I
    exact hnot_del j.1 hj_lt (mem_unaryDomain_of_sigma_eq hjeq hb_u)
  · obtain ⟨x, hx⟩ := hne {seq.cause seq.lastIdx} (singleton_mem_graphFactors G _)
    let b := evalSingleton x
    have hb_u : b ∈ unaryDomain J (seq.cause seq.lastIdx) := by
      change mkSingleton (seq.cause seq.lastIdx) (evalSingleton x) ∈ J.rel _
      rwa [mkSingleton_evalSingleton]
    have hb_uI : b ∈ unaryDomain I (seq.cause seq.lastIdx) :=
      hJ_sub_I_u _ seq.last_cause_ne b hb_u
    obtain ⟨j, hj_lt, hjeq⟩ := hemp b hb_uI
    exact hnot_del j.1 hj_lt (mem_unaryDomain_of_sigma_eq hjeq hb_u)

/-- If running AC after fixing `r = s` (`s ∈ 𝒴_r`) in `CSP_ε^{≤ 2}(θ)` produces an empty CSP
instance, then there exists an explicit `ACDeletionSeq G θ ε r s` (`main.tex:387-391`). -/
theorem acDeletionSeq_of_acClosure_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    (hs : s ∈ unaryDomain (cspEps (graphFactors G) θ ε) r)
    (hempty : ¬ IsNonemptyCSP (acClosure G (fixLabel (cspEps (graphFactors G) θ ε) r s))) :
    Nonempty (ACDeletionSeq G θ ε r s) := by
  classical
  let I := cspEps (graphFactors G) θ ε
  let Entry := Σ v : V, X v × V
  let R (del : List Entry) (v : V) : Set (X v) :=
    {a | a ∈ unaryDomain I v ∧ (∀ hv : v = r, hv ▸ a = s) ∧
      ∀ e ∈ del, (⟨e.1, e.2.1⟩ : Sigma X) ≠ ⟨v, a⟩}
  let remCard (del : List Entry) : ℕ :=
    ∑ v : V, (Finset.univ.filter (fun a : X v ↦ a ∈ R del v)).card
  let PrefixValid (del : List Entry) : Prop :=
    (∀ i j : Fin del.length,
      (⟨(del.get i).1, (del.get i).2.1⟩ : Sigma X) = ⟨(del.get j).1, (del.get j).2.1⟩ → i = j) ∧
    (∀ i : Fin del.length, (del.get i).1 ≠ r) ∧
    (∀ i : Fin del.length, (del.get i).2.1 ∈ unaryDomain I (del.get i).1) ∧
    (∀ i : Fin del.length, ∃ hadj : G.Adj (del.get i).2.2 (del.get i).1,
      (∀ hr : (del.get i).2.2 = r, (hr.symm ▸ s, (del.get i).2.1) ∉ pairDomain I hadj.ne) ∧
      ((del.get i).2.2 ≠ r →
        ∀ b ∈ unaryDomain I (del.get i).2.2,
          (b, (del.get i).2.1) ∈ pairDomain I hadj.ne →
          ∃ j : Fin del.length, j < i ∧
            (⟨(del.get j).1, (del.get j).2.1⟩ : Sigma X) = ⟨(del.get i).2.2, b⟩))
  have hmk : ∀ (del : List Entry), PrefixValid del →
      ∀ (uK : V) (huK_ne : uK ≠ r),
      ((∃ hadj : G.Adj uK r,
        ∀ b ∈ unaryDomain I uK, (b, s) ∈ pairDomain I hadj.ne →
          ∃ j : Fin del.length, (⟨(del.get j).1, (del.get j).2.1⟩ : Sigma X) = ⟨uK, b⟩) ∨
       ((∃ j : Fin del.length, (del.get j).1 = uK) ∧
        ∀ b ∈ unaryDomain I uK,
          ∃ j : Fin del.length, (⟨(del.get j).1, (del.get j).2.1⟩ : Sigma X) = ⟨uK, b⟩)) →
      Nonempty (ACDeletionSeq G θ ε r s) := by
    intro del ⟨hdist, hne_r, hmem_u, hadj_just⟩ uK huK_ne hlast_ok
    let L := del.length
    let vertFn : Fin (L + 1) → V := fun i ↦
      if h : i.1 < L then (del.get ⟨i.1, h⟩).1 else r
    let causeFn : Fin (L + 1) → V := fun i ↦
      if h : i.1 < L then (del.get ⟨i.1, h⟩).2.2 else uK
    let labelFn : (i : Fin (L + 1)) → X (vertFn i) := fun i ↦
      if h : i.1 < L then
        (show vertFn i = (del.get ⟨i.1, h⟩).1 by simp [vertFn, h]).symm ▸
          (del.get ⟨i.1, h⟩).2.1
      else
        (show vertFn i = r by simp [vertFn, h]).symm ▸ s
    refine ⟨{
      len := L + 1
      len_pos := Nat.succ_pos L
      vert := vertFn
      cause := causeFn
      label := labelFn
      distinct := fun i j hij ↦ by
        by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
        · have hi' : (⟨vertFn i, labelFn i⟩ : Sigma X) =
              ⟨(del.get ⟨i.1, hi⟩).1, (del.get ⟨i.1, hi⟩).2.1⟩ := by
            apply Sigma.ext (by simp [vertFn, hi])
            simp only [labelFn, hi, ↓reduceDIte]
            exact eqRec_heq _ _
          have hj' : (⟨vertFn j, labelFn j⟩ : Sigma X) =
              ⟨(del.get ⟨j.1, hj⟩).1, (del.get ⟨j.1, hj⟩).2.1⟩ := by
            apply Sigma.ext (by simp [vertFn, hj])
            simp only [labelFn, hj, ↓reduceDIte]
            exact eqRec_heq _ _
          have heq := hdist ⟨i.1, hi⟩ ⟨j.1, hj⟩ (hi'.symm.trans (hij.trans hj'))
          exact Fin.ext (Fin.mk.inj heq)
        · exfalso
          have hv1 : vertFn i = (del.get ⟨i.1, hi⟩).1 := by simp [vertFn, hi]
          have hv2 : vertFn j = r := by simp [vertFn, hj]
          exact hne_r ⟨i.1, hi⟩ (hv1.symm.trans ((congrArg Sigma.fst hij).trans hv2))
        · exfalso
          have hv1 : vertFn i = r := by simp [vertFn, hi]
          have hv2 : vertFn j = (del.get ⟨j.1, hj⟩).1 := by simp [vertFn, hj]
          exact hne_r ⟨j.1, hj⟩ (hv2.symm.trans ((congrArg Sigma.fst hij).symm.trans hv1))
        · exact Fin.ext (by omega)
      vert_ne_root := fun i hi ↦ by
        have hilt : i.1 < L := by omega
        simpa [vertFn, hilt] using hne_r ⟨i.1, hilt⟩
      label_mem_init := fun i hi ↦ by
        have hilt : i.1 < L := by omega
        simp only [labelFn, hilt, ↓reduceDIte]
        exact mem_unaryDomain_cast _ (hmem_u ⟨i.1, hilt⟩)
      adj_step := fun i hi ↦ by
        have hilt : i.1 < L := by omega
        simp only [causeFn, vertFn, hilt, ↓reduceDIte]
        exact (hadj_just ⟨i.1, hilt⟩).choose
      justified_step := fun i hi ↦ by
        have hilt : i.1 < L := by omega
        obtain ⟨hadj, h1, h2⟩ := hadj_just ⟨i.1, hilt⟩
        have hc_eq : causeFn i = (del.get ⟨i.1, hilt⟩).2.2 := by simp [causeFn, hilt]
        have hv_eq : vertFn i = (del.get ⟨i.1, hilt⟩).1 := by simp [vertFn, hilt]
        have hlab_cast : hv_eq ▸ labelFn i = (del.get ⟨i.1, hilt⟩).2.1 := by
          simp only [labelFn, hilt, ↓reduceDIte]
          exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
        constructor
        · intro hr hmem
          apply h1 (hc_eq.symm.trans hr)
          have hmem' := mem_pairDomain_cast (I := I) hc_eq hv_eq (h2 := hadj.ne) hmem
          have hfst : hc_eq ▸ hr.symm ▸ s = (hc_eq.symm.trans hr).symm ▸ s :=
            eq_of_heq ((eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
          rw [hfst, hlab_cast] at hmem'
          exact hmem'
        · intro hne b hbu hbp
          have hb_u' : hc_eq ▸ b ∈ unaryDomain I (del.get ⟨i.1, hilt⟩).2.2 :=
            mem_unaryDomain_cast hc_eq hbu
          have hb_p' : (hc_eq ▸ b, (del.get ⟨i.1, hilt⟩).2.1) ∈ pairDomain I hadj.ne := by
            have h := mem_pairDomain_cast (I := I) hc_eq hv_eq (h2 := hadj.ne) hbp
            rwa [hlab_cast] at h
          obtain ⟨j, hji, hjeq⟩ := h2 (hc_eq ▸ hne) (hc_eq ▸ b) hb_u' hb_p'
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hji, ?_⟩
          have hj_lt : j.1 < L := j.2
          have hj' : (⟨vertFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
              labelFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩ : Sigma X) =
              ⟨(del.get j).1, (del.get j).2.1⟩ := by
            apply Sigma.ext (by simp [vertFn, hj_lt])
            simp only [labelFn, hj_lt, ↓reduceDIte]
            exact eqRec_heq _ _
          exact hj'.trans (hjeq.trans (Sigma.ext hc_eq.symm (eqRec_heq _ _)))
      last_vert := by simp [vertFn]
      last_label := by
        have hn : ¬ L + 1 - 1 < L := by omega
        simp only [labelFn, hn, ↓reduceDIte]
        exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))
      last_cause_ne := by simp [causeFn, huK_ne]
      justified_last := by
        have hlast_c : causeFn ⟨L + 1 - 1, by omega⟩ = uK := by simp [causeFn]
        rcases hlast_ok with ⟨hadj, hdir⟩ | ⟨⟨j0, hj0⟩, hemp⟩
        · left
          refine ⟨hlast_c.symm ▸ hadj, fun b hbu hbp ↦ ?_⟩
          have hbu' : hlast_c ▸ b ∈ unaryDomain I uK := mem_unaryDomain_cast hlast_c hbu
          have hbp' : (hlast_c ▸ b, s) ∈ pairDomain I hadj.ne :=
            mem_pairDomain_cast (I := I) hlast_c rfl (h2 := hadj.ne) hbp
          obtain ⟨j, hjeq⟩ := hdir (hlast_c ▸ b) hbu' hbp'
          have hj_lt : j.1 < L := j.2
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, by dsimp; omega, ?_⟩
          have hj' : (⟨vertFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
              labelFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩ : Sigma X) =
              ⟨(del.get j).1, (del.get j).2.1⟩ := by
            apply Sigma.ext (by simp [vertFn, hj_lt])
            simp only [labelFn, hj_lt, ↓reduceDIte]
            exact eqRec_heq _ _
          exact hj'.trans (hjeq.trans (Sigma.ext hlast_c.symm (eqRec_heq _ _)))
        · right
          have hj0_lt : j0.1 < L := j0.2
          refine ⟨⟨⟨j0.1, Nat.lt_succ_of_lt j0.2⟩, by dsimp; omega, ?_⟩, fun b hbu ↦ ?_⟩
          · simp only [vertFn, hj0_lt, ↓reduceDIte]
            rw [hlast_c]
            exact hj0
          · have hbu' : hlast_c ▸ b ∈ unaryDomain I uK := mem_unaryDomain_cast hlast_c hbu
            obtain ⟨j, hjeq⟩ := hemp (hlast_c ▸ b) hbu'
            have hj_lt : j.1 < L := j.2
            refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, by dsimp; omega, ?_⟩
            have hj' : (⟨vertFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
                labelFn ⟨j.1, Nat.lt_succ_of_lt j.2⟩⟩ : Sigma X) =
                ⟨(del.get j).1, (del.get j).2.1⟩ := by
              apply Sigma.ext (by simp [vertFn, hj_lt])
              simp only [labelFn, hj_lt, ↓reduceDIte]
              exact eqRec_heq _ _
            exact hj'.trans (hjeq.trans (Sigma.ext hlast_c.symm (eqRec_heq _ _)))
    }⟩
  have hbuild : ∀ n : ℕ, ∀ del : List Entry, remCard del = n →
      PrefixValid del → (∀ v : V, (R del v).Nonempty) →
      Nonempty (ACDeletionSeq G θ ε r s) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro del hcard hpref hR_ne
      have ⟨hdist, hne_r, hmem_u, hadj_just⟩ := hpref
      by_cases hex : ∃ (u v : V) (hadj : G.Adj u v) (a : X v),
          a ∈ R del v ∧ ∀ b ∈ R del u, (b, a) ∉ pairDomain I hadj.ne
      · obtain ⟨u, v, hadj, a, haR, hnosup⟩ := hex
        by_cases hvr : v = r
        · subst hvr
          have has : a = s := haR.2.1 rfl
          subst has
          apply hmk del hpref u hadj.ne
          left
          refine ⟨hadj, fun b hbu hbp ↦ ?_⟩
          have hb_notR : b ∉ R del u := fun hbR ↦ hnosup b hbR hbp
          by_contra hnone
          push Not at hnone
          apply hb_notR
          refine ⟨hbu, fun hur ↦ (hadj.ne hur).elim, fun e he heq ↦ ?_⟩
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
          exact hnone j heq
        · let eNew : Entry := ⟨v, (a, u)⟩
          let del' : List Entry := del ++ [eNew]
          have hdel'_len : del'.length = del.length + 1 := by simp [del']
          have hget_lt : ∀ (i : Fin del'.length) (hi : i.1 < del.length),
              del'.get i = del.get ⟨i.1, hi⟩ := by
            intro i hi
            simp [del', List.get_eq_getElem, List.getElem_append_left hi]
          have hget_last : ∀ (i : Fin del'.length), ¬ i.1 < del.length →
              del'.get i = eNew := by
            intro i hni
            have hi_eq : i.1 = del.length := by have := i.2; omega
            simp [del', List.get_eq_getElem, hi_eq]
          have hpref' : PrefixValid del' := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i j hij
              by_cases hi : i.1 < del.length <;> by_cases hj : j.1 < del.length
              · rw [hget_lt i hi, hget_lt j hj] at hij
                exact Fin.ext (Fin.mk.inj (hdist ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij))
              · exfalso
                rw [hget_lt i hi, hget_last j hj] at hij
                exact haR.2.2 (del.get ⟨i.1, hi⟩) (List.get_mem _ _) hij
              · exfalso
                rw [hget_last i hi, hget_lt j hj] at hij
                exact haR.2.2 (del.get ⟨j.1, hj⟩) (List.get_mem _ _) hij.symm
              · have := i.2; have := j.2; exact Fin.ext (by omega)
            · intro i
              by_cases hi : i.1 < del.length
              · rw [hget_lt i hi]; exact hne_r ⟨i.1, hi⟩
              · rw [hget_last i hi]; exact hvr
            · intro i
              by_cases hi : i.1 < del.length
              · rw [hget_lt i hi]; exact hmem_u ⟨i.1, hi⟩
              · rw [hget_last i hi]; exact haR.1
            · intro i
              by_cases hi : i.1 < del.length
              · rw [hget_lt i hi]
                obtain ⟨hadj_i, h1, h2⟩ := hadj_just ⟨i.1, hi⟩
                refine ⟨hadj_i, h1, fun hne b hbu hbp ↦ ?_⟩
                obtain ⟨j, hji, hjeq⟩ := h2 hne b hbu hbp
                have hj_lt' : j.1 < del'.length := by have := j.2; omega
                refine ⟨⟨j.1, hj_lt'⟩, hji, ?_⟩
                rw [hget_lt ⟨j.1, hj_lt'⟩ j.2]
                exact hjeq
              · rw [hget_last i hi]
                dsimp only [eNew]
                refine ⟨hadj, fun hur ↦ ?_, fun hne b hbu hbp ↦ ?_⟩
                · have hsR : hur.symm ▸ s ∈ R del u := by
                    refine ⟨mem_unaryDomain_cast hur.symm hs,
                      fun h ↦ eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _)),
                      fun e he heq ↦ ?_⟩
                    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
                    exact hne_r j ((congrArg Sigma.fst heq).trans hur)
                  exact hnosup (hur.symm ▸ s) hsR
                · have hb_notR : b ∉ R del u := fun hbR ↦ hnosup b hbR hbp
                  by_contra hnone
                  push Not at hnone
                  apply hb_notR
                  refine ⟨hbu, fun hur ↦ (hne hur).elim, fun e he heq ↦ ?_⟩
                  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
                  have hj_lt' : j.1 < del'.length := by have := j.2; omega
                  have hj_lt_i : (⟨j.1, hj_lt'⟩ : Fin del'.length) < i := by
                    have := j.2; exact Nat.lt_of_lt_of_le this (Nat.le_of_not_lt hi)
                  apply hnone ⟨j.1, hj_lt'⟩ hj_lt_i
                  rw [hget_lt ⟨j.1, hj_lt'⟩ j.2]
                  exact heq
          have hR_sub : ∀ w (x : X w), x ∈ R del' w ↔
              x ∈ R del w ∧ (⟨v, a⟩ : Sigma X) ≠ ⟨w, x⟩ := by
            intro w x
            simp only [R, del', List.mem_append, List.mem_singleton, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              exact ⟨⟨h1, h2, fun e he ↦ h3 e (Or.inl he)⟩, h3 eNew (Or.inr rfl)⟩
            · rintro ⟨⟨h1, h2, h3⟩, hne⟩
              refine ⟨h1, h2, fun e he ↦ ?_⟩
              rcases he with he | rfl
              · exact h3 e he
              · exact hne
          by_cases hv_ne : (R del' v).Nonempty
          · have hR'_ne : ∀ w, (R del' w).Nonempty := by
              intro w
              by_cases hwv : w = v
              · subst hwv; exact hv_ne
              · obtain ⟨x, hx⟩ := hR_ne w
                refine ⟨x, (hR_sub w x).mpr ⟨hx, fun heq ↦ hwv (congrArg Sigma.fst heq).symm⟩⟩
            have hcard_lt : remCard del' < remCard del := by
              apply Finset.sum_lt_sum
              · intro w _
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact ((hR_sub w x).mp hx).1
              · refine ⟨v, Finset.mem_univ v, Finset.card_lt_card ⟨?_, ?_⟩⟩
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  exact ((hR_sub v x).mp hx).1
                · intro hsub
                  have ha_in : a ∈ Finset.univ.filter (fun x : X v ↦ x ∈ R del' v) :=
                    hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haR⟩)
                  have ha_R' : a ∈ R del' v := (Finset.mem_filter.mp ha_in).2
                  exact ((hR_sub v a).mp ha_R').2 rfl
            exact ih (remCard del') (hcard ▸ hcard_lt) del' rfl hpref' hR'_ne
          · apply hmk del' hpref' v hvr
            right
            have hj0_lt : del.length < del'.length := by omega
            refine ⟨⟨⟨del.length, hj0_lt⟩, ?_⟩, fun b hbu ↦ ?_⟩
            · rw [hget_last ⟨del.length, hj0_lt⟩ (lt_irrefl _)]
            · have hb_notR' : b ∉ R del' v := fun h ↦ hv_ne ⟨b, h⟩
              by_contra hnone
              push Not at hnone
              apply hb_notR'
              refine ⟨hbu, fun hvr' ↦ (hvr hvr').elim, fun e he heq ↦ ?_⟩
              obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
              exact hnone j heq
      · exfalso
        push Not at hex
        let J : CSPInstance X :=
          { factors := graphFactors G
            rel := fun α ↦ {x ∈ I.rel α | ∀ w : α, x w ∈ R del w.1} }
        have hJ_congr : ∀ {α β : Finset V}, α = β →
            ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
            (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) → (x ∈ J.rel α ↔ y ∈ J.rel β) := by
          intro α β hαβ x y hxy
          subst hαβ
          have heq : x = y := funext fun w ↦ hxy w.1 w.2 w.2
          subst heq
          rfl
        have hJ_sub : SubInstance J (fixLabel I r s) := by
          refine ⟨rfl, fun α _ x hx ↦ ?_⟩
          by_cases hαr : α = {r}
          · subst hαr
            rw [mem_fixLabel_rel_self]
            have hr_R := hx.2 ⟨r, Finset.mem_singleton_self r⟩
            have hxs : evalSingleton x = s := hr_R.2.1 rfl
            exact (mkSingleton_evalSingleton x).symm.trans (congrArg (mkSingleton r) hxs)
          · rw [fixLabel_rel_ne _ _ _ hαr]
            exact hx.1
        have hJ_ac : IsArcConsistent G J := by
          rw [isArcConsistent_iff G hJ_congr]
          refine ⟨rfl, fun u v hadj ↦ ⟨?_, ?_⟩⟩
          · intro a b hab
            have haR : a ∈ R del u := by
              have hmem := hab.2 ⟨u, Finset.mem_insert_self u {v}⟩
              rwa [mkPair_apply_left] at hmem
            refine ⟨haR.1, fun ⟨w, hw⟩ ↦ ?_⟩
            rcases Finset.mem_singleton.mp hw with rfl
            rwa [mkSingleton_apply]
          · intro a ha
            have haR : a ∈ R del u := by
              have hmem := ha.2 ⟨u, Finset.mem_singleton_self u⟩
              rwa [mkSingleton_apply] at hmem
            obtain ⟨b, hbR, hba⟩ := hex v u hadj.symm a haR
            have hab_I : (a, b) ∈ pairDomain I hadj.ne :=
              (pairDomain_comm _ _ _ _ (cspEps_congr (graphFactors G) θ ε)).mp hba
            refine ⟨b, hab_I, fun ⟨w, hw⟩ ↦ ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · rwa [mkPair_apply_left]
            · rcases Finset.mem_singleton.mp hw' with rfl
              rwa [mkPair_apply_right]
        have hJ_ne : IsNonemptyCSP J := by
          intro α hα
          rcases Finset.mem_union.mp hα with hsing | hpair
          · rcases Finset.mem_image.mp hsing with ⟨v, _, rfl⟩
            obtain ⟨a, haR⟩ := hR_ne v
            refine ⟨mkSingleton v a, haR.1, fun ⟨w, hw⟩ ↦ ?_⟩
            rcases Finset.mem_singleton.mp hw with rfl
            rwa [mkSingleton_apply]
          · rcases Finset.mem_image.mp hpair with ⟨p, hp, rfl⟩
            have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
            obtain ⟨a, haR⟩ := hR_ne p.1
            obtain ⟨b, hbR, hba⟩ := hex p.2 p.1 hadj.symm a haR
            have hab_I : (a, b) ∈ pairDomain I hadj.ne :=
              (pairDomain_comm _ _ _ _ (cspEps_congr (graphFactors G) θ ε)).mp hba
            refine ⟨mkPair hadj.ne a b, hab_I, fun ⟨w, hw⟩ ↦ ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · rwa [mkPair_apply_left]
            · rcases Finset.mem_singleton.mp hw' with rfl
              rwa [mkPair_apply_right]
        have hJ_in_clos : SubInstance J (acClosure G (fixLabel I r s)) :=
          subInstance_jacClosure hJ_sub hJ_ac
        apply hempty
        intro α hα
        obtain ⟨x, hx⟩ := hJ_ne α hα
        exact ⟨x, hJ_in_clos.2 α hα hx⟩
  apply hbuild (remCard []) [] rfl
  · exact ⟨fun i _ _ ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  · intro v
    by_cases hvr : v = r
    · subst hvr
      exact ⟨s, hs, fun _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    · obtain ⟨a, ha⟩ := cspEps_unaryDomain_nonempty G θ hε v
      exact ⟨a, ha, fun h ↦ (hvr h).elim, fun _ h ↦ (List.not_mem_nil h).elim⟩

/-- Exact equivalence: an `ACDeletionSeq` exists for `(r, s)` (`s ∈ 𝒴_r`) if and only if running AC
after fixing `r = s` produces an empty CSP instance. -/
theorem nonempty_acDeletionSeq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    (hs : s ∈ unaryDomain (cspEps (graphFactors G) θ ε) r) :
    Nonempty (ACDeletionSeq G θ ε r s) ↔
      ¬ IsNonemptyCSP (acClosure G (fixLabel (cspEps (graphFactors G) θ ε) r s)) :=
  ⟨fun ⟨seq⟩ ↦ not_isNonemptyCSP_acClosure_of_acDeletionSeq seq,
   acDeletionSeq_of_acClosure_empty hε hs⟩

end ACClosureEquivDeletionSeq

section ConvexHullAndAlgorithm1

variable {V : Type*} {X : V → Type*} [DecidableEq V]

/-- Restrict a message vector `lam` to the edges of a sub-DAG `D`. -/
@[expose] public noncomputable def restrictMsg (D : FactorDAG V) (lam : MessageVec X) :
    MessageVec X :=
  fun α β x ↦ by classical exact if (α, β) ∈ D.edges then lam α β x else 0

/-- Lifting a restricted message vector to any super-DAG `D₂` (`D₁.edges ⊆ D₂.edges`) preserves
`reparamDelta` identically on all factors. -/
theorem reparamDelta_restrictMsg {D₁ D₂ : FactorDAG V} (hsub : D₁.edges ⊆ D₂.edges)
    (lam : MessageVec X) (β : Finset V) (xβ : LocalLabeling X β) :
    reparamDelta D₂ (restrictMsg D₁ lam) β xβ = reparamDelta D₁ lam β xβ := by
  classical
  rw [reparamDelta_eq_sub, reparamDelta_eq_sub]
  congr 1
  · have h1 : D₁.edges.filter (fun e ↦ e.2 = β) ⊆ D₂.edges.filter (fun e ↦ e.2 = β) :=
      Finset.filter_subset_filter _ hsub
    rw [← Finset.sum_subset h1]
    · refine Finset.sum_congr rfl fun ⟨e1, e2⟩ he ↦ ?_
      have he1 : (e1, e2) ∈ D₁.edges := (Finset.mem_filter.mp he).1
      have he2 : e2 = β := (Finset.mem_filter.mp he).2
      subst he2
      simp [restrictMsg, he1]
    · intro e he2 hnot1
      have hnot_in : e ∉ D₁.edges := fun h ↦
        hnot1 (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he2).2⟩)
      have he_eq : (e.1, β) = e := Prod.ext rfl (Finset.mem_filter.mp he2).2.symm
      simp [restrictMsg, he_eq, hnot_in]
  · have h2 : D₁.edges.filter (fun e ↦ e.1 = β) ⊆ D₂.edges.filter (fun e ↦ e.1 = β) :=
      Finset.filter_subset_filter _ hsub
    rw [← Finset.sum_subset h2]
    · refine Finset.sum_congr rfl fun ⟨e1, e2⟩ he ↦ ?_
      have he1 : (e1, e2) ∈ D₁.edges := (Finset.mem_filter.mp he).1
      have hfst : e1 = β := (Finset.mem_filter.mp he).2
      subst hfst
      split_ifs <;> simp [restrictMsg, he1]
    · intro e he2 hnot1
      have hnot_in : e ∉ D₁.edges := fun h ↦
        hnot1 (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp he2).2⟩)
      have he_eq : (β, e.2) = e := Prod.ext (Finset.mem_filter.mp he2).2.symm rfl
      split_ifs <;> simp [restrictMsg, he_eq, hnot_in]

/-- On any factor `β ∉ D₁.factors`, `reparamDelta D₁ lam β xβ = 0`. -/
theorem reparamDelta_of_not_mem (D : FactorDAG V) (lam : MessageVec X)
    {β : Finset V} (hβ : β ∉ D.factors) (xβ : LocalLabeling X β) :
    reparamDelta D lam β xβ = 0 := by
  rw [reparamDelta_eq_sub]
  have h1 : D.edges.filter (fun e ↦ e.2 = β) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he h2
    exact hβ (h2 ▸ (D.edges_valid e he).2.1)
  have h2 : D.edges.filter (fun e ↦ e.1 = β) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he h1'
    exact hβ (h1' ▸ (D.edges_valid e he).1)
  simp [h1, h2]

/-- Monotonicity of Hasse edges under inclusion of factor families. -/
theorem hasseEdges_mono {F₁ F₂ : Finset (Finset V)} (hsub : F₁ ⊆ F₂) :
    hasseEdges F₁ ⊆ hasseEdges F₂ := by
  intro e he
  obtain ⟨h1, h2, h3, h4⟩ := mem_hasseEdges.mp he
  exact mem_hasseEdges.mpr ⟨hsub h1, hsub h2, h3, h4⟩

/-- Monotonicity of `tripletClosure` in the added triplet set. -/
theorem tripletClosure_mono_right (F : Finset (Finset V)) {T₁ T₂ : Finset (Finset V)}
    (hsub : T₁ ⊆ T₂) :
    tripletClosure F T₁ ⊆ tripletClosure F T₂ := by
  intro α hα
  rcases Finset.mem_union.mp hα with h1 | h2
  · exact Finset.mem_union_left _ h1
  · rcases Finset.mem_biUnion.mp h2 with ⟨t, ht, hαt⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, hsub ht, hαt⟩)

variable [Fintype V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Convex-hull node tightening (`main.tex:458-461, 818`): given a nonempty set `L ⊆ 𝒳_r` of labels
at `r`, each admitting an `ACDeletionSeq`, and any triplet set `T` containing all `sacTriplets` for
`s ∈ L`, averaging the Theorem 3 reparameterizations produces a single reparameterization on
`tripletClosure F T` that preserves all factor minima, leaves `θ_r(a)` unchanged for `a ∉ L`, and
strictly increases `θ_r(s)` for every `s ∈ L`. -/
theorem sac_node_tightening {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε) {r : V}
    {L : Finset (X r)} (hL : L.Nonempty)
    (seqs : ∀ s ∈ L, ACDeletionSeq G θ ε r s)
    {T : Finset (Finset V)} (hT : ∀ s (hs : s ∈ L), sacTriplets (seqs s hs) ⊆ T) :
    ∃ lam : MessageVec X,
      let F' := tripletClosure F T
      let hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
      let D' := hasseDAG F' hF'
      let θ₀ := extendCost F θ
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      (∀ a ∉ L, unaryCost θbar r a = unaryCost θ r a) ∧
      (∀ s ∈ L, unaryCost θ r s < unaryCost θbar r s) := by
  classical
  let F' := tripletClosure F T
  have hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
  let D' := hasseDAG F' hF'
  let θ₀ := extendCost F θ
  have hhex : ∀ s (hs : s ∈ L), ∃ lam : MessageVec X,
      let Ds := extendedDAG F hF (seqs s hs)
      let θs := reparam Ds θ₀ lam
      (∀ α ∈ Ds.factors, factorMin θ₀ α ≤ factorMin θs α) ∧
      (∀ x : X r, x ≠ s → unaryCost θs r x = unaryCost θ r x) ∧
      unaryCost θ r s + (2 : ℝ)⁻¹ ^ ((seqs s hs).len - 1) * ε ≤ unaryCost θs r s :=
    fun s hs ↦ th_strict_tightening_exact hF hFG hε (seqs s hs)
  let lamS : X r → MessageVec X := fun s ↦
    if hs : s ∈ L then
      restrictMsg (extendedDAG F hF (seqs s hs)) (hhex s hs).choose
    else 0
  have hFsub : ∀ s (hs : s ∈ L), (extendedDAG F hF (seqs s hs)).factors ⊆ D'.factors := by
    intro s hs α hα
    exact tripletClosure_mono_right F (hT s hs) hα
  have hEsub : ∀ s (hs : s ∈ L), (extendedDAG F hF (seqs s hs)).edges ⊆ D'.edges :=
    fun s hs ↦ hasseEdges_mono (hFsub s hs)
  have hΔ_eq : ∀ s (hs : s ∈ L) (α : Finset V) (x : LocalLabeling X α),
      reparamDelta D' (lamS s) α x =
        reparamDelta (extendedDAG F hF (seqs s hs)) (hhex s hs).choose α x := by
    intro s hs α x
    simp only [lamS, hs, ↓reduceDIte]
    exact reparamDelta_restrictMsg (hEsub s hs) _ α x
  have hmin_s : ∀ s (hs : s ∈ L), ∀ α ∈ D'.factors, ∀ x : LocalLabeling X α,
      factorMin θ₀ α ≤ reparam D' θ₀ (lamS s) α x := by
    intro s hs α _ x
    change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' (lamS s) α x
    rw [hΔ_eq s hs α x]
    by_cases hαs : α ∈ (extendedDAG F hF (seqs s hs)).factors
    · exact ((hhex s hs).choose_spec.1 α hαs).trans (factorMin_le _ α x)
    · rw [reparamDelta_of_not_mem _ _ hαs x, add_zero]
      exact factorMin_le θ₀ α x
  let N : ℝ := (L.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  let lam : MessageVec X := N⁻¹ • ∑ s ∈ L, lamS s
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro α hα
    rw [le_factorMin_iff]
    intro x
    change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' (N⁻¹ • ∑ s ∈ L, lamS s) α x
    rw [reparamDelta_smul, reparamDelta_sum]
    have hsum : N * factorMin θ₀ α ≤ ∑ s ∈ L, (θ₀ α x + reparamDelta D' (lamS s) α x) := by
      calc N * factorMin θ₀ α
          = ∑ _s ∈ L, factorMin θ₀ α := by simp [N]
        _ ≤ ∑ s ∈ L, (θ₀ α x + reparamDelta D' (lamS s) α x) :=
            Finset.sum_le_sum fun s hs ↦ hmin_s s hs α hα x
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hmul : factorMin θ₀ α ≤ N⁻¹ * (N * θ₀ α x + ∑ s ∈ L, reparamDelta D' (lamS s) α x) := by
      rw [le_inv_mul_iff₀ hN_pos]
      exact hsum
    have hsimp : N⁻¹ * (N * θ₀ α x + ∑ s ∈ L, reparamDelta D' (lamS s) α x) =
        θ₀ α x + N⁻¹ * ∑ s ∈ L, reparamDelta D' (lamS s) α x := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    linarith
  · intro a ha
    have hθr : θ₀ {r} (mkSingleton r a) = unaryCost θ r a :=
      congrFun (extendCost_of_mem θ (hFG (singleton_mem_graphFactors G r))) _
    change θ₀ {r} (mkSingleton r a) +
      reparamDelta D' (N⁻¹ • ∑ s ∈ L, lamS s) {r} (mkSingleton r a) = unaryCost θ r a
    rw [hθr, reparamDelta_smul, reparamDelta_sum]
    have hzero : ∑ s ∈ L, reparamDelta D' (lamS s) {r} (mkSingleton r a) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [hΔ_eq s hs]
      have hne : a ≠ s := fun h ↦ ha (h ▸ hs)
      have hspec := (hhex s hs).choose_spec.2.1 a hne
      change θ₀ {r} (mkSingleton r a) +
        reparamDelta (extendedDAG F hF (seqs s hs)) (hhex s hs).choose {r} (mkSingleton r a) =
        unaryCost θ r a at hspec
      linarith
    rw [hzero, mul_zero, add_zero]
  · intro s₀ hs₀
    have hθr : θ₀ {r} (mkSingleton r s₀) = unaryCost θ r s₀ :=
      congrFun (extendCost_of_mem θ (hFG (singleton_mem_graphFactors G r))) _
    change unaryCost θ r s₀ <
      θ₀ {r} (mkSingleton r s₀) +
        reparamDelta D' (N⁻¹ • ∑ s ∈ L, lamS s) {r} (mkSingleton r s₀)
    rw [hθr, reparamDelta_smul, reparamDelta_sum]
    have hsum_eq : ∑ s ∈ L, reparamDelta D' (lamS s) {r} (mkSingleton r s₀) =
        reparamDelta D' (lamS s₀) {r} (mkSingleton r s₀) := by
      rw [Finset.sum_eq_single s₀]
      · intro s hs hne
        rw [hΔ_eq s hs]
        have hspec := (hhex s hs).choose_spec.2.1 s₀ hne.symm
        change θ₀ {r} (mkSingleton r s₀) +
          reparamDelta (extendedDAG F hF (seqs s hs)) (hhex s hs).choose {r} (mkSingleton r s₀) =
          unaryCost θ r s₀ at hspec
        linarith
      · intro hnot; exact (hnot hs₀).elim
    rw [hsum_eq, hΔ_eq s₀ hs₀]
    have hge := (hhex s₀ hs₀).choose_spec.2.2
    change unaryCost θ r s₀ + (2 : ℝ)⁻¹ ^ ((seqs s₀ hs₀).len - 1) * ε ≤
      θ₀ {r} (mkSingleton r s₀) +
        reparamDelta (extendedDAG F hF (seqs s₀ hs₀)) (hhex s₀ hs₀).choose {r} (mkSingleton r s₀)
      at hge
    have hδ_pos : 0 < (2 : ℝ)⁻¹ ^ ((seqs s₀ hs₀).len - 1) * ε := by positivity
    have hpos : 0 < N⁻¹ *
        reparamDelta (extendedDAG F hF (seqs s₀ hs₀))
          (hhex s₀ hs₀).choose {r} (mkSingleton r s₀) := by
      apply mul_pos (inv_pos.mpr hN_pos)
      linarith
    linarith

/-- Strict dual lower bound increase (`main.tex:462-463, 818`): if every `ε`-active label
`s ∈ 𝒴_r` admits an `ACDeletionSeq`, then adding a triplet superset `T` admits a reparameterization
strictly increasing `Φ(θ)`. -/
theorem sac_strict_bound_increase {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε) {r : V}
    (seqs : ∀ s ∈ unaryDomain (cspEps (graphFactors G) θ ε) r, ACDeletionSeq G θ ε r s)
    {T : Finset (Finset V)}
    (hT : ∀ s (hs : s ∈ unaryDomain (cspEps (graphFactors G) θ ε) r),
      sacTriplets (seqs s hs) ⊆ T) :
    ∃ lam : MessageVec X,
      let F' := tripletClosure F T
      let hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
      let D' := hasseDAG F' hF'
      let θ₀ := extendCost F θ
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      dualBound F θ < dualBound D'.factors θbar := by
  classical
  let L : Finset (X r) :=
    Finset.univ.filter (fun s ↦ s ∈ unaryDomain (cspEps (graphFactors G) θ ε) r)
  have hL : L.Nonempty := by
    obtain ⟨a, ha⟩ := cspEps_unaryDomain_nonempty G θ hε.le r
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨lam, hmin, hother, hstrict⟩ := sac_node_tightening hF hFG hε hL
    (fun s hs ↦ seqs s (Finset.mem_filter.mp hs).2)
    (fun s hs ↦ hT s (Finset.mem_filter.mp hs).2)
  let F' := tripletClosure F T
  have hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
  let D' := hasseDAG F' hF'
  let θ₀ := extendCost F θ
  let θbar := reparam D' θ₀ lam
  refine ⟨lam, hmin, ?_⟩
  have hlt_r : factorMin θ₀ {r} < factorMin θbar {r} := by
    rw [factorMin_extendCost_of_mem θ (hFG (singleton_mem_graphFactors G r))]
    obtain ⟨x, hx⟩ := exists_eq_factorMin θbar {r}
    rw [← hx]
    let a := evalSingleton x
    have hx_eq : θbar {r} x = unaryCost θbar r a := by
      rw [unaryCost_eq_cost, mkSingleton_evalSingleton]
    rw [hx_eq]
    by_cases haL : a ∈ L
    · have h1 := hstrict a haL
      have h2 : factorMin θ {r} ≤ unaryCost θ r a := factorMin_le θ {r} (mkSingleton r a)
      linarith
    · have hnot : a ∉ unaryDomain (cspEps (graphFactors G) θ ε) r := fun h ↦
        haL (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      have hgt : factorMin θ {r} + ε < unaryCost θ r a := by
        have hnot' : ¬ unaryCost θ r a ≤ factorMin θ {r} + ε := hnot
        linarith
      rw [hother a haL]
      linarith
  have hr_mem : {r} ∈ D'.factors :=
    subset_tripletClosure F T (hFG (singleton_mem_graphFactors G r))
  rw [← dualBound_extendCost (subset_tripletClosure F T) θ]
  exact Finset.sum_lt_sum (fun α hα ↦ hmin α hα) ⟨{r}, hr_mem, hlt_r⟩

/-- The set `ℒ_r = {s ∈ 𝒴_r | fixing r = s makes AC empty}` from Algorithm 1 (`main.tex:444`). -/
@[expose] public noncomputable def sacActiveLabels (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : CSPInstance X) (r : V) : Finset (X r) := by
  classical
  exact Finset.univ.filter (fun s ↦
    s ∈ unaryDomain I r ∧ ¬ IsNonemptyCSP (acClosure G (fixLabel I r s)))

/-- Predicate `ℒ_r = 𝒴_r` from Algorithm 1 (`main.tex:446, 507`): every active label at `r` causes
an AC contradiction. -/
@[expose] public def sacAllActive (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : CSPInstance X) (r : V) : Prop :=
  ∀ s ∈ unaryDomain I r, s ∈ sacActiveLabels G I r

/-- A choice of AC deletion sequences produced by the inner loop of Algorithm 1
(`main.tex:438-443`) for each node `r ∈ V` and active inconsistent label `s ∈ ℒ_r`. -/
public abbrev SACChoice (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : CostVec X) (ε : ℝ) (I : CSPInstance X) :=
  ∀ (r : V) (s : X r), s ∈ sacActiveLabels G I r → ACDeletionSeq G θ ε r s

/-- Set of 3-element triplets `𝒜_r = ⋃_{s ∈ ℒ_r} 𝒜_{rs}` collected for node `r` (`main.tex:459`).
All elements have cardinality 3 (ignoring `{r, v}` pairs per Footnote 1, `main.tex:450-452`). -/
@[expose] public noncomputable def sacNodeTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    (ch : SACChoice G θ ε I) (r : V) : Finset (Finset V) := by
  classical
  exact (sacActiveLabels G I r).attach.biUnion (fun s ↦ sacTriplets (ch r s.1 s.2))

theorem card_eq_three_of_mem_sacNodeTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    {ch : SACChoice G θ ε I} {r : V} {t : Finset V} (ht : t ∈ sacNodeTriplets ch r) :
    t.card = 3 := by
  classical
  rcases Finset.mem_biUnion.mp ht with ⟨_, _, h⟩
  exact card_eq_three_of_mem_sacTriplets h

/-- Set of touched edges `{r, v}` of `G` (`G.Adj r v`, hence `v ≠ r` and `card = 2`) for
Footnote 1 of Algorithm 1 (`main.tex:450-452`): edges `{r, v}` traversed by AC steps incident to
`r` (`seq.cause i = r` with `seq.vert i = v`, or `seq.cause seq.lastIdx = v` with `G.Adj r v`). -/
@[expose] public noncomputable def sacNodeTouchedPairs {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    (ch : SACChoice G θ ε I) (r : V) : Finset (Finset V) := by
  classical
  exact (sacActiveLabels G I r).attach.biUnion fun s ↦
    let seq := ch r s.1 s.2
    (Finset.univ.filter fun v : V ↦
      G.Adj r v ∧
        ((∃ i : Fin seq.len, seq.cause i = r ∧ seq.vert i = v) ∨
          seq.cause seq.lastIdx = v)).image
      fun v ↦ ({r, v} : Finset V)

theorem mem_graphFactors_of_mem_sacNodeTouchedPairs {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    {ch : SACChoice G θ ε I} {r : V} {p : Finset V}
    (hp : p ∈ sacNodeTouchedPairs ch r) :
    p ∈ graphFactors G ∧ p.card = 2 := by
  classical
  rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
  rcases Finset.mem_image.mp hp' with ⟨v, hv, rfl⟩
  have hadj : G.Adj r v := (Finset.mem_filter.mp hv).2.1
  exact ⟨pair_mem_graphFactors G hadj, Finset.card_pair hadj.ne⟩

/-- Validity of a node ordering `ord` with respect to the priority relation `⪯` of Algorithm 1
(`main.tex:445-448`): (1) nodes with `ℒ_r = 𝒴_r` come strictly before nodes with `ℒ_{r'} ≠ 𝒴_{r'}`;
(2) within each tier, nodes are sorted by non-decreasing `|𝒜_r|` (ignoring `{r, v}` pairs). -/
@[expose] public def IsValidSACOrder {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    (ch : SACChoice G θ ε I) (ord : List V) : Prop :=
  ord.Nodup ∧ (∀ v : V, v ∈ ord) ∧
    ord.Pairwise fun r r' ↦
      (sacAllActive G I r ∧ ¬ sacAllActive G I r') ∨
      ((sacAllActive G I r ↔ sacAllActive G I r') ∧
        (sacNodeTriplets ch r).card ≤ (sacNodeTriplets ch r').card)

/-- Every instance admits at least one valid priority ordering `ord` of `V` for Algorithm 1. -/
theorem exists_isValidSACOrder {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X} (ch : SACChoice G θ ε I) :
    ∃ ord : List V, IsValidSACOrder ch ord := by
  classical
  let key (r : V) : ℕ × ℕ :=
    (if sacAllActive G I r then 0 else 1, (sacNodeTriplets ch r).card)
  let rle (a b : V) : Bool :=
    decide ((key a).1 < (key b).1 ∨ ((key a).1 = (key b).1 ∧ (key a).2 ≤ (key b).2))
  have htrans : ∀ a b c, rle a b = true → rle b c = true → rle a c = true := by
    intro a b c hab hbc
    simp only [rle, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  have htotal : ∀ a b, rle a b = true ∨ rle b a = true := by
    intro a b
    simp only [rle, decide_eq_true_eq]
    rcases lt_trichotomy (key a).1 (key b).1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (key a).2 (key b).2 with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)
  let base := (Finset.univ : Finset V).toList
  let ord := base.mergeSort rle
  have hperm : ord.Perm base := List.mergeSort_perm base rle
  refine ⟨ord, hperm.nodup_iff.mpr (Finset.nodup_toList _),
    fun v ↦ hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ v)), ?_⟩
  refine (List.pairwise_mergeSort htrans (fun a b ↦ Bool.or_eq_true _ _ |>.mpr (htotal a b))
    base).imp ?_
  intro r r' hr
  simp only [rle, decide_eq_true_eq] at hr
  by_cases ha : sacAllActive G I r <;> by_cases hb : sacAllActive G I r'
  · right
    refine ⟨by simp [ha, hb], ?_⟩
    rcases hr with hlt | ⟨_, hle⟩
    · simp [key, ha, hb] at hlt
    · exact hle
  · exact Or.inl ⟨ha, hb⟩
  · exfalso
    rcases hr with hlt | ⟨heq, _⟩ <;> simp [key, ha, hb] at *
  · right
    refine ⟨by simp [ha, hb], ?_⟩
    rcases hr with hlt | ⟨_, hle⟩
    · simp [key, ha, hb] at hlt
    · exact hle

/-- Greedy disjoint triplet accumulation pass of Algorithm 1 (`main.tex:449-454`, Footnote 1),
tracking both the returned triplets `𝒜` and the touched factors (including `{r, v}` pairs). -/
@[expose] public noncomputable def findTripletsAux {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X} (ch : SACChoice G θ ε I) :
    List V → Finset (Finset V) → Finset (Finset V) → Finset (Finset V)
  | [], acc, _ => acc
  | r :: rest, acc, touched => by
      classical
      let tr := sacNodeTriplets ch r
      let touchR := tr ∪ sacNodeTouchedPairs ch r
      exact if Disjoint touched touchR then
        findTripletsAux ch rest (acc ∪ tr) (touched ∪ touchR)
      else
        findTripletsAux ch rest acc touched

/-- Algorithm 1 (`FindTriplets`, `main.tex:430-457`): returns the greedily selected family of
triplets `𝒜` along a valid priority ordering `ord`. -/
@[expose] public noncomputable def findTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    (ch : SACChoice G θ ε I) (ord : List V) : Finset (Finset V) :=
  findTripletsAux ch ord ∅ ∅

private theorem subset_findTripletsAux {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X} (ch : SACChoice G θ ε I) :
    ∀ (l : List V) (acc touched : Finset (Finset V)),
      acc ⊆ findTripletsAux ch l acc touched
  | [], acc, _ => Finset.Subset.refl acc
  | r :: rest, acc, touched => by
      classical
      dsimp only [findTripletsAux]
      split_ifs
      · exact Finset.subset_union_left.trans (subset_findTripletsAux ch rest _ _)
      · exact subset_findTripletsAux ch rest acc touched

private theorem card_eq_three_of_mem_findTripletsAux {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X} (ch : SACChoice G θ ε I) :
    ∀ (l : List V) (acc touched : Finset (Finset V)),
      (∀ t ∈ acc, t.card = 3) →
      ∀ t ∈ findTripletsAux ch l acc touched, t.card = 3
  | [], _, _, hacc, _, ht => hacc _ ht
  | r :: rest, acc, touched, hacc, t, ht => by
      classical
      dsimp only [findTripletsAux] at ht
      split_ifs at ht
      · refine card_eq_three_of_mem_findTripletsAux ch rest _ _ ?_ t ht
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact hacc x hx1
        · exact card_eq_three_of_mem_sacNodeTriplets hx2
      · exact card_eq_three_of_mem_findTripletsAux ch rest acc touched hacc t ht

/-- Every cluster returned by `findTriplets` is a genuine 3-element triplet. -/
theorem card_eq_three_of_mem_findTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    {ch : SACChoice G θ ε I} {ord : List V} {t : Finset V}
    (ht : t ∈ findTriplets ch ord) : t.card = 3 :=
  card_eq_three_of_mem_findTripletsAux ch ord ∅ ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim) t ht

/-- The first node in the priority ordering always has its entire triplet set `𝒜_r` included in
the output of `findTriplets`. -/
theorem sacNodeTriplets_head_subset_findTriplets {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X}
    (ch : SACChoice G θ ε I) (r : V) (rest : List V) :
    sacNodeTriplets ch r ⊆ findTriplets ch (r :: rest) := by
  classical
  unfold findTriplets findTripletsAux
  simp only [Finset.disjoint_empty_left, ↓reduceIte, Finset.empty_union]
  exact subset_findTripletsAux ch rest (sacNodeTriplets ch r) _

/-- If any node satisfies `ℒ_{r₀} = 𝒴_{r₀}`, then the first node of any valid priority ordering
satisfies `ℒ_r = 𝒴_r` (`main.tex:446-447, 507`). -/
theorem isValidSACOrder_head_allActive {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {I : CSPInstance X} {ch : SACChoice G θ ε I}
    {r : V} {rest : List V} (hord : IsValidSACOrder ch (r :: rest))
    (hex : ∃ r₀ : V, sacAllActive G I r₀) :
    sacAllActive G I r := by
  obtain ⟨r₀, hr₀⟩ := hex
  have hmem : r₀ ∈ r :: rest := hord.2.1 r₀
  rcases List.mem_cons.mp hmem with rfl | hrest
  · exact hr₀
  · have hpair := (List.pairwise_cons.mp hord.2.2).1 r₀ hrest
    rcases hpair with ⟨hr, _⟩ | ⟨hiff, _⟩
    · exact hr
    · exact hiff.mpr hr₀

end ConvexHullAndAlgorithm1

end Papers.arxiv_2605_13392

end
