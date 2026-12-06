module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_169.PromiseMeta
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ExactOne
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation

/-!
# NP-Hardness of Height-One Metaproblems

This module formalizes **Proposition 6** and **Theorem 4** of Section 4 of the paper by
direct polynomial-time reduction from `PositiveOneInExactThreeSAT`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private def oneInThreeRelSet : Set (Fin 3 → Bool) :=
  {![true, false, false], ![false, true, false], ![false, false, true]}

private theorem mem_oneInThreeRelSet (f : Fin 3 → Bool) :
    f ∈ oneInThreeRelSet ↔
      (f 0 = true ∧ f 1 = false ∧ f 2 = false) ∨
      (f 0 = false ∧ f 1 = true ∧ f 2 = false) ∨
      (f 0 = false ∧ f 1 = false ∧ f 2 = true) := by
  simp [oneInThreeRelSet, funext_iff, Fin.forall_fin_succ]

private theorem eval_of_isVar {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D) (α : ℕ → D) {t : Term σ} (ht : t.IsVar) :
    t.eval I α = α t.varIdx := by
  cases t with
  | var _ => rfl
  | app _ _ => cases ht

private theorem list_eq_three {α : Type*} {c : List α} (h : c.length = 3) :
    c = [c[0], c[1], c[2]] := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | tl⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;>
    first | omega | rfl

private theorem list_eq_three_ex {α : Type*} {c : List α} (h : c.length = 3) :
    ∃ l0 l1 l2, c = [l0, l1, l2] := by
  rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | tl⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;>
    first | omega | exact ⟨l0, l1, l2, rfl⟩

private theorem isProjection_of_oneInThree_idemp {k : ℕ} (_hk : 0 < k)
    (g : (Fin k → Bool) → Bool)
    (h0 : g (fun _ => false) = false) (h1 : g (fun _ => true) = true)
    (h13 : ∀ a : Fin 3 → Fin k → Bool,
      (∀ i : Fin k, (fun r => a r i) ∈ oneInThreeRelSet) →
      (fun r => g (a r)) ∈ oneInThreeRelSet) :
    ∃ j : Fin k, g = fun x => x j := by
  have h13_triple (x y z : Fin k → Bool)
      (hxyz : ∀ i : Fin k,
        (fun r : Fin 3 => if r = 0 then x i else if r = 1 then y i else z i) ∈
          oneInThreeRelSet) :
      (g x = true ∧ g y = false ∧ g z = false) ∨
      (g x = false ∧ g y = true ∧ g z = false) ∨
      (g x = false ∧ g y = false ∧ g z = true) := by
    have ha := (mem_oneInThreeRelSet _).1 (h13 _ hxyz)
    simpa using ha
  have hdual (x : Fin k → Bool) : g (fun i => !x i) = !g x := by
    have hsum := h13_triple x (fun i => !x i) (fun _ => false) fun i => by
      cases hx : x i
      · right; left; funext r; fin_cases r <;> simp
      · left; funext r; fin_cases r <;> simp
    simp only [h0, Bool.false_eq_true, and_false, or_false] at hsum
    rcases hsum with ⟨hx, hnx, _⟩ | ⟨hx, hnx, _⟩ <;> simp [hx, hnx]
  have hdisj (x y : Fin k → Bool) (hxy : ∀ i, ¬ (x i = true ∧ y i = true)) :
      g (fun i => x i || y i) = (g x || g y) := by
    let z : Fin k → Bool := fun i => !(x i || y i)
    have hsum := h13_triple x y z fun i => by
      cases hx : x i <;> cases hy : y i
      · right; right; funext r; fin_cases r <;> simp [z, hx, hy]
      · right; left; funext r; fin_cases r <;> simp [z, hx, hy]
      · left; funext r; fin_cases r <;> simp [z, hx, hy]
      · exact (hxy i ⟨hx, hy⟩).elim
    have hdualz : g z = !(g (fun i => x i || y i)) := by
      simpa [z] using hdual (fun i => x i || y i)
    rw [hdualz] at hsum
    rcases hsum with ⟨hx, hy, hxy'⟩ | ⟨hx, hy, hxy'⟩ | ⟨hx, hy, hxy'⟩
    · have : g (fun i => x i || y i) = true := by simpa using hxy'
      simp [this, hx, hy]
    · have : g (fun i => x i || y i) = true := by simpa using hxy'
      simp [this, hx, hy]
    · have : g (fun i => x i || y i) = false := by simpa using hxy'
      simp [this, hx, hy]
  let delta (j : Fin k) : Fin k → Bool := fun i => decide (i = j)
  have hprefix (m : ℕ) (hm : m ≤ k) :
      g (fun i => decide (i.1 < m)) =
        (List.finRange k).any fun j => decide (j.1 < m) && g (delta j) := by
    induction m with
    | zero =>
      have hnil : ((List.finRange k).any fun _ : Fin k => false) = false := by simp
      simpa [hnil] using h0
    | succ m ih =>
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      let jm : Fin k := ⟨m, hm⟩
      have heq : (fun i : Fin k => decide (i.1 < m + 1)) =
          fun i => decide (i.1 < m) || delta jm i := by
        funext i
        apply Bool.eq_iff_iff.2
        simp only [Bool.or_eq_true, decide_eq_true_eq, delta, jm, Fin.ext_iff]
        omega
      rw [heq, hdisj _ (delta jm) (fun i ⟨h1, h2⟩ => by
        simp only [decide_eq_true_eq, delta, jm, Fin.ext_iff] at h1 h2; omega)]
      rw [ih hm', Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
        decide_eq_true_eq, true_and]
      constructor
      · rintro (⟨j, hj, hdj⟩ | hjm)
        · exact ⟨j, by omega, hdj⟩
        · exact ⟨jm, by simp [jm], hjm⟩
      · rintro ⟨j, hj, hdj⟩
        by_cases hlt : j.1 < m
        · exact Or.inl ⟨j, hlt, hdj⟩
        · have hjeq : j = jm := Fin.ext (by simp [jm]; omega)
          exact Or.inr (hjeq ▸ hdj)
  have htop : (fun i : Fin k => decide (i.1 < k)) = fun _ => true := by
    funext i; simp [i.isLt]
  have h1' := hprefix k le_rfl
  rw [htop, h1, eq_comm, List.any_eq_true] at h1'
  obtain ⟨j, _, hj⟩ := h1'
  simp only [Bool.and_eq_true, decide_eq_true_eq, j.isLt, true_and] at hj
  have hmono (x y : Fin k → Bool) (hxy : ∀ i, x i = true → y i = true)
      (hx : g x = true) : g y = true := by
    let z : Fin k → Bool := fun i => !x i && y i
    have hdisj_xz : ∀ i, ¬ (x i = true ∧ z i = true) := fun i ⟨h1, h2⟩ => by
      simp [z, h1] at h2
    have hy : y = fun i => x i || z i := by
      funext i
      cases hx_i : x i <;> cases hy_i : y i
      · simp [z, hx_i, hy_i]
      · simp [z, hx_i, hy_i]
      · exact False.elim (by simpa [hy_i] using hxy i hx_i)
      · simp [z, hx_i, hy_i]
    rw [hy, hdisj x z hdisj_xz, hx, Bool.true_or]
  refine ⟨j, funext fun x => ?_⟩
  cases hxj : x j
  · have hnxj : (!x j) = true := by simp [hxj]
    have hgnx : g (fun i => !x i) = true := by
      apply hmono (delta j) (fun i => !x i) _ hj
      intro i hi
      simp only [delta, decide_eq_true_eq] at hi
      subst hi; exact hnxj
    rw [hdual x] at hgnx
    cases hxg : g x <;> simp_all
  · exact hmono (delta j) x (fun i hi => by
      simp only [delta, decide_eq_true_eq] at hi; subst hi; exact hxj) hj

private theorem isProjection_of_oneInThree_multi {k : ℕ} (hk : 0 < k)
    (op : Fin 3 → (Fin k → Bool) → Bool)
    (h0 : ∀ r, op r (fun _ => false) = false)
    (h1 : ∀ r, op r (fun _ => true) = true)
    (h13 : ∀ a : Fin 3 → Fin k → Bool,
      (∀ i : Fin k, (fun r => a r i) ∈ oneInThreeRelSet) →
      (fun r => op r (a r)) ∈ oneInThreeRelSet) :
    ∃ j : Fin k, ∀ r : Fin 3, op r = fun x => x j := by
  have op13_triple (x y z : Fin k → Bool)
      (hxyz : ∀ i : Fin k,
        (fun r : Fin 3 => if r = 0 then x i else if r = 1 then y i else z i) ∈
          oneInThreeRelSet) :
      (op 0 x = true ∧ op 1 y = false ∧ op 2 z = false) ∨
      (op 0 x = false ∧ op 1 y = true ∧ op 2 z = false) ∨
      (op 0 x = false ∧ op 1 y = false ∧ op 2 z = true) := by
    have ha := (mem_oneInThreeRelSet _).1 (h13 _ hxyz)
    simpa using ha
  have h01 (x : Fin k → Bool) : op 1 (fun i => !x i) = !(op 0 x) := by
    have hsum := op13_triple x (fun i => !x i) (fun _ => false) fun i => by
      cases hx : x i
      · right; left; funext r; fin_cases r <;> simp
      · left; funext r; fin_cases r <;> simp
    simp only [h0 2, Bool.false_eq_true, and_false, or_false] at hsum
    rcases hsum with ⟨ha0, ha1, _⟩ | ⟨ha0, ha1, _⟩ <;> simp [ha0, ha1]
  have h02 (x : Fin k → Bool) : op 2 (fun i => !x i) = !(op 0 x) := by
    have hsum := op13_triple x (fun _ => false) (fun i => !x i) fun i => by
      cases hx : x i
      · right; right; funext r; fin_cases r <;> simp
      · left; funext r; fin_cases r <;> simp
    simp only [h0 1, Bool.false_eq_true, and_false, false_and] at hsum
    rcases hsum with ⟨ha0, _, ha2⟩ | hsum2
    · simp [ha0, ha2]
    · rcases hsum2 with hfalse | ⟨ha0, _, ha2⟩
      · exact hfalse.elim
      · simp [ha0, ha2]
  have h12 (x : Fin k → Bool) : op 2 (fun i => !x i) = !(op 1 x) := by
    have hsum := op13_triple (fun _ => false) x (fun i => !x i) fun i => by
      cases hx : x i
      · right; right; funext r; fin_cases r <;> simp
      · right; left; funext r; fin_cases r <;> simp
    simp only [h0 0, Bool.false_eq_true, false_and, false_or] at hsum
    rcases hsum with ⟨_, ha1, ha2⟩ | ⟨_, ha1, ha2⟩ <;> simp [ha1, ha2]
  have heq01 : op 1 = op 0 := by
    funext x
    have h' : (!(op 1 x)) = (!(op 0 x)) := (h12 x).symm.trans (h02 x)
    exact Bool.not_inj h'
  have h10' (x : Fin k → Bool) : op 0 (fun i => !x i) = !(op 1 x) := by
    have hsum := op13_triple (fun i => !x i) x (fun _ => false) fun i => by
      cases hx : x i
      · left; funext r; fin_cases r <;> simp
      · right; left; funext r; fin_cases r <;> simp
    simp only [h0 2, Bool.false_eq_true, and_false, or_false] at hsum
    rcases hsum with ⟨ha0, ha1, _⟩ | ⟨ha0, ha1, _⟩ <;> simp [ha0, ha1]
  have heq02 : op 2 = op 0 := by
    funext x
    calc op 2 x = op 2 (fun i => !(!x i)) := by simp
      _ = !(op 0 (fun i => !x i)) := h02 _
      _ = !(!(op 1 x)) := by rw [h10']
      _ = op 1 x := Bool.not_not _
      _ = op 0 x := congrFun heq01 x
  obtain ⟨j, hj⟩ := isProjection_of_oneInThree_idemp hk (op 0) (h0 0) (h1 0) fun a ha => by
    have hstep := h13 a ha
    have hfun : (fun r : Fin 3 => op 0 (a r)) = fun r => op r (a r) := by
      funext r; fin_cases r <;> simp [heq01, heq02]
    rwa [hfun]
  refine ⟨j, fun r => ?_⟩
  fin_cases r
  · exact hj
  · exact heq01.trans hj
  · exact heq02.trans hj

private def prop6BadStruct : RelStructure where
  card := 2
  rels := [(1, [[0]]), (1, [[1]]), (3, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])]

private theorem prop6BadStruct_wellFormed : prop6BadStruct.WellFormed := by
  rw [← RelStructure.wellFormedBool_eq_true_iff]
  decide

private theorem prop6BadStruct_not_satisfies {σ : FnSig} {S : IdSet σ}
    (hs1c : ∀ f : σ.Sym, 0 < σ.arity f) (hs2nt : ¬ S.IsTrivial) :
    ¬ prop6BadStruct.SatisfiesIds S := by
  rintro ⟨I, hpoly, hids⟩
  let toFin : Bool → Fin prop6BadStruct.card := fun b =>
    if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let toBool : Fin prop6BadStruct.card → Bool := fun x => decide (x.1 = 1)
  have htb : ∀ x, toFin (toBool x) = x := fun x => by
    fin_cases x <;> decide
  have hbt : ∀ b, toBool (toFin b) = b := fun b => by
    cases b <;> decide
  let J : ∀ f : σ.Sym, (Fin (σ.arity f) → Bool) → Bool := fun f a =>
    toBool (I f fun i => toFin (a i))
  have hproj : ∀ f : σ.Sym, ∃ j : Fin (σ.arity f), J f = fun a => a j := by
    intro f
    apply isProjection_of_oneInThree_idemp (hs1c f) (J f)
    · have hp := hpoly f ⟨0, by decide⟩ (fun _ _ => ⟨0, by decide⟩)
        (fun _ => by change List.ofFn (fun _ : Fin 1 => 0) ∈ prop6BadStruct.rels[0].2; decide)
      change List.ofFn (fun _ : Fin 1 => (I f fun _ => ⟨0, by decide⟩).1) ∈
        prop6BadStruct.rels[0].2 at hp
      have h0 : (I f fun _ => ⟨0, by decide⟩).1 = 0 := by
        simpa [prop6BadStruct] using hp
      simp [J, toFin, toBool, h0]
    · have hp := hpoly f ⟨1, by decide⟩ (fun _ _ => ⟨1, by decide⟩)
        (fun _ => by change List.ofFn (fun _ : Fin 1 => 1) ∈ prop6BadStruct.rels[1].2; decide)
      change List.ofFn (fun _ : Fin 1 => (I f fun _ => ⟨1, by decide⟩).1) ∈
        prop6BadStruct.rels[1].2 at hp
      have h1 : (I f fun _ => ⟨1, by decide⟩).1 = 1 := by
        simpa [prop6BadStruct] using hp
      simp [J, toFin, toBool, h1]
    · intro a ha
      have ha' : ∀ i : Fin (σ.arity f),
          (fun p : Fin 3 => toFin (a p i)) ∈ prop6BadStruct.relSet ⟨2, by decide⟩ := by
        intro i
        rcases ha i with h | h | h
        · have h0 : a 0 i = true := congrFun h 0
          have h1 : a 1 i = false := congrFun h 1
          have h2 : a 2 i = false := congrFun h 2
          change List.ofFn (fun p : Fin 3 => (toFin (a p i) : ℕ)) ∈ prop6BadStruct.rels[2].2
          simp [prop6BadStruct, toFin, h0, h1, h2]
        · have h0 : a 0 i = false := congrFun h 0
          have h1 : a 1 i = true := congrFun h 1
          have h2 : a 2 i = false := congrFun h 2
          change List.ofFn (fun p : Fin 3 => (toFin (a p i) : ℕ)) ∈ prop6BadStruct.rels[2].2
          simp [prop6BadStruct, toFin, h0, h1, h2]
        · have h0 : a 0 i = false := congrFun h 0
          have h1 : a 1 i = false := congrFun h 1
          have h2 : a 2 i = true := congrFun h 2
          change List.ofFn (fun p : Fin 3 => (toFin (a p i) : ℕ)) ∈ prop6BadStruct.rels[2].2
          simp [prop6BadStruct, toFin, h0, h1, h2]
      have hp := hpoly f ⟨2, by decide⟩ (fun i p => toFin (a p i)) ha'
      change List.ofFn (fun p : Fin 3 =>
        ((I f fun i => toFin (a p i)) : ℕ)) ∈ prop6BadStruct.rels[2].2 at hp
      simp only [prop6BadStruct, List.getElem_cons_succ, List.getElem_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h
      · left; funext p
        have h0 : (I f fun i => toFin (a 0 i)).1 = 1 := by
          simpa using congrArg (·.getD 0 0) h
        have h1 : (I f fun i => toFin (a 1 i)).1 = 0 := by
          simpa using congrArg (·.getD 1 0) h
        have h2 : (I f fun i => toFin (a 2 i)).1 = 0 := by
          simpa using congrArg (·.getD 2 0) h
        fin_cases p <;> simp [J, toBool, h0, h1, h2]
      · right; left; funext p
        have h0 : (I f fun i => toFin (a 0 i)).1 = 0 := by
          simpa using congrArg (·.getD 0 0) h
        have h1 : (I f fun i => toFin (a 1 i)).1 = 1 := by
          simpa using congrArg (·.getD 1 0) h
        have h2 : (I f fun i => toFin (a 2 i)).1 = 0 := by
          simpa using congrArg (·.getD 2 0) h
        fin_cases p <;> simp [J, toBool, h0, h1, h2]
      · right; right; funext p
        have h0 : (I f fun i => toFin (a 0 i)).1 = 0 := by
          simpa using congrArg (·.getD 0 0) h
        have h1 : (I f fun i => toFin (a 1 i)).1 = 0 := by
          simpa using congrArg (·.getD 1 0) h
        have h2 : (I f fun i => toFin (a 2 i)).1 = 1 := by
          simpa using congrArg (·.getD 2 0) h
        fin_cases p <;> simp [J, toBool, h0, h1, h2]
  apply hs2nt
  refine ⟨J, fun f => hproj f, fun e he α => ?_⟩
  have heval (t : Term σ) (β : ℕ → Bool) :
      t.eval J β = toBool (t.eval I (fun v => toFin (β v))) := by
    induction t with
    | var v => simp [Term.eval_var, hbt]
    | app f args ih =>
      simp only [Term.eval_app, J]
      congr 2; ext i; rw [ih i, htb]
  rw [heval e.1 α, heval e.2 α, hids e he (fun v => toFin (α v))]

private theorem clause_getD_fst_mem_distinctVars {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    {k : ℕ} (hk : k < c.length) :
    (c.getD k (0, true)).1 ∈ CNF.distinctVars φ := by
  rw [CNF.mem_distinctVars, CNF.mem_vars]
  refine ⟨c, hc, (c.getD k (0, true)).2, ?_⟩
  have hmem : c.getD k (0, true) ∈ c := by
    simp [List.getD_eq_getElem?_getD, hk, List.getElem_mem]
  simpa only [Prod.mk.eta] using hmem

private def phiUnaryRels (V : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range V).map fun i => (1, [[2 * i], [2 * i + 1]])

private def phiClauseRels (φ : CNF ℕ) : List (ℕ × List (List ℕ)) :=
  let vs := CNF.distinctVars φ
  φ.map fun c =>
    let i1 := vs.idxOf (c.getD 0 (0, true)).1
    let i2 := vs.idxOf (c.getD 1 (0, true)).1
    let i3 := vs.idxOf (c.getD 2 (0, true)).1
    (3, [[2 * i1 + 1, 2 * i2, 2 * i3],
         [2 * i1, 2 * i2 + 1, 2 * i3],
         [2 * i1, 2 * i2, 2 * i3 + 1]])

private def phiToStruct (φ : CNF ℕ) : RelStructure :=
  if PositiveOneInExactThreeSAT.syntaxCheck φ then
    let V := (CNF.distinctVars φ).length
    if V == 0 then
      ⟨1, []⟩
    else
      ⟨2 * V, phiUnaryRels V ++ phiClauseRels φ⟩
  else
    prop6BadStruct

private theorem computableInPolyTime_phiToStruct :
    ComputableInPolyTime phiToStruct encCNF encRelStructure := by
  unfold phiToStruct phiUnaryRels phiClauseRels
  refine ComputableInPolyTime.ite PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck ?_
    (const prop6BadStruct)
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => (CNF.distinctVars φ).length)
      encCNF encUnary :=
    (length_list encNat).comp hvs
  refine ComputableInPolyTime.ite (unary_beq hV (const 0)) (const (⟨1, []⟩ : RelStructure)) ?_
  have hunary : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (CNF.distinctVars φ).length).map fun i =>
        (1, [[2 * i], [2 * i + 1]]))
      encCNF (encList (encPair encUnary (encList (encList encUnary)))) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hV) ?_
    have hi : ComputableInPolyTime (fun q : CNF ℕ × ℕ => q.2)
        (encPair encCNF encUnary) encUnary := snd _ _
    have h2i : ComputableInPolyTime (fun q : CNF ℕ × ℕ => 2 * q.2)
        (encPair encCNF encUnary) encUnary := (const 2).unary_mul' hi
    have h2i1 : ComputableInPolyTime (fun q : CNF ℕ × ℕ => 2 * q.2 + 1)
        (encPair encCNF encUnary) encUnary := h2i.unary_add' (const 1)
    have hl0 : ComputableInPolyTime (fun q : CNF ℕ × ℕ => [2 * q.2])
        (encPair encCNF encUnary) (encList encUnary) :=
      (cons encUnary).comp (h2i.prod (const []))
    have hl1 : ComputableInPolyTime (fun q : CNF ℕ × ℕ => [2 * q.2 + 1])
        (encPair encCNF encUnary) (encList encUnary) :=
      (cons encUnary).comp (h2i1.prod (const []))
    have hl01 : ComputableInPolyTime (fun q : CNF ℕ × ℕ => [[2 * q.2], [2 * q.2 + 1]])
        (encPair encCNF encUnary) (encList (encList encUnary)) :=
      (cons (encList encUnary)).comp (hl0.prod
        ((cons (encList encUnary)).comp (hl1.prod (const []))))
    exact (const 1).prod hl01
  have hclauses : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.map fun c =>
        let vs := CNF.distinctVars φ
        let i1 := vs.idxOf (c.getD 0 (0, true)).1
        let i2 := vs.idxOf (c.getD 1 (0, true)).1
        let i3 := vs.idxOf (c.getD 2 (0, true)).1
        (3, [[2 * i1 + 1, 2 * i2, 2 * i3],
             [2 * i1, 2 * i2 + 1, 2 * i3],
             [2 * i1, 2 * i2, 2 * i3 + 1]]))
      encCNF (encList (encPair encUnary (encList (encList encUnary)))) := by
    refine mapWithInput (encA := encList (encPair encNat encBool))
      (id' : ComputableInPolyTime id encCNF (encList (encList (encPair encNat encBool)))) ?_
    have hvs' : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => CNF.distinctVars q.1)
        (encPair encCNF (encList (encPair encNat encBool))) (encList encNat) := hvs.comp (fst _ _)
    have hit (k : ℕ) : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ =>
          (CNF.distinctVars q.1).idxOf (q.2.getD k (0, true)).1)
        (encPair encCNF (encList (encPair encNat encBool))) encUnary := by
      have hget : ComputableInPolyTime (fun q : CNF ℕ × Clause ℕ => q.2.getD k (0, true))
          (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool) :=
        listGetDWithInput (snd _ _) (const k) (0, true)
      exact ComputableInPolyTime.idxOfWithInput hvs' ((fst encNat encBool).comp hget)
    have hm1 := (const 2).unary_mul' (hit 0)
    have hm2 := (const 2).unary_mul' (hit 1)
    have hm3 := (const 2).unary_mul' (hit 2)
    have hp1 := hm1.unary_add' (const 1)
    have hp2 := hm2.unary_add' (const 1)
    have hp3 := hm3.unary_add' (const 1)
    have ht1 : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ =>
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1 + 1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1])
        (encPair encCNF (encList (encPair encNat encBool))) (encList encUnary) :=
      (cons encUnary).comp (hp1.prod ((cons encUnary).comp
        (hm2.prod ((cons encUnary).comp (hm3.prod (const []))))))
    have ht2 : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ =>
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1 + 1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1])
        (encPair encCNF (encList (encPair encNat encBool))) (encList encUnary) :=
      (cons encUnary).comp (hm1.prod ((cons encUnary).comp
        (hp2.prod ((cons encUnary).comp (hm3.prod (const []))))))
    have ht3 : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ =>
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1 + 1])
        (encPair encCNF (encList (encPair encNat encBool))) (encList encUnary) :=
      (cons encUnary).comp (hm1.prod ((cons encUnary).comp
        (hm2.prod ((cons encUnary).comp (hp3.prod (const []))))))
    have hts : ComputableInPolyTime
        (fun q : CNF ℕ × Clause ℕ => [
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1 + 1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1],
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1 + 1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1],
          [2 * (CNF.distinctVars q.1).idxOf (q.2.getD 0 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 1 (0, true)).1,
           2 * (CNF.distinctVars q.1).idxOf (q.2.getD 2 (0, true)).1 + 1]])
        (encPair encCNF (encList (encPair encNat encBool))) (encList (encList encUnary)) :=
      (cons (encList encUnary)).comp (ht1.prod ((cons (encList encUnary)).comp
        (ht2.prod ((cons (encList encUnary)).comp (ht3.prod (const []))))))
    exact (const 3).prod hts
  have h2V : ComputableInPolyTime (fun φ : CNF ℕ => 2 * (CNF.distinctVars φ).length)
      encCNF encUnary :=
    (const 2).unary_mul' hV
  have hrels := (listAppend (encPair encUnary (encList (encList encUnary)))).comp
    (hunary.prod hclauses)
  simpa [Function.comp_def] using encRelStructure_mk_polyTime h2V hrels

private theorem phiToStruct_wellFormed (φ : CNF ℕ) : (phiToStruct φ).WellFormed := by
  unfold phiToStruct
  by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte]
    by_cases hv : (CNF.distinctVars φ).length == 0
    · simp only [hv, ↓reduceIte]; intro _ hc; cases hc
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
      intro r hr t ht
      simp only [phiUnaryRels, phiClauseRels, List.mem_append, List.mem_map,
        List.mem_range] at hr
      rcases hr with ⟨i, hi, rfl⟩ | ⟨c, hc, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨rfl, fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; dsimp only; omega⟩
        · exact ⟨rfl, fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; dsimp only; omega⟩
      · have hcl : c.length = 3 := (hsyn'.1 c hc).1
        have hmem_v (k : ℕ) (hk : k < 3) :
            (CNF.distinctVars φ).idxOf (c.getD k (0, true)).1 <
              (CNF.distinctVars φ).length :=
          List.idxOf_lt_length_iff.2 (clause_getD_fst_mem_distinctVars hc (by omega))
        have h0 := hmem_v 0 (by omega)
        have h1 := hmem_v 1 (by omega)
        have h2 := hmem_v 2 (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> exact ⟨rfl, fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> (dsimp only; omega)⟩
  · simp only [hsyn]
    exact prop6BadStruct_wellFormed

private theorem ofFn_getElem?_val {n : ℕ} {f : Fin n → ℕ} {l : List ℕ}
    (h : List.ofFn f = l) (m : ℕ) (hm : m < n) :
    f ⟨m, hm⟩ = l.getD m 0 := by
  have h1 := congrArg (·.getD m 0) h
  have h2 : (List.ofFn f).getD m 0 = f ⟨m, hm⟩ := by
    simp [List.getD_eq_getElem?_getD, hm]
  exact h2.symm.trans h1

private theorem clause_evalOne_three_pos (τ : ℕ → Bool) (v0 v1 v2 : ℕ)
    {b0 b1 b2 : Bool} (hb0 : b0 = true) (hb1 : b1 = true) (hb2 : b2 = true)
    (h : Clause.evalOne τ [(v0, b0), (v1, b1), (v2, b2)] = true) :
    (τ v0 = true ∧ τ v1 = false ∧ τ v2 = false) ∨
    (τ v0 = false ∧ τ v1 = true ∧ τ v2 = false) ∨
    (τ v0 = false ∧ τ v1 = false ∧ τ v2 = true) := by
  subst hb0 hb1 hb2
  simp only [Clause.evalOne] at h
  cases h0 : τ v0 <;> cases h1 : τ v1 <;> cases h2 : τ v2 <;> simp [h0, h1, h2] at h ⊢

private theorem list_ofFn_eq_three {n : ℕ} (hn : n = 3) (g : Fin n → ℕ) :
    List.ofFn g = [g ⟨0, by omega⟩, g ⟨1, by omega⟩, g ⟨2, by omega⟩] := by
  subst hn; simp [List.ofFn_succ]

private theorem clause_embed_mem (τ : ℕ → Bool)
    (i0 i1 i2 e0 e1 e2 u0 u1 u2 : ℕ)
    (h0 : e0 = 2 * i0 + (if τ u0 = true then 1 else 0))
    (h1 : e1 = 2 * i1 + (if τ u1 = true then 1 else 0))
    (h2 : e2 = 2 * i2 + (if τ u2 = true then 1 else 0))
    (hb : (τ u0 = true ∧ τ u1 = false ∧ τ u2 = false) ∨
          (τ u0 = false ∧ τ u1 = true ∧ τ u2 = false) ∨
          (τ u0 = false ∧ τ u1 = false ∧ τ u2 = true)) :
    [e0, e1, e2] ∈
      [[2 * i0 + 1, 2 * i1, 2 * i2],
       [2 * i0, 2 * i1 + 1, 2 * i2],
       [2 * i0, 2 * i1, 2 * i2 + 1]] := by
  rw [h0, h1, h2]
  rcases hb with ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ | ⟨ht0, ht1, ht2⟩ <;>
    simp [ht0, ht1, ht2]

private theorem embed_val_eq (τ : ℕ → Bool) (vs : List ℕ) (i : Fin vs.length) (u : ℕ)
    (hu : vs[i.1] = u) :
    (⟨2 * i.1 + (if τ vs[i.1] then 1 else 0), by split <;> omega⟩ : Fin (2 * vs.length)).1 =
      2 * i.1 + (if τ u = true then 1 else 0) := by
  rw [hu]

private theorem phiToStruct_yes_satisfiesIds_aux {σ : FnSig} {S₁ : IdSet σ}
    (hs1h : S₁.IsHeightOne) (hs1c : S₁.IsConsistent)
    (φ : CNF ℕ) (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true)
    (τ : ℕ → Bool) (hτ : CNF.evalOne τ φ = true)
    (vs : List ℕ) (hvs : vs = CNF.distinctVars φ) (hposV : 0 < vs.length) :
    ({ card := 2 * vs.length,
       rels := phiUnaryRels vs.length ++ phiClauseRels φ } : RelStructure).SatisfiesIds
      S₁ := by
  have : Nonempty (Fin vs.length) := ⟨⟨0, hposV⟩⟩
  obtain ⟨I_V, hI_V, hids_V⟩ := hs1c (Fin vs.length)
  let retract : Fin (2 * vs.length) → Fin vs.length := fun x => ⟨x.1 / 2, by omega⟩
  let embed : Fin vs.length → Fin (2 * vs.length) := fun i =>
    ⟨2 * i.1 + (if τ vs[i.1] then 1 else 0), by split <;> omega⟩
  let J : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin (2 * vs.length)) → Fin (2 * vs.length) := fun f a =>
    embed (I_V f fun k => retract (a k))
  refine ⟨J, fun f r a ha => ?_, fun e he α => ?_⟩
  · have hrlt : r.1 < vs.length + φ.length := by
      simpa [phiUnaryRels, phiClauseRels] using r.isLt
    by_cases hru : r.1 < vs.length
    · have hrel_eq : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1] =
          (1, [[2 * r.1], [2 * r.1 + 1]]) := by
        rw [List.getElem_append_left (by simp [phiUnaryRels, hru])]
        simp [phiUnaryRels]
      have hrel_fst : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].1 = 1 :=
        congrArg Prod.fst hrel_eq
      have hrel_snd : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].2 =
          [[2 * r.1], [2 * r.1 + 1]] := congrArg Prod.snd hrel_eq
      have h0_lt : 0 < (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].1 := by
        rw [hrel_fst]; exact Nat.zero_lt_one
      have hret_all : ∀ k : Fin (σ.arity f),
          retract (a k ⟨0, h0_lt⟩) = ⟨r.1, hru⟩ := by
        intro k
        have hk := ha k
        rw [RelStructure.mem_relSet_iff] at hk
        dsimp only at hk
        simp only [Fin.getElem_fin, hrel_snd, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h0 | h1
        · have hval := ofFn_getElem?_val h0 0 h0_lt
          simp only [List.getD_cons_zero] at hval
          apply Fin.ext; dsimp only [retract]; omega
        · have hval := ofFn_getElem?_val h1 0 h0_lt
          simp only [List.getD_cons_zero] at hval
          apply Fin.ext; dsimp only [retract]; omega
      have hIdemp : I_V f (fun k => retract (a k ⟨0, h0_lt⟩)) = ⟨r.1, hru⟩ := by
        have hfun : (fun k => retract (a k ⟨0, h0_lt⟩)) =
            fun _ => ⟨r.1, hru⟩ := funext hret_all
        rw [hfun]; exact (hI_V f).2 ⟨r.1, hru⟩
      rw [RelStructure.mem_relSet_iff]
      dsimp only
      simp only [Fin.getElem_fin, hrel_snd]
      let xs := List.ofFn fun j : Fin ((phiUnaryRels vs.length ++
          phiClauseRels φ)[r.1].1) => (J f (fun j_1 => a j_1 j) : ℕ)
      have hofFn : xs = [(embed ⟨r.1, hru⟩).1] := by
        have hc : ∀ p, (J f (fun k => a k p)).1 = (embed ⟨r.1, hru⟩).1 := fun p => by
          have hp' : p.1 < (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].1 :=
            p.isLt
          have hp0 : p.1 = 0 := by rw [hrel_fst] at hp'; omega
          have ha_eq : (fun k => retract (a k p)) = fun k => retract (a k ⟨0, h0_lt⟩) := by
            funext k; congr 2; exact Fin.ext hp0
          dsimp only [J]; rw [ha_eq, hIdemp]
        apply List.ext_getElem
          (by simp only [xs, List.length_ofFn, hrel_fst, List.length_cons, List.length_nil])
        intro m hm1 hm2
        have hm0 : m = 0 := by simp [xs, hrel_fst] at hm1; omega
        subst hm0; simp only [xs, List.getElem_ofFn, List.getElem_singleton]; exact hc _
      change xs ∈ [[2 * r.1], [2 * r.1 + 1]]
      rw [hofFn]
      dsimp only [embed]
      cases τ vs[r.1] <;> simp
    · have hrc : r.1 - vs.length < φ.length := by omega
      let c := φ[r.1 - vs.length]
      have hc_mem : c ∈ φ := List.getElem_mem _
      have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
      have hcl := (hsyn'.1 c hc_mem).1
      have hidx_lt (m : ℕ) (hm : m < 3) :
          vs.idxOf (c.getD m (0, true)).1 < vs.length :=
        List.idxOf_lt_length_iff.2 (hvs ▸ clause_getD_fst_mem_distinctVars hc_mem (by omega))
      let idx (m : ℕ) (hm : m < 3) : Fin vs.length :=
        ⟨vs.idxOf (c.getD m (0, true)).1, hidx_lt m hm⟩
      let i0 : Fin vs.length := idx 0 (Nat.zero_lt_succ 2)
      let i1 : Fin vs.length := idx 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
      let i2 : Fin vs.length := idx 2 (Nat.lt_succ_self 2)
      have hrel_eq : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1] =
          (3, [[2 * i0.1 + 1, 2 * i1.1, 2 * i2.1],
               [2 * i0.1, 2 * i1.1 + 1, 2 * i2.1],
               [2 * i0.1, 2 * i1.1, 2 * i2.1 + 1]]) := by
        rw [List.getElem_append_right (by simpa [phiUnaryRels] using Nat.le_of_not_lt hru)]
        simp [phiClauseRels, phiUnaryRels, c, i0, i1, i2, idx, ← hvs]
      have hrel_fst : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].1 = 3 :=
        congrArg Prod.fst hrel_eq
      have hrel_snd : (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].2 =
          [[2 * i0.1 + 1, 2 * i1.1, 2 * i2.1],
           [2 * i0.1, 2 * i1.1 + 1, 2 * i2.1],
           [2 * i0.1, 2 * i1.1, 2 * i2.1 + 1]] := congrArg Prod.snd hrel_eq
      have hm_lt (m : Fin 3) :
          m.1 < (phiUnaryRels vs.length ++ phiClauseRels φ)[r.1].1 := by
        rw [hrel_fst]; exact m.isLt
      have hret_pos (m : Fin 3) :
          ∀ k : Fin (σ.arity f),
            retract (a k ⟨m.1, hm_lt m⟩) = idx m.1 m.isLt := by
        intro k
        have hk := ha k
        rw [RelStructure.mem_relSet_iff] at hk
        dsimp only at hk
        simp only [Fin.getElem_fin, hrel_snd, List.mem_cons, List.not_mem_nil, or_false] at hk
        apply Fin.ext
        rcases hk with ht | ht | ht
        all_goals
          have hval := ofFn_getElem?_val ht m.1 (hm_lt m)
          fin_cases m <;> simp [i0, i1, i2, idx] at hval ⊢ <;> dsimp only [retract] <;> omega
      have hout_pos (m : Fin 3) :
          (J f fun k => a k ⟨m.1, hm_lt m⟩) =
          embed (idx m.1 m.isLt) := by
        dsimp only [J]
        have hfun : (fun k => retract (a k ⟨m.1, hm_lt m⟩)) =
            fun _ => idx m.1 m.isLt := funext (hret_pos m)
        rw [hfun, (hI_V f).2]
      have hc_eval : c.evalOne τ = true := List.all_eq_true.1 hτ c hc_mem
      have hpos_lit : ∀ l ∈ c, l.2 = true := (OneSAT.positiveCheck_iff φ).1 hsyn'.2 c hc_mem
      have hctup : c = [c[0], c[1], c[2]] := list_eq_three hcl
      have h0t : c[0].2 = true := hpos_lit c[0] (List.getElem_mem (by omega))
      have h1t : c[1].2 = true := hpos_lit c[1] (List.getElem_mem (by omega))
      have h2t : c[2].2 = true := hpos_lit c[2] (List.getElem_mem (by omega))
      have hl0 : (c.getD 0 (0, true)).1 = c[0].1 := by
        simp [List.getD_eq_getElem?_getD, hcl]
      have hl1 : (c.getD 1 (0, true)).1 = c[1].1 := by
        simp [List.getD_eq_getElem?_getD, hcl]
      have hl2 : (c.getD 2 (0, true)).1 = c[2].1 := by
        simp [List.getD_eq_getElem?_getD, hcl]
      rw [hctup] at hc_eval
      have hb_true := clause_evalOne_three_pos τ c[0].1 c[1].1 c[2].1 h0t h1t h2t hc_eval
      have hemb0 : (embed i0).1 = 2 * i0.1 + (if τ c[0].1 = true then 1 else 0) :=
        embed_val_eq τ vs i0 c[0].1 ((List.getElem_idxOf (hidx_lt 0 (by omega))).trans hl0)
      have hemb1 : (embed i1).1 = 2 * i1.1 + (if τ c[1].1 = true then 1 else 0) :=
        embed_val_eq τ vs i1 c[1].1 ((List.getElem_idxOf (hidx_lt 1 (by omega))).trans hl1)
      have hemb2 : (embed i2).1 = 2 * i2.1 + (if τ c[2].1 = true then 1 else 0) :=
        embed_val_eq τ vs i2 c[2].1 ((List.getElem_idxOf (hidx_lt 2 (by omega))).trans hl2)
      rw [RelStructure.mem_relSet_iff]
      dsimp only
      simp only [Fin.getElem_fin, hrel_snd]
      rw [list_ofFn_eq_three hrel_fst (fun j => (J f (fun k => a k j) : ℕ))]
      have hv0e : (J f fun k => a k ⟨0, Nat.lt_of_lt_of_eq (Nat.zero_lt_succ 2) hrel_fst.symm⟩).1 =
          (embed i0).1 := by
        simpa [i0] using congrArg Fin.val (hout_pos 0)
      have hv1e : (J f fun k => a k
          ⟨1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hrel_fst.symm⟩).1 =
          (embed i1).1 := by
        simpa [i1] using congrArg Fin.val (hout_pos 1)
      have hv2e : (J f fun k => a k ⟨2, Nat.lt_of_lt_of_eq (Nat.lt_succ_self 2) hrel_fst.symm⟩).1 =
          (embed i2).1 := by
        simpa [i2] using congrArg Fin.val (hout_pos 2)
      rw [hv0e, hv1e, hv2e]
      exact clause_embed_mem τ i0.1 i1.1 i2.1
        (embed i0).1 (embed i1).1 (embed i2).1 c[0].1 c[1].1 c[2].1
        hemb0 hemb1 hemb2 hb_true
  · obtain ⟨he1, he2⟩ := hs1h e he
    have heval_h1 (t : Term σ) (ht : t.IsHeightOne) :
        t.eval J α = embed (t.eval I_V (fun v => retract (α v))) := by
      cases t with
      | var _ => cases ht
      | app f args =>
        simp only [Term.eval_app, J]
        congr 2; funext i
        rw [eval_of_isVar _ _ (ht i), eval_of_isVar _ _ (ht i)]
    rw [heval_h1 e.1 he1, heval_h1 e.2 he2, hids_V e he]

private theorem phiToStruct_yes_satisfiesIds {σ : FnSig} {S₁ : IdSet σ}
    (hs1h : S₁.IsHeightOne) (hs1c : S₁.IsConsistent)
    (φ : CNF ℕ) (hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true)
    (τ : ℕ → Bool) (hτ : CNF.evalOne τ φ = true)
    (hv : ¬ ((CNF.distinctVars φ).length == 0) = true) :
    ({ card := 2 * φ.distinctVars.length,
       rels := phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ } : RelStructure).SatisfiesIds
      S₁ :=
  phiToStruct_yes_satisfiesIds_aux hs1h hs1c φ hsyn τ hτ (CNF.distinctVars φ) rfl
    (Nat.pos_of_ne_zero (by simpa using hv))

/-- **Proposition 6**: For consistent height-one `S₁` and non-trivial height-one `S₂` with
`S₁ ⊨ S₂`, the promise metaproblem `PMeta(S₁, S₂)` is NP-hard. -/
theorem proposition6_pmeta_npHard {σ : FnSig} {S₁ S₂ : IdSet σ} (h : Entails S₁ S₂)
    (hs1h : S₁.IsHeightOne) (hs2h : S₂.IsHeightOne) (hs1c : S₁.IsConsistent)
    (hs2nt : ¬ S₂.IsTrivial) :
    PromiseProblem.NPHard encRelStructure (PMeta h) := by
  have harity_pos : ∀ f : σ.Sym, 0 < σ.arity f := by
    obtain ⟨I, hI, _⟩ := hs1c Bool
    exact fun f => (hI f).1
  refine (PromiseProblem.npHard_ofSet_iff.2 PositiveOneInExactThreeSAT_npHard).trans
    ⟨phiToStruct, computableInPolyTime_phiToStruct, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · -- YES case: `φ ∈ PositiveOneInExactThreeSAT` -> `phiToStruct φ ∈ Meta S₁`
    change φ ∈ PositiveOneInExactThreeSAT at hφ
    rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck] at hφ
    obtain ⟨hsyn, τ, hτ⟩ := hφ
    have hBwf := phiToStruct_wellFormed φ
    simp only [pmeta_yes_eq, mem_meta_iff]
    refine ⟨hBwf, ?_, ?_⟩
    · unfold phiToStruct
      simp only [hsyn, ↓reduceIte]
      by_cases hv : (CNF.distinctVars φ).length == 0 <;> simp [hv]
      have hposV : 0 < (CNF.distinctVars φ).length := Nat.pos_of_ne_zero (by simpa using hv)
      omega
    · unfold phiToStruct
      simp only [hsyn, ↓reduceIte]
      by_cases hv : (CNF.distinctVars φ).length == 0
      · simp only [hv, ↓reduceIte]
        obtain ⟨I, _, hids⟩ := hs1c (Fin 1)
        refine ⟨I, fun f i a ha => ?_, hids⟩
        exfalso; exact Nat.not_lt_zero _ i.isLt
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact phiToStruct_yes_satisfiesIds hs1h hs1c φ hsyn τ hτ hv
  · -- NO case: `φ ∉ PositiveOneInExactThreeSAT` -> `phiToStruct φ ∉ Meta S₂`
    change φ ∉ PositiveOneInExactThreeSAT at hφ
    rw [PositiveOneInExactThreeSAT.mem_iff_syntaxCheck, not_and] at hφ
    simp only [pmeta_no_eq, Set.mem_compl_iff, mem_meta_iff, not_and]
    intro hBwf _
    by_cases hsyn : PositiveOneInExactThreeSAT.syntaxCheck φ = true
    · have hunsat : ¬ φ.OneSatisfiable := hφ hsyn
      have hne : φ ≠ [] := fun hnil => hunsat ⟨fun _ => false, by simp [hnil, CNF.evalOne]⟩
      have hVpos : 0 < (CNF.distinctVars φ).length := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne
        have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
        have hc3 : c.length = 3 := (hsyn'.1 c hc).1
        exact List.length_pos_of_mem (clause_getD_fst_mem_distinctVars (k := 0) hc (by omega))
      have hv_ne : ((CNF.distinctVars φ).length == 0) = false := by
        simp [Nat.ne_of_gt hVpos]
      unfold phiToStruct
      simp only [hsyn, ↓reduceIte, hv_ne, Bool.false_eq_true]
      rintro ⟨I, hpoly, hids⟩
      let vs := CNF.distinctVars φ
      let V := vs.length
      let toEl (i : Fin V) (b : Bool) : Fin (2 * V) :=
        ⟨2 * i.1 + (if b then 1 else 0), by
          have hi : i.1 < V := i.isLt
          split <;> omega⟩
      let g (f : σ.Sym) (i : Fin V) (x : Fin (σ.arity f) → Bool) : Bool :=
        decide ((I f fun p => toEl i (x p)).1 = 2 * i.1 + 1)
      have hg_spec (f : σ.Sym) (i : Fin V) (x : Fin (σ.arity f) → Bool) :
          I f (fun p => toEl i (x p)) = toEl i (g f i x) := by
        have hi_lt : i.1 < (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ).length := by
          simp only [List.length_append, phiUnaryRels, List.length_map, List.length_range]
          have hi := i.isLt; dsimp only [V, vs] at hi; omega
        have hrel_u : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[i.1] =
            (1, [[2 * i.1], [2 * i.1 + 1]]) := by
          rw [List.getElem_append_left
            (by simp only [phiUnaryRels, List.length_map, List.length_range]; exact i.isLt)]
          simp [phiUnaryRels]
        have hrel_fst : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[i.1].1 = 1 :=
          congrArg Prod.fst hrel_u
        have hrel_snd : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[i.1].2 =
            [[2 * i.1], [2 * i.1 + 1]] := congrArg Prod.snd hrel_u
        have hp := hpoly f ⟨i.1, hi_lt⟩
          (fun p _ => toEl i (x p)) (fun p => by
            rw [RelStructure.mem_relSet_iff]
            dsimp only
            simp only [Fin.getElem_fin, hrel_snd,
              List.ofFn_const, hrel_fst, List.replicate_one, List.mem_cons, List.not_mem_nil,
              or_false]
            cases x p <;> simp [toEl])
        rw [RelStructure.mem_relSet_iff] at hp
        dsimp only at hp
        simp only [Fin.getElem_fin, hrel_snd,
          List.ofFn_const, hrel_fst, List.replicate_one, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with h0 | h1
        · have hv0 : (I f fun p => toEl i (x p)).1 = 2 * i.1 := by simpa using h0
          apply Fin.ext; dsimp only [g, toEl]
          have hdec : decide ((I f fun p => toEl i (x p)).1 = 2 * i.1 + 1) = false := by
            simp [hv0]
          rw [hdec, hv0]; simp
        · have hv1 : (I f fun p => toEl i (x p)).1 = 2 * i.1 + 1 := by simpa using h1
          apply Fin.ext; dsimp only [g, toEl]
          have hdec : decide ((I f fun p => toEl i (x p)).1 = 2 * i.1 + 1) = true := by
            simp [hv1]
          rw [hdec, hv1]; simp
      let headSym : Term σ → Option σ.Sym
        | .var _ => none
        | .app f _ => some f
      let adj (f f' : σ.Sym) : Prop :=
        ∃ e ∈ S₂, headSym e.1 = some f ∧ headSym e.2 = some f'
      let equiv := Relation.EqvGen adj
      let val0 (f : σ.Sym) (i : Fin V) : Bool := g f i (fun _ => false)
      let val1 (f : σ.Sym) (i : Fin V) : Bool := g f i (fun _ => true)
      have heqv_val0 : ∀ {f f'}, equiv f f' → ∀ i, val0 f i = val0 f' i := by
        intro f f' heqv
        induction heqv with
        | rel a b hab =>
          intro i
          obtain ⟨e, he, ha, hb⟩ := hab
          obtain ⟨he1, he2⟩ := hs2h e he
          cases ht1 : e.1 with
          | var _ => rw [ht1] at he1; cases he1
          | app f1 args1 =>
            cases ht2 : e.2 with
            | var _ => rw [ht2] at he2; cases he2
            | app f2 args2 =>
              have hf1 : f1 = a := by simpa [ht1, headSym] using ha
              have hf2 : f2 = b := by simpa [ht2, headSym] using hb
              subst f1; subst f2
              have heval := hids e he (fun _ => toEl i false)
              rw [ht1, ht2] at heval
              have harg1 : (fun k => (args1 k).eval I (fun _ => toEl i false)) =
                  fun _ => toEl i false :=
                funext fun k => eval_of_isVar I _ (by rw [ht1] at he1; exact he1 k)
              have harg2 : (fun k => (args2 k).eval I (fun _ => toEl i false)) =
                  fun _ => toEl i false :=
                funext fun k => eval_of_isVar I _ (by rw [ht2] at he2; exact he2 k)
              simp only [Term.eval_app] at heval
              rw [harg1, harg2, hg_spec, hg_spec] at heval
              have hinj := congrArg Fin.val heval
              dsimp only [toEl] at hinj
              cases h0a : val0 a i <;> cases h0b : val0 b i
              · rfl
              · simp only [val0, h0a, h0b, Bool.false_eq_true, ↓reduceIte] at hinj; omega
              · simp only [val0, h0a, h0b, Bool.false_eq_true, ↓reduceIte] at hinj; omega
              · rfl
        | refl _ => intro _; rfl
        | symm _ _ _ ih => intro i; exact (ih i).symm
        | trans _ _ _ _ _ ih1 ih2 => intro i; exact (ih1 i).trans (ih2 i)
      have heqv_val1 : ∀ {f f'}, equiv f f' → ∀ i, val1 f i = val1 f' i := by
        intro f f' heqv
        induction heqv with
        | rel a b hab =>
          intro i
          obtain ⟨e, he, ha, hb⟩ := hab
          obtain ⟨he1, he2⟩ := hs2h e he
          cases ht1 : e.1 with
          | var _ => rw [ht1] at he1; cases he1
          | app f1 args1 =>
            cases ht2 : e.2 with
            | var _ => rw [ht2] at he2; cases he2
            | app f2 args2 =>
              have hf1 : f1 = a := by simpa [ht1, headSym] using ha
              have hf2 : f2 = b := by simpa [ht2, headSym] using hb
              subst f1; subst f2
              have heval := hids e he (fun _ => toEl i true)
              rw [ht1, ht2] at heval
              have harg1 : (fun k => (args1 k).eval I (fun _ => toEl i true)) =
                  fun _ => toEl i true :=
                funext fun k => eval_of_isVar I _ (by rw [ht1] at he1; exact he1 k)
              have harg2 : (fun k => (args2 k).eval I (fun _ => toEl i true)) =
                  fun _ => toEl i true :=
                funext fun k => eval_of_isVar I _ (by rw [ht2] at he2; exact he2 k)
              simp only [Term.eval_app] at heval
              rw [harg1, harg2, hg_spec, hg_spec] at heval
              have hinj := congrArg Fin.val heval
              dsimp only [toEl] at hinj
              cases h1a : val1 a i <;> cases h1b : val1 b i
              · rfl
              · simp only [val1, h1a, h1b, Bool.false_eq_true, ↓reduceIte] at hinj; omega
              · simp only [val1, h1a, h1b, Bool.false_eq_true, ↓reduceIte] at hinj; omega
              · rfl
        | refl _ => intro _; rfl
        | symm _ _ _ ih => intro i; exact (ih i).symm
        | trans _ _ _ _ _ ih1 ih2 => intro i; exact (ih1 i).trans (ih2 i)
      have hex_nontrivial : ∃ q₀ : Quot equiv,
          ¬ ∃ J : ∀ f : σ.Sym, (Fin (σ.arity f) → Bool) → Bool,
            (∀ f, ∃ j : Fin (σ.arity f), J f = fun a => a j) ∧
            ∀ e ∈ S₂, (∃ f, Quot.mk equiv f = q₀ ∧ headSym e.1 = some f) →
              ∀ α : ℕ → Bool, e.1.eval J α = e.2.eval J α := by
        by_contra hcon
        push Not at hcon
        choose Jc hJc_proj hJc_eq using hcon
        let J : ∀ f : σ.Sym, (Fin (σ.arity f) → Bool) → Bool := fun f =>
          Jc (Quot.mk equiv f) f
        apply hs2nt
        refine ⟨J, fun f => hJc_proj (Quot.mk equiv f) f, fun e he α => ?_⟩
        obtain ⟨he1, he2⟩ := hs2h e he
        cases ht1 : e.1 with
        | var _ => rw [ht1] at he1; cases he1
        | app f1 args1 =>
          cases ht2 : e.2 with
          | var _ => rw [ht2] at he2; cases he2
          | app f2 args2 =>
            have heqv12 : equiv f1 f2 := Relation.EqvGen.rel f1 f2
              ⟨e, he, by simp [ht1, headSym], by simp [ht2, headSym]⟩
            have hqeq : Quot.mk equiv f1 = Quot.mk equiv f2 := Quot.sound heqv12
            have heq := hJc_eq (Quot.mk equiv f1) e he ⟨f1, rfl, by simp [ht1, headSym]⟩ α
            rw [ht1, ht2] at heq
            have harg1 : (fun k => (args1 k).eval J α) =
                (fun k => (args1 k).eval (Jc (Quot.mk equiv f1)) α) := by
              ext k
              rw [eval_of_isVar J _ (by rw [ht1] at he1; exact he1 k),
                eval_of_isVar _ _ (by rw [ht1] at he1; exact he1 k)]
            have harg2 : (fun k => (args2 k).eval J α) =
                (fun k => (args2 k).eval (Jc (Quot.mk equiv f1)) α) := by
              ext k
              rw [eval_of_isVar J _ (by rw [ht2] at he2; exact he2 k),
                eval_of_isVar _ _ (by rw [ht2] at he2; exact he2 k)]
            simp only [Term.eval_app] at heq ⊢
            rw [harg1, harg2]
            have hright : Jc (Quot.mk equiv f2) f2
                  (fun k => (args2 k).eval (Jc (Quot.mk equiv f1)) α) =
                Jc (Quot.mk equiv f1) f2
                  (fun k => (args2 k).eval (Jc (Quot.mk equiv f1)) α) := by
              rw [hqeq]
            dsimp only [J]
            rw [hright]
            exact heq
      obtain ⟨q₀, hq₀⟩ := hex_nontrivial
      obtain ⟨f₀, rfl⟩ := Quot.exists_rep q₀
      let v : Fin V → Bool := fun i => val0 f₀ i
      let τ : ℕ → Bool := fun x =>
        if hx : x ∈ vs then v ⟨vs.idxOf x, List.idxOf_lt_length_iff.2 hx⟩ else false
      have hex_bad : ∃ c ∈ φ, c.evalOne τ ≠ true := by
        by_contra hall
        push Not at hall
        exact hunsat ⟨τ, List.all_eq_true.2 fun c hc => hall c hc⟩
      obtain ⟨c, hc_mem, hc_bad⟩ := hex_bad
      have hsyn' := (PositiveOneInExactThreeSAT.syntaxCheck_iff φ).1 hsyn
      have hcl := (hsyn'.1 c hc_mem).1
      have hpos_lit : ∀ l ∈ c, l.2 = true := (OneSAT.positiveCheck_iff φ).1 hsyn'.2 c hc_mem
      have hidx_lt (m : ℕ) (hm : m < 3) : vs.idxOf (c.getD m (0, true)).1 < V :=
        List.idxOf_lt_length_iff.2 (clause_getD_fst_mem_distinctVars hc_mem (by omega))
      let idx (m : ℕ) (hm : m < 3) : Fin V :=
        ⟨vs.idxOf (c.getD m (0, true)).1, hidx_lt m hm⟩
      let i0 := idx 0 (by omega)
      let i1 := idx 1 (by omega)
      let i2 := idx 2 (by omega)
      obtain ⟨l0, l1, l2, hctup⟩ := list_eq_three_ex hcl
      let rc_idx : ℕ := V + φ.idxOf c
      have hrc_lt : rc_idx < (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ).length := by
        have := List.idxOf_lt_length_iff.2 hc_mem
        simp only [List.length_append, phiUnaryRels, phiClauseRels, List.length_map,
          List.length_range]
        dsimp only [V, vs, rc_idx]; omega
      have hrel_ceq : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx] =
          (3, [[2 * i0.1 + 1, 2 * i1.1, 2 * i2.1],
               [2 * i0.1, 2 * i1.1 + 1, 2 * i2.1],
               [2 * i0.1, 2 * i1.1, 2 * i2.1 + 1]]) := by
        have hunlen : (phiUnaryRels φ.distinctVars.length).length = V := by
          simp [phiUnaryRels, V, vs]
        rw [List.getElem_append_right (by dsimp only [rc_idx]; omega)]
        simp only [phiClauseRels, hunlen, rc_idx, Nat.add_sub_cancel_left, List.getElem_map,
          List.getElem_idxOf (List.idxOf_lt_length_iff.2 hc_mem)]
        rfl
      have hrel_fst : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx].1 = 3 :=
        congrArg Prod.fst hrel_ceq
      have hrel_snd : (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx].2 =
          [[2 * i0.1 + 1, 2 * i1.1, 2 * i2.1],
           [2 * i0.1, 2 * i1.1 + 1, 2 * i2.1],
           [2 * i0.1, 2 * i1.1, 2 * i2.1 + 1]] := congrArg Prod.snd hrel_ceq
      have hc_preserve (f : σ.Sym) (a : Fin 3 → Fin (σ.arity f) → Bool)
          (ha : ∀ p : Fin (σ.arity f), (fun r => a r p) ∈ oneInThreeRelSet) :
          ![g f i0 (a 0), g f i1 (a 1), g f i2 (a 2)] ∈ oneInThreeRelSet := by
        let iVec : Fin 3 → Fin V := ![i0, i1, i2]
        let tup (p : Fin (σ.arity f)) :
            Fin (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx].1 → Fin (2 * V) :=
          fun r => toEl (iVec ⟨r.1, Nat.lt_of_lt_of_eq r.isLt hrel_fst⟩)
            (a ⟨r.1, Nat.lt_of_lt_of_eq r.isLt hrel_fst⟩ p)
        have ha' : ∀ p : Fin (σ.arity f),
            tup p ∈
            ({card := 2 * φ.distinctVars.length,
              rels := phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ} : RelStructure).relSet
              ⟨rc_idx, hrc_lt⟩ := by
          intro p
          rw [RelStructure.mem_relSet_iff]
          change (List.ofFn fun r => (tup p r).1) ∈
            (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx].2
          rw [hrel_snd]
          rw [list_ofFn_eq_three hrel_fst (fun r => (tup p r).1)]
          rcases ha p with h | h | h
          · have h0 : a 0 p = true := congrFun h 0
            have h1 : a 1 p = false := congrFun h 1
            have h2 : a 2 p = false := congrFun h 2
            simp [tup, iVec, toEl, h0, h1, h2]
          · have h0 : a 0 p = false := congrFun h 0
            have h1 : a 1 p = true := congrFun h 1
            have h2 : a 2 p = false := congrFun h 2
            simp [tup, iVec, toEl, h0, h1, h2]
          · have h0 : a 0 p = false := congrFun h 0
            have h1 : a 1 p = false := congrFun h 1
            have h2 : a 2 p = true := congrFun h 2
            simp [tup, iVec, toEl, h0, h1, h2]
        have hp := hpoly f ⟨rc_idx, hrc_lt⟩ tup ha'
        rw [RelStructure.mem_relSet_iff] at hp
        dsimp only at hp
        simp only [Fin.getElem_fin] at hp
        rw [hrel_snd] at hp
        have hm3 : ∀ m : ℕ, m < 3 →
            m < (phiUnaryRels φ.distinctVars.length ++ phiClauseRels φ)[rc_idx].1 := by
          intro m hm; rw [hrel_fst]; exact hm
        have hbool_true (n : ℕ) (b : Bool)
            (hb : 2 * n + (if b then 1 else 0) = 2 * n + 1) : b = true := by
          cases b <;> simp at hb ⊢
        have hbool_false (n : ℕ) (b : Bool)
            (hb : 2 * n + (if b then 1 else 0) = 2 * n) : b = false := by
          cases b <;> simp at hb ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ht | ht | ht
        · have h0 := ofFn_getElem?_val ht 0 (hm3 0 (by omega))
          have h1 := ofFn_getElem?_val ht 1 (hm3 1 (by omega))
          have h2 := ofFn_getElem?_val ht 2 (hm3 2 (by omega))
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
          change (I f fun p => toEl i0 (a 0 p)).1 = 2 * i0.1 + 1 at h0
          change (I f fun p => toEl i1 (a 1 p)).1 = 2 * i1.1 at h1
          change (I f fun p => toEl i2 (a 2 p)).1 = 2 * i2.1 at h2
          rw [hg_spec f i0 (a 0)] at h0
          rw [hg_spec f i1 (a 1)] at h1
          rw [hg_spec f i2 (a 2)] at h2
          left; funext r; fin_cases r
          · exact hbool_true i0.1 _ h0
          · exact hbool_false i1.1 _ h1
          · exact hbool_false i2.1 _ h2
        · have h0 := ofFn_getElem?_val ht 0 (hm3 0 (by omega))
          have h1 := ofFn_getElem?_val ht 1 (hm3 1 (by omega))
          have h2 := ofFn_getElem?_val ht 2 (hm3 2 (by omega))
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
          change (I f fun p => toEl i0 (a 0 p)).1 = 2 * i0.1 at h0
          change (I f fun p => toEl i1 (a 1 p)).1 = 2 * i1.1 + 1 at h1
          change (I f fun p => toEl i2 (a 2 p)).1 = 2 * i2.1 at h2
          rw [hg_spec f i0 (a 0)] at h0
          rw [hg_spec f i1 (a 1)] at h1
          rw [hg_spec f i2 (a 2)] at h2
          right; left; funext r; fin_cases r
          · exact hbool_false i0.1 _ h0
          · exact hbool_true i1.1 _ h1
          · exact hbool_false i2.1 _ h2
        · have h0 := ofFn_getElem?_val ht 0 (hm3 0 (by omega))
          have h1 := ofFn_getElem?_val ht 1 (hm3 1 (by omega))
          have h2 := ofFn_getElem?_val ht 2 (hm3 2 (by omega))
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
          change (I f fun p => toEl i0 (a 0 p)).1 = 2 * i0.1 at h0
          change (I f fun p => toEl i1 (a 1 p)).1 = 2 * i1.1 at h1
          change (I f fun p => toEl i2 (a 2 p)).1 = 2 * i2.1 + 1 at h2
          rw [hg_spec f i0 (a 0)] at h0
          rw [hg_spec f i1 (a 1)] at h1
          rw [hg_spec f i2 (a 2)] at h2
          right; right; funext r; fin_cases r
          · exact hbool_false i0.1 _ h0
          · exact hbool_false i1.1 _ h1
          · exact hbool_true i2.1 _ h2
      have hnot13 : ![v i0, v i1, v i2] ∉ oneInThreeRelSet := by
        intro hmem
        have hvτ (m : ℕ) (hm : m < 3) : τ (c.getD m (0, true)).1 = v (idx m hm) := by
          have hmemV : (c.getD m (0, true)).1 ∈ vs :=
            clause_getD_fst_mem_distinctVars hc_mem (by omega)
          dsimp only [τ]; rw [dite_eq_left hmemV]
        have hok : c.evalOne τ = true := by
          have h0v : τ l0.1 = v i0 := by
            have := hvτ 0 (by omega)
            have hl0 : l0.1 = (c.getD 0 (0, true)).1 := by simp [hctup]
            rwa [← hl0] at this
          have h1v : τ l1.1 = v i1 := by
            have := hvτ 1 (by omega)
            have hl1 : l1.1 = (c.getD 1 (0, true)).1 := by simp [hctup]
            rwa [← hl1] at this
          have h2v : τ l2.1 = v i2 := by
            have := hvτ 2 (by omega)
            have hl2 : l2.1 = (c.getD 2 (0, true)).1 := by simp [hctup]
            rwa [← hl2] at this
          have hp0 : l0.2 = true := hpos_lit l0 (by rw [hctup]; simp)
          have hp1 : l1.2 = true := hpos_lit l1 (by rw [hctup]; simp)
          have hp2 : l2.2 = true := hpos_lit l2 (by rw [hctup]; simp)
          rw [hctup]
          simp only [Clause.evalOne, List.countP_cons, List.countP_nil, Literal.eval,
            hp0, hp1, hp2, h0v, h1v, h2v]
          rcases hmem with h | h | h
          · have ha0 : v i0 = true := congrFun h 0
            have ha1 : v i1 = false := congrFun h 1
            have ha2 : v i2 = false := congrFun h 2
            simp [ha0, ha1, ha2]
          · have ha0 : v i0 = false := congrFun h 0
            have ha1 : v i1 = true := congrFun h 1
            have ha2 : v i2 = false := congrFun h 2
            simp [ha0, ha1, ha2]
          · have ha0 : v i0 = false := congrFun h 0
            have ha1 : v i1 = false := congrFun h 1
            have ha2 : v i2 = true := congrFun h 2
            simp [ha0, ha1, ha2]
        exact hc_bad hok
      have hr1 := hc_preserve f₀ ![fun _ => true, fun _ => false, fun _ => false] fun p => by
        left; funext r; fin_cases r <;> rfl
      have hr2 := hc_preserve f₀ ![fun _ => false, fun _ => true, fun _ => false] fun p => by
        right; left; funext r; fin_cases r <;> rfl
      have hr3 := hc_preserve f₀ ![fun _ => false, fun _ => false, fun _ => true] fun p => by
        right; right; funext r; fin_cases r <;> rfl
      have hv0 : v i0 = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        have hv1 : v i1 = false := by
          rcases hr3 with h | h | h
          · exact congrFun h 1
          · exact absurd (congrFun h 0) (by simp [v, val0, htrue])
          · exact absurd (congrFun h 0) (by simp [v, val0, htrue])
        have hv2 : v i2 = false := by
          rcases hr2 with h | h | h
          · exact congrFun h 2
          · exact absurd (congrFun h 0) (by simp [v, val0, htrue])
          · exact absurd (congrFun h 0) (by simp [v, val0, htrue])
        exact hnot13 (Or.inl (by funext r; fin_cases r <;> simp [htrue, hv1, hv2]))
      have hv1 : v i1 = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        have hv2 : v i2 = false := by
          rcases hr1 with h | h | h
          · exact absurd (congrFun h 1) (by simp [v, val0, htrue])
          · exact congrFun h 2
          · exact absurd (congrFun h 1) (by simp [v, val0, htrue])
        exact hnot13 (Or.inr (Or.inl (by funext r; fin_cases r <;> simp [hv0, htrue, hv2])))
      have hv2 : v i2 = false := by
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        exact hnot13 (Or.inr (Or.inr (by funext r; fin_cases r <;> simp [hv0, hv1, htrue])))
      have hw0 : val1 f₀ i0 = true := by
        rcases hr1 with h | h | h
        · exact congrFun h 0
        · exact absurd (congrFun h 1) (by simp [v, val0, hv1])
        · exact absurd (congrFun h 2) (by simp [v, val0, hv2])
      have hw1 : val1 f₀ i1 = true := by
        rcases hr2 with h | h | h
        · exact absurd (congrFun h 0) (by simp [v, val0, hv0])
        · exact congrFun h 1
        · exact absurd (congrFun h 2) (by simp [v, val0, hv2])
      have hw2 : val1 f₀ i2 = true := by
        rcases hr3 with h | h | h
        · exact absurd (congrFun h 0) (by simp [v, val0, hv0])
        · exact absurd (congrFun h 1) (by simp [v, val0, hv1])
        · exact congrFun h 2
      have hproj_comp (f : σ.Sym) (hf : equiv f₀ f) :
          ∃ j : Fin (σ.arity f), g f i0 = fun x => x j := by
        have h0' : ∀ r : Fin 3, (![g f i0, g f i1, g f i2] r) (fun _ => false) = false := by
          intro r; fin_cases r
          · exact (heqv_val0 hf i0).symm.trans hv0
          · exact (heqv_val0 hf i1).symm.trans hv1
          · exact (heqv_val0 hf i2).symm.trans hv2
        have h1' : ∀ r : Fin 3, (![g f i0, g f i1, g f i2] r) (fun _ => true) = true := by
          intro r; fin_cases r
          · exact (heqv_val1 hf i0).symm.trans hw0
          · exact (heqv_val1 hf i1).symm.trans hw1
          · exact (heqv_val1 hf i2).symm.trans hw2
        obtain ⟨j, hj⟩ := isProjection_of_oneInThree_multi (harity_pos f)
          ![g f i0, g f i1, g f i2] h0' h1' fun a ha => by
            convert hc_preserve f a ha using 1; ext r; fin_cases r <;> rfl
        exact ⟨j, hj 0⟩
      apply hq₀
      classical
      let J : ∀ f : σ.Sym, (Fin (σ.arity f) → Bool) → Bool := fun f a =>
        if hf : equiv f₀ f then a (Classical.choose (hproj_comp f hf)) else a ⟨0, harity_pos f⟩
      refine ⟨J, fun f => ?_, fun e he ⟨f, hqf, hhs⟩ α => ?_⟩
      · by_cases hf : equiv f₀ f
        · exact ⟨Classical.choose (hproj_comp f hf), funext fun a => by simp [J, hf]⟩
        · exact ⟨⟨0, harity_pos f⟩, funext fun a => by simp [J, hf]⟩
      · have hflat : ∀ a b, Relation.EqvGen equiv a b → equiv a b := by
          intro a b hab
          induction hab with
          | rel _ _ h => exact h
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ h => exact Relation.EqvGen.symm _ _ h
          | trans _ _ _ _ _ h1 h2 => exact Relation.EqvGen.trans _ _ _ h1 h2
        have hf0 : equiv f₀ f := hflat f₀ f (Quot.eq.1 hqf.symm)
        obtain ⟨he1, he2⟩ := hs2h e he
        cases ht1 : e.1 with
        | var _ => rw [ht1] at he1; cases he1
        | app f1 args1 =>
          cases ht2 : e.2 with
          | var _ => rw [ht2] at he2; cases he2
          | app f2 args2 =>
            have hf1 : f1 = f := by simpa [ht1, headSym] using hhs
            subst f1
            have heqv12 : equiv f f2 := Relation.EqvGen.rel f f2
              ⟨e, he, by simp [ht1, headSym], by simp [ht2, headSym]⟩
            have hf2 : equiv f₀ f2 := Relation.EqvGen.trans _ _ _ hf0 heqv12
            have heval := hids e he (fun v => toEl i0 (α v))
            rw [ht1, ht2] at heval
            have harg1 (I' : ∀ u, (Fin (σ.arity u) → Fin (2 * V)) → Fin (2 * V)) :
                (fun k => (args1 k).eval I' (fun v => toEl i0 (α v))) =
                fun k => toEl i0 (α (args1 k).varIdx) :=
              funext fun k => eval_of_isVar I' _ (by rw [ht1] at he1; exact he1 k)
            have harg2 (I' : ∀ u, (Fin (σ.arity u) → Fin (2 * V)) → Fin (2 * V)) :
                (fun k => (args2 k).eval I' (fun v => toEl i0 (α v))) =
                fun k => toEl i0 (α (args2 k).varIdx) :=
              funext fun k => eval_of_isVar I' _ (by rw [ht2] at he2; exact he2 k)
            simp only [Term.eval_app] at heval
            rw [harg1 I, harg2 I, hg_spec, hg_spec] at heval
            have hg_eq : g f i0 (fun k => α (args1 k).varIdx) =
                g f2 i0 (fun k => α (args2 k).varIdx) := by
              have := congrArg Fin.val heval
              dsimp only [toEl] at this
              cases hgA : g f i0 (fun k => α (args1 k).varIdx) <;>
                cases hgB : g f2 i0 (fun k => α (args2 k).varIdx) <;> simp_all
            have hj1 := congrFun (Classical.choose_spec (hproj_comp f hf0))
              (fun k => α (args1 k).varIdx)
            have hj2 := congrFun (Classical.choose_spec (hproj_comp f2 hf2))
              (fun k => α (args2 k).varIdx)
            dsimp only at hj1 hj2
            have harg1J : (fun k => (args1 k).eval J α) = fun k => α (args1 k).varIdx :=
              funext fun k => eval_of_isVar J α (by rw [ht1] at he1; exact he1 k)
            have harg2J : (fun k => (args2 k).eval J α) = fun k => α (args2 k).varIdx :=
              funext fun k => eval_of_isVar J α (by rw [ht2] at he2; exact he2 k)
            simp only [Term.eval_app, harg1J, harg2J]
            dsimp only [J]
            rw [dite_eq_left hf0, dite_eq_left hf2, ← hj1, ← hj2, hg_eq]
    · unfold phiToStruct
      simp only [hsyn]
      exact prop6BadStruct_not_satisfies harity_pos hs2nt

/-- **Theorem 4** (Chen–Larose): For a non-trivial consistent finite set `S` of height-one
identities over a finite signature, `Meta S` is NP-complete. -/
theorem theorem4_meta_npComplete {σ : FnSig} {S : IdSet σ}
    (ids : List (Identity σ)) [Finite σ.Sym] (hids : ∀ e, e ∈ S ↔ e ∈ ids)
    (hsh : S.IsHeightOne) (hsc : S.IsConsistent) (hsnt : ¬ S.IsTrivial) :
    NPComplete encRelStructure (Meta S) :=
  ⟨meta_mem_NP ids hids,
    PromiseProblem.npHard_ofSet_iff.1
      (proposition6_pmeta_npHard (entails_refl S) hsh hsh hsc hsnt)⟩

end Papers.lipics_icalp_2026_169
