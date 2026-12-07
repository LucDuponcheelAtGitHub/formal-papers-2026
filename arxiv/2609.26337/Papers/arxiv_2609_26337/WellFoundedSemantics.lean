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
public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Transfinite Well-Founded Inductions and Well-Founded Models of $\mathrm{FO(ID)}$

This module formalizes the transfinite well-founded induction theory of Appendix A
(`app-well-founded-semantics.tex`), including precision monotonicity along well-founded inductions
(`rem:props-wf-inductions`), the Denecker–Vennekens existence and uniqueness theorem for terminal
well-founded inductions and well-founded models, totality of stratified and positive definitions,
and the behavior of `evenDef` in both the standard natural-number context and the two-element
stationary non-total context.

## Main declarations

- `Papers.arxiv_2609_26337.IsWfInduction.leP_of_le`,
  `Papers.arxiv_2609_26337.IsWfInduction.eval_preserved_of_le`,
  `Papers.arxiv_2609_26337.IsWfInduction.exists_succ_stage_of_evalAtom_ne_u`,
  `Papers.arxiv_2609_26337.IsWfInduction.single_atom_refinement`: Structural properties of
  well-founded inductions (`rem:props-wf-inductions`).
- `Papers.arxiv_2609_26337.exists_terminalWfInduction`,
  `Papers.arxiv_2609_26337.unique_terminalWfInduction_limit`,
  `Papers.arxiv_2609_26337.existsUnique_wfModel`: Existence and uniqueness of terminal
  well-founded inductions and well-founded models (Denecker and Vennekens).
- `Papers.arxiv_2609_26337.FOIDDef.isTotalInContext_of_isStratified`,
  `Papers.arxiv_2609_26337.FOIDDef.isTotal_of_isStratified`,
  `Papers.arxiv_2609_26337.FOIDDef.isTotal_of_isPositive`: Stratified and positive definitions
  are total in every context.
- `Papers.arxiv_2609_26337.natEvenContext`,
  `Papers.arxiv_2609_26337.stationaryEvenContext`: Totality of `evenDef` on $\mathbb{N}$ and
  non-totality on the two-element stationary context.
-/

public section

namespace Papers.arxiv_2609_26337

universe u

private theorem ThreeValStruct.expandsContext_iff {D : Type*} {Φ : FOIDDef}
    {A : ThreeValStruct D} {O : TwoValStruct D} :
    A.ExpandsContext Φ O ↔ A.voc = O.voc ∧ A.interpFunc = O.interpFunc ∧
      ∀ P ∉ Φ.defPreds, ∀ args : Fin P.arity → D,
        A.interpPred P args = Bool.toThreeVal (O.interpPred P args) := Iff.rfl

private theorem isRefinement_iff {D : Type*} {Φ : FOIDDef} {A A' : ThreeValStruct D} :
    IsRefinement Φ A A' ↔
      ∃ U : Set (DomainAtom D), U.Nonempty ∧
        U ⊆ domainAtomsOf Φ.defPreds ∧
        (∀ atA ∈ U, A.evalAtom atA = .u) ∧
        ((A' = A.setAtoms U .t ∧ ∀ atA ∈ U, evalMergedBody Φ A atA = .t) ∨
         (A' = A.setAtoms U .f ∧ ∀ atA ∈ U, evalMergedBody Φ A' atA = .f)) := Iff.rfl

private theorem isPLimit_iff {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {lam : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D} {Alam : ThreeValStruct D} :
    IsPLimit Φ O lam A Alam ↔
      Alam.ExpandsContext Φ O ∧
      (∀ i < lam, (A i).leP Alam) ∧
      (∀ B : ThreeValStruct D, B.ExpandsContext Φ O → (∀ i < lam, (A i).leP B) →
        Alam.leP B) := Iff.rfl

/-! ### Appendix A: Properties of Well-Founded Inductions -/

/-- Every $\Phi$-refinement strictly increases precision: `A.leP A'` and `A ≠ A'`. -/
theorem IsRefinement.leP {D : Type*} {Φ : FOIDDef} {A A' : ThreeValStruct D}
    (h : IsRefinement Φ A A') : A.leP A' ∧ A ≠ A' := by
  rcases isRefinement_iff.mp h with ⟨U, hUne, _, hUu, hcases⟩
  have hle : A.leP A' := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    · refine ThreeValStruct.leP_iff.mpr ⟨rfl, rfl, fun P args ↦ ?_⟩
      rw [ThreeValStruct.setAtoms_interpPred]
      split_ifs with hmem
      · rw [show A.interpPred P args = A.evalAtom ⟨P, args⟩ from rfl, hUu ⟨P, args⟩ hmem]
        exact ThreeVal.u_leP _
      · exact ThreeVal.leP_refl _
  refine ⟨hle, fun heq ↦ ?_⟩
  rcases hUne with ⟨⟨P, args⟩, hmem⟩
  have h1 : A.evalAtom ⟨P, args⟩ = .u := hUu ⟨P, args⟩ hmem
  have h2 : A'.evalAtom ⟨P, args⟩ ≠ .u := by
    rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    · change (A.setAtoms U _).interpPred P args ≠ .u
      rw [ThreeValStruct.setAtoms_interpPred]
      classical
      rw [ite_eq_left hmem]
      intro hc; cases hc
  rw [heq] at h1
  exact h2 h1

theorem IsRefinement.evalMergedBody_eq_t_of_evalAtom_eq_t {D : Type*} {Φ : FOIDDef}
    {A A' : ThreeValStruct D} (h : IsRefinement Φ A A') {atA : DomainAtom D}
    (hu : A.evalAtom atA = .u) (ht : A'.evalAtom atA = .t) :
    atA.pred ∈ Φ.defPreds ∧ evalMergedBody Φ A atA = .t := by
  rcases isRefinement_iff.mp h with ⟨U, _, hUdef, _, hcases⟩
  rcases hcases with ⟨rfl, hbody⟩ | ⟨rfl, _⟩
  · have hmem : atA ∈ U := by
      by_contra hnot
      have heq : (A.setAtoms U .t).evalAtom atA = A.evalAtom atA := by
        change (A.setAtoms U .t).interpPred atA.pred atA.args = A.interpPred atA.pred atA.args
        rw [ThreeValStruct.setAtoms_interpPred]
        simp [hnot]
      rw [ht, hu] at heq
      cases heq
    exact ⟨hUdef hmem, hbody atA hmem⟩
  · exfalso
    have heq : (A.setAtoms U .f).evalAtom atA = .f ∨
        (A.setAtoms U .f).evalAtom atA = A.evalAtom atA := by
      change (A.setAtoms U .f).interpPred atA.pred atA.args = .f ∨
        (A.setAtoms U .f).interpPred atA.pred atA.args = A.interpPred atA.pred atA.args
      rw [ThreeValStruct.setAtoms_interpPred]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [ht, hu] at heq
    rcases heq with hc | hc <;> cases hc

theorem IsRefinement.evalMergedBody_eq_f_of_evalAtom_eq_f {D : Type*} {Φ : FOIDDef}
    {A A' : ThreeValStruct D} (h : IsRefinement Φ A A') {atA : DomainAtom D}
    (hu : A.evalAtom atA = .u) (hf : A'.evalAtom atA = .f) :
    atA.pred ∈ Φ.defPreds ∧ evalMergedBody Φ A' atA = .f := by
  rcases isRefinement_iff.mp h with ⟨U, _, hUdef, _, hcases⟩
  rcases hcases with ⟨rfl, _⟩ | ⟨heq, hbody⟩
  · exfalso
    have hval : (A.setAtoms U .t).evalAtom atA = .t ∨
        (A.setAtoms U .t).evalAtom atA = A.evalAtom atA := by
      change (A.setAtoms U .t).interpPred atA.pred atA.args = .t ∨
        (A.setAtoms U .t).interpPred atA.pred atA.args = A.interpPred atA.pred atA.args
      rw [ThreeValStruct.setAtoms_interpPred]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hf, hu] at hval
    rcases hval with hc | hc <;> cases hc
  · have hmem : atA ∈ U := by
      by_contra hnot
      have hval : A'.evalAtom atA = A.evalAtom atA := by
        change A'.interpPred atA.pred atA.args = A.interpPred atA.pred atA.args
        rw [heq, ThreeValStruct.setAtoms_interpPred]
        simp [hnot]
      rw [hf, hu] at hval
      cases hval
    exact ⟨hUdef hmem, hbody atA hmem⟩

private theorem ordinal_cases (j : Ordinal.{u}) :
    j = 0 ∨ (∃ k : Ordinal.{u}, Order.succ k = j) ∨ Order.IsSuccLimit j := by
  by_cases h0 : j = 0
  · exact Or.inl h0
  · by_cases hsucc : ∃ k : Ordinal.{u}, Order.succ k = j
    · exact Or.inr (Or.inl hsucc)
    · refine Or.inr (Or.inr ⟨?_, fun a hcov ↦ ?_⟩)
      · rw [isMin_iff_eq_bot]; exact h0
      · exact hsucc ⟨a, Order.succ_eq_iff_covBy.mpr hcov⟩

/-- Well-founded inductions are $\le_{\mathrm{p}}$-monotone (`app-well-founded-semantics.tex`
line 116). -/
theorem IsWfInduction.leP_of_le {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ β) :
    (A i).leP (A j) := by
  induction j using WellFoundedLT.induction generalizing i with | ind j ih
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact ThreeValStruct.leP_refl _
  · rcases ordinal_cases j with rfl | ⟨k, rfl⟩ | hlim
    · exact False.elim (not_lt_zero hlt)
    · have hklt : k < Order.succ k := Order.lt_succ k
      have hkβ : k < β := lt_of_lt_of_le hklt hj
      exact ThreeValStruct.leP_trans (ih k hklt (Order.le_of_lt_succ hlt) hkβ.le)
        (h.succ_step k hkβ).leP.1
    · exact (h.limit_step j hj hlim).2.1 i hlt

/-- Once a formula evaluates to a two-valued truth value in a well-founded induction, its value
remains constant at all subsequent stages (`app-well-founded-semantics.tex` line 120). -/
theorem IsWfInduction.eval_preserved_of_le {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {i j : Ordinal.{u}} (hij : i ≤ j) (hj : j ≤ β)
    {φ : FOFormula} (htwo : (φ.eval (A i)).IsTwoValued) :
    φ.eval (A j) = φ.eval (A i) :=
  (ThreeVal.eq_of_leP_of_isTwoValued (FOFormula.eval_mono_leP (h.leP_of_le hij hj) φ) htwo).symm

private theorem IsPLimit.exists_lt_ne_u {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {lam : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D} {Alam : ThreeValStruct D}
    (hlim : IsPLimit Φ O lam A Alam) {atA : DomainAtom D}
    (hdef : atA.pred ∈ Φ.defPreds) (hne : Alam.evalAtom atA ≠ .u) :
    ∃ i < lam, (A i).evalAtom atA ≠ .u := by
  by_contra hall
  push Not at hall
  let B : ThreeValStruct D := Alam.setAtoms {atA} .u
  have hBexp : B.ExpandsContext Φ O := by
    rcases ThreeValStruct.expandsContext_iff.mp (isPLimit_iff.mp hlim).1 with ⟨hv, hf, hp⟩
    refine ThreeValStruct.expandsContext_iff.mpr ⟨hv, hf, fun P hP args ↦ ?_⟩
    change (Alam.setAtoms {atA} .u).interpPred P args = Bool.toThreeVal (O.interpPred P args)
    rw [ThreeValStruct.setAtoms_interpPred]
    split_ifs with hm
    · have heq : (⟨P, args⟩ : DomainAtom D) = atA := Set.mem_singleton_iff.mp hm
      have hPe : P = atA.pred := congrArg DomainAtom.pred heq
      rw [hPe] at hP
      exact False.elim (hP hdef)
    · exact hp P hP args
  have hBle : ∀ i < lam, (A i).leP B := by
    intro i hi
    rcases ThreeValStruct.leP_iff.mp ((isPLimit_iff.mp hlim).2.1 i hi) with ⟨hv, hf, hp⟩
    refine ThreeValStruct.leP_iff.mpr ⟨hv, hf, fun P args ↦ ?_⟩
    change ((A i).interpPred P args).leP ((Alam.setAtoms {atA} .u).interpPred P args)
    rw [ThreeValStruct.setAtoms_interpPred]
    split_ifs with hm
    · have heq : (⟨P, args⟩ : DomainAtom D) = atA := Set.mem_singleton_iff.mp hm
      have hAi : (A i).interpPred P args = .u := by
        change (A i).evalAtom ⟨P, args⟩ = .u
        rw [heq]; exact hall i hi
      rw [hAi]; exact ThreeVal.u_leP _
    · exact hp P args
  have hle_atA : (Alam.evalAtom atA).leP (B.evalAtom atA) :=
    (ThreeValStruct.leP_iff.mp ((isPLimit_iff.mp hlim).2.2 B hBexp hBle)).2.2 atA.pred atA.args
  have hBu : B.evalAtom atA = .u := by
    change (Alam.setAtoms {atA} .u).interpPred atA.pred atA.args = .u
    rw [ThreeValStruct.setAtoms_interpPred]; simp
  rw [hBu] at hle_atA
  exact hne (ThreeVal.eq_of_leP_of_isTwoValued hle_atA hne)

/-- If a defined atom has a two-valued truth value `v ≠ .u` at stage `j ≤ β` of a well-founded
induction, then it transitions from `.u` to `v` at some successor step `i + 1 ≤ j`. -/
theorem IsWfInduction.exists_succ_stage_of_evalAtom_ne_u {D : Type u} {Φ : FOIDDef}
    {O : TwoValStruct D} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {atA : DomainAtom D} (hdef : atA.pred ∈ Φ.defPreds)
    {j : Ordinal.{u}} (hj : j ≤ β) {v : ThreeVal} (hv : (A j).evalAtom atA = v)
    (hne : v ≠ .u) :
    ∃ i < j, (A i).evalAtom atA = .u ∧ (A (Order.succ i)).evalAtom atA = v := by
  induction j using WellFoundedLT.induction with | ind j ih
  rcases ordinal_cases j with rfl | ⟨k, rfl⟩ | hlim
  · rw [h.init_zero, initThreeValStruct_evalAtom_of_mem Φ O hdef] at hv
    exact False.elim (hne hv.symm)
  · have hklt : k < Order.succ k := Order.lt_succ k
    by_cases hku : (A k).evalAtom atA = .u
    · exact ⟨k, hklt, hku, hv⟩
    · have hle : ((A k).evalAtom atA).leP ((A (Order.succ k)).evalAtom atA) :=
        (ThreeValStruct.leP_iff.mp (h.leP_of_le hklt.le hj)).2.2 atA.pred atA.args
      rw [hv] at hle
      have hkv : (A k).evalAtom atA = v := ThreeVal.eq_of_leP_of_isTwoValued hle hku
      rcases ih k hklt (lt_of_lt_of_le hklt hj).le hkv with ⟨i, hik, hiu, hisucc⟩
      exact ⟨i, lt_trans hik hklt, hiu, hisucc⟩
  · have hlimP : IsPLimit Φ O j A (A j) := h.limit_step j hj hlim
    rcases hlimP.exists_lt_ne_u hdef (hv.symm ▸ hne) with ⟨k, hkj, hkne⟩
    have hle : ((A k).evalAtom atA).leP ((A j).evalAtom atA) :=
      (ThreeValStruct.leP_iff.mp (h.leP_of_le hkj.le hj)).2.2 atA.pred atA.args
    rw [hv] at hle
    have hkv : (A k).evalAtom atA = v := ThreeVal.eq_of_leP_of_isTwoValued hle hkne
    rcases ih k hkj (lt_of_lt_of_le hkj hj).le hkv with ⟨i, hik, hiu, hisucc⟩
    exact ⟨i, lt_trans hik hkj, hiu, hisucc⟩

/-- If an unknown defined atom becomes `.t` at successor stage `Order.succ i`, then updating `A i`
on `{atA}` alone to `.t` is already a valid $\Phi$-refinement of `A i`. -/
theorem IsWfInduction.single_atom_refinement {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {i : Ordinal.{u}} (hi : i < β) {atA : DomainAtom D}
    (hu : (A i).evalAtom atA = .u) (ht : (A (Order.succ i)).evalAtom atA = .t) :
    IsRefinement Φ (A i) ((A i).setAtoms {atA} .t) := by
  have hpair := (h.succ_step i hi).evalMergedBody_eq_t_of_evalAtom_eq_t hu ht
  refine isRefinement_iff.mpr ⟨{atA}, Set.singleton_nonempty atA, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hpair.1
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hu
  · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hpair.2

/-- If a defined atom is `.t` at stage `j ≤ β`, then its merged body evaluated to `.t` at some
stage `i < j`. -/
theorem IsWfInduction.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t {D : Type u} {Φ : FOIDDef}
    {O : TwoValStruct D} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {atA : DomainAtom D} (hdef : atA.pred ∈ Φ.defPreds)
    {j : Ordinal.{u}} (hj : j ≤ β) (ht : (A j).evalAtom atA = .t) :
    ∃ i < j, (A i).evalAtom atA = .u ∧ (A (Order.succ i)).evalAtom atA = .t ∧
      evalMergedBody Φ (A i) atA = .t := by
  rcases h.exists_succ_stage_of_evalAtom_ne_u hdef hj ht (by intro hc; cases hc) with
    ⟨i, hij, hiu, hisucc⟩
  have hpair := (h.succ_step i (lt_of_lt_of_le hij hj)).evalMergedBody_eq_t_of_evalAtom_eq_t
    hiu hisucc
  exact ⟨i, hij, hiu, hisucc, hpair.2⟩

/-- If a defined atom is `.f` at stage `j ≤ β`, then its merged body evaluates to `.f` at `A j`. -/
theorem IsWfInduction.evalMergedBody_eq_f_of_evalAtom_eq_f {D : Type u} {Φ : FOIDDef}
    {O : TwoValStruct D} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsWfInduction Φ O β A) {atA : DomainAtom D} (hdef : atA.pred ∈ Φ.defPreds)
    {j : Ordinal.{u}} (hj : j ≤ β) (hf : (A j).evalAtom atA = .f) :
    evalMergedBody Φ (A j) atA = .f := by
  rcases h.exists_succ_stage_of_evalAtom_ne_u hdef hj hf (by intro hc; cases hc) with
    ⟨i, hij, hiu, hisucc⟩
  have hpair := (h.succ_step i (lt_of_lt_of_le hij hj)).evalMergedBody_eq_f_of_evalAtom_eq_f
    hiu hisucc
  have hle := evalMergedBody_mono_leP Φ (h.leP_of_le (Order.succ_le_of_lt hij) hj) atA
  rw [hpair.2] at hle
  exact (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f).symm

/-! ### Appendix A: Existence and Uniqueness of Terminal Well-Founded Inductions -/

/-- At the terminal limit `W = A β` of a terminal well-founded induction, every defined atom agrees
with the evaluation of its merged body. -/
theorem IsTerminalWfInduction.evalMergedBody_eq_evalAtom {D : Type u} {Φ : FOIDDef}
    {O : TwoValStruct D} {β : Ordinal.{u}} {A : Ordinal.{u} → ThreeValStruct D}
    (h : IsTerminalWfInduction Φ O β A) {atA : DomainAtom D} (hdef : atA.pred ∈ Φ.defPreds) :
    evalMergedBody Φ (A β) atA = (A β).evalAtom atA := by
  cases hval : (A β).evalAtom atA
  · exact h.1.evalMergedBody_eq_f_of_evalAtom_eq_f hdef le_rfl hval
  · cases hbody : evalMergedBody Φ (A β) atA
    · exfalso
      have hle_struct : (A β).leP ((A β).setAtoms {atA} .f) := by
        refine ThreeValStruct.leP_iff.mpr ⟨rfl, rfl, fun P args ↦ ?_⟩
        rw [ThreeValStruct.setAtoms_interpPred]
        split_ifs with hm
        · have heq : (⟨P, args⟩ : DomainAtom D) = atA := Set.mem_singleton_iff.mp hm
          have hPu : (A β).interpPred P args = .u := by
            change (A β).evalAtom ⟨P, args⟩ = .u
            rw [heq]; exact hval
          rw [hPu]; exact ThreeVal.u_leP _
        · exact ThreeVal.leP_refl _
      have hle := evalMergedBody_mono_leP Φ hle_struct atA
      rw [hbody] at hle
      have hf_body : evalMergedBody Φ ((A β).setAtoms {atA} .f) atA = .f :=
        (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f).symm
      refine h.2 ⟨(A β).setAtoms {atA} .f, isRefinement_iff.mpr
        ⟨{atA}, Set.singleton_nonempty atA, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩⟩
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hdef
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hval
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hf_body
    · rfl
    · exfalso
      refine h.2 ⟨(A β).setAtoms {atA} .t, isRefinement_iff.mpr
        ⟨{atA}, Set.singleton_nonempty atA, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩⟩
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hdef
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hval
      · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hbody
  · rcases h.1.exists_lt_evalMergedBody_eq_t_of_evalAtom_eq_t hdef le_rfl hval with
      ⟨i, hi, _, _, hti⟩
    have hle := evalMergedBody_mono_leP Φ (h.1.leP_of_le hi.le le_rfl) atA
    rw [hti] at hle
    exact (ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t).symm

/-- Every stage of an arbitrary well-founded induction is $\le_{\mathrm{p}}$-below the limit of
any terminal well-founded induction of the same definition and context. -/
theorem IsWfInduction.leP_terminal {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β₁ β₂ : Ordinal.{u}} {A₁ A₂ : Ordinal.{u} → ThreeValStruct D}
    (h₁ : IsWfInduction Φ O β₁ A₁) (h₂ : IsTerminalWfInduction Φ O β₂ A₂)
    {i : Ordinal.{u}} (hi : i ≤ β₁) :
    (A₁ i).leP (A₂ β₂) := by
  induction i using WellFoundedLT.induction with | ind i ih
  rcases ordinal_cases i with rfl | ⟨k, rfl⟩ | hlim
  · rw [h₁.init_zero, ← h₂.1.init_zero]
    exact h₂.1.leP_of_le (bot_le : (0 : Ordinal.{u}) ≤ β₂) le_rfl
  · have hklt : k < Order.succ k := Order.lt_succ k
    have hkβ₁ : k < β₁ := lt_of_lt_of_le hklt hi
    have hkle : (A₁ k).leP (A₂ β₂) := ih k hklt hkβ₁.le
    rcases isRefinement_iff.mp (h₁.succ_step k hkβ₁) with ⟨U, _, hUdef, _, hcases⟩
    rcases hcases with ⟨heq, hbody⟩ | ⟨heq, hbody⟩
    · refine ThreeValStruct.leP_iff.mpr
        ⟨heq ▸ (ThreeValStruct.leP_iff.mp hkle).1,
         heq ▸ (ThreeValStruct.leP_iff.mp hkle).2.1, fun P args ↦ ?_⟩
      rw [heq, ThreeValStruct.setAtoms_interpPred]
      split_ifs with hm
      · have hm' : (⟨P, args⟩ : DomainAtom D) ∈ U := hm
        have hmerged : evalMergedBody Φ (A₂ β₂) ⟨P, args⟩ = .t := by
          have hle_m := evalMergedBody_mono_leP Φ hkle ⟨P, args⟩
          rw [hbody ⟨P, args⟩ hm'] at hle_m
          exact (ThreeVal.eq_of_leP_of_isTwoValued hle_m ThreeVal.isTwoValued_t).symm
        have heq_at := h₂.evalMergedBody_eq_evalAtom (hUdef hm')
        rw [hmerged] at heq_at
        change ThreeVal.t.leP ((A₂ β₂).evalAtom ⟨P, args⟩)
        rw [← heq_at]; exact ThreeVal.leP_refl .t
      · exact (ThreeValStruct.leP_iff.mp hkle).2.2 P args
    · have hno_t : ∀ atA ∈ U, (A₂ β₂).evalAtom atA ≠ .t := by
        by_contra hcon
        push Not at hcon
        let S : Set Ordinal.{u} := { j | j < β₂ ∧ ∃ atA ∈ U,
          (A₂ j).evalAtom atA = .u ∧ (A₂ (Order.succ j)).evalAtom atA = .t }
        have hSne : S.Nonempty := by
          rcases hcon with ⟨atA, hatU, hatT⟩
          rcases h₂.1.exists_succ_stage_of_evalAtom_ne_u (hUdef hatU) le_rfl hatT
            (by intro hc; cases hc) with ⟨j, hjβ, hju, hjs⟩
          exact ⟨j, hjβ, atA, hatU, hju, hjs⟩
        let j₀ : Ordinal.{u} := WellFounded.min Ordinal.lt_wf S hSne
        have hj₀ : j₀ ∈ S := WellFounded.min_mem Ordinal.lt_wf S hSne
        rcases hj₀ with ⟨hj₀β, atA₀, hatA₀U, hatA₀u, hatA₀s⟩
        have hmin : ∀ j < j₀, j ∉ S := fun j hj hmem ↦
          WellFounded.not_lt_min Ordinal.lt_wf S hmem hj
        let Wf : ThreeValStruct D := (A₂ β₂).setAtoms U .f
        have hA₁Wf : (A₁ (Order.succ k)).leP Wf := by
          refine ThreeValStruct.leP_iff.mpr
            ⟨heq ▸ (ThreeValStruct.leP_iff.mp hkle).1,
             heq ▸ (ThreeValStruct.leP_iff.mp hkle).2.1, fun P args ↦ ?_⟩
          rw [heq, ThreeValStruct.setAtoms_interpPred, ThreeValStruct.setAtoms_interpPred]
          classical
          split_ifs
          · exact ThreeVal.leP_refl .f
          · exact (ThreeValStruct.leP_iff.mp hkle).2.2 P args
        have hA₂Wf : (A₂ j₀).leP Wf := by
          have hj₀le : (A₂ j₀).leP (A₂ β₂) := h₂.1.leP_of_le hj₀β.le le_rfl
          refine ThreeValStruct.leP_iff.mpr
            ⟨(ThreeValStruct.leP_iff.mp hj₀le).1,
             (ThreeValStruct.leP_iff.mp hj₀le).2.1, fun P args ↦ ?_⟩
          change ((A₂ j₀).interpPred P args).leP (((A₂ β₂).setAtoms U .f).interpPred P args)
          rw [ThreeValStruct.setAtoms_interpPred]
          split_ifs with hm
          · have hm' : (⟨P, args⟩ : DomainAtom D) ∈ U := hm
            cases hval : (A₂ j₀).interpPred P args
            · exact ThreeVal.leP_refl .f
            · exact ThreeVal.u_leP .f
            · exfalso
              have hatT : (A₂ j₀).evalAtom ⟨P, args⟩ = .t := hval
              rcases h₂.1.exists_succ_stage_of_evalAtom_ne_u (hUdef hm') hj₀β.le hatT
                (by intro hc; cases hc) with ⟨j', hj'lt, hj'u, hj's⟩
              exact hmin j' hj'lt ⟨lt_trans hj'lt hj₀β, ⟨P, args⟩, hm', hj'u, hj's⟩
          · exact (ThreeValStruct.leP_iff.mp hj₀le).2.2 P args
        have hfWf : evalMergedBody Φ Wf atA₀ = .f := by
          have hle_f := evalMergedBody_mono_leP Φ hA₁Wf atA₀
          rw [hbody atA₀ hatA₀U] at hle_f
          exact (ThreeVal.eq_of_leP_of_isTwoValued hle_f ThreeVal.isTwoValued_f).symm
        have htWf : evalMergedBody Φ Wf atA₀ = .t := by
          have hpair := (h₂.1.succ_step j₀ hj₀β).evalMergedBody_eq_t_of_evalAtom_eq_t
            hatA₀u hatA₀s
          have hle_t := evalMergedBody_mono_leP Φ hA₂Wf atA₀
          rw [hpair.2] at hle_t
          exact (ThreeVal.eq_of_leP_of_isTwoValued hle_t ThreeVal.isTwoValued_t).symm
        rw [hfWf] at htWf; cases htWf
      have hall_f : ∀ atA ∈ U, (A₂ β₂).evalAtom atA = .f := by
        intro atA hatU
        by_contra hnotf
        let Uu : Set (DomainAtom D) := { atB ∈ U | (A₂ β₂).evalAtom atB = .u }
        have hUune : Uu.Nonempty := by
          refine ⟨atA, hatU, ?_⟩
          cases hval : (A₂ β₂).evalAtom atA
          · exact False.elim (hnotf hval)
          · rfl
          · exact False.elim (hno_t atA hatU hval)
        have hWfeq : (A₂ β₂).setAtoms U .f = (A₂ β₂).setAtoms Uu .f := by
          ext P args
          · rfl
          · rfl
          · rw [ThreeValStruct.setAtoms_interpPred, ThreeValStruct.setAtoms_interpPred]
            classical
            by_cases h1 : (⟨P, args⟩ : DomainAtom D) ∈ U
            · by_cases hu : (A₂ β₂).evalAtom ⟨P, args⟩ = .u
              · have h2 : (⟨P, args⟩ : DomainAtom D) ∈ Uu := ⟨h1, hu⟩
                rw [ite_eq_left h1, ite_eq_left h2]
              · have h2 : (⟨P, args⟩ : DomainAtom D) ∉ Uu := fun hm ↦ hu hm.2
                rw [ite_eq_left h1, ite_eq_right h2]
                cases hval : (A₂ β₂).evalAtom ⟨P, args⟩
                · exact hval.symm
                · exact False.elim (hu hval)
                · exact False.elim (hno_t ⟨P, args⟩ h1 hval)
            · have h2 : (⟨P, args⟩ : DomainAtom D) ∉ Uu := fun hm ↦ h1 hm.1
              rw [ite_eq_right h1, ite_eq_right h2]
        have hA₁Uu : (A₁ (Order.succ k)).leP ((A₂ β₂).setAtoms Uu .f) := by
          rw [← hWfeq]
          refine ThreeValStruct.leP_iff.mpr
            ⟨heq ▸ (ThreeValStruct.leP_iff.mp hkle).1,
             heq ▸ (ThreeValStruct.leP_iff.mp hkle).2.1, fun P args ↦ ?_⟩
          rw [heq, ThreeValStruct.setAtoms_interpPred, ThreeValStruct.setAtoms_interpPred]
          classical
          split_ifs
          · exact ThreeVal.leP_refl .f
          · exact (ThreeValStruct.leP_iff.mp hkle).2.2 P args
        refine h₂.2 ⟨(A₂ β₂).setAtoms Uu .f, isRefinement_iff.mpr
          ⟨Uu, hUune, fun x hx ↦ hUdef hx.1, fun x hx ↦ hx.2, Or.inr ⟨rfl, fun x hx ↦ ?_⟩⟩⟩
        have hle_m := evalMergedBody_mono_leP Φ hA₁Uu x
        rw [hbody x hx.1] at hle_m
        exact (ThreeVal.eq_of_leP_of_isTwoValued hle_m ThreeVal.isTwoValued_f).symm
      refine ThreeValStruct.leP_iff.mpr
        ⟨heq ▸ (ThreeValStruct.leP_iff.mp hkle).1,
         heq ▸ (ThreeValStruct.leP_iff.mp hkle).2.1, fun P args ↦ ?_⟩
      rw [heq, ThreeValStruct.setAtoms_interpPred]
      split_ifs with hm
      · change ThreeVal.f.leP ((A₂ β₂).evalAtom ⟨P, args⟩)
        rw [hall_f ⟨P, args⟩ hm]; exact ThreeVal.leP_refl .f
      · exact (ThreeValStruct.leP_iff.mp hkle).2.2 P args
  · exact (h₁.limit_step i hi hlim).2.2 (A₂ β₂) (h₂.1.expands β₂ le_rfl)
      fun k hk ↦ ih k hk (lt_of_lt_of_le hk hi).le

/-- Uniqueness part of Denecker–Vennekens (`app-well-founded-semantics.tex` line 130): any two
terminal well-founded inductions of $\Phi$ in $\mathcal{O}$ have the same limit structure. -/
theorem unique_terminalWfInduction_limit {D : Type u} {Φ : FOIDDef} {O : TwoValStruct D}
    {β₁ β₂ : Ordinal.{u}} {A₁ A₂ : Ordinal.{u} → ThreeValStruct D}
    (h₁ : IsTerminalWfInduction Φ O β₁ A₁) (h₂ : IsTerminalWfInduction Φ O β₂ A₂) :
    A₁ β₁ = A₂ β₂ :=
  ThreeValStruct.leP_antisymm (h₁.1.leP_terminal h₂ le_rfl) (h₂.1.leP_terminal h₁ le_rfl)

/-- The set of all unknown defined atoms whose merged body evaluates to `.t` in `A`. -/
def canonicalTrueAtoms {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D) :
    Set (DomainAtom D) :=
  { atA ∈ domainAtomsOf Φ.defPreds | A.evalAtom atA = .u ∧ evalMergedBody Φ A atA = .t }

/-- The greatest unfounded set of unknown defined atoms in `A`. -/
def canonicalFalseAtoms {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D) :
    Set (DomainAtom D) :=
  { atA | ∃ U : Set (DomainAtom D), atA ∈ U ∧
    U ⊆ domainAtomsOf Φ.defPreds ∧
    (∀ atB ∈ U, A.evalAtom atB = .u) ∧
    (∀ atB ∈ U, evalMergedBody Φ (A.setAtoms U .f) atB = .f) }

/-- Canonical greatest-refinement step advancing `A` by `canonicalTrueAtoms` or
`canonicalFalseAtoms`. -/
noncomputable def canonicalNextStruct {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D) :
    ThreeValStruct D :=
  @ite _ (canonicalTrueAtoms Φ A).Nonempty (Classical.propDecidable _)
    (A.setAtoms (canonicalTrueAtoms Φ A) .t)
    (@ite _ (canonicalFalseAtoms Φ A).Nonempty (Classical.propDecidable _)
      (A.setAtoms (canonicalFalseAtoms Φ A) .f)
      A)

private theorem canonicalFalseAtoms_sound {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    {atA : DomainAtom D} (h : atA ∈ canonicalFalseAtoms Φ A) :
    evalMergedBody Φ (A.setAtoms (canonicalFalseAtoms Φ A) .f) atA = .f := by
  rcases h with ⟨U, hatU, hUdef, hUu, hUf⟩
  have hle : (A.setAtoms U .f).leP (A.setAtoms (canonicalFalseAtoms Φ A) .f) := by
    refine ThreeValStruct.leP_iff.mpr ⟨rfl, rfl, fun P args ↦ ?_⟩
    rw [ThreeValStruct.setAtoms_interpPred, ThreeValStruct.setAtoms_interpPred]
    classical
    by_cases h1 : (⟨P, args⟩ : DomainAtom D) ∈ U
    · have h2 : (⟨P, args⟩ : DomainAtom D) ∈ canonicalFalseAtoms Φ A :=
        ⟨U, h1, hUdef, hUu, hUf⟩
      rw [ite_eq_left h1, ite_eq_left h2]
      exact ThreeVal.leP_refl .f
    · by_cases h2 : (⟨P, args⟩ : DomainAtom D) ∈ canonicalFalseAtoms Φ A
      · rw [ite_eq_right h1, ite_eq_left h2]
        rcases h2 with ⟨V, hVmem, _, hVu, _⟩
        have hu : A.interpPred P args = .u := hVu ⟨P, args⟩ hVmem
        rw [hu]; exact ThreeVal.u_leP .f
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact ThreeVal.leP_refl _
  have hle_m := evalMergedBody_mono_leP Φ hle atA
  rw [hUf atA hatU] at hle_m
  exact (ThreeVal.eq_of_leP_of_isTwoValued hle_m ThreeVal.isTwoValued_f).symm

private theorem canonicalNextStruct_eq_true {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (hT : (canonicalTrueAtoms Φ A).Nonempty) :
    canonicalNextStruct Φ A = A.setAtoms (canonicalTrueAtoms Φ A) .t := by
  classical
  change @ite _ (canonicalTrueAtoms Φ A).Nonempty (Classical.propDecidable _) _ _ = _
  exact ite_eq_left hT

private theorem canonicalNextStruct_eq_false {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (hT : ¬ (canonicalTrueAtoms Φ A).Nonempty)
    (hF : (canonicalFalseAtoms Φ A).Nonempty) :
    canonicalNextStruct Φ A = A.setAtoms (canonicalFalseAtoms Φ A) .f := by
  classical
  change @ite _ (canonicalTrueAtoms Φ A).Nonempty (Classical.propDecidable _) _
    (@ite _ (canonicalFalseAtoms Φ A).Nonempty (Classical.propDecidable _) _ A) = _
  rw [ite_eq_right hT, ite_eq_left hF]

private theorem canonicalNextStruct_eq_self {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (hT : ¬ (canonicalTrueAtoms Φ A).Nonempty)
    (hF : ¬ (canonicalFalseAtoms Φ A).Nonempty) :
    canonicalNextStruct Φ A = A := by
  classical
  change @ite _ (canonicalTrueAtoms Φ A).Nonempty (Classical.propDecidable _) _
    (@ite _ (canonicalFalseAtoms Φ A).Nonempty (Classical.propDecidable _) _ A) = A
  rw [ite_eq_right hT, ite_eq_right hF]

/-- `canonicalNextStruct Φ A` is a valid $\Phi$-refinement of `A` iff `A` admits a refinement. -/
theorem isRefinement_canonicalNextStruct_iff {D : Type*} (Φ : FOIDDef)
    (A : ThreeValStruct D) :
    IsRefinement Φ A (canonicalNextStruct Φ A) ↔
      ∃ A' : ThreeValStruct D, IsRefinement Φ A A' := by
  constructor
  · intro h; exact ⟨canonicalNextStruct Φ A, h⟩
  · rintro ⟨A', hA'⟩
    by_cases hT : (canonicalTrueAtoms Φ A).Nonempty
    · rw [canonicalNextStruct_eq_true Φ A hT]
      exact isRefinement_iff.mpr ⟨canonicalTrueAtoms Φ A, hT,
        fun _ hx ↦ hx.1, fun _ hx ↦ hx.2.1, Or.inl ⟨rfl, fun _ hx ↦ hx.2.2⟩⟩
    · have hF : (canonicalFalseAtoms Φ A).Nonempty := by
        rcases isRefinement_iff.mp hA' with ⟨U, hUne, hUdef, hUu, hcases⟩
        rcases hcases with ⟨_, hbody⟩ | ⟨rfl, hbody⟩
        · exfalso
          rcases hUne with ⟨atA, hatU⟩
          exact hT ⟨atA, hUdef hatU, hUu atA hatU, hbody atA hatU⟩
        · rcases hUne with ⟨atA, hatU⟩
          exact ⟨atA, U, hatU, hUdef, hUu, hbody⟩
      rw [canonicalNextStruct_eq_false Φ A hT hF]
      refine isRefinement_iff.mpr ⟨canonicalFalseAtoms Φ A, hF, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · rintro atA ⟨U, hatU, hUdef, _, _⟩; exact hUdef hatU
      · rintro atA ⟨U, hatU, _, hUu, _⟩; exact hUu atA hatU
      · intro atA hatF; exact canonicalFalseAtoms_sound Φ A hatF

/-- `canonicalNextStruct Φ A = A` holds iff `A` is terminal (admits no refinement). -/
theorem canonicalNextStruct_eq_self_iff {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D) :
    canonicalNextStruct Φ A = A ↔ ¬ ∃ A' : ThreeValStruct D, IsRefinement Φ A A' := by
  constructor
  · intro heq ⟨A', hA'⟩
    have href := (isRefinement_canonicalNextStruct_iff Φ A).mpr ⟨A', hA'⟩
    rw [heq] at href
    exact href.leP.2 rfl
  · intro hno
    have hT : ¬ (canonicalTrueAtoms Φ A).Nonempty := fun hne ↦
      hno ⟨A.setAtoms (canonicalTrueAtoms Φ A) .t, isRefinement_iff.mpr
        ⟨canonicalTrueAtoms Φ A, hne, fun _ hx ↦ hx.1, fun _ hx ↦ hx.2.1,
          Or.inl ⟨rfl, fun _ hx ↦ hx.2.2⟩⟩⟩
    have hF : ¬ (canonicalFalseAtoms Φ A).Nonempty := fun hne ↦
      hno ⟨A.setAtoms (canonicalFalseAtoms Φ A) .f, isRefinement_iff.mpr
        ⟨canonicalFalseAtoms Φ A, hne,
          fun _ ⟨_, hatU, hUdef, _, _⟩ ↦ hUdef hatU,
          fun _ ⟨_, hatU, _, hUu, _⟩ ↦ hUu _ hatU,
          Or.inr ⟨rfl, fun _ hx ↦ canonicalFalseAtoms_sound Φ A hx⟩⟩⟩
    exact canonicalNextStruct_eq_self Φ A hT hF

private theorem canonicalNextStruct_leP_and_expands {D : Type*} (Φ : FOIDDef)
    (O : TwoValStruct D) {A : ThreeValStruct D} (hA : A.ExpandsContext Φ O) :
    A.leP (canonicalNextStruct Φ A) ∧ (canonicalNextStruct Φ A).ExpandsContext Φ O := by
  by_cases hT : (canonicalTrueAtoms Φ A).Nonempty
  · rw [canonicalNextStruct_eq_true Φ A hT]
    have href : IsRefinement Φ A (A.setAtoms (canonicalTrueAtoms Φ A) .t) :=
      isRefinement_iff.mpr ⟨canonicalTrueAtoms Φ A, hT,
        fun _ hx ↦ hx.1, fun _ hx ↦ hx.2.1, Or.inl ⟨rfl, fun _ hx ↦ hx.2.2⟩⟩
    refine ⟨href.leP.1, ?_⟩
    rcases ThreeValStruct.expandsContext_iff.mp hA with ⟨hv, hf, hp⟩
    refine ThreeValStruct.expandsContext_iff.mpr ⟨hv, hf, fun P hP args ↦ ?_⟩
    rw [ThreeValStruct.setAtoms_interpPred]
    split_ifs with hm
    · exact False.elim (hP hm.1)
    · exact hp P hP args
  · by_cases hF : (canonicalFalseAtoms Φ A).Nonempty
    · rw [canonicalNextStruct_eq_false Φ A hT hF]
      have href : IsRefinement Φ A (A.setAtoms (canonicalFalseAtoms Φ A) .f) :=
        isRefinement_iff.mpr ⟨canonicalFalseAtoms Φ A, hF,
          fun _ ⟨_, hatU, hUdef, _, _⟩ ↦ hUdef hatU,
          fun _ ⟨_, hatU, _, hUu, _⟩ ↦ hUu _ hatU,
          Or.inr ⟨rfl, fun _ hx ↦ canonicalFalseAtoms_sound Φ A hx⟩⟩
      refine ⟨href.leP.1, ?_⟩
      rcases ThreeValStruct.expandsContext_iff.mp hA with ⟨hv, hf, hp⟩
      refine ThreeValStruct.expandsContext_iff.mpr ⟨hv, hf, fun P hP args ↦ ?_⟩
      rw [ThreeValStruct.setAtoms_interpPred]
      split_ifs with hm
      · rcases hm with ⟨U, hatU, hUdef, _, _⟩
        exact False.elim (hP (hUdef hatU))
      · exact hp P hP args
    · rw [canonicalNextStruct_eq_self Φ A hT hF]
      exact ⟨ThreeValStruct.leP_refl A, hA⟩

/-- Limit truth value of a $\le_{\mathrm{p}}$-chain of truth values. -/
noncomputable def pLimitVal (S : Set ThreeVal) : ThreeVal :=
  @ite _ (ThreeVal.t ∈ S) (Classical.propDecidable _) .t
    (@ite _ (ThreeVal.f ∈ S) (Classical.propDecidable _) .f .u)

private theorem pLimitVal_eq_t_iff (S : Set ThreeVal) :
    pLimitVal S = .t ↔ ThreeVal.t ∈ S := by
  classical
  change (if ThreeVal.t ∈ S then ThreeVal.t
    else if ThreeVal.f ∈ S then ThreeVal.f else ThreeVal.u) = .t ↔ ThreeVal.t ∈ S
  split_ifs <;> simp_all

private theorem pLimitVal_eq_f_iff (S : Set ThreeVal) :
    pLimitVal S = .f ↔ ThreeVal.t ∉ S ∧ ThreeVal.f ∈ S := by
  classical
  change (if ThreeVal.t ∈ S then ThreeVal.t
    else if ThreeVal.f ∈ S then ThreeVal.f else ThreeVal.u) = .f ↔
    ThreeVal.t ∉ S ∧ ThreeVal.f ∈ S
  split_ifs <;> simp_all

/-- Explicit $\le_{\mathrm{p}}$-limit structure of a chain `(A i)_{i < lam}` expanding `O`. -/
noncomputable def pLimitStruct {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (lam : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D) : ThreeValStruct D where
  voc := O.voc
  interpFunc := O.interpFunc
  interpPred P args :=
    @ite _ (P ∈ Φ.defPreds) (Classical.propDecidable _)
      (pLimitVal { v | ∃ i < lam, (A i).interpPred P args = v })
      (Bool.toThreeVal (O.interpPred P args))

private theorem pLimitStruct_interpPred {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (lam : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D) (P : PredSym)
    (args : Fin P.arity → D) :
    (pLimitStruct Φ O lam A).interpPred P args =
      @ite _ (P ∈ Φ.defPreds) (Classical.propDecidable _)
        (pLimitVal { v | ∃ i < lam, (A i).interpPred P args = v })
        (Bool.toThreeVal (O.interpPred P args)) := rfl

private theorem isPLimit_pLimitStruct {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (lam : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D)
    (hexp : ∀ i < lam, (A i).ExpandsContext Φ O)
    (hmono : ∀ i j, i ≤ j → j < lam → (A i).leP (A j)) :
    IsPLimit Φ O lam A (pLimitStruct Φ O lam A) := by
  refine isPLimit_iff.mpr ⟨?_, ?_, ?_⟩
  · refine ThreeValStruct.expandsContext_iff.mpr ⟨rfl, rfl, fun P hP args ↦ ?_⟩
    rw [pLimitStruct_interpPred]
    simp [hP]
  · intro i hi
    rcases ThreeValStruct.expandsContext_iff.mp (hexp i hi) with ⟨hv, hf, hp⟩
    refine ThreeValStruct.leP_iff.mpr ⟨hv, hf, fun P args ↦ ?_⟩
    rw [pLimitStruct_interpPred]
    split_ifs with hP
    · let S : Set ThreeVal := { v | ∃ k < lam, (A k).interpPred P args = v }
      cases hval : (A i).interpPred P args
      · have hnot : .t ∉ S := by
          rintro ⟨k, hk, hkt⟩
          rcases le_total i k with hik | hki
          · have hle := (ThreeValStruct.leP_iff.mp (hmono i k hik hk)).2.2 P args
            rw [hval, hkt] at hle
            cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_f
          · have hle := (ThreeValStruct.leP_iff.mp (hmono k i hki hi)).2.2 P args
            rw [hval, hkt] at hle
            cases ThreeVal.eq_of_leP_of_isTwoValued hle ThreeVal.isTwoValued_t
        rw [(pLimitVal_eq_f_iff S).mpr ⟨hnot, ⟨i, hi, hval⟩⟩]
        exact ThreeVal.leP_refl .f
      · exact ThreeVal.u_leP _
      · rw [(pLimitVal_eq_t_iff S).mpr ⟨i, hi, hval⟩]
        exact ThreeVal.leP_refl .t
    · rw [hp P hP args]; exact ThreeVal.leP_refl _
  · intro B hBexp hBle
    rcases ThreeValStruct.expandsContext_iff.mp hBexp with ⟨hvB, hfB, hpB⟩
    refine ThreeValStruct.leP_iff.mpr ⟨hvB.symm, hfB.symm, fun P args ↦ ?_⟩
    rw [pLimitStruct_interpPred]
    split_ifs with hP
    · let S : Set ThreeVal := { v | ∃ k < lam, (A k).interpPred P args = v }
      cases hval : pLimitVal S
      · rcases (pLimitVal_eq_f_iff S).mp hval with ⟨_, ⟨i, hi, hif⟩⟩
        have hle := (ThreeValStruct.leP_iff.mp (hBle i hi)).2.2 P args
        rw [hif] at hle; exact hle
      · exact ThreeVal.u_leP _
      · rcases (pLimitVal_eq_t_iff S).mp hval with ⟨i, hi, hit⟩
        have hle := (ThreeValStruct.leP_iff.mp (hBle i hi)).2.2 P args
        rw [hit] at hle; exact hle
    · rw [hpB P hP args]; exact ThreeVal.leP_refl _

/-- Canonical transfinite sequence of three-valued structures starting at
`initThreeValStruct Φ O`, advancing by `canonicalNextStruct` at successor stages and taking the
$\le_{\mathrm{p}}$-limit `pLimitStruct` at limit stages. -/
noncomputable def canonicalWfSeq {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (i : Ordinal.{u}) : ThreeValStruct D :=
  SuccOrder.limitRecOn (α := Ordinal.{u}) (motive := fun _ ↦ ThreeValStruct D) i
    (fun _ _ ↦ initThreeValStruct Φ O)
    (fun _ _ prev ↦ canonicalNextStruct Φ prev)
    (fun lam _ prev ↦ pLimitStruct Φ O lam fun j ↦
      if hj : j < lam then prev j hj else initThreeValStruct Φ O)

private theorem canonicalWfSeq_zero {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) :
    canonicalWfSeq Φ O 0 = initThreeValStruct Φ O :=
  SuccOrder.limitRecOn_isMin (α := Ordinal.{u}) _ _ _ (isMin_bot : IsMin (0 : Ordinal.{u}))

private theorem canonicalWfSeq_succ {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (i : Ordinal.{u}) :
    canonicalWfSeq Φ O (Order.succ i) = canonicalNextStruct Φ (canonicalWfSeq Φ O i) :=
  SuccOrder.limitRecOn_succ (α := Ordinal.{u}) _ _ _ i

private theorem canonicalWfSeq_limit {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    {lam : Ordinal.{u}} (hlim : Order.IsSuccLimit lam) :
    canonicalWfSeq Φ O lam = pLimitStruct Φ O lam (canonicalWfSeq Φ O) := by
  have h1 : canonicalWfSeq Φ O lam = pLimitStruct Φ O lam (fun j ↦
      if hj : j < lam then canonicalWfSeq Φ O j else initThreeValStruct Φ O) := by
    change SuccOrder.limitRecOn (α := Ordinal.{u}) (motive := fun _ ↦ ThreeValStruct D) lam
      (fun _ _ ↦ initThreeValStruct Φ O)
      (fun _ _ prev ↦ canonicalNextStruct Φ prev)
      (fun l _ prev ↦ pLimitStruct Φ O l fun j ↦
        if hj : j < l then prev j hj else initThreeValStruct Φ O) = _
    rw [SuccOrder.limitRecOn_of_isSuccLimit (α := Ordinal.{u})
      (motive := fun _ ↦ ThreeValStruct D) _ _ _ hlim]
    rfl
  rw [h1]
  ext P args
  · rfl
  · rfl
  · rw [pLimitStruct_interpPred, pLimitStruct_interpPred]
    split_ifs with hP
    · congr 1
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨i, hi, hiv⟩
      · exact ⟨i, hi, by simpa [hi] using hiv⟩
      · exact ⟨i, hi, by simpa [hi] using hiv⟩
    · rfl

private theorem canonicalWfSeq_expands_and_leP {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) :
    ∀ j : Ordinal.{u}, (canonicalWfSeq Φ O j).ExpandsContext Φ O ∧
      ∀ i ≤ j, (canonicalWfSeq Φ O i).leP (canonicalWfSeq Φ O j) := by
  intro j
  induction j using WellFoundedLT.induction with | ind j ih
  rcases ordinal_cases j with rfl | ⟨k, rfl⟩ | hlim
  · refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [canonicalWfSeq_zero]
      refine ThreeValStruct.expandsContext_iff.mpr ⟨rfl, rfl, fun P hP args ↦ ?_⟩
      change (if P ∈ Φ.defPreds then .u else Bool.toThreeVal (O.interpPred P args)) =
        Bool.toThreeVal (O.interpPred P args)
      simp [hP]
    · rw [le_zero_iff.mp hi]; exact ThreeValStruct.leP_refl _
  · have hklt : k < Order.succ k := Order.lt_succ k
    rcases ih k hklt with ⟨hkexp, hkle⟩
    have hstep := canonicalNextStruct_leP_and_expands Φ O hkexp
    rw [← canonicalWfSeq_succ] at hstep
    refine ⟨hstep.2, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hilt
    · exact ThreeValStruct.leP_refl _
    · exact ThreeValStruct.leP_trans (hkle i (Order.le_of_lt_succ hilt)) hstep.1
  · have hexp_lt : ∀ i < j, (canonicalWfSeq Φ O i).ExpandsContext Φ O :=
      fun i hi ↦ (ih i hi).1
    have hmono_lt : ∀ a b, a ≤ b → b < j → (canonicalWfSeq Φ O a).leP (canonicalWfSeq Φ O b) :=
      fun a b hab hb ↦ (ih b hb).2 a hab
    have hlimP := isPLimit_pLimitStruct Φ O j (canonicalWfSeq Φ O) hexp_lt hmono_lt
    rw [← canonicalWfSeq_limit Φ O hlim] at hlimP
    refine ⟨(isPLimit_iff.mp hlimP).1, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hilt
    · exact ThreeValStruct.leP_refl _
    · exact (isPLimit_iff.mp hlimP).2.1 i hilt

/-- Existence part of Denecker–Vennekens (`app-well-founded-semantics.tex` line 129): every
$\mathrm{FO(ID)}$-definition $\Phi$ admits a terminal well-founded induction in any context
$\mathcal{O}$ over any domain $D : \mathrm{Type}\ u$. -/
theorem exists_terminalWfInduction {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) :
    ∃ (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D),
      IsTerminalWfInduction Φ O β A := by
  have hnotinj := Cardinal.not_injective_limitation_set (canonicalWfSeq Φ O)
  have hex_eq : ∃ i : Ordinal.{u}, ¬ ∃ A' : ThreeValStruct D,
      IsRefinement Φ (canonicalWfSeq Φ O i) A' := by
    by_contra hnone
    push Not at hnone
    apply hnotinj
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have hsucc : Order.succ i ≤ j := Order.succ_le_of_lt hlt
      have h1 : (canonicalWfSeq Φ O i).leP (canonicalWfSeq Φ O (Order.succ i)) :=
        (canonicalWfSeq_expands_and_leP Φ O (Order.succ i)).2 i (Order.le_succ i)
      have h2 : (canonicalWfSeq Φ O (Order.succ i)).leP (canonicalWfSeq Φ O j) :=
        (canonicalWfSeq_expands_and_leP Φ O j).2 (Order.succ i) hsucc
      rw [← hij] at h2
      have heq_succ : canonicalWfSeq Φ O (Order.succ i) = canonicalWfSeq Φ O i :=
        ThreeValStruct.leP_antisymm h2 h1
      rw [canonicalWfSeq_succ] at heq_succ
      exact (canonicalNextStruct_eq_self_iff Φ _).mp heq_succ (hnone i)
    · rfl
    · exfalso
      have hsucc : Order.succ j ≤ i := Order.succ_le_of_lt hgt
      have h1 : (canonicalWfSeq Φ O j).leP (canonicalWfSeq Φ O (Order.succ j)) :=
        (canonicalWfSeq_expands_and_leP Φ O (Order.succ j)).2 j (Order.le_succ j)
      have h2 : (canonicalWfSeq Φ O (Order.succ j)).leP (canonicalWfSeq Φ O i) :=
        (canonicalWfSeq_expands_and_leP Φ O i).2 (Order.succ j) hsucc
      rw [hij] at h2
      have heq_succ : canonicalWfSeq Φ O (Order.succ j) = canonicalWfSeq Φ O j :=
        ThreeValStruct.leP_antisymm h2 h1
      rw [canonicalWfSeq_succ] at heq_succ
      exact (canonicalNextStruct_eq_self_iff Φ _).mp heq_succ (hnone j)
  let S : Set Ordinal.{u} :=
    { i : Ordinal.{u} | ¬ ∃ A' : ThreeValStruct D, IsRefinement Φ (canonicalWfSeq Φ O i) A' }
  let β : Ordinal.{u} := WellFounded.min Ordinal.lt_wf S hex_eq
  have hβ_term : ¬ ∃ A' : ThreeValStruct D, IsRefinement Φ (canonicalWfSeq Φ O β) A' :=
    WellFounded.min_mem Ordinal.lt_wf S hex_eq
  have hmin : ∀ i < β, ∃ A' : ThreeValStruct D, IsRefinement Φ (canonicalWfSeq Φ O i) A' := by
    intro i hi; by_contra hnot
    exact WellFounded.not_lt_min Ordinal.lt_wf S hnot hi
  refine ⟨β, canonicalWfSeq Φ O, ⟨?_, canonicalWfSeq_zero Φ O, ?_, ?_⟩, hβ_term⟩
  · intro i _; exact (canonicalWfSeq_expands_and_leP Φ O i).1
  · intro i hi
    rw [canonicalWfSeq_succ]
    exact (isRefinement_canonicalNextStruct_iff Φ _).mpr (hmin i hi)
  · intro lam _ hlim
    rw [canonicalWfSeq_limit Φ O hlim]
    exact isPLimit_pLimitStruct Φ O lam (canonicalWfSeq Φ O)
      (fun i _ ↦ (canonicalWfSeq_expands_and_leP Φ O i).1)
      (fun a b hab _ ↦ (canonicalWfSeq_expands_and_leP Φ O b).2 a hab)

/-- Every definition $\Phi$ in any context $\mathcal{O}$ over any domain $D : \mathrm{Type}\ u$ has
a unique well-founded model (`app-well-founded-semantics.tex` lines 127–131). -/
theorem existsUnique_wfModel {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) :
    ∃! W : ThreeValStruct D, IsWfModel Φ O W := by
  rcases exists_terminalWfInduction Φ O with ⟨β, A, hterm⟩
  refine ⟨A β, ⟨β, A, hterm, rfl⟩, ?_⟩
  rintro W' ⟨β', A', hterm', rfl⟩
  exact unique_terminalWfInduction_limit hterm' hterm

/-- Every stratified $\mathrm{FO(ID)}$-definition is total in every context: its unique
well-founded model is globally two-valued. -/
theorem FOIDDef.isTotalInContext_of_isStratified {D : Type u} {Φ : FOIDDef}
    (hΦ : Φ.IsStratified) (O : TwoValStruct D) : Φ.IsTotalInContext O := by
  rcases (FOIDDef.isStratified_iff Φ).mp hΦ with ⟨ℓ, hℓ⟩
  rcases exists_terminalWfInduction Φ O with ⟨β, A, hterm⟩
  let W : ThreeValStruct D := A β
  have hexp : W.ExpandsContext Φ O := hterm.1.expands β le_rfl
  have hparam : ∀ P ∉ Φ.defPreds, ∀ args : Fin P.arity → D, (W.interpPred P args).IsTwoValued :=
    fun P hP args ↦ by
      rw [(ThreeValStruct.expandsContext_iff.mp hexp).2.2 P hP args]
      exact Bool.isTwoValued_toThreeVal _
  have hstrata : ∀ (n : ℕ) (P : PredSym), P ∈ Φ.defPreds → ℓ P = n →
      ∀ args : Fin P.arity → D, (W.interpPred P args).IsTwoValued := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih
    intro P hPdef hPn args
    by_contra hnot
    have hu₀ : W.evalAtom ⟨P, args⟩ = .u := Classical.not_not.mp hnot
    let U : Set (DomainAtom D) :=
      { atA : DomainAtom D | atA.pred ∈ Φ.defPreds ∧ ℓ atA.pred = n ∧ W.evalAtom atA = .u }
    have hUne : U.Nonempty := ⟨⟨P, args⟩, hPdef, hPn, hu₀⟩
    let W' : ThreeValStruct D := W.setAtoms U .f
    have hupd_func : ∀ (xs : List ObjSym) (as : List D),
        (W'.updateObjs xs as).interpFunc = (W.updateObjs xs as).interpFunc := by
      intro xs as
      induction xs generalizing as with
      | nil => rfl
      | cons x xs ihx =>
        cases as with
        | nil => rfl
        | cons a as =>
          change (fun f fs ↦ if f = FuncSym.ofObj x then a
              else (W'.updateObjs xs as).interpFunc f fs) =
            (fun f fs ↦ if f = FuncSym.ofObj x then a
              else (W.updateObjs xs as).interpFunc f fs)
          rw [ihx as]
    have hbody_f : ∀ atA ∈ U, evalMergedBody Φ W' atA = .f := by
      intro atA ⟨hatDef, hatStr, hatU⟩
      rw [evalMergedBody_def, ThreeVal.supT_eq_f_iff]
      have hrule_f : ∀ r ∈ Φ, ∀ hrP : r.headPred = atA.pred, ∀ as : List D,
          as.length = r.vars.length →
          (∀ i : Fin atA.pred.arity,
            (r.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
              (W'.updateObjs r.vars as).interpFunc = atA.args i) →
          r.body.eval (W'.updateObjs r.vars as) = .f := by
        intro r hr hrP as hlen hargs
        have hlt_str : ∀ Q ∈ Φ.defPreds, Q ∈ r.body.allPreds → ℓ Q ≤ n := fun Q hQ hall ↦ by
          rw [← hatStr, ← hrP]; exact (hℓ r hr Q hQ).1 hall
        have hneg_str : ∀ Q ∈ Φ.defPreds, Q ∈ r.body.negPreds → ℓ Q < n := fun Q hQ hneg ↦ by
          rw [← hatStr, ← hrP]; exact (hℓ r hr Q hQ).2 hneg
        have htwo_body : (r.body.eval (W'.updateObjs r.vars as)).IsTwoValued := by
          refine FOFormula.isTwoValued_eval_of_allPreds _ r.body fun Q hQ ys ↦ ?_
          rw [ThreeValStruct.updateObjs_interpPred]
          by_cases hQdef : Q ∈ Φ.defPreds
          · rcases lt_or_eq_of_le (hlt_str Q hQdef hQ) with hlt | heq
            · have hnotU : (⟨Q, ys⟩ : DomainAtom D) ∉ U := fun hm ↦
                Nat.ne_of_lt hlt hm.2.1
              change (W'.interpPred Q ys).IsTwoValued
              rw [ThreeValStruct.setAtoms_interpPred, ite_eq_right hnotU]
              exact ih (ℓ Q) hlt Q hQdef rfl ys
            · rw [ThreeValStruct.setAtoms_interpPred]
              split_ifs with hm
              · exact ThreeVal.isTwoValued_f
              · intro hWu
                exact hm ⟨hQdef, heq, hWu⟩
          · have hnotU : (⟨Q, ys⟩ : DomainAtom D) ∉ U := fun hm ↦ hQdef hm.1
            change (W'.interpPred Q ys).IsTwoValued
            rw [ThreeValStruct.setAtoms_interpPred, ite_eq_right hnotU]
            exact hparam Q hQdef ys
        have hle_body : (r.body.eval (W'.updateObjs r.vars as)).leT
            (r.body.eval (W.updateObjs r.vars as)) := by
          refine FOFormula.eval_mono_leT_of_polarity r.body (hupd_func r.vars as) ?_ ?_
          · intro Q _ ys
            rw [ThreeValStruct.updateObjs_interpPred, ThreeValStruct.updateObjs_interpPred]
            rw [ThreeValStruct.setAtoms_interpPred]
            split_ifs
            · exact ThreeVal.f_leT _
            · exact le_rfl
          · intro Q hQneg ys
            rw [ThreeValStruct.updateObjs_interpPred, ThreeValStruct.updateObjs_interpPred]
            have hnotU : (⟨Q, ys⟩ : DomainAtom D) ∉ U := fun hm ↦
              Nat.ne_of_lt (hneg_str Q hm.1 hQneg) hm.2.1
            change (W.interpPred Q ys).leT (W'.interpPred Q ys)
            rw [ThreeValStruct.setAtoms_interpPred, ite_eq_right hnotU]
            exact le_rfl
        cases hval : r.body.eval (W'.updateObjs r.vars as)
        · rfl
        · exact False.elim (htwo_body hval)
        · exfalso
          rw [hval] at hle_body
          have htW : r.body.eval (W.updateObjs r.vars as) = .t :=
            ThreeVal.leT_antisymm (ThreeVal.leT_t _) hle_body
          have hmergedW : evalMergedBody Φ W atA = .t := by
            rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
            refine ⟨r, hr, hrP, as, hlen, fun i ↦ ?_, htW.symm⟩
            rw [← hupd_func r.vars as]
            exact hargs i
          have hfix := hterm.evalMergedBody_eq_evalAtom hatDef
          change evalMergedBody Φ W atA = W.evalAtom atA at hfix
          rw [hmergedW, hatU] at hfix
          cases hfix
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hr, hrP, as, hlen, hargs, hval⟩
        rw [hrule_f r hr hrP as hlen hargs] at hval; cases hval
      · rintro ⟨r, hr, hrP, as, hlen, hargs, hval⟩
        rw [hrule_f r hr hrP as hlen hargs] at hval; cases hval
    exact hterm.2 ⟨W', isRefinement_iff.mpr
      ⟨U, hUne, fun _ hx ↦ hx.1, fun _ hx ↦ hx.2.2, Or.inr ⟨rfl, hbody_f⟩⟩⟩
  refine ⟨W, ⟨β, A, hterm, rfl⟩, fun P args ↦ ?_⟩
  by_cases hP : P ∈ Φ.defPreds
  · exact hstrata (ℓ P) P hP rfl args
  · exact hparam P hP args

/-- Every stratified $\mathrm{FO(ID)}$-definition is total (`foid.tex` line 107,
`app-well-founded-semantics.tex` line 139). -/
theorem FOIDDef.isTotal_of_isStratified {Φ : FOIDDef} (hΦ : Φ.IsStratified) : Φ.IsTotal :=
  fun _ O ↦ Φ.isTotalInContext_of_isStratified hΦ O

/-- Every positive $\mathrm{FO(ID)}$-definition is total. -/
theorem FOIDDef.isTotal_of_isPositive {Φ : FOIDDef} (hΦ : Φ.IsPositive) : Φ.IsTotal :=
  Φ.isTotal_of_isStratified (Φ.isStratified_of_isPositive hΦ)

/-! ### Appendix A: The Even-Number Definition in Standard and Stationary Contexts -/

/-- The standard natural-number context for `evenDef` with `zeroSym ↦ 0`, `succSym ↦ (· + 1)`, and
`natPred ↦ true` (`app-well-founded-semantics.tex` line 147). -/
@[expose] def natEvenContext : TwoValStruct ℕ where
  voc := {.pred evenPred, .pred natPred, .func zeroSym, .func succSym}
  interpFunc f args :=
    if f = zeroSym then 0
    else if h : f = succSym then args (Fin.cast (congrArg FuncSym.arity h).symm ⟨0, by decide⟩) + 1
    else 0
  interpPred P _ := decide (P = natPred)

private theorem evalMergedBody_evenDef_zero {D : Type*} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hA : A.ExpandsContext evenDef O) :
    evalMergedBody evenDef A ⟨evenPred, fun _ ↦ O.interpFunc zeroSym Fin.elim0⟩ = .t := by
  rw [evalMergedBody_def, ThreeVal.supT_eq_t_iff]
  have hf : A.interpFunc = O.interpFunc := (ThreeValStruct.expandsContext_iff.mp hA).2.1
  refine ⟨evenZeroRule, mem_evenDef_iff.mpr (Or.inl rfl), rfl, [], rfl, fun _ ↦ ?_, rfl⟩
  change FOTerm.eval (A.updateObjs [] []).interpFunc (.app zeroSym Fin.elim0) =
    O.interpFunc zeroSym Fin.elim0
  rw [ThreeValStruct.updateObjs_nil_left, hf]
  exact congrArg (O.interpFunc zeroSym) (Subsingleton.elim _ Fin.elim0)

private theorem natPred_not_mem_evenDef : natPred ∉ evenDef.defPreds := by
  intro hm
  rcases FOIDDef.mem_defPreds.mp hm with ⟨r, hr, hhead⟩
  rcases mem_evenDef_iff.mp hr with rfl | rfl <;> cases hhead

private theorem evalMergedBody_evenDef_eq {D : Type*} {O : TwoValStruct D}
    {A : ThreeValStruct D} (hA : A.ExpandsContext evenDef O)
    (hNat : ∀ a : D, O.interpPred natPred (fun _ ↦ a) = true) (d : D)
    (hzero : O.interpFunc zeroSym Fin.elim0 ≠ d) :
    evalMergedBody evenDef A ⟨evenPred, fun _ ↦ d⟩ =
      ThreeVal.supT { v | ∃ a : D, O.interpFunc succSym (fun _ ↦ a) = d ∧
        v = (A.interpPred evenPred fun _ ↦ a).neg } := by
  rw [evalMergedBody_def]
  have hf : A.interpFunc = O.interpFunc := (ThreeValStruct.expandsContext_iff.mp hA).2.1
  have hpNat : ∀ a : D, A.interpPred natPred (fun _ ↦ a) = .t := fun a ↦ by
    rw [(ThreeValStruct.expandsContext_iff.mp hA).2.2 natPred natPred_not_mem_evenDef
      (fun _ ↦ a), hNat a]
    rfl
  have hsucc_ne : succSym.arity ≠ 0 := by decide
  have hvar2 : ∀ (α : Type) (a : D),
      (fun _ : α ↦ (FOTerm.var 2).eval (A.updateObj 2 a).interpFunc) = fun _ ↦ a := by
    intro α a; funext _; simp [FOTerm.eval_var, ThreeValStruct.updateObj]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, hrP, as, hlen, hargs, rfl⟩
    rcases mem_evenDef_iff.mp hr with rfl | rfl
    · exfalso
      have h0 := hargs ⟨0, by decide⟩
      change FOTerm.eval (A.updateObjs [] as).interpFunc (.app zeroSym Fin.elim0) = d at h0
      rw [ThreeValStruct.updateObjs_nil_left, hf] at h0
      have hz : FOTerm.eval O.interpFunc (.app zeroSym Fin.elim0) =
          O.interpFunc zeroSym Fin.elim0 :=
        congrArg (O.interpFunc zeroSym) (Subsingleton.elim _ Fin.elim0)
      rw [hz] at h0
      exact hzero h0
    · rcases as with _ | ⟨a, _ | _⟩
      · cases hlen
      · refine ⟨a, ?_, ?_⟩
        · have h0 := hargs ⟨0, by decide⟩
          change FOTerm.eval (A.updateObjs [2] [a]).interpFunc
            (.app succSym fun _ ↦ .var 2) = d at h0
          rw [ThreeValStruct.updateObjs, ThreeValStruct.updateObjs_nil_left,
            FOTerm.eval_app_of_arity_ne_zero _ hsucc_ne,
            A.updateObj_interpFunc_of_arity_ne_zero 2 a hsucc_ne, hf,
            hvar2 (Fin succSym.arity) a] at h0
          exact h0
        · change FOFormula.eval (A.updateObjs [2] [a])
              (.conj (.atom natPred fun _ ↦ .var 2) (.neg (.atom evenPred fun _ ↦ .var 2))) =
            (A.interpPred evenPred fun _ ↦ a).neg
          rw [ThreeValStruct.updateObjs, ThreeValStruct.updateObjs_nil_left]
          simp [FOFormula.eval, hpNat a]
      · cases hlen
  · rintro ⟨a, ha, rfl⟩
    refine ⟨evenSuccRule, mem_evenDef_iff.mpr (Or.inr rfl), rfl, [a], rfl, fun _ ↦ ?_, ?_⟩
    · change FOTerm.eval (A.updateObjs [2] [a]).interpFunc (.app succSym fun _ ↦ .var 2) = d
      rw [ThreeValStruct.updateObjs, ThreeValStruct.updateObjs_nil_left,
        FOTerm.eval_app_of_arity_ne_zero _ hsucc_ne,
        A.updateObj_interpFunc_of_arity_ne_zero 2 a hsucc_ne, hf,
        hvar2 (Fin succSym.arity) a]
      exact ha
    · change (A.interpPred evenPred fun _ ↦ a).neg =
        FOFormula.eval (A.updateObjs [2] [a])
          (.conj (.atom natPred fun _ ↦ .var 2) (.neg (.atom evenPred fun _ ↦ .var 2)))
      rw [ThreeValStruct.updateObjs, ThreeValStruct.updateObjs_nil_left]
      simp [FOFormula.eval, hpNat a]

/-- In the unique well-founded model `W` of `evenDef` in `natEvenContext`, `evenPred` on `n` holds
as `.t` if `Even n` and `.f` otherwise (`app-well-founded-semantics.tex` line 156). -/
theorem wfModel_evenDef_nat {W : ThreeValStruct ℕ}
    (hW : IsWfModel evenDef natEvenContext W) (n : ℕ) :
    W.interpPred evenPred (fun _ ↦ n) = if Even n then .t else .f := by
  rcases hW with ⟨β, A, hterm, rfl⟩
  have hexp : (A β).ExpandsContext evenDef natEvenContext := hterm.1.expands β le_rfl
  have hNat : ∀ a : ℕ, natEvenContext.interpPred natPred (fun _ ↦ a) = true :=
    fun _ ↦ by simp [natEvenContext]
  induction n with
  | zero =>
    have heq := hterm.evalMergedBody_eq_evalAtom
      (atA := ⟨evenPred, fun _ ↦ 0⟩) evenPred_mem_evenDef
    have hz : natEvenContext.interpFunc zeroSym Fin.elim0 = 0 := by simp [natEvenContext]
    have ht : evalMergedBody evenDef (A β) ⟨evenPred, fun _ ↦ 0⟩ = .t := by
      simpa [hz] using evalMergedBody_evenDef_zero (O := natEvenContext) hexp
    rw [ht] at heq
    change (A β).interpPred evenPred (fun _ ↦ 0) = if Even 0 then .t else .f
    simpa [Even.zero] using heq.symm
  | succ m ih =>
    have heq : evalMergedBody evenDef (A β) ⟨evenPred, fun _ ↦ m + 1⟩ =
        (A β).interpPred evenPred (fun _ ↦ m + 1) :=
      hterm.evalMergedBody_eq_evalAtom (atA := ⟨evenPred, fun _ ↦ m + 1⟩) evenPred_mem_evenDef
    have hne : natEvenContext.interpFunc zeroSym Fin.elim0 ≠ m + 1 := by simp [natEvenContext]
    have hbody := evalMergedBody_evenDef_eq hexp hNat (m + 1) hne
    have hset : { v | ∃ a : ℕ, natEvenContext.interpFunc succSym (fun _ ↦ a) = m + 1 ∧
        v = ((A β).interpPred evenPred fun _ ↦ a).neg } =
        { ((A β).interpPred evenPred fun _ ↦ m).neg } := by
      ext v
      have hsnz : succSym ≠ zeroSym := fun h ↦ by cases congrArg FuncSym.name h
      simp [natEvenContext, hsnz]
    rw [hset] at hbody
    have hsup : ThreeVal.supT { ((A β).interpPred evenPred fun _ ↦ m).neg } =
        ((A β).interpPred evenPred fun _ ↦ m).neg := by
      cases ((A β).interpPred evenPred fun _ ↦ m).neg <;> simp [ThreeVal.supT]
    rw [hsup] at hbody
    rw [hbody] at heq
    rw [← heq, ih]
    simp only [Nat.even_add_one]
    split_ifs <;> simp

/-- `evenDef` is total in the standard natural-number context `natEvenContext`. -/
theorem evenDef_isTotalInContext_nat : evenDef.IsTotalInContext natEvenContext := by
  rcases (existsUnique_wfModel evenDef natEvenContext).exists with ⟨W, hW⟩
  refine ⟨W, hW, fun P args ↦ ?_⟩
  by_cases hP : P = evenPred
  · subst hP
    let idx0 : Fin evenPred.arity := ⟨0, by decide⟩
    have harg : args = fun _ ↦ args idx0 := by
      funext ⟨i, hi⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      rfl
    rw [harg, wfModel_evenDef_nat hW (args idx0)]
    split_ifs
    · exact ThreeVal.isTwoValued_t
    · exact ThreeVal.isTwoValued_f
  · rcases hW with ⟨β, A, hterm, rfl⟩
    have hnotdef : P ∉ evenDef.defPreds := by
      intro hm
      rcases FOIDDef.mem_defPreds.mp hm with ⟨r, hr, rfl⟩
      rcases mem_evenDef_iff.mp hr with rfl | rfl <;> exact hP rfl
    rw [(ThreeValStruct.expandsContext_iff.mp (hterm.1.expands β le_rfl)).2.2 P hnotdef args]
    exact Bool.isTwoValued_toThreeVal _

/-- The two-element stationary context with domain `Bool` (`false` = $0$, `true` = $1$), where
$\mathsf{zero} \mapsto \mathtt{false}$, $\mathsf{succ}(\mathtt{false}) = \mathtt{true}$, and
$\mathsf{succ}(\mathtt{true}) = \mathtt{true}$ (`app-well-founded-semantics.tex` line 162). -/
@[expose] def stationaryEvenContext : TwoValStruct Bool where
  voc := {.pred evenPred, .pred natPred, .func zeroSym, .func succSym}
  interpFunc f _ :=
    if f = zeroSym then false
    else if f = succSym then true
    else false
  interpPred P _ := decide (P = natPred)

/-- In the unique well-founded model `W` of `evenDef` in `stationaryEvenContext`, `evenPred`
evaluates to `.t` on `false` ($0$) and remains `.u` on `true` ($1$)
(`app-well-founded-semantics.tex` lines 163–170). -/
theorem wfModel_evenDef_stationary {W : ThreeValStruct Bool}
    (hW : IsWfModel evenDef stationaryEvenContext W) :
    W.interpPred evenPred (fun _ ↦ false) = .t ∧
      W.interpPred evenPred (fun _ ↦ true) = .u := by
  rcases hW with ⟨β, A, hterm, rfl⟩
  have hexp : (A β).ExpandsContext evenDef stationaryEvenContext := hterm.1.expands β le_rfl
  have hNat : ∀ a : Bool, stationaryEvenContext.interpPred natPred (fun _ ↦ a) = true :=
    fun _ ↦ by simp [stationaryEvenContext]
  have hfalse : (A β).interpPred evenPred (fun _ ↦ false) = .t := by
    have heq := hterm.evalMergedBody_eq_evalAtom
      (atA := ⟨evenPred, fun _ ↦ false⟩) evenPred_mem_evenDef
    have hz : stationaryEvenContext.interpFunc zeroSym Fin.elim0 = false := by
      simp [stationaryEvenContext]
    have ht : evalMergedBody evenDef (A β) ⟨evenPred, fun _ ↦ false⟩ = .t := by
      simpa [hz] using evalMergedBody_evenDef_zero (O := stationaryEvenContext) hexp
    rw [ht] at heq
    exact heq.symm
  refine ⟨hfalse, ?_⟩
  have heq : evalMergedBody evenDef (A β) ⟨evenPred, fun _ ↦ true⟩ =
      (A β).interpPred evenPred (fun _ ↦ true) :=
    hterm.evalMergedBody_eq_evalAtom (atA := ⟨evenPred, fun _ ↦ true⟩) evenPred_mem_evenDef
  have hne : stationaryEvenContext.interpFunc zeroSym Fin.elim0 ≠ true := by
    simp [stationaryEvenContext]
  have hbody := evalMergedBody_evenDef_eq hexp hNat true hne
  have hset : { v | ∃ a : Bool, stationaryEvenContext.interpFunc succSym (fun _ ↦ a) = true ∧
      v = ((A β).interpPred evenPred fun _ ↦ a).neg } =
      { ThreeVal.f, ((A β).interpPred evenPred fun _ ↦ true).neg } := by
    ext v
    have hsnz : succSym ≠ zeroSym := fun h ↦ by cases congrArg FuncSym.name h
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      stationaryEvenContext, hsnz, ↓reduceIte, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      cases a
      · left; rw [hfalse]; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨false, by rw [hfalse]; rfl⟩
      · exact ⟨true, rfl⟩
  rw [hset] at hbody
  have hsup : ThreeVal.supT { ThreeVal.f, ((A β).interpPred evenPred fun _ ↦ true).neg } =
      ((A β).interpPred evenPred fun _ ↦ true).neg := by
    cases ((A β).interpPred evenPred fun _ ↦ true).neg <;> simp [ThreeVal.supT]
  rw [hsup] at hbody
  rw [hbody] at heq
  cases hval : (A β).interpPred evenPred (fun _ ↦ true)
  · rw [hval] at heq; cases heq
  · rfl
  · rw [hval] at heq; cases heq

/-- `evenDef` is not total in `stationaryEvenContext`. -/
theorem evenDef_not_isTotalInContext_stationary :
    ¬ evenDef.IsTotalInContext stationaryEvenContext := by
  rintro ⟨W, hW, htwo⟩
  have hst := (wfModel_evenDef_stationary hW).2
  have hu : (W.interpPred evenPred fun _ ↦ true).IsTwoValued := htwo evenPred fun _ ↦ true
  rw [hst] at hu
  exact ThreeVal.not_isTwoValued_u hu

/-- `evenDef` is not total in general (`app-well-founded-semantics.tex` line 161). -/
theorem evenDef_not_isTotal : ¬ evenDef.IsTotal := by
  intro htot
  exact evenDef_not_isTotalInContext_stationary
    ((FOIDDef.isTotal_iff evenDef).mp htot Bool stationaryEvenContext)

end Papers.arxiv_2609_26337
