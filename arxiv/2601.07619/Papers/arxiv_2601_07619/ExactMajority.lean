module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Estrada, Sasha Glendinning, Andrew
   Nugent, "Speaking of Opinions: Comparing Approaches to Modelling Opinion Manipulation",
   arXiv:2601.07619, https://arxiv.org/abs/2601.07619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.PopulationProtocol

import Mathlib.Data.Set.Finite.Lattice

/-!
# Exact Majority Population Protocols (arXiv:2601.07619)

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of the Exact Majority population
protocols (Section 3.4 and Table 1) from `Manuscript.tex`
(lines 603--636), built over `PaperLib.Computability.PopulationProtocol` in
`namespace Papers.arxiv_2601_07619`.

For binary opinions $\mathbf{Y}$ (attack) and $\mathbf{N}$ (do not attack), a configuration $C$
satisfies `exactMajorityPred2` / `exactMajorityPred3` iff $\mu_C(A_{\mathbf{N}}) <
\mu_C(A_{\mathbf{Y}})$, with ties evaluating to `false` (do not attack):

1. **Protocol 1 (`exactMajorityProtocol1`)**: 4-state protocol (`MajorityState2`) cancelling
   $(A_{\mathbf{Y}}, A_{\mathbf{N}}) \mapsto (P_{\mathbf{N}}, P_{\mathbf{N}})$ with
   active-over-passive rules; computes strict majorities (`exactMajorityProtocol1_computesOn_ne`)
   and the $k = 1$ tie (`exactMajorityProtocol1_tie_one_computesOn`), yet fails on ties of size
   $2k$ for every $k \ge 2$ (`exactMajorityProtocol1_tie_non_consensus`,
   `not_exactMajorityProtocol1_computes`).
2. **Protocol 2 (`exactMajorityProtocol2`)**: adds $(P_{\mathbf{N}}, P_{\mathbf{Y}}) \mapsto
   (P_{\mathbf{N}}, P_{\mathbf{N}})$, stably computing `exactMajorityPred2`
   (`exactMajorityProtocol2_computes`, ties settling to all-$P_{\mathbf{N}}$ in
   `exactMajorityProtocol2_tie_all_pn`).
3. **Protocol 3 (`exactMajorityProtocol3`)**: 6-state protocol (`MajorityState3`) with tie states
   $A_{\mathbf{T}}, P_{\mathbf{T}}$; stably computes `exactMajorityPred3`
   (`exactMajorityProtocol3_computes`) and achieves 3-valued consensus
   (`exactMajorityProtocol3_tri_consensus`).

## Main declarations

- **State spaces & predicates**: `Papers.arxiv_2601_07619.MajorityState2`,
  `Papers.arxiv_2601_07619.MajorityState3`, `Papers.arxiv_2601_07619.exactMajorityPred2`,
  `Papers.arxiv_2601_07619.exactMajorityPred3`.
- **Protocol 1**: `Papers.arxiv_2601_07619.exactMajorityProtocol1`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol1_tie_non_consensus`,
  `Papers.arxiv_2601_07619.not_exactMajorityProtocol1_computes`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol1_computesOn_ne`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol1_tie_one_step`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol1_tie_one_computesOn`.
- **Protocol 2**: `Papers.arxiv_2601_07619.exactMajorityProtocol2`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol2_computes`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol2_tie_all_pn`.
- **Protocol 3**: `Papers.arxiv_2601_07619.exactMajorityProtocol3`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol3_computes`,
  `Papers.arxiv_2601_07619.exactMajorityProtocol3_tri_consensus`.
- **Intended-domain joint witnesses**: `Papers.arxiv_2601_07619.exactMajority_witness_tie_four`
  ($N = 4$) and `Papers.arxiv_2601_07619.exactMajority_witness_maj_three` ($N = 3$).

## Source correspondence

`Manuscript.tex`:
- Section 3.4 (lines 603--636) and
  Table 1 (lines 617--630).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07619

section StateSpacesAndPredicates

/-- Four-state agent alphabet for Exact Majority Protocols 1 and 2 (`ay`, `an`, `py`, `pn`). -/
inductive MajorityState2 : Type
  /-- Active Yes ($A_{\mathbf{Y}}$). -/ | ay
  /-- Active No ($A_{\mathbf{N}}$). -/ | an
  /-- Passive Yes ($P_{\mathbf{Y}}$). -/ | py
  /-- Passive No ($P_{\mathbf{N}}$). -/ | pn
  deriving DecidableEq

/-- `Fintype` instance for `Papers.arxiv_2601_07619.MajorityState2`. -/
instance instFintypeMajorityState2 : Fintype MajorityState2 where
  elems := {.ay, .an, .py, .pn}
  complete x := by cases x <;> simp

/-- Six-state agent alphabet for Exact Majority Protocol 3 (`ay`, `an`, `at`, `py`, `pn`, `pt`). -/
inductive MajorityState3 : Type
  /-- Active Yes ($A_{\mathbf{Y}}$). -/ | ay
  /-- Active No ($A_{\mathbf{N}}$). -/ | an
  /-- Active Tie ($A_{\mathbf{T}}$). -/ | at
  /-- Passive Yes ($P_{\mathbf{Y}}$). -/ | py
  /-- Passive No ($P_{\mathbf{N}}$). -/ | pn
  /-- Passive Tie ($P_{\mathbf{T}}$). -/ | pt
  deriving DecidableEq

/-- `Fintype` instance for `Papers.arxiv_2601_07619.MajorityState3`. -/
instance instFintypeMajorityState3 : Fintype MajorityState3 where
  elems := {.ay, .an, .at, .py, .pn, .pt}
  complete x := by cases x <;> simp

/-- Exact Majority predicate on 4-state configurations (`true` iff `C.count .an < C.count .ay`). -/
@[expose] def exactMajorityPred2 (C : Multiset MajorityState2) : Bool :=
  decide (C.count .an < C.count .ay)

/-- Definitional unfolding of `Papers.arxiv_2601_07619.exactMajorityPred2`. -/
theorem exactMajorityPred2_def :
    exactMajorityPred2 = fun C : Multiset MajorityState2 ↦ decide (C.count .an < C.count .ay) :=
  rfl

/-- Evaluation of `Papers.arxiv_2601_07619.exactMajorityPred2`. -/
@[simp, grind =]
theorem exactMajorityPred2_apply (C : Multiset MajorityState2) :
    exactMajorityPred2 C = decide (C.count .an < C.count .ay) := rfl

/-- Exact Majority predicate on 6-state configurations (`true` iff `C.count .an < C.count .ay`). -/
@[expose] def exactMajorityPred3 (C : Multiset MajorityState3) : Bool :=
  decide (C.count .an < C.count .ay)

/-- Definitional unfolding of `Papers.arxiv_2601_07619.exactMajorityPred3`. -/
theorem exactMajorityPred3_def :
    exactMajorityPred3 = fun C : Multiset MajorityState3 ↦ decide (C.count .an < C.count .ay) :=
  rfl

/-- Evaluation of `Papers.arxiv_2601_07619.exactMajorityPred3`. -/
@[simp, grind =]
theorem exactMajorityPred3_apply (C : Multiset MajorityState3) :
    exactMajorityPred3 C = decide (C.count .an < C.count .ay) := rfl

end StateSpacesAndPredicates

section PrivateHelpers

private theorem count_pair {Q : Type*} [DecidableEq Q] (p q x : Q) :
    ({p, q} : Multiset Q).count x = (if x = p then 1 else 0) + (if x = q then 1 else 0) := by
  have h : ({p, q} : Multiset Q) = {p} + {q} := rfl
  rw [h, Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]

private theorem pair_le_of_counts_ne {Q : Type*} [DecidableEq Q] {C : Multiset Q}
    {p q : Q} (hne : p ≠ q) (hp : 0 < C.count p) (hq : 0 < C.count q) :
    ({p, q} : Multiset Q) ≤ C := by
  rw [Multiset.le_iff_count]; intro x; rw [count_pair]
  by_cases hxp : x = p
  · subst hxp; simp [hne]; omega
  · by_cases hxq : x = q
    · subst hxq; simp [hxp]; omega
    · simp [hxp, hxq]

private theorem count_sub_add_pair {Q : Type*} [DecidableEq Q] (C : Multiset Q) (p q p' q' x : Q) :
    ((C - {p, q}) + {p', q'}).count x =
      C.count x - ((if x = p then 1 else 0) + (if x = q then 1 else 0)) +
        ((if x = p' then 1 else 0) + (if x = q' then 1 else 0)) := by
  rw [Multiset.count_add, Multiset.count_sub, count_pair, count_pair]

private theorem step_rewrite_ne {Q : Type*} [DecidableEq Q] (P : PopulationProtocol Q)
    {C : Multiset Q} {p q p' q' : Q} (htr : ((p, q), (p', q')) ∈ P.trans)
    (hne : p ≠ q) (hp : 0 < C.count p) (hq : 0 < C.count q) :
    P.Step C ((C - {p, q}) + {p', q'}) :=
  (PopulationProtocol.step_iff_sub P C _).mpr
    ⟨p, q, p', q', htr, pair_le_of_counts_ne hne hp hq, rfl⟩

private theorem step_of_counts {Q : Type*} [DecidableEq Q] {P : PopulationProtocol Q}
    {C D R : Multiset Q} {p q p' q' : Q} (htr : ((p, q), (p', q')) ∈ P.trans)
    (hC : ∀ x : Q, C.count x = (R + {p, q}).count x)
    (hD : ∀ x : Q, D.count x = (R + {p', q'}).count x) : P.Step C D :=
  (PopulationProtocol.step_iff P C D).mpr
    ⟨p, q, p', q', htr, R, Multiset.ext.mpr hC, Multiset.ext.mpr hD⟩

private theorem reachable_const {Q α : Type*} {P : PopulationProtocol Q} {f : Multiset Q → α}
    (hstep : ∀ {C D : Multiset Q}, P.Step C D → f D = f C) {C D : Multiset Q}
    (hreach : P.Reachable C D) : f D = f C := by
  rw [PopulationProtocol.reachable_def] at hreach
  induction hreach with
  | refl => rfl
  | tail _ hs ih => exact (hstep hs).trans ih

private theorem reachable_preserve {Q : Type*} {P : PopulationProtocol Q} {I : Multiset Q → Prop}
    (hstep : ∀ {C D : Multiset Q}, P.Step C D → I C → I D) {C D : Multiset Q}
    (hreach : P.Reachable C D) (hC : I C) : I D := by
  rw [PopulationProtocol.reachable_def] at hreach
  induction hreach with
  | refl => exact hC
  | tail _ hs ih => exact hstep hs ih

private theorem support_step_closed {Q : Type*} {P : PopulationProtocol Q} (S : Set Q)
    (hrule : ∀ p q p' q', ((p, q), (p', q')) ∈ P.trans → p ∈ S → q ∈ S → p' ∈ S ∧ q' ∈ S)
    {C D : Multiset Q} (hCS : ∀ x ∈ C, x ∈ S) (hstep : P.Step C D) :
    D ≠ 0 ∧ ∀ x ∈ D, x ∈ S := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, hCR, rfl⟩
  obtain ⟨hp', hq'⟩ := hrule p q p' q' htr (hCS p (hCR ▸ by simp)) (hCS q (hCR ▸ by simp))
  refine ⟨by simp, fun x hx ↦ ?_⟩
  simp only [Multiset.mem_add] at hx
  rcases hx with hxR | hxpq'
  · exact hCS x (hCR ▸ Multiset.mem_add.mpr (Or.inl hxR))
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hxpq'
    rcases hxpq' with rfl | rfl <;> assumption

private theorem reachable_drain_by_catalyst {Q : Type*} [DecidableEq Q]
    (P : PopulationProtocol Q) (a b d : Q) (hab : a ≠ b) (hbd : b ≠ d)
    (hrule : ∀ C : Multiset Q, 0 < C.count a → 0 < C.count b → P.Step C ((C - {a, b}) + {a, d})) :
    ∀ n : ℕ, ∀ C : Multiset Q, C.count b = n → 0 < C.count a →
      ∃ D : Multiset Q, P.Reachable C D ∧ D.count b = 0 ∧ 0 < D.count a ∧
        (∀ x : Q, x ≠ a → x ≠ b → x ≠ d → D.count x = C.count x)
  | 0, C, hcnt, ha => ⟨C, PopulationProtocol.Reachable.refl P C, hcnt, ha, fun _ _ _ _ ↦ rfl⟩
  | k + 1, C, hcnt, ha => by
    have hstep := hrule C ha (by omega)
    let C' := (C - {a, b}) + {a, d}
    have hcnt' : C'.count b = k := by
      rw [count_sub_add_pair]; simp only [hab.symm, hbd, ↓reduceIte]; omega
    have ha' : 0 < C'.count a := by
      rw [count_sub_add_pair]; simp only [hab, ↓reduceIte]; split_ifs <;> omega
    obtain ⟨D, hCD, hDb, hDa, hDx⟩ :=
      reachable_drain_by_catalyst P a b d hab hbd hrule k C' hcnt' ha'
    refine ⟨D, hstep.reachable.trans hCD, hDb, hDa, fun x hxa hxb hxd ↦ ?_⟩
    rw [hDx x hxa hxb hxd, count_sub_add_pair]; simp [hxa, hxb, hxd]

private theorem reachable_cancel_pair {Q : Type*} [DecidableEq Q]
    (P : PopulationProtocol Q) (a₁ a₂ c₁ c₂ : Q) (hne : a₁ ≠ a₂) (h11 : c₁ ≠ a₁) (h21 : c₂ ≠ a₁)
    (htr : ((a₁, a₂), (c₁, c₂)) ∈ P.trans) :
    ∀ n : ℕ, ∀ C : Multiset Q, C.count a₁ = n →
      ∃ D : Multiset Q, P.Reachable C D ∧ (D.count a₁ = 0 ∨ D.count a₂ = 0)
  | 0, C, hcnt => ⟨C, PopulationProtocol.Reachable.refl P C, Or.inl hcnt⟩
  | k + 1, C, hcnt => by
    by_cases ha2 : C.count a₂ = 0
    · exact ⟨C, PopulationProtocol.Reachable.refl P C, Or.inr ha2⟩
    · have hstep : P.Step C ((C - {a₁, a₂}) + {c₁, c₂}) :=
        step_rewrite_ne P htr hne (by omega) (by omega)
      let C' := (C - {a₁, a₂}) + {c₁, c₂}
      have hcnt' : C'.count a₁ = k := by
        rw [count_sub_add_pair]; simp [hne, h11.symm, h21.symm]; omega
      obtain ⟨D, hCD, hD⟩ := reachable_cancel_pair P a₁ a₂ c₁ c₂ hne h11 h21 htr k C' hcnt'
      exact ⟨D, hstep.reachable.trans hCD, hD⟩

private theorem reachable_exists_path {Q : Type*} {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Reachable C D) :
    ∃ (n : ℕ) (f : ℕ → Multiset Q), f 0 = C ∧ f n = D ∧ ∀ i < n, P.Step (f i) (f (i + 1)) := by
  rw [PopulationProtocol.reachable_def] at h
  induction h with
  | refl => exact ⟨0, fun _ ↦ C, rfl, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | @tail E F _ hEF ih =>
    rcases ih with ⟨n, f, hf0, hfn, hfstep⟩
    refine ⟨n + 1, fun i ↦ if i ≤ n then f i else F, by simp [hf0], by simp, fun i hi ↦ ?_⟩
    by_cases hin : i < n
    · have hi1 : i + 1 ≤ n := hin; simp [hin.le, hi1, hfstep i hin]
    · have heq : i = n := by omega
      subst heq; simp [hfn, hEF]

private theorem fair_exec_through_terminal_no_outcome {Q : Type*}
    {P : PopulationProtocol Q} {C₀ D : Multiset Q}
    (hreach : P.Reachable C₀ D) (hterm : P.IsTerminal D) (hnone : P.outcome D = none) :
    ∃ exec : ℕ → Multiset Q, exec 0 = C₀ ∧ P.IsExecution exec ∧ P.IsFair exec ∧
      ∀ m : ℕ, ∀ b : Bool, ¬ P.IsStable (exec m) b := by
  obtain ⟨n, f, hf0, hfn, hfstep⟩ := reachable_exists_path hreach
  let exec : ℕ → Multiset Q := fun i ↦ if i ≤ n then f i else D
  have hge : ∀ i, n ≤ i → exec i = D := fun i hi ↦ by
    by_cases hle : i ≤ n
    · have heq : i = n := by omega
      simp [exec, heq, hfn]
    · simp [exec, hle]
  have hexec : P.IsExecution exec := by
    rw [PopulationProtocol.isExecution_iff]; intro i
    by_cases hin : i < n
    · have hi1 : i + 1 ≤ n := hin
      simp only [exec, hin.le, hi1, ↓reduceIte]; exact Or.inl (hfstep i hin)
    · rw [hge i (by omega), hge (i + 1) (by omega)]; exact Or.inr ⟨hterm, rfl⟩
  refine ⟨exec, by simp [exec, hf0], hexec, ?_, ?_⟩
  · rw [PopulationProtocol.isFair_iff]; intro E hinf
    have hex : ∃ i : ℕ, n ≤ i ∧ P.Reachable (exec i) E := by
      by_contra hnot; push Not at hnot
      exact hinf ((Set.finite_lt_nat n).subset fun i hi ↦ Nat.lt_of_not_le fun hni ↦ hnot i hni hi)
    obtain ⟨i, hni, hiE⟩ := hex; rw [hge i hni] at hiE
    have hED := hterm.reachable_eq hiE; subst E
    refine Set.infinite_of_not_bddAbove ?_; rintro ⟨M, hM⟩
    have hbd := hM (hge (max M n + 1) (by omega)); omega
  · intro m b hstab
    have hreachD : P.Reachable (exec m) D := by
      simpa [hge (max m n) (le_max_right m n)] using hexec.reachable_of_le (le_max_left m n)
    have hsome : P.outcome D = some b := (hstab.hasOutcome_of_reachable hreachD).outcome_eq
    rw [hnone] at hsome; cases hsome

end PrivateHelpers

section Protocol1

/-- Four-state Exact Majority Protocol 1 over `MajorityState2` with initial states `{.ay, .an}`,
cancellation rule `(.ay, .an) ↦ (.pn, .pn)`, active-over-passive rules `(a, p) ↦ (a, P_a)`, and
output `true` on `{.ay, .py}`, `false` on `{.an, .pn}`. -/
@[expose] def exactMajorityProtocol1 : PopulationProtocol MajorityState2 where
  initStates := {.ay, .an}
  trans :=
    {r | r = ((.ay, .an), (.pn, .pn)) ∨
      ∃ a p : MajorityState2, (a = .ay ∨ a = .an) ∧ (p = .py ∨ p = .pn) ∧
        r = ((a, p), (a, if a = .ay then .py else .pn))}
  out := fun q ↦ decide (q = .ay ∨ q = .py)

/-- Initial states of `Papers.arxiv_2601_07619.exactMajorityProtocol1`. -/
@[simp, grind =]
theorem exactMajorityProtocol1_initStates : exactMajorityProtocol1.initStates = {.ay, .an} := rfl

/-- Transition relation definition of `Papers.arxiv_2601_07619.exactMajorityProtocol1`. -/
theorem exactMajorityProtocol1_trans_def :
    exactMajorityProtocol1.trans =
      {r | r = ((.ay, .an), (.pn, .pn)) ∨
        ∃ a p : MajorityState2, (a = .ay ∨ a = .an) ∧ (p = .py ∨ p = .pn) ∧
          r = ((a, p), (a, if a = .ay then .py else .pn))} := rfl

/-- Output map of `Papers.arxiv_2601_07619.exactMajorityProtocol1`. -/
@[simp, grind =]
theorem exactMajorityProtocol1_out (q : MajorityState2) :
    exactMajorityProtocol1.out q = decide (q = .ay ∨ q = .py) := rfl

/-- Explicit transition-membership characterization for
`Papers.arxiv_2601_07619.exactMajorityProtocol1`. -/
theorem exactMajorityProtocol1_mem_trans_iff (p q p' q' : MajorityState2) :
    ((p, q), (p', q')) ∈ exactMajorityProtocol1.trans ↔
      ((p, q), (p', q')) = ((.ay, .an), (.pn, .pn)) ∨
      ((p, q), (p', q')) = ((.ay, .py), (.ay, .py)) ∨
      ((p, q), (p', q')) = ((.ay, .pn), (.ay, .py)) ∨
      ((p, q), (p', q')) = ((.an, .py), (.an, .pn)) ∨
      ((p, q), (p', q')) = ((.an, .pn), (.an, .pn)) := by
  rw [exactMajorityProtocol1_trans_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨a, p0, ha, hp0, h⟩)
    · exact Or.inl h
    · rcases ha with rfl | rfl <;> rcases hp0 with rfl | rfl <;> simp_all
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr ⟨.ay, .py, Or.inl rfl, Or.inl rfl, by simpa using h⟩
    · exact Or.inr ⟨.ay, .pn, Or.inl rfl, Or.inr rfl, by simpa using h⟩
    · exact Or.inr ⟨.an, .py, Or.inr rfl, Or.inl rfl, by simpa using h⟩
    · exact Or.inr ⟨.an, .pn, Or.inr rfl, Or.inr rfl, by simpa using h⟩

private def diff2 (C : Multiset MajorityState2) : ℤ := (C.count .ay : ℤ) - C.count .an

private theorem diff2_add (C D : Multiset MajorityState2) : diff2 (C + D) = diff2 C + diff2 D := by
  simp only [diff2, Multiset.count_add, Nat.cast_add]; omega

private theorem protocol1_step_diff2 {C D : Multiset MajorityState2}
    (hstep : exactMajorityProtocol1.Step C D) : diff2 D = diff2 C := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, rfl, rfl⟩
  rw [diff2_add, diff2_add]; rw [exactMajorityProtocol1_mem_trans_iff] at htr
  rcases htr with h | h | h | h | h <;> cases h <;> simp [diff2, Multiset.insert_eq_cons]

private theorem protocol1_tie_one_step_mem :
    ((.ay, .an), (.pn, .pn)) ∈ exactMajorityProtocol1.trans :=
  (exactMajorityProtocol1_mem_trans_iff .ay .an .pn .pn).mpr (Or.inl rfl)

private theorem protocol1_replicate_cancel :
    ∀ n : ℕ, exactMajorityProtocol1.Reachable
      (Multiset.replicate n .ay + Multiset.replicate n .an) (Multiset.replicate (2 * n) .pn)
  | 0 => by simp
  | n + 1 => by
    have hstep : exactMajorityProtocol1.Step
        (Multiset.replicate (n + 1) .ay + Multiset.replicate (n + 1) .an)
        ((Multiset.replicate n .ay + Multiset.replicate n .an) + {.pn, .pn}) :=
      step_of_counts (P := exactMajorityProtocol1)
        (R := Multiset.replicate n .ay + Multiset.replicate n .an) protocol1_tie_one_step_mem
        (fun x ↦ by cases x <;> simp [Multiset.count_replicate, Multiset.insert_eq_cons])
        (fun _ ↦ rfl)
    have hih := (protocol1_replicate_cancel n).add_right ({.pn, .pn} : Multiset MajorityState2)
    have heq : Multiset.replicate (2 * n) .pn + ({.pn, .pn} : Multiset MajorityState2) =
        Multiset.replicate (2 * (n + 1)) .pn := Multiset.ext.mpr fun x ↦ by
      (cases x <;> simp [Multiset.count_replicate, Multiset.insert_eq_cons]); omega
    rw [heq] at hih; exact hstep.reachable.trans hih

/-- **Protocol 1 Tie Reachability**: for every `k ≥ 2`, `Multiset.replicate k .ay +
Multiset.replicate k .an` reaches `{.py} + Multiset.replicate (2 * k - 1) .pn`. -/
theorem exactMajorityProtocol1_tie_reachable (k : ℕ) (hk : 2 ≤ k) :
    exactMajorityProtocol1.Reachable
      (Multiset.replicate k .ay + Multiset.replicate k .an)
      ({.py} + Multiset.replicate (2 * k - 1) .pn) := by
  let C₀ : Multiset MajorityState2 := Multiset.replicate k .ay + Multiset.replicate k .an
  let C₁ : Multiset MajorityState2 :=
    (Multiset.replicate (k - 1) .ay + Multiset.replicate (k - 1) .an) + {.pn, .pn}
  let C₂ : Multiset MajorityState2 :=
    (Multiset.replicate (k - 1) .ay + Multiset.replicate (k - 1) .an) + {.py, .pn}
  have h1 : exactMajorityProtocol1.Step C₀ C₁ := step_of_counts
    (R := Multiset.replicate (k - 1) .ay + Multiset.replicate (k - 1) .an)
    protocol1_tie_one_step_mem (fun x ↦ by
      (cases x <;> simp [C₀, Multiset.count_replicate, Multiset.insert_eq_cons]) <;> omega)
    (fun _ ↦ rfl)
  have htr2 : ((.ay, .pn), (.ay, .py)) ∈ exactMajorityProtocol1.trans :=
    (exactMajorityProtocol1_mem_trans_iff .ay .pn .ay .py).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h2 : exactMajorityProtocol1.Step C₁ C₂ := step_of_counts
    (R := Multiset.replicate (k - 2) .ay + Multiset.replicate (k - 1) .an + {.pn}) htr2
    (fun x ↦ by
      (cases x <;> simp [C₁, Multiset.count_replicate, Multiset.insert_eq_cons]); omega)
    (fun x ↦ by
      (cases x <;> simp [C₂, Multiset.count_replicate, Multiset.insert_eq_cons]); omega)
  have h3 := (protocol1_replicate_cancel (k - 1)).add_right ({.py, .pn} : Multiset MajorityState2)
  have heq : Multiset.replicate (2 * (k - 1)) .pn + ({.py, .pn} : Multiset MajorityState2) =
      ({.py} + Multiset.replicate (2 * k - 1) .pn) := Multiset.ext.mpr fun x ↦ by
    (cases x <;> simp [Multiset.count_replicate, Multiset.insert_eq_cons]); omega
  rw [heq] at h3; exact h1.reachable.trans (h2.reachable.trans h3)

private theorem protocol1_passive_isTerminal {C : Multiset MajorityState2}
    (hpass : ∀ q ∈ C, q = .py ∨ q = .pn) : exactMajorityProtocol1.IsTerminal C := by
  rw [PopulationProtocol.isTerminal_iff]; rintro E hstep
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, _, _, _, htr, _, hC, _⟩
  have hp_pass := hpass p (hC ▸ by simp)
  rw [exactMajorityProtocol1_mem_trans_iff] at htr
  rcases htr with h | h | h | h | h <;> cases h <;> simp at hp_pass

/-- Any purely passive 4-state configuration `{.py} + Multiset.replicate m .pn` is terminal in
`Papers.arxiv_2601_07619.exactMajorityProtocol1`. -/
theorem exactMajorityProtocol1_mixed_isTerminal (m : ℕ) :
    exactMajorityProtocol1.IsTerminal ({.py} + Multiset.replicate m .pn) :=
  protocol1_passive_isTerminal fun q hq ↦ by
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hq
    rcases hq with rfl | ⟨_, rfl⟩ <;> simp

/-- For `k ≥ 2`, `{.py} + Multiset.replicate (2 * k - 1) .pn` has no consensus outcome in
Protocol 1. -/
theorem exactMajorityProtocol1_mixed_outcome_none (k : ℕ) (hk : 2 ≤ k) :
    exactMajorityProtocol1.outcome ({.py} + Multiset.replicate (2 * k - 1) .pn) = none := by
  rw [PopulationProtocol.outcome_eq_none_iff]; intro b hb
  rw [PopulationProtocol.hasOutcome_iff] at hb
  cases b
  · have hpy := hb.2 .py (by simp); simp at hpy
  · have hpn : .pn ∈ ({.py} : Multiset MajorityState2) + Multiset.replicate (2 * k - 1) .pn := by
      simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq]; exact Or.inr ⟨by omega, trivial⟩
    have hout := hb.2 .pn hpn; simp at hout

/-- **Protocol 1 Tie Non-Consensus**: for any `k ≥ 2`, `C₀ = Multiset.replicate k .ay +
Multiset.replicate k .an` reaches the terminal non-consensus configuration `D = {.py} +
Multiset.replicate (2 * k - 1) .pn`, and both `fun _ ↦ D` and a fair execution from `C₀` fail
to stabilize. -/
theorem exactMajorityProtocol1_tie_non_consensus (k : ℕ) (hk : 2 ≤ k) :
    exactMajorityProtocol1.Reachable (Multiset.replicate k .ay + Multiset.replicate k .an)
        ({.py} + Multiset.replicate (2 * k - 1) .pn) ∧
      exactMajorityProtocol1.IsTerminal ({.py} + Multiset.replicate (2 * k - 1) .pn) ∧
      exactMajorityProtocol1.outcome ({.py} + Multiset.replicate (2 * k - 1) .pn) = none ∧
      exactMajorityProtocol1.IsExecution
        (fun _ ↦ ({.py} + Multiset.replicate (2 * k - 1) .pn)) ∧
      exactMajorityProtocol1.IsFair
        (fun _ ↦ ({.py} + Multiset.replicate (2 * k - 1) .pn)) ∧
      (∀ (m : ℕ) (b : Bool), ¬ exactMajorityProtocol1.IsStable
        ((fun _ ↦ ({.py} + Multiset.replicate (2 * k - 1) .pn)) m) b) ∧
      (∃ exec : ℕ → Multiset MajorityState2,
        exec 0 = Multiset.replicate k .ay + Multiset.replicate k .an ∧
        exactMajorityProtocol1.IsExecution exec ∧ exactMajorityProtocol1.IsFair exec ∧
        ∀ (m : ℕ) (b : Bool), ¬ exactMajorityProtocol1.IsStable (exec m) b) := by
  have hreach := exactMajorityProtocol1_tie_reachable k hk
  have hterm := exactMajorityProtocol1_mixed_isTerminal (2 * k - 1)
  have hnone := exactMajorityProtocol1_mixed_outcome_none k hk
  have hconst_nostab : ∀ (m : ℕ) (b : Bool), ¬ exactMajorityProtocol1.IsStable
      ((fun _ ↦ ({.py} + Multiset.replicate (2 * k - 1) .pn)) m) b := by
    intro m b hstab
    have hsome : exactMajorityProtocol1.outcome
        ({.py} + Multiset.replicate (2 * k - 1) .pn) = some b := hstab.hasOutcome.outcome_eq
    rw [hnone] at hsome; cases hsome
  obtain ⟨exec, hexec0, hexec, hfair, hnostab⟩ :=
    fair_exec_through_terminal_no_outcome hreach hterm hnone
  exact ⟨hreach, hterm, hnone, PopulationProtocol.isExecution_const_of_isTerminal hterm,
    PopulationProtocol.isFair_const_of_isTerminal hterm, hconst_nostab,
    ⟨exec, hexec0, hexec, hfair, hnostab⟩⟩

/-- **Protocol 1 Failure on Ties**: `Papers.arxiv_2601_07619.exactMajorityProtocol1` does not
stably compute `Papers.arxiv_2601_07619.exactMajorityPred2`. -/
theorem not_exactMajorityProtocol1_computes :
    ¬ exactMajorityProtocol1.Computes exactMajorityPred2 := by
  intro hcomp; rw [PopulationProtocol.computes_iff, PopulationProtocol.computesOn_iff] at hcomp
  obtain ⟨_, _, _, _, _, _, ⟨exec, hexec0, hexec, hfair, hnostab⟩⟩ :=
    exactMajorityProtocol1_tie_non_consensus 2 le_rfl
  let C₀ : Multiset MajorityState2 := Multiset.replicate 2 .ay + Multiset.replicate 2 .an
  have hC₀ne : C₀ ≠ 0 := fun h ↦ by
    have hcnt := congrArg (Multiset.count MajorityState2.ay) h; simp [C₀] at hcnt
  have hC₀init : ∀ q ∈ C₀, q ∈ exactMajorityProtocol1.initStates := fun q hq ↦ by
    simp only [C₀, Multiset.mem_add, Multiset.mem_replicate, ne_eq] at hq
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  obtain ⟨k, hk⟩ := hcomp C₀ ⟨hC₀ne, hC₀init⟩ exec hexec0 hexec hfair
  exact hnostab k (exactMajorityPred2 C₀) hk

private def target1 (C₀ : Multiset MajorityState2) : Set (Multiset MajorityState2) :=
  if C₀.count .an < C₀.count .ay then {C | C ≠ 0 ∧ ∀ q ∈ C, q = .ay ∨ q = .py}
  else {C | C ≠ 0 ∧ ∀ q ∈ C, q = .an ∨ q = .pn}

private theorem strict_maj_reachable_gen (P : PopulationProtocol MajorityState2)
    (win lose winp losep : MajorityState2) (hwl : win ≠ lose) (hlp : win ≠ losep)
    (hpl : losep ≠ winp) (hll' : lose ≠ losep) (hwp' : lose ≠ winp)
    (hwl_cases : (win = .ay ∧ lose = .an) ∨ (win = .an ∧ lose = .ay))
    (hsub : ∀ x : MajorityState2, x = win ∨ x = lose ∨ x = winp ∨ x = losep)
    (hdiff : ∀ {C D}, P.Step C D → diff2 D = diff2 C)
    (htr_cancel : ((.ay, .an), (.pn, .pn)) ∈ P.trans)
    (htr_cat : ((win, losep), (win, winp)) ∈ P.trans)
    {C₀ C : Multiset MajorityState2} (hord : ∀ X, diff2 X = diff2 C₀ → X.count lose < X.count win)
    (hreach : P.Reachable C₀ C) :
    ∃ D, (D ≠ 0 ∧ ∀ q ∈ D, q = win ∨ q = winp) ∧ P.Reachable C D := by
  obtain ⟨C₁, hCC₁, hzero⟩ := reachable_cancel_pair P .ay .an .pn .pn (by decide) (by decide)
    (by decide) htr_cancel (C.count .ay) C rfl
  have hlt1 := hord C₁ (reachable_const hdiff (hreach.trans hCC₁))
  have hzero' : C₁.count win = 0 ∨ C₁.count lose = 0 := by
    rcases hwl_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hzero; exact hzero.symm]
  have hC₁lose : C₁.count lose = 0 := by omega
  obtain ⟨D, hC₁D, hDlp, hDwin, hDx⟩ := reachable_drain_by_catalyst P win losep winp hlp hpl
    (fun X ha hb ↦ step_rewrite_ne P htr_cat hlp ha hb) (C₁.count losep) C₁ rfl (by omega)
  have hDlose : D.count lose = 0 := by rw [hDx lose hwl.symm hll' hwp']; exact hC₁lose
  refine ⟨D, ⟨fun h ↦ by simp [h] at hDwin, fun q hq ↦ ?_⟩, hCC₁.trans hC₁D⟩
  rcases hsub q with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)
  · exact Or.inr rfl
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)

private theorem target1_step_closed (C₀ : Multiset MajorityState2)
    {C : Multiset MajorityState2} (hC : C ∈ target1 C₀)
    {D : Multiset MajorityState2} (hstep : exactMajorityProtocol1.Step C D) :
    D ∈ target1 C₀ := by
  by_cases hmaj : C₀.count .an < C₀.count .ay
  · simp only [target1, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC ⊢
    refine support_step_closed {q | q = .ay ∨ q = .py} (fun p q p' q' htr hp hq ↦ ?_) hC.2 hstep
    rw [exactMajorityProtocol1_mem_trans_iff] at htr
    rcases htr with h | h | h | h | h <;> cases h <;> simp_all
  · simp only [target1, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC ⊢
    refine support_step_closed {q | q = .an ∨ q = .pn} (fun p q p' q' htr hp hq ↦ ?_) hC.2 hstep
    rw [exactMajorityProtocol1_mem_trans_iff] at htr
    rcases htr with h | h | h | h | h <;> cases h <;> simp_all

private theorem target1_hasOutcome (C₀ : Multiset MajorityState2)
    {C : Multiset MajorityState2} (hC : C ∈ target1 C₀) :
    exactMajorityProtocol1.HasOutcome C (exactMajorityPred2 C₀) := by
  rw [PopulationProtocol.hasOutcome_iff]
  by_cases hmaj : C₀.count .an < C₀.count .ay
  · simp only [target1, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC
    exact ⟨hC.1, fun q hq ↦ by rcases hC.2 q hq with rfl | rfl <;> simp [hmaj]⟩
  · simp only [target1, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC
    exact ⟨hC.1, fun q hq ↦ by rcases hC.2 q hq with rfl | rfl <;> simp [hmaj]⟩

/-- **Protocol 1 Strict-Majority Correctness**: whenever `C₀` is nonempty, supported in
`{.ay, .an}`, and has a strict majority (`C₀.count .ay ≠ C₀.count .an`), every fair execution of
`exactMajorityProtocol1` starting at `C₀` stabilizes to `exactMajorityPred2 C₀`. -/
theorem exactMajorityProtocol1_computesOn_ne :
    exactMajorityProtocol1.ComputesOn
      {C : Multiset MajorityState2 |
        C ≠ 0 ∧ (∀ q ∈ C, q ∈ exactMajorityProtocol1.initStates) ∧ C.count .ay ≠ C.count .an}
      exactMajorityPred2 := by
  refine PopulationProtocol.computesOn_of_invariant_target exactMajorityProtocol1 _
    exactMajorityPred2 target1 (fun C₀ _ _ hC _ hstep ↦ target1_step_closed C₀ hC hstep)
    (fun C₀ ⟨_, _, hne⟩ C hreach ↦ ?_) (fun C₀ _ _ hC ↦ target1_hasOutcome C₀ hC)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htr : ((.an, .py), (.an, .pn)) ∈ exactMajorityProtocol1.trans :=
      (exactMajorityProtocol1_mem_trans_iff .an .py .an .pn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨D, hD, hCD⟩ := strict_maj_reachable_gen exactMajorityProtocol1 .an .ay .pn .py
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)
      (fun x ↦ by cases x <;> simp) protocol1_step_diff2 protocol1_tie_one_step_mem htr
      (fun X hX ↦ by simp only [diff2] at hX; omega) hreach
    have hnotmaj : ¬ C₀.count .an < C₀.count .ay := by omega
    exact ⟨D, by simpa [target1, hnotmaj] using hD, hCD⟩
  · have htr : ((.ay, .pn), (.ay, .py)) ∈ exactMajorityProtocol1.trans :=
      (exactMajorityProtocol1_mem_trans_iff .ay .pn .ay .py).mpr (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨D, hD, hCD⟩ := strict_maj_reachable_gen exactMajorityProtocol1 .ay .an .py .pn
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
      (fun x ↦ by cases x <;> simp) protocol1_step_diff2 protocol1_tie_one_step_mem htr
      (fun X hX ↦ by simp only [diff2] at hX; omega) hreach
    exact ⟨D, by simpa [target1, hgt] using hD, hCD⟩

/-- The `k = 1` tie `{.ay, .an}` transitions in one step of `exactMajorityProtocol1` to
`{.pn, .pn}`. -/
theorem exactMajorityProtocol1_tie_one_step :
    exactMajorityProtocol1.Step ({.ay, .an} : Multiset MajorityState2) {.pn, .pn} :=
  (PopulationProtocol.step_iff exactMajorityProtocol1 _ _).mpr
    ⟨.ay, .an, .pn, .pn, protocol1_tie_one_step_mem, 0, by simp, by simp⟩

/-- On the single-pair tie `{.ay, .an}` (`k = 1`), `exactMajorityProtocol1` stabilizes
to `false`. -/
theorem exactMajorityProtocol1_tie_one_computesOn :
    exactMajorityProtocol1.ComputesOn
      {({.ay, .an} : Multiset MajorityState2)} exactMajorityPred2 := by
  let T : Multiset MajorityState2 → Set (Multiset MajorityState2) :=
    fun _ ↦ {({.pn, .pn} : Multiset MajorityState2)}
  have hterm : exactMajorityProtocol1.IsTerminal ({.pn, .pn} : Multiset MajorityState2) :=
    protocol1_passive_isTerminal fun q hq ↦ by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp
  refine PopulationProtocol.computesOn_of_invariant_target exactMajorityProtocol1
    {({.ay, .an} : Multiset MajorityState2)} exactMajorityPred2 T
    (fun _ _ C hC D hstep ↦ by
      simp only [T, Set.mem_singleton_iff] at hC; subst hC; exact absurd hstep (hterm D))
    (fun C₀ hC₀ C hreach ↦ ?_) (fun C₀ hC₀ C hC ↦ ?_)
  · simp only [Set.mem_singleton_iff] at hC₀; subst hC₀
    rw [PopulationProtocol.reachable_def] at hreach
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨E, hstep, hEC⟩
    · exact ⟨{.pn, .pn}, rfl, exactMajorityProtocol1_tie_one_step.reachable⟩
    · have hE : E = {.pn, .pn} := by
        rw [PopulationProtocol.step_iff] at hstep
        rcases hstep with ⟨p, q, p', q', htr, R, hCR, hER⟩
        rw [exactMajorityProtocol1_mem_trans_iff] at htr
        have hq : q ∈ ({.ay, .an} : Multiset MajorityState2) := hCR ▸ by simp
        rcases htr with h | h | h | h | h <;> cases h
        · have h0 : R + ({.ay, .an} : Multiset MajorityState2) = 0 + {.ay, .an} := by
            simpa using hCR.symm
          rw [hER, add_right_cancel h0]; simp
        all_goals simp at hq
      subst hE
      have hCpn : C = {.pn, .pn} :=
        hterm.reachable_eq (by rw [PopulationProtocol.reachable_def]; exact hEC)
      subst hCpn; exact ⟨{.pn, .pn}, rfl, PopulationProtocol.Reachable.refl _ _⟩
  · simp only [Set.mem_singleton_iff] at hC₀; simp only [T, Set.mem_singleton_iff] at hC
    subst hC₀ hC; rw [PopulationProtocol.hasOutcome_iff]; refine ⟨by simp, fun q hq ↦ ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide

end Protocol1

section Protocol2

/-- Four-state Exact Majority Protocol 2 extending `exactMajorityProtocol1` with the passive
tie-breaking rule `(.pn, .py) ↦ (.pn, .pn)`. -/
@[expose] def exactMajorityProtocol2 : PopulationProtocol MajorityState2 where
  initStates := {.ay, .an}
  trans := exactMajorityProtocol1.trans ∪ {((.pn, .py), (.pn, .pn))}
  out := fun q ↦ decide (q = .ay ∨ q = .py)

/-- Initial states of `Papers.arxiv_2601_07619.exactMajorityProtocol2`. -/
@[simp, grind =]
theorem exactMajorityProtocol2_initStates : exactMajorityProtocol2.initStates = {.ay, .an} := rfl

/-- Transition relation definition of `Papers.arxiv_2601_07619.exactMajorityProtocol2`. -/
theorem exactMajorityProtocol2_trans_def :
    exactMajorityProtocol2.trans = exactMajorityProtocol1.trans ∪ {((.pn, .py), (.pn, .pn))} :=
  rfl

/-- Output map of `Papers.arxiv_2601_07619.exactMajorityProtocol2`. -/
@[simp, grind =]
theorem exactMajorityProtocol2_out (q : MajorityState2) :
    exactMajorityProtocol2.out q = decide (q = .ay ∨ q = .py) := rfl

/-- Explicit transition-membership characterization for
`Papers.arxiv_2601_07619.exactMajorityProtocol2`. -/
theorem exactMajorityProtocol2_mem_trans_iff (p q p' q' : MajorityState2) :
    ((p, q), (p', q')) ∈ exactMajorityProtocol2.trans ↔
      ((p, q), (p', q')) = ((.ay, .an), (.pn, .pn)) ∨
      ((p, q), (p', q')) = ((.ay, .py), (.ay, .py)) ∨
      ((p, q), (p', q')) = ((.ay, .pn), (.ay, .py)) ∨
      ((p, q), (p', q')) = ((.an, .py), (.an, .pn)) ∨
      ((p, q), (p', q')) = ((.an, .pn), (.an, .pn)) ∨
      ((p, q), (p', q')) = ((.pn, .py), (.pn, .pn)) := by
  rw [exactMajorityProtocol2_trans_def, Set.mem_union, Set.mem_singleton_iff,
    exactMajorityProtocol1_mem_trans_iff]; tauto

/-- Every single-step transition of `exactMajorityProtocol1` lifts to `exactMajorityProtocol2`. -/
theorem exactMajorityProtocol1_step_to_protocol2 {C D : Multiset MajorityState2}
    (h : exactMajorityProtocol1.Step C D) : exactMajorityProtocol2.Step C D := by
  rw [PopulationProtocol.step_iff] at h ⊢
  rcases h with ⟨p, q, p', q', htr, R, hC, hD⟩
  exact ⟨p, q, p', q', Set.mem_union_left _ htr, R, hC, hD⟩

/-- Every reachability chain of `exactMajorityProtocol1` lifts to `exactMajorityProtocol2`. -/
theorem exactMajorityProtocol1_reachable_to_protocol2 {C D : Multiset MajorityState2}
    (h : exactMajorityProtocol1.Reachable C D) : exactMajorityProtocol2.Reachable C D := by
  rw [PopulationProtocol.reachable_def] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (exactMajorityProtocol1_step_to_protocol2 hs)

private theorem protocol2_step_diff2 {C D : Multiset MajorityState2}
    (hstep : exactMajorityProtocol2.Step C D) : diff2 D = diff2 C := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, rfl, rfl⟩
  rw [diff2_add, diff2_add]; rw [exactMajorityProtocol2_mem_trans_iff] at htr
  rcases htr with h | h | h | h | h | h <;> cases h <;> simp [diff2, Multiset.insert_eq_cons]

private theorem protocol2_step_hasPnOrAy {C D : Multiset MajorityState2}
    (hstep : exactMajorityProtocol2.Step C D) : 0 < D.count .pn ∨ 0 < D.count .ay := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, _, rfl⟩
  rw [exactMajorityProtocol2_mem_trans_iff] at htr
  rcases htr with h | h | h | h | h | h <;> cases h <;> simp

private def target2 (C₀ : Multiset MajorityState2) : Set (Multiset MajorityState2) :=
  if C₀.count .an < C₀.count .ay then {C | C ≠ 0 ∧ ∀ q ∈ C, q = .ay ∨ q = .py}
  else if C₀.count .ay = C₀.count .an then {C | C ≠ 0 ∧ ∀ q ∈ C, q = .pn}
  else {C | C ≠ 0 ∧ ∀ q ∈ C, q = .an ∨ q = .pn}

private theorem target2_step_closed (C₀ : Multiset MajorityState2)
    {C : Multiset MajorityState2} (hC : C ∈ target2 C₀)
    {D : Multiset MajorityState2} (hstep : exactMajorityProtocol2.Step C D) :
    D ∈ target2 C₀ := by
  by_cases hmaj : C₀.count .an < C₀.count .ay
  · simp only [target2, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC ⊢
    refine support_step_closed {q | q = .ay ∨ q = .py} (fun p q p' q' htr hp hq ↦ ?_) hC.2 hstep
    rw [exactMajorityProtocol2_mem_trans_iff] at htr
    rcases htr with h | h | h | h | h | h <;> cases h <;> simp_all
  · by_cases htie : C₀.count .ay = C₀.count .an
    · simp only [target2, hmaj, ↓reduceIte] at hC ⊢
      simp only [htie, ↓reduceIte, Set.mem_ofPred_eq] at hC ⊢
      refine support_step_closed {q | q = .pn} (fun p q p' q' htr hp hq ↦ ?_) hC.2 hstep
      rw [exactMajorityProtocol2_mem_trans_iff] at htr
      rcases htr with h | h | h | h | h | h <;> cases h <;> simp_all
    · simp only [target2, hmaj, ↓reduceIte] at hC ⊢
      simp only [htie, ↓reduceIte, Set.mem_ofPred_eq] at hC ⊢
      refine support_step_closed {q | q = .an ∨ q = .pn} (fun p q p' q' htr hp hq ↦ ?_) hC.2 hstep
      rw [exactMajorityProtocol2_mem_trans_iff] at htr
      rcases htr with h | h | h | h | h | h <;> cases h <;> simp_all

private theorem target2_hasOutcome (C₀ : Multiset MajorityState2)
    {C : Multiset MajorityState2} (hC : C ∈ target2 C₀) :
    exactMajorityProtocol2.HasOutcome C (exactMajorityPred2 C₀) := by
  rw [PopulationProtocol.hasOutcome_iff]
  by_cases hmaj : C₀.count .an < C₀.count .ay
  · simp only [target2, hmaj, ↓reduceIte, Set.mem_ofPred_eq] at hC
    exact ⟨hC.1, fun q hq ↦ by rcases hC.2 q hq with rfl | rfl <;> simp [hmaj]⟩
  · by_cases htie : C₀.count .ay = C₀.count .an
    · simp only [target2, hmaj, ↓reduceIte] at hC
      simp only [htie, ↓reduceIte, Set.mem_ofPred_eq] at hC
      exact ⟨hC.1, fun q hq ↦ by rw [hC.2 q hq]; simp [hmaj]⟩
    · simp only [target2, hmaj, ↓reduceIte] at hC
      simp only [htie, ↓reduceIte, Set.mem_ofPred_eq] at hC
      exact ⟨hC.1, fun q hq ↦ by rcases hC.2 q hq with rfl | rfl <;> simp [hmaj]⟩

private theorem protocol2_tie_reachable {C₀ C : Multiset MajorityState2}
    (hC₀ : C₀ ≠ 0) (hinit : ∀ q ∈ C₀, q ∈ exactMajorityProtocol2.initStates)
    (htie : C₀.count .ay = C₀.count .an) (hreach : exactMajorityProtocol2.Reachable C₀ C) :
    ∃ D ∈ target2 C₀, exactMajorityProtocol2.Reachable C D := by
  have hC₀_pos : 0 < C₀.count .pn ∨ 0 < C₀.count .ay := by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hC₀
    have hqi := hinit q hq
    simp only [exactMajorityProtocol2_initStates, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hqi
    rcases hqi with rfl | rfl
    · exact Or.inr (Multiset.count_pos.mpr hq)
    · have han0 : 0 < C₀.count .an := Multiset.count_pos.mpr hq; exact Or.inr (by omega)
  have htr_cancel : ((.ay, .an), (.pn, .pn)) ∈ exactMajorityProtocol2.trans :=
    (exactMajorityProtocol2_mem_trans_iff .ay .an .pn .pn).mpr (Or.inl rfl)
  obtain ⟨C₁, hCC₁, _⟩ := reachable_cancel_pair exactMajorityProtocol2 .ay .an .pn .pn
    (by decide) (by decide) (by decide) htr_cancel (C.count .ay) C rfl
  have hdiff1 := reachable_const protocol2_step_diff2 (hreach.trans hCC₁)
  have hay1 : C₁.count .ay = 0 := by simp only [diff2] at hdiff1; omega
  have han1 : C₁.count .an = 0 := by simp only [diff2] at hdiff1; omega
  have hinv1 := reachable_preserve (fun hs _ ↦ protocol2_step_hasPnOrAy hs)
    (hreach.trans hCC₁) hC₀_pos
  have hpn1 : 0 < C₁.count .pn := by omega
  have htr_cat : ((.pn, .py), (.pn, .pn)) ∈ exactMajorityProtocol2.trans :=
    (exactMajorityProtocol2_mem_trans_iff .pn .py .pn .pn).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  obtain ⟨D, hC₁D, hDpy, hDpn, hDx⟩ := reachable_drain_by_catalyst exactMajorityProtocol2
    .pn .py .pn (by decide) (by decide)
    (fun X ha hb ↦ step_rewrite_ne exactMajorityProtocol2 htr_cat (by decide) ha hb)
    (C₁.count .py) C₁ rfl hpn1
  have hDay : D.count .ay = 0 := by rw [hDx .ay (by decide) (by decide) (by decide)]; exact hay1
  have hDan : D.count .an = 0 := by rw [hDx .an (by decide) (by decide) (by decide)]; exact han1
  have hnotmaj : ¬ C₀.count .an < C₀.count .ay := by omega
  refine ⟨D, ?_, hCC₁.trans hC₁D⟩
  simp only [target2, hnotmaj, ↓reduceIte]; simp only [htie, ↓reduceIte, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by simp [h] at hDpn, fun q hq ↦ ?_⟩
  cases q <;> first | rfl | exact absurd (Multiset.count_pos.mpr hq) (by omega)

private theorem protocol2_reachable_target (C₀ : Multiset MajorityState2)
    (hC₀ : C₀ ≠ 0) (hinit : ∀ q ∈ C₀, q ∈ exactMajorityProtocol2.initStates)
    (C : Multiset MajorityState2) (hreach : exactMajorityProtocol2.Reachable C₀ C) :
    ∃ D ∈ target2 C₀, exactMajorityProtocol2.Reachable C D := by
  have htr_cancel : ((.ay, .an), (.pn, .pn)) ∈ exactMajorityProtocol2.trans :=
    (exactMajorityProtocol2_mem_trans_iff .ay .an .pn .pn).mpr (Or.inl rfl)
  rcases lt_trichotomy (C₀.count .ay) (C₀.count .an) with hlt | heq | hgt
  · have htr_cat2 : ((.an, .py), (.an, .pn)) ∈ exactMajorityProtocol2.trans :=
      (exactMajorityProtocol2_mem_trans_iff .an .py .an .pn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨D, hD, hCD⟩ := strict_maj_reachable_gen exactMajorityProtocol2 .an .ay .pn .py
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)
      (fun x ↦ by cases x <;> simp) protocol2_step_diff2 htr_cancel htr_cat2
      (fun X hX ↦ by simp only [diff2] at hX; omega) hreach
    have hnotmaj : ¬ C₀.count .an < C₀.count .ay := by omega
    have hne : C₀.count .ay ≠ C₀.count .an := by omega
    refine ⟨D, ?_, hCD⟩; simp only [target2, hnotmaj, ↓reduceIte]; simpa [hne] using hD
  · exact protocol2_tie_reachable hC₀ hinit heq hreach
  · have htr_cat1 : ((.ay, .pn), (.ay, .py)) ∈ exactMajorityProtocol2.trans :=
      (exactMajorityProtocol2_mem_trans_iff .ay .pn .ay .py).mpr (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨D, hD, hCD⟩ := strict_maj_reachable_gen exactMajorityProtocol2 .ay .an .py .pn
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
      (fun x ↦ by cases x <;> simp) protocol2_step_diff2 htr_cancel htr_cat1
      (fun X hX ↦ by simp only [diff2] at hX; omega) hreach
    exact ⟨D, by simpa [target2, hgt] using hD, hCD⟩

/-- **Protocol 2 Correctness**: `Papers.arxiv_2601_07619.exactMajorityProtocol2` stably computes
`Papers.arxiv_2601_07619.exactMajorityPred2` on all nonempty configurations supported in
`{.ay, .an}`. -/
theorem exactMajorityProtocol2_computes :
    exactMajorityProtocol2.Computes exactMajorityPred2 :=
  PopulationProtocol.computes_of_invariant_target exactMajorityProtocol2 exactMajorityPred2 target2
    (fun C₀ _ _ _ hC _ hstep ↦ target2_step_closed C₀ hC hstep)
    (fun C₀ hC₀ hinit C hreach ↦ protocol2_reachable_target C₀ hC₀ hinit C hreach)
    (fun C₀ _ _ _ hC ↦ target2_hasOutcome C₀ hC)

/-- **Protocol 2 Tie Resolution**: on any nonempty tie configuration `C₀` supported in `{.ay, .an}`
with `C₀.count .ay = C₀.count .an`, every fair execution of `exactMajorityProtocol2` eventually
reaches and remains at `Multiset.replicate C₀.card .pn`. -/
theorem exactMajorityProtocol2_tie_all_pn
    (C₀ : Multiset MajorityState2) (hC₀ : C₀ ≠ 0)
    (hinit : ∀ q ∈ C₀, q ∈ exactMajorityProtocol2.initStates)
    (htie : C₀.count .ay = C₀.count .an)
    (exec : ℕ → Multiset MajorityState2) (hexec₀ : exec 0 = C₀)
    (hexec : exactMajorityProtocol2.IsExecution exec)
    (hfair : exactMajorityProtocol2.IsFair exec) :
    ∃ k : ℕ, ∀ m ≥ k, exec m = Multiset.replicate C₀.card .pn := by
  obtain ⟨k, hk⟩ := PopulationProtocol.exists_mem_of_isFair_of_invariant_of_reachable
    exactMajorityProtocol2 (target2 C₀) C₀ exec
    (fun _ hC _ hstep ↦ target2_step_closed C₀ hC hstep)
    (fun C hreach ↦ protocol2_reachable_target C₀ hC₀ hinit C hreach)
    hexec₀ hexec hfair
  refine ⟨k, fun m hm ↦ ?_⟩
  have hmem := hk m hm
  have hnotmaj : ¬ C₀.count .an < C₀.count .ay := by omega
  simp only [target2, hnotmaj, ↓reduceIte] at hmem
  simp only [htie, ↓reduceIte, Set.mem_ofPred_eq] at hmem
  have hcard : (exec m).card = C₀.card := hexec₀ ▸ hexec.card_eq m
  rw [← hcard]; exact Multiset.eq_replicate_card.mpr hmem.2

end Protocol2

section Protocol3

/-- Six-state Exact Majority Protocol 3 over `MajorityState3` with initial states `{.ay, .an}`,
active-active cancellation/tie rules, active-over-passive rules, and binary output `true` on
`{.ay, .py}`, `false` on `{.an, .pn, .at, .pt}`. -/
@[expose] def exactMajorityProtocol3 : PopulationProtocol MajorityState3 where
  initStates := {.ay, .an}
  trans :=
    {r | r = ((.ay, .at), (.ay, .py)) ∨ r = ((.ay, .an), (.at, .pt)) ∨
      r = ((.at, .an), (.an, .pn)) ∨ r = ((.at, .at), (.at, .pt)) ∨
      ∃ a p : MajorityState3, (a = .ay ∨ a = .at ∨ a = .an) ∧ (p = .py ∨ p = .pt ∨ p = .pn) ∧
        r = ((a, p), (a, if a = .ay then .py else if a = .at then .pt else .pn))}
  out := fun q ↦ decide (q = .ay ∨ q = .py)

/-- Initial states of `Papers.arxiv_2601_07619.exactMajorityProtocol3`. -/
@[simp, grind =]
theorem exactMajorityProtocol3_initStates : exactMajorityProtocol3.initStates = {.ay, .an} := rfl

/-- Transition relation definition of `Papers.arxiv_2601_07619.exactMajorityProtocol3`. -/
theorem exactMajorityProtocol3_trans_def :
    exactMajorityProtocol3.trans =
      {r | r = ((.ay, .at), (.ay, .py)) ∨ r = ((.ay, .an), (.at, .pt)) ∨
        r = ((.at, .an), (.an, .pn)) ∨ r = ((.at, .at), (.at, .pt)) ∨
        ∃ a p : MajorityState3, (a = .ay ∨ a = .at ∨ a = .an) ∧ (p = .py ∨ p = .pt ∨ p = .pn) ∧
          r = ((a, p), (a, if a = .ay then .py else if a = .at then .pt else .pn))} := rfl

/-- Output map of `Papers.arxiv_2601_07619.exactMajorityProtocol3`. -/
@[simp, grind =]
theorem exactMajorityProtocol3_out (q : MajorityState3) :
    exactMajorityProtocol3.out q = decide (q = .ay ∨ q = .py) := rfl

/-- Characterization of rule membership in
`Papers.arxiv_2601_07619.exactMajorityProtocol3.trans`. -/
theorem exactMajorityProtocol3_mem_trans_iff (p q p' q' : MajorityState3) :
    ((p, q), (p', q')) ∈ exactMajorityProtocol3.trans ↔
      ((p, q), (p', q')) = ((.ay, .at), (.ay, .py)) ∨
      ((p, q), (p', q')) = ((.ay, .an), (.at, .pt)) ∨
      ((p, q), (p', q')) = ((.at, .an), (.an, .pn)) ∨
      ((p, q), (p', q')) = ((.at, .at), (.at, .pt)) ∨
      ((p = .ay ∨ p = .at ∨ p = .an) ∧ (q = .py ∨ q = .pt ∨ q = .pn) ∧
       p' = p ∧ q' = (if p = .ay then .py else if p = .at then .pt else .pn)) := by
  rw [exactMajorityProtocol3_trans_def]; simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro (h | h | h | h | ⟨a, b, ha, hb, ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, rfl, rfl⟩)))
  · rintro (h | h | h | h | ⟨hp, hq, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hp, hq, ⟨rfl, rfl⟩, rfl, rfl⟩)))

private def diff3 (C : Multiset MajorityState3) : ℤ := (C.count .ay : ℤ) - C.count .an

private def activeCount3 (C : Multiset MajorityState3) : ℕ :=
  C.count .ay + C.count .at + C.count .an

private theorem diff3_add (C D : Multiset MajorityState3) : diff3 (C + D) = diff3 C + diff3 D := by
  simp only [diff3, Multiset.count_add, Nat.cast_add]; omega

private theorem protocol3_step_diff3 {C D : Multiset MajorityState3}
    (hstep : exactMajorityProtocol3.Step C D) : diff3 D = diff3 C := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, rfl, rfl⟩
  rw [diff3_add, diff3_add]; rw [exactMajorityProtocol3_mem_trans_iff] at htr
  rcases htr with h | h | h | h | ⟨hp, hq, rfl, rfl⟩
  · cases h; simp [diff3, Multiset.insert_eq_cons]
  · cases h; simp [diff3, Multiset.insert_eq_cons]
  · cases h; simp [diff3, Multiset.insert_eq_cons]
  · cases h; simp [diff3, Multiset.insert_eq_cons]
  · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      simp [diff3, Multiset.insert_eq_cons]

private theorem protocol3_step_activePos {C D : Multiset MajorityState3}
    (hstep : exactMajorityProtocol3.Step C D) : 0 < activeCount3 D := by
  rw [PopulationProtocol.step_iff] at hstep
  rcases hstep with ⟨p, q, p', q', htr, R, _, rfl⟩
  rw [exactMajorityProtocol3_mem_trans_iff] at htr
  rcases htr with h | h | h | h | ⟨hp, hq, rfl, rfl⟩
  · cases h; simp [activeCount3]
  · cases h; simp [activeCount3]
  · cases h; simp [activeCount3]
  · cases h; simp [activeCount3]
  · rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp [activeCount3]

private theorem protocol3_drain_at_to_one :
    ∀ n : ℕ, ∀ C : Multiset MajorityState3,
      C.count .at = n + 1 → C.count .ay = 0 → C.count .an = 0 →
      ∃ D : Multiset MajorityState3, exactMajorityProtocol3.Reachable C D ∧
        D.count .at = 1 ∧ D.count .ay = 0 ∧ D.count .an = 0
  | 0, C, hat, hay, han => ⟨C, PopulationProtocol.Reachable.refl _ _, hat, hay, han⟩
  | k + 1, C, hat, hay, han => by
    have htr : ((.at, .at), (.at, .pt)) ∈ exactMajorityProtocol3.trans :=
      (exactMajorityProtocol3_mem_trans_iff .at .at .at .pt).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hle : ({.at, .at} : Multiset MajorityState3) ≤ C := Multiset.le_iff_count.mpr fun x ↦ by
      rw [count_pair]; by_cases hx : x = .at
      · subst hx; simp; omega
      · simp [hx]
    have hstep : exactMajorityProtocol3.Step C ((C - {.at, .at}) + {.at, .pt}) :=
      (PopulationProtocol.step_iff_sub exactMajorityProtocol3 C _).mpr
        ⟨.at, .at, .at, .pt, htr, hle, rfl⟩
    let C' := (C - {.at, .at}) + {.at, .pt}
    have hat' : C'.count .at = k + 1 := by rw [count_sub_add_pair]; simp [hat]
    have hay' : C'.count .ay = 0 := by rw [count_sub_add_pair]; simp [hay]
    have han' : C'.count .an = 0 := by rw [count_sub_add_pair]; simp [han]
    obtain ⟨D, hCD, hDat, hDay, hDan⟩ := protocol3_drain_at_to_one k C' hat' hay' han'
    exact ⟨D, hstep.reachable.trans hCD, hDat, hDay, hDan⟩

private def target3 (C₀ : Multiset MajorityState3) : Set (Multiset MajorityState3) :=
  {C | C ≠ 0 ∧
    (C₀.count .an < C₀.count .ay → ∀ q ∈ C, q = .ay ∨ q = .py) ∧
    (C₀.count .ay < C₀.count .an → ∀ q ∈ C, q = .an ∨ q = .pn) ∧
    (C₀.count .ay = C₀.count .an → ∀ q ∈ C, q = .at ∨ q = .pt)}

private theorem target3_step_closed (C₀ : Multiset MajorityState3)
    {C : Multiset MajorityState3} (hC : C ∈ target3 C₀)
    {D : Multiset MajorityState3} (hstep : exactMajorityProtocol3.Step C D) :
    D ∈ target3 C₀ := by
  have hDne : D ≠ 0 := by
    rw [PopulationProtocol.step_iff] at hstep; rcases hstep with ⟨_, _, _, _, _, R, _, rfl⟩; simp
  refine ⟨hDne,
    fun hlt ↦ (support_step_closed {q | q = .ay ∨ q = .py} (fun p q p' q' htr hp hq ↦ ?_)
      (hC.2.1 hlt) hstep).2,
    fun hlt ↦ (support_step_closed {q | q = .an ∨ q = .pn} (fun p q p' q' htr hp hq ↦ ?_)
      (hC.2.2.1 hlt) hstep).2,
    fun heq ↦ (support_step_closed {q | q = .at ∨ q = .pt} (fun p q p' q' htr hp hq ↦ ?_)
      (hC.2.2.2 heq) hstep).2⟩
  all_goals
    rw [exactMajorityProtocol3_mem_trans_iff] at htr
    rcases htr with h | h | h | h | ⟨hp', hq', rfl, rfl⟩
    · cases h; simp_all
    · cases h; simp_all
    · cases h; simp_all
    · cases h; simp_all
    · rcases hp' with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> simp_all

private theorem target3_hasOutcome (C₀ : Multiset MajorityState3)
    {C : Multiset MajorityState3} (hC : C ∈ target3 C₀) :
    exactMajorityProtocol3.HasOutcome C (exactMajorityPred3 C₀) := by
  rw [PopulationProtocol.hasOutcome_iff]; refine ⟨hC.1, fun q hq ↦ ?_⟩
  rcases lt_trichotomy (C₀.count .ay) (C₀.count .an) with hlt | heq | hgt
  · have hnot : ¬ C₀.count .an < C₀.count .ay := by omega
    rcases hC.2.2.1 hlt q hq with rfl | rfl <;> simp [hnot]
  · have hnot : ¬ C₀.count .an < C₀.count .ay := by omega
    rcases hC.2.2.2 heq q hq with rfl | rfl <;> simp [hnot]
  · rcases hC.2.1 hgt q hq with rfl | rfl <;> simp [hgt]

private theorem protocol3_drain_two_passive (a p₁ p₂ d b₁ b₂ : MajorityState3)
    (hne1 : a ≠ p₁ ∧ p₁ ≠ d ∧ a ≠ p₂ ∧ p₂ ≠ d ∧ p₁ ≠ a ∧ p₂ ≠ p₁)
    (hne2 : b₁ ∉ [a, p₁, p₂, d] ∧ b₂ ∉ [a, p₁, p₂, d])
    (hsub : ∀ x : MajorityState3, x = a ∨ x = d ∨ x = p₁ ∨ x = p₂ ∨ x = b₁ ∨ x = b₂)
    (htr1 : ((a, p₁), (a, d)) ∈ exactMajorityProtocol3.trans)
    (htr2 : ((a, p₂), (a, d)) ∈ exactMajorityProtocol3.trans)
    (C : Multiset MajorityState3) (ha : 0 < C.count a)
    (hb1 : C.count b₁ = 0) (hb2 : C.count b₂ = 0) :
    ∃ D : Multiset MajorityState3, exactMajorityProtocol3.Reachable C D ∧
      D ≠ 0 ∧ ∀ q ∈ D, q = a ∨ q = d := by
  rcases hne1 with ⟨hap1, hp1d, hap2, hp2d, hp1a, hp21⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne2
  rcases hne2 with ⟨⟨hb1a, hb1p1, hb1p2, hb1d⟩, ⟨hb2a, hb2p1, hb2p2, hb2d⟩⟩
  obtain ⟨C₁, hCC₁, hp1, ha1, hC₁x⟩ := reachable_drain_by_catalyst exactMajorityProtocol3
    a p₁ d hap1 hp1d (fun X hXa hXb ↦ step_rewrite_ne exactMajorityProtocol3 htr1 hap1 hXa hXb)
    (C.count p₁) C rfl ha
  obtain ⟨D, hC₁D, hp2, ha2, hDx⟩ := reachable_drain_by_catalyst exactMajorityProtocol3
    a p₂ d hap2 hp2d (fun X hXa hXb ↦ step_rewrite_ne exactMajorityProtocol3 htr2 hap2 hXa hXb)
    (C₁.count p₂) C₁ rfl ha1
  have hDp1 : D.count p₁ = 0 := by rw [hDx p₁ hp1a hp21.symm hp1d]; exact hp1
  have hDb1 : D.count b₁ = 0 := by
    rw [hDx b₁ hb1a hb1p2 hb1d, hC₁x b₁ hb1a hb1p1 hb1d]; exact hb1
  have hDb2 : D.count b₂ = 0 := by
    rw [hDx b₂ hb2a hb2p2 hb2d, hC₁x b₂ hb2a hb2p1 hb2d]; exact hb2
  refine ⟨D, hCC₁.trans hC₁D, fun h ↦ by simp [h] at ha2, fun q hq ↦ ?_⟩
  rcases hsub q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)
  · exact absurd (Multiset.count_pos.mpr hq) (by omega)

private theorem protocol3_mem_ap {a p : MajorityState3}
    (ha : a = .ay ∨ a = .at ∨ a = .an) (hp : p = .py ∨ p = .pt ∨ p = .pn) :
    ((a, p), (a, if a = .ay then .py else if a = .at then .pt else .pn)) ∈
      exactMajorityProtocol3.trans :=
  (exactMajorityProtocol3_mem_trans_iff a p a _).mpr
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hp, rfl, rfl⟩))))

private theorem protocol3_reachable_target (C₀ : Multiset MajorityState3)
    (hC₀ : C₀ ≠ 0) (hinit : ∀ q ∈ C₀, q ∈ exactMajorityProtocol3.initStates)
    (C : Multiset MajorityState3) (hreach : exactMajorityProtocol3.Reachable C₀ C) :
    ∃ D ∈ target3 C₀, exactMajorityProtocol3.Reachable C D := by
  have hC₀act : 0 < activeCount3 C₀ := by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hC₀
    have hqi := hinit q hq
    simp only [exactMajorityProtocol3_initStates, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hqi
    have hpos := Multiset.count_pos.mpr hq
    rcases hqi with rfl | rfl <;> simp only [activeCount3] <;> omega
  have htr_cancel : ((.ay, .an), (.at, .pt)) ∈ exactMajorityProtocol3.trans :=
    (exactMajorityProtocol3_mem_trans_iff .ay .an .at .pt).mpr (Or.inr (Or.inl rfl))
  obtain ⟨C₁, hCC₁, _⟩ := reachable_cancel_pair exactMajorityProtocol3 .ay .an .at .pt
    (by decide) (by decide) (by decide) htr_cancel (C.count .ay) C rfl
  have hdiff1 := reachable_const protocol3_step_diff3 (hreach.trans hCC₁)
  have hact1 := reachable_preserve (fun hs _ ↦ protocol3_step_activePos hs)
    (hreach.trans hCC₁) hC₀act
  rcases lt_trichotomy (C₀.count .ay) (C₀.count .an) with hlt | heq | hgt
  · have hay1 : C₁.count .ay = 0 := by simp only [diff3] at hdiff1; omega
    have han1 : 0 < C₁.count .an := by simp only [diff3] at hdiff1; omega
    have htr_at : ((.at, .an), (.an, .pn)) ∈ exactMajorityProtocol3.trans :=
      (exactMajorityProtocol3_mem_trans_iff .at .an .an .pn).mpr (Or.inr (Or.inr (Or.inl rfl)))
    obtain ⟨C₂, hC12, hC2at, hC2an, hC2x⟩ := reachable_drain_by_catalyst exactMajorityProtocol3
      .an .at .pn (by decide) (by decide)
      (fun X ha hb ↦ by
        rw [Multiset.pair_comm MajorityState3.an MajorityState3.at]
        exact step_rewrite_ne exactMajorityProtocol3 htr_at (by decide) hb ha)
      (C₁.count .at) C₁ rfl han1
    have hC2ay : C₂.count .ay = 0 := by
      rw [hC2x .ay (by decide) (by decide) (by decide)]; exact hay1
    obtain ⟨D, hC2D, hDne, hDq⟩ := protocol3_drain_two_passive .an .py .pt .pn .ay .at
      (by decide) (by decide) (fun x ↦ by cases x <;> simp)
      (protocol3_mem_ap (Or.inr (Or.inr rfl)) (Or.inl rfl))
      (protocol3_mem_ap (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))) C₂ hC2an hC2ay hC2at
    exact ⟨D, ⟨hDne, fun h _ _ ↦ by omega, fun _ ↦ hDq, fun h _ _ ↦ by omega⟩,
      hCC₁.trans (hC12.trans hC2D)⟩
  · have hay1 : C₁.count .ay = 0 := by simp only [diff3] at hdiff1; omega
    have han1 : C₁.count .an = 0 := by simp only [diff3] at hdiff1; omega
    have hat1 : 0 < C₁.count .at := by simp only [activeCount3] at hact1; omega
    obtain ⟨C₂, hC12, hC2at, hC2ay, hC2an⟩ :=
      protocol3_drain_at_to_one (C₁.count .at - 1) C₁ (by omega) hay1 han1
    obtain ⟨D, hC2D, hDne, hDq⟩ := protocol3_drain_two_passive .at .py .pn .pt .ay .an
      (by decide) (by decide) (fun x ↦ by cases x <;> simp)
      (protocol3_mem_ap (Or.inr (Or.inl rfl)) (Or.inl rfl))
      (protocol3_mem_ap (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))) C₂ (by omega) hC2ay hC2an
    exact ⟨D, ⟨hDne, fun h _ _ ↦ by omega, fun h _ _ ↦ by omega, fun _ ↦ hDq⟩,
      hCC₁.trans (hC12.trans hC2D)⟩
  · have han1 : C₁.count .an = 0 := by simp only [diff3] at hdiff1; omega
    have hay1 : 0 < C₁.count .ay := by simp only [diff3] at hdiff1; omega
    have htr_at : ((.ay, .at), (.ay, .py)) ∈ exactMajorityProtocol3.trans :=
      (exactMajorityProtocol3_mem_trans_iff .ay .at .ay .py).mpr (Or.inl rfl)
    obtain ⟨C₂, hC12, hC2at, hC2ay, hC2x⟩ := reachable_drain_by_catalyst exactMajorityProtocol3
      .ay .at .py (by decide) (by decide)
      (fun X ha hb ↦ step_rewrite_ne exactMajorityProtocol3 htr_at (by decide) ha hb)
      (C₁.count .at) C₁ rfl hay1
    have hC2an : C₂.count .an = 0 := by
      rw [hC2x .an (by decide) (by decide) (by decide)]; exact han1
    obtain ⟨D, hC2D, hDne, hDq⟩ := protocol3_drain_two_passive .ay .pt .pn .py .an .at
      (by decide) (by decide) (fun x ↦ by cases x <;> simp)
      (protocol3_mem_ap (Or.inl rfl) (Or.inr (Or.inl rfl)))
      (protocol3_mem_ap (Or.inl rfl) (Or.inr (Or.inr rfl))) C₂ hC2ay hC2an hC2at
    exact ⟨D, ⟨hDne, fun _ ↦ hDq, fun h _ _ ↦ by omega, fun h _ _ ↦ by omega⟩,
      hCC₁.trans (hC12.trans hC2D)⟩

/-- **Protocol 3 Binary Correctness**: `Papers.arxiv_2601_07619.exactMajorityProtocol3` stably
computes `Papers.arxiv_2601_07619.exactMajorityPred3` (ties evaluate to `false`, i.e., do not
attack). -/
theorem exactMajorityProtocol3_computes :
    exactMajorityProtocol3.Computes exactMajorityPred3 :=
  PopulationProtocol.computes_of_invariant_target exactMajorityProtocol3 exactMajorityPred3 target3
    (fun C₀ _ _ _ hC _ hstep ↦ target3_step_closed C₀ hC hstep)
    (fun C₀ hC₀ hinit C hreach ↦ protocol3_reachable_target C₀ hC₀ hinit C hreach)
    (fun C₀ _ _ _ hC ↦ target3_hasOutcome C₀ hC)

/-- **Protocol 3 Tri-Valued Consensus Stability**: on any fair execution from nonempty `C₀`
supported in `{.ay, .an}`, all agents settle permanently into `{.ay, .py}`, `{.an, .pn}`, or
`{.at, .pt}` according to `C₀.count .ay` vs `C₀.count .an`. -/
theorem exactMajorityProtocol3_tri_consensus
    (C₀ : Multiset MajorityState3) (hC₀ : C₀ ≠ 0)
    (hinit : ∀ q ∈ C₀, q ∈ exactMajorityProtocol3.initStates)
    (exec : ℕ → Multiset MajorityState3) (hexec₀ : exec 0 = C₀)
    (hexec : exactMajorityProtocol3.IsExecution exec)
    (hfair : exactMajorityProtocol3.IsFair exec) :
    ∃ k : ℕ, ∀ m ≥ k,
      exec m ≠ 0 ∧
      (C₀.count .an < C₀.count .ay → ∀ q ∈ exec m, q = .ay ∨ q = .py) ∧
      (C₀.count .ay < C₀.count .an → ∀ q ∈ exec m, q = .an ∨ q = .pn) ∧
      (C₀.count .ay = C₀.count .an → ∀ q ∈ exec m, q = .at ∨ q = .pt) :=
  PopulationProtocol.exists_mem_of_isFair_of_invariant_of_reachable
    exactMajorityProtocol3 (target3 C₀) C₀ exec
    (fun _ hC _ hstep ↦ target3_step_closed C₀ hC hstep)
    (fun C hreach ↦ protocol3_reachable_target C₀ hC₀ hinit C hreach)
    hexec₀ hexec hfair

end Protocol3

section IntendedDomainWitnesses

/-- **Intended-Domain Joint Witness ($N = 4$, 2 Yes / 2 No Tie)**:
On `{.ay, .ay, .an, .an}`, `exactMajorityPred2` and `exactMajorityPred3` evaluate to `false`;
Protocol 1 reaches the non-consensus terminal `{.py, .pn, .pn, .pn}` and admits an unstabilizing
fair execution; Protocol 2 rescues `{.py, .pn, .pn, .pn}` to `{.pn, .pn, .pn, .pn}` and stabilizes
every fair execution to `false`; Protocol 3 reaches `{.at, .pt, .pt, .pt}` and stabilizes every
fair execution to `false` inside `{.at, .pt}`. -/
theorem exactMajority_witness_tie_four :
    let C₂ : Multiset MajorityState2 := {.ay, .ay, .an, .an}
    let D₂ : Multiset MajorityState2 := {.py, .pn, .pn, .pn}
    let C₃ : Multiset MajorityState3 := {.ay, .ay, .an, .an}
    C₂ ≠ 0 ∧ (∀ q ∈ C₂, q ∈ exactMajorityProtocol1.initStates) ∧ C₂.card = 4 ∧
      exactMajorityPred2 C₂ = false ∧
      exactMajorityProtocol1.Reachable C₂ D₂ ∧ exactMajorityProtocol1.IsTerminal D₂ ∧
      exactMajorityProtocol1.outcome D₂ = none ∧
      (∃ exec₁ : ℕ → Multiset MajorityState2, exec₁ 0 = C₂ ∧
        exactMajorityProtocol1.IsExecution exec₁ ∧ exactMajorityProtocol1.IsFair exec₁ ∧
        ∀ (m : ℕ) (b : Bool), ¬ exactMajorityProtocol1.IsStable (exec₁ m) b) ∧
      exactMajorityProtocol2.Step D₂ {.pn, .pn, .pn, .pn} ∧
      (∃ exec₂ : ℕ → Multiset MajorityState2, exec₂ 0 = C₂ ∧
        exactMajorityProtocol2.IsExecution exec₂ ∧ exactMajorityProtocol2.IsFair exec₂) ∧
      (∀ exec₂ : ℕ → Multiset MajorityState2, exec₂ 0 = C₂ →
        exactMajorityProtocol2.IsExecution exec₂ → exactMajorityProtocol2.IsFair exec₂ →
        ∃ k : ℕ, exactMajorityProtocol2.IsStable (exec₂ k) false ∧
          ∀ m ≥ k, exec₂ m = {.pn, .pn, .pn, .pn}) ∧
      C₃ ≠ 0 ∧ (∀ q ∈ C₃, q ∈ exactMajorityProtocol3.initStates) ∧ C₃.card = 4 ∧
      exactMajorityPred3 C₃ = false ∧
      exactMajorityProtocol3.Reachable C₃ {.at, .pt, .pt, .pt} ∧
      (∃ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ ∧
        exactMajorityProtocol3.IsExecution exec₃ ∧ exactMajorityProtocol3.IsFair exec₃) ∧
      (∀ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ →
        exactMajorityProtocol3.IsExecution exec₃ → exactMajorityProtocol3.IsFair exec₃ →
        ∃ k : ℕ, exactMajorityProtocol3.IsStable (exec₃ k) false ∧
          ∀ m ≥ k, exec₃ m ≠ 0 ∧ ∀ q ∈ exec₃ m, q = .at ∨ q = .pt) := by
  let C₂ : Multiset MajorityState2 := {.ay, .ay, .an, .an}
  let D₂ : Multiset MajorityState2 := {.py, .pn, .pn, .pn}
  let C₃ : Multiset MajorityState3 := {.ay, .ay, .an, .an}
  have hC₂_eq : C₂ = Multiset.replicate 2 .ay + Multiset.replicate 2 .an :=
    Multiset.ext.mpr fun x ↦ by cases x <;> simp [C₂]
  have hD₂_eq : D₂ = {.py} + Multiset.replicate (2 * 2 - 1) .pn :=
    Multiset.ext.mpr fun x ↦ by cases x <;> simp [D₂]
  have hC₂_ne : C₂ ≠ 0 := by simp [C₂]
  have hC₂_init1 : ∀ q ∈ C₂, q ∈ exactMajorityProtocol1.initStates := fun q hq ↦ by
    simp only [C₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hC₂_pred : exactMajorityPred2 C₂ = false := by
    have h1 : C₂.count .ay = 2 := by simp [C₂]
    have h2 : C₂.count .an = 2 := by simp [C₂]
    simp [h1, h2]
  obtain ⟨h1_reach, h1_term, h1_none, _, _, _, h1_exec⟩ :=
    exactMajorityProtocol1_tie_non_consensus 2 le_rfl
  rw [← hC₂_eq] at h1_reach h1_exec; rw [← hD₂_eq] at h1_reach h1_term h1_none
  have h2_rescue : exactMajorityProtocol2.Step D₂ {.pn, .pn, .pn, .pn} :=
    step_of_counts (R := {.pn, .pn}) ((exactMajorityProtocol2_mem_trans_iff .pn .py .pn .pn).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (fun x ↦ by cases x <;> simp [D₂]) (fun x ↦ by cases x <;> simp)
  have h2_stab : ∀ exec₂ : ℕ → Multiset MajorityState2, exec₂ 0 = C₂ →
      exactMajorityProtocol2.IsExecution exec₂ → exactMajorityProtocol2.IsFair exec₂ →
      ∃ k : ℕ, exactMajorityProtocol2.IsStable (exec₂ k) false ∧
        ∀ m ≥ k, exec₂ m = {.pn, .pn, .pn, .pn} := fun exec₂ h0 hex hf ↦ by
    have hc := exactMajorityProtocol2_computes
    rw [PopulationProtocol.computes_iff, PopulationProtocol.computesOn_iff] at hc
    obtain ⟨k₁, hk₁⟩ := hc C₂ ⟨hC₂_ne, hC₂_init1⟩ exec₂ h0 hex hf
    obtain ⟨k₂, hk₂⟩ := exactMajorityProtocol2_tie_all_pn C₂ hC₂_ne hC₂_init1
      (by simp [C₂]) exec₂ h0 hex hf
    refine ⟨max k₁ k₂, ?_, fun m hm ↦ ?_⟩
    · have hst := hk₁.reachable (hex.reachable_of_le (le_max_left k₁ k₂)); rwa [hC₂_pred] at hst
    · have hm2 := hk₂ m (le_trans (le_max_right k₁ k₂) hm)
      have hcard : C₂.card = 4 := by simp [C₂]
      rw [hcard] at hm2; rw [hm2]; exact Multiset.ext.mpr fun x ↦ by cases x <;> simp
  have hC₃_ne : C₃ ≠ 0 := by simp [C₃]
  have hC₃_init : ∀ q ∈ C₃, q ∈ exactMajorityProtocol3.initStates := fun q hq ↦ by
    simp only [C₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hC₃_pred : exactMajorityPred3 C₃ = false := by
    have h1 : C₃.count .ay = 2 := by simp [C₃]
    have h2 : C₃.count .an = 2 := by simp [C₃]
    simp [h1, h2]
  have h3_reach : exactMajorityProtocol3.Reachable C₃ {.at, .pt, .pt, .pt} := by
    have hyn := (exactMajorityProtocol3_mem_trans_iff .ay .an .at .pt).mpr (Or.inr (Or.inl rfl))
    have htt := (exactMajorityProtocol3_mem_trans_iff .at .at .at .pt).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hs1 := step_of_counts (P := exactMajorityProtocol3) (C := C₃) (D := {.ay, .an, .at, .pt})
      (R := {.ay, .an}) hyn (fun x ↦ by cases x <;> simp [C₃]) (fun x ↦ by cases x <;> simp)
    have hs2 := step_of_counts (P := exactMajorityProtocol3) (C := {.ay, .an, .at, .pt})
      (D := {.at, .at, .pt, .pt}) (R := {.at, .pt}) hyn
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    have hs3 := step_of_counts (P := exactMajorityProtocol3) (C := {.at, .at, .pt, .pt})
      (D := {.at, .pt, .pt, .pt}) (R := {.pt, .pt}) htt
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    exact hs1.reachable.trans (hs2.reachable.trans hs3.reachable)
  have h3_stab : ∀ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ →
      exactMajorityProtocol3.IsExecution exec₃ → exactMajorityProtocol3.IsFair exec₃ →
      ∃ k : ℕ, exactMajorityProtocol3.IsStable (exec₃ k) false ∧
        ∀ m ≥ k, exec₃ m ≠ 0 ∧ ∀ q ∈ exec₃ m, q = .at ∨ q = .pt := fun exec₃ h0 hex hf ↦ by
    have hc := exactMajorityProtocol3_computes
    rw [PopulationProtocol.computes_iff, PopulationProtocol.computesOn_iff] at hc
    obtain ⟨k₁, hk₁⟩ := hc C₃ ⟨hC₃_ne, hC₃_init⟩ exec₃ h0 hex hf
    obtain ⟨k₂, hk₂⟩ := exactMajorityProtocol3_tri_consensus C₃ hC₃_ne hC₃_init exec₃ h0 hex hf
    refine ⟨max k₁ k₂, ?_, fun m hm ↦ ?_⟩
    · have hst := hk₁.reachable (hex.reachable_of_le (le_max_left k₁ k₂)); rwa [hC₃_pred] at hst
    · obtain ⟨hne, _, _, htri⟩ := hk₂ m (le_trans (le_max_right k₁ k₂) hm)
      exact ⟨hne, htri (by simp [C₃])⟩
  exact ⟨hC₂_ne, hC₂_init1, by simp, hC₂_pred, h1_reach, h1_term, h1_none, h1_exec,
    h2_rescue, PopulationProtocol.exists_isFair_isExecution_of_finite exactMajorityProtocol2 C₂,
    h2_stab, hC₃_ne, hC₃_init, by simp, hC₃_pred, h3_reach,
    PopulationProtocol.exists_isFair_isExecution_of_finite exactMajorityProtocol3 C₃, h3_stab⟩

/-- **Intended-Domain Joint Witness ($N = 3$, 2 Yes / 1 No Strict Majority)**:
On `{.ay, .ay, .an}`, `exactMajorityPred2` and `exactMajorityPred3` evaluate to `true`; Protocols
1, 2, and 3 all admit fair executions, reach `{.ay, .py, .py}`, and stabilize on every fair
execution to `true` (and Protocol 3 settles permanently into `{.ay, .py}`). -/
theorem exactMajority_witness_maj_three :
    let C₂ : Multiset MajorityState2 := {.ay, .ay, .an}
    let C₃ : Multiset MajorityState3 := {.ay, .ay, .an}
    C₂ ≠ 0 ∧ (∀ q ∈ C₂, q ∈ exactMajorityProtocol1.initStates) ∧ C₂.card = 3 ∧
      exactMajorityPred2 C₂ = true ∧
      exactMajorityProtocol1.Reachable C₂ {.ay, .py, .py} ∧
      exactMajorityProtocol2.Reachable C₂ {.ay, .py, .py} ∧
      (∃ exec₁ : ℕ → Multiset MajorityState2, exec₁ 0 = C₂ ∧
        exactMajorityProtocol1.IsExecution exec₁ ∧ exactMajorityProtocol1.IsFair exec₁) ∧
      (∀ exec₁ : ℕ → Multiset MajorityState2, exec₁ 0 = C₂ →
        exactMajorityProtocol1.IsExecution exec₁ → exactMajorityProtocol1.IsFair exec₁ →
        ∃ k : ℕ, exactMajorityProtocol1.IsStable (exec₁ k) true) ∧
      (∀ exec₂ : ℕ → Multiset MajorityState2, exec₂ 0 = C₂ →
        exactMajorityProtocol2.IsExecution exec₂ → exactMajorityProtocol2.IsFair exec₂ →
        ∃ k : ℕ, exactMajorityProtocol2.IsStable (exec₂ k) true) ∧
      C₃ ≠ 0 ∧ (∀ q ∈ C₃, q ∈ exactMajorityProtocol3.initStates) ∧ C₃.card = 3 ∧
      exactMajorityPred3 C₃ = true ∧
      exactMajorityProtocol3.Reachable C₃ {.ay, .py, .py} ∧
      (∃ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ ∧
        exactMajorityProtocol3.IsExecution exec₃ ∧ exactMajorityProtocol3.IsFair exec₃) ∧
      (∀ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ →
        exactMajorityProtocol3.IsExecution exec₃ → exactMajorityProtocol3.IsFair exec₃ →
        ∃ k : ℕ, exactMajorityProtocol3.IsStable (exec₃ k) true ∧
          ∀ m ≥ k, exec₃ m ≠ 0 ∧ ∀ q ∈ exec₃ m, q = .ay ∨ q = .py) := by
  let C₂ : Multiset MajorityState2 := {.ay, .ay, .an}
  let C₃ : Multiset MajorityState3 := {.ay, .ay, .an}
  have hC₂_ne : C₂ ≠ 0 := by simp [C₂]
  have hC₂_init1 : ∀ q ∈ C₂, q ∈ exactMajorityProtocol1.initStates := fun q hq ↦ by
    simp only [C₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hC₂_pred : exactMajorityPred2 C₂ = true := by
    have h1 : C₂.count .ay = 2 := by simp [C₂]
    have h2 : C₂.count .an = 1 := by simp [C₂]
    simp [h1, h2]
  have h1_reach : exactMajorityProtocol1.Reachable C₂ {.ay, .py, .py} := by
    have htr2 : ((.ay, .pn), (.ay, .py)) ∈ exactMajorityProtocol1.trans :=
      (exactMajorityProtocol1_mem_trans_iff .ay .pn .ay .py).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hs1 := step_of_counts (P := exactMajorityProtocol1) (C := C₂) (D := {.ay, .pn, .pn})
      (R := {.ay}) protocol1_tie_one_step_mem
      (fun x ↦ by cases x <;> simp [C₂]) (fun x ↦ by cases x <;> simp)
    have hs2 := step_of_counts (P := exactMajorityProtocol1) (C := {.ay, .pn, .pn})
      (D := {.ay, .py, .pn}) (R := {.pn}) htr2
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    have hs3 := step_of_counts (P := exactMajorityProtocol1) (C := {.ay, .py, .pn})
      (D := {.ay, .py, .py}) (R := {.py}) htr2
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    exact hs1.reachable.trans (hs2.reachable.trans hs3.reachable)
  have h1_stab : ∀ exec₁ : ℕ → Multiset MajorityState2, exec₁ 0 = C₂ →
      exactMajorityProtocol1.IsExecution exec₁ → exactMajorityProtocol1.IsFair exec₁ →
      ∃ k : ℕ, exactMajorityProtocol1.IsStable (exec₁ k) true := fun exec₁ h0 hex hf ↦ by
    have hc := exactMajorityProtocol1_computesOn_ne; rw [PopulationProtocol.computesOn_iff] at hc
    have hst := hc C₂ ⟨hC₂_ne, hC₂_init1, by simp [C₂]⟩ exec₁ h0 hex hf; rwa [hC₂_pred] at hst
  have h2_stab : ∀ exec₂ : ℕ → Multiset MajorityState2, exec₂ 0 = C₂ →
      exactMajorityProtocol2.IsExecution exec₂ → exactMajorityProtocol2.IsFair exec₂ →
      ∃ k : ℕ, exactMajorityProtocol2.IsStable (exec₂ k) true := fun exec₂ h0 hex hf ↦ by
    have hc := exactMajorityProtocol2_computes
    rw [PopulationProtocol.computes_iff, PopulationProtocol.computesOn_iff] at hc
    have hst := hc C₂ ⟨hC₂_ne, hC₂_init1⟩ exec₂ h0 hex hf; rwa [hC₂_pred] at hst
  have hC₃_ne : C₃ ≠ 0 := by simp [C₃]
  have hC₃_init : ∀ q ∈ C₃, q ∈ exactMajorityProtocol3.initStates := fun q hq ↦ by
    simp only [C₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp
  have hC₃_pred : exactMajorityPred3 C₃ = true := by
    have h1 : C₃.count .ay = 2 := by simp [C₃]
    have h2 : C₃.count .an = 1 := by simp [C₃]
    simp [h1, h2]
  have h3_reach : exactMajorityProtocol3.Reachable C₃ {.ay, .py, .py} := by
    have hyn := (exactMajorityProtocol3_mem_trans_iff .ay .an .at .pt).mpr (Or.inr (Or.inl rfl))
    have hyt := (exactMajorityProtocol3_mem_trans_iff .ay .at .ay .py).mpr (Or.inl rfl)
    have hyp := protocol3_mem_ap (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hs1 := step_of_counts (P := exactMajorityProtocol3) (C := C₃) (D := {.ay, .at, .pt})
      (R := {.ay}) hyn (fun x ↦ by cases x <;> simp [C₃]) (fun x ↦ by cases x <;> simp)
    have hs2 := step_of_counts (P := exactMajorityProtocol3) (C := {.ay, .at, .pt})
      (D := {.ay, .py, .pt}) (R := {.pt}) hyt
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    have hs3 := step_of_counts (P := exactMajorityProtocol3) (C := {.ay, .py, .pt})
      (D := {.ay, .py, .py}) (R := {.py}) hyp
      (fun x ↦ by cases x <;> simp) (fun x ↦ by cases x <;> simp)
    exact hs1.reachable.trans (hs2.reachable.trans hs3.reachable)
  have h3_stab : ∀ exec₃ : ℕ → Multiset MajorityState3, exec₃ 0 = C₃ →
      exactMajorityProtocol3.IsExecution exec₃ → exactMajorityProtocol3.IsFair exec₃ →
      ∃ k : ℕ, exactMajorityProtocol3.IsStable (exec₃ k) true ∧
        ∀ m ≥ k, exec₃ m ≠ 0 ∧ ∀ q ∈ exec₃ m, q = .ay ∨ q = .py := fun exec₃ h0 hex hf ↦ by
    have hc := exactMajorityProtocol3_computes
    rw [PopulationProtocol.computes_iff, PopulationProtocol.computesOn_iff] at hc
    obtain ⟨k₁, hk₁⟩ := hc C₃ ⟨hC₃_ne, hC₃_init⟩ exec₃ h0 hex hf
    obtain ⟨k₂, hk₂⟩ := exactMajorityProtocol3_tri_consensus C₃ hC₃_ne hC₃_init exec₃ h0 hex hf
    refine ⟨max k₁ k₂, ?_, fun m hm ↦ ?_⟩
    · have hst := hk₁.reachable (hex.reachable_of_le (le_max_left k₁ k₂)); rwa [hC₃_pred] at hst
    · obtain ⟨hne, htri, _, _⟩ := hk₂ m (le_trans (le_max_right k₁ k₂) hm)
      have hlt : C₃.count .an < C₃.count .ay := by
        have h1 : C₃.count .ay = 2 := by simp [C₃]
        have h2 : C₃.count .an = 1 := by simp [C₃]
        omega
      exact ⟨hne, htri hlt⟩
  exact ⟨hC₂_ne, hC₂_init1, by simp, hC₂_pred, h1_reach,
    exactMajorityProtocol1_reachable_to_protocol2 h1_reach,
    PopulationProtocol.exists_isFair_isExecution_of_finite exactMajorityProtocol1 C₂,
    h1_stab, h2_stab, hC₃_ne, hC₃_init, by simp, hC₃_pred, h3_reach,
    PopulationProtocol.exists_isFair_isExecution_of_finite exactMajorityProtocol3 C₃, h3_stab⟩

end IntendedDomainWitnesses

end Papers.arxiv_2601_07619

end
