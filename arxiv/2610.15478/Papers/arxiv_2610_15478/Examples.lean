module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.TimedAutomata
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Running Examples (Examples 1–3)

This module formalizes Examples 1, 2, and 3 (`figure:example-TA`, `exa:strategy`,
`exa:strategy-weak`) of `arXiv:2610.15478`:

- `exampleConcreteTA` and `exampleTA`: the 3-location, 1-clock, 2-action controllable TA of
  Figure 1 (`ET-opacity.tex:922-1004`).
- `exampleStrategy₁`: the sequential strategy `σ₁` enabling `∅` at integers and `[{κ₁}, {κ₂}]`
  on every `(n, n + 1)` (`ET-opacity.tex:1116-1124`).
- `exampleTA_privDurationsUnder_eq` and `exampleTA_pubDurationsUnder_eq`: proving
  `D_priv^{σ₁}(A) = (0, 1)` and `D_pub^{σ₁}(A) = [0, 1]`, witnessing that `exampleTA` is weakly
  but not fully ET-opaque under `exampleStrategy₁` (`ET-opacity.tex:1163-1171`).
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

/-- The running example TA of Figure 1 / Example 1 (`ET-opacity.tex:922-1004`):
three locations `0` (initial), `1` (final), `2` (private), two controllable actions `0` (`κ₁`) and
`1` (`κ₂`), one clock `0` (`x`), invariant `x < 1` on `2`, and four edges. -/
def exampleConcreteTA : ConcreteTA where
  numActions := 2
  numLocs := 3
  numClocks := 1
  initLoc := 0
  privLocs := [2]
  finalLocs := [1]
  invariants := [[], [], [⟨0, .lt, 1⟩]]
  edges := [
    ⟨0, [], some 0, [], 2⟩,
    ⟨0, [⟨0, .eq, 2⟩], some 1, [0], 0⟩,
    ⟨0, [⟨0, .le, 1⟩], none, [], 1⟩,
    ⟨2, [⟨0, .le, 1⟩], some 1, [], 1⟩
  ]

/-- `exampleConcreteTA` is well-formed. -/
theorem exampleConcreteTA_wellFormed : exampleConcreteTA.WellFormed := by
  simp only [ConcreteTA.WellFormed_def]
  decide

/-- The semantic timed automaton of Example 1. -/
def exampleTA : TimedAutomaton (Fin 2) (Fin 3) (Fin 1) :=
  exampleConcreteTA.toTA exampleConcreteTA_wellFormed

private theorem exampleTA_init : exampleTA.init = 0 := rfl

private theorem exampleTA_final (l : Fin 3) : l ∈ exampleTA.final ↔ l.val = 1 :=
  List.mem_singleton

private theorem exampleTA_priv (l : Fin 3) : l ∈ exampleTA.priv ↔ l.val = 2 :=
  List.mem_singleton

private theorem exampleTA_invariant (l : Fin 3) :
    exampleTA.invariant l = toConstraint 1 (exampleConcreteTA.invariants.getD l.val []) :=
  rfl

/-- The sequential strategy `σ₁` of Example 2 (`exa:strategy`, `ET-opacity.tex:1116-1124`):
`σ₁({n}) = ∅` and `σ₁((n, n + 1)) = [{κ₁}, {κ₂}]` for every `n ∈ ℕ`. -/
def exampleStrategy₁ : SequentialStrategy (Fin 2) where
  atNat _ := ∅
  atOpen _ := [{0}, {1}]
  atOpen_nonempty _ := by simp

private theorem exampleTA_edges_cases (e : Edge (Fin 2) (Fin 3) (Fin 1))
    (he : e ∈ exampleTA.edges) :
    (e.src = 0 ∧ e.dst = 2 ∧ e.action = some 0 ∧ e.guard = [] ∧ e.reset = ∅) ∨
    (e.src = 0 ∧ e.dst = 0 ∧ e.action = some 1 ∧ e.guard = [⟨0, .eq, 2⟩] ∧ e.reset = {0}) ∨
    (e.src = 0 ∧ e.dst = 1 ∧ e.action = none ∧ e.guard = [⟨0, .le, 1⟩] ∧ e.reset = ∅) ∨
    (e.src = 2 ∧ e.dst = 1 ∧ e.action = some 1 ∧ e.guard = [⟨0, .le, 1⟩] ∧ e.reset = ∅) := by
  rcases he with ⟨ce, hmem, hsome⟩
  simp only [exampleConcreteTA, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · left
    simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_nil,
      show (0 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, show (0 : ℕ) < 2 by decide,
      ↓reduceDIte, Option.some.injEq] at hsome
    subst hsome
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    ext c; simp
  · right; left
    simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
      List.filterMap_nil, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte,
      Option.some.injEq] at hsome
    subst hsome
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    ext c; fin_cases c; simp
  · right; right; left
    simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
      List.filterMap_nil, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (0 : ℕ) < 1 by decide, ↓reduceDIte, Option.some.injEq] at hsome
    subst hsome
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    ext c; simp
  · right; right; right
    simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
      List.filterMap_nil, show (2 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (1 : ℕ) < 2 by decide, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
      Option.some.injEq] at hsome
    subst hsome
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    ext c; simp

private theorem sum_lt_succ {n : ℕ} (f : Fin n → ℝ≥0) {k : ℕ} (hk : k < n) :
    (∑ j : Fin n, if j.val < k + 1 then f j else 0) =
      (∑ j : Fin n, if j.val < k then f j else 0) + f ⟨k, hk⟩ := by
  let i : Fin n := ⟨k, hk⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi_lt : i.val < k + 1 := Nat.lt_succ_self k
  simp only [hi_lt, ↓reduceIte]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hi_not : ¬ i.val < k := Nat.lt_irrefl k
  simp only [hi_not, ↓reduceIte, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j.val ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  have hiff : j.val < k + 1 ↔ j.val < k := by omega
  simp [hiff]

private theorem exampleTA_val_eq_time (ρ : Run exampleTA)
    (hcomp : ρ.IsCompatible exampleStrategy₁) :
    ∀ k : Fin (ρ.len + 1),
      (ρ.configs k).val 0 = ∑ j : Fin ρ.len, if j.val < k.val then ρ.delays j else 0 := by
  rcases hcomp with ⟨ν, hν⟩
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : ρ.configs ⟨0, hk⟩ = exampleTA.initConfig := ρ.init_eq
    rw [h0]
    simp [TimedAutomaton.initConfig_def, zeroVal_def]
  | succ k ih =>
    have hk' : k < ρ.len := Nat.lt_of_succ_lt_succ hk
    let i : Fin ρ.len := ⟨k, hk'⟩
    rcases ρ.steps i with ⟨c'', hdel, hdisc⟩
    have hprev : (ρ.configs i.castSucc).val 0 =
        ∑ j : Fin ρ.len, if j.val < k then ρ.delays j else 0 := ih (Nat.lt_succ_of_lt hk')
    have htime : ρ.transitionTime i =
        (∑ j : Fin ρ.len, if j.val < k then ρ.delays j else 0) + ρ.delays i := by
      rw [← sum_lt_succ ρ.delays hk']
      apply Finset.sum_congr rfl
      intro j _
      have hiff : j.val ≤ k ↔ j.val < k + 1 := by omega
      simp only [i, hiff]
    have hc''val : c''.val 0 = ρ.transitionTime i := by
      rw [hdel.2.1]
      dsimp only [shiftVal_def]
      rw [hprev, htime]
    have hno_reset : (ρ.edges i).reset = ∅ := by
      rcases exampleTA_edges_cases (ρ.edges i) hdisc.1 with
        ⟨_, _, _, _, hr⟩ | ⟨_, _, hact, hgrd, _⟩ | ⟨_, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩
      · exact hr
      · exfalso
        have hg : c''.val 0 = (2 : ℕ) := by
          have := hdisc.2.2.2.1 ⟨0, .eq, 2⟩ (by simp [hgrd])
          simpa [CompOp.eval_def] using this
        have ht2 : ρ.transitionTime i = ((2 : ℕ) : ℝ≥0) := by rw [← hc''val, hg]
        have hen := hν i
        rw [hact, ht2, enabledAt_nat] at hen
        exact hen
      · exact hr
      · exact hr
    have hval_eq : (ρ.configs ⟨k + 1, hk⟩).val 0 = c''.val 0 :=
      hdisc.2.2.2.2.2 0 (by simp [hno_reset])
    rw [hval_eq, hc''val, htime, ← sum_lt_succ ρ.delays hk']

private theorem exampleTA_inv_two_iff (v : Fin 1 → ℝ≥0) :
    satisfies v (exampleTA.invariant 2) ↔ v 0 < 1 := by
  constructor
  · intro h
    have ha : (⟨0, .lt, 1⟩ : AtomicConstraint (Fin 1)) ∈ exampleTA.invariant 2 := by
      rw [exampleTA_invariant, mem_toConstraint_iff]
      exact ⟨⟨0, .lt, 1⟩, by simp [exampleConcreteTA], rfl, rfl, rfl⟩
    simpa [CompOp.eval_def] using h _ ha
  · intro hv a ha
    rw [exampleTA_invariant, mem_toConstraint_iff] at ha
    rcases ha with ⟨c, hc, hclk, hop, hbd⟩
    change c ∈ [⟨0, .lt, 1⟩] at hc
    rw [List.mem_singleton] at hc
    subst hc
    have hfin : a.clock = 0 := Fin.ext hclk.symm
    rw [← hop, ← hbd, hfin]
    simpa [CompOp.eval_def] using hv

/-- Example 3 (`exa:strategy-weak`, `ET-opacity.tex:1163-1171`): the set of public durations of
`exampleTA` under `exampleStrategy₁` is `[0, 1]`. -/
theorem exampleTA_pubDurationsUnder_eq :
    pubDurationsUnder exampleTA exampleStrategy₁ = Set.Icc (0 : ℝ≥0) 1 := by
  ext d
  constructor
  · rintro ⟨ρ, hcomp, _, rfl⟩
    refine ⟨zero_le, ?_⟩
    have hlen_pos : 0 < ρ.len := by
      by_contra h0
      push Not at h0
      have hlen0 : ρ.len = 0 := Nat.eq_zero_of_le_zero h0
      have hfin := ρ.final_last
      have h0eq : ρ.configs (Fin.last ρ.len) = exampleTA.initConfig := by
        have : Fin.last ρ.len = 0 := Fin.ext (by simp [hlen0])
        rw [this]; exact ρ.init_eq
      rw [h0eq] at hfin
      simp [TimedAutomaton.initConfig_def, exampleTA_final, exampleTA_init] at hfin
    let lastIdx : Fin ρ.len := ⟨ρ.len - 1, Nat.sub_lt hlen_pos Nat.zero_lt_one⟩
    have hsucc : lastIdx.succ = Fin.last ρ.len := Fin.ext (by
      simp [lastIdx, Nat.sub_add_cancel hlen_pos])
    rcases ρ.steps lastIdx with ⟨c'', _, hdisc⟩
    have hval := exampleTA_val_eq_time ρ hcomp (Fin.last ρ.len)
    have hdur_eq : (ρ.configs (Fin.last ρ.len)).val 0 = ρ.duration := by
      rw [hval]
      simp only [Run.duration_def]
      apply Finset.sum_congr rfl
      intro j _; simp [j.isLt]
    have hdst_final : (ρ.edges lastIdx).dst = 1 := by
      have hf := ρ.final_last
      rw [← hsucc, ← hdisc.2.2.1, exampleTA_final] at hf
      exact Fin.ext hf
    rcases exampleTA_edges_cases (ρ.edges lastIdx) hdisc.1 with
      ⟨_, hdst, _, _, _⟩ | ⟨_, hdst, _, _, _⟩ | ⟨_, _, _, hgrd, hr⟩ | ⟨_, _, _, hgrd, hr⟩
    · exact absurd (hdst_final.symm.trans hdst) (by decide)
    · exact absurd (hdst_final.symm.trans hdst) (by decide)
    · have hc''_eq : c''.val 0 = ρ.duration := by
        rw [← hdur_eq, ← hsucc]
        exact (hdisc.2.2.2.2.2 0 (by simp [hr])).symm
      have hg := hdisc.2.2.2.1 ⟨0, .le, 1⟩ (by simp [hgrd])
      simpa [CompOp.eval_def, hc''_eq] using hg
    · have hc''_eq : c''.val 0 = ρ.duration := by
        rw [← hdur_eq, ← hsucc]
        exact (hdisc.2.2.2.2.2 0 (by simp [hr])).symm
      have hg := hdisc.2.2.2.1 ⟨0, .le, 1⟩ (by simp [hgrd])
      simpa [CompOp.eval_def, hc''_eq] using hg
  · rintro ⟨_, hd1⟩
    let c0 : Config exampleTA := exampleTA.initConfig
    let c1 : Config exampleTA :=
      ⟨1, fun _ ↦ d, by
        intro a ha
        simp [exampleTA_invariant, exampleConcreteTA, toConstraint_def] at ha⟩
    let c'' : Config exampleTA :=
      ⟨0, fun _ ↦ d, by
        intro a ha
        simp [exampleTA_invariant, exampleConcreteTA, toConstraint_def] at ha⟩
    let ePub : Edge (Fin 2) (Fin 3) (Fin 1) := ⟨0, [⟨0, .le, 1⟩], none, ∅, 1⟩
    have hePub : ePub ∈ exampleTA.edges := by
      refine ⟨⟨0, [⟨0, .le, 1⟩], none, [], 1⟩, by simp [exampleConcreteTA], ?_⟩
      simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil]
      simp only [show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (0 : ℕ) < 1 by decide,
        ↓reduceDIte, Option.some.injEq]
      refine Edge.ext rfl rfl rfl ?_ rfl
      ext c; simp [ePub]
    let ρ : Run exampleTA :=
      { len := 1
        configs := fun i ↦ if i = 0 then c0 else c1
        delays := fun _ ↦ d
        edges := fun _ ↦ ePub
        init_eq := by simp [c0]
        final_last := by simp [c1, exampleTA_final]
        nonfinal_init := fun i ↦ by
          fin_cases i
          simp [c0, TimedAutomaton.initConfig_def, exampleTA_final, exampleTA_init]
        steps := fun i ↦ by
          fin_cases i
          refine ⟨c'', ?_, ?_⟩
          · rw [delayStep_iff]
            refine ⟨rfl, ?_⟩
            funext x; simp [c'', c0, TimedAutomaton.initConfig_def, shiftVal_def, zeroVal_def]
          · refine ⟨hePub, rfl, rfl, ?_, ?_⟩
            · intro a ha
              simp only [ePub, List.mem_singleton] at ha
              subst ha
              simpa [CompOp.eval_def, c''] using hd1
            · exact ⟨fun _ hx ↦ False.elim hx, fun _ _ ↦ rfl⟩ }
    refine ⟨ρ, ⟨exampleStrategy₁.canonicalImpl, fun i ↦ by fin_cases i; trivial⟩, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;>
        simp [ρ, c0, c1, TimedAutomaton.initConfig_def, exampleTA_priv, exampleTA_init] at hi
    · simp [Run.duration_def, ρ]

/-- Example 3 (`exa:strategy-weak`, `ET-opacity.tex:1163-1171`): the set of private durations of
`exampleTA` under `exampleStrategy₁` is `(0, 1)`. -/
theorem exampleTA_privDurationsUnder_eq :
    privDurationsUnder exampleTA exampleStrategy₁ = Set.Ioo (0 : ℝ≥0) 1 := by
  ext d
  constructor
  · rintro ⟨ρ, hcomp, ⟨iPriv, hiPriv⟩, rfl⟩
    have hloc2 : (ρ.configs iPriv).loc = 2 := by
      rw [exampleTA_priv] at hiPriv
      exact Fin.ext hiPriv
    have hiPriv_pos : 0 < iPriv.val := by
      by_contra h0
      have hze : iPriv = 0 := Fin.ext (Nat.eq_zero_of_le_zero (not_lt.mp h0))
      rw [hze, ρ.init_eq] at hloc2
      simp [TimedAutomaton.initConfig_def, exampleTA_init] at hloc2
    have hiPriv_lt : iPriv.val < ρ.len := by
      by_contra hge
      have hlast : iPriv = Fin.last ρ.len := Fin.ext (le_antisymm (Nat.le_of_lt_succ iPriv.isLt)
        (not_lt.mp hge))
      have hf := ρ.final_last
      rw [← hlast, hloc2, exampleTA_final] at hf
      exact absurd hf (by decide)
    let idxIn : Fin ρ.len := ⟨iPriv.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiPriv_lt⟩
    have hsuccIn : idxIn.succ = iPriv := Fin.ext (Nat.sub_add_cancel hiPriv_pos)
    rcases ρ.steps idxIn with ⟨_, _, hdiscIn⟩
    have hdstIn : (ρ.edges idxIn).dst = 2 := by
      rw [hdiscIn.2.2.1, hsuccIn, hloc2]
    have hactIn : (ρ.edges idxIn).action = some 0 := by
      rcases exampleTA_edges_cases (ρ.edges idxIn) hdiscIn.1 with
        ⟨_, _, hact, _, _⟩ | ⟨_, hdst, _, _, _⟩ | ⟨_, hdst, _, _, _⟩ | ⟨_, hdst, _, _, _⟩
      · exact hact
      · exact absurd (hdstIn.symm.trans hdst) (by decide)
      · exact absurd (hdstIn.symm.trans hdst) (by decide)
      · exact absurd (hdstIn.symm.trans hdst) (by decide)
    let idxOut : Fin ρ.len := ⟨iPriv.val, hiPriv_lt⟩
    have hcastOut : idxOut.castSucc = iPriv := Fin.ext rfl
    rcases ρ.steps idxOut with ⟨cOut'', hdelOut, hdiscOut⟩
    have hcOut_loc : cOut''.loc = 2 := by
      rw [hdelOut.1, hcastOut, hloc2]
    have hsrcOut : (ρ.edges idxOut).src = 2 := by
      rw [hdiscOut.2.1, hcOut_loc]
    have hactOut : (ρ.edges idxOut).action = some 1 ∧ (ρ.edges idxOut).dst = 1 ∧
        (ρ.edges idxOut).reset = ∅ := by
      rcases exampleTA_edges_cases (ρ.edges idxOut) hdiscOut.1 with
        ⟨hsrc, _, _, _, _⟩ | ⟨hsrc, _, _, _, _⟩ | ⟨hsrc, _, _, _, _⟩ | ⟨_, hdst, hact, _, hr⟩
      · exact absurd (hsrcOut.symm.trans hsrc) (by decide)
      · exact absurd (hsrcOut.symm.trans hsrc) (by decide)
      · exact absurd (hsrcOut.symm.trans hsrc) (by decide)
      · exact ⟨hact, hdst, hr⟩
    have hlast_eq : idxOut.succ = Fin.last ρ.len := by
      by_contra hne
      have hlt : idxOut.succ.val < ρ.len := lt_of_le_of_ne (Nat.le_of_lt_succ idxOut.succ.isLt)
        (fun h ↦ hne (Fin.ext h))
      have hnf := ρ.nonfinal_init ⟨idxOut.succ.val, hlt⟩
      have heq : (⟨idxOut.succ.val, hlt⟩ : Fin ρ.len).castSucc = idxOut.succ := Fin.ext rfl
      rw [heq, ← hdiscOut.2.2.1, hactOut.2.1] at hnf
      exact hnf (by simp [exampleTA_final])
    have hcOut_inv : cOut''.val 0 < 1 := by
      have hinv := cOut''.inv
      rw [hcOut_loc, exampleTA_inv_two_iff] at hinv
      exact hinv
    have hval_last := exampleTA_val_eq_time ρ hcomp (Fin.last ρ.len)
    have hdur_eq_val : (ρ.configs (Fin.last ρ.len)).val 0 = ρ.duration := by
      rw [hval_last]
      simp only [Run.duration_def]
      apply Finset.sum_congr rfl
      intro j _; simp [j.isLt]
    have hdur_eq_cOut : ρ.duration = cOut''.val 0 := by
      rw [← hdur_eq_val, ← hlast_eq]
      exact hdiscOut.2.2.2.2.2 0 (by simp [hactOut.2.2])
    have htIn_pos : 0 < ρ.transitionTime idxIn := by
      by_contra h0
      have hze : ρ.transitionTime idxIn = ((0 : ℕ) : ℝ≥0) := by
        simpa using le_antisymm (not_lt.mp h0) zero_le
      rcases hcomp with ⟨ν, hν⟩
      have hen := hν idxIn
      rw [hactIn, hze, enabledAt_nat] at hen
      exact hen
    exact ⟨lt_of_lt_of_le htIn_pos (ρ.transitionTime_le_duration idxIn),
      hdur_eq_cOut.symm ▸ hcOut_inv⟩
  · rintro ⟨hd0, hd1⟩
    let t₁ : ℝ≥0 := d / 2
    have ht₁_pos : 0 < t₁ := div_pos hd0 (by norm_num)
    have ht₁_lt_d : t₁ < d := by
      dsimp only [t₁]
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      have h2 : d * 2 = d + d := by ring
      rw [h2]
      exact lt_add_of_pos_right d hd0
    let t_sw : ℝ≥0 := (t₁ + d) / 2
    have ht₁_lt_sw : t₁ < t_sw := by
      dsimp only [t_sw]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      have h2 : t₁ * 2 = t₁ + t₁ := by ring
      rw [h2]
      exact add_lt_add_of_le_of_lt le_rfl ht₁_lt_d
    have hsw_lt_d : t_sw < d := by
      dsimp only [t_sw]
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
      have h2 : d * 2 = d + d := by ring
      rw [h2]
      exact add_lt_add_of_lt_of_le ht₁_lt_d le_rfl
    have hsw_lt_1 : t_sw < 1 := lt_trans hsw_lt_d hd1
    have hsw_pos : 0 < t_sw := lt_trans ht₁_pos ht₁_lt_sw
    let e02 : Edge (Fin 2) (Fin 3) (Fin 1) := ⟨0, [], some 0, ∅, 2⟩
    let e21 : Edge (Fin 2) (Fin 3) (Fin 1) := ⟨2, [⟨0, .le, 1⟩], some 1, ∅, 1⟩
    have he02 : e02 ∈ exampleTA.edges := by
      refine ⟨⟨0, [], some 0, [], 2⟩, by simp [exampleConcreteTA], ?_⟩
      simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_nil]
      simp only [show (0 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, show (0 : ℕ) < 2 by decide,
        ↓reduceDIte, Option.some.injEq]
      refine Edge.ext rfl rfl rfl ?_ rfl
      ext c; simp [e02]
    have he21 : e21 ∈ exampleTA.edges := by
      refine ⟨⟨2, [⟨0, .le, 1⟩], some 1, [], 1⟩, by simp [exampleConcreteTA], ?_⟩
      simp only [exampleConcreteTA, ConcreteEdge.toEdge?_def, toConstraint_def, List.filterMap_cons,
        List.filterMap_nil]
      simp only [show (2 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide, show (1 : ℕ) < 2 by decide,
        show (0 : ℕ) < 1 by decide, ↓reduceDIte, Option.some.injEq]
      refine Edge.ext rfl rfl rfl ?_ rfl
      ext c; simp [e21]
    let c0 : Config exampleTA := exampleTA.initConfig
    let c0'' : Config exampleTA := ⟨0, fun _ ↦ t₁, by
      intro a ha; simp [exampleTA_invariant, exampleConcreteTA, toConstraint_def] at ha⟩
    let c2 : Config exampleTA := ⟨2, fun _ ↦ t₁,
      (exampleTA_inv_two_iff _).mpr (lt_trans ht₁_lt_d hd1)⟩
    let c2'' : Config exampleTA := ⟨2, fun _ ↦ d, (exampleTA_inv_two_iff _).mpr hd1⟩
    let c1 : Config exampleTA := ⟨1, fun _ ↦ d, by
      intro a ha; simp [exampleTA_invariant, exampleConcreteTA, toConstraint_def] at ha⟩
    have ht1_add : t₁ + t₁ = d := by
      dsimp only [t₁]
      rw [← mul_two, div_mul_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    let ρ : Run exampleTA :=
      { len := 2
        configs := ![c0, c2, c1]
        delays := ![t₁, t₁]
        edges := ![e02, e21]
        init_eq := rfl
        final_last := by simp [c1, exampleTA_final]
        nonfinal_init := fun i ↦ by
          fin_cases i
          · simp [c0, TimedAutomaton.initConfig_def, exampleTA_final, exampleTA_init]
          · simp [c2, exampleTA_final]
        steps := fun i ↦ by
          fin_cases i
          · refine ⟨c0'', ?_, ?_⟩
            · rw [delayStep_iff]; refine ⟨rfl, ?_⟩
              funext x; simp [c0'', c0, TimedAutomaton.initConfig_def, shiftVal_def, zeroVal_def]
            · refine ⟨he02, rfl, rfl, satisfies_nil _, ⟨fun _ h ↦ False.elim h, fun _ _ ↦ rfl⟩⟩
          · refine ⟨c2'', ?_, ?_⟩
            · rw [delayStep_iff]; refine ⟨rfl, ?_⟩
              funext x; simp [c2'', c2, shiftVal_def, ht1_add]
            · refine ⟨he21, rfl, rfl, ?_, ⟨fun _ h ↦ False.elim h, fun _ _ ↦ rfl⟩⟩
              intro a ha
              change a ∈ [⟨0, .le, 1⟩] at ha
              rw [List.mem_singleton] at ha
              subst ha
              simpa [CompOp.eval_def, c2''] using hd1.le }
    let ν : StrategyImpl exampleStrategy₁ :=
      { times := fun n k ↦ if k.val = 0 then (n : ℝ≥0) + t_sw else ((n + 1 : ℕ) : ℝ≥0)
        strictMono := fun n a b hab ↦ by
          fin_cases a <;> fin_cases b
          · simp at hab
          · simpa [Nat.cast_add, Nat.cast_one] using
              add_lt_add_of_le_of_lt (le_refl (n : ℝ≥0)) hsw_lt_1
          · exact absurd hab (by simp [Fin.lt_def])
          · simp at hab
        gt_nat := fun n k ↦ by
          fin_cases k
          · simpa using lt_add_of_pos_right (n : ℝ≥0) hsw_pos
          · dsimp only
            simp only [one_ne_zero, ↓reduceIte]
            exact_mod_cast Nat.lt_succ_self n
        last_eq := fun n ↦ by simp [exampleStrategy₁] }
    refine ⟨ρ, ⟨ν, fun i ↦ ?_⟩,
      ⟨1, by simp [ρ, c2, exampleTA_priv]⟩, ?_⟩
    · fin_cases i
      · dsimp only
        have ht0 : ρ.transitionTime ⟨0, Nat.zero_lt_succ 1⟩ = t₁ := by
          simp [Run.transitionTime_def, ρ]
        rw [ht0]
        change enabledAt ν t₁ (some 0)
        rw [enabledAt_open ν (n := 0) (by simpa using ht₁_pos)
          (by simpa using lt_trans ht₁_lt_d hd1)]
        refine ⟨⟨0, by simp [exampleStrategy₁]⟩, by simpa [ν] using ht₁_lt_sw.le,
          fun j hj ↦ absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero j.val), by simp [exampleStrategy₁]⟩
      · dsimp only
        have ht1 : ρ.transitionTime ⟨1, Nat.lt_succ_self 1⟩ = d := by
          simp [Run.transitionTime_def, ρ, Fin.sum_univ_two, ht1_add]
        rw [ht1]
        change enabledAt ν d (some 1)
        rw [enabledAt_open ν (n := 0) (by simpa using hd0) (by simpa using hd1)]
        refine ⟨⟨1, by simp [exampleStrategy₁]⟩, by simpa [ν] using hd1.le, ?_,
          by simp [exampleStrategy₁]⟩
        intro j hj
        have hjlt : j.val < 1 := Fin.lt_def.mp hj
        have hj0 : j.val = 0 := by omega
        simpa [ν, hj0] using hsw_lt_d
    · simp [Run.duration_def, ρ, Fin.sum_univ_two, ht1_add]

/-- Example 3 conclusion (`exa:strategy-weak`): `exampleTA` is weakly ET-opaque under
`exampleStrategy₁`, but not fully ET-opaque under `exampleStrategy₁`. -/
theorem exampleTA_weak_not_full_under_strategy₁ :
    WeaklyETOpaqueUnder exampleTA exampleStrategy₁ ∧
    ¬ FullyETOpaqueUnder exampleTA exampleStrategy₁ := by
  rw [WeaklyETOpaqueUnder_def, FullyETOpaqueUnder_def, exampleTA_privDurationsUnder_eq,
    exampleTA_pubDurationsUnder_eq]
  refine ⟨Set.Ioo_subset_Icc_self, fun h ↦ ?_⟩
  have h0 : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨le_rfl, zero_le_one⟩
  rw [← h] at h0
  exact lt_irrefl _ h0.1

/-- Joint non-vacuity witness: `exampleConcreteTA` is a well-formed concrete TA belonging to
`ControlledWeakETOpacity`. -/
theorem exampleConcreteTA_mem_controlledWeakETOpacity :
    exampleConcreteTA ∈ ControlledWeakETOpacity :=
  ⟨exampleConcreteTA_wellFormed, ⟨exampleStrategy₁, exampleTA_weak_not_full_under_strategy₁.1⟩⟩

end Papers.arxiv_2610_15478
