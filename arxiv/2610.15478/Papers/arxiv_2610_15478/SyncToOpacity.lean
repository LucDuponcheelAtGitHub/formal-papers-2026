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

public import Papers.arxiv_2610_15478.BitProg
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2610_15478.FullToWeak
import Papers.arxiv_2610_15478.InterReducibility
import Papers.arxiv_2610_15478.UpperBoundsPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Polynomial-Time Reduction from `SyncProblem` to `WeakETOpacityTAᶜ`

This module formalizes the reduction `A ↦ A'` from the timed-automaton synchronisation problem to
the complement of weak ET-opacity (`ET-opacity.tex:1395-1484`, Fig. 4).

## Main definitions and results
* `syncToWeakETOpacity`: constructs the extended timed automaton `A'` with fresh locations
  `ℓ_priv = L`, `ℓ_f = L + 1` and fresh clock `z = C`.
* `computableInPolyTime_syncToWeakETOpacity`: `syncToWeakETOpacity` is computable in polynomial
  time.
* `syncToWeakETOpacity_mem_compl_iff`:
  `syncToWeakETOpacity inst ∈ WeakETOpacityTAᶜ ↔ inst ∈ SyncProblem`.
* `polyTimeReducible_sync_weakETOpacity_compl`: `SyncProblem ≤_P WeakETOpacityTAᶜ`.
-/

open scoped NNReal BigOperators

public section

namespace Papers.arxiv_2610_15478

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: The reduction construction (`ET-opacity.tex:1395-1406`) -/

/-- Boolean validity check for a `SyncInstance`: `ta` is well-formed and has
`Σ_c = L_priv = L_f = ∅`. -/
@[expose] def SyncInstance.validBool (inst : SyncInstance) : Bool :=
  inst.ta.wellFormedBool && (inst.ta.numActions == 0) &&
    inst.ta.privLocs.isEmpty && inst.ta.finalLocs.isEmpty

/-- A fixed weakly ET-opaque `ConcreteTA` (with `L_priv = ∅`) used as the image of invalid
`SyncInstance` inputs. -/
@[expose] def trivialWeakOpaqueTA : ConcreteTA where
  numActions := 0
  numLocs := 1
  initLoc := 0
  privLocs := []
  finalLocs := []
  numClocks := 0
  invariants := [[]]
  edges := []

/-- Raw extension `A'` of a valid `SyncInstance` `(A, P)` (`ET-opacity.tex:1397-1406`): adds
`ℓ_priv = L`, `ℓ_f = L + 1`, clock `z = C`, instant edges `ℓ → ℓ_f` for `ℓ ∈ L \ P`, instant
`z`-reset edges `ℓ → ℓ_priv` for `ℓ ∈ P`, and the zero-delay edge `ℓ_priv →[z = 0] ℓ_f`. -/
@[expose] def syncToWeakETOpacityRaw (inst : SyncInstance) : ConcreteTA :=
  let L := inst.ta.numLocs
  let C := inst.ta.numClocks
  { numActions := 0
    numLocs := L + 2
    initLoc := inst.ta.initLoc
    privLocs := [L]
    finalLocs := [L + 1]
    numClocks := C + 1
    invariants := inst.ta.invariants ++ [[], []]
    edges :=
      inst.ta.edges ++
        ((List.range L).map fun l ↦
          if inst.target.contains l then
            ⟨l, [], none, [C], L⟩
          else
            ⟨l, [], none, [], L + 1⟩) ++
        [⟨L, [⟨C, .eq, 0⟩], none, [], L + 1⟩] }

@[simp] lemma syncToWeakETOpacityRaw_numLocs (inst : SyncInstance) :
    (syncToWeakETOpacityRaw inst).numLocs = inst.ta.numLocs + 2 := rfl

@[simp] lemma syncToWeakETOpacityRaw_numClocks (inst : SyncInstance) :
    (syncToWeakETOpacityRaw inst).numClocks = inst.ta.numClocks + 1 := rfl

@[simp] lemma syncToWeakETOpacityRaw_numActions (inst : SyncInstance) :
    (syncToWeakETOpacityRaw inst).numActions = 0 := rfl

/-- Polynomial-time reduction from `SyncProblem` to `WeakETOpacityTAᶜ`. -/
@[expose] def syncToWeakETOpacity (inst : SyncInstance) : ConcreteTA :=
  if inst.validBool then syncToWeakETOpacityRaw inst else trivialWeakOpaqueTA

/-! ### Part 2: Well-formedness and trivial-TA opacity -/

lemma trivialWeakOpaqueTA_wellFormed : trivialWeakOpaqueTA.WellFormed := by
  change trivialWeakOpaqueTA.wellFormedBool = true
  decide

lemma trivialWeakOpaqueTA_mem_weakETOpacityTA : trivialWeakOpaqueTA ∈ WeakETOpacityTA := by
  refine ⟨trivialWeakOpaqueTA_wellFormed, fun d hd ↦ ?_⟩
  rcases hd with ⟨ρ, ⟨i, hi⟩, _⟩
  change (ρ.configs i).loc.val ∈ ([] : List ℕ) at hi
  cases hi

lemma SyncInstance.validBool_eq_true_iff (inst : SyncInstance) :
    inst.validBool = true ↔
      inst.ta.WellFormed ∧ inst.ta.numActions = 0 ∧
        inst.ta.privLocs = [] ∧ inst.ta.finalLocs = [] := by
  simp only [SyncInstance.validBool, ConcreteTA.WellFormed_def, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff]
  tauto

lemma syncToWeakETOpacityRaw_wellFormed {inst : SyncInstance}
    (hv : inst.validBool = true) : (syncToWeakETOpacityRaw inst).WellFormed := by
  obtain ⟨hw, hA, _, _⟩ := (SyncInstance.validBool_eq_true_iff inst).mp hv
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def] at hw ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨hinit, hinvLen⟩, hpriv⟩, hfin⟩, hinvWf⟩, hedgeWf⟩, hinitInv⟩ := hw
  unfold syncToWeakETOpacityRaw
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨by omega, by simp [hinvLen]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  · intro inv hinv a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with hinv | rfl | rfl
    · have h1 := hinvWf inv hinv a ha
      simp only [ConcreteAtom.wellFormedBool_def, decide_eq_true_eq] at h1 ⊢
      omega
    · cases ha
    · cases ha
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with (he | ⟨l, hl, rfl⟩) | rfl
    · have h1 := hedgeWf e he
      simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h1 ⊢
      refine ⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩
      · intro a ha
        have ha' := h1.1.1.2 a ha
        simp only [ConcreteAtom.wellFormedBool_def, decide_eq_true_eq] at ha' ⊢
        omega
      · cases hact : e.action with
        | none => simp
        | some a =>
          rw [hact] at h1
          have ha_lt := h1.1.2
          simp only [Option.all_some, hA, Nat.not_lt_zero, decide_false] at ha_lt
          exact absurd ha_lt Bool.false_ne_true
      · intro c hc
        have hc' := h1.2 c hc
        omega
    · split_ifs
      · simp [ConcreteEdge.wellFormedBool_def, show l < inst.ta.numLocs + 2 by omega]
      · simp [ConcreteEdge.wellFormedBool_def, show l < inst.ta.numLocs + 2 by omega]
    · simp [ConcreteEdge.wellFormedBool_def, ConcreteAtom.wellFormedBool_def]
  · intro a ha
    have hlt_inv : inst.ta.initLoc < inst.ta.invariants.length := by omega
    have hget : (inst.ta.invariants ++ [[], []]).getD inst.ta.initLoc [] =
        inst.ta.invariants.getD inst.ta.initLoc [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_inv]
    rw [hget] at ha
    exact hinitInv a ha

/-! ### Part 3: Semantic equivalence `A' ∈ WeakETOpacityTAᶜ ↔ (A, P) ∈ SyncProblem` -/

private lemma inv_at_orig {inst : SyncInstance} (hw : inst.ta.WellFormed) {l : ℕ}
    (hl : l < inst.ta.numLocs) :
    (syncToWeakETOpacityRaw inst).invariants.getD l [] = inst.ta.invariants.getD l [] := by
  have hlen : inst.ta.invariants.length = inst.ta.numLocs := by
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact hw.1.1.1.1.1.2
  have hlt : l < inst.ta.invariants.length := by omega
  simp only [syncToWeakETOpacityRaw, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private lemma inv_at_priv {inst : SyncInstance} (hw : inst.ta.WellFormed) :
    (syncToWeakETOpacityRaw inst).invariants.getD inst.ta.numLocs [] = [] := by
  have hlen : inst.ta.invariants.length = inst.ta.numLocs := by
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact hw.1.1.1.1.1.2
  have hle : inst.ta.invariants.length ≤ inst.ta.numLocs := by omega
  simp only [syncToWeakETOpacityRaw, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hle, hlen, Nat.sub_self]
  rfl

private lemma inv_at_final {inst : SyncInstance} (hw : inst.ta.WellFormed) :
    (syncToWeakETOpacityRaw inst).invariants.getD (inst.ta.numLocs + 1) [] = [] := by
  have hlen : inst.ta.invariants.length = inst.ta.numLocs := by
    simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    exact hw.1.1.1.1.1.2
  have hle : inst.ta.invariants.length ≤ inst.ta.numLocs + 1 := by omega
  simp only [syncToWeakETOpacityRaw, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hle, hlen, Nat.add_sub_cancel_left]
  rfl

/-- Extend a valuation on `Fin C` to `Fin (C + 1)` by assigning `z := θ`. -/
private def extClockVal {C : ℕ} (μ : Fin C → ℝ≥0) (θ : ℝ≥0) : Fin (C + 1) → ℝ≥0 :=
  fun c ↦ if h : c.val < C then μ ⟨c.val, h⟩ else θ

/-- Restrict a valuation on `Fin (C + 1)` to `Fin C`. -/
private def restrictClockVal {C : ℕ} (μ : Fin (C + 1) → ℝ≥0) : Fin C → ℝ≥0 :=
  fun c ↦ μ ⟨c.val, by omega⟩

private lemma satisfies_extClockVal_iff {C : ℕ} {cs : List ConcreteAtom}
    (hcs : ∀ a ∈ cs, a.clock < C) (μ : Fin C → ℝ≥0) (θ : ℝ≥0) :
    satisfies (extClockVal μ θ) (toConstraint (C + 1) cs) ↔
      satisfies μ (toConstraint C cs) := by
  rw [satisfies_toConstraint_iff, satisfies_toConstraint_iff]
  constructor
  · intro h c hc hlt
    have h' := h c hc (by omega)
    simpa [extClockVal, hlt] using h'
  · intro h c hc _
    have hlt := hcs c hc
    simpa [extClockVal, hlt] using h c hc hlt

private lemma satisfies_restrictClockVal_iff {C : ℕ} {cs : List ConcreteAtom}
    (hcs : ∀ a ∈ cs, a.clock < C) (μ : Fin (C + 1) → ℝ≥0) :
    satisfies (restrictClockVal μ) (toConstraint C cs) ↔
      satisfies μ (toConstraint (C + 1) cs) := by
  rw [satisfies_toConstraint_iff, satisfies_toConstraint_iff]
  constructor
  · intro h c hc _
    have hlt := hcs c hc
    simpa [restrictClockVal] using h c hc hlt
  · intro h c hc hlt
    simpa [restrictClockVal] using h c hc (by omega)

private lemma inv_clock_lt_of_wf {A : ConcreteTA} (hw : A.WellFormed) :
    ∀ l < A.numLocs, ∀ a ∈ A.invariants.getD l [], a.clock < A.numClocks := by
  have hwf := hw
  simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hwf
  intro l hl a ha
  have hmem : A.invariants.getD l [] ∈ A.invariants := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have := hwf.1.1.2 _ hmem a ha
  simp only [ConcreteAtom.wellFormedBool_def, decide_eq_true_eq] at this
  exact this

/-- Forward lift: every reachable configuration of `A` at time `θ` is realized by a partial run of
`A'` staying strictly inside `0 .. L - 1` (hence non-private and non-final) with clock valuation
`extClockVal c.val θ`. -/
private lemma lift_reachable_to_partialRun {inst : SyncInstance} (hv : inst.validBool = true)
    (hw : inst.ta.WellFormed) (hw' : (syncToWeakETOpacityRaw inst).WellFormed)
    {θ : ℝ≥0} {c : Config (inst.ta.toTA hw)} (hr : Reachable (inst.ta.toTA hw) θ c) :
    ∃ ρ : PartialRun ((syncToWeakETOpacityRaw inst).toTA hw'),
      ρ.curTime = θ ∧
      ρ.curConfig.loc.val = c.loc.val ∧
      (ρ.curConfig.val : Fin (inst.ta.numClocks + 1) → ℝ≥0) = extClockVal c.val θ ∧
      (∀ i : Fin (ρ.len + 1), (ρ.configs i).loc.val < inst.ta.numLocs) := by
  obtain ⟨_, hA, _, _⟩ := (SyncInstance.validBool_eq_true_iff inst).mp hv
  let A := inst.ta.toTA hw
  let A' := (syncToWeakETOpacityRaw inst).toTA hw'
  have hinv_wf := inv_clock_lt_of_wf hw
  have hinv_lift : ∀ (c' : Config A) (t : ℝ≥0),
      satisfies (extClockVal c'.val t)
        (A'.invariant ⟨c'.loc.val, by dsimp [A', syncToWeakETOpacityRaw]; omega⟩) := by
    intro c' t
    change satisfies (extClockVal c'.val t)
      (toConstraint (inst.ta.numClocks + 1)
        ((syncToWeakETOpacityRaw inst).invariants.getD c'.loc.val []))
    rw [inv_at_orig hw c'.loc.isLt, satisfies_extClockVal_iff (hinv_wf _ c'.loc.isLt)]
    exact c'.inv
  induction hr with
  | init =>
    refine ⟨PartialRun.init A', ?_, rfl, ?_, ?_⟩
    · rw [PartialRun.curTime_def, PartialRun.init_pending, add_zero]
      exact Finset.sum_eq_zero fun k _ ↦
        (Nat.not_lt_zero k.val (PartialRun.init_len A' ▸ k.isLt)).elim
    · funext k
      change zeroVal k = extClockVal zeroVal 0 k
      simp [zeroVal_def, extClockVal]
    · intro i
      have h0 : (PartialRun.init A').configs i = A'.initConfig := rfl
      rw [h0]
      exact A.init.isLt
  | @delay t d c1 c2 _ hdel ih =>
    rcases ih with ⟨ρ, htime, hloc, hval, hlt_all⟩
    have hnonfin : ρ.curConfig.loc ∉ A'.final := by
      have hlast : (ρ.configs (Fin.last ρ.len)).loc.val < inst.ta.numLocs :=
        hlt_all (Fin.last ρ.len)
      have hcur_eq : ρ.curConfig.loc = (ρ.configs (Fin.last ρ.len)).loc := ρ.pending_step.1
      change ¬ (ρ.curConfig.loc.val ∈ [inst.ta.numLocs + 1])
      rw [hcur_eq]; simp; omega
    let c2' : Config A' :=
      ⟨⟨c2.loc.val, by dsimp [A', syncToWeakETOpacityRaw]; omega⟩,
        extClockVal c2.val (t + d), hinv_lift c2 (t + d)⟩
    have hdel' : DelayStep A' ρ.curConfig d c2' := by
      rw [delayStep_iff]
      refine ⟨Fin.ext (by change c2.loc.val = ρ.curConfig.loc.val; rw [hloc, hdel.1]), ?_⟩
      funext k
      have hk := congrFun hval k
      have hd := congrFun hdel.2.1
      change extClockVal c2.val (t + d) k = ρ.curConfig.val k + d
      rw [hk]
      dsimp only [extClockVal]
      split_ifs with hlt
      · exact congrFun hdel.2.1 ⟨k.val, hlt⟩
      · rfl
    refine ⟨ρ.extendDelay d hnonfin c2' hdel', ?_, rfl, rfl, hlt_all⟩
    rw [PartialRun.extendDelay_curTime, htime]
  | @discrete t c1 c2 e _ hdisc ih =>
    rcases ih with ⟨ρ, htime, hloc, hval, hlt_all⟩
    rcases hdisc with ⟨he_mem, hsrc, hdst, hgd, hrst⟩
    rcases he_mem with ⟨ce, hce_mem, hce_eq⟩
    have hce_wf :
        ce.wellFormedBool inst.ta.numActions inst.ta.numLocs inst.ta.numClocks = true := by
      have hwf := hw
      simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
        List.all_eq_true] at hwf
      exact hwf.1.2 ce hce_mem
    simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hce_wf
    have hact_none : ce.action = none := by
      cases hact : ce.action with
      | none => rfl
      | some a =>
        rw [hact] at hce_wf
        have ha_lt := hce_wf.1.2
        simp only [Option.all_some, hA, Nat.not_lt_zero, decide_false] at ha_lt
        exact absurd ha_lt Bool.false_ne_true
    have hsrc_lt : ce.src < inst.ta.numLocs := hce_wf.1.1.1.1
    have hdst_lt : ce.dst < inst.ta.numLocs := hce_wf.1.1.1.2
    simp only [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, ↓reduceDIte, hact_none,
      Option.some.injEq] at hce_eq
    subst hce_eq
    have hnonfin : ρ.curConfig.loc ∉ A'.final := by
      have hlast := hlt_all (Fin.last ρ.len)
      have hcur_eq := ρ.pending_step.1
      change ¬ (ρ.curConfig.loc.val ∈ [inst.ta.numLocs + 1])
      rw [hcur_eq]; simp; omega
    let e' : Edge (Fin 0) (Fin (inst.ta.numLocs + 2)) (Fin (inst.ta.numClocks + 1)) :=
      ⟨⟨ce.src, by omega⟩, toConstraint (inst.ta.numClocks + 1) ce.guard, none,
        { k : Fin (inst.ta.numClocks + 1) | k.val ∈ ce.reset }, ⟨ce.dst, by omega⟩⟩
    have he'_mem : e' ∈ A'.edges := by
      refine ⟨ce, ?_, ?_⟩
      · simp [syncToWeakETOpacityRaw, hce_mem]
      · simp [ConcreteEdge.toEdge?_def, show ce.src < inst.ta.numLocs + 2 by omega,
          show ce.dst < inst.ta.numLocs + 2 by omega, hact_none, e']
    let c2' : Config A' :=
      ⟨⟨c2.loc.val, by dsimp [A', syncToWeakETOpacityRaw]; omega⟩,
        extClockVal c2.val t, hinv_lift c2 t⟩
    have hdisc' : DiscreteStep A' ρ.curConfig e' c2' := by
      refine ⟨he'_mem, Fin.ext (by change ce.src = ρ.curConfig.loc.val; rw [hloc, ← hsrc]),
        Fin.ext (by change ce.dst = c2.loc.val; exact congrArg Fin.val hdst), ?_, ?_⟩
      · rw [hval]
        have hgd_wf : ∀ a ∈ ce.guard, a.clock < inst.ta.numClocks := fun a ha ↦ by
          have := hce_wf.1.1.2 a ha
          simpa [ConcreteAtom.wellFormedBool_def] using this
        exact (satisfies_extClockVal_iff hgd_wf c1.val t).mpr hgd
      · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · change k.val ∈ ce.reset at hk
          have hklt : k.val < inst.ta.numClocks := hce_wf.2 k.val hk
          have hr1 := hrst.1 ⟨k.val, hklt⟩ hk
          simpa [c2', extClockVal, hklt] using hr1
        · change ¬ (k.val ∈ ce.reset) at hk
          have hkval := congrFun hval k
          change extClockVal c2.val t k = ρ.curConfig.val k
          rw [hkval]
          dsimp only [extClockVal]
          split_ifs with hlt
          · exact hrst.2 ⟨k.val, hlt⟩ hk
          · rfl
    refine ⟨ρ.extendDiscrete hnonfin e' c2' hdisc', ?_, rfl, rfl, ?_⟩
    · have ht := ρ.extendDiscrete_curTime hnonfin e' c2' hdisc'
      rw [ht, htime]
    · intro (i : Fin (ρ.len + 2))
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change (Fin.snoc (α := fun _ ↦ Config A') ρ.configs c2'
          (Fin.last (ρ.len + 1))).loc.val < inst.ta.numLocs
        rw [Fin.snoc_last]; exact c2.loc.isLt
      · change (Fin.snoc (α := fun _ ↦ Config A') ρ.configs c2' j.castSucc).loc.val <
          inst.ta.numLocs
        rw [Fin.snoc_castSucc]; exact hlt_all j

/-- Build a `Run A'` from a `PartialRun A'` ending in `0 .. L - 1` by taking one exit edge to
`ℓ_f` (when `loc ∉ P`) or two exit edges via `ℓ_priv` (when `loc ∈ P`). -/
private lemma partialRun_to_run_priv {inst : SyncInstance} (_hv : inst.validBool = true)
    (hw : inst.ta.WellFormed) (hw' : (syncToWeakETOpacityRaw inst).WellFormed)
    (ρ : PartialRun ((syncToWeakETOpacityRaw inst).toTA hw'))
    (hlt_all : ∀ i : Fin (ρ.len + 1), (ρ.configs i).loc.val < inst.ta.numLocs)
    (htarg : ρ.curConfig.loc.val ∈ inst.target) :
    ρ.curTime ∈ privDurations ((syncToWeakETOpacityRaw inst).toTA hw') := by
  have hL' : (syncToWeakETOpacityRaw inst).numLocs = inst.ta.numLocs + 2 := rfl
  have hC' : (syncToWeakETOpacityRaw inst).numClocks = inst.ta.numClocks + 1 := rfl
  have hcur_lt : ρ.curConfig.loc.val < inst.ta.numLocs := by
    rw [ρ.pending_step.1]; exact hlt_all (Fin.last ρ.len)
  have hnonfin1 : ρ.curConfig.loc ∉ ((syncToWeakETOpacityRaw inst).toTA hw').final := by
    change ¬ (ρ.curConfig.loc.val ∈ [inst.ta.numLocs + 1]); simp; omega
  let e1 : Edge (Fin 0) (Fin (inst.ta.numLocs + 2)) (Fin (inst.ta.numClocks + 1)) :=
    ⟨ρ.curConfig.loc, toConstraint (inst.ta.numClocks + 1) [], none,
      { k | k.val ∈ [inst.ta.numClocks] }, ⟨inst.ta.numLocs, by omega⟩⟩
  have he1_mem : e1 ∈ ((syncToWeakETOpacityRaw inst).toTA hw').edges := by
    refine ⟨⟨ρ.curConfig.loc.val, [], none, [inst.ta.numClocks], inst.ta.numLocs⟩, ?_, ?_⟩
    · simp only [syncToWeakETOpacityRaw, List.mem_append, List.mem_map, List.mem_range]
      left; right
      refine ⟨ρ.curConfig.loc.val, hcur_lt, ?_⟩
      simp [htarg]
    · simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
        syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
        show ρ.curConfig.loc.val < inst.ta.numLocs + 2 by omega,
        show inst.ta.numLocs < inst.ta.numLocs + 2 by omega, ↓reduceDIte]
      rfl
  let μ1 : Fin (inst.ta.numClocks + 1) → ℝ≥0 :=
    fun k ↦ if k.val = inst.ta.numClocks then 0 else ρ.curConfig.val k
  have hinv1 : satisfies μ1 (((syncToWeakETOpacityRaw inst).toTA hw').invariant
      ⟨inst.ta.numLocs, by rw [hL']; omega⟩) := by
    change satisfies μ1
      (toConstraint (inst.ta.numClocks + 1)
        ((syncToWeakETOpacityRaw inst).invariants.getD inst.ta.numLocs []))
    rw [inv_at_priv hw]; simp [satisfies_toConstraint_iff]
  let c1 : Config ((syncToWeakETOpacityRaw inst).toTA hw') :=
    ⟨⟨inst.ta.numLocs, by rw [hL']; omega⟩, μ1, hinv1⟩
  have hdisc1 : DiscreteStep ((syncToWeakETOpacityRaw inst).toTA hw') ρ.curConfig e1 c1 := by
    refine ⟨he1_mem, rfl, rfl, ?_, ?_⟩
    · change satisfies (ρ.curConfig.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)
        (toConstraint (inst.ta.numClocks + 1) [])
      exact (@satisfies_toConstraint_iff (inst.ta.numClocks + 1) _ _).mpr (by simp)
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · change k.val ∈ [inst.ta.numClocks] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        simp [c1, μ1, hk]
      · change ¬ (k.val ∈ [inst.ta.numClocks]) at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        simp [c1, μ1, hk]
  let ρ1 := ρ.extendDiscrete hnonfin1 e1 c1 hdisc1
  have hnonfin2 : ρ1.curConfig.loc ∉ ((syncToWeakETOpacityRaw inst).toTA hw').final := by
    change ¬ (inst.ta.numLocs ∈ [inst.ta.numLocs + 1]); simp
  let e2 : Edge (Fin 0) (Fin (inst.ta.numLocs + 2)) (Fin (inst.ta.numClocks + 1)) :=
    ⟨⟨inst.ta.numLocs, by omega⟩,
      toConstraint (inst.ta.numClocks + 1) [⟨inst.ta.numClocks, .eq, 0⟩], none,
      { k | k.val ∈ ([] : List ℕ) }, ⟨inst.ta.numLocs + 1, by omega⟩⟩
  have he2_mem : e2 ∈ ((syncToWeakETOpacityRaw inst).toTA hw').edges := by
    refine ⟨⟨inst.ta.numLocs, [⟨inst.ta.numClocks, .eq, 0⟩], none, [], inst.ta.numLocs + 1⟩, ?_, ?_⟩
    · simp [syncToWeakETOpacityRaw]
    · simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
        syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
        show inst.ta.numLocs < inst.ta.numLocs + 2 by omega,
        show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte]
      rfl
  have hinv2 : satisfies μ1
      (((syncToWeakETOpacityRaw inst).toTA hw').invariant
        ⟨inst.ta.numLocs + 1, by rw [hL']; omega⟩) := by
    change satisfies μ1
      (toConstraint (inst.ta.numClocks + 1)
        ((syncToWeakETOpacityRaw inst).invariants.getD (inst.ta.numLocs + 1) []))
    rw [inv_at_final hw]; simp [satisfies_toConstraint_iff]
  let c2 : Config ((syncToWeakETOpacityRaw inst).toTA hw') :=
    ⟨⟨inst.ta.numLocs + 1, by rw [hL']; omega⟩, μ1, hinv2⟩
  have hdisc2 : DiscreteStep ((syncToWeakETOpacityRaw inst).toTA hw') ρ1.curConfig e2 c2 := by
    refine ⟨he2_mem, rfl, rfl, ?_, ?_⟩
    · change satisfies μ1 (toConstraint (inst.ta.numClocks + 1) [⟨inst.ta.numClocks, .eq, 0⟩])
      rw [satisfies_toConstraint_iff]
      rintro a ha _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
      simp [CompOp.eval_def, μ1]
    · refine ⟨fun k hk ↦ (by change k.val ∈ ([] : List ℕ) at hk; cases hk), fun _ _ ↦ rfl⟩
  let ρ2 := ρ1.extendDiscrete hnonfin2 e2 c2 hdisc2
  let r : Run ((syncToWeakETOpacityRaw inst).toTA hw') :=
    { len := ρ2.len
      configs := ρ2.configs
      delays := ρ2.delays
      edges := ρ2.edges
      init_eq := ρ2.init_eq
      final_last := by
        change (Fin.snoc (α := fun _ ↦ Config _) ρ1.configs c2
          (Fin.last (ρ1.len + 1))).loc.val ∈ [inst.ta.numLocs + 1]
        rw [Fin.snoc_last]; simp [c2]
      nonfinal_init := ρ2.nonfinal_init
      steps := ρ2.steps }
  refine ⟨r, ?_, ?_⟩
  · refine ⟨(Fin.last (ρ.len + 1)).castSucc, ?_⟩
    change (Fin.snoc (α := fun _ ↦ Config _)
      (Fin.snoc (α := fun _ ↦ Config _) ρ.configs c1) c2
      (Fin.last (ρ.len + 1)).castSucc).loc.val ∈ [inst.ta.numLocs]
    rw [Fin.snoc_castSucc, Fin.snoc_last]; simp [c1]
  · have hdur : r.duration = ρ2.curTime := by
      rw [Run.duration_def, PartialRun.curTime_def]
      change (∑ i, ρ2.delays i) = (∑ i, ρ2.delays i) + 0
      simp
    rw [hdur, ρ1.extendDiscrete_curTime hnonfin2 e2 c2 hdisc2,
      ρ.extendDiscrete_curTime hnonfin1 e1 c1 hdisc1]

private lemma partialRun_to_run_pub {inst : SyncInstance} (_hv : inst.validBool = true)
    (hw : inst.ta.WellFormed) (hw' : (syncToWeakETOpacityRaw inst).WellFormed)
    (ρ : PartialRun ((syncToWeakETOpacityRaw inst).toTA hw'))
    (hlt_all : ∀ i : Fin (ρ.len + 1), (ρ.configs i).loc.val < inst.ta.numLocs)
    (hntarg : ρ.curConfig.loc.val ∉ inst.target) :
    ρ.curTime ∈ pubDurations ((syncToWeakETOpacityRaw inst).toTA hw') := by
  have hL' : (syncToWeakETOpacityRaw inst).numLocs = inst.ta.numLocs + 2 := rfl
  have hcur_lt : ρ.curConfig.loc.val < inst.ta.numLocs := by
    rw [ρ.pending_step.1]; exact hlt_all (Fin.last ρ.len)
  have hnonfin1 : ρ.curConfig.loc ∉ ((syncToWeakETOpacityRaw inst).toTA hw').final := by
    change ¬ (ρ.curConfig.loc.val ∈ [inst.ta.numLocs + 1]); simp; omega
  let e1 : Edge (Fin 0) (Fin (inst.ta.numLocs + 2)) (Fin (inst.ta.numClocks + 1)) :=
    ⟨ρ.curConfig.loc, toConstraint (inst.ta.numClocks + 1) [], none,
      { k | k.val ∈ ([] : List ℕ) }, ⟨inst.ta.numLocs + 1, by omega⟩⟩
  have he1_mem : e1 ∈ ((syncToWeakETOpacityRaw inst).toTA hw').edges := by
    refine ⟨⟨ρ.curConfig.loc.val, [], none, [], inst.ta.numLocs + 1⟩, ?_, ?_⟩
    · simp only [syncToWeakETOpacityRaw, List.mem_append, List.mem_map, List.mem_range]
      left; right
      refine ⟨ρ.curConfig.loc.val, hcur_lt, ?_⟩
      simp [hntarg]
    · simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
        syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
        show ρ.curConfig.loc.val < inst.ta.numLocs + 2 by omega,
        show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte]
      rfl
  have hinv1 : satisfies ρ.curConfig.val
      (((syncToWeakETOpacityRaw inst).toTA hw').invariant
        ⟨inst.ta.numLocs + 1, by rw [hL']; omega⟩) := by
    change satisfies (ρ.curConfig.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)
      (toConstraint (inst.ta.numClocks + 1)
        ((syncToWeakETOpacityRaw inst).invariants.getD (inst.ta.numLocs + 1) []))
    rw [inv_at_final hw]
    exact (@satisfies_toConstraint_iff (inst.ta.numClocks + 1) _ _).mpr (by simp)
  let c1 : Config ((syncToWeakETOpacityRaw inst).toTA hw') :=
    ⟨⟨inst.ta.numLocs + 1, by rw [hL']; omega⟩, ρ.curConfig.val, hinv1⟩
  have hdisc1 : DiscreteStep ((syncToWeakETOpacityRaw inst).toTA hw') ρ.curConfig e1 c1 := by
    refine ⟨he1_mem, rfl, rfl, ?_, ?_⟩
    · change satisfies (ρ.curConfig.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)
        (toConstraint (inst.ta.numClocks + 1) [])
      exact (@satisfies_toConstraint_iff (inst.ta.numClocks + 1) _ _).mpr (by simp)
    · refine ⟨fun k hk ↦ (by change k.val ∈ ([] : List ℕ) at hk; cases hk), fun _ _ ↦ rfl⟩
  let ρ1 := ρ.extendDiscrete hnonfin1 e1 c1 hdisc1
  let r : Run ((syncToWeakETOpacityRaw inst).toTA hw') :=
    { len := ρ1.len
      configs := ρ1.configs
      delays := ρ1.delays
      edges := ρ1.edges
      init_eq := ρ1.init_eq
      final_last := by
        change (Fin.snoc (α := fun _ ↦ Config _) ρ.configs c1
          (Fin.last (ρ.len + 1))).loc.val ∈ [inst.ta.numLocs + 1]
        rw [Fin.snoc_last]; simp [c1]
      nonfinal_init := ρ1.nonfinal_init
      steps := ρ1.steps }
  refine ⟨r, ?_, ?_⟩
  · rintro ⟨(i : Fin (ρ.len + 2)), hi⟩
    change (ρ1.configs i).loc.val ∈ [inst.ta.numLocs] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    revert hi
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> intro hi
    · change (Fin.snoc (α := fun _ ↦ Config _) ρ.configs c1
        (Fin.last (ρ.len + 1))).loc.val = inst.ta.numLocs at hi
      rw [Fin.snoc_last] at hi; dsimp only [c1] at hi; omega
    · change (Fin.snoc (α := fun _ ↦ Config _) ρ.configs c1 j.castSucc).loc.val =
        inst.ta.numLocs at hi
      rw [Fin.snoc_castSucc] at hi; have h1 := hlt_all j; omega
  · have hdur : r.duration = ρ1.curTime := by
      rw [Run.duration_def, PartialRun.curTime_def]
      change (∑ i, ρ1.delays i) = (∑ i, ρ1.delays i) + 0
      simp
    rw [hdur, ρ.extendDiscrete_curTime hnonfin1 e1 c1 hdisc1]

/-- Project a prefix of a run of `A'` staying inside `0 .. L - 1` back to `Reachable A`. -/
private lemma project_prefix_to_reachable {inst : SyncInstance} (hv : inst.validBool = true)
    (hw : inst.ta.WellFormed) (hw' : (syncToWeakETOpacityRaw inst).WellFormed)
    (r : Run ((syncToWeakETOpacityRaw inst).toTA hw'))
    {m : ℕ} (hm : m ≤ r.len)
    (hlt : ∀ i : Fin (r.len + 1), i.val ≤ m → (r.configs i).loc.val < inst.ta.numLocs) :
    ∃ c : Config (inst.ta.toTA hw),
      Reachable (inst.ta.toTA hw) (∑ k : Fin r.len, if k.val < m then r.delays k else 0) c ∧
      c.loc.val = (r.configs ⟨m, by omega⟩).loc.val ∧
      c.val = restrictClockVal (r.configs ⟨m, by omega⟩).val := by
  obtain ⟨_, hA, _, _⟩ := (SyncInstance.validBool_eq_true_iff inst).mp hv
  have hC' : (syncToWeakETOpacityRaw inst).numClocks = inst.ta.numClocks + 1 := rfl
  have hinv_wf := inv_clock_lt_of_wf hw
  induction m with
  | zero =>
    have h0 : r.configs ⟨0, by omega⟩ = ((syncToWeakETOpacityRaw inst).toTA hw').initConfig :=
      r.init_eq
    have hsum : (∑ k : Fin r.len, if k.val < 0 then r.delays k else 0) = 0 := by simp
    rw [hsum]
    refine ⟨(inst.ta.toTA hw).initConfig, Reachable.init, by rw [h0]; rfl, ?_⟩
    funext k; rw [h0]; rfl
  | succ m ih =>
    obtain ⟨c_prev, hr_prev, hloc_prev, hval_prev⟩ :=
      ih (by omega) (fun i hi ↦ hlt i (by omega))
    obtain ⟨c_mid, hdel, hdisc⟩ := r.steps ⟨m, by omega⟩
    have hloc_m1 : (r.configs ⟨m + 1, by omega⟩).loc.val < inst.ta.numLocs :=
      hlt ⟨m + 1, by omega⟩ le_rfl
    have hinv_mid :
        satisfies (restrictClockVal c_mid.val) ((inst.ta.toTA hw).invariant c_prev.loc) := by
      change satisfies (restrictClockVal (c_mid.val : Fin (inst.ta.numClocks + 1) → ℝ≥0))
        (toConstraint inst.ta.numClocks (inst.ta.invariants.getD c_prev.loc.val []))
      refine (@satisfies_restrictClockVal_iff inst.ta.numClocks _ (hinv_wf _ c_prev.loc.isLt)
        (c_mid.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)).mpr ?_
      rw [← inv_at_orig hw c_prev.loc.isLt]
      have hloc_mid : c_mid.loc.val = c_prev.loc.val := by
        rw [hloc_prev]; exact congrArg Fin.val hdel.1
      have hinv_m := c_mid.inv
      change satisfies (c_mid.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)
        (toConstraint (inst.ta.numClocks + 1)
          ((syncToWeakETOpacityRaw inst).invariants.getD c_mid.loc.val [])) at hinv_m
      rwa [hloc_mid] at hinv_m
    let c_mid_A : Config (inst.ta.toTA hw) := ⟨c_prev.loc, restrictClockVal c_mid.val, hinv_mid⟩
    have hdel_A : DelayStep (inst.ta.toTA hw) c_prev (r.delays ⟨m, by omega⟩) c_mid_A := by
      rw [delayStep_iff]
      refine ⟨rfl, ?_⟩
      funext k
      have hk := congrFun hdel.2.1 ⟨k.val, by rw [hC']; omega⟩
      have hp := congrFun hval_prev k
      simpa [c_mid_A, restrictClockVal, shiftVal_def, hp] using hk
    have hr_mid := Reachable.delay hr_prev hdel_A
    rcases hdisc with ⟨⟨ce, hce_mem, hce_eq⟩, hsrc, hdst, hgd, hrst⟩
    have hce_orig : ce ∈ inst.ta.edges := by
      simp only [syncToWeakETOpacityRaw, List.mem_append, List.mem_map, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hce_mem
      rcases hce_mem with (h | ⟨l, hl, rfl⟩) | rfl
      · exact h
      · exfalso
        have hsucc : (⟨m, by omega⟩ : Fin r.len).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
        have hdst_lt : (r.edges ⟨m, by omega⟩).dst.val < inst.ta.numLocs := by
          rw [hdst, hsucc]; exact hloc_m1
        by_cases ht : l ∈ inst.target
        · have hct : inst.target.contains l = true := List.contains_iff_mem.mpr ht
          simp only [hct, ↓reduceIte, ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
            syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
            show l < inst.ta.numLocs + 2 by omega,
            show inst.ta.numLocs < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
          have hdst_eq := congrArg (fun e ↦ e.dst.val) (Option.some.inj hce_eq)
          dsimp only at hdst_eq; omega
        · have hct : inst.target.contains l = false :=
            Bool.eq_false_iff.mpr fun h ↦ ht (List.contains_iff_mem.mp h)
          simp only [hct, Bool.false_eq_true, ↓reduceIte, ConcreteEdge.toEdge?_def,
            syncToWeakETOpacityRaw_numLocs, syncToWeakETOpacityRaw_numClocks,
            syncToWeakETOpacityRaw_numActions,
            show l < inst.ta.numLocs + 2 by omega,
            show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
          have hdst_eq := congrArg (fun e ↦ e.dst.val) (Option.some.inj hce_eq)
          dsimp only at hdst_eq; omega
      · exfalso
        have hsucc : (⟨m, by omega⟩ : Fin r.len).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
        have hdst_lt : (r.edges ⟨m, by omega⟩).dst.val < inst.ta.numLocs := by
          rw [hdst, hsucc]; exact hloc_m1
        simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
          syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
          show inst.ta.numLocs < inst.ta.numLocs + 2 by omega,
          show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
        have hdst_eq := congrArg (fun e ↦ e.dst.val) (Option.some.inj hce_eq)
        dsimp only at hdst_eq; omega
    have hce_wf :
        ce.wellFormedBool inst.ta.numActions inst.ta.numLocs inst.ta.numClocks = true := by
      have hwf := hw
      simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
        List.all_eq_true] at hwf
      exact hwf.1.2 ce hce_orig
    simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hce_wf
    have hact_none : ce.action = none := by
      cases hact : ce.action with
      | none => rfl
      | some a =>
        rw [hact] at hce_wf
        have ha_lt := hce_wf.1.2
        simp only [Option.all_some, hA, Nat.not_lt_zero, decide_false] at ha_lt
        exact absurd ha_lt Bool.false_ne_true
    have hsrc_lt : ce.src < inst.ta.numLocs := hce_wf.1.1.1.1
    have hdst_lt : ce.dst < inst.ta.numLocs := hce_wf.1.1.1.2
    simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
      syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
      show ce.src < inst.ta.numLocs + 2 by omega,
      show ce.dst < inst.ta.numLocs + 2 by omega, ↓reduceDIte, hact_none,
      Option.some.injEq] at hce_eq
    have he_src : ce.src = c_mid.loc.val := by
      have := congrArg (fun e ↦ e.src.val) hce_eq
      simpa [hsrc] using this
    have he_dst : ce.dst = (r.configs ⟨m + 1, by omega⟩).loc.val := by
      have := congrArg (fun e ↦ e.dst.val) hce_eq
      simpa [hdst] using this
    have hinv_next : satisfies (restrictClockVal (r.configs ⟨m + 1, by omega⟩).val)
        ((inst.ta.toTA hw).invariant ⟨(r.configs ⟨m + 1, by omega⟩).loc.val, hloc_m1⟩) := by
      change satisfies
        (restrictClockVal ((r.configs ⟨m + 1, by omega⟩).val : Fin (inst.ta.numClocks + 1) → ℝ≥0))
        (toConstraint inst.ta.numClocks
          (inst.ta.invariants.getD (r.configs ⟨m + 1, by omega⟩).loc.val []))
      refine (@satisfies_restrictClockVal_iff inst.ta.numClocks _ (hinv_wf _ hloc_m1)
        ((r.configs ⟨m + 1, by omega⟩).val : Fin (inst.ta.numClocks + 1) → ℝ≥0)).mpr ?_
      rw [← inv_at_orig hw hloc_m1]
      exact (r.configs ⟨m + 1, by omega⟩).inv
    let c_next_A : Config (inst.ta.toTA hw) :=
      ⟨⟨(r.configs ⟨m + 1, by omega⟩).loc.val, hloc_m1⟩,
        restrictClockVal (r.configs ⟨m + 1, by omega⟩).val, hinv_next⟩
    let e_A : Edge (Fin inst.ta.numActions) (Fin inst.ta.numLocs) (Fin inst.ta.numClocks) :=
      ⟨⟨ce.src, hsrc_lt⟩, toConstraint inst.ta.numClocks ce.guard, none,
        { k | k.val ∈ ce.reset }, ⟨ce.dst, hdst_lt⟩⟩
    have heA_mem : e_A ∈ (inst.ta.toTA hw).edges :=
      ⟨ce, hce_orig, by simp [ConcreteEdge.toEdge?_def, hsrc_lt, hdst_lt, hact_none, e_A]⟩
    have hdisc_A : DiscreteStep (inst.ta.toTA hw) c_mid_A e_A c_next_A := by
      refine ⟨heA_mem, Fin.ext ?_, Fin.ext he_dst, ?_, ?_⟩
      · change ce.src = c_prev.loc.val
        rw [he_src, hloc_prev]; exact congrArg Fin.val hdel.1
      · have hgd_wf : ∀ a ∈ ce.guard, a.clock < inst.ta.numClocks := fun a ha ↦ by
          have := hce_wf.1.1.2 a ha; simpa [ConcreteAtom.wellFormedBool_def] using this
        change satisfies (restrictClockVal (c_mid.val : Fin (inst.ta.numClocks + 1) → ℝ≥0))
          (toConstraint inst.ta.numClocks ce.guard)
        refine (@satisfies_restrictClockVal_iff inst.ta.numClocks _ hgd_wf
          (c_mid.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)).mpr ?_
        have hgd' := hgd; rw [← hce_eq] at hgd'; exact hgd'
      · have hrst' := hrst; rw [← hce_eq] at hrst'
        refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
        · exact hrst'.1 ⟨k.val, by rw [hC']; omega⟩ hk
        · exact hrst'.2 ⟨k.val, by rw [hC']; omega⟩ hk
    have hsum : (∑ k : Fin r.len, if k.val < m then r.delays k else 0) +
        r.delays ⟨m, by omega⟩ =
        ∑ k : Fin r.len, if k.val < m + 1 then r.delays k else 0 := by
      have hsplit : ∀ k : Fin r.len,
          (if k.val < m + 1 then r.delays k else 0) =
            (if k.val < m then r.delays k else 0) +
              (if k = ⟨m, by omega⟩ then r.delays k else 0) := by
        intro k
        by_cases hkm : k.val < m
        · have hne : k ≠ ⟨m, by omega⟩ := fun h ↦ by simp [h] at hkm
          simp [hkm, hne, show k.val < m + 1 by omega]
        · by_cases hkeq : k.val = m
          · have heq : k = ⟨m, by omega⟩ := Fin.ext hkeq; simp [heq]
          · have hne : k ≠ ⟨m, by omega⟩ := fun h ↦ hkeq (congrArg Fin.val h)
            simp [hkm, hne, show ¬ (k.val < m + 1) by omega]
      simp_rw [hsplit, Finset.sum_add_distrib]; simp
    refine ⟨c_next_A, ?_, rfl, rfl⟩
    rw [← hsum]
    exact Reachable.discrete hr_mid hdisc_A

/-- Exact characterization of `privDurations` and `pubDurations` of `syncToWeakETOpacityRaw inst`.
-/
private lemma syncToWeakETOpacityRaw_durations {inst : SyncInstance} (hv : inst.validBool = true)
    (hw : inst.ta.WellFormed) (hw' : (syncToWeakETOpacityRaw inst).WellFormed) (θ : ℝ≥0) :
    (θ ∈ privDurations ((syncToWeakETOpacityRaw inst).toTA hw') ↔
      ∃ c : Config (inst.ta.toTA hw), Reachable (inst.ta.toTA hw) θ c ∧
        c.loc.val ∈ inst.target) ∧
    (θ ∈ pubDurations ((syncToWeakETOpacityRaw inst).toTA hw') ↔
      ∃ c : Config (inst.ta.toTA hw), Reachable (inst.ta.toTA hw) θ c ∧
        c.loc.val ∉ inst.target) := by
  have hL' : (syncToWeakETOpacityRaw inst).numLocs = inst.ta.numLocs + 2 := rfl
  have hC' : (syncToWeakETOpacityRaw inst).numClocks = inst.ta.numClocks + 1 := rfl
  have hinv_wf := inv_clock_lt_of_wf hw
  let cZ : Fin (syncToWeakETOpacityRaw inst).numClocks := ⟨inst.ta.numClocks, by rw [hC']; omega⟩
  have hedge_info : ∀ e ∈ ((syncToWeakETOpacityRaw inst).toTA hw').edges,
      (e.src.val < inst.ta.numLocs ∧ e.dst.val < inst.ta.numLocs) ∨
      (e.src.val < inst.ta.numLocs ∧ e.src.val ∈ inst.target ∧
        e.dst.val = inst.ta.numLocs ∧ cZ ∈ e.reset) ∨
      (e.src.val < inst.ta.numLocs ∧ e.src.val ∉ inst.target ∧
        e.dst.val = inst.ta.numLocs + 1) ∨
      (e.src.val = inst.ta.numLocs ∧ e.dst.val = inst.ta.numLocs + 1 ∧
        ⟨cZ, .eq, 0⟩ ∈ e.guard) := by
    rintro e ⟨ce, hce_mem, hce_eq⟩
    simp only [syncToWeakETOpacityRaw, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hce_mem
    rcases hce_mem with (hce | ⟨l, hl, rfl⟩) | rfl
    · have hwf := hw
      simp only [ConcreteTA.WellFormed_def, ConcreteTA.wellFormedBool_def, Bool.and_eq_true,
        List.all_eq_true] at hwf
      have h1 := hwf.1.2 ce hce
      simp only [ConcreteEdge.wellFormedBool_def, Bool.and_eq_true, decide_eq_true_eq] at h1
      simp only [ConcreteEdge.toEdge?_def] at hce_eq
      split_ifs at hce_eq
      cases hact : ce.action <;> rw [hact] at hce_eq
      · have hEq := Option.some.inj hce_eq; subst hEq
        exact Or.inl ⟨h1.1.1.1.1, h1.1.1.1.2⟩
      · simp only [syncToWeakETOpacityRaw_numActions, Nat.not_lt_zero, ↓reduceDIte] at hce_eq
        cases hce_eq
    · by_cases ht : l ∈ inst.target
      · have hct : inst.target.contains l = true := List.contains_iff_mem.mpr ht
        simp only [hct, ↓reduceIte, ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
          syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
          show l < inst.ta.numLocs + 2 by omega,
          show inst.ta.numLocs < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
        have hEq := Option.some.inj hce_eq; subst hEq
        exact Or.inr (Or.inl ⟨hl, ht, rfl, by change inst.ta.numClocks ∈ [inst.ta.numClocks]; simp⟩)
      · have hct : inst.target.contains l = false :=
          Bool.eq_false_iff.mpr fun h ↦ ht (List.contains_iff_mem.mp h)
        simp only [hct, Bool.false_eq_true, ↓reduceIte, ConcreteEdge.toEdge?_def,
          syncToWeakETOpacityRaw_numLocs, syncToWeakETOpacityRaw_numClocks,
          syncToWeakETOpacityRaw_numActions,
          show l < inst.ta.numLocs + 2 by omega,
          show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
        have hEq := Option.some.inj hce_eq; subst hEq
        exact Or.inr (Or.inr (Or.inl ⟨hl, ht, rfl⟩))
    · simp only [ConcreteEdge.toEdge?_def, syncToWeakETOpacityRaw_numLocs,
        syncToWeakETOpacityRaw_numClocks, syncToWeakETOpacityRaw_numActions,
        show inst.ta.numLocs < inst.ta.numLocs + 2 by omega,
        show inst.ta.numLocs + 1 < inst.ta.numLocs + 2 by omega, ↓reduceDIte] at hce_eq
      have hEq := Option.some.inj hce_eq; subst hEq
      refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
      change (AtomicConstraint.mk (⟨inst.ta.numClocks, by omega⟩ : Fin (inst.ta.numClocks + 1))
        CompOp.eq 0) ∈ toConstraint (inst.ta.numClocks + 1) [⟨inst.ta.numClocks, .eq, 0⟩]
      rw [mem_toConstraint_iff]
      exact ⟨⟨inst.ta.numClocks, .eq, 0⟩, by simp, rfl, rfl, rfl⟩
  have delay_in_A : ∀ {t d : ℝ≥0} {c : Config (inst.ta.toTA hw)}
      {c1 c2 : Config ((syncToWeakETOpacityRaw inst).toTA hw')},
      Reachable (inst.ta.toTA hw) t c → c.loc.val = c1.loc.val →
      c.val = restrictClockVal c1.val →
      DelayStep ((syncToWeakETOpacityRaw inst).toTA hw') c1 d c2 →
      ∃ c' : Config (inst.ta.toTA hw), Reachable (inst.ta.toTA hw) (t + d) c' ∧
        c'.loc.val = c.loc.val := by
    intro t d c c1 c2 hr hloc hval hdel
    have hinv : satisfies (restrictClockVal c2.val) ((inst.ta.toTA hw).invariant c.loc) := by
      change satisfies (restrictClockVal (c2.val : Fin (inst.ta.numClocks + 1) → ℝ≥0))
        (toConstraint inst.ta.numClocks (inst.ta.invariants.getD c.loc.val []))
      refine (@satisfies_restrictClockVal_iff inst.ta.numClocks _ (hinv_wf _ c.loc.isLt)
        (c2.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)).mpr ?_
      rw [← inv_at_orig hw c.loc.isLt]
      have hloc2 : c2.loc.val = c.loc.val := by rw [hloc]; exact congrArg Fin.val hdel.1
      have hinv2 := c2.inv
      change satisfies (c2.val : Fin (inst.ta.numClocks + 1) → ℝ≥0)
        (toConstraint (inst.ta.numClocks + 1)
          ((syncToWeakETOpacityRaw inst).invariants.getD c2.loc.val [])) at hinv2
      rwa [hloc2] at hinv2
    let c' : Config (inst.ta.toTA hw) := ⟨c.loc, restrictClockVal c2.val, hinv⟩
    have hdelA : DelayStep (inst.ta.toTA hw) c d c' := by
      rw [delayStep_iff]
      refine ⟨rfl, ?_⟩
      funext k
      have hk := congrFun hdel.2.1 ⟨k.val, by rw [hC']; omega⟩
      have hv1 := congrFun hval k
      simpa [c', restrictClockVal, shiftVal_def, hv1] using hk
    exact ⟨c', Reachable.delay hr hdelA, rfl⟩
  constructor
  · constructor
    · rintro ⟨r, ⟨i_priv, hpriv⟩, rfl⟩
      change (r.configs i_priv).loc.val ∈ [inst.ta.numLocs] at hpriv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpriv
      have hlast : (r.configs (Fin.last r.len)).loc.val = inst.ta.numLocs + 1 := by
        have hf := r.final_last
        change (r.configs (Fin.last r.len)).loc.val ∈ [inst.ta.numLocs + 1] at hf
        simpa using hf
      have h0_lt : (r.configs 0).loc.val < inst.ta.numLocs := by
        rw [r.init_eq]
        exact (inst.ta.toTA hw).init.isLt
      have hi_pos : 0 < i_priv.val := by
        by_contra h0
        have : i_priv = 0 := Fin.ext (by change i_priv.val = 0; omega)
        subst this; omega
      have hi_lt : i_priv.val < r.len := by
        by_contra hge
        have : i_priv = Fin.last r.len := Fin.ext (by simp; omega)
        subst this; omega
      obtain ⟨cmid_last, hdel_last, hdisc_last⟩ := r.steps ⟨i_priv.val, hi_lt⟩
      have hmid_last_loc : cmid_last.loc.val = inst.ta.numLocs := by
        have := congrArg Fin.val hdel_last.1
        simpa [hpriv] using this
      have hstep_last_info := hedge_info _ hdisc_last.1
      have hsrc_last : (r.edges ⟨i_priv.val, hi_lt⟩).src.val = inst.ta.numLocs := by
        rw [hdisc_last.2.1]; exact hmid_last_loc
      have hlast_cases : (r.edges ⟨i_priv.val, hi_lt⟩).dst.val = inst.ta.numLocs + 1 ∧
          ⟨cZ, .eq, 0⟩ ∈ (r.edges ⟨i_priv.val, hi_lt⟩).guard := by
        rcases hstep_last_info with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hdst, hgd⟩
        · omega
        · omega
        · omega
        · exact ⟨hdst, hgd⟩
      have hi_succ_eq : i_priv.val + 1 = r.len := by
        by_contra hne
        have hlt_len : i_priv.val + 1 < r.len := by omega
        have hnf := r.nonfinal_init ⟨i_priv.val + 1, hlt_len⟩
        change ¬ ((r.configs ⟨i_priv.val + 1, _⟩).loc.val ∈ [inst.ta.numLocs + 1]) at hnf
        have hd : (r.configs ⟨i_priv.val + 1, by omega⟩).loc.val = inst.ta.numLocs + 1 := by
          have := congrArg Fin.val hdisc_last.2.2.1
          simpa [hlast_cases.1] using this.symm
        exact hnf (by simp [hd])
      obtain ⟨cmid_prev, hdel_prev, hdisc_prev⟩ := r.steps ⟨i_priv.val - 1, by omega⟩
      have hdst_prev : (r.edges ⟨i_priv.val - 1, by omega⟩).dst.val = inst.ta.numLocs := by
        have := congrArg Fin.val hdisc_prev.2.2.1
        have heq : (⟨i_priv.val - 1, by omega⟩ : Fin r.len).succ = i_priv :=
          Fin.ext (by simp; omega)
        rw [heq] at this; exact this.trans hpriv
      have hprev_info := hedge_info _ hdisc_prev.1
      have hprev_cases : (r.edges ⟨i_priv.val - 1, by omega⟩).src.val < inst.ta.numLocs ∧
          (r.edges ⟨i_priv.val - 1, by omega⟩).src.val ∈ inst.target ∧
          cZ ∈ (r.edges ⟨i_priv.val - 1, by omega⟩).reset := by
        rcases hprev_info with ⟨_, h⟩ | ⟨hs, ht, _, hr⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
        · omega
        · exact ⟨hs, ht, hr⟩
        · omega
        · omega
      have hz0 : (r.configs i_priv).val cZ = 0 := by
        have h1 := hdisc_prev.2.2.2.2.1 cZ hprev_cases.2.2
        have heq : (⟨i_priv.val - 1, by omega⟩ : Fin r.len).succ = i_priv :=
          Fin.ext (by simp; omega)
        rwa [heq] at h1
      have hd_last0 : r.delays ⟨i_priv.val, hi_lt⟩ = 0 := by
        have hgd0 := hdisc_last.2.2.2.1 _ hlast_cases.2
        have hshift := congrFun hdel_last.2.1 cZ
        change cmid_last.val cZ = (0 : ℕ) at hgd0
        have heq : (⟨i_priv.val, hi_lt⟩ : Fin r.len).castSucc = i_priv := Fin.ext rfl
        rw [heq] at hshift
        simp only [shiftVal_def, hz0, zero_add] at hshift
        rw [hshift] at hgd0; simpa using hgd0
      have hpref_lt : ∀ j : Fin (r.len + 1), j.val ≤ i_priv.val - 1 →
          (r.configs j).loc.val < inst.ta.numLocs := by
        intro j hj
        by_contra hge
        have hjlt : j.val < r.len := by omega
        have hnf := r.nonfinal_init ⟨j.val, hjlt⟩
        change ¬ ((r.configs ⟨j.val, _⟩).loc.val ∈ [inst.ta.numLocs + 1]) at hnf
        have hjL : (r.configs j).loc.val = inst.ta.numLocs := by
          have hlt2 : (r.configs j).loc.val < inst.ta.numLocs + 2 := (r.configs j).loc.isLt
          have hne : (r.configs j).loc.val ≠ inst.ta.numLocs + 1 := fun heq ↦ hnf (by simp [heq])
          omega
        obtain ⟨cm, hdm, hdim⟩ := r.steps ⟨j.val, hjlt⟩
        have hsrcm : (r.edges ⟨j.val, hjlt⟩).src.val = inst.ta.numLocs := by
          rw [hdim.2.1, hdm.1]; exact hjL
        have hdstm : (r.edges ⟨j.val, hjlt⟩).dst.val = inst.ta.numLocs + 1 := by
          rcases hedge_info _ hdim.1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hd, _⟩ <;> omega
        have hnf1 := r.nonfinal_init ⟨j.val + 1, by omega⟩
        change ¬ ((r.configs ⟨j.val + 1, _⟩).loc.val ∈ [inst.ta.numLocs + 1]) at hnf1
        have hloc1 : (r.configs ⟨j.val + 1, by omega⟩).loc.val = inst.ta.numLocs + 1 := by
          have := congrArg Fin.val hdim.2.2.1; simpa [hdstm] using this.symm
        exact hnf1 (by simp [hloc1])
      obtain ⟨c_pref, hr_pref, hloc_pref, hval_pref⟩ :=
        project_prefix_to_reachable hv hw hw' r (by omega : i_priv.val - 1 ≤ r.len) hpref_lt
      obtain ⟨c_fin, hr_fin, hloc_fin⟩ :=
        delay_in_A hr_pref hloc_pref hval_pref hdel_prev
      have hdur_eq :
          (∑ k : Fin r.len, if k.val < i_priv.val - 1 then r.delays k else 0) +
            r.delays ⟨i_priv.val - 1, by omega⟩ = r.duration := by
        simp only [Run.duration_def]
        have hsplit : ∀ k : Fin r.len,
            r.delays k =
              (if k.val < i_priv.val - 1 then r.delays k else 0) +
              (if k = ⟨i_priv.val - 1, by omega⟩ then r.delays k else 0) := by
          intro k
          have hklt := k.isLt
          by_cases hk1 : k.val < i_priv.val - 1
          · have hne : k ≠ ⟨i_priv.val - 1, by omega⟩ := fun h ↦ by simp [h] at hk1
            simp [hk1, hne]
          · by_cases hk2 : k.val = i_priv.val - 1
            · have heq : k = ⟨i_priv.val - 1, by omega⟩ := Fin.ext hk2; simp [heq]
            · have hkeq : k = ⟨i_priv.val, hi_lt⟩ := Fin.ext (by dsimp; omega)
              simp [hkeq, hd_last0]
        conv_rhs => rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
        rw [Finset.sum_add_distrib]; simp
      refine ⟨c_fin, hdur_eq ▸ hr_fin, ?_⟩
      have hloc_eq : c_fin.loc.val = (r.edges ⟨i_priv.val - 1, by omega⟩).src.val := by
        rw [hloc_fin, hloc_pref, hdisc_prev.2.1]
        exact (congrArg Fin.val hdel_prev.1).symm
      rw [hloc_eq]; exact hprev_cases.2.1
    · rintro ⟨c, hr, htarg⟩
      obtain ⟨ρ, htime, hloc, _, hlt_all⟩ := lift_reachable_to_partialRun hv hw hw' hr
      rw [← htime]
      exact partialRun_to_run_priv hv hw hw' ρ hlt_all (hloc.symm ▸ htarg)
  · constructor
    · rintro ⟨r, hnp, rfl⟩
      have hlast : (r.configs (Fin.last r.len)).loc.val = inst.ta.numLocs + 1 := by
        have hf := r.final_last
        change (r.configs (Fin.last r.len)).loc.val ∈ [inst.ta.numLocs + 1] at hf
        simpa using hf
      have h0_lt : (r.configs 0).loc.val < inst.ta.numLocs := by
        rw [r.init_eq]
        exact (inst.ta.toTA hw).init.isLt
      have hlen_pos : 0 < r.len := by
        by_contra h0
        have : Fin.last r.len = 0 := Fin.ext (by simp; omega)
        rw [this] at hlast; omega
      have hpref_lt : ∀ j : Fin (r.len + 1), j.val ≤ r.len - 1 →
          (r.configs j).loc.val < inst.ta.numLocs := by
        intro j hj
        have hnf := r.nonfinal_init ⟨j.val, by omega⟩
        change ¬ ((r.configs ⟨j.val, _⟩).loc.val ∈ [inst.ta.numLocs + 1]) at hnf
        have hnotL : (r.configs j).loc.val ≠ inst.ta.numLocs := fun h ↦
          hnp ⟨j, by change (r.configs j).loc.val ∈ [inst.ta.numLocs]; simp [h]⟩
        have hnotF : (r.configs j).loc.val ≠ inst.ta.numLocs + 1 := fun h ↦ hnf (by simp [h])
        have hlt2 : (r.configs j).loc.val < inst.ta.numLocs + 2 := (r.configs j).loc.isLt
        omega
      obtain ⟨c_pref, hr_pref, hloc_pref, hval_pref⟩ :=
        project_prefix_to_reachable hv hw hw' r (by omega : r.len - 1 ≤ r.len) hpref_lt
      obtain ⟨cmid, hdel, hdisc⟩ := r.steps ⟨r.len - 1, by omega⟩
      have hsrc_lt : (r.edges ⟨r.len - 1, by omega⟩).src.val < inst.ta.numLocs := by
        rw [hdisc.2.1, hdel.1]; exact hpref_lt ⟨r.len - 1, by omega⟩ le_rfl
      have hdst_F : (r.edges ⟨r.len - 1, by omega⟩).dst.val = inst.ta.numLocs + 1 := by
        have := congrArg Fin.val hdisc.2.2.1
        have heq : (⟨r.len - 1, by omega⟩ : Fin r.len).succ = Fin.last r.len :=
          Fin.ext (by simp; omega)
        rw [heq] at this; exact this.trans hlast
      have hntarg : (r.edges ⟨r.len - 1, by omega⟩).src.val ∉ inst.target := by
        rcases hedge_info _ hdisc.1 with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, hnt, _⟩ | ⟨h, _, _⟩ <;> omega
      obtain ⟨c_fin, hr_fin, hloc_fin⟩ := delay_in_A hr_pref hloc_pref hval_pref hdel
      have hdur_eq :
          (∑ k : Fin r.len, if k.val < r.len - 1 then r.delays k else 0) +
            r.delays ⟨r.len - 1, by omega⟩ = r.duration := by
        simp only [Run.duration_def]
        have hsplit : ∀ k : Fin r.len,
            r.delays k =
              (if k.val < r.len - 1 then r.delays k else 0) +
              (if k = ⟨r.len - 1, by omega⟩ then r.delays k else 0) := by
          intro k
          have hklt := k.isLt
          by_cases hk1 : k.val < r.len - 1
          · have hne : k ≠ ⟨r.len - 1, by omega⟩ := fun h ↦ by simp [h] at hk1
            simp [hk1, hne]
          · have heq : k = ⟨r.len - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            simp [heq]
        conv_rhs => rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
        rw [Finset.sum_add_distrib]; simp
      refine ⟨c_fin, hdur_eq ▸ hr_fin, ?_⟩
      have hloc_eq : c_fin.loc.val = (r.edges ⟨r.len - 1, by omega⟩).src.val := by
        rw [hloc_fin, hloc_pref, hdisc.2.1]
        exact (congrArg Fin.val hdel.1).symm
      rw [hloc_eq]; exact hntarg
    · rintro ⟨c, hr, hntarg⟩
      obtain ⟨ρ, htime, hloc, _, hlt_all⟩ := lift_reachable_to_partialRun hv hw hw' hr
      rw [← htime]
      exact partialRun_to_run_pub hv hw hw' ρ hlt_all (hloc.symm ▸ hntarg)

/-- Correctness of the reduction `syncToWeakETOpacity` (`ET-opacity.tex:1443-1484`):
`A'` is not weakly ET-opaque if and only if `(A, P) ∈ SyncProblem`. -/
theorem syncToWeakETOpacity_mem_compl_iff (inst : SyncInstance) :
    syncToWeakETOpacity inst ∈ WeakETOpacityTAᶜ ↔ inst ∈ SyncProblem := by
  by_cases hv : inst.validBool = true
  · have hw' : (syncToWeakETOpacityRaw inst).WellFormed := syncToWeakETOpacityRaw_wellFormed hv
    obtain ⟨hw, hA, hP, hF⟩ := (SyncInstance.validBool_eq_true_iff inst).mp hv
    have hfin_empty : (inst.ta.toTA hw).final = ∅ := by
      ext l; simp [ConcreteTA.toTA_def, hF]
    simp only [syncToWeakETOpacity, hv, ↓reduceIte, Set.mem_compl_iff]
    change (¬ ∃ hw'' : (syncToWeakETOpacityRaw inst).WellFormed,
      WeaklyETOpaque ((syncToWeakETOpacityRaw inst).toTA hw'')) ↔ inst ∈ SyncProblem
    rw [not_exists]
    constructor
    · intro hnot
      have hnw : ¬ WeaklyETOpaque ((syncToWeakETOpacityRaw inst).toTA hw') := hnot hw'
      rw [WeaklyETOpaque_def, Set.subset_def] at hnw
      push Not at hnw
      obtain ⟨θ, hpriv, hnpub⟩ := hnw
      have hdur := syncToWeakETOpacityRaw_durations hv hw hw' θ
      obtain ⟨c, hr, htarg⟩ := hdur.1.mp hpriv
      refine ⟨hw, hA, hP, hF, θ, ?_, ?_⟩
      · obtain ⟨ρ, htime, hcfg⟩ := (reachable_iff_partialRun hfin_empty θ c).mp hr
        exact ⟨ρ, htime, hcfg ▸ htarg⟩
      · intro ρ htime
        by_contra hntarg
        have hr' : Reachable (inst.ta.toTA hw) θ ρ.curConfig :=
          (reachable_iff_partialRun hfin_empty θ ρ.curConfig).mpr ⟨ρ, htime, rfl⟩
        exact hnpub (hdur.2.mpr ⟨ρ.curConfig, hr', hntarg⟩)
    · rintro ⟨_, _, _, _, θ, ⟨ρ0, htime0, htarg0⟩, hall⟩ hw''
      have hdur := syncToWeakETOpacityRaw_durations hv hw hw'' θ
      intro hweak
      have hr0 : Reachable (inst.ta.toTA hw) θ ρ0.curConfig :=
        (reachable_iff_partialRun hfin_empty θ ρ0.curConfig).mpr ⟨ρ0, htime0, rfl⟩
      have hpriv : θ ∈ privDurations ((syncToWeakETOpacityRaw inst).toTA hw'') :=
        hdur.1.mpr ⟨ρ0.curConfig, hr0, htarg0⟩
      obtain ⟨c, hr, hntarg⟩ := hdur.2.mp (hweak hpriv)
      obtain ⟨ρ, htime, hcfg⟩ := (reachable_iff_partialRun hfin_empty θ c).mp hr
      exact hntarg (hcfg ▸ hall ρ htime)
  · have hvf : inst.validBool = false := Bool.eq_false_iff.mpr hv
    simp only [syncToWeakETOpacity, hvf, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
    constructor
    · intro h; exact absurd trivialWeakOpaqueTA_mem_weakETOpacityTA h
    · rintro ⟨hw, hA, hP, hF, _⟩
      exact absurd ((SyncInstance.validBool_eq_true_iff inst).mpr ⟨hw, hA, hP, hF⟩) hv

/-! ### Part 4: Polynomial-time computability of `syncToWeakETOpacity` -/

private lemma pt_containsNat_sync :
    ComputableInPolyTime (fun p : SyncInstance × ℕ ↦ p.1.target.contains p.2)
      (encPair encSyncInstance encUnary) encBool := by
  let encP := encPair encSyncInstance encUnary
  have hp1 := ComputableInPolyTime.fst encSyncInstance encUnary
  have hp2 := ComputableInPolyTime.snd encSyncInstance encUnary
  have htarg : ComputableInPolyTime SyncInstance.target encSyncInstance encUnaryList := by fun_prop
  have hpred : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.2 = q.1))
      (encPair encUnary encUnary) encBool := by fun_prop
  have hany := ComputableInPolyTime.anyWith (encIn := encP) (encP := encUnary) (encA := encUnary)
    hpred hp2 (htarg.comp hp1)
  refine hany.of_enc_eq fun p ↦ congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨p.2, h, rfl⟩, fun ⟨x, hx, hxp⟩ ↦ hxp ▸ hx⟩

/-- `syncToWeakETOpacity` is computable in polynomial time. -/
theorem computableInPolyTime_syncToWeakETOpacity :
    ComputableInPolyTime syncToWeakETOpacity encSyncInstance encConcreteTA := by
  have hta : ComputableInPolyTime SyncInstance.ta encSyncInstance encConcreteTA := by fun_prop
  have hvalid : ComputableInPolyTime SyncInstance.validBool encSyncInstance encBool := by
    unfold SyncInstance.validBool
    have hwf : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.wellFormedBool)
        encSyncInstance encBool := computableInPolyTime_wellFormedBool.comp hta
    have hact : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numActions == 0)
        encSyncInstance encBool := by fun_prop
    have hpriv : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.privLocs.isEmpty)
        encSyncInstance encBool := by fun_prop
    have hfin : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.finalLocs.isEmpty)
        encSyncInstance encBool := by fun_prop
    fun_prop
  have hraw : ComputableInPolyTime syncToWeakETOpacityRaw encSyncInstance encConcreteTA := by
    unfold syncToWeakETOpacityRaw
    have hL : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numLocs)
        encSyncInstance encUnary := by fun_prop
    have hC : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numClocks)
        encSyncInstance encUnary := by fun_prop
    have hL1 : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numLocs + 1)
        encSyncInstance encUnary :=
      ComputableInPolyTime.unary_add.comp (hL.prod (ComputableInPolyTime.const 1))
    have hL2 : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numLocs + 2)
        encSyncInstance encUnary :=
      ComputableInPolyTime.unary_add.comp (hL.prod (ComputableInPolyTime.const 2))
    have hC1 : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.numClocks + 1)
        encSyncInstance encUnary :=
      ComputableInPolyTime.unary_add.comp (hC.prod (ComputableInPolyTime.const 1))
    have hinit : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.initLoc)
        encSyncInstance encUnary := by fun_prop
    have horigInvs : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.invariants)
        encSyncInstance encConcreteInvList := by fun_prop
    have hinvs : ComputableInPolyTime
        (fun inst : SyncInstance ↦ inst.ta.invariants ++ ([ [], [] ] : List (List ConcreteAtom)))
        encSyncInstance encConcreteInvList :=
      computableInPolyTime_append_comp horigInvs (ComputableInPolyTime.const [[], []])
    have hexit_step : ComputableInPolyTime
        (fun p : SyncInstance × ℕ ↦
          if p.1.target.contains p.2 then
            (⟨p.2, [], none, [p.1.ta.numClocks], p.1.ta.numLocs⟩ : ConcreteEdge)
          else
            (⟨p.2, [], none, [], p.1.ta.numLocs + 1⟩ : ConcreteEdge))
        (encPair encSyncInstance encUnary) encConcreteEdge := by
      let encP := encPair encSyncInstance encUnary
      have hp1 := ComputableInPolyTime.fst encSyncInstance encUnary
      have hp2 := ComputableInPolyTime.snd encSyncInstance encUnary
      have hT : ComputableInPolyTime
          (fun p : SyncInstance × ℕ ↦
            (⟨p.2, [], none, [p.1.ta.numClocks], p.1.ta.numLocs⟩ : ConcreteEdge))
          encP encConcreteEdge :=
        computableInPolyTime_concreteEdge_mk hp2 (ComputableInPolyTime.const [])
          (ComputableInPolyTime.const none)
          (computableInPolyTime_cons_comp (hC.comp hp1) (ComputableInPolyTime.const []))
          (hL.comp hp1)
      have hF : ComputableInPolyTime
          (fun p : SyncInstance × ℕ ↦
            (⟨p.2, [], none, [], p.1.ta.numLocs + 1⟩ : ConcreteEdge))
          encP encConcreteEdge :=
        computableInPolyTime_concreteEdge_mk hp2 (ComputableInPolyTime.const [])
          (ComputableInPolyTime.const none) (ComputableInPolyTime.const [])
          (hL1.comp hp1)
      exact ComputableInPolyTime.ite pt_containsNat_sync hT hF
    have hrangeL : ComputableInPolyTime (fun inst : SyncInstance ↦ List.range inst.ta.numLocs)
        encSyncInstance encUnaryList := by fun_prop
    have hexits : ComputableInPolyTime
        (fun inst : SyncInstance ↦
          (List.range inst.ta.numLocs).map fun l ↦
            if inst.target.contains l then
              (⟨l, [], none, [inst.ta.numClocks], inst.ta.numLocs⟩ : ConcreteEdge)
            else
              (⟨l, [], none, [], inst.ta.numLocs + 1⟩ : ConcreteEdge))
        encSyncInstance encConcreteEdgeList :=
      ComputableInPolyTime.mapWith (encIn := encSyncInstance) (encP := encSyncInstance)
        (encA := encUnary) (encB := encConcreteEdge) hexit_step ComputableInPolyTime.id' hrangeL
    have hatomC0 : ComputableInPolyTime
        (fun inst : SyncInstance ↦ ConcreteAtom.mk inst.ta.numClocks .eq 0)
        encSyncInstance encConcreteAtom := by fun_prop
    have hlastEdge : ComputableInPolyTime
        (fun inst : SyncInstance ↦
          (⟨inst.ta.numLocs, [⟨inst.ta.numClocks, CompOp.eq, 0⟩], none, [],
              inst.ta.numLocs + 1⟩ : ConcreteEdge))
        encSyncInstance encConcreteEdge :=
      computableInPolyTime_concreteEdge_mk hL
        (computableInPolyTime_cons_comp hatomC0 (ComputableInPolyTime.const []))
        (ComputableInPolyTime.const none) (ComputableInPolyTime.const []) hL1
    have hlast : ComputableInPolyTime
        (fun inst : SyncInstance ↦
          ([⟨inst.ta.numLocs, [⟨inst.ta.numClocks, CompOp.eq, 0⟩], none, [],
              inst.ta.numLocs + 1⟩] : List ConcreteEdge))
        encSyncInstance encConcreteEdgeList :=
      computableInPolyTime_cons_comp hlastEdge (ComputableInPolyTime.const [])
    have horigEdges : ComputableInPolyTime (fun inst : SyncInstance ↦ inst.ta.edges)
        encSyncInstance encConcreteEdgeList := by fun_prop
    have hedges := computableInPolyTime_append_comp
      (computableInPolyTime_append_comp horigEdges hexits) hlast
    have hpriv := computableInPolyTime_cons_comp hL (ComputableInPolyTime.const [])
    have hfin := computableInPolyTime_cons_comp hL1 (ComputableInPolyTime.const [])
    exact computableInPolyTime_concreteTA_mk
      (ComputableInPolyTime.const 0) hL2 hC1 hinit hpriv hfin hinvs hedges
  unfold syncToWeakETOpacity
  exact ComputableInPolyTime.ite hvalid hraw (ComputableInPolyTime.const trivialWeakOpaqueTA)

/-- Polynomial-time many-one reduction `SyncProblem ≤_P WeakETOpacityTAᶜ`
(`ET-opacity.tex:1395-1484`). -/
theorem polyTimeReducible_sync_weakETOpacity_compl :
    PolyTimeReducible encSyncInstance encConcreteTA SyncProblem WeakETOpacityTAᶜ :=
  ⟨syncToWeakETOpacity, computableInPolyTime_syncToWeakETOpacity,
    fun inst ↦ (syncToWeakETOpacity_mem_compl_iff inst).symm⟩

end Papers.arxiv_2610_15478
