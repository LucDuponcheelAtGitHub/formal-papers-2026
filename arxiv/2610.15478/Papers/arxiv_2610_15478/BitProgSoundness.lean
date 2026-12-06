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
import Mathlib.Tactic.Linarith

/-!
# Backward Soundness of `compileBitProg`

This file proves the structural reachability invariant `compileBitProg_inv_reachable` and the exact
characterization `compileBitProg_mem_syncProblem_iff`:
`compileBitProg P ∈ SyncProblem ↔ ∃ t : ℕ, ¬ P.BadTick t`.
-/

open scoped NNReal

public section

namespace Papers.arxiv_2610_15478

/-! ### Track specification and edge-localization helpers -/

/-- The unique `(override, nextPc)` pair for track `tr ∈ {0, 1}` of instruction `ins` at `pc`. -/
private def bpTrackSpec (pc tr : ℕ) : BitInstr → Option (Option (ℕ × Bool) × ℕ)
  | .setConst dst val next => if tr = 0 then some (some (dst, val), next) else none
  | .nondet dst next =>
      if tr = 0 then some (some (dst, false), next)
      else if tr = 1 then some (some (dst, true), next) else none
  | .nand _ _ dst next =>
      if tr = 0 then some (some (dst, false), next)
      else if tr = 1 then some (some (dst, true), next) else none
  | .branch _ nF nT =>
      if tr = 0 then some (none, nF) else if tr = 1 then some (none, nT) else none
  | .waitUntil _ next =>
      if tr = 0 then some (none, pc) else if tr = 1 then some (none, next) else none
  | .markBad next => if tr = 0 then some (none, next) else none
  | .halt => none

private lemma bpTrackEdges_src_range {R M pc tr : ℕ} {ov : Option (ℕ × Bool)} {nextPc : ℕ}
    {e : ConcreteEdge} (he : e ∈ bpTrackEdges R M pc tr ov nextPc) :
    6 + pc * bpBlockLen R + 1 + tr * (2 * R + 2) ≤ e.src ∧
    e.src < 6 + pc * bpBlockLen R + 1 + (tr + 1) * (2 * R + 2) := by
  have hmul : (tr + 1) * (2 * R + 2) = tr * (2 * R + 2) + (2 * R + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hmul]
  simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((⟨i, hi, he⟩ | rfl) | ⟨i, hi, he⟩) | rfl
  · cases ov with
    | none =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (simp only [bpP1Loc_def]; omega)
    | some dv =>
      rcases dv with ⟨d, val⟩; dsimp only at he
      split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      · subst he; simp only [bpP1Loc_def]; omega
      · subst he; simp only [bpP1Loc_def]; omega
      · rcases he with rfl | rfl <;> (simp only [bpP1Loc_def]; omega)
  · simp only [bpP1Loc_def]; omega
  · rcases he with rfl | rfl <;> (simp only [bpP2Loc_def]; omega)
  · simp only [bpP2Loc_def]; omega

private lemma bpInstrEdges_src_range {R M pc : ℕ} {ins : BitInstr} {e : ConcreteEdge}
    (he : e ∈ bpInstrEdges R M pc ins) :
    6 + pc * bpBlockLen R ≤ e.src ∧ e.src < 6 + (pc + 1) * bpBlockLen R := by
  have hblk : ∀ {tr ov nextPc}, tr < 2 → e ∈ bpTrackEdges R M pc tr ov nextPc →
      6 + pc * bpBlockLen R ≤ e.src ∧ e.src < 6 + (pc + 1) * bpBlockLen R := by
    intro tr ov nextPc htr h
    have hr := bpTrackEdges_src_range h
    have htr_le : tr + 1 ≤ 2 := by omega
    have hmul : (tr + 1) * (2 * R + 2) ≤ 2 * (2 * R + 2) := Nat.mul_le_mul_right _ htr_le
    simp only [bpBlockLen_def] at hr ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega
  cases ins <;>
    simp only [bpInstrEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
  · rcases he with ((rfl | rfl) | h) | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
    · exact hblk (by omega) h
  · rcases he with ((rfl | rfl | rfl) | h) | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
    · exact hblk (by omega) h
  · rcases he with ((rfl | rfl) | h) | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
    · exact hblk (by omega) h
  · rcases he with ((rfl | rfl) | h) | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
    · exact hblk (by omega) h
  · rcases he with (rfl | rfl) | h
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega
    · exact hblk (by omega) h
  · subst he; simp only [bpBlockLen_def]; rw [Nat.add_mul, Nat.one_mul]; omega

private lemma edge_in_block_of_src {P : BitProg} {pc : ℕ} {ce : ConcreteEdge}
    (hce : ce ∈ (compileBitProg P).ta.edges)
    (hlo : 6 + pc * bpBlockLen P.numRegs ≤ ce.src)
    (hhi : ce.src < 6 + (pc + 1) * bpBlockLen P.numRegs) :
    ce ∈ bpInstrEdges P.numRegs P.instrs.length pc (P.instrs.getD pc .halt) := by
  simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hce
  rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc', _, hce'⟩
  · dsimp only at hlo; omega
  · dsimp only at hlo; omega
  · dsimp only at hlo; omega
  · dsimp only at hlo; omega
  · dsimp only at hlo; omega
  · dsimp only at hlo; omega
  · have hr := bpInstrEdges_src_range hce'
    have hpc_eq : pc' = pc := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (pc' + 1) * bpBlockLen P.numRegs ≤ pc * bpBlockLen P.numRegs :=
          Nat.mul_le_mul_right _ hlt
        omega
      · have h1 : (pc + 1) * bpBlockLen P.numRegs ≤ pc' * bpBlockLen P.numRegs :=
          Nat.mul_le_mul_right _ hgt
        omega
    subst hpc_eq
    exact hce'

private lemma edge_in_track_of_src {P : BitProg} {pc tr : ℕ} (htr : tr < 2)
    {ov : Option (ℕ × Bool)} {nextPc : ℕ} {ce : ConcreteEdge}
    (hspec : bpTrackSpec pc tr (P.instrs.getD pc .halt) = some (ov, nextPc))
    (hce : ce ∈ (compileBitProg P).ta.edges)
    (hlo : 6 + pc * bpBlockLen P.numRegs + 1 + tr * (2 * P.numRegs + 2) ≤ ce.src)
    (hhi : ce.src < 6 + pc * bpBlockLen P.numRegs + 1 + (tr + 1) * (2 * P.numRegs + 2)) :
    ce ∈ bpTrackEdges P.numRegs P.instrs.length pc tr ov nextPc := by
  set R := P.numRegs
  have htr_le : tr + 1 ≤ 2 := by omega
  have hmul : (tr + 1) * (2 * R + 2) ≤ 2 * (2 * R + 2) := Nat.mul_le_mul_right _ htr_le
  have hlo_blk : 6 + pc * bpBlockLen R ≤ ce.src := by
    have : 0 ≤ tr * (2 * R + 2) := Nat.zero_le _; omega
  have hhi_blk : ce.src < 6 + (pc + 1) * bpBlockLen R := by
    simp only [bpBlockLen_def] at hlo hhi ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
  have hins := edge_in_block_of_src hce hlo_blk hhi_blk
  have hdisj : ∀ {tr' ov' nextPc'}, tr' ≠ tr →
      ce ∉ bpTrackEdges R P.instrs.length pc tr' ov' nextPc' := by
    intro tr' ov' nextPc' hne hmem
    have hr := bpTrackEdges_src_range hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (tr' + 1) * (2 * R + 2) ≤ tr * (2 * R + 2) := Nat.mul_le_mul_right _ hlt
      omega
    · have : (tr + 1) * (2 * R + 2) ≤ tr' * (2 * R + 2) := Nat.mul_le_mul_right _ hgt
      omega
  have hne_entry : ce.src ≠ 6 + pc * bpBlockLen R := by
    have : 0 ≤ tr * (2 * R + 2) := Nat.zero_le _; omega
  cases hcur : P.instrs.getD pc .halt <;>
    rw [hcur] at hspec hins <;>
    simp only [bpInstrEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
  · simp only [bpTrackSpec] at hspec
    split_ifs at hspec with h0
    subst h0; simp only [Option.some.injEq, Prod.mk.injEq] at hspec
    rcases hspec with ⟨rfl, rfl⟩
    rcases hins with rfl | h
    · exact absurd rfl hne_entry
    · exact h
  · simp only [bpTrackSpec] at hspec
    rcases hins with ((rfl | rfl) | h0) | h1
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · have ht0 : tr = 0 := by by_contra hne; exact hdisj (Ne.symm hne) h0
      subst ht0; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h0
    · have ht1 : tr = 1 := by by_contra hne; exact hdisj (Ne.symm hne) h1
      subst ht1; simp only [Nat.one_ne_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h1
  · simp only [bpTrackSpec] at hspec
    rcases hins with ((rfl | rfl | rfl) | h0) | h1
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · have ht0 : tr = 0 := by by_contra hne; exact hdisj (Ne.symm hne) h0
      subst ht0; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h0
    · have ht1 : tr = 1 := by by_contra hne; exact hdisj (Ne.symm hne) h1
      subst ht1; simp only [Nat.one_ne_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h1
  · simp only [bpTrackSpec] at hspec
    rcases hins with ((rfl | rfl) | h0) | h1
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · have ht0 : tr = 0 := by by_contra hne; exact hdisj (Ne.symm hne) h0
      subst ht0; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h0
    · have ht1 : tr = 1 := by by_contra hne; exact hdisj (Ne.symm hne) h1
      subst ht1; simp only [Nat.one_ne_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h1
  · simp only [bpTrackSpec] at hspec
    rcases hins with ((rfl | rfl) | h0) | h1
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · have ht0 : tr = 0 := by by_contra hne; exact hdisj (Ne.symm hne) h0
      subst ht0; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h0
    · have ht1 : tr = 1 := by by_contra hne; exact hdisj (Ne.symm hne) h1
      subst ht1; simp only [Nat.one_ne_zero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hspec
      rcases hspec with ⟨rfl, rfl⟩; exact h1
  · simp only [bpTrackSpec] at hspec
    split_ifs at hspec with h0
    subst h0; simp only [Option.some.injEq, Prod.mk.injEq] at hspec
    rcases hspec with ⟨rfl, rfl⟩
    rcases hins with (rfl | rfl) | h
    · exact absurd rfl hne_entry
    · exact absurd rfl hne_entry
    · exact h
  · simp [bpTrackSpec] at hspec

/-! ### Structural reachability invariant -/

/-- Structural invariant characterizing every reachable configuration `(loc, val)` at duration
`dur` of `compileBitProg P`. -/
private def BPStateInv (P : BitProg) (dur : ℝ≥0) (loc : ℕ)
    (val : Fin (P.numRegs + 2) → ℝ≥0) : Prop :=
  let R := P.numRegs
  let M := P.instrs.length
  val ⟨R + 1, by omega⟩ = dur ∧
  ( (loc = 0 ∧ dur = 0 ∧ val = zeroVal) ∨
    loc = 1 ∨
    (loc = 2 ∧ ∃ k : ℕ, ∃ r : ℝ≥0, r ≤ 2 ∧ dur = ((2 * k : ℕ) : ℝ≥0) + r ∧
      val ⟨R, by omega⟩ = r) ∨
    (loc = 3 ∧ ∃ k : ℕ, ∃ r : ℝ≥0, 0 < r ∧ r < 2 ∧ dur = ((2 * k : ℕ) : ℝ≥0) + r ∧
      val ⟨R, by omega⟩ = r) ∨
    (loc = 4 ∧ ∃ t : ℕ, dur = ((2 * t : ℕ) : ℝ≥0) ∧ val ⟨R, by omega⟩ = 0 ∧ P.BadTick t) ∨
    loc = 5 ∨
    (∃ pc < M, ∃ t : ℕ, ∃ regs : List Bool,
      P.Reach t pc regs ∧
      ( (loc = 6 + pc * bpBlockLen R ∧ dur = ((2 * t : ℕ) : ℝ≥0) ∧
          val = bpEntryVal R t regs) ∨
        (∃ tr < 2, ∃ ov : Option (ℕ × Bool), ∃ nextPc : ℕ,
          bpTrackSpec pc tr (P.instrs.getD pc .halt) = some (ov, nextPc) ∧
          P.Step t pc regs nextPc (applyOverride regs ov) ∧
          ( (loc = bpP1Loc R pc tr 0 ∧ ∃ r : ℝ≥0, r ≤ 1 ∧
              dur = ((2 * t : ℕ) : ℝ≥0) + r ∧ val = shiftVal (bpEntryVal R t regs) r) ∨
            (∃ s, 1 ≤ s ∧ s ≤ R ∧ loc = bpP1Loc R pc tr s ∧
              dur = ((2 * t + 1 : ℕ) : ℝ≥0) ∧
              val = bpP1Val R t s regs (applyOverride regs ov)) ∨
            (loc = bpP2Loc R pc tr 0 ∧ ∃ r : ℝ≥0, r ≤ 1 ∧
              dur = ((2 * t + 1 : ℕ) : ℝ≥0) + r ∧
              val = shiftVal (bpP1Val R t R regs (applyOverride regs ov)) r) ∨
            (∃ s, 1 ≤ s ∧ s ≤ R ∧ loc = bpP2Loc R pc tr s ∧
              dur = ((2 * t + 2 : ℕ) : ℝ≥0) ∧
              val = bpP2Val R t s regs (applyOverride regs ov)) ) ) ) ) )

private lemma toTA_edge_witness {P : BitProg} (hw : P.WellFormed)
    {e : Edge (Fin 0) (Fin (compileBitProg P).ta.numLocs) (Fin (P.numRegs + 2))}
    (he : e ∈ ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw)).edges) :
    ∃ ce ∈ (compileBitProg P).ta.edges,
      ce.src = e.src.val ∧ ce.dst = e.dst.val ∧
      e.guard = toConstraint (P.numRegs + 2) ce.guard ∧
      e.reset = { c : Fin (P.numRegs + 2) | c.val ∈ ce.reset } := by
  rcases he with ⟨ce, hce, hopt⟩
  simp only [ConcreteEdge.toEdge?_def] at hopt
  split_ifs at hopt with hsrc hdst
  cases hact : ce.action with
  | none =>
    rw [hact] at hopt
    change some (Edge.mk ⟨ce.src, hsrc⟩ (toConstraint (P.numRegs + 2) ce.guard) none
      { c : Fin (P.numRegs + 2) | c.val ∈ ce.reset } ⟨ce.dst, hdst⟩) = some e at hopt
    injection hopt with heq
    rw [← heq]
    exact ⟨ce, hce, rfl, rfl, rfl, rfl⟩
  | some a =>
    rw [hact] at hopt; simp only [compileBitProg_def] at hopt
    split_ifs at hopt with ha
    · omega
    · cases hopt

/-- Invariant preservation across `DelayStep`. -/
private lemma bpStateInv_delay {P : BitProg} (hw : P.WellFormed)
    {dur d : ℝ≥0}
    {c c' : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw))}
    (hinv : BPStateInv P dur c.loc.val c.val)
    (hdel : DelayStep _ c d c') :
    BPStateInv P (dur + d) c'.loc.val c'.val := by
  rcases P with ⟨R, instrs, mgt⟩
  unfold BPStateInv at hinv ⊢
  dsimp only at hinv ⊢
  obtain ⟨hloc_eq, hval_eq⟩ := delayStep_iff.mp hdel
  have hval_eq' : ∀ k : Fin (R + 2), (c'.val : Fin (R + 2) → ℝ≥0) k =
      (c.val : Fin (R + 2) → ℝ≥0) k + d := fun k ↦ congrFun hval_eq k
  have hloc_v : c'.loc.val = c.loc.val := congrArg Fin.val hloc_eq
  have hval_tg : (c'.val : Fin (R + 2) → ℝ≥0) (⟨R + 1, by omega⟩ : Fin (R + 2)) = dur + d := by
    rw [hval_eq' ⟨R + 1, by omega⟩, hinv.1]
  have hinv_c' : ∀ a ∈ (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD c.loc.val [],
      ∀ hlt : a.clock < R + 2, a.op.eval ((c'.val : Fin (R + 2) → ℝ≥0) ⟨a.clock, hlt⟩) a.bound := by
    have hi : satisfies (c'.val : Fin (R + 2) → ℝ≥0)
        (toConstraint (R + 2)
          ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD c.loc.val [])) := by
      rw [← hloc_v]; exact c'.inv
    exact (@satisfies_toConstraint_iff (R + 2) (c'.val : Fin (R + 2) → ℝ≥0) _).mp hi
  have hinv_le : ∀ (b : ℕ),
      (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD c.loc.val [] = [⟨R, .le, b⟩] →
      (c'.val : Fin (R + 2) → ℝ≥0) (⟨R, by omega⟩ : Fin (R + 2)) ≤ (b : ℝ≥0) := by
    intro b hcs
    exact hinv_c' ⟨R, .le, b⟩ (by rw [hcs]; simp) (by dsimp; omega)
  have hshift0 : ∀ (μ : Fin (R + 2) → ℝ≥0), d = 0 →
      (∀ k, (c.val : Fin (R + 2) → ℝ≥0) k = μ k) → (c'.val : Fin (R + 2) → ℝ≥0) = μ := by
    intro μ hd0 hμ; funext k; rw [hval_eq' k, hμ k, hd0, add_zero]
  have hshiftA : ∀ (μ : Fin (R + 2) → ℝ≥0) (r : ℝ≥0),
      (c.val : Fin (R + 2) → ℝ≥0) = shiftVal μ r →
      (c'.val : Fin (R + 2) → ℝ≥0) = shiftVal μ (r + d) := by
    intro μ r hμ; funext k; rw [hval_eq' k, hμ]; simp [shiftVal_def, add_assoc]
  refine ⟨hval_tg, ?_⟩
  rw [hloc_v]
  rcases hinv.2 with ⟨h0, hdur, hval0⟩ | h1 | ⟨h2, k, r, hr2, hdur, hx⟩ |
    ⟨h3, k, r, hr0, hr2, hdur, hx⟩ | ⟨h4, t, hdur, hx, hbad⟩ | h5 |
    ⟨pc, hpc, t, regs, hreach, hblk⟩
  · have hle := hinv_le 0 (by rw [h0, compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 0 (by omega)]; rfl)
    rw [hval_eq' ⟨R, by omega⟩, hval0] at hle; simp only [zeroVal_def, zero_add] at hle
    have hd0 : d = 0 := le_antisymm (by simpa using hle) zero_le
    left; exact ⟨h0, by simp [hdur, hd0], hshift0 zeroVal hd0 (congrFun hval0)⟩
  · right; left; exact h1
  · have hle := hinv_le 2 (by rw [h2, compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 2 (by omega)]; rfl)
    rw [hval_eq' ⟨R, by omega⟩, hx] at hle
    right; right; left
    refine ⟨h2, k, r + d, by simpa using hle, by rw [hdur, add_assoc],
      by rw [hval_eq' ⟨R, by omega⟩, hx]⟩
  · have hlt : (c'.val : Fin (R + 2) → ℝ≥0) (⟨R, by omega⟩ : Fin (R + 2)) < (2 : ℝ≥0) := by
      have hcs : (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD c.loc.val [] =
          [⟨R, .lt, 2⟩] := by
        rw [h3, compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 3 (by omega)]; rfl
      exact hinv_c' ⟨R, .lt, 2⟩ (by rw [hcs]; simp) (by dsimp; omega)
    rw [hval_eq' ⟨R, by omega⟩, hx] at hlt
    right; right; right; left
    refine ⟨h3, k, r + d, lt_of_lt_of_le hr0 le_self_add, by simpa using hlt,
      by rw [hdur, add_assoc], by rw [hval_eq' ⟨R, by omega⟩, hx]⟩
  · have hle := hinv_le 0 (by rw [h4, compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 4 (by omega)]; rfl)
    rw [hval_eq' ⟨R, by omega⟩, hx, zero_add] at hle
    have hd0 : d = 0 := le_antisymm (by simpa using hle) zero_le
    right; right; right; right; left
    refine ⟨h4, t, by simp [hdur, hd0],
      by rw [hval_eq' ⟨R, by omega⟩, hx, hd0, add_zero], hbad⟩
  · right; right; right; right; right; left; exact h5
  · right; right; right; right; right; right
    refine ⟨pc, hpc, t, regs, hreach, ?_⟩
    rcases hblk with ⟨hloc, hdur, hval⟩ | ⟨tr, htr, ov, nextPc, hspec, hstep, hst⟩
    · have hle := hinv_le 0 (by rw [hloc]; exact inv_at_pcLoc (P := ⟨R, instrs, mgt⟩) hpc)
      rw [hval_eq' ⟨R, by omega⟩, hval] at hle
      have hbp0 : bpEntryVal R t regs ⟨R, by omega⟩ = 0 := by simp [bpEntryVal_def]
      rw [hbp0, zero_add] at hle
      have hd0 : d = 0 := le_antisymm (by simpa using hle) zero_le
      left; exact ⟨hloc, by simp [hdur, hd0], hshift0 _ hd0 (congrFun hval)⟩
    · right; refine ⟨tr, htr, ov, nextPc, hspec, hstep, ?_⟩
      rcases hst with ⟨hloc, r, hr1, hdur, hval⟩ | ⟨s, hs1, hsR, hloc, hdur, hval⟩ |
        ⟨hloc, r, hr1, hdur, hval⟩ | ⟨s, hs1, hsR, hloc, hdur, hval⟩
      · have hle := hinv_le 1
          (by rw [hloc]; exact inv_at_p1Loc (P := ⟨R, instrs, mgt⟩) hpc htr (Nat.zero_le _))
        rw [hval_eq' ⟨R, by omega⟩, hval] at hle
        have hbp0 : bpEntryVal R t regs ⟨R, by omega⟩ = 0 := by simp [bpEntryVal_def]
        simp only [shiftVal_def, hbp0, zero_add] at hle
        left; exact ⟨hloc, r + d, by simpa using hle, by rw [hdur, add_assoc], hshiftA _ r hval⟩
      · have hle := hinv_le 1 (by rw [hloc]; exact inv_at_p1Loc (P := ⟨R, instrs, mgt⟩) hpc htr hsR)
        rw [hval_eq' ⟨R, by omega⟩, hval] at hle
        have hbp1 : bpP1Val R t s regs (applyOverride regs ov) ⟨R, by omega⟩ = 1 := by
          simp [bpP1Val_def, show ¬ (R < s) by omega]
        rw [hbp1] at hle
        have hd0 : d = 0 := by
          have : (1 : ℝ≥0) + d ≤ 1 + 0 := by simpa [Nat.cast_one] using hle
          exact le_antisymm (le_of_add_le_add_left this) zero_le
        right; left
        exact ⟨s, hs1, hsR, hloc, by simp [hdur, hd0], hshift0 _ hd0 (congrFun hval)⟩
      · have hle := hinv_le 2
          (by rw [hloc]; exact inv_at_p2Loc (P := ⟨R, instrs, mgt⟩) hpc htr (Nat.zero_le _))
        rw [hval_eq' ⟨R, by omega⟩, hval] at hle
        have hbp1 : bpP1Val R t R regs (applyOverride regs ov) ⟨R, by omega⟩ = 1 := by
          simp [bpP1Val_def]
        simp only [shiftVal_def, hbp1] at hle
        have hrd1 : r + d ≤ 1 := by
          have h1 : (1 : ℝ≥0) + (r + d) ≤ 1 + 1 := by
            simpa only [add_assoc, show (1 : ℝ≥0) + 1 = (2 : ℕ) by norm_num] using hle
          exact le_of_add_le_add_left h1
        right; right; left
        exact ⟨hloc, r + d, hrd1, by rw [hdur, add_assoc], hshiftA _ r hval⟩
      · have hle := hinv_le 2 (by rw [hloc]; exact inv_at_p2Loc (P := ⟨R, instrs, mgt⟩) hpc htr hsR)
        rw [hval_eq' ⟨R, by omega⟩, hval] at hle
        have hbp2 : bpP2Val R t s regs (applyOverride regs ov) ⟨R, by omega⟩ = 2 := by
          simp [bpP2Val_def, show ¬ (R < s) by omega]
        rw [hbp2] at hle
        have hd0 : d = 0 := by
          have : (2 : ℝ≥0) + d ≤ 2 + 0 := by simpa [Nat.cast_ofNat] using hle
          exact le_antisymm (le_of_add_le_add_left this) zero_le
        right; right; right
        exact ⟨s, hs1, hsR, hloc, by simp [hdur, hd0], hshift0 _ hd0 (congrFun hval)⟩

private lemma ce_not_reset_tg {P : BitProg} (_hw : P.WellFormed) {ce : ConcreteEdge}
    (hce : ce ∈ (compileBitProg P).ta.edges) : P.numRegs + 1 ∉ ce.reset := by
  have htr : ∀ {pc tr ov nextPc},
      ce ∈ bpTrackEdges P.numRegs P.instrs.length pc tr ov nextPc →
      P.numRegs + 1 ∉ ce.reset := by
    intro pc tr ov nextPc h
    simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨i, hi, h⟩ | rfl) | ⟨i, hi, h⟩) | rfl
    · cases ov with
      | none =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [show P.numRegs + 1 ≠ i by omega]
      | some dv =>
        rcases dv with ⟨d, val⟩; dsimp only at h
        split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        · subst h; simp [show P.numRegs + 1 ≠ i by omega]
        · subst h; simp
        · rcases h with rfl | rfl <;> simp [show P.numRegs + 1 ≠ i by omega]
    · simp
    · rcases h with rfl | rfl <;> simp [show P.numRegs + 1 ≠ i by omega]
    · simp
  simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hce
  rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc, _, hce⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · cases hcur : P.instrs.getD pc .halt <;> rw [hcur] at hce <;>
      simp only [bpInstrEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hce
    · rcases hce with rfl | h
      · simp
      · exact htr h
    · rcases hce with ((rfl | rfl) | h) | h
      · simp
      · simp
      · exact htr h
      · exact htr h
    · rcases hce with ((rfl | rfl | rfl) | h) | h
      · simp
      · simp
      · simp
      · exact htr h
      · exact htr h
    · rcases hce with ((rfl | rfl) | h) | h
      · simp
      · simp
      · exact htr h
      · exact htr h
    · rcases hce with ((rfl | rfl) | h) | h
      · simp
      · simp
      · exact htr h
      · exact htr h
    · rcases hce with (rfl | rfl) | h
      · simp
      · simp
      · exact htr h
    · subst hce; simp

/-- Helper: no edge in `compileBitProg P` has source in `{1, 3, 4, 5}`. -/
private lemma ce_src_not_sink {P : BitProg} {ce : ConcreteEdge}
    (hce : ce ∈ (compileBitProg P).ta.edges) :
    ce.src ≠ 1 ∧ ce.src ≠ 3 ∧ ce.src ≠ 4 ∧ ce.src ≠ 5 := by
  simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hce
  rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc, _, hce⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · have := bpInstrEdges_src_range hce; omega

/-- Helper: `IsReset` with `reset = []` forces `c'.val = c.val`. -/
private lemma isReset_nil_eq {n : ℕ} {μ μ' : Fin n → ℝ≥0}
    (h : IsReset μ μ' { c : Fin n | c.val ∈ ([] : List ℕ) }) : μ' = μ := by
  funext c; exact h.2 c (by simp)

/-- Invariant preservation across `DiscreteStep`. -/
private lemma bpStateInv_discrete {P : BitProg} (hw : P.WellFormed)
    {dur : ℝ≥0}
    {c c' : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw))}
    {e : Edge (Fin 0) (Fin (compileBitProg P).ta.numLocs) (Fin (P.numRegs + 2))}
    (hinv : BPStateInv P dur c.loc.val c.val)
    (hdisc : DiscreteStep _ c e c') :
    BPStateInv P dur c'.loc.val c'.val := by
  rcases P with ⟨R, instrs, mgt⟩
  unfold BPStateInv at hinv ⊢
  dsimp only at *
  rcases hdisc with ⟨he_mem, hsrc_eq, hdst_eq, hguard, hrst⟩
  obtain ⟨ce, hce, hce_src, hce_dst, hce_gd, hce_rst⟩ := toTA_edge_witness hw he_mem
  have hsrc : ce.src = c.loc.val := hce_src.trans (congrArg Fin.val hsrc_eq)
  have hdst : ce.dst = c'.loc.val := hce_dst.trans (congrArg Fin.val hdst_eq)
  rw [hce_gd] at hguard
  replace hguard : ∀ a ∈ ce.guard, ∀ hlt : a.clock < R + 2,
      a.op.eval ((c.val : Fin (R + 2) → ℝ≥0) ⟨a.clock, hlt⟩) a.bound :=
    (@satisfies_toConstraint_iff (R + 2) (c.val : Fin (R + 2) → ℝ≥0) _).mp hguard
  rw [hce_rst] at hrst
  have htg' : (c'.val : Fin (R + 2) → ℝ≥0) (⟨R + 1, by omega⟩ : Fin (R + 2)) = dur := by
    have hnot : (⟨R + 1, by omega⟩ : Fin (R + 2)) ∉ { x : Fin (R + 2) | x.val ∈ ce.reset } :=
      ce_not_reset_tg hw hce
    rw [hrst.2 (⟨R + 1, by omega⟩ : Fin (R + 2)) hnot]; exact hinv.1
  refine ⟨htg', ?_⟩
  rcases hinv.2 with ⟨h0, hdur, hval0⟩ | h1 | ⟨h2, k, r, hr2, hdur, hx⟩ |
    ⟨h3, _⟩ | ⟨h4, _⟩ | h5 | ⟨pc, hpc, t, regs, hreach, hblk⟩
  · -- loc = 0
    have hce_src0 : ce.src = 0 := hsrc.trans h0
    simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hce
    rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc', _, hce'⟩
    · right; left; exact hdst.symm
    · right; right; left
      have hveq : c'.val = c.val := isReset_nil_eq hrst
      refine ⟨hdst.symm, 0, 0, by norm_num, by simp [hdur], by rw [hveq, hval0]; rfl⟩
    · have hveq : c'.val = c.val := isReset_nil_eq hrst
      simp only [bpPcLoc_def] at hdst
      split_ifs at hdst with h0M
      · right; right; right; right; right; right
        refine ⟨0, h0M, 0, List.replicate R false, BitProg.Reach.init, Or.inl ?_⟩
        refine ⟨by simpa using hdst.symm, by simpa using hdur, ?_⟩
        rw [hveq, hval0]
        funext x; simp only [zeroVal_def, bpEntryVal_def]
        split_ifs with h1 h2 _
        · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h1] at h2
          cases h2
        · rfl
        · rfl
        · norm_num
      · right; right; right; right; right; left; exact hdst.symm
    · simp at hce_src0
    · simp at hce_src0
    · simp at hce_src0
    · have := bpInstrEdges_src_range hce'; omega
  · exact absurd (hsrc.trans h1) (ce_src_not_sink hce).1
  · -- loc = 2
    have hce_src2 : ce.src = 2 := hsrc.trans h2
    simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hce
    rcases hce with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨pc', _, hce'⟩
    · simp at hce_src2
    · simp at hce_src2
    · simp at hce_src2
    · -- `2 → 2` with `x = 2`, reset `[x]`
      have hx2 := hguard ⟨R, .eq, 2⟩ (by simp) (by dsimp; omega)
      dsimp only at hx2; simp only [CompOp.eval_def, Nat.cast_ofNat] at hx2
      have hr_eq : r = 2 := hx.symm.trans hx2
      right; right; left
      refine ⟨hdst.symm, k + 1, 0, by norm_num, ?_, ?_⟩
      · rw [hdur, hr_eq]; push_cast; ring
      · exact hrst.1 (⟨R, by omega⟩ : Fin (R + 2)) (by change R ∈ [R]; simp)
    · -- `2 → 3` with `0 < x < 2`, reset `[]`
      have hgt := hguard ⟨R, .gt, 0⟩ (by simp) (by dsimp; omega)
      dsimp only at hgt; simp only [CompOp.eval_def, Nat.cast_zero] at hgt
      have hlt := hguard ⟨R, .lt, 2⟩ (by simp) (by dsimp; omega)
      dsimp only at hlt; simp only [CompOp.eval_def, Nat.cast_ofNat] at hlt
      have hveq : c'.val = c.val := isReset_nil_eq hrst
      right; right; right; left
      refine ⟨hdst.symm, k, r, hx ▸ hgt, hx ▸ hlt, hdur, by rw [hveq, hx]⟩
    · -- `2 → 4` with `x = 0, tg < 2 * mgt`, reset `[]`
      have hx0 := hguard ⟨R, .eq, 0⟩ (by simp) (by dsimp; omega)
      dsimp only at hx0; simp only [CompOp.eval_def, Nat.cast_zero] at hx0
      have hlt := hguard ⟨R + 1, .lt, 2 * mgt⟩ (by simp) (by dsimp; omega)
      dsimp only at hlt; simp only [CompOp.eval_def] at hlt
      have hr0 : r = 0 := hx.symm.trans hx0
      have hdurk : dur = ((2 * k : ℕ) : ℝ≥0) := by rw [hdur, hr0, add_zero]
      have hlt' : ((2 * k : ℕ) : ℝ≥0) < ((2 * mgt : ℕ) : ℝ≥0) := by
        rw [← hdurk, ← hinv.1]; exact hlt
      have hkm : k < mgt := by
        have h2 : 2 * k < 2 * mgt := by exact_mod_cast hlt'
        omega
      have hveq : c'.val = c.val := isReset_nil_eq hrst
      right; right; right; right; left
      refine ⟨hdst.symm, k, hdurk, by rw [hveq, hx, hr0], Or.inl hkm⟩
    · have := bpInstrEdges_src_range hce'; omega
  · exact absurd (hsrc.trans h3) (ce_src_not_sink hce).2.1
  · exact absurd (hsrc.trans h4) (ce_src_not_sink hce).2.2.1
  · exact absurd (hsrc.trans h5) (ce_src_not_sink hce).2.2.2
  · -- instruction block `(pc, t, regs)`
    have hregs_len : regs.length = R := hreach.length_eq
    have hins_wf : (instrs.getD pc .halt).wellFormed R = true := by
      have hget : instrs.getD pc .halt = instrs[pc] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]
      rw [hget]; exact List.all_eq_true.mp hw _ (List.getElem_mem hpc)
    rcases hblk with ⟨hloc, hdur, hval⟩ | ⟨tr, htr, ov, nextPc, hspec, hstep, hst⟩
    · -- Entry of instruction `pc`
      have hce_src_e : ce.src = 6 + pc * bpBlockLen R := hsrc.trans hloc
      have hblk_pos : 0 < bpBlockLen R := by simp [bpBlockLen_def]
      have hce_blk : ce ∈ bpInstrEdges R instrs.length pc (instrs.getD pc .halt) :=
        edge_in_block_of_src (P := ⟨R, instrs, mgt⟩) hce (by dsimp only; omega)
          (by dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega)
      have hnot_tr : ∀ {tr' ov' nextPc'}, ce ∉ bpTrackEdges R instrs.length pc tr' ov' nextPc' := by
        intro tr' ov' nextPc' hmem
        have := bpTrackEdges_src_range hmem; omega
      have enterTr : ∀ (tr' : ℕ) (htr' : tr' < 2) (ov' : Option (ℕ × Bool)) (nextPc' : ℕ),
          ce.dst = bpP1Loc R pc tr' 0 → ce.reset = [] →
          bpTrackSpec pc tr' (instrs.getD pc .halt) = some (ov', nextPc') →
          (⟨R, instrs, mgt⟩ : BitProg).Step t pc regs nextPc' (applyOverride regs ov') →
          BPStateInv ⟨R, instrs, mgt⟩ dur c'.loc.val c'.val :=
        fun tr' htr' ov' nextPc' hcd hcr hsp hstp ↦ by
        have hveq : c'.val = c.val := by rw [hcr] at hrst; exact isReset_nil_eq hrst
        refine ⟨htg', ?_⟩
        right; right; right; right; right; right
        refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr', htr', ov', nextPc', hsp, hstp, Or.inl ?_⟩⟩
        exact ⟨hdst.symm.trans hcd, 0, by norm_num, by simp [hdur],
          by rw [hveq, hval, shiftVal_zero]⟩
      cases hins : instrs.getD pc .halt <;>
        rw [hins] at hce_blk hins_wf <;>
        simp only [bpInstrEdges_def, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hce_blk
      · -- setConst dst val next
        rcases hce_blk with rfl | h
        · exact (enterTr 0 (by omega) (some (_, _)) _ rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def]⟩).2
        · exact absurd h hnot_tr
      · -- nondet dst next
        rcases hce_blk with ((rfl | rfl) | h) | h
        · exact (enterTr 0 (by omega) (some (_, false)) _ rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def]⟩).2
        · exact (enterTr 1 (by omega) (some (_, true)) _ rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def]⟩).2
        · exact absurd h hnot_tr
        · exact absurd h hnot_tr
      · -- nand a b dst next
        rename_i a b dst next
        simp only [BitInstr.wellFormed_def, Bool.and_eq_true, decide_eq_true_eq] at hins_wf
        rcases hce_blk with ((rfl | rfl | rfl) | h) | h
        · have ha1 := hguard ⟨a, .eq, 1⟩ (by simp) (by dsimp; omega)
          dsimp only at ha1; simp only [CompOp.eval_def, Nat.cast_one] at ha1
          have hb1 := hguard ⟨b, .eq, 1⟩ (by simp) (by dsimp; omega)
          dsimp only at hb1; simp only [CompOp.eval_def, Nat.cast_one] at hb1
          rw [hval] at ha1 hb1
          have hat : regs.getD a false = true := by
            simp only [bpEntryVal_def, hins_wf.1.1, ↓reduceIte] at ha1
            cases h : regs.getD a false
            · rw [h] at ha1; simp at ha1
            · rfl
          have hbt : regs.getD b false = true := by
            simp only [bpEntryVal_def, hins_wf.1.2, ↓reduceIte] at hb1
            cases h : regs.getD b false
            · rw [h] at hb1; simp at hb1
            · rfl
          exact (enterTr 0 (by omega) (some (dst, false)) next rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, -List.getD_eq_getElem?_getD, hat, hbt]⟩).2
        · have ha0 := hguard ⟨a, .eq, 0⟩ (by simp) (by dsimp; omega)
          dsimp only at ha0; simp only [CompOp.eval_def, Nat.cast_zero] at ha0
          rw [hval] at ha0
          have haf : regs.getD a false = false := by
            simp only [bpEntryVal_def, hins_wf.1.1, ↓reduceIte] at ha0
            cases h : regs.getD a false
            · rfl
            · rw [h] at ha0; simp at ha0
          exact (enterTr 1 (by omega) (some (dst, true)) next rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, -List.getD_eq_getElem?_getD, haf]⟩).2
        · have hb0 := hguard ⟨b, .eq, 0⟩ (by simp) (by dsimp; omega)
          dsimp only at hb0; simp only [CompOp.eval_def, Nat.cast_zero] at hb0
          rw [hval] at hb0
          have hbf : regs.getD b false = false := by
            simp only [bpEntryVal_def, hins_wf.1.2, ↓reduceIte] at hb0
            cases h : regs.getD b false
            · rfl
            · rw [h] at hb0; simp at hb0
          exact (enterTr 1 (by omega) (some (dst, true)) next rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, -List.getD_eq_getElem?_getD, hbf]⟩).2
        · exact absurd h hnot_tr
        · exact absurd h hnot_tr
      · -- branch r nF nT
        rename_i r nF nT
        simp only [BitInstr.wellFormed_def, decide_eq_true_eq] at hins_wf
        rcases hce_blk with ((rfl | rfl) | h) | h
        · have hr0 := hguard ⟨r, .eq, 0⟩ (by simp) (by dsimp; omega)
          dsimp only at hr0; simp only [CompOp.eval_def, Nat.cast_zero] at hr0
          rw [hval] at hr0
          have hrf : regs.getD r false = false := by
            simp only [bpEntryVal_def, hins_wf, ↓reduceIte] at hr0
            cases h : regs.getD r false
            · rfl
            · rw [h] at hr0; simp at hr0
          exact (enterTr 0 (by omega) none nF rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, -List.getD_eq_getElem?_getD, hrf]⟩).2
        · have hr1 := hguard ⟨r, .eq, 1⟩ (by simp) (by dsimp; omega)
          dsimp only at hr1; simp only [CompOp.eval_def, Nat.cast_one] at hr1
          rw [hval] at hr1
          have hrt : regs.getD r false = true := by
            simp only [bpEntryVal_def, hins_wf, ↓reduceIte] at hr1
            cases h : regs.getD r false
            · rw [h] at hr1; simp at hr1
            · rfl
          exact (enterTr 1 (by omega) none nT rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, -List.getD_eq_getElem?_getD, hrt]⟩).2
        · exact absurd h hnot_tr
        · exact absurd h hnot_tr
      · -- waitUntil T next
        rename_i T next
        rcases hce_blk with ((rfl | rfl) | h) | h
        · have hlt := hguard ⟨R + 1, .lt, 2 * T⟩ (by simp) (by dsimp; omega)
          dsimp only at hlt; simp only [CompOp.eval_def] at hlt
          have hlt' : ((2 * t : ℕ) : ℝ≥0) < ((2 * T : ℕ) : ℝ≥0) := by
            rw [← hdur, ← hinv.1]; exact hlt
          have htT : t < T := by
            have h2 : 2 * t < 2 * T := by exact_mod_cast hlt'
            omega
          exact (enterTr 0 (by omega) none pc rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, htT]⟩).2
        · have heq := hguard ⟨R + 1, .eq, 2 * T⟩ (by simp) (by dsimp; omega)
          dsimp only at heq; simp only [CompOp.eval_def] at heq
          have heq' : ((2 * t : ℕ) : ℝ≥0) = ((2 * T : ℕ) : ℝ≥0) := by
            rw [← hdur, ← hinv.1]; exact heq
          have htT : t = T := by
            have h2 : 2 * t = 2 * T := by exact_mod_cast heq'
            omega
          exact (enterTr 1 (by omega) none next rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def, htT]⟩).2
        · exact absurd h hnot_tr
        · exact absurd h hnot_tr
      · -- markBad next
        rename_i next
        rcases hce_blk with (rfl | rfl) | h
        · have hveq : c'.val = c.val := isReset_nil_eq hrst
          right; right; right; right; left
          refine ⟨hdst.symm, t, hdur, by rw [hveq, hval]; simp [bpEntryVal_def],
            Or.inr ⟨pc, hpc, regs, next, hreach, hins⟩⟩
        · exact (enterTr 0 (by omega) none next rfl rfl (by rw [hins]; rfl)
            ⟨hpc, by rw [hins]; simp [applyOverride_def]⟩).2
        · exact absurd h hnot_tr
      · -- halt
        subst hce_blk
        right; right; right; right; right; left; exact hdst.symm
    · -- Inside track `(pc, tr)` with `(ov, nextPc)`!
      set regs' := applyOverride regs ov
      have hce_tr : ∀ (s : ℕ), s ≤ R →
          (ce.src = bpP1Loc R pc tr s ∨ ce.src = bpP2Loc R pc tr s) →
          ce ∈ bpTrackEdges R instrs.length pc tr ov nextPc := by
        intro s hs hpos
        refine edge_in_track_of_src (P := ⟨R, instrs, mgt⟩) htr hspec hce ?_ ?_
        · dsimp only
          rcases hpos with h | h <;> rw [h] <;> simp only [bpP1Loc_def, bpP2Loc_def] <;> omega
        · dsimp only
          rcases hpos with h | h <;> rw [h] <;> simp only [bpP1Loc_def, bpP2Loc_def] <;>
            (rw [Nat.add_mul, Nat.one_mul]; omega)
      -- Helper for a single Phase-1 sweep step from `s` (`s < R`) to `s + 1` at `bpP1Val R t s`.
      have p1Step_ok : ∀ (s : ℕ), s < R →
          ce.src = bpP1Loc R pc tr s →
          dur = ((2 * t + 1 : ℕ) : ℝ≥0) →
          c.val = bpP1Val R t s regs regs' →
          ce ∈ bpTrackEdges R instrs.length pc tr ov nextPc →
          c'.loc.val = bpP1Loc R pc tr (s + 1) ∧
          c'.val = bpP1Val R t (s + 1) regs regs' := by
        intro s hsR hce_s _ hval_s hmem
        simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
        · have his : i = s := by
            cases ov with
            | none =>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def] at hce_s; omega)
            | some dv =>
              rcases dv with ⟨d, val⟩; dsimp only at hmem
              split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              · subst hmem; simp only [bpP1Loc_def] at hce_s; omega
              · subst hmem; simp only [bpP1Loc_def] at hce_s; omega
              · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def] at hce_s; omega)
          subst his
          have hnew_bit : regs'.getD i false = match ov with
              | none => regs.getD i false
              | some (d, val) => if d = i then val else regs.getD i false := by
            cases ov with
            | none => rfl
            | some dv =>
              rcases dv with ⟨d, val⟩; simp only [regs', applyOverride_def]
              by_cases hdi : d = i
              · subst hdi; simp [List.getD_eq_getElem?_getD, hregs_len, hi]
              · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hdi, hdi]
          have finish_rst : ∀ (bval : Bool),
              regs'.getD i false = bval →
              ce.dst = bpP1Loc R pc tr (i + 1) →
              ce.reset = (if bval then [i] else []) →
              c'.loc.val = bpP1Loc R pc tr (i + 1) ∧
              c'.val = bpP1Val R t (i + 1) regs regs' := by
            intro bval hbval hcd hcr
            refine ⟨hdst.symm.trans hcd, ?_⟩
            funext x
            rw [hcr] at hrst
            by_cases hxi : x.val = i
            · cases bval
              · rw [hrst.2 x (by change ¬ (x.val ∈ []); simp), hval_s]
                simp only [bpP1Val_def, hxi, Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte,
                  hbval, Bool.false_eq_true, hi]
              · rw [hrst.1 x (by change x.val ∈ [i]; simp [hxi])]
                simp only [bpP1Val_def, hxi, Nat.lt_succ_self, ↓reduceIte, hbval]
            · have hnot : x ∉ { y : Fin (R + 2) | y.val ∈ (if bval then [i] else []) } := by
                cases bval
                · change ¬ (x.val ∈ []); simp
                · change ¬ (x.val ∈ [i]); simp [hxi]
              rw [hrst.2 x hnot, hval_s]
              simp only [bpP1Val_def]
              have hlt_iff : x.val < i + 1 ↔ x.val < i := by omega
              simp only [hlt_iff]
          cases ov with
          | none =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · have hi2 := hguard ⟨i, .eq, 2⟩ (by simp) (by dsimp; omega)
              dsimp only at hi2; simp only [CompOp.eval_def, Nat.cast_ofNat] at hi2
              rw [hval_s] at hi2
              have hbt : regs.getD i false = true := by
                simp only [bpP1Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi2
                cases h : regs.getD i false
                · rw [h] at hi2; simp only [Bool.false_eq_true, ↓reduceIte] at hi2; norm_num at hi2
                · rfl
              exact finish_rst true (hnew_bit.trans hbt) rfl rfl
            · have hi1 := hguard ⟨i, .eq, 1⟩ (by simp) (by dsimp; omega)
              dsimp only at hi1; simp only [CompOp.eval_def, Nat.cast_one] at hi1
              rw [hval_s] at hi1
              have hbf : regs.getD i false = false := by
                simp only [bpP1Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi1
                cases h : regs.getD i false
                · rfl
                · rw [h] at hi1; simp only [↓reduceIte] at hi1; norm_num at hi1
              exact finish_rst false (hnew_bit.trans hbf) rfl rfl
          | some dv =>
            rcases dv with ⟨d, val⟩; dsimp only at hmem
            by_cases hdi : d = i
            · subst hdi; simp only [↓reduceIte] at hmem
              cases val <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
                List.not_mem_nil, or_false] at hmem <;> subst hmem
              · exact finish_rst false (by simpa using hnew_bit) rfl rfl
              · exact finish_rst true (by simpa using hnew_bit) rfl rfl
            · simp only [hdi, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · have hi2 := hguard ⟨i, .eq, 2⟩ (by simp) (by dsimp; omega)
                dsimp only at hi2; simp only [CompOp.eval_def, Nat.cast_ofNat] at hi2
                rw [hval_s] at hi2
                have hbt : regs.getD i false = true := by
                  simp only [bpP1Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi2
                  cases h : regs.getD i false
                  · rw [h] at hi2; simp only [Bool.false_eq_true, ↓reduceIte] at hi2
                    norm_num at hi2
                  · rfl
                exact finish_rst true
                  (hnew_bit.trans (by simp only [hdi, ↓reduceIte]; exact hbt)) rfl rfl
              · have hi1 := hguard ⟨i, .eq, 1⟩ (by simp) (by dsimp; omega)
                dsimp only at hi1; simp only [CompOp.eval_def, Nat.cast_one] at hi1
                rw [hval_s] at hi1
                have hbf : regs.getD i false = false := by
                  simp only [bpP1Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi1
                  cases h : regs.getD i false
                  · rfl
                  · rw [h] at hi1; simp only [↓reduceIte] at hi1; norm_num at hi1
                exact finish_rst false
                  (hnew_bit.trans (by simp only [hdi, ↓reduceIte]; exact hbf)) rfl rfl
        · simp only [bpP1Loc_def] at hce_s; omega
        · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
        · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
      -- Helper for `p1Done` (`bpP1Loc R pc tr R → bpP2Loc R pc tr 0`).
      have p1Done_ok : ce.src = bpP1Loc R pc tr R →
          dur = ((2 * t + 1 : ℕ) : ℝ≥0) →
          c.val = bpP1Val R t R regs regs' →
          ce ∈ bpTrackEdges R instrs.length pc tr ov nextPc →
          c'.loc.val = bpP2Loc R pc tr 0 ∧ c'.val = bpP1Val R t R regs regs' := by
        intro hce_s _ hval_s hmem
        simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
        · cases ov with
          | none =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def] at hce_s; omega)
          | some dv =>
            rcases dv with ⟨d, val⟩; dsimp only at hmem
            split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            · subst hmem; simp only [bpP1Loc_def] at hce_s; omega
            · subst hmem; simp only [bpP1Loc_def] at hce_s; omega
            · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def] at hce_s; omega)
        · exact ⟨hdst.symm, by rw [isReset_nil_eq hrst, hval_s]⟩
        · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
        · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
      -- Helper for a single Phase-2 sweep step from `s` (`s < R`) to `s + 1` at `bpP2Val R t s`.
      have p2Step_ok : ∀ (s : ℕ), s < R →
          ce.src = bpP2Loc R pc tr s →
          dur = ((2 * t + 2 : ℕ) : ℝ≥0) →
          c.val = bpP2Val R t s regs regs' →
          ce ∈ bpTrackEdges R instrs.length pc tr ov nextPc →
          c'.loc.val = bpP2Loc R pc tr (s + 1) ∧
          c'.val = bpP2Val R t (s + 1) regs regs' := by
        intro s hsR hce_s _ hval_s hmem
        simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
        · cases ov with
          | none =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
          | some dv =>
            rcases dv with ⟨d, val⟩; dsimp only at hmem
            split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
        · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
        · rcases hmem with rfl | rfl
          · have his : i = s := by simp only [bpP2Loc_def] at hce_s; omega
            subst his
            have hi1 := hguard ⟨i, .eq, 1⟩ (by simp) (by dsimp; omega)
            dsimp only at hi1; simp only [CompOp.eval_def, Nat.cast_one] at hi1
            rw [hval_s] at hi1
            have hbt : regs'.getD i false = true := by
              simp only [bpP2Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi1
              cases h : regs'.getD i false
              · rw [h] at hi1; simp only [Bool.false_eq_true, ↓reduceIte] at hi1
                split_ifs at hi1 <;> norm_num at hi1
              · rfl
            refine ⟨hdst.symm, ?_⟩
            rw [isReset_nil_eq hrst, hval_s]
            funext x
            by_cases hxi : x.val = i
            · simp only [bpP2Val_def, hxi, Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, hbt, hi]
            · simp only [bpP2Val_def]
              have hlt_iff : x.val < i + 1 ↔ x.val < i := by omega
              simp only [hlt_iff]
          · have his : i = s := by simp only [bpP2Loc_def] at hce_s; omega
            subst his
            have hi2 := hguard ⟨i, .ge, 2⟩ (by simp) (by dsimp; omega)
            dsimp only at hi2; simp only [CompOp.eval_def, Nat.cast_ofNat] at hi2
            rw [hval_s] at hi2
            have hbf : regs'.getD i false = false := by
              simp only [bpP2Val_def, lt_self_iff_false, ↓reduceIte, hi] at hi2
              cases h : regs'.getD i false
              · rfl
              · rw [h] at hi2; simp only [↓reduceIte] at hi2; norm_num at hi2
            refine ⟨hdst.symm, ?_⟩
            funext x
            by_cases hxi : x.val = i
            · rw [hrst.1 x (by change x.val ∈ [i]; simp [hxi])]
              simp only [bpP2Val_def, hxi, Nat.lt_succ_self, ↓reduceIte, hbf, Bool.false_eq_true]
            · rw [hrst.2 x (by change ¬ (x.val ∈ [i]); simp [hxi]), hval_s]
              simp only [bpP2Val_def]
              have hlt_iff : x.val < i + 1 ↔ x.val < i := by omega
              simp only [hlt_iff]
        · simp only [bpP2Loc_def] at hce_s; omega
      -- Helper for `p2Done` (`bpP2Loc R pc tr R → bpPcLoc R instrs.length nextPc`).
      have p2Done_ok : ce.src = bpP2Loc R pc tr R →
          dur = ((2 * t + 2 : ℕ) : ℝ≥0) →
          c.val = bpP2Val R t R regs regs' →
          ce ∈ bpTrackEdges R instrs.length pc tr ov nextPc →
          c'.loc.val = bpPcLoc R instrs.length nextPc ∧ c'.val = bpEntryVal R (t + 1) regs' := by
        intro hce_s _ hval_s hmem
        simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
        · cases ov with
          | none =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
          | some dv =>
            rcases dv with ⟨d, val⟩; dsimp only at hmem
            split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
        · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
        · rcases hmem with rfl | rfl <;> (simp only [bpP2Loc_def] at hce_s; omega)
        · refine ⟨hdst.symm, ?_⟩
          funext x
          by_cases hxR : x.val = R
          · rw [hrst.1 x (by change x.val ∈ [R]; simp [hxR])]; simp [bpEntryVal_def, hxR]
          · rw [hrst.2 x (by change ¬ (x.val ∈ [R]); simp [hxR]), hval_s]
            simp only [bpEntryVal_def, bpP2Val_def, hxR, ↓reduceIte]
            split_ifs
            · rfl
            · rfl
            · exact congrArg (Nat.cast : ℕ → ℝ≥0) (by omega)
      -- Now dispatch on the 4 sub-states of track `(pc, tr)`.
      rcases hst with ⟨hloc, r, hr1, hdur, hval⟩ | ⟨s, hs1, hsR, hloc, hdur, hval⟩ |
        ⟨hloc, r, hr1, hdur, hval⟩ | ⟨s, hs1, hsR, hloc, hdur, hval⟩
      · -- `bpP1Loc R pc tr 0`
        have hce_s : ce.src = bpP1Loc R pc tr 0 := hsrc.trans hloc
        have hmem := hce_tr 0 (Nat.zero_le _) (Or.inl hce_s)
        -- Every Phase-1 edge has guard `x = 1`, forcing `r = 1`.
        have hx1 : (c.val : Fin (R + 2) → ℝ≥0) (⟨R, by omega⟩ : Fin (R + 2)) = 1 := by
          have hg1 : ⟨R, .eq, 1⟩ ∈ ce.guard := by
            simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
            · cases ov with
              | none =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl <;> simp
              | some dv =>
                rcases dv with ⟨d, val⟩; dsimp only at hmem
                split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                · subst hmem; simp
                · subst hmem; simp
                · rcases hmem with rfl | rfl <;> simp
            · simp
            · rcases hmem with rfl | rfl <;> (simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega)
            · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
          have h := hguard ⟨R, .eq, 1⟩ hg1 (by dsimp; omega)
          dsimp only at h; simp only [CompOp.eval_def, Nat.cast_one] at h; exact h
        rw [hval] at hx1
        simp only [shiftVal_def, bpEntryVal_def, lt_self_iff_false, ↓reduceIte, zero_add] at hx1
        have hdur1 : dur = ((2 * t + 1 : ℕ) : ℝ≥0) := by rw [hdur, hx1]; push_cast; ring
        have hval1 : c.val = bpP1Val R t 0 regs regs' := by
          rw [hval, hx1]; funext x
          simp only [shiftVal_def, bpEntryVal_def, bpP1Val_def, Nat.not_lt_zero, ↓reduceIte]
          split_ifs <;> norm_num
        by_cases hR0 : R = 0
        · have hce_R : ce.src = bpP1Loc R pc tr R :=
            hce_s.trans (congrArg (bpP1Loc R pc tr) hR0.symm)
          have hval_R : c.val = bpP1Val R t R regs regs' :=
            hval1.trans (congrArg (fun s ↦ bpP1Val R t s regs regs') hR0.symm)
          obtain ⟨hl', hv'⟩ := p1Done_ok hce_R hdur1 hval_R hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inr (Or.inl ⟨hl', 0, by norm_num, by simp [hdur1],
              by rw [hv', shiftVal_zero]⟩))⟩⟩
        · obtain ⟨hl', hv'⟩ := p1Step_ok 0 (by omega) hce_s hdur1 hval1 hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inl ⟨1, le_rfl, by omega, hl', hdur1, hv'⟩)⟩⟩
      · -- `bpP1Loc R pc tr s` (`1 ≤ s ≤ R`)
        have hce_s : ce.src = bpP1Loc R pc tr s := hsrc.trans hloc
        have hmem := hce_tr s hsR (Or.inl hce_s)
        by_cases hs_eq : s = R
        · subst hs_eq
          obtain ⟨hl', hv'⟩ := p1Done_ok hce_s hdur hval hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inr (Or.inl ⟨hl', 0, by norm_num, by simp [hdur],
              by rw [hv', shiftVal_zero]⟩))⟩⟩
        · obtain ⟨hl', hv'⟩ := p1Step_ok s (by omega) hce_s hdur hval hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inl ⟨s + 1, by omega, by omega, hl', hdur, hv'⟩)⟩⟩
      · -- `bpP2Loc R pc tr 0`
        have hce_s : ce.src = bpP2Loc R pc tr 0 := hsrc.trans hloc
        have hmem := hce_tr 0 (Nat.zero_le _) (Or.inr hce_s)
        have hx2 : (c.val : Fin (R + 2) → ℝ≥0) (⟨R, by omega⟩ : Fin (R + 2)) = 2 := by
          have hg2 : ⟨R, .eq, 2⟩ ∈ ce.guard := by
            simp only [bpTrackEdges_def, List.mem_append, List.mem_flatMap, List.mem_range,
              List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with ((⟨i, hi, hmem⟩ | rfl) | ⟨i, hi, hmem⟩) | rfl
            · cases ov with
              | none =>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl
                · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
                · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
              | some dv =>
                rcases dv with ⟨d, val⟩; dsimp only at hmem
                split_ifs at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
                · subst hmem; simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
                · rcases hmem with rfl | rfl
                  · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
                  · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · simp only [bpP1Loc_def, bpP2Loc_def] at hce_s; omega
            · rcases hmem with rfl | rfl <;> simp
            · simp
          have h := hguard ⟨R, .eq, 2⟩ hg2 (by dsimp; omega)
          dsimp only at h; simp only [CompOp.eval_def, Nat.cast_ofNat] at h; exact h
        rw [hval] at hx2
        simp only [shiftVal_def, bpP1Val_def, lt_self_iff_false, ↓reduceIte] at hx2
        have hr_eq : r = 1 := by
          have : (1 : ℝ≥0) + r = 1 + 1 := by simpa [show (1 : ℝ≥0) + 1 = 2 by norm_num] using hx2
          exact add_left_cancel this
        have hdur2 : dur = ((2 * t + 2 : ℕ) : ℝ≥0) := by rw [hdur, hr_eq]; push_cast; ring
        have hval2 : c.val = bpP2Val R t 0 regs regs' := by
          rw [hval, hr_eq]; funext x
          simp only [shiftVal_def, bpP1Val_def, bpP2Val_def, Nat.not_lt_zero, ↓reduceIte]
          split_ifs <;> first | (norm_num; done) | (push_cast; ring)
        by_cases hR0 : R = 0
        · have hce_R : ce.src = bpP2Loc R pc tr R :=
            hce_s.trans (congrArg (bpP2Loc R pc tr) hR0.symm)
          have hval_R : c.val = bpP2Val R t R regs regs' :=
            hval2.trans (congrArg (fun s ↦ bpP2Val R t s regs regs') hR0.symm)
          obtain ⟨hl', hv'⟩ := p2Done_ok hce_R hdur2 hval_R hmem
          simp only [bpPcLoc_def] at hl'
          split_ifs at hl' with hnextM
          · right; right; right; right; right; right
            refine ⟨nextPc, hnextM, t + 1, regs', BitProg.Reach.step hreach hstep, Or.inl ?_⟩
            exact ⟨hl', by rw [hdur2]; push_cast; ring, hv'⟩
          · right; right; right; right; right; left; exact hl'
        · obtain ⟨hl', hv'⟩ := p2Step_ok 0 (by omega) hce_s hdur2 hval2 hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inr (Or.inr ⟨1, le_rfl, by omega, hl', hdur2, hv'⟩))⟩⟩
      · -- `bpP2Loc R pc tr s` (`1 ≤ s ≤ R`)
        have hce_s : ce.src = bpP2Loc R pc tr s := hsrc.trans hloc
        have hmem := hce_tr s hsR (Or.inr hce_s)
        by_cases hs_eq : s = R
        · subst hs_eq
          obtain ⟨hl', hv'⟩ := p2Done_ok hce_s hdur hval hmem
          simp only [bpPcLoc_def] at hl'
          split_ifs at hl' with hnextM
          · right; right; right; right; right; right
            refine ⟨nextPc, hnextM, t + 1, regs', BitProg.Reach.step hreach hstep, Or.inl ?_⟩
            exact ⟨hl', by rw [hdur]; push_cast; ring, hv'⟩
          · right; right; right; right; right; left; exact hl'
        · obtain ⟨hl', hv'⟩ := p2Step_ok s (by omega) hce_s hdur hval hmem
          right; right; right; right; right; right
          refine ⟨pc, hpc, t, regs, hreach, Or.inr ⟨tr, htr, ov, nextPc, hspec, hstep,
            Or.inr (Or.inr (Or.inr ⟨s + 1, by omega, by omega, hl', hdur, hv'⟩))⟩⟩

/-- Every reachable configuration of `compileBitProg P` satisfies `BPStateInv`. -/
private lemma compileBitProg_inv_reachable {P : BitProg} (hw : P.WellFormed)
    {dur : ℝ≥0} {c : Config ((compileBitProg P).ta.toTA (compileBitProg_wellFormed hw))}
    (hr : Reachable _ dur c) :
    BPStateInv P dur c.loc.val c.val := by
  induction hr with
  | init => exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | delay _ hdel ih => exact bpStateInv_delay hw ih hdel
  | discrete _ hdisc ih => exact bpStateInv_discrete hw ih hdisc

/-! ### Exact `SyncProblem` characterization -/

/-- Exact soundness and completeness of `compileBitProg`:
`compileBitProg P ∈ SyncProblem ↔ ∃ t : ℕ, ¬ P.BadTick t`. -/
theorem compileBitProg_mem_syncProblem_iff {P : BitProg} (hw : P.WellFormed) :
    compileBitProg P ∈ SyncProblem ↔ ∃ t : ℕ, ¬ P.BadTick t := by
  rcases P with ⟨R, instrs, mgt⟩
  set hwf := compileBitProg_wellFormed hw
  set A := (compileBitProg ⟨R, instrs, mgt⟩).ta.toTA hwf
  have hfin : A.final = ∅ := by ext l; simp [A, ConcreteTA.toTA_def, compileBitProg_def]; rfl
  have hnumLocs :
      (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs = 6 + instrs.length * bpBlockLen R := rfl
  have hmem_target : ∀ l : Fin (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs,
      l.val ∈ (compileBitProg ⟨R, instrs, mgt⟩).target ↔ l.val ≠ 3 ∧ l.val ≠ 4 := by
    intro l
    have hl : l.val < 6 + instrs.length * bpBlockLen R := l.isLt
    simp only [compileBitProg_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range]
    constructor
    · rintro ((h | h | h | h) | ⟨j, _, h⟩) <;> omega
    · rintro ⟨h3, h4⟩
      by_cases h6 : l.val < 6
      · interval_cases l.val <;> simp_all
      · right; exact ⟨l.val - 6, by omega, by omega⟩
  have h0lt : 0 < (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs := by rw [hnumLocs]; omega
  have h1lt : 1 < (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs := by rw [hnumLocs]; omega
  have h2lt : 2 < (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs := by rw [hnumLocs]; omega
  have h3lt : 3 < (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs := by rw [hnumLocs]; omega
  have h4lt : 4 < (compileBitProg ⟨R, instrs, mgt⟩).ta.numLocs := by rw [hnumLocs]; omega
  have hinv1_eq : (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 1 [] = [] := by
    rw [compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 1 (by omega)]; rfl
  have hinv2_eq :
      (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 2 [] = [⟨R, .le, 2⟩] := by
    rw [compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 2 (by omega)]; rfl
  have hinv3_eq :
      (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 3 [] = [⟨R, .lt, 2⟩] := by
    rw [compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 3 (by omega)]; rfl
  have hinv4_eq :
      (compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 4 [] = [⟨R, .le, 0⟩] := by
    rw [compileBitProg_inv_getD ⟨R, instrs, mgt⟩ 4 (by omega)]; rfl
  constructor
  · rintro ⟨hwf', _, _, _, θ, _, hall⟩
    have hall_r : ∀ c : Config A, Reachable A θ c →
        c.loc.val ∈ (compileBitProg ⟨R, instrs, mgt⟩).target := by
      intro c hr
      obtain ⟨ρ, hdur, hcfg⟩ := (reachable_iff_partialRun hfin θ c).mp hr
      have := hall ρ hdur
      rwa [hcfg] at this
    have hreach2 : ∀ n : ℕ, ∃ c : Config A,
        Reachable A ((2 * n : ℕ) : ℝ≥0) c ∧ c.loc.val = 2 ∧
        (c.val : Fin (R + 2) → ℝ≥0) (⟨R, by omega⟩ : Fin (R + 2)) = 0 := by
      intro n
      induction n with
      | zero =>
        have hinv2 : satisfies (zeroVal : Fin (R + 2) → ℝ≥0)
            (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 2 [])) := by
          rw [hinv2_eq]
          refine (@satisfies_toConstraint_iff (R + 2) zeroVal _).mpr ?_
          rintro a ha _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; simp [CompOp.eval_def, zeroVal_def]
        let c2 : Config A := ⟨⟨2, h2lt⟩, zeroVal, hinv2⟩
        have hce02 : (⟨0, [⟨R, .eq, 0⟩], none, [], 2⟩ : ConcreteEdge) ∈
            (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by simp [compileBitProg_def]
        have hr2 : Reachable A 0 c2 :=
          Reachable.discrete Reachable.init
            ⟨concreteEdge_mem_toTA hw hce02 h0lt h2lt rfl, rfl, rfl,
              (@satisfies_toConstraint_iff (R + 2) zeroVal [⟨R, .eq, 0⟩]).mpr (by
                rintro a ha _
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
                simp [CompOp.eval_def, zeroVal_def]),
              ⟨fun _ hx ↦ (by change _ ∈ ([] : List ℕ) at hx; cases hx), fun _ _ ↦ rfl⟩⟩
        exact ⟨c2, by simpa using hr2, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨cn, hrn, hlocn, hxn⟩ := ih
        let μdel : Fin (R + 2) → ℝ≥0 := shiftVal (cn.val : Fin (R + 2) → ℝ≥0) 2
        have hinv_del : satisfies μdel
            (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 2 [])) := by
          rw [hinv2_eq]
          refine (@satisfies_toConstraint_iff (R + 2) μdel _).mpr ?_
          rintro a ha hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; dsimp only at hlt ⊢
          simp only [CompOp.eval_def, μdel, Nat.cast_ofNat]
          calc (cn.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + 2 = 0 + 2 := congrArg (· + 2) hxn
            _ ≤ 2 := by norm_num
        let cdel : Config A := ⟨⟨2, h2lt⟩, μdel, hinv_del⟩
        have hrdel : Reachable A (((2 * n : ℕ) : ℝ≥0) + 2) cdel :=
          Reachable.delay hrn (delayStep_iff.mpr ⟨Fin.ext hlocn.symm, rfl⟩)
        let vnext : Fin (R + 2) → ℝ≥0 := fun x ↦ if x.val = R then 0 else μdel x
        have hinv_next : satisfies vnext
            (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 2 [])) := by
          rw [hinv2_eq]
          refine (@satisfies_toConstraint_iff (R + 2) vnext _).mpr ?_
          rintro a ha _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; simp [CompOp.eval_def, vnext]
        let cnext : Config A := ⟨⟨2, h2lt⟩, vnext, hinv_next⟩
        have hce22 : (⟨2, [⟨R, .eq, 2⟩], none, [R], 2⟩ : ConcreteEdge) ∈
            (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by simp [compileBitProg_def]
        have hrnext : Reachable A (((2 * n : ℕ) : ℝ≥0) + 2) cnext :=
          Reachable.discrete hrdel
            ⟨concreteEdge_mem_toTA hw hce22 h2lt h2lt rfl, rfl, rfl,
              (@satisfies_toConstraint_iff (R + 2) μdel [⟨R, .eq, 2⟩]).mpr (by
                rintro a ha hlt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
                dsimp only at hlt ⊢
                simp only [CompOp.eval_def, μdel, Nat.cast_ofNat]
                calc (cn.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + 2 = 0 + 2 := congrArg (· + 2) hxn
                  _ = 2 := zero_add 2),
              ⟨fun x hx ↦ by
                 change x.val ∈ [R] at hx
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                 simp [cnext, vnext, hx],
               fun x hx ↦ by
                 change ¬ (x.val ∈ [R]) at hx
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                 simp [cnext, cdel, vnext, hx]⟩⟩
        have htime : ((2 * n : ℕ) : ℝ≥0) + 2 = ((2 * (n + 1) : ℕ) : ℝ≥0) := by
          push_cast; ring
        exact ⟨cnext, htime ▸ hrnext, rfl, by simp [cnext, vnext]⟩
    -- Step 1: show `θ = 2 * t` for some `t : ℕ` (otherwise reach bad trap `loc = 3`).
    have heven : ∃ t : ℕ, θ = ((2 * t : ℕ) : ℝ≥0) := by
      let k : ℕ := Nat.floor ((θ : ℝ) / 2)
      have hk_le : ((2 * k : ℕ) : ℝ≥0) ≤ θ := by
        have h1 : (k : ℝ) ≤ (θ : ℝ) / 2 := Nat.floor_le (by positivity)
        have h2 : (2 * k : ℝ) ≤ (θ : ℝ) := by linarith
        exact_mod_cast h2
      have hk_lt : θ < ((2 * k + 2 : ℕ) : ℝ≥0) := by
        have h1 : (θ : ℝ) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (θ : ℝ) < 2 * (k : ℝ) + 2 := by linarith
        exact_mod_cast h2
      by_cases heq : θ = ((2 * k : ℕ) : ℝ≥0)
      · exact ⟨k, heq⟩
      · exfalso
        obtain ⟨ck, hrk, hlock, hxk⟩ := hreach2 k
        let r : ℝ≥0 := θ - ((2 * k : ℕ) : ℝ≥0)
        have hsum : ((2 * k : ℕ) : ℝ≥0) + r = θ := add_tsub_cancel_of_le hk_le
        have hr0 : 0 < r := by
          by_contra h
          have hr_eq0 : r = 0 := le_antisymm (le_of_not_gt h) zero_le
          rw [hr_eq0, add_zero] at hsum; exact heq hsum.symm
        have hr2 : r < 2 := by
          have : ((2 * k : ℕ) : ℝ≥0) + r < ((2 * k : ℕ) : ℝ≥0) + 2 := by
            rw [hsum]; simpa [Nat.cast_add] using hk_lt
          exact lt_of_add_lt_add_left this
        let μr : Fin (R + 2) → ℝ≥0 := shiftVal (ck.val : Fin (R + 2) → ℝ≥0) r
        have hinv2' : satisfies μr
            (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 2 [])) := by
          rw [hinv2_eq]
          refine (@satisfies_toConstraint_iff (R + 2) μr _).mpr ?_
          rintro a ha hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; dsimp only at hlt ⊢
          simp only [CompOp.eval_def, μr, Nat.cast_ofNat]
          calc (ck.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + r = 0 + r := congrArg (· + r) hxk
            _ = r := zero_add r
            _ ≤ 2 := hr2.le
        let c2' : Config A := ⟨⟨2, h2lt⟩, μr, hinv2'⟩
        have hr2' : Reachable A θ c2' := hsum ▸
          Reachable.delay hrk (delayStep_iff.mpr ⟨Fin.ext hlock.symm, rfl⟩)
        have hinv3 : satisfies μr
            (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 3 [])) := by
          rw [hinv3_eq]
          refine (@satisfies_toConstraint_iff (R + 2) μr _).mpr ?_
          rintro a ha hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          subst ha; dsimp only at hlt ⊢
          simp only [CompOp.eval_def, μr, Nat.cast_ofNat]
          calc (ck.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + r = 0 + r := congrArg (· + r) hxk
            _ = r := zero_add r
            _ < 2 := hr2
        let c3 : Config A := ⟨⟨3, h3lt⟩, μr, hinv3⟩
        have hce23 : (⟨2, [⟨R, .gt, 0⟩, ⟨R, .lt, 2⟩], none, [], 3⟩ : ConcreteEdge) ∈
            (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by simp [compileBitProg_def]
        have hr3 : Reachable A θ c3 :=
          Reachable.discrete hr2'
            ⟨concreteEdge_mem_toTA hw hce23 h2lt h3lt rfl, rfl, rfl,
              (@satisfies_toConstraint_iff (R + 2) μr [⟨R, .gt, 0⟩, ⟨R, .lt, 2⟩]).mpr (by
                rintro a ha hlt
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                rcases ha with rfl | rfl
                · dsimp only at hlt ⊢
                  simp only [CompOp.eval_def, μr, Nat.cast_zero]
                  calc (0 : ℝ≥0) < r := hr0
                    _ = 0 + r := (zero_add r).symm
                    _ = (ck.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + r := (congrArg (· + r) hxk).symm
                · dsimp only at hlt ⊢
                  simp only [CompOp.eval_def, μr, Nat.cast_ofNat]
                  calc (ck.val : Fin (R + 2) → ℝ≥0) ⟨R, hlt⟩ + r = 0 + r := congrArg (· + r) hxk
                    _ = r := zero_add r
                    _ < 2 := hr2),
              ⟨fun _ hx ↦ (by change _ ∈ ([] : List ℕ) at hx; cases hx), fun _ _ ↦ rfl⟩⟩
        exact ((hmem_target c3.loc).mp (hall_r c3 hr3)).1 rfl
    obtain ⟨t, rfl⟩ := heven
    refine ⟨t, fun hbad ↦ ?_⟩
    rcases hbad with htlt | ⟨pc, hpc, regs, next, hreach, hins⟩
    · dsimp only at htlt
      obtain ⟨ct, hrt, hloct, hxt⟩ := hreach2 t
      have htgt :
          (ct.val : Fin (R + 2) → ℝ≥0) (⟨R + 1, by omega⟩ : Fin (R + 2)) = ((2 * t : ℕ) : ℝ≥0) :=
        (compileBitProg_inv_reachable hw hrt).1
      have hinv4 : satisfies (ct.val : Fin (R + 2) → ℝ≥0)
          (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 4 [])) := by
        rw [hinv4_eq]
        refine (@satisfies_toConstraint_iff (R + 2) (ct.val : Fin (R + 2) → ℝ≥0) _).mpr ?_
        rintro a ha hlt; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha; dsimp only at hlt ⊢; simp only [CompOp.eval_def, Nat.cast_zero]
        exact le_of_eq hxt
      let c4 : Config A := ⟨⟨4, h4lt⟩, ct.val, hinv4⟩
      have hce24 : (⟨2, [⟨R, .eq, 0⟩, ⟨R + 1, .lt, 2 * mgt⟩], none, [], 4⟩ : ConcreteEdge) ∈
          (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by simp [compileBitProg_def]
      have hr4 : Reachable A ((2 * t : ℕ) : ℝ≥0) c4 :=
        Reachable.discrete hrt
          ⟨concreteEdge_mem_toTA hw hce24 h2lt h4lt rfl, Fin.ext hloct.symm, rfl,
            (@satisfies_toConstraint_iff (R + 2) (ct.val : Fin (R + 2) → ℝ≥0)
              [⟨R, .eq, 0⟩, ⟨R + 1, .lt, 2 * mgt⟩]).mpr (by
              rintro a ha hlt
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl
              · dsimp only at hlt ⊢; simp only [CompOp.eval_def, Nat.cast_zero]; exact hxt
              · dsimp only at hlt ⊢; simp only [CompOp.eval_def]
                exact lt_of_eq_of_lt htgt (by exact_mod_cast (show 2 * t < 2 * mgt by omega))),
            ⟨fun _ hx ↦ (by change _ ∈ ([] : List ℕ) at hx; cases hx), fun _ _ ↦ rfl⟩⟩
      exact ((hmem_target c4.loc).mp (hall_r c4 hr4)).2 rfl
    · obtain ⟨c, hrc, hlocc, hvalc⟩ := compileBitProg_reach_forward hw hreach
      have hloc_entry : c.loc.val = 6 + pc * bpBlockLen R := by
        rw [hlocc]; simp [bpPcLoc_def, hpc]
      have hinv4 : satisfies (c.val : Fin (R + 2) → ℝ≥0)
          (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 4 [])) := by
        rw [hinv4_eq]
        refine (@satisfies_toConstraint_iff (R + 2) (c.val : Fin (R + 2) → ℝ≥0) _).mpr ?_
        rintro a ha _; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        have hvalc' : (c.val : Fin (R + 2) → ℝ≥0) = bpEntryVal R t regs := hvalc
        simp [CompOp.eval_def, hvalc', bpEntryVal_def]
      let c4 : Config A := ⟨⟨4, h4lt⟩, c.val, hinv4⟩
      have hce4 : (⟨6 + pc * bpBlockLen R, [⟨R, .eq, 0⟩], none, [], 4⟩ : ConcreteEdge) ∈
          (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by
        simp only [compileBitProg_def, List.mem_append, List.mem_flatMap, List.mem_range]
        right; refine ⟨pc, hpc, ?_⟩
        rw [hins]
        simp [bpInstrEdges_def]
      have hr4 : Reachable A ((2 * t : ℕ) : ℝ≥0) c4 :=
        Reachable.discrete hrc
          ⟨concreteEdge_mem_toTA hw hce4 (hloc_entry ▸ c.loc.isLt) h4lt rfl,
            Fin.ext hloc_entry.symm, rfl,
            (@satisfies_toConstraint_iff (R + 2) (c.val : Fin (R + 2) → ℝ≥0) [⟨R, .eq, 0⟩]).mpr (by
              rintro a ha _
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
              have hvalc' : (c.val : Fin (R + 2) → ℝ≥0) = bpEntryVal R t regs := hvalc
              simp [CompOp.eval_def, hvalc', bpEntryVal_def]),
            ⟨fun _ hx ↦ (by change _ ∈ ([] : List ℕ) at hx; cases hx), fun _ _ ↦ rfl⟩⟩
      exact ((hmem_target c4.loc).mp (hall_r c4 hr4)).2 rfl
  · rintro ⟨t, hnotbad⟩
    refine ⟨hwf, rfl, rfl, rfl, ((2 * t : ℕ) : ℝ≥0), ?_, ?_⟩
    · -- Witness partial run staying in safe sink `loc = 1` for time `2 * t`.
      have hinv1_0 : satisfies (zeroVal : Fin (R + 2) → ℝ≥0)
          (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 1 [])) := by
        rw [hinv1_eq]; simp [satisfies_toConstraint_iff]
      let c1_0 : Config A := ⟨⟨1, h1lt⟩, zeroVal, hinv1_0⟩
      have hce01 : (⟨0, [⟨R, .eq, 0⟩], none, [], 1⟩ : ConcreteEdge) ∈
          (compileBitProg ⟨R, instrs, mgt⟩).ta.edges := by simp [compileBitProg_def]
      have hr1_0 : Reachable A 0 c1_0 :=
        Reachable.discrete Reachable.init
          ⟨concreteEdge_mem_toTA hw hce01 h0lt h1lt rfl, rfl, rfl,
            (@satisfies_toConstraint_iff (R + 2) zeroVal [⟨R, .eq, 0⟩]).mpr (by
              rintro a ha _
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
              simp [CompOp.eval_def, zeroVal_def]),
            ⟨fun _ hx ↦ (by change _ ∈ ([] : List ℕ) at hx; cases hx), fun _ _ ↦ rfl⟩⟩
      let μ1t : Fin (R + 2) → ℝ≥0 := shiftVal (zeroVal : Fin (R + 2) → ℝ≥0) ((2 * t : ℕ) : ℝ≥0)
      have hinv1_t : satisfies μ1t
          (toConstraint (R + 2) ((compileBitProg ⟨R, instrs, mgt⟩).ta.invariants.getD 1 [])) := by
        rw [hinv1_eq]; simp [satisfies_toConstraint_iff]
      let c1_t : Config A := ⟨⟨1, h1lt⟩, μ1t, hinv1_t⟩
      have hdel1 : DelayStep A c1_0 ((2 * t : ℕ) : ℝ≥0) c1_t :=
        delayStep_iff.mpr ⟨rfl, rfl⟩
      have hr1_t : Reachable A ((2 * t : ℕ) : ℝ≥0) c1_t := by
        simpa only [zero_add] using Reachable.delay hr1_0 hdel1
      obtain ⟨ρ, hdur, hcfg⟩ := (reachable_iff_partialRun hfin _ _).mp hr1_t
      have hmem1 : ρ.curConfig.loc.val ∈ (compileBitProg ⟨R, instrs, mgt⟩).target := by
        rw [hcfg]; exact (hmem_target c1_t.loc).mpr ⟨by dsimp [c1_t]; omega, by dsimp [c1_t]; omega⟩
      exact ⟨ρ, hdur, hmem1⟩
    · -- Every partial run at `2 * t` lands in `target`.
      intro ρ hdur
      have hr : Reachable A ((2 * t : ℕ) : ℝ≥0) ρ.curConfig :=
        (reachable_iff_partialRun hfin _ _).mpr ⟨ρ, hdur, rfl⟩
      have hinv := (compileBitProg_inv_reachable hw hr).2
      refine (hmem_target ρ.curConfig.loc).mpr ⟨?_, ?_⟩
      · intro h3
        rcases hinv with ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨_, k, r, hr0, hr2, heq, _⟩ |
          ⟨h, _⟩ | h | ⟨pc, _, _, _, _, hblk⟩
        · omega
        · omega
        · omega
        · have heqR : (2 * t : ℝ) = 2 * k + r := by exact_mod_cast heq
          have hr0R : (0 : ℝ) < r := by exact_mod_cast hr0
          have hr2R : (r : ℝ) < 2 := by exact_mod_cast hr2
          by_cases htk : t ≤ k
          · have : (2 * t : ℝ) ≤ 2 * k := by exact_mod_cast (show 2 * t ≤ 2 * k by omega)
            linarith
          · have : (2 * k + 2 : ℝ) ≤ 2 * t := by exact_mod_cast (show 2 * k + 2 ≤ 2 * t by omega)
            linarith
        · omega
        · omega
        · rcases hblk with ⟨h, _⟩ | ⟨_, _, _, _, _, _, hst⟩
          · omega
          · rcases hst with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;>
              (simp only [bpP1Loc_def, bpP2Loc_def] at h; omega)
      · intro h4
        rcases hinv with ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, t', heq, _, hbad⟩ | h |
          ⟨pc, _, _, _, _, hblk⟩
        · omega
        · omega
        · omega
        · omega
        · have ht_eq : t' = t := by
            have h2 : 2 * t = 2 * t' := by exact_mod_cast heq
            omega
          subst ht_eq; exact hnotbad hbad
        · omega
        · rcases hblk with ⟨h, _⟩ | ⟨_, _, _, _, _, _, hst⟩
          · omega
          · rcases hst with ⟨h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩ <;>
              (simp only [bpP1Loc_def, bpP2Loc_def] at h; omega)

end Papers.arxiv_2610_15478
