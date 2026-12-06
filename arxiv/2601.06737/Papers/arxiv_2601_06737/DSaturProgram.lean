module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Sinhal, Arpana Sinhal, Amit Sinhal,
   Amit Hirawat, "Algorithmic Reductions: Network Flow and NP-Completeness in Real-World
   Scheduling Problems", arXiv:2601.06737, https://arxiv.org/abs/2601.06737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06737.GreedyColoringWordRAM
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Implementation of Algorithm 3 (DSatur): Programs, Realization, and Subroutines

Defines the flat exact-basis Word-RAM subroutines (`dsPickStep`, `dsUpdateSatStep`, `dsRoundStep`,
`dsMain`, `dsProg`) for **Algorithm 3 (DSatur)** (`main.tex:365-393`), proves `Realizes` and
`ValidHistory`, and establishes subroutine specifications used by
`Papers.arxiv_2601_06737.DSaturWordRAM`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp (fillRange fillRange_realizes fillRange_spec
  validHistory_fillRange)
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section DSaturProgram

local macro "ds_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [greedyColoringWordBound, gcWorkspace2, dsScratch, dsHasColBase,
    dsSatBase, gcUsedBase, gcColBase, gcAdjBase, gcOffBase] at *
  first | omega | nlinarith))

theorem iterate_add_ds {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) :
    ∀ (a b : ℕ) (x : σ),
      iterate body d (a + b) x = iterate body d a x >>= fun y => iterate body d b y
  | 0, _, _ => by simp [iterate]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, iterate, iterate, bind_assoc]
    congr 1
    funext y
    exact iterate_add_ds body d a b y

/-- One iteration of the DSatur uncolored-vertex selection scan maximizing `(sat, deg)`. -/
@[expose]
def dsPickStep (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) := do
  let n := d.1.1
  let m2 := d.1.2
  let u := d.2.1.1
  let found := d.2.1.2
  let bestU := d.2.2.1
  let bestSat := d.2.2.2.1
  let bestDeg := d.2.2.2.2
  let cu ← Memory.read (gcColBase n m2 + u)
  if cu = 0 then
    let su ← Memory.read (dsSatBase n m2 + u)
    let off0 ← Memory.read (gcOffBase + u)
    let off1 ← Memory.read (gcOffBase + u + 1)
    let du := off1 - off0
    if found = 0 ∨ bestSat < su ∨ (bestSat = su ∧ bestDeg < du) then
      pure ((u + 1, 1), (u, su, du))
    else
      pure ((u + 1, found), (bestU, bestSat, bestDeg))
  else
    pure ((u + 1, found), (bestU, bestSat, bestDeg))

/-- Updates saturation degrees of uncolored neighbors of the newly colored vertex. -/
@[expose]
def dsUpdateSatStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let m2 := d.1.1.2
  let c := d.1.2
  let idx := d.2
  let u ← Memory.read (gcAdjBase n + idx)
  let cu ← Memory.read (gcColBase n m2 + u)
  if cu = 0 then
    let seen ← Memory.read (dsHasColBase n m2 + u * (n + 1) + c)
    if seen = 0 then
      Memory.write (dsHasColBase n m2 + u * (n + 1) + c) 1
      let s0 ← Memory.read (dsSatBase n m2 + u)
      if s0 < n then
        Memory.write (dsSatBase n m2 + u) (s0 + 1)
        pure (idx + 1)
      else
        pure (idx + 1)
    else
      pure (idx + 1)
  else
    pure (idx + 1)

/-- One full DSatur coloring round: pick vertex, find smallest unused color, update neighbors. -/
@[expose]
def dsRoundStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1
  let m2 := d.1.2
  let round := d.2
  let _ ← Memory.read 0
  let pick ← iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0))
  let v := pick.2.1
  let start ← Memory.read (gcOffBase + v)
  let stop ← Memory.read (gcOffBase + v + 1)
  let _ ← iterate gcMarkStep ((n, m2), round + 1) (stop - start) start
  let mex ← iterate gcMexStep ((n, m2), round + 1) (stop - start + 1) (1, 0)
  Memory.write (gcColBase n m2 + v) mex.2
  let _ ← iterate dsUpdateSatStep ((n, m2), mex.2) (stop - start) start
  pure (round + 1)

/-- Main DSatur subroutine initializing arrays and running `n` coloring rounds. -/
@[expose]
def dsMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let m2 := d.2
  let _ ← Memory.alloc (dsScratch n)
  fillRange ((gcColBase n m2, 0), n)
  fillRange ((gcUsedBase n m2, 0), n + 1)
  fillRange ((dsSatBase n m2, 0), n)
  fillRange ((dsHasColBase n m2, 0), n * (n + 1))
  let _ ← iterate dsRoundStep (n, m2) n 0
  pure 0

/-- Top-level DSatur Word-RAM program reading `(n, 2m)` from input and invoking `dsMain`. -/
@[expose]
def dsProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m2 ← Memory.read 2
  dsMain (n, m2)

theorem dsPickStep_def (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) :
    dsPickStep d = (do
      let cu ← Memory.read (gcColBase d.1.1 d.1.2 + d.2.1.1)
      if cu = 0 then
        let su ← Memory.read (dsSatBase d.1.1 d.1.2 + d.2.1.1)
        let off0 ← Memory.read (gcOffBase + d.2.1.1)
        let off1 ← Memory.read (gcOffBase + d.2.1.1 + 1)
        let du := off1 - off0
        if d.2.1.2 = 0 ∨ d.2.2.2.1 < su ∨ (d.2.2.2.1 = su ∧ d.2.2.2.2 < du) then
          pure ((d.2.1.1 + 1, 1), (d.2.1.1, su, du))
        else pure ((d.2.1.1 + 1, d.2.1.2), (d.2.2.1, d.2.2.2.1, d.2.2.2.2))
      else pure ((d.2.1.1 + 1, d.2.1.2), (d.2.2.1, d.2.2.2.1, d.2.2.2.2))) := rfl

theorem dsUpdateSatStep_def (d : ((ℕ × ℕ) × ℕ) × ℕ) :
    dsUpdateSatStep d = (do
      let u ← Memory.read (gcAdjBase d.1.1.1 + d.2)
      let cu ← Memory.read (gcColBase d.1.1.1 d.1.1.2 + u)
      if cu = 0 then
        let seen ← Memory.read (dsHasColBase d.1.1.1 d.1.1.2 + u * (d.1.1.1 + 1) + d.1.2)
        if seen = 0 then
          Memory.write (dsHasColBase d.1.1.1 d.1.1.2 + u * (d.1.1.1 + 1) + d.1.2) 1
          let s0 ← Memory.read (dsSatBase d.1.1.1 d.1.1.2 + u)
          if s0 < d.1.1.1 then
            Memory.write (dsSatBase d.1.1.1 d.1.1.2 + u) (s0 + 1)
            pure (d.2 + 1)
          else pure (d.2 + 1)
        else pure (d.2 + 1)
      else pure (d.2 + 1)) := rfl

theorem dsRoundStep_def (d : (ℕ × ℕ) × ℕ) :
    dsRoundStep d = (do
      let _ ← Memory.read 0
      let pick ← iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0))
      let v := pick.2.1
      let start ← Memory.read (gcOffBase + v)
      let stop ← Memory.read (gcOffBase + v + 1)
      let _ ← iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1) (stop - start) start
      let mex ← iterate gcMexStep ((d.1.1, d.1.2), d.2 + 1) (stop - start + 1) (1, 0)
      Memory.write (gcColBase d.1.1 d.1.2 + v) mex.2
      let _ ← iterate dsUpdateSatStep ((d.1.1, d.1.2), mex.2) (stop - start) start
      pure (d.2 + 1)) := rfl

theorem dsMain_def (d : ℕ × ℕ) :
    dsMain d = (do
      let _ ← Memory.alloc (dsScratch d.1)
      fillRange ((gcColBase d.1 d.2, 0), d.1)
      fillRange ((gcUsedBase d.1 d.2, 0), d.1 + 1)
      fillRange ((dsSatBase d.1 d.2, 0), d.1)
      fillRange ((dsHasColBase d.1 d.2, 0), d.1 * (d.1 + 1))
      let _ ← iterate dsRoundStep (d.1, d.2) d.1 0
      pure 0) := rfl

theorem dsProg_def (u : Unit) :
    dsProg u = (do
      let n ← Memory.read 1
      let m2 ← Memory.read 2
      dsMain (n, m2)) := rfl

theorem dsPickStep_state (d : (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (s : Memory.State) :
    (Memory.spec 0).clientState s (dsPickStep d) = s := by
  unfold dsPickStep
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
    dsimp only
    split_ifs <;> rw [clientState_pure]
  · rw [clientState_pure]

theorem clientResult_dsUpdateSatStep (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dsUpdateSatStep d) = d.2 + 1 := by
  unfold dsUpdateSatStep
  rw [clientResult_bind_read, clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_write, clientResult_bind_read]
      split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
    · simp only [clientResult_pure]
  · simp only [clientResult_pure]

theorem preservesAt_dsUpdateSatStep {a : ℕ} (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State)
    (ha : a < dsSatBase d.1.1.1 d.1.1.2 ∨ gcColBase d.1.1.1 d.1.1.2 + dsScratch d.1.1.1 ≤ a)
    (hu : s.mem (gcAdjBase d.1.1.1 + d.2) < d.1.1.1) (hc : d.1.2 ≤ d.1.1.1) :
    ((Memory.spec 0).clientState s (dsUpdateSatStep d)).mem a = s.mem a := by
  unfold dsUpdateSatStep
  rw [clientState_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_pure]
        dsimp only
        have hbound : s.mem (gcAdjBase d.1.1.1 + d.2) * (d.1.1.1 + 1) + d.1.2 <
            d.1.1.1 * (d.1.1.1 + 1) := by
          have := Nat.mul_le_mul_right (d.1.1.1 + 1) (show s.mem (gcAdjBase d.1.1.1 + d.2) ≤
            d.1.1.1 - 1 by omega)
          nlinarith
        rw [Function.update_of_ne (by rcases ha with h | h <;> ds_omega),
          Function.update_of_ne (by rcases ha with h | h <;> ds_omega)]
      · rw [clientState_pure]
        dsimp only
        have hbound : s.mem (gcAdjBase d.1.1.1 + d.2) * (d.1.1.1 + 1) + d.1.2 <
            d.1.1.1 * (d.1.1.1 + 1) := by
          have := Nat.mul_le_mul_right (d.1.1.1 + 1) (show s.mem (gcAdjBase d.1.1.1 + d.2) ≤
            d.1.1.1 - 1 by omega)
          nlinarith
        rw [Function.update_of_ne (by rcases ha with h | h <;> ds_omega)]
    · rw [clientState_pure]
  · rw [clientState_pure]

private theorem dsPickStep_realizes :
    Realizes .exact dsPickStep
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (fun w d s => Fits w (gcWorkspace2 d.1.1 d.1.2) ∧
        d.2.1.1 < d.1.1 ∧
        (∀ u < d.1.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + d.1.1) ≤ d.1.2)
      (fun _ _ => 0) := by
  unfold dsPickStep
  realize
  all_goals
    obtain ⟨hw, hu, hmono, hoff_le⟩ := h
    first
    | exact hmono _ hu
    | (apply hw.of_le
       have hstop := off_le_of_mono hmono hoff_le (d.2.1.1 + 1) (by omega); ds_omega)

private theorem dsUpdateSatStep_realizes :
    Realizes .exact dsUpdateSatStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1.1 d.1.1.2) ∧
        d.2 < d.1.1.2 ∧
        d.1.2 ≤ d.1.1.1 ∧
        s.mem (gcAdjBase d.1.1.1 + d.2) < d.1.1.1)
      (fun _ _ => 0) := by
  unfold dsUpdateSatStep
  realize
  all_goals
    obtain ⟨hw, hidx, hc, hu⟩ := h
    apply hw.of_le
    have hlt : s.mem (gcAdjBase d.1.1.1 + d.2) * (d.1.1.1 + 1) + d.1.2 <
        d.1.1.1 * (d.1.1.1 + 1) := by
      have := Nat.mul_le_mul_right (d.1.1.1 + 1)
        (show s.mem (gcAdjBase d.1.1.1 + d.2) ≤ d.1.1.1 - 1 by omega)
      nlinarith
    ds_omega

theorem dsPick_best_lt {n m2 : ℕ} (hn : 0 < n) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1 <
      n := by
  have hinv := iterate_invariant_of dsPickStep (n, m2)
    (fun rem p _ => p.1.1 + rem = n ∧ p.2.1 < n)
    (fun rem p t ⟨hsum, hbu⟩ => by
      unfold dsPickStep; rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
        dsimp only
        split_ifs <;> simp only [clientResult_pure]
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, hbu⟩
      · simp only [clientResult_pure]; exact ⟨by omega, hbu⟩)
    (s := s) (n := n) (a := ((0, 0), (0, 0, 0))) ⟨Nat.zero_add n, hn⟩
  exact hinv.2

theorem gcMex_snd_le_ds {n m2 stamp : ℕ} :
    ∀ rem p t, p.1 ≤ n → p.2 ≤ n →
      ((Memory.spec 0).clientResult t (iterate gcMexStep ((n, m2), stamp) rem p)).2 ≤ n
  | 0, p, _, _, hp2 => hp2
  | rem + 1, p, t, hp1, hp2 => by
    rw [iterate, clientResult_bind, gcMexStep_state]
    refine gcMex_snd_le_ds rem _ t ?_ ?_ <;>
    · unfold gcMexStep; rw [clientResult_bind_read]; split_ifs
      · rw [clientResult_bind_read]; split_ifs with hlt <;> simp only [clientResult_pure]
        · dsimp only at hlt; omega
        · exact hp1
      · simp only [clientResult_pure]; first | exact hp1 | exact hp2

private theorem dsRoundStep_realizes :
    Realizes .exact dsRoundStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => Fits w (gcWorkspace2 d.1.1 d.1.2) ∧
        d.2 < d.1.1 ∧
        (∀ u < d.1.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + d.1.1) ≤ d.1.2 ∧
        (∀ idx < d.1.2, s.mem (gcAdjBase d.1.1 + idx) < d.1.1) ∧
        (∀ u < d.1.1, s.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1))
      (fun _ _ => 0) := by
  unfold dsRoundStep
  realize [dsPickStep_realizes, gcMarkStep_realizes, gcMexStep_realizes, dsUpdateSatStep_realizes]
  all_goals
    obtain ⟨hw, hround, hmono, hoff_le, hadj, hcol⟩ := h
    have hv_lt : ((Memory.spec 0).clientResult s
        (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1 < d.1.1 :=
      dsPick_best_lt (by omega) s
    try rw [clientState_iterate_eq_of _ _ (fun _ t => dsPickStep_state _ t)] at *
    try exact hmono _ hv_lt
    try (apply hw.of_le; ds_omega)
  · refine iterationSafe_of_stepInv _ _ w _ (fun rem p t =>
      p.1.1 + rem ≤ d.1.1 ∧
      (∀ u < d.1.1, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1)) ∧
      t.mem (gcOffBase + d.1.1) ≤ d.1.2) ?_ ⟨(Nat.zero_add d.1.1).le, hmono, hoff_le⟩
    intro rem p t ⟨hsum, hmono_t, hoff_t⟩
    dsimp only
    refine ⟨⟨hw, by omega, hmono_t, hoff_t⟩, ?_⟩
    rw [dsPickStep_state]
    refine ⟨?_, hmono_t, hoff_t⟩
    unfold dsPickStep; rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
      dsimp only; split_ifs <;> simp only [clientResult_pure] <;> omega
    · simp only [clientResult_pure]; omega
  · set v := ((Memory.spec 0).clientResult s
      (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1
    have hstop_le := off_le_of_mono hmono hoff_le (v + 1) (by omega)
    refine iterationSafe_of_stepInv _ _ w _ (fun rem idx t =>
      idx + rem ≤ s.mem (gcOffBase + v + 1) ∧
      (∀ idx' < d.1.2, t.mem (gcAdjBase d.1.1 + idx') < d.1.1) ∧
      (∀ u < d.1.1, t.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1)) ?_
      ⟨by have := hmono _ hv_lt; omega, hadj, hcol⟩
    intro rem idx t ⟨hsum, hadj_t, hcol_t⟩
    dsimp only
    have hidx_lt : idx < d.1.2 := by
      rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
    have hu_lt := hadj_t idx hidx_lt
    refine ⟨⟨hw.of_le (by ds_omega), hw, hidx_lt, by omega, hu_lt, hcol_t _ hu_lt⟩, ?_⟩
    rw [clientResult_gcMarkStep]
    refine ⟨by omega, fun idx' hidx' => ?_, fun u hu => ?_⟩
    · rw [preservesAt_gcMarkStep _ t (Or.inl (by ds_omega)) (hcol_t _ hu_lt)]
      exact hadj_t idx' hidx'
    · rw [preservesAt_gcMarkStep _ t (Or.inl (by ds_omega)) (hcol_t _ hu_lt)]
      exact hcol_t u hu
  · have hstop_le := off_le_of_mono hmono hoff_le
      (((Memory.spec 0).clientResult s
        (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1 + 1) (by omega)
    rw [show gcOffBase + ((Memory.spec 0).clientResult s
        (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1 + 1 =
      gcOffBase + (((Memory.spec 0).clientResult s
        (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1 + 1) by omega]
    apply hw.of_le; ds_omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ (p : ℕ × ℕ) _ => p.1 ≤ d.1.1 ∧ p.2 ≤ d.1.1) ?_
      (a := (1, 0)) ⟨by omega, Nat.zero_le _⟩
    intro rem p t ⟨hp1, hp2⟩
    dsimp only
    refine ⟨⟨hw.of_le (by ds_omega), hw, hp1, hp2⟩, ?_⟩
    rw [gcMexStep_def]; dsimp only; rw [clientResult_bind_read]; split_ifs
    · rw [clientResult_bind_read]; split_ifs <;> simp only [clientResult_pure]
      · exact ⟨by omega, by omega⟩
      · exact ⟨hp1, hp1⟩
    · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩
  · set v := ((Memory.spec 0).clientResult s
      (iterate dsPickStep (d.1.1, d.1.2) d.1.1 ((0, 0), (0, 0, 0)))).2.1
    have hstop_le := off_le_of_mono hmono hoff_le (v + 1) (by omega)
    have hmark_adj : ∀ idx' < d.1.2, ((Memory.spec 0).clientState s
        (iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1)
          (s.mem (gcOffBase + v + 1) - s.mem (gcOffBase + v))
          (s.mem (gcOffBase + v)))).mem (gcAdjBase d.1.1 + idx') < d.1.1 := by
      have hinv := iterate_invariant_of gcMarkStep ((d.1.1, d.1.2), d.2 + 1)
        (fun rem idx t => idx + rem ≤ s.mem (gcOffBase + v + 1) ∧
          (∀ idx' < d.1.2, t.mem (gcAdjBase d.1.1 + idx') < d.1.1) ∧
          (∀ u < d.1.1, t.mem (gcColBase d.1.1 d.1.2 + u) ≤ d.1.1))
        (fun rem idx t ⟨hsum, hadj_t, hcol_t⟩ => by
          have hidx_lt : idx < d.1.2 := by
            rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
          have hu_lt := hadj_t idx hidx_lt
          rw [clientResult_gcMarkStep]
          refine ⟨by omega, fun idx' hidx' => ?_, fun u hu => ?_⟩
          · rw [preservesAt_gcMarkStep _ t (Or.inl (by ds_omega)) (hcol_t _ hu_lt)]
            exact hadj_t idx' hidx'
          · rw [preservesAt_gcMarkStep _ t (Or.inl (by ds_omega)) (hcol_t _ hu_lt)]
            exact hcol_t u hu)
        (s := s) (n := s.mem (gcOffBase + v + 1) - s.mem (gcOffBase + v))
        (a := s.mem (gcOffBase + v)) ⟨by have := hmono _ hv_lt; omega, hadj, hcol⟩
      exact hinv.2.1
    set t1 := (Memory.spec 0).clientState s
      (iterate gcMarkStep ((d.1.1, d.1.2), d.2 + 1)
        (s.mem (gcOffBase + v + 1) - s.mem (gcOffBase + v)) (s.mem (gcOffBase + v)))
    set c := ((Memory.spec 0).clientResult t1
      (iterate gcMexStep ((d.1.1, d.1.2), d.2 + 1)
        (s.mem (gcOffBase + v + 1) - s.mem (gcOffBase + v) + 1) (1, 0))).2
    have hc_le : c ≤ d.1.1 := gcMex_snd_le_ds _ (1, 0) t1 (by omega) (by omega)
    refine iterationSafe_of_stepInv _ _ w _ (fun rem idx t =>
      idx + rem ≤ s.mem (gcOffBase + v + 1) ∧
      (∀ idx' < d.1.2, t.mem (gcAdjBase d.1.1 + idx') < d.1.1)) ?_
      ⟨by have := hmono _ hv_lt; omega, fun idx' hidx' => by
        dsimp only
        rw [Function.update_of_ne (by ds_omega),
          clientState_iterate_eq_of _ _ (fun _ s' => gcMexStep_state _ s')]
        exact hmark_adj idx' hidx'⟩
    intro rem idx t ⟨hsum, hadj_t⟩
    dsimp only
    have hidx_lt : idx < d.1.2 := by
      rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
    have hu_lt := hadj_t idx hidx_lt
    refine ⟨⟨hw, hidx_lt, hc_le, hu_lt⟩, ?_⟩
    rw [clientResult_dsUpdateSatStep]
    exact ⟨by omega, fun idx' hidx' => by
      rw [preservesAt_dsUpdateSatStep _ t (Or.inl (by ds_omega)) hu_lt hc_le]
      exact hadj_t idx' hidx'⟩

private theorem dsRoundStep_col_le {n m2 i : ℕ} {t : Memory.State}
    (hv_lt : ((Memory.spec 0).clientResult t
      (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1 < n)
    (hmono : ∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1))
    (hoff : t.mem (gcOffBase + n) ≤ m2)
    (hadj : ∀ idx < m2, t.mem (gcAdjBase n + idx) < n)
    (hcol : ∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) :
    ∀ u < n, ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem
      (gcColBase n m2 + u) ≤ n := by
  intro u hu
  unfold dsRoundStep
  rw [clientState_bind_read, clientState_bind,
    clientState_iterate_eq_of _ _ (fun _ s => dsPickStep_state _ s)]
  set v := ((Memory.spec 0).clientResult t
    (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1
  have hstop_le := off_le_of_mono hmono hoff (v + 1) (by omega)
  rw [clientState_bind_read, clientState_bind_read, clientState_bind]
  have hmark : (∀ idx' < m2, ((Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), i + 1)
          (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v)) (t.mem (gcOffBase + v)))).mem
          (gcAdjBase n + idx') < n) ∧
      (∀ w < n, ((Memory.spec 0).clientState t
        (iterate gcMarkStep ((n, m2), i + 1)
          (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v)) (t.mem (gcOffBase + v)))).mem
          (gcColBase n m2 + w) ≤ n) := by
    have hinv := iterate_invariant_of gcMarkStep ((n, m2), i + 1)
      (fun rem idx s' => idx + rem ≤ t.mem (gcOffBase + v + 1) ∧
        (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
        (∀ w < n, s'.mem (gcColBase n m2 + w) ≤ n))
      (fun rem idx s' ⟨hsum, ha', hc'⟩ => by
        have hidx_lt : idx < m2 := by
          rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
        have hu_lt := ha' idx hidx_lt
        rw [clientResult_gcMarkStep]
        exact ⟨by omega,
          fun idx' hidx' => by
            rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
            exact ha' idx' hidx',
          fun w hw => by
            rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
            exact hc' w hw⟩)
      (s := t) (n := t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
      (a := t.mem (gcOffBase + v)) ⟨by have := hmono _ hv_lt; omega, hadj, hcol⟩
    exact hinv.2
  set t1 := (Memory.spec 0).clientState t
    (iterate gcMarkStep ((n, m2), i + 1)
      (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v)) (t.mem (gcOffBase + v)))
  rw [clientState_bind, clientState_iterate_eq_of _ _ (fun _ s => gcMexStep_state _ s),
    clientState_bind_write, clientState_bind, clientState_pure]
  set c := ((Memory.spec 0).clientResult t1
    (iterate gcMexStep ((n, m2), i + 1)
      (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v) + 1) (1, 0))).2
  have hc_le : c ≤ n := gcMex_snd_le_ds _ (1, 0) t1 (by omega) (by omega)
  set t2 : Memory.State := ⟨Function.update t1.mem (gcColBase n m2 + v) c, t1.frontier⟩
  have ht2_adj : ∀ idx' < m2, t2.mem (gcAdjBase n + idx') < n := fun idx' hidx' => by
    dsimp only [t2]; rw [Function.update_of_ne (by ds_omega)]; exact hmark.1 idx' hidx'
  have ht2_col : ∀ w < n, t2.mem (gcColBase n m2 + w) ≤ n := fun w hw => by
    dsimp only [t2]
    by_cases hwv : w = v
    · subst hwv; rw [Function.update_self]; exact hc_le
    · rw [Function.update_of_ne (by ds_omega)]; exact hmark.2 w hw
  have hupd := iterate_invariant_of dsUpdateSatStep ((n, m2), c)
    (fun rem idx s' => idx + rem ≤ t.mem (gcOffBase + v + 1) ∧
      (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
      (∀ w < n, s'.mem (gcColBase n m2 + w) ≤ n))
    (fun rem idx s' ⟨hsum, ha', hc'⟩ => by
      have hidx_lt : idx < m2 := by
        rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
      have hu_lt := ha' idx hidx_lt
      rw [clientResult_dsUpdateSatStep]
      exact ⟨by omega,
        fun idx' hidx' => by
          rw [preservesAt_dsUpdateSatStep _ s' (Or.inl (by ds_omega)) hu_lt hc_le]
          exact ha' idx' hidx',
        fun w hw => by
          rw [preservesAt_dsUpdateSatStep _ s' (Or.inl (by ds_omega)) hu_lt hc_le]
          exact hc' w hw⟩)
    (s := t2) (n := t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
    (a := t.mem (gcOffBase + v)) ⟨by have := hmono _ hv_lt; omega, ht2_adj, ht2_col⟩
  exact hupd.2.2 u hu

theorem preservesAt_dsRoundStep {n m2 i a : ℕ} {t : Memory.State}
    (ha : a < gcColBase n m2)
    (hv_lt : ((Memory.spec 0).clientResult t
      (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1 < n)
    (hmono : ∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1))
    (hoff : t.mem (gcOffBase + n) ≤ m2)
    (hadj : ∀ idx < m2, t.mem (gcAdjBase n + idx) < n)
    (hcol : ∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) :
    ((Memory.spec 0).clientState t (dsRoundStep ((n, m2), i))).mem a = t.mem a := by
  unfold dsRoundStep
  rw [clientState_bind_read, clientState_bind,
    clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s'),
    clientState_bind_read, clientState_bind_read, clientState_bind]
  set v := ((Memory.spec 0).clientResult t
    (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1
  have hstop_le := off_le_of_mono hmono hoff (v + 1) (by omega)
  have hmark := iterate_invariant_of gcMarkStep ((n, m2), i + 1)
    (fun r idx s' => idx + r ≤ t.mem (gcOffBase + v + 1) ∧
      (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
      (∀ w < n, s'.mem (gcColBase n m2 + w) ≤ n) ∧ s'.mem a = t.mem a)
    (fun r idx s' ⟨hs', ha', hc', hmem'⟩ => by
      have hidx_lt : idx < m2 := by
        rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hs'; omega
      have hu_lt := ha' idx hidx_lt
      rw [clientResult_gcMarkStep]
      refine ⟨by omega,
        fun idx' hidx' => by
          rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
          exact ha' idx' hidx',
        fun w hw' => by
          rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
          exact hc' w hw',
        by rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]; exact hmem'⟩)
    (s := t) (n := t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
    (a := t.mem (gcOffBase + v)) ⟨by have := hmono _ hv_lt; omega, hadj, hcol, rfl⟩
  set t1 := (Memory.spec 0).clientState t
    (iterate gcMarkStep ((n, m2), i + 1)
      (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v)) (t.mem (gcOffBase + v)))
  rw [clientState_bind, clientState_iterate_eq_of _ _ (fun _ s' => gcMexStep_state _ s'),
    clientState_bind_write, clientState_bind, clientState_pure]
  set c := ((Memory.spec 0).clientResult t1
    (iterate gcMexStep ((n, m2), i + 1)
      (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v) + 1) (1, 0))).2
  have hc_le : c ≤ n := gcMex_snd_le_ds _ (1, 0) t1 (by omega) (by omega)
  set t2 : Memory.State := ⟨Function.update t1.mem (gcColBase n m2 + v) c, t1.frontier⟩
  have ht2_a : t2.mem a = t.mem a := by
    dsimp only [t2]; rw [Function.update_of_ne (by omega)]; exact hmark.2.2.2
  have ht2_adj : ∀ idx' < m2, t2.mem (gcAdjBase n + idx') < n := fun idx' hidx' => by
    dsimp only [t2]; rw [Function.update_of_ne (by ds_omega)]; exact hmark.2.1 idx' hidx'
  exact (iterate_invariant_of dsUpdateSatStep ((n, m2), c)
    (fun r idx s' => idx + r ≤ t.mem (gcOffBase + v + 1) ∧
      (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧ s'.mem a = t.mem a)
    (fun r idx s' ⟨hs', ha', hmem'⟩ => by
      have hidx_lt : idx < m2 := by
        rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hs'; omega
      have hu_lt := ha' idx hidx_lt
      rw [clientResult_dsUpdateSatStep]
      exact ⟨by omega,
        fun idx' hidx' => by
          rw [preservesAt_dsUpdateSatStep _ s' (Or.inl (by ds_omega)) hu_lt hc_le]
          exact ha' idx' hidx',
        by
          rw [preservesAt_dsUpdateSatStep _ s' (Or.inl (by ds_omega)) hu_lt hc_le]
          exact hmem'⟩)
    (s := t2) (n := t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
    (a := t.mem (gcOffBase + v)) ⟨by have := hmono _ hv_lt; omega, ht2_adj, ht2_a⟩).2.2

theorem clientResult_dsRoundStep (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (dsRoundStep d) = d.2 + 1 := by
  unfold dsRoundStep
  rw [clientResult_bind_read, clientResult_bind, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind, clientResult_bind, clientResult_bind_write, clientResult_bind,
    clientResult_pure]

private theorem dsMain_realizes :
    Realizes .exact dsMain WordEncoding.encode WordEncoding.encode
      (fun w d s => Fits w (gcWorkspace2 d.1 d.2) ∧
        Fits w (s.frontier + dsScratch d.1) ∧
        gcColBase d.1 d.2 ≤ s.frontier ∧
        (∀ u < d.1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + d.1) ≤ d.2 ∧
        (∀ idx < d.2, s.mem (gcAdjBase d.1 + idx) < d.1))
      (fun _ _ => 0) := by
  unfold dsMain
  realize [fillRange_realizes, dsRoundStep_realizes]
  all_goals
    obtain ⟨hw, hfr, hcol_base, hmono, hoff_le, hadj⟩ := h
    try (apply hw.of_le; ds_omega)
  · set s1 : Memory.State :=
        { mem := clear s.mem s.frontier (dsScratch d.1), frontier := s.frontier + dsScratch d.1 }
    have hf1 := fillRange_spec (gcColBase d.1 d.2) 0 d.1 s1
    set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase d.1 d.2, 0), d.1))
    have hf2 := fillRange_spec (gcUsedBase d.1 d.2) 0 (d.1 + 1) s2
    set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase d.1 d.2, 0), d.1 + 1))
    have hf3 := fillRange_spec (dsSatBase d.1 d.2) 0 d.1 s3
    set s4 := (Memory.spec 0).clientState s3 (fillRange ((dsSatBase d.1 d.2, 0), d.1))
    have hf4 := fillRange_spec (dsHasColBase d.1 d.2) 0 (d.1 * (d.1 + 1)) s4
    have hpres_lt : ∀ {a : ℕ}, a < gcColBase d.1 d.2 →
        ((Memory.spec 0).clientState s4
          (fillRange ((dsHasColBase d.1 d.2, 0), d.1 * (d.1 + 1)))).mem a = s.mem a :=
      fun {a} ha => by
        rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
          hf2.2 _ (Or.inl (by ds_omega)), hf1.2 _ (Or.inl (by ds_omega))]
        dsimp only [s1]
        exact clear_of_not_owns fun hown => by have : s.frontier ≤ a := hown.1; omega
    have hcol0 : ∀ u < d.1, ((Memory.spec 0).clientState s4
        (fillRange ((dsHasColBase d.1 d.2, 0), d.1 * (d.1 + 1)))).mem
          (gcColBase d.1 d.2 + u) ≤ d.1 := fun u hu => by
      rw [hf4.2 _ (Or.inl (by ds_omega)), hf3.2 _ (Or.inl (by ds_omega)),
        hf2.2 _ (Or.inl (by ds_omega)), hf1.1 u hu]
      exact Nat.zero_le _
    refine iterationSafe_of_stepInv _ _ w _ (fun rem i t =>
      i + rem ≤ d.1 ∧
      (∀ u < d.1, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1)) ∧
      t.mem (gcOffBase + d.1) ≤ d.2 ∧
      (∀ idx < d.2, t.mem (gcAdjBase d.1 + idx) < d.1) ∧
      (∀ u < d.1, t.mem (gcColBase d.1 d.2 + u) ≤ d.1)) ?_
      ⟨by omega,
        fun u hu => by rw [hpres_lt (by ds_omega), hpres_lt (by ds_omega)]; exact hmono u hu,
        by rw [hpres_lt (by ds_omega)]; exact hoff_le,
        fun idx hidx => by rw [hpres_lt (by ds_omega)]; exact hadj idx hidx, hcol0⟩
    intro rem i t ⟨hsum, hmono_t, hoff_t, hadj_t, hcol_t⟩
    dsimp only
    refine ⟨⟨hw, by omega, hmono_t, hoff_t, hadj_t, hcol_t⟩, ?_⟩
    have hv_lt : ((Memory.spec 0).clientResult t
        (iterate dsPickStep (d.1, d.2) d.1 ((0, 0), (0, 0, 0)))).2.1 < d.1 :=
      dsPick_best_lt (by omega) t
    rw [clientResult_dsRoundStep]
    exact ⟨by omega,
      fun u hu => by
        rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t,
          preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
        exact hmono_t u hu,
      by
        rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
        exact hoff_t,
      fun idx hidx => by
        rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
        exact hadj_t idx hidx,
      dsRoundStep_col_le hv_lt hmono_t hoff_t hadj_t hcol_t⟩

theorem dsProg_realizes :
    Realizes .exact dsProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s => Fits w (gcWorkspace2 (s.mem 1) (s.mem 2)) ∧
        Fits w (s.frontier + dsScratch (s.mem 1)) ∧
        gcColBase (s.mem 1) (s.mem 2) ≤ s.frontier ∧
        (∀ u < s.mem 1, s.mem (gcOffBase + u) ≤ s.mem (gcOffBase + u + 1)) ∧
        s.mem (gcOffBase + s.mem 1) ≤ s.mem 2 ∧
        (∀ idx < s.mem 2, s.mem (gcAdjBase (s.mem 1) + idx) < s.mem 1))
      (fun _ _ => 0) := by
  unfold dsProg
  realize [dsMain_realizes]
  all_goals
    obtain ⟨hw, hfr, hcb, hmono, hoff, hadj⟩ := h
    try exact hw.of_le (by ds_omega)
    try exact hfr
    try exact hcb
    try exact hmono
    try exact hoff
  exact hadj

private abbrev DsReady (w n m2 : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ gcColBase n m2 + dsScratch n ≤ s.frontier

private theorem validHistory_dsPickStep {w n m2 u found bU bS bD : ℕ} {t : Memory.State}
    (ht : DsReady w n m2 t) (hu : u < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (dsPickStep ((n, m2), ((u, found), (bU, bS, bD))))) := by
  unfold dsPickStep
  refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
  split_ifs
  · refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
    refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
    refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
    dsimp only
    split_ifs <;> exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_dsUpdateSatStep {w n m2 c idx : ℕ} {t : Memory.State}
    (ht : DsReady w n m2 t) (hw : Fits w (gcWorkspace2 n m2))
    (hidx : idx < m2) (hc : c ≤ n) (hu : t.mem (gcAdjBase n + idx) < n) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (dsUpdateSatStep (((n, m2), c), idx))) := by
  unfold dsUpdateSatStep
  refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
  refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
  have hlt : t.mem (gcAdjBase n + idx) * (n + 1) + c < n * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) (show t.mem (gcAdjBase n + idx) ≤ n - 1 by omega)
    nlinarith
  split_ifs
  · refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
    split_ifs
    · refine validHistory_write_bind (by have := ht.2; ds_omega) (hw.of_le (by ds_omega)) ?_
      refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
      split_ifs
      · exact validHistory_write_bind (by have := ht.2; ds_omega) (hw.of_le (by ds_omega))
          (validHistory_pure _ _ _)
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

theorem validHistory_dsMain {w n m2 : ℕ} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : st.frontier = gcColBase n m2)
    (hw : Fits w (gcWorkspace2 n m2))
    (hmono : ∀ u < n, st.mem (gcOffBase + u) ≤ st.mem (gcOffBase + u + 1))
    (hoff : st.mem (gcOffBase + n) ≤ m2)
    (hadj : ∀ idx < m2, st.mem (gcAdjBase n + idx) < n) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (dsMain (n, m2))) := by
  unfold dsMain
  dsimp only
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (dsScratch n))) :=
    validHistory_alloc (by rw [hfr]; exact hw.of_le (by ds_omega))
  refine validHistory_bind_step halloc ?_
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (dsScratch n))
  have hs1 : DsReady w n m2 s1 :=
    ⟨wellFormed_clientState hwf halloc,
      by change gcColBase n m2 + dsScratch n ≤ st.frontier + dsScratch n; rw [hfr]⟩
  have hf1 := validHistory_fillRange (base := gcColBase n m2) (val := 0) (len := n)
    hs1.1 (by have := hs1.2; ds_omega) (fits_zero w)
  refine validHistory_bind_step hf1 ?_
  set s2 := (Memory.spec 0).clientState s1 (fillRange ((gcColBase n m2, 0), n))
  have hs2 : DsReady w n m2 s2 := MonotoneMemInv.pres hs1 hf1
  have hf2 := validHistory_fillRange (base := gcUsedBase n m2) (val := 0) (len := n + 1)
    hs2.1 (by have := hs2.2; ds_omega) (fits_zero w)
  refine validHistory_bind_step hf2 ?_
  set s3 := (Memory.spec 0).clientState s2 (fillRange ((gcUsedBase n m2, 0), n + 1))
  have hs3 : DsReady w n m2 s3 := MonotoneMemInv.pres hs2 hf2
  have hf3 := validHistory_fillRange (base := dsSatBase n m2) (val := 0) (len := n)
    hs3.1 (by have := hs3.2; ds_omega) (fits_zero w)
  refine validHistory_bind_step hf3 ?_
  set s4 := (Memory.spec 0).clientState s3 (fillRange ((dsSatBase n m2, 0), n))
  have hs4 : DsReady w n m2 s4 := MonotoneMemInv.pres hs3 hf3
  have hf4 := validHistory_fillRange (base := dsHasColBase n m2) (val := 0) (len := n * (n + 1))
    hs4.1 (by have := hs4.2; ds_omega) (fits_zero w)
  refine validHistory_bind_step hf4 ?_
  set s5 := (Memory.spec 0).clientState s4 (fillRange ((dsHasColBase n m2, 0), n * (n + 1)))
  have hs5 : DsReady w n m2 s5 := MonotoneMemInv.pres hs4 hf4
  have hpres5 : ∀ a < gcColBase n m2, s5.mem a = st.mem a := fun a ha => by
    have hsp1 := fillRange_spec (gcColBase n m2) 0 n s1
    have hsp2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
    have hsp3 := fillRange_spec (dsSatBase n m2) 0 n s3
    have hsp4 := fillRange_spec (dsHasColBase n m2) 0 (n * (n + 1)) s4
    rw [hsp4.2 _ (Or.inl (by ds_omega)), hsp3.2 _ (Or.inl (by ds_omega)),
      hsp2.2 _ (Or.inl (by ds_omega)), hsp1.2 _ (Or.inl (by ds_omega))]
    exact clear_of_not_owns fun hown => by have : st.frontier ≤ a := hown.1; omega
  have hcol5 : ∀ u < n, s5.mem (gcColBase n m2 + u) ≤ n := fun u hu => by
    have hsp1 := fillRange_spec (gcColBase n m2) 0 n s1
    have hsp2 := fillRange_spec (gcUsedBase n m2) 0 (n + 1) s2
    have hsp3 := fillRange_spec (dsSatBase n m2) 0 n s3
    have hsp4 := fillRange_spec (dsHasColBase n m2) 0 (n * (n + 1)) s4
    rw [hsp4.2 _ (Or.inl (by ds_omega)), hsp3.2 _ (Or.inl (by ds_omega)),
      hsp2.2 _ (Or.inl (by ds_omega)), hsp1.1 u hu]
    exact Nat.zero_le _
  have hloop : ∀ k i t, i + k ≤ n → DsReady w n m2 t →
      (∀ u < n, t.mem (gcOffBase + u) ≤ t.mem (gcOffBase + u + 1)) →
      t.mem (gcOffBase + n) ≤ m2 →
      (∀ idx < m2, t.mem (gcAdjBase n + idx) < n) →
      (∀ u < n, t.mem (gcColBase n m2 + u) ≤ n) →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate dsRoundStep (n, m2) k i)) := by
    intro k
    induction k with
    | zero => intro i t _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ k ih =>
      intro i t hik ht hmono_t hoff_t hadj_t hcol_t
      have hpick : ∀ rem p, p.1.1 + rem ≤ n →
          (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (iterate dsPickStep (n, m2) rem p)) := by
        intro rem
        induction rem with
        | zero => intro p _; exact validHistory_pure _ _ _
        | succ rem ih_p =>
          intro p hp
          have hs_p := validHistory_dsPickStep (u := p.1.1) (found := p.1.2)
            (bU := p.2.1) (bS := p.2.2.1) (bD := p.2.2.2) ht (by omega)
          refine validHistory_bind_step hs_p ?_
          rw [dsPickStep_state]
          refine ih_p _ ?_
          unfold dsPickStep; rw [clientResult_bind_read]; split_ifs
          · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
            dsimp only; split_ifs <;> simp only [clientResult_pure] <;> omega
          · simp only [clientResult_pure]; omega
      have hv_lt : ((Memory.spec 0).clientResult t
          (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1 < n :=
        dsPick_best_lt (by omega) t
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (dsRoundStep ((n, m2), i))) := by
        unfold dsRoundStep
        refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
        have hp_full := hpick n ((0, 0), (0, 0, 0)) (Nat.zero_add n).le
        refine validHistory_bind_step hp_full ?_
        rw [clientState_iterate_eq_of _ _ (fun _ s' => dsPickStep_state _ s')]
        set v := ((Memory.spec 0).clientResult t
          (iterate dsPickStep (n, m2) n ((0, 0), (0, 0, 0)))).2.1
        have hle_off := hmono_t _ hv_lt
        have hstop_le := off_le_of_mono hmono_t hoff_t (v + 1) (by omega)
        refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
        refine validHistory_read_bind (by have := ht.2; ds_omega) ?_
        have hmark : ∀ rem idx t', idx + rem ≤ t.mem (gcOffBase + v + 1) → DsReady w n m2 t' →
            (∀ idx' < m2, t'.mem (gcAdjBase n + idx') < n) →
            (∀ u < n, t'.mem (gcColBase n m2 + u) ≤ n) →
            (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t'
                (iterate gcMarkStep ((n, m2), i + 1) rem idx)) := by
          intro rem
          induction rem with
          | zero => intro idx t' _ _ _ _; exact validHistory_pure _ _ _
          | succ rem ih_m =>
            intro idx t' hsum ht' hadj' hcol'
            have hidx_lt : idx < m2 := by
              rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
            have hu_lt := hadj' idx hidx_lt
            have hm_s := validHistory_gcMarkStep (n := n) (m2 := m2) (stamp := i + 1)
              ht'.1 (by have := ht'.2; ds_omega) hw hidx_lt (by omega) hu_lt (hcol' _ hu_lt)
            refine validHistory_bind_step hm_s ?_
            rw [clientResult_gcMarkStep]
            exact ih_m (idx + 1) _ (by omega) (MonotoneMemInv.pres ht' hm_s)
              (fun idx' hidx' => by
                rw [preservesAt_gcMarkStep _ t' (Or.inl (by ds_omega)) (hcol' _ hu_lt)]
                exact hadj' idx' hidx')
              (fun u hu => by
                rw [preservesAt_gcMarkStep _ t' (Or.inl (by ds_omega)) (hcol' _ hu_lt)]
                exact hcol' u hu)
        have hm_full := hmark (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
          (t.mem (gcOffBase + v)) t (by omega) ht hadj_t hcol_t
        refine validHistory_bind_step hm_full ?_
        have ht1 := MonotoneMemInv.pres ht hm_full
        set t1 := (Memory.spec 0).clientState t
          (iterate gcMarkStep ((n, m2), i + 1)
            (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v)) (t.mem (gcOffBase + v)))
        have hmex : ∀ rem p t', p.1 ≤ n → p.2 ≤ n → DsReady w n m2 t' →
            (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (iterate gcMexStep ((n, m2), i + 1) rem p)) := by
          intro rem
          induction rem with
          | zero => intro p t' _ _ _; exact validHistory_pure _ _ _
          | succ rem ih_x =>
            intro p t' hp1 hp2 ht'
            have hx_s := validHistory_gcMexStep (n := n) (m2 := m2) (stamp := i + 1)
              (ans := p.2) ht'.1 (by have := ht'.2; ds_omega) hp1
            refine validHistory_bind_step hx_s ?_
            refine ih_x _ _ ?_ ?_ (MonotoneMemInv.pres ht' hx_s) <;>
            · rw [gcMexStep_def]; dsimp only; rw [clientResult_bind_read]; split_ifs
              · rw [clientResult_bind_read]; split_ifs with hlt <;> simp only [clientResult_pure]
                · omega
                · exact hp1
              · simp only [clientResult_pure]; first | exact hp1 | exact hp2
        have hx_full := hmex (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v) + 1)
          (1, 0) t1 (by omega) (by omega) ht1
        refine validHistory_bind_step hx_full ?_
        have ht2 := MonotoneMemInv.pres ht1 hx_full
        set c := ((Memory.spec 0).clientResult t1
          (iterate gcMexStep ((n, m2), i + 1)
            (t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v) + 1) (1, 0))).2
        have hc_le : c ≤ n := gcMex_snd_le_ds _ (1, 0) t1 (by omega) (by omega)
        refine validHistory_write_bind (by have := ht2.2; ds_omega) (hw.of_le (by ds_omega)) ?_
        rw [clientState_iterate_eq_of _ _ (fun _ s' => gcMexStep_state _ s')]
        set t3 : Memory.State := ⟨Function.update t1.mem (gcColBase n m2 + v) c, t1.frontier⟩
        have ht3 : DsReady w n m2 t3 := by
          have hwf3 : Memory.WellFormed w t3 :=
            ⟨ht1.1.frontier_fits, fun a => by
              dsimp only [t3]
              by_cases ha : a = gcColBase n m2 + v
              · subst ha; rw [Function.update_self]; exact hw.of_le (by ds_omega)
              · rw [Function.update_of_ne ha]; exact ht1.1.mem_fits a⟩
          exact ⟨hwf3, ht1.2⟩
        have ht3_adj : ∀ idx' < m2, t3.mem (gcAdjBase n + idx') < n := fun idx' hidx' => by
          dsimp only [t3]; rw [Function.update_of_ne (by ds_omega)]
          have hmark_adj := iterate_invariant_of gcMarkStep ((n, m2), i + 1)
            (fun rem idx s' => idx + rem ≤ t.mem (gcOffBase + v + 1) ∧
              (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) ∧
              (∀ u < n, s'.mem (gcColBase n m2 + u) ≤ n))
            (fun rem idx s' ⟨hsum, ha', hc'⟩ => by
              have hidx_lt : idx < m2 := by
                rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
              have hu_lt := ha' idx hidx_lt
              rw [clientResult_gcMarkStep]
              exact ⟨by omega,
                fun idx'' hidx'' => by
                  rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
                  exact ha' idx'' hidx'',
                fun u hu => by
                  rw [preservesAt_gcMarkStep _ s' (Or.inl (by ds_omega)) (hc' _ hu_lt)]
                  exact hc' u hu⟩)
            (s := t) (n := t.mem (gcOffBase + v + 1) - t.mem (gcOffBase + v))
            (a := t.mem (gcOffBase + v)) ⟨by omega, hadj_t, hcol_t⟩
          exact hmark_adj.2.1 idx' hidx'
        have hupd : ∀ rem idx s', idx + rem ≤ t.mem (gcOffBase + v + 1) → DsReady w n m2 s' →
            (∀ idx' < m2, s'.mem (gcAdjBase n + idx') < n) →
            (Memory.spec w).ValidHistory s'
              ((Memory.spec w).clientHistory s'
                (iterate dsUpdateSatStep ((n, m2), c) rem idx)) := by
          intro rem
          induction rem with
          | zero => intro idx s' _ _ _; exact validHistory_pure _ _ _
          | succ rem ih_u =>
            intro idx s' hsum hs' ha'
            have hidx_lt : idx < m2 := by
              rw [show gcOffBase + v + 1 = gcOffBase + (v + 1) by omega] at hsum; omega
            have hu_lt := ha' idx hidx_lt
            have hu_s := validHistory_dsUpdateSatStep hs' hw hidx_lt hc_le hu_lt
            refine validHistory_bind_step hu_s ?_
            rw [clientResult_dsUpdateSatStep]
            exact ih_u (idx + 1) _ (by omega) (MonotoneMemInv.pres hs' hu_s)
              (fun idx' hidx' => by
                rw [preservesAt_dsUpdateSatStep _ s' (Or.inl (by ds_omega)) hu_lt hc_le]
                exact ha' idx' hidx')
        refine validHistory_bind_step (hupd _ _ t3 (by omega) ht3 ht3_adj) ?_
        exact validHistory_pure _ _ _
      refine validHistory_bind_step hstep ?_
      rw [clientResult_dsRoundStep]
      exact ih (i + 1) _ (by omega) (MonotoneMemInv.pres ht hstep)
        (fun u hu => by
          rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t,
            preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
          exact hmono_t u hu)
        (by
          rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
          exact hoff_t)
        (fun idx hidx => by
          rw [preservesAt_dsRoundStep (by ds_omega) hv_lt hmono_t hoff_t hadj_t hcol_t]
          exact hadj_t idx hidx)
        (dsRoundStep_col_le hv_lt hmono_t hoff_t hadj_t hcol_t)
  refine validHistory_bind_step (hloop n 0 s5 (Nat.zero_add n).le hs5
    (fun u hu => by rw [hpres5 _ (by ds_omega), hpres5 _ (by ds_omega)]; exact hmono u hu)
    (by rw [hpres5 _ (by ds_omega)]; exact hoff)
    (fun idx hidx => by rw [hpres5 _ (by ds_omega)]; exact hadj idx hidx) hcol5) ?_
  exact validHistory_pure _ _ _

end DSaturProgram

end Papers.arxiv_2601_06737
