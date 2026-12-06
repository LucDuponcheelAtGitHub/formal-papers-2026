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

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.UniformBipartite
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `O(VE)` Bipartite Matching Word-RAM Program (Algorithm 1)

Defines the uniform `Basis.exact` CSR + unit-capacity BFS augmenting-path Word-RAM program
`hbProg` on `encodeBipartiteInput G` (`G : Fin n × Fin m → Bool`), together with its local
memory-layout invariants and single-step transition lemmas. Full realization, history validity,
and König optimality are proved in `HospitalWordRAMRealize.lean`, and the exact
`O((min n m + 1) * (n + m + |E(G)| + 1))` Word-RAM runtime bound is proved in
`HospitalWordRAM.lean`.
-/

public section

namespace Papers.arxiv_2601_06737

open Cslib.Algorithms.WordRAM.EdmondsKarp
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section HospitalWordRAMProgram

/-! ### Memory Layout -/

/-- Base memory address of the bipartite Word-RAM scratch workspace. -/
abbrev hbBase (n m : ℕ) : ℕ := 3 + n * m
/-- Base memory address of the left-side CSR offset array (`n + 1` entries). -/
abbrev hbOffLBase (n m : ℕ) : ℕ := hbBase n m
/-- Base memory address of the left-side CSR adjacency array (`≤ n * m` entries). -/
abbrev hbAdjLBase (n m : ℕ) : ℕ := hbOffLBase n m + (n + 1)
/-- Base memory address of the left-to-right matching array (`n` entries). -/
abbrev hbMatchLBase (n m : ℕ) : ℕ := hbAdjLBase n m + n * m
/-- Base memory address of the right-to-left matching array (`m` entries). -/
abbrev hbMatchRBase (n m : ℕ) : ℕ := hbMatchLBase n m + n
/-- Base memory address of the left-vertex phase-stamped visited array (`n` entries). -/
abbrev hbVisPBase (n m : ℕ) : ℕ := hbMatchRBase n m + m
/-- Base memory address of the BFS predecessor array for left vertices (`n` entries). -/
abbrev hbPredPBase (n m : ℕ) : ℕ := hbVisPBase n m + n
/-- Base memory address of the right-vertex phase-stamped visited array (`m` entries). -/
abbrev hbVisBBase (n m : ℕ) : ℕ := hbPredPBase n m + n
/-- Base memory address of the BFS queue array (`n` entries). -/
abbrev hbQueueBase (n m : ℕ) : ℕ := hbVisBBase n m + m
/-- Scratch allocation size required by `hbMain`. -/
abbrev hbScratch (n m : ℕ) : ℕ := n * m + 5 * n + 2 * m + 1
/-- Total Word-RAM memory footprint required by `hbProg`. -/
abbrev hbWorkspace (n m : ℕ) : ℕ := 2 * (n * m) + 5 * n + 2 * m + 5

theorem hbBase_def (n m : ℕ) : hbBase n m = 3 + n * m := rfl
theorem hbOffLBase_def (n m : ℕ) : hbOffLBase n m = 3 + n * m := rfl
theorem hbAdjLBase_def (n m : ℕ) : hbAdjLBase n m = 3 + n * m + (n + 1) := rfl
theorem hbMatchLBase_def (n m : ℕ) : hbMatchLBase n m = 3 + n * m + (n + 1) + n * m := rfl
theorem hbMatchRBase_def (n m : ℕ) :
    hbMatchRBase n m = 3 + n * m + (n + 1) + n * m + n := rfl
theorem hbVisPBase_def (n m : ℕ) :
    hbVisPBase n m = 3 + n * m + (n + 1) + n * m + n + m := rfl
theorem hbPredPBase_def (n m : ℕ) :
    hbPredPBase n m = 3 + n * m + (n + 1) + n * m + n + m + n := rfl
theorem hbVisBBase_def (n m : ℕ) :
    hbVisBBase n m = 3 + n * m + (n + 1) + n * m + n + m + n + n := rfl
theorem hbQueueBase_def (n m : ℕ) :
    hbQueueBase n m = 3 + n * m + (n + 1) + n * m + n + m + n + n + m := rfl
theorem hbScratch_def (n m : ℕ) : hbScratch n m = n * m + 5 * n + 2 * m + 1 := rfl
theorem hbWorkspace_def (n m : ℕ) : hbWorkspace n m = 2 * (n * m) + 5 * n + 2 * m + 5 := rfl

local macro "hb_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [hbWorkspace, hbScratch, hbQueueBase, hbVisBBase, hbPredPBase,
    hbVisPBase, hbMatchRBase, hbMatchLBase, hbAdjLBase, hbOffLBase, hbBase] at *
  first | omega | nlinarith))

theorem hbWorkspace_le_ekBound (n m : ℕ) :
    hbWorkspace n m ≤ ekBound (2 + (n + m)) 1 := by
  dsimp only [hbWorkspace, ekBound]
  nlinarith

theorem hb_mul_add_lt {u v n m : ℕ} (hu : u < n) (hv : v < m) : u * m + v < n * m := by
  have := Nat.mul_le_mul_right m (show u + 1 ≤ n by omega)
  nlinarith

theorem hb_csr_end_le {n m : ℕ} :
    hbOffLBase n m + (n + 1) ≤ hbAdjLBase n m := by hb_omega

/-! ### Program Definitions -/

/-- Inner CSR-building loop scanning entry `(u, v)` of the compatibility matrix. -/
@[expose]
def hbBuildRowInner (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1.1
  let m := d.1.1.2
  let u := d.1.2
  let v := d.2.1
  let cnt := d.2.2
  let g ← Memory.read (3 + u * m + v)
  if g = 0 then
    pure (v + 1, cnt)
  else
    Memory.write (hbAdjLBase n m + cnt) v
    pure (v + 1, cnt + 1)

/-- Outer CSR-building loop recording `hbOffLBase[u]` and scanning all `m` beds for patient `u`. -/
@[expose]
def hbBuildRowOuter (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let m := d.1.2
  let u := d.2.1
  let cnt := d.2.2
  let _ ← Memory.read 0
  Memory.write (hbOffLBase n m + u) cnt
  let inner ← iterate hbBuildRowInner ((n, m), u) m (0, cnt)
  pure (u + 1, inner.2)

/-- Seeds the BFS queue with all currently unmatched left vertices for the current phase. -/
@[expose]
def hbSeedStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1.1
  let m := d.1.1.2
  let phase := d.1.2
  let p := d.2.1
  let qTail := d.2.2
  let mp ← Memory.read (hbMatchLBase n m + p)
  if mp = m then
    Memory.write (hbVisPBase n m + p) phase
    Memory.write (hbPredPBase n m + p) n
    Memory.write (hbQueueBase n m + qTail) p
    pure (p + 1, qTail + 1)
  else
    pure (p + 1, qTail)

/-- Visits one right neighbor `b` of left vertex `p` during the single-pass BFS phase. -/
@[expose]
def hbBfsNbrStep (d : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let n := d.1.1.1.1
  let m := d.1.1.1.2
  let phase := d.1.1.2
  let p := d.1.2
  let j := d.2.1.1
  let qTail := d.2.1.2
  let freeB := d.2.2.1
  let freeP := d.2.2.2
  let b ← Memory.read (hbAdjLBase n m + j)
  let vb ← Memory.read (hbVisBBase n m + b)
  if vb = phase then
    pure ((j + 1, qTail), (freeB, freeP))
  else
    Memory.write (hbVisBBase n m + b) phase
    let mb ← Memory.read (hbMatchRBase n m + b)
    if mb = n then
      if freeB = m then
        pure ((j + 1, qTail), (b, p))
      else
        pure ((j + 1, qTail), (freeB, freeP))
    else
      let vp ← Memory.read (hbVisPBase n m + mb)
      if vp = phase then
        pure ((j + 1, qTail), (freeB, freeP))
      else
        Memory.write (hbVisPBase n m + mb) phase
        Memory.write (hbPredPBase n m + mb) p
        Memory.write (hbQueueBase n m + qTail) mb
        pure ((j + 1, qTail + 1), (freeB, freeP))

/-- Pops one left vertex from the BFS queue and scans its CSR adjacency range. -/
@[expose]
def hbBfsStep (d : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let n := d.1.1.1
  let m := d.1.1.2
  let phase := d.1.2
  let qHead := d.2.1.1
  let qTail := d.2.1.2
  let freeB := d.2.2.1
  let freeP := d.2.2.2
  let p ← Memory.read (hbQueueBase n m + qHead)
  let start ← Memory.read (hbOffLBase n m + p)
  let stop ← Memory.read (hbOffLBase n m + p + 1)
  let nbr ← iterate hbBfsNbrStep (((n, m), phase), p) (stop - start)
    ((start, qTail), (freeB, freeP))
  if nbr.2.1 < m then
    pure ((nbr.1.2, nbr.1.2), nbr.2)
  else
    pure ((qHead + 1, nbr.1.2), nbr.2)

/-- Advances one edge along the BFS predecessor chain while flipping matching links. -/
@[expose]
def hbAugStep (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let m := d.1.2
  let curP := d.2.1
  let curB := d.2.2
  let oldB ← Memory.read (hbMatchLBase n m + curP)
  Memory.write (hbMatchLBase n m + curP) curB
  Memory.write (hbMatchRBase n m + curB) curP
  let nextP ← Memory.read (hbPredPBase n m + curP)
  pure (nextP, oldB)

/-- Executes one BFS augmenting-path phase and updates the matching if a path is found. -/
@[expose]
def hbPhaseStep (d : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let n := d.1.1
  let m := d.1.2
  let round := d.2.2.1
  let card := d.2.2.2
  let _ ← Memory.read 0
  let seed ← iterate hbSeedStep ((n, m), round + 1) n (0, 0)
  let bfs ← boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep ((n, m), round + 1)
    (n + 1) ((0, seed.2), (m, n))
  if bfs.2.1 < m then
    let _ ← boundedWhile (fun d st => st.1 < d.1) hbAugStep (n, m) n (bfs.2.2, bfs.2.1)
    pure (1, (round + 1, card + 1))
  else
    pure (0, (round + 1, card))

/-- Main bipartite matching subroutine: builds CSR adjacency lists and runs `≤ n + 1` BFS phases. -/
@[expose]
def hbMain (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let m := d.2
  let _ ← Memory.alloc (hbScratch n m)
  let csr ← iterate hbBuildRowOuter (n, m) n (0, 0)
  Memory.write (hbOffLBase n m + n) csr.2
  fillRange ((hbMatchLBase n m, m), n)
  fillRange ((hbMatchRBase n m, n), m)
  fillRange ((hbVisPBase n m, 0), n)
  fillRange ((hbPredPBase n m, n), n)
  fillRange ((hbVisBBase n m, 0), m)
  let res ← boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (n, m) (n + 1) (1, (0, 0))
  pure res.2.2

/-- Top-level bipartite matching Word-RAM program reading `(n, m)` and calling `hbMain`. -/
@[expose]
def hbProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let m ← Memory.read 2
  hbMain (n, m)

theorem hbBuildRowInner_def (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :
    hbBuildRowInner d = (do
      let g ← Memory.read (3 + d.1.2 * d.1.1.2 + d.2.1)
      if g = 0 then pure (d.2.1 + 1, d.2.2)
      else
        Memory.write (hbAdjLBase d.1.1.1 d.1.1.2 + d.2.2) d.2.1
        pure (d.2.1 + 1, d.2.2 + 1)) := rfl

theorem hbBuildRowOuter_def (d : (ℕ × ℕ) × (ℕ × ℕ)) :
    hbBuildRowOuter d = (do
      let _ ← Memory.read 0
      Memory.write (hbOffLBase d.1.1 d.1.2 + d.2.1) d.2.2
      let inner ← iterate hbBuildRowInner ((d.1.1, d.1.2), d.2.1) d.1.2 (0, d.2.2)
      pure (d.2.1 + 1, inner.2)) := rfl

theorem hbSeedStep_def (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :
    hbSeedStep d = (do
      let mp ← Memory.read (hbMatchLBase d.1.1.1 d.1.1.2 + d.2.1)
      if mp = d.1.1.2 then
        Memory.write (hbVisPBase d.1.1.1 d.1.1.2 + d.2.1) d.1.2
        Memory.write (hbPredPBase d.1.1.1 d.1.1.2 + d.2.1) d.1.1.1
        Memory.write (hbQueueBase d.1.1.1 d.1.1.2 + d.2.2) d.2.1
        pure (d.2.1 + 1, d.2.2 + 1)
      else pure (d.2.1 + 1, d.2.2)) := rfl

theorem hbBfsNbrStep_def (d : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    hbBfsNbrStep d = (do
      let b ← Memory.read (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)
      let vb ← Memory.read (hbVisBBase d.1.1.1.1 d.1.1.1.2 + b)
      if vb = d.1.1.2 then pure ((d.2.1.1 + 1, d.2.1.2), (d.2.2.1, d.2.2.2))
      else
        Memory.write (hbVisBBase d.1.1.1.1 d.1.1.1.2 + b) d.1.1.2
        let mb ← Memory.read (hbMatchRBase d.1.1.1.1 d.1.1.1.2 + b)
        if mb = d.1.1.1.1 then
          if d.2.2.1 = d.1.1.1.2 then pure ((d.2.1.1 + 1, d.2.1.2), (b, d.1.2))
          else pure ((d.2.1.1 + 1, d.2.1.2), (d.2.2.1, d.2.2.2))
        else
          let vp ← Memory.read (hbVisPBase d.1.1.1.1 d.1.1.1.2 + mb)
          if vp = d.1.1.2 then pure ((d.2.1.1 + 1, d.2.1.2), (d.2.2.1, d.2.2.2))
          else
            Memory.write (hbVisPBase d.1.1.1.1 d.1.1.1.2 + mb) d.1.1.2
            Memory.write (hbPredPBase d.1.1.1.1 d.1.1.1.2 + mb) d.1.2
            Memory.write (hbQueueBase d.1.1.1.1 d.1.1.1.2 + d.2.1.2) mb
            pure ((d.2.1.1 + 1, d.2.1.2 + 1), (d.2.2.1, d.2.2.2))) := rfl

theorem hbBfsStep_def (d : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :
    hbBfsStep d = (do
      let p ← Memory.read (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1)
      let start ← Memory.read (hbOffLBase d.1.1.1 d.1.1.2 + p)
      let stop ← Memory.read (hbOffLBase d.1.1.1 d.1.1.2 + p + 1)
      let nbr ← iterate hbBfsNbrStep (((d.1.1.1, d.1.1.2), d.1.2), p) (stop - start)
        ((start, d.2.1.2), (d.2.2.1, d.2.2.2))
      if nbr.2.1 < d.1.1.2 then pure ((nbr.1.2, nbr.1.2), nbr.2)
      else pure ((d.2.1.1 + 1, nbr.1.2), nbr.2)) := rfl

theorem hbAugStep_def (d : (ℕ × ℕ) × (ℕ × ℕ)) :
    hbAugStep d = (do
      let oldB ← Memory.read (hbMatchLBase d.1.1 d.1.2 + d.2.1)
      Memory.write (hbMatchLBase d.1.1 d.1.2 + d.2.1) d.2.2
      Memory.write (hbMatchRBase d.1.1 d.1.2 + d.2.2) d.2.1
      let nextP ← Memory.read (hbPredPBase d.1.1 d.1.2 + d.2.1)
      pure (nextP, oldB)) := rfl

theorem hbPhaseStep_def (d : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) :
    hbPhaseStep d = (do
      let _ ← Memory.read 0
      let seed ← iterate hbSeedStep ((d.1.1, d.1.2), d.2.2.1 + 1) d.1.1 (0, 0)
      let bfs ← boundedWhile (fun _ st => st.1.1 < st.1.2) hbBfsStep
        ((d.1.1, d.1.2), d.2.2.1 + 1) (d.1.1 + 1) ((0, seed.2), (d.1.2, d.1.1))
      if bfs.2.1 < d.1.2 then
        let _ ← boundedWhile (fun d st => st.1 < d.1) hbAugStep
          (d.1.1, d.1.2) d.1.1 (bfs.2.2, bfs.2.1)
        pure (1, (d.2.2.1 + 1, d.2.2.2 + 1))
      else pure (0, (d.2.2.1 + 1, d.2.2.2))) := rfl

theorem hbMain_def (d : ℕ × ℕ) :
    hbMain d = (do
      let _ ← Memory.alloc (hbScratch d.1 d.2)
      let csr ← iterate hbBuildRowOuter (d.1, d.2) d.1 (0, 0)
      Memory.write (hbOffLBase d.1 d.2 + d.1) csr.2
      fillRange ((hbMatchLBase d.1 d.2, d.2), d.1)
      fillRange ((hbMatchRBase d.1 d.2, d.1), d.2)
      fillRange ((hbVisPBase d.1 d.2, 0), d.1)
      fillRange ((hbPredPBase d.1 d.2, d.1), d.1)
      fillRange ((hbVisBBase d.1 d.2, 0), d.2)
      let res ← boundedWhile (fun _ st => st.1 ≠ 0) hbPhaseStep (d.1, d.2) (d.1 + 1) (1, (0, 0))
      pure res.2.2) := rfl

theorem hbProg_def (u : Unit) :
    hbProg u = (do
      let n ← Memory.read 1
      let m ← Memory.read 2
      hbMain (n, m)) := rfl

/-! ### Basic Step Lemmas -/

private theorem clientState_bind_read {α : Type} (a : ℕ) (f : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.read a >>= f) =
      (Memory.spec 0).clientState s (f (s.mem a)) := by
  rw [clientState_bind, clientResult_read, clientState_read]

private theorem clientResult_bind_read {α : Type} (a : ℕ) (f : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.read a >>= f) =
      (Memory.spec 0).clientResult s (f (s.mem a)) := by
  rw [clientResult_bind, clientResult_read, clientState_read]

private theorem clientState_bind_write {α : Type} (a v : ℕ) (f : Unit → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.write a v >>= f) =
      (Memory.spec 0).clientState ⟨Function.update s.mem a v, s.frontier⟩ (f ()) := by
  rw [clientState_bind, clientResult_write, clientState_write]

private theorem clientResult_bind_write {α : Type} (a v : ℕ) (f : Unit → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.write a v >>= f) =
      (Memory.spec 0).clientResult ⟨Function.update s.mem a v, s.frontier⟩ (f ()) := by
  rw [clientResult_bind, clientResult_write, clientState_write]

theorem clientResult_hbBuildRowInner (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientResult s (hbBuildRowInner d) =
      (d.2.1 + 1,
        if s.mem (3 + d.1.2 * d.1.1.2 + d.2.1) = 0 then d.2.2 else d.2.2 + 1) := by
  unfold hbBuildRowInner
  rw [clientResult_bind_read]
  split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]

theorem clientResult_hbBuildRowOuter (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (hbBuildRowOuter d)).1 = d.2.1 + 1 := by
  unfold hbBuildRowOuter
  rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind, clientResult_pure]

theorem clientResult_hbSeedStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientResult s (hbSeedStep d) =
      (d.2.1 + 1,
        if s.mem (hbMatchLBase d.1.1.1 d.1.1.2 + d.2.1) = d.1.1.2 then d.2.2 + 1 else d.2.2) := by
  unfold hbSeedStep
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
  · rw [clientResult_pure]

theorem clientResult_hbBfsNbrStep_fst (d : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (s : Memory.State) :
    ((Memory.spec 0).clientResult s (hbBfsNbrStep d)).1.1 = d.2.1.1 + 1 := by
  unfold hbBfsNbrStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read]
  by_cases hvb : s.mem (hbVisBBase d.1.1.1.1 d.1.1.1.2 +
      s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) = d.1.1.2
  · simp only [hvb, ↓reduceIte, clientResult_pure]
  · simp only [hvb, ↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_read]
    dsimp only
    by_cases hmb : (Function.update s.mem (hbVisBBase d.1.1.1.1 d.1.1.1.2 +
        s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) d.1.1.2)
        (hbMatchRBase d.1.1.1.1 d.1.1.1.2 +
          s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) = d.1.1.1.1
    · simp only [hmb, ↓reduceIte]
      by_cases hfb : d.2.2.1 = d.1.1.1.2
      · simp only [hfb, ↓reduceIte, clientResult_pure]
      · simp only [hfb, ↓reduceIte, clientResult_pure]
    · simp only [hmb, ↓reduceIte]
      rw [clientResult_bind_read]
      dsimp only
      by_cases hvp : (Function.update s.mem (hbVisBBase d.1.1.1.1 d.1.1.1.2 +
          s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) d.1.1.2)
          (hbVisPBase d.1.1.1.1 d.1.1.1.2 +
            (Function.update s.mem (hbVisBBase d.1.1.1.1 d.1.1.1.2 +
              s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) d.1.1.2)
              (hbMatchRBase d.1.1.1.1 d.1.1.1.2 +
                s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1))) = d.1.1.2
      · simp only [hvp, ↓reduceIte, clientResult_pure]
      · simp only [hvp, ↓reduceIte]
        rw [clientResult_bind_write, clientResult_bind_write,
          clientResult_bind_write, clientResult_pure]

/-! ### Realizes Proofs -/

private theorem hbBuildRowInner_realizes :
    Realizes .exact hbBuildRowInner (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (hbWorkspace d.1.1.1 d.1.1.2) ∧
        d.1.2 < d.1.1.1 ∧ d.2.1 < d.1.1.2 ∧
        d.2.2 ≤ d.1.2 * d.1.1.2 + d.2.1)
      (fun _ _ => 0) := by
  unfold hbBuildRowInner
  realize
  all_goals
    obtain ⟨hw, hu, hv, hcnt⟩ := h
    have hlt := hb_mul_add_lt hu hv
    apply hw.of_le; hb_omega

theorem iterate_add {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) (k m : ℕ)
    (a : σ) : iterate body d (k + m) a = (iterate body d k a >>= iterate body d m) := by
  induction k generalizing a with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.succ_add, iterate, iterate, bind_assoc]
    exact bind_congr fun x => ih x

theorem iterate_one {δ σ : Type} (body : δ × σ → Memory.Prog σ) (d : δ) :
    iterate body d 1 = fun a => body (d, a) :=
  funext fun a => by simp [iterate]

theorem hb_off_le_of_mono {n m : ℕ} {t : Memory.State}
    (hmono : ∀ u < n, t.mem (hbOffLBase n m + u) ≤ t.mem (hbOffLBase n m + u + 1))
    (hoff : t.mem (hbOffLBase n m + n) ≤ n * m) :
    ∀ u ≤ n, t.mem (hbOffLBase n m + u) ≤ n * m := by
  intro u hu
  obtain ⟨k, hku⟩ := Nat.exists_eq_add_of_le hu
  induction k generalizing u with
  | zero =>
    have h_eq : u = n := by omega
    rw [h_eq]; exact hoff
  | succ k ih =>
    have h1 := hmono u (by omega)
    have h2 := ih (u + 1) (by omega) (by omega)
    rw [← Nat.add_assoc] at h2
    omega

theorem hbBuildRowOuter_realizes :
    Realizes .exact hbBuildRowOuter (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (hbWorkspace d.1.1 d.1.2) ∧
        d.2.1 < d.1.1 ∧ d.2.2 ≤ d.2.1 * d.1.2)
      (fun _ _ => 0) := by
  unfold hbBuildRowOuter
  realize [hbBuildRowInner_realizes]
  all_goals
    obtain ⟨hw, hu, hcnt⟩ := h
    try (apply hw.of_le; have : d.2.1 * d.1.2 ≤ d.1.1 * d.1.2 :=
      Nat.mul_le_mul_right _ (by omega); hb_omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem p _ => p.1 + rem = d.1.2 ∧ p.2 ≤ d.2.1 * d.1.2 + p.1) ?_
    (a := (0, d.2.2)) ⟨Nat.zero_add _, by omega⟩
  intro rem p t ⟨hsum, hle⟩
  dsimp only
  have hv : p.1 < d.1.2 := by omega
  refine ⟨⟨hw, hu, hv, hle⟩, ?_⟩
  rw [clientResult_hbBuildRowInner]
  dsimp only at *
  split_ifs <;> exact ⟨by omega, by omega⟩

theorem hbSeedStep_realizes :
    Realizes .exact hbSeedStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (hbWorkspace d.1.1.1 d.1.1.2) ∧
        d.1.2 ≤ d.1.1.1 + 1 ∧ d.2.1 < d.1.1.1 ∧ d.2.2 ≤ d.2.1)
      (fun _ _ => 0) := by
  unfold hbSeedStep
  realize
  all_goals
    obtain ⟨hw, hph, hp, hqt⟩ := h
    apply hw.of_le; hb_omega

private theorem hbBfsNbrStep_realizes :
    Realizes .exact hbBfsNbrStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d s => Fits w (hbWorkspace d.1.1.1.1 d.1.1.1.2) ∧
        d.1.1.2 ≤ d.1.1.1.1 + 1 ∧
        d.1.2 < d.1.1.1.1 ∧
        d.2.1.1 < d.1.1.1.1 * d.1.1.1.2 ∧
        d.2.1.2 ≤ d.1.1.1.1 ∧
        d.2.2.1 ≤ d.1.1.1.2 ∧
        d.2.2.2 ≤ d.1.1.1.1 ∧
        s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1) < d.1.1.1.2 ∧
        s.mem (hbMatchRBase d.1.1.1.1 d.1.1.1.2 +
          s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) ≤ d.1.1.1.1 ∧
        (s.mem (hbMatchRBase d.1.1.1.1 d.1.1.1.2 +
            s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1)) < d.1.1.1.1 →
          s.mem (hbVisPBase d.1.1.1.1 d.1.1.1.2 +
            s.mem (hbMatchRBase d.1.1.1.1 d.1.1.1.2 +
              s.mem (hbAdjLBase d.1.1.1.1 d.1.1.1.2 + d.2.1.1))) ≠ d.1.1.2 →
          d.2.1.2 < d.1.1.1.1))
      (fun _ _ => 0) := by
  unfold hbBfsNbrStep
  realize
  all_goals
    obtain ⟨hw, hph, hp, hj, hqt, hfb, hfp, hb, hmr_le, hmb⟩ := h
    try (apply hw.of_le; hb_omega)
  all_goals
    simp (disch := hb_omega) only [Function.update_of_ne] at *
    apply hw.of_le; hb_omega

private theorem hbBfsNbrStep_inv {n m phase p stop rem : ℕ} {st : (ℕ × ℕ) × (ℕ × ℕ)}
    {t : Memory.State} (hp : p < n) (hsum : st.1.1 + (rem + 1) ≤ stop) (hstop : stop ≤ n * m)
    (hqt_t : st.1.2 ≤ n) (hfb_t : st.2.1 ≤ m) (hfp_t : st.2.2 ≤ n)
    (hadj_t : ∀ idx < n * m, t.mem (hbAdjLBase n m + idx) < m)
    (hmr_t : ∀ b < m, t.mem (hbMatchRBase n m + b) ≤ n)
    (hcard_t : st.1.2 = (Finset.univ.filter fun q : Fin n =>
      t.mem (hbVisPBase n m + q.val) = phase).card) :
    st.1.1 < n * m ∧
    t.mem (hbAdjLBase n m + st.1.1) < m ∧
    t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)) ≤ n ∧
    (t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)) < n →
      t.mem (hbVisPBase n m + t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1))) ≠
        phase →
      st.1.2 < n) ∧
    (let res := (Memory.spec 0).clientResult t (hbBfsNbrStep ((((n, m), phase), p), st))
     let t' := (Memory.spec 0).clientState t (hbBfsNbrStep ((((n, m), phase), p), st))
     res.1.1 + rem ≤ stop ∧ res.1.2 ≤ n ∧ res.2.1 ≤ m ∧ res.2.2 ≤ n ∧
       (∀ idx < n * m, t'.mem (hbAdjLBase n m + idx) < m) ∧
       (∀ b < m, t'.mem (hbMatchRBase n m + b) ≤ n) ∧
       res.1.2 = (Finset.univ.filter fun q : Fin n =>
         t'.mem (hbVisPBase n m + q.val) = phase).card) := by
  have hj_lt : st.1.1 < n * m := by omega
  have hb_lt := hadj_t st.1.1 hj_lt
  have hmb_le := hmr_t _ hb_lt
  have hpush_lt : t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)) < n →
      t.mem (hbVisPBase n m +
        t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1))) ≠ phase →
      st.1.2 < n := by
    intro hlt hne
    let q0 : Fin n := ⟨t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)), hlt⟩
    have hssub : (Finset.univ.filter fun q : Fin n =>
        t.mem (hbVisPBase n m + q.val) = phase) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      exact ⟨q0, Finset.mem_univ _, fun hmem => by
        rw [Finset.mem_filter] at hmem; exact hne hmem.2⟩
    have hlt_card := Finset.card_lt_card hssub
    have hfin : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    omega
  refine ⟨hj_lt, hb_lt, hmb_le, hpush_lt, ?_⟩
  unfold hbBfsNbrStep; dsimp only
  rw [clientResult_bind_read, clientResult_bind_read,
    clientState_bind_read, clientState_bind_read]
  by_cases hvb : t.mem (hbVisBBase n m + t.mem (hbAdjLBase n m + st.1.1)) = phase
  · simp only [hvb, ↓reduceIte]
    rw [clientResult_pure, clientState_pure]
    dsimp only
    exact ⟨by omega, hqt_t, hfb_t, hfp_t, hadj_t, hmr_t, hcard_t⟩
  · simp only [hvb, ↓reduceIte]
    rw [clientResult_bind_write, clientState_bind_write, clientResult_bind_read,
      clientState_bind_read]
    dsimp only
    simp (disch := hb_omega) only [Function.update_of_ne]
    by_cases hmb : t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1)) = n
    · simp only [hmb, ↓reduceIte]
      by_cases hfb0 : st.2.1 = m
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨by omega, hqt_t, hb_lt.le, hp.le, fun idx hidx => ?_, fun b hb => ?_, ?_⟩
        · rw [Function.update_of_ne (by hb_omega)]; exact hadj_t idx hidx
        · rw [Function.update_of_ne (by hb_omega)]; exact hmr_t b hb
        · rw [hcard_t]; congr 1; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_of_ne (by hb_omega)]
      · simp only [hfb0, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨by omega, hqt_t, hfb_t, hfp_t, fun idx hidx => ?_, fun b hb => ?_, ?_⟩
        · rw [Function.update_of_ne (by hb_omega)]; exact hadj_t idx hidx
        · rw [Function.update_of_ne (by hb_omega)]; exact hmr_t b hb
        · rw [hcard_t]; congr 1; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_of_ne (by hb_omega)]
    · simp only [hmb, ↓reduceIte]
      rw [clientResult_bind_read, clientState_bind_read]
      dsimp only
      simp (disch := hb_omega) only [Function.update_of_ne]
      by_cases hvp : t.mem (hbVisPBase n m +
          t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1))) = phase
      · simp only [hvp, ↓reduceIte]
        rw [clientResult_pure, clientState_pure]
        dsimp only
        refine ⟨by omega, hqt_t, hfb_t, hfp_t, fun idx hidx => ?_, fun b hb => ?_, ?_⟩
        · rw [Function.update_of_ne (by hb_omega)]; exact hadj_t idx hidx
        · rw [Function.update_of_ne (by hb_omega)]; exact hmr_t b hb
        · rw [hcard_t]; congr 1; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.update_of_ne (by hb_omega)]
      · simp only [hvp, ↓reduceIte]
        rw [clientResult_bind_write, clientState_bind_write,
          clientResult_bind_write, clientState_bind_write, clientResult_bind_write,
          clientState_bind_write, clientResult_pure, clientState_pure]
        dsimp only
        set mb := t.mem (hbMatchRBase n m + t.mem (hbAdjLBase n m + st.1.1))
        have hmb_lt : mb < n := by omega
        have hqt_lt := hpush_lt hmb_lt hvp
        refine ⟨by omega, by omega, hfb_t, hfp_t, fun idx hidx => ?_, fun b hb => ?_, ?_⟩
        · rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
          exact hadj_t idx hidx
        · rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
          exact hmr_t b hb
        · let mbFin : Fin n := ⟨mb, hmb_lt⟩
          have hnot : mbFin ∉ (Finset.univ.filter fun q : Fin n =>
              t.mem (hbVisPBase n m + q.val) = phase) := by
            simp [mbFin, hvp]
          have hins : (Finset.univ.filter fun q : Fin n =>
              (Function.update (Function.update (Function.update
                (Function.update t.mem (hbVisBBase n m +
                  t.mem (hbAdjLBase n m + st.1.1)) phase)
                (hbVisPBase n m + mb) phase) (hbPredPBase n m + mb) p)
                (hbQueueBase n m + st.1.2) mb) (hbVisPBase n m + q.val) = phase) =
              insert mbFin (Finset.univ.filter fun q : Fin n =>
                t.mem (hbVisPBase n m + q.val) = phase) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
            by_cases hqm : q = mbFin
            · subst hqm; simp [mbFin, Function.update_self]
            · have hne : hbVisPBase n m + q.val ≠ hbVisPBase n m + mb := by
                intro h; apply hqm; exact Fin.ext (by dsimp only [mbFin]; omega)
              rw [Function.update_of_ne hne, Function.update_of_ne (by hb_omega)]
              simp [hqm]
          rw [hins, Finset.card_insert_of_notMem hnot, hcard_t]

theorem hbBfsStep_realizes :
    Realizes .exact hbBfsStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (fun w d s => Fits w (hbWorkspace d.1.1.1 d.1.1.2) ∧
        d.1.2 ≤ d.1.1.1 + 1 ∧
        d.2.1.1 < d.2.1.2 ∧
        d.2.1.2 ≤ d.1.1.1 ∧
        d.2.2.1 = d.1.1.2 ∧
        d.2.2.2 ≤ d.1.1.1 ∧
        s.mem (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1) < d.1.1.1 ∧
        (∀ u < d.1.1.1, s.mem (hbOffLBase d.1.1.1 d.1.1.2 + u) ≤
          s.mem (hbOffLBase d.1.1.1 d.1.1.2 + u + 1)) ∧
        s.mem (hbOffLBase d.1.1.1 d.1.1.2 + d.1.1.1) ≤ d.1.1.1 * d.1.1.2 ∧
        (∀ idx < d.1.1.1 * d.1.1.2, s.mem (hbAdjLBase d.1.1.1 d.1.1.2 + idx) < d.1.1.2) ∧
        (∀ b < d.1.1.2, s.mem (hbMatchRBase d.1.1.1 d.1.1.2 + b) ≤ d.1.1.1) ∧
        d.2.1.2 = (Finset.univ.filter fun q : Fin d.1.1.1 =>
          s.mem (hbVisPBase d.1.1.1 d.1.1.2 + q.val) = d.1.2).card)
      (fun _ _ => 0) := by
  unfold hbBfsStep
  realize [hbBfsNbrStep_realizes]
  all_goals
    obtain ⟨hw, hph, hqh, hqt, hfb, hfp, hp, hmono, hoff, hadj, hmr, hcard⟩ := h
    have hoff_stop : s.mem (hbOffLBase d.1.1.1 d.1.1.2 +
        s.mem (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1) + 1) ≤ d.1.1.1 * d.1.1.2 := by
      rw [show hbOffLBase d.1.1.1 d.1.1.2 + s.mem (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1) + 1 =
          hbOffLBase d.1.1.1 d.1.1.2 + (s.mem (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1) + 1) by omega]
      exact hb_off_le_of_mono hmono hoff _ (by omega)
    try exact hmono _ hp
    try (apply hw.of_le; hb_omega)
  · set p := s.mem (hbQueueBase d.1.1.1 d.1.1.2 + d.2.1.1)
    set start := s.mem (hbOffLBase d.1.1.1 d.1.1.2 + p)
    set stop := s.mem (hbOffLBase d.1.1.1 d.1.1.2 + p + 1)
    refine iterationSafe_of_stepInv _ _ w _ (fun rem st t =>
      st.1.1 + rem ≤ stop ∧
      st.1.2 ≤ d.1.1.1 ∧
      st.2.1 ≤ d.1.1.2 ∧
      st.2.2 ≤ d.1.1.1 ∧
      (∀ idx < d.1.1.1 * d.1.1.2, t.mem (hbAdjLBase d.1.1.1 d.1.1.2 + idx) < d.1.1.2) ∧
      (∀ b < d.1.1.2, t.mem (hbMatchRBase d.1.1.1 d.1.1.2 + b) ≤ d.1.1.1) ∧
      st.1.2 = (Finset.univ.filter fun q : Fin d.1.1.1 =>
        t.mem (hbVisPBase d.1.1.1 d.1.1.2 + q.val) = d.1.2).card) ?_
      (a := ((start, d.2.1.2), (d.2.2.1, d.2.2.2)))
      ⟨by dsimp only; have := hmono p hp; omega, hqt, by dsimp only; omega, hfp, hadj, hmr, hcard⟩
    intro rem st t ⟨hsum, hqt_t, hfb_t, hfp_t, hadj_t, hmr_t, hcard_t⟩
    obtain ⟨hj_lt, hb_lt, hmb_le_t, hpush_lt, hnext⟩ :=
      hbBfsNbrStep_inv hp hsum hoff_stop hqt_t hfb_t hfp_t hadj_t hmr_t hcard_t
    exact ⟨⟨hw, hph, hp, hj_lt, hqt_t, hfb_t, hfp_t, hb_lt, hmb_le_t, hpush_lt⟩, hnext⟩

theorem hbAugStep_realizes :
    Realizes .exact hbAugStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => Fits w (hbWorkspace d.1.1 d.1.2) ∧
        d.2.1 < d.1.1 ∧ d.2.2 < d.1.2 ∧
        s.mem (hbMatchLBase d.1.1 d.1.2 + d.2.1) ≤ d.1.2 ∧
        s.mem (hbPredPBase d.1.1 d.1.2 + d.2.1) ≤ d.1.1)
      (fun _ _ => 0) := by
  unfold hbAugStep
  realize
  all_goals
    obtain ⟨hw, hcp, hcb, hml, hpp⟩ := h
    apply hw.of_le; hb_omega

/-! ### Phase State Invariants and Loop Realizations -/

/-- Exact queue and predecessor-DAG invariant during BFS inside a phase. -/
@[expose]
def HbQueueInv (n m phase qTail : ℕ) (t : Memory.State) : Prop :=
  qTail ≤ n ∧
  qTail = (Finset.univ.filter fun q : Fin n => t.mem (hbVisPBase n m + q.val) = phase).card ∧
  (∀ idx < qTail, t.mem (hbQueueBase n m + idx) < n) ∧
  (∀ idx₁ < qTail, ∀ idx₂ < qTail,
    t.mem (hbQueueBase n m + idx₁) = t.mem (hbQueueBase n m + idx₂) → idx₁ = idx₂) ∧
  (∀ idx < qTail, t.mem (hbVisPBase n m + t.mem (hbQueueBase n m + idx)) = phase) ∧
  (∀ p < n, t.mem (hbVisPBase n m + p) = phase →
    ∃ idx < qTail, t.mem (hbQueueBase n m + idx) = p) ∧
  (∀ idx < qTail,
    let p := t.mem (hbQueueBase n m + idx)
    (t.mem (hbPredPBase n m + p) = n ∧ t.mem (hbMatchLBase n m + p) = m) ∨
      (t.mem (hbPredPBase n m + p) < n ∧ t.mem (hbMatchLBase n m + p) < m ∧
        (∃ idx' < idx, t.mem (hbQueueBase n m + idx') = t.mem (hbPredPBase n m + p)) ∧
        (∃ j, t.mem (hbOffLBase n m + t.mem (hbPredPBase n m + p)) ≤ j ∧
          j < t.mem (hbOffLBase n m + t.mem (hbPredPBase n m + p) + 1) ∧
          t.mem (hbAdjLBase n m + j) = t.mem (hbMatchLBase n m + p))))

/-- Static CSR bounds plus matching bijection away from a dangling right vertex `dB`. -/
@[expose]
def HbMatchExcept (n m dB : ℕ) (t : Memory.State) : Prop :=
  (∀ u < n, t.mem (hbOffLBase n m + u) ≤ t.mem (hbOffLBase n m + u + 1)) ∧
  t.mem (hbOffLBase n m + n) ≤ n * m ∧
  (∀ idx < n * m, t.mem (hbAdjLBase n m + idx) < m) ∧
  (∀ p < n, t.mem (hbMatchLBase n m + p) ≤ m) ∧
  (∀ b < m, t.mem (hbMatchRBase n m + b) ≤ n) ∧
  (∀ p < n, ∀ b < m,
    t.mem (hbMatchLBase n m + p) = b ↔ (t.mem (hbMatchRBase n m + b) = p ∧ b ≠ dB))

/-- State invariant held at the beginning of each outer phase `round`. -/
@[expose]
def HbPhaseStateInv (n m round : ℕ) (t : Memory.State) : Prop :=
  HbMatchExcept n m m t ∧
  (∀ p < n, t.mem (hbVisPBase n m + p) ≤ round) ∧
  (∀ b < m, t.mem (hbVisBBase n m + b) ≤ round)

theorem HbPhaseStateInv_def (n m round : ℕ) (t : Memory.State) :
    HbPhaseStateInv n m round t ↔
      HbMatchExcept n m m t ∧
        (∀ p < n, t.mem (hbVisPBase n m + p) ≤ round) ∧
        (∀ b < m, t.mem (hbVisBBase n m + b) ≤ round) := Iff.rfl

theorem HbMatchExcept_def (n m dB : ℕ) (t : Memory.State) :
    HbMatchExcept n m dB t ↔
      (∀ u < n, t.mem (hbOffLBase n m + u) ≤ t.mem (hbOffLBase n m + u + 1)) ∧
      t.mem (hbOffLBase n m + n) ≤ n * m ∧
      (∀ idx < n * m, t.mem (hbAdjLBase n m + idx) < m) ∧
      (∀ p < n, t.mem (hbMatchLBase n m + p) ≤ m) ∧
      (∀ b < m, t.mem (hbMatchRBase n m + b) ≤ n) ∧
      (∀ p < n, ∀ b < m,
        t.mem (hbMatchLBase n m + p) = b ↔ (t.mem (hbMatchRBase n m + b) = p ∧ b ≠ dB)) :=
  Iff.rfl

theorem HbQueueInv_def (n m phase qTail : ℕ) (t : Memory.State) :
    HbQueueInv n m phase qTail t ↔
      qTail ≤ n ∧
      qTail = (Finset.univ.filter fun q : Fin n => t.mem (hbVisPBase n m + q.val) = phase).card ∧
      (∀ idx < qTail, t.mem (hbQueueBase n m + idx) < n) ∧
      (∀ idx₁ < qTail, ∀ idx₂ < qTail,
        t.mem (hbQueueBase n m + idx₁) = t.mem (hbQueueBase n m + idx₂) → idx₁ = idx₂) ∧
      (∀ idx < qTail, t.mem (hbVisPBase n m + t.mem (hbQueueBase n m + idx)) = phase) ∧
      (∀ p < n, t.mem (hbVisPBase n m + p) = phase →
        ∃ idx < qTail, t.mem (hbQueueBase n m + idx) = p) ∧
      (∀ idx < qTail,
        let p := t.mem (hbQueueBase n m + idx)
        (t.mem (hbPredPBase n m + p) = n ∧ t.mem (hbMatchLBase n m + p) = m) ∨
          (t.mem (hbPredPBase n m + p) < n ∧ t.mem (hbMatchLBase n m + p) < m ∧
            (∃ idx' < idx, t.mem (hbQueueBase n m + idx') = t.mem (hbPredPBase n m + p)) ∧
            (∃ j, t.mem (hbOffLBase n m + t.mem (hbPredPBase n m + p)) ≤ j ∧
              j < t.mem (hbOffLBase n m + t.mem (hbPredPBase n m + p) + 1) ∧
              t.mem (hbAdjLBase n m + j) = t.mem (hbMatchLBase n m + p)))) := Iff.rfl

theorem hbSeedStep_pres {n m phase : ℕ} {p qTail : ℕ} {t : Memory.State}
    (hp : p < n) (hm : HbMatchExcept n m m t)
    (hvis : ∀ q < n, t.mem (hbVisPBase n m + q) = phase → q < p)
    (hqi : HbQueueInv n m phase qTail t)
    (hqlt : ∀ idx < qTail, t.mem (hbQueueBase n m + idx) < p) :
    let res := (Memory.spec 0).clientResult t (hbSeedStep (((n, m), phase), (p, qTail)))
    let t' := (Memory.spec 0).clientState t (hbSeedStep (((n, m), phase), (p, qTail)))
    res.1 = p + 1 ∧ res.2 ≤ p + 1 ∧
      HbMatchExcept n m m t' ∧
      (∀ q < n, t'.mem (hbVisPBase n m + q) = phase → q < p + 1) ∧
      HbQueueInv n m phase res.2 t' ∧
      (∀ idx < res.2, t'.mem (hbQueueBase n m + idx) < p + 1) ∧
      (∀ a, a < hbVisPBase n m → t'.mem a = t.mem a) := by
  have hqt_le : qTail ≤ p := by
    have hsub : (Finset.univ.filter fun q : Fin n => t.mem (hbVisPBase n m + q.val) = phase) ⊆
        Finset.univ.filter fun q : Fin n => q.val < p := fun q hq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hvis q.val q.isLt hq
    have hcard_le := Finset.card_le_card hsub
    have hfin : (Finset.univ.filter fun q : Fin n => q.val < p).card ≤ p := by
      calc (Finset.univ.filter fun q : Fin n => q.val < p).card
          = ((Finset.univ.filter fun q : Fin n => q.val < p).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range p).card := Finset.card_le_card (fun x hx => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_filter] at hq
            exact Finset.mem_range.mpr hq.2)
        _ = p := Finset.card_range p
    have hq_card := hqi.2.1
    omega
  rcases hm with ⟨hmono, hoff, hadj, hml, hmr, hbij⟩
  rcases hqi with ⟨hqt_n, hcard, hq_lt, hq_inj, hq_vis, hvis_q, hpred⟩
  unfold hbSeedStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs with hmp
  · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_pure, clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_pure]
    dsimp only
    have hpres_lt : ∀ a, a < hbVisPBase n m →
        (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p) phase)
          (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p) a = t.mem a := fun a ha => by
      rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
        Function.update_of_ne (by hb_omega)]
    have hnot : (⟨p, hp⟩ : Fin n) ∉
        Finset.univ.filter (fun q : Fin n => t.mem (hbVisPBase n m + q.val) = phase) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact absurd (hvis p hp h) (Nat.lt_irrefl p)
    have hins : (Finset.univ.filter fun q : Fin n =>
        (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p) phase)
          (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p)
          (hbVisPBase n m + q.val) = phase) =
        insert ⟨p, hp⟩ (Finset.univ.filter fun q : Fin n =>
          t.mem (hbVisPBase n m + q.val) = phase) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)]
      by_cases hqp : q = ⟨p, hp⟩
      · subst hqp; simp [Function.update_self]
      · have hne : hbVisPBase n m + q.val ≠ hbVisPBase n m + p := by
          intro h; apply hqp; exact Fin.ext (by hb_omega)
        rw [Function.update_of_ne hne]; simp [hqp]
    refine ⟨rfl, by omega,
      ⟨fun u hu => by
          dsimp only; rw [hpres_lt _ (by hb_omega), hpres_lt _ (by hb_omega)]; exact hmono u hu,
      by dsimp only; rw [hpres_lt _ (by hb_omega)]; exact hoff,
      fun idx hidx => by dsimp only; rw [hpres_lt _ (by hb_omega)]; exact hadj idx hidx,
      fun q hq => by dsimp only; rw [hpres_lt _ (by hb_omega)]; exact hml q hq,
      fun b hb => by dsimp only; rw [hpres_lt _ (by hb_omega)]; exact hmr b hb,
      fun q hq b hb => by
        dsimp only; rw [hpres_lt _ (by hb_omega), hpres_lt _ (by hb_omega)]; exact hbij q hq b hb⟩,
      fun q hq hvq => ?_,
      ⟨by omega, by rw [hins, Finset.card_insert_of_notMem hnot, hcard],
        fun idx hidx => ?_, fun idx₁ h1 idx₂ h2 heq => ?_,
        fun idx hidx => ?_, fun q hq hvq => ?_, fun idx hidx => ?_⟩,
      fun idx hidx => ?_, hpres_lt⟩
    · rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)] at hvq
      by_cases hqp : q = p
      · omega
      · rw [Function.update_of_ne (by omega)] at hvq
        exact (hvis q hq hvq).trans (Nat.lt_succ_self p)
    · dsimp only
      by_cases hi : idx = qTail
      · subst hi; rw [Function.update_self]; exact hp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
          Function.update_of_ne (by hb_omega)]
        exact hq_lt idx (by omega)
    · dsimp only at heq
      by_cases h1e : idx₁ = qTail <;> by_cases h2e : idx₂ = qTail
      · omega
      · subst h1e; rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)] at heq
        exact absurd heq.symm (Nat.ne_of_lt (hqlt idx₂ (by omega)))
      · subst h2e; rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)] at heq
        exact absurd heq (Nat.ne_of_lt (hqlt idx₁ (by omega)))
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
          Function.update_of_ne (by hb_omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)] at heq
        exact hq_inj idx₁ (by omega) idx₂ (by omega) heq
    · dsimp only
      by_cases hi : idx = qTail
      · have hq0 : (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p)
            phase) (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p)
            (hbQueueBase n m + idx) = p := by rw [hi, Function.update_self]
        rw [hq0, Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
          Function.update_self]
      · have hq0 : (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p)
            phase) (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p)
            (hbQueueBase n m + idx) = t.mem (hbQueueBase n m + idx) := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega)]
        have hqp : t.mem (hbQueueBase n m + idx) ≠ p := Nat.ne_of_lt (hqlt idx (by omega))
        have hq_lt_idx := hq_lt idx (by omega)
        rw [hq0, Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega),
          Function.update_of_ne (by omega)]
        exact hq_vis idx (by omega)
    · dsimp only at hvq ⊢
      rw [Function.update_of_ne (by hb_omega), Function.update_of_ne (by hb_omega)] at hvq
      by_cases hqp : q = p
      · subst hqp; exact ⟨qTail, Nat.lt_succ_self _, by rw [Function.update_self]⟩
      · rw [Function.update_of_ne (by omega)] at hvq
        obtain ⟨idx, hi, heq⟩ := hvis_q q hq hvq
        exact ⟨idx, by omega, by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega)]
          exact heq⟩
    · dsimp only
      by_cases hi : idx = qTail
      · have hq0 : (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p)
            phase) (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p)
            (hbQueueBase n m + idx) = p := by rw [hi, Function.update_self]
        rw [hq0, Function.update_of_ne (by hb_omega), Function.update_self,
          hpres_lt _ (by hb_omega)]
        exact Or.inl ⟨rfl, hmp⟩
      · have hq0 : (Function.update (Function.update (Function.update t.mem (hbVisPBase n m + p)
            phase) (hbPredPBase n m + p) n) (hbQueueBase n m + qTail) p)
            (hbQueueBase n m + idx) = t.mem (hbQueueBase n m + idx) := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
            Function.update_of_ne (by hb_omega)]
        have hqp : t.mem (hbQueueBase n m + idx) ≠ p := Nat.ne_of_lt (hqlt idx (by omega))
        have hq_lt_idx := hq_lt idx (by omega)
        rw [hq0, Function.update_of_ne (by hb_omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by hb_omega), hpres_lt _ (by hb_omega)]
        rcases hpred idx (by omega) with
            hl | ⟨hp1, hp2, ⟨idx', hi', heq'⟩, ⟨j0, hj0_1, hj0_2, hj0_e⟩⟩
        · exact Or.inl hl
        · have hj0_nm : j0 < n * m := by
            have h0 := hb_off_le_of_mono hmono hoff
              (t.mem (hbPredPBase n m + t.mem (hbQueueBase n m + idx)) + 1) (by omega)
            rw [← add_assoc] at h0; omega
          exact Or.inr ⟨hp1, hp2, ⟨idx', by omega, by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
              Function.update_of_ne (by hb_omega)]
            exact heq'⟩,
            ⟨j0, by rw [hpres_lt _ (by hb_omega)]; exact hj0_1,
              by rw [hpres_lt _ (by hb_omega)]; exact hj0_2,
              by rw [hpres_lt _ (by hb_omega)]; exact hj0_e⟩⟩
    · by_cases hi : idx = qTail
      · subst hi; rw [Function.update_self]; exact Nat.lt_succ_self _
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by hb_omega),
          Function.update_of_ne (by hb_omega)]
        exact (hqlt idx (by omega)).trans (Nat.lt_succ_self _)
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, hqt_le.trans (Nat.le_succ p), ⟨hmono, hoff, hadj, hml, hmr, hbij⟩,
      fun q hq hvq => (hvis q hq hvq).trans (Nat.lt_succ_self _),
      ⟨hqt_n, hcard, hq_lt, hq_inj, hq_vis, hvis_q, hpred⟩,
      fun idx hidx => (hqlt idx hidx).trans (Nat.lt_succ_self _), fun _ _ => rfl⟩

end HospitalWordRAMProgram

end Papers.arxiv_2601_06737



